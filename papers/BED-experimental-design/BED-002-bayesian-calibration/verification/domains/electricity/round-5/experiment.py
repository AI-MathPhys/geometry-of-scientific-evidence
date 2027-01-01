import json
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

EPS_TOL = 1e-7
EPS_TIE = 1e-6
ACTIVE_EPS = 1e-9
N_BOOT = 4000
MAX_FRONTIER_LPS = 400

L_MAT = np.array(
    [[0.0, 0.25, 0.5], [0.5, 0.0, 0.25], [1.0, 0.5, 0.0]],
    dtype=np.float64,
)
B_TAB = (np.arange(5, dtype=np.int64)[None, :] >= np.arange(1, 5, dtype=np.int64)[:, None]).astype(np.int64)
RAW_EYE = np.eye(3, dtype=np.float64)
ERR_RAW_MAT = 1.0 - RAW_EYE

METRIC_KEYS = (
    "dev_b_star",
    "dev_max_gap_5pp",
    "dev_max_saving",
    "dev_gap_eq",
    "worst_c",
    "worst_raw",
    "gain_cr5_c",
    "gain_cr5_c_lo",
    "gain_cr5_c_hi",
    "gain_cr_eq_c",
    "gain_cf_eq_c",
    "gain_cr5_c_frozen",
    "mean_err_delta_c",
    "mean_err_delta_hi",
    "macro_viol_c",
    "rate_save_frozen",
)


def _parse_rows(data):
    arr_f = np.asarray(data, dtype=np.float64)
    if arr_f.ndim != 2 or arr_f.shape[1] < 5 or arr_f.shape[0] == 0:
        raise ValueError("data must be a non-empty 2D array with at least 5 columns")
    cols = arr_f[:, :5]
    if not np.all(np.isfinite(cols)):
        raise ValueError("data contains non-finite values")
    arr = np.rint(cols).astype(np.int64)
    if np.max(np.abs(cols - arr)) > 1e-9:
        raise ValueError("data columns must be integer-valued")
    if np.any((arr[:, 1] < 0) | (arr[:, 1] > 2)):
        raise ValueError("y must be in 0..2")
    if np.any((arr[:, 2] < 0) | (arr[:, 2] > 2)):
        raise ValueError("m must be in 0..2")
    if np.any((arr[:, 3] < 0) | (arr[:, 3] > 4)):
        raise ValueError("h must be in 0..4")
    return arr


def _assert_json_finite(obj):
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError("JSON state keys must be strings")
            _assert_json_finite(v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_json_finite(v)
    elif isinstance(obj, (bool, int, str)) or obj is None:
        return
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError("Non-finite float in JSON state")
    else:
        raise ValueError(f"Unsupported JSON type: {type(obj).__name__}")


def _group_stats(y, m, h):
    n_rows = int(y.shape[0])
    y_g = [int(v) for v in np.sort(np.unique(y)).tolist()]
    m_obs = [int(v) for v in np.sort(np.unique(m)).tolist()]
    k_bands = len(y_g)
    n_m = len(m_obs)
    m_to_i = {mv: i for i, mv in enumerate(m_obs)}
    p_dev = np.zeros(n_m, dtype=np.float64)
    for mi, mv in enumerate(m_obs):
        p_dev[mi] = float(np.sum(m == mv)) / float(n_rows)
    p_dev_sum = float(np.sum(p_dev))
    p_dev_y = np.zeros(k_bands, dtype=np.float64)
    p_m_given_y = np.zeros((k_bands, n_m), dtype=np.float64)
    p_k_given_y = np.zeros((k_bands, n_m, 4, 2), dtype=np.float64)
    for yi, yv in enumerate(y_g):
        mask_y = y == yv
        ny = float(np.sum(mask_y))
        p_dev_y[yi] = ny / float(n_rows)
        my = m[mask_y]
        hy = h[mask_y]
        for mi, mv in enumerate(m_obs):
            mask_my = my == mv
            n_my = int(np.sum(mask_my))
            if n_my == 0:
                continue
            p_m_given_y[yi, mi] = float(n_my) / ny
            h_my = hy[mask_my]
            for ki in range(4):
                c1 = int(np.sum(h_my >= (ki + 1)))
                c0 = n_my - c1
                if c0 > 0:
                    p_k_given_y[yi, mi, ki, 0] = float(c0) / ny
                if c1 > 0:
                    p_k_given_y[yi, mi, ki, 1] = float(c1) / ny
    a_obs = []
    a_index = {}
    for mi in range(n_m):
        for ki in range(4):
            for b in (0, 1):
                if float(np.sum(p_k_given_y[:, mi, ki, b])) > 0.0:
                    a_index[(mi, ki, b)] = len(a_obs)
                    a_obs.append((mi, ki, b))
    raw_acc_sum = 0.0
    for yi, yv in enumerate(y_g):
        if yv in m_to_i:
            raw_acc_sum += float(p_m_given_y[yi, m_to_i[yv]])
    h_raw = 1.0 - raw_acc_sum / float(k_bands)
    h_cap = h_raw + 0.01
    return {
        "n_rows": n_rows,
        "Y_g": y_g,
        "K": k_bands,
        "M_obs": m_obs,
        "nM": n_m,
        "m_to_i": m_to_i,
        "p_dev": p_dev,
        "p_dev_sum": p_dev_sum,
        "p_dev_y": p_dev_y,
        "P_m_given_y": p_m_given_y,
        "P_k_given_y": p_k_given_y,
        "A_obs": a_obs,
        "A_index": a_index,
        "nAct": len(a_obs),
        "H_raw": h_raw,
        "H_cap": h_cap,
    }


def _solve_lp(c, a_ub, b_ub, a_eq, b_eq, bounds):
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    ok = res.status == 0 and res.x is not None and np.all(np.isfinite(res.x)) and math.isfinite(float(res.fun))
    if not ok:
        res = linprog(
            c,
            A_ub=a_ub,
            b_ub=b_ub,
            A_eq=a_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={"presolve": False},
        )
        ok = res.status == 0 and res.x is not None and np.all(np.isfinite(res.x)) and math.isfinite(float(res.fun))
    if not ok:
        raise RuntimeError(f"Persistent LP failure (status={res.status}): {res.message}")
    return res


def _build_lp(
    st,
    budget_mode,
    b_val=None,
    b_bounds=None,
    is_cr=False,
    t_100=None,
    has_t=True,
    tau_cap=None,
    t_upper=None,
    h_limit=None,
):
    n_m = st["nM"]
    n_act = st["nAct"]
    k_bands = st["K"]
    y_g = st["Y_g"]
    p_dev = st["p_dev"]
    p_dev_sum = st["p_dev_sum"]
    p_my = st["P_m_given_y"]
    p_ky = st["P_k_given_y"]
    a_obs = st["A_obs"]
    h_cap = st["H_cap"] if h_limit is None else float(h_limit)

    off_x = 0
    off_u = off_x + n_m * 4
    off_v = off_u + n_m * 3
    cur = off_v + n_act * 3
    idx_t = None
    if has_t:
        idx_t = cur
        cur += 1
    idx_b = None
    if budget_mode == "free_var":
        idx_b = cur
        cur += 1
    off_w = None
    off_big_w = None
    if is_cr:
        off_w = cur
        cur += n_m * 4
        off_big_w = cur
        cur += n_act * 3
    n_vars = cur

    bounds = [(0.0, 1.0)] * n_vars
    if has_t and t_upper is not None:
        bounds[idx_t] = (0.0, min(1.0, max(0.0, float(t_upper))))
    if idx_b is not None:
        bounds[idx_b] = (float(b_bounds[0]), float(b_bounds[1]))

    eq_r, eq_c, eq_v, b_eq = [], [], [], []
    r_eq = 0
    for mi in range(n_m):
        for a in range(3):
            eq_r.append(r_eq)
            eq_c.append(off_u + mi * 3 + a)
            eq_v.append(1.0)
        for ki in range(4):
            eq_r.append(r_eq)
            eq_c.append(off_x + mi * 4 + ki)
            eq_v.append(1.0)
        b_eq.append(1.0)
        r_eq += 1

    for ai, (mi, ki, _b) in enumerate(a_obs):
        for a in range(3):
            eq_r.append(r_eq)
            eq_c.append(off_v + ai * 3 + a)
            eq_v.append(1.0)
        eq_r.append(r_eq)
        eq_c.append(off_x + mi * 4 + ki)
        eq_v.append(-1.0)
        b_eq.append(0.0)
        r_eq += 1

    if budget_mode == "fixed":
        for mi in range(n_m):
            pm = float(p_dev[mi])
            for ki in range(4):
                eq_r.append(r_eq)
                eq_c.append(off_x + mi * 4 + ki)
                eq_v.append(pm)
        b_eq.append(float(b_val) * p_dev_sum)
        r_eq += 1
    elif budget_mode == "cf":
        for mi in range(n_m):
            for ki in range(4):
                eq_r.append(r_eq)
                eq_c.append(off_x + mi * 4 + ki)
                eq_v.append(1.0)
            b_eq.append(float(b_val))
            r_eq += 1
    elif budget_mode == "free_var":
        for mi in range(n_m):
            pm = float(p_dev[mi])
            for ki in range(4):
                eq_r.append(r_eq)
                eq_c.append(off_x + mi * 4 + ki)
                eq_v.append(pm)
        eq_r.append(r_eq)
        eq_c.append(idx_b)
        eq_v.append(-p_dev_sum)
        b_eq.append(0.0)
        r_eq += 1
    elif budget_mode != "none":
        raise ValueError(f"Unknown budget_mode: {budget_mode}")

    if is_cr:
        for mi in range(n_m):
            for ki in range(4):
                eq_r.append(r_eq)
                eq_c.append(off_w + mi * 4 + ki)
                eq_v.append(1.0)
            b_eq.append(1.0)
            r_eq += 1
        for ai, (mi, ki, _b) in enumerate(a_obs):
            for a in range(3):
                eq_r.append(r_eq)
                eq_c.append(off_big_w + ai * 3 + a)
                eq_v.append(1.0)
            eq_r.append(r_eq)
            eq_c.append(off_w + mi * 4 + ki)
            eq_v.append(-1.0)
            b_eq.append(0.0)
            r_eq += 1

    ub_r, ub_c, ub_v, b_ub = [], [], [], []
    r_ub = 0
    for yi, yv in enumerate(y_g):
        for mi in range(n_m):
            pmy = float(p_my[yi, mi])
            if pmy == 0.0:
                continue
            for a in range(3):
                lv = float(L_MAT[yv, a])
                if lv != 0.0:
                    ub_r.append(r_ub)
                    ub_c.append(off_u + mi * 3 + a)
                    ub_v.append(pmy * lv)
        for ai, (mi, ki, b) in enumerate(a_obs):
            pky = float(p_ky[yi, mi, ki, b])
            if pky == 0.0:
                continue
            for a in range(3):
                lv = float(L_MAT[yv, a])
                if lv != 0.0:
                    ub_r.append(r_ub)
                    ub_c.append(off_v + ai * 3 + a)
                    ub_v.append(pky * lv)
        if has_t:
            ub_r.append(r_ub)
            ub_c.append(idx_t)
            ub_v.append(-1.0)
            b_ub.append(0.0)
        else:
            b_ub.append(float(tau_cap))
        r_ub += 1

    inv_k = 1.0 / float(k_bands)
    for yi, yv in enumerate(y_g):
        for mi in range(n_m):
            pmy = float(p_my[yi, mi])
            if pmy != 0.0:
                ub_r.append(r_ub)
                ub_c.append(off_u + mi * 3 + yv)
                ub_v.append(-pmy * inv_k)
        for ai, (mi, ki, b) in enumerate(a_obs):
            pky = float(p_ky[yi, mi, ki, b])
            if pky != 0.0:
                ub_r.append(r_ub)
                ub_c.append(off_v + ai * 3 + yv)
                ub_v.append(-pky * inv_k)
    b_ub.append(h_cap - 1.0)
    r_ub += 1

    if is_cr:
        if t_100 is None:
            raise ValueError("t_100 required for CR LP")
        for yi, yv in enumerate(y_g):
            for ai, (mi, ki, b) in enumerate(a_obs):
                pky = float(p_ky[yi, mi, ki, b])
                if pky == 0.0:
                    continue
                for a in range(3):
                    lv = float(L_MAT[yv, a])
                    if lv != 0.0:
                        ub_r.append(r_ub)
                        ub_c.append(off_big_w + ai * 3 + a)
                        ub_v.append(pky * lv)
            b_ub.append(float(t_100) + EPS_TOL)
            r_ub += 1
        for yi, yv in enumerate(y_g):
            for ai, (mi, ki, b) in enumerate(a_obs):
                pky = float(p_ky[yi, mi, ki, b])
                if pky != 0.0:
                    ub_r.append(r_ub)
                    ub_c.append(off_big_w + ai * 3 + yv)
                    ub_v.append(-pky * inv_k)
        b_ub.append(float(st["H_cap"]) - 1.0)
        r_ub += 1
        for mi in range(n_m):
            for ki in range(4):
                ub_r.append(r_ub)
                ub_c.append(off_x + mi * 4 + ki)
                ub_v.append(1.0)
                ub_r.append(r_ub)
                ub_c.append(off_w + mi * 4 + ki)
                ub_v.append(-1.0)
                b_ub.append(0.0)
                r_ub += 1

    a_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(r_eq, n_vars))
    a_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(r_ub, n_vars))
    meta = {
        "n_vars": n_vars,
        "off_x": off_x,
        "off_u": off_u,
        "off_v": off_v,
        "idx_t": idx_t,
        "idx_b": idx_b,
        "off_w": off_w,
        "off_big_w": off_big_w,
    }
    return a_ub, np.array(b_ub, dtype=np.float64), a_eq, np.array(b_eq, dtype=np.float64), bounds, meta


def _eval_lp_vec(st, z, meta):
    n_m = st["nM"]
    n_act = st["nAct"]
    k_bands = st["K"]
    y_g = st["Y_g"]
    p_my = st["P_m_given_y"]
    p_ky = st["P_k_given_y"]
    a_obs = st["A_obs"]
    x_arr = z[meta["off_x"] : meta["off_u"]].reshape(n_m, 4)
    u_arr = z[meta["off_u"] : meta["off_v"]].reshape(n_m, 3)
    v_arr = z[meta["off_v"] : meta["off_v"] + n_act * 3].reshape(n_act, 3)
    l_y = np.zeros(k_bands, dtype=np.float64)
    acc_y = np.zeros(k_bands, dtype=np.float64)
    for yi, yv in enumerate(y_g):
        lv = float(np.sum((p_my[yi, :, None] * u_arr) * L_MAT[yv, None, :]))
        av = float(np.sum(p_my[yi, :] * u_arr[:, yv]))
        for ai, (mi, ki, b) in enumerate(a_obs):
            pky = float(p_ky[yi, mi, ki, b])
            if pky != 0.0:
                lv += pky * float(np.dot(v_arr[ai], L_MAT[yv]))
                av += pky * float(v_arr[ai, yv])
        l_y[yi] = lv
        acc_y[yi] = av
    t_dev = float(np.max(l_y))
    h_dev = 1.0 - float(np.mean(acc_y))
    mean_asym = float(np.dot(st["p_dev_y"], l_y))
    rate = float(np.dot(st["p_dev"], np.sum(x_arr, axis=1))) / st["p_dev_sum"]
    return l_y, t_dev, h_dev, mean_asym, rate


def _solve_min_t(st, budget_mode, b_val, is_cr=False, t_100=None):
    a_ub, b_ub, a_eq, b_eq, bounds, meta = _build_lp(
        st, budget_mode=budget_mode, b_val=b_val, is_cr=is_cr, t_100=t_100, has_t=True
    )
    c = np.zeros(meta["n_vars"], dtype=np.float64)
    c[meta["idx_t"]] = 1.0
    res = _solve_lp(c, a_ub, b_ub, a_eq, b_eq, bounds)
    return float(res.x[meta["idx_t"]]), res.x, meta


def _solve_chord(st, a, c_hi, slope):
    a_ub, b_ub, a_eq, b_eq, bounds, meta = _build_lp(
        st, budget_mode="free_var", b_bounds=(a, c_hi), is_cr=False, has_t=True
    )
    c_obj = np.zeros(meta["n_vars"], dtype=np.float64)
    c_obj[meta["idx_t"]] = 1.0
    c_obj[meta["idx_b"]] = -float(slope)
    res = _solve_lp(c_obj, a_ub, b_ub, a_eq, b_eq, bounds)
    b_new = float(res.x[meta["idx_b"]])
    b_new = min(max(b_new, a), c_hi)
    t_new = float(res.x[meta["idx_t"]])
    return float(res.fun), b_new, t_new


def _solve_b_cr(st, tau, t_100):
    a_ub, b_ub, a_eq, b_eq, bounds, meta = _build_lp(
        st, budget_mode="none", is_cr=True, t_100=t_100, has_t=False, tau_cap=float(tau) + EPS_TOL
    )
    c_obj = np.zeros(meta["n_vars"], dtype=np.float64)
    for mi in range(st["nM"]):
        pm = float(st["p_dev"][mi])
        for ki in range(4):
            c_obj[meta["off_x"] + mi * 4 + ki] = pm
    res = _solve_lp(c_obj, a_ub, b_ub, a_eq, b_eq, bounds)
    rate = float(res.fun) / st["p_dev_sum"]
    return min(1.0, max(0.0, rate))


def _assert_policy_kernels(pol, is_cr=False):
    x_arr = np.asarray(pol["x"], dtype=np.float64)
    k0 = np.asarray(pol["K0"], dtype=np.float64)
    k1 = np.asarray(pol["K1"], dtype=np.float64)
    if x_arr.shape != (3, 4) or k0.shape != (3, 3) or k1.shape != (3, 4, 2, 3):
        raise AssertionError("Invalid policy array shapes")
    if np.any(k0 < -1e-12) or np.any(np.abs(np.sum(k0, axis=-1) - 1.0) > 1e-9):
        raise AssertionError("K0 kernel invariant failed")
    if np.any(k1 < -1e-12) or np.any(np.abs(np.sum(k1, axis=-1) - 1.0) > 1e-9):
        raise AssertionError("K1 kernel invariant failed")
    if np.any(x_arr < -1e-12) or np.any(np.sum(x_arr, axis=1) > 1.0 + 1e-9):
        raise AssertionError("x probability invariant failed")
    if is_cr:
        w_arr = np.asarray(pol["w"], dtype=np.float64)
        if w_arr.shape != (3, 4):
            raise AssertionError("Invalid w shape")
        if np.any(w_arr < -1e-12) or np.any(np.abs(np.sum(w_arr, axis=1) - 1.0) > 1e-9):
            raise AssertionError("w kernel invariant failed")
        if np.any(x_arr > w_arr + 1e-12):
            raise AssertionError("CR constraint x <= w violated")


def _assert_h_invariance(pol):
    x_arr = np.asarray(pol["x"], dtype=np.float64)
    k0 = np.asarray(pol["K0"], dtype=np.float64)
    k1 = np.asarray(pol["K1"], dtype=np.float64)
    q = np.sum(x_arr, axis=1)
    ell0 = np.einsum("ya,ma->ym", L_MAT, k0)
    ell1 = np.einsum("ya,mkba->ymkb", L_MAT, k1)
    err0 = 1.0 - k0.T
    err1 = 1.0 - np.moveaxis(k1, -1, 0)
    for m_val in range(3):
        active_k = [ki for ki in range(4) if float(x_arr[m_val, ki]) > ACTIVE_EPS]
        for h1 in range(5):
            b1 = tuple(int(h1 >= (ki + 1)) for ki in active_k)
            for h2 in range(h1 + 1, 5):
                b2 = tuple(int(h2 >= (ki + 1)) for ki in active_k)
                if b1 != b2:
                    continue
                for y_val in range(3):
                    l1 = (1.0 - q[m_val]) * ell0[y_val, m_val]
                    l2 = (1.0 - q[m_val]) * ell0[y_val, m_val]
                    e1 = (1.0 - q[m_val]) * err0[y_val, m_val]
                    e2 = (1.0 - q[m_val]) * err0[y_val, m_val]
                    for ki in range(4):
                        xk = float(x_arr[m_val, ki])
                        if xk == 0.0:
                            continue
                        bk1 = int(h1 >= (ki + 1))
                        bk2 = int(h2 >= (ki + 1))
                        l1 += xk * float(ell1[y_val, m_val, ki, bk1])
                        l2 += xk * float(ell1[y_val, m_val, ki, bk2])
                        e1 += xk * float(err1[y_val, m_val, ki, bk1])
                        e2 += xk * float(err1[y_val, m_val, ki, bk2])
                    if abs(l1 - l2) > 1e-12 or abs(e1 - e2) > 1e-12:
                        raise AssertionError("Policy failed invariance to h changes preserving queried bits")


def _fit_lex_policy(st, kind, b_val, t_100):
    is_cr = kind == "CR"
    budget_mode = "cf" if kind == "CF" else "fixed"
    t_star, _z1, _m1 = _solve_min_t(st, budget_mode=budget_mode, b_val=b_val, is_cr=is_cr, t_100=t_100)

    a_ub2, b_ub2, a_eq2, b_eq2, bounds2, meta2 = _build_lp(
        st,
        budget_mode=budget_mode,
        b_val=b_val,
        is_cr=is_cr,
        t_100=t_100,
        has_t=True,
        t_upper=t_star + EPS_TOL,
    )
    c2 = np.zeros(meta2["n_vars"], dtype=np.float64)
    inv_k = 1.0 / float(st["K"])
    for yi, yv in enumerate(st["Y_g"]):
        for mi in range(st["nM"]):
            c2[meta2["off_u"] + mi * 3 + yv] -= float(st["P_m_given_y"][yi, mi]) * inv_k
        for ai, (mi, ki, b) in enumerate(st["A_obs"]):
            c2[meta2["off_v"] + ai * 3 + yv] -= float(st["P_k_given_y"][yi, mi, ki, b]) * inv_k
    res2 = _solve_lp(c2, a_ub2, b_ub2, a_eq2, b_eq2, bounds2)
    _, _, h_star, _, _ = _eval_lp_vec(st, res2.x, meta2)

    h_lim3 = min(float(st["H_cap"]), h_star + EPS_TOL)
    a_ub3, b_ub3, a_eq3, b_eq3, bounds3, meta3 = _build_lp(
        st,
        budget_mode=budget_mode,
        b_val=b_val,
        is_cr=is_cr,
        t_100=t_100,
        has_t=True,
        t_upper=t_star + EPS_TOL,
        h_limit=h_lim3,
    )
    c3 = np.zeros(meta3["n_vars"], dtype=np.float64)
    for yi, yv in enumerate(st["Y_g"]):
        py = float(st["p_dev_y"][yi])
        for mi in range(st["nM"]):
            pmy = float(st["P_m_given_y"][yi, mi])
            if pmy == 0.0:
                continue
            for a in range(3):
                c3[meta3["off_u"] + mi * 3 + a] += py * pmy * float(L_MAT[yv, a])
        for ai, (mi, ki, b) in enumerate(st["A_obs"]):
            pky = float(st["P_k_given_y"][yi, mi, ki, b])
            if pky == 0.0:
                continue
            for a in range(3):
                c3[meta3["off_v"] + ai * 3 + a] += py * pky * float(L_MAT[yv, a])
    res3 = _solve_lp(c3, a_ub3, b_ub3, a_eq3, b_eq3, bounds3)
    z3 = res3.x
    _, t_dev, h_dev, mean_asym_dev, dev_rate = _eval_lp_vec(st, z3, meta3)

    n_m = st["nM"]
    n_act = st["nAct"]
    x_lp = z3[meta3["off_x"] : meta3["off_u"]].reshape(n_m, 4)
    u_lp = z3[meta3["off_u"] : meta3["off_v"]].reshape(n_m, 3)
    v_lp = z3[meta3["off_v"] : meta3["off_v"] + n_act * 3].reshape(n_act, 3)
    w_lp = z3[meta3["off_w"] : meta3["off_big_w"]].reshape(n_m, 4) if is_cr else None

    x_full = np.zeros((3, 4), dtype=np.float64)
    w_full = np.full((3, 4), 0.25, dtype=np.float64)
    k0_full = RAW_EYE.copy()
    k1_full = np.broadcast_to(RAW_EYE[:, None, None, :], (3, 4, 2, 3)).copy()

    for mi, m_val in enumerate(st["M_obs"]):
        if is_cr:
            wm = np.clip(w_lp[mi], 0.0, None)
            ws = float(np.sum(wm))
            wm = wm / ws if ws > 0.0 else np.full(4, 0.25, dtype=np.float64)
            w_full[m_val] = wm
            xm = np.minimum(np.clip(x_lp[mi], 0.0, None), wm)
        else:
            xm = np.clip(x_lp[mi], 0.0, None)
            qs = float(np.sum(xm))
            if qs > 1.0:
                xm = xm / qs
        x_full[m_val] = xm
        qm = float(np.sum(xm))
        if 1.0 - qm > ACTIVE_EPS:
            raw_k0 = np.clip(u_lp[mi], 0.0, None)
            s0 = float(np.sum(raw_k0))
            k0_full[m_val] = raw_k0 / s0 if s0 > 0.0 else RAW_EYE[m_val]
        else:
            k0_full[m_val] = RAW_EYE[m_val]
        for ki in range(4):
            for b in (0, 1):
                key = (mi, ki, b)
                if key in st["A_index"] and float(xm[ki]) > ACTIVE_EPS:
                    ai = st["A_index"][key]
                    raw_k1 = np.clip(v_lp[ai], 0.0, None)
                    s1 = float(np.sum(raw_k1))
                    k1_full[m_val, ki, b] = raw_k1 / s1 if s1 > 0.0 else RAW_EYE[m_val]
                else:
                    k1_full[m_val, ki, b] = RAW_EYE[m_val]

    pol = {
        "x": x_full,
        "w": w_full,
        "K0": k0_full,
        "K1": k1_full,
        "t_stage1": float(t_star),
        "t_dev": float(t_dev),
        "H_dev": float(h_dev),
        "mean_asym_dev": float(mean_asym_dev),
        "B_tgt": float(b_val),
    }
    _assert_policy_kernels(pol, is_cr=is_cr)
    p_full = np.zeros(3, dtype=np.float64)
    for mi, m_val in enumerate(st["M_obs"]):
        p_full[m_val] = float(st["p_dev"][mi]) / st["p_dev_sum"]
    actual_rate = float(np.dot(p_full, np.sum(x_full, axis=1)))
    if abs(actual_rate - float(b_val)) > 1e-9 or abs(dev_rate - float(b_val)) > 1e-9:
        raise AssertionError(f"Dev target rate mismatch for {kind}: {actual_rate} vs {b_val}")
    if kind == "CF":
        for m_val in st["M_obs"]:
            if abs(float(np.sum(x_full[m_val])) - float(b_val)) > 1e-9:
                raise AssertionError("CF per-m budget mismatch")
    return pol


def _eval_policy_rows(x_mat, k0, k1, y, m, h, y_bands):
    q = np.sum(x_mat, axis=1)
    ell0 = np.einsum("ya,ma->ym", L_MAT, k0)
    ell1 = np.einsum("ya,mkba->ymkb", L_MAT, k1)
    err0 = 1.0 - k0.T
    err1 = 1.0 - np.moveaxis(k1, -1, 0)
    ell1_h = ell1[:, :, np.arange(4)[:, None], B_TAB]
    err1_h = err1[:, :, np.arange(4)[:, None], B_TAB]

    row_q = q[m]
    row_x = x_mat[m]
    row_loss = (1.0 - row_q) * ell0[y, m] + np.sum(row_x * ell1_h[y, m, :, h], axis=1)
    row_err = (1.0 - row_q) * err0[y, m] + np.sum(row_x * err1_h[y, m, :, h], axis=1)

    k_b = len(y_bands)
    l_y = np.zeros(k_b, dtype=np.float64)
    e_y = np.zeros(k_b, dtype=np.float64)
    for idx, yv in enumerate(y_bands):
        mask = y == yv
        l_y[idx] = float(np.mean(row_loss[mask]))
        e_y[idx] = float(np.mean(row_err[mask]))
    worst = float(np.max(l_y))
    h_macro = float(np.mean(e_y))
    m_mean = float(np.mean(row_err))
    rate = float(np.mean(row_q))
    return l_y, worst, h_macro, m_mean, rate


def _enumerate_frontier(st, t_100):
    f_0, _, _ = _solve_min_t(st, "fixed", 0.0, is_cr=False)
    f_95, _, _ = _solve_min_t(st, "fixed", 0.95, is_cr=False)
    f_1 = float(t_100)
    anchors = {0.0: f_0, 0.95: f_95, 1.0: f_1}
    pts = [(0.0, f_0), (0.95, f_95), (1.0, f_1)]
    stack = [(0.95, f_95, 1.0, f_1), (0.0, f_0, 0.95, f_95)]
    lp_count = 0

    while stack:
        a, fa, c_hi, fc = stack.pop()
        if c_hi - a <= 1e-9 or lp_count >= MAX_FRONTIER_LPS:
            continue
        slope = (fc - fa) / (c_hi - a)
        v_star, b_new, t_new = _solve_chord(st, a, c_hi, slope)
        lp_count += 1
        if (fa - slope * a) - v_star <= 1e-10:
            continue
        if b_new <= a + 1e-9 or b_new >= c_hi - 1e-9:
            b_split = 0.5 * (a + c_hi)
            if lp_count >= MAX_FRONTIER_LPS:
                continue
            f_split, _, _ = _solve_min_t(st, "fixed", b_split, is_cr=False)
            lp_count += 1
        else:
            b_split = b_new
            f_split = t_new
        pts.append((b_split, f_split))
        stack.append((b_split, f_split, c_hi, fc))
        stack.append((a, fa, b_split, f_split))

    snapped = []
    for b, fb in pts:
        matched = False
        for ab, af in anchors.items():
            if abs(b - ab) <= 1e-8:
                snapped.append((ab, af))
                matched = True
                break
        if not matched:
            snapped.append((b, fb))
    snapped.sort(key=lambda item: item[0])
    p_c = []
    for b, fb in snapped:
        if not p_c or (b - p_c[-1][0]) > 1e-8:
            p_c.append((b, fb))
        elif b in anchors and p_c[-1][0] not in anchors:
            p_c[-1] = (b, fb)

    for i in range(len(p_c) - 1):
        b0, f0 = p_c[i]
        b1, f1 = p_c[i + 1]
        if f1 > f0 + 1e-7:
            raise AssertionError(f"Frontier monotonicity failed between {b0} and {b1}")
        if b1 - b0 > 1e-8:
            mid = 0.5 * (b0 + b1)
            f_mid, _, _ = _solve_min_t(st, "fixed", mid, is_cr=False)
            if abs(f_mid - 0.5 * (f0 + f1)) > 1e-7:
                raise AssertionError(f"Frontier midpoint affinity failed on [{b0}, {b1}]")
    for i in range(1, len(p_c) - 1):
        b0, f0 = p_c[i - 1]
        b1, f1 = p_c[i]
        b2, f2 = p_c[i + 1]
        alpha = (b1 - b0) / (b2 - b0)
        if f1 > (1.0 - alpha) * f0 + alpha * f2 + 1e-7:
            raise AssertionError(f"Frontier convexity failed at {b1}")

    f_cr_0, _, _ = _solve_min_t(st, "fixed", 0.0, is_cr=True, t_100=t_100)
    f_cr_1, _, _ = _solve_min_t(st, "fixed", 1.0, is_cr=True, t_100=t_100)
    if abs(f_cr_0 - f_0) > 1e-6 or abs(f_cr_1 - f_1) > 1e-6:
        raise AssertionError("Endpoint identity C(0)=CR(0) or C(1)=CR(1) failed")

    p_95 = [(b, fb) for b, fb in p_c if b <= 0.95 + 1e-9]
    g_rows = []
    g_zero = None
    g_95 = None
    for b, fb in p_95:
        b_plus = 1.0 if abs(b - 0.95) <= 1e-12 else min(1.0, b + 0.05)
        f_cr_p = f_cr_1 if b_plus >= 1.0 - 1e-12 else _solve_min_t(st, "fixed", b_plus, is_cr=True, t_100=t_100)[0]
        gb = f_cr_p - fb
        g_rows.append((b, fb, gb))
        if abs(b) <= 1e-12:
            g_zero = gb
        if abs(b - 0.95) <= 1e-12:
            g_95 = gb
    if g_zero is None or g_95 is None:
        raise AssertionError("P_95 missing exact 0.0 or 0.95 endpoint")
    if g_zero > 1e-6 or g_95 > 1e-6:
        raise AssertionError(f"Endpoint gap inequality failed: g(0)={g_zero}, g(0.95)={g_95}")

    dev_max_gap_5pp = max(row[2] for row in g_rows)
    cands = [(b, fb) for b, fb, gb in g_rows if gb >= dev_max_gap_5pp - EPS_TIE]
    b_star, f_c_bstar = min(cands, key=lambda item: (item[0], item[1]))

    dev_max_saving = 0.0
    for b, fb in p_c:
        b_cr_val = _solve_b_cr(st, fb, t_100)
        sav = b_cr_val - b
        if sav > dev_max_saving:
            dev_max_saving = sav

    return {
        "b_star": float(b_star),
        "f_c_bstar": float(f_c_bstar),
        "dev_max_gap_5pp": float(dev_max_gap_5pp),
        "dev_max_saving": float(max(0.0, dev_max_saving)),
    }


def _serialize_pol(pol):
    return {
        "x": [[float(v) for v in row] for row in pol["x"].tolist()],
        "w": [[float(v) for v in row] for row in pol["w"].tolist()],
        "K0": [[float(v) for v in row] for row in pol["K0"].tolist()],
        "K1": [[[[float(v) for v in vec] for vec in pair] for pair in row] for row in pol["K1"].tolist()],
    }


def fit(data, seed):
    arr = _parse_rows(data)
    groups = [int(g) for g in np.sort(np.unique(arr[:, 0])).tolist()]
    group_states = {}

    for g in groups:
        sub = arr[arr[:, 0] == g]
        y = sub[:, 1]
        m = sub[:, 2]
        h = sub[:, 3]
        st = _group_stats(y, m, h)
        t_100, _, _ = _solve_min_t(st, "fixed", 1.0, is_cr=False)
        front = _enumerate_frontier(st, t_100)
        b_star = front["b_star"]
        b_plus5 = 1.0 if abs(b_star - 0.95) <= 1e-12 else min(1.0, b_star + 0.05)

        pol_c = _fit_lex_policy(st, "C", b_star, t_100)
        pol_cr5 = _fit_lex_policy(st, "CR", b_plus5, t_100)
        pol_cr_eq = _fit_lex_policy(st, "CR", b_star, t_100)
        pol_cf_eq = _fit_lex_policy(st, "CF", b_star, t_100)

        if abs(pol_c["t_stage1"] - front["f_c_bstar"]) > 1e-6:
            raise AssertionError("C(B*) Stage 1 value mismatched frontier value")
        if pol_c["t_stage1"] > min(pol_cr_eq["t_stage1"], pol_cf_eq["t_stage1"]) + 1e-6:
            raise AssertionError("Dev nesting f_C(B*) <= min(f_CR(B*), f_CF(B*)) failed")
        if pol_c["t_dev"] > min(pol_cr_eq["t_dev"], pol_cf_eq["t_dev"]) + 2e-6:
            raise AssertionError("Dev Stage 3 nesting check failed")
        dev_gap_eq = float(pol_cr_eq["t_stage1"] - pol_c["t_stage1"])

        for pol in (pol_c, pol_cr5, pol_cr_eq, pol_cf_eq):
            _, rep_t, rep_h, _, rep_rate = _eval_policy_rows(
                pol["x"], pol["K0"], pol["K1"], y, m, h, st["Y_g"]
            )
            if abs(rep_t - pol["t_dev"]) > 1e-7 or abs(rep_h - pol["H_dev"]) > 1e-7:
                raise AssertionError("Dev replay failed to reproduce LP values")
            if abs(rep_rate - pol["B_tgt"]) > 1e-7:
                raise AssertionError("Dev replay failed to reproduce target rate")
            _assert_h_invariance(pol)

        c_copy_source = "none"
        if abs(pol_cr_eq["t_dev"] - pol_c["t_dev"]) <= EPS_TIE and abs(pol_cr_eq["H_dev"] - pol_c["H_dev"]) <= EPS_TIE:
            c_copy_source = "CR_eq"
            pol_c = pol_cr_eq
        elif abs(pol_cf_eq["t_dev"] - pol_c["t_dev"]) <= EPS_TIE and abs(pol_cf_eq["H_dev"] - pol_c["H_dev"]) <= EPS_TIE:
            c_copy_source = "CF_eq"
            pol_c = pol_cf_eq

        group_states[str(g)] = {
            "group": int(g),
            "M_obs": [int(v) for v in st["M_obs"]],
            "dev_b_star": float(b_star),
            "dev_max_gap_5pp": float(front["dev_max_gap_5pp"]),
            "dev_max_saving": float(front["dev_max_saving"]),
            "dev_gap_eq": float(dev_gap_eq),
            "c_copy_source": c_copy_source,
            "C": _serialize_pol(pol_c),
            "CR_plus5": _serialize_pol(pol_cr5),
            "CR_eq": _serialize_pol(pol_cr_eq),
            "CF_eq": _serialize_pol(pol_cf_eq),
        }

    state = {"seed": int(seed), "groups": group_states}
    _assert_json_finite(state)
    if len(json.dumps(state).encode("utf-8")) >= 4_000_000:
        raise AssertionError("Serialized state exceeds 4MB limit")
    return state


def _rebalance_batch(mode, x_dev, w_dev, seen_dev, b_tgt, p_eval):
    n_b = int(p_eval.shape[0])
    if mode == "CF":
        x_row = x_dev.copy()
        for mv in range(3):
            if not seen_dev[mv]:
                x_row[mv, :] = float(b_tgt) * 0.25
        return np.broadcast_to(x_row[None, :, :], (n_b, 3, 4)).copy()

    q_dev = np.sum(x_dev, axis=1)
    r = p_eval @ q_dev
    x_out = np.broadcast_to(x_dev[None, :, :], (n_b, 3, 4)).copy()

    m_gt = r > (b_tgt + 1e-12)
    if np.any(m_gt):
        scale = float(b_tgt) / r[m_gt]
        x_out[m_gt] *= scale[:, None, None]

    m_lt = r < (b_tgt - 1e-12)
    if np.any(m_lt):
        p_lt = p_eval[m_lt]
        x_lt = x_out[m_lt]
        if mode == "CR":
            mask1 = seen_dev[:, None] & (x_dev > ACTIVE_EPS)
            mask2 = seen_dev[:, None] & (x_dev <= ACTIVE_EPS)
            mask3 = (~seen_dev)[:, None] & np.ones((3, 4), dtype=bool)
            for mask_st in (mask1, mask2, mask3):
                slack = np.where(mask_st[None, :, :], np.maximum(0.0, w_dev[None, :, :] - x_lt), 0.0)
                cur_r = np.einsum("bm,bmk->b", p_lt, x_lt)
                deficit = np.maximum(0.0, float(b_tgt) - cur_r)
                cap = np.einsum("bm,bmk->b", p_lt, slack)
                can = (cap > 1e-15) & (deficit > 1e-15)
                alpha = np.where(can, np.minimum(1.0, deficit / np.where(can, cap, 1.0)), 0.0)
                x_lt = x_lt + alpha[:, None, None] * slack
            x_lt = np.minimum(x_lt, w_dev[None, :, :])
        elif mode == "C":
            act_row = seen_dev & (q_dev > ACTIVE_EPS)
            ratio = np.zeros((3, 4), dtype=np.float64)
            for mv in range(3):
                if act_row[mv]:
                    ratio[mv, :] = x_dev[mv, :] / q_dev[mv]
            row_slack1 = np.where(act_row, np.maximum(0.0, 1.0 - q_dev), 0.0)
            cur_r = np.einsum("bm,bmk->b", p_lt, x_lt)
            deficit = np.maximum(0.0, float(b_tgt) - cur_r)
            cap1 = p_lt @ row_slack1
            can1 = (cap1 > 1e-15) & (deficit > 1e-15)
            alpha1 = np.where(can1, np.minimum(1.0, deficit / np.where(can1, cap1, 1.0)), 0.0)
            x_lt = x_lt + (alpha1[:, None] * row_slack1[None, :])[:, :, None] * ratio[None, :, :]

            inact_row = ~act_row
            cur_q = np.sum(x_lt, axis=2)
            row_slack2 = np.where(inact_row[None, :], np.maximum(0.0, 1.0 - cur_q), 0.0)
            cur_r = np.einsum("bm,bm->b", p_lt, cur_q)
            deficit = np.maximum(0.0, float(b_tgt) - cur_r)
            cap2 = np.einsum("bm,bm->b", p_lt, row_slack2)
            can2 = (cap2 > 1e-15) & (deficit > 1e-15)
            alpha2 = np.where(can2, np.minimum(1.0, deficit / np.where(can2, cap2, 1.0)), 0.0)
            x_lt = x_lt + (alpha2[:, None] * row_slack2 * 0.25)[:, :, None]
        else:
            raise ValueError(f"Unknown rebalance mode: {mode}")
        x_out[m_lt] = x_lt

    return x_out


def _load_pol(pol_dict, is_cr=False):
    pol = {
        "x": np.asarray(pol_dict["x"], dtype=np.float64),
        "w": np.asarray(pol_dict["w"], dtype=np.float64),
        "K0": np.asarray(pol_dict["K0"], dtype=np.float64),
        "K1": np.asarray(pol_dict["K1"], dtype=np.float64),
    }
    _assert_policy_kernels(pol, is_cr=is_cr)
    return pol


def _precompute_block_terms(c_blk, k0, k1):
    ell0 = np.einsum("ya,ma->ym", L_MAT, k0)
    ell1 = np.einsum("ya,mkba->ymkb", L_MAT, k1)
    ell1_h = ell1[:, :, np.arange(4)[:, None], B_TAB]
    dell_h = ell1_h - ell0[:, :, None, None]
    loss0_blk = np.einsum("wymh,ym->wy", c_blk, ell0)
    dloss_blk = np.einsum("wymh,ymkh->wymk", c_blk, dell_h)

    err0 = 1.0 - k0.T
    err1 = 1.0 - np.moveaxis(k1, -1, 0)
    err1_h = err1[:, :, np.arange(4)[:, None], B_TAB]
    derr_h = err1_h - err0[:, :, None, None]
    derr0_tot_blk = np.einsum("wymh,ym->w", c_blk, err0 - ERR_RAW_MAT)
    derr1_tot_blk = np.einsum("wymh,ymkh->wmk", c_blk, derr_h)
    return loss0_blk, dloss_blk, derr0_tot_blk, derr1_tot_blk


def _frozen_x(x_dev, seen_dev):
    x_frz = x_dev.copy()
    for mv in range(3):
        if not seen_dev[mv]:
            x_frz[mv, :] = 0.0
    return x_frz


def score(state, data):
    arr = _parse_rows(data)
    groups = [int(g) for g in np.sort(np.unique(arr[:, 0])).tolist()]
    raw_x = np.zeros((3, 4), dtype=np.float64)
    raw_k0 = RAW_EYE.copy()
    raw_k1 = np.broadcast_to(RAW_EYE[:, None, None, :], (3, 4, 2, 3)).copy()
    results = []

    for g in groups:
        g_key = str(g)
        if g_key not in state["groups"]:
            raise ValueError(f"Group {g} missing from fitted state")
        gs = state["groups"][g_key]
        sub = arr[arr[:, 0] == g]
        y = sub[:, 1]
        m = sub[:, 2]
        h = sub[:, 3]
        blk = sub[:, 4]
        n_rows = int(sub.shape[0])
        y_eval = [int(v) for v in np.sort(np.unique(y)).tolist()]
        k_eval = len(y_eval)

        seen_dev = np.zeros(3, dtype=bool)
        for mv in gs["M_obs"]:
            seen_dev[int(mv)] = True
        b_star = float(gs["dev_b_star"])
        b_plus5 = 1.0 if abs(b_star - 0.95) <= 1e-12 else min(1.0, b_star + 0.05)
        c_copy_source = str(gs["c_copy_source"])

        pol_c = _load_pol(gs["C"], is_cr=(c_copy_source == "CR_eq"))
        pol_cr5 = _load_pol(gs["CR_plus5"], is_cr=True)
        pol_cr_eq = _load_pol(gs["CR_eq"], is_cr=True)
        pol_cf_eq = _load_pol(gs["CF_eq"], is_cr=False)

        p_eval = np.array([float(np.sum(m == mv)) / float(n_rows) for mv in range(3)], dtype=np.float64)
        p_eval_b = p_eval[None, :]

        x_c_frz = _frozen_x(pol_c["x"], seen_dev)
        x_cr5_frz = _frozen_x(pol_cr5["x"], seen_dev)
        _, w_c_frz, _, _, r_c_frz = _eval_policy_rows(x_c_frz, pol_c["K0"], pol_c["K1"], y, m, h, y_eval)
        _, w_cr5_frz, _, _, r_cr5_frz = _eval_policy_rows(
            x_cr5_frz, pol_cr5["K0"], pol_cr5["K1"], y, m, h, y_eval
        )
        gain_cr5_c_frozen = float(w_cr5_frz - w_c_frz)
        rate_save_frozen = float(r_cr5_frz - r_c_frz)

        x_cr5_eval = _rebalance_batch("CR", pol_cr5["x"], pol_cr5["w"], seen_dev, b_plus5, p_eval_b)[0]
        x_cr_eq_eval = _rebalance_batch("CR", pol_cr_eq["x"], pol_cr_eq["w"], seen_dev, b_star, p_eval_b)[0]
        x_cf_eq_eval = _rebalance_batch("CF", pol_cf_eq["x"], pol_cf_eq["w"], seen_dev, b_star, p_eval_b)[0]
        if c_copy_source == "CR_eq":
            c_rebal_mode = "CR"
            x_c_eval = x_cr_eq_eval.copy()
        elif c_copy_source == "CF_eq":
            c_rebal_mode = "CF"
            x_c_eval = x_cf_eq_eval.copy()
        else:
            c_rebal_mode = "C"
            x_c_eval = _rebalance_batch("C", pol_c["x"], pol_c["w"], seen_dev, b_star, p_eval_b)[0]

        for x_ev, tgt, is_cr_chk, w_ref in (
            (x_c_eval, b_star, c_copy_source == "CR_eq", pol_c["w"]),
            (x_cr5_eval, b_plus5, True, pol_cr5["w"]),
            (x_cr_eq_eval, b_star, True, pol_cr_eq["w"]),
            (x_cf_eq_eval, b_star, False, pol_cf_eq["w"]),
        ):
            if np.any(x_ev < -1e-12) or np.any(np.sum(x_ev, axis=1) > 1.0 + 1e-9):
                raise AssertionError("Rebalanced x out of [0, 1] simplex")
            if is_cr_chk and np.any(x_ev > w_ref + 1e-12):
                raise AssertionError("Rebalanced CR violated x_eval <= w_dev")
            r_ev = float(np.dot(p_eval, np.sum(x_ev, axis=1)))
            if abs(r_ev - tgt) > 1e-9:
                raise AssertionError(f"Rebalanced eval rate mismatch: {r_ev} vs {tgt}")
        if np.any(np.abs(np.sum(x_cf_eq_eval, axis=1) - b_star) > 1e-9):
            raise AssertionError("CF_eq per-m eval budget mismatch")
        if abs(float(np.dot(p_eval, np.sum(x_cr5_eval - x_c_eval, axis=1))) - 0.05) > 1e-9:
            raise AssertionError("Exact 0.05 rebalanced rate saving violated")

        l_c, worst_c, h_c, m_c, _ = _eval_policy_rows(x_c_eval, pol_c["K0"], pol_c["K1"], y, m, h, y_eval)
        _, worst_raw, h_raw, m_raw, _ = _eval_policy_rows(raw_x, raw_k0, raw_k1, y, m, h, y_eval)
        l_cr5, worst_cr5, _, _, _ = _eval_policy_rows(
            x_cr5_eval, pol_cr5["K0"], pol_cr5["K1"], y, m, h, y_eval
        )
        _, worst_cr_eq, _, _, _ = _eval_policy_rows(
            x_cr_eq_eval, pol_cr_eq["K0"], pol_cr_eq["K1"], y, m, h, y_eval
        )
        _, worst_cf_eq, _, _, _ = _eval_policy_rows(
            x_cf_eq_eval, pol_cf_eq["K0"], pol_cf_eq["K1"], y, m, h, y_eval
        )

        gain_cr5_c = float(worst_cr5 - worst_c)
        gain_cr_eq_c = float(worst_cr_eq - worst_c)
        gain_cf_eq_c = float(worst_cf_eq - worst_c)
        mean_err_delta_c = float(m_c - m_raw)
        macro_viol_c = float(max(0.0, h_c - h_raw - 0.01))

        uniq_blks, blk_inv = np.unique(blk, return_inverse=True)
        w_blk = int(uniq_blks.shape[0])
        if w_blk < 2:
            gain_cr5_c_lo = gain_cr5_c
            gain_cr5_c_hi = gain_cr5_c
            mean_err_delta_hi = mean_err_delta_c
        else:
            flat_idx = ((blk_inv * 3 + y) * 3 + m) * 5 + h
            c_blk = np.bincount(flat_idx, minlength=w_blk * 45).reshape(w_blk, 3, 3, 5).astype(np.float64)
            n_blk = np.sum(c_blk, axis=(1, 2, 3))
            ny_blk = np.sum(c_blk, axis=(2, 3))
            nm_blk = np.sum(c_blk, axis=(1, 3))

            loss0_c, dloss_c, derr0_c, derr1_c = _precompute_block_terms(c_blk, pol_c["K0"], pol_c["K1"])
            loss0_cr5, dloss_cr5, _, _ = _precompute_block_terms(c_blk, pol_cr5["K0"], pol_cr5["K1"])

            ones_w = np.ones((1, w_blk), dtype=np.float64)
            chk_ny = ones_w @ ny_blk
            chk_lc = ((ones_w @ loss0_c) + np.einsum("bymk,bmk->by", (ones_w @ dloss_c.reshape(w_blk, 36)).reshape(1, 3, 3, 4), x_c_eval[None, :, :]))[0, y_eval] / chk_ny[0, y_eval]
            chk_lcr5 = ((ones_w @ loss0_cr5) + np.einsum("bymk,bmk->by", (ones_w @ dloss_cr5.reshape(w_blk, 36)).reshape(1, 3, 3, 4), x_cr5_eval[None, :, :]))[0, y_eval] / chk_ny[0, y_eval]
            chk_dm = float(((ones_w @ derr0_c)[0] + np.sum((ones_w @ derr1_c.reshape(w_blk, 12)).reshape(3, 4) * x_c_eval)) / (ones_w @ n_blk)[0])
            if np.max(np.abs(chk_lc - l_c)) > 1e-11 or np.max(np.abs(chk_lcr5 - l_cr5)) > 1e-11 or abs(chk_dm - mean_err_delta_c) > 1e-11:
                raise AssertionError("Block aggregation mismatched row-wise Rao-Blackwellized evaluation")

            l_blk = 4 if w_blk >= 8 else 1
            n_segs = (w_blk + l_blk - 1) // l_blk
            rng = np.random.default_rng(100003 + int(g))
            starts = rng.integers(0, w_blk, size=(N_BOOT, n_segs), dtype=np.int64)
            offsets = np.arange(l_blk, dtype=np.int64)
            draw_idx = ((starts[:, :, None] + offsets[None, None, :]) % w_blk).reshape(N_BOOT, n_segs * l_blk)[:, :w_blk]
            wt_flat = (draw_idx + np.arange(N_BOOT, dtype=np.int64)[:, None] * w_blk).ravel()
            wt = np.bincount(wt_flat, minlength=N_BOOT * w_blk).reshape(N_BOOT, w_blk).astype(np.float64)

            ny_boot = wt @ ny_blk
            valid = np.all(ny_boot[:, y_eval] > 0.0, axis=1)
            n_val = int(np.sum(valid))
            if n_val < 2:
                gain_cr5_c_lo = gain_cr5_c
                gain_cr5_c_hi = gain_cr5_c
                mean_err_delta_hi = mean_err_delta_c
            else:
                wt_v = wt[valid]
                ny_v = ny_boot[valid][:, y_eval]
                n_tot_v = wt_v @ n_blk
                nm_v = wt_v @ nm_blk
                p_boot = nm_v / n_tot_v[:, None]

                x_cr5_b = _rebalance_batch("CR", pol_cr5["x"], pol_cr5["w"], seen_dev, b_plus5, p_boot)
                x_c_b = _rebalance_batch(c_rebal_mode, pol_c["x"], pol_c["w"], seen_dev, b_star, p_boot)

                dl_cr5_b = (wt_v @ dloss_cr5.reshape(w_blk, 36)).reshape(n_val, 3, 3, 4)
                l_cr5_b = ((wt_v @ loss0_cr5) + np.einsum("bymk,bmk->by", dl_cr5_b, x_cr5_b))[:, y_eval] / ny_v

                dl_c_b = (wt_v @ dloss_c.reshape(w_blk, 36)).reshape(n_val, 3, 3, 4)
                l_c_b = ((wt_v @ loss0_c) + np.einsum("bymk,bmk->by", dl_c_b, x_c_b))[:, y_eval] / ny_v

                de1_c_b = (wt_v @ derr1_c.reshape(w_blk, 12)).reshape(n_val, 3, 4)
                dm_b = ((wt_v @ derr0_c) + np.einsum("bmk,bmk->b", de1_c_b, x_c_b)) / n_tot_v

                hat_d = l_cr5[:, None] - l_c[None, :]
                boot_d = l_cr5_b[:, :, None] - l_c_b[:, None, :]
                hat_vec = np.concatenate([hat_d.ravel(), np.array([mean_err_delta_c], dtype=np.float64)])
                boot_vec = np.concatenate([boot_d.reshape(n_val, k_eval * k_eval), dm_b[:, None]], axis=1)
                sd = np.std(boot_vec, axis=0, ddof=1)
                active = sd > 1e-12
                half = np.zeros_like(sd)
                if np.any(active):
                    z_sup = np.max(np.abs(boot_vec[:, active] - hat_vec[None, active]) / sd[None, active], axis=1)
                    q95 = float(np.quantile(z_sup, 0.95))
                    half[active] = q95 * sd[active]
                c_mat = half[:-1].reshape(k_eval, k_eval)
                c_dm = float(half[-1])
                gain_cr5_c_lo = float(np.max(np.min(hat_d - c_mat, axis=1)))
                gain_cr5_c_hi = float(np.max(np.min(hat_d + c_mat, axis=1)))
                mean_err_delta_hi = float(mean_err_delta_c + c_dm)

        row_out = {
            "group": int(g),
            "dev_b_star": float(b_star),
            "dev_max_gap_5pp": float(gs["dev_max_gap_5pp"]),
            "dev_max_saving": float(gs["dev_max_saving"]),
            "dev_gap_eq": float(gs["dev_gap_eq"]),
            "worst_c": float(worst_c),
            "worst_raw": float(worst_raw),
            "gain_cr5_c": float(gain_cr5_c),
            "gain_cr5_c_lo": float(gain_cr5_c_lo),
            "gain_cr5_c_hi": float(gain_cr5_c_hi),
            "gain_cr_eq_c": float(gain_cr_eq_c),
            "gain_cf_eq_c": float(gain_cf_eq_c),
            "gain_cr5_c_frozen": float(gain_cr5_c_frozen),
            "mean_err_delta_c": float(mean_err_delta_c),
            "mean_err_delta_hi": float(mean_err_delta_hi),
            "macro_viol_c": float(macro_viol_c),
            "rate_save_frozen": float(rate_save_frozen),
        }
        expected_keys = {"group"} | set(METRIC_KEYS)
        if set(row_out.keys()) != expected_keys:
            raise AssertionError("Output keys mismatch specification")
        for k in METRIC_KEYS:
            if not isinstance(row_out[k], float) or not math.isfinite(row_out[k]):
                raise AssertionError(f"Non-finite metric {k}")
        results.append(row_out)

    return results
