import math
import numpy as np
from scipy.optimize import linprog

M, Y, K, B = 3, 3, 4, 2
MK, MY, MKBY = M * K, M * Y, M * K * B * Y
S_MK, S_MY, S_MKBY = (M, K), (M, Y), (M, K, B, Y)
BUDGETS = (("25", 0.25), ("50", 0.5))

MEAN_SLACK = 0.01
S2_TOL = 1e-7
C1_TOL = COPY_TOL = FEAS_TOL = 1e-6
MASS_TOL = TIE_TOL = 1e-9
ACT_TOL = 1e-8
NEST_TOL = 2e-6

X0, U0, V0, BASE = 0, MK, MK + MY, MK + MY + MKBY
WM0, WM1 = BASE, BASE + MK
WCR0, WCR1 = WM1, WM1 + MKBY

EXPECTED_KEYS = (
    "group",
    "gain_cr_25", "gain_l_25", "gain_a_25", "worst_c_25",
    "mean_delta_25", "dev_gain_cr_25", "dev_gain_l_25", "copy_cr_25",
    "gain_cr_50", "gain_l_50", "gain_a_50", "worst_c_50",
    "mean_delta_50", "dev_gain_cr_50", "dev_gain_l_50", "copy_cr_50",
)


def _v(arr, off, shp):
    n = 1
    for d in shp:
        n *= d
    return arr[off : off + n].reshape(shp)


def _to_int(val):
    if isinstance(val, (bool, np.bool_)):
        raise ValueError("Bool not valid int")
    if isinstance(val, (int, np.integer)):
        return int(val)
    f = float(val)
    if not math.isfinite(f) or f != math.floor(f):
        raise ValueError(f"Non-int: {val}")
    return int(f)


def _extract_rows(data):
    if isinstance(data, np.ndarray) and data.ndim == 2 and data.dtype != object:
        if data.shape[0] == 0 or data.shape[1] < 4:
            raise ValueError("Need >=1 row and >=4 cols")
        sub = data[:, :4]
        if np.issubdtype(sub.dtype, np.floating):
            if not np.all(np.isfinite(sub)) or not np.all(sub == np.floor(sub)):
                raise ValueError("Cols 0..3 must be finite ints")
        arr = sub.astype(np.int64, copy=False)
    else:
        rows = []
        for r in data:
            if len(r) < 4:
                raise ValueError("Row needs >=4 cols")
            rows.append([_to_int(r[i]) for i in range(4)])
        if not rows:
            raise ValueError("Empty input data")
        arr = np.asarray(rows, dtype=np.int64)
    g, y, m, h = arr[:, 0], arr[:, 1], arr[:, 2], arr[:, 3]
    if int(y.min()) < 0 or int(y.max()) >= Y:
        raise ValueError("y must be in 0..2")
    if int(m.min()) < 0 or int(m.max()) >= M:
        raise ValueError("m must be in 0..2")
    if int(h.min()) < 0 or int(h.max()) > K:
        raise ValueError("h must be in 0..4")
    return g, y, m, h


def _group_stats(y, m, h):
    n = int(y.shape[0])
    if n <= 0:
        raise ValueError("Empty group")
    n_y = np.bincount(y, minlength=Y).astype(np.int64)
    n_m = np.bincount(m, minlength=M).astype(np.int64)
    p_m = n_m.astype(np.float64) / float(n)
    present_y = [i for i in range(Y) if int(n_y[i]) > 0]
    c_my = np.bincount(m * Y + y, minlength=MY).reshape(S_MY).astype(np.float64)
    c_mkby = np.zeros(S_MKBY, dtype=np.float64)
    for k in range(K):
        b = (h >= (k + 1)).astype(np.int64)
        idx = (m * B + b) * Y + y
        c_mkby[:, k] = np.bincount(idx, minlength=M * B * Y).reshape(M, B, Y)
    raw_err = 1.0 - float(np.trace(c_my)) / float(n)
    return {
        "n": n, "n_y": n_y, "n_m": n_m, "p_m": p_m, "present_y": present_y,
        "c_my": c_my, "c_mkby": c_mkby, "raw_err": raw_err,
        "mean_cap": raw_err + MEAN_SLACK,
    }


def _solve_lp(c, a_ub, b_ub, a_eq, b_eq, bounds):
    opts = {"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9}
    for o in (opts, None):
        res = linprog(c, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs", options=o)
        if res.success and res.status == 0 and res.x is not None and np.all(np.isfinite(res.x)):
            return res
    raise RuntimeError(f"LP failed ({res.status}): {res.message}")


def _eval_masses(stats, u_mat, v_mat):
    c_my, c_mkby, n_y, n = stats["c_my"], stats["c_mkby"], stats["n_y"], float(stats["n"])
    worst, w_err = -1.0, 0.0
    for y in stats["present_y"]:
        corr_y = float(np.sum(c_my[:, y] * u_mat[:, y]) + np.sum(c_mkby[:, :, :, y] * v_mat[:, :, :, y])) / float(n_y[y])
        ey = 1.0 - corr_y
        if ey < -1e-6 or ey > 1.0 + 1e-6:
            raise AssertionError(f"Class err out of [0,1]: {ey}")
        ey = min(1.0, max(0.0, ey))
        worst = max(worst, ey)
        w_err += (float(n_y[y]) / n) * ey
    mean_err = 1.0 - float(np.sum(c_my * u_mat) + np.sum(c_mkby * v_mat)) / n
    if mean_err < -1e-6 or mean_err > 1.0 + 1e-6:
        raise AssertionError(f"Mean err out of [0,1]: {mean_err}")
    mean_err = min(1.0, max(0.0, mean_err))
    if abs(mean_err - w_err) > 1e-7:
        raise AssertionError("Mean/class err mismatch")
    return worst, mean_err


def _fix_w_absent(lb, ub, m, w0, cw0):
    _v(lb, w0, S_MK)[m] = _v(ub, w0, S_MK)[m] = 1.0 / K
    _v(ub, cw0, S_MKBY)[m] = 0.0
    _v(lb, cw0, S_MKBY)[m, :, :, m] = _v(ub, cw0, S_MKBY)[m, :, :, m] = 1.0 / K


def _append_branch_eq(eq_r, eq_b, nv, x0, v0):
    for m in range(M):
        for k in range(K):
            for b in range(B):
                r = np.zeros(nv, dtype=np.float64)
                _v(r, v0, S_MKBY)[m, k, b] = 1.0
                _v(r, x0, S_MK)[m, k] = -1.0
                eq_r.append(r)
                eq_b.append(0.0)


def _append_w_eq(eq_r, eq_b, nv, w0, cw0):
    for m in range(M):
        r = np.zeros(nv, dtype=np.float64)
        _v(r, w0, S_MK)[m] = 1.0
        eq_r.append(r)
        eq_b.append(1.0)
    _append_branch_eq(eq_r, eq_b, nv, w0, cw0)


def _solve_c1(stats):
    n_dec = MK + MKBY
    nv = n_dec + 1
    lb, ub = np.zeros(nv, dtype=np.float64), np.ones(nv, dtype=np.float64)
    for m in range(M):
        if int(stats["n_m"][m]) == 0:
            _fix_w_absent(lb, ub, m, 0, MK)
    eq_r, eq_b, ub_r, ub_b = [], [], [], []
    _append_w_eq(eq_r, eq_b, nv, 0, MK)
    mr = np.zeros(nv, dtype=np.float64)
    mr[MK:n_dec] = (-stats["c_mkby"] / float(stats["n"])).ravel()
    ub_r.append(mr)
    ub_b.append(stats["mean_cap"] - 1.0)
    for y in stats["present_y"]:
        r = np.zeros(nv, dtype=np.float64)
        _v(r, MK, S_MKBY)[:, :, :, y] = -stats["c_mkby"][:, :, :, y] / float(stats["n_y"][y])
        r[n_dec] = -1.0
        ub_r.append(r)
        ub_b.append(-1.0)
    c_obj = np.zeros(nv, dtype=np.float64)
    c_obj[n_dec] = 1.0
    res = _solve_lp(c_obj, np.vstack(ub_r), np.asarray(ub_b, dtype=np.float64), np.vstack(eq_r), np.asarray(eq_b, dtype=np.float64), list(zip(lb.tolist(), ub.tolist())))
    ww, mw = _eval_masses(stats, np.zeros(S_MY), _v(res.x, MK, S_MKBY))
    if abs(ww - float(res.fun)) > FEAS_TOL or mw > stats["mean_cap"] + FEAS_TOL:
        raise AssertionError("C1 feasibility failed")
    return float(res.fun)


def _rebalance_x(x, cap, p_m, budget):
    x_in = np.asarray(x, dtype=np.float64)
    cap_in = np.asarray(cap, dtype=np.float64)
    q = x_in.sum(axis=1)
    r = float(np.dot(p_m, q))
    if abs(r - budget) <= 1e-15:
        return x_in.copy()
    if r > budget:
        return x_in * (budget / r)
    scale = (budget - r) / (1.0 - r)
    x_out = x_in.copy()
    for m in range(M):
        delta = (1.0 - float(q[m])) * scale
        if delta <= 0.0:
            continue
        unused = np.maximum(0.0, cap_in[m] - x_in[m])
        act = x_in[m] > ACT_TOL
        u_act = float(unused[act].sum())
        d_act = min(delta, u_act)
        if u_act > 0.0 and d_act > 0.0:
            x_out[m, act] += d_act * (unused[act] / u_act)
        rem = delta - d_act
        if rem > 0.0:
            oth = ~act
            u_oth = float(unused[oth].sum())
            if rem > u_oth + 1e-9:
                raise AssertionError("Insufficient capacity in rebalance")
            if u_oth > 0.0:
                x_out[m, oth] += min(1.0, rem / u_oth) * unused[oth]
    return x_out


def _validate_policy(x, cap, dec_u, dec_v, p_m, budget):
    if x.shape != S_MK or cap.shape != S_MK:
        raise AssertionError("Bad x/cap shape")
    if dec_u.shape != S_MY or dec_v.shape != S_MKBY:
        raise AssertionError("Bad decoder shape")
    if float(x.min()) < -1e-9 or float((x - cap).max()) > 1e-9:
        raise AssertionError("Capacity violated")
    q = x.sum(axis=1)
    if float(q.max()) > 1.0 + 1e-9 or abs(float(np.dot(p_m, q)) - budget) > 1e-8:
        raise AssertionError("Budget/row mass violated")
    if float(dec_u.min()) < -1e-12 or float(np.max(np.abs(dec_u.sum(axis=1) - 1.0))) > 1e-9:
        raise AssertionError("Bad dec_u")
    if float(dec_v.min()) < -1e-12 or float(np.max(np.abs(dec_v.sum(axis=3) - 1.0))) > 1e-9:
        raise AssertionError("Bad dec_v")


def _eval_frozen(pol, stats, budget):
    x = np.asarray(pol["x"], dtype=np.float64)
    cap = np.asarray(pol["cap"], dtype=np.float64)
    du = np.asarray(pol["dec_u"], dtype=np.float64)
    dv = np.asarray(pol["dec_v"], dtype=np.float64)
    if float(cap.min()) < -1e-12 or float(cap.sum(axis=1).min()) < 1.0 - 1e-9:
        raise AssertionError("Bad frozen cap")
    xr = _rebalance_x(x, cap, stats["p_m"], budget)
    _validate_policy(xr, cap, du, dv, stats["p_m"], budget)
    xr = np.clip(xr, 0.0, cap)
    qr = np.clip(xr.sum(axis=1), 0.0, 1.0)
    return _eval_masses(stats, (1.0 - qr)[:, None] * du, xr[:, :, None, None] * dv)


def _freeze_policy(stats, budget, mode, x_raw, u_raw, v_raw, cap_raw, k_fixed=None):
    if mode == "C":
        cap = np.ones(S_MK, dtype=np.float64)
    elif mode == "A":
        cap = np.zeros(S_MK, dtype=np.float64)
        cap[:, k_fixed - 1] = 1.0
    elif mode == "L":
        w = np.maximum(cap_raw[0], 0.0)
        ws = float(w.sum())
        if ws <= 0.0:
            raise AssertionError("Zero L cap sum")
        cap = np.tile(w / ws, (M, 1))
    elif mode == "CR":
        cap = np.maximum(cap_raw, 0.0)
        for m in range(M):
            if int(stats["n_m"][m]) == 0:
                cap[m] = 1.0 / K
            else:
                ws = float(cap[m].sum())
                if ws <= 0.0:
                    raise AssertionError("Zero CR cap sum")
                cap[m] = cap[m] / ws
    else:
        raise ValueError(f"Unknown mode: {mode}")
    x = np.maximum(x_raw, 0.0)
    if mode == "A":
        for k in range(K):
            if k != k_fixed - 1:
                x[:, k] = 0.0
    for m in range(M):
        if int(stats["n_m"][m]) == 0:
            x[m] = 0.0
    x = np.minimum(x, cap)
    q = x.sum(axis=1)
    for m in range(M):
        if float(q[m]) > 1.0:
            x[m] = x[m] / float(q[m])
    x = np.clip(_rebalance_x(x, cap, stats["p_m"], budget), 0.0, cap)
    du = np.zeros(S_MY, dtype=np.float64)
    for m in range(M):
        uv = np.maximum(u_raw[m], 0.0)
        us = float(uv.sum())
        if int(stats["n_m"][m]) > 0 and us > MASS_TOL:
            du[m] = uv / us
        else:
            du[m, m] = 1.0
    dv = np.zeros(S_MKBY, dtype=np.float64)
    for m in range(M):
        for k in range(K):
            xm = float(x_raw[m, k])
            for b in range(B):
                vv = np.maximum(v_raw[m, k, b], 0.0)
                vs = float(vv.sum())
                if float(stats["c_mkby"][m, k, b].sum()) > 0.0 and xm > MASS_TOL and vs > MASS_TOL:
                    dv[m, k, b] = vv / vs
                else:
                    dv[m, k, b, m] = 1.0
    _validate_policy(x, cap, du, dv, stats["p_m"], budget)
    return {"x": x.tolist(), "cap": cap.tolist(), "dec_u": du.tolist(), "dec_v": dv.tolist()}


def _copy_policy(pol):
    return {k: np.asarray(v, dtype=np.float64).tolist() for k, v in pol.items()}


def _solve_policy_lp(stats, budget, mode, k_fixed=None, c1_worst=None):
    if mode in ("C", "A"):
        n_dec = BASE
    elif mode == "L":
        n_dec = BASE + K
    elif mode == "CR":
        n_dec = WCR1
    else:
        raise ValueError(f"Unknown mode: {mode}")
    lb, ub = np.zeros(n_dec, dtype=np.float64), np.ones(n_dec, dtype=np.float64)
    for m in range(M):
        if int(stats["n_m"][m]) == 0:
            _v(ub, X0, S_MK)[m] = 0.0
            _v(ub, V0, S_MKBY)[m] = 0.0
            _v(ub, U0, S_MY)[m] = 0.0
            _v(lb, U0, S_MY)[m, m] = _v(ub, U0, S_MY)[m, m] = 1.0
            if mode == "CR":
                _fix_w_absent(lb, ub, m, WM0, WCR0)
    if mode == "A":
        for k in range(K):
            if k != k_fixed - 1:
                _v(ub, X0, S_MK)[:, k] = 0.0
                _v(ub, V0, S_MKBY)[:, k] = 0.0
    eq_r, eq_b, ub_r, ub_b = [], [], [], []
    for m in range(M):
        r = np.zeros(n_dec, dtype=np.float64)
        _v(r, X0, S_MK)[m] = 1.0
        _v(r, U0, S_MY)[m] = 1.0
        eq_r.append(r)
        eq_b.append(1.0)
    br = np.zeros(n_dec, dtype=np.float64)
    _v(br, X0, S_MK)[:, :] = stats["p_m"][:, None]
    eq_r.append(br)
    eq_b.append(budget)
    _append_branch_eq(eq_r, eq_b, n_dec, X0, V0)
    if mode == "L":
        r = np.zeros(n_dec, dtype=np.float64)
        r[BASE : BASE + K] = 1.0
        eq_r.append(r)
        eq_b.append(1.0)
    elif mode == "CR":
        _append_w_eq(eq_r, eq_b, n_dec, WM0, WCR0)
    n_f = float(stats["n"])
    mean_coef = np.zeros(n_dec, dtype=np.float64)
    mean_coef[U0:V0] = (-stats["c_my"] / n_f).ravel()
    mean_coef[V0:BASE] = (-stats["c_mkby"] / n_f).ravel()
    ub_r.append(mean_coef)
    ub_b.append(stats["mean_cap"] - 1.0)
    if mode == "L":
        for m in range(M):
            for k in range(K):
                r = np.zeros(n_dec, dtype=np.float64)
                _v(r, X0, S_MK)[m, k] = 1.0
                r[BASE + k] = -1.0
                ub_r.append(r)
                ub_b.append(0.0)
    elif mode == "CR":
        for m in range(M):
            for k in range(K):
                r = np.zeros(n_dec, dtype=np.float64)
                _v(r, X0, S_MK)[m, k] = 1.0
                _v(r, WM0, S_MK)[m, k] = -1.0
                ub_r.append(r)
                ub_b.append(0.0)
        for y in stats["present_y"]:
            r = np.zeros(n_dec, dtype=np.float64)
            _v(r, WCR0, S_MKBY)[:, :, :, y] = -stats["c_mkby"][:, :, :, y] / float(stats["n_y"][y])
            ub_r.append(r)
            ub_b.append((c1_worst + C1_TOL) - 1.0)
        wm = np.zeros(n_dec, dtype=np.float64)
        wm[WCR0:WCR1] = (-stats["c_mkby"] / n_f).ravel()
        ub_r.append(wm)
        ub_b.append(stats["mean_cap"] - 1.0)
    cls_coefs = []
    for y in stats["present_y"]:
        r = np.zeros(n_dec, dtype=np.float64)
        ny_f = float(stats["n_y"][y])
        _v(r, U0, S_MY)[:, y] = -stats["c_my"][:, y] / ny_f
        _v(r, V0, S_MKBY)[:, :, :, y] = -stats["c_mkby"][:, :, :, y] / ny_f
        cls_coefs.append(r)
    a_eq = np.vstack(eq_r)
    b_eq = np.asarray(eq_b, dtype=np.float64)
    a_ub = np.vstack(ub_r)
    b_ub = np.asarray(ub_b, dtype=np.float64)
    cls_m = np.vstack(cls_coefs)
    nc = len(cls_coefs)
    bnds = list(zip(lb.tolist(), ub.tolist()))
    a_eq_1 = np.hstack([a_eq, np.zeros((a_eq.shape[0], 1), dtype=np.float64)])
    a_ub_1 = np.vstack([
        np.hstack([a_ub, np.zeros((a_ub.shape[0], 1), dtype=np.float64)]),
        np.hstack([cls_m, -np.ones((nc, 1), dtype=np.float64)]),
    ])
    b_ub_1 = np.concatenate([b_ub, -np.ones(nc, dtype=np.float64)])
    c1_obj = np.zeros(n_dec + 1, dtype=np.float64)
    c1_obj[n_dec] = 1.0
    res1 = _solve_lp(c1_obj, a_ub_1, b_ub_1, a_eq_1, b_eq, bnds + [(0.0, 1.0)])
    t1 = float(res1.fun)
    w1, m1 = _eval_masses(stats, _v(res1.x, U0, S_MY), _v(res1.x, V0, S_MKBY))
    if abs(w1 - t1) > FEAS_TOL or m1 > stats["mean_cap"] + FEAS_TOL:
        raise AssertionError(f"S1 feas failed: {mode}")
    a_ub_2 = np.vstack([a_ub, cls_m])
    b_ub_2 = np.concatenate([b_ub, np.full(nc, (t1 + S2_TOL) - 1.0, dtype=np.float64)])
    try:
        res2 = _solve_lp(mean_coef, a_ub_2, b_ub_2, a_eq, b_eq, bnds)
    except RuntimeError:
        b_ub_2 = np.concatenate([b_ub, np.full(nc, (max(t1, w1) + S2_TOL) - 1.0, dtype=np.float64)])
        res2 = _solve_lp(mean_coef, a_ub_2, b_ub_2, a_eq, b_eq, bnds)
    sol = res2.x
    x_raw, u_raw, v_raw = _v(sol, X0, S_MK), _v(sol, U0, S_MY), _v(sol, V0, S_MKBY)
    w2, m2 = _eval_masses(stats, u_raw, v_raw)
    if w2 > t1 + S2_TOL + FEAS_TOL or m2 > stats["mean_cap"] + FEAS_TOL:
        raise AssertionError(f"S2 obj failed: {mode}")
    q_raw = x_raw.sum(axis=1)
    if float(x_raw.min()) < -FEAS_TOL or float(q_raw.max()) > 1.0 + FEAS_TOL or abs(float(np.dot(stats["p_m"], q_raw)) - budget) > FEAS_TOL:
        raise AssertionError(f"S2 budget/mass failed: {mode}")
    if mode == "C":
        cap_raw = np.ones(S_MK, dtype=np.float64)
    elif mode == "A":
        cap_raw = np.zeros(S_MK, dtype=np.float64)
        cap_raw[:, k_fixed - 1] = 1.0
    elif mode == "L":
        w_l = sol[BASE : BASE + K]
        if float(w_l.min()) < -FEAS_TOL or abs(float(w_l.sum()) - 1.0) > FEAS_TOL or float((x_raw - w_l[None, :]).max()) > FEAS_TOL:
            raise AssertionError("L cap violated")
        cap_raw = np.tile(w_l, (M, 1))
    else:
        w_cr, big_w = _v(sol, WM0, S_MK), _v(sol, WCR0, S_MKBY)
        w_big, m_big = _eval_masses(stats, np.zeros(S_MY), big_w)
        if (
            float(w_cr.min()) < -FEAS_TOL
            or float(np.max(np.abs(w_cr.sum(axis=1) - 1.0))) > FEAS_TOL
            or float((x_raw - w_cr).max()) > FEAS_TOL
            or w_big > c1_worst + C1_TOL + FEAS_TOL
            or m_big > stats["mean_cap"] + FEAS_TOL
        ):
            raise AssertionError("CR/C1 constraints violated")
        cap_raw = w_cr
    pol = _freeze_policy(stats, budget, mode, x_raw, u_raw, v_raw, cap_raw, k_fixed)
    fw, fm = _eval_frozen(pol, stats, budget)
    if abs(fw - w2) > FEAS_TOL or abs(fm - m2) > FEAS_TOL:
        raise AssertionError(f"Frozen dev diverged: {mode}")
    return pol, t1, fw, fm


def _fit_group(stats):
    c1_worst = _solve_c1(stats)
    by_budget, raw_worsts = {}, {}
    for tag, budget in BUDGETS:
        res_c = _solve_policy_lp(stats, budget, "C")
        res_cr = _solve_policy_lp(stats, budget, "CR", c1_worst=c1_worst)
        res_l = _solve_policy_lp(stats, budget, "L")
        best_a_k, best_a_res = None, None
        for kv in range(1, K + 1):
            cand = _solve_policy_lp(stats, budget, "A", k_fixed=kv)
            if (
                best_a_res is None
                or cand[1] < best_a_res[1] - TIE_TOL
                or (abs(cand[1] - best_a_res[1]) <= TIE_TOL and cand[3] < best_a_res[3] - TIE_TOL)
            ):
                best_a_k, best_a_res = kv, cand
        c_pol, _, c_w, c_m = res_c
        cr_pol, _, cr_w, cr_m = res_cr
        l_pol, _, l_w, l_m = res_l
        a_pol, _, a_w, a_m = best_a_res
        if c1_worst > c_w + NEST_TOL or c1_worst > cr_w + NEST_TOL:
            raise AssertionError(f"C1 nesting violated at B={budget}")
        if c_w > cr_w + NEST_TOL or c_w > l_w + NEST_TOL or l_w > a_w + NEST_TOL:
            raise AssertionError(f"Budget nesting violated at B={budget}")
        raw_worsts[tag] = {"C": c_w, "CR": cr_w, "L": l_w, "A": a_w}
        copy_src, fc_pol, fc_w, fc_m = "C", c_pol, c_w, c_m
        for src, pol, sw, sm in (("CR", cr_pol, cr_w, cr_m), ("L", l_pol, l_w, l_m), ("A", a_pol, a_w, a_m)):
            if sw <= c_w + COPY_TOL and sm <= c_m + COPY_TOL:
                copy_src, fc_pol, fc_w, fc_m = src, _copy_policy(pol), sw, sm
                break
        by_budget[tag] = {
            "budget": float(budget),
            "policies": {"C": fc_pol, "CR": cr_pol, "L": l_pol, "A": a_pol},
            "selected_k_a": int(best_a_k),
            "copy_source": copy_src,
            "copy_cr": 1 if copy_src == "CR" else 0,
            "copy_l": 1 if copy_src == "L" else 0,
            "copy_a": 1 if copy_src == "A" else 0,
            "dev_worst": {"C": float(fc_w), "CR": float(cr_w), "L": float(l_w), "A": float(a_w)},
            "dev_mean": {"C": float(fc_m), "CR": float(cr_m), "L": float(l_m), "A": float(a_m)},
            "dev_gain_cr": float(cr_w - fc_w),
            "dev_gain_l": float(l_w - fc_w),
        }
    for name in ("C", "CR", "L", "A"):
        if raw_worsts["50"][name] > raw_worsts["25"][name] + NEST_TOL:
            raise AssertionError(f"Cross-budget nesting violated: {name}")
    return {
        "c1_worst": float(c1_worst),
        "dev_raw_err": float(stats["raw_err"]),
        "dev_n": int(stats["n"]),
        "dev_present_y": [int(y) for y in stats["present_y"]],
        "by_budget": by_budget,
    }


def _assert_plain_json(obj):
    t = type(obj)
    if t in (type(None), bool, int, str):
        return
    if t is float:
        if not math.isfinite(obj):
            raise AssertionError("Non-finite float")
        return
    if t is list:
        for x in obj:
            _assert_plain_json(x)
        return
    if t is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise AssertionError("Non-str key")
            _assert_plain_json(v)
        return
    raise AssertionError(f"Non-JSON type: {t.__name__}")


def fit(data, seed):
    seed_int = _to_int(seed)
    g, y, m, h = _extract_rows(data)
    groups = sorted(int(v) for v in np.unique(g))
    fitted = {str(gid): _fit_group(_group_stats(y[g == gid], m[g == gid], h[g == gid])) for gid in groups}
    state = {"seed": seed_int, "budgets": [float(b) for _, b in BUDGETS], "groups": fitted}
    _assert_plain_json(state)
    return state


def score(state, data):
    g, y, m, h = _extract_rows(data)
    groups = sorted(int(v) for v in np.unique(g))
    fitted = state["groups"]
    results = []
    for gid in groups:
        gkey = str(gid)
        if gkey not in fitted:
            raise KeyError(f"Missing group {gid}")
        gstate = fitted[gkey]
        mask = g == gid
        stats = _group_stats(y[mask], m[mask], h[mask])
        row = {"group": int(gid)}
        for tag, budget in BUDGETS:
            bs = gstate["by_budget"][tag]
            ev = {nm: _eval_frozen(bs["policies"][nm], stats, budget) for nm in ("C", "CR", "L", "A")}
            cs = bs["copy_source"]
            if cs in ("CR", "L", "A"):
                if abs(ev["C"][0] - ev[cs][0]) > 1e-12 or abs(ev["C"][1] - ev[cs][1]) > 1e-12:
                    raise AssertionError(f"Copied policy diverged from {cs} at B={budget}")
            row[f"gain_cr_{tag}"] = float(ev["CR"][0] - ev["C"][0])
            row[f"gain_l_{tag}"] = float(ev["L"][0] - ev["C"][0])
            row[f"gain_a_{tag}"] = float(ev["A"][0] - ev["C"][0])
            row[f"worst_c_{tag}"] = float(ev["C"][0])
            row[f"mean_delta_{tag}"] = float(ev["C"][1] - stats["raw_err"])
            row[f"dev_gain_cr_{tag}"] = float(bs["dev_gain_cr"])
            row[f"dev_gain_l_{tag}"] = float(bs["dev_gain_l"])
            row[f"copy_cr_{tag}"] = float(bs["copy_cr"])
        if tuple(row.keys()) != EXPECTED_KEYS:
            raise AssertionError("Output keys mismatch")
        for k, v in row.items():
            if k == "group":
                if type(v) is not int:
                    raise AssertionError("group must be int")
            elif type(v) is not float or not math.isfinite(v):
                raise AssertionError(f"Metric {k} must be finite float")
        results.append(row)
    return results
