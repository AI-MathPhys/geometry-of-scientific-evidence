import json
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

BUDGETS = (0.125, 0.375)
BUDGET_KEYS = {0.125: "0.125", 0.375: "0.375"}
ALL_MASKS = tuple(range(1, 32))
EPS_TOL = 1e-7
EPS_TIE = 1e-6
EPS_D = 1e-5
MAX_STATE_BYTES = 4_000_000

METRIC_KEYS = (
    "gain_l_c_375",
    "gain_a_c_375",
    "gain_ar_c_375",
    "gain_l_c_125",
    "worst_c_375",
    "worst_raw",
    "macro_delta_c_375",
    "macro_delta_c_125",
    "macro_delta_l_375",
    "dev_d_125",
    "dev_d_375",
    "dev_cross",
    "dev_gap_l_c_375",
    "dev_min_p",
    "dev_delta_cal",
    "se_gain_l_c_375",
)

B_MASK = np.zeros((32, 6), dtype=np.int8)
for _u in range(1, 32):
    for _h in range(5):
        B_MASK[_u, _h] = (_u >> _h) & 1
B_MASK_1_31 = B_MASK[1:, :].astype(np.int64)


def _as_rows(data):
    arr = np.asarray(data, dtype=np.int64)
    if arr.ndim != 2 or arr.shape[1] != 4 or arr.shape[0] == 0:
        raise ValueError("Expected non-empty 2D data with 4 integer columns [group, y, m, h].")
    return arr


def _compute_m_dist(m_arr):
    m_vals, counts = np.unique(m_arr, return_counts=True)
    p_vals = counts.astype(np.float64) / float(len(m_arr))
    return m_vals.astype(np.int64), p_vals


def _compute_group_stats(y_arr, m_arr, h_arr):
    y_classes = np.unique(y_arr).astype(np.int64)
    m_obs = np.unique(m_arr).astype(np.int64)
    k_cls = int(len(y_classes))
    m_cnt = int(len(m_obs))

    y_idx = np.searchsorted(y_classes, y_arr)
    m_idx = np.searchsorted(m_obs, m_arr)
    h_bin = np.where((h_arr >= 0) & (h_arr <= 4), h_arr, 5)

    c_ymh = np.zeros((k_cls, m_cnt, 6), dtype=np.int64)
    np.add.at(c_ymh, (y_idx, m_idx, h_bin), 1)

    c_ym = c_ymh.sum(axis=2)
    n_y = c_ym.sum(axis=1)
    p_dev = c_ym.sum(axis=0).astype(np.float64) / float(len(y_arr))
    p_my = c_ym.astype(np.float64) / n_y[:, None]

    c_u_ym1 = np.einsum("ymh,uh->uym", c_ymh, B_MASK_1_31)
    c_u_ym0 = c_ym[None, :, :] - c_u_ym1
    c_u_ymb = np.stack([c_u_ym0, c_u_ym1], axis=-1)
    p_u_ymb = c_u_ymb.astype(np.float64) / n_y[None, :, None, None]
    p_u_mby = np.ascontiguousarray(p_u_ymb.transpose(0, 2, 3, 1))
    active_mub = c_u_ymb.sum(axis=1) > 0

    raw_err = np.ones(k_cls, dtype=np.float64)
    for yi, yv in enumerate(y_classes):
        pos = int(np.searchsorted(m_obs, yv))
        if pos < m_cnt and int(m_obs[pos]) == int(yv):
            raw_err[yi] = 1.0 - float(p_my[yi, pos])

    return {
        "y_classes": y_classes,
        "m_obs": m_obs,
        "K": k_cls,
        "M": m_cnt,
        "n_y": n_y,
        "p_dev": p_dev,
        "P_my": p_my,
        "P_u_ymb": p_u_ymb,
        "P_u_mby": p_u_mby,
        "active_mub": active_mub,
        "macro_raw": float(np.mean(raw_err)),
        "dev_min_p": float(np.min(p_dev)),
    }


def _solve_highs(c, a_ub, b_ub, a_eq, b_eq, bounds):
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if res.status != 0:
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
    if res.status != 0 or res.x is None:
        raise RuntimeError(f"HiGHS LP failed with status {res.status}: {res.message}")
    return res


def _solve_paid_lp(stats, u, macro_cap):
    k_cls = stats["K"]
    act_m, act_b = np.nonzero(stats["active_mub"][u - 1])
    n_act = int(len(act_m))
    n_v = n_act * k_cls
    n_vars = n_v + 1
    idx_t = n_v

    p_act = stats["P_u_mby"][u - 1, act_m, act_b]

    eq_rows = np.repeat(np.arange(n_act, dtype=np.int64), k_cls)
    eq_cols = np.arange(n_v, dtype=np.int64)
    eq_vals = np.ones(n_v, dtype=np.float64)
    a_eq = csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(n_act, n_vars))
    b_eq = np.ones(n_act, dtype=np.float64)

    v_cols = np.arange(n_v, dtype=np.int64)
    v_y = np.tile(np.arange(k_cls, dtype=np.int64), n_act)
    p_flat = p_act.ravel()
    nz = p_flat > 0.0
    n_nz = int(np.sum(nz))

    ub_rows = np.concatenate(
        [
            v_y[nz],
            np.arange(k_cls, dtype=np.int64),
            np.full(n_nz, k_cls, dtype=np.int64),
        ]
    )
    ub_cols = np.concatenate(
        [
            v_cols[nz],
            np.full(k_cls, idx_t, dtype=np.int64),
            v_cols[nz],
        ]
    )
    ub_vals = np.concatenate(
        [
            -p_flat[nz],
            np.full(k_cls, -1.0, dtype=np.float64),
            -p_flat[nz] / float(k_cls),
        ]
    )
    a_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(k_cls + 1, n_vars))
    b_ub = np.full(k_cls + 1, -1.0, dtype=np.float64)
    b_ub[k_cls] = float(macro_cap) - 1.0

    c = np.zeros(n_vars, dtype=np.float64)
    c[idx_t] = 1.0
    res = _solve_highs(c, a_ub, b_ub, a_eq, b_eq, (0.0, 1.0))
    return max(0.0, float(res.fun))


def _solve_common_lp(stats, masks, budget, macro_cap, objective, add_aux=None, t_cap=None, d_cap=None):
    k_cls = stats["K"]
    m_cnt = stats["M"]
    masks_arr = np.asarray(masks, dtype=np.int64)
    u_cnt = int(len(masks_arr))

    act_sub = stats["active_mub"][masks_arr - 1]
    act_upos, act_m, act_b = np.nonzero(act_sub)
    act_u = masks_arr[act_upos]
    n_act = int(len(act_m))

    n_x = m_cnt * u_cnt
    off_u = n_x
    n_u = m_cnt * k_cls
    off_v = off_u + n_u
    n_v = n_act * k_cls
    has_t = objective == "min_t"
    idx_t = off_v + n_v if has_t else -1
    off_aux = off_v + n_v + (1 if has_t else 0)
    n_aux = u_cnt if add_aux in ("w", "z") else 0
    n_vars = off_aux + n_aux

    n_eq = m_cnt + n_act + 1 + (1 if add_aux == "w" else 0)
    eq_r_parts = [
        np.repeat(np.arange(m_cnt, dtype=np.int64), k_cls),
        np.repeat(np.arange(m_cnt, dtype=np.int64), u_cnt),
        m_cnt + np.repeat(np.arange(n_act, dtype=np.int64), k_cls),
        m_cnt + np.arange(n_act, dtype=np.int64),
        np.full(n_x, m_cnt + n_act, dtype=np.int64),
    ]
    eq_c_parts = [
        off_u + np.arange(n_u, dtype=np.int64),
        np.arange(n_x, dtype=np.int64),
        off_v + np.arange(n_v, dtype=np.int64),
        act_m * u_cnt + act_upos,
        np.arange(n_x, dtype=np.int64),
    ]
    eq_v_parts = [
        np.ones(n_u, dtype=np.float64),
        np.ones(n_x, dtype=np.float64),
        np.ones(n_v, dtype=np.float64),
        np.full(n_act, -1.0, dtype=np.float64),
        np.repeat(stats["p_dev"], u_cnt),
    ]
    if add_aux == "w":
        eq_r_parts.append(np.full(u_cnt, m_cnt + n_act + 1, dtype=np.int64))
        eq_c_parts.append(off_aux + np.arange(u_cnt, dtype=np.int64))
        eq_v_parts.append(np.ones(u_cnt, dtype=np.float64))

    a_eq = csc_matrix(
        (np.concatenate(eq_v_parts), (np.concatenate(eq_r_parts), np.concatenate(eq_c_parts))),
        shape=(n_eq, n_vars),
    )
    b_eq = np.zeros(n_eq, dtype=np.float64)
    b_eq[:m_cnt] = 1.0
    b_eq[m_cnt + n_act] = float(budget)
    if add_aux == "w":
        b_eq[m_cnt + n_act + 1] = 1.0

    p_my_t = np.ascontiguousarray(stats["P_my"].T)
    u_cols = off_u + np.arange(n_u, dtype=np.int64)
    u_y = np.tile(np.arange(k_cls, dtype=np.int64), m_cnt)
    pu_flat = p_my_t.ravel()
    nz_u = pu_flat > 0.0
    n_nz_u = int(np.sum(nz_u))

    p_act = stats["P_u_mby"][act_u - 1, act_m, act_b]
    v_cols = off_v + np.arange(n_v, dtype=np.int64)
    v_y = np.tile(np.arange(k_cls, dtype=np.int64), n_act)
    pv_flat = p_act.ravel()
    nz_v = pv_flat > 0.0
    n_nz_v = int(np.sum(nz_v))

    n_ub = k_cls + 1 + (n_x if add_aux in ("w", "z") else 0) + (1 if (add_aux == "z" and d_cap is not None) else 0)
    ub_r_parts = [
        u_y[nz_u],
        v_y[nz_v],
        np.full(n_nz_u, k_cls, dtype=np.int64),
        np.full(n_nz_v, k_cls, dtype=np.int64),
    ]
    ub_c_parts = [
        u_cols[nz_u],
        v_cols[nz_v],
        u_cols[nz_u],
        v_cols[nz_v],
    ]
    ub_v_parts = [
        -pu_flat[nz_u],
        -pv_flat[nz_v],
        -pu_flat[nz_u] / float(k_cls),
        -pv_flat[nz_v] / float(k_cls),
    ]
    if has_t:
        ub_r_parts.append(np.arange(k_cls, dtype=np.int64))
        ub_c_parts.append(np.full(k_cls, idx_t, dtype=np.int64))
        ub_v_parts.append(np.full(k_cls, -1.0, dtype=np.float64))

    row_cursor = k_cls + 1
    if add_aux in ("w", "z"):
        r_ax = row_cursor + np.arange(n_x, dtype=np.int64)
        ub_r_parts.append(r_ax)
        ub_c_parts.append(np.arange(n_x, dtype=np.int64))
        ub_v_parts.append(np.ones(n_x, dtype=np.float64))
        ub_r_parts.append(r_ax)
        ub_c_parts.append(off_aux + np.tile(np.arange(u_cnt, dtype=np.int64), m_cnt))
        ub_v_parts.append(np.full(n_x, -1.0, dtype=np.float64))
        row_cursor += n_x
        if add_aux == "z" and d_cap is not None:
            ub_r_parts.append(np.full(u_cnt, row_cursor, dtype=np.int64))
            ub_c_parts.append(off_aux + np.arange(u_cnt, dtype=np.int64))
            ub_v_parts.append(np.ones(u_cnt, dtype=np.float64))
            row_cursor += 1

    a_ub = csc_matrix(
        (np.concatenate(ub_v_parts), (np.concatenate(ub_r_parts), np.concatenate(ub_c_parts))),
        shape=(n_ub, n_vars),
    )
    b_ub = np.zeros(n_ub, dtype=np.float64)
    if has_t:
        b_ub[:k_cls] = -1.0
    else:
        b_ub[:k_cls] = float(t_cap) - 1.0
    b_ub[k_cls] = float(macro_cap) - 1.0
    if add_aux == "z" and d_cap is not None:
        b_ub[k_cls + 1 + n_x] = float(d_cap)

    c = np.zeros(n_vars, dtype=np.float64)
    if objective == "min_t":
        c[idx_t] = 1.0
    elif objective == "min_macro":
        c[u_cols[nz_u]] = -pu_flat[nz_u] / float(k_cls)
        c[v_cols[nz_v]] = -pv_flat[nz_v] / float(k_cls)
    elif objective == "min_d":
        c[off_aux : off_aux + u_cnt] = 1.0
    else:
        raise ValueError(f"Unknown objective: {objective}")

    res = _solve_highs(c, a_ub, b_ub, a_eq, b_eq, (0.0, 1.0))
    sol = res.x
    u_sol = sol[off_u : off_u + n_u].reshape(m_cnt, k_cls)
    v_sol = sol[off_v : off_v + n_v].reshape(n_act, k_cls)
    lp_acc = np.sum(p_my_t * u_sol, axis=0) + np.sum(p_act * v_sol, axis=0)
    lp_e_y = 1.0 - lp_acc
    lp_t = float(np.max(lp_e_y))
    lp_macro = float(np.mean(lp_e_y))

    if objective == "min_t":
        if lp_t > float(res.fun) + 1e-6:
            raise AssertionError(f"LP min_t mismatch: lp_t={lp_t}, fun={res.fun}")
    elif objective == "min_macro":
        if abs(lp_macro - (1.0 + float(res.fun))) > 1e-7:
            raise AssertionError(f"LP min_macro mismatch: lp_macro={lp_macro}, fun={1.0 + float(res.fun)}")

    return {
        "res": res,
        "sol": sol,
        "lp_t": lp_t,
        "lp_macro": lp_macro,
        "masks_arr": masks_arr,
        "act_m": act_m,
        "act_upos": act_upos,
        "act_b": act_b,
        "off_u": off_u,
        "off_v": off_v,
        "off_aux": off_aux,
    }


def _knapsack_lower_bound(stats, u, budget):
    c_m = np.max(stats["P_my"], axis=0)
    d_mu = np.max(stats["P_u_ymb"][u - 1], axis=0).sum(axis=1)
    p_dev = stats["p_dev"]
    ratio = (d_mu - c_m) / p_dev
    order = np.argsort(-ratio, kind="mergesort")
    rem = float(budget)
    q = np.zeros(stats["M"], dtype=np.float64)
    for idx in order:
        if rem <= 0.0:
            break
        take = min(1.0, rem / float(p_dev[idx]))
        q[idx] = take
        rem = max(0.0, rem - take * float(p_dev[idx]))
    return 1.0 - float(np.sum((1.0 - q) * c_m + q * d_mu)) / float(stats["K"])


def _recompute_dev_errors(policy, stats):
    k_cls = stats["K"]
    m_cnt = stats["M"]
    y_classes = stats["y_classes"]
    m_obs = stats["m_obs"]
    p_my = stats["P_my"]
    p_u_ymb = stats["P_u_ymb"]
    active_masks = policy["active_masks"]
    x_mat = np.asarray(policy["x"], dtype=np.float64)
    q_vec = np.sum(x_mat, axis=1)
    k0_list = policy["k0"]
    k1_list = policy["k1"]

    e_y = np.zeros(k_cls, dtype=np.float64)
    for yi in range(k_cls):
        yv = int(y_classes[yi])
        acc = 0.0
        for mi in range(m_cnt):
            p_m = float(p_my[yi, mi])
            if p_m == 0.0:
                continue
            mv = int(m_obs[mi])
            raw_hit = 1.0 if mv == yv else 0.0
            k0_vec = k0_list[mi]
            p_k0 = raw_hit if k0_vec is None else float(k0_vec[yi])
            acc += p_m * (1.0 - float(q_vec[mi])) * p_k0
            for ai, u in enumerate(active_masks):
                x_val = float(x_mat[mi, ai])
                if x_val == 0.0:
                    continue
                for b in (0, 1):
                    p_mub = float(p_u_ymb[u - 1, yi, mi, b])
                    if p_mub == 0.0:
                        continue
                    k1_vec = k1_list[mi][ai][b]
                    p_k1 = raw_hit if k1_vec is None else float(k1_vec[yi])
                    acc += p_mub * x_val * p_k1
        e_y[yi] = 1.0 - acc
    return float(np.max(e_y)), float(np.mean(e_y))


def _extract_and_verify_policy(lp_out, stats, budget, policy_type):
    k_cls = stats["K"]
    m_cnt = stats["M"]
    masks_arr = lp_out["masks_arr"]
    u_cnt = int(len(masks_arr))
    sol = lp_out["sol"]
    off_u = lp_out["off_u"]
    off_v = lp_out["off_v"]
    off_aux = lp_out["off_aux"]
    act_m = lp_out["act_m"]
    act_upos = lp_out["act_upos"]
    act_b = lp_out["act_b"]
    n_act = int(len(act_m))

    x_mat = np.maximum(sol[: m_cnt * u_cnt].reshape(m_cnt, u_cnt), 0.0)
    u_mat = np.maximum(sol[off_u : off_u + m_cnt * k_cls].reshape(m_cnt, k_cls), 0.0)
    v_mat = np.maximum(sol[off_v : off_v + n_act * k_cls].reshape(n_act, k_cls), 0.0)

    if policy_type in ("AR", "A"):
        active_pos = [0]
        w_act = np.array([1.0], dtype=np.float64)
        x_act = np.minimum(x_mat[:, active_pos], 1.0)
    elif policy_type == "L":
        w_vec = np.maximum(sol[off_aux : off_aux + u_cnt], 0.0)
        w_sum = float(np.sum(w_vec))
        if w_sum <= 0.0:
            raise AssertionError("Lottery weight vector has non-positive sum.")
        w_vec = w_vec / w_sum
        x_mat = np.minimum(x_mat, w_vec[None, :])
        active_pos = [
            up for up in range(u_cnt) if max(float(w_vec[up]), float(np.max(x_mat[:, up]))) > 1e-12
        ]
        if not active_pos:
            raise AssertionError("No active masks in lottery policy.")
        w_act = w_vec[active_pos]
        w_act = w_act / float(np.sum(w_act))
        x_act = np.minimum(x_mat[:, active_pos], w_act[None, :])
    elif policy_type == "C":
        q_raw = np.sum(x_mat, axis=1)
        over = q_raw > 1.0
        if np.any(over):
            x_mat[over] = x_mat[over] / q_raw[over, None]
        active_pos = [up for up in range(u_cnt) if float(np.max(x_mat[:, up])) > 1e-12]
        if not active_pos:
            raise AssertionError("No active masks in conditional policy.")
        w_act = None
        x_act = x_mat[:, active_pos]
    else:
        raise ValueError(f"Unknown policy_type: {policy_type}")

    active_masks = [int(masks_arr[up]) for up in active_pos]
    q_vec = np.sum(x_act, axis=1)
    over_q = q_vec > 1.0
    if np.any(over_q):
        x_act[over_q] = x_act[over_q] / q_vec[over_q, None]
        q_vec = np.sum(x_act, axis=1)

    if w_act is not None:
        if abs(float(np.sum(w_act)) - 1.0) > 1e-9:
            raise AssertionError("Recovered w does not sum to 1.")
        if float(np.max(x_act - w_act[None, :])) > 1e-7:
            raise AssertionError("Recovered x exceeds w.")
    if abs(float(np.sum(stats["p_dev"] * q_vec)) - float(budget)) > 1e-7:
        raise AssertionError("Recovered dev budget mismatch.")

    k0_list = []
    for mi in range(m_cnt):
        rem = 1.0 - float(q_vec[mi])
        if rem > 1e-9:
            row = np.maximum(u_mat[mi], 0.0) / rem
            s = float(np.sum(row))
            if s > 1e-12:
                row = row / s
                if np.any(row < -1e-12) or np.any(row > 1.0 + 1e-12) or abs(float(np.sum(row)) - 1.0) > 1e-9:
                    raise AssertionError("Invalid recovered K0 distribution.")
                row = np.clip(row, 0.0, 1.0)
                row = row / float(np.sum(row))
                k0_list.append([float(v) for v in row])
            else:
                k0_list.append(None)
        else:
            k0_list.append(None)

    v_lookup = {
        (int(act_m[ti]), int(act_upos[ti]), int(act_b[ti])): ti for ti in range(n_act)
    }
    k1_list = []
    for mi in range(m_cnt):
        m_entry = []
        for ai, up in enumerate(active_pos):
            x_val = float(x_act[mi, ai])
            u_entry = []
            for b in (0, 1):
                ti = v_lookup.get((mi, up, b))
                if x_val > 1e-9 and ti is not None:
                    row = np.maximum(v_mat[ti], 0.0) / x_val
                    s = float(np.sum(row))
                    if s > 1e-12:
                        row = row / s
                        if np.any(row < -1e-12) or np.any(row > 1.0 + 1e-12) or abs(float(np.sum(row)) - 1.0) > 1e-9:
                            raise AssertionError("Invalid recovered K1 distribution.")
                        row = np.clip(row, 0.0, 1.0)
                        row = row / float(np.sum(row))
                        u_entry.append([float(v) for v in row])
                    else:
                        u_entry.append(None)
                else:
                    u_entry.append(None)
            m_entry.append(u_entry)
        k1_list.append(m_entry)

    policy = {
        "copy_from": None,
        "policy_type": policy_type,
        "active_masks": active_masks,
        "w": None if w_act is None else [float(v) for v in w_act],
        "x": [[float(v) for v in row] for row in x_act],
        "k0": k0_list,
        "k1": k1_list,
    }
    t_rec, macro_rec = _recompute_dev_errors(policy, stats)
    if abs(t_rec - lp_out["lp_t"]) > 1e-7 or abs(macro_rec - lp_out["lp_macro"]) > 1e-7:
        raise AssertionError(
            f"Kernel recomputation mismatch: t_rec={t_rec} vs lp_t={lp_out['lp_t']}, "
            f"macro_rec={macro_rec} vs lp_macro={lp_out['lp_macro']}"
        )
    return policy, t_rec, macro_rec


def _rebalance_policy(policy, m_obs_dev, m_eval, p_eval, budget):
    policy_type = policy["policy_type"]
    active_masks = [int(u) for u in policy["active_masks"]]
    u_cnt = len(active_masks)
    m_e_cnt = int(len(m_eval))
    dev_m_map = {int(m): i for i, m in enumerate(m_obs_dev)}

    x_dev_full = np.asarray(policy["x"], dtype=np.float64)
    x_dev = np.zeros((m_e_cnt, u_cnt), dtype=np.float64)
    k0_eval = [None] * m_e_cnt
    k1_eval = [[[None, None] for _ in range(u_cnt)] for _ in range(m_e_cnt)]

    for mi, mv in enumerate(m_eval):
        di = dev_m_map.get(int(mv))
        if di is not None:
            x_dev[mi, :] = x_dev_full[di, :]
            k0_eval[mi] = policy["k0"][di]
            k1_eval[mi] = policy["k1"][di]

    q_dev = np.sum(x_dev, axis=1)
    r = float(np.sum(p_eval * q_dev))
    b_val = float(budget)
    x_eval = x_dev.copy()
    q_fallback = np.zeros(m_e_cnt, dtype=np.float64)
    w_dev = None if policy["w"] is None else np.asarray(policy["w"], dtype=np.float64)

    if abs(r - b_val) <= 1e-12:
        pass
    elif r > b_val:
        x_eval = x_dev * (b_val / r)
    else:
        deficit = b_val - r
        if policy_type in ("AR", "A", "L"):
            if w_dev is None:
                raise AssertionError("Missing w for AR/A/L policy.")
            slack = np.maximum(0.0, w_dev[None, :] - x_dev)
            active_mask = x_dev > 1e-9
            cap_act = float(np.sum((p_eval[:, None] * slack)[active_mask]))
            if cap_act > 0.0:
                alpha_act = min(1.0, deficit / cap_act)
                x_eval = np.where(active_mask, x_dev + alpha_act * slack, x_eval)
                rem_deficit = deficit - alpha_act * cap_act
            else:
                rem_deficit = deficit
            if rem_deficit > 1e-15:
                inact_mask = ~active_mask
                cap_inact = float(np.sum((p_eval[:, None] * slack)[inact_mask]))
                if cap_inact <= 0.0:
                    raise AssertionError("Zero inactive slack capacity during rebalancing.")
                alpha_inact = min(1.0, rem_deficit / cap_inact)
                x_eval = np.where(inact_mask, x_dev + alpha_inact * slack, x_eval)
        elif policy_type == "C":
            active_rows = q_dev > 1e-9
            slack_rows = np.maximum(0.0, 1.0 - q_dev)
            cap_act = float(np.sum((p_eval * slack_rows)[active_rows]))
            if cap_act > 0.0:
                alpha_act = min(1.0, deficit / cap_act)
                for mi in range(m_e_cnt):
                    if active_rows[mi]:
                        new_q = float(q_dev[mi]) + alpha_act * float(slack_rows[mi])
                        x_eval[mi, :] = x_dev[mi, :] * (new_q / float(q_dev[mi]))
                rem_deficit = deficit - alpha_act * cap_act
            else:
                rem_deficit = deficit
            if rem_deficit > 1e-15:
                inact_rows = ~active_rows
                cap_inact = float(np.sum((p_eval * slack_rows)[inact_rows]))
                if cap_inact <= 0.0:
                    raise AssertionError("Zero inactive row capacity during C rebalancing.")
                alpha_inact = min(1.0, rem_deficit / cap_inact)
                q_fallback = np.where(inact_rows, alpha_inact * slack_rows, 0.0)
        else:
            raise ValueError(f"Unknown policy_type: {policy_type}")

    q_eval = np.sum(x_eval, axis=1) + q_fallback
    if np.any(x_eval < -1e-12) or np.any(q_fallback < -1e-12) or np.any(q_eval > 1.0 + 1e-9):
        raise AssertionError("Invalid rebalanced query probabilities.")
    r_eval = float(np.sum(p_eval * q_eval))
    if abs(r_eval - b_val) > 1e-9:
        raise AssertionError(f"Rebalanced budget mismatch: r_eval={r_eval}, B={b_val}")
    if w_dev is not None:
        if abs(float(np.sum(w_dev)) - 1.0) > 1e-9:
            raise AssertionError("Eval w does not sum to 1.")
        if float(np.max(x_eval - w_dev[None, :])) > 1e-9:
            raise AssertionError("Eval x exceeds w.")

    return {
        "active_masks": active_masks,
        "x_eval": np.clip(x_eval, 0.0, 1.0),
        "q_fallback": np.clip(q_fallback, 0.0, 1.0),
        "q_eval": np.clip(q_eval, 0.0, 1.0),
        "k0_eval": k0_eval,
        "k1_eval": k1_eval,
    }


def _compute_row_losses(rebalanced, y_classes_dev, m_eval, y_arr, m_arr, h_arr):
    k_dev = len(y_classes_dev)
    m_e_cnt = int(len(m_eval))
    active_masks = rebalanced["active_masks"]
    u_cnt = len(active_masks)
    x_eval = rebalanced["x_eval"]
    q_fallback = rebalanced["q_fallback"]
    q_eval = rebalanced["q_eval"]
    k0_eval = rebalanced["k0_eval"]
    k1_eval = rebalanced["k1_eval"]

    k0_table = np.zeros((m_e_cnt, k_dev), dtype=np.float64)
    k0_is_raw = np.ones(m_e_cnt, dtype=bool)
    for mi in range(m_e_cnt):
        vec = k0_eval[mi]
        if vec is not None:
            arr = np.asarray(vec, dtype=np.float64)
            if np.any(arr < -1e-12) or np.any(arr > 1.0 + 1e-12) or abs(float(np.sum(arr)) - 1.0) > 1e-9:
                raise AssertionError("Invalid K0 row during scoring.")
            k0_table[mi, :] = arr
            k0_is_raw[mi] = False

    k1_table = np.zeros((m_e_cnt, u_cnt, 2, k_dev), dtype=np.float64)
    k1_is_raw = np.ones((m_e_cnt, u_cnt, 2), dtype=bool)
    for mi in range(m_e_cnt):
        for ai in range(u_cnt):
            for b in (0, 1):
                vec = k1_eval[mi][ai][b]
                if vec is not None:
                    arr = np.asarray(vec, dtype=np.float64)
                    if np.any(arr < -1e-12) or np.any(arr > 1.0 + 1e-12) or abs(float(np.sum(arr)) - 1.0) > 1e-9:
                        raise AssertionError("Invalid K1 row during scoring.")
                    k1_table[mi, ai, b, :] = arr
                    k1_is_raw[mi, ai, b] = False

    m_e_idx = np.searchsorted(m_eval, m_arr)
    y_dev_arr = np.asarray(y_classes_dev, dtype=np.int64)
    y_pos = np.searchsorted(y_dev_arr, y_arr)
    y_in_dev = (y_pos < k_dev) & (y_dev_arr[np.minimum(y_pos, max(k_dev - 1, 0))] == y_arr)
    y_safe = np.where(y_in_dev, y_pos, 0)
    raw_hit = (m_arr == y_arr).astype(np.float64)
    h_bin = np.where((h_arr >= 0) & (h_arr <= 4), h_arr, 5)

    k0_learned = np.where(y_in_dev, k0_table[m_e_idx, y_safe], 0.0)
    k0_prob = np.where(k0_is_raw[m_e_idx], raw_hit, k0_learned)
    acc = (1.0 - q_eval[m_e_idx]) * k0_prob + q_fallback[m_e_idx] * raw_hit

    for ai, u in enumerate(active_masks):
        b_arr = B_MASK[u, h_bin]
        x_row = x_eval[m_e_idx, ai]
        k1_learned = np.where(y_in_dev, k1_table[m_e_idx, ai, b_arr, y_safe], 0.0)
        k1_prob = np.where(k1_is_raw[m_e_idx, ai, b_arr], raw_hit, k1_learned)
        acc = acc + x_row * k1_prob

    losses = 1.0 - acc
    if np.any(losses < -1e-9) or np.any(losses > 1.0 + 1e-9):
        raise AssertionError("Computed row losses out of [0, 1].")
    return np.clip(losses, 0.0, 1.0)


def _calibrate_delta_cal(y_arr, m_arr, h_arr, stats, seed, g):
    if np.any(stats["n_y"] < 2):
        return 0.0

    rng = np.random.default_rng(int(seed) * 1009 + int(g))
    tr_parts = []
    val_parts = []
    for yv in stats["y_classes"]:
        idx = np.flatnonzero(y_arr == yv)
        perm = rng.permutation(idx)
        n_tr = len(idx) // 2
        tr_parts.append(perm[:n_tr])
        val_parts.append(perm[n_tr:])

    tr_idx = np.concatenate(tr_parts)
    val_idx = np.concatenate(val_parts)
    y_tr, m_tr, h_tr = y_arr[tr_idx], m_arr[tr_idx], h_arr[tr_idx]
    y_val, m_val, h_val = y_arr[val_idx], m_arr[val_idx], h_arr[val_idx]

    stats_tr = _compute_group_stats(y_tr, m_tr, h_tr)
    cap_tr = stats_tr["macro_raw"] + 0.01
    m_eval_val, p_eval_val = _compute_m_dist(m_val)
    l_raw_val = (m_val != y_val).astype(np.float64)
    k_cls = stats["K"]
    macro_raw_val = float(np.mean([float(np.mean(l_raw_val[y_val == yv])) for yv in stats["y_classes"]]))

    deltas = []
    for budget in BUDGETS:
        s1 = _solve_common_lp(stats_tr, ALL_MASKS, budget, cap_tr, objective="min_t")
        t_star = max(0.0, float(s1["res"].fun))
        s2 = _solve_common_lp(
            stats_tr,
            ALL_MASKS,
            budget,
            cap_tr,
            objective="min_macro",
            t_cap=t_star + EPS_TOL,
        )
        pol_cal, _, macro_tr = _extract_and_verify_policy(s2, stats_tr, budget, "C")
        reb = _rebalance_policy(pol_cal, stats_tr["m_obs"].tolist(), m_eval_val, p_eval_val, budget)
        l_c_val = _compute_row_losses(reb, stats_tr["y_classes"].tolist(), m_eval_val, y_val, m_val, h_val)

        e_val_c = []
        var_sum = 0.0
        for yv in stats["y_classes"]:
            mask_y = y_val == yv
            n_vy = int(np.sum(mask_y))
            e_val_c.append(float(np.mean(l_c_val[mask_y])))
            if n_vy >= 2:
                diff_y = l_c_val[mask_y] - l_raw_val[mask_y]
                var_y = max(0.0, float(np.var(diff_y, ddof=1)))
                var_sum += var_y / float(k_cls * k_cls * n_vy)

        macro_val = float(np.mean(e_val_c))
        opt_b = max(0.0, (macro_val - macro_raw_val) - (macro_tr - stats_tr["macro_raw"]))
        se_b = math.sqrt(var_sum)
        delta_b = float(np.clip(0.01 - opt_b - se_b / math.sqrt(2.0), 0.0, 0.01))
        deltas.append(delta_b)

    return float(min(deltas))


def _fit_group(g, y_arr, m_arr, h_arr, seed):
    stats = _compute_group_stats(y_arr, m_arr, h_arr)
    delta_cal = _calibrate_delta_cal(y_arr, m_arr, h_arr, stats, seed, g)
    macro_cap = stats["macro_raw"] + delta_cal

    t_paid = {u: _solve_paid_lp(stats, u, macro_cap) for u in ALL_MASKS}
    t_paid_min = min(t_paid.values())
    u_p = [u for u in ALL_MASKS if t_paid[u] <= t_paid_min + EPS_TIE]
    u_p_set = set(u_p)

    budgets_state = {}
    dev_d = {}
    dev_gap_l_c_375 = 0.0

    for budget in BUDGETS:
        t_static = {}
        for u in u_p:
            s1 = _solve_common_lp(stats, (u,), budget, macro_cap, objective="min_t")
            t_u = max(0.0, float(s1["res"].fun))
            lb_u = _knapsack_lower_bound(stats, u, budget)
            if lb_u > t_u + 1e-7:
                raise AssertionError(f"Knapsack bound violated for u={u}: lb={lb_u} > t={t_u}")
            t_static[u] = t_u

        t_ar_star = min(t_static[u] for u in u_p)
        inc_a = t_ar_star
        rem_bounds = [(_knapsack_lower_bound(stats, u, budget), u) for u in ALL_MASKS if u not in u_p_set]
        rem_bounds.sort(key=lambda pair: (pair[0], pair[1]))

        for lb_u, u in rem_bounds:
            if lb_u > inc_a + EPS_TIE:
                break
            s1 = _solve_common_lp(stats, (u,), budget, macro_cap, objective="min_t")
            t_u = max(0.0, float(s1["res"].fun))
            if lb_u > t_u + 1e-7:
                raise AssertionError(f"Knapsack bound violated for u={u}: lb={lb_u} > t={t_u}")
            t_static[u] = t_u
            if t_u < inc_a:
                inc_a = t_u

        t_a_star = inc_a
        ties_ar = [u for u in u_p if t_static[u] <= t_ar_star + EPS_TIE]
        ties_a = [u for u in sorted(t_static.keys()) if t_static[u] <= t_a_star + EPS_TIE]

        stage2_static = {}
        for u in sorted(set(ties_ar) | set(ties_a)):
            s2 = _solve_common_lp(
                stats,
                (u,),
                budget,
                macro_cap,
                objective="min_macro",
                t_cap=t_static[u] + EPS_TOL,
            )
            stage2_static[u] = _extract_and_verify_policy(s2, stats, budget, "AR")

        min_macro_ar = min(stage2_static[u][2] for u in ties_ar)
        mask_ar = min(u for u in ties_ar if stage2_static[u][2] <= min_macro_ar + EPS_TIE)
        pol_ar, t_ar_rec, macro_ar_rec = stage2_static[mask_ar]

        ties_a_up = [u for u in ties_a if u in u_p_set]
        cand_a = ties_a_up if ties_a_up else ties_a
        min_macro_a = min(stage2_static[u][2] for u in cand_a)
        mask_a = min(u for u in cand_a if stage2_static[u][2] <= min_macro_a + EPS_TIE)
        if mask_a == mask_ar:
            pol_a = {"copy_from": "AR"}
            t_a_rec, macro_a_rec = t_ar_rec, macro_ar_rec
        else:
            pol_a_base, t_a_rec, macro_a_rec = stage2_static[mask_a]
            pol_a = dict(pol_a_base)
            pol_a["policy_type"] = "A"

        s1_l = _solve_common_lp(stats, ALL_MASKS, budget, macro_cap, objective="min_t", add_aux="w")
        t_l_star = max(0.0, float(s1_l["res"].fun))
        s2_l = _solve_common_lp(
            stats,
            ALL_MASKS,
            budget,
            macro_cap,
            objective="min_macro",
            add_aux="w",
            t_cap=t_l_star + EPS_TOL,
        )
        macro_l_star = 1.0 + float(s2_l["res"].fun)
        if t_a_rec <= t_l_star + EPS_TIE and macro_a_rec <= macro_l_star + EPS_TIE:
            pol_l = {"copy_from": "A"}
            t_l_rec = t_a_rec
        else:
            pol_l, t_l_rec, _ = _extract_and_verify_policy(s2_l, stats, budget, "L")

        s1_c = _solve_common_lp(stats, ALL_MASKS, budget, macro_cap, objective="min_t")
        t_c_star = max(0.0, float(s1_c["res"].fun))
        s2_c = _solve_common_lp(
            stats,
            ALL_MASKS,
            budget,
            macro_cap,
            objective="min_d",
            add_aux="z",
            t_cap=t_c_star + EPS_TOL,
        )
        d_c_star = max(0.0, float(s2_c["res"].fun))
        x_s2 = np.maximum(
            s2_c["sol"][: stats["M"] * len(ALL_MASKS)].reshape(stats["M"], len(ALL_MASKS)),
            0.0,
        )
        d_s2_rec = float(np.sum(np.max(x_s2, axis=0)))
        if abs(d_s2_rec - d_c_star) > 1e-7:
            raise AssertionError(f"Stage-2 D mismatch: d_rec={d_s2_rec}, d_lp={d_c_star}")

        if d_c_star <= 1.0 + EPS_D and t_l_star <= t_c_star + 1e-4:
            pol_c = {"copy_from": "L"}
            t_c_rec = t_l_rec
        else:
            s3_c = _solve_common_lp(
                stats,
                ALL_MASKS,
                budget,
                macro_cap,
                objective="min_macro",
                add_aux="z",
                t_cap=t_c_star + EPS_TOL,
                d_cap=d_c_star + EPS_TOL,
            )
            pol_c, t_c_rec, _ = _extract_and_verify_policy(s3_c, stats, budget, "C")

        if not (t_c_star <= t_l_star + 1e-5 and t_l_star <= t_a_star + 1e-5 and t_a_star <= t_ar_star + 1e-5):
            raise AssertionError(
                f"Dev LP nesting violated: t_C={t_c_star}, t_L={t_l_star}, t_A={t_a_star}, t_AR={t_ar_star}"
            )
        if not (t_c_rec <= t_l_rec + 1e-5 and t_l_rec <= t_a_rec + 1e-5 and t_a_rec <= t_ar_rec + 1e-5):
            raise AssertionError(
                f"Dev policy nesting violated: t_C={t_c_rec}, t_L={t_l_rec}, t_A={t_a_rec}, t_AR={t_ar_rec}"
            )
        if d_c_star <= 1.0 - 1e-5 and t_l_star > t_c_star + 1e-5:
            raise AssertionError(
                f"Lottery duality violated: D={d_c_star} <= 1-1e-5 but t_L={t_l_star} > t_C={t_c_star}"
            )
        if stats["dev_min_p"] >= budget and d_c_star > 1.0 + 1e-5:
            raise AssertionError(
                f"Structural bound violated: dev_min_p={stats['dev_min_p']} >= B={budget} but D={d_c_star}"
            )

        dev_d[budget] = float(d_c_star)
        if budget == 0.375:
            dev_gap_l_c_375 = float(t_l_star - t_c_star)

        budgets_state[BUDGET_KEYS[budget]] = {
            "AR": pol_ar,
            "A": pol_a,
            "L": pol_l,
            "C": pol_c,
        }

    dev_cross = 1.0 if (dev_d[0.125] <= 1.0 + EPS_D and dev_d[0.375] > 1.0 + EPS_D) else 0.0
    return {
        "y_classes": [int(y) for y in stats["y_classes"].tolist()],
        "m_obs": [int(m) for m in stats["m_obs"].tolist()],
        "dev_min_p": float(stats["dev_min_p"]),
        "dev_delta_cal": float(delta_cal),
        "dev_d_125": float(dev_d[0.125]),
        "dev_d_375": float(dev_d[0.375]),
        "dev_cross": float(dev_cross),
        "dev_gap_l_c_375": float(dev_gap_l_c_375),
        "budgets": budgets_state,
    }


def fit(data, seed):
    arr = _as_rows(data)
    groups_out = {}
    for g in np.unique(arr[:, 0]).tolist():
        g_int = int(g)
        sub = arr[arr[:, 0] == g_int]
        groups_out[str(g_int)] = _fit_group(g_int, sub[:, 1], sub[:, 2], sub[:, 3], int(seed))

    state = {"groups": groups_out}
    payload = json.dumps(state, allow_nan=False)
    if len(payload.encode("utf-8")) >= MAX_STATE_BYTES:
        raise AssertionError("Serialized state exceeds 4 MB limit.")
    return state


def _summarize_losses(losses, y_arr, y_eval):
    e_y = [float(np.mean(losses[y_arr == yv])) for yv in y_eval]
    return float(max(e_y)), float(sum(e_y) / float(len(e_y)))


def score(state, data):
    arr = _as_rows(data)
    groups_state = state["groups"]
    results = []

    for g in np.unique(arr[:, 0]).tolist():
        g_int = int(g)
        g_key = str(g_int)
        if g_key not in groups_state:
            raise KeyError(f"Group {g_int} missing from fitted state.")
        g_state = groups_state[g_key]

        sub = arr[arr[:, 0] == g_int]
        y_arr = sub[:, 1]
        m_arr = sub[:, 2]
        h_arr = sub[:, 3]

        y_eval = np.unique(y_arr).astype(np.int64)
        m_eval, p_eval = _compute_m_dist(m_arr)
        y_classes_dev = g_state["y_classes"]
        m_obs_dev = g_state["m_obs"]

        l_raw = (m_arr != y_arr).astype(np.float64)
        worst_raw, macro_raw = _summarize_losses(l_raw, y_arr, y_eval)

        eval_summary = {}
        eval_losses = {}
        for budget in BUDGETS:
            b_key = BUDGET_KEYS[budget]
            b_pols = g_state["budgets"][b_key]
            eval_summary[b_key] = {}
            eval_losses[b_key] = {}
            for name in ("AR", "A", "L", "C"):
                pol = b_pols[name]
                copy_from = pol.get("copy_from")
                if copy_from is not None:
                    eval_losses[b_key][name] = eval_losses[b_key][copy_from]
                    eval_summary[b_key][name] = eval_summary[b_key][copy_from]
                else:
                    reb = _rebalance_policy(pol, m_obs_dev, m_eval, p_eval, budget)
                    losses = _compute_row_losses(reb, y_classes_dev, m_eval, y_arr, m_arr, h_arr)
                    eval_losses[b_key][name] = losses
                    eval_summary[b_key][name] = _summarize_losses(losses, y_arr, y_eval)

        l_l_375 = eval_losses["0.375"]["L"]
        l_c_375 = eval_losses["0.375"]["C"]
        se_list = []
        for yv in y_eval:
            mask_y = y_arr == yv
            n_ey = int(np.sum(mask_y))
            if n_ey <= 1:
                se_list.append(0.0)
            else:
                diff_y = l_l_375[mask_y] - l_c_375[mask_y]
                var_y = max(0.0, float(np.var(diff_y, ddof=1)))
                se_list.append(math.sqrt(var_y / float(n_ey)))
        se_gain_l_c_375 = float(max(se_list))

        worst_ar_375, _ = eval_summary["0.375"]["AR"]
        worst_a_375, _ = eval_summary["0.375"]["A"]
        worst_l_375, macro_l_375 = eval_summary["0.375"]["L"]
        worst_c_375, macro_c_375 = eval_summary["0.375"]["C"]
        worst_l_125, _ = eval_summary["0.125"]["L"]
        worst_c_125, macro_c_125 = eval_summary["0.125"]["C"]

        rec = {
            "group": g_int,
            "gain_l_c_375": float(worst_l_375 - worst_c_375),
            "gain_a_c_375": float(worst_a_375 - worst_c_375),
            "gain_ar_c_375": float(worst_ar_375 - worst_c_375),
            "gain_l_c_125": float(worst_l_125 - worst_c_125),
            "worst_c_375": float(worst_c_375),
            "worst_raw": float(worst_raw),
            "macro_delta_c_375": float(macro_c_375 - macro_raw),
            "macro_delta_c_125": float(macro_c_125 - macro_raw),
            "macro_delta_l_375": float(macro_l_375 - macro_raw),
            "dev_d_125": float(g_state["dev_d_125"]),
            "dev_d_375": float(g_state["dev_d_375"]),
            "dev_cross": float(g_state["dev_cross"]),
            "dev_gap_l_c_375": float(g_state["dev_gap_l_c_375"]),
            "dev_min_p": float(g_state["dev_min_p"]),
            "dev_delta_cal": float(g_state["dev_delta_cal"]),
            "se_gain_l_c_375": float(se_gain_l_c_375),
        }
        for k in METRIC_KEYS:
            if not math.isfinite(rec[k]):
                raise AssertionError(f"Non-finite metric {k} for group {g_int}: {rec[k]}")
        results.append(rec)

    return results
