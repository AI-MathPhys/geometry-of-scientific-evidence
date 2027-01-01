import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

NUM_CLASSES = 5
NUM_ACTIONS = 5
NUM_STATES = 10
BUDGET = 0.25
TIE_TOL = 1e-6
REFIT_SLACK = 1e-7
NEST_TOL = 2e-6
CHECK_TOL = 1e-6
ZERO_DENOM = 1e-10


def _assert_plain_json(obj):
    if isinstance(obj, dict):
        for k, v in obj.items():
            if type(k) is not str:
                raise TypeError("JSON object keys must be str.")
            _assert_plain_json(v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_plain_json(v)
    elif type(obj) is int or type(obj) is str:
        return
    elif type(obj) is float:
        if not math.isfinite(obj):
            raise ValueError("Non-finite float in JSON output.")
    else:
        raise TypeError(f"Unsupported JSON type: {type(obj).__name__}")


def _to_exact_int(col, name):
    rounded = np.rint(col)
    if not np.all(np.abs(col - rounded) <= 1e-9):
        raise ValueError(f"Column {name} must contain integer values.")
    return rounded.astype(np.int64)


def _parse_rows(data, require_delta):
    arr = np.asarray(data, dtype=np.float64)
    if arr.ndim != 2 or arr.shape[0] == 0:
        raise ValueError("Input data must be a non-empty 2D array.")
    if require_delta and arr.shape[1] != 6:
        raise ValueError("Development data must have 6 columns [group, y, m, h, c, delta].")
    if (not require_delta) and arr.shape[1] < 5:
        raise ValueError("Evaluation data must have at least 5 columns [group, y, m, h, c].")
    if not np.all(np.isfinite(arr)):
        raise ValueError("Input data contains non-finite values.")

    groups = _to_exact_int(arr[:, 0], "group")
    y = _to_exact_int(arr[:, 1], "y")
    m = _to_exact_int(arr[:, 2], "m")
    h = _to_exact_int(arr[:, 3], "h")
    c = _to_exact_int(arr[:, 4], "c")

    if np.any((y < 0) | (y >= NUM_CLASSES)):
        raise ValueError("Column y must be in 0..4.")
    if np.any((m < 0) | (m >= NUM_CLASSES)):
        raise ValueError("Column m must be in 0..4.")
    if np.any((h < 0) | (h > NUM_CLASSES)):
        raise ValueError("Column h must be in 0..5.")
    if np.any((c < 0) | (c > 1)):
        raise ValueError("Column c must be in {0, 1}.")

    delta = None
    if require_delta:
        delta_raw = arr[:, 5]
        if np.any((delta_raw < -1e-12) | (delta_raw > 0.01 + 1e-12)):
            raise ValueError("Column delta must lie in [0, 0.01].")
        delta = np.clip(delta_raw, 0.0, 0.01)
    return groups, y, m, h, c, delta


def _solve_lp(c_obj, a_ub, b_ub, a_eq, b_eq, bounds):
    res = linprog(
        c=c_obj,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if (not res.success) or (res.status != 0) or (res.x is None) or (not np.all(np.isfinite(res.x))):
        res = linprog(
            c=c_obj,
            A_ub=a_ub,
            b_ub=b_ub,
            A_eq=a_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={"presolve": False},
        )
    if (not res.success) or (res.status != 0) or (res.x is None) or (not np.all(np.isfinite(res.x))):
        raise RuntimeError(f"HiGHS LP solver failed (status={res.status}): {res.message}")
    val = float(res.fun)
    if not math.isfinite(val):
        raise RuntimeError("HiGHS LP returned a non-finite objective.")
    return res.x, val


def _prepare_group_dev(y, m, h, c, delta_col):
    if float(np.max(delta_col) - np.min(delta_col)) > 1e-9:
        raise ValueError("delta must be constant within each group.")
    delta = float(delta_col[0])
    state = 2 * m + c

    present_y = [cls for cls in range(NUM_CLASSES) if np.any(y == cls)]
    k = len(present_y)
    if k == 0:
        raise ValueError("Group has no present classes.")

    p_i_given_y = np.zeros((k, NUM_STATES), dtype=np.float64)
    y_masks = []
    count_y = np.zeros(k, dtype=np.int64)
    for yi, cls in enumerate(present_y):
        ym = y == cls
        y_masks.append(ym)
        cnt = int(np.sum(ym))
        count_y[yi] = cnt
        p_i_given_y[yi] = np.bincount(state[ym], minlength=NUM_STATES) / float(cnt)

    p_state = np.mean(p_i_given_y, axis=0)
    if abs(float(np.sum(p_state)) - 1.0) > 1e-12:
        raise RuntimeError("Class-balanced state probabilities do not sum to 1.")
    present_states = [s for s in range(NUM_STATES) if p_state[s] > 0.0]
    if not present_states:
        raise ValueError("Group has no present states.")

    raw_acc_y = np.array(
        [p_i_given_y[yi, 2 * cls] + p_i_given_y[yi, 2 * cls + 1] for yi, cls in enumerate(present_y)],
        dtype=np.float64,
    )
    raw_mean_acc = float(np.mean(raw_acc_y))
    raw_mean_err = 1.0 - raw_mean_acc

    return {
        "delta": delta,
        "state": state,
        "h": h,
        "present_y": present_y,
        "y_masks": y_masks,
        "count_y": count_y,
        "p_i_given_y": p_i_given_y,
        "p_state": p_state,
        "present_states": present_states,
        "raw_mean_acc": raw_mean_acc,
        "raw_mean_err": raw_mean_err,
    }


def _mask_counts_and_probs(state, h, y_masks, count_y, mask_u):
    z = (np.int64(mask_u) >> h) & 1
    k = len(y_masks)
    cnt_y_i_z = np.zeros((k, NUM_STATES, 2), dtype=np.int64)
    p_iz_given_y = np.zeros((k, NUM_STATES, 2), dtype=np.float64)
    for yi, ym in enumerate(y_masks):
        iz = state[ym] * 2 + z[ym]
        c_iz = np.bincount(iz, minlength=NUM_STATES * 2).reshape(NUM_STATES, 2)
        cnt_y_i_z[yi] = c_iz
        p_iz_given_y[yi] = c_iz / float(count_y[yi])
    seen_iz = np.sum(cnt_y_i_z, axis=0) > 0
    return cnt_y_i_z, p_iz_given_y, seen_iz


def _canonical_mask_key(cnt_y_i_z, present_states):
    key = []
    for s_idx in present_states:
        c0 = tuple(cnt_y_i_z[:, s_idx, 0].tolist())
        c1 = tuple(cnt_y_i_z[:, s_idx, 1].tolist())
        key.append((c0, c1) if c0 <= c1 else (c1, c0))
    return tuple(key)


def _build_static_structures(dev):
    present_y = dev["present_y"]
    present_states = dev["present_states"]
    p_i_given_y = dev["p_i_given_y"]
    p_state = dev["p_state"]
    k = len(present_y)
    n_s = len(present_states)
    inv_k = 1.0 / float(k)

    b_ub = np.full(k + 1, -1.0, dtype=np.float64)
    b_ub[k] = -dev["raw_mean_acc"] + dev["delta"]

    # Regime 1: full-paid (q_i = 1)
    n_vars_paid = 10 * n_s + 1
    a_eq_paid = np.zeros((2 * n_s, n_vars_paid), dtype=np.float64)
    for si in range(n_s):
        for z_val in (0, 1):
            row = si * 2 + z_val
            start = si * 10 + z_val * NUM_ACTIONS
            a_eq_paid[row, start : start + NUM_ACTIONS] = 1.0
    b_eq_paid = np.ones(2 * n_s, dtype=np.float64)
    a_ub_paid_base = np.zeros((k + 1, n_vars_paid), dtype=np.float64)
    a_ub_paid_base[:k, 10 * n_s] = -1.0
    c_paid = np.zeros(n_vars_paid, dtype=np.float64)
    c_paid[10 * n_s] = 1.0
    paid_ctx = {
        "a_eq": csc_matrix(a_eq_paid),
        "b_eq": b_eq_paid,
        "a_ub_base": a_ub_paid_base,
        "b_ub": b_ub,
        "c_minimax": c_paid,
        "bounds": (0.0, 1.0),
        "z_offset": 0,
    }

    # Regime 2: adaptive (B = 0.25)
    n_vars_adapt = 16 * n_s + 1
    a_eq_adapt = np.zeros((3 * n_s + 1, n_vars_adapt), dtype=np.float64)
    b_eq_adapt = np.zeros(3 * n_s + 1, dtype=np.float64)
    for si, s_idx in enumerate(present_states):
        a_eq_adapt[si, si] = 1.0
        x_start = n_s + si * NUM_ACTIONS
        a_eq_adapt[si, x_start : x_start + NUM_ACTIONS] = 1.0
        b_eq_adapt[si] = 1.0
        for z_val in (0, 1):
            row = n_s + si * 2 + z_val
            a_eq_adapt[row, si] = -1.0
            z_start = 6 * n_s + si * 10 + z_val * NUM_ACTIONS
            a_eq_adapt[row, z_start : z_start + NUM_ACTIONS] = 1.0
        a_eq_adapt[3 * n_s, si] = float(p_state[s_idx])
    b_eq_adapt[3 * n_s] = BUDGET
    a_ub_adapt_base = np.zeros((k + 1, n_vars_adapt), dtype=np.float64)
    for yi, cls in enumerate(present_y):
        for si, s_idx in enumerate(present_states):
            px = float(p_i_given_y[yi, s_idx])
            col_x = n_s + si * NUM_ACTIONS + cls
            a_ub_adapt_base[yi, col_x] = -px
            a_ub_adapt_base[k, col_x] = -px * inv_k
        a_ub_adapt_base[yi, 16 * n_s] = -1.0
    c_adapt = np.zeros(n_vars_adapt, dtype=np.float64)
    c_adapt[16 * n_s] = 1.0
    adapt_ctx = {
        "a_eq": csc_matrix(a_eq_adapt),
        "b_eq": b_eq_adapt,
        "a_ub_base": a_ub_adapt_base,
        "b_ub": b_ub,
        "c_minimax": c_adapt,
        "bounds": (0.0, 1.0),
        "z_offset": 6 * n_s,
    }

    # Regime 3: fixed q_i = 0.25 (J)
    n_vars_fixed = 15 * n_s + 1
    a_eq_fixed = np.zeros((3 * n_s, n_vars_fixed), dtype=np.float64)
    b_eq_fixed = np.zeros(3 * n_s, dtype=np.float64)
    for si in range(n_s):
        x_start = si * NUM_ACTIONS
        a_eq_fixed[si, x_start : x_start + NUM_ACTIONS] = 1.0
        b_eq_fixed[si] = 1.0 - BUDGET
        for z_val in (0, 1):
            row = n_s + si * 2 + z_val
            z_start = 5 * n_s + si * 10 + z_val * NUM_ACTIONS
            a_eq_fixed[row, z_start : z_start + NUM_ACTIONS] = 1.0
            b_eq_fixed[row] = BUDGET
    a_ub_fixed_base = np.zeros((k + 1, n_vars_fixed), dtype=np.float64)
    for yi, cls in enumerate(present_y):
        for si, s_idx in enumerate(present_states):
            px = float(p_i_given_y[yi, s_idx])
            col_x = si * NUM_ACTIONS + cls
            a_ub_fixed_base[yi, col_x] = -px
            a_ub_fixed_base[k, col_x] = -px * inv_k
        a_ub_fixed_base[yi, 15 * n_s] = -1.0
    c_fixed = np.zeros(n_vars_fixed, dtype=np.float64)
    c_fixed[15 * n_s] = 1.0
    bounds_fixed = [(0.0, 1.0 - BUDGET)] * (5 * n_s) + [(0.0, BUDGET)] * (10 * n_s) + [(0.0, 1.0)]
    fixed_ctx = {
        "a_eq": csc_matrix(a_eq_fixed),
        "b_eq": b_eq_fixed,
        "a_ub_base": a_ub_fixed_base,
        "b_ub": b_ub,
        "c_minimax": c_fixed,
        "bounds": bounds_fixed,
        "z_offset": 5 * n_s,
    }
    return paid_ctx, adapt_ctx, fixed_ctx


def _fill_z_ub(a_ub_base, z_offset, present_y, present_states, p_iz_given_y):
    k = len(present_y)
    inv_k = 1.0 / float(k)
    a_ub = a_ub_base.copy()
    for yi, cls in enumerate(present_y):
        for si, s_idx in enumerate(present_states):
            p0 = float(p_iz_given_y[yi, s_idx, 0])
            p1 = float(p_iz_given_y[yi, s_idx, 1])
            col0 = z_offset + si * 10 + cls
            col1 = col0 + NUM_ACTIONS
            a_ub[yi, col0] = -p0
            a_ub[yi, col1] = -p1
            a_ub[k, col0] = -p0 * inv_k
            a_ub[k, col1] = -p1 * inv_k
    return a_ub, csc_matrix(a_ub)


def _select_mask(t_by_mask, allowed_masks, paid_opt_set):
    best_t = min(t_by_mask[u] for u in allowed_masks)
    candidates = [u for u in allowed_masks if t_by_mask[u] <= best_t + TIE_TOL]
    candidates.sort(key=lambda u: (0 if u in paid_opt_set else 1, u))
    return int(candidates[0]), float(best_t)


def _extract_and_verify_policy(x_sol, mask_u, dev, p_iz_given_y, seen_iz, t_cap, adaptive):
    present_states = dev["present_states"]
    present_y = dev["present_y"]
    p_state = dev["p_state"]
    p_i_given_y = dev["p_i_given_y"]
    raw_mean_err = dev["raw_mean_err"]
    delta = dev["delta"]
    n_s = len(present_states)
    k = len(present_y)

    q_full = np.full(NUM_STATES, BUDGET, dtype=np.float64)
    x_full = np.zeros((NUM_STATES, NUM_ACTIONS), dtype=np.float64)
    z_full = np.zeros((NUM_STATES, 2, NUM_ACTIONS), dtype=np.float64)

    present_set = set(present_states)
    for s_idx in range(NUM_STATES):
        if s_idx not in present_set:
            raw_m = s_idx // 2
            x_full[s_idx, raw_m] = 1.0 - BUDGET
            z_full[s_idx, 0, raw_m] = BUDGET
            z_full[s_idx, 1, raw_m] = BUDGET

    if adaptive:
        for si, s_idx in enumerate(present_states):
            q_full[s_idx] = x_sol[si]
            x_start = n_s + si * NUM_ACTIONS
            x_full[s_idx] = x_sol[x_start : x_start + NUM_ACTIONS]
            z_start = 6 * n_s + si * 10
            z_full[s_idx] = x_sol[z_start : z_start + 10].reshape(2, NUM_ACTIONS)
        t_val = float(x_sol[16 * n_s])
    else:
        for si, s_idx in enumerate(present_states):
            q_full[s_idx] = BUDGET
            x_start = si * NUM_ACTIONS
            x_full[s_idx] = x_sol[x_start : x_start + NUM_ACTIONS]
            z_start = 5 * n_s + si * 10
            z_full[s_idx] = x_sol[z_start : z_start + 10].reshape(2, NUM_ACTIONS)
        t_val = float(x_sol[15 * n_s])

    if np.any(q_full < -CHECK_TOL) or np.any(q_full > 1.0 + CHECK_TOL):
        raise RuntimeError("LP solution q out of [0, 1].")
    if np.any(x_full < -CHECK_TOL) or np.any(z_full < -CHECK_TOL):
        raise RuntimeError("LP solution X or Z has negative mass.")
    if float(np.max(np.abs(np.sum(x_full, axis=1) - (1.0 - q_full)))) > CHECK_TOL:
        raise RuntimeError("LP solution violates sum_a X_ia = 1 - q_i.")
    if float(np.max(np.abs(np.sum(z_full, axis=2) - q_full[:, None]))) > CHECK_TOL:
        raise RuntimeError("LP solution violates sum_a Z_iza = q_i.")
    if abs(float(np.dot(p_state, q_full)) - BUDGET) > CHECK_TOL:
        raise RuntimeError("LP solution violates development budget.")

    e_lp = np.zeros(k, dtype=np.float64)
    for yi, cls in enumerate(present_y):
        acc = float(np.dot(p_i_given_y[yi], x_full[:, cls]) + np.sum(p_iz_given_y[yi] * z_full[:, :, cls]))
        e_lp[yi] = 1.0 - acc
    if float(np.max(e_lp)) > t_val + CHECK_TOL or t_val > t_cap + CHECK_TOL:
        raise RuntimeError("LP solution violates minimax error bound.")
    if float(np.mean(e_lp)) > raw_mean_err + delta + CHECK_TOL:
        raise RuntimeError("LP solution violates mean error cap.")

    q_clean = np.clip(q_full, 0.0, 1.0)
    if not adaptive:
        q_clean[:] = BUDGET
    else:
        for s_idx in range(NUM_STATES):
            if s_idx not in present_set:
                q_clean[s_idx] = BUDGET
    if abs(float(np.dot(p_state, q_clean)) - BUDGET) > CHECK_TOL:
        raise RuntimeError("Clipped q violates development budget.")

    pi_free = np.zeros((NUM_STATES, NUM_ACTIONS), dtype=np.float64)
    pi_paid = np.zeros((NUM_STATES, 2, NUM_ACTIONS), dtype=np.float64)

    for s_idx in range(NUM_STATES):
        raw_m = s_idx // 2
        raw_vec = np.zeros(NUM_ACTIONS, dtype=np.float64)
        raw_vec[raw_m] = 1.0

        denom_free = 1.0 - float(q_clean[s_idx])
        if (s_idx not in present_set) or (denom_free <= ZERO_DENOM):
            pi_free[s_idx] = raw_vec
        else:
            v = np.clip(x_full[s_idx] / denom_free, 0.0, None)
            sv = float(np.sum(v))
            pi_free[s_idx] = raw_vec if sv <= ZERO_DENOM else (v / sv)

        denom_paid = float(q_clean[s_idx])
        for z_val in (0, 1):
            if (s_idx not in present_set) or (not bool(seen_iz[s_idx, z_val])) or (denom_paid <= ZERO_DENOM):
                pi_paid[s_idx, z_val] = raw_vec
            else:
                v = np.clip(z_full[s_idx, z_val] / denom_paid, 0.0, None)
                sv = float(np.sum(v))
                pi_paid[s_idx, z_val] = raw_vec if sv <= ZERO_DENOM else (v / sv)

    if np.any(pi_free < 0.0) or float(np.max(np.abs(np.sum(pi_free, axis=1) - 1.0))) > 1e-12:
        raise RuntimeError("Recovered free decoder is not stochastic.")
    if np.any(pi_paid < 0.0) or float(np.max(np.abs(np.sum(pi_paid, axis=2) - 1.0))) > 1e-12:
        raise RuntimeError("Recovered paid decoder is not stochastic.")

    for s_idx in range(NUM_STATES):
        raw_m = s_idx // 2
        if s_idx not in present_set:
            if abs(float(q_clean[s_idx]) - BUDGET) > 1e-12:
                raise RuntimeError("Absent state q_i not pinned to B.")
            if pi_free[s_idx, raw_m] != 1.0 or pi_paid[s_idx, 0, raw_m] != 1.0 or pi_paid[s_idx, 1, raw_m] != 1.0:
                raise RuntimeError("Absent state fallback to raw m failed.")
        for z_val in (0, 1):
            if not bool(seen_iz[s_idx, z_val]) and pi_paid[s_idx, z_val, raw_m] != 1.0:
                raise RuntimeError("Unseen paid answer fallback to raw m failed.")

    e_rec = np.zeros(k, dtype=np.float64)
    for yi, cls in enumerate(present_y):
        acc_rec = float(
            np.dot(p_i_given_y[yi], (1.0 - q_clean) * pi_free[:, cls])
            + np.sum(p_iz_given_y[yi] * (q_clean[:, None] * pi_paid[:, :, cls]))
        )
        e_rec[yi] = 1.0 - acc_rec
    if float(np.max(np.abs(e_rec - e_lp))) > CHECK_TOL:
        raise RuntimeError("Recovered decoder errors deviate from LP errors.")
    if float(np.max(e_rec)) > t_cap + CHECK_TOL:
        raise RuntimeError("Recovered decoder violates minimax bound.")
    if float(np.mean(e_rec)) > raw_mean_err + delta + CHECK_TOL:
        raise RuntimeError("Recovered decoder violates mean error cap.")

    policy = {
        "mask": int(mask_u),
        "q": [float(v) for v in q_clean.tolist()],
        "pi_free": [[float(v) for v in row] for row in pi_free.tolist()],
        "pi_paid": [[[float(v) for v in row] for row in mat] for mat in pi_paid.tolist()],
    }
    return policy, float(np.max(e_rec))


def _copy_policy(policy):
    return {
        "mask": int(policy["mask"]),
        "q": [float(v) for v in policy["q"]],
        "pi_free": [[float(v) for v in row] for row in policy["pi_free"]],
        "pi_paid": [[[float(v) for v in row] for row in mat] for mat in policy["pi_paid"]],
    }


def _refit_mask(ctx, dev, mask_u, t_star, p_iz_given_y, seen_iz, adaptive):
    a_ub_dense, a_ub_csc = _fill_z_ub(
        ctx["a_ub_base"],
        ctx["z_offset"],
        dev["present_y"],
        dev["present_states"],
        p_iz_given_y,
    )
    k = len(dev["present_y"])
    n_s = len(dev["present_states"])
    c_refit = a_ub_dense[k].copy()
    t_cap = min(1.0, max(0.0, float(t_star)) + REFIT_SLACK)
    if adaptive:
        bounds = [(0.0, 1.0)] * (16 * n_s) + [(0.0, t_cap)]
    else:
        bounds = [(0.0, 1.0 - BUDGET)] * (5 * n_s) + [(0.0, BUDGET)] * (10 * n_s) + [(0.0, t_cap)]
    x_sol, _ = _solve_lp(c_refit, a_ub_csc, ctx["b_ub"], ctx["a_eq"], ctx["b_eq"], bounds)
    return _extract_and_verify_policy(x_sol, mask_u, dev, p_iz_given_y, seen_iz, t_cap, adaptive)


def _fit_group(y, m, h, c, delta_col):
    dev = _prepare_group_dev(y, m, h, c, delta_col)
    paid_ctx, adapt_ctx, fixed_ctx = _build_static_structures(dev)

    all_masks = list(range(1, 32))
    t_paid = {}
    t_adapt = {}
    t_fixed = {}
    mask_stats = {}
    iso_cache = {}

    for mask_u in all_masks:
        cnt_y_i_z, p_iz_given_y, seen_iz = _mask_counts_and_probs(
            dev["state"], dev["h"], dev["y_masks"], dev["count_y"], mask_u
        )
        mask_stats[mask_u] = (p_iz_given_y, seen_iz)
        key = _canonical_mask_key(cnt_y_i_z, dev["present_states"])
        if key in iso_cache:
            tp, ta, tf = iso_cache[key]
        else:
            _, a_ub_paid = _fill_z_ub(
                paid_ctx["a_ub_base"], paid_ctx["z_offset"], dev["present_y"], dev["present_states"], p_iz_given_y
            )
            _, tp = _solve_lp(
                paid_ctx["c_minimax"], a_ub_paid, paid_ctx["b_ub"], paid_ctx["a_eq"], paid_ctx["b_eq"], paid_ctx["bounds"]
            )

            _, a_ub_adapt = _fill_z_ub(
                adapt_ctx["a_ub_base"], adapt_ctx["z_offset"], dev["present_y"], dev["present_states"], p_iz_given_y
            )
            _, ta = _solve_lp(
                adapt_ctx["c_minimax"], a_ub_adapt, adapt_ctx["b_ub"], adapt_ctx["a_eq"], adapt_ctx["b_eq"], adapt_ctx["bounds"]
            )

            _, a_ub_fixed = _fill_z_ub(
                fixed_ctx["a_ub_base"], fixed_ctx["z_offset"], dev["present_y"], dev["present_states"], p_iz_given_y
            )
            _, tf = _solve_lp(
                fixed_ctx["c_minimax"], a_ub_fixed, fixed_ctx["b_ub"], fixed_ctx["a_eq"], fixed_ctx["b_eq"], fixed_ctx["bounds"]
            )
            iso_cache[key] = (tp, ta, tf)

        t_paid[mask_u] = tp
        t_adapt[mask_u] = ta
        t_fixed[mask_u] = tf

    t_paid_min = min(t_paid[u] for u in all_masks)
    paid_opt_set = {u for u in all_masks if t_paid[u] <= t_paid_min + TIE_TOL}
    if not paid_opt_set:
        raise RuntimeError("Paid-optimal mask set S is empty.")

    mask_a, t_a_min = _select_mask(t_adapt, all_masks, paid_opt_set)
    mask_ar, t_ar_min = _select_mask(t_adapt, sorted(paid_opt_set), paid_opt_set)
    mask_j, t_j_min = _select_mask(t_fixed, all_masks, paid_opt_set)

    if t_a_min > t_ar_min + NEST_TOL or t_adapt[mask_a] > t_adapt[mask_ar] + NEST_TOL:
        raise RuntimeError("Training nesting violated: A > AR.")
    if t_a_min > t_j_min + NEST_TOL or t_adapt[mask_a] > t_fixed[mask_j] + NEST_TOL:
        raise RuntimeError("Training nesting violated: A > J.")

    p_iz_a, seen_iz_a = mask_stats[mask_a]
    policy_a, worst_dev_a = _refit_mask(adapt_ctx, dev, mask_a, t_adapt[mask_a], p_iz_a, seen_iz_a, adaptive=True)

    if mask_ar == mask_a:
        policy_ar = _copy_policy(policy_a)
        worst_dev_ar = worst_dev_a
        if policy_ar != policy_a:
            raise RuntimeError("Copied policy tie mismatch between A and AR.")
    else:
        p_iz_ar, seen_iz_ar = mask_stats[mask_ar]
        policy_ar, worst_dev_ar = _refit_mask(
            adapt_ctx, dev, mask_ar, t_adapt[mask_ar], p_iz_ar, seen_iz_ar, adaptive=True
        )

    p_iz_j, seen_iz_j = mask_stats[mask_j]
    policy_j, worst_dev_j = _refit_mask(fixed_ctx, dev, mask_j, t_fixed[mask_j], p_iz_j, seen_iz_j, adaptive=False)

    if worst_dev_a > worst_dev_ar + NEST_TOL:
        raise RuntimeError("Refitted training nesting violated: A > AR.")
    if worst_dev_a > worst_dev_j + NEST_TOL:
        raise RuntimeError("Refitted training nesting violated: A > J.")

    dev_gap = float(t_adapt[mask_ar] - t_adapt[mask_a])
    mask_change = 1 if mask_a != mask_ar else 0

    return {
        "policy_a": policy_a,
        "policy_ar": policy_ar,
        "policy_j": policy_j,
        "dev_gap": dev_gap,
        "mask_change": int(mask_change),
    }


def fit(data, seed):
    if isinstance(seed, bool) or not isinstance(seed, (int, np.integer)):
        raise ValueError("seed must be an integer.")
    groups, y, m, h, c, delta = _parse_rows(data, require_delta=True)
    unique_groups = sorted(int(g) for g in np.unique(groups).tolist())
    groups_state = {}
    for g in unique_groups:
        g_mask = groups == g
        groups_state[str(g)] = _fit_group(y[g_mask], m[g_mask], h[g_mask], c[g_mask], delta[g_mask])
    state = {
        "seed": int(seed),
        "budget": float(BUDGET),
        "groups": groups_state,
    }
    _assert_plain_json(state)
    return state


def _eval_policy(policy, adaptive, g_state, gy, gh, f_eval, present_y, count_y):
    mask_u = int(policy["mask"])
    if mask_u < 1 or mask_u > 31:
        raise ValueError(f"Invalid question mask {mask_u}.")
    q = np.asarray(policy["q"], dtype=np.float64)
    pi_free = np.asarray(policy["pi_free"], dtype=np.float64)
    pi_paid = np.asarray(policy["pi_paid"], dtype=np.float64)

    if q.shape != (NUM_STATES,) or not np.all(np.isfinite(q)):
        raise ValueError("Invalid q vector in fitted state.")
    if np.any((q < -1e-12) | (q > 1.0 + 1e-12)):
        raise ValueError("Fitted q values out of [0, 1].")
    q = np.clip(q, 0.0, 1.0)

    if pi_free.shape != (NUM_STATES, NUM_ACTIONS) or not np.all(np.isfinite(pi_free)):
        raise ValueError("Invalid pi_free in fitted state.")
    if np.any(pi_free < -1e-12) or float(np.max(np.abs(np.sum(pi_free, axis=1) - 1.0))) > 1e-9:
        raise ValueError("Fitted pi_free is not stochastic.")

    if pi_paid.shape != (NUM_STATES, 2, NUM_ACTIONS) or not np.all(np.isfinite(pi_paid)):
        raise ValueError("Invalid pi_paid in fitted state.")
    if np.any(pi_paid < -1e-12) or float(np.max(np.abs(np.sum(pi_paid, axis=2) - 1.0))) > 1e-9:
        raise ValueError("Fitted pi_paid is not stochastic.")

    if adaptive:
        r = float(np.dot(f_eval, q))
        if r > BUDGET:
            q_eff = q * (BUDGET / r)
        elif r < BUDGET:
            q_eff = 1.0 - ((1.0 - BUDGET) / (1.0 - r)) * (1.0 - q)
        else:
            q_eff = q.copy()
        if np.any((q_eff < -1e-12) | (q_eff > 1.0 + 1e-12)):
            raise RuntimeError("Adjusted q_eff out of [0, 1].")
        q_eff = np.clip(q_eff, 0.0, 1.0)
    else:
        if float(np.max(np.abs(q - BUDGET))) > 1e-9:
            raise RuntimeError("Fixed policy J does not have q_i = 0.25.")
        q_eff = q.copy()

    deployed_rate = float(np.dot(f_eval, q_eff))
    if abs(deployed_rate - BUDGET) > 1e-9:
        raise RuntimeError(f"Deployment budget mismatch: {deployed_rate} vs {BUDGET}.")

    z = (np.int64(mask_u) >> gh) & 1
    p_corr = (1.0 - q_eff[g_state]) * pi_free[g_state, gy] + q_eff[g_state] * pi_paid[g_state, z, gy]
    row_err = 1.0 - p_corr
    err_sum = np.bincount(gy, weights=row_err, minlength=NUM_CLASSES)
    err_by_y = [float(err_sum[cls] / float(count_y[cls])) for cls in present_y]
    worst_err = max(err_by_y)
    macro_err = sum(err_by_y) / float(len(present_y))
    return float(worst_err), float(macro_err)


def score(state, data):
    if not isinstance(state, dict) or "groups" not in state or not isinstance(state["groups"], dict):
        raise ValueError("Invalid state passed to score.")
    groups, y, m, h, c, _ = _parse_rows(data, require_delta=False)
    unique_groups = sorted(int(g) for g in np.unique(groups).tolist())
    groups_state = state["groups"]
    results = []

    for g in unique_groups:
        g_key = str(g)
        if g_key not in groups_state:
            raise KeyError(f"Group {g} missing from fitted state.")
        g_info = groups_state[g_key]
        g_mask = groups == g
        gy = y[g_mask]
        gm = m[g_mask]
        gh = h[g_mask]
        gc = c[g_mask]
        g_state = 2 * gm + gc

        f_eval = np.bincount(g_state, minlength=NUM_STATES) / float(len(g_state))
        if abs(float(np.sum(f_eval)) - 1.0) > 1e-12:
            raise RuntimeError("Evaluation state frequencies do not sum to 1.")
        count_y = np.bincount(gy, minlength=NUM_CLASSES)
        present_y = [cls for cls in range(NUM_CLASSES) if count_y[cls] > 0]
        if not present_y:
            raise ValueError(f"Group {g} has no present classes in evaluation data.")

        raw_row_err = (gm != gy).astype(np.float64)
        raw_sum = np.bincount(gy, weights=raw_row_err, minlength=NUM_CLASSES)
        raw_err_by_y = [float(raw_sum[cls] / float(count_y[cls])) for cls in present_y]
        worst_raw = max(raw_err_by_y)
        macro_raw = sum(raw_err_by_y) / float(len(present_y))

        worst_a, macro_a = _eval_policy(
            g_info["policy_a"], True, g_state, gy, gh, f_eval, present_y, count_y
        )
        worst_ar, _ = _eval_policy(
            g_info["policy_ar"], True, g_state, gy, gh, f_eval, present_y, count_y
        )
        worst_j, _ = _eval_policy(
            g_info["policy_j"], False, g_state, gy, gh, f_eval, present_y, count_y
        )

        mask_change = int(g_info["mask_change"])
        if mask_change == 0 and abs(worst_ar - worst_a) > 1e-12:
            raise RuntimeError("Copied A/AR policy tie did not yield identical evaluation error.")

        record = {
            "group": int(g),
            "gain_ar": float(worst_ar - worst_a),
            "gain_j": float(worst_j - worst_a),
            "macro_change": float(macro_a - macro_raw),
            "worst_a": float(worst_a),
            "worst_raw": float(worst_raw),
            "dev_gap": float(g_info["dev_gap"]),
            "mask_change": int(mask_change),
        }
        results.append(record)

    _assert_plain_json(results)
    return results
