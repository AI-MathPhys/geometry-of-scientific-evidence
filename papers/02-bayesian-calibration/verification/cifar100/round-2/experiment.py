import json
import math
import numpy as np
from scipy.optimize import linprog

EPS_TIE = 1e-6
EPS_TOL = 1e-7
CHECK_TOL = 1e-6
MAX_STATE_BYTES = 4_000_000

_NUM_CLASSES = 5
_NUM_H = 6
_NUM_MASKS = 31
_NUM_VARS = 81

_MASK_BITS = np.array(
    [[((u >> h) & 1) if h < 5 else 0 for h in range(_NUM_H)] for u in range(1, _NUM_MASKS + 1)],
    dtype=np.int64,
)


def _make_base_eq() -> tuple[np.ndarray, np.ndarray]:
    a_eq = np.zeros((15, _NUM_VARS), dtype=np.float64)
    b_eq = np.zeros(15, dtype=np.float64)
    for m in range(_NUM_CLASSES):
        a_eq[m, m] = 1.0
        a_eq[m, 5 + 5 * m : 5 + 5 * m + 5] = 1.0
        b_eq[m] = 1.0
        for b in range(2):
            row = 5 + 2 * m + b
            a_eq[row, m] = -1.0
            a_eq[row, 30 + 10 * m + 5 * b : 30 + 10 * m + 5 * b + 5] = 1.0
            b_eq[row] = 0.0
    return a_eq, b_eq


_A_EQ_BASE, _B_EQ_BASE = _make_base_eq()
_EYE_5 = np.eye(_NUM_CLASSES, dtype=np.float64)

_EXPECTED_KEYS = frozenset(
    {
        "group",
        "gain_ar_a_25",
        "gain_j_a_25",
        "gain_r_j_25",
        "gain_ar_a_50",
        "worst_a_25",
        "worst_raw",
        "macro_delta_a_25",
        "macro_viol_a_25",
        "macro_viol_ar_25",
        "dev_gap_ar_a_25",
        "dev_sat_short_25",
        "dev_headroom_25",
        "dev_b_star_ar",
        "dev_rank_corr",
        "dev_delta_cal",
        "dev_pred_adv",
    }
)


def _as_rows(data) -> np.ndarray:
    arr = np.asarray(data, dtype=np.int64)
    if arr.ndim != 2 or arr.shape[1] != 4 or arr.shape[0] == 0:
        raise ValueError(f"Expected non-empty (N, 4) integer rows, got shape {arr.shape}")
    if np.any((arr[:, 1] < 0) | (arr[:, 1] >= _NUM_CLASSES)):
        raise ValueError("Class y out of range 0..4")
    if np.any((arr[:, 2] < 0) | (arr[:, 2] >= _NUM_CLASSES)):
        raise ValueError("Model prediction m out of range 0..4")
    if np.any((arr[:, 3] < 0) | (arr[:, 3] >= _NUM_H)):
        raise ValueError("Human label h out of range 0..5")
    return arr


def _build_error_matrix(
    y_classes: np.ndarray,
    p_m_given_y: np.ndarray,
    p_u_mb_given_y: np.ndarray,
) -> np.ndarray:
    k_classes = int(y_classes.size)
    e_mat = np.zeros((k_classes, _NUM_VARS), dtype=np.float64)
    m_idx = np.arange(_NUM_CLASSES)
    for i in range(k_classes):
        y = int(y_classes[i])
        e_mat[i, 5 + 5 * m_idx + y] = -p_m_given_y[i]
        e_mat[i, 30 + 10 * m_idx + y] = -p_u_mb_given_y[i, :, 0]
        e_mat[i, 30 + 10 * m_idx + 5 + y] = -p_u_mb_given_y[i, :, 1]
    return e_mat


def _compute_stats(rows: np.ndarray) -> dict:
    y_col = rows[:, 1]
    m_col = rows[:, 2]
    h_col = rows[:, 3]
    y_classes = np.unique(y_col)
    k_classes = int(y_classes.size)
    n_total = int(rows.shape[0])

    m_counts = np.bincount(m_col, minlength=_NUM_CLASSES).astype(np.int64)
    p_m = m_counts.astype(np.float64) / float(n_total)

    mh_counts = np.zeros((_NUM_CLASSES, _NUM_H), dtype=np.int64)
    np.add.at(mh_counts, (m_col, h_col), 1)

    p_mh_given_y = np.zeros((k_classes, _NUM_CLASSES, _NUM_H), dtype=np.float64)
    n_by_y = np.zeros(k_classes, dtype=np.int64)
    for i in range(k_classes):
        y = int(y_classes[i])
        sel = y_col == y
        n_y = int(np.sum(sel))
        n_by_y[i] = n_y
        counts_y = np.zeros((_NUM_CLASSES, _NUM_H), dtype=np.int64)
        np.add.at(counts_y, (m_col[sel], h_col[sel]), 1)
        p_mh_given_y[i] = counts_y.astype(np.float64) / float(n_y)

    p_m_given_y = p_mh_given_y.sum(axis=2)
    macro_raw = float(
        np.mean([1.0 - p_m_given_y[i, int(y_classes[i])] for i in range(k_classes)])
    )

    # Precompute mask-conditional distributions and counts for all u=1..31
    p_u_mb_all = np.zeros((_NUM_MASKS, k_classes, _NUM_CLASSES, 2), dtype=np.float64)
    mb_counts_all = np.zeros((_NUM_MASKS, _NUM_CLASSES, 2), dtype=np.int64)
    e_mats = []
    for u_idx in range(_NUM_MASKS):
        bits = _MASK_BITS[u_idx].astype(np.float64)
        p_b1 = np.tensordot(p_mh_given_y, bits, axes=([2], [0]))
        p_b0 = np.maximum(p_m_given_y - p_b1, 0.0)
        p_u_mb_all[u_idx, :, :, 0] = p_b0
        p_u_mb_all[u_idx, :, :, 1] = p_b1

        bits_int = _MASK_BITS[u_idx]
        c_b1 = mh_counts @ bits_int
        c_b0 = m_counts - c_b1
        mb_counts_all[u_idx, :, 0] = c_b0
        mb_counts_all[u_idx, :, 1] = c_b1

        e_mats.append(_build_error_matrix(y_classes, p_m_given_y, p_u_mb_all[u_idx]))

    return {
        "y_col": y_col,
        "m_col": m_col,
        "h_col": h_col,
        "y_classes": y_classes,
        "k_classes": k_classes,
        "n_by_y": n_by_y,
        "m_counts": m_counts,
        "p_m": p_m,
        "p_m_given_y": p_m_given_y,
        "p_u_mb_all": p_u_mb_all,
        "mb_counts_all": mb_counts_all,
        "e_mats": e_mats,
        "macro_raw": macro_raw,
    }


def _knapsack_bound(
    p_m_given_y: np.ndarray,
    p_u_mb_given_y: np.ndarray,
    p_m: np.ndarray,
    budget: float,
) -> float:
    k_classes = int(p_m_given_y.shape[0])
    c_m = np.max(p_m_given_y, axis=0)
    d_m = np.max(p_u_mb_given_y, axis=0).sum(axis=1)
    gain_m = np.maximum(d_m - c_m, 0.0)
    active = [m for m in range(_NUM_CLASSES) if p_m[m] > 0.0]
    active.sort(key=lambda m: (-float(gain_m[m] / p_m[m]), m))
    q_m = np.zeros(_NUM_CLASSES, dtype=np.float64)
    rem = float(budget)
    for m in active:
        if rem <= 0.0:
            break
        pm = float(p_m[m])
        if pm <= rem:
            q_m[m] = 1.0
            rem -= pm
        else:
            q_m[m] = rem / pm
            rem = 0.0
    achieved = float(np.sum((1.0 - q_m) * c_m + q_m * d_m))
    return 1.0 - achieved / float(k_classes)


def _verify_knapsack_unit_test() -> None:
    # 5-class noiseless human label (h=y) with uninformative CLIP m gives L(0.5)=0.70
    p_m_unif = np.full(_NUM_CLASSES, 0.2, dtype=np.float64)
    p_m_given_y_unif = np.full((_NUM_CLASSES, _NUM_CLASSES), 0.2, dtype=np.float64)
    p_u_mb_unif = np.zeros((_NUM_CLASSES, _NUM_CLASSES, 2), dtype=np.float64)
    # Mask u=1: b=1 for y=0, b=0 for y=1..4
    p_u_mb_unif[0, :, 1] = 0.2
    p_u_mb_unif[1:, :, 0] = 0.2
    val_unif = _knapsack_bound(p_m_given_y_unif, p_u_mb_unif, p_m_unif, 0.5)
    if abs(val_unif - 0.70) > 1e-12:
        raise AssertionError(f"5-class noiseless uniform unit test failed: L(0.5)={val_unif}")

    p_m_const = np.array([1.0, 0.0, 0.0, 0.0, 0.0], dtype=np.float64)
    p_m_given_y_const = np.zeros((_NUM_CLASSES, _NUM_CLASSES), dtype=np.float64)
    p_m_given_y_const[:, 0] = 1.0
    p_u_mb_const = np.zeros((_NUM_CLASSES, _NUM_CLASSES, 2), dtype=np.float64)
    p_u_mb_const[0, 0, 1] = 1.0
    p_u_mb_const[1:, 0, 0] = 1.0
    val_const = _knapsack_bound(p_m_given_y_const, p_u_mb_const, p_m_const, 0.5)
    if abs(val_const - 0.70) > 1e-12:
        raise AssertionError(f"5-class noiseless constant unit test failed: L(0.5)={val_const}")


def _solve_lp(
    c: np.ndarray,
    a_ub: np.ndarray,
    b_ub: np.ndarray,
    a_eq: np.ndarray,
    b_eq: np.ndarray,
    bounds: list[tuple[float, float]],
):
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if res.status != 0 or res.x is None or not np.all(np.isfinite(res.x)):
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
    if res.status != 0 or res.x is None or not np.all(np.isfinite(res.x)):
        raise RuntimeError(f"HiGHS LP failed after retry (status={res.status}): {res.message}")
    return res


def _make_eq_and_bounds(
    p_m: np.ndarray,
    budget: float,
    fixed_q: bool,
    use_t: bool,
) -> tuple[np.ndarray, np.ndarray, list[tuple[float, float]]]:
    b_val = float(budget)
    if fixed_q:
        a_eq = _A_EQ_BASE
        b_eq = _B_EQ_BASE
        q_bounds = [(b_val, b_val)] * _NUM_CLASSES
        u_hi = 1.0 - b_val
        v_hi = b_val
        bounds = q_bounds + [(0.0, u_hi)] * 25 + [(0.0, v_hi)] * 50 + [(0.0, 1.0 if use_t else 0.0)]
    else:
        a_eq = np.vstack([_A_EQ_BASE, np.zeros((1, _NUM_VARS), dtype=np.float64)])
        a_eq[15, 0:_NUM_CLASSES] = p_m
        b_eq = np.empty(16, dtype=np.float64)
        b_eq[:15] = _B_EQ_BASE
        b_eq[15] = b_val
        q_bounds = [(0.0, 1.0) if p_m[m] > 0.0 else (b_val, b_val) for m in range(_NUM_CLASSES)]
        bounds = q_bounds + [(0.0, 1.0)] * 75 + [(0.0, 1.0 if use_t else 0.0)]
    return a_eq, b_eq, bounds


def _solve_stage1(
    e_mat: np.ndarray,
    p_m: np.ndarray,
    budget: float,
    fixed_q: bool,
    macro_cap: float,
) -> tuple[float, np.ndarray]:
    k_classes = int(e_mat.shape[0])
    c = np.zeros(_NUM_VARS, dtype=np.float64)
    c[80] = 1.0
    a_ub = np.zeros((k_classes + 1, _NUM_VARS), dtype=np.float64)
    a_ub[:k_classes] = e_mat
    a_ub[:k_classes, 80] = -1.0
    a_ub[k_classes] = e_mat.mean(axis=0)
    b_ub = np.empty(k_classes + 1, dtype=np.float64)
    b_ub[:k_classes] = -1.0
    b_ub[k_classes] = float(macro_cap) - 1.0
    a_eq, b_eq, bounds = _make_eq_and_bounds(p_m, budget, fixed_q, use_t=True)
    res = _solve_lp(c, a_ub, b_ub, a_eq, b_eq, bounds)
    t_opt = float(np.clip(res.fun, 0.0, 1.0))
    return t_opt, res.x


def _solve_stage2(
    e_mat: np.ndarray,
    p_m: np.ndarray,
    budget: float,
    fixed_q: bool,
    t_bound: float,
    macro_cap: float,
) -> tuple[float, np.ndarray]:
    k_classes = int(e_mat.shape[0])
    macro_row = e_mat.mean(axis=0)
    c = macro_row.copy()
    a_ub = np.vstack([e_mat, macro_row[None, :]])
    b_ub = np.empty(k_classes + 1, dtype=np.float64)
    b_ub[:k_classes] = (float(t_bound) + EPS_TOL) - 1.0
    b_ub[k_classes] = float(macro_cap) - 1.0
    a_eq, b_eq, bounds = _make_eq_and_bounds(p_m, budget, fixed_q, use_t=False)
    res = _solve_lp(c, a_ub, b_ub, a_eq, b_eq, bounds)
    macro_opt = 1.0 + float(np.dot(macro_row, res.x))
    return macro_opt, res.x


def _solve_policy_s(
    e_mat: np.ndarray,
    t_f_star: float,
    t_p_u: float,
    macro_cap: float,
) -> float:
    k_classes = int(e_mat.shape[0])
    e0_mat = np.zeros_like(e_mat)
    e0_mat[:, 5:30] = 2.0 * e_mat[:, 5:30]
    e1_mat = np.zeros_like(e_mat)
    e1_mat[:, 30:80] = 2.0 * e_mat[:, 30:80]

    c = np.zeros(_NUM_VARS, dtype=np.float64)
    c[80] = 1.0

    n_ub = 3 * k_classes + 2
    a_ub = np.zeros((n_ub, _NUM_VARS), dtype=np.float64)
    b_ub = np.empty(n_ub, dtype=np.float64)

    a_ub[0:k_classes] = e_mat
    a_ub[0:k_classes, 80] = -1.0
    b_ub[0:k_classes] = -1.0

    a_ub[k_classes : 2 * k_classes] = e0_mat
    b_ub[k_classes : 2 * k_classes] = (float(t_f_star) + EPS_TOL) - 1.0

    a_ub[2 * k_classes] = e0_mat.mean(axis=0)
    b_ub[2 * k_classes] = float(macro_cap) - 1.0

    a_ub[2 * k_classes + 1 : 3 * k_classes + 1] = e1_mat
    b_ub[2 * k_classes + 1 : 3 * k_classes + 1] = (float(t_p_u) + EPS_TOL) - 1.0

    a_ub[3 * k_classes + 1] = e1_mat.mean(axis=0)
    b_ub[3 * k_classes + 1] = float(macro_cap) - 1.0

    bounds = [(0.5, 0.5)] * _NUM_CLASSES + [(0.0, 0.5)] * 75 + [(0.0, 1.0)]
    res = _solve_lp(c, a_ub, b_ub, _A_EQ_BASE, _B_EQ_BASE, bounds)
    return float(np.clip(res.fun, 0.0, 1.0))


def _solve_b_star(
    e_mat: np.ndarray,
    p_m: np.ndarray,
    t_p_u: float,
    macro_cap: float,
) -> float:
    k_classes = int(e_mat.shape[0])
    macro_row = e_mat.mean(axis=0)
    c = np.zeros(_NUM_VARS, dtype=np.float64)
    c[0:_NUM_CLASSES] = p_m

    a_ub = np.vstack([e_mat, macro_row[None, :]])
    b_ub = np.empty(k_classes + 1, dtype=np.float64)
    b_ub[:k_classes] = (float(t_p_u) + EPS_TOL) - 1.0
    b_ub[k_classes] = float(macro_cap) - 1.0

    q_bounds = [(0.0, 1.0) if p_m[m] > 0.0 else (0.0, 0.0) for m in range(_NUM_CLASSES)]
    bounds = q_bounds + [(0.0, 1.0)] * 75 + [(0.0, 0.0)]
    res = _solve_lp(c, a_ub, b_ub, _A_EQ_BASE, _B_EQ_BASE, bounds)
    b_star = float(np.dot(p_m, res.x[0:_NUM_CLASSES]))
    if b_star < -CHECK_TOL or b_star > 1.0 + CHECK_TOL:
        raise AssertionError(f"Invalid b_star={b_star}")
    return float(np.clip(b_star, 0.0, 1.0))


def _recover_policy(
    mask: int,
    x_sol: np.ndarray,
    stats: dict,
    budget: float,
    adaptive: bool,
) -> dict:
    q = np.clip(x_sol[0:_NUM_CLASSES].astype(np.float64), 0.0, 1.0)
    if not adaptive:
        q = np.full(_NUM_CLASSES, float(budget), dtype=np.float64)
    u_arr = x_sol[5:30].reshape(_NUM_CLASSES, _NUM_CLASSES)
    v_arr = x_sol[30:80].reshape(_NUM_CLASSES, 2, _NUM_CLASSES)
    m_counts = stats["m_counts"]
    mb_counts = stats["mb_counts_all"][mask - 1]

    k0 = np.zeros((_NUM_CLASSES, _NUM_CLASSES), dtype=np.float64)
    k1 = np.zeros((_NUM_CLASSES, 2, _NUM_CLASSES), dtype=np.float64)

    for m in range(_NUM_CLASSES):
        if (1.0 - q[m]) > 1e-9 and m_counts[m] > 0:
            row = np.maximum(u_arr[m] / (1.0 - q[m]), 0.0)
            s = float(row.sum())
            k0[m] = row / s if s > 1e-12 else _EYE_5[m]
        else:
            k0[m] = _EYE_5[m]

        for b in range(2):
            if q[m] > 1e-9 and mb_counts[m, b] > 0:
                row = np.maximum(v_arr[m, b] / q[m], 0.0)
                s = float(row.sum())
                k1[m, b] = row / s if s > 1e-12 else _EYE_5[m]
            else:
                k1[m, b] = _EYE_5[m]

    pol = {
        "mask": int(mask),
        "budget": float(budget),
        "adaptive": bool(adaptive),
        "q": q,
        "k0": k0,
        "k1": k1,
    }
    _validate_policy(pol)
    r_dev = float(np.dot(stats["p_m"], q))
    if abs(r_dev - float(budget)) > CHECK_TOL:
        raise AssertionError(f"Dev budget constraint violated: |{r_dev} - {budget}| > {CHECK_TOL}")
    return pol


def _copy_policy(pol: dict) -> dict:
    return {
        "mask": int(pol["mask"]),
        "budget": float(pol["budget"]),
        "adaptive": bool(pol["adaptive"]),
        "q": pol["q"].copy(),
        "k0": pol["k0"].copy(),
        "k1": pol["k1"].copy(),
    }


def _validate_policy(pol: dict) -> None:
    mask = int(pol["mask"])
    if mask < 1 or mask > _NUM_MASKS:
        raise AssertionError(f"Invalid mask {mask}")
    q = np.asarray(pol["q"], dtype=np.float64)
    k0 = np.asarray(pol["k0"], dtype=np.float64)
    k1 = np.asarray(pol["k1"], dtype=np.float64)
    if q.shape != (_NUM_CLASSES,) or k0.shape != (_NUM_CLASSES, _NUM_CLASSES) or k1.shape != (_NUM_CLASSES, 2, _NUM_CLASSES):
        raise AssertionError("Invalid policy tensor shapes")
    if not (np.all(np.isfinite(q)) and np.all(np.isfinite(k0)) and np.all(np.isfinite(k1))):
        raise AssertionError("Non-finite values in policy")
    if np.any(q < -1e-12) or np.any(q > 1.0 + 1e-12):
        raise AssertionError("Routing probability q out of [0, 1]")
    if np.any(k0 < -1e-12) or not np.allclose(k0.sum(axis=1), 1.0, atol=1e-9):
        raise AssertionError("K0 rows are not stochastic")
    if np.any(k1 < -1e-12) or not np.allclose(k1.sum(axis=2), 1.0, atol=1e-9):
        raise AssertionError("K1 rows are not stochastic")


def _rebalance_q(q_dev: np.ndarray, m_eval: np.ndarray, budget: float) -> np.ndarray:
    p_eval = np.bincount(m_eval, minlength=_NUM_CLASSES).astype(np.float64) / float(m_eval.size)
    r = float(np.dot(p_eval, q_dev))
    b_val = float(budget)
    if abs(r - b_val) <= 1e-12:
        q_eval = q_dev.copy()
    elif r > b_val:
        q_eval = (b_val / r) * q_dev
    else:
        q_eval = 1.0 - ((1.0 - b_val) / (1.0 - r)) * (1.0 - q_dev)
    if np.any(q_eval < -1e-12) or np.any(q_eval > 1.0 + 1e-12):
        raise AssertionError("Rebalanced q out of [0, 1]")
    q_eval = np.clip(q_eval, 0.0, 1.0)
    r_after = float(np.dot(p_eval, q_eval))
    if abs(r_after - b_val) > 1e-12:
        raise AssertionError(f"Rebalancing failed: |{r_after} - {b_val}| > 1e-12")
    return q_eval


def _policy_losses(
    y_col: np.ndarray,
    m_col: np.ndarray,
    h_col: np.ndarray,
    mask: int,
    q: np.ndarray,
    k0: np.ndarray,
    k1: np.ndarray,
) -> np.ndarray:
    b_col = _MASK_BITS[mask - 1, h_col]
    q_row = q[m_col]
    p_correct = (1.0 - q_row) * k0[m_col, y_col] + q_row * k1[m_col, b_col, y_col]
    return 1.0 - p_correct


def _worst_and_macro(
    losses: np.ndarray,
    y_col: np.ndarray,
    y_classes: np.ndarray,
) -> tuple[float, float]:
    means = np.array([float(losses[y_col == int(y)].mean()) for y in y_classes], dtype=np.float64)
    return float(np.max(means)), float(np.mean(means))


def _select_best_stage2(
    candidates: list[int],
    stage1_vals: dict[int, float],
    stage2_cache: dict[int, tuple[float, np.ndarray]],
    stats: dict,
    budget: float,
    fixed_q: bool,
    macro_cap: float,
) -> tuple[int, np.ndarray]:
    best_macro = math.inf
    for u in candidates:
        if u not in stage2_cache:
            m_val, x_sol = _solve_stage2(
                e_mat=stats["e_mats"][u - 1],
                p_m=stats["p_m"],
                budget=budget,
                fixed_q=fixed_q,
                t_bound=stage1_vals[u],
                macro_cap=macro_cap,
            )
            stage2_cache[u] = (m_val, x_sol)
        if stage2_cache[u][0] < best_macro:
            best_macro = stage2_cache[u][0]
    tied = [u for u in candidates if stage2_cache[u][0] <= best_macro + EPS_TIE]
    chosen_u = min(tied)
    return chosen_u, stage2_cache[chosen_u][1]


def _average_ranks(arr: np.ndarray) -> np.ndarray:
    n = int(arr.size)
    order = np.argsort(arr, kind="mergesort")
    sorted_arr = arr[order]
    ranks = np.empty(n, dtype=np.float64)
    i = 0
    while i < n:
        j = i + 1
        while j < n and sorted_arr[j] == sorted_arr[i]:
            j += 1
        avg_rank = 0.5 * float(i + j - 1) + 1.0
        ranks[order[i:j]] = avg_rank
        i = j
    return ranks


def _spearman_corr(a: np.ndarray, b: np.ndarray) -> float:
    a_r = np.round(a, 10)
    b_r = np.round(b, 10)
    const_a = bool(np.ptp(a_r) == 0.0)
    const_b = bool(np.ptp(b_r) == 0.0)
    if const_a and const_b:
        return 1.0
    if const_a or const_b:
        return 0.0
    ra = _average_ranks(a_r)
    rb = _average_ranks(b_r)
    da = ra - ra.mean()
    db = rb - rb.mean()
    denom = math.sqrt(float(np.dot(da, da) * np.dot(db, db)))
    if denom <= 0.0:
        return 0.0
    return float(np.clip(float(np.dot(da, db)) / denom, -1.0, 1.0))


def _compute_delta_cal(rows_g: np.ndarray, y_classes: np.ndarray, seed: int, g: int) -> float:
    y_col = rows_g[:, 1]
    k_classes = int(y_classes.size)
    idx_by_y = [np.flatnonzero(y_col == int(y)) for y in y_classes]
    if any(int(idx.size) < 2 for idx in idx_by_y):
        return 0.0

    rng = np.random.default_rng(int(seed) * 1009 + int(g))
    tr_parts = []
    val_parts = []
    for idx in idx_by_y:
        perm = rng.permutation(idx)
        n_tr = int(idx.size) // 2
        tr_parts.append(perm[:n_tr])
        val_parts.append(perm[n_tr:])
    tr_rows = rows_g[np.concatenate(tr_parts)]
    val_rows = rows_g[np.concatenate(val_parts)]

    tr_stats = _compute_stats(tr_rows)
    macro_cap_tr = tr_stats["macro_raw"] + 0.01

    l_tr = np.array(
        [
            _knapsack_bound(
                tr_stats["p_m_given_y"],
                tr_stats["p_u_mb_all"][u - 1],
                tr_stats["p_m"],
                0.25,
            )
            for u in range(1, _NUM_MASKS + 1)
        ],
        dtype=np.float64,
    )
    order = sorted(range(1, _NUM_MASKS + 1), key=lambda u: (float(l_tr[u - 1]), u))

    inc = math.inf
    v_tr: dict[int, float] = {}
    for u in order:
        if float(l_tr[u - 1]) > inc + EPS_TIE + 1e-8:
            break
        v_u, _ = _solve_stage1(tr_stats["e_mats"][u - 1], tr_stats["p_m"], 0.25, False, macro_cap_tr)
        if float(l_tr[u - 1]) > v_u + CHECK_TOL:
            raise AssertionError(f"Knapsack bound violated on D_tr: L={l_tr[u - 1]} > V={v_u}")
        v_tr[u] = v_u
        if v_u < inc:
            inc = v_u

    tied_u = [u for u, val in v_tr.items() if val <= inc + EPS_TIE]
    s2_cache: dict[int, tuple[float, np.ndarray]] = {}
    mask_cal, x_cal = _select_best_stage2(
        candidates=tied_u,
        stage1_vals=v_tr,
        stage2_cache=s2_cache,
        stats=tr_stats,
        budget=0.25,
        fixed_q=False,
        macro_cap=macro_cap_tr,
    )
    pol_cal = _recover_policy(mask_cal, x_cal, tr_stats, 0.25, adaptive=True)

    l_tr_cal = _policy_losses(
        tr_rows[:, 1],
        tr_rows[:, 2],
        tr_rows[:, 3],
        pol_cal["mask"],
        pol_cal["q"],
        pol_cal["k0"],
        pol_cal["k1"],
    )
    l_tr_raw = (tr_rows[:, 2] != tr_rows[:, 1]).astype(np.float64)
    _, macro_tr_cal = _worst_and_macro(l_tr_cal, tr_rows[:, 1], y_classes)
    _, macro_raw_tr = _worst_and_macro(l_tr_raw, tr_rows[:, 1], y_classes)

    q_val = _rebalance_q(pol_cal["q"], val_rows[:, 2], 0.25)
    l_val_cal = _policy_losses(
        val_rows[:, 1],
        val_rows[:, 2],
        val_rows[:, 3],
        pol_cal["mask"],
        q_val,
        pol_cal["k0"],
        pol_cal["k1"],
    )
    l_val_raw = (val_rows[:, 2] != val_rows[:, 1]).astype(np.float64)
    _, macro_val_cal = _worst_and_macro(l_val_cal, val_rows[:, 1], y_classes)
    _, macro_raw_val = _worst_and_macro(l_val_raw, val_rows[:, 1], y_classes)

    opt_cal = max(0.0, (macro_val_cal - macro_raw_val) - (macro_tr_cal - macro_raw_tr))

    d_val = l_val_cal - l_val_raw
    y_val = val_rows[:, 1]
    val_counts = [int(np.sum(y_val == int(y))) for y in y_classes]
    if any(n_vy < 2 for n_vy in val_counts):
        se_val = 0.0
    else:
        var_sum = 0.0
        denom_k2 = float(k_classes * k_classes)
        for y, n_vy in zip(y_classes, val_counts):
            v_y = float(np.var(d_val[y_val == int(y)], ddof=1))
            var_sum += v_y / (denom_k2 * float(n_vy))
        se_val = math.sqrt(max(var_sum, 0.0))

    delta_cal = float(np.clip(0.01 - opt_cal - 0.5 * se_val / math.sqrt(2.0), 0.0, 0.01))
    return delta_cal


def _serialize_policy(pol: dict) -> dict:
    return {
        "mask": int(pol["mask"]),
        "budget": float(pol["budget"]),
        "adaptive": bool(pol["adaptive"]),
        "q": [float(v) for v in pol["q"].tolist()],
        "k0": [[float(v) for v in row] for row in pol["k0"].tolist()],
        "k1": [[[float(v) for v in row] for row in b_mat] for b_mat in pol["k1"].tolist()],
    }


def _fit_group(rows_g: np.ndarray, seed: int, g: int) -> dict:
    stats = _compute_stats(rows_g)
    y_classes = stats["y_classes"]
    p_m = stats["p_m"]
    e_mats = stats["e_mats"]

    # (1) Split-calibrated macro guard
    delta_cal = _compute_delta_cal(rows_g, y_classes, seed, g)
    macro_cap = stats["macro_raw"] + delta_cal

    # Knapsack lower bounds L_u(0.25)
    l_25 = np.array(
        [
            _knapsack_bound(stats["p_m_given_y"], stats["p_u_mb_all"][u - 1], p_m, 0.25)
            for u in range(1, _NUM_MASKS + 1)
        ],
        dtype=np.float64,
    )

    # (2) Full-dev F (q=0) and P(1..31) (q=1)
    t_f_star, _ = _solve_stage1(e_mats[0], p_m, 0.0, fixed_q=True, macro_cap=macro_cap)
    t_p_arr = np.empty(_NUM_MASKS, dtype=np.float64)
    for u in range(1, _NUM_MASKS + 1):
        t_p_u, _ = _solve_stage1(e_mats[u - 1], p_m, 1.0, fixed_q=True, macro_cap=macro_cap)
        t_p_arr[u - 1] = t_p_u
    t_p_star_star = float(np.min(t_p_arr))
    u_p = [u for u in range(1, _NUM_MASKS + 1) if float(t_p_arr[u - 1]) <= t_p_star_star + EPS_TIE]

    # Policy S over U_P -> budget-independent U_S
    t_s_map: dict[int, float] = {}
    for u in u_p:
        t_s_map[u] = _solve_policy_s(e_mats[u - 1], t_f_star, float(t_p_arr[u - 1]), macro_cap)
    t_s_star_star = min(t_s_map.values())
    u_s = [u for u in u_p if t_s_map[u] <= t_s_star_star + EPS_TIE]
    u_s_set = set(u_s)

    # A_25 (all 31 masks) and AR_25 (reusing V_u(0.25) on U_S)
    v_25_arr = np.empty(_NUM_MASKS, dtype=np.float64)
    v_25_map: dict[int, float] = {}
    for u in range(1, _NUM_MASKS + 1):
        v_u, _ = _solve_stage1(e_mats[u - 1], p_m, 0.25, fixed_q=False, macro_cap=macro_cap)
        v_25_arr[u - 1] = v_u
        v_25_map[u] = v_u
        if float(t_p_arr[u - 1]) > v_u + CHECK_TOL:
            raise AssertionError(f"Nesting failed: t_P*({u})={t_p_arr[u - 1]} > V_u(0.25)={v_u}")
        if v_u > t_f_star + CHECK_TOL:
            raise AssertionError(f"Nesting failed: V_u(0.25)={v_u} > t_F*={t_f_star}")
        if float(l_25[u - 1]) > v_u + CHECK_TOL:
            raise AssertionError(f"Knapsack bound failed: L_u(0.25)={l_25[u - 1]} > V_u(0.25)={v_u}")

    s2_cache_25: dict[int, tuple[float, np.ndarray]] = {}
    t_star_ar25 = min(v_25_map[u] for u in u_s)
    c_ar25 = [u for u in u_s if v_25_map[u] <= t_star_ar25 + EPS_TIE]
    mask_ar25, x_ar25 = _select_best_stage2(
        c_ar25, v_25_map, s2_cache_25, stats, 0.25, False, macro_cap
    )
    pol_ar25 = _recover_policy(mask_ar25, x_ar25, stats, 0.25, adaptive=True)

    t_star_a25 = float(np.min(v_25_arr))
    c1_a25 = [u for u in range(1, _NUM_MASKS + 1) if v_25_map[u] <= t_star_a25 + EPS_TIE]
    c1_a25_us = [u for u in c1_a25 if u in u_s_set]
    c2_a25 = c1_a25_us if c1_a25_us else c1_a25
    mask_a25, x_a25 = _select_best_stage2(
        c2_a25, v_25_map, s2_cache_25, stats, 0.25, False, macro_cap
    )
    if mask_a25 == mask_ar25:
        pol_a25 = _copy_policy(pol_ar25)
    else:
        pol_a25 = _recover_policy(mask_a25, x_a25, stats, 0.25, adaptive=True)

    # R_25 (fixed q=0.25 on U_S) and J_25 (fixed q=0.25 pruned by V_u(0.25))
    t_fix25_map: dict[int, float] = {}
    for u in u_s:
        t_u, _ = _solve_stage1(e_mats[u - 1], p_m, 0.25, fixed_q=True, macro_cap=macro_cap)
        if v_25_map[u] > t_u + CHECK_TOL:
            raise AssertionError(f"Nesting failed: V_u(0.25)={v_25_map[u]} > t_fix({u})={t_u}")
        t_fix25_map[u] = t_u

    s2_cache_fix25: dict[int, tuple[float, np.ndarray]] = {}
    t_star_r25 = min(t_fix25_map[u] for u in u_s)
    c_r25 = [u for u in u_s if t_fix25_map[u] <= t_star_r25 + EPS_TIE]
    mask_r25, x_r25 = _select_best_stage2(
        c_r25, t_fix25_map, s2_cache_fix25, stats, 0.25, True, macro_cap
    )
    pol_r25 = _recover_policy(mask_r25, x_r25, stats, 0.25, adaptive=False)

    inc_j = t_star_r25
    rem_j = sorted([u for u in range(1, _NUM_MASKS + 1) if u not in u_s_set], key=lambda u: (v_25_map[u], u))
    for u in rem_j:
        if v_25_map[u] > inc_j + EPS_TIE + 1e-8:
            break
        t_u, _ = _solve_stage1(e_mats[u - 1], p_m, 0.25, fixed_q=True, macro_cap=macro_cap)
        if v_25_map[u] > t_u + CHECK_TOL:
            raise AssertionError(f"Nesting failed: V_u(0.25)={v_25_map[u]} > t_fix({u})={t_u}")
        t_fix25_map[u] = t_u
        if t_u < inc_j:
            inc_j = t_u

    t_star_j25 = inc_j
    c1_j25 = [u for u, val in t_fix25_map.items() if val <= t_star_j25 + EPS_TIE]
    c1_j25_us = [u for u in c1_j25 if u in u_s_set]
    c2_j25 = c1_j25_us if c1_j25_us else c1_j25
    mask_j25, x_j25 = _select_best_stage2(
        c2_j25, t_fix25_map, s2_cache_fix25, stats, 0.25, True, macro_cap
    )
    if mask_j25 == mask_r25:
        pol_j25 = _copy_policy(pol_r25)
    else:
        pol_j25 = _recover_policy(mask_j25, x_j25, stats, 0.25, adaptive=False)

    # Paired anchor AR_50 and A_50 at B=0.50 under identical macro_cap and U_S
    v_50_map: dict[int, float] = {}
    for u in u_s:
        v_u50, _ = _solve_stage1(e_mats[u - 1], p_m, 0.50, fixed_q=False, macro_cap=macro_cap)
        v_50_map[u] = v_u50
    t_star_ar50 = min(v_50_map[u] for u in u_s)
    inc_50 = t_star_ar50
    rem_50 = sorted([u for u in range(1, _NUM_MASKS + 1) if u not in u_s_set], key=lambda u: (float(t_p_arr[u - 1]), u))
    for u in rem_50:
        if float(t_p_arr[u - 1]) > inc_50 + EPS_TIE + 1e-8:
            break
        v_u50, _ = _solve_stage1(e_mats[u - 1], p_m, 0.50, fixed_q=False, macro_cap=macro_cap)
        v_50_map[u] = v_u50
        if v_u50 < inc_50:
            inc_50 = v_u50

    # Verify nesting and convexity for all evaluated B=0.50 masks
    for u, v_u50 in v_50_map.items():
        t_pu = float(t_p_arr[u - 1])
        v_u25 = v_25_map[u]
        if t_pu > v_u50 + CHECK_TOL or v_u50 > v_u25 + CHECK_TOL:
            raise AssertionError(f"Nesting failed for u={u}: t_P*={t_pu}, V50={v_u50}, V25={v_u25}")
        if v_u25 > 0.5 * (t_f_star + v_u50) + CHECK_TOL:
            raise AssertionError(f"Upper convexity failed for u={u}: V25={v_u25}, avg={(t_f_star + v_u50) / 2.0}")
        if v_u25 < 1.5 * v_u50 - 0.5 * t_pu - CHECK_TOL:
            raise AssertionError(f"Lower convexity failed for u={u}: V25={v_u25}, rhs={1.5 * v_u50 - 0.5 * t_pu}")

    s2_cache_50: dict[int, tuple[float, np.ndarray]] = {}
    c_ar50 = [u for u in u_s if v_50_map[u] <= t_star_ar50 + EPS_TIE]
    mask_ar50, x_ar50 = _select_best_stage2(
        c_ar50, v_50_map, s2_cache_50, stats, 0.50, False, macro_cap
    )
    pol_ar50 = _recover_policy(mask_ar50, x_ar50, stats, 0.50, adaptive=True)

    t_star_a50 = inc_50
    c1_a50 = [u for u, val in v_50_map.items() if val <= t_star_a50 + EPS_TIE]
    c1_a50_us = [u for u in c1_a50 if u in u_s_set]
    c2_a50 = c1_a50_us if c1_a50_us else c1_a50
    mask_a50, x_a50 = _select_best_stage2(
        c2_a50, v_50_map, s2_cache_50, stats, 0.50, False, macro_cap
    )
    if mask_a50 == mask_ar50:
        pol_a50 = _copy_policy(pol_ar50)
    else:
        pol_a50 = _recover_policy(mask_a50, x_a50, stats, 0.50, adaptive=True)

    # Stage-1 policy nesting checks
    if t_star_a25 > t_star_ar25 + CHECK_TOL or t_star_ar25 > t_star_r25 + CHECK_TOL:
        raise AssertionError("Stage-1 nesting t_A <= t_AR <= t_R failed")
    if t_star_a25 > t_star_j25 + CHECK_TOL or t_star_j25 > t_star_r25 + CHECK_TOL:
        raise AssertionError("Stage-1 nesting t_A <= t_J <= t_R failed")
    if t_star_a50 > t_star_ar50 + CHECK_TOL:
        raise AssertionError("Stage-1 nesting t_A50 <= t_AR50 failed")

    # dev_b_star_ar
    dev_b_star_ar = min(
        _solve_b_star(e_mats[u - 1], p_m, float(t_p_arr[u - 1]), macro_cap) for u in u_s
    )

    # Evaluate frozen dev policies for dev diagnostics and nesting verification
    y_col = stats["y_col"]
    m_col = stats["m_col"]
    h_col = stats["h_col"]

    l_a25 = _policy_losses(y_col, m_col, h_col, pol_a25["mask"], pol_a25["q"], pol_a25["k0"], pol_a25["k1"])
    l_ar25 = _policy_losses(y_col, m_col, h_col, pol_ar25["mask"], pol_ar25["q"], pol_ar25["k0"], pol_ar25["k1"])
    l_j25 = _policy_losses(y_col, m_col, h_col, pol_j25["mask"], pol_j25["q"], pol_j25["k0"], pol_j25["k1"])
    l_r25 = _policy_losses(y_col, m_col, h_col, pol_r25["mask"], pol_r25["q"], pol_r25["k0"], pol_r25["k1"])

    t_dev_a25, _ = _worst_and_macro(l_a25, y_col, y_classes)
    t_dev_ar25, _ = _worst_and_macro(l_ar25, y_col, y_classes)
    t_dev_j25, _ = _worst_and_macro(l_j25, y_col, y_classes)
    t_dev_r25, _ = _worst_and_macro(l_r25, y_col, y_classes)

    if t_dev_a25 > t_dev_ar25 + CHECK_TOL or t_dev_ar25 > t_dev_r25 + CHECK_TOL:
        raise AssertionError("Frozen dev nesting t_A <= t_AR <= t_R failed")
    if t_dev_a25 > t_dev_j25 + CHECK_TOL or t_dev_j25 > t_dev_r25 + CHECK_TOL:
        raise AssertionError("Frozen dev nesting t_A <= t_J <= t_R failed")

    dev_gap_ar_a_25 = float(t_dev_ar25 - t_dev_a25)
    dev_sat_short_25 = float(t_dev_ar25 - t_p_star_star)
    min_l_25 = float(np.min(l_25))
    dev_headroom_25 = float(t_dev_ar25 - max(t_p_star_star, min_l_25))
    if dev_gap_ar_a_25 > dev_headroom_25 + CHECK_TOL:
        raise AssertionError(f"Headroom bound failed: gap={dev_gap_ar_a_25} > headroom={dev_headroom_25}")

    dev_rank_corr = _spearman_corr(v_25_arr, t_p_arr)

    diff_dev = l_ar25 - l_a25
    se_list = []
    for y in y_classes:
        d_y = diff_dev[y_col == int(y)]
        if int(d_y.size) <= 1:
            se_list.append(1.0)
        else:
            se_list.append(math.sqrt(max(float(np.var(d_y, ddof=1)), 0.0) / float(d_y.size)))
    se_dev = max(se_list)
    dev_snr = dev_gap_ar_a_25 / max(se_dev, 1e-4)

    dev_pred_adv = int(
        (pol_a25["mask"] not in u_s_set)
        and (dev_gap_ar_a_25 >= 0.01)
        and ((t_dev_j25 - t_dev_a25) >= 0.01)
        and (dev_snr >= 1.5)
    )

    return {
        "policies": {
            "A_25": _serialize_policy(pol_a25),
            "AR_25": _serialize_policy(pol_ar25),
            "J_25": _serialize_policy(pol_j25),
            "R_25": _serialize_policy(pol_r25),
            "A_50": _serialize_policy(pol_a50),
            "AR_50": _serialize_policy(pol_ar50),
        },
        "dev_metrics": {
            "dev_gap_ar_a_25": float(dev_gap_ar_a_25),
            "dev_sat_short_25": float(dev_sat_short_25),
            "dev_headroom_25": float(dev_headroom_25),
            "dev_b_star_ar": float(dev_b_star_ar),
            "dev_rank_corr": float(dev_rank_corr),
            "dev_delta_cal": float(delta_cal),
            "dev_pred_adv": int(dev_pred_adv),
        },
    }


def fit(data, seed: int) -> dict:
    _verify_knapsack_unit_test()
    rows = _as_rows(data)
    seed_int = int(seed)
    group_ids = sorted(int(g) for g in np.unique(rows[:, 0]).tolist())
    groups_state = {}
    for g in group_ids:
        rows_g = rows[rows[:, 0] == g]
        groups_state[str(g)] = _fit_group(rows_g, seed_int, g)

    state = {"groups": groups_state}
    encoded = json.dumps(state, allow_nan=False)
    if len(encoded.encode("utf-8")) >= MAX_STATE_BYTES:
        raise AssertionError("Serialized state exceeds 4 MB limit")
    return state


def _eval_frozen_policy(pol_json: dict, rows_g: np.ndarray, y_classes: np.ndarray) -> tuple[float, float]:
    pol = {
        "mask": int(pol_json["mask"]),
        "budget": float(pol_json["budget"]),
        "adaptive": bool(pol_json["adaptive"]),
        "q": np.asarray(pol_json["q"], dtype=np.float64),
        "k0": np.asarray(pol_json["k0"], dtype=np.float64),
        "k1": np.asarray(pol_json["k1"], dtype=np.float64),
    }
    _validate_policy(pol)
    y_col = rows_g[:, 1]
    m_col = rows_g[:, 2]
    h_col = rows_g[:, 3]
    if pol["adaptive"]:
        q_eval = _rebalance_q(pol["q"], m_col, pol["budget"])
    else:
        q_eval = np.full(_NUM_CLASSES, pol["budget"], dtype=np.float64)
        p_eval = np.bincount(m_col, minlength=_NUM_CLASSES).astype(np.float64) / float(m_col.size)
        if abs(float(np.dot(p_eval, q_eval)) - pol["budget"]) > 1e-12:
            raise AssertionError("Constant-budget evaluation rate drifted from B")
    losses = _policy_losses(y_col, m_col, h_col, pol["mask"], q_eval, pol["k0"], pol["k1"])
    return _worst_and_macro(losses, y_col, y_classes)


def score(state: dict, data) -> list[dict]:
    rows = _as_rows(data)
    groups_state = state["groups"]
    group_ids = sorted(int(g) for g in np.unique(rows[:, 0]).tolist())
    results: list[dict] = []

    for g in group_ids:
        key = str(g)
        if key not in groups_state:
            raise KeyError(f"Group {g} not found in fitted state")
        g_state = groups_state[key]
        pols = g_state["policies"]
        dev_m = g_state["dev_metrics"]

        rows_g = rows[rows[:, 0] == g]
        y_col = rows_g[:, 1]
        m_col = rows_g[:, 2]
        y_classes = np.unique(y_col)

        raw_losses = (m_col != y_col).astype(np.float64)
        worst_raw, macro_raw = _worst_and_macro(raw_losses, y_col, y_classes)

        worst_a25, macro_a25 = _eval_frozen_policy(pols["A_25"], rows_g, y_classes)
        worst_ar25, macro_ar25 = _eval_frozen_policy(pols["AR_25"], rows_g, y_classes)
        worst_j25, _ = _eval_frozen_policy(pols["J_25"], rows_g, y_classes)
        worst_r25, _ = _eval_frozen_policy(pols["R_25"], rows_g, y_classes)
        worst_a50, _ = _eval_frozen_policy(pols["A_50"], rows_g, y_classes)
        worst_ar50, _ = _eval_frozen_policy(pols["AR_50"], rows_g, y_classes)

        gain_ar_a_25 = float(worst_ar25 - worst_a25)
        gain_j_a_25 = float(worst_j25 - worst_a25)
        gain_r_j_25 = float(worst_r25 - worst_j25)
        gain_ar_a_50 = float(worst_ar50 - worst_a50)

        if int(pols["A_25"]["mask"]) == int(pols["AR_25"]["mask"]) and gain_ar_a_25 != 0.0:
            raise AssertionError(f"Non-zero gain_ar_a_25={gain_ar_a_25} for identical masks")
        if int(pols["J_25"]["mask"]) == int(pols["R_25"]["mask"]) and gain_r_j_25 != 0.0:
            raise AssertionError(f"Non-zero gain_r_j_25={gain_r_j_25} for identical masks")
        if int(pols["A_50"]["mask"]) == int(pols["AR_50"]["mask"]) and gain_ar_a_50 != 0.0:
            raise AssertionError(f"Non-zero gain_ar_a_50={gain_ar_a_50} for identical masks")

        macro_delta_a_25 = float(macro_a25 - macro_raw)
        macro_viol_a_25 = float(max(0.0, macro_delta_a_25 - 0.01))
        macro_viol_ar_25 = float(max(0.0, (macro_ar25 - macro_raw) - 0.01))

        rec = {
            "group": int(g),
            "gain_ar_a_25": gain_ar_a_25,
            "gain_j_a_25": gain_j_a_25,
            "gain_r_j_25": gain_r_j_25,
            "gain_ar_a_50": gain_ar_a_50,
            "worst_a_25": float(worst_a25),
            "worst_raw": float(worst_raw),
            "macro_delta_a_25": macro_delta_a_25,
            "macro_viol_a_25": macro_viol_a_25,
            "macro_viol_ar_25": macro_viol_ar_25,
            "dev_gap_ar_a_25": float(dev_m["dev_gap_ar_a_25"]),
            "dev_sat_short_25": float(dev_m["dev_sat_short_25"]),
            "dev_headroom_25": float(dev_m["dev_headroom_25"]),
            "dev_b_star_ar": float(dev_m["dev_b_star_ar"]),
            "dev_rank_corr": float(dev_m["dev_rank_corr"]),
            "dev_delta_cal": float(dev_m["dev_delta_cal"]),
            "dev_pred_adv": int(dev_m["dev_pred_adv"]),
        }
        if set(rec.keys()) != _EXPECTED_KEYS:
            raise AssertionError("Output keys mismatch planned schema")
        for k, v in rec.items():
            if not math.isfinite(float(v)):
                raise AssertionError(f"Non-finite output metric {k}={v}")
        results.append(rec)

    return results
