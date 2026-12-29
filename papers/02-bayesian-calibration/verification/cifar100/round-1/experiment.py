import json
import math
import numpy as np
from scipy.optimize import linprog

NUM_CLASSES = 5
NUM_HUMAN = 6
NUM_MASKS = 31
EPS_TIE = 1e-6
EPS_TOL = 1e-7
MACRO_SLACK = 0.01
BUDGET = 0.5
FALLBACK_EPS = 1e-9
MAX_STATE_BYTES = 4_000_000

METRIC_KEYS = (
    "gain_ar_a",
    "gain_j_a",
    "gain_s_a",
    "gain_aj_a",
    "gain_r_j",
    "worst_a",
    "worst_raw",
    "worst_full_a",
    "macro_delta_a",
    "macro_viol_a",
    "macro_viol_ar",
    "macro_viol_j",
    "dev_gap_ar_a",
    "dev_sat_short",
    "dev_route_comp",
    "dev_pred_adv",
)
OUTPUT_KEYS = frozenset(("group",) + METRIC_KEYS)


def _parse_rows(data):
    arr = np.asarray(data)
    if arr.ndim != 2 or arr.shape[1] != 4 or arr.shape[0] == 0:
        raise ValueError(f"Expected non-empty (N, 4) rows, got shape {arr.shape}")
    if np.issubdtype(arr.dtype, np.floating):
        if not np.all(np.isfinite(arr)) or not np.all(arr == np.floor(arr)):
            raise ValueError("Input rows must contain finite integer values")
        arr = arr.astype(np.int64)
    elif np.issubdtype(arr.dtype, np.integer):
        arr = arr.astype(np.int64, copy=False)
    else:
        raise ValueError(f"Unsupported input dtype: {arr.dtype}")
    y = arr[:, 1]
    m = arr[:, 2]
    h = arr[:, 3]
    if np.any((y < 0) | (y >= NUM_CLASSES)):
        raise ValueError("Class column y must be in 0..4")
    if np.any((m < 0) | (m >= NUM_CLASSES)):
        raise ValueError("Prediction column m must be in 0..4")
    if np.any((h < 0) | (h >= NUM_HUMAN)):
        raise ValueError("Human label column h must be in 0..5")
    return arr


def _build_mask_table():
    table = np.zeros((NUM_MASKS + 1, NUM_HUMAN), dtype=np.int64)
    for u in range(1, NUM_MASKS + 1):
        for h in range(NUM_CLASSES):
            table[u, h] = (u >> h) & 1
        table[u, NUM_CLASSES] = 0
        if int(table[u, 5]) != 0:
            raise AssertionError(f"Mask {u} violated b_u(5)=0")
    return table


def _solve_lp(c, A_ub, b_ub, A_eq, b_eq, bounds, label):
    res = linprog(
        c=c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if res.status != 0 or res.x is None or not np.all(np.isfinite(res.x)):
        res = linprog(
            c=c,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={"presolve": False},
        )
    if (
        res.status != 0
        or res.x is None
        or not np.all(np.isfinite(res.x))
        or not math.isfinite(float(res.fun))
    ):
        raise RuntimeError(
            f"HiGHS LP failed for {label}: status={res.status}, message={res.message}"
        )
    return res


def _check_stochastic_rows(arr, label):
    if not np.all(np.isfinite(arr)):
        raise AssertionError(f"Non-finite kernel values in {label}")
    if np.any(arr < -1e-12):
        raise AssertionError(f"Negative kernel entry in {label}: min={float(arr.min())}")
    row_sums = arr.sum(axis=-1)
    if np.any(np.abs(row_sums - 1.0) > 1e-9):
        max_err = float(np.max(np.abs(row_sums - 1.0)))
        raise AssertionError(f"Invalid stochastic row sum in {label}: max_err={max_err}")


def _recover_k0(mat, q, has_m, is_scaled):
    k0 = np.zeros((NUM_CLASSES, NUM_CLASSES), dtype=np.float64)
    for m in range(NUM_CLASSES):
        denom = 1.0 - float(q[m])
        if denom > FALLBACK_EPS and bool(has_m[m]):
            row = np.maximum(mat[m], 0.0)
            if is_scaled:
                row = row / denom
            s = float(row.sum())
            if s > 0.0:
                k0[m] = row / s
            else:
                k0[m, m] = 1.0
        else:
            k0[m, m] = 1.0
    _check_stochastic_rows(k0, "K0")
    for m in range(NUM_CLASSES):
        if (1.0 - float(q[m])) <= FALLBACK_EPS or not bool(has_m[m]):
            expected = np.zeros(NUM_CLASSES, dtype=np.float64)
            expected[m] = 1.0
            if not np.allclose(k0[m], expected, atol=1e-12):
                raise AssertionError(f"K0 raw fallback mismatch for m={m}")
    return k0


def _recover_k1(tensor, q, has_obs, is_scaled):
    num_b = tensor.shape[1]
    k1 = np.zeros((NUM_CLASSES, num_b, NUM_CLASSES), dtype=np.float64)
    for m in range(NUM_CLASSES):
        qm = float(q[m])
        for b in range(num_b):
            if qm > FALLBACK_EPS and bool(has_obs[m, b]):
                row = np.maximum(tensor[m, b], 0.0)
                if is_scaled:
                    row = row / qm
                s = float(row.sum())
                if s > 0.0:
                    k1[m, b] = row / s
                else:
                    k1[m, b, m] = 1.0
            else:
                k1[m, b, m] = 1.0
    _check_stochastic_rows(k1, "K1")
    for m in range(NUM_CLASSES):
        for b in range(num_b):
            if float(q[m]) <= FALLBACK_EPS or not bool(has_obs[m, b]):
                expected = np.zeros(NUM_CLASSES, dtype=np.float64)
                expected[m] = 1.0
                if not np.allclose(k1[m, b], expected, atol=1e-12):
                    raise AssertionError(f"K1 raw fallback mismatch for m={m}, b={b}")
    return k1


def _replay_policy_rows(mask_u, q, k0, k1, y_arr, m_arr, h_arr, mask_bits, y_obs):
    q_row = q[m_arr]
    if mask_u is None:
        losses = (1.0 - q_row) * (1.0 - k0[m_arr, y_arr]) + q_row * (
            1.0 - k1[m_arr, h_arr, y_arr]
        )
    else:
        if mask_u < 1 or mask_u > NUM_MASKS or int(mask_bits[mask_u, 5]) != 0:
            raise AssertionError(f"Invalid mask index {mask_u}")
        b_arr = mask_bits[mask_u, h_arr]
        losses = (1.0 - q_row) * (1.0 - k0[m_arr, y_arr]) + q_row * (
            1.0 - k1[m_arr, b_arr, y_arr]
        )
    class_errs = np.array([float(losses[y_arr == y].mean()) for y in y_obs], dtype=np.float64)
    worst = float(class_errs.max())
    macro = float(class_errs.mean())
    return worst, macro, class_errs, losses


def _verify_dev_policy(
    name,
    mask_u,
    q,
    k0,
    k1,
    lp_e_y,
    t_stage1,
    lp_macro,
    macro_cap,
    p_dev,
    y_arr,
    m_arr,
    h_arr,
    mask_bits,
    y_obs,
    check_budget=True,
):
    _check_stochastic_rows(k0, f"{name}:K0")
    _check_stochastic_rows(k1, f"{name}:K1")
    if check_budget:
        dev_b_p = float(np.dot(p_dev, q))
        dev_b_rows = float(q[m_arr].mean())
        if abs(dev_b_p - BUDGET) > 1e-7 or abs(dev_b_rows - BUDGET) > 1e-7:
            raise AssertionError(
                f"{name}: dev budget violation p={dev_b_p}, rows={dev_b_rows}"
            )
    worst, macro, class_errs, losses = _replay_policy_rows(
        mask_u, q, k0, k1, y_arr, m_arr, h_arr, mask_bits, y_obs
    )
    max_diff = float(np.max(np.abs(class_errs - lp_e_y)))
    if max_diff > 1e-7:
        raise AssertionError(f"{name}: LP-replay class error mismatch {max_diff}")
    if abs(macro - lp_macro) > 1e-7:
        raise AssertionError(f"{name}: LP-replay macro mismatch {abs(macro - lp_macro)}")
    if worst < t_stage1 - 1e-7 or worst > t_stage1 + EPS_TOL + 1e-7:
        raise AssertionError(
            f"{name}: replay worst {worst} inconsistent with stage-1 {t_stage1}"
        )
    if macro > macro_cap + 1e-6:
        raise AssertionError(f"{name}: dev macro {macro} exceeded cap {macro_cap}")
    return {
        "mask": None if mask_u is None else int(mask_u),
        "q": q,
        "k0": k0,
        "k1": k1,
        "worst_dev": worst,
        "macro_dev": macro,
        "losses": losses,
    }


def _copy_policy(pol):
    return {
        "mask": pol["mask"],
        "q": pol["q"].copy(),
        "k0": pol["k0"].copy(),
        "k1": pol["k1"].copy(),
        "worst_dev": float(pol["worst_dev"]),
        "macro_dev": float(pol["macro_dev"]),
        "losses": pol["losses"].copy(),
    }


def _serialize_policy(pol):
    return {
        "mask": None if pol["mask"] is None else int(pol["mask"]),
        "q": [float(v) for v in pol["q"].tolist()],
        "k0": [[float(v) for v in row] for row in pol["k0"].tolist()],
        "k1": [[[float(v) for v in row] for row in mat] for mat in pol["k1"].tolist()],
    }


def _build_fixed_q_eq():
    a_eq = np.zeros((15, 75), dtype=np.float64)
    b_eq = np.ones(15, dtype=np.float64)
    for m in range(NUM_CLASSES):
        a_eq[m, m * 5 : (m + 1) * 5] = 1.0
        for b in range(2):
            row = 5 + m * 2 + b
            start = 25 + (m * 2 + b) * 5
            a_eq[row, start : start + 5] = 1.0
    return a_eq, b_eq


def _build_adaptive_eq_and_bounds(p_dev, has_m, num_b):
    n_v = NUM_CLASSES * num_b * NUM_CLASSES
    n_no_t = 5 + 25 + n_v
    n_eq = 5 + NUM_CLASSES * num_b + 1
    a_eq = np.zeros((n_eq, n_no_t), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)
    for m in range(NUM_CLASSES):
        a_eq[m, m] = 1.0
        a_eq[m, 5 + m * 5 : 5 + (m + 1) * 5] = 1.0
        b_eq[m] = 1.0
        for b in range(num_b):
            row = 5 + m * num_b + b
            start = 30 + (m * num_b + b) * 5
            a_eq[row, m] = -1.0
            a_eq[row, start : start + 5] = 1.0
    a_eq[n_eq - 1, 0:5] = p_dev
    b_eq[n_eq - 1] = BUDGET
    bounds = [
        (BUDGET, BUDGET) if not bool(has_m[m]) else (0.0, 1.0)
        for m in range(NUM_CLASSES)
    ] + [(0.0, 1.0)] * (25 + n_v)
    return a_eq, b_eq, bounds


def _solve_standalone_f(p_m_given_y, y_obs, macro_cap):
    k_len = len(y_obs)
    a_eq = np.zeros((5, 26), dtype=np.float64)
    for m in range(NUM_CLASSES):
        a_eq[m, m * 5 : (m + 1) * 5] = 1.0
    b_eq = np.ones(5, dtype=np.float64)
    a_ub = np.zeros((k_len + 1, 26), dtype=np.float64)
    b_ub = np.empty(k_len + 1, dtype=np.float64)
    m_idx = np.arange(NUM_CLASSES) * 5
    for k, y in enumerate(y_obs):
        a_ub[k, m_idx + y] = -p_m_given_y[k]
        a_ub[k, 25] = -1.0
        b_ub[k] = -1.0
    a_ub[k_len, :25] = (1.0 / k_len) * a_ub[:k_len, :25].sum(axis=0)
    b_ub[k_len] = macro_cap - 1.0
    c1 = np.zeros(26, dtype=np.float64)
    c1[25] = 1.0
    res1 = _solve_lp(c1, a_ub, b_ub, a_eq, b_eq, [(0.0, 1.0)] * 26, "F_stage1")
    t_f_star = float(res1.fun)

    a_ub2 = a_ub[:, :25]
    b_ub2 = np.empty(k_len + 1, dtype=np.float64)
    b_ub2[:k_len] = t_f_star + EPS_TOL - 1.0
    b_ub2[k_len] = macro_cap - 1.0
    c2 = a_ub2[k_len].copy()
    res2 = _solve_lp(c2, a_ub2, b_ub2, a_eq[:, :25], b_eq, [(0.0, 1.0)] * 25, "F_stage2")
    k0_raw = res2.x.reshape((NUM_CLASSES, NUM_CLASSES))
    lp_e_y = 1.0 + (a_ub2[:k_len] @ res2.x)
    lp_macro = 1.0 + float(res2.fun)
    return t_f_star, k0_raw, lp_e_y, lp_macro


def _solve_standalone_p_stage1(p_u_mb_given_y, y_obs, macro_cap, a_eq_p, b_eq_p, u):
    k_len = len(y_obs)
    a_ub = np.zeros((k_len + 1, 51), dtype=np.float64)
    b_ub = np.empty(k_len + 1, dtype=np.float64)
    m0 = np.arange(NUM_CLASSES) * 10
    m1 = m0 + 5
    for k, y in enumerate(y_obs):
        a_ub[k, m0 + y] = -p_u_mb_given_y[k, :, 0]
        a_ub[k, m1 + y] = -p_u_mb_given_y[k, :, 1]
        a_ub[k, 50] = -1.0
        b_ub[k] = -1.0
    a_ub[k_len, :50] = (1.0 / k_len) * a_ub[:k_len, :50].sum(axis=0)
    b_ub[k_len] = macro_cap - 1.0
    c1 = np.zeros(51, dtype=np.float64)
    c1[50] = 1.0
    res1 = _solve_lp(c1, a_ub, b_ub, a_eq_p, b_eq_p, [(0.0, 1.0)] * 51, f"P_u{u}_stage1")
    return float(res1.fun)


def _build_separate_s_ub(p_m_given_y, p_u_mb_given_y, y_obs, t_f_star, t_p_star_u, macro_cap):
    k_len = len(y_obs)
    a_ub = np.zeros((3 * k_len + 2, 76), dtype=np.float64)
    b_ub = np.empty(3 * k_len + 2, dtype=np.float64)
    m_k0 = np.arange(NUM_CLASSES) * 5
    m_k1_0 = 25 + np.arange(NUM_CLASSES) * 10
    m_k1_1 = m_k1_0 + 5
    for k, y in enumerate(y_obs):
        a_ub[k, m_k0 + y] = -0.5 * p_m_given_y[k]
        a_ub[k, m_k1_0 + y] = -0.5 * p_u_mb_given_y[k, :, 0]
        a_ub[k, m_k1_1 + y] = -0.5 * p_u_mb_given_y[k, :, 1]
        a_ub[k, 75] = -1.0
        b_ub[k] = -1.0

        a_ub[k_len + k, m_k0 + y] = -p_m_given_y[k]
        b_ub[k_len + k] = t_f_star + EPS_TOL - 1.0

        a_ub[2 * k_len + k, m_k1_0 + y] = -p_u_mb_given_y[k, :, 0]
        a_ub[2 * k_len + k, m_k1_1 + y] = -p_u_mb_given_y[k, :, 1]
        b_ub[2 * k_len + k] = t_p_star_u + EPS_TOL - 1.0

    a_ub[3 * k_len, :25] = (1.0 / k_len) * a_ub[k_len : 2 * k_len, :25].sum(axis=0)
    b_ub[3 * k_len] = macro_cap - 1.0
    a_ub[3 * k_len + 1, 25:75] = (1.0 / k_len) * a_ub[
        2 * k_len : 3 * k_len, 25:75
    ].sum(axis=0)
    b_ub[3 * k_len + 1] = macro_cap - 1.0
    return a_ub, b_ub


def _solve_separate_s_stage1(
    p_m_given_y, p_u_mb_given_y, y_obs, t_f_star, t_p_star_u, macro_cap, a_eq_75, b_eq_75, u
):
    a_ub, b_ub = _build_separate_s_ub(
        p_m_given_y, p_u_mb_given_y, y_obs, t_f_star, t_p_star_u, macro_cap
    )
    a_eq = np.hstack([a_eq_75, np.zeros((15, 1), dtype=np.float64)])
    c1 = np.zeros(76, dtype=np.float64)
    c1[75] = 1.0
    res1 = _solve_lp(c1, a_ub, b_ub, a_eq, b_eq_75, [(0.0, 1.0)] * 76, f"S_u{u}_stage1")
    return float(res1.fun)


def _solve_separate_s_stage2(
    p_m_given_y,
    p_u_mb_given_y,
    y_obs,
    t_f_star,
    t_p_star_u,
    t_s_star_u,
    macro_cap,
    a_eq_75,
    b_eq_75,
    u,
):
    k_len = len(y_obs)
    a_ub_full, b_ub = _build_separate_s_ub(
        p_m_given_y, p_u_mb_given_y, y_obs, t_f_star, t_p_star_u, macro_cap
    )
    a_ub2 = a_ub_full[:, :75]
    b_ub2 = b_ub.copy()
    b_ub2[:k_len] = t_s_star_u + EPS_TOL - 1.0
    c2 = (1.0 / k_len) * a_ub2[:k_len].sum(axis=0)
    res2 = _solve_lp(c2, a_ub2, b_ub2, a_eq_75, b_eq_75, [(0.0, 1.0)] * 75, f"S_u{u}_stage2")
    k0_raw = res2.x[:25].reshape((NUM_CLASSES, NUM_CLASSES))
    k1_raw = res2.x[25:75].reshape((NUM_CLASSES, 2, NUM_CLASSES))
    lp_e_y = 1.0 + (a_ub2[:k_len] @ res2.x)
    lp_macro = 1.0 + float(res2.fun)
    return k0_raw, k1_raw, lp_e_y, lp_macro


def _build_fixed_q_ub(q_fixed, p_m_given_y, p_u_mb_given_y, y_obs, macro_cap):
    k_len = len(y_obs)
    a_ub = np.zeros((k_len + 1, 76), dtype=np.float64)
    b_ub = np.empty(k_len + 1, dtype=np.float64)
    one_minus_q = 1.0 - q_fixed
    m_k0 = np.arange(NUM_CLASSES) * 5
    m_k1_0 = 25 + np.arange(NUM_CLASSES) * 10
    m_k1_1 = m_k1_0 + 5
    for k, y in enumerate(y_obs):
        a_ub[k, m_k0 + y] = -one_minus_q * p_m_given_y[k]
        a_ub[k, m_k1_0 + y] = -q_fixed * p_u_mb_given_y[k, :, 0]
        a_ub[k, m_k1_1 + y] = -q_fixed * p_u_mb_given_y[k, :, 1]
        a_ub[k, 75] = -1.0
        b_ub[k] = -1.0
    a_ub[k_len, :75] = (1.0 / k_len) * a_ub[:k_len, :75].sum(axis=0)
    b_ub[k_len] = macro_cap - 1.0
    return a_ub, b_ub


def _solve_fixed_q_stage1(
    q_fixed, p_m_given_y, p_u_mb_given_y, y_obs, macro_cap, a_eq_75, b_eq_75, label
):
    a_ub, b_ub = _build_fixed_q_ub(q_fixed, p_m_given_y, p_u_mb_given_y, y_obs, macro_cap)
    a_eq = np.hstack([a_eq_75, np.zeros((15, 1), dtype=np.float64)])
    c1 = np.zeros(76, dtype=np.float64)
    c1[75] = 1.0
    res1 = _solve_lp(c1, a_ub, b_ub, a_eq, b_eq_75, [(0.0, 1.0)] * 76, label)
    return float(res1.fun)


def _solve_fixed_q_stage2(
    q_fixed, p_m_given_y, p_u_mb_given_y, y_obs, t_star, macro_cap, a_eq_75, b_eq_75, label
):
    k_len = len(y_obs)
    a_ub_full, b_ub_full = _build_fixed_q_ub(
        q_fixed, p_m_given_y, p_u_mb_given_y, y_obs, macro_cap
    )
    a_ub2 = a_ub_full[:, :75]
    b_ub2 = b_ub_full.copy()
    b_ub2[:k_len] = t_star + EPS_TOL - 1.0
    c2 = a_ub2[k_len].copy()
    res2 = _solve_lp(c2, a_ub2, b_ub2, a_eq_75, b_eq_75, [(0.0, 1.0)] * 75, label)
    k0_raw = res2.x[:25].reshape((NUM_CLASSES, NUM_CLASSES))
    k1_raw = res2.x[25:75].reshape((NUM_CLASSES, 2, NUM_CLASSES))
    lp_e_y = 1.0 + (a_ub2[:k_len] @ res2.x)
    lp_macro = 1.0 + float(res2.fun)
    return k0_raw, k1_raw, lp_e_y, lp_macro


def _build_adaptive_ub(p_m_given_y, p_mb_given_y, y_obs, macro_cap):
    k_len = len(y_obs)
    num_b = p_mb_given_y.shape[2]
    n_no_t = 30 + NUM_CLASSES * num_b * NUM_CLASSES
    a_ub = np.zeros((k_len + 1, n_no_t + 1), dtype=np.float64)
    b_ub = np.empty(k_len + 1, dtype=np.float64)
    m_u = 5 + np.arange(NUM_CLASSES) * 5
    m_stride = num_b * NUM_CLASSES
    m_v_base = 30 + np.arange(NUM_CLASSES) * m_stride
    for k, y in enumerate(y_obs):
        a_ub[k, m_u + y] = -p_m_given_y[k]
        for b in range(num_b):
            a_ub[k, m_v_base + b * 5 + y] = -p_mb_given_y[k, :, b]
        a_ub[k, n_no_t] = -1.0
        b_ub[k] = -1.0
    a_ub[k_len, :n_no_t] = (1.0 / k_len) * a_ub[:k_len, :n_no_t].sum(axis=0)
    b_ub[k_len] = macro_cap - 1.0
    return a_ub, b_ub


def _solve_adaptive_stage1(
    p_m_given_y, p_mb_given_y, y_obs, macro_cap, a_eq_no_t, b_eq, bounds_no_t, label
):
    a_ub, b_ub = _build_adaptive_ub(p_m_given_y, p_mb_given_y, y_obs, macro_cap)
    n_no_t = a_eq_no_t.shape[1]
    a_eq = np.hstack([a_eq_no_t, np.zeros((a_eq_no_t.shape[0], 1), dtype=np.float64)])
    c1 = np.zeros(n_no_t + 1, dtype=np.float64)
    c1[n_no_t] = 1.0
    res1 = _solve_lp(c1, a_ub, b_ub, a_eq, b_eq, bounds_no_t + [(0.0, 1.0)], label)
    return float(res1.fun)


def _solve_adaptive_stage2(
    p_m_given_y, p_mb_given_y, y_obs, t_star, macro_cap, a_eq_no_t, b_eq, bounds_no_t, label
):
    k_len = len(y_obs)
    num_b = p_mb_given_y.shape[2]
    n_no_t = a_eq_no_t.shape[1]
    a_ub_full, b_ub_full = _build_adaptive_ub(p_m_given_y, p_mb_given_y, y_obs, macro_cap)
    a_ub2 = a_ub_full[:, :n_no_t]
    b_ub2 = b_ub_full.copy()
    b_ub2[:k_len] = t_star + EPS_TOL - 1.0
    c2 = a_ub2[k_len].copy()
    res2 = _solve_lp(c2, a_ub2, b_ub2, a_eq_no_t, b_eq, bounds_no_t, label)
    q_raw = res2.x[:5]
    u_raw = res2.x[5:30].reshape((NUM_CLASSES, NUM_CLASSES))
    v_raw = res2.x[30:n_no_t].reshape((NUM_CLASSES, num_b, NUM_CLASSES))
    lp_e_y = 1.0 + (a_ub2[:k_len] @ res2.x)
    lp_macro = 1.0 + float(res2.fun)
    return q_raw, u_raw, v_raw, lp_e_y, lp_macro


def _select_mask_from_pool(pool, get_stage2_fn):
    results = {u: get_stage2_fn(u) for u in pool}
    best_macro = min(results[u]["macro_dev"] for u in pool)
    winners = [u for u in pool if results[u]["macro_dev"] <= best_macro + EPS_TIE]
    return int(min(winners))


def _fit_group(g, y_arr, m_arr, h_arr, mask_bits):
    y_obs = [int(v) for v in np.unique(y_arr).tolist()]
    k_len = len(y_obs)
    n_g = int(y_arr.shape[0])

    p_mh_given_y = np.zeros((k_len, NUM_CLASSES, NUM_HUMAN), dtype=np.float64)
    has_mh = np.zeros((NUM_CLASSES, NUM_HUMAN), dtype=bool)
    for k, y in enumerate(y_obs):
        idx = y_arr == y
        n_y = int(np.sum(idx))
        m_y = m_arr[idx]
        h_y = h_arr[idx]
        counts = np.zeros((NUM_CLASSES, NUM_HUMAN), dtype=np.int64)
        np.add.at(counts, (m_y, h_y), 1)
        p_mh_given_y[k] = counts / float(n_y)
        has_mh |= counts > 0

    p_m_given_y = p_mh_given_y.sum(axis=2)
    m_counts = np.bincount(m_arr, minlength=NUM_CLASSES)
    p_dev = m_counts.astype(np.float64) / float(n_g)
    has_m = m_counts > 0

    e_raw_dev = np.array([1.0 - float(p_m_given_y[k, y]) for k, y in enumerate(y_obs)], dtype=np.float64)
    worst_raw_dev = float(e_raw_dev.max())
    macro_raw_dev = float(e_raw_dev.mean())
    macro_cap = macro_raw_dev + MACRO_SLACK

    p_u_mb_all = {}
    has_mb_all = {}
    for u in range(1, NUM_MASKS + 1):
        bits = mask_bits[u]
        b1 = bits == 1
        b0 = ~b1
        p_u = np.empty((k_len, NUM_CLASSES, 2), dtype=np.float64)
        p_u[:, :, 0] = p_mh_given_y[:, :, b0].sum(axis=2)
        p_u[:, :, 1] = p_mh_given_y[:, :, b1].sum(axis=2)
        p_u_mb_all[u] = p_u
        h_mb = np.empty((NUM_CLASSES, 2), dtype=bool)
        h_mb[:, 0] = has_mh[:, b0].any(axis=1)
        h_mb[:, 1] = has_mh[:, b1].any(axis=1)
        has_mb_all[u] = h_mb

    q_zero = np.zeros(NUM_CLASSES, dtype=np.float64)
    q_half = np.full(NUM_CLASSES, BUDGET, dtype=np.float64)

    t_f_star, k0_f_raw, lp_e_f, lp_mac_f = _solve_standalone_f(p_m_given_y, y_obs, macro_cap)
    k0_f = _recover_k0(k0_f_raw, q_zero, has_m, is_scaled=False)
    k1_f = _recover_k1(np.zeros((NUM_CLASSES, 2, NUM_CLASSES), dtype=np.float64), q_zero, has_mb_all[1], is_scaled=False)
    pol_f = _verify_dev_policy(
        f"g{g}:F", 1, q_zero, k0_f, k1_f, lp_e_f, t_f_star, lp_mac_f, macro_cap, p_dev, y_arr, m_arr, h_arr, mask_bits, y_obs, check_budget=False
    )

    a_eq_p = np.zeros((10, 51), dtype=np.float64)
    b_eq_p = np.ones(10, dtype=np.float64)
    for m in range(NUM_CLASSES):
        for b in range(2):
            row = m * 2 + b
            a_eq_p[row, row * 5 : (row + 1) * 5] = 1.0
    t_p_star = {}
    for u in range(1, NUM_MASKS + 1):
        t_p_star[u] = _solve_standalone_p_stage1(
            p_u_mb_all[u], y_obs, macro_cap, a_eq_p, b_eq_p, u
        )
    t_p_best = float(min(t_p_star.values()))
    u_p = sorted(u for u in range(1, NUM_MASKS + 1) if t_p_star[u] <= t_p_best + EPS_TIE)

    a_eq_75, b_eq_75 = _build_fixed_q_eq()
    t_s_star = {}
    for u in u_p:
        t_s_star[u] = _solve_separate_s_stage1(
            p_m_given_y, p_u_mb_all[u], y_obs, t_f_star, t_p_star[u], macro_cap, a_eq_75, b_eq_75, u
        )
    t_s_best = float(min(t_s_star.values()))
    u_s = sorted(u for u in u_p if t_s_star[u] <= t_s_best + EPS_TIE)
    u_s_set = set(u_s)

    s_stage2_cache = {}

    def get_s_stage2(u):
        if u not in s_stage2_cache:
            k0_raw, k1_raw, lp_e, lp_mac = _solve_separate_s_stage2(
                p_m_given_y, p_u_mb_all[u], y_obs, t_f_star, t_p_star[u], t_s_star[u], macro_cap, a_eq_75, b_eq_75, u
            )
            k0 = _recover_k0(k0_raw, q_half, has_m, is_scaled=False)
            k1 = _recover_k1(k1_raw, q_half, has_mb_all[u], is_scaled=False)
            s_stage2_cache[u] = _verify_dev_policy(
                f"g{g}:S_u{u}", u, q_half.copy(), k0, k1, lp_e, t_s_star[u], lp_mac, macro_cap, p_dev, y_arr, m_arr, h_arr, mask_bits, y_obs
            )
        return s_stage2_cache[u]

    mask_s = _select_mask_from_pool(u_s, get_s_stage2)
    pol_s = get_s_stage2(mask_s)

    a_eq_80, b_eq_80, bounds_80 = _build_adaptive_eq_and_bounds(p_dev, has_m, 2)
    t_a_star = {}
    for u in range(1, NUM_MASKS + 1):
        t_a_star[u] = _solve_adaptive_stage1(
            p_m_given_y, p_u_mb_all[u], y_obs, macro_cap, a_eq_80, b_eq_80, bounds_80, f"A_u{u}_stage1"
        )

    adaptive_s2_cache = {}

    def get_adaptive_s2(u):
        if u not in adaptive_s2_cache:
            q_raw, u_raw, v_raw, lp_e, lp_mac = _solve_adaptive_stage2(
                p_m_given_y, p_u_mb_all[u], y_obs, t_a_star[u], macro_cap, a_eq_80, b_eq_80, bounds_80, f"A_u{u}_stage2"
            )
            q = np.clip(q_raw, 0.0, 1.0)
            q[~has_m] = BUDGET
            k0 = _recover_k0(u_raw, q, has_m, is_scaled=True)
            k1 = _recover_k1(v_raw, q, has_mb_all[u], is_scaled=True)
            adaptive_s2_cache[u] = _verify_dev_policy(
                f"g{g}:A_u{u}", u, q, k0, k1, lp_e, t_a_star[u], lp_mac, macro_cap, p_dev, y_arr, m_arr, h_arr, mask_bits, y_obs
            )
        return adaptive_s2_cache[u]

    t_ar_best = float(min(t_a_star[u] for u in u_s))
    u_ar = sorted(u for u in u_s if t_a_star[u] <= t_ar_best + EPS_TIE)
    mask_ar = _select_mask_from_pool(u_ar, get_adaptive_s2)
    pol_ar = get_adaptive_s2(mask_ar)

    t_a_best = float(min(t_a_star.values()))
    u_a = sorted(u for u in range(1, NUM_MASKS + 1) if t_a_star[u] <= t_a_best + EPS_TIE)
    u_a_in_us = [u for u in u_a if u in u_s_set]
    pool_a = u_a_in_us if u_a_in_us else u_a
    mask_a = _select_mask_from_pool(pool_a, get_adaptive_s2)
    if mask_a == mask_ar:
        pol_a = _copy_policy(pol_ar)
    else:
        pol_a = get_adaptive_s2(mask_a)

    t_j_star = {}
    for u in u_s:
        t_j_star[u] = _solve_fixed_q_stage1(
            q_half, p_m_given_y, p_u_mb_all[u], y_obs, macro_cap, a_eq_75, b_eq_75, f"R_u{u}_stage1"
        )
    t_r_best = float(min(t_j_star[u] for u in u_s))
    u_r = sorted(u for u in u_s if t_j_star[u] <= t_r_best + EPS_TIE)
    incumbent_j = t_r_best

    rem_masks = sorted(
        (u for u in range(1, NUM_MASKS + 1) if u not in u_s_set),
        key=lambda u: (t_a_star[u], u),
    )
    for u in rem_masks:
        if t_a_star[u] > incumbent_j + EPS_TIE + EPS_TOL:
            break
        val = _solve_fixed_q_stage1(
            q_half, p_m_given_y, p_u_mb_all[u], y_obs, macro_cap, a_eq_75, b_eq_75, f"J_u{u}_stage1"
        )
        if val < t_a_star[u] - 1e-6:
            raise AssertionError(f"Group {g}: t_J*({u})={val} < t_A*({u})={t_a_star[u]}")
        t_j_star[u] = val
        if val < incumbent_j:
            incumbent_j = val

    t_j_best = float(incumbent_j)
    u_j = sorted(u for u, val in t_j_star.items() if val <= t_j_best + EPS_TIE)

    const_half_s2_cache = {}

    def get_const_half_s2(u):
        if u not in const_half_s2_cache:
            k0_raw, k1_raw, lp_e, lp_mac = _solve_fixed_q_stage2(
                q_half, p_m_given_y, p_u_mb_all[u], y_obs, t_j_star[u], macro_cap, a_eq_75, b_eq_75, f"J_u{u}_stage2"
            )
            k0 = _recover_k0(k0_raw, q_half, has_m, is_scaled=False)
            k1 = _recover_k1(k1_raw, q_half, has_mb_all[u], is_scaled=False)
            const_half_s2_cache[u] = _verify_dev_policy(
                f"g{g}:J_u{u}", u, q_half.copy(), k0, k1, lp_e, t_j_star[u], lp_mac, macro_cap, p_dev, y_arr, m_arr, h_arr, mask_bits, y_obs
            )
        return const_half_s2_cache[u]

    mask_r = _select_mask_from_pool(u_r, get_const_half_s2)
    pol_r = get_const_half_s2(mask_r)

    u_j_in_us = [u for u in u_j if u in u_s_set]
    pool_j = u_j_in_us if u_j_in_us else u_j
    mask_j = _select_mask_from_pool(pool_j, get_const_half_s2)
    if mask_j == mask_r:
        pol_j = _copy_policy(pol_r)
    else:
        pol_j = get_const_half_s2(mask_j)

    t_aj_best = float(min(t_a_star[u] for u in u_j))
    u_aj = sorted(u for u in u_j if t_a_star[u] <= t_aj_best + EPS_TIE)
    mask_aj = _select_mask_from_pool(u_aj, get_adaptive_s2)
    if mask_aj == mask_a:
        pol_aj = _copy_policy(pol_a)
    elif mask_aj == mask_ar:
        pol_aj = _copy_policy(pol_ar)
    else:
        pol_aj = get_adaptive_s2(mask_aj)

    q_a_fixed = np.clip(pol_a["q"], 0.0, 1.0)
    v_qa_vals = [
        _solve_fixed_q_stage1(
            q_a_fixed, p_m_given_y, p_u_mb_all[u], y_obs, macro_cap, a_eq_75, b_eq_75, f"FqA_u{u}"
        )
        for u in u_s
    ]
    min_v_qa = float(min(v_qa_vals))

    a_eq_180, b_eq_180, bounds_180 = _build_adaptive_eq_and_bounds(p_dev, has_m, NUM_HUMAN)
    t_full_star = _solve_adaptive_stage1(
        p_m_given_y, p_mh_given_y, y_obs, macro_cap, a_eq_180, b_eq_180, bounds_180, "FullA_stage1"
    )
    q_full_raw, u_full_raw, v_full_raw, lp_e_full, lp_mac_full = _solve_adaptive_stage2(
        p_m_given_y, p_mh_given_y, y_obs, t_full_star, macro_cap, a_eq_180, b_eq_180, bounds_180, "FullA_stage2"
    )
    q_full = np.clip(q_full_raw, 0.0, 1.0)
    q_full[~has_m] = BUDGET
    k0_full = _recover_k0(u_full_raw, q_full, has_m, is_scaled=True)
    k1_full = _recover_k1(v_full_raw, q_full, has_mh, is_scaled=True)
    pol_full_a = _verify_dev_policy(
        f"g{g}:FullA", None, q_full, k0_full, k1_full, lp_e_full, t_full_star, lp_mac_full, macro_cap, p_dev, y_arr, m_arr, h_arr, mask_bits, y_obs
    )

    w_full = pol_full_a["worst_dev"]
    w_a = pol_a["worst_dev"]
    w_ar = pol_ar["worst_dev"]
    w_r = pol_r["worst_dev"]
    w_s = pol_s["worst_dev"]
    w_aj = pol_aj["worst_dev"]
    w_j = pol_j["worst_dev"]
    w_f = pol_f["worst_dev"]

    dev_gap_ar_a = float(w_ar - w_a)
    dev_gap_j_a = float(w_j - w_a)
    dev_sat_short = float(w_ar - t_p_best)
    f_dev = float(min_v_qa - w_a)
    dev_route_comp = float(f_dev - dev_gap_ar_a)

    if mask_a == mask_ar and dev_gap_ar_a != 0.0:
        raise AssertionError(f"Group {g}: mask_A==mask_AR but dev_gap_ar_a={dev_gap_ar_a}")

    nesting_checks = (
        ("FullA<=A", w_full - w_a),
        ("A<=AR", w_a - w_ar),
        ("AR<=R", w_ar - w_r),
        ("R<=S", w_r - w_s),
        ("A<=AJ", w_a - w_aj),
        ("AJ<=J", w_aj - w_j),
        ("J<=R", w_j - w_r),
        ("A<=J", w_a - w_j),
        ("minP<=A", t_p_best - w_a),
        ("A<=F", w_a - w_f),
        ("F<=raw", w_f - worst_raw_dev),
        ("0<=dev_gap_ar_a", -dev_gap_ar_a),
        ("dev_gap_ar_a<=dev_sat_short", dev_gap_ar_a - dev_sat_short),
        ("0<=dev_sat_short", -dev_sat_short),
        ("0<=dev_route_comp", -dev_route_comp),
    )
    for label, excess in nesting_checks:
        if excess > 1e-6:
            raise AssertionError(f"Group {g}: dev nesting check {label} failed by {excess}")

    diff_losses = pol_ar["losses"] - pol_a["losses"]
    se_list = []
    for y in y_obs:
        d_y = diff_losses[y_arr == y]
        n_y = int(d_y.shape[0])
        if n_y <= 1:
            se_list.append(1.0)
        else:
            se_list.append(float(np.std(d_y, ddof=1) / math.sqrt(float(n_y))))
    se_dev = float(max(se_list))
    dev_snr = float(dev_gap_ar_a / max(se_dev, 1e-4))
    dev_pred_adv = int(
        1 if (dev_gap_ar_a >= 0.01 and dev_gap_j_a >= 0.01 and dev_snr >= 1.0) else 0
    )

    return {
        "group": int(g),
        "classes_dev": [int(y) for y in y_obs],
        "policies": {
            "a": _serialize_policy(pol_a),
            "ar": _serialize_policy(pol_ar),
            "j": _serialize_policy(pol_j),
            "s": _serialize_policy(pol_s),
            "aj": _serialize_policy(pol_aj),
            "r": _serialize_policy(pol_r),
            "full_a": _serialize_policy(pol_full_a),
        },
        "diagnostics": {
            "dev_gap_ar_a": dev_gap_ar_a,
            "dev_sat_short": dev_sat_short,
            "dev_route_comp": dev_route_comp,
            "dev_pred_adv": dev_pred_adv,
            "dev_gap_j_a": dev_gap_j_a,
            "f_dev": f_dev,
            "se_dev": se_dev,
            "dev_snr": dev_snr,
            "t_p_star_star": t_p_best,
            "worst_raw_dev": worst_raw_dev,
            "macro_raw_dev": macro_raw_dev,
            "u_p": [int(u) for u in u_p],
            "u_s": [int(u) for u in u_s],
            "u_j": [int(u) for u in u_j],
        },
    }


def fit(data, seed):
    seed_int = int(seed)
    rows = _parse_rows(data)
    mask_bits = _build_mask_table()
    group_col = rows[:, 0]
    groups_sorted = [int(g) for g in np.unique(group_col).tolist()]

    groups_state = {}
    for g in groups_sorted:
        idx = group_col == g
        g_rows = rows[idx]
        groups_state[str(g)] = _fit_group(
            g, g_rows[:, 1], g_rows[:, 2], g_rows[:, 3], mask_bits
        )

    state = {
        "version": 1,
        "seed": seed_int,
        "groups": groups_state,
    }
    encoded = json.dumps(state, allow_nan=False).encode("utf-8")
    if len(encoded) >= MAX_STATE_BYTES:
        raise AssertionError(
            f"Serialized state too large: {len(encoded)} bytes >= {MAX_STATE_BYTES}"
        )
    return state


def _rebalance_q(q_dev, p_eval):
    r = float(np.dot(p_eval, q_dev))
    if abs(r - BUDGET) <= 1e-12:
        q_eval = q_dev.copy()
    elif r > BUDGET:
        q_eval = (BUDGET / r) * q_dev
    else:
        q_eval = 1.0 - (BUDGET / (1.0 - r)) * (1.0 - q_dev)
    return np.clip(q_eval, 0.0, 1.0)


def _eval_stored_policy(policy, y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, label):
    q_dev = np.asarray(policy["q"], dtype=np.float64)
    if q_dev.shape != (NUM_CLASSES,) or not np.all(np.isfinite(q_dev)):
        raise ValueError(f"Invalid q vector in {label}")
    q_eval = _rebalance_q(q_dev, p_eval)
    eval_b_p = float(np.dot(p_eval, q_eval))
    eval_b_rows = float(q_eval[m_arr].mean())
    if abs(eval_b_p - BUDGET) > 1e-9 or abs(eval_b_rows - BUDGET) > 1e-9:
        raise AssertionError(
            f"{label}: eval rebalanced budget violation p={eval_b_p}, rows={eval_b_rows}"
        )
    k0 = np.asarray(policy["k0"], dtype=np.float64)
    k1 = np.asarray(policy["k1"], dtype=np.float64)
    _check_stochastic_rows(k0, f"{label}:K0")
    _check_stochastic_rows(k1, f"{label}:K1")
    mask_u = policy["mask"]
    if mask_u is not None:
        mask_u = int(mask_u)
    worst, macro, _, _ = _replay_policy_rows(
        mask_u, q_eval, k0, k1, y_arr, m_arr, h_arr, mask_bits, y_obs
    )
    return worst, macro


def score(state, data):
    if not isinstance(state, dict) or "groups" not in state:
        raise ValueError("State must be a dict containing 'groups'")
    rows = _parse_rows(data)
    mask_bits = _build_mask_table()
    group_col = rows[:, 0]
    groups_sorted = [int(g) for g in np.unique(group_col).tolist()]

    results = []
    for g in groups_sorted:
        g_key = str(g)
        if g_key not in state["groups"]:
            raise KeyError(f"Group {g} missing from fitted state")
        g_state = state["groups"][g_key]
        policies = g_state["policies"]
        diag = g_state["diagnostics"]

        idx = group_col == g
        g_rows = rows[idx]
        y_arr = g_rows[:, 1]
        m_arr = g_rows[:, 2]
        h_arr = g_rows[:, 3]
        y_obs = [int(v) for v in np.unique(y_arr).tolist()]

        p_eval = np.bincount(m_arr, minlength=NUM_CLASSES).astype(np.float64) / float(
            m_arr.shape[0]
        )

        raw_losses = (m_arr != y_arr).astype(np.float64)
        raw_class_errs = [float(raw_losses[y_arr == y].mean()) for y in y_obs]
        worst_raw = float(max(raw_class_errs))
        macro_raw = float(sum(raw_class_errs) / float(len(raw_class_errs)))

        worst_a, macro_a = _eval_stored_policy(
            policies["a"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:a"
        )
        worst_ar, macro_ar = _eval_stored_policy(
            policies["ar"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:ar"
        )
        worst_j, macro_j = _eval_stored_policy(
            policies["j"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:j"
        )
        worst_s, _ = _eval_stored_policy(
            policies["s"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:s"
        )
        worst_aj, _ = _eval_stored_policy(
            policies["aj"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:aj"
        )
        worst_r, _ = _eval_stored_policy(
            policies["r"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:r"
        )
        worst_full_a, _ = _eval_stored_policy(
            policies["full_a"], y_arr, m_arr, h_arr, p_eval, mask_bits, y_obs, f"g{g}:full_a"
        )

        out = {
            "group": int(g),
            "gain_ar_a": float(worst_ar - worst_a),
            "gain_j_a": float(worst_j - worst_a),
            "gain_s_a": float(worst_s - worst_a),
            "gain_aj_a": float(worst_aj - worst_a),
            "gain_r_j": float(worst_r - worst_j),
            "worst_a": float(worst_a),
            "worst_raw": float(worst_raw),
            "worst_full_a": float(worst_full_a),
            "macro_delta_a": float(macro_a - macro_raw),
            "macro_viol_a": float(max(0.0, macro_a - macro_raw - MACRO_SLACK)),
            "macro_viol_ar": float(max(0.0, macro_ar - macro_raw - MACRO_SLACK)),
            "macro_viol_j": float(max(0.0, macro_j - macro_raw - MACRO_SLACK)),
            "dev_gap_ar_a": float(diag["dev_gap_ar_a"]),
            "dev_sat_short": float(diag["dev_sat_short"]),
            "dev_route_comp": float(diag["dev_route_comp"]),
            "dev_pred_adv": int(diag["dev_pred_adv"]),
        }
        if set(out.keys()) != OUTPUT_KEYS:
            raise AssertionError(f"Group {g}: output keys mismatch")
        for k, v in out.items():
            if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v):
                raise AssertionError(f"Group {g}: non-finite or invalid metric {k}={v}")
        results.append(out)
    return results
