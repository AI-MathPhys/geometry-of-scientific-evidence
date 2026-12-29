import math
import numpy as np
from scipy.optimize import linprog

THRESHOLDS = (1, 2, 3, 4)
EVAL_BUDGETS = (("25", 0.25), ("50", 0.5))
OVERALL_GUARD = 0.01
STAGE2_TOL = 1e-7
FULL_OPT_TOL = 1e-6
NEST_TOL = 1e-6
METRIC_KEYS = (
    "gain_ar_25",
    "gain_j_25",
    "worst_a_25",
    "mean_delta_25",
    "k_a_25",
    "k_ar_25",
    "k_j_25",
    "dev_gain_ar_25",
    "gain_ar_50",
    "gain_j_50",
    "worst_a_50",
    "mean_delta_50",
    "k_a_50",
    "k_ar_50",
    "k_j_50",
    "dev_gain_ar_50",
)


def _parse_rows(data):
    raw = np.asarray(data)
    if raw.ndim != 2 or raw.shape[0] == 0 or raw.shape[1] < 4:
        raise ValueError("data must be a non-empty 2D array with >= 4 columns")
    cols = np.asarray(raw[:, :4], dtype=np.float64)
    if not np.all(np.isfinite(cols)):
        raise ValueError("data contains non-finite values in [group,y,m,h]")
    if not np.all(cols[:, :3] == np.floor(cols[:, :3])):
        raise ValueError("group, y, and m columns must be integer-valued")
    groups = cols[:, 0].astype(np.int64)
    y = cols[:, 1].astype(np.int64)
    m = cols[:, 2].astype(np.int64)
    h = cols[:, 3].astype(np.float64)
    if np.any(y < 0) or np.any(m < 0):
        raise ValueError("y and m must be non-negative integers")
    return groups, y, m, h


def _solve_lp(c, A_ub, b_ub, A_eq, b_eq, bounds):
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if (not res.success) or res.status != 0 or res.x is None:
        res = linprog(
            c,
            A_ub=A_ub,
            b_ub=b_ub,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
            options={"presolve": False},
        )
    if (not res.success) or res.status != 0 or res.x is None:
        raise RuntimeError(f"LP failed: status={res.status}, message={res.message}")
    if (not np.all(np.isfinite(res.x))) or (not math.isfinite(float(res.fun))):
        raise RuntimeError("LP returned non-finite solution")
    return res


def _check_policy_probs(policy):
    q_arr = np.asarray(policy["q"], dtype=np.float64)
    p0_arr = np.asarray(policy["p0"], dtype=np.float64)
    p1_arr = np.asarray(policy["p1"], dtype=np.float64)
    if q_arr.ndim != 1 or q_arr.shape[0] == 0:
        raise ValueError("Invalid q array in policy")
    n_c = q_arr.shape[0]
    if p0_arr.shape != (n_c, n_c) or p1_arr.shape != (n_c, 2, n_c):
        raise ValueError("Invalid decoder shapes in policy")
    if not (np.all(np.isfinite(q_arr)) and np.all(np.isfinite(p0_arr)) and np.all(np.isfinite(p1_arr))):
        raise ValueError("Non-finite probabilities in policy")
    if np.any(q_arr < -1e-9) or np.any(q_arr > 1.0 + 1e-9):
        raise ValueError("Purchase probabilities out of [0, 1]")
    if np.any(p0_arr < -1e-9) or np.any(p1_arr < -1e-9):
        raise ValueError("Negative decoder probabilities")
    if not np.allclose(p0_arr.sum(axis=1), 1.0, atol=1e-6):
        raise ValueError("p0 decoder rows are not normalized")
    if not np.allclose(p1_arr.sum(axis=2), 1.0, atol=1e-6):
        raise ValueError("p1 decoder rows are not normalized")
    return q_arr, p0_arr, p1_arr


def _match_batch_cost(q_row, budget):
    r = float(np.mean(q_row))
    if budget <= 0.0:
        q_eff = np.zeros_like(q_row)
    elif budget >= 1.0:
        q_eff = np.ones_like(q_row)
    elif r > budget:
        q_eff = q_row * (budget / r)
    elif r < budget:
        q_eff = q_row + (1.0 - q_row) * ((budget - r) / (1.0 - r))
    else:
        q_eff = q_row.copy()
    q_eff = np.clip(q_eff, 0.0, 1.0)
    matched = float(np.mean(q_eff))
    if abs(matched - budget) > 1e-8:
        raise RuntimeError(f"Batch cost match failed: got {matched}, target {budget}")
    return q_eff


def _evaluate_policy(y, m, h, policy, match_cost):
    q_arr, p0_arr, p1_arr = _check_policy_probs(policy)
    n_c = q_arr.shape[0]
    k = int(policy["k"])
    budget = float(policy["budget"])
    const_q = bool(policy["constant_q"])
    in_m = (m >= 0) & (m < n_c)
    in_y = (y >= 0) & (y < n_c)
    m_safe = np.where(in_m, m, 0)
    y_safe = np.where(in_y, y, 0)
    unseen_q = budget if const_q else 0.0
    q_row = np.where(in_m, q_arr[m_safe], unseen_q)
    if match_cost:
        q_eff = _match_batch_cost(q_row, budget)
    else:
        q_eff = np.clip(q_row, 0.0, 1.0)
        if abs(float(np.mean(q_eff)) - budget) > 1e-5:
            raise RuntimeError(f"Dev purchase rate {float(np.mean(q_eff))} != {budget}")
    b = (h >= float(k)).astype(np.int64)
    raw_match = (m == y).astype(np.float64)
    p0_y = np.where(in_m, np.where(in_y, p0_arr[m_safe, y_safe], 0.0), raw_match)
    p1_y = np.where(in_m, np.where(in_y, p1_arr[m_safe, b, y_safe], 0.0), raw_match)
    corr = (1.0 - q_eff) * p0_y + q_eff * p1_y
    if np.any(corr < -1e-7) or np.any(corr > 1.0 + 1e-7):
        raise RuntimeError("Expected correctness out of [0, 1]")
    loss = 1.0 - np.clip(corr, 0.0, 1.0)
    overall_err = float(np.mean(loss))
    obs_y = np.unique(y)
    worst_err = float(max(float(np.mean(loss[y == cls])) for cls in obs_y))
    if not (math.isfinite(worst_err) and math.isfinite(overall_err)):
        raise RuntimeError("Non-finite evaluation loss")
    return worst_err, overall_err, float(np.mean(q_eff))


def _fit_single_lp(y, m, h, k, budget, constant_q, obs_m, obs_y, n_c, raw_err):
    nm = int(obs_m.shape[0])
    ny = int(obs_y.shape[0])
    n_total = float(y.shape[0])
    mi_arr = np.searchsorted(obs_m, m)
    yi_arr = np.searchsorted(obs_y, y)
    b_arr = (h >= float(k)).astype(np.int64)
    n_m = np.bincount(mi_arr, minlength=nm).astype(np.float64)
    p_m = n_m / n_total
    n_y = np.bincount(yi_arr, minlength=ny).astype(np.float64)
    n_my = np.zeros((nm, ny), dtype=np.float64)
    np.add.at(n_my, (mi_arr, yi_arr), 1.0)
    n_mby = np.zeros((nm, 2, ny), dtype=np.float64)
    np.add.at(n_mby, (mi_arr, b_arr, yi_arr), 1.0)
    n_mb = n_mby.sum(axis=2)

    fixed_q = bool(constant_q or budget >= 1.0 or budget <= 0.0)
    u_base = 1 + nm
    v_base = u_base + nm * n_c
    n_vars = v_base + nm * 2 * n_c

    n_eq = 3 * nm + (0 if fixed_q else 1)
    A_eq = np.zeros((n_eq, n_vars), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)
    for mi in range(nm):
        r0 = 3 * mi
        A_eq[r0, 1 + mi] = 1.0
        A_eq[r0, u_base + mi * n_c : u_base + (mi + 1) * n_c] = 1.0
        b_eq[r0] = 1.0
        for bi in (0, 1):
            rb = r0 + 1 + bi
            A_eq[rb, 1 + mi] = -1.0
            vs = v_base + (mi * 2 + bi) * n_c
            A_eq[rb, vs : vs + n_c] = 1.0
            b_eq[rb] = 0.0
    if not fixed_q:
        A_eq[3 * nm, 1 : 1 + nm] = p_m
        b_eq[3 * nm] = float(budget)

    A_ub = np.zeros((ny + 1, n_vars), dtype=np.float64)
    b_ub = np.zeros(ny + 1, dtype=np.float64)
    c_overall = np.zeros(n_vars, dtype=np.float64)
    inv_n = 1.0 / n_total
    for yi in range(ny):
        yv = int(obs_y[yi])
        inv_ny = 1.0 / n_y[yi]
        A_ub[yi, 0] = -1.0
        for mi in range(nm):
            c_my = n_my[mi, yi]
            if c_my > 0.0:
                ui = u_base + mi * n_c + yv
                A_ub[yi, ui] = -c_my * inv_ny
                c_overall[ui] = -c_my * inv_n
            for bi in (0, 1):
                c_mby = n_mby[mi, bi, yi]
                if c_mby > 0.0:
                    vi = v_base + (mi * 2 + bi) * n_c + yv
                    A_ub[yi, vi] = -c_mby * inv_ny
                    c_overall[vi] = -c_mby * inv_n
        b_ub[yi] = -1.0
    A_ub[ny, :] = c_overall
    b_ub[ny] = raw_err + OVERALL_GUARD - 1.0

    q_bound = (float(budget), float(budget)) if fixed_q else (0.0, 1.0)
    bounds1 = [(0.0, 1.0)] + [q_bound] * nm + [(0.0, 1.0)] * (3 * nm * n_c)

    c1 = np.zeros(n_vars, dtype=np.float64)
    c1[0] = 1.0
    res1 = _solve_lp(c1, A_ub, b_ub, A_eq, b_eq, bounds1)
    x1 = res1.x
    w1_eval = float(max(1.0 + float(A_ub[yi] @ x1) + float(x1[0]) for yi in range(ny)))
    w_opt = float(res1.fun)
    if abs(w1_eval - w_opt) > 1e-5:
        raise RuntimeError(f"Stage-1 worst mismatch: {w1_eval} vs {w_opt}")

    bounds2 = list(bounds1)
    t_cap = min(1.0, max(w_opt, w1_eval) + STAGE2_TOL)
    bounds2[0] = (0.0, t_cap)
    res2 = _solve_lp(c_overall, A_ub, b_ub, A_eq, b_eq, bounds2)
    x2 = res2.x
    lp_worst = float(max(1.0 + float(A_ub[yi] @ x2) + float(x2[0]) for yi in range(ny)))
    lp_overall = 1.0 + float(c_overall @ x2)
    if lp_worst > t_cap + 1e-5:
        raise RuntimeError(f"Stage-2 worst exceeded bound: {lp_worst} > {t_cap}")
    if lp_overall > raw_err + OVERALL_GUARD + 1e-5:
        raise RuntimeError(f"Stage-2 violated overall guard: {lp_overall} > {raw_err + OVERALL_GUARD}")

    q_full = np.full(n_c, float(budget) if constant_q else 0.0, dtype=np.float64)
    p0_full = np.eye(n_c, dtype=np.float64)
    p1_full = np.zeros((n_c, 2, n_c), dtype=np.float64)
    p1_full[:, 0, :] = np.eye(n_c, dtype=np.float64)
    p1_full[:, 1, :] = np.eye(n_c, dtype=np.float64)

    for mi in range(nm):
        mv = int(obs_m[mi])
        qm = float(budget) if fixed_q else float(np.clip(x2[1 + mi], 0.0, 1.0))
        q_full[mv] = qm
        u_vec = np.clip(x2[u_base + mi * n_c : u_base + (mi + 1) * n_c], 0.0, None)
        u_sum = float(u_vec.sum())
        if abs(u_sum - (1.0 - qm)) > 1e-5:
            raise RuntimeError(f"U mass sum mismatch: {u_sum} vs {1.0 - qm}")
        if (1.0 - qm) > 1e-12 and u_sum > 1e-12:
            p0_full[mv, :] = u_vec / u_sum
        for bi in (0, 1):
            vs = v_base + (mi * 2 + bi) * n_c
            v_vec = np.clip(x2[vs : vs + n_c], 0.0, None)
            v_sum = float(v_vec.sum())
            if abs(v_sum - qm) > 1e-5:
                raise RuntimeError(f"V mass sum mismatch: {v_sum} vs {qm}")
            if n_mb[mi, bi] > 0.0 and qm > 1e-12 and v_sum > 1e-12:
                p1_full[mv, bi, :] = v_vec / v_sum

    policy = {
        "k": int(k),
        "budget": float(budget),
        "constant_q": bool(constant_q),
        "q": [float(v) for v in q_full.tolist()],
        "p0": [[float(v) for v in row] for row in p0_full.tolist()],
        "p1": [[[float(v) for v in row] for row in blk] for blk in p1_full.tolist()],
    }
    dev_worst, dev_overall, _ = _evaluate_policy(y, m, h, policy, match_cost=False)
    if abs(dev_worst - lp_worst) > 1e-5 or abs(dev_overall - lp_overall) > 1e-5:
        raise RuntimeError("Normalized policy dev loss disagrees with LP objective")
    if dev_overall > raw_err + OVERALL_GUARD + 1e-5:
        raise RuntimeError("Normalized policy violated dev overall error guard")
    policy["dev_worst"] = float(dev_worst)
    policy["dev_overall"] = float(dev_overall)
    return policy, w_opt


def _select_best_k(fits_by_k, cand_ks):
    best_w = min(fits_by_k[k]["dev_worst"] for k in cand_ks)
    near_w = [k for k in cand_ks if fits_by_k[k]["dev_worst"] <= best_w + STAGE2_TOL + 1e-11]
    best_m = min(fits_by_k[k]["dev_overall"] for k in near_w)
    near_m = [k for k in near_w if fits_by_k[k]["dev_overall"] <= best_m + STAGE2_TOL + 1e-11]
    return int(min(near_m))


def _clone_policy(pol):
    return {
        "k": int(pol["k"]),
        "budget": float(pol["budget"]),
        "constant_q": bool(pol["constant_q"]),
        "q": list(pol["q"]),
        "p0": [list(r) for r in pol["p0"]],
        "p1": [[list(r) for r in b] for b in pol["p1"]],
        "dev_worst": float(pol["dev_worst"]),
        "dev_overall": float(pol["dev_overall"]),
    }


def _fit_group(y, m, h):
    obs_m = np.unique(m)
    obs_y = np.unique(y)
    n_c = max(3, int(y.max()) + 1, int(m.max()) + 1)
    raw_err = float(np.mean(m != y))

    full_fits = {}
    full_wopt = {}
    for k in THRESHOLDS:
        pol, wopt = _fit_single_lp(y, m, h, k, 1.0, False, obs_m, obs_y, n_c, raw_err)
        full_fits[k] = pol
        full_wopt[k] = wopt

    full_best_worst = min(full_fits[k]["dev_worst"] for k in THRESHOLDS)
    full_opt_ks = [
        int(k) for k in THRESHOLDS if full_fits[k]["dev_worst"] <= full_best_worst + FULL_OPT_TOL
    ]
    if not full_opt_ks:
        raise RuntimeError("Empty full-review optimal k set")

    policies = {}
    adapt_wopts = {}
    const_wopts = {}
    for tag, budget in EVAL_BUDGETS:
        adapt_fits = {}
        const_fits = {}
        adapt_wopts[tag] = {}
        const_wopts[tag] = {}
        for k in THRESHOLDS:
            ap, aw = _fit_single_lp(y, m, h, k, budget, False, obs_m, obs_y, n_c, raw_err)
            jp, jw = _fit_single_lp(y, m, h, k, budget, True, obs_m, obs_y, n_c, raw_err)
            if aw > jw + NEST_TOL:
                raise RuntimeError(f"Nesting failed (adapt > const) at k={k}, B={budget}")
            if full_wopt[k] > aw + NEST_TOL:
                raise RuntimeError(f"Nesting failed (full > adapt) at k={k}, B={budget}")
            adapt_fits[k] = ap
            const_fits[k] = jp
            adapt_wopts[tag][k] = aw
            const_wopts[tag][k] = jw

        k_a = _select_best_k(adapt_fits, THRESHOLDS)
        k_ar = _select_best_k(adapt_fits, full_opt_ks)
        k_j = _select_best_k(const_fits, THRESHOLDS)

        pol_a = _clone_policy(adapt_fits[k_a])
        pol_ar = _clone_policy(adapt_fits[k_ar])
        pol_j = _clone_policy(const_fits[k_j])

        if pol_a["dev_worst"] > pol_ar["dev_worst"] + NEST_TOL:
            raise RuntimeError(f"Dev nesting failed (A > AR) at B={budget}")
        if pol_a["dev_worst"] > pol_j["dev_worst"] + NEST_TOL:
            raise RuntimeError(f"Dev nesting failed (A > J) at B={budget}")
        if full_best_worst > pol_a["dev_worst"] + NEST_TOL:
            raise RuntimeError(f"Dev nesting failed (full > A) at B={budget}")
        if full_best_worst > pol_j["dev_worst"] + NEST_TOL:
            raise RuntimeError(f"Dev nesting failed (full > J) at B={budget}")

        policies[tag] = {"A": pol_a, "AR": pol_ar, "J": pol_j}

    for k in THRESHOLDS:
        if adapt_wopts["50"][k] > adapt_wopts["25"][k] + NEST_TOL:
            raise RuntimeError(f"Budget nesting failed (adapt 50 > 25) at k={k}")
        if const_wopts["50"][k] > const_wopts["25"][k] + NEST_TOL:
            raise RuntimeError(f"Budget nesting failed (const 50 > 25) at k={k}")
    for name in ("A", "AR", "J"):
        if policies["50"][name]["dev_worst"] > policies["25"][name]["dev_worst"] + NEST_TOL:
            raise RuntimeError(f"Budget nesting failed ({name} 50 > 25)")

    return {
        "n_dev": int(y.shape[0]),
        "n_classes": int(n_c),
        "obs_m": [int(v) for v in obs_m.tolist()],
        "obs_y": [int(v) for v in obs_y.tolist()],
        "dev_raw_error": float(raw_err),
        "full_opt_ks": [int(k) for k in full_opt_ks],
        "full_best_worst": float(full_best_worst),
        "policies": policies,
    }


def fit(data, seed):
    seed_int = int(seed)
    groups, y, m, h = _parse_rows(data)
    obs_groups = sorted(int(g) for g in np.unique(groups).tolist())
    group_states = {}
    for g in obs_groups:
        mask = groups == g
        group_states[str(g)] = _fit_group(y[mask], m[mask], h[mask])
    return {
        "version": 1,
        "seed": seed_int,
        "thresholds": [int(k) for k in THRESHOLDS],
        "budgets": [float(b) for _, b in EVAL_BUDGETS],
        "groups": group_states,
    }


def score(state, data):
    if not isinstance(state, dict) or "groups" not in state:
        raise ValueError("Invalid fitted state")
    groups, y, m, h = _parse_rows(data)
    obs_groups = sorted(int(g) for g in np.unique(groups).tolist())
    expected_keys = {"group"} | set(METRIC_KEYS)
    out = []
    for g in obs_groups:
        g_key = str(g)
        if g_key not in state["groups"]:
            raise ValueError(f"Group {g} missing from fitted state")
        g_state = state["groups"][g_key]
        mask = groups == g
        yg, mg, hg = y[mask], m[mask], h[mask]
        raw_err = float(np.mean(mg != yg))
        rec = {"group": int(g)}
        for tag, _ in EVAL_BUDGETS:
            pols = g_state["policies"][tag]
            w_a, ov_a, _ = _evaluate_policy(yg, mg, hg, pols["A"], match_cost=True)
            w_ar, _, _ = _evaluate_policy(yg, mg, hg, pols["AR"], match_cost=True)
            w_j, _, _ = _evaluate_policy(yg, mg, hg, pols["J"], match_cost=True)
            rec[f"gain_ar_{tag}"] = float(w_ar - w_a)
            rec[f"gain_j_{tag}"] = float(w_j - w_a)
            rec[f"worst_a_{tag}"] = float(w_a)
            rec[f"mean_delta_{tag}"] = float(ov_a - raw_err)
            rec[f"k_a_{tag}"] = int(pols["A"]["k"])
            rec[f"k_ar_{tag}"] = int(pols["AR"]["k"])
            rec[f"k_j_{tag}"] = int(pols["J"]["k"])
            rec[f"dev_gain_ar_{tag}"] = float(pols["AR"]["dev_worst"] - pols["A"]["dev_worst"])
        if set(rec.keys()) != expected_keys:
            raise RuntimeError("Output metric keys mismatch")
        for k_name, val in rec.items():
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)):
                raise RuntimeError(f"Non-finite or invalid metric {k_name}: {val}")
        out.append(rec)
    return out
