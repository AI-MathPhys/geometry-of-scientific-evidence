from __future__ import annotations

import numpy as np
from scipy.optimize import linprog

HIGHS_OPTS = {
    "primal_feasibility_tolerance": 1e-10,
    "dual_feasibility_tolerance": 1e-10,
}


def class_acc(Q: np.ndarray, pi: np.ndarray) -> np.ndarray:
    """Class-wise accuracy for Q[y, o] and decoder pi[o, a]."""
    return np.einsum("yo,oy->y", Q, pi)


def masked_obs(P: np.ndarray, mask: int) -> np.ndarray:
    """Paid class-conditional observation table Q1[y, 2*M] for human bit mask."""
    H = P.shape[2]
    bits = np.array([(mask >> h) & 1 for h in range(H)], dtype=bool)
    return np.concatenate([P[:, :, ~bits].sum(axis=2), P[:, :, bits].sum(axis=2)], axis=1)


def _normalize_decoder(pi: np.ndarray) -> np.ndarray:
    pi = np.clip(pi, 0.0, None)
    s = pi.sum(axis=1, keepdims=True)
    safe_s = np.where(s > 0.0, s, 1.0)
    return np.where(s > 0.0, pi / safe_s, 1.0 / pi.shape[1])


def _simplex_eq(n_obs: int, n_cls: int) -> np.ndarray:
    A = np.zeros((n_obs, n_obs * n_cls), dtype=float)
    A[np.arange(n_obs)[:, None], np.arange(n_obs * n_cls).reshape(n_obs, n_cls)] = 1.0
    return A


def _acc_matrix(Q: np.ndarray) -> np.ndarray:
    K, O = Q.shape
    M = np.zeros((K, O * K), dtype=float)
    cls = np.arange(K)[:, None]
    obs = np.arange(O)[None, :]
    M[cls, obs * K + cls] = Q
    return M


def _solve_lp(c: np.ndarray, A_ub: np.ndarray, b_ub: np.ndarray, A_eq: np.ndarray, b_eq: np.ndarray):
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs",
        options=HIGHS_OPTS,
    )
    if not res.success:
        raise RuntimeError(f"HiGHS LP failed (status={res.status}): {res.message}")
    return res


def _audit(res) -> dict:
    return {"status": int(res.status), "fun": float(res.fun), "nit": int(res.nit), "message": str(res.message)}


def solve_individual(Q: np.ndarray, tol_floor: float = 1e-9, tie_break: bool = True) -> dict:
    """Maximin decoder pi[o, a] for Q[y, o], with optional mean-accuracy tie-break."""
    K, O = Q.shape
    n_pi = O * K
    A_eq_pi = _simplex_eq(O, K)
    M = _acc_matrix(Q)

    c1 = np.zeros(n_pi + 1, dtype=float)
    c1[-1] = -1.0
    A_ub1 = np.hstack([-M, np.ones((K, 1), dtype=float)])
    b_ub1 = np.zeros(K, dtype=float)
    A_eq1 = np.hstack([A_eq_pi, np.zeros((O, 1), dtype=float)])
    b_eq1 = np.ones(O, dtype=float)
    res1 = _solve_lp(c1, A_ub1, b_ub1, A_eq1, b_eq1)

    pi = _normalize_decoder(res1.x[:n_pi].reshape(O, K))
    acc = class_acc(Q, pi)
    val1 = float(acc.min())
    res2 = None

    if tie_break:
        floor = min(val1, -float(res1.fun)) - tol_floor
        res2 = _solve_lp(-M.mean(axis=0), -M, np.full(K, -floor, dtype=float), A_eq_pi, b_eq1)
        pi = _normalize_decoder(res2.x.reshape(O, K))
        acc = class_acc(Q, pi)

    return {
        "pi": pi,
        "class_acc": acc,
        "min_acc": float(acc.min()),
        "stage1_min_acc": val1,
        "mean_acc": float(acc.mean()),
        "lp_stage1": _audit(res1),
        "lp_stage2": _audit(res2) if res2 is not None else None,
    }


def solve_mixture(
    Q0: np.ndarray,
    Q1: np.ndarray,
    review_prob: float = 0.5,
    floor0: float | None = None,
    floor1: float | None = None,
    tol_floor: float = 1e-9,
    tie_break: bool = True,
) -> dict:
    """Maximin mixture LP over pi0[o0, a] and pi1[o1, a] with optional standalone floors."""
    K, O0 = Q0.shape
    K1, O1 = Q1.shape
    if K != K1:
        raise ValueError("Q0 and Q1 must have the same number of classes")
    n0, n1 = O0 * K, O1 * K
    n_pi = n0 + n1
    p = float(review_prob)

    A_eq_pi = np.block([
        [_simplex_eq(O0, K), np.zeros((O0, n1), dtype=float)],
        [np.zeros((O1, n0), dtype=float), _simplex_eq(O1, K)],
    ])
    b_eq = np.ones(O0 + O1, dtype=float)
    M0 = _acc_matrix(Q0)
    M1 = _acc_matrix(Q1)
    M_mix = np.hstack([(1.0 - p) * M0, p * M1])

    def _branch_floors(extra_cols: int):
        A_list, b_list = [], []
        if floor0 is not None:
            A_list.append(np.hstack([-M0, np.zeros((K, n1 + extra_cols), dtype=float)]))
            b_list.append(np.full(K, -(floor0 - tol_floor), dtype=float))
        if floor1 is not None:
            A_list.append(np.hstack([np.zeros((K, n0), dtype=float), -M1, np.zeros((K, extra_cols), dtype=float)]))
            b_list.append(np.full(K, -(floor1 - tol_floor), dtype=float))
        return A_list, b_list

    c1 = np.zeros(n_pi + 1, dtype=float)
    c1[-1] = -1.0
    fA1, fb1 = _branch_floors(extra_cols=1)
    A_ub1 = np.vstack([np.hstack([-M_mix, np.ones((K, 1), dtype=float)])] + fA1)
    b_ub1 = np.concatenate([np.zeros(K, dtype=float)] + fb1)
    A_eq1 = np.hstack([A_eq_pi, np.zeros((O0 + O1, 1), dtype=float)])
    res1 = _solve_lp(c1, A_ub1, b_ub1, A_eq1, b_eq)

    pi0 = _normalize_decoder(res1.x[:n0].reshape(O0, K))
    pi1 = _normalize_decoder(res1.x[n0:n_pi].reshape(O1, K))
    acc0 = class_acc(Q0, pi0)
    acc1 = class_acc(Q1, pi1)
    acc_mix = (1.0 - p) * acc0 + p * acc1
    val1 = float(acc_mix.min())
    res2 = None

    if tie_break:
        mix_floor = min(val1, -float(res1.fun)) - tol_floor
        fA2, fb2 = _branch_floors(extra_cols=0)
        A_ub2 = np.vstack([-M_mix] + fA2)
        b_ub2 = np.concatenate([np.full(K, -mix_floor, dtype=float)] + fb2)
        res2 = _solve_lp(-M_mix.mean(axis=0), A_ub2, b_ub2, A_eq_pi, b_eq)
        pi0 = _normalize_decoder(res2.x[:n0].reshape(O0, K))
        pi1 = _normalize_decoder(res2.x[n0:n_pi].reshape(O1, K))
        acc0 = class_acc(Q0, pi0)
        acc1 = class_acc(Q1, pi1)
        acc_mix = (1.0 - p) * acc0 + p * acc1

    return {
        "pi0": pi0,
        "pi1": pi1,
        "acc0": acc0,
        "acc1": acc1,
        "class_acc": acc_mix,
        "min_acc": float(acc_mix.min()),
        "stage1_min_acc": val1,
        "mean_acc": float(acc_mix.mean()),
        "floor0": floor0,
        "floor1": floor1,
        "lp_stage1": _audit(res1),
        "lp_stage2": _audit(res2) if res2 is not None else None,
    }


def solve_joint(
    Q0: np.ndarray,
    Q1: np.ndarray,
    review_prob: float = 0.5,
    tol_floor: float = 1e-9,
    tie_break: bool = True,
) -> dict:
    """Joint branch solver (no standalone branch floors)."""
    return solve_mixture(
        Q0, Q1, review_prob=review_prob, floor0=None, floor1=None, tol_floor=tol_floor, tie_break=tie_break
    )


def solve_separate(
    Q0: np.ndarray,
    Q1: np.ndarray,
    review_prob: float = 0.5,
    floor0: float | None = None,
    floor1: float | None = None,
    tol_floor: float = 1e-9,
    tie_break: bool = True,
) -> dict:
    """Tie-optimized separate branches solver enforcing standalone maximin optima."""
    if floor0 is None:
        floor0 = solve_individual(Q0, tol_floor=tol_floor, tie_break=False)["stage1_min_acc"]
    if floor1 is None:
        floor1 = solve_individual(Q1, tol_floor=tol_floor, tie_break=False)["stage1_min_acc"]
    return solve_mixture(
        Q0, Q1, review_prob=review_prob, floor0=floor0, floor1=floor1, tol_floor=tol_floor, tie_break=tie_break
    )


def select_mask(masks: list[int], scores: list[float], tol_tie: float = 1e-8) -> tuple[int, float, list[int]]:
    """Return smallest mask within tol_tie of maximum score, best score, and tied mask list."""
    best = max(scores)
    tied = [m for m, s in zip(masks, scores) if s >= best - tol_tie]
    return min(tied), best, tied


def fit_protocol(
    P: np.ndarray,
    review_prob: float = 0.5,
    tol_tie: float = 1e-8,
    tol_floor: float = 1e-9,
    masks: list[int] | None = None,
) -> dict:
    """Fit J, S, R and controls from state-normalized joint table P[y, m, h]."""
    P = np.asarray(P, dtype=float)
    if P.ndim != 3:
        raise ValueError("P must have shape (K, M, H)")
    if np.any(P < -1e-15):
        raise ValueError("P must be non-negative")
    P = np.clip(P, 0.0, None)
    if not np.allclose(P.sum(axis=(1, 2)), 1.0, atol=1e-9):
        raise ValueError("Each state slice P[y] must sum to 1")

    K, M, H = P.shape
    mask_list = list(range(1, 1 << (H - 1))) if masks is None else list(masks)
    Q0 = P.sum(axis=2)

    raw_pi = np.eye(M, K, dtype=float)
    raw_acc = class_acc(Q0, raw_pi)
    unassisted_raw = {
        "pi": raw_pi,
        "class_acc": raw_acc,
        "min_acc": float(raw_acc.min()),
        "mean_acc": float(raw_acc.mean()),
    }
    unassisted_opt = solve_individual(Q0, tol_floor=tol_floor, tie_break=True)
    v0 = unassisted_opt["stage1_min_acc"]
    full_joint = solve_joint(
        Q0, P.reshape(K, M * H), review_prob=review_prob, tol_floor=tol_floor, tie_break=True
    )

    dev_scores = {}
    j_scores, s_scores = [], []
    for m in mask_list:
        Q1 = masked_obs(P, m)
        r_v1 = solve_individual(Q1, tol_floor=tol_floor, tie_break=False)
        v1 = r_v1["stage1_min_acc"]
        r_j = solve_joint(Q0, Q1, review_prob=review_prob, tol_floor=tol_floor, tie_break=False)
        r_s = solve_separate(
            Q0, Q1, review_prob=review_prob, floor0=v0, floor1=v1, tol_floor=tol_floor, tie_break=False
        )
        j_scores.append(r_j["stage1_min_acc"])
        s_scores.append(r_s["stage1_min_acc"])
        dev_scores[m] = {
            "v1": v1,
            "J": r_j["stage1_min_acc"],
            "S": r_s["stage1_min_acc"],
            "lp_v1": r_v1["lp_stage1"],
            "lp_J": r_j["lp_stage1"],
            "lp_S": r_s["lp_stage1"],
        }

    mask_J, best_J, tied_J = select_mask(mask_list, j_scores, tol_tie=tol_tie)
    policy_J = solve_joint(
        Q0, masked_obs(P, mask_J), review_prob=review_prob, tol_floor=tol_floor, tie_break=True
    )
    policy_J["mask"] = mask_J

    mask_S, best_S, tied_S = select_mask(mask_list, s_scores, tol_tie=tol_tie)
    policy_S = solve_separate(
        Q0,
        masked_obs(P, mask_S),
        review_prob=review_prob,
        floor0=v0,
        floor1=dev_scores[mask_S]["v1"],
        tol_floor=tol_floor,
        tie_break=True,
    )
    policy_S["mask"] = mask_S

    mask_R, best_R, tied_R = select_mask(tied_S, [dev_scores[m]["J"] for m in tied_S], tol_tie=tol_tie)
    if mask_R == mask_J:
        policy_R = {**policy_J, "identical_to_J": True}
    else:
        policy_R = solve_joint(
            Q0, masked_obs(P, mask_R), review_prob=review_prob, tol_floor=tol_floor, tie_break=True
        )
        policy_R["mask"] = mask_R
        policy_R["identical_to_J"] = False

    return {
        "J": policy_J,
        "S": policy_S,
        "R": policy_R,
        "controls": {
            "unassisted_raw": unassisted_raw,
            "unassisted_opt": unassisted_opt,
            "full_joint": full_joint,
        },
        "audit": {
            "v0": v0,
            "best_J": best_J,
            "tied_J": tied_J,
            "best_S": best_S,
            "tied_S": tied_S,
            "best_R": best_R,
            "tied_R": tied_R,
            "dev_scores": dev_scores,
        },
    }
