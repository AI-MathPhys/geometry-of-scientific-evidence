import json
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

N_CLASSES = 5
N_H = 6
N_MASKS = 31
EPS_TOL = 1e-7
EPS_TIE = 1e-6
ACTIVE_X = 1e-9
SERIAL_TOL = 1e-12
MAX_STATE_BYTES = 4 * 1024 * 1024
BUDGETS = (0.375, 0.75)
CAL_BUDGETS = (0.375, 0.75, 1.0)
RIVAL_PRIORITY = ("CR", "L", "CF", "PV")
METRIC_KEYS = (
    "gain_cr_c_75",
    "gain_l_c_75",
    "gain_pv_c_75",
    "gain_cf_c_75",
    "gain_cr_c_375",
    "delta_l_c_75_375",
    "worst_c_75",
    "worst_c_100",
    "macro_delta_c_75",
    "macro_viol_c_75",
    "dev_regret_75",
    "dev_regret_375",
    "dev_bstar_cr",
    "dev_delta_cal",
    "se_gain_cr_c_75",
    "se_gain_l_c_75",
)

EYE5 = np.eye(N_CLASSES, dtype=np.float64)
B_MASK = np.zeros((N_MASKS, N_H), dtype=np.int64)
for _u in range(1, N_MASKS + 1):
    for _h in range(N_CLASSES):
        B_MASK[_u - 1, _h] = (_u >> _h) & 1
B_MASK_F = B_MASK.astype(np.float64)
U_GRID = np.arange(N_MASKS, dtype=np.int64)[:, None]


def _b_tag(b):
    return "75" if abs(float(b) - 0.75) < 1e-9 else ("375" if abs(float(b) - 0.375) < 1e-9 else "100")


def _as_rows(data):
    arr = np.asarray(data, dtype=np.int64)
    if arr.ndim != 2 or arr.shape[1] != 4 or arr.shape[0] == 0:
        raise ValueError(f"Expected non-empty (N, 4) array, got {arr.shape}")
    if np.any((arr[:, 1] < 0) | (arr[:, 1] >= N_CLASSES)):
        raise ValueError("y out of range 0..4")
    if np.any((arr[:, 2] < 0) | (arr[:, 2] >= N_CLASSES)):
        raise ValueError("m out of range 0..4")
    if np.any((arr[:, 3] < 0) | (arr[:, 3] >= N_H)):
        raise ValueError("h out of range 0..5")
    return arr


def _build_emp(y, m, h):
    y_vals = np.unique(y)
    m_vals = np.unique(m)
    k_cnt = int(len(y_vals))
    m_cnt = int(len(m_vals))
    m_inv = np.searchsorted(m_vals, m)
    p_m = np.bincount(m_inv, minlength=m_cnt).astype(np.float64) / float(len(m))
    p_mh_y = np.zeros((k_cnt, m_cnt, N_H), dtype=np.float64)
    for k_i, yv in enumerate(y_vals):
        sel = y == yv
        nk = float(np.sum(sel))
        np.add.at(p_mh_y[k_i], (m_inv[sel], h[sel]), 1.0 / nk)
    p_m_y = p_mh_y.sum(axis=2)
    p_u1 = np.einsum("kmh,uh->kmu", p_mh_y, B_MASK_F)
    p_u0 = np.einsum("kmh,uh->kmu", p_mh_y, 1.0 - B_MASK_F)
    p_u_y = np.stack((p_u0, p_u1), axis=3)
    e_raw = np.ones(k_cnt, dtype=np.float64)
    m_pos = {int(mv): idx for idx, mv in enumerate(m_vals)}
    for k_i, yv in enumerate(y_vals):
        mi = m_pos.get(int(yv))
        if mi is not None:
            e_raw[k_i] = 1.0 - float(p_m_y[k_i, mi])
    return {
        "y_vals": y_vals,
        "m_vals": m_vals,
        "K": k_cnt,
        "M": m_cnt,
        "p_m": p_m,
        "p_m_y": p_m_y,
        "p_u_y": p_u_y,
        "macro_raw": float(np.mean(e_raw)),
    }


def _build_block(emp, pv_only=False):
    m_cnt = emp["M"]
    m_vals = emp["m_vals"]
    p_m_y = emp["p_m_y"]
    p_u_y = emp["p_u_y"]
    if pv_only:
        x_m = np.arange(m_cnt, dtype=np.int64)
        x_u = np.array([(1 << int(mv)) - 1 for mv in m_vals], dtype=np.int64)
    else:
        x_m = np.repeat(np.arange(m_cnt, dtype=np.int64), N_MASKS)
        x_u = np.tile(np.arange(N_MASKS, dtype=np.int64), m_cnt)
    n_x = int(len(x_m))
    u_k, u_m = np.nonzero(p_m_y > 0.0)
    u_k = u_k.astype(np.int64)
    u_m = u_m.astype(np.int64)
    u_prob = p_m_y[u_k, u_m].astype(np.float64)
    n_u = int(len(u_prob))
    u_k_best = np.argmax(p_m_y, axis=0).astype(np.int64)
    p_x = p_u_y[:, x_m, x_u, :]
    br_x, br_b = np.nonzero(p_x.sum(axis=0) > 0.0)
    br_x = br_x.astype(np.int64)
    br_b = br_b.astype(np.int64)
    br_m = x_m[br_x]
    br_u = x_u[br_x]
    n_br = int(len(br_x))
    p_br = p_x[:, br_x, br_b]
    br_k_best = np.argmax(p_br, axis=0).astype(np.int64)
    v_k, v_br = np.nonzero(p_br > 0.0)
    v_k = v_k.astype(np.int64)
    v_br = v_br.astype(np.int64)
    v_prob = p_br[v_k, v_br].astype(np.float64)
    n_v = int(len(v_prob))
    return {
        "x_m": x_m,
        "x_u": x_u,
        "n_x": n_x,
        "u_k": u_k,
        "u_m": u_m,
        "u_prob": u_prob,
        "n_u": n_u,
        "u_k_best": u_k_best,
        "br_x": br_x,
        "br_m": br_m,
        "br_u": br_u,
        "br_b": br_b,
        "n_br": n_br,
        "br_k_best": br_k_best,
        "v_k": v_k,
        "v_br": v_br,
        "v_prob": v_prob,
        "n_v": n_v,
    }


def _csc_from_triplets(r_list, c_list, v_list, n_rows, n_cols):
    if not r_list:
        return csc_matrix((n_rows, n_cols), dtype=np.float64)
    r = np.concatenate(r_list)
    c = np.concatenate(c_list)
    v = np.concatenate(v_list)
    return csc_matrix((v, (r, c)), shape=(n_rows, n_cols), dtype=np.float64)


def _solve_lp(c, a_ub, b_ub, a_eq, b_eq):
    res = linprog(
        c,
        A_ub=a_ub,
        b_ub=b_ub,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=(0.0, None),
        method="highs",
        options={"presolve": True},
    )
    if res.status != 0 or res.x is None or not np.all(np.isfinite(res.x)):
        res = linprog(
            c,
            A_ub=a_ub,
            b_ub=b_ub,
            A_eq=a_eq,
            b_eq=b_eq,
            bounds=(0.0, None),
            method="highs",
            options={"presolve": False},
        )
    if res.status != 0 or res.x is None or not np.all(np.isfinite(res.x)):
        raise RuntimeError(f"HiGHS failed: status={res.status}, msg={res.message}")
    return res


def _eval_losses(x_eval, k0_mat, k1_dict, y, m, h):
    k1 = np.broadcast_to(EYE5[:, None, None, :], (N_CLASSES, N_MASKS, 2, N_CLASSES)).copy()
    for (mv, ui, bv), row in k1_dict.items():
        k1[mv, ui, bv] = row
    k1_mhu = k1[:, U_GRID, B_MASK, :]
    acc_rev = np.einsum("mu,muha->mha", x_eval, k1_mhu)
    q_eval = x_eval.sum(axis=1)
    acc_no = (1.0 - q_eval)[:, None, None] * k0_mat[:, None, :]
    loss_tbl = 1.0 - (acc_no + acc_rev)
    losses = loss_tbl[m, h, y]
    if not np.all(np.isfinite(losses)):
        raise RuntimeError("Non-finite Rao-Blackwellized losses")
    if float(np.min(losses)) < -1e-9 or float(np.max(losses)) > 1.0 + 1e-9:
        raise RuntimeError(f"Loss out of [0,1]: [{np.min(losses)}, {np.max(losses)}]")
    return np.clip(losses, 0.0, 1.0)


def _class_metrics(losses, y, y_vals):
    e_y = np.empty(len(y_vals), dtype=np.float64)
    for k_i, yv in enumerate(y_vals):
        e_y[k_i] = float(np.mean(losses[y == yv]))
    return e_y, float(np.max(e_y)), float(np.mean(e_y))


def _rebalance(m_obs_set, x_dev, w_dev, p_eval, budget, kind):
    x_eval = x_dev.copy()
    if kind == "C_100":
        for mv in range(N_CLASSES):
            if p_eval[mv] > 0.0 and mv not in m_obs_set:
                x_eval[mv, 0] = 1.0
        q_eval = x_eval.sum(axis=1)
        if abs(float(np.dot(p_eval, q_eval)) - 1.0) > 1e-9:
            raise RuntimeError("C_100 budget mismatch")
        return x_eval
    if kind == "CF":
        for mv in range(N_CLASSES):
            if p_eval[mv] > 0.0 and mv not in m_obs_set:
                x_eval[mv, 0] = float(budget)
        q_eval = x_eval.sum(axis=1)
        if abs(float(np.dot(p_eval, q_eval)) - budget) > 1e-9:
            raise RuntimeError("CF budget mismatch")
        return x_eval
    w_mat = None
    if kind == "CR":
        w_mat = w_dev.copy()
        for mv in range(N_CLASSES):
            if mv not in m_obs_set:
                w_mat[mv, :] = 1.0 / float(N_MASKS)
    elif kind == "L":
        w_mat = np.broadcast_to(w_dev[None, :], (N_CLASSES, N_MASKS)).copy()
    q_dev = x_eval.sum(axis=1)
    r = float(np.dot(p_eval, q_dev))
    if abs(r - budget) <= 1e-12:
        pass
    elif r > budget:
        x_eval *= budget / r
    else:
        deficit = budget - r
        m_obs_mask = np.array([mv in m_obs_set and p_eval[mv] > 0.0 for mv in range(N_CLASSES)], dtype=bool)
        if kind in ("CR", "L"):
            act = (x_dev > ACTIVE_X) & m_obs_mask[:, None]
            s1 = np.where(act, np.maximum(0.0, w_mat - x_eval), 0.0)
            c1 = float(np.dot(p_eval, s1.sum(axis=1)))
            if deficit > 0.0 and c1 > 0.0:
                a1 = min(1.0, deficit / c1)
                x_eval += a1 * s1
                deficit = max(0.0, deficit - a1 * c1)
            inact = (~act) & m_obs_mask[:, None]
            s2 = np.where(inact, np.maximum(0.0, w_mat - x_eval), 0.0)
            c2 = float(np.dot(p_eval, s2.sum(axis=1)))
            if deficit > 0.0 and c2 > 0.0:
                a2 = min(1.0, deficit / c2)
                x_eval += a2 * s2
                deficit = max(0.0, deficit - a2 * c2)
            unseen = (~m_obs_mask) & (p_eval > 0.0)
            c3 = float(np.sum(p_eval[unseen]))
            if deficit > 0.0 and c3 > 0.0:
                a3 = min(1.0, deficit / c3)
                x_eval[unseen] = a3 * w_mat[unseen]
                deficit = max(0.0, deficit - a3 * c3)
        else:
            act_m = m_obs_mask & (q_dev > ACTIVE_X)
            s1 = np.where(act_m, np.maximum(0.0, 1.0 - q_dev), 0.0)
            c1 = float(np.dot(p_eval, s1))
            if deficit > 0.0 and c1 > 0.0:
                a1 = min(1.0, deficit / c1)
                for mv in np.flatnonzero(act_m):
                    scale = (q_dev[mv] + a1 * s1[mv]) / q_dev[mv]
                    x_eval[mv] *= scale
                deficit = max(0.0, deficit - a1 * c1)
            inact_m = (~act_m) & (p_eval > 0.0)
            q_cur = x_eval.sum(axis=1)
            s2 = np.where(inact_m, np.maximum(0.0, 1.0 - q_cur), 0.0)
            c2 = float(np.dot(p_eval, s2))
            if deficit > 0.0 and c2 > 0.0:
                a2 = min(1.0, deficit / c2)
                for mv in np.flatnonzero(inact_m):
                    add_q = a2 * s2[mv]
                    if kind == "PV":
                        x_eval[mv, (1 << int(mv)) - 1] += add_q
                    else:
                        x_eval[mv, :] += add_q / float(N_MASKS)
                deficit = max(0.0, deficit - a2 * c2)
    q_eval = x_eval.sum(axis=1)
    if abs(float(np.dot(p_eval, q_eval)) - budget) > 1e-9:
        raise RuntimeError(f"Rebalance budget violation for {kind}: {np.dot(p_eval, q_eval)} vs {budget}")
    if float(np.min(x_eval)) < -1e-12 or float(np.max(q_eval)) > 1.0 + 1e-9:
        raise RuntimeError(f"Invalid rebalanced probabilities for {kind}")
    if w_mat is not None and float(np.max(x_eval - w_mat)) > 1e-9:
        raise RuntimeError(f"x_eval > w_dev violation for {kind}")
    return np.clip(x_eval, 0.0, 1.0)


def _recover_policy(sol, emp, blk, budget, kind, y, m, h, off_u, off_v, off_w, t_stage1):
    m_vals = emp["m_vals"]
    y_vals = emp["y_vals"]
    m_cnt = emp["M"]
    k_cnt = emp["K"]
    n_x = blk["n_x"]
    n_u = blk["n_u"]
    n_v = blk["n_v"]
    n_br = blk["n_br"]
    x_raw = np.maximum(0.0, sol[:n_x])
    x_mat = np.zeros((N_CLASSES, N_MASKS), dtype=np.float64)
    x_mat[m_vals[blk["x_m"]], blk["x_u"]] = x_raw
    k0_mat = EYE5.copy()
    if kind != "C_100":
        u_raw = np.maximum(0.0, sol[off_u : off_u + n_u])
        u_mat = np.zeros((m_cnt, k_cnt), dtype=np.float64)
        u_mat[blk["u_m"], blk["u_k"]] = u_raw
        q_raw = np.zeros(m_cnt, dtype=np.float64)
        np.add.at(q_raw, blk["x_m"], x_raw)
        for mi in range(m_cnt):
            mv = int(m_vals[mi])
            rem = 1.0 - float(q_raw[mi])
            if rem > ACTIVE_X:
                row = np.zeros(N_CLASSES, dtype=np.float64)
                row[y_vals] = u_mat[mi]
                slack = max(0.0, rem - float(row.sum()))
                row[int(y_vals[blk["u_k_best"][mi]])] += slack
                s = float(row.sum())
                k0_mat[mv] = row / s if s > 0.0 else EYE5[mv]
            else:
                k0_mat[mv] = EYE5[mv]
    v_raw = np.maximum(0.0, sol[off_v : off_v + n_v])
    v_mat = np.zeros((n_br, k_cnt), dtype=np.float64)
    v_mat[blk["v_br"], blk["v_k"]] = v_raw
    k1_dict = {}
    for bi in range(n_br):
        xi = int(blk["br_x"][bi])
        xv = float(x_raw[xi])
        if xv > ACTIVE_X:
            mv = int(m_vals[blk["br_m"][bi]])
            ui = int(blk["br_u"][bi])
            bv = int(blk["br_b"][bi])
            row = np.zeros(N_CLASSES, dtype=np.float64)
            row[y_vals] = v_mat[bi]
            slack = max(0.0, xv - float(row.sum()))
            row[int(y_vals[blk["br_k_best"][bi]])] += slack
            s = float(row.sum())
            k1_dict[(mv, ui, bv)] = row / s if s > 0.0 else EYE5[mv]
    x_mat[x_mat <= SERIAL_TOL] = 0.0
    w_dev = None
    if kind == "C_100":
        for mv in m_vals:
            s = float(x_mat[mv].sum())
            if s <= 0.0:
                raise RuntimeError("Empty C_100 mask row")
            x_mat[mv] /= s
    elif kind == "CF":
        for mv in m_vals:
            s = float(x_mat[mv].sum())
            if s <= 0.0:
                raise RuntimeError("Empty CF mask row")
            x_mat[mv] *= budget / s
    elif kind == "CR":
        w_raw = np.maximum(0.0, sol[off_w : off_w + n_x])
        w_mat = np.zeros((N_CLASSES, N_MASKS), dtype=np.float64)
        w_mat[m_vals[blk["x_m"]], blk["x_u"]] = w_raw
        w_mat[w_mat <= SERIAL_TOL] = 0.0
        for mv in m_vals:
            s = float(w_mat[mv].sum())
            if s <= 0.0:
                raise RuntimeError("Empty CR witness row")
            w_mat[mv] /= s
            x_mat[mv] = np.minimum(x_mat[mv], w_mat[mv])
        w_dev = w_mat
    elif kind == "L":
        w_u = np.maximum(0.0, sol[off_w : off_w + N_MASKS])
        w_u[w_u <= SERIAL_TOL] = 0.0
        s = float(w_u.sum())
        if s <= 0.0:
            raise RuntimeError("Empty L lottery distribution")
        w_u /= s
        for mv in m_vals:
            x_mat[mv] = np.minimum(x_mat[mv], w_u)
        w_dev = w_u
    else:
        for mv in m_vals:
            s = float(x_mat[mv].sum())
            if s > 1.0:
                x_mat[mv] /= s
    if float(np.min(k0_mat)) < -1e-12 or float(np.max(np.abs(k0_mat.sum(axis=1) - 1.0))) > 1e-9:
        raise RuntimeError("Invalid K0 kernel")
    for row in k1_dict.values():
        if float(np.min(row)) < -1e-12 or abs(float(row.sum()) - 1.0) > 1e-9:
            raise RuntimeError("Invalid K1 kernel")
    if float(np.min(x_mat)) < 0.0 or float(np.max(x_mat.sum(axis=1))) > 1.0 + 1e-9:
        raise RuntimeError("Invalid x_mat probabilities")
    losses = _eval_losses(x_mat, k0_mat, k1_dict, y, m, h)
    _, t_dev, macro_dev = _class_metrics(losses, y, y_vals)
    if t_dev > t_stage1 + EPS_TOL + 1e-5:
        raise RuntimeError(f"Recovered dev worst error {t_dev} exceeds Stage-1 {t_stage1}")
    return {
        "kind": kind,
        "m_obs": [int(mv) for mv in m_vals],
        "x_mat": x_mat,
        "w_dev": w_dev,
        "k0_mat": k0_mat,
        "k1_dict": k1_dict,
        "t_stage1": float(t_stage1),
        "t_dev": float(t_dev),
        "macro_dev": float(macro_dev),
    }


def _solve_c100(emp, blk, macro_cap, y, m, h):
    m_cnt = emp["M"]
    k_cnt = emp["K"]
    n_x = blk["n_x"]
    n_v = blk["n_v"]
    n_br = blk["n_br"]
    inv_k = 1.0 / float(k_cnt)
    idx_x = np.arange(n_x, dtype=np.int64)
    idx_v = n_x + np.arange(n_v, dtype=np.int64)
    idx_br = np.arange(n_br, dtype=np.int64)
    eq_r = [blk["x_m"]]
    eq_c = [idx_x]
    eq_v = [np.ones(n_x, dtype=np.float64)]
    b_eq = np.ones(m_cnt, dtype=np.float64)
    ub_r = [blk["v_br"], idx_br, np.full(n_v, n_br, dtype=np.int64)]
    ub_c = [idx_v, blk["br_x"], idx_v]
    ub_v = [np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64), -blk["v_prob"] * inv_k]
    b_ub_base = np.zeros(n_br + 1, dtype=np.float64)
    b_ub_base[n_br] = macro_cap - 1.0
    n_base = n_x + n_v
    t_col = n_base
    r1 = ub_r + [n_br + 1 + blk["v_k"], n_br + 1 + np.arange(k_cnt, dtype=np.int64)]
    c1 = ub_c + [idx_v, np.full(k_cnt, t_col, dtype=np.int64)]
    v1 = ub_v + [-blk["v_prob"], -np.ones(k_cnt, dtype=np.float64)]
    b_ub1 = np.concatenate((b_ub_base, np.full(k_cnt, -1.0, dtype=np.float64)))
    c_obj1 = np.zeros(n_base + 1, dtype=np.float64)
    c_obj1[t_col] = 1.0
    a_eq1 = _csc_from_triplets(eq_r, eq_c, eq_v, m_cnt, n_base + 1)
    a_ub1 = _csc_from_triplets(r1, c1, v1, n_br + 1 + k_cnt, n_base + 1)
    res1 = _solve_lp(c_obj1, a_ub1, b_ub1, a_eq1, b_eq)
    t_star = max(0.0, float(res1.fun))
    r2 = ub_r + [n_br + 1 + blk["v_k"]]
    c2 = ub_c + [idx_v]
    v2 = ub_v + [-blk["v_prob"]]
    b_ub2 = np.concatenate((b_ub_base, np.full(k_cnt, t_star + EPS_TOL - 1.0, dtype=np.float64)))
    c_obj2 = np.zeros(n_base, dtype=np.float64)
    c_obj2[n_x:n_base] = -blk["v_prob"] * inv_k
    a_eq2 = _csc_from_triplets(eq_r, eq_c, eq_v, m_cnt, n_base)
    a_ub2 = _csc_from_triplets(r2, c2, v2, n_br + 1 + k_cnt, n_base)
    res2 = _solve_lp(c_obj2, a_ub2, b_ub2, a_eq2, b_eq)
    return _recover_policy(res2.x, emp, blk, 1.0, "C_100", y, m, h, n_x, n_x, None, t_star)


def _solve_budget_policy(emp, blk, budget, macro_cap, kind, y, m, h, t100_star=None):
    m_cnt = emp["M"]
    k_cnt = emp["K"]
    p_m = emp["p_m"]
    n_x = blk["n_x"]
    n_u = blk["n_u"]
    n_v = blk["n_v"]
    n_br = blk["n_br"]
    inv_k = 1.0 / float(k_cnt)
    off_u = n_x
    off_v = off_u + n_u
    n_base = off_v + n_v
    off_w = None
    off_big_w = None
    if kind == "CR":
        off_w = n_base
        off_big_w = off_w + n_x
        n_base = off_big_w + n_v
    elif kind == "L":
        off_w = n_base
        n_base = off_w + N_MASKS
    idx_x = np.arange(n_x, dtype=np.int64)
    idx_u = off_u + np.arange(n_u, dtype=np.int64)
    idx_v = off_v + np.arange(n_v, dtype=np.int64)
    idx_br = np.arange(n_br, dtype=np.int64)
    eq_r, eq_c, eq_v, eq_b = [], [], [], []
    eq_row = 0
    if kind == "CF":
        eq_r.append(blk["x_m"])
        eq_c.append(idx_x)
        eq_v.append(np.ones(n_x, dtype=np.float64))
        eq_b.append(np.full(m_cnt, float(budget), dtype=np.float64))
        eq_row += m_cnt
    else:
        eq_r.append(np.zeros(n_x, dtype=np.int64))
        eq_c.append(idx_x)
        eq_v.append(p_m[blk["x_m"]])
        eq_b.append(np.array([float(budget)], dtype=np.float64))
        eq_row += 1
    if kind == "CR":
        idx_w = off_w + idx_x
        eq_r.append(eq_row + blk["x_m"])
        eq_c.append(idx_w)
        eq_v.append(np.ones(n_x, dtype=np.float64))
        eq_b.append(np.ones(m_cnt, dtype=np.float64))
        eq_row += m_cnt
    elif kind == "L":
        eq_r.append(np.full(N_MASKS, eq_row, dtype=np.int64))
        eq_c.append(off_w + np.arange(N_MASKS, dtype=np.int64))
        eq_v.append(np.ones(N_MASKS, dtype=np.float64))
        eq_b.append(np.array([1.0], dtype=np.float64))
        eq_row += 1
    b_eq = np.concatenate(eq_b)
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    row = 0
    ub_r.extend([blk["u_m"], blk["x_m"]])
    ub_c.extend([idx_u, idx_x])
    ub_v.extend([np.ones(n_u, dtype=np.float64), np.ones(n_x, dtype=np.float64)])
    ub_b.append(np.ones(m_cnt, dtype=np.float64))
    row += m_cnt
    ub_r.extend([row + blk["v_br"], row + idx_br])
    ub_c.extend([idx_v, blk["br_x"]])
    ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
    ub_b.append(np.zeros(n_br, dtype=np.float64))
    row += n_br
    ub_r.extend([np.full(n_u, row, dtype=np.int64), np.full(n_v, row, dtype=np.int64)])
    ub_c.extend([idx_u, idx_v])
    ub_v.extend([-blk["u_prob"] * inv_k, -blk["v_prob"] * inv_k])
    ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
    row += 1
    if kind == "CR":
        idx_w = off_w + idx_x
        idx_big_w = off_big_w + np.arange(n_v, dtype=np.int64)
        ub_r.extend([row + idx_x, row + idx_x])
        ub_c.extend([idx_x, idx_w])
        ub_v.extend([np.ones(n_x, dtype=np.float64), -np.ones(n_x, dtype=np.float64)])
        ub_b.append(np.zeros(n_x, dtype=np.float64))
        row += n_x
        ub_r.extend([row + blk["v_br"], row + idx_br])
        ub_c.extend([idx_big_w, off_w + blk["br_x"]])
        ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
        ub_b.append(np.zeros(n_br, dtype=np.float64))
        row += n_br
        ub_r.append(row + blk["v_k"])
        ub_c.append(idx_big_w)
        ub_v.append(-blk["v_prob"])
        ub_b.append(np.full(k_cnt, float(t100_star) + EPS_TOL - 1.0, dtype=np.float64))
        row += k_cnt
        ub_r.append(np.full(n_v, row, dtype=np.int64))
        ub_c.append(idx_big_w)
        ub_v.append(-blk["v_prob"] * inv_k)
        ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
        row += 1
    elif kind == "L":
        ub_r.extend([row + idx_x, row + idx_x])
        ub_c.extend([idx_x, off_w + blk["x_u"]])
        ub_v.extend([np.ones(n_x, dtype=np.float64), -np.ones(n_x, dtype=np.float64)])
        ub_b.append(np.zeros(n_x, dtype=np.float64))
        row += n_x
    b_ub_base = np.concatenate(ub_b)
    t_col = n_base
    r1 = ub_r + [row + blk["u_k"], row + blk["v_k"], row + np.arange(k_cnt, dtype=np.int64)]
    c1 = ub_c + [idx_u, idx_v, np.full(k_cnt, t_col, dtype=np.int64)]
    v1 = ub_v + [-blk["u_prob"], -blk["v_prob"], -np.ones(k_cnt, dtype=np.float64)]
    b_ub1 = np.concatenate((b_ub_base, np.full(k_cnt, -1.0, dtype=np.float64)))
    c_obj1 = np.zeros(n_base + 1, dtype=np.float64)
    c_obj1[t_col] = 1.0
    a_eq1 = _csc_from_triplets(eq_r, eq_c, eq_v, eq_row, n_base + 1)
    a_ub1 = _csc_from_triplets(r1, c1, v1, row + k_cnt, n_base + 1)
    res1 = _solve_lp(c_obj1, a_ub1, b_ub1, a_eq1, b_eq)
    t_star = max(0.0, float(res1.fun))
    r2 = ub_r + [row + blk["u_k"], row + blk["v_k"]]
    c2 = ub_c + [idx_u, idx_v]
    v2 = ub_v + [-blk["u_prob"], -blk["v_prob"]]
    b_ub2 = np.concatenate((b_ub_base, np.full(k_cnt, t_star + EPS_TOL - 1.0, dtype=np.float64)))
    c_obj2 = np.zeros(n_base, dtype=np.float64)
    c_obj2[off_u:off_v] = -blk["u_prob"] * inv_k
    c_obj2[off_v : off_v + n_v] = -blk["v_prob"] * inv_k
    a_eq2 = _csc_from_triplets(eq_r, eq_c, eq_v, eq_row, n_base)
    a_ub2 = _csc_from_triplets(r2, c2, v2, row + k_cnt, n_base)
    res2 = _solve_lp(c_obj2, a_ub2, b_ub2, a_eq2, b_eq)
    return _recover_policy(res2.x, emp, blk, budget, kind, y, m, h, off_u, off_v, off_w, t_star)


def _solve_dev_bstar_cr(emp, blk, macro_cap, t100_star):
    m_cnt = emp["M"]
    k_cnt = emp["K"]
    p_m = emp["p_m"]
    n_x = blk["n_x"]
    n_u = blk["n_u"]
    n_v = blk["n_v"]
    n_br = blk["n_br"]
    inv_k = 1.0 / float(k_cnt)
    off_u = n_x
    off_v = off_u + n_u
    off_w = off_v + n_v
    off_big_w = off_w + n_x
    n_vars = off_big_w + n_v
    idx_x = np.arange(n_x, dtype=np.int64)
    idx_u = off_u + np.arange(n_u, dtype=np.int64)
    idx_v = off_v + np.arange(n_v, dtype=np.int64)
    idx_w = off_w + idx_x
    idx_big_w = off_big_w + np.arange(n_v, dtype=np.int64)
    idx_br = np.arange(n_br, dtype=np.int64)
    a_eq = _csc_from_triplets([blk["x_m"]], [idx_w], [np.ones(n_x, dtype=np.float64)], m_cnt, n_vars)
    b_eq = np.ones(m_cnt, dtype=np.float64)
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    row = 0
    ub_r.extend([blk["u_m"], blk["x_m"]])
    ub_c.extend([idx_u, idx_x])
    ub_v.extend([np.ones(n_u, dtype=np.float64), np.ones(n_x, dtype=np.float64)])
    ub_b.append(np.ones(m_cnt, dtype=np.float64))
    row += m_cnt
    ub_r.extend([row + blk["v_br"], row + idx_br])
    ub_c.extend([idx_v, blk["br_x"]])
    ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
    ub_b.append(np.zeros(n_br, dtype=np.float64))
    row += n_br
    ub_r.extend([row + blk["u_k"], row + blk["v_k"]])
    ub_c.extend([idx_u, idx_v])
    ub_v.extend([-blk["u_prob"], -blk["v_prob"]])
    ub_b.append(np.full(k_cnt, float(t100_star) + EPS_TOL - 1.0, dtype=np.float64))
    row += k_cnt
    ub_r.extend([np.full(n_u, row, dtype=np.int64), np.full(n_v, row, dtype=np.int64)])
    ub_c.extend([idx_u, idx_v])
    ub_v.extend([-blk["u_prob"] * inv_k, -blk["v_prob"] * inv_k])
    ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
    row += 1
    ub_r.extend([row + idx_x, row + idx_x])
    ub_c.extend([idx_x, idx_w])
    ub_v.extend([np.ones(n_x, dtype=np.float64), -np.ones(n_x, dtype=np.float64)])
    ub_b.append(np.zeros(n_x, dtype=np.float64))
    row += n_x
    ub_r.extend([row + blk["v_br"], row + idx_br])
    ub_c.extend([idx_big_w, off_w + blk["br_x"]])
    ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
    ub_b.append(np.zeros(n_br, dtype=np.float64))
    row += n_br
    ub_r.append(row + blk["v_k"])
    ub_c.append(idx_big_w)
    ub_v.append(-blk["v_prob"])
    ub_b.append(np.full(k_cnt, float(t100_star) + EPS_TOL - 1.0, dtype=np.float64))
    row += k_cnt
    ub_r.append(np.full(n_v, row, dtype=np.int64))
    ub_c.append(idx_big_w)
    ub_v.append(-blk["v_prob"] * inv_k)
    ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
    row += 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:n_x] = p_m[blk["x_m"]]
    a_ub = _csc_from_triplets(ub_r, ub_c, ub_v, row, n_vars)
    res = _solve_lp(c_obj, a_ub, np.concatenate(ub_b), a_eq, b_eq)
    return float(np.clip(res.fun, 0.0, 1.0))


def _solve_dev_regret(emp, blk, budget, macro_cap, t_c_star, t100_star):
    m_cnt = emp["M"]
    k_cnt = emp["K"]
    p_m = emp["p_m"]
    n_x = blk["n_x"]
    n_u = blk["n_u"]
    n_v = blk["n_v"]
    n_br = blk["n_br"]
    inv_k = 1.0 / float(k_cnt)
    off_u = n_x
    off_v = off_u + n_u
    off_w = off_v + n_v
    off_big_w = off_w + n_x
    t_col = off_big_w + n_v
    n_vars = t_col + 1
    idx_x = np.arange(n_x, dtype=np.int64)
    idx_u = off_u + np.arange(n_u, dtype=np.int64)
    idx_v = off_v + np.arange(n_v, dtype=np.int64)
    idx_w = off_w + idx_x
    idx_big_w = off_big_w + np.arange(n_v, dtype=np.int64)
    idx_br = np.arange(n_br, dtype=np.int64)
    eq_r = [np.zeros(n_x, dtype=np.int64), 1 + blk["x_m"]]
    eq_c = [idx_x, idx_w]
    eq_v = [p_m[blk["x_m"]], np.ones(n_x, dtype=np.float64)]
    b_eq = np.concatenate((np.array([float(budget)], dtype=np.float64), np.ones(m_cnt, dtype=np.float64)))
    a_eq = _csc_from_triplets(eq_r, eq_c, eq_v, 1 + m_cnt, n_vars)
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    row = 0
    ub_r.extend([blk["u_m"], blk["x_m"]])
    ub_c.extend([idx_u, idx_x])
    ub_v.extend([np.ones(n_u, dtype=np.float64), np.ones(n_x, dtype=np.float64)])
    ub_b.append(np.ones(m_cnt, dtype=np.float64))
    row += m_cnt
    ub_r.extend([row + blk["v_br"], row + idx_br])
    ub_c.extend([idx_v, blk["br_x"]])
    ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
    ub_b.append(np.zeros(n_br, dtype=np.float64))
    row += n_br
    ub_r.extend([row + blk["u_k"], row + blk["v_k"]])
    ub_c.extend([idx_u, idx_v])
    ub_v.extend([-blk["u_prob"], -blk["v_prob"]])
    ub_b.append(np.full(k_cnt, float(t_c_star) + EPS_TOL - 1.0, dtype=np.float64))
    row += k_cnt
    ub_r.extend([np.full(n_u, row, dtype=np.int64), np.full(n_v, row, dtype=np.int64)])
    ub_c.extend([idx_u, idx_v])
    ub_v.extend([-blk["u_prob"] * inv_k, -blk["v_prob"] * inv_k])
    ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
    row += 1
    ub_r.extend([row + idx_x, row + idx_x])
    ub_c.extend([idx_x, idx_w])
    ub_v.extend([np.ones(n_x, dtype=np.float64), -np.ones(n_x, dtype=np.float64)])
    ub_b.append(np.zeros(n_x, dtype=np.float64))
    row += n_x
    ub_r.extend([row + blk["v_br"], row + idx_br])
    ub_c.extend([idx_big_w, off_w + blk["br_x"]])
    ub_v.extend([np.ones(n_v, dtype=np.float64), -np.ones(n_br, dtype=np.float64)])
    ub_b.append(np.zeros(n_br, dtype=np.float64))
    row += n_br
    ub_r.extend([row + blk["v_k"], row + np.arange(k_cnt, dtype=np.int64)])
    ub_c.extend([idx_big_w, np.full(k_cnt, t_col, dtype=np.int64)])
    ub_v.extend([-blk["v_prob"], -np.ones(k_cnt, dtype=np.float64)])
    ub_b.append(np.full(k_cnt, -1.0, dtype=np.float64))
    row += k_cnt
    ub_r.append(np.full(n_v, row, dtype=np.int64))
    ub_c.append(idx_big_w)
    ub_v.append(-blk["v_prob"] * inv_k)
    ub_b.append(np.array([macro_cap - 1.0], dtype=np.float64))
    row += 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[t_col] = 1.0
    a_ub = _csc_from_triplets(ub_r, ub_c, ub_v, row, n_vars)
    res = _solve_lp(c_obj, a_ub, np.concatenate(ub_b), a_eq, b_eq)
    return max(0.0, float(res.fun) - float(t100_star))


def _calibrate_delta(y, m, h, g, seed):
    y_vals = np.unique(y)
    k_cnt = int(len(y_vals))
    counts = [int(np.sum(y == yv)) for yv in y_vals]
    if any(c < 2 for c in counts):
        return 0.0
    rng = np.random.default_rng(int(seed) * 1009 + int(g))
    tr_idx, val_idx = [], []
    for yv in y_vals:
        idx = np.flatnonzero(y == yv)
        perm = rng.permutation(idx)
        n_tr = len(idx) // 2
        tr_idx.append(perm[:n_tr])
        val_idx.append(perm[n_tr:])
    tr = np.concatenate(tr_idx)
    val = np.concatenate(val_idx)
    y_tr, m_tr, h_tr = y[tr], m[tr], h[tr]
    y_val, m_val, h_val = y[val], m[val], h[val]
    emp_tr = _build_emp(y_tr, m_tr, h_tr)
    blk_tr = _build_block(emp_tr, pv_only=False)
    macro_cap_tr = emp_tr["macro_raw"] + 0.01
    p_val = np.bincount(m_val, minlength=N_CLASSES).astype(np.float64) / float(len(m_val))
    l_raw_val = (m_val != y_val).astype(np.float64)
    _, _, macro_raw_val = _class_metrics(l_raw_val, y_val, y_vals)
    val_class_idx = [np.flatnonzero(y_val == yv) for yv in y_vals]
    has_var = all(len(ci) >= 2 for ci in val_class_idx)
    deltas = []
    for budget in CAL_BUDGETS:
        if abs(budget - 1.0) < 1e-9:
            pol = _solve_c100(emp_tr, blk_tr, macro_cap_tr, y_tr, m_tr, h_tr)
            kind = "C_100"
        else:
            pol = _solve_budget_policy(emp_tr, blk_tr, budget, macro_cap_tr, "C", y_tr, m_tr, h_tr)
            kind = "C"
        x_val = _rebalance(set(pol["m_obs"]), pol["x_mat"], pol["w_dev"], p_val, budget, kind)
        l_c_val = _eval_losses(x_val, pol["k0_mat"], pol["k1_dict"], y_val, m_val, h_val)
        _, _, macro_val = _class_metrics(l_c_val, y_val, y_vals)
        opt_b = max(0.0, (macro_val - macro_raw_val) - (pol["macro_dev"] - emp_tr["macro_raw"]))
        if has_var:
            var_sum = 0.0
            for ci in val_class_idx:
                diff = l_c_val[ci] - l_raw_val[ci]
                var_sum += float(np.var(diff, ddof=1)) / float(len(ci))
            se_b = math.sqrt(max(0.0, var_sum) / float(k_cnt * k_cnt))
        else:
            se_b = 0.0
        delta_b = min(0.01, max(0.0, 0.01 - opt_b - se_b / math.sqrt(2.0)))
        deltas.append(float(delta_b))
    return float(min(deltas))


def _serialize_policy(pol):
    x_ser = {}
    for mv in pol["m_obs"]:
        entries = []
        for ui in range(N_MASKS):
            val = float(pol["x_mat"][mv, ui])
            if val > SERIAL_TOL:
                entries.append([int(ui), val])
        if entries:
            x_ser[str(mv)] = entries
    k0_ser = {}
    if pol["kind"] != "C_100":
        for mv in pol["m_obs"]:
            k0_ser[str(mv)] = [float(v) for v in pol["k0_mat"][mv].tolist()]
    k1_ser = {}
    for (mv, ui, bv), row in sorted(pol["k1_dict"].items()):
        k1_ser[f"{mv}:{ui}:{bv}"] = [float(v) for v in row.tolist()]
    out = {"m_obs": [int(mv) for mv in pol["m_obs"]], "x": x_ser, "k0": k0_ser, "k1": k1_ser}
    if pol["kind"] == "CR":
        wm_ser = {}
        for mv in pol["m_obs"]:
            entries = []
            for ui in range(N_MASKS):
                val = float(pol["w_dev"][mv, ui])
                if val > SERIAL_TOL:
                    entries.append([int(ui), val])
            wm_ser[str(mv)] = entries
        out["w_m"] = wm_ser
    elif pol["kind"] == "L":
        out["w_u"] = [[int(ui), float(pol["w_dev"][ui])] for ui in range(N_MASKS) if float(pol["w_dev"][ui]) > SERIAL_TOL]
    return out


def _deserialize_policy(ser, kind):
    m_obs_set = set(int(mv) for mv in ser["m_obs"])
    x_dev = np.zeros((N_CLASSES, N_MASKS), dtype=np.float64)
    for m_str, entries in ser["x"].items():
        mv = int(m_str)
        for ui, val in entries:
            x_dev[mv, int(ui)] = float(val)
    k0_mat = EYE5.copy()
    for m_str, row in ser["k0"].items():
        k0_mat[int(m_str)] = np.asarray(row, dtype=np.float64)
    k1_dict = {}
    for key, row in ser["k1"].items():
        m_s, u_s, b_s = key.split(":")
        k1_dict[(int(m_s), int(u_s), int(b_s))] = np.asarray(row, dtype=np.float64)
    w_dev = None
    if kind == "CR":
        w_dev = np.zeros((N_CLASSES, N_MASKS), dtype=np.float64)
        for m_str, entries in ser["w_m"].items():
            mv = int(m_str)
            for ui, val in entries:
                w_dev[mv, int(ui)] = float(val)
    elif kind == "L":
        w_dev = np.zeros(N_MASKS, dtype=np.float64)
        for ui, val in ser["w_u"]:
            w_dev[int(ui)] = float(val)
    return m_obs_set, x_dev, w_dev, k0_mat, k1_dict


def fit(data, seed):
    arr = _as_rows(data)
    groups = sorted(int(g) for g in np.unique(arr[:, 0]))
    state_groups = {}
    for g in groups:
        sub = arr[arr[:, 0] == g]
        y = sub[:, 1]
        m = sub[:, 2]
        h = sub[:, 3]
        delta_cal = _calibrate_delta(y, m, h, g, seed)
        emp = _build_emp(y, m, h)
        blk_full = _build_block(emp, pv_only=False)
        blk_pv = _build_block(emp, pv_only=True)
        macro_cap = emp["macro_raw"] + delta_cal
        c100 = _solve_c100(emp, blk_full, macro_cap, y, m, h)
        t100_star = c100["t_stage1"]
        cr100 = _solve_budget_policy(emp, blk_full, 1.0, macro_cap, "CR", y, m, h, t100_star=t100_star)
        if abs(cr100["t_stage1"] - t100_star) > EPS_TIE:
            raise RuntimeError(f"Group {g}: CR_100 mismatch {cr100['t_stage1']} vs {t100_star}")
        pols_by_b = {}
        for budget in BUDGETS:
            c_b = _solve_budget_policy(emp, blk_full, budget, macro_cap, "C", y, m, h)
            cr_b = _solve_budget_policy(emp, blk_full, budget, macro_cap, "CR", y, m, h, t100_star=t100_star)
            l_b = _solve_budget_policy(emp, blk_full, budget, macro_cap, "L", y, m, h)
            pv_b = _solve_budget_policy(emp, blk_pv, budget, macro_cap, "PV", y, m, h)
            cf_b = _solve_budget_policy(emp, blk_full, budget, macro_cap, "CF", y, m, h)
            min_rival = min(cr_b["t_stage1"], l_b["t_stage1"], pv_b["t_stage1"], cf_b["t_stage1"])
            if c_b["t_stage1"] > min_rival + EPS_TIE:
                raise RuntimeError(f"Group {g} B={budget}: C worst error {c_b['t_stage1']} > rival {min_rival}")
            pols_by_b[budget] = {"C": c_b, "CR": cr_b, "L": l_b, "PV": pv_b, "CF": cf_b}
        t_c_75 = pols_by_b[0.75]["C"]["t_stage1"]
        t_c_375 = pols_by_b[0.375]["C"]["t_stage1"]
        if t100_star > t_c_75 + EPS_TIE or t_c_75 > t_c_375 + EPS_TIE:
            raise RuntimeError(f"Group {g}: monotonicity violated ({t100_star}, {t_c_75}, {t_c_375})")
        dev_bstar_cr = _solve_dev_bstar_cr(emp, blk_full, macro_cap, t100_star)
        dev_regret = {}
        for budget in BUDGETS:
            c_b = pols_by_b[budget]["C"]
            cr_b = pols_by_b[budget]["CR"]
            reg = _solve_dev_regret(emp, blk_full, budget, macro_cap, c_b["t_stage1"], t100_star)
            gap_cr_c = cr_b["t_stage1"] - c_b["t_stage1"]
            if reg <= EPS_TOL and gap_cr_c > EPS_TIE:
                raise RuntimeError(f"Group {g} B={budget}: regret {reg}<=1e-7 but CR-C gap {gap_cr_c}>1e-6")
            if gap_cr_c <= EPS_TOL - 1e-8 and reg > EPS_TOL + 1e-8:
                raise RuntimeError(f"Group {g} B={budget}: CR-C gap {gap_cr_c}<=1e-7 but regret {reg}>1e-7")
            dev_regret[budget] = float(reg)
        copy_flags = {}
        ser_pols = {"C_100": _serialize_policy(c100)}
        for budget in BUDGETS:
            tag = _b_tag(budget)
            pdict = pols_by_b[budget]
            c_b = pdict["C"]
            copied = None
            for rname in RIVAL_PRIORITY:
                rv = pdict[rname]
                if rv["t_dev"] <= c_b["t_dev"] + EPS_TIE and rv["macro_dev"] <= c_b["macro_dev"] + EPS_TIE:
                    copied = rname
                    break
            copy_flags[tag] = copied
            for rname in ("CR", "L", "PV", "CF"):
                ser_pols[f"{rname}_{tag}"] = _serialize_policy(pdict[rname])
            ser_pols[f"C_{tag}"] = None if copied is not None else _serialize_policy(c_b)
        state_groups[str(g)] = {
            "dev_regret_75": float(dev_regret[0.75]),
            "dev_regret_375": float(dev_regret[0.375]),
            "dev_bstar_cr": float(dev_bstar_cr),
            "dev_delta_cal": float(delta_cal),
            "copy_75": copy_flags["75"],
            "copy_375": copy_flags["375"],
            "policies": ser_pols,
        }
    state = {"groups": state_groups}
    encoded = json.dumps(state, allow_nan=False).encode("utf-8")
    if len(encoded) >= MAX_STATE_BYTES:
        raise RuntimeError(f"Serialized state exceeds 4MB: {len(encoded)} bytes")
    return state


def _eval_serialized(ser, kind, budget, p_eval, y, m, h):
    m_obs_set, x_dev, w_dev, k0_mat, k1_dict = _deserialize_policy(ser, kind)
    x_eval = _rebalance(m_obs_set, x_dev, w_dev, p_eval, budget, kind)
    return _eval_losses(x_eval, k0_mat, k1_dict, y, m, h)


def _paired_boot_ses(l_c, l_cr, l_l, y, y_vals, g):
    class_idx = [np.flatnonzero(y == yv) for yv in y_vals]
    if all(len(ci) <= 1 for ci in class_idx):
        return 0.0, 0.0
    rng = np.random.default_rng(100003 + int(g))
    n_boot = 1000
    k_cnt = len(y_vals)
    ec = np.empty((n_boot, k_cnt), dtype=np.float64)
    ecr = np.empty((n_boot, k_cnt), dtype=np.float64)
    el = np.empty((n_boot, k_cnt), dtype=np.float64)
    for k_i, ci in enumerate(class_idx):
        nk = len(ci)
        w = rng.multinomial(nk, np.full(nk, 1.0 / float(nk)), size=n_boot).astype(np.float64)
        inv_nk = 1.0 / float(nk)
        ec[:, k_i] = (w @ l_c[ci]) * inv_nk
        ecr[:, k_i] = (w @ l_cr[ci]) * inv_nk
        el[:, k_i] = (w @ l_l[ci]) * inv_nk
    wc = ec.max(axis=1)
    se_cr = float(np.std(ecr.max(axis=1) - wc, ddof=1))
    se_l = float(np.std(el.max(axis=1) - wc, ddof=1))
    return se_cr, se_l


def score(state, data):
    arr = _as_rows(data)
    groups = sorted(int(g) for g in np.unique(arr[:, 0]))
    results = []
    for g in groups:
        g_key = str(g)
        if g_key not in state["groups"]:
            raise KeyError(f"Group {g} missing from fitted state")
        gs = state["groups"][g_key]
        pols = gs["policies"]
        sub = arr[arr[:, 0] == g]
        y = sub[:, 1]
        m = sub[:, 2]
        h = sub[:, 3]
        y_vals = np.unique(y)
        p_eval = np.bincount(m, minlength=N_CLASSES).astype(np.float64) / float(len(m))
        losses = {}
        losses["C_100"] = _eval_serialized(pols["C_100"], "C_100", 1.0, p_eval, y, m, h)
        for budget in BUDGETS:
            tag = _b_tag(budget)
            for rname in ("CR", "L", "PV", "CF"):
                losses[f"{rname}_{tag}"] = _eval_serialized(pols[f"{rname}_{tag}"], rname, budget, p_eval, y, m, h)
            copied = gs[f"copy_{tag}"]
            if copied is not None:
                losses[f"C_{tag}"] = losses[f"{copied}_{tag}"]
            else:
                losses[f"C_{tag}"] = _eval_serialized(pols[f"C_{tag}"], "C", budget, p_eval, y, m, h)
        l_raw = (m != y).astype(np.float64)
        _, _, m_raw = _class_metrics(l_raw, y, y_vals)
        wm = {}
        for pname, lvec in losses.items():
            _, w_err, m_err = _class_metrics(lvec, y, y_vals)
            wm[pname] = (w_err, m_err)
        gain_cr_c_75 = wm["CR_75"][0] - wm["C_75"][0]
        gain_l_c_75 = wm["L_75"][0] - wm["C_75"][0]
        gain_pv_c_75 = wm["PV_75"][0] - wm["C_75"][0]
        gain_cf_c_75 = wm["CF_75"][0] - wm["C_75"][0]
        gain_cr_c_375 = wm["CR_375"][0] - wm["C_375"][0]
        gain_l_c_375 = wm["L_375"][0] - wm["C_375"][0]
        delta_l_c_75_375 = gain_l_c_75 - gain_l_c_375
        worst_c_75 = wm["C_75"][0]
        worst_c_100 = wm["C_100"][0]
        macro_delta_c_75 = wm["C_75"][1] - m_raw
        macro_viol_c_75 = 1.0 if macro_delta_c_75 > 0.01 else 0.0
        se_cr_75, se_l_75 = _paired_boot_ses(losses["C_75"], losses["CR_75"], losses["L_75"], y, y_vals, g)
        rec = {
            "group": int(g),
            "gain_cr_c_75": float(gain_cr_c_75),
            "gain_l_c_75": float(gain_l_c_75),
            "gain_pv_c_75": float(gain_pv_c_75),
            "gain_cf_c_75": float(gain_cf_c_75),
            "gain_cr_c_375": float(gain_cr_c_375),
            "delta_l_c_75_375": float(delta_l_c_75_375),
            "worst_c_75": float(worst_c_75),
            "worst_c_100": float(worst_c_100),
            "macro_delta_c_75": float(macro_delta_c_75),
            "macro_viol_c_75": float(macro_viol_c_75),
            "dev_regret_75": float(gs["dev_regret_75"]),
            "dev_regret_375": float(gs["dev_regret_375"]),
            "dev_bstar_cr": float(gs["dev_bstar_cr"]),
            "dev_delta_cal": float(gs["dev_delta_cal"]),
            "se_gain_cr_c_75": float(se_cr_75),
            "se_gain_l_c_75": float(se_l_75),
        }
        for k in METRIC_KEYS:
            if not math.isfinite(rec[k]):
                raise RuntimeError(f"Non-finite metric {k} for group {g}")
        results.append(rec)
    return results
