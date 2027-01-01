"""Matched CIFAR-100N review policies for the archived calibration study."""

import hashlib
import json
import os
from pathlib import Path
import sys

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy.optimize import linprog

SHA256 = "95f8f980e24424c41ef9901f904ed1acde3ff245418da1579557ac846d9838e7"
TIE, AUDIT = 1e-7, 1e-6
K = 5
MASKS = range(1, 32)
Q = slice(75, 80)


def split_tables(path, split, seed):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Unrecognized image table")
    rows = np.asarray(json.loads(data), dtype=int)
    if rows.shape != (49000, 5) or np.any(rows < 0) or np.any(rows >= (2, 20, K, K, 6)):
        raise ValueError("Unexpected image schema")
    if not np.all(np.bincount(rows[:, 0]*100 + rows[:, 1]*K + rows[:, 2], minlength=200) == 245):
        raise ValueError("Unbalanced archived split")
    membership = rows[:, 0].copy()
    if split == "reverse":
        membership = 1 - membership
    elif split in ("resplit_a", "resplit_b"):
        # Permute independently within each (superclass, true label) stratum.
        rng = np.random.default_rng([seed, int(split == "resplit_b")])
        strata = rows[:, 1] * K + rows[:, 2]
        for code in range(100):
            idx = rng.permutation(np.flatnonzero(strata == code))
            membership[idx[:245]] = 0
            membership[idx[245:]] = 1
    elif split != "original":
        raise ValueError("Unknown split")
    counts = np.zeros((2, 20, K, K, 6))
    np.add.at(counts, (membership, *rows[:, 1:].T), 1)
    if not np.all(counts.sum(axis=(-1, -2)) == 245):
        raise ValueError("Unbalanced evaluation strata")
    return counts / 245


def accuracies(table, mask):
    """Linear map from action masses to correct predictions conditional on y."""
    indicator = (mask >> np.arange(6)) & 1
    review_one = table @ indicator
    pred = table.sum(axis=2)
    channels = (pred, pred - review_one, review_one)
    acc = np.zeros((K, 81))
    for i, channel in enumerate(channels):
        for y in range(K):
            acc[y, 25*i+y:25*(i+1):K] = channel[y]
    return acc


def solve(table, mask, budget, *, uniform=False, faces=None):
    # Each action block has shape (prediction, decision). The free block sums
    # to 1-q, and each of the two paid blocks sums to q for a given prediction.
    freq = table.sum(axis=2).mean(axis=0)
    acc = accuracies(table, mask)
    threshold = np.trace(table.sum(axis=2)) / K - .01
    eq = np.zeros((16, 81))
    eq[0, Q] = freq
    eq[1:, :75] = np.kron(np.eye(15), np.ones((1, K)))
    eq[1:, Q] = np.vstack([np.eye(K), -np.eye(K), -np.eye(K)])
    rhs = np.r_[budget, np.ones(K), np.zeros(2*K)]
    obj = np.zeros(81)
    obj[-1] = -1
    # The final variable is the worst class success probability.
    upper = [-(acc + obj), -acc.mean(axis=0, keepdims=True)]
    bounds = [np.zeros(K), [-threshold]]
    if faces is not None:
        # Standalone free and paid minimax face restrictions, including
        # the original macro constraint on each normalized decoder.
        for cells, mass, optimum in zip((slice(0, 25), slice(25, 75)),
                                         (1-budget, budget), faces):
            face = np.zeros_like(acc)
            face[:, cells] = acc[:, cells]
            upper.extend([-face, -face.mean(axis=0, keepdims=True)])
            bounds.extend([np.full(K, -mass*(optimum-1e-9)), [-mass*threshold]])
    limits = [(0, 1)] * 81
    limits[Q] = [(budget, budget) if uniform or f == 0 else (0, 1) for f in freq]
    A, b = np.vstack(upper), np.concatenate(bounds)
    result = linprog(obj, A, b, eq, rhs, bounds=limits, method="highs-ds",
                     options={"primal_feasibility_tolerance": 1e-9,
                              "dual_feasibility_tolerance": 1e-9})
    if not result.success:
        raise RuntimeError(result.message)
    x = result.x
    if (np.max(A @ x - b) > AUDIT or np.max(abs(eq @ x - rhs)) > AUDIT
            or x.min() < -AUDIT or abs((acc @ x).min() - x[-1]) > AUDIT):
        raise ValueError("Invalid LP solution")
    return x


def best_set(fits, slack=0.):
    optimum = max(x[-1] for x in fits.values())
    return {m for m, x in fits.items() if x[-1] >= optimum - slack - TIE}


def fit(dev, budget):
    free = solve(dev, 1, 0., uniform=True)
    paid = {m: solve(dev, m, 1., uniform=True) for m in MASKS}
    full, near = best_set(paid), best_set(paid, .01)
    mixture = {m: solve(dev, m, budget, uniform=True, faces=(free[-1], paid[m][-1]))
               for m in full}
    separate = best_set(mixture)
    adaptive = {m: solve(dev, m, budget) for m in MASKS}
    constant = {m: solve(dev, m, budget, uniform=True) for m in MASKS}

    def choose(fits, allowed):
        top = best_set({m: fits[m] for m in allowed})
        mask = min(top, key=lambda m: (m not in separate, m not in full, m not in near, m))
        return mask, fits[mask]

    return {"joint": choose(adaptive, MASKS), "full_refit": choose(adaptive, full),
            "near_refit": choose(adaptive, near), "separate_refit": choose(adaptive, separate),
            "uniform": choose(constant, MASKS)}


def deploy(policy, dev, pred, budget):
    """Adjust spend using unlabeled prediction frequencies; keep decoders fixed."""
    mask, x = policy
    q = np.clip(x[Q], 0, 1)
    rate = pred @ q
    adjusted = (q * budget / rate if rate > budget
                else q + (1-q) * (budget-rate)/(1-rate))
    if abs(pred @ adjusted - budget) > 1e-9:
        raise ValueError("Spending mismatch")
    z = np.zeros_like(x)
    totals = dev.sum(axis=0)
    one = totals @ ((mask >> np.arange(6)) & 1)
    support = (totals.sum(axis=1), totals.sum(axis=1)-one, one)
    for branch, masses in enumerate(x[:75].reshape(3, K, K)):
        weights = np.maximum(masses, 0)
        denom = weights.sum(axis=1, keepdims=True)
        present = (denom > 1e-10) & (support[branch][:, None] > 1e-10)
        decoder = np.divide(weights, denom, out=np.eye(K), where=present)
        got = adjusted if branch else 1 - adjusted
        z[branch*25:(branch+1)*25] = (got[:, None] * decoder).ravel()
    z[Q] = adjusted
    return mask, z


def run(job, path):
    train, test = split_tables(path, job["split"], job["seed"])
    level, metric = job["benchmark"].split("_")
    budget = {"quarter": .25, "half": .5}[level]
    values = {}
    for dev, held in zip(train, test):
        policies = fit(dev, budget)
        pred = held.sum(axis=2).mean(axis=0)
        raw = 1 - np.diag(held.sum(axis=2))
        errors = {"raw": raw}
        for method, policy in policies.items():
            mask, weights = deploy(policy, dev, pred, budget)
            errors[method] = 1 - accuracies(held, mask) @ weights
        for method, err in errors.items():
            value = {"error": err.max(), "violations": err.mean() > raw.mean() + .01 + 1e-9}[metric]
            values.setdefault(method, []).append(float(value))
    return {"job": job, "scores": {m: round(float(np.mean(v)), 12) for m, v in values.items()}}


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    request = json.loads(src.read_text(encoding="utf-8-sig"))
    protocol = json.loads(Path(__file__).with_name("protocol.json").read_text(encoding="utf-8-sig"))
    if request["protocol"] != protocol:
        raise ValueError("Protocol mismatch")
    job = request["job"]
    if (job["split"] not in protocol["splits"] or job["seed"] not in protocol["seeds"]
            or job["benchmark"] not in protocol["benchmarks"]):
        raise ValueError("Unregistered job")
    result = run(job, Path("study-data.json"))
    dst.write_text(json.dumps(result, allow_nan=False), encoding="utf-8")
