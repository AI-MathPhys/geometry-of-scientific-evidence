"""Transport of empirical gap envelopes. Run with the pinned companion root."""
import os
import sys
from pathlib import Path
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
import pandas as pd

out = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
sys.path[:0] = [str(repo / sub) for sub in ("src", "experiments")]
from exp13_real_multifidelity_and_audits import _load_raman_3tier
from exp3_darcy_pde import _get_geom, _sample_field

records = []
def compare(name, fit, pred, target, eps):
    for quantile in (.90, 1.):
        radius = np.quantile(np.abs(fit), quantile)
        assert np.isfinite(radius) and np.isfinite(pred + target).all()
        accept = np.abs(pred) - radius >= -eps
        wrong = np.where(pred >= 0, target < -eps, target > eps)
        miss = np.abs(pred - target) > radius + 1e-12
        records.append([name, quantile, eps, radius, len(pred), miss.sum(), accept.sum(),
                        (accept & wrong).sum(), wrong.sum()])

def gaps(values):
    i, j = np.triu_indices(len(values), 1)
    return values[i] - values[j]

ram = _load_raman_3tier()
assert ram["sugar_names"][:2] == ["Sucrose", "Fructose"]
def score(a):
    return a[:, 0] - 0.5 * a[:, 1]
slow, fast, nominal = [score(ram[k]) for k in ("t1_mean", "t0_mean", "c_nom")]
cal, test = np.split(np.random.default_rng(421).permutation(240), 2)
for name, source, observed in [("slow", slow, slow), ("moved", slow, fast),
                               ("refit", fast, fast)]:
    compare("Raman_" + name, gaps((source - nominal)[cal]), gaps(observed[test]),
            gaps(nominal[test]), 0.)

a, b = [np.load(repo / "data" / ("worfbench_qwen3_" + name + ".npz"))
        for name in ("81x64", "test_81x32")]
assert np.array_equal(a["workflows"], b["workflows"])
assert not set(a["task_ids"]).intersection(b["task_ids"])
left, right = [], []
for domain in np.unique(a["domains"]):
    idx = np.flatnonzero(a["domains"] == domain)
    assert len(idx) == 16 and (b["domains"] == domain).sum() == 8
    left.extend(idx[::2])
    right.extend(idx[1::2])
x, y = a["scores"].astype(float), b["scores"].astype(float)
f, g, h = [v.mean(axis=1) for v in (x[:, left], x[:, right], y)]
fit = gaps(f-g)
compare("Workflow_half", fit, gaps(f), gaps(h), .025)
compare("Workflow_full", fit, gaps((f+g)/2), gaps(h), .025)
for d in np.unique(b["domains"]):
    compare("Workflow_" + d, fit, gaps((f+g)/2), gaps(y[:, b["domains"]==d].mean(axis=1)), .025)

geom = _get_geom()
sim = geom["sim"]
xy = geom["sensor_xy"]
near, far = [np.argsort(np.linalg.norm(xy - [.52, ordinate], axis=1), kind="stable")[:8]
             for ordinate in (.28, .78)]
rows = []
for seed in range(421000, 421280):
    k = np.exp(_sample_field(np.random.default_rng(seed), geom)[0])
    base = sim.solve(k, source=None) - geom["h0_base"]
    u = [np.sum(geom["w_cells"][i]*sim.solve(k, source=geom["sources"][i]))
         - geom["pump_penalties"][i] for i in range(2)]
    rows.append([u[0] - u[1]] + [base[geom["sensor_ij"][j]] for j in np.r_[near, far]])
z = np.array(rows)
def predict(X):
    design = np.column_stack([np.ones(len(z)), X])
    return design @ np.linalg.lstsq(design[:80], z[:80,0], rcond=None)[0]
p, q = predict(z[:,1:9]), predict(z[:,9:])
for name, source, observed in [("near",p,p), ("moved",p,q), ("refit",q,q)]:
    compare("Darcy_" + name, (source-z[:,0])[80:160], observed[160:], z[160:,0], .004)
frame = pd.DataFrame(records, columns="case q epsilon radius n miss endorse wrong naive_wrong".split())
frame.to_csv(out/"transfer.csv", index=False, float_format="%.10g", lineterminator="\n")
print(frame.to_string(index=False))
