"""Check saved experiments without importing or running model-generated code."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DOMAINS = ("air", "electricity", "wearable")


def load(path):
    return json.loads(path.read_bytes())


def fingerprint(obj):
    return sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def file_digest(obj):
    return sha256((json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode()).hexdigest()


def check(p, name, inputs):
    item = load(p / (name+".json"))
    f, fit = item["freeze"], item["fit"]
    assert f["design"] == load(p / "design.json")["plan"]
    assert f["source_hash"] == sha256((p / "experiment.py").read_bytes()).hexdigest()
    assert f["audit_hash"] == fingerprint(load(p / "audit.json"))
    assert load(p / "audit.json")["pass"] and fit["ok"]
    assert f["fit_hash"] == fingerprint(fit) and fit["seed"] == f["seed"]
    assert file_digest(f) == item["result"]["freeze_sha256"]
    assert file_digest(item["rows"]) == item["result"]["raw_sha256"]
    assert len(item["rows"]) == 1 and item["rows"][0] == dict(
        group=0, **item["result"]["result"]["metrics"])
    if not inputs:
        return
    path = inputs / name / "study-data.json"
    assert sha256(path.read_bytes()).hexdigest() == item["table"]["data_sha256"]
    data = load(path)
    splits = [[row[1:] for row in data if row[0] == i] for i in (0, 1)]
    assert f["data_hash"] == fingerprint(splits)
    assert not set(row[-1] for row in splits[0]) & set(row[-1] for row in splits[1])
    if p.name == "shared":
        return replay(item, np.asarray(splits[1], dtype=int))


def replay(item, data):
    # Recompute from serialized probabilities alone. Draw entire evaluation
    # participants or calendar weeks jointly for every policy in each contrast.
    _, y, m, h, block = data.T
    labels, inverse = np.unique(block, return_inverse=True)
    n = len(labels)
    rng = np.random.default_rng(20261229)
    weights = np.vstack([np.ones(n),rng.multinomial(n,np.ones(n)/n,4000)])
    def counts(mask):
        return np.bincount(inverse,weights=mask,minlength=n)
    total = weights @ counts(np.ones(len(y)))
    output = item["rows"][0]
    results = {}
    for label, policies in item["fit"]["state"]["groups"]["0"]["policies"].items():
        assert policies["A"] == policies["AR"]
        scores = {}
        for key, pol in policies.items():
            q = np.array(pol["q"])[m]
            no = np.asarray(pol["p0"])[m,y]
            yes = np.asarray(pol["p1"])[m,(h >= pol["k"]).astype(int),y]
            rate = weights @ counts(q) / total
            b = int(label)/100
            # q' = intercept + slope * q. Match each resample independently.
            slope = np.minimum(b/np.maximum(rate,1e-15),(1-b)/np.maximum(1-rate,1e-15))
            intercept = b - rate*slope
            adjusted = intercept[0]+slope[0]*q
            np.testing.assert_allclose(adjusted.mean(),b,atol=1e-9)
            def error(mask):
                mass = weights @ counts(mask)
                errors = weights @ counts(mask*(1-no))
                errors += intercept * (weights @ counts(mask*(no-yes)))
                errors += slope * (weights @ counts(mask*q*(no-yes)))
                return np.divide(errors,mass,out=np.full(len(mass),np.nan),where=mass>0)
            scores[key] = np.max([error(y==c) for c in range(3)],axis=0)
            assert pol["k"]==output["k_"+key.lower()+"_"+label]
            if key == "A":
                cost = error(np.ones(len(y)))[0] - np.mean(y!=m)
                np.testing.assert_allclose(cost,output["mean_delta_"+label],atol=1e-9)
                np.testing.assert_allclose(scores[key][0],output["worst_a_"+label],atol=1e-9)
        gain = scores["J"]-scores["A"]
        np.testing.assert_allclose(gain[0],output["gain_j_"+label],atol=1e-9)
        assert abs(output["gain_ar_"+label]) < 1e-12
        results[label] = dict(blocks=n,draws=int(np.isfinite(gain[1:]).sum()),
            gain_j_pp=round(float(100*gain[0]),5),
            interval_pp=np.round(100*np.nanquantile(gain[1:],[.025,.975]),5).tolist(),
            mean_delta_pp=round(float(100*cost),5))
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs",type=Path,nargs="?")
    args = parser.parse_args()
    for path in (HERE / "shared", HERE / "conditional"):
        if path.is_dir():
            results = {name:check(path,name,args.inputs) for name in DOMAINS}
            print(path.name, json.dumps(results, indent=2))
