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


def check(p, name, inputs, guest=False):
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
    if guest:
        from pwo import python_guest
        program = (p/"experiment.py").read_text(encoding="utf8")
        state = python_guest.execute(program,"fit",splits[0],seed=f["seed"],seconds=300)
        assert state == fit["state"]
        assert python_guest.execute(program,"score",splits[1],state=state) == item["rows"]
        print(p.name,name,"matched every fitted parameter and score")
    if p.name == "shared":
        return replay(item, np.asarray(splits[1], dtype=int))
    return conditional(item, np.asarray(splits[1], dtype=int))


def conditional(item, data):
    """Rebalance from the free predictions alone, then evaluate every counterfactual bit."""
    _, y, m, h, block = data.T
    labels, ids = np.unique(block,return_inverse=True)
    n = len(labels)
    rng = np.random.default_rng(20261229)
    w = np.vstack([np.ones(n),rng.multinomial(n,np.ones(n)/n,4000)])
    counts = w @ np.stack([np.bincount(ids,weights=m==i) for i in range(3)],axis=1)
    total = counts.sum(axis=1)
    class_sizes = w @ np.stack([np.bincount(ids,weights=y==i) for i in range(3)],axis=1)
    output = item["rows"][0]
    result = {}
    for label, budget in item["fit"]["state"]["groups"]["0"]["by_budget"].items():
        b = budget["budget"]
        worst = {}
        for key, policy in budget["policies"].items():
            x,cap = (np.array(policy[k]) for k in ("x","cap"))
            rate = counts @ x.sum(axis=1) / total
            xx = np.minimum(1,b/np.maximum(rate,1e-12))[:,None,None]*x
            delta = (np.maximum(0,b-rate)/np.maximum(1e-12,1-rate))[:,None]*(1-x.sum(axis=1))
            for mask in (x>1e-8,x<=1e-8):
                free = np.maximum(0,cap-x)*mask
                add = np.minimum(delta,free.sum(axis=1))
                xx += add[:,:,None]*(free/np.maximum(free.sum(axis=1,keepdims=True),1e-15))
                delta -= add
            assert np.max(xx-cap)<1e-8
            np.testing.assert_allclose((xx.sum(axis=2)*counts).sum(axis=1)/total,b,atol=1e-8)
            u,v = (np.array(policy[k]) for k in ("dec_u","dec_v"))
            success = np.zeros_like(class_sizes)
            # Aggregate identical observations within blocks before applying each draw's routing.
            hist = np.zeros((n,3,3,5))
            np.add.at(hist,(ids,y,m,h),1)
            for i in range(3):
                base = w @ hist[:,:,i,:].sum(axis=2)
                success += (1-xx[:,i].sum(axis=1))[:,None]*base*u[i]
                for k in range(4):
                    low = w @ hist[:,:,i,:k+1].sum(axis=2)
                    success += xx[:,i,k,None]*(low*v[i,k,0]+(base-low)*v[i,k,1])
            worst[key] = 1-np.min(np.divide(success,class_sizes,out=np.full_like(success,np.nan),
                                             where=class_sizes>0),axis=1)
            if key=="C":
                mean_delta = 1-success[0].sum()/total[0]-np.mean(m!=y)
                np.testing.assert_allclose(output["mean_delta_"+label],mean_delta,atol=1e-8)
                np.testing.assert_allclose(output["worst_c_"+label],worst[key][0],atol=1e-8)
        row = dict(copy=budget["copy_source"],mean_delta_pp=round(float(100*mean_delta),5))
        for key in ("CR","L","A"):
            diff = worst[key]-worst["C"]
            np.testing.assert_allclose(output["gain_"+key.lower()+"_"+label],diff[0],atol=1e-8)
            row[key]=np.round(100*np.r_[diff[0],np.nanquantile(diff[1:],[.025,.975])],5).tolist()
        result[label]=row
    return result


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
    parser.add_argument("--guest",action="store_true",help="Replay fits inside the offline orchestrator guest")
    args = parser.parse_args()
    if args.guest and not args.inputs:
        parser.error("--guest requires the rebuilt application tables")
    for path in (HERE / "shared", HERE / "conditional"):
        if path.is_dir():
            results = {name:check(path,name,args.inputs,args.guest) for name in DOMAINS}
            print(path.name, json.dumps(results, indent=2))
