"""Independent LP implementation and post-hoc two-feature decomposition."""
from pathlib import Path
import json
import sys
import numpy as np
from analysis import load, channel, solve, losses, save
from neon import fit_protocol

def audit(data, out):
    m,h,*_ = load(data,out,False)
    p = np.zeros((10,10,10))
    for i in range(10):
        np.add.at(p[i], m[i], h[i])
    p /= 500
    result = fit_protocol(p)
    grid = np.loadtxt(out/'grid.csv',delimiter=',',skiprows=1)
    delta = max(abs(result['audit']['dev_scores'][int(idx)][key]-v)
                for idx,*vals in grid for key,v in zip(('v1','J','S'),vals))
    assert delta < 2e-8
    original = json.loads((out/'decoders.json').read_text())
    rules = {}
    for key in ['J','S','R']:
        plan = result[key]
        assert plan['mask'] == original[key]['mask']
        rules[key] = dict(mask=plan['mask'],a=plan['pi0'],b=plan['pi1'].reshape(2,10,10).transpose(1,0,2).reshape(20,10))
    policies = {}
    for mask in [448,449,480,481]:
        _,a,b = solve(p.sum(2),channel(p,mask))
        policies[str(mask)] = dict(mask=mask,a=a,b=b)
    m,h,*_ = load(data,out,True)
    check = losses(m,h,rules)
    measured = losses(m,h,original)
    dev = {k: float(1-grid[int(k)-1,2]) for k in policies}
    held = {k: float(v.mean(1).max()) for k,v in losses(m,h,policies).items()}
    report = dict(max_grid_error=delta, grid_entries=511*3,
                  selected={k:r['mask'] for k,r in rules.items()},
                  heldout_replication={k:float(v.mean(1).max()) for k,v in check.items()},
                  max_mean_difference={k:float(abs(v.mean(1)-measured[k].mean(1)).max()) for k,v in check.items()},
                  exploratory_joint_errors={'development':dev,'heldout':held})
    save(out/'audit.json',report)
    print(report)

if __name__=='__main__':
    audit(Path(sys.argv[1]),Path(sys.argv[2]))
