"""Exploratory selection stability, paired resolution and price sensitivity, development only."""
import numpy as np
from pathlib import Path
import sys
import json
from analysis import load, losses, save
from neon import fit_protocol


def pilot(data, out):
    m,h,*_ = load(data,out,False)
    rows = losses(m,h,json.loads((out/'decoders.json').read_text()))
    pairs = np.stack([rows[k]-rows['J'] for k in ['S','R']],axis=2)
    sd = pairs.std(axis=1,ddof=1)
    assert sd.min()>0
    rng = np.random.default_rng(3922)
    stats = np.zeros(10000)
    for c,samples in enumerate(pairs):
        standardized = (samples-samples.mean(axis=0))/sd[c]
        for i in range(0,10000,500):
            ix = rng.integers(0,500,(500,500))
            t = abs(standardized[ix].mean(axis=1)).max(axis=1)*np.sqrt(500)
            stats[i:i+500] = np.maximum(stats[i:i+500],t)
    critical = float(np.quantile(stats,.95,method='higher'))
    frozen_width = json.loads((out/'development.json').read_text())['band_radius']
    grid = np.loadtxt(out/'grid.csv',skiprows=1,delimiter=',')
    gaps = {}
    for i,k in [(2,'J'),(3,'S')]:
        top = np.argsort(-grid[:,i])[:2]
        gaps[k]=dict(winner=int(top[0]+1),runner_up=int(top[1]+1),
                     margin=float(grid[top[0],i]-grid[top[1],i]))
    report = dict(label='Exploratory development only. Width extrapolations, not power guarantees.',
                  paired_sd=sd.tolist(), studentized_critical=critical,
                  paired_largest_half_width=critical*sd.max()/np.sqrt(500),
                  paired_n_at_point01=int(np.ceil((critical*sd.max()/.01)**2)),
                  primary_half_width=frozen_width,
                  primary_n_at_point01=int(np.ceil(500*(frozen_width/.01)**2)),
                  margins=gaps,review_rates=[],bootstrap=[])
    def compare(m,h,rate):
        p = np.einsum('yim,yih->ymh',np.eye(10)[m],h)/500
        fit = fit_protocol(p,review_prob=rate)
        acc = {k:fit[k]['stage1_min_acc'] for k in ('J','S','R')}
        return dict(rate=rate,chosen={k:fit[k]['mask'] for k in acc},
                    total=acc['J']-acc['S'],question=acc['J']-acc['R'])
    for rate in [.1,.25,.5,.75,.9]:
        report['review_rates'].append(compare(m,h,rate))
    for i in range(24):
        ix = rng.integers(0,500,(10,500))
        y = np.arange(10)[:,None]
        report['bootstrap'].append(compare(m[y,ix],h[y,ix],.5))
        print(i,flush=True)
    save(out/'stability.json',report)

if __name__=='__main__':
    pilot(*map(Path, sys.argv[1:]))
