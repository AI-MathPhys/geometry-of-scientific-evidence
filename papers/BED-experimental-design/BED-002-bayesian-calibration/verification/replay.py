"""Rebuild the 60 paired worlds from the pinned companion checkout."""
from pathlib import Path
import os,sys,csv,json
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
from concurrent.futures import ProcessPoolExecutor
root=Path(sys.argv[1]).resolve()
sys.path[:0]=[str(root/'src'),str(root/'experiments')]
from exp1_controlled_theory import _run_1a_seed
import numpy as np
here=Path(__file__).resolve().parent
if __name__=='__main__':
    ref=json.loads((root/'results/exp1_controlled/summary.json').read_text())['exp1a_paradox']
    t=ref['checkpoints'].index(30)
    with ProcessPoolExecutor(max_workers=4) as pool:
        runs=list(pool.map(_run_1a_seed,range(60)))
    rows=[]
    for run in runs:
        for method,d in run['methods'].items():
            rows.append([run['seed'],method,d['glob_rmse'][t],d['dec_rmse'][t],d['regret'][t]])
    with (here/'paired.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['seed','method','global_rmse','decision_rmse','regret'])
        w.writerows(rows)
    metrics=['glob_rmse','dec_rmse','regret']
    for k,base in ref['methods'].items():
        summary=np.array([r[2:] for r in rows if r[1]==k])
        v=np.array([base[m+'_mean'][t] for m in metrics])
        print(k,summary.mean(0),'archived',v,'max abs diff',abs(summary.mean(0)-v).max())
    rng=np.random.default_rng(20261229)
    ix=rng.integers(0,60,(20000,60))
    regret=lambda k:np.array([r[4] for r in rows if r[1]==k])
    for k in ['global_a','kg','dir_unc','uniform','ddc_g']:
        d=regret('ddc_joint')-regret(k)
        print('DDC minus',k,'mean',d.mean(),'paired percentile 95%',np.quantile(d[ix].mean(1),[.025,.975]),'discordant',int((d!=0).sum()))
