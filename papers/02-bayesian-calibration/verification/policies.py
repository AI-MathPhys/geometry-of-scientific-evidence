"""Re-run acquisition rules with a shared recommendation and stopping rule."""
import os, sys
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
sys.path.insert(0, str(Path(sys.argv[1]).resolve()/"src"))
import numpy as np
import pandas as pd
from scipy.stats import norm
from bayesiancalib import DiscrepancyPosterior, AREDPolicy, select_query

out=Path(__file__).resolve().parent
cap, price = 96, 4
costs, zeta, sd = np.array([1.,float(price)]), np.array([.3,0.]), np.array([.15,.22])
phi, base, W = np.ones((2,1)), np.zeros(2), np.array([[1.],[0.]])
steps=np.arange(1,cap+1)
radius=np.r_[np.inf, norm.isf(.05/(4*steps*(steps+1))) / np.sqrt(steps)]
methods=("cheap","reference","global_a","ddc_optw","ddc_joint","ared","mfbai","bias_aware_kg")

def run(seed):
    noise=np.random.default_rng(910000+seed).normal(size=(2,cap))*sd[:,None]
    rows=[]
    for gap in (-.2,.4):
        for m in methods:
            post=DiscrepancyPosterior(prior_cov=np.ones((1,1)),noise_std=.185)
            if m=="ared":
                pol=AREDPolicy(phi,base,W,zeta,costs=costs,obs_vars=sd**2,beta_kl=4.,adversary_class="box")
            rng=np.random.default_rng(990000+seed)
            count=np.zeros(2,dtype=int)
            sums=np.zeros(2)
            spent=0
            choice=0
            trace=[]
            while spent < cap:
                mask=costs<=cap-spent
                if m in ("reference","cheap"):
                    x=int(m=="reference")
                elif m=="ared":
                    x=pol.select_probe(post,allowed_mask=mask)
                else:
                    x=select_query(m,post,phi,base,W,eps=.05,beta=1+np.sqrt(2*np.log(20)+post.log_det_ratio),
                                   rng=rng,costs=costs,obs_vars=sd**2,allowed_mask=mask,
                                   zeta_obs=zeta,budget_hint=float(cap))
                assert mask[x]
                trace.append('R' if x else 'C')
                y=(.1,gap)[x]+noise[x,count[x]]
                count[x]+=1
                spent+=int(costs[x])
                sums[x]+=y
                post.update(phi[x],y,obs_var=float(sd[x]**2),probe_idx=x,obs_zeta=float(zeta[x]))
                center=sums/np.maximum(1,count)
                width=zeta+sd*radius[count]
                lo,hi=max(center-width), min(center+width)
                if lo <= hi and (lo>=-.05 or hi<=.05):
                    choice=1 if lo>=-.05 else -1
                    break
            rows.append([seed,gap,m,spent,count[1],choice,int(gap*choice<-.05),''.join(trace)])
    return rows

if __name__=="__main__":
    n=int(sys.argv[2]) if len(sys.argv)>2 else 256
    with ProcessPoolExecutor(max_workers=5) as pool:
        rows=sum(pool.map(run,range(n),chunksize=4),[])
    frame=pd.DataFrame(rows,columns="seed gap policy cost references choice wrong trace".split())
    frame.to_csv(out/"policies.csv",index=False,lineterminator="\n")
    print(frame.assign(buy=frame.references>0,complete=frame.choice!=0).groupby(["gap","policy"])[
        ["cost","references","buy","complete","wrong"]].mean().round(4).to_string())
