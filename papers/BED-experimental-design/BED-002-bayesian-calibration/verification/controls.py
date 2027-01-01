"""Matched noisy channels, tied minimax branches and input sensitivity checks."""
import sys,os
from pathlib import Path
for var in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[var]="1"
import numpy as np
import pandas as pd
from scipy.optimize import linprog
from frontier import paid_lp,game,gaps,root,d
repo=Path(sys.argv[1]).resolve()

def compare(B,q):
    B=np.unique(B.T,axis=0).T
    D=np.unique((B[:,:,None]*B[:,None,:]).reshape(len(B),-1).T,axis=0).T
    n,m=B.shape[1],D.shape[1]
    rho,r=game(B),game(D)
    E=np.zeros((2,n+m+1))
    E[0,:n]=1
    E[1,n:-1]=1
    ub=np.c_[(1-q)*B,q*D,-np.ones(len(B))]
    costs=np.r_[np.zeros(n+m),1]
    def solve(A,b):
        s=linprog(costs,A,b,E,[1.,1.])
        assert s.success
        return s.fun
    joint=solve(ub,np.zeros(len(B)))
    more=np.vstack([ub,np.c_[B,np.zeros((len(B),m+1))],np.c_[np.zeros((len(B),n)),D,np.zeros(len(B))]])
    restricted=solve(more,np.repeat([0.,rho,r],len(B)))
    return [rho,r,(1-q)*rho+q*r,restricted,joint]

import itertools
losses=[np.r_[np.zeros(5),np.ones(5)],np.r_[np.ones(5),np.zeros(5)]]
for x in range(5):
    for y in itertools.combinations(range(5),3):
        b=np.zeros(10)
        b[x]=1
        b[np.array(y)+5]=1
        losses.extend([b,np.roll(b,5)])
ten=compare(np.array(losses),.25)
np.testing.assert_allclose(ten,[.5,.12,.405,.375,.375])
special=np.ones((4,4))
special[0,0]=0
special[1:,1:]=np.eye(3)
four=compare(special,.5)
np.testing.assert_allclose(four,[.6,.25,.425,.425,.4])
out=[['ten',-1,.25,*ten],['special',-1,.5,*four]]
rows=[]
for e in np.arange(9)*.025:
    B=(gaps>e).astype(float)
    for q in (.25,.50,.75):
        out.append(['workflow',e,q,*compare(B,q)])
    B=np.unique(B.T,axis=0).T
    for t in (0.,.025,.05,.075):
        full=(1-t)*np.eye(4)+t/3*(1-np.eye(4))
        optimal=paid_lp(B,full)
        for bits in itertools.product([0,1],repeat=3):
            if sum(bits)==0:
                continue
            lab=(0,)+bits
            merge=np.eye(2)[list(lab)]
            coarse=paid_lp(B,full@merge)
            flip=paid_lp(B,(1-2*t)*merge+t)
            rows.append([e,t,''.join(map(str,lab)),optimal,coarse,flip])
def save(rows,cols,key):
    z=pd.DataFrame(rows,columns=cols.split())
    z.to_csv(root/(key+'.csv'),index=False,na_rep='infeasible',float_format='%.10g',lineterminator='\n')
    return z
save(out,'family eps q rho1 rho2 separate_bound separate_policy joint','joint')
df=save(rows,'eps noise partition full merged flipped','channels')
print(df[(df.partition=='0110')&(df.noise==.05)].to_string(index=False))
M=d['scores'].astype(float)
wf=np.array([w.split('|')[-1] for w in d['workflows']])
for k in np.unique(wf):
    ix=wf==k
    print(k,'zero cells',np.sum(M[ix]==0),'of',M[ix].size,'any acceptable at .2',np.any(gaps[:,ix]<=.2))
    if np.all(gaps[:,ix]>.20):
        continue
    for e in np.arange(9)*.025:
        assert np.allclose(game((gaps[:,ix]>e).astype(float)),game((gaps>e).astype(float)))

sys.path[:0]=[str(repo/'src'),str(repo/'experiments')]
from exp13_real_multifidelity_and_audits import _load_raman_3tier
ram=_load_raman_3tier()
s,f=[np.load(repo/'data'/('raman_sugars_'+name+'qc.npz'),allow_pickle=True) for name in ('','fast_')]
use=~s['well_is_pure'].astype(bool)
assert np.array_equal(f['wells_unique'],s['wells_unique'])
assert np.allclose(f['well_conc'],s['well_conc'])
spikes=np.bincount(s['well_ids'],weights=s['spike_flags'],minlength=len(use))
keep=(spikes[use]==0)&(f['well_n_spikes'][use]==0)
u=lambda a:a[:,0]-.5*a[:,1]
truth,slow,fast=[u(ram[k]) for k in ('c_nom','t1_mean','t0_mean')]
cal,test=np.split(np.random.default_rng(421).permutation(240),2)
diff=lambda x:x[np.triu_indices(len(x),1)[0]]-x[np.triu_indices(len(x),1)[1]]
rows=[]
for clean in (False,True):
    I,J=(cal[keep[cal]],test[keep[test]]) if clean else (cal,test)
    for case,source,obs in [('slow',slow,slow),('frozen',slow,fast),('refit',fast,fast)]:
        r=np.quantile(abs(diff((source-truth)[I])),.9)
        P,T=diff(obs[J]),diff(truth[J])
        ok=np.abs(P)>=r
        rows.append([int(clean),case,len(I),len(J),r,len(T),np.sum(abs(P-T)>r),ok.sum(),np.sum(ok&(P*T<0))])
print(save(rows,'clean case cal test radius pairs misses endorsements wrong','spikes').to_string(index=False))
