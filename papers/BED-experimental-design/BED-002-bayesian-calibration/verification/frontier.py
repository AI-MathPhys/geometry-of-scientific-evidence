"""Exact finite games, including a direct policy LP independent of the game reduction."""
import itertools
from pathlib import Path
import sys
import numpy as np
import pandas as pd
from scipy.optimize import linprog
from scipy.special import ndtr

root=Path(__file__).resolve().parent
def minimize(c,A,b,E=None,d=None):
    fit=linprog(c,A_ub=A,b_ub=b,A_eq=E,b_eq=d,method="highs")
    if not fit.success:
        raise RuntimeError(fit.message)
    return fit

def game(bad):
    m,n=bad.shape
    p=minimize(np.r_[np.zeros(n),1],np.c_[bad,-np.ones(m)],np.zeros(m),
               [np.r_[np.ones(n),0]],[1])
    q=minimize(np.r_[np.zeros(m),-1],np.c_[-bad.T,np.ones(n)],np.zeros(n),
               [np.r_[np.ones(m),0]],[1])
    assert abs(p.fun+q.fun)<1e-9
    return max(0.,p.fun)

def paid_lp(bad,K,gamma=.95,delta=.05):
    # Variables are a buy probability, unassisted action masses, then one
    # block of action masses (including the buy factor) for each signal.
    m,n=bad.shape
    z=K.shape[1]
    assert np.allclose(K.sum(1),1)
    eye=np.eye(1+n*(1+z))
    buy=eye[0]
    blocks=eye[1:].reshape(1+z,n,-1)
    H=[buy+blocks[0].sum(0)]
    h=[1.]
    for block in blocks[1:]:
        H.append(block.sum(0)-buy)
        h.append(0.)
    for b,k in zip(bad,K):
        coeff=np.einsum('i,ijk->jk',np.r_[1,k],blocks)
        H.extend([b@coeff,-coeff.sum(0)])
        h.extend([delta,-gamma])
    res=linprog(buy,A_ub=H,b_ub=h,method="highs")
    if res.status==2:
        return np.nan
    assert res.success
    return res.fun

def evaluate(gaps,eps,label):
    bad=(gaps>eps).astype(float)
    m=len(gaps)
    rho=game(bad)
    floor=max(0.,.95-.05/rho) if rho else 0.
    # Group actions with identical loss patterns; group order has no meaning.
    reduced=np.unique(bad.T,axis=0).T
    direct=paid_lp(reduced,np.eye(m))
    assert abs(direct-floor)<1e-9
    needed=next((j for j in range(2,m+1) if any(bad[list(s)].max(0).min()>0
                for s in itertools.combinations(range(m),j))),0)
    values=[label,eps,needed,rho,direct]
    for noise in (.025,.05,.075):
        K=(1-noise)*np.eye(m)+noise*(1-np.eye(m))/(m-1)
        values.append(paid_lp(reduced,K))
    return values

d=np.load(Path(sys.argv[1])/'data/worfbench_qwen3_test_81x32.npz')
scores=d['scores'].astype(float)
x=np.stack([scores[:,d['domains']==k].mean(1) for k in np.unique(d['domains'])])
gaps=x.max(1)[:,None]-x
rows=[evaluate(np.array([[.2,0],[0,.4]]),.05,'opposite'),
      evaluate(np.eye(3),.05,'triangle')]
for eps in (0,.025,.05,.075,.1,.125,.15,.175,.20):
    rows.append(evaluate(gaps,eps,'WorFBench'))
df=pd.DataFrame(rows,columns="design eps witness rho perfect err025 err050 err075".split())
df.to_csv(root/'frontier.csv',index=False,na_rep='infeasible',float_format='%.10g',lineterminator='\n')
print(df.to_string(index=False))
menu=[]
for eps in (0,.025,.05,.075,.1,.125,.15,.175,.20):
    bad=np.unique((gaps>eps).astype(float).T,axis=0).T
    m,n=bad.shape
    risk=[]
    for size in (1,2,3,4):
        subsets=itertools.combinations(range(n),min(size,n))
        lists=np.column_stack([bad[:,s].min(axis=1) for s in subsets])
        risk.append(game(lists))
    for bitflip in (0.,.025,.05,.075):
        prices=[]
        for suffix in itertools.product([0,1],repeat=3):
            if not any(suffix):
                continue
            # Distinct partitions modulo complements. A bit flip swaps the answers.
            partition=np.array((0,)+suffix)
            K=np.eye(2)[partition]*(1-2*bitflip)+bitflip
            prices.append(paid_lp(bad,K))
        feasible=[p for p in prices if np.isfinite(p)]
        menu.append([eps,*risk,bitflip,len(feasible),min(feasible,default=np.nan)])
menu=pd.DataFrame(menu,columns="eps rho1 rho2 rho3 rho4 flip feasible best".split())
menu.to_csv(root/'questions.csv',index=False,na_rep='infeasible',float_format='%.10g',lineterminator='\n')
print(menu[menu.eps.isin([.025,.1,.15,.175])].round(5).to_string(index=False))
print('Pair, triple and full minimax regrets:')
for m in range(2,5):
    print(m,[round(gaps[list(s)].max(0).min(),6) for s in itertools.combinations(range(4),m)])
for q in (0,.5,.9,1):
    print('Full completion, reference probability',q,'minimax error',(1-q)/2+q*ndtr(-.3/.22))
