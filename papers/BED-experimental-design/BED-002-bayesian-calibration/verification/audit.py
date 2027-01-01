"""Inspect the payoff matrix, exact covers, and the value of joint design."""
from pathlib import Path
import numpy as np
import pandas as pd
import itertools
from scipy.optimize import linprog
from frontier import d,x,gaps,paid_lp,game,root

domains=np.unique(d['domains'])
def save(a,name):
    a.to_csv(root/(name+'.csv'),index=False,float_format='%.12g',lineterminator='\n',na_rep='infeasible')
a=pd.DataFrame(x.T,columns=domains)
a.insert(0,'workflow',d['workflows'])
a.insert(0,'index',a.index)
for i,k in enumerate(domains):
    a['regret_'+k]=gaps[i]
for e in np.arange(9)*.025:
    a[f'accept_{e:.3f}']=[''.join(map(str,r)) for r in (gaps<=e).T.astype(int)]
save(a,'payoffs')
save(pd.DataFrame(dict(task=d['task_ids'],domain=d['domains'])),'tasks')
rows=[]
for e in np.arange(9)*.025:
    bad=np.unique((gaps>e).astype(float).T,axis=0).T
    for p in itertools.product([0,1],repeat=3):
        if not any(p):
            continue
        lab=np.array((0,)+p)
        K=np.eye(2)[lab]
        rows.append([e,''.join(map(str,lab))]+[paid_lp(bad,K*(1-2*t)+t) for t in (0.,.025,.05,.075)])
save(pd.DataFrame(rows,columns="eps partition perfect err025 err050 err075".split()),"partitions")
for i in range(4):
    js=[j for j in range(4) if i!=j]
    act=np.argmin(gaps[js].max(0))
    print("omit",domains[i],"action",act,gaps[:,act])
def risk(bad,q):
    # Jointly optimize unassisted and paid mass; report an optimal dual witness.
    lists=np.array([np.minimum(l,r) for l,r in itertools.combinations_with_replacement(bad.T,2)]).T
    M=np.c_[bad,lists]
    E=np.zeros((2,M.shape[1]+1))
    E[0,:bad.shape[1]]=1
    E[1,bad.shape[1]:-1]=1
    res=linprog(np.r_[np.zeros(M.shape[1]),1],A_ub=np.c_[M,-np.ones(len(M))],
                b_ub=np.zeros(len(M)),A_eq=E,b_eq=[1-q,q],method='highs')
    assert res.success
    lam=-res.ineqlin.marginals
    rb=(1-q)*min(lam@bad)+q*min(lam@lists)
    assert abs(rb-res.fun)<1e-9
    return [game(bad),game(lists),res.fun]
rows=[]
for n in (3,4,5,10,20):
    bad=np.ones((n+1,n+1))
    bad[0,0]=0
    bad[1:,1:]=np.eye(n)
    q=(n-1)/n
    r,t,j=risk(bad,q)
    assert np.allclose([r,t,j],[n/(2*n-1),1/(n+1),1/n])
    assert abs(paid_lp(bad,np.eye(n+1),gamma=1,delta=1/n)-(1-1/(n*r)))<1e-9
    rows.append([n,q,r,t,j,(1-q)*r+q*t,(r-j)/(r-t),1-j/r])
save(pd.DataFrame(rows,columns="n q single pair joint separate q_separate q_full".split()),'separation')
