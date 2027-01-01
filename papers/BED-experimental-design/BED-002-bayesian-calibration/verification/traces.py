"""Check all stopping times from action traces and all price summaries from trial records."""
from pathlib import Path
from statistics import NormalDist
import numpy as np
import pandas as pd
root=Path(__file__).resolve().parent
policies=pd.read_csv(root/'policies.csv')
rad=[float('inf')]+[NormalDist().inv_cdf(1-.05/(4*j*(j+1)))/np.sqrt(j) for j in range(1,97)]
for seed,block in policies.groupby("seed"):
    draws=np.random.default_rng(910000+seed).normal(size=(2,96))
    for row in block.itertuples():
        ci=[(-np.inf,np.inf),(-np.inf,np.inf)]
        counts=[0,0]
        action=0
        for char in row.trace:
            assert action==0
            e='CR'.index(char)
            counts[e]+=1
            avg=(.1,row.gap)[e]+(.15,.22)[e]*np.mean(draws[e,:counts[e]])
            err=(.3,0.)[e]+(.15,.22)[e]*rad[counts[e]]
            ci[e]=(avg-err,avg+err)
            l,h=max(c[0] for c in ci),min(c[1] for c in ci)
            if l<=h:
                action=1 if l>=-.05 else -1 if h<=.05 else 0
        assert row.choice==action and row.references==counts[1]
        assert row.cost==counts[0]+4*counts[1] and (action or row.cost==96)
print('Stopping paths checked:',len(policies))
for suffix in ('','_repeat'):
    f=pd.read_csv(root/('trials'+suffix+'.csv'))
    assert len(f)==4096
    for row in pd.read_csv(root/('price'+suffix+'.csv')).itertuples():
        t=f['t_'+str(row.bias)].to_numpy()
        u=f['action_'+str(row.bias)].to_numpy()
        use=(t>25)&(np.maximum(f.u-row.bias,0)*np.sqrt(row.price)<f.u)
        fee=25
        if row.rule=='cheap':
            use=np.zeros(len(f),bool)
        if row.rule=='ref':
            use=np.ones(len(f),bool)
            fee=0
        spent=np.where(use,fee+row.price*f.t_ref,t)
        choice=np.where(use,f.action_ref,u)
        ok=spent<=1024
        observed=[np.minimum(spent,1024).mean(),ok.mean(),use.mean(),((choice*f.sign<0)&ok).sum()]
        np.testing.assert_allclose(observed,[row.cost,row.completion,row.buy,row.wrong],rtol=1e-8)
    print('Price summaries checked:',suffix or 'original')
