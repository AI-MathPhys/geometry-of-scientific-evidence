"""Verify high-value invariants and compute paired uncertainty from saved runs."""
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import binomtest

root=Path(__file__).resolve().parent
def table(name):
    return pd.read_csv(root/(name+'.csv'))
p=table("policies")
assert not p.duplicated(["policy","seed","gap"]).any()
assert len(p)==256*8*2 and (p.cost<=96).all() and (p.cost>=4*p.references).all()
assert np.array_equal(p.wrong.astype(bool),p.choice*p.gap<-.05)
assert not p.wrong.any() and (p[p.choice==0].cost==96).all()
for gap,f in p.groupby('gap'):
    t=f.pivot(index="seed",columns="policy",values="cost")
    for name,group in f.groupby('policy'):
        n=len(group)
        assert n==256
        bought=(group.references>0).mean()
        assert bought==int(name not in ('cheap','global_a'))
        completions=int((group.choice!=0).sum())
        interval=binomtest(completions,n).proportion_ci()
        d=t[name]-t.reference
        if name in ('ddc_optw','mfbai'):
            assert (d==0).all() and (group.cost==4*group.references).all()
        print(f"{gap:4.1f} {name:14} {completions}/256 [{interval.low:.4f},{interval.high:.4f}] "
              f"mean cost {t[name].mean():.4f} difference {d.mean():.4f} +/- {1.96*d.sem():.4f} "
              f"mean cheap {(group.cost-4*group.references).mean():.4f}")
print("Zero-error upper",binomtest(0,256).proportion_ci().high)
r=table("paired")
assert len(r)==540 and not r.duplicated(["seed","method"]).any()
ix=np.random.default_rng(20261229).integers(0,60,(20000,60))
for m in ('decision_rmse','regret'):
    v=r.pivot(index='seed',columns='method',values=m)
    for a in ('global_a','kg'):
        d=(v.ddc_joint-v[a]).values
        ci=np.quantile(d[ix].mean(axis=1),[.025,.975])
        print(m,'DDC minus',a,d.mean(),ci)
f=table('frontier')
np.testing.assert_allclose(f.perfect,np.maximum(0,.95-.05/f.rho),atol=1e-9)
q=table('questions')
np.testing.assert_allclose(q[q.flip==0].rho1,f[f.design=='WorFBench'].rho)
assert (np.diff(q[['rho1','rho2','rho3','rho4']],axis=1)<=1e-12).all()
assert (q.query('eps == .175 and flip==0').feasible==7).all()
assert (table("resampling").iloc[:,1:].sum(axis=1)==4000).all()
tr=table('transfer')
assert ((tr.wrong<=tr.naive_wrong)&(tr.wrong<=tr.miss)&(tr.endorse<=tr.n)).all()
assert (table('forecast').groupby(['rule','n'])['count'].sum()==12000).all()
assert (table('price').groupby(['bias','price']).size()==3).all()
print('Checks passed')
