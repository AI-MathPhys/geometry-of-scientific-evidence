"""Payoff uncertainty, with resampling by task and a fixed historical design."""
import sys
from pathlib import Path
from itertools import product,combinations
import numpy as np
import pandas as pd

out=Path(__file__).resolve().parent
data=Path(sys.argv[1])/"data"
a,b=[np.load(data/f"worfbench_qwen3_{name}.npz") for name in ("81x64","test_81x32")]
assert np.array_equal(a["workflows"],b["workflows"])
assert not set(a["task_ids"]).intersection(b["task_ids"])
def array(pack):
    return np.stack([pack["scores"][:,pack["domains"]==k].astype(float).T
                     for k in np.unique(pack["domains"])])
def gap(X):
    pay=X.mean(-2)
    return pay.max(-1,keepdims=True)-pay
train,test=map(array,(a,b))
g,h=map(gap,(train,test))
def partitions(k):
    for p in product(range(k),repeat=4):
        if set(p)==set(range(k)) and sorted(p.index(i) for i in range(k))==[p.index(i) for i in range(k)]:
            yield np.array(p)
def solve(G,k):
    candidates=[]
    for parts in partitions(k):
        acts=[G[parts==i].max(0).argmin() for i in range(k)]
        assignment=np.array(acts)[parts]
        candidates.append((G[np.arange(4),assignment].max(),tuple(parts),tuple(acts),assignment))
    return min(candidates,key=lambda t:t[:3])
rows=[]
for k in range(1,5):
    value,p,acts,assignment=solve(g,k)
    ev=h[np.arange(4),assignment]
    rows.append([k,''.join(map(str,p)),','.join(map(str,acts)),value,ev.max(),solve(h,k)[0],*ev])
design=pd.DataFrame(rows,columns=['k','partition','actions','history','transferred','oracle',*np.unique(b["domains"])])
design.to_csv(out/'historical.csv',index=False,float_format='%.10g',lineterminator='\n')
print(design.round(5).to_string(index=False))
rng=np.random.default_rng(64032)
traces=[]
for batch in range(40):
    # Identical sampled task columns for all workflows within each domain.
    ix=rng.integers(0,8,size=(100,4,8))
    H=gap(test[np.arange(4)[None,:,None],ix])
    def threshold(k):
        return np.maximum.reduce([H[:,s,:].max(1).min(1) for s in combinations(range(4),k)])
    traces.append(np.stack([threshold(k) for k in (2,3,4)],1))
traces=np.vstack(traces)
rows=[]
for e in np.arange(9)*.025:
    m=(traces>e)
    rows.append([e,m[:,0].sum(),(m[:,1]&~m[:,0]).sum(),(m[:,2]&~m[:,1]).sum(),(~m[:,2]).sum()])
counts=pd.DataFrame(rows,columns='eps pair triple four common'.split())
assert (counts.iloc[:,1:].sum(axis=1)==4000).all()
counts.to_csv(out/'resampling.csv',index=False,float_format='%.5g',lineterminator='\n')
print(counts.to_string(index=False))
print('Any four-only interval:',np.sum(traces[:,2] > traces[:,1]+1e-12))
