"""Write LP witnesses with --solve. The default independently checks them without a solver."""
from pathlib import Path
import sys,json,itertools
import numpy as np
import pandas as pd

root=Path(__file__).resolve().parent
solve="--solve" in sys.argv
if solve:
    from scipy.optimize import linprog
data=root/"witnesses.json"
bank={} if solve else json.loads(data.read_text())
T=1e-8
def verify(key,B,K,expected):
    # Minimize c'x subject to Ax <= b and x >= 0. All action variables are
    # blocks followed by the final purchase variable (or a game risk bound).
    m,n=B.shape
    signals=K.shape[1] if K is not None else 0
    cols=n*(1+signals)+1
    c=np.eye(cols)[-1]
    F=np.eye(cols)[:-1].reshape(1+signals,n,cols)
    A=[F[0].sum(0)]
    b=[1.]
    if K is None:
        A.append(-A[0])
        b.append(-1.)
        for row in B:
            A.append(row@F[0]-c)
            b.append(0.)
    else:
        A[0]+=c
        for h in F[1:]:
            A.append(h.sum(0)-c)
            b.append(0.)
        for row,p in zip(B,K):
            H=F[0]+np.tensordot(p,F[1:],axes=1)
            A.extend([-H.sum(0),row@H])
            b.extend([-.95,.05])
    A,b=np.array(A),np.array(b)
    if solve:
        res=linprog(c,A,b,method="highs")
        if res.status==2:
            ray=linprog(np.ones(len(b)),-A.T,np.zeros(cols),[b],[-1.],method="highs")
            assert ray.success
            bank[key]=dict(farkas=ray.x.tolist())
        else:
            assert res.success
            bank[key]=dict(primal=res.x.tolist(),dual=(-res.ineqlin.marginals).tolist())
    row=bank[key]
    if "farkas" in row:
        r=np.array(row["farkas"])
        assert expected=="infeasible" and min(r)>=-T and min(A.T@r)>=-T and abs(b@r+1)<T
    else:
        x,y=np.array(row["primal"]),np.array(row["dual"])
        assert min(x)>=-T and max(A@x-b)<=T and min(y)>=-T and min(c+A.T@y)>=-T
        assert abs(c@x+b@y)<T and abs(c@x-float(expected))<T

a=pd.read_csv(root/'payoffs.csv',dtype=str)
G=a.iloc[:,6:10].values.astype(float).T
front=pd.read_csv(root/'frontier.csv').query('design=="WorFBench"')
parts=pd.read_csv(root/'partitions.csv',dtype={'partition':str})
subsets=[]
for k in range(1,5):
    for s in itertools.combinations(range(4),k):
        losses=G[list(s)].max(0)
        subsets.append([''.join(map(str,s)),int(losses.argmin()),float(losses.min())])
for row in front.itertuples():
    e=row.eps
    bound=G>e
    assert [''.join(map(str,z)) for z in bound.T.astype(int)^1]==list(a[f'accept_{e:.3f}'])
    # Distinct binary loss columns suffice. Their order is lexicographic.
    B=np.unique(bound.astype(float).T,axis=0).T
    verify(f'{e}:game',B,None,row.rho)
    assert row.witness==next((len(s) for s,_,v in subsets if v>e),0)
    choices=parts[parts.eps==e]
    assert len(choices)==7 and choices.partition.nunique()==7
    for t,field in zip([0.,.025,.05,.075],['perfect','err025','err050','err075']):
        K=(1-t)*np.eye(4)+t/3*(1-np.eye(4))
        verify(f'{e}:{t}:full',B,K,getattr(row,field))
        for p in choices.itertuples():
            lab=np.array(list(map(int,p.partition)))
            K=(1-2*t)*np.eye(2)[lab]+t
            verify(f'{e}:{t}:{p.partition}',B,K,getattr(p,field))
if solve:
    data.write_text(json.dumps(bank,sort_keys=True,indent=None,separators=(',',':'))+'\n',newline='\n')
    pd.DataFrame(subsets,columns=['subset','action','regret']).to_csv(
        root/'subsets.csv',index=False,float_format='%.12g',lineterminator='\n')
assert len(bank)==297
print(len(bank),'LPs checked;',sum('farkas' in x for x in bank.values()),'infeasibility rays')
