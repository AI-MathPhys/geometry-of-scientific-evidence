"""Block resampling for interval transport and the finite-domain game."""
from pathlib import Path
import sys,os
for k in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[k]="1"
import numpy as np
import pandas as pd
from functools import lru_cache
from scipy.optimize import linprog
repo=Path(sys.argv[1]).resolve()
out=Path(__file__).resolve().parent
sys.path[:0]=[str(repo/"src"),str(repo/"experiments")]
from exp13_real_multifidelity_and_audits import _load_raman_3tier

def gaps(x):
    i,j=np.triu_indices(len(x),1)
    return x[i]-x[j]
def stats(pred,target,r,eps):
    commit=np.abs(pred)+eps>=r
    error=np.where(pred>=0,target < -eps,target > eps)
    return [np.mean(np.abs(pred-target)>r+1e-12),np.mean(commit),np.mean(error&commit)]

ram=_load_raman_3tier()
u=lambda m:ram[m][:,0]-.5*ram[m][:,1]
slow,fast,true=map(u,("t1_mean","t0_mean","c_nom"))
cal,test=np.split(np.random.default_rng(421).permutation(240),2)
def boot_pairs(z):
    i,j=np.triu_indices(len(z),1)
    keep=z[i]!=z[j]
    return z[i[keep]],z[j[keep]]
rng=np.random.default_rng(7128)
rows=[]
for trial in range(1000):
    i,j=boot_pairs(rng.choice(cal,len(cal)))
    k,l=boot_pairs(rng.choice(test,len(test)))
    for label,train,X in [('slow',slow,slow),('moved',slow,fast),('refit',fast,fast)]:
        r=np.quantile(np.abs((train-true)[i]-(train-true)[j]),.9)
        rows.append([trial,label,*stats(X[k]-X[l],true[k]-true[l],r,0.)])
a,b=[np.load(repo/"data"/f"worfbench_qwen3_{name}.npz") for name in ("81x64","test_81x32")]
domains=np.unique(b['domains'])
def matrix(d):
    return np.stack([d['scores'][:,d['domains']==v].astype(float).T for v in domains])
hist,test=matrix(a),matrix(b)
def sample(X,n):
    return X[np.arange(4)[:,None],rng.integers(X.shape[1],size=(4,n))]
for trial in range(1000):
    A,B=sample(hist[:,::2],8).mean((0,1)),sample(hist[:,1::2],8).mean((0,1))
    r=np.quantile(np.abs(gaps(A-B)),.90)
    P=gaps((A+B)*.5)
    T=sample(test,8)
    for label,truth in zip(['pooled','balanced8',*domains],[T.mean((0,1)),T[:,:2].mean((0,1)),*T.mean(1)]):
        rows.append([trial,label,*stats(P,gaps(truth),r,.025)])
df=pd.DataFrame(rows,columns="trial case miss commit wrong".split())
bank=[]
for k,g in df.groupby("case"):
    bank.append((k,g.iloc[:,2:].to_numpy()))
for k,j in [('moved','slow'),('refit','moved'),('webshop','balanced8'),('toolbench','balanced8')]:
    bank.append((k+' minus '+j,dict(bank)[k]-dict(bank)[j]))
f=pd.DataFrame([[label,*np.quantile(z,[.025,.50,.975],axis=0).T.ravel()] for label,z in bank],
               columns=['case']+[m+'_'+q for m in ['miss','commit','wrong'] for q in ['lo','median','hi']])
f.to_csv(out/'transport_bootstrap.csv',index=False,float_format='%.9g',lineterminator='\n')
print(f.round(4).to_string(index=False))

@lru_cache(None)
def game(columns):
    bad=np.array(columns).T
    n=bad.shape[1]
    fit=linprog(np.r_[np.zeros(n),1],np.c_[bad,-np.ones(4)],np.zeros(4),
                [np.r_[np.ones(n),0]],[1])
    assert fit.success
    can_two=any(not (c*d).any() for c in bad.T for d in bad.T)
    return max(0.,.95-.05/fit.fun) if fit.fun>0 else 0.,can_two
rng=np.random.default_rng(64032)
batches=[]
for _ in range(40):
    X=test[np.arange(4)[None,:,None],rng.integers(0,8,size=(100,4,8))].mean(-2)
    batches.append(X.max(-1,keepdims=True)-X)
H=np.vstack(batches)
rows=[]
for e in (.025,.10,.15,.175):
    ys=[]
    for gap in H:
        bad=(gap>e).astype(int)
        col=tuple(sorted(set(map(tuple,bad.T))))
        rate,ok=game(col)
        web=bool((bad[:3].sum(0)==0).any())
        ys.append([rate,ok,web])
    z=np.array(ys)
    rows.append([e,*np.quantile(z[:,0],[.025,.5,.975]),*z[:,1:].sum(0)])
f=pd.DataFrame(rows,columns='eps lo median hi binary_perfect_cover webshop_cover'.split())
f.to_csv(out/'game_bootstrap.csv',index=False,float_format='%.9g',lineterminator='\n')
print(f)
