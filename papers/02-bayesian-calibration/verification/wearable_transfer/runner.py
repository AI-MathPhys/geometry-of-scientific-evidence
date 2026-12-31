"""Frozen grid evaluation of binary remote measurements on unseen participants."""
import hashlib, json, os, sys
from pathlib import Path
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.optimize import linprog

HERE=Path(__file__).resolve().parent
TABLE='6ae32f463897be12092e220ab005b4a168b1b7fb22efeea1dafdb0821b0403c5'
TARGET=.75
TOL=1e-7
MASKS=range(1,16)
GRID=tuple(i/10 for i in range(11))
METHODS=('joint','separate','near','adaptive','adaptive_near')
Q=slice(75,80)
I=np.eye(5)
def accuracy(table,mask):
    pred=table.sum(2)
    bit=table@((mask>>np.arange(5))&1)
    a=np.zeros((5,81))
    for branch,prob in enumerate((pred,pred-bit,bit)):
        for y in range(5):
            a[y,25*branch+y:25*(branch+1):5]=prob[y]
    return a

def solve(dev,mask,budget,adaptive=False,faces=None):
    # Free and paid joint masses include their branch probabilities.
    freq=dev.sum(2).mean(0)
    raw=np.diag(dev.sum(2)).mean()
    a=accuracy(dev,mask)
    eq=np.zeros((16,81))
    eq[0,Q]=freq
    eq[1:,:75]=np.kron(np.eye(15),np.ones((1,5)))
    eq[1:,Q]=np.vstack((I,-I,-I))
    rhs=np.r_[budget,np.ones(5),np.zeros(10)]
    c=np.zeros(81); c[-1]=-1
    A=[-a-c,-a.mean(0,keepdims=True)]; B=[np.zeros(5),[-raw]]
    if faces is not None:
        for mass,sl,opt in zip((1-budget,budget),(slice(0,25),slice(25,75)),faces):
            block=np.zeros_like(a);block[:,sl]=a[:,sl]
            A.extend([-block,-block.mean(0,keepdims=True)])
            B.extend([np.full(5,-mass*(opt-1e-8)),[-mass*raw]])
    bounds=[(0.,1.)]*81
    bounds[Q]=[(0.,1.) if adaptive and v>0 else (budget,budget) for v in freq]
    A,B=np.vstack(A),np.concatenate(B)
    result=linprog(c,A,B,eq,rhs,bounds=bounds,method='highs-ds',
                   options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not result.success: raise ValueError(result.message)
    x=result.x
    assert max(A@x-B)<1e-6 and max(abs(eq@x-rhs))<1e-6
    assert abs(min(a@x)-x[-1])<1e-6 and x.min()>-1e-6
    return x

def choose(opts,eligible,full,near):
    best=max(opts[m][-1] for m in eligible)
    mask=min((m for m in eligible if opts[m][-1]>=best-TOL),
             key=lambda m:(m not in full,m not in near,m))
    return mask,opts[mask]

def fit(dev):
    free=solve(dev,1,0.)
    paid={m:solve(dev,m,1.) for m in MASKS}
    y=max(x[-1] for x in paid.values())
    full={m for m in MASKS if paid[m][-1]>=y-TOL}
    near={m for m in MASKS if paid[m][-1]>=y-.01-TOL}
    curves={k:[] for k in METHODS}
    for b in GRID:
        if b==0 or b==1:
            opt=(1,free) if b==0 else choose(paid,full,full,near)
            for k in curves: curves[k].append(opt)
            continue
        for adaptive in (False,True):
            opts={m:solve(dev,m,b,adaptive) for m in MASKS}
            joint=choose(opts,MASKS,full,near)
            refit=choose(opts,near,full,near)
            assert joint[1][-1]+2*TOL>=refit[1][-1]
            curves['adaptive' if adaptive else 'joint'].append(joint)
            curves['adaptive_near' if adaptive else 'near'].append(refit)
        sep={m:solve(dev,m,b,faces=(free[-1],paid[m][-1])) for m in full}
        chosen=choose(sep,full,full,near)
        assert curves['near'][-1][1][-1]+2*TOL>=chosen[1][-1]
        curves['separate'].append(chosen)
    return curves

def score(dev,test,b,policy):
    m,x=policy
    q=np.clip(x[Q],0,1)
    # All evaluation activity frequencies are equal by study design.
    freq=test.sum(2).mean(0)
    rate=freq@q
    if rate>b+1e-10: q=q*b/rate
    elif rate<b-1e-10: q=q+(1-q)*(b-rate)/(1-rate)
    assert abs(freq@q-b)<1e-7
    fitted=dev.sum(0)
    one=fitted@((m>>np.arange(5))&1)
    support=(fitted.sum(1),fitted.sum(1)-one,one)
    z=np.zeros_like(x)
    for i,block in enumerate(x[:75].reshape(3,5,5)):
        block=np.maximum(block,0)
        mass=block.sum(1,keepdims=True)
        decoder=np.divide(block,mass,out=I.copy(),where=(mass>1e-9)&(support[i][:,None]>1e-9))
        z[25*i:25*(i+1)]=(decoder*(q if i else 1-q)[:,None]).ravel()
    success=accuracy(test,m)@z
    assert np.min(success)>=-TOL and np.max(success)<=1+TOL
    return dict(rate=b,worst=float(success.min()),macro=float(success.mean()),
                guard=bool(success.mean()+.01+TOL>=np.diag(test.sum(2)).mean()),
                development=float(x[-1]),mask=m)

def evaluate(split):
    raw=(HERE/'tables.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==TABLE
    data=json.loads(raw)[split]
    dev=np.array(data['dev'])/420
    assert np.allclose(dev.sum((1,2)),1)
    curves=fit(dev)
    deploy={k:next((i for i,(_,x) in enumerate(seq) if x[-1]>=TARGET-TOL),10)
            for k,seq in curves.items()}
    test=np.array(data['test'])/60
    assert np.allclose(test.sum((1,2)),1)
    all_rows={};report={}
    for k,seq in curves.items():
        rows=[score(dev,test,b,opt) for b,opt in zip(GRID,seq)]
        feasible=[item for item in rows if item['guard'] and item['worst']>=TARGET-TOL]
        selected=rows[deploy[k]]
        passed=selected['guard'] and selected['worst']>=TARGET-TOL
        # Keep failure visible. A one is a loss convention, never an attained rate on failure.
        report[k]=dict(loss=selected['rate'] if passed else 1.,failure=int(not passed),
                       rate=selected['rate'],breach=int(not selected['guard']),
                       frontier=feasible[0]['rate'] if feasible else 1.,unattained=int(not feasible),
                       worst=selected['worst'])
        all_rows[k]=rows
    return report,all_rows

if __name__=='__main__':
    jobfile,destination=map(Path,sys.argv[1:])
    request=json.loads(jobfile.read_text(encoding='utf-8-sig'))
    job=request['job']
    report,_=evaluate(job['split'])
    scores={k:r[job['benchmark']] for k,r in report.items()}
    destination.write_text(json.dumps(dict(job=job,scores=scores)),encoding='utf8')
