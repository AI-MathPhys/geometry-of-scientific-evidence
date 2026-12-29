"""Independent check of the conditional and lottery optima on the round 3 development table."""
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent


def front(data, budget, slack):
    """Eliminate review-rate variables. Use the mass of actions under bit zero for each rate."""
    y, m, h = data.T
    assert all(np.bincount(y)==245)
    masks = np.arange(1,32)
    n = 0
    def block(*shape):
        nonlocal n
        first = n
        n += int(np.prod(shape))
        return np.arange(first,n).reshape(shape)

    free = block(5,5)
    paid = block(5,31,2,5)
    z = block(31)
    t = int(block(1)[0])
    rows,cols,vals = [],[],[]
    rhs = []
    def add(idx,weight):
        idx=np.asarray(idx).ravel()
        rows.extend([len(rhs)]*idx.size)
        cols.extend(idx.tolist())
        vals.extend(np.broadcast_to(weight,idx.shape).tolist())
    def end(b):
        rhs.append(float(b))
    def matrix():
        a=coo_matrix((vals,(rows,cols)),shape=(len(rhs),n)).tocsr()
        b=np.array(rhs)
        rows.clear()
        cols.clear()
        vals.clear()
        rhs.clear()
        return a,b

    p=np.bincount(m)/len(m)
    assert min(p)>0
    for i in range(5):
        add(free[i],1)
        add(paid[i,:,0],1)
        end(1)
        for u in range(31):
            add(paid[i,u,0],1)
            add(paid[i,u,1],-1)
            end(0)
    for i in range(5):
        add(paid[i,:,0],p[i])
    end(budget)
    eq,b_eq=matrix()

    for i in range(5):
        for u in range(31):
            add(paid[i,u,0],1)
            add(z[u],-1)
            end(0)
    accuracy=np.zeros((5,n))
    # Expected performance under each true class. The two conditional branches
    # incur the same review probability by construction.
    for label in range(5):
        for i in range(5):
            subset=h[(y==label)&(m==i)]
            accuracy[label,free[i,label]]=len(subset)/245
            bits=(masks[:,None]>>subset[None,:])&1
            for j in (0,1):
                accuracy[label,paid[i,:,j,label]]=(bits==j).sum(axis=1)/245
    for a in accuracy:
        add(np.arange(n),-a)
        add(t,-1)
        end(-1)
    add(np.arange(n),-accuracy.mean(axis=0))
    end(np.mean(m!=y)+slack-1)
    add(z,1)
    end(31)
    add(t,1)
    end(1)
    ub,b_ub=matrix()

    def solve(variable,d_cap=31,t_cap=1):
        c=np.zeros(n)
        c[variable]=1
        b_ub[-2:]=[d_cap,t_cap]
        result=linprog(c,ub,b_ub,eq,b_eq,bounds=(0,1),method='highs',
                       options={'primal_feasibility_tolerance':1e-9,
                                'dual_feasibility_tolerance':1e-9})
        assert result.success, result.message
        return result.fun

    opt=solve(t)
    lottery=solve(t,d_cap=1)
    d=solve(z,t_cap=opt+1e-7)
    robust=solve(z,t_cap=opt+.01)
    assert (robust>1+1e-5)==(lottery-opt>.01+1e-8)
    b_eq[-1]=0
    free_opt=solve(t)
    weight=1/max(d,1.)
    bound=(1-weight)*(free_opt-opt)+weight*1e-7
    assert lottery-opt<=bound+1e-8
    if budget<=min(p):
        assert d<=1+1e-5 and abs(lottery-opt)<1e-7
    return dict(conditional=opt,lottery=lottery,gap=lottery-opt,d=d,d_one_point=robust,
                free=free_opt,dilution_bound=bound)


def analyze(table, folder):
    meta=json.loads((HERE/'inputs.json').read_bytes())
    assert hashlib.sha256(table.read_bytes()).hexdigest()==meta['data']
    data=np.array(json.loads(table.read_bytes()),dtype=int)
    observed=json.loads((folder/'rows.json').read_bytes())
    output=[]
    for row in observed:
        g=row['group']
        subset=data[(data[:,0]==0)&(data[:,1]==g),2:]
        results={}
        for budget in (.125,.375):
            item=front(subset,budget,row['dev_delta_cal'])
            key=str(int(budget*1000))
            item['solver_delta']=item['d']-row['dev_d_'+key]
            item['crosses_one']=bool(item['d']>1+1e-5)
            results[key]=item
        cross=(not results['125']['crosses_one']) and results['375']['crosses_one']
        output.append(dict(task=list(meta['tasks'])[g],group=g,checked_cross=cross,
                           frozen_cross=bool(row['dev_cross']),development=results))
    return output


if __name__=='__main__':
    folder=Path(sys.argv[2]) if len(sys.argv)>2 else HERE/'round-3'
    result=analyze(Path(sys.argv[1]),folder)
    print(json.dumps(result,indent=2,allow_nan=False))
