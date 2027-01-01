"""Post-review exploratory analysis. Same development-only ceiling on both branches."""
from pathlib import Path
import sys
import json
import numpy as np
from scipy.optimize import linprog
from analysis import load,channel,losses,save
from transfer import read_annotations
from predict_transfer import training_images


def solve(a, cap, b=None, standalone=None, refine=False):
    # Use a common lower bound on macro accuracy of EACH branch, including J and R.
    matrices = [a] if b is None else [a,b]
    size = sum(m.size for m in matrices)
    blocks = []
    offset = 0
    for matrix in matrices:
        block = np.zeros((10,size))
        block[:,offset:offset+matrix.size] = (matrix[:,:,None]*np.eye(10)[:,None,:]).reshape(10,-1)
        blocks.append(block)
        offset += matrix.size
    objective = np.mean(blocks,axis=0)
    mat = np.column_stack((-objective,np.ones(10)))
    vec = np.zeros(10)
    for i,branch in enumerate(blocks):
        mat = np.vstack((mat,np.r_[-branch.mean(0),0]))
        vec = np.r_[vec,-cap]
        if standalone is not None:
            mat = np.vstack((mat,np.column_stack((-branch,np.zeros(10)))))
            vec = np.r_[vec,np.full(10,1e-9-standalone[i])]
    eq = np.column_stack((np.kron(np.eye(size//10),np.ones(10)),np.zeros(size//10)))
    def lp(c):
        res = linprog(c,mat,vec,eq,np.ones(size//10),method='highs-ds',
                      options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not res.success:
            raise ValueError(res.message)
        assert (mat@res.x-vec).max()<1e-8
        return res.x
    target = np.r_[np.zeros(size),-1.]
    value = lp(target)[-1]
    if not refine:
        return value
    mat = np.vstack((mat,target))
    vec = np.r_[vec,1e-9-value]
    decision = lp(np.r_[-objective.mean(0),0])[:-1]
    for block in blocks:
        assert (block@decision).mean() >= cap-1e-8
    return decision[:a.size].reshape(-1,10),decision[a.size:].reshape(-1,10)


def main(data,out,transfer):
    m,h,*_ = load(data,out,False)
    p = np.einsum('yim,yih->ymh',np.eye(10)[m],h)/500
    a = p.sum(-1)
    cap = np.trace(a)/10
    free = solve(a,cap)
    grid = []
    for mask in range(1,512):
        b = channel(p,mask)
        paid = solve(b,cap)
        joint = solve(a,cap,b)
        separate = solve(a,cap,b,(free,paid))
        assert joint>=separate-1e-8
        grid.append((paid,joint,separate))
    grid = np.array(grid)
    tied = np.where(grid[:,2]>=grid[:,2].max()-1e-8)[0]
    j = np.flatnonzero(grid[:,1]>=grid[:,1].max()-1e-8)[0]
    r = tied[grid[tied,1]>=grid[tied,1].max()-1e-8][0]
    rules = dict(raw=dict(mask=None,a=np.eye(10),b=np.eye(10)))
    for name,idx in [('J',j),('S',tied[0]),('R',r)]:
        mask = int(idx+1)
        bounds = (free,grid[idx,0]) if name=='S' else None
        left,right = solve(a,cap,channel(p,mask),bounds,True)
        rules[name] = dict(mask=mask,a=left,b=right)
    def score(m,h):
        return {key:dict(worst=float(e.mean(1).max()),mean=float(e.mean())) for key,e in losses(m,h,rules).items()}
    result = dict(scope='Post-review exploratory. Both branches subject to the same development ceiling. No evaluation constraint or significance claim.',
                  development_ceiling=float(1-cap), distinct_unassisted_optima_possible=bool(np.any(a.argmax(0)!=np.arange(10))),
                  winning_masks={k:r['mask'] for k,r in rules.items()},separate_ties=(tied+1).tolist(),
                  development=score(m,h),internal=score(*load(data,out,True)[:2]))
    y,_ = training_images(data)
    ann = read_annotations(data/'CIFAR-10_human.pt')
    assert np.array_equal(y,ann['clean_label'])
    votes = sum(np.eye(10)[ann['random_label'+str(i)]] for i in (1,2,3))/3
    idx = np.stack([np.flatnonzero(y==i) for i in range(10)])
    m = np.loadtxt(transfer/'clip.csv',skiprows=1,dtype=int)
    result['transfer'] = score(m[idx],votes[idx])
    print(json.dumps(result))
    save(out/'cap.json',result)

if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
