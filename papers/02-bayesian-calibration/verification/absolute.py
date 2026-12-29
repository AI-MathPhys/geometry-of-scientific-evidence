"""Check the fixed-service example exactly, then solve the unrestricted and relaxed LPs."""
from itertools import combinations, product
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

n = 6
states = [('A', i) for i in range(2)] + [
    ('B', S, bits) for S in combinations(range(n), n//2) for bits in product(range(2), repeat=2)]
actions = [('X',i) for i in range(n)] + [('Y',g,b) for g,b in product(range(2),repeat=2)]


def hit(w, a):
    if w[0]=='A':
        return a[0]=='X' or a[1]==w[1]
    return a[1] in w[1] if a[0]=='X' else w[2][a[1]]==a[2]


singles = [(a,) for a in actions]
paid = singles + list(combinations(actions,2))
xx = [i for i,pair in enumerate(paid) if len(pair)==2 and all(a[0]=='X' for a in pair)]
yy = [i for i,pair in enumerate(paid) if len(pair)==2 and pair[0][0]=='Y' and pair[0][1]==pair[1][1]]
d = F(n-2,4*(n-1))
p = 2*d/(1+2*d)
loss = [[int(not any(hit(w,a) for a in pair)) for pair in paid] for w in states]
assert len(states)==82 and len(actions)==10 and len(xx)==15 and len(yy)==2
for col,values in enumerate(zip(*loss)):
    a,b = F(sum(values[:2]),2),F(sum(values[2:]),len(states)-2)
    if col<len(singles):
        assert b==F(1,2)
    assert p*a+(1-p)*b>=p/2
for row in loss:
    free = F(sum(row[:n]),n)
    matched = F(sum(row[i] for i in yy),len(yy))
    double = F(sum(row[i] for i in xx),len(xx))
    assert (free+matched)/2==F(1,4)
    assert (1-p)*double+p*matched==p/2


def rate(eta):
    # Optimize nonnegative joint masses over labeled free and paid lists.
    paid_loss = np.asarray(loss,float)
    free_loss = paid_loss[:,:len(singles)]
    values = np.column_stack((free_loss,paid_loss))
    obj = np.r_[np.zeros(len(singles)),np.ones(len(paid))]
    rhs = np.full(len(states),.25)
    constraints = values
    if eta is not None:
        unpaid_cap = np.column_stack((free_loss-.5-eta,np.zeros_like(paid_loss)))
        paid_cap = np.column_stack((np.zeros_like(free_loss),paid_loss-float(p/2)-eta))
        constraints = np.vstack((values,unpaid_cap,paid_cap))
        rhs = np.r_[rhs,np.zeros(2*len(states))]
    result = linprog(obj,constraints,rhs,np.ones((1,len(obj))),[1.],method='highs')
    assert result.success
    return result.fun


if __name__=='__main__':
    j,s,relaxed = rate(None),rate(0),rate(.01)
    assert abs(j-.5)<1e-9 and abs(s-.7)<1e-9
    bound = F(1,4)/(F(1,2)-p/2+p*F(1,100)/(1-p))
    assert relaxed+1e-9>=float(bound)>.692
    print('States, actions, paid lists:',len(states),len(actions),len(paid))
    print('Joint, separate, 1% slack, analytic lower bound:',j,s,relaxed,bound)
