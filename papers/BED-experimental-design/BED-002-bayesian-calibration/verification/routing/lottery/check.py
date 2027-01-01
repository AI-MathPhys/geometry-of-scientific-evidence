"""Check the population curves against direct minimax LPs over every Boolean question."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def majority_signal(size):
    return Q(sum(comb(size, j)*abs(2*j-size) for j in range(size+1)), 2**size)


def envelope(k, x):
    # Enumerate all chords, including even subset sizes.
    values = [majority_signal(j) for j in range(k+1)]
    return max(((j-x)*values[i]+(x-i)*values[j])/(j-i)
               for i in range(k) for j in range(i+1,k+1) if i<=x<=j)


@lru_cache(maxsize=None)
def build(k, conditional, capped):
    """Use full classwise response distributions, with no Fourier or envelope shortcut."""
    masks = range(2**(2**k))
    n = len(masks)
    # theta is the prior probability of each question. Conditional choice
    # has a distinct distribution at each machine state.
    distributions = k if conditional else 1
    index = n*distributions
    first_max = index + 4*k*n
    dim = first_max + (n if capped else 0) + 1
    eq = np.zeros((distributions,dim))
    for i in range(distributions):
        eq[i,i*n:(i+1)*n] = 1
    action_one = np.zeros((2,dim))
    budget = np.zeros(dim)
    rows, cols, entries, rhs = [], [], [], []
    def push(coeffs, bound):
        for pos,value in coeffs:
            rows.append(len(rhs))
            cols.append(pos)
            entries.append(value)
        rhs.append(bound)
    for i in range(k):
        for u in masks:
            theta = n*i+u if conditional else u
            q,free,zero,one = range(index,index+4)
            index += 4
            # Unconditional action-one masses given i for each branch and question.
            push([(free,1),(q,1),(theta,-1)],0)
            push([(zero,1),(q,-1)],0)
            push([(one,1),(q,-1)],0)
            if capped:
                push([(q,1),(first_max+u,-1)],0)
            budget[q] = 1/k
            for y in range(2):
                bits=[(u>>h)&1 for h in range(2**k) if ((h>>i)&1)==y]
                prob=sum(bits)/len(bits)
                action_one[y,free]=1/k
                action_one[y,zero]=(1-prob)/k
                action_one[y,one]=prob/k
    assert index == first_max
    if capped:
        push([(first_max+u,1) for u in masks],0)
    t = np.zeros(dim)
    t[-1] = 1
    for vec,bound in [(action_one[0]-t,0),(-action_one[1]-t,-1),(budget,0)]:
        push([(int(pos),vec[pos]) for pos in np.flatnonzero(vec)],bound)
    matrix=coo_matrix((entries,(rows,cols)),shape=(len(rhs),dim)).tocsr()
    return t,matrix,np.array(rhs,dtype=float),eq,np.ones(distributions)


def risk(k, b, conditional, d=None):
    t,matrix,limits,eq,ones=build(k,conditional,d is not None)
    limits=limits.copy()
    limits[-1]=float(b)
    if d is not None:
        limits[-4]=float(d)
    result=linprog(t,matrix,limits,eq,ones,bounds=(0,1),method='highs')
    assert result.success, result.message
    return result.fun


def check():
    total=0
    for k in (1,2,3):
        for j in range(25):
            b=Q(j,24)
            independent=(1-envelope(k,k*b)/k)/2
            conditional=(1-b)/2
            assert (independent>conditional)==(k*b>1)
            assert abs(risk(k,b,True)-float(conditional))<1e-8
            assert abs(risk(k,b,False)-float(independent))<1e-8
            if k==2:
                assert independent-conditional==max(Q(0),b-Q(1,2))/2
            total+=2
    print(total,'direct minimax LP checks for k=1,2,3 and 25 budgets per k.')
    caps=0
    for k in (1,2,3):
        for j in range(13):
            b=Q(j,12)
            for half in range(2*k+1):
                d=Q(half,2)
                signal=d*envelope(k,min(Q(k),k*b/d)) if d else 0
                predicted=(1-signal/k)/2
                assert abs(risk(k,b,True,d)-float(predicted))<1e-8
                assert (predicted==(1-b)/2)==(d>=k*b)
                caps+=1
    print(caps,'additional LP checks of the constrained frontier.')


if __name__=='__main__':
    check()
