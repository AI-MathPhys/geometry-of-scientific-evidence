"""Check the inverse-cost formula against a direct LP in branch-action masses."""
from fractions import Fraction as Q
from scipy.optimize import linprog
import numpy as np


def family(n):
    lengths = [1, 3]+[4]*(2*n-2)
    total = sum(lengths)
    weighted = sum(i*w for i,w in enumerate(lengths,1))
    return lengths, total, weighted


def cost(n, even, x):
    lengths, total, weighted = family(n)
    r = (total-x)/(2*total-x)
    remaining = x
    value = Q(0)
    for i,w in enumerate(lengths,1):
        if (i % 2 == 0) == even:
            take = min(remaining, w)
            value += take*i
            remaining -= take
    return None if remaining else (1-r)*value/weighted


def solve(n, even, b):
    lengths, _, _ = family(n)
    prices = list(range(1, len(lengths)+1))
    return action_lp(lengths, prices, [(i % 2 == 0) == even for i in prices], b)


def action_lp(lengths, prices, separated, b):
    # At machine value i, only state 0 or state i can be true. Replace
    # all other actions by 0. Variables per leaf: q, free and paid
    # probability masses on action i for no bit, bit 0 and bit 1.
    total = sum(lengths)
    weighted = sum(w*l for w,l in zip(prices,lengths))
    size = 4*len(lengths)+1
    rows, rhs = [], []
    def le(coeff, bound=0.):
        rows.append(coeff)
        rhs.append(bound)
    unit = np.eye(size)
    t = unit[-1]
    center = np.zeros(size)
    budget = np.zeros(size)
    for idx,length in enumerate(lengths):
        q,free,zero,one = unit[4*idx:4*idx+4]
        le(free+q, 1)
        le(zero-q)
        le(one-q)
        center += length/total*(free+zero)
        budget += prices[idx]*length/weighted*q
        # At each machine value the bit may be relabeled to zero for class 0.
        seen = one if separated[idx] else zero
        le(-free-seen-t, -1)
    le(center-t)
    le(budget,float(b))
    # Every optimum has worst error <= 1/2 by guessing between the two
    # feasible classes. Thus the macro ceiling of 1/2 is redundant.
    result = linprog(t, rows, rhs, bounds=(0,1), method='highs')
    assert result.success
    return result.fun


def verify():
    checks = 0
    for n in range(1,9):
        lengths,total,weighted = family(n)
        assert total == 8*n-4
        assert sum(lengths[1::2])==4*n-1
        assert sum(lengths[0::2])==4*n-3
        windows = []
        inside = False
        for j in range(4*(4*n-1)+1):
            x = Q(j,4)
            r = (total-x)/(2*total-x)
            b = cost(n, True, x)
            assert 0 <= b <= 1
            restricted = solve(n, True, b)
            alternative = solve(n, False, b)
            assert abs(restricted-float(r)) < 1e-8
            strict = any(4*k < x < min(4*k+2,4*n-3) for k in range(n))
            assert (alternative < restricted-1e-8) == strict, (n,x)
            if strict and not inside:
                windows.append(j)
            inside = strict
            checks += 2
        assert len(windows)==n
        assert solve(n, True, 1) < solve(n, False, 1)
        checks += 2
    assert cost(1, True, Q(1)) == Q(8,49)
    print('Direct LP checks:', checks, 'for one through eight disjoint intervals.')


if __name__ == '__main__':
    verify()
