"""Finite channel design LP, using one block of variables per observation."""
import numpy as np
from scipy.optimize import linprog


def solve(a, b=None, floors=None):
    """Return the exact LP objective and the macro-tie-broken decoders.

    A row of a channel is the observation law for one true class. At fixed
    mixture, appending the two weighted observation matrices implements one
    tagged channel, with separate decision variables for each branch.
    """
    n = a.shape[0]
    channel = a if b is None else np.column_stack((a, b)) / 2
    assert np.allclose(channel.sum(1), 1, rtol=0, atol=1e-12)
    k = channel.shape[1]
    accuracy = (channel[:,:,None] * np.eye(n)[:,None,:]).reshape(n,-1)
    eq = np.kron(np.eye(k), np.ones(n))
    lhs = np.column_stack((-accuracy, np.ones(n)))
    rhs = np.zeros(n)
    if floors is not None:
        for i, floor in enumerate(floors):
            rows = np.zeros_like(lhs[:n])
            where = slice(0, a.size) if i==0 else slice(a.size, k*n)
            rows[:,where] = -2*accuracy[:,where]
            lhs = np.vstack((lhs, rows))
            rhs = np.r_[rhs, np.full(n,1e-9-floor)]
    eq = np.column_stack((eq,np.zeros(k)))
    def lp(c, mat, vec):
        r = linprog(c, mat, vec, eq, np.ones(k), method='highs-ds',
                    options={'primal_feasibility_tolerance':1e-10,
                             'dual_feasibility_tolerance':1e-10})
        if not r.success:
            raise ArithmeticError(r.message)
        # Check both sides of the optimality certificate with nonnegative variables.
        multipliers, nu = r.ineqlin.marginals, r.eqlin.marginals
        assert max(np.max(mat @ r.x-vec), abs(eq @ r.x-1).max(), -min(r.x)) < 2e-8
        assert max(max(multipliers), np.max(mat.T@multipliers + eq.T@nu - c)) < 2e-8
        assert abs(r.fun - (vec@multipliers + nu.sum())) < 2e-8
        return r.x
    target = np.r_[np.zeros(k*n),-1.]
    optimal = lp(target,lhs,rhs)[-1]
    fixed = np.vstack((lhs, target))
    decoder = lp(np.r_[-accuracy.mean(0),0], fixed, np.r_[rhs,1e-9-optimal])[:-1]
    decoder = decoder.reshape(k,n)
    return optimal, decoder[:a.shape[1]], decoder[a.shape[1]:]
