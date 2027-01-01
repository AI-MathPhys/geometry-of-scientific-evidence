"""Finite perfect-reply check of the two compulsory optima in Theorem 3.

For a free observation m, or a paid (m, question, answer) cell, the policy
chooses a distribution on the labels with nonzero probability in that cell.
All columns are weighted by the probability of reaching that cell in each
state. Free and paid decisions may be independently refitted.
"""
from itertools import combinations
import numpy as np
from scipy.optimize import linprog


def model(n, inherited):
    k = n + 2
    p = 5 / n
    rho = 7 / (n - 5)
    free, paid = [], []
    a = {i: 1 - p for i in range(2)}
    b = {i: .5 for i in range(2, k)}
    free.extend((a, b))
    # First encode the paid A branch. A collapsed cell allows only one guess.
    if inherited:
        paid.append({i: a[i] * (1 - rho) for i in a})
    for i in a:
        paid.append({i: a[i] * (rho if inherited else 1)})
    # All uniform unordered pairs on B. Separate the first member from
    # the rest. Do not force the decoder to guess either selected candidate.
    count = n * (n - 1) // 2
    for i, j in combinations(b, 2):
        paid.extend(({i: .5 / count}, {h: .5 / count for h in b if h != i}))
    for i in b:
        reveal = {i: .5 - p}
        free.append(reveal)
        paid.append(reveal)
        for g in a:
            overlap = {g: p / n, i: p / 2}
            free.append(overlap)
            if inherited:
                paid.append(overlap)
            else:
                paid.extend(({g: p / n}, {i: p / 2}))
    return free, paid


def solve(n, inherited, compulsory):
    free, paid = model(n, inherited)
    k = n + 2
    # Identical likelihood vectors admit an exact compression: the average
    # randomized decoder realizes their mean, and can be copied to each cell.
    for cells in (free, paid):
        assert np.allclose([sum(c.get(i, 0) for c in cells) for i in range(k)], 1)
        from collections import Counter
        copies = Counter(tuple(cell.items()) for cell in cells)
        cells[:] = [{i: x * count for i, x in row} for row, count in copies.items()]
    from scipy.sparse import lil_matrix
    cells = free + paid
    dim = sum(map(len, cells)) + 2
    eq = lil_matrix((len(cells), dim))
    at = lil_matrix((k, dim))
    rhs = np.zeros(len(cells))
    j = 0
    for r, cell in enumerate(cells):
        rhs[r] = float(r < len(free))
        eq[r, -2] = 2 * rhs[r] - 1
        for i, mass in cell.items():
            eq[r, j] = 1
            at[i, j] = -mass
            j += 1
    at[:, -1] = 1
    c = np.zeros(dim)
    c[-1 if compulsory else -2] = -1 if compulsory else 1
    bounds = [(0, 1)] * (dim - 2) + ([(1, 1), (0, 1)] if compulsory else [(0, 1), (.5, .5)])
    res = linprog(c, at.tocsr(), np.zeros(k), eq.tocsr(), rhs, bounds=bounds, method='highs')
    assert res.success, res.message
    return res.x[-1 if compulsory else -2]


if __name__ == '__main__':
    for n in (16, 20, 32, 48):
        values = [solve(n, inherited, comp) for comp in (True, False) for inherited in (False, True)]
        assert np.allclose(values, [.5 + 1/n, .5 + 1/n, 4/(n+6), .5], atol=1e-8, rtol=0)
        print(n + 2, *values)
