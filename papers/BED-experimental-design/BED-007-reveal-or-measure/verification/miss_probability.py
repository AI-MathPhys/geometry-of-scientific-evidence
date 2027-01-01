"""Finite, exact illustrations for BED-007. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def miss(m, k, t):
    return F(comb(m - k, t), comb(m, t))


def adaptive_paths():
    # A probe determines the first box. A second probe may trigger a repeat
    # and a third probe. Each yield describes a no-hit history.
    for first, second in product(range(2), repeat=2):
        if first == second:
            yield (first, second), (first, first + 2)
        else:
            for third in range(2):
                yield (first, second, third), (first, first, 4 + third)


def mass(bits, p):
    return p ** sum(bits) * (1 - p) ** (len(bits) - sum(bits))


def run():
    for m in (4, 8, 12):
        for k in (m // 2, 3 * m // 4):
            for t in range(m + 1):
                placements = list(combinations(range(m), k))
                count = sum(min(s) >= t for s in placements)
                assert F(count, len(placements)) == miss(m, k, t)

    p0, pj = F(1, 3), F(3, 4)
    assert sum(mass(bits, p0) for bits, _ in adaptive_paths()) == 1
    for k in range(1, 7):
        placements = list(combinations(range(6), k))
        for bits, boxes in adaptive_paths():
            ok = sum(set(boxes).isdisjoint(s) for s in placements)
            ratio = F(ok, len(placements)) * mass(bits, pj) / mass(bits, p0)
            assert ratio == miss(6, k, len(set(boxes))) * mass(bits, pj) / mass(bits, p0)

    # Rates in units of log(2). Primal and dual feasible at the same value.
    x = y = u = v = F(1, 3)
    assert x + 2*y >= 1 and 2*x + y >= 1
    assert u + 2*v <= 1 and 2*u + v <= 1
    assert x + y == u + v == F(2, 3)
    print("BED-007: exact miss factors, adaptive no-hit paths and mixed rate checked.")


if __name__ == "__main__":
    run()
