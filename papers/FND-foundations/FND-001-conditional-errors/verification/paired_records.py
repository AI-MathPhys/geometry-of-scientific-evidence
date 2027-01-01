"""Exact finite check for GSE-FND-001. Standard library only, Python 3.9+.

The calibration sample is distinct from the cases where a test can be bought.
No biological data or fitted predictors are used.
"""
from fractions import Fraction as F
from itertools import product
from math import comb


def law(t):
    """A fair binary signal X and a target Y with Pr(Y=1) = 3/5."""
    p = {}
    for x in (0, 1):
        q = F(3, 5) + (2 * x - 1) * t
        p[x, 1], p[x, 0] = q / 2, (1 - q) / 2
    assert min(p.values()) > 0 and sum(p.values()) == 1
    assert sum(p[x, 1] for x in (0, 1)) == F(3, 5)
    assert all(p[x, 1] + p[x, 0] == F(1, 2) for x in (0, 1))
    # Product of the single-coordinate conditional odds around the square.
    loop = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
    odds = F(1)
    for old, new in zip(loop, loop[1:]):
        odds *= p[new] / p[old]
    assert odds == 1  # zero log circulation
    return p


def values(p, price):
    """A correct guess earns 100 points. Include constant and contingent rules."""
    return {
        "always yes": 100 * (p[0, 1] + p[1, 1]),
        "always no": 100 * (p[0, 0] + p[1, 0]),
        "follow": 100 * (p[0, 0] + p[1, 1]) - price,
        "reverse": 100 * (p[0, 1] + p[1, 0]) - price,
        "pay then yes": 100 * (p[0, 1] + p[1, 1]) - price,
        "pay then no": 100 * (p[0, 0] + p[1, 0]) - price,
    }


def audit_choice(k):
    if k >= 24:
        return "follow"
    if k <= 11:
        return "reverse"
    return "always yes"


def error_rate(p, correct):
    """Exact error for a one-time audit of 35 independent paired records."""
    a = p[0, 0] + p[1, 1]
    return sum(comb(35, k) * a**k * (1 - a)**(35 - k)
               for k in range(36) if audit_choice(k) != correct)


def main():
    worlds = [F(3, 10), F(0), F(-3, 10)]
    winners = ["follow", "always yes", "reverse"]
    print(" t     skip    follow   reverse   best plan     audit error at price 10")
    for t, winner in zip(worlds, winners):
        p = law(t)
        v = values(p, 10)
        assert [a for a in v if v[a] == max(v.values())] == [winner]
        err = error_rate(p, winner)
        assert err < F(41, 1000)
        print(f"{float(t):+4.1f} {int(v['always yes']):6} {int(v['follow']):9}"
              f" {int(v['reverse']):9}   {winner:12}  {float(err):.6%}")
    # Independent enumeration of every integer price used in the illustration.
    for t, price in product(worlds, range(31)):
        v = values(law(t), price)
        assert max(v.values()) == max(60, 50 + 100 * abs(t) - price)
    # Three different worlds, but exactly the same likelihood for independently
    # drawn, unpaired X and Y. Any randomization over the three optimal plans
    # must put probability at most 1/3 on one of them.
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
