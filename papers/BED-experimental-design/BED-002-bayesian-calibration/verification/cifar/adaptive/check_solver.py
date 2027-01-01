"""Independent small oracle for the adaptive LP and rebalanced scores."""
import numpy as np
from scipy.optimize import linprog

from experiment import BITS, Program, fit, score


def reference(p, bit, adaptive):
    # Eliminate q. Both paid answer rows must sum to the same mass,
    # and each paired free/paid mass sums to 1. Order rows by machine.
    f = p.sum(2)
    yes = p @ bit
    prob = np.stack((f, f-yes, yes), axis=2)
    tabs = np.arange(300).reshape(10, 3, 10)
    correct = np.zeros((10, 301))
    eq, rhs = [], []
    budget = np.zeros(301)
    for m in range(10):
        for y in range(10):
            correct[y, tabs[m, :, y]] = prob[y, m]
        budget[tabs[m, 1]] = f[:, m].mean()
        for paid in (1, 2):
            row = np.zeros(301)
            row[tabs[m, [0, paid]]] = 1.
            eq.append(row)
            rhs.append(1.)
        if not adaptive:
            row = np.zeros(301)
            row[tabs[m, 0]] = 1.
            eq.append(row)
            rhs.append(.5)
    if adaptive:
        eq.append(budget)
        rhs.append(.5)
    upper = np.vstack((-correct, -correct.mean(0)))
    upper[:10, -1] = 1.
    res = linprog(np.r_[np.zeros(300), -1.], upper, np.r_[np.zeros(10), .01-np.trace(f)/10],
                  np.array(eq), rhs, method='highs-ipm')
    assert res.success, res.message
    return -res.fun


def main():
    rng = np.random.default_rng(20261231)
    for _ in range(3):
        p = rng.random((10, 10, 10))
        for y in range(10):
            p[y, y, y] += 120.
        p /= p.sum((1, 2), keepdims=True)
        f = p.sum(2)
        for bit in BITS[[0, 97, 224, 447, 510]]:
            ab = np.column_stack((f, (p @ np.eye(2)[bit]).reshape(10, 20)))
            for adaptive in (False, True):
                lp = Program(30, np.trace(f)/10-.01, adaptive=adaptive, weights=f.mean(0))
                assert abs(lp.solve(ab)-reference(p, bit, adaptive)) < 1e-7
        rules, _ = fit(p, bits=BITS[:12])
        for mask, q, rule, opt in rules.values():
            rec = score(p, mask, q, rule)
            assert abs(1.-rec['worst']-opt) < 1e-7
            assert abs(rec['unadjusted_cost']-.5) < 1e-7
            assert rec['mean'] < 1.-np.trace(f)/10+.0100001
            for factor in (.3, 1.6):
                changed = score(p, mask, np.clip(q*factor, 0, 1), rule)
                assert abs(changed['cost']-.5) < 1e-10
                for y in range(10):
                    accuracy = 0.
                    for m in range(10):
                        rate = changed['rate'+str(m)]
                        for h in range(10):
                            i = 10+2*m+((mask >> h) & 1)
                            accuracy += p[y, m, h]*((1.-rate)*rule[m, y]+rate*rule[i, y])
                    assert abs(1.-accuracy-changed['error'+str(y)]) < 1e-10
    print('30 independent LP comparisons and 360 class error checks passed.')


if __name__ == '__main__':
    main()
