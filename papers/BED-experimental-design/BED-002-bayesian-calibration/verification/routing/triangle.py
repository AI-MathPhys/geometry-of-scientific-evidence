"""Check all eight Boolean questions on a three-symbol response with a direct LP."""
from fractions import Fraction as Q

from windows import action_lp, family


def verify():
    solves = 0
    for n in range(1, 9):
        ordinary, d, _ = family(n)
        lengths = [d] + ordinary
        weights = [1] + [2*i for i in range(1, 2*n+1)]
        total = sum(lengths)
        normalizer = sum(w*l for w,l in zip(weights,lengths))
        # Each pair contains H for the central class followed by H for its leaf.
        pairs = [(1, 2)] + [(0, 2 if i % 2 else 1) for i in range(1, 2*n+1)]
        priors = [Q(total, 2*normalizer)] + [Q((2*w-1)*l, 2*normalizer)
                                             for w,l in zip(weights,lengths)]
        assert min(priors) > 0 and sum(priors) == 1

        def solve(mask, budget):
            hit = [((mask >> a) & 1) != ((mask >> c) & 1) for a,c in pairs]
            return action_lp(lengths, weights, hit, budget)

        def budget_at(x):
            r = (total-x)/(2*total-x)
            remaining = x
            price = Q(0)
            for i in range(0, 2*n+1, 2):
                amount = min(lengths[i], remaining)
                price += amount * weights[i]
                remaining -= amount
            assert remaining == 0
            return (1-r)*price/normalizer, r

        windows = []
        inside = False
        # Include every boundary, the beginning and end of the common prefix,
        # saturation, and selected interior points up to a full budget.
        grid = [Q(0), Q(d,2)] + [d+Q(k,4) for k in range(4*(4*n-1)+1)]
        b_sat, r_sat = budget_at(grid[-1])
        for x in grid + [None, None]:
            if x is None:
                b, r = (1+b_sat)/2, r_sat
                b_sat = Q(1)
            else:
                b, r = budget_at(x)
            assert 0 <= b <= 1
            losses = [solve(mask, b) for mask in range(8)]
            solves += 8
            assert all(abs(losses[i]-losses[7-i]) < 1e-8 for i in range(4))
            optimum = min(losses)
            assert abs(losses[2]-float(r)) < 1e-8
            assert losses[1] >= losses[2]-1e-8 and losses[0] >= losses[2]-1e-8
            strict = x is not None and any(4*j < x-d < min(4*j+2,4*n-3) for j in range(n))
            assert (optimum < losses[2]-1e-8) == strict, (n,b,losses)
            if strict and not inside:
                windows.append(b)
            inside = strict
        assert len(windows) == n
        assert b == 1 and [m for m,v in enumerate(losses) if abs(v-optimum)<1e-8] == [2,5]
        if n == 1:
            assert budget_at(Q(d))[0] == Q(4,27)
            assert budget_at(Q(d+1))[0] == Q(32,99)
    print(solves, 'LPs over all eight questions for one through eight intervals.')


if __name__ == '__main__':
    verify()
