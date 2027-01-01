"""One-dimensional primal and dual witnesses for GSE-IDN-008."""
from fractions import Fraction as F
from itertools import combinations


def dual(inside, outsider):
    b, g = outsider
    candidates = [v for v, s in inside if s == g]
    for (v, s), (w, t) in combinations(inside, 2):
        if s != t:
            weight = F(g - t, s - t)
            if 0 <= weight <= 1:
                candidates.append(weight * v + (1 - weight) * w)
    return b - max(candidates) if candidates else float("inf")


def primal(inside, outsider, radius=None):
    b, g = outsider
    knots = {F(0)}
    if radius is None:
        slopes = [s for _, s in inside]
        if g < min(slopes) or g > max(slopes):
            return float("inf")
    else:
        knots.update((-radius, radius))
    for (v, s), (w, t) in combinations(inside, 2):
        if s != t:
            h = F(w - v, s - t)
            if radius is None or abs(h) <= radius:
                knots.add(h)
    return max(b + g*h - max(v + s*h for v, s in inside) for h in knots)


def run():
    rows = [(v, s) for v in (-1, 0, 2) for s in (-2, -1, 0, 1, 2)]
    total = 0
    for n in (1, 2, 3):
        for inside in combinations(rows, n):
            for out in rows:
                assert primal(inside, out) == dual(inside, out)
                total += 1
    a = [(0, 1), (0, -1)]
    eps = F(1, 2)
    for x in (-1, 0, eps, 1, 2):
        assert max(0, dual(a, (x, 0))) == max(0, x)
        assert dual([(x, 0)], a[0]) == float("inf")
        assert primal([(x, 0)], a[0], 3) == 3 - x
        if x > eps:
            # At h = 0 only B works. At h = x + 1 only A works.
            good = [{i for i, v in enumerate((abs(h), x)) if max(abs(h), x) - v <= eps}
                    for h in (0, x + 1)]
            assert good == [{1}, {0}]
            assert min(max(p, 1-p) for p in (F(i, 100) for i in range(101))) == F(1, 2)
    print(f"GSE-IDN-008: {total} exact primal/dual cases and hidden-value witnesses checked.")


if __name__ == "__main__":
    run()
