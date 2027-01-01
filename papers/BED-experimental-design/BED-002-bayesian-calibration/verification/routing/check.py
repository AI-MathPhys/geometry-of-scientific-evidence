"""Exact finite witness. Conditional TV bounds every randomized decoder."""
from fractions import Fraction as Q
from itertools import product

HALF = Q(1, 2)
P, D = HALF, Q(3, 5)
U = 12  # first coordinate, with bit index 2*i+j
V = 10  # second coordinate


def law(y, hot, i, j):
    first = Q(i == y) if hot else HALF
    second = (1+D)/2 if j == y else (1-D)/2
    return first*second


def answer_probability(y, hot, mask):
    return sum(law(y, hot, i, j)*((mask >> (2*i+j)) & 1) for i,j in product(range(2), repeat=2))


def tv(hot, mask):
    return abs(answer_probability(1, hot, mask)-answer_probability(0, hot, mask))


def upper_information(mask, b):
    # Extreme allocations for hot-first and cold-first, in units of reviewed mass.
    return max(hot*tv(True, mask)+(b-hot)*tv(False, mask)
               for hot in (min(b, P), max(Q(0), b+P-1)))


def errors(mask, b):
    # Fair guess without review, transmit the selected coordinate under review.
    # Allocate to hot first for both rules. The second is indifferent.
    hot = min(b, P)
    result = []
    for y in (0,1):
        loss = (1-b)*HALF
        for h, mass in [(True, hot), (False, b-hot)]:
            ones = answer_probability(y, h, mask)
            loss += mass*(ones if y == 0 else 1-ones)
        result.append(loss)
    return result


def verify():
    for y,h in product(range(2), repeat=2):
        assert sum(law(y,h,i,j) for i,j in product(range(2), repeat=2)) == 1
    pay = [upper_information(u, Q(1)) for u in range(16)]
    assert [i for i,v in enumerate(pay) if v == max(pay)] == [V ^ 15, V]
    for u in range(16):
        for h in (False, True):
            assert tv(h,u) == tv(h,15 ^ u)
            if u not in (U, U ^ 15, V, V ^ 15):
                assert tv(h,u) <= (Q(h)+D)/2
    for index in range(121):
        b = Q(index,120)
        best = max(upper_information(u,b) for u in range(16))
        assert best == max(min(b,P),D*b)
        assert max(errors(V,b)) == (1-D*b)/2
        assert min(max(errors(mask,b)) for mask in (U,V)) == (1-best)/2
        gap = (best-D*b)/2
        assert (gap > 0) == (0 < b and b*D < P)
        assert gap <= P*(1-D)/2
        if b in (0, HALF, P/D, 1):
            print('budget', b, 'joint', (1-best)/2, 'refit', (1-D*b)/2, 'gap', gap)
    print('All 16 Boolean questions and 121 rational budgets checked.')


if __name__ == '__main__':
    verify()
