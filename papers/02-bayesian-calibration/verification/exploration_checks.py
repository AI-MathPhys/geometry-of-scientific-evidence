"""Exact, finite cross-checks of the five exploratory purchase claims.

Run with Python 3.10+ without -O. No training data or model outputs are read.
A decoder is an ordered pair of actions. Where an optimal full decoder forces
an answer on a state, testing a refit respects that answer. Else the refit
can choose either answer, giving a valid upper bound even under redistribution.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def paired(start, n, empty, double=0):
    for unavailable in combinations(range(n), empty):
        active = sorted(set(range(n)) - set(unavailable))
        for both in combinations(active, double):
            single = sorted(set(active) - set(both))
            fixed = {start+2*g+i for g in both for i in (0, 1)}
            for ends in product((0, 1), repeat=len(single)):
                yield fixed | {start+2*g+i for g, i in zip(single, ends)}


def encode(groups, size):
    """Return a state mask for each type and the acceptability set of each action."""
    n = sum(len(group) for group in groups)
    data = [bytearray((n+7)//8) for _ in range(size)]
    offset, types = 0, []
    for group in groups:
        types.append(((1 << len(group))-1) << offset)
        for state in group:
            for action in state:
                data[action][offset//8] |= 1 << (offset % 8)
            offset += 1
    return types, [int.from_bytes(column, "little") for column in data]


def score(mask, population):
    return F((mask & population).bit_count(), population.bit_count())


def ranges(actions, prior):
    return {(i, k): prior(actions[i] | actions[k])
            for i, k in combinations_with_replacement(range(len(actions)), 2)}


def best_refit(actions, forced, population, prior, extra=0):
    best = 0
    for i, k in forced:
        left, right = actions[i] & population, actions[k] & population
        assert not (left & right)
        free = (population ^ (left | right)) | extra
        for u, v in product(actions, repeat=2):
            best = max(best, prior((u & left) | (v & right) | ((u | v) & free)))
    return best


def refit_witness():
    low = [x | y for x, y in product(paired(0, 6, 1), paired(12, 6, 0))]
    high = [x | y for x, y in product(paired(0, 6, 1, 4), paired(12, 6, 2))]
    (a, b), actions = encode([low, high], 24)
    def equal(u):
        return (score(u, a)+score(u, b))/2
    def tilted(u):
        return (5*score(u, a)+score(u, b))/6
    x, y, t = F(17, 36), F(5, 6), F(17, 24)
    assert max(map(tilted, actions)) == x
    assert max(map(equal, actions)) == F(7, 12)
    table = ranges(actions, equal)
    assert max(table.values()) == y
    allowed = {pair for pair, value in table.items() if value == y}
    assert allowed == {(i, i+1) for i in range(0, 24, 2)}
    assert all(score(actions[i] | actions[k], b) <= y for i, k in allowed)
    forced = {(i, k) for i, k in allowed if score(actions[i] | actions[k], b) == y}
    assert forced == {(i, i+1) for i in range(0, 12, 2)}
    # On H allow every answer, even if the full decoder also constrains it.
    assert best_refit(actions, forced, a, tilted, extra=b) == y
    # Every state in either orbit has the same action and pair counts.
    for group in (low, high):
        for state in group:
            sx, sy = (F(len(state & set(range(i, i+12))), 12) for i in (0, 12))
            px, py = (F(len({u//2 for u in state if i <= u < i+12}), 6) for i in (0, 12))
            assert (sx+2*sy)/3 == x and px == y and (sx+py)/2 == t
    joint = (t-F(7, 12))/(y-F(7, 12))
    refit = (t-x)/(y-x)
    assert (joint, refit) == (F(1, 2), F(17, 26))
    print("Refit witness:", len(low)+len(high), "states,", len(forced)*24**2, "refits,", joint, refit)


def frontier(j, n, z_pairs, a_x, a_y, b_y, start, prior_a):
    # Factor the independent Z coordinates to avoid materializing 638976 sets.
    z_states = list(paired(0, z_pairs, 1))
    (full,), z = encode([z_states], 2*z_pairs)
    m = full.bit_count()
    first = [set(x) | g for x, g in product(combinations(range(n), a_x), a_y)]
    second = [set(x) | g for x, g in product(combinations(range(n), n//2), b_y)]
    whole = (1 << (m*(len(first)+len(second))))-1
    a = (1 << (m*len(first)))-1
    b = whole ^ a
    actions = [sum(full << (m*i) for i, row in enumerate(first+second) if k in row)
               for k in range(start)] + [column*(whole//full) for column in z]
    def prior(u):
        return prior_a*score(u, a)+(1-prior_a)*score(u, b)
    x, y, t = F(1, 2), F(z_pairs-1, z_pairs), (1+j)/2
    assert max(score(u, b) for u in actions) == x
    for state in first+second:
        unpaid = F(len(state & set(range(n))), n)
        paid = F(len({k//2 for k in state if k >= n}), (start-n)//2)
        assert unpaid >= x and (1-j)*unpaid+j*paid == t
    table = ranges(actions, prior)
    assert max(table.values()) == y
    forced = {pair for pair, value in table.items() if value == y}
    assert forced == {(start+2*g, start+2*g+1) for g in range(z_pairs)}
    assert best_refit(actions, forced, b, lambda u: score(u, b)) == y
    refit = (t-x)/(y-x)
    print("Frontier:", whole.bit_count(), "states,", len(forced)*len(actions)**2, "refits,", j, refit)
    return refit


def noise():
    # Every pair of decoder edges has a simultaneous binary coloring.
    colors = [(0,)+tail for tail in product((0, 1), repeat=7)]
    edges = list(combinations(range(8), 2))
    for (a, b), (c, d) in product(edges, repeat=2):
        assert any(row[a] != row[b] and row[c] != row[d] for row in colors)
    for eps in (F(1, 1000), F(1, 4), F(3, 4)):
        # One local observation with A0,A1,B0,B1. Optimize all decoders.
        for row in colors:
            if row[4] == row[5]:
                continue
            best = max(sum(weight for label, response, weight in
                           [(0, 0, 1-eps), (0, 4, eps/2), (0, 5, eps/2), (1, 1, 1)]
                           if decoder[row[response]] == label)
                       for decoder in product(range(8), repeat=2))
            assert best <= 2-eps/2
        for p in (F(0), F(1, 3), F(1)):
            u = (1-p)*F(431, 553)+p*F(65, 79)
            v = (1-p)*F(43, 154)
            assert 79*u+66*v+15*p == 80
            a, b = 79*(1+u)/320, 22*(1+v)/80+14*(1+p)/160
            assert a == b == (246+6*p)/560
            assert F(9, 20)-a == F(3, 280)*(1-p)
            odd = (F(1, 2)+p*eps/316)*79/80+(1-p*eps/2)/80
            even = (F(1, 2)-p*eps/316)*79/80+F(1, 80)
            assert odd == even == F(81, 160)-p*eps/320
    print("Noise: 784 edge pairs, 128 bit assignments including constants, 9 slack checks")


def robustness():
    for i in range(1, 11):
        r = F(i, 1000)
        weights = [F(1, 3)-44*r/7, 96*r/7, F(2, 3)-52*r/7]
        assert min(weights) > 0 and sum(weights) == 1
        h = [F(0), F(1, 4), F(1, 2)]
        mean = sum(a*b for a, b in zip(h, weights))
        second = sum(a*a*b for a, b in zip(h, weights))
        assert F(1, 2)-mean == 3*mean/4-second/2 == F(1, 6)+2*r/7
        for n in (100, 400, 2000):
            y, gap = F(5, 6)+r+F(1, n), 9*r/7
            assert second-(mean-second)/(n-1) > 1-y
            assert F(1, 2)-mean >= 1-y+gap and (1-y)*weights[2] >= gap
        # Choose eta so that the optimizing point and square root are rational.
        s = 1/(4*(F(1, 3)+r))
        d = F(3, 4)-s
        eta = 24*d*d/(21-112*d*d)
        root = 2*(1+14*eta/3)*d
        assert root*root == 7*eta/2*(1+14*eta/3)
        assert 9*r/7 == 3*d/(7*s)
        assert s-(2*s-1)*eta/(9*r/7) == F(3, 4)+14*eta/3-root
        if i <= 4:
            assert 0 < eta <= F(1, 10000)
    print("Robustness: 30 prior checks and 10 exact stationary-point identities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    refit_witness()
    assert frontier(F(1, 2), 4, 12, 4, [{4, 5}, {6, 7}],
                    [{4+i, 6+j} for i, j in product(range(2), repeat=2)], 8, F(1, 3)) == F(3, 5)
    # Same low-rate incidence construction, with y=5/6 chosen to keep enumeration small.
    assert frontier(F(1, 5), 8, 6, 6, [set()], [{8}, {9}], 10, F(4, 19)) == F(3, 10)
    noise()
    robustness()
