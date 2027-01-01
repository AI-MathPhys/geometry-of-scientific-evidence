"""Exact fixed-panel and adaptive values in the four-reading model."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product

READINGS = tuple(product((-1, 1), repeat=4))
SENSORS = tuple(range(4))


def signal(row):
    orientation, switch, left, right = READINGS[row]
    return orientation * (left if switch == -1 else right)


def split(rows, sensor):
    return tuple(tuple(i for i in rows if READINGS[i][sensor] == sign)
                 for sign in (-1, 1))


def discrepancy(rows):
    # Unnormalized contribution of one leaf to E |E[D | leaf]|.
    return abs(sum(signal(i) for i in rows))


def accuracy(rows, history):
    # history = 0 represents the equal mixture of the two laws.
    pos = sum(F(2 + history * signal(i), 4) for i in rows)
    return max(pos, len(rows) - pos)


def best_values(budget, payoff):
    rows = tuple(range(len(READINGS)))

    @cache
    def adaptive(cell, remaining, limit):
        value = payoff(cell)
        if limit:
            for j in remaining:
                rest = tuple(i for i in remaining if i != j)
                value = max(value, sum(adaptive(child, rest, limit - 1)
                                       for child in split(cell, j)))
        return value

    def fixed(panel):
        cells = [rows]
        for j in panel:
            cells = [child for cell in cells for child in split(cell, j)]
        return sum(map(payoff, cells))

    best = max(fixed(panel) for n in range(budget + 1)
               for panel in combinations(SENSORS, n))
    return F(best, len(rows)), F(adaptive(rows, SENSORS, budget), len(rows))


def main():
    half = F(1, 2)
    expected = [(0, 0), (0, 0), (half, half), (half, 1), (1, 1)]
    print("Budget | fixed and adaptive discrepancy | fixed and adaptive regret")
    for budget, pair in enumerate(expected):
        delta = best_values(budget, discrepancy)
        plus, minus, mixture = [best_values(budget, lambda cell: accuracy(cell, h))
                                for h in (1, -1, 0)]
        loss = tuple(v - half for v in plus)
        if (delta != pair or plus != minus or mixture != (half, half)
                or loss != tuple(d / 4 for d in delta)):
            raise ValueError(f"Mismatch at budget {budget}")
        print(f"{budget} | {delta[0]} {delta[1]} | {loss[0]} {loss[1]}")


if __name__ == "__main__":
    main()
