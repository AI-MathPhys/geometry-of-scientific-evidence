"""Finite comparison of observing a noisy bit with and without its event flag."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def value(channel, reveal, abstain=None):
    if channel not in {"mask", "replace"}:
        raise ValueError(channel)
    groups = defaultdict(Counter)
    for clean, event, redraw in product((0, 1), repeat=3):
        noisy = clean
        if event:
            noisy = None if channel == "mask" else redraw
        info = (noisy, event) if reveal else (noisy,)
        groups[info][clean] += 1
    total = 0
    for counts in groups.values():
        best_guess = max(counts.values())
        fallback = 0 if abstain is None else abstain * sum(counts.values())
        total += max(best_guess, fallback)
    return Fraction(total, 8)


if __name__ == "__main__":
    for channel, expected in (("mask", (7, 7)), ("replace", (6, 7))):
        scores = tuple(value(channel, show, Fraction(3, 4)) for show in (False, True))
        assert scores == tuple(Fraction(n, 8) for n in expected)
        assert value(channel, True) == value(channel, False) == Fraction(3, 4)
        print(channel, "output only", scores[0], "with event", scores[1],
              "gain", scores[1] - scores[0])
