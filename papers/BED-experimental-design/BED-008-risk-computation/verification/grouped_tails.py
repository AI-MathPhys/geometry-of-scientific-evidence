"""BED-008. Analytic examples and a check of the archived price comparison."""
from fractions import Fraction as F
from math import erfc, sqrt


def tail(x):
    return erfc(x / sqrt(2)) / 2


def run():
    # For 0 <= x <= 1 use exp(-t^2/2) >= 1-t^2/2.
    # 0.39 < 1/sqrt(2*pi) < 0.4 follows from 3.14 < pi < 22/7.
    assert F(39, 100)**2 < F(7, 44) and F(25, 157) < F(2, 5)**2
    assert F(1, 2) - F(2, 5) == F(1, 10)  # strict lower bound for Q(1)
    x = F(63, 100)
    assert x*x < F(2, 5)
    upper = F(1, 2) - F(39, 100) * (x - x**3 / 6)
    assert upper**2 < F(1, 10)
    assert tail(1) > 0.10 and tail(sqrt(0.4))**2 < 0.070
    for q in range(2, 300):
        m = q*q
        n = m // 2
        assert 5*n >= 2*m and 5*(m-n) >= 2*m
        grouped = tail(sqrt(n/m)) * tail(sqrt((m-n)/m))
        assert tail(1/q)**m <= grouped < 0.10
        # At perfect positive correlation, all averages coincide.
        assert tail(1/q) > 0.10
    # Two methods with unchanged search cost. With a positive time price
    # the extra recorded integration time is strictly more expensive.
    assert F("0.564451") - F("0.387350") == F("0.177101")
    print(f"BED-008: scalar {tail(1):.6f}, two-group upper bound {tail(sqrt(.4))**2:.6f}.")


if __name__ == "__main__":
    run()
