# Four-sensor example

[Working draft](../paper/main.pdf#page=3) · [Source](panels.py)

Run `python papers/FND-foundations/FND-003-predictive-distinctions/verification/panels.py` from the repository root. Only Python's standard library is needed.

The script enumerates the sixteen possible reading vectors with exact rational weights. It maximizes the absolute conditional mean over fixed subsets, then over adaptive queries by recursion, including early stopping. A second recursion optimizes accuracy under one known history and under an equal mixture of both. Constant predictions attain the mixture bound in each history.

| Reading limit | Fixed discrepancy | Adaptive discrepancy | Fixed regret | Adaptive regret |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 0 |
| 2 | 1/2 | 1/2 | 1/8 | 1/8 |
| 3 | 1/2 | 1 | 1/8 | 1/4 |
| 4 | 1 | 1 | 1/4 | 1/4 |

This checks the table for free readings up to the cap. The general bounds in the draft require separate mathematical review.
