# Evidence for One Bit, Two Decisions

The [manuscript](../paper/main.pdf) investigates the minimum request rate subject to a minimum success target in each class. Numerical studies below distinguish consequences of the model from out-of-model transfer.

| Claim | Evidence | Reproduction |
| --- | --- | --- |
| Reuse and branch floors | [Analytic proof](commitment_split.md), [Lean lemmas](../lean/CommitmentSplit.lean) | Run `python -B check_commitment_split.py` from this directory for the rational examples and parameter checks. |
| Inherited lottery | Theorem 3 and its appendix in [main.tex](../paper/main.tex) | Run `python -B check_inherited.py`. At each label count, columns are the two compulsory accuracies followed by the two rates. This LP merges identical likelihood vectors, with a separate decoder distribution for each distinct cell. |
| Matched image refits | [CIFAR-100N protocol](cifar-confirmation/calibration/README.md) and [16 paired scores](cifar-confirmation/results.json) | See the instructions below. These results use four overlapping partitions of one previously explored archive. |
| Threshold comparisons | [Three domains](domains/README.md) | The shared-threshold section uses [the fitted program](domains/shared/experiment.py) and the first three fixed-menu replays in [the audit](domains/verify.py). The subsequent conditional studies are separate. |
| Unseen people | [Wearable protocol](wearable_transfer/README.md) and [full results](wearable_transfer/results.md) | Run `python -I -B replay.py` from wearable_transfer. For each person, take the shared rate-one point and compare it with the maximum of worst over guard-passing points for each method in [curves.csv](wearable_transfer/curves.csv). |

For the image study use the [preparation program](cifar100/prepare.py) and [pinned inputs](cifar100/inputs.json). The prepared table must have SHA-256 95f8f980e24424c41ef9901f904ed1acde3ff245418da1579557ac846d9838e7. Put the table in cifar-confirmation as study-data.json, then run `python -I -B replay.py` there. The paired scores are sufficient to recompute the manuscript table without distributing images or participants' raw recordings. The first two numeric columns for each budget average worst-class error and macro-guard breaches. A gain subtracts the joint error from its comparator's error.

The build used Python with NumPy 2.4.3 and SciPy 1.17.1 for the current LP checks. The Lean module uses Lean 4.36.0 with Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With that environment available, compile CommitmentSplit.lean in the pinned toolchain. The supporting lemmas omit the reduction from general policies to scalar bounds.
