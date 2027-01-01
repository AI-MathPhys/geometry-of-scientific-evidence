# Which predictions should get the review budget?

[Study plan](run/plan.json) · [Protocol and outcome definitions](registry.json) · [Aggregate results](run/result.json) · [All splits](run/splits.csv) · [Execution receipt](run/receipt.json) · [First panel](run/panel.json) · [Follow-up panel](reverse/panel.json)

A review can be spent on any half of the predictions in expectation. Does it still matter which binary question the reviewer answers if the machine can route more of its difficult predictions to review?

**The large within-source gain came from targeting reviews.** When fitted and tested on CIFAR-10N, adaptive review reduced worst-class error by 3.18 percentage points relative to the best joint design with a flat review rate. Letting a separately chosen question use adaptive review and refitted decoders left a difference of just 0.005 points. The two adaptive policies even selected the same question on 16 of 20 splits.

The result changed under transfer. Fitting on CIFAR-10H and scoring on CIFAR-10N made the adaptive joint rule worse than both competitors. Every one of its 200 fits exceeded the allowed mean error on that cohort. A constraint on development performance offers no guarantee after the annotation process and images change.

## What the experiment tested

The primary prediction required a gain of at least one percentage point of worst-class error against **both** the fixed joint rule and the adaptive refit, with evaluation mean error at most one point above the raw machine. Positive margins favor the joint adaptive policy. The table reports averages over paired refits. The final column counts fits meeting all three conditions.

| Evaluation | Gain vs fixed joint (pp) | Gain vs adaptive refit (pp) | Mean change vs raw (pp) | Within cap | All conditions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CIFAR-10H internal | +3.110 | +0.203 | +0.597 | 174/200 | 5/200 |
| CIFAR-10H to CIFAR-10N | −1.711 | −0.429 | +3.686 | 0/200 | 0/200 |
| CIFAR-10N within source | +3.183 | +0.005 | +1.021 | 7/20 | 0/20 |

The strong joint-choice prediction failed. On the internal cohort, the two adaptive fits selected different masks in 156 of 200 cases. Even on those fits the average gain was just 0.26 points. The observed small gaps do not establish equivalence.

## Comparisons at equal expected cost

Each cell gives average worst-class error followed by average macro error, in percent. The maximum over classes is taken before averaging across fits. Raw CLIP uses zero reviews. Every learned rule uses an expected 50% review budget.

| Policy | Internal H | H to N | Within N |
| --- | ---: | ---: | ---: |
| Raw CLIP | 28.60 / 11.20 | 28.32 / 11.94 | 28.47 / 11.98 |
| S · separate, fixed rate | 19.86 / 12.34 | 23.11 / 15.52 | 21.10 / 12.98 |
| R · refit on S masks, fixed rate | 18.75 / 12.28 | 22.40 / 15.57 | 18.75 / 12.97 |
| J · joint, fixed rate | 17.72 / 12.22 | 20.41 / 14.95 | 18.67 / 12.97 |
| AR · adaptive refit on S masks | 14.82 / 11.85 | 21.69 / 15.68 | 15.49 / 13.00 |
| AJ · adaptive refit on J masks | 15.40 / 12.07 | 22.83 / 15.41 | 15.47 / 13.00 |
| A · joint, adaptive rate | 14.61 / 11.80 | 22.12 / 15.63 | 15.48 / 13.00 |

The mean-error ceiling is raw CLIP's development macro error plus 0.01. It applies to the **overall policy**. S additionally requires each branch to attain its capped standalone optimum. This differs from the earlier [single-split stress test](../run/cap.json), which imposed zero slack separately on both branches. Each evaluation compares the policy to raw CLIP on the same evaluation images. No evaluation label changes the selected policy.

## Design and interpretation

We retained the frozen CLIP predictions, labels and data checks of the [original study](../README.md). Within each true class we resampled the 500 development images with replacement 200 times. Every fit used the same separate 5,000-image CIFAR-10H evaluation set and the same 50,000-image CIFAR-10N transfer set. A second analysis used 20 seeded, class-stratified random half splits of CIFAR-10N, refitting on 25,000 and evaluating on 25,000 each time. Within a split the two halves are disjoint. Across splits images reappear. The seed is 20261231 with distinct family and refit indices.

For each fit we searched all 511 binary partitions up to complement. The available inputs are the machine's predicted class and, on review, one bit of a recorded human label. We average over all recorded votes for an image. The rate depends only on the predicted class. For each prediction, free decision masses sum to one minus its review rate. Both paid answer rows sum to that same review rate. These linear constraints allow the optimizer to choose the budget allocation and decoders together. The objective maximizes minimum class accuracy. For R and AR we allow every tied S-optimal question, and for AJ every tied J-optimal question. Ties within 1e-8 go to the smallest mask, then the solver maximizes mean accuracy at that mask with a 5e-9 tolerance on the minimax value.

To account for changes in prediction frequencies, the queue supplies an unlabeled histogram. If the proposed expected rate exceeds one half, we shrink each rate proportionally until the budget binds. Otherwise we shrink the non-review probabilities proportionally. A branch with zero fitted mass uses the machine prediction if activated. The transfer rate before this adjustment ranged from 49.20% to 51.08%. Omitting the adjustment changed the mean transfer contrast against AR by less than 0.01 percentage points. This is a batch policy with an expected cost constraint. It does not enforce an exact realized review count.

These are exploratory measurements on previously inspected data. Bootstrap dispersion describes sensitivity to development sampling conditional on the evaluation data. The 20 half splits also overlap. Neither provides independent replications or a confidence interval for a new domain. Replaying ten-way labels as bits does not measure how humans respond to a direct binary prompt. This experiment cannot establish the sharp theoretical separation in a deployed system.

## Does reversing the transfer change the answer?

After the initial panel, we added a [separate protocol](reverse/plan.json) in response to Fable's empirical assessment. The orchestrator reused the first receipt. The second study became eligible because the within-N advantage over the adaptive refit was less than one point. This is a follow-up chosen after seeing the first results.

We fit on all 50,000 CIFAR-10N images, saved the [rules](reverse/rules.json), then evaluated them on all 10,000 CIFAR-10H images. All four policies selected mask 192, which asks whether the recorded label is frog or horse. The two adaptive rules were identical, including the decoders and review rates. The two fixed rules also matched exactly. This held even though the fitting procedures had access to different question sets.

| N to H | Worst-class error | Mean error |
| --- | ---: | ---: |
| Raw CLIP | 28.40% | 11.70% |
| J and R, fixed review | 17.26% | 11.82% |
| A and AR, adaptive review | 13.97% | 11.33% |

The fitted adaptive rules passed the mean-error check. The [planned statistical test](reverse/result.json) was inconclusive. We used 10,000 paired bootstrap draws within classes to construct a common 95% radius over 40 class errors and 30 paired class contrasts. Projecting the band onto the worst-class differences gave [−2.73, +2.73] percentage points for both comparisons. The upper limit exceeds the planned one-point threshold. The common radius reflects variation in other quantities even when two fitted policies coincide. Equality of these particular policies is directly checkable and says nothing about equality after retraining. The procedure conditions on the fit, recorded votes and queue adjustment.

The two directions of transfer tell different stories about average accuracy. The mean constraint failed for every H-to-N fit but passed for this N-to-H fit. Training size, image sample and annotation protocol all changed, so the comparison cannot isolate the cause.

## Research decision

The [first assessment](run/review.json) rejected the strong prediction. Eight of nine assessments called for more exploration. Fable's empirical assessment suggested consolidating the negative finding and testing the opposite transfer direction. The [follow-up assessment](reverse/review.json) found that test inconclusive under its planned rule. All nine final assessments from Astra, Neon and Fable across novelty, theory and empirical evidence favored further exploration. None endorsed an oral-level claim.

The [orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator/commit/4c009a9db12864132cccc3df729357feb5c94d51) finished both registered studies and returned `NEEDS_RUNNER`. The original manuscript verdict remains intact. The next scientific target is a prediction from development data about when the machine and human confusion patterns leave room for a better question even with adaptive review. That prediction needs a test on an independent archive against the adaptive refit, with a mean-error safeguard that generalizes.

## Reproduce and inspect

Use Python 3.13 with NumPy 2.4.3, SciPy 1.17.1 and highspy 1.16.1. From this directory run the following checks without provider access or downloads.

```sh
python check_solver.py
python verify.py
python diagnostics.py
```

The first check compares the optimization against an independent formulation with explicit equality constraints and directly sums all held-out actions on synthetic test fixtures. The second checks 640 paired evaluation groups and 3,840 policy rows against the summary and receipt, then verifies the reverse-transfer rules and interval arithmetic. The third prints additional paired diagnostics.

For a full rerun, use the four data files from the [CIFAR reproduction instructions](../README.md), including CIFAR-10N annotations. Run `python prepare.py PANEL DATA` here, replacing PANEL with the existing review output and DATA with the archive directory. This creates a local numeric input archive under the review's research workspace. It does not redistribute the source files. From the orchestrator checkout, run the following with the original review manifest and matching signed-in providers.

```sh
python -m pwo review-tex REVIEW.json PANEL --resume --live --allow-agy --local-runners --rounds 3
```

A verified completed campaign reuses its receipt. To repeat the computation alone, use the same Python environment with the prepared study and an empty output directory. Run `python PANEL/research-workspace/studies/experiment.py run/request.json OUTPUT/result.json` here and `python verify.py OUTPUT` after copying the original `run/request.json` into OUTPUT. To independently rescore the four saved reverse-transfer policies, run `python replay_reverse.py PANEL/research-workspace/studies/channels.npz`. This checks the individual vote probabilities against the saved class errors without solving any optimization problem.

The initial attempt stopped during refit 18 when the simplex solution violated the original constraints. The repaired runner checks feasibility and retries the identical program with stricter tolerances when needed. All 220 fits were rerun from the start. The original three-model planning record and prediction were retained. No partial measurements were reused.
