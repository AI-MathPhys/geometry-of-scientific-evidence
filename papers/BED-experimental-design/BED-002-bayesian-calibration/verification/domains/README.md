# What should a single measurement reveal?

A device can ask for one extra bit on a fraction of decisions. Is it worth changing the question when that fraction falls? Across three archived applications, asking the best **single threshold question** for full access and then refitting the purchase and decision rules produced exactly the same policies as jointly optimizing the threshold and both rules. Where performance improved, it was the allocation of purchases that helped.

## Three ways to test the same decision

A monitoring station can [request a second sensor reading](air/README.md) to estimate a concentration band. A phone can [query a gyroscope](wearable/README.md) to distinguish walking from climbing or descending stairs. An energy forecaster can [ask about the last completed hour](electricity/README.md) before predicting the next hour's demand band. Each answer tells the decision maker whether a five-level score exceeds a cutoff. Only the free prediction can determine whether to request an answer.

The two forecasting and monitoring splits move forward in time. The wearable test uses people excluded from both model training and policy fitting. The evaluation sets contain 3,252 air monitoring hours, 7,468 electricity forecasts and 1,387 overlapping movement windows from nine people. All measurements come from the linked UCI archives. We model the charge for a bit. We have no observations of the energy cost of requesting it or of the outcome of a deployment.

Two further studies probe the same distinction. A [continuous budget comparison](electricity/round-5/README.md) tests whether redesigning a meter query can save access when underestimating load costs more. Three [exploratory screens](screens/README.md) expand the measurement menu to valve diagnosis, heterogeneous air sensors and next-hour traffic volume.

## When routing helps

The [common protocol](shared/design.json) minimized the largest of the three class errors at a fixed expected purchase rate. It constrained overall error on development data to at most one percentage point above the free prediction. Overall error uses the observed class frequencies. The constraint need not survive a change in population. During evaluation, each policy adjusted its purchase probabilities to the target rate using only the frequencies of the free predictions in the entire evaluation batch. This comparison requires batch access and does not establish online forecasting performance.

The joint policy **A** chose one threshold, when to ask and how to decide with and without the answer. **AR** first restricted the threshold to the best choices at full access and then optimized the other decisions for the smaller budget. **J** chose the best threshold and decoders while asking at a uniform rate. All three fitted the same threshold in each comparison. A and AR also matched on every saved probability, so no statistical test of their zero difference is warranted.

| Application | Purchase rate | Threshold index | Gain over AR | Gain over J (95% range) | Overall error change from free |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Air monitoring](shared/air.json) | 25% | 3 | 0 | −1.31 [−2.03, −0.57] | +1.21 |
| | 50% | 3 | 0 | +1.12 [+0.78, +1.48] | +0.66 |
| [Household demand](shared/electricity.json) | 25% | 3 | 0 | +0.79 [+0.62, +1.34] | −1.62 |
| | 50% | 3 | 0 | +1.26 [+0.94, +2.17] | −3.13 |
| [Activity recognition](shared/wearable.json) | 25% | 4 | 0 | +0.54 [+0.10, +2.00] | +0.03 |
| | 50% | 4 | 0 | +0.45 [−0.23, +1.86] | −0.33 |

All differences are percentage points. Positive gains mean lower worst-class error for A. Positive overall error changes are costs. The quarter-budget prediction required at least a one-point gain against both baselines while keeping the overall increase within one point in at least two applications. **None passed.** The air result also shows how allocating queries can backfire after a seasonal shift.

The intervals are descriptive percentile ranges from 4,000 paired bootstrap draws per domain with policies held fixed and purchase rates adjusted per draw. Each draw resamples whole people or calendar weeks. Dependence across weeks, uncertainty from refitting and selection across applications remain outside these ranges. The shared threshold menu and three-class reduction limit how far the result can generalize.

[Implementation](shared/experiment.py) · [Audit](shared/audit.json) · [Astra, Neon and Fable assessments](shared/reviews.json)

## Can a different threshold for each prediction help?

The [follow-up](conditional/design.json) let the policy choose a distribution over thresholds after seeing the free prediction. In the air archive, a low reading from the first sensor can make a different cutoff on the second sensor useful than a high reading would. The issue is whether that flexibility must be optimized specifically for the smaller budget.

We compared the conditional policy **C** with three alternatives. **CR** allows every conditional question distribution tied for best full-access worst-class error and refits the remaining decisions at the smaller budget. **L** draws a threshold independently of the free prediction, then uses both the threshold and the prediction to decide whether to buy the answer. **A** is the best single threshold. Its six worst-class errors agreed with the first implementation to numerical precision. Each row reports the reduction in worst-class error from choosing C, in percentage points. The last column reports the cost in overall error against the free prediction.

| Application | Purchase rate | Gain over CR | Gain over L | Gain over A | Overall error change |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Air monitoring](conditional/air.json) | 25% | +1.57 | 0.00 | +1.57 | +1.21 |
| | 50% | +0.39 | +0.25 | +1.74 | +0.25 |
| [Household demand](conditional/electricity.json) | 25% | 0.00 | 0.00 | −0.07 | −1.73 |
| | 50% | 0.00 | 0.00 | −0.15 | −3.36 |
| [Activity recognition](conditional/wearable.json) | 25% | <0.01 | 0.00 | <0.01 | −0.07 |
| | 50% | +0.16 | −0.05 | +0.39 | −0.40 |

Air monitoring gave the largest improvement over a single threshold. At half access the gain of 1.74 points had a paired week-block range of 0.88 to 2.32. The improvement shrank to 0.39 points against CR (0.16 to 0.60) and 0.25 points against L (0.02 to 0.35). At quarter access the overall error exceeded the one-point allowance. **No archive met the half-access prediction of a one-point gain against every rival.** The distinction between a useful question and a useful budget-specific redesign matters here.

Several ties follow directly from the protocol. When a rival matched both development objectives within tolerance, C used its policy. This happened with CR at both budgets for demand and with L at quarter access for air and activity. Ties under that rule provide no independent test of population equality. Other tied solutions can have different capacities for extra purchases when the prediction frequencies shift. The same evaluation records informed the choice of follow-up, so the evidence remains exploratory. The paired ranges were computed after scoring and were unavailable to the initial reviewers.

[Implementation](conditional/experiment.py) · [Audit](conditional/audit.json) · [Independent model assessments](conditional/reviews.json)

## Reproduction

Use Python with NumPy and the [orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/5f9b85790efa5b9c83266345e948a76b43fdbe5c) on the Python import path. From this directory the following commands prepare the three split tables in a fresh workspace and check the saved records.

```sh
python prepare_all.py WORKSPACE
python verify.py WORKSPACE/applications
```

The first command uses the shared download ledger and verifies the archive and table hashes. It also writes the [application registry](application-branches.json) for the orchestrator. The second independently recomputes evaluation errors, budget checks and block intervals from the fitted decoders of both experiments. Without arguments it checks the saved receipts alone. To repeat the fits with the installed offline guest, append `--guest` to the second command. The program, development fits and evaluation scores are stored separately so readers can inspect the calculation without running generated code.
