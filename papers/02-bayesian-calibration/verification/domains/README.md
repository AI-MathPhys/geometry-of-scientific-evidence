# What should a single measurement reveal?

A device can ask for one extra bit on a fraction of decisions. Is it worth changing the question when that fraction falls? Across three archived applications, asking the best **single threshold question** for full access and then refitting the purchase and decision rules produced exactly the same policies as jointly optimizing the threshold and both rules. Where performance improved, it was the allocation of purchases that helped.

## Three ways to test the same decision

A monitoring station can [request a second sensor reading](air/README.md) to estimate a concentration band. A phone can [query a gyroscope](wearable/README.md) to distinguish walking from climbing or descending stairs. An energy forecaster can [ask about the last completed hour](electricity/README.md) before predicting the next hour's demand band. Each answer tells the decision maker whether a five-level score exceeds a cutoff. Only the free prediction can determine whether to request an answer.

The two forecasting and monitoring splits move forward in time. The wearable test uses people excluded from both model training and policy fitting. The evaluation sets contain 3,252 air monitoring hours, 7,468 electricity forecasts and 1,387 overlapping movement windows from nine people. All measurements come from the linked UCI archives. We model the charge for a bit. We have no observations of the energy cost of requesting it or of the outcome of a deployment.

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

## Reproduction

Use Python with NumPy and the [orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/5f9b85790efa5b9c83266345e948a76b43fdbe5c) on the Python import path. From this directory the following commands prepare the three split tables in a fresh workspace and check the saved records.

```sh
python prepare_all.py WORKSPACE
python verify.py WORKSPACE/applications
```

The first command uses the shared download ledger and verifies the archive and table hashes. It also writes the [application registry](application-branches.json) for the orchestrator. The second independently recomputes shared-threshold evaluation errors, budget checks and block intervals from the fitted decoders. Without arguments it checks the saved receipts alone. The generated programs are for the offline guest only. The program, development fits and evaluation scores are stored separately so readers can inspect the calculation without running generated code.
