# Can a review budget transfer to a new participant?

The joint rule requested the extra bit less often on all eight held-out participants. It also missed the deployment criterion on every participant. **This study does not establish a purchase saving at matched quality.**

## What the comparison measured

We used 2,400 five-second segments across five activities from [Daily and Sports Activities](https://archive.ics.uci.edu/dataset/256/daily+and+sports+activities). Each of eight participants served once as the unseen test person. The free prediction used a torso sensor. A request returned one bit about a classifier's prediction from limb sensors.

Using only the seven development participants, each method chose the least expensive grid point reaching 75% accuracy in every activity, with no loss of macro accuracy relative to the free predictor. The fallback was full review. On the test person we allowed one percentage point of macro accuracy loss. The primary loss was the chosen request probability on success and one on failure. Consequently the loss measures target attainment and cost together. The request column gives the actual policy probability separately.

| Policy | Mean requests | Mean worst-class accuracy | Passes | Macro guard violations | Loss |
|---|---:|---:|---:|---:|---:|
| Joint | 56.25% | 45.33% | 0/8 | 1/8 | 1.000 |
| Separate | 75.00% | 43.17% | 1/8 | 1/8 | 0.975 |
| Near-optimal question, refitted | 56.25% | 45.33% | 0/8 | 1/8 | 1.000 |
| Adaptive | 37.50% | 36.51% | 0/8 | 1/8 | 1.000 |
| Adaptive, near-optimal question | 37.50% | 36.51% | 0/8 | 1/8 | 1.000 |

The prespecified contrast was separate loss minus joint loss, with a required improvement above 0.05. We observed **−0.025** across zero wins, one loss and seven ties. No participant passed with both policies, so a matched-success cost ratio is undefined.

## What failed to transfer

The distinction between selecting a budget and having a feasible policy matters. On participant 2, the joint rule selected 60% review and attained 71.57% worst-class accuracy. Separate design selected 80% and attained 77.17%. Looking back across the frozen grid, the joint rule could have passed at 70% on this participant. Choosing that point would have required information unavailable at deployment. For the other seven participants neither method passed anywhere on its frozen grid. A different budget selector alone could not have rescued those comparisons on this grid.

Refitting a question within one percentage point of full-access optimality reproduced the joint deployment metrics on every fold. The same agreement held for adaptive spending. We found no additional deployment benefit from searching beyond that menu here. The folds share training people, and recordings within a person are dependent. These results are descriptive. The finite noiseless theorem permits more questions and imposes no macro guard, so this transfer study cannot establish or invalidate its worst-case bound.

## Audit trail

See the [protocol and reproduction instructions](README.md), [deployment results](deployment.csv) and [frozen grid](curves.csv). The orchestrator completed all 56 participant-by-metric jobs. Seven first-participant replays matched exactly. A separate replay verified all 40 policy deployments and 440 grid points. The replays check reproducibility and add no participants.
