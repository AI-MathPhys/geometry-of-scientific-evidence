# Independent transfer to ImageNet-16H

[Design fixed before scoring](https://github.com/AI-MathPhys/bayesian-experimental-design/blob/2cee504/papers/02-bayesian-calibration/verification/imagenet16h/transfer.json) · [Data preparation](prepare.py) · [Original frozen policy](../cifar100/round-2/experiment.py) · [Confidence-aware policy](experiment.py)

## The question

On CIFAR-100N a diagnostic identified some tasks where a different question paid off at quarter review. It used only development data, but several design decisions followed earlier experiments on the same archive. We therefore fixed the rule, thresholds and program before transferring to another archive. The aim was to learn whether the rule could identify a practically useful advantage over an adaptive comparator, including when confidence scores were available.

## Data and split

We use the [Steyvers et al. archive](https://osf.io/2ntrf/) described in [Bayesian modeling of human–AI complementarity](https://doi.org/10.1073/pnas.2111547119). The [authors' code repository](https://github.com/GavinKerrigan/conf_matrix_and_calibration) links to this collection. Only the [human classification file](https://osf.io/download/k2syr/) and [baseline classifier scores](https://osf.io/download/up8dj/) are needed. The input checksums match the public archive. No participant identifiers are published.

We formed three disjoint tasks with five categories each. The animal task contains bear, bird, cat, dog and elephant. The vehicle task contains airplane, bicycle, boat, car and truck. The object task uses bottle, chair, clock, keyboard and knife. We omitted oven to preserve the five-action program. The machine gets the known category set. Its score vector is renormalized over those five categories. A recorded 16-way human response maps to the selected five labels or an outside category. A binary question partitions those six possible outcomes. No human was asked the derived binary question directly.

Each retained class has 75 source images. We randomly assigned 37 to development and 38 to evaluation, keeping all ratings, noise variants and model predictions for a source on the same side. The seed was 20270124. The source archive provides six or seven responses per image at each phase noise level. We sampled one recorded judgment for development, matching the training protocol used in CIFAR-100N. For evaluation we sampled six records without replacement and averaged over these responses so that each image receives the same weight. Human draws were shared across classifiers.

The five baseline models are AlexNet, DenseNet161, GoogLeNet, ResNet152 and VGG19. The phase noise settings are 80, 95, 110 and 125. This gives 60 settings built from the same 1,125 images. We make no independence assumption across classifiers, noise levels or repeated ratings. There are only three disjoint groups of source classes.

## What remains fixed

The [exact CIFAR program](../cifar100/round-2/experiment.py) uses seed 2099872129. The joint policy A chooses the question, the probability of review for each machine prediction and both terminal decisions. AR can refit its probabilities and decisions on questions selected separately. J chooses its question and decisions jointly with a constant review probability. All three have the same expected review budget. Development calibration tightens the permitted increase in mean error from one percentage point to a value between zero and one point. Deployment rates use only unlabeled prediction frequencies.

At quarter review, the rule flags a setting only when A selects a question outside the separately optimal set, the fitted gain in worst-class error reaches one point against both AR and J, and the gain over AR reaches at least 1.5 times the largest within-class standard error of the paired estimated loss difference. These conditions use only the development split. We retain the paired half-review comparison for the original policies.

## Confidence stress test

We augment the predicted category with one bit indicating whether the gap between the two largest model probabilities exceeds that setting's development median. All policies receive the resulting ten-state signal. Both the decision to request review and the decoding rules may depend on it, except that J always reviews at a fixed rate. A and J each consider all 31 nonconstant questions up to complementation. AR can use any fully paid optimum within the numerical tolerance, including questions discarded by the original separate tie rule. This change deliberately strengthens the comparison. It means a difference between the two experiments cannot be attributed solely to confidence.

We retain the original development flags and calibrated error allowances. No confidence-specific rule can reselect promising settings. The [frozen specification](transfer.json) gives the optimization problems, tolerances, fallback decisions and rebalancing procedure.

## Decision rule

At least three settings must be flagged. In those settings the average worst-class error reduction for A must reach one percentage point against both AR and J. The gain over AR must exceed the corresponding gain on unflagged settings. Every flagged setting must stay within one point of the raw model's mean error. Both comparisons must pass. The rule is descriptive. It gives no independent significance guarantee.

## Reproduction

Use the [orchestrator's guest runtime](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/6594b02/docs/python-research.md) with the checkout on the Python import path. Save the two input files as HUMAN.csv and MODEL.csv. From this directory run

```sh
python prepare.py HUMAN.csv MODEL.csv WORK
python replay.py WORK
python summarize.py
python more_votes.py HUMAN.csv MODEL.csv WORK
```

The first command writes local numeric tables and fitted state into WORK. The second runs both generated modules in disposable offline guests and checks the fitted states and evaluation records. The third checks the summary from stored outcomes using the Python standard library. The last command prints the separate post hoc check using six development responses and image-level standard errors. It holds the calibrated allowances fixed to avoid splitting responses to the same image between calibration subsets. The file [map.json](map.json) associates each setting with its model, categories, noise level and development confidence threshold.

Preparation used NumPy 2.4.3 on the host. The runtime uses NumPy 2.2.5 and SciPy 1.14.1 inside the guest. The [base lock](base-lock.json) identifies the local files regenerated by preparation. The [second lock](freeze.json) binds the confidence experiment to its source, audit, data, fitted state and runtime. The 60 confidence scores in [rows.json](rows.json) are aggregate setting records.
