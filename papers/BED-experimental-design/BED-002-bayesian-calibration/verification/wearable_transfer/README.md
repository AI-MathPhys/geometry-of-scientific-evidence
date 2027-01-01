# Frozen wearable acquisition study

## Question

Does coordinating assisted and unassisted decisions reduce the number of one-bit requests needed to recognize an activity on an unseen person? The study compares this effect with simply reusing a question that is within one percentage point of optimal at full review. A request represents one bit sent by a remote sensing node. This is retrospective simulation. The data contain no direct cost, latency or energy measurement.

## Reproduction

Use [UCI Daily and Sports Activities](https://archive.ics.uci.edu/dataset/256/daily+and+sports+activities) by Barshan and Altun. Download the [source archive](https://archive.ics.uci.edu/static/public/256/daily+and+sports+activities.zip). From this directory run `python -I -B prepare.py activities.zip` to verify and reproduce `tables.json`, then `python -I -B replay.py` to reproduce all matched scores. The environment uses NumPy 2.4.3 and SciPy 1.17.1. Set one numerical thread. No random fitting step is used.

## Task and split

The task covers sitting, standing, ascending stairs, descending stairs and walking outdoors (A1, A2, A5, A6 and A9). These comprise basic upright locomotion and stationary postures. Use every one of the 60 five-second segments per activity and participant. Verify the 125 by 45 shape, finite values, count and absence of identical segments between people. Loop over all eight participants. Each outer test participant is absent from all fitting. Within the seven development subjects use leave-one-person-out predictions to calibrate policy probabilities. Estimate each test predictor on all seven development people. Shared training subjects and serial dependence preclude treating the folds or windows as independent repetitions.

A free classifier observes the mean, spread, range and average absolute first difference of torso acceleration magnitude. The remote classifier observes the mean, spread and average absolute first difference of acceleration and angular velocity on all four limbs. Both use Euclidean 15-nearest-neighbour classification with training-only feature standardization and deterministic ties. The question partitions the remote prediction into two sets. Enumerate all 15 distinct nontrivial partitions up to complementation. This is a restricted measurement menu with informative observations and noisy responses. The theoretical worst-case ratio is outside the scope of this test.

## Prespecified endpoint

Fix the same 75 percent minimum class accuracy across participants and methods. Use purchase probabilities from zero to one in steps of 0.1. The operational policy selects the cheapest development point reaching the target, defaulting to full review if none qualifies. Select policies before examining test outcomes. Development macro accuracy must be at least the raw free accuracy. On the held-out participant permit at most one percentage point of macro accuracy loss relative to the raw free rule. Score randomized policies by their expected classwise accuracies. No test labels set any parameter.

The primary loss equals the selected review fraction if both target and safeguard hold and one otherwise. The primary contrast requires a reduction exceeding five percentage points over separate design. A failure costs the full budget under this convention, even when full purchase cannot attain the target. This loss is not an estimate of actual purchases. Report failures, actual spend, worst-class accuracy and guard breaches separately. Claim a practical saving only if joint has no extra failures and uses less review among paired successes. Report the number of paired successes. A missing denominator precludes a ratio.

As a descriptive secondary analysis report the cheapest member of the frozen grid meeting both conditions on each test participant, with the same loss convention and an explicit failure indicator. This retrospective envelope uses test outcomes to summarize feasibility and cannot be deployed without knowing them. No best test point is fed back into fitting.

## Comparators

Use the same rows, features, tolerances, budgets, macro guard and output rules in each arm. Joint optimizes the two decoders with a common purchase coin. Separate restricts each to its standalone minimax face with favorable tie handling, and requires the branch macro safeguards separately. Near refits both decoders on questions within one point of full optimum. Adaptive and adaptive_near additionally permit prediction-dependent spending at the same mean rate. They rebalance rates using only unlabeled test prediction frequencies. Unsupported branches fall back to the free prediction. All programs maximize minimum class accuracy. Solver ties favor full-optimal masks, then near-optimal masks, then numeric order. This design isolates decision coordination from changing the binary question. It does not establish a population guarantee. Retain an unfavorable comparison, flag failed safeguards, and limit claims to the conditions actually tested.
