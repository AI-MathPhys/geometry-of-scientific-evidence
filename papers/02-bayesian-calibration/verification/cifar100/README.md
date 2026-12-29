# When does the choice of a question survive adaptive review?

[First study](round-1/freeze.json) · [Second study](round-2/freeze.json) · [20 refits](stability.json) · [Third study](round-3/freeze.json) · [Theory](../routing/README.md)

When human review is scarce, a question that works well on every case may be a poor choice for the cases that actually reach review. We tested this idea on 20 five-way classification tasks from the same archive. The largest gain came from deciding which predictions to review. Choosing the question jointly with that decision helped a smaller set of tasks that could sometimes be identified in advance.

In **20 exploratory refits at quarter review**, allowing the question to change reduced average worst-class error by 2.02 percentage points for flagged tasks and 0.14 points for the others. The flag identified a promising comparison. It could not ensure that average error stayed within the target. The strongest claim still needs a test on independent data.

## Half review gave little reason to change the question

[Generated Python](round-1/experiment.py) · [Task outcomes](round-1/rows.json) · [Independent calculation](paired.json) · [Panel](round-1/panel.json)

At half review, the two adaptive methods selected the same question on 15 of the 20 tasks. A diagnostic based on the development fit flagged fish and aquatic mammals. On fish, changing the question improved worst-class error by 3.14 points relative to the adaptive refit. On aquatic mammals it raised that error by 3.56 points. The two flags picked out large changes but failed to predict their direction. The interpretation in terms of sensitivity is retrospective.

We compared eight decision procedures at a fixed class prior. Entries are percentages averaged over the 20 tasks. Within a task, the worst error is the maximum over its five true classes. Positive differences in the next table favor A.

| Comparison | Average worst-class gain of A (pp) | Conditional 95% sensitivity range (pp) |
| --- | ---: | ---: |
| Joint selection with a fixed review rate (J) | +1.504 | [+0.853, +2.156] |
| Adaptive refit of a separately chosen question (AR) | −0.009 | [−0.660, +0.643] |

The mean-error constraint was binding in practice. The average error of A was 23.66%, compared with 22.22% for raw CLIP. Only five tasks kept the increase within one point. No task met that condition and improved on both J and AR by a point. These results cannot support a general accuracy or joint-selection advantage.

The [independent calculation](paired.py) integrates the stored policy over each recorded response. It reproduces 240 evaluation measurements and applies 10,000 paired bootstrap draws within each task and class. The common radius is the 95th percentile of the maximum absolute centered change in the two mean contrasts. We hold the task set, fitted policies and queue adjustment fixed. These descriptive ranges omit refitting uncertainty. The worst-class maximum can change identity across samples and can distort bootstrap coverage.

## At quarter review the choice mattered on a predictable subset

[Generated Python](round-2/experiment.py) · [Task outcomes](round-2/rows.json) · [Independent calculation](paired-2.json) · [Panel](round-2/panel.json)

The first panel raised a specific possibility. If there is enough budget to review nearly every ambiguous case, a policy can do well by reallocating reviews without changing the question. The next experiment compared quarter and half review under a common accuracy constraint. An internal split of the development images estimated how much training understated the change in average error. The fit tightened the one-point allowance by this estimate and a standard-error adjustment, clipping the allowance between zero and one point. The two rounds therefore differ in both budget and calibration. The half-review comparison within the second round isolates the change in budget.

The frozen rule flagged a task when the joint policy selected a different question from the separately optimal set, improved development worst-class error by at least one point against both rivals, and exceeded 1.5 times a within-class standard-error diagnostic against AR. It used only development records. We applied the rule to three selections in the original split. All values in the table are evaluation differences in percentage points. Positive gains favor joint design. A positive mean-error change is a cost.

| Task | Gain over AR at 25% | Gain over J at 25% | Gain over AR at 50% | Mean-error change at 25% |
| --- | ---: | ---: | ---: | ---: |
| Aquatic mammals | 1.81 | 4.39 | 0.00 | +0.11 |
| Fish | 3.10 | 11.16 | 1.15 | +0.38 |
| Medium mammals | 3.31 | 5.99 | 0.34 | +0.97 |
| Other 17 tasks, mean | 0.19 | 3.39 | −0.01 | +0.75 |
| All 20 tasks, mean | 0.57 | 3.95 | 0.07 | +0.71 |

Every flagged task cleared both one-point gain thresholds and stayed within the mean-error limit. One unflagged task, small mammals, also cleared all three conditions. The limit failed on six of the 20 tasks. The exploratory hypothesis that refitting the routing alone would always suffice failed its prespecified subgroup test. The average gain over AR still fell below one point.

An independent calculation reproduced all 180 evaluation metrics. Using the same conditional bootstrap as in the first study, the simultaneous sensitivity ranges were [−0.46, +1.61] points against AR and [+2.92, +4.99] against J. A separate family of six contrasts included the two gains within each stratum and the differences across strata. The flagged AR gain averaged 2.74 points with range [+0.18, +5.30]. The flagged minus unflagged contrast had range [−0.01, +5.11]. The apparent enrichment is uncertain even before accounting for refitting and adaptive reuse of this archive.

## How stable is the flag across training samples?

We [reran the frozen second program](resplit.py) with seeds 20270104 through 20270123, drawing 245 development and 245 evaluation images per class each time. We refit the calibration, all policies and the development flags from the beginning. The [records](resplit.json) and [summary](stability.json) count each task once per split. These are overlapping reuses of the same images. A sample size of 400 independent tests would be misleading.

| Subset | Task-split pairs | Gain over AR at 25% | Gain over J at 25% | Gain over AR at 50% | Passed all three conditions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Flagged | 43 | 2.02 | 6.84 | 0.91 | 24 |
| Other | 357 | 0.14 | 3.66 | 0.03 | 25 |
| All | 400 | 0.35 | 4.00 | 0.12 | 49 |

The rule flagged at least one task in 19 splits. In all 19 the average AR gain was higher in the flagged set. Only six splits flagged at least three tasks, the original minimum for the subgroup test. Fish and aquatic mammals supplied 23 of the 43 flags. The estimated benefit is concentrated in a few related problems. Thirteen flagged cases exceeded the mean-error limit. The rule can help prioritize further experiments, but would be unsafe to treat as a certificate of accuracy.

## Can the model choose a different question for each prediction?

[Research decision](round-3/selection.json) · [Frozen design](round-3/freeze.json) · [Python implementation](round-3/experiment.py) · [Outcomes](round-3/rows.json) · [Panel](round-3/panel.json)

The first two experiments fixed one question for an entire task. A third experiment let the machine prediction determine which binary question to ask. This conditional policy C could randomize over all 31 questions. Its strongest comparator L instead drew a question independently before seeing the prediction. L could then use both the question and the prediction to decide whether to spend a review. Both policies learned the final decisions. We included the best single question A and an adaptive refit AR on all questions tied for optimal performance under full review. This last comparator allows more ties than the earlier selection rule.

The [implementation criterion](../routing/lottery/README.md) identifies whether any conditional optimum can be implemented by the independent lottery. For each question take the largest probability of reviewing with it across the machine states. Sum those maxima, then minimize that sum over policies achieving optimal worst-class risk. A value above one forces a strict gap in the fitted problem, up to solver tolerances. The practical question is how much that gap matters on evaluation.

At 12.5% review, all 20 fitted problems admitted an optimal independent lottery. The program reused the same policy on ties, so the identical evaluation results at this budget follow mechanically. At 37.5%, 18 tasks crossed the threshold. These were the tasks selected by the predeclared two-budget comparison.

| Comparator at 37.5% review | Mean gain of C across 20 tasks (pp) | Mean gain of C on 18 crossing tasks (pp) |
| --- | ---: | ---: |
| Independent question lottery L | 0.42 | 0.46 |
| Single jointly selected question A | 0.81 | 0.90 |
| Adaptive refit AR | 0.92 | 1.03 |

Among the 18 crossing tasks, C improved on the lottery in 15 and lost in three. The average advantage missed the one-point requirement against both L and A. Five crossing tasks exceeded the one-point mean-error allowance at the larger budget. Only two met all three gain targets and the allowance at both budgets. The [experimental review](round-3/review.json) therefore rejected the practical prediction.

An [independent solver](lottery.py) eliminated the review-rate variables and recomputed the development optima from the original table with tighter solver tolerances. It reproduced all 20 classifications. Only two fitted problems at the higher budget showed gains over the lottery larger than a point. The [numerical results](lottery.json) include the bound obtained by mixing a conditional optimum with a policy that never requests review. At 37.5% the mean bound was 3.94 points, compared with a mean fitted gap of 0.32 points. The bound leaves appreciable slack. These are exploratory measurements on previously used images.

## Does a question designed for full access need to change?

[Frozen protocol](round-4/freeze.json) · [Program](round-4/experiment.py) · [Task outcomes](round-4/rows.json) · [Review](round-4/panel.json)

The strongest alternative can choose a different question for each prediction even when it expects to review every case. We allowed it to retain any mixture of questions tied for the best full-review worst-class error, then refit which cases to review and how to use the answers at the smaller budget. This comparator, CR, isolates the extra benefit of redesigning those questions for the budget. The fit gave both methods the same calibration data and error constraint.

At 75% review, choosing the question jointly with the budget reduced worst-class error by **0.14 percentage points** on average relative to CR. Eleven tasks improved and six deteriorated. The other three tied. At 37.5% review the mean difference was below 0.01 points. A simpler question asking whether the prediction was correct trailed by 9.45 points at the higher budget. That comparison would give a very different impression of the benefit of joint design.

The gain over the independent lottery grew to 0.86 points at 75% review. The gain over constant-rate conditional questions was 1.03 points. Six tasks exceeded the one-point allowance on average error. The prespecified practical claim failed, and a proposed explanation also fell short. Only two fitted tasks could attain full-review performance at a 75% budget with CR. The small gain cannot generally be explained by having already reached full-review performance.

The rank correlation between development regret and the observed advantage over CR was 0.52 at 75% and 0.10 at 37.5%. These are descriptions of the same 20 reused tasks. The [non-image tests](../domains/README.md) examine the distinction between changing the question and allocating purchases on separate archives.

## What the evidence leaves open

A [finite population construction](../routing/triangle.md) shows that the same fixed binary question can lose and regain optimality several times as the review budget increases. That construction allows every binary question of a three-symbol response and has a known population law. The image experiments compare a few budgets with estimated channels and noisy decisions. They leave open whether repeated crossings occur on a real task.

The [combined assessment](assessment.json) reviewed the stability checks and the theoretical construction. All nine assessments favored further exploration. The [ImageNet-16H transfer](../imagenet16h/README.md) found that the rule flagged no settings on an independent archive, leaving the predicted subgroup advantage unconfirmed. A further rival could fix the routing first and then select the best question for those routed cases.

## The experiment

We used the [CIFAR-100 binary archive](https://www.cs.toronto.edu/~kriz/cifar.html) and [CIFAR-100N annotations](https://github.com/UCSC-REAL/cifar-10-100n) from [Wei et al.](https://arxiv.org/abs/2110.12088). The machine is the frozen ViT-B/32 model used in the [CIFAR-10 study](../cifar/README.md). Within each known superclass, both methods know the five possible fine classes. CLIP selects the highest-scoring of their five text prompts. An archived human label maps to one of these five or to an outside category. Mapping it to a bit simulates communication of a previously recorded answer. It cannot establish how a person would answer a direct binary question.

All 50,000 clean labels matched across files. We excluded all 28 images involved in 14 exact duplicate pairs, then drew a balanced 490 unique images per fine class using seed 20270102. The first 245 per class went into development and the remaining 245 into evaluation. The 20 tasks within this archive share a classifier, data source and annotation process. They measure transfer of the research hypothesis to new images and labels within the CIFAR family. They do not constitute 20 independent domains.

Each task has 31 binary questions after exchanging bit labels and excluding the constant partition. The full method A selects the question, prediction-dependent review rate and decoders together. Review budgets are exact in expectation. At evaluation time the rate is rebalanced using only the frequency of machine predictions. Every fitted mixture has a development ceiling of raw CLIP macro error plus at most one point. No evaluation outcomes are used to enforce it.

The separately selected questions first optimize the paid branch by itself. Among tied paid optima, S takes the best fixed-half combination of standalone-optimal branches. AR refits both decoders and the review policy over the tied S questions. This paid-first restriction differs from the earlier CIFAR-10 variant that compared standalone-optimal mixtures across all questions. The controls also include raw CLIP, fixed-half refitting (R), adaptive refitting on J questions (AJ), and a full-response adaptive policy.

In the second study J uses a constant quarter-review rate. S still uses a fixed half-review mixture to select a common set of questions across budgets. All fitted parameters and evaluation rows replayed exactly before review. The first panel's feedback informed the second design. Later outcomes on the same images are exploratory.

## Reproduction

The [input manifest](inputs.json) records the data hashes and the ordered label sets. Download the binary archive as `cifar-100-binary.tar.gz` and the annotation file as `CIFAR-100_human.pt` into DATA. To use the stored predictions, copy `clip.csv` to an otherwise empty output directory. To regenerate predictions, use the [original CLIP environment and weights](../cifar/README.md) and leave that directory empty. WEIGHTS is the directory containing `ViT-B-32.pt`.

```sh
python prepare.py DATA WEIGHTS OUTPUT
python verify.py
python paired.py OUTPUT/study-data.json
python paired.py OUTPUT/study-data.json --round 2
python stability.py
python lottery.py OUTPUT/study-data.json
```

Use the [orchestrator checkout](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/714584315be1ceb27ec1e786f15f241694a430c9) on the Python import path and its [offline guest](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/main/docs/python-research.md) to run `python verify.py --table OUTPUT/study-data.json`. The verifier runs generated programs only inside the guest. The plain `verify.py` command checks saved hashes and arithmetic with the standard library. The independent lottery calculation requires NumPy and SciPy. Both the scientific interpretation and source code remain subject to review.

In that same environment, `python resplit.py OUTPUT/study-data.json --workers 2` prints the complete 20-split result. Compare the parsed JSON to `resplit.json`. The file paths in these commands are relative to this directory.
