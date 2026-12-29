# When does the choice of a question survive adaptive review?

[Design and frozen inputs](round-1/freeze.json) · [Generated Python](round-1/experiment.py) · [All task outcomes](round-1/rows.json) · [Independent calculation](paired.json) · [Decision panel](round-1/panel.json)

On CIFAR-100N, choosing which predictions to review reduced worst-class error by **1.50 percentage points** on average relative to fixed half review. Once the comparator could also target its reviews and refit both decision rules, changing the binary question yielded a mean difference of **−0.009 points**. The two adaptive methods selected the same question on 15 of the 20 tasks.

The average hides two unusually sensitive tasks. A diagnostic based on the development fit flagged fish and aquatic mammals. On fish, changing the question improved worst-class error by 3.14 points relative to the adaptive refit. On aquatic mammals it raised that error by 3.56 points. The two flags picked out large changes but failed to predict their direction. The interpretation in terms of sensitivity is retrospective.

## Round 1

We compared eight decision procedures at a fixed class prior. Entries are percentages averaged over the 20 tasks. Within a task, the worst error is the maximum over its five true classes. Positive differences in the next table favor A.

| Comparison | Average worst-class gain of A (pp) | Conditional 95% sensitivity range (pp) |
| --- | ---: | ---: |
| Joint selection with a fixed review rate (J) | +1.504 | [+0.853, +2.156] |
| Adaptive refit of a separately chosen question (AR) | −0.009 | [−0.660, +0.643] |

The mean-error constraint was binding in practice. The average error of A was 23.66%, compared with 22.22% for raw CLIP. Only five tasks kept the increase within one point. No task met that condition and improved on both J and AR by a point. These results cannot support a general accuracy or joint-selection advantage.

The [independent calculation](paired.py) integrates the stored policy over each recorded response. It reproduces 240 evaluation measurements and applies 10,000 paired bootstrap draws within each task and class. The common radius is the 95th percentile of the maximum absolute centered change in the two mean contrasts. We hold the task set, fitted policies and queue adjustment fixed. These descriptive ranges omit refitting uncertainty. The worst-class maximum can change identity across samples and can distort bootstrap coverage.

## The experiment

We used the [CIFAR-100 binary archive](https://www.cs.toronto.edu/~kriz/cifar.html) and [CIFAR-100N annotations](https://github.com/UCSC-REAL/cifar-10-100n) from [Wei et al.](https://arxiv.org/abs/2110.12088). The machine is the frozen ViT-B/32 model used in the [CIFAR-10 study](../cifar/README.md). Within each known superclass, both methods know the five possible fine classes. CLIP selects the highest-scoring of their five text prompts. An archived human label maps to one of these five or to an outside category. Mapping it to a bit simulates communication of a previously recorded answer. It cannot establish how a person would answer a direct binary question.

All 50,000 clean labels matched across files. We excluded all 28 images involved in 14 exact duplicate pairs, then drew a balanced 490 unique images per fine class using seed 20270102. The first 245 per class went into development and the remaining 245 into evaluation. The 20 tasks within this archive share a classifier, data source and annotation process. They measure transfer of the research hypothesis to new images and labels within the CIFAR family. They do not constitute 20 independent domains.

Each task has 31 binary questions after exchanging bit labels and excluding the constant partition. The full method A selects the question, prediction-dependent review rate and decoders together. The review budget is one half in expectation. At evaluation time the rate is rebalanced using only the frequency of machine predictions. Every fitted mixture has a development ceiling of raw CLIP macro error plus one point. No evaluation outcomes are used to enforce it.

The separately selected questions first optimize the paid branch by itself. Among tied paid optima, S takes the best fixed-half combination of standalone-optimal branches. AR refits both decoders and the review policy over the tied S questions. This paid-first restriction differs from the earlier CIFAR-10 variant that compared standalone-optimal mixtures across all questions. The controls also include raw CLIP, fixed-half refitting (R), adaptive refitting on J questions (AJ), and a full-response adaptive policy.

The forecast used only development quantities. It required A to beat AR and J by at least one point and the AR gap to exceed a within-class standard-error diagnostic. Those are selection statistics. They provide no independent confidence guarantee. All fitted parameters and evaluation rows replayed exactly before review.

## Reproduction

The [input manifest](inputs.json) records the data hashes and the ordered label sets. Download the binary archive as `cifar-100-binary.tar.gz` and the annotation file as `CIFAR-100_human.pt` into DATA. To use the stored predictions, copy `clip.csv` to an otherwise empty output directory. To regenerate predictions, use the [original CLIP environment and weights](../cifar/README.md) and leave that directory empty. WEIGHTS is the directory containing `ViT-B-32.pt`.

```sh
python prepare.py DATA WEIGHTS OUTPUT
python verify.py
python paired.py OUTPUT/study-data.json
```

Use the [orchestrator checkout](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/8c2490141caed02dd8db6cc3f21098ff8fb403bf) on the Python import path and its [offline guest](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/main/docs/python-research.md) to run `python verify.py --table OUTPUT/study-data.json`. The verifier runs generated programs only inside the guest. The plain `verify.py` command checks saved hashes and arithmetic with the standard library. Both the scientific interpretation and source code remain subject to review.
