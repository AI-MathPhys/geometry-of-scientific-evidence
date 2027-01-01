# A development flag failed to transfer to ImageNet-16H

[Protocol and reproduction](protocol.md) · [Pre-scoring specification](https://github.com/AI-MathPhys/bayesian-experimental-design/blob/2cee504/papers/02-bayesian-calibration/verification/imagenet16h/transfer.json) · [Results](summary.json) · [Independent model reviews](assessment.json)

The [CIFAR-100N study](../cifar100/README.md) suggested that changing the binary question could improve classification on tasks identified in advance. We tested the same diagnostic on [ImageNet-16H](https://osf.io/2ntrf/), an independent collection of archived human judgments and model predictions. **The rule flagged zero of 60 settings.** Three were required to assess the prediction. This leaves the proposed subgroup advantage unconfirmed. It also reveals a practical limitation for anyone trying to use the rule with small development sets.

## What the comparison isolates

Imagine having enough capacity to send one in four images for review. We can choose a question and decide which images to send at the same time (A). A simpler policy can choose a question for use under full review, keep it fixed and then optimize where to spend the smaller budget (AR). Both policies can learn how to interpret each answer. A third comparator optimizes the question and decisions but reviews a quarter of cases at random (J).

We first used only the predicted class as the machine signal. We then gave all policies a confidence indicator as well. The confidence experiment also allowed AR to choose among every tied fully paid question. Each entry below averages over three five-way tasks, five classifiers and four noise levels. Positive gains mean lower worst-class error for A. The final column counts settings where A increased mean error over raw predictions by at most one point.

| Information available | Gain over adaptive refit AR (pp) | Gain over constant review J (pp) | Mean-error change (pp) | Within limit |
| --- | ---: | ---: | ---: | ---: |
| [Predicted class](base-rows.json) | +0.13 | +1.66 | +0.47 | 33/60 |
| [Class and confidence](rows.json) | +0.35 | +2.67 | −1.87 | 47/60 |

The difference against random review was several times larger than the difference against adaptive refitting. The results give a reason to target review carefully. They provide little evidence for a broad gain from changing the question after routing and decoding are already optimized. The class-only gain over AR at half review was 0.24 points. Thus the larger gain at the scarcer budget seen on selected CIFAR tasks did not recur on average here.

Eight settings in the confidence experiment and three in the class-only experiment met both one-point gain thresholds and the mean-error constraint on evaluation. We cannot identify these settings prospectively with the frozen rule. Picking them after seeing the outcome would change the question.

## Why did the rule select nothing?

We independently [recomputed the fitted decisions](diagnose.py) and reconstructed the [development statistics](diagnostics.json). Ten settings improved on both rivals by at least one point on development. Among them, the largest ratio of the AR gain to the diagnostic standard error was 0.79. The required ratio was 1.5. Each class had 37 development images, compared with 245 in the CIFAR study. This limits precision, although the archives differ in several other ways too.

In a **post hoc, development-only check**, we used [six recorded answers per image](more_votes.py) instead of one. We kept the original error allowances, seed, underlying images and thresholds. We averaged loss differences within an image before computing standard errors, so the number of independent source images could not increase. Seven settings met the two fitted gain criteria. [One passed the uncertainty criterion](more-votes.json), the animal task with DenseNet161 at phase noise 110. This still misses the required three. No evaluation decision was changed on the basis of this check.

## Research decision

Astra, Neon and Fable each assessed novelty, theory and empirical support after the external comparison. All nine [assessments](assessment.json) recommended continued exploration. The six-response diagnostic followed those assessments. Multiple noise levels and classifiers reuse the same 1,125 source images. Only three collections of classes are disjoint. These averages describe the tested settings and carry no claim of independent statistical significance.

The [population result](../routing/triangle.md) gives a more specific direction. When the budget changes, the preferred question can change repeatedly, even with only three response values. A stronger test would predict a range of useful budgets from development data and evaluate those ranges using a larger independent archive. That would test whether the theory can locate an advantage before the outcomes are known. The present evidence warrants keeping this analysis separate from the candidate manuscript.
