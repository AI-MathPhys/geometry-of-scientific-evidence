# Does a different bit change the decision?

[Protocol](protocol.md) · [Frozen inputs and rules](run/freeze.json) · [Development](run/development.json) · [Held out](run/heldout.json) · [Replication](run/audit.json) · [Transfer protocol](transfer.md)

## What was fixed

The first test used the 10,000 original CIFAR-10 test images with CIFAR-10H responses. We ran the classifier once on all images. Predictions have no fitted parameters from this study. An image carries one prediction, a clean class and a distribution over recorded answers. Its loss is the expected error of a randomized policy, integrating exactly over that histogram and the intervention coin. Images are the paired units. Human votes and repeated uses of a policy are not independent trials.

The [development grid](run/grid.csv) contains the standalone paid accuracy and both mixture optima for every question. Higher values are better in this file. Each mask is a subset of CIFAR classes in release order, with airplane at the low bit and truck always outside. The probabilities in [decoders.json](run/decoders.json) are indexed first by observation, then by action. On the assisted branch the observation index is twice the predicted class plus the bit. For the full report it is ten times the prediction plus the recorded human class.

- **J** chooses the question and both decision rules together.
- **S** optimizes each branch on its own, then optimizes the mixture over every tied optimum and question.
- **R** chooses the best joint refit across all separately optimal questions. A gain over R isolates a difference in question choice under this fitting procedure.
- **Raw**, **free** and **full** retain the original machine prediction, optimize the unassisted decision rule and optimize the joint policy using a complete human response on reviewed images, respectively.

The fitting program saved the analysis source, data and policy digests before the held-out invocation. The [lock](run/freeze.json) is a local record, without a third-party timestamp. The two primary comparisons share one simultaneous confidence procedure. Neither cleared the required threshold. The local four-question analysis and development resampling were proposed after seeing the outcome and are exploratory.

Run `python verify.py` for a lightweight integrity and arithmetic check with the standard library. The recorded CSV digests include the original CRLF bytes. The source and other evidence files use LF. Do not apply line-ending conversion to the frozen files.

## Reproduction

Use Python 3.13, NumPy 2.4.3 and SciPy 1.17.1. The original GPU pass used PyTorch 2.8.0+cu128, torchvision 0.23.0+cu128, Pillow 12.1.1, ftfy 6.3.1, regex, tqdm, wcwidth and [OpenAI CLIP at a1d0717](https://github.com/openai/CLIP/tree/a1d071733d7111c9c014f024669f959182114e33). For that CLIP revision use setuptools below 81 and install CLIP without build isolation. The analysis can use the two saved prediction vectors without PyTorch. There is one integer prediction per image in binary archive order.

Place these public sources in a directory called `data`. The scripts verify pinned SHA-256 digests. Neither the images, individual votes nor model weights are included.

| File | Source and scope |
| --- | --- |
| `cifar-10-binary.tar.gz` | [CIFAR-10 binary archive](https://www.cs.toronto.edu/~kriz/cifar.html) with the official test batch and five training batches |
| `cifar10h-probs.npy`, `cifar10h-counts.npy` | [CIFAR-10H data](https://github.com/jcpeterson/cifar-10h/tree/master/data) for the test images, described by [Peterson et al.](https://arxiv.org/abs/1908.07086) |
| `ViT-B-32.pt` | [OpenAI CLIP weights](https://openaipublic.azureedge.net/clip/models/40d365715913c9da98579312b702a82c18be219cc2a73407c4526f58eba950af/ViT-B-32.pt) for [Radford et al.](https://proceedings.mlr.press/v139/radford21a.html), needed only for inference |
| `CIFAR-10_human.pt` | [CIFAR-10N data](https://github.com/UCSC-REAL/cifar-10-100n/tree/main/data) for the training images, described by [Wei et al.](https://arxiv.org/abs/2110.12088) |

Run these commands from this directory, with a fresh destination. The reference results under `run` and `transfer` should remain unchanged.

```sh
python predict.py data replay
python analysis.py fit data replay
python analysis.py evaluate data replay
python check.py data replay
python stability.py data replay
python predict_transfer.py data replay_n
python transfer.py data run replay_n
```

To skip inference, make the two destination directories and copy `run/clip.csv` to `replay/clip.csv` and `transfer/clip.csv` to `replay_n/clip.csv`. The transfer script requires the original frozen policies under `run`. Numerical differences in other LAPACK, HiGHS or GPU builds can change ties or file digests. Compare objectives and selected masks before interpreting scores. For an independent evaluation of a fresh fit use its own lock. Do not edit the original lock.

## Checks and interpretation

The primary linear program uses a single probability vector for each tagged observation. It checks stochastic rows, feasibility, dual feasibility and agreement of primal and dual objectives. The independent Neon implementation uses two blocks and a different observation order. Both use SciPy HiGHS. Across 1,533 objective comparisons the maximum discrepancy was below 3e-13. Evaluation of the independently fitted rules agreed within 2e-12 in each class. They share the same inputs and numerical library.

The archived human response is a noisy ten-class answer. Its coarsening need not predict behavior under a direct yes-or-no question. The objective is maximum class error, which can trade away substantial average accuracy. The experiment measures a classification extension with a class-informative free channel. The proof about indistinguishable states and freely chosen noiseless answers does not bound its empirical gain. The analysis assumes a representative sample within classes and conditions on the recorded annotator histograms. It cannot establish prospective effects, absence of classifier pretraining overlap, or robustness across application domains.

## Transfer and stress tests

The [CIFAR-10N result](transfer/results.json) applies the fitted rules unchanged on the five original training batches. Both primary intervals exclude zero. The more conservative paired-only sensitivity analysis for the refit includes zero. The transfer plan was written before scoring. Its hash was saved at scoring and there is no independently timestamped registration. This cohort differs from CIFAR-10H in both image sample and annotation process.

The [pixel check](transfer/overlap.json) found no exact repeats across or within the two archives. It does not detect near duplicates. The [development sensitivity checks](run/stability.json) repeat the complete optimization at five review rates and on 24 stratified bootstrap samples. Their width calculations are diagnostics. They do not change the analysis of the original holdout.

Run `python overlap.py data run transfer` to check pixel identities and `python cap.py data run transfer` for the exploratory development mean-error constraint. [Results and interpretation](../../review/mixed.md) use the same two image cohorts. No second independent evaluation is implied.

## Prediction-dependent review

The [multi-split study](adaptive/README.md) refits the question and both decision rules with an expected half-review budget and a development mean-error ceiling. Targeting reviews helped within each source. A separately selected question captured most of that benefit after adaptive refitting. The mean-error constraint failed under transfer.
