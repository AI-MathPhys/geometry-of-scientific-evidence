# What changed after the three-model review

[Current paper](../paper/main.pdf) · [Verification](../verification/cifar/README.md) · [Recorded model reports](mixed.json) · [Earlier review](report.md)

**Keep the project in research.** The revised paper has a sharp bound on absolute savings and evidence that the choice of question matters on a second image cohort. It has no unanimous oral recommendation. No decision here represents a venue or a human reviewer.

## How the review ran

The ML profile used [Paper Writer Orchestrator c4c8eb6](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/c4c8eb6f3424c70cd92d2454b628b714937c607c). The signed-in providers were GPT-6.3 Astra, Gemini 4 Neon and Claude Fable 5.2 at high effort, with Astra at extra high for mathematical work. These are the model identifiers requested through the CLIs. They do not independently attest to server-side versions. Separate sessions worked from the same materials. Drafting and review used overlapping model families.

Live intake reopened the main question. All three families planned the study. The host ran CLIP and the primary analysis locally, and Neon supplied an independently written LP implementation. Two fresh writing sessions contributed draft language. We used the existing graphical abstract and workflow figure. The manuscript was revised from the existing single-file article. New model output was checked and integrated by the host.

The full imported-paper route covered storyline, first reader, alignment, 20 targeted editorial reviews, three reviewers per scientific area, risk, oral opportunity and three chair votes. A malformed section response was retried through the resume path. The review packet included the supplement, bibliography and selected metrics. The risk role received only the main manuscript. Some reviewers could not verify underlying records or source texts. Comments about material missing from an individual packet do not show that it was absent from the paper.

### First draft with CIFAR-10H, before the transfer follow-up

| Scientific question | Astra | Neon | Fable |
| --- | --- | --- | --- |
| Novelty | Reject 6 | Reject 4 | Reject 5 |
| Theory | Reject 6 | Borderline 6 | Borderline 5 |
| Empirical | Reject 5 | Reject 4 | Reject 4 |

The conservative sum was 13/30. All three chairs returned PIVOT_TO_RESEARCH. They identified CIFAR-10N transfer as a pivotal check. This score belongs to the earlier draft. The follow-up began from the experiment review while the full paper review was still running. The results were kept outside that frozen review.

## How the follow-up addressed the scientific objections

**Relative and absolute savings.** The sharp ratio approaches two when the joint rate vanishes. The revised analysis uses a second least favorable prior to bound the excess rate at any purchase probability. Separate design can cost up to one extra purchase per four decisions. The new construction approaches this limit at a joint purchase rate of one half and a success target of three quarters. All three families checked the finite-rate inequality. Astra supplied the fixed-target extremal construction. Neon and Fable checked it separately. [Exact incidence checks and linear programs](../verification/absolute.py) verify the finite example, including approximate branch optimization. The [Lean checks](../lean/FixedRate.lean) cover only rational consequences under stated hypotheses.

**What transfers.** The CIFAR-10H test missed both thresholds and all three experiment reviewers voted REOPEN. Its result stands. We kept the classifier, questions, branch decisions and review coin fixed. On 50,000 disjoint CIFAR-10N images the joint rule reduced worst-class error by 3.68 points against separate design and by 2.79 against its joint refit. All three follow-up reviewers returned SUPPORT for this narrow claim. The second lower bound was just 0.34 points. The paired-only sensitivity interval crossed zero against the refit. The bit is derived from existing ten-way responses. It is not an observed answer to a binary prompt.

**Why this is still a research candidate.** The learned rules sacrifice mean accuracy relative to raw CLIP. The best development partition changed in 23 of 24 resamples. This does not demonstrate a stable best partition across training samples. The noisy image problem is an extension outside the sharp theorem. The workflow example falls in a regime where joint design cannot improve the value. It illustrates compression, without supplying an independent positive example of strict improvement.

## Fresh reading of the revised paper

These are the three independent integrated scientific assessments of the final source and selected supporting evidence. The reviewers did not see the preceding votes. They did not repeat the entire section or chair process. Scores are individual judgments on the revised manuscript, so they should not be summed or compared directly with the earlier discipline scores.

| Model | Assessment | Score |
| --- | --- | --- |
| Astra | Spotlight case | 8/10 |
| Neon | Continue research | 6/10 |
| Fable | Continue research | 5/10 |

The [machine-readable record](mixed.json) binds both versions to SHA-256 digests, preserves disagreement and distinguishes paper review from experiment confirmation. We leave the full decision open. The next credible test is a comparison across independent fits on another existing annotated dataset, with the same average-error constraint and a prediction-dependent review policy under a matched budget. No new human data collection is assumed.

## Exploratory average-error check after drafting

The review motivated one additional analysis. We reran all 511 partitions with a common ceiling on each branch's development mean error equal to raw CLIP's development error. We report the results separately because both evaluation cohorts were already used. The ceiling constrains training, with no guarantee on new images. These numbers are descriptive and were not used for the original uncertainty tests or the reviewers' scores.

| Policy | Dev worst | Dev mean | 10H worst | 10H mean | 10N worst | 10N mean |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Raw CLIP | 28.20 | 12.20 | 28.60 | 11.20 | 28.32 | 11.94 |
| Separate bit | 20.27 | 12.20 | 20.71 | 11.27 | 23.05 | 14.36 |
| Same question, refitted | 18.35 | 12.20 | 19.23 | 11.10 | 24.03 | 14.26 |
| Joint bit | 17.23 | 12.20 | 18.09 | 11.22 | 22.87 | 14.75 |

On CIFAR-10H the joint policy almost matched raw mean error. On CIFAR-10N the joint policy exceeded the raw mean by 2.80 points. Its worst-class improvement against the refit shrank to 1.16 points and its improvement against the separately fitted rule to 0.19 points. An advantage over the refit alone can be misleading here because the refit itself transferred worse than the separate rule. The next comparison needs to test the mean constraint on fresh data and account for refitting.

See [analysis code](../verification/cifar/cap.py) and [results](../verification/cifar/run/cap.json). The original single-split findings and uncertainty analysis remain unchanged.
