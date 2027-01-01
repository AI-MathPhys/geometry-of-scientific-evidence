# Can threshold design save five points of meter access?

A household forecaster may care more about underestimating demand than overestimating it. We assigned underestimation twice the cost of overestimation and asked whether jointly designing a threshold question and a routing policy could maintain the same worst-band loss with five percentage points fewer queries. The rival could refit routing and decoding over the full set of tied full-access solutions.

On the 17,313 development hours, the largest equal-loss saving across the fitted budget range was **0.21 percentage points**. The five-point target failed even before evaluation. The least unfavorable comparison selected a 95% purchase rate, so the rival could ask on every observation. This setting provides little information about scarce access.

On the 7,468 evaluation hours, equal-budget redesign reduced worst-band loss by 0.00018 in normalized loss units. With five extra points of access, the rival had 0.00128 lower loss. The paired range for this latter contrast included zero. These findings concern one household and four nested thresholds. They leave open whether different physical measurements would favor a different question.

The [data preparation](../README.md) uses 2007 for cutoffs, 2008–09 for development and 2010 for evaluation. [Design and runtime](freeze.json), [implementation](experiment.py), [fit](fit.json), [audit](audit.json), [outcome](result.json) and [scientific assessments](assessments.json) refer to this split. Seven of nine assessments favored further exploration. The two empirical assessments favoring consolidation came from Neon and Fable.

After [preparing the split tables](../../README.md), run `python PATH_TO_THIS_DIRECTORY/verify.py WORKSPACE/applications/electricity` from the orchestrator checkout with the offline Python guest installed. The verifier checks the source, data, audit and fit digests, repeats fitting with the recorded seed and recomputes the evaluation metrics.
