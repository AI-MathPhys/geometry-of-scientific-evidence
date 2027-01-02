# How Much Reference Data Makes an Aligned Score Portable?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [Journal of the Royal Statistical Society Series B: Statistical Methodology](https://academic.oup.com/jrsssb/pages/about) (proposed journal). The statistical contribution would be a way to tell when unpaired reference samples suffice to correct a score after a population shift, and how many samples that requires.

**Alternative** · [International Conference on Machine Learning (ICML)](https://icml.cc/). Consider ICML if the sample bounds lead to a practical adaptation method with comparisons across population shifts.

**Verification** · Unverified

**GSE-OBS-001 · Proposed study**

[Probabilistic representations and measurement](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which changes in a joint decision can be detected from unpaired reference observations?**

## Proposed abstract

One score may rank pairs well on the training population and make the wrong comparison after deployment. We will determine which changes can be repaired from new marginal samples alone, and price the paired observations needed when the dependence changes.

## Starting point

[LogiCA](../OBS-003-logica/) preserves native conditional outputs. [POMA](../OBS-004-poma/) gives a corresponding interface for structured measurements. [Calibrated-LogiCA](../OBS-006-calibrated-logica/) studies the choice of reference and negative distribution. [Mixed-measure MLM](../OBS-005-mixed-measure-mlm/) raises the issue of comparable scores across observation types.

Change a coordinate system, a reference population and the fraction of mislabeled negative examples separately. Include a change of units with a consistently transformed reference as a negative control. Compare a fixed reference, a newly estimated reference and an independent paired validation sample at equal total cost. Measure changes in both retrieval and the sign of a predeclared decision contrast.

## Finite test

For two positive joint tables on the same support, write the log ratio as a row term plus a column term and an interaction residual. On full rectangular support, mixed rectangle differences remove both marginal terms. Compare two tables with fair binary marginals. Put mass 0.4 on each diagonal entry and 0.1 on each off-diagonal entry, then swap the masses. The probability of agreement moves from 0.8 to 0.2 without any change in the marginals. A choice between an agreement bet and a sure 0.5 reverses.

The key positive case is deliberately restricted. If the target lies in a known row and column rescaling family, ask whether the new marginals uniquely specify the needed comparison. Distinguish population uniqueness from conditioning when entries approach zero.

## Evaluation and failure cases

Begin with a known finite table and a reference derived from a separate sample. Allocate a fixed number of observations between estimating marginals and collecting pairs. Compare against an estimator that ignores all model scores. Hold out the accuracy target and compare both the frequency of sign errors and the number of paired observations. If paired checks always dominate, report the support assumptions under which reference adaptation fails.

## What would justify a separate paper?

Find a bound or a counterexample identifying when unpaired target marginals suffice to recover a decision and when linked observations are indispensable. Recovering invariance under a change of units alone is already covered by the prior work.

## Related studies and evidence

[GSE-FND-001](../../FND-foundations/FND-001-conditional-errors/) · [GSE-COH-001](../../COH-consistency/COH-001-sparse-audits/) · [BED-002](../../BED-experimental-design/BED-002-bayesian-calibration/)

[LogiCA · GSE-OBS-003](../OBS-003-logica/) · [Calibrated-LogiCA · GSE-OBS-006](../OBS-006-calibrated-logica/) · [Mixed-Measure MLM · GSE-OBS-005](../OBS-005-mixed-measure-mlm/) · [POMA · GSE-OBS-004](../OBS-004-poma/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
