# How Much Reference Data Makes an Aligned Score Portable?

**GSE-OBS-001 · Proposed study**

[Probabilistic representations and measurement](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which changes in a joint decision can be detected from unpaired reference observations?**

## Proposed abstract

One score may rank pairs well on the training population and make the wrong comparison after deployment. We will determine which changes can be repaired from new marginal samples alone, and price the paired observations needed when the dependence changes.

## Starting point

[LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba) preserves native conditional outputs. [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d) gives a corresponding interface for structured measurements. [Calibrated-LogiCA](https://github.com/AI-MathPhys/calibrated-logica/tree/42d6886d031f619f80017f445f536b738fc53441) studies the choice of reference and negative distribution. [Mixed-measure MLM](https://github.com/AI-MathPhys/mixed-measure-mlm/tree/089649ca72247a749e059b39f64a8687e29c2d7f) raises the issue of comparable scores across observation types.

Change a coordinate system, a reference population and the fraction of mislabeled negative examples separately. Include a change of units with a consistently transformed reference as a negative control. Compare a fixed reference, a newly estimated reference and an independent paired validation sample at equal total cost. Measure changes in both retrieval and the sign of a predeclared decision contrast.

## Finite test

For two positive joint tables on the same support, write the log ratio as a row term plus a column term and an interaction residual. On full rectangular support, mixed rectangle differences remove both marginal terms. Compare two tables with fair binary marginals. Put mass 0.4 on each diagonal entry and 0.1 on each off-diagonal entry, then swap the masses. The probability of agreement moves from 0.8 to 0.2 without any change in the marginals. A choice between an agreement bet and a sure 0.5 reverses.

The key positive case is deliberately restricted. If the target lies in a known row and column rescaling family, ask whether the new marginals uniquely specify the needed comparison. Distinguish population uniqueness from conditioning when entries approach zero.

## Evaluation and failure cases

Begin with a known finite table and a reference derived from a separate sample. Allocate a fixed number of observations between estimating marginals and collecting pairs. Compare against an estimator that ignores all model scores. Hold out the accuracy target and compare both the frequency of sign errors and the number of paired observations. If paired checks always dominate, report the support assumptions under which reference adaptation fails.

## What would justify a separate paper?

Find a bound or a counterexample identifying when unpaired target marginals suffice to recover a decision and when linked observations are indispensable. Recovering invariance under a change of units alone is already covered by the prior work.

## Related studies and evidence

[GSE-FND-001](../../FND-foundations/FND-001-conditional-errors/) · [GSE-COH-001](../../COH-consistency/COH-001-sparse-audits/) · [BED-002](../../02-bayesian-calibration/)

[LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba) · [Calibrated-LogiCA](https://github.com/AI-MathPhys/calibrated-logica/tree/42d6886d031f619f80017f445f536b738fc53441) · [Mixed-Measure MLM](https://github.com/AI-MathPhys/mixed-measure-mlm/tree/089649ca72247a749e059b39f64a8687e29c2d7f) · [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../SOURCES.md) for prior work.
