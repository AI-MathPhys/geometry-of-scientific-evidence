# What Can a Sparse Audit of Conditional Predictions Certify?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/) (proposed conference). The proposed audit would bound how many conditional predictions are needed to detect a reversal in a model comparison. That connects learning theory to the cost of evaluating a model.

**Alternative** · [Journal of Machine Learning Research](https://www.jmlr.org/author-info.html). A full treatment of query complexity, lower bounds and sampling strategies would suit JMLR.

**Verification** · Unverified

**GSE-COH-001 · Proposed study**

[Geometry and consistency of conditional predictions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which unqueried conditional odds can still reverse a specified comparison?**

## Proposed abstract

An inexpensive set of loop checks may remove large local inconsistencies but miss the only loop relevant to an unresolved comparison. We will characterize when a limited set of conditional queries bounds the discrepancy between two ways of evaluating the same plan.

## Starting point

[Hodge-MLM](../COH-004-hodge-mlm/) analyzes substitution loops and cross-modal inconsistency. In practice, a scientist may be able to query only a fraction of the conditionals. Which omitted loops could still change the conclusion?

Start on a finite product space with known support. Compare uniform loop sampling, large estimated curl, a cycle basis and queries chosen for their influence on a fixed plan. Hide edges so that every inspected square is flat while a longer uninspected loop may disagree. Vary the cost of model calls independently of the cost of labels.

## Finite test

Orient the edges of a finite graph and let $w$ record the model's log odds. A path difference is a signed cycle vector $z$. If the audited cycles form the rows of $C$ and $z=C^\top a$, bounds $|(Cw)_i|\leq b_i$ imply $|z^\top w|\leq\sum_i |a_i| b_i$. If $z$ lies outside that row space, a perturbation in the kernel of $C$ changes the comparison invisibly to those checks. This converse presumes that the edge scores can vary freely. Enforce any within-site constraints before claiming it for a particular model.

Start with the eight boundary edges of a three-by-three grid whose central vertex is absent. There is a loop around the hole but no intact elementary square. A check of all available unit squares is vacuous.

## Evaluation and failure cases

Enumerate endpoint pairs and rank the unresolved path differences. Compare minimum-cost spanning checks with random checks, high-curl queries and a full cycle basis. Reuse a queried edge at its actual marginal cost. Report disagreement in model units first. Convert it into a bound on a real decision only with an independently validated relation between scores and payoffs.

## What would justify a separate paper?

Prove a query bound for the effect of unobserved inconsistencies on a specified family of comparisons, together with cases requiring global checks. Model calls alone cannot detect every coherent error. For claims about the real outcome, hand off to FND-001.

## Related studies and evidence

[GSE-FND-001](../../FND-foundations/FND-001-conditional-errors/) · [GSE-COH-002](../COH-002-edit-histories/) · [GSE-OBS-001](../../OBS-measurement/OBS-001-reference-data/)

[Hodge-MLM · GSE-COH-004](../COH-004-hodge-mlm/) · [LogiCA · GSE-OBS-003](../../OBS-measurement/OBS-003-logica/) · [Calibrated-LogiCA · GSE-OBS-006](../../OBS-measurement/OBS-006-calibrated-logica/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
