# When Is Graph Context Worth Acquiring?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [International Conference on Machine Learning (ICML)](https://icml.cc/) (proposed conference). The learning problem is to decide when graph information is worth its cost. A comparison on the same eligible cases can separate predictive value from selection bias.

**Alternative** · [Transactions on Machine Learning Research](https://www.jmlr.org/tmlr/). TMLR suits a more focused empirical study of how graph availability affects evaluation.

**Verification** · Unverified

**GSE-OBS-002 · Proposed study**

[Probabilistic representations and measurement](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**When does paying for a graph improve the decision beyond the information in its availability?**

## Proposed abstract

A predictor receives an optional graph. The mere availability of a graph may already reveal which cases were measured carefully. We ask how much a graph is worth beyond that selection effect, and when it pays to acquire the graph before committing to an action.

## Starting point

[Node-LogiCA](../OBS-007-node-logica/) conditions on graph nodes while retaining the token heads of [LogiCA](../OBS-003-logica/). Its NodeLogiCA-POMA extension also permits structured outputs from [POMA](../OBS-004-poma/). The scientific question is whether the added information pays for its acquisition.

Treat the graph as a priced observation. Compare buying it selectively, buying it for every case and never buying it. Separate availability, identity of the corresponding nodes and access to the relationships themselves.

## Finite test

Let $A$ indicate graph availability, $X$ be the baseline information, $G$ the graph and $Y$ the target. On a fixed eligible cohort, compare the best prediction based on $(X,A)$ with the best prediction based on $(X,A,G)$. Estimate both on the same held-out cases. In observational archives this comparison identifies an incremental predictive benefit on the eligible cases. It does not identify the effect of obtaining a graph for cases where one is missing.

A simple control is a fair binary target with graph availability equal to the target and every observed graph identical. Availability predicts perfectly. The graph contributes nothing conditional on availability. In a second control every graph is available and a single edge carries the target. Interchanging node labels without preserving the correspondence can erase that benefit.

## Evaluation and failure cases

Freeze model capacity, visibility of nodes and edges, and the fallback rule when acquisition fails. Compare native logits, availability flags, pooled graph summaries, node-aligned context and shuffled node correspondence. Use a synthetic graph task first. In retrospective records mask all information unavailable at decision time, including incident edges that expose a held-out target. Report incremental utility on the same eligible cases and full-policy performance over all cases separately. Measure cost once per acquired graph and vary how often it can be reused.

## What would justify a separate paper?

Identify when selective graph acquisition is defensible after accounting for graph availability, or obtain a decision benefit that survives the availability-only and pooled-graph controls. A better graph encoder alone belongs in Node-LogiCA.

## Related studies and evidence

[GSE-OBS-001](../OBS-001-reference-data/) · [BED-002](../../BED-experimental-design/BED-002-bayesian-calibration/) · [GSE-TRN-001](../../TRN-transfer/TRN-001-ranking-transfer/)

[Node-LogiCA · GSE-OBS-007](../OBS-007-node-logica/) · [LogiCA · GSE-OBS-003](../OBS-003-logica/) · [POMA · GSE-OBS-004](../OBS-004-poma/) · [BindMode · GSE-TRN-004](../../TRN-transfer/TRN-004-bindmode/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
