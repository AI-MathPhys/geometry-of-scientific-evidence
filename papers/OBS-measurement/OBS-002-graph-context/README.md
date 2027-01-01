# When Is Graph Context Worth Acquiring?

**GSE-OBS-002 · Proposed study**

[Probabilistic representations and measurement](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**When does paying for a graph improve the decision beyond the information in its availability?**

## Proposed abstract

A predictor receives an optional graph. The mere availability of a graph may already reveal which cases were measured carefully. We ask how much a graph is worth beyond that selection effect, and when it pays to acquire the graph before committing to an action.

## Starting point

[Node-LogiCA](https://github.com/AI-SysBio/Node-LogiCA/tree/8df72e9aede20d07f223345a08085d5f3a7dd126) conditions on graph nodes while retaining the token heads of [LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba). Its NodeLogiCA-POMA extension also permits structured outputs from [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d). The scientific question is whether the added information pays for its acquisition.

Treat the graph as a priced observation. Compare buying it selectively, buying it for every case and never buying it. Separate availability, identity of the corresponding nodes and access to the relationships themselves.

## Finite test

Let $A$ indicate graph availability, $X$ be the baseline information, $G$ the graph and $Y$ the target. On a fixed eligible cohort, compare the best prediction based on $(X,A)$ with the best prediction based on $(X,A,G)$. Estimate both on the same held-out cases. In observational archives this comparison identifies an incremental predictive benefit on the eligible cases. It does not identify the effect of obtaining a graph for cases where one is missing.

A simple control is a fair binary target with graph availability equal to the target and every observed graph identical. Availability predicts perfectly. The graph contributes nothing conditional on availability. In a second control every graph is available and a single edge carries the target. Interchanging node labels without preserving the correspondence can erase that benefit.

## Evaluation and failure cases

Freeze model capacity, visibility of nodes and edges, and the fallback rule when acquisition fails. Compare native logits, availability flags, pooled graph summaries, node-aligned context and shuffled node correspondence. Use a synthetic graph task first. In retrospective records mask all information unavailable at decision time, including incident edges that expose a held-out target. Report incremental utility on the same eligible cases and full-policy performance over all cases separately. Measure cost once per acquired graph and vary how often it can be reused.

## What would justify a separate paper?

Identify when selective graph acquisition is defensible after accounting for graph availability, or obtain a decision benefit that survives the availability-only and pooled-graph controls. A better graph encoder alone belongs in Node-LogiCA.

## Related studies and evidence

[GSE-OBS-001](../OBS-001-reference-data/) · [BED-002](../../02-bayesian-calibration/) · [GSE-TRN-001](../../TRN-transfer/TRN-001-ranking-transfer/)

[Node-LogiCA](https://github.com/AI-SysBio/Node-LogiCA/tree/8df72e9aede20d07f223345a08085d5f3a7dd126) · [LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba) · [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../SOURCES.md) for prior work.
