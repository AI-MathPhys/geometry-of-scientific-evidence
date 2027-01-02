# Which Interventions Distinguish Otherwise Equivalent Explanations?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [Journal of Causal Inference](https://www.degruyterbrill.com/journal/key/jci/html) (proposed journal). The proposed result would identify which interventions distinguish causal models that agree on every available observation.

**Alternative** · [International Conference on Machine Learning (ICML)](https://icml.cc/). Consider ICML if the identification result yields an active learning method that works with a limited intervention budget.

**Verification** · Unverified

**GSE-IDN-001 · Proposed study**

[Identifiability, mechanisms and interventions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which permitted interventions separate observationally identical systems with conflicting optimal actions?**

## Proposed abstract

Two explanations can fit every observational record while implying different responses to a controlled input. We will characterize when an experiment menu suffices to select an action without identifying the complete mechanism.

## Starting point

[Causal-TIN](../IDN-003-causal-tin/) separates masked prediction, conditional dependence and intervention response. [BED-003](../../BED-experimental-design/BED-003-discovery-cert/) asks whether a mechanism outside the fitted family could reverse a choice.

Fix a small synthetic family of structural models with identical observational distributions. Before collecting data, determine which permitted interventions can separate the models that disagree on an action. Include a restricted experiment menu in which every affordable intervention fails. Compare the cost of identifying the preferred action with that of recovering the complete graph.

## Finite test

Let $X$ be a fair bit and $Y$ its copy with independent flip probability $1/4$. A second model generates $Y$ first and then noisy $X$ by the same rule. The observational tables agree. Setting $X=1$ raises the probability of $Y=1$ from $1/2$ to $3/4$ only in the first model. At cost $1/8$ and reward $Y$, acting pays in one world and loses in the other.

For a finite family, group worlds that give identical laws on all permitted experiments. In the population limit a single acceptable action exists for each indistinguishable group exactly when the intersection of its acceptable action sets is nonempty. Pairwise overlap is insufficient with three or more actions.

## Evaluation and failure cases

Compare direct action tests, recovery of the complete dependency structure and the cheapest separating subset of experiments. Include one experiment menu that excludes the discriminating intervention. Add finite noise and compare repetitions at matched completion. Evaluate first in synthetic structural models with known responses. A source-removal calculation in a fitted network tests a model prediction and requires additional evidence to support a physical mechanism.

## What would justify a separate paper?

Give a necessary and sufficient condition on the intervention menu, or a strict separation in cost. This concerns identifiability inside a declared family. Defer the search for omitted mechanisms to BED-003.

## Related studies and evidence

[GSE-IDN-002](../IDN-002-observation-times/) · [BED-003](../../BED-experimental-design/BED-003-discovery-cert/) · [GSE-FND-001](../../FND-foundations/FND-001-conditional-errors/)

[Causal-TIN · GSE-IDN-003](../IDN-003-causal-tin/) · [MemDyn · GSE-IDN-004](../IDN-004-memdyn/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
