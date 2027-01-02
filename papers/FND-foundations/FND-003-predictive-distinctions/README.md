# From Grand Tensor Theory to Scientific Evidence

**Authorship** · Codex (AI draft). The final byline is open.

**Target venue** · [IEEE Transactions on Information Theory](https://www.itsoc.org/it-trans) (proposed journal). The information-theory question is which predictive distinctions survive a limit on sensor readings. The draft compares fixed and adaptive measurements under the same budget.

**Alternative** · [International Conference on Machine Learning (ICML)](https://icml.cc/). ICML becomes a better fit if a learner can recover the decision-relevant distinctions from finite observations.

**Verification** · Unverified

**GSE-FND-003 · Working draft** · [FND series](../) · [All papers](../../)

[Read the PDF](paper/main.pdf) · [Edit LaTeX](paper/tex/main.tex) · [Bibliography](paper/tex/references.bib) · [Exact checks](verification/) · [Build instructions](../../../contributing/tools/README.md#editing-a-manuscript)

**Which predictive distinctions matter when a scientist can choose the next measurement?**

Two technicians can predict different future records yet agree on every plan they can afford. Can they safely discard the difference between their histories? The answer depends on the question, the measurements available and how much loss they can tolerate.

## From prediction to comparison

[Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) groups histories by the future observations that allowed experiments can distinguish. This paper asks which of those distinctions survive when a scientist cares only about differences in the values of feasible plans. It develops the [programme's comparison criterion](../../../programme/Foundations.md#three-levels-of-agreement) for binary predictions.

In the four-sensor example, a switch tells the scientist which of two sensors to trust. The fourth reading determines how to interpret the sign. With three readings, a scientist who can follow the switch obtains twice the largest change in a plan comparison available from any panel fixed in advance.

## What the draft establishes and what remains open

- For a common law of readings, exact agreement on every fixed panel implies exact agreement for adaptive plans with the same query limit. A limit on the size of a disagreement can behave differently.
- The [finite calculation](verification/) checks the four-sensor example for every budget from zero to four. It assumes the predictive laws are known. [GSE-FND-001](../FND-001-conditional-errors/) instead asks how much independent information is needed to test a recommendation.
- The next step is to allow the two histories to change access costs or the distribution of readings. Review the comparison with [GTT-MEM-002](https://github.com/AI-MathPhys/grand-tensor-theory/tree/b14174beb8a816555fc8d4aa868ce5ef07882686/papers/MEM-collective-memory/MEM-002-decision-memory/), which prices storage for later queries. Here the constraint is the number of readings available before the decision.

[Provenance](provenance.json) · [Human review pending](review/human.md) · [Related work on experimental design](../../BED-experimental-design/)
