# Research programme

[Home](../README.md) · [Programme PDF](Scientific_Evidence.pdf) · [Foundations](Foundations.md) · [Research series](../papers/) · [Shared tests](Evaluation.md) · [Sources](sources/)

**Which differences between scientific models matter for the next decision?** Two models can disagree about the size of a benefit while recommending the same action. Conversely, a small difference near a tie can reverse the choice. We want to find the least costly evidence that settles the decision and to learn when the available experiments cannot settle it.

## Start with a question

| Question | Where to start |
| --- | --- |
| Can two models fit the same records and recommend opposite actions? | [The warning-light experiment](Foundations.md#a-small-experiment-with-three-answers) |
| What does a point in the programme figure represent? | [The geometry of plan comparisons](#the-geometry-of-plan-comparisons) |
| Which studies address my problem? | [Map of the six series](../papers/README.md#how-the-series-connect) and [questions across the series](../papers/README.md#research-questions-across-the-series) |
| How should I compare two ways to select an experiment? | [Shared evaluation](Evaluation.md) and the [experimental design protocol](../papers/BED-experimental-design/Evaluation.md) |
| Where do the manuscripts and results come from? | [Source map](sources/) and [repository revisions](sources/Repositories.md) |

## The geometry of plan comparisons

In the [overview figure](figures/scientific-evidence-overview.svg), each model gives two expected gains relative to waiting. Plan A wins when its gain is positive and greater than B’s. Plan B wins under the reverse inequality. Waiting wins when both gains are negative. The solid boundaries represent ties for the best choice.

A test result can rule out every model on one side of a boundary without identifying which of the remaining models is correct. The key question is whether any remaining disagreement could justify a different action.

For a general decision, fix a question $q$, a history $h$ and a budget $B$. A plan $\pi$ specifies a measurement, a response to its outcome and when to stop. Let $V_m(\pi)$ be its expected value after costs in world $m$. Relative to a common reference $\pi_0$, the worlds compatible with the record give a set of comparison vectors

```math
\mathcal{D}(h,q,B)=
\Bigl\lbrace
\big(V_m(\pi)-V_m(\pi_0)\big)_{\pi\in\Pi_B}
\,\Bigm\vert\, m\in\mathcal{M}(h)
\Bigr\rbrace.
```

The [foundations note](Foundations.md#when-is-a-claim-justified) gives a regret criterion for accepting a plan and explains what a confidence guarantee must cover when the scientist chooses when to stop.

## From prediction to discovery

[Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) groups histories according to what future experiments can distinguish. [GSE-FND-003](../papers/FND-foundations/FND-003-predictive-distinctions/) asks which distinctions a scientist needs for a particular choice. In its [sensor example](../papers/FND-foundations/FND-003-predictive-distinctions/verification/), a switch tells the scientist which sensor to read next. With three readings, choosing the sensor adaptively doubles the largest change in a comparison relative to a fixed panel.

A record sufficient for one decision can lose information needed for a later question. The [transfer studies](../papers/TRN-transfer/) examine what happens when the population, measurement protocol or objective changes. The [experimental design studies](../papers/BED-experimental-design/) ask how much new evidence a scientist must buy.

## Research notes and history

- [DAG-Cert and three follow-up questions](research-notes/dag-cert/) connects 146 archived mathematical results to proposals on acquiring information, deciding under partial identification and computing posterior risk.
- [Original Bayesian experimental design programme](archive/original-bed/) preserves the six-paper proposal, figures, bibliography and editable sources. The [current BED catalogue](../papers/BED-experimental-design/) tracks subsequent work.
