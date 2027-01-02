# What must a scientific record preserve?

[Programme](README.md) · [Case studies](../papers/) · [Shared tests](Evaluation.md) · [Sources](sources/README.md)

## A problem of observation

A laboratory stores two records for each instrument. One says whether a warning light came on. The other says whether the instrument failed. A migration keeps the two lists but loses the correspondence between them. A million more independent entries in either list can refine the rates. They cannot tell the laboratory whether to heed the warning.

This programme studies the distinctions a scientist needs to retain in order to choose and justify a course of action. There are four points at which information can be lost. A measurement omits part of the process. A representation compresses the record. A model extrapolates from that representation to a new experiment. An archive keeps only part of the evidence used to reach a decision. At each point we can ask for two possible worlds that have become indistinguishable.

The scientific objective is to determine when such a loss is harmless, when a new observation can repair it and when no permitted observation suffices.

## A small experiment with three answers

The light is on half the time. The overall failure rate is 60%. A correct prediction earns 100 points, an error earns zero, and checking the light costs 10. Following the light means predicting failure when it is on. Reversing it means predicting failure when it is off. Skipping it means always predicting failure.

| World | Failure probability, light off / on | Skip | Follow | Reverse |
| --- | --- | ---: | ---: | ---: |
| Direct | 30% / 90% | 60 | **70** | 10 |
| Unrelated | 60% / 60% | **60** | 40 | 40 |
| Reversed | 90% / 30% | 60 | 10 | **70** |

![For a low reading price, three internally consistent models with matching marginal rates recommend following the light, skipping it or reversing it. Above 20 points, all recommend skipping.](figures/price-of-evidence.svg)

All three probability models are internally consistent. The first and third even agree on the value of buying a reading. They disagree on how to use the answer. At a price above 20 points, all three choose the same plan.

**What resolves the disagreement?** At price 10 a fixed audit of 35 independent linked records selects the wrong plan with probability below 4.10% in each of these three worlds. The [first study](../papers/FND-foundations/FND-001-conditional-errors/) gives the [exact calculation](../papers/FND-foundations/FND-001-conditional-errors/verification/), its assumptions and the impossibility result for independent unpaired samples. This illustration makes no claim about the optimal audit size or a trained model.

## Plans, worlds and comparisons

Fix a question $q$, including its utility, an observation history $h$, a menu of allowed tests and a remaining budget $B$. Compare plans in the same feasible set $\Pi_B$. A plan states what to measure, how to react to each outcome and when to stop. Include a plan that acts immediately. A world $m$ specifies the response to the entire plan, including interventions. Write $V_m(\pi)$ for its conditional expected utility after costs, in declared units. Prices can affect both feasibility and utility. State which convention is used.

Choose a common reference plan $\pi_0$. The comparison vector in world $m$ is

$$
d_m=\big(V_m(\pi)-V_m(\pi_0)\big)_{\pi\in\Pi_B}.
$$

Let $\mathcal M(h)$ be the nonempty family of worlds still compatible with the evidence under stated assumptions. The object we study is the set of vectors

$$
\mathcal D(h,q,B)=\{d_m : m\in\mathcal M(h)\}.
$$

One world must supply every component. Combining the highest value of one plan with the lowest value of a rival in a different world can make shared uncertainty appear decisive. Changing the reference subtracts a common coordinate within each vector. It preserves every pairwise difference.

For a finite menu, two plans tie on a hyperplane. A preference for one plan defines a half-space. Intersect the corresponding half-spaces to obtain the region where a particular plan is optimal. A set of possible comparisons can cross many such regions. Complete identification of the vector may be unnecessary if a single plan performs well throughout.

## Three levels of agreement

1. **Predictive agreement.** All allowed experiments have the same laws for their observable records.
2. **Comparison agreement.** All expected net utility differences agree for this question and menu.
3. **Agreement on an action.** At least one common plan is optimal or within a tolerated loss.

The first implies the second if the records determine payoffs and costs by the same rule. The second implies the same ordering and ties. A shared acceptable action is a weaker condition. Overlapping sets of acceptable actions need not define an equivalence relation. Two worlds may share an action with a third yet have no action in common with each other.

**Link to [Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory/tree/b14174beb8a816555fc8d4aa868ce5ef07882686).** For each experiment and observable event $A$, allow a plan paying one if the record lies in $A$ and zero otherwise. Compare it to a zero-payoff plan with zero costs. Its value difference is exactly the probability of $A$. With all such questions and the same allowed experiments, comparison agreement recovers predictive agreement. Restricting the questions or prices can make distinctions disappear. This argument uses the operational definition of a history. It requires no assumption about a microscopic physical model.

## When is a claim justified?

For a finite menu, define the maximum possible regret of a plan by

$$
R(\pi;h)=\sup_{m\in\mathcal M(h)}\max_{\pi'\in\Pi_B}
\left[V_m(\pi')-V_m(\pi)\right].
$$

Endorse $\pi$ if $R(\pi;h)\leq\varepsilon$. If the set is empty, investigate conflicting evidence or model assumptions. If no plan passes, consider another observation or abstain. The criterion is model-relative until the grounds for excluding worlds are explicit.

If a confidence set contains the true world with probability at least $1-\delta$ **at the time the claim is made**, a false endorsement implies a coverage failure. This remains true when the plan is selected using that same set. Validity at each fixed time alone does not generally allow repeated inspection and optional stopping. If all plan values in a retained world approximate the true values uniformly to within $\eta$, the regret bound becomes $\varepsilon+2\eta$ by applying the approximation once to each side. Estimating that discrepancy is a separate scientific question.

A Bayesian predictive distribution can price a test by comparing the expected value after seeing its outcome with that of acting immediately. A price in utility units is subtracted once. Under a hard budget one can instead compare feasible plans directly. A model can improve acquisition and still be unsuitable for stopping. Keep those evaluations separate.

## What makes a representation sufficient?

In a finite population experiment let $p$ give probabilities of complete records. Available population measurements fix $Ap=b$, including normalization. A plan contrast $d$ is point identified when $d^\top p$ is constant on this feasible set. If there is a strictly positive feasible law, this holds exactly when $d$ lies in the row space of $A$. A component orthogonal to the row space supplies a feasible local change of law that changes the contrast. At a boundary, first restrict to the feasible face.

An ordering may still be identified without its magnitude. Minimize and maximize the contrast over the same feasible laws and check whether the interval crosses zero. To extend the calculation to interventions, supply response assumptions or explicitly controlled experiments. Observational pairing alone cannot identify every intervention.

The baseline problem is classical. The research problem is to find the least costly additional information when a model proposes useful but imperfect measurements, when only some entries can be linked, and when a future scientist may ask a different question.

## Three ways the programme could fail

- **No useful compression.** An unrestricted set of future questions may require the full predictive law. Give lower bounds and state exactly which restriction buys a smaller record.
- **No operational benefit from consistency.** Removing a cyclic component can leave a coherent error that reverses a choice. Compare a consistency diagnostic with a simple measure of how close the leading plans are.
- **No affordable separating observation.** If two systems agree on every test the scientist can buy but require disjoint actions, more data of the same kind cannot solve the problem. Document the missing form of access and the cost of obtaining it.

The [first study](../papers/FND-foundations/FND-001-conditional-errors/) works through an exact example. The [series catalogue](../papers/) lists independent tests in representations, conditional geometry, dynamics, design and transfer.
