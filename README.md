# The Geometry of Scientific Evidence

*From local predictions to experiments, decisions and discovery*

[Research programme (PDF)](output/pdf/Scientific_Evidence.pdf) · [Foundations](programme/Foundations.md) · [15 studies](papers/) · [Companion research](companions/) · [Shared tests](programme/Evaluation.md) · [Publication guide](PUBLICATION_GUIDE.md)

**When can two models disagree about the world and still recommend the same experiment?**

A laboratory knows how often a warning light comes on and how often a device fails. The two lists have lost their common identifiers. The light could signal trouble, successful cooling or nothing at all. Another million unlinked records would leave the choice unresolved. Which information should the laboratory pay to recover?

The programme asks what must survive when observations become a model and a model guides the next experiment. We look for worlds that fit the available evidence equally well, find the decisions on which they disagree and ask what it costs to distinguish them.

![For a low reading price, three internally consistent models with matching marginal rates recommend following the light, skipping it or reversing it. Above 20 points, all recommend skipping.](assets/price-of-evidence.svg)

## A small experiment with three answers

The light is on half the time. The overall failure rate is 60%. A correct prediction earns 100 points, an error earns zero, and checking the light costs 10. Following the light means predicting failure when it is on. Skipping it means always predicting failure.

| World | Failure probability, light off / on | Skip | Follow | Reverse |
| --- | --- | ---: | ---: | ---: |
| Direct | 30% / 90% | 60 | **70** | 10 |
| Unrelated | 60% / 60% | **60** | 40 | 40 |
| Reversed | 90% / 30% | 60 | 10 | **70** |

All three probability models are internally consistent. The first and third even agree on the value of buying a reading. They disagree on how to use the answer. At a price above 20 points, all three choose the same plan.

**What resolves the disagreement?** At price 10 a fixed audit of 35 independent linked records selects the wrong plan with probability below 4.10% in each of these three worlds. The [first study](papers/FND-foundations/FND-001-conditional-errors/) gives the [exact calculation](papers/FND-foundations/FND-001-conditional-errors/verification/), its assumptions and the impossibility result for independent unpaired samples. This illustration makes no claim about the optimal audit size or a trained model.

## From predictive histories to scientific decisions

[Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory/tree/b14174beb8a816555fc8d4aa868ce5ef07882686) groups histories by what future experiments can distinguish. Here we ask which of those distinctions matter for a question $q$, given the evidence $h$ and budget $B$. A plan $\pi$ can include a measurement, a response to its outcome and a stopping decision. Write $V_m(\pi)$ for the expected net value of that plan in world $m$.

Pick one feasible reference plan $\pi_0$. Each world still consistent with the evidence supplies one vector of comparisons. Together they form the set

$$
\mathcal D(h,q,B)=
\left\{\big(V_m(\pi)-V_m(\pi_0)\big)_{\pi\in\Pi_B}
\ \middle|\ m\in\mathcal M(h)\right\}.
$$

A tie between two plans defines a boundary in this space. If the possible comparisons all lie on one side of it, a scientist may know which plan is better while remaining uncertain about both outcomes. The [foundations note](programme/Foundations.md) explains when preserving comparisons recovers the predictive equivalence of the Grand Tensor and when a smaller record suffices.

**Open objective.** Find the least costly record that preserves the relevant comparisons across a family of future questions. Determine which gaps can be closed by querying a model, which require independent measurements and which cannot be resolved with the available interventions.

## Research programme

The [catalogue](papers/) groups **15 studies in six series**. Nine new proposals extend the six existing BED studies. The [companion catalogue](companions/) links to the original manuscripts, software and benchmarks across AI-MathPhys and AI-SysBio.

| Theme | Series | Main question | Studies |
| --- | --- | --- | ---: |
| I · Foundations | [FND · Operational foundations](papers/FND-foundations/) | What information must a plan preserve? | 1 |
| II · Observations | [OBS · Probabilistic measurement](papers/OBS-measurement/) | When is more context worth buying? | 2 |
| II · Observations | [COH · Conditional geometry](papers/COH-consistency/) | Which inconsistencies or histories matter? | 3 |
| III · Experiments | [IDN · Identifiability and dynamics](papers/IDN-identifiability/) | Which interventions and observation times distinguish mechanisms? | 2 |
| III · Experiments | [BED · Bayesian experimental design](papers/BED-experimental-design/) | Which observation justifies a decision? | 6 |
| IV · Reuse | [TRN · Evidence transfer](papers/TRN-transfer/) | When can an old ranking answer a new question? | 1 |

## How the areas connect

**What does a score measure?** [LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba) keeps context-dependent token probabilities available for inspection. [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d) extends the question to structured numerical outputs. [Calibrated-LogiCA](https://github.com/AI-MathPhys/calibrated-logica/tree/42d6886d031f619f80017f445f536b738fc53441) and [Mixed-Measure MLM](https://github.com/AI-MathPhys/mixed-measure-mlm/tree/089649ca72247a749e059b39f64a8687e29c2d7f) ask how references, sampling and units affect the interpretation. [The graph study](papers/OBS-measurement/OBS-002-graph-context/) asks whether the extra information in [Node-LogiCA](https://github.com/AI-SysBio/Node-LogiCA/tree/8df72e9aede20d07f223345a08085d5f3a7dd126) justifies its cost once we account for which cases have a graph.

**When should two paths agree?** [Hodge-MLM](https://github.com/AI-MathPhys/hodge-mlm/tree/8f5bceb6b1461b8d3aadc4bda5661b61d9ded328) tests whether local predictions can fit one joint law. [LogiCA-Indel](https://github.com/AI-SysBio/LogiCA-Indel/tree/63f0bfef3e7bb285030ddc753685584b77430e42) raises a new problem when edits change length. In [Diff-LogiCA](https://github.com/AI-SysBio/Diff-LogiCA/tree/51764fe172c759db9bfc39b896f303d5047e9990) an intermediate state can legitimately carry information. [ClockCert](https://github.com/AI-MathPhys/non-markov-diffusion/tree/64085e2c9df95e595608a2ce80678ebd29dbdfcd) studies observations of the noise process. The [clock study](papers/COH-consistency/COH-003-diffusion-clocks/) gives an [exact example](papers/COH-consistency/COH-003-diffusion-clocks/verification/) where keeping the event history helps under replacement noise and adds nothing under a monotone mask.

**When do forecasts hide mechanisms?** [Causal-TIN](https://github.com/AI-MathPhys/causal-tin/tree/d79b511c79b29cab9504f61cf357b72e94c20f39) separates predictive dependence from intervention response. [MemDyn](https://github.com/AI-MathPhys/MemDyn/tree/514ff419c58018c9862cde6e39a63e25869184ab) and [MemGRN](https://github.com/AI-SysBio/MemGRN/tree/2ee32762d88d0814d8df0a1baaf8107c7ed4f70f) study how memory and interaction strength can lead to similar observations. [Differentiable Renewal Networks](https://github.com/AI-MathPhys/diff-renewal-network/tree/5aafab5414946ef50e1c52d41ba3edcba002e5b0) distinguishes preserving a trajectory from preserving its parameter sensitivity. [The observation-time study](papers/IDN-identifiability/IDN-002-observation-times/) asks which of those distinctions a decision requires.

**What is worth measuring again?** [Phenotype-LogiCA](https://github.com/AI-SysBio/Phenotype-LogiCA/tree/6ab4e8f1bb9e49063419e52a762f6a1ff9c89044) and [AbRank](https://github.com/AI-SysBio/AbRank/tree/edb4a178fc125283cd9c920cb2c804db9cc18ee7) motivate tests across changed objectives and measurement formats. [GSE-TRN-001](papers/TRN-transfer/TRN-001-ranking-transfer/) investigates what the old ranking still determines. [BED-005](papers/05-cert-memory/) asks how much later verification a stored record saves. [BED-006](papers/06-objective-discovery/) asks which new question repays its cost.

## Existing manuscripts and current work

| Study | Starting point | Next check |
| --- | --- | --- |
| [BED-001 · First commitment](papers/01-dag-cert/) | [DAG-Cert preprint](https://arxiv.org/abs/2612.02877v1) | Reproduce cost and error at matched completion. |
| [BED-002 · Reusing questions under selective measurement](papers/02-bayesian-calibration/) | [Unified candidate](papers/02-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.pdf) | Check the reuse criterion and limits of the image and activity evidence. |
| [BED-003 · Mechanism discovery](papers/03-discovery-cert/) | [Discovery-Cert](https://github.com/AI-MathPhys/discovery-cert) | Audit claims about omitted mechanisms. |
| [BED-004 · Adaptive policies](papers/04-policy-cert/) | [Policy-Cert](https://github.com/AI-MathPhys/policy-cert) | Check first disagreements, replay costs and independent histories. |

Read the [six-paper BED plan](papers/BED-experimental-design/), its [original proposal](draft_notes/Research_Programme.pdf) and the [updated study comparisons](draft_notes/Joint_Evaluation.md). The common [thermal chamber](https://github.com/AI-MathPhys/thermal-chamber-bench) separates sensor bias, missing dynamics and drift.

## Research and verification

Start with the paired-record example. Compare test selection methods under the same independent rule for endorsement. Report false endorsements, completion, abstention, regret and cost together. A Bayesian estimate can help choose the next measurement. Defending a repeated-sampling guarantee requires its own argument.

[Source map and prior work](SOURCES.md) · [Registry](registry.json) · [Research tools](tools/) · [Templates](templates/)

The [publication guide](PUBLICATION_GUIDE.md) records authorship, proof coverage and review separately. **Every new manuscript version requires human review before release.** Work held in companion repositories retains its existing authorship and publication history. Some sources require private access.

Programme lead and contact · [Aurélien Pélissier](mailto:aurelien.pelissier.38@gmail.com) · [AI-MathPhys](https://github.com/AI-MathPhys) · [AI-SysBio](https://github.com/AI-SysBio)
