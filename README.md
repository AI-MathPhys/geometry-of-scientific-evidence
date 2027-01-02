# The Geometry of Scientific Evidence

*From probabilistic predictions to experiments, decisions and scientific discovery*

[Research programme](programme/) · [Paper catalogue](papers/) · [Strategy](#research-strategy) · [Mathematical foundations](#mathematical-foundations) · [Preprints](#human-verified-preprints) · [Contributing](contributing/)

## Abstract

Two models can fit the same observations and recommend opposite interventions. They can also disagree about what will happen yet recommend the same experiment. For a scientist with a limited budget, the difference determines whether another measurement is worth making.

**The Geometry of Scientific Evidence (GSE)** studies how much information a scientist needs to justify a decision. We compare how models consistent with the evidence rank the available plans. When they favour different plans, we ask which measurement or intervention could settle the choice, what it would cost and whether any affordable test can resolve the disagreement.

The programme draws on Bayesian experimental design, statistical decision theory, information theory, causal inference and dynamical systems. Across six research series, we study how scientists represent observations, check the consistency of predictions, distinguish mechanisms and decide when to stop experimenting. The longer-term goal is to understand what evidence a scientific system must retain so that others can check its conclusions and use the record to investigate new questions.

In [Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory), the Renewal Grand Tensor describes how a system’s past interactions shape the probabilities of future observations under different interventions. GSE asks [which differences in those predictions matter](#relationship-to-grand-tensor-theory) when a scientist must choose the next experiment or decide whether to stop.

## Motivation

A laboratory knows that a warning light comes on in half its devices and that 60% of devices fail. It has lost the identifiers linking the two lists. Should a technician follow the light, reverse its meaning or ignore it?

All three answers can be optimal. Even perfect knowledge of the two rates leaves the association unknown. Collecting more independent, unpaired records cannot recover it. A small set of linked observations could change the decision.

Scientific machine learning raises the same problem at several stages. A model can reproduce a trajectory while attributing it to the wrong mechanism. Its local predictions may conflict. Even a useful model can recommend an expensive measurement that leaves the decision unchanged.

There is a further difficulty when observations guide the experiment itself. A confidence bound valid at a fixed time can fail when the scientist chooses when to stop. Later, a colleague may discover that the record supporting the original decision omitted the comparison needed for a new question.

## The central question

> **What is the minimum evidence required to justify a scientific decision?**

The answer depends on the available actions, the cost of a mistake and the experiments a scientist can perform. In the warning-light example, even the price of checking the light can change which distinctions matter.

## Research programme

![Before a test, some models favour plan A, others favour plan B and others favour waiting. One possible result leaves six models that all favour A. The programme studies when to act, measure again or abstain, from conditional predictions and systems with memory to sequential decisions and molecular recognition.](programme/figures/scientific-evidence-overview.svg)

In this illustration, one test result rules out eight of fourteen models. The remaining six disagree about the gains from plans A and B, yet all favour A. [Enlarge the figure](programme/figures/scientific-evidence-overview.svg)

1. **Characterize evidence.** Identify which differences between models could reverse a choice.
2. **Acquire evidence.** Find the least costly observations or interventions that resolve those differences.
3. **Certify and reuse evidence.** Bound the cost of choosing incorrectly, specify when to abstain and keep a record that supports future questions.

## Research strategy

| Series | Scientific question | Selected papers and proposals | Studies |
| --- | --- | --- | ---: |
| [**FND**](papers/FND-foundations/)<br>Foundations | Which differences between predictions can change a decision? | [From Grand Tensor Theory to Scientific Evidence](papers/FND-foundations/FND-003-predictive-distinctions/) · [Conditional errors](papers/FND-foundations/FND-001-conditional-errors/) | 2 |
| [**OBS**](papers/OBS-measurement/)<br>Measurement | What does a score mean when the reference, context or measurement unit changes? | [LogiCA](papers/OBS-measurement/OBS-003-logica/) · [Node-LogiCA](papers/OBS-measurement/OBS-007-node-logica/) · [POMA](papers/OBS-measurement/OBS-004-poma/) · [Mixed-Measure MLM](papers/OBS-measurement/OBS-005-mixed-measure-mlm/) | 7 |
| [**COH**](papers/COH-consistency/)<br>Consistency | Can local predictions come from one joint distribution? | [Hodge-MLM](papers/COH-consistency/COH-004-hodge-mlm/) · [LogiCA-Indel](papers/COH-consistency/COH-005-logica-indel/) · [Diff-LogiCA](papers/COH-consistency/COH-006-diff-logica/) | 6 |
| [**IDN**](papers/IDN-identifiability/)<br>Identifiability | Which interventions distinguish mechanisms with the same observed behaviour? | [Causal-TIN](papers/IDN-identifiability/IDN-003-causal-tin/) · [MemDyn](papers/IDN-identifiability/IDN-004-memdyn/) · [Differentiable Renewal Networks](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) · [ClockCert](papers/IDN-identifiability/IDN-007-clockcert/) | 7 |
| [**BED**](papers/BED-experimental-design/)<br>Experimental design | Which test is worth its cost, and when can we stop? | [DAG-Cert](papers/BED-experimental-design/BED-001-dag-cert/) · [Discovery-Cert](papers/BED-experimental-design/BED-003-discovery-cert/) · [Policy-Cert](papers/BED-experimental-design/BED-004-policy-cert/) | 8 |
| [**TRN**](papers/TRN-transfer/)<br>Transfer | Which conclusions survive a change of population, instrument or goal? | [Phenotype-LogiCA](papers/TRN-transfer/TRN-002-phenotype-logica/) · [AbRank](papers/TRN-transfer/TRN-003-abrank/) · [BindMode](papers/TRN-transfer/TRN-004-bindmode/) · [Objective Discovery](papers/BED-experimental-design/BED-006-objective-discovery/) | 4 |

**How the papers work together.** The foundations studies define what a decision requires. Measurement, consistency and identifiability examine it in parallel. For example, [Diff-LogiCA](papers/COH-consistency/COH-006-diff-logica/) supplies predictions at different noise levels. [ClockCert](papers/IDN-identifiability/IDN-007-clockcert/) studies what the noise history reveals. The [diffusion clock study](papers/COH-consistency/COH-003-diffusion-clocks/) asks when observing that history changes whether to predict or abstain.

Experimental design puts a price on the next observation. [DAG-Cert](papers/BED-experimental-design/BED-001-dag-cert/) asks when a first step is justified even if the best final outcome is unknown. [Remember What Matters](papers/BED-experimental-design/BED-005-cert-memory/) then asks which records could save a future scientist from repeating the work. [Objective Discovery](papers/BED-experimental-design/BED-006-objective-discovery/) brings the programme back to its starting point by asking which new question is worth pursuing.

[Map of the six series](papers/README.md#how-the-series-connect) · [All research questions](papers/README.md#research-questions-across-the-series) · [Programme PDF](programme/Scientific_Evidence.pdf)

## Mathematical foundations

Fix a scientific question $q$, an observation history $h$ and a budget $B$. Let $\mathcal M(h)$ be the models consistent with the evidence and $\Pi_B$ the feasible plans. A plan can include a measurement, a response to its outcome and a stopping rule. Write $V_m(\pi)$ for its expected value after costs in model $m$.

Choose a reference plan $\pi_0$. Each model supplies one point whose coordinates are the gains of the other plans over that reference. Together they form the **set of possible comparisons**

```math
\boxed{
\mathcal{D}(h,q,B)=
\Bigl\lbrace
\big(V_m(\pi)-V_m(\pi_0)\big)_{\pi\in\Pi_B}
\,\Bigm\vert\, m\in\mathcal{M}(h)
\Bigr\rbrace.
}
```

The reference coordinate is always zero, so we omit it in the plots. A tie between plans defines a boundary. If every point lies in the region where the same plan wins, the decision is settled even when the model is unknown. If the set crosses a boundary, the size of the possible loss tells us whether that disagreement matters.

### From failure rates to decisions

Return to the laboratory. A correct prediction earns 100 points, an error earns zero and checking the light costs 10. The reference plan skips the reading and always predicts failure. Following the light means predicting failure when it is on. Reversing means predicting failure when it is off.

![Each diagonal in model space represents the same overall failure rate along that line. The 60% line maps to a segment crossing the reverse, skip and follow regions. A hypothetical linked measurement narrows it to a gold segment entirely inside the follow region.](programme/figures/decision-geometry.svg)

**Read from left to right.** Let $x$ and $y$ be failure probabilities with the light off and on. The light is on half the time, so all models on the solid line satisfy $x+y=1.2$. These models form an observational equivalence class for independent, unpaired samples. Their gains from following and reversing, relative to skipping, are $(40-100x,\,40-100y)$ points.

Suppose, for illustration, that linked records narrow $y$ to a value between 85% and 95%. Then $x$ lies between 25% and 35%. Every model on the gold segment favours following the light by **5 to 15 points** over skipping. For the circle at $(x,y)=(0.3,0.9)$, following gains 10 points and reversing loses 50.

**Now change only the price.** If a reading costs more than 20 points, all three marked models favour skipping. They still disagree about how the light relates to failure. The [worked example](programme/Foundations.md#a-small-experiment-with-three-answers) shows why the price changes the value of recovering that link.

[Enlarge the geometry figure](programme/figures/decision-geometry.svg) · [Conditions for a justified decision](programme/Foundations.md#when-is-a-claim-justified)

## Research progress

The [catalogue](papers/) contains **34 studies** across six series. Each study counts once, even when it connects several areas.

| Research record | Count | What is available |
| --- | ---: | --- |
| Manuscripts | 17 | PDFs and editable LaTeX sources |
| Research proposals | 17 | Study plans and review records |
| Public preprints | 6 | [Versioned deposits](#human-verified-preprints) included in the manuscript count |
| Source repositories | 18 | [Source revisions](programme/sources/Repositories.md) for the studies and shared infrastructure |

### Results readers can reproduce

- **Linked observations.** In the [three-model warning-light example](papers/FND-foundations/FND-001-conditional-errors/verification/) with a reading price of 10, a rule using 35 independent linked records selects the wrong plan with probability below 4.10% in each model. This bound applies to that rule and those three models.
- **Adaptive measurements.** In the [four-sensor example](papers/FND-foundations/FND-003-predictive-distinctions/verification/), a switch tells the scientist which sensor to read next. With three readings, an adaptive plan doubles the largest change in a comparison achievable with a fixed panel.
- **Evidence from timing.** In a [one-event noise model](papers/COH-consistency/COH-003-diffusion-clocks/verification/), knowing whether a bit was redrawn raises the expected reward from $3/4$ to $7/8$ when abstention is allowed. If a visible mask already reveals the event, the extra record adds nothing.

These finite examples illustrate specific assumptions. The [shared evaluation protocol](programme/Evaluation.md) sets out how to test broader claims at matched cost, error and completion rates.

### Five open research objectives

1. **Representations.** Find the smallest record that preserves the comparisons needed for a family of future questions.
2. **Consistency.** Determine when repairing incompatible local predictions improves the decision and when a shared error survives the repair.
3. **Decision identifiability.** Characterize when a scientist can [certify an action despite hidden mechanisms](papers/IDN-identifiability/IDN-008-unobservable-mechanisms/).
4. **Experimental complexity.** Match lower bounds with strategies that balance [discovery and measurement](papers/BED-experimental-design/BED-007-reveal-or-measure/) and account for [the cost of computing risk](papers/BED-experimental-design/BED-008-risk-computation/).
5. **Scientific memory and discovery.** Determine what to retain when the next objective is unknown and how to evaluate questions proposed from that record.

## Human-verified preprints

The maintainer’s [verification label](contributing/PUBLICATION_GUIDE.md#preprint-verification) applies to the linked version. Each paper ID opens its research record and editable files.

| Paper ID | Work | Target journal or conference | Preprint |
| --- | --- | --- | --- |
| [GSE-OBS-003](papers/OBS-measurement/OBS-003-logica/) | LogiCA | [TMLR](https://www.jmlr.org/tmlr/) | [arXiv 2606.18703v2](https://arxiv.org/abs/2606.18703v2) |
| [GSE-OBS-004](papers/OBS-measurement/OBS-004-poma/) | POMA | [Nat. Mach. Intell.](https://www.nature.com/natmachintell/) | [arXiv 2611.40569v2](https://arxiv.org/abs/2611.40569v2) |
| [GSE-IDN-004](papers/IDN-identifiability/IDN-004-memdyn/) | MemDyn | [SIAM J. Appl. Dyn. Syst.](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) | [Zenodo 25553088](https://doi.org/10.5281/zenodo.25553088) |
| [GSE-IDN-006](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) | Differentiable Renewal Networks | [Nat. Comput. Sci.](https://www.nature.com/natcomputsci/) | [arXiv 2612.16195v1](https://arxiv.org/abs/2612.16195v1) |
| [BED-001](papers/BED-experimental-design/BED-001-dag-cert/) | DAG-Cert | [ICLR](https://iclr.cc/) | [arXiv 2612.02877v1](https://arxiv.org/abs/2612.02877v1) |
| [GSE-TRN-003](papers/TRN-transfer/TRN-003-abrank/) | AbRank | [NeurIPS](https://neurips.cc/) | [arXiv 2506.17857v3](https://arxiv.org/abs/2506.17857v3) |

## Applications

- **Biological foundation models.** [POMA](papers/OBS-measurement/OBS-004-poma/) asks how measuring one quantity changes the expected value of measuring another.
- **Systems with memory.** [MemDyn](papers/IDN-identifiability/IDN-004-memdyn/) studies how to distinguish a persistent effect from a strong ongoing interaction. [Differentiable Renewal Networks](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) examines what a model must preserve to recover the sensitivity of a trajectory to its parameters.
- **Molecular recognition.** [AbRank](papers/TRN-transfer/TRN-003-abrank/) separates selection under a fixed budget from transfer across measurement formats. [BindMode](papers/TRN-transfer/TRN-004-bindmode/) asks how much of a performance change comes from differences in the available observations.
- **Sequential experimentation.** The proposed [thermal chamber test](programme/Evaluation.md#three-common-evaluations) asks whether a scientist can distinguish a biased sensor from an omitted interaction before choosing a control policy.

## Relationship to Grand Tensor Theory

[Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) and GSE approach a common problem from different directions.

| | Grand Tensor Theory | Geometry of Scientific Evidence |
| --- | --- | --- |
| Central question | How can persistent physical structure arise from interactions? | How can observations justify a scientific decision? |
| Mathematical object | Renewal Grand Tensor | Set of possible plan comparisons |
| Operation | Interaction and renewal | Observation, intervention and choice |
| Distinctions to preserve | Differences in observable futures | Differences in the value of feasible plans |
| Long-term aim | Explain the emergence of physical structure | Explain what evidence supports decisions and discovery |

[GSE-FND-003](papers/FND-foundations/FND-003-predictive-distinctions/) studies the connection. Suppose each observable event has a cost-free plan that pays one unit when the event occurs and zero otherwise. Its expected gain over a zero-payoff plan is the event probability. Preserving all such comparisons recovers predictive agreement for the permitted experiments. A narrower set of scientific questions may require much less information.

[AI-MathPhys](https://github.com/AI-MathPhys) · [AI-SysBio](https://github.com/AI-SysBio) · [Sources and related work](programme/sources/)

> **How much of the world must a scientist understand before knowing what to do next?**

## Contact and contributing

[Contributing](contributing/) · [Editing a manuscript](contributing/tools/README.md#editing-a-manuscript) · [Publication and review](contributing/PUBLICATION_GUIDE.md)

Programme lead · [Aurélien Pélissier](mailto:aurelien.pelissier.38@gmail.com)

This project uses the [MIT License](LICENSE). Imported manuscripts, data and third-party materials retain their existing copyright notices and license terms. See the [source map](programme/sources/) and each study’s provenance record.
