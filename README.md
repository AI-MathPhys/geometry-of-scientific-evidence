# The Geometry of Scientific Evidence

*From local predictions to experiments, decisions and discovery*

[Research programme (PDF)](output/pdf/Scientific_Evidence.pdf) · [Foundations](programme/Foundations.md) · [Series map](papers/README.md#how-the-series-connect) · [Paper catalogue](papers/) · [Source repositories](companions/) · [Shared tests](programme/Evaluation.md) · [Publication guide](PUBLICATION_GUIDE.md)

**When can two models disagree about the world and still recommend the same experiment?**

We study which differences between models could change a decision, what it costs to resolve them and which observations a future scientist will need to check the choice.

![Before a test, some models favour plan A, others favour plan B and others favour waiting. One possible result leaves six models that all favour A. The programme studies when to act, measure again or abstain, from conditional predictions and systems with memory to sequential decisions and molecular recognition.](assets/scientific-evidence-overview.svg)

[View the full-size figure](assets/scientific-evidence-overview.svg) · [How to compare plans](programme/Foundations.md#plans-worlds-and-comparisons)

In this illustration, each dot gives one model’s expected gains from plans A and B relative to waiting. The test rules out eight of fourteen models. The six that remain disagree about the size of the gains, yet all six favour A.

## Research programme

[All 34 papers and proposals](papers/) · 17 manuscripts with [editable LaTeX projects](tools/README.md#editing-a-manuscript) and PDFs, plus 17 proposals. Each work has one permanent ID, including earlier publications.

| Series | Research area | Existing foundations |
| --- | --- | --- |
| [**FND**](papers/FND-foundations/) | Operational foundations of scientific evidence | [Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory)<br>[GSE-FND-003](papers/FND-foundations/FND-003-predictive-distinctions/) · From prediction to scientific evidence<br>[Decision theory and information theory](programme/Foundations.md) |
| [**OBS**](papers/OBS-measurement/) | Probabilistic representations and measurement | [GSE-OBS-003](papers/OBS-measurement/OBS-003-logica/) · LogiCA<br>[GSE-OBS-004](papers/OBS-measurement/OBS-004-poma/) · POMA<br>[GSE-OBS-005](papers/OBS-measurement/OBS-005-mixed-measure-mlm/) · Mixed-Measure MLM<br>[GSE-OBS-006](papers/OBS-measurement/OBS-006-calibrated-logica/) · Calibrated-LogiCA<br>[GSE-OBS-007](papers/OBS-measurement/OBS-007-node-logica/) · Node-LogiCA |
| [**COH**](papers/COH-consistency/) | Geometry and consistency of conditional predictions | [GSE-COH-004](papers/COH-consistency/COH-004-hodge-mlm/) · Hodge-MLM<br>[GSE-COH-005](papers/COH-consistency/COH-005-logica-indel/) · LogiCA-Indel<br>[GSE-COH-006](papers/COH-consistency/COH-006-diff-logica/) · Diff-LogiCA |
| [**IDN**](papers/IDN-identifiability/) | Identifiability, mechanisms and interventions | [GSE-IDN-003](papers/IDN-identifiability/IDN-003-causal-tin/) · Causal-TIN<br>[GSE-IDN-004](papers/IDN-identifiability/IDN-004-memdyn/) · MemDyn<br>[GSE-IDN-006](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) · Differentiable Renewal Networks<br>[GSE-IDN-007](papers/IDN-identifiability/IDN-007-clockcert/) · ClockCert |
| [**BED**](papers/BED-experimental-design/) | Experimental design and decision certification | [BED-001](papers/BED-experimental-design/BED-001-dag-cert/) · DAG-Cert<br>[BED-002](papers/BED-experimental-design/BED-002-bayesian-calibration/) · Question reuse under selective measurement<br>[BED-003](papers/BED-experimental-design/BED-003-discovery-cert/) · Discovery-Cert<br>[BED-004](papers/BED-experimental-design/BED-004-policy-cert/) · Policy-Cert<br>[BED-005](papers/BED-experimental-design/BED-005-cert-memory/) · Remember What Matters<br>[BED-006](papers/BED-experimental-design/BED-006-objective-discovery/) · Objective Discovery |
| [**TRN**](papers/TRN-transfer/) | Evidence transfer, memory and scientific discovery | [GSE-TRN-002](papers/TRN-transfer/TRN-002-phenotype-logica/) · Phenotype-LogiCA<br>[GSE-TRN-003](papers/TRN-transfer/TRN-003-abrank/) · AbRank<br>[GSE-TRN-004](papers/TRN-transfer/TRN-004-bindmode/) · BindMode<br>[BED-005](papers/BED-experimental-design/BED-005-cert-memory/) · Remember What Matters<br>[BED-006](papers/BED-experimental-design/BED-006-objective-discovery/) · Objective Discovery |

## Three questions from DAG-Cert

How much of a search must we reveal, which decisions are identifiable and how much effort should we spend computing the risk? The [archive comparison](programme/DAG-Cert.md) connects the extended manuscript to three proposals.

- **BED-007** · [When to Reveal and When to Measure](papers/BED-experimental-design/BED-007-reveal-or-measure/paper/proposal.md)
- **GSE-IDN-008** · [Which Decisions Survive Unobservable Mechanisms?](papers/IDN-identifiability/IDN-008-unobservable-mechanisms/paper/proposal.md)
- **BED-008** · [When Is a Tighter Risk Bound Worth Computing?](papers/BED-experimental-design/BED-008-risk-computation/paper/proposal.md)

## A small experiment with three answers

A laboratory knows how often a warning light comes on and how often a device fails. The two lists have lost their common identifiers. The light could signal trouble, successful cooling or nothing at all. Another million unlinked records would leave the choice unresolved. Which information should the laboratory pay to recover?

The light is on half the time. The overall failure rate is 60%. A correct prediction earns 100 points, an error earns zero, and checking the light costs 10. Following the light means predicting failure when it is on. Skipping it means always predicting failure.

| World | Failure probability, light off / on | Skip | Follow | Reverse |
| --- | --- | ---: | ---: | ---: |
| Direct | 30% / 90% | 60 | **70** | 10 |
| Unrelated | 60% / 60% | **60** | 40 | 40 |
| Reversed | 90% / 30% | 60 | 10 | **70** |

![For a low reading price, three internally consistent models with matching marginal rates recommend following the light, skipping it or reversing it. Above 20 points, all recommend skipping.](assets/price-of-evidence.svg)

All three probability models are internally consistent. The first and third even agree on the value of buying a reading. They disagree on how to use the answer. At a price above 20 points, all three choose the same plan.

**What resolves the disagreement?** At price 10 a fixed audit of 35 independent linked records selects the wrong plan with probability below 4.10% in each of these three worlds. The [first study](papers/FND-foundations/FND-001-conditional-errors/) gives the [exact calculation](papers/FND-foundations/FND-001-conditional-errors/verification/), its assumptions and the impossibility result for independent unpaired samples. This illustration makes no claim about the optimal audit size or a trained model.

## From predictive histories to scientific decisions

[Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) groups histories by what future experiments can distinguish. Here we ask which of those distinctions matter for a question $q$, given the evidence $h$ and budget $B$. A plan $\pi$ can include a measurement, a response to its outcome and a stopping decision. Write $V_m(\pi)$ for the expected net value of that plan in world $m$.

Pick one feasible reference plan $\pi_0$. Each world still consistent with the evidence supplies one vector of comparisons. Together they form the set

$$
\mathcal D(h,q,B)=
\left\{\big(V_m(\pi)-V_m(\pi_0)\big)_{\pi\in\Pi_B}
\ \middle|\ m\in\mathcal M(h)\right\}.
$$

A tie between two plans defines a boundary in this space. If the possible comparisons all lie on one side of it, a scientist may know which plan is better while remaining uncertain about both outcomes. The [foundations note](programme/Foundations.md) explains when preserving comparisons recovers the predictive equivalence of the Grand Tensor and when a smaller record suffices.

In [From Grand Tensor Theory to Scientific Evidence](papers/FND-foundations/FND-003-predictive-distinctions/), a switch tells a scientist which sensor to read next. With three readings the choice of sensor doubles the largest change in a comparison relative to a fixed panel. The [exact calculation](papers/FND-foundations/FND-003-predictive-distinctions/verification/) checks all five budgets.

**Open objective.** Find the least costly record that preserves the relevant comparisons across a family of future questions. Determine which gaps can be closed by querying a model, which require independent measurements and which cannot be resolved with the available interventions.

## How the areas connect

**What does a score measure?** [LogiCA](papers/OBS-measurement/OBS-003-logica/) keeps context-dependent token probabilities available for inspection. [POMA](papers/OBS-measurement/OBS-004-poma/) extends the question to structured numerical outputs. [Calibrated-LogiCA](papers/OBS-measurement/OBS-006-calibrated-logica/) and [Mixed-Measure MLM](papers/OBS-measurement/OBS-005-mixed-measure-mlm/) ask how references, sampling and units affect the interpretation. [The graph study](papers/OBS-measurement/OBS-002-graph-context/) asks whether the extra information in [Node-LogiCA](papers/OBS-measurement/OBS-007-node-logica/) justifies its cost once we account for which cases have a graph.

**When should two paths agree?** [Hodge-MLM](papers/COH-consistency/COH-004-hodge-mlm/) tests whether local predictions can fit one joint law. [LogiCA-Indel](papers/COH-consistency/COH-005-logica-indel/) raises a new problem when edits change length. In [Diff-LogiCA](papers/COH-consistency/COH-006-diff-logica/) an intermediate state can legitimately carry information. [ClockCert](papers/IDN-identifiability/IDN-007-clockcert/) studies observations of the noise process. The [clock study](papers/COH-consistency/COH-003-diffusion-clocks/) gives an [exact example](papers/COH-consistency/COH-003-diffusion-clocks/verification/) where keeping the event history helps under replacement noise and adds nothing under a monotone mask.

**When do forecasts hide mechanisms?** [Causal-TIN](papers/IDN-identifiability/IDN-003-causal-tin/) separates predictive dependence from intervention response. [MemDyn](papers/IDN-identifiability/IDN-004-memdyn/) studies how memory and interaction strength can lead to similar observations. [Differentiable Renewal Networks](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) distinguishes preserving a trajectory from preserving its parameter sensitivity. [The observation-time study](papers/IDN-identifiability/IDN-002-observation-times/) asks which of those distinctions a decision requires.

**What is worth measuring again?** [Phenotype-LogiCA](papers/TRN-transfer/TRN-002-phenotype-logica/) and [AbRank](papers/TRN-transfer/TRN-003-abrank/) motivate tests across changed objectives and measurement formats. [BindMode](papers/TRN-transfer/TRN-004-bindmode/) asks what carries over when both the population and the available measurements change. [GSE-TRN-001](papers/TRN-transfer/TRN-001-ranking-transfer/) investigates what the old ranking still determines. [BED-005](papers/BED-experimental-design/BED-005-cert-memory/) asks how much later verification a stored record saves. [BED-006](papers/BED-experimental-design/BED-006-objective-discovery/) asks which new question repays its cost.

## Human-verified preprints

The programme maintainer designates the six linked preprints as **Human-verified**. The label applies to the deposit shown here. All other [catalogue entries](papers/) are **Unverified**. Review of a later draft is recorded separately. The [catalogue](papers/) lists authorship and target venues for all 34 studies. See the [venue guide](PUBLICATION_GUIDE.md#publication-venues) for conference proceedings and journal recommendations.

| Paper ID | Work | Preprint | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- |
| [GSE-OBS-003](papers/OBS-measurement/OBS-003-logica/) | LogiCA | [arXiv 2606.18703v2](https://arxiv.org/abs/2606.18703v2) | Yanjun Shao et al. · AI-assisted | [Human-verified](https://arxiv.org/abs/2606.18703v2) | [TMLR](https://www.jmlr.org/tmlr/) |
| [GSE-OBS-004](papers/OBS-measurement/OBS-004-poma/) | POMA | [arXiv 2611.40569v2](https://arxiv.org/abs/2611.40569v2) | Aurelien Pelissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2611.40569v2) | [Nat. Mach. Intell.](https://www.nature.com/natmachintell/) |
| [GSE-IDN-004](papers/IDN-identifiability/IDN-004-memdyn/) | MemDyn | [Zenodo 25553088](https://doi.org/10.5281/zenodo.25553088) | Aurelien Pelissier · AI-assisted | [Human-verified](https://doi.org/10.5281/zenodo.25553088) | [SIAM J. Appl. Dyn. Syst.](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) |
| [GSE-IDN-006](papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) | Differentiable Renewal Networks | [arXiv 2612.16195v1](https://arxiv.org/abs/2612.16195v1) | Aurélien Pélissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2612.16195v1) | [Nat. Comput. Sci.](https://www.nature.com/natcomputsci/) |
| [BED-001](papers/BED-experimental-design/BED-001-dag-cert/) | DAG-Cert | [arXiv 2612.02877v1](https://arxiv.org/abs/2612.02877v1) | Aurelien Pelissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2612.02877v1) | [ICLR](https://iclr.cc/) |
| [GSE-TRN-003](papers/TRN-transfer/TRN-003-abrank/) | AbRank | [Zenodo 25510667](https://doi.org/10.5281/zenodo.25510667) | Aurelien Pelissier et al. | [Human-verified](https://doi.org/10.5281/zenodo.25510667) | [NeurIPS](https://neurips.cc/) |

## Research and verification

Start with the paired-record example and the [BED evaluation protocol](draft_notes/Joint_Evaluation.md). The shared [thermal chamber](https://github.com/AI-MathPhys/thermal-chamber-bench) separates sensor bias, missing dynamics and drift. Compare test selection methods under the same independent rule for endorsement. Report false endorsements, completion, abstention, regret and cost together. A Bayesian estimate can help choose the next measurement. Defending a repeated-sampling guarantee requires its own argument.

[Source map and prior work](SOURCES.md) · [Registry](registry.json) · [Research tools](tools/) · [Templates](templates/)

The [publication guide](PUBLICATION_GUIDE.md) records authorship, proof coverage and review separately. **Every new manuscript version requires human review before release.** Earlier works retain their authorship and publication history. Some sources require private access.

Programme lead and contact · [Aurélien Pélissier](mailto:aurelien.pelissier.38@gmail.com) · [AI-MathPhys](https://github.com/AI-MathPhys) · [AI-SysBio](https://github.com/AI-SysBio)

## License

This project uses the [MIT License](LICENSE). Imported manuscripts, data and third-party materials retain their existing copyright notices and license terms. See the [source map](SOURCES.md) and each study’s provenance record.
