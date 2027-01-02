# IDN · Identifiability, mechanisms and interventions

[Programme](../../README.md) · [All papers](../README.md) · [Sources](../../programme/sources/Repositories.md) · [Shared tests](../../programme/Evaluation.md)

**Which observations distinguish mechanisms that recommend different interventions?**

Two explanations can forecast the same trajectory while disagreeing about a new intervention. [Causal-TIN](IDN-003-causal-tin/) motivates the distinction between predictive dependence and intervention response. [MemDyn](IDN-004-memdyn/) suggests controlled examples in which interaction strength and memory can compensate for each other.

**Common experiment.** Hold the observed histories fixed. Vary which intervention is permitted in the first study and which times are observed in the second. [Differentiable Renewal Networks](IDN-006-differentiable-renewal-networks/) supplies the distinction between preserving an output and preserving its parameter derivative. The decision may require neither full reconstruction nor every derivative.

**Boundary with [BED-003](../BED-experimental-design/BED-003-discovery-cert/).** Begin with a specified family and an exact observation law. BED-003 adds uncertainty about mechanisms outside that family.

[GSE-IDN-008](IDN-008-unobservable-mechanisms/) asks when a decision is identifiable even if no instrument can recover each payoff. Its [source comparison](../../programme/research-notes/dag-cert/README.md) connects measurement design to sequential stopping.

## Manuscripts and proposals

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [GSE-IDN-004](IDN-004-memdyn/) | MemDyn: Learning Interacting Dynamical Systems with Source-Isolated Adaptive Memory | [PDF](IDN-004-memdyn/paper/main.pdf) · [LaTeX](IDN-004-memdyn/paper/tex/main.tex) | Preprint | Aurelien Pelissier · AI-assisted | [Human-verified](https://doi.org/10.5281/zenodo.25553088) | [SIAM J. Appl. Dyn. Syst.](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) |
| [GSE-IDN-006](IDN-006-differentiable-renewal-networks/) | Differentiable Renewal Networks for Learning Interpretable Non-Markovian Dynamics | [PDF](IDN-006-differentiable-renewal-networks/paper/main.pdf) · [LaTeX](IDN-006-differentiable-renewal-networks/paper/tex/main.tex) | Preprint | Aurélien Pélissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2612.16195v1) | [Nat. Comput. Sci.](https://www.nature.com/natcomputsci/) |
| [GSE-IDN-007](IDN-007-clockcert/) | ClockCert: Anytime-Valid Certification and Non-Markovian Bridge Design for Discrete Diffusion | [PDF](IDN-007-clockcert/paper/main.pdf) · [LaTeX](IDN-007-clockcert/paper/tex/main.tex) | Manuscript | Aurélien Pélissier | Unverified | [NeurIPS](https://neurips.cc/) |
| [GSE-IDN-003](IDN-003-causal-tin/) | **Causal-TIN** · Identifiable Sample-Specific Token Interaction Networks: Separating Self-Leakage, Markov Blankets, and Interventional Graphs in Masked Decoders | [Proposal](IDN-003-causal-tin/paper/proposal.md) | Research proposal | Aurélien Pélissier (proposal) | Unverified | [ICML](https://icml.cc/) |
| [GSE-IDN-001](IDN-001-intervention-menus/) | Which Interventions Distinguish Otherwise Equivalent Explanations? | [Plan](IDN-001-intervention-menus/) | Proposal | AI planned | Unverified | [J. Causal Inference](https://www.degruyterbrill.com/journal/key/jci/html) |
| [GSE-IDN-002](IDN-002-observation-times/) | Which Observation Times Preserve the Value of an Intervention? | [Plan](IDN-002-observation-times/) | Proposal | AI planned | Unverified | [SIAM J. Appl. Dyn. Syst.](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) |
| [GSE-IDN-008](IDN-008-unobservable-mechanisms/) | Which Decisions Survive Unobservable Mechanisms? | [Proposal](IDN-008-unobservable-mechanisms/paper/proposal.md) · [Checks](IDN-008-unobservable-mechanisms/verification/) | Proposal | AI planned | Unverified | [JRSS B](https://academic.oup.com/jrsssb/pages/about) |

Open a paper ID for the research question, sources and version history. A pending review concerns the next revision.
