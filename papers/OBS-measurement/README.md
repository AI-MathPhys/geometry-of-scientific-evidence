# OBS · Probabilistic representations and measurement

[Programme](../../README.md) · [All papers](../README.md) · [Sources](../../programme/sources/Repositories.md) · [Shared tests](../../programme/Evaluation.md)

**What does a model score mean when the reference population or the observed context changes?**

A model can produce a sharper score after receiving context even when a change of units or of the reference population makes that score difficult to compare. [LogiCA](OBS-003-logica/) retains token-level outputs, [POMA](OBS-004-poma/) extends the measurement space, and [Node-LogiCA](OBS-007-node-logica/) changes the information available at prediction time.

**Common experiment.** Freeze the cases and decision rule. First change only the unit or marginal reference. Then allow a graph to be purchased on selected cases. [Calibrated-LogiCA](OBS-006-calibrated-logica/) and [Mixed-Measure MLM](OBS-005-mixed-measure-mlm/) motivate checks of the first change. Test the second against the availability flag alone.

**Boundary with [BED-002](../BED-experimental-design/BED-002-bayesian-calibration/).** BED asks if the question chosen for universal access is still usable under limited access. Here the costs come from estimating a reference or acquiring a particular type of input.

## Manuscripts and proposals

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [GSE-OBS-003](OBS-003-logica/) | **LogiCA** · Contextualizing Biological Language Models Across Modalities via Logit-Space Contrastive Alignment | [PDF](OBS-003-logica/paper/main.pdf) · [LaTeX](OBS-003-logica/paper/tex/main.tex) | Preprint | Yanjun Shao et al. · AI-assisted | [Human-verified](https://arxiv.org/abs/2606.18703v2) | [TMLR](https://www.jmlr.org/tmlr/) |
| [GSE-OBS-004](OBS-004-poma/) | **POMA** · Probabilistic Output-Space Multimodal Alignment for Biological Foundation Models | [PDF](OBS-004-poma/paper/main.pdf) · [LaTeX](OBS-004-poma/paper/tex/main.tex) | Preprint | Aurelien Pelissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2611.40569v2) | [Nat. Mach. Intell.](https://www.nature.com/natmachintell/) |
| [GSE-OBS-007](OBS-007-node-logica/) | **Node-LogiCA** · NodeLogiCA: Node-Preserving Graph Conditioning of Foundation Models in Native Logit Space | [PDF](OBS-007-node-logica/paper/main.pdf) · [LaTeX](OBS-007-node-logica/paper/tex/main.tex) | Anonymous draft | Anonymous · AI-assisted | Unverified | [ICLR](https://iclr.cc/) |
| [GSE-OBS-005](OBS-005-mixed-measure-mlm/) | **Mixed-Measure MLM** · Measure-Invariant Masked Probabilistic Modeling for Heterogeneous Discrete–Continuous Scientific Data | [Proposal](OBS-005-mixed-measure-mlm/paper/proposal.md) | Research proposal | Aurélien Pélissier (proposal) | Unverified | [ICML](https://icml.cc/) |
| [GSE-OBS-006](OBS-006-calibrated-logica/) | **Calibrated-LogiCA** · Calibration-Preserving Logit-Space Contrastive Alignment under Long-Tailed Imbalance and Positive-Unlabeled Mismatches | [Proposal](OBS-006-calibrated-logica/paper/proposal.md) | Research proposal | Aurélien Pélissier (proposal) | Unverified | [NeurIPS](https://neurips.cc/) |
| [GSE-OBS-001](OBS-001-reference-data/) | How Much Reference Data Makes an Aligned Score Portable? | [Plan](OBS-001-reference-data/) | Proposal | AI planned | Unverified | [JRSS B](https://academic.oup.com/jrsssb/pages/about) |
| [GSE-OBS-002](OBS-002-graph-context/) | When Is Graph Context Worth Acquiring? | [Plan](OBS-002-graph-context/) | Proposal | AI planned | Unverified | [ICML](https://icml.cc/) |

Open a paper ID for the research question, sources and version history. A pending review concerns the next revision.

## Related papers in TRN and IDN

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [GSE-TRN-004](../TRN-transfer/TRN-004-bindmode/) | BindMode: Dual-Space Asymmetric Binding-Mode Transport Across General Protein and Immune Interfaces | [PDF](../TRN-transfer/TRN-004-bindmode/paper/main.pdf) · [LaTeX](../TRN-transfer/TRN-004-bindmode/paper/tex/main.tex) | Manuscript | Aurelien Pelissier et al. | Unverified | [NeurIPS](https://neurips.cc/) |
| [GSE-IDN-008](../IDN-identifiability/IDN-008-unobservable-mechanisms/) | Which Decisions Survive Unobservable Mechanisms? | [Proposal](../IDN-identifiability/IDN-008-unobservable-mechanisms/paper/proposal.md) · [Checks](../IDN-identifiability/IDN-008-unobservable-mechanisms/verification/) | Proposal | AI planned | Unverified | [JRSS B](https://academic.oup.com/jrsssb/pages/about) |

BindMode connects [the cost of graph context](OBS-002-graph-context/) to [transfer](../TRN-transfer/). A change in which cases have structural measurements can look like a change in how well a prediction transfers.

[GSE-IDN-008](../IDN-identifiability/IDN-008-unobservable-mechanisms/) asks which actions still admit a certificate when a shared offset makes part of the mechanism invisible.
