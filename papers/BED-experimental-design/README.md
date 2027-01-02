# BED · Experimental design and decision certification

[Programme](../../README.md) · [All papers](../README.md) · [Original proposal](../../programme/archive/original-bed/Research_Programme.pdf) · [Source](../../programme/archive/original-bed/Research_Programme.tex) · [Protocol](Evaluation.md) · [Review guide](../../contributing/PUBLICATION_GUIDE.md)

**Which experiment could change the decision?** A laboratory can afford one more test before it commits to a cooling system. It could repeat a noisy measurement, check the sensor against a reference or try the fan under a higher load. The best test depends on which uncertainty could reverse the choice. If the lab replaces the sensor next month, the evidence it kept will determine how much of that work it must repeat.

This programme studies how to choose experiments, establish when the evidence justifies a decision and reuse that evidence when circumstances change. A Bayesian model can estimate the value of another observation. Each paper also specifies what would justify acting on the result, including when to seek independent evidence or abstain.

[![Six connected studies. Objective discovery identifies a question. Discovery and calibration inform a first commitment. A policy responds to feedback. Memory preserves evidence for future mechanisms and objectives.](../../programme/archive/original-bed/programme.png)](../../programme/archive/original-bed/Research_Programme.pdf#page=4)

## Six original studies

Each paper has its own folder in this series. [BED-005](BED-005-cert-memory/) and [BED-006](BED-006-objective-discovery/) also appear in [TRN](../TRN-transfer/). BED-002 now studies question reuse under selective measurement. The original sensor-bias investigation remains linked as historical work.

Open an ID for the abstract, comparisons and review questions. The target column gives the recommended venue. Each paper page explains when to choose the journal alternative. The original conference plans appear below.

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [BED-001](BED-001-dag-cert/) | **DAG-Cert** · Certify the Decision, Not the Outcome | [PDF](BED-001-dag-cert/paper/main.pdf) · [LaTeX](BED-001-dag-cert/paper/tex/main.tex) | Preprint | Aurelien Pelissier · AI-assisted | [Human-verified](https://arxiv.org/abs/2612.02877v1) | [ICLR](https://iclr.cc/) |
| [BED-002](BED-002-bayesian-calibration/) | The Cost of Reusing Questions Under Selective Measurement | [PDF](BED-002-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.pdf) · [LaTeX](BED-002-bayesian-calibration/paper/tex/main.tex) | Unified draft | Aurélien Pélissier (provisional) | Unverified | [NeurIPS](https://neurips.cc/) |
| [BED-003](BED-003-discovery-cert/) | **Discovery-Cert** · Discover What Matters | [PDF](BED-003-discovery-cert/paper/main.pdf) · [LaTeX](BED-003-discovery-cert/paper/tex/main.tex) | Working draft | Aurélien Pélissier | Unverified | [ICML](https://icml.cc/) |
| [BED-004](BED-004-policy-cert/) | **Policy-Cert** · Certify the Policy, Not the Trajectory | [PDF](BED-004-policy-cert/paper/main.pdf) · [LaTeX](BED-004-policy-cert/paper/tex/main.tex) | Working draft | Aurélien Pélissier | Unverified | [ICML](https://icml.cc/) |
| [BED-005](BED-005-cert-memory/) | Remember What Matters | [Proposal, p. 9](../../programme/archive/original-bed/Research_Programme.pdf#page=9) | Proposal | Aurélien Pélissier (proposal) | Unverified | [NeurIPS](https://neurips.cc/) |
| [BED-006](BED-006-objective-discovery/) | Objective Discovery | [Proposal, p. 10](../../programme/archive/original-bed/Research_Programme.pdf#page=10) | Proposal | Aurélien Pélissier (proposal) | Unverified | [ICLR](https://iclr.cc/) |

## New proposals from DAG-Cert

How much of a search must we reveal, which decisions are identifiable and how much effort should we spend computing the risk? The extended DAG-Cert manuscript motivates two studies in BED and one in IDN.

[Archived mathematics and evidence](../../programme/research-notes/dag-cert/README.md) · [Comparison of 146 numbered results](../../programme/research-notes/dag-cert/results.csv)

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [BED-007](BED-007-reveal-or-measure/) | When to Reveal and When to Measure | [Proposal](BED-007-reveal-or-measure/paper/proposal.md) · [Checks](BED-007-reveal-or-measure/verification/) | Proposal | AI planned | Unverified | [COLT](https://learningtheory.org/) |
| [BED-008](BED-008-risk-computation/) | When Is a Tighter Risk Bound Worth Computing? | [Proposal](BED-008-risk-computation/paper/proposal.md) · [Checks](BED-008-risk-computation/verification/) | Proposal | AI planned | Unverified | [UAI](https://www.auai.org/) |

The companion proposal [GSE-IDN-008](../IDN-identifiability/IDN-008-unobservable-mechanisms/) in IDN examines what an experiment can identify before either cost is incurred. Each proposal has its own mathematical argument, tests and publication criteria.

## Conference plans and review

| Study | Conference plan | First task | Starting material | Next review |
| --- | --- | --- | --- | --- |
| BED-001 | ICLR (possible revision) | Reproduce the preprint results | [arXiv:2612.02877v1](https://arxiv.org/abs/2612.02877v1) · [Working PDF](BED-001-dag-cert/paper/main.pdf) · [LaTeX](BED-001-dag-cert/paper/tex/main.tex) · [Code](https://github.com/AI-MathPhys/dag-cert/tree/4ad9933337e2e5cfbd36c0c409bff8edc76a751b) | [Pending](BED-001-dag-cert/review/human.md) |
| BED-002 | NeurIPS / ICLR | Evaluate the unified theory and its empirical limits | [PDF](BED-002-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.pdf) · [LaTeX](BED-002-bayesian-calibration/paper/tex/main.tex) · [Research archive](BED-002-bayesian-calibration/research-archive/) | [Pending](BED-002-bayesian-calibration/review/unified-human.md) |
| BED-003 | ICML | Audit the working manuscript | [PDF](BED-003-discovery-cert/paper/main.pdf) · [LaTeX](BED-003-discovery-cert/paper/tex/main.tex) · [Code](https://github.com/AI-MathPhys/discovery-cert/tree/ea9c10e513759b7e5d63c13951c8b24877b3b85b) | [Pending](BED-003-discovery-cert/review/human.md) |
| BED-004 | ICML | Audit the working manuscript | [PDF](BED-004-policy-cert/paper/main.pdf) · [LaTeX](BED-004-policy-cert/paper/tex/main.tex) · [Code](https://github.com/AI-MathPhys/policy-cert/tree/263e12f07279b4ac96b4a80ff1730c92abeb421e) | [Pending](BED-004-policy-cert/review/human.md) |
| BED-005 | NeurIPS | Plan the archive study | [Proposal, p. 9](../../programme/archive/original-bed/Research_Programme.pdf#page=9) | [Pending](BED-005-cert-memory/review/human.md) |
| BED-006 | ICLR | Design a held-out evaluation | [Proposal, p. 10](../../programme/archive/original-bed/Research_Programme.pdf#page=10) | [Pending](BED-006-objective-discovery/review/human.md) |

## Using the records

The [guide](../../contributing/PUBLICATION_GUIDE.md#paper-folders) explains how the folders grow. “Pending” concerns the next version tracked here and makes no claim about prior review elsewhere. Keep links to prior publications distinct from new submission records.

Use [Paper 3's discovery archive](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/results/discovery_campaign_archive.jsonl) and [Paper 4's policy archive](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/results/taubench_campaign_archive.jsonl) to develop Paper 5. Reserve new campaigns and hidden tasks for evaluation. Paper 6 needs an archive frozen before downstream questions are revealed.

## Links across the programme

| Paper ID | Work | Read | Status | Authorship | Verification | Target venue |
| --- | --- | --- | --- | --- | --- | --- |
| [GSE-IDN-007](../IDN-identifiability/IDN-007-clockcert/) | ClockCert: Anytime-Valid Certification and Non-Markovian Bridge Design for Discrete Diffusion | [PDF](../IDN-identifiability/IDN-007-clockcert/paper/main.pdf) · [LaTeX](../IDN-identifiability/IDN-007-clockcert/paper/tex/main.tex) | Manuscript | Aurélien Pélissier | Unverified | [NeurIPS](https://neurips.cc/) |
| [GSE-IDN-008](../IDN-identifiability/IDN-008-unobservable-mechanisms/) | Which Decisions Survive Unobservable Mechanisms? | [Proposal](../IDN-identifiability/IDN-008-unobservable-mechanisms/paper/proposal.md) · [Checks](../IDN-identifiability/IDN-008-unobservable-mechanisms/verification/) | Proposal | AI planned | Unverified | [JRSS B](https://academic.oup.com/jrsssb/pages/about) |

ClockCert asks when a certificate remains valid if the observer chooses when to stop. Compare the history available to the observer with the history available to the policy in BED-004.

The [foundations study](../FND-foundations/) asks how to check model advice. [Measurement](../OBS-measurement/) tests when extra context is worth paying for. [Identifiability](../IDN-identifiability/) separates inaccessible information from omitted mechanisms. [Transfer](../TRN-transfer/) provides future questions for the archive studies.
