# BED · Bayesian Experimental Design for Scientific Decisions

[Programme](../../README.md) · [All studies](../README.md) · [Original proposal](../../draft_notes/Research_Programme.pdf) · [Source](../../draft_notes/Research_Programme.tex) · [Protocol](../../draft_notes/Joint_Evaluation.md) · [Review guide](../../PUBLICATION_GUIDE.md)

**Which experiment could change the decision?** A laboratory can afford one more test before it commits to a cooling system. It could repeat a noisy measurement, check the sensor against a reference or try the fan under a higher load. The best test depends on which uncertainty could reverse the choice. If the lab replaces the sensor next month, the evidence it kept will determine how much of that work it must repeat.

This programme studies how to choose experiments, establish when the evidence justifies a decision and reuse that evidence when circumstances change. A Bayesian model can estimate the value of another observation. Each paper also specifies what would justify acting on the result, including when to seek independent evidence or abstain.

[![Six connected studies. Objective discovery identifies a question. Discovery and calibration inform a first commitment. A policy responds to feedback. Memory preserves evidence for future mechanisms and objectives.](../../draft_notes/programme.png)](../../draft_notes/Research_Programme.pdf#page=4)

## Six original studies

The six established directories remain at their original paths. This protects archived references and reproduction commands. BED-002 now studies question reuse under selective measurement. The original sensor-bias investigation remains linked as historical work.

Each ID belongs to one study across revisions. Open a title for the scope, abstract, reference comparisons, linked evidence and questions for the human reviewer. Candidate venues are planning suggestions. The links below identify the working sources at intake. Some require access to a separate private project.

| Project | Suggested venue | First task | Starting material | Human review for the next version |
| --- | --- | --- | --- | --- |
| [BED-001 · Certify the Decision, Not the Outcome](../01-dag-cert/) | ICLR (possible revision) | Reproduce the preprint results | [arXiv:2612.02877v1](https://arxiv.org/abs/2612.02877v1) · [Working PDF](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/manuscript/dag_cert_manuscript.pdf) · [TeX](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/manuscript/dag_cert_manuscript.tex) · [Code](https://github.com/AI-MathPhys/dag-cert/tree/4ad9933337e2e5cfbd36c0c409bff8edc76a751b) | [Pending](../01-dag-cert/review/human.md) |
| [BED-002 · The Cost of Reusing Questions Under Selective Measurement](../02-bayesian-calibration/) | NeurIPS / ICLR | Evaluate the unified theory and its empirical limits | [PDF](../02-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.pdf) · [TeX](../02-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.tex) · [Research archive](../02-bayesian-calibration/research-archive/) | [Pending](../02-bayesian-calibration/review/unified-human.md) |
| [BED-003 · Discover What Matters](../03-discovery-cert/) | ICML | Audit the working manuscript | [PDF](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/manuscript/discovery_cert_manuscript.pdf) · [TeX](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/manuscript/discovery_cert_manuscript.tex) · [Code](https://github.com/AI-MathPhys/discovery-cert/tree/ea9c10e513759b7e5d63c13951c8b24877b3b85b) | [Pending](../03-discovery-cert/review/human.md) |
| [BED-004 · Certify the Policy, Not the Trajectory](../04-policy-cert/) | ICML | Audit the working manuscript | [PDF](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/paper/policy_cert_icml.pdf) · [TeX](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/paper/policy_cert_icml.tex) · [Code](https://github.com/AI-MathPhys/policy-cert/tree/263e12f07279b4ac96b4a80ff1730c92abeb421e) | [Pending](../04-policy-cert/review/human.md) |
| [BED-005 · Remember What Matters](../05-cert-memory/) | NeurIPS | Plan the archive study | [Proposal, p. 9](../../draft_notes/Research_Programme.pdf#page=9) | [Pending](../05-cert-memory/review/human.md) |
| [BED-006 · Objective Discovery](../06-objective-discovery/) | ICLR | Design a held-out evaluation | [Proposal, p. 10](../../draft_notes/Research_Programme.pdf#page=10) | [Pending](../06-objective-discovery/review/human.md) |

## Using the records

The [guide](../../PUBLICATION_GUIDE.md#paper-folders) explains how the folders grow. “Pending” concerns the next version tracked here and makes no claim about prior review elsewhere. Keep links to prior publications distinct from new submission records.

Use [Paper 3's discovery archive](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/results/discovery_campaign_archive.jsonl) and [Paper 4's policy archive](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/results/taubench_campaign_archive.jsonl) to develop Paper 5. Reserve new campaigns and hidden tasks for evaluation. Paper 6 needs an archive frozen before downstream questions are revealed.

## Links across the programme

The [foundations study](../FND-foundations/) asks how to check model advice. [Measurement](../OBS-measurement/) tests when extra context is worth paying for. [Identifiability](../IDN-identifiability/) separates inaccessible information from omitted mechanisms. [Transfer](../TRN-transfer/) provides future questions for the archive studies.
