# Bayesian Experimental Design for Scientific Decisions

[Research proposal (PDF)](draft_notes/Research_Programme.pdf) · [LaTeX](draft_notes/Research_Programme.tex) · [Six papers](papers/) · [Shared evaluation](draft_notes/Joint_Evaluation.md) · [Publication guide](PUBLICATION_GUIDE.md)

**Which experiment could change the decision?** A laboratory can afford one more test before it commits to a cooling system. It could repeat a noisy measurement, check the sensor against a reference or try the fan under a higher load. The best test depends on which uncertainty could reverse the choice. If the lab replaces the sensor next month, the evidence it kept will determine how much of that work it must repeat.

This programme studies how to choose experiments, establish when the evidence justifies a decision and reuse that evidence when circumstances change. A Bayesian model can estimate the value of another observation. Each paper also specifies what would justify acting on the result, including when to seek independent evidence or abstain.

[![Six connected studies. Objective discovery identifies a question. Discovery and calibration inform a first commitment. A policy responds to feedback. Memory preserves evidence for future mechanisms and objectives.](draft_notes/programme.png)](draft_notes/Research_Programme.pdf#page=4)

## The six papers

| ID | Paper | Decision under study | Starting material |
| --- | --- | --- | --- |
| BED-001 | [Certify the Decision, Not the Outcome](papers/01-dag-cert/) | Which first step preserves a winning design? | [arXiv:2612.02877v1](https://arxiv.org/abs/2612.02877v1) · [DAG-Cert code](https://github.com/AI-MathPhys/dag-cert) |
| BED-002 | [The Cost of Reusing Questions Under Selective Measurement](papers/02-bayesian-calibration/) | When can a question designed for every case be reused under a limited budget? | [Unified draft](papers/02-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.pdf) · [Earlier draft](papers/02-bayesian-calibration/paper/main.pdf) · [DDC](https://github.com/AI-MathPhys/bayesian-calibration) |
| BED-003 | [Discover What Matters](papers/03-discovery-cert/) | Could an omitted mechanism reverse an intervention? | [Discovery-Cert](https://github.com/AI-MathPhys/discovery-cert) · working manuscript |
| BED-004 | [Certify the Policy, Not the Trajectory](papers/04-policy-cert/) | Which rare disagreements determine the better policy? | [Policy-Cert](https://github.com/AI-MathPhys/policy-cert) · working manuscript |
| BED-005 | [Remember What Matters](papers/05-cert-memory/) | Which records save a fresh experiment after drift? | [Proposal](draft_notes/Research_Programme.pdf#page=9) and campaign archives |
| BED-006 | [Objective Discovery](papers/06-objective-discovery/) | Which scientific question repays the cost of answering it? | [Proposal](draft_notes/Research_Programme.pdf#page=10) and evaluation design |

The [paper index](papers/) links the working manuscripts, research plans and individual review records. The original proposal presents Papers 3–6 as future work. Companion repositories now contain drafts for Papers 3 and 4. Each folder identifies the exact sources to assess before starting a new version.

## Order of work

1. **Reproduce Papers 1 and 2.** Check the cost of committing to a first action and the cost of resolving a biased comparison. Match error and completion rates.
2. **Audit Papers 3 and 4 while assembling the archive for Paper 5.** Retain rejected mechanisms, failed trials, selection probabilities, sensor versions and shared histories. The [thermal chamber benchmark](https://github.com/AI-MathPhys/thermal-chamber-bench) supplies the common simulator and archive format.
3. **Freeze the archive before testing Papers 5 and 6.** Hold future tasks apart from archive design. Evaluate question selection on unseen scenarios with independent executors and a budget for auditing rejected questions.

## Writing and human review

[Paper Writer Orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator) coordinates research, manuscript generation and automated review. **Every new manuscript version requires human review before release.** All six records begin with review pending in this repository. Earlier papers retain their original authorship and publication history.

Use the [publication guide](PUBLICATION_GUIDE.md), [templates](templates/) and [one-page disclosure example](templates/preview.pdf) to record each model's actual contributions, the evidence for scientific claims and the human reviewer's assessment of the exact draft. This private repository does not publish manuscripts automatically.

Programme lead and contact · [Aurélien Pélissier](mailto:aurelien.pelissier.38@gmail.com) · [AI-MathPhys](https://github.com/AI-MathPhys)
