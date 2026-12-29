# Learn What Matters

*When Does Calibration Require a Reference?*

[Paper index](../README.md) · **BED-002** · [Programme, p. 6](../../draft_notes/Research_Programme.pdf#page=6) · [LaTeX passage](../../draft_notes/Research_Programme.tex#L260-L282) · [Closest comparison](../../draft_notes/Research_Programme.tex#L159-L161)

**Can the available measurements settle the choice, and at what cost?**

## Current research candidate

**New application evidence.** [Air monitoring, household demand and wearable sensing](verification/domains/README.md) test whether a smaller acquisition budget changes which bit to request. On all three archives, refitting when to query the full-access threshold reproduced the joint policy at both budgets. [A fourth CIFAR-100N study](verification/cifar100/README.md#does-a-question-designed-for-full-access-need-to-change) found a 0.14 percentage-point gain over refitting when the question could depend on the prediction at 75% review. These exploratory results are outside the manuscript.

[Read the PDF](paper/main.pdf) · [Single-file LaTeX](paper/main.tex) · [NeurIPS style](paper/neurips_2026.sty) · [Review findings](review/report.md) · [Research responses](review/responses.md) · [Reproduction and evidence](verification/README.md)

Joint design can save up to one purchase in four when a freely chosen noiseless question has limited answers. A one-bit image study tests a related question with noisy responses. Its first comparison was inconclusive. A frozen transfer to 50,000 further images reduced worst-class error, with an important cost in mean accuracy.

**Ongoing research outside the manuscript.** The [CIFAR-100N study](verification/cifar100/README.md) separates the value of choosing which images to review from the value of redesigning the question. A proposed diagnostic selected promising CIFAR tasks but flagged [none on ImageNet-16H](verification/imagenet16h/README.md). A [finite example](verification/routing/README.md) shows when the distinction matters. With just three possible human responses, the best question can [change repeatedly as the budget varies](verification/routing/triangle.md).

**Research remains open.** [Adaptive review across 220 refits](verification/cifar/adaptive/README.md) · [Mixed-model findings](review/mixed.md) · [Frozen experiments](verification/cifar/README.md) · [Exact example](verification/absolute.py). The candidate has ten pages of main text, one reference page and thirteen supplementary pages. It has no release number. Human review and publication statements remain pending.

| Item | Plan |
| --- | --- |
| Initial task | Reproduce and audit calibration. The paired 60-world replay is complete. |
| Candidate venue | **ICLR / NeurIPS**. The candidate uses the NeurIPS preprint layout. The earlier manuscript used ICLR. |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../templates/) |

## Original proposed abstract

Large model errors can cancel from a comparison, while a small systematic sensor bias can reverse it. We study how to allocate calibration measurements to those components of discrepancy that affect the action. An affine model separates the information in each probe from its admissible bias. We will test whether a decision can be justified using the available probes, determine when a reference measurement is indispensable and compare acquisition rules at matched error and completion rates.

## Scope

Represent a probe by $Y_e=\phi_e^\mathsf{T}\Delta+b_e+\eta_e$ with $|b_e|\leq\zeta_e$. Keep the discrepancy family, noise assumptions, valid bias limits and any nonlinear remainder explicit. Distinguish the expected loss of an action from evidence sufficient to certify it.

## Starting evidence

Start with the affine calibration analysis and the archived DDC experiments. Reconstruct Experiment 1a with the documented 60 paired seeds, 30 probes and 60-dimensional model. Keep the three directions that affect the choice separate from global error.

- [Working manuscript](https://github.com/Aurelien-Pelissier/bayesian-calib-latex/blob/f5b73d23ee9139090426aa4ee1670a1c5f4954ca/main.pdf) · [LaTeX](https://github.com/Aurelien-Pelissier/bayesian-calib-latex/blob/f5b73d23ee9139090426aa4ee1670a1c5f4954ca/main.tex) · revision `f5b73d2`
- [Companion project](https://github.com/AI-MathPhys/bayesian-calibration/tree/adca2db48f26ae29a795d35ce80c467b6869bfa9) · [Experimental record](https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/experiment_log.md) · [Lean record](https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/lean/STATEMENT_LEDGER.md)
- [Joint evaluation](../../draft_notes/Joint_Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Give two worlds gaps of −0.2 and +0.4 with biases +0.3 and −0.3. Both yield mean 0.1. Withhold the reference and check whether the method abstains when the acceptable actions differ.
- [ ] Restore a reference. Vary price and bias independently. Compare DDC, global designs, ARED and compatible multi-fidelity methods with identical information.
- [ ] Measure fixed-budget loss separately from cost to certify. Compare Robust Track-and-Stop with the lower bound only on instances satisfying its hypotheses.
- [ ] Freeze Raman bias limits on separate calibration wells. Replay instrument shifts and vary Darcy sensor locations. Test whether predicted gap coverage survives the shift.

## Limits on the claim

A cheap biased reading can remain ambiguous after unlimited repetitions. Stop claiming coverage if a bias bound fails. State the Gaussian variance and uniqueness conditions for each asymptotic comparison.

## Relation to other papers

- [BED-001 · Certify the Decision, Not the Outcome](../01-dag-cert/) supplies decisions with shared uncertainty.
- [BED-003 · Discover What Matters](../03-discovery-cert/) tests the case where the discrepancy family omits the mechanism.
- [BED-005 · Remember What Matters](../05-cert-memory/) requires instrument-specific drift bounds for reuse.

## Version history

The linked manuscript is prior work. Preserve its authorship, provenance and publication history. Record each new reviewed version using the [version table](../../templates/version.md).
