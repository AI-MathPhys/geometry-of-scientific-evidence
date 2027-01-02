# The Cost of Reusing Questions Under Selective Measurement

**Authorship** · Aurélien Pélissier (provisional). The unified draft carries over the earlier byline. Confirmation for this revision is pending.

**Target venue** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/) (proposed conference). The unified draft separates the cost of reusing a question from the cost of reusing a decision rule. Lead with that learning problem and keep the unresolved savings at matched accuracy explicit.

**Alternative** · [Journal of Machine Learning Research](https://www.jmlr.org/author-info.html). JMLR is the stronger option if readers need the extended proofs and a detailed account of the empirical limits to evaluate the main claim.

**Verification** · Unverified

[**Edit LaTeX**](paper/tex/main.tex) · [Project files](paper/tex/) · References in `main.tex` · [Build instructions](../../../contributing/tools/README.md#editing-a-manuscript)

The editable copy starts from the unified candidate. The earlier manuscript below has its own source.

**BED-002 · Unified research draft** · [PDF](candidates/unified-9f48b28390fc2433/main.pdf) · [LaTeX](candidates/unified-9f48b28390fc2433/main.tex) · [NeurIPS style](candidates/unified-9f48b28390fc2433/neurips_2026.sty)

When a system can afford to ask a question only occasionally, can it reuse the question it would ask with unlimited access? The paper separates the cost of retaining a question from the cost of retaining decision rules. Two systems with identical accuracy curves can pay different prices for reuse. The image and activity studies leave savings at matched accuracy unresolved.

The main paper occupies pages 1–10 and the references appear on page 11. The supplement covers related work on pages 12–15, theory and proofs on pages 16–160, empirical results on pages 161–190 and reproducibility on pages 191–206. Run `pdflatex -no-shell-escape main.tex` three times in the candidate directory. All figures and references are embedded in the source.

[BED series](../) · [Current human review](review/unified-human.md) · [Selective measurement protocol](../Evaluation.md#selective-measurement-in-bed-002)

This candidate awaits human review. The earlier review and verification files below apply to the earlier manuscript. The [provenance record](provenance.json) identifies both versions.

## Earlier manuscript · One Bit, Two Decisions

*The Cost of Committing to a Decision Rule*

[BED series](../) · [All studies](../../README.md) · **BED-002** · [Programme, p. 6](../../../programme/archive/original-bed/Research_Programme.pdf#page=6) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L260-L282) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L159-L161)

**BED-002 · NeurIPS research candidate** · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source package](paper/one-bit-two-decisions.zip) · [Evidence and reproduction](verification/commitment-evidence.md)

[Final scientific review](review/final-review.md) · [Review PDF](review/final-review.pdf) · [Individual reviews](review/final-review.json) · [Drafting history](review/commitment-split.md)

[Research archive](research-archive/README.md) · [Full inventory](research-archive/inventory.md) · [Lean records](research-archive/lean/README.md) · [Pre-draft synthesis](research-archive/synthesis/README.md)

A binary question can support two different decision rules. With perfect replies a suitable full-review question distribution can be reused at the optimal purchase rate. An equally good full-review distribution can require far more purchases after refitting. The paper identifies when a specific distribution can meet a proposed budget and shows how standalone performance constraints can prevent the branches from compensating for each other's errors.

The manuscript has nine main pages, a page of references and ten supplementary pages. Its image and sensor studies do not establish a purchase saving at matched quality. Mathematical verification is partial and [human review](review/human.md) is pending. This is an unreleased draft. Compile main.tex twice with pdfLaTeX in the paper directory. The figures and bibliography are embedded.

## Earlier calibration investigation

The [previous candidate](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/tree/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration) and the following original proposal document the starting point. The new evidence and scope are described in the [consolidation note](review/consolidation.md).

## Original proposed abstract

Large model errors can cancel from a comparison, while a small systematic sensor bias can reverse it. We study how to allocate calibration measurements to those components of discrepancy that affect the action. An affine model separates the information in each probe from its admissible bias. We will test whether a decision can be justified using the available probes, determine when a reference measurement is indispensable and compare acquisition rules at matched error and completion rates.

## Scope

Represent a probe by $Y_e=\phi_e^\mathsf{T}\Delta+b_e+\eta_e$ with $|b_e|\leq\zeta_e$. Keep the discrepancy family, noise assumptions, valid bias limits and any nonlinear remainder explicit. Distinguish the expected loss of an action from evidence sufficient to certify it.

## Starting evidence

Start with the affine calibration analysis and the archived DDC experiments. Reconstruct Experiment 1a with the documented 60 paired seeds, 30 probes and 60-dimensional model. Keep the three directions that affect the choice separate from global error.

- [Working manuscript](https://github.com/Aurelien-Pelissier/bayesian-calib-latex/blob/f5b73d23ee9139090426aa4ee1670a1c5f4954ca/main.pdf) · [LaTeX](https://github.com/Aurelien-Pelissier/bayesian-calib-latex/blob/f5b73d23ee9139090426aa4ee1670a1c5f4954ca/main.tex) · revision `f5b73d2`
- [Companion project](https://github.com/AI-MathPhys/bayesian-calibration/tree/adca2db48f26ae29a795d35ce80c467b6869bfa9) · [Experimental record](https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/experiment_log.md) · [Lean record](https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/lean/STATEMENT_LEDGER.md)
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Give two worlds gaps of −0.2 and +0.4 with biases +0.3 and −0.3. Both yield mean 0.1. Withhold the reference and check whether the method abstains when the acceptable actions differ.
- [ ] Restore a reference. Vary price and bias independently. Compare DDC, global designs, ARED and compatible multi-fidelity methods with identical information.
- [ ] Measure fixed-budget loss separately from cost to certify. Compare Robust Track-and-Stop with the lower bound only on instances satisfying its hypotheses.
- [ ] Freeze Raman bias limits on separate calibration wells. Replay instrument shifts and vary Darcy sensor locations. Test whether predicted gap coverage survives the shift.

## Limits on the claim

A cheap biased reading can remain ambiguous after unlimited repetitions. Stop claiming coverage if a bias bound fails. State the Gaussian variance and uniqueness conditions for each asymptotic comparison.

## Relation to other papers

- [BED-001 · Certify the Decision, Not the Outcome](../BED-001-dag-cert/) supplies decisions with shared uncertainty.
- [BED-003 · Discover What Matters](../BED-003-discovery-cert/) tests the case where the discrepancy family omits the mechanism.
- [BED-005 · Remember What Matters](../BED-005-cert-memory/) requires instrument-specific drift bounds for reuse.

## Version history

The linked manuscript is prior work. Preserve its authorship, provenance and publication history. Record each new reviewed version using the [version table](../../../contributing/templates/version.md).
