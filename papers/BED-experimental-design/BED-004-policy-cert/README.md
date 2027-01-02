# Certify the Policy, Not the Trajectory

**Authorship** · Aurélien Pélissier

**Target venue** · [International Conference on Machine Learning (ICML)](https://icml.cc/) (proposed conference). Policy evaluation is the central learning problem. Rare histories where controllers disagree determine how hard it is to certify the better policy.

**Alternative** · [Operations Research](https://pubsonline.informs.org/journal/opre). Operations Research fits a version centred on allocating simulation effort and bounding the cost of certification.

**Verification** · Unverified

[**Edit LaTeX**](paper/tex/main.tex) · [Project files](paper/tex/) · [Figures](paper/tex/figures/) · [Bibliography](paper/tex/references.bib) · [Build instructions](../../../contributing/tools/README.md#editing-a-manuscript)

*First-Disagreement Verification of Adaptive Policies*

[BED series](../) · [All studies](../../README.md) · **BED-004** · [Manuscript (PDF)](paper/main.pdf) · [Programme, p. 8](../../../programme/archive/original-bed/Research_Programme.pdf#page=8) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L308-L333) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L167-L169)

**When does the cost of verifying a policy depend on where policies disagree?**

| Item | Plan |
| --- | --- |
| First task | Audit the working manuscript |
| Conference candidate | **ICML**. The current ICML draft studies sequential verification and policy evaluation. |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../../contributing/PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../../contributing/templates/) |

## Proposed abstract

A controller can win on most trajectories and still lose in expectation if rare outages are costly. We study paired rollouts of frozen policies and decompose their difference in expected return by the time of first disagreement. The proposed test estimates how often disagreement occurs and how much it changes the outcome. We will compare its cost with that of matched paired and stratified trials while accounting for access to resets and dependence among continuations of a single history.

## Scope

Fix the evaluation law, horizon, bounded returns and a finite policy class. For first disagreement $T$ and rival excess return $G$, estimate $\sum_t \Pr(T=t)\,\mathbb E[G\mid T=t]$ over strata of positive probability. Check that coupling preserves both marginal laws and that identical runs have zero gap.

## Starting evidence

The companion draft includes exact dynamic-programming comparisons, simulation benchmarks and agent evaluations. In the programme's illustrative outage case the common strategy wins 90% of episodes but has expected advantage −0.042. Treat this as an analytical check, separate from empirical estimates.

- [Working manuscript](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/paper/policy_cert_icml.pdf) · [LaTeX](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/paper/policy_cert_icml.tex) · revision `263e12f`
- [Companion project](https://github.com/AI-MathPhys/policy-cert/tree/263e12f07279b4ac96b4a80ff1730c92abeb421e) · [Experimental record](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/REPRODUCIBILITY.md) · [Lean record](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/lean/STATEMENT_LEDGER.md)
- [Policy archive](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/results/taubench_campaign_archive.jsonl) from Paper 4
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Compute exact short-horizon MiniGrid values. Vary disagreement probability and conditional harm separately, including immediate divergence.
- [ ] Estimate frequencies from independent complete episodes. Average continuations within each sampled prefix before constructing uncertainty bounds.
- [ ] Compare exogenous with action-dependent faults. Check reset histories against fresh episodes and match reset permissions across policy identification, covariance-adaptive, paired and stratified baselines.
- [ ] Freeze the agent and simulator versions in τ-bench. Report tool calls and tokens separately, preserving failed histories and replay costs.

## Limits on the claim

A replay from a distorted history distribution can reverse the ranking. Withhold the guarantee until the target law is established. Report the regimes where ordinary paired trials suffice.

## Relation to other papers

- [BED-001 · Certify the Decision, Not the Outcome](../BED-001-dag-cert/) provides the shared-outcome comparison.
- [BED-003 · Discover What Matters](../BED-003-discovery-cert/) supplies candidate mechanisms for action-dependent failures.
- [BED-005 · Remember What Matters](../BED-005-cert-memory/) stores rare histories and their sampling probabilities.
- [BED-006 · Objective Discovery](../BED-006-objective-discovery/) tests questions with independent execution policies.

## Version history

The linked manuscript is prior work. Preserve its authorship, provenance and publication history. Record each new reviewed version using the [version table](../../../contributing/templates/version.md).
