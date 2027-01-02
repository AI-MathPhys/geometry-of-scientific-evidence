# Remember What Matters

**Authorship** · Aurélien Pélissier (proposal). The paper byline is open.

**Target venue** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/) (proposed conference). The proposed study connects continual learning to a measurable storage constraint. How much later verification can a learner avoid by retaining a limited archive?

**Alternative** · [IEEE Transactions on Information Theory](https://www.itsoc.org/it-trans). Choose the information theory journal if matching lower and upper bounds on storage and revalidation cost become the principal result.

**Verification** · Unverified

*Evidence Storage and the Cost of Revalidation* · proposed subtitle

[BED series](../) · [All studies](../../README.md) · **BED-005** · [Programme, p. 9](../../../programme/archive/original-bed/Research_Programme.pdf#page=9) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L335-L357) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L171-L173)

**How much memory saves a future experiment without weakening its guarantee?**

| Item | Plan |
| --- | --- |
| First task | Plan the archive study |
| Conference candidate | **NeurIPS**. Continual learning, compression and statistical decision theory meet in a measurable storage–sampling trade-off. |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../../contributing/PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../../contributing/templates/) |

## Proposed abstract

Two archives can recommend the same controller yet differ in the cost of defending that choice after a sensor change. We study how to compress evidence before the next task is known. Our target is the minimum expected cost of fresh validation at a fixed storage budget, subject to error and completion requirements for every admissible task and world. We will derive bounds from tasks with conflicting acceptable actions and measure how much calibration information, rare histories and random samples save under drift.

## Scope

Charge every stored byte, including metadata and retrieval indices. At capacity $L$, minimize worst-case expected fresh cost $F(L)$ across the specified task distributions. Set unfinished cost to the cap and mark infeasible constraints explicitly. Reuse a comparison only under simultaneous coverage and a justified upper bound $U+b\leq\varepsilon$ on the new advantage.

## Starting evidence

Use the thermal chamber sample and the campaign archives from Papers 3 and 4 to design a common record format. Reserve separate campaigns for assessment. The encoder must commit its output before access to the future question.

- [Mechanism archive](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/results/discovery_campaign_archive.jsonl) from Paper 3
- [Policy archive](https://github.com/AI-MathPhys/policy-cert/blob/263e12f07279b4ac96b4a80ff1730c92abeb421e/results/taubench_campaign_archive.jsonl) from Paper 4
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Reproduce the boundary with stored upper bound 0.02 and tolerance 0.05. Sweep drift below, at and above 0.03, including rounding of stored bounds.
- [ ] Prove the two-world lower bound on fresh sampling and audit the deterministic m-bit example. State which assumptions fail for randomized or variable-length encoders.
- [ ] Compare choice-only summaries, reward statistics, DeMem-style summaries, Bayesian coresets and reservoir sampling at matched storage and retrieval budgets. Include fresh-start and full-archive references.
- [ ] Shift the task from energy efficiency to outage recovery. Sweep capacity, instrument drift, task novelty and the random-sample fraction. Track false reuse, completion, regret, fresh cost and uncertainty per independent campaign.

## Limits on the claim

Without a defensible drift bound, use memory to select the next test and obtain fresh validation. Improvement requires comparable error and completion. Exclude tasks seen by the encoder from claims about unforeseen questions.

## Relation to other papers

- [BED-002 · Learn What Matters](../BED-002-bayesian-calibration/) defines sensor bias and instrument changes.
- [BED-003 · Discover What Matters](../BED-003-discovery-cert/) contributes rejected mechanisms.
- [BED-004 · Certify the Policy, Not the Trajectory](../BED-004-policy-cert/) contributes rare prefixes and replay logs.
- [BED-006 · Objective Discovery](../BED-006-objective-discovery/) consumes the frozen archive to propose questions.

## Version history

This folder begins with a proposal. Record each new reviewed version using the [version table](../../../contributing/templates/version.md).
