# Certify the Decision, Not the Outcome

**Authorship** · Aurelien Pelissier · AI-assisted

**Target venue** · [International Conference on Learning Representations (ICLR)](https://iclr.cc/) (proposed conference). A revision could show when a search agent can commit to its first action before it has identified the best final outcome. This follows the original ICLR plan.

**Alternative** · [Operations Research](https://pubsonline.informs.org/journal/opre). Choose Operations Research if the stopping rule and the cost of shared outcomes in search graphs are the main results.

**Verification** · [Human-verified](https://arxiv.org/abs/2612.02877v1) for the linked preprint. Later edits have a separate review record.

[**Edit LaTeX**](paper/tex/main.tex) · [Project files](paper/tex/) · [Figures](paper/tex/figures/) · References in `main.tex` · [Build instructions](../../../contributing/tools/README.md#editing-a-manuscript)

*Bayesian Experimental Design on Search Graphs*

[BED series](../) · [All studies](../../README.md) · **BED-001** · [Manuscript (PDF)](paper/main.pdf) · [Programme, p. 5](../../../programme/archive/original-bed/Research_Programme.pdf#page=5) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L234-L258) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L155-L157)

**Can we commit to a first step while the best final design is still unknown?**

| Item | Plan |
| --- | --- |
| Public preprint | [arXiv:2612.02877v1](https://arxiv.org/abs/2612.02877v1) |
| Extended manuscript and code | [Zenodo preprint](https://zenodo.org/records/24672266) · [Zenodo companion v2.0.2](https://zenodo.org/records/24672858) |
| First task | Reproduce the preprint results |
| Conference for a possible revision | **ICLR** |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../../contributing/PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../../contributing/templates/) |

## Proposed abstract

Two sequences of design choices can reach the same terminal system. In that case, a costly measurement may identify the best final system without changing which action to take today. We study a stopping rule that compares each excluded terminal with the best terminal still reachable in the same world. We will isolate the contribution of shared contenders by moving potential winners between shared and exclusive branches while holding terminal values fixed. The outcome is the cost of a justified first commitment at matched error and completion rates.

## Scope

For reachable terminals $S(a)$, bound $\max_z\mu_z(w)-\max_{y\in S(a)}\mu_y(w)$ jointly over plausible worlds $w$. Any terminal available after the commitment already contributes to the second maximum. An excluded contender can still dominate. A growing graph requires an upper bound on every unexplored rival.

## Starting evidence

The proposal reports a depth-10 benchmark with 52.2 million terminals and mean counts of 181.2 versus 292.4 evaluations across 30 completed runs per method. Trace these figures to the archived runs, definitions and version before using them in a revision.

- [Working manuscript](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/manuscript/dag_cert_manuscript.pdf) · [LaTeX](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/manuscript/dag_cert_manuscript.tex) · revision `4ad9933`
- [Companion project](https://github.com/AI-MathPhys/dag-cert/tree/4ad9933337e2e5cfbd36c0c409bff8edc76a751b) · [Experimental record](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/REPRODUCIBILITY.md) · [Lean record](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/lean/README.md)
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Reconstruct the shared fan-and-insulation example and check zero first-step regret across the full range of combined scores.
- [ ] Reproduce Growing CD-Joint and Growing Best-Leaf. Recover per-run counts, uncertainties and the exact stopping criteria.
- [ ] On fixed graphs vary the overlap count, then move a plausible winner while keeping the count fixed. Include LUCB-micro where applicable and an ablation that ignores shared reachability.
- [ ] On growing graphs match admissible continuation bounds and charge for both expansion and evaluation. Hold fresh validation fixed while changing the acquisition model.

## Limits on the claim

If a structured comparator with equal information achieves the same cost, report the conditions for equivalence. If unexplored branches lack valid bounds, restrict any claim to the explored graph.

## Relation to other papers

- [BED-002 · Learn What Matters](../BED-002-bayesian-calibration/) checks the reliability of the gaps that decide a commitment.
- [BED-004 · Certify the Policy, Not the Trajectory](../BED-004-policy-cert/) extends cancellation from shared terminals to shared histories.
- [BED-005 · Remember What Matters](../BED-005-cert-memory/) asks which comparison evidence survives a later campaign.

## Version history

The [local PDF](paper/main.pdf) is the 257-page Zenodo edition. The [arXiv v1 preprint](https://arxiv.org/abs/2612.02877v1) presents the shorter 80-page version. Record subsequent versions in the [version table](../../../contributing/templates/version.md).

## Research building on the extended manuscript

[Zenodo and arXiv comparison](../../../programme/research-notes/dag-cert/README.md) · [146 numbered results](../../../programme/research-notes/dag-cert/results.csv)

- [BED-007](../BED-007-reveal-or-measure/) · [When to Reveal and When to Measure](../BED-007-reveal-or-measure/paper/proposal.md)
- [GSE-IDN-008](../../IDN-identifiability/IDN-008-unobservable-mechanisms/) · [Which Decisions Survive Unobservable Mechanisms?](../../IDN-identifiability/IDN-008-unobservable-mechanisms/paper/proposal.md)
- [BED-008](../BED-008-risk-computation/) · [When Is a Tighter Risk Bound Worth Computing?](../BED-008-risk-computation/paper/proposal.md)
