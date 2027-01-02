# When Is a Tighter Risk Bound Worth Computing?

**BED-008** · [Research proposal](paper/proposal.md) · [Series](../) · [Catalogue](../../) · [Source comparison](../../../programme/research-notes/dag-cert/README.md)

**When does computing a sharper posterior risk bound save enough observations to pay for its cost?**

A pair of grouped comparisons can cross the stopping threshold in a Gaussian example where any single mixture fails. A pilot will test whether spending time on a tighter bound changes a decision on new search problems.

## Research and review

[Full mathematical development and study design](paper/proposal.md) · [Reproduce the finite examples](verification/) · [Provenance](provenance.json) · [Human review](review/human.md)

The starting points in [DAG-Cert](../BED-001-dag-cert/) are E.1, P.11–P.19, Table 82 and v36. See the [extended preprint](https://zenodo.org/records/24672266) and [companion archive](https://zenodo.org/records/24672858). Claims in the proposal require independent review.

**Authorship** · AI planned. This is a drafting plan. No manuscript byline has been assigned.

**Target venue** · [Conference on Uncertainty in Artificial Intelligence (UAI)](https://www.auai.org/) (proposed conference). The paper would link the complexity of Gaussian event probabilities to the actual cost of a Bayesian stopping decision.

**Alternative** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/). Choose NeurIPS if an adaptive computation policy generalizes to new graph families and saves end-to-end cost under matched error and completion.

**Verification** · Unverified · Proposal with no preprint. Human review is pending.

**First review** · Check the implication direction, association argument and posterior selection assumptions. Require a validated bound for every numerical return and an evaluation that charges failed integrations.
