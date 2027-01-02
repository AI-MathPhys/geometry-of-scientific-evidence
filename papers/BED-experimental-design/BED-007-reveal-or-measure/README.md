# When to Reveal and When to Measure

**BED-007** · [Research proposal](paper/proposal.md) · [Series](../) · [Catalogue](../../) · [Source comparison](../../../programme/research-notes/dag-cert/README.md)

**At high confidence, what mixture of inspections and repeatable probes minimizes expected cost in an empty search space?**

On a family of hidden subsets, a noisy signal may favor one alternative while an inspection more efficiently excludes another. The proposed rate predicts a one-third saving by mixing them. Proving it requires the probability of missing every marked box under adaptive sampling.

## Research and review

[Full mathematical development and study design](paper/proposal.md) · [Reproduce the finite examples](verification/) · [Provenance](provenance.json) · [Human review](review/human.md)

The starting points in [DAG-Cert](../BED-001-dag-cert/) are D.2–D.11, N.1–N.16, Table 78 and v26. See the [extended preprint](https://zenodo.org/records/24672266) and [companion archive](https://zenodo.org/records/24672858). Claims in the proposal require independent review.

**Authorship** · AI planned. This is a drafting plan. No manuscript byline has been assigned.

**Target venue** · [Conference on Learning Theory (COLT)](https://learningtheory.org/) (proposed conference). The main result would be a sharp complexity bound for active testing with both finite inspections and repeatable observations.

**Alternative** · [International Conference on Machine Learning (ICML)](https://icml.cc/). Choose ICML if the resulting algorithm works on uneven search graphs and improves the cost of high-confidence decisions across tasks.

**Verification** · Unverified · Proposal with no preprint. Human review is pending.

**First review** · Check the stopped likelihood identity, the passage from an average over placements to uniform safety, and the order of the two limits. Compare the rate with existing active testing results.
