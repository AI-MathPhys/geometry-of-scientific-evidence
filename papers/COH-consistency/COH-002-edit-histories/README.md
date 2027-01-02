# When Do Different Edit Histories Describe the Same Evidence?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [IEEE Transactions on Information Theory](https://www.itsoc.org/it-trans) (proposed journal). For a theory paper, the key is to characterize exactly when two encodings of a variable-length edit must carry the same score.

**Alternative** · [International Conference on Machine Learning (ICML)](https://icml.cc/). An ICML paper would need to show how consistency across edit histories changes training or evaluation of a class of learned models.

**Verification** · Unverified

**GSE-COH-002 · Proposed study**

[Geometry and consistency of conditional predictions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which local relations suffice to make edit scores independent of their representation and order?**

## Proposed abstract

Repeated symbols permit several descriptions of the same edit. They also permit different intermediate histories leading to the same string. We will determine which consistency conditions survive when redundant descriptions are identified and which loops require additional checks.

## Starting point

The [Hodge-MLM scope discussion](https://github.com/AI-MathPhys/hodge-mlm/blob/8f5bceb6b1461b8d3aadc4bda5661b61d9ded328/manuscript/hodge_mlm_manuscript.tex) explicitly leaves variable length open. [LogiCA-Indel](../COH-005-logica-indel/) already treats equivalent placements in repeated sequences. This is the clearest mathematical extension of that work.

Start with short synthetic strings. Distinguish two alignments of the same edit from two genuinely different intermediate strings. A single score computed from the starting string is insufficient to define a field on all directed edges. Specify re-evaluation at each intermediate string and test the relation between forward and reverse scores before testing loops. Enumerate small graphs, compare elementary edit relations with a complete cycle basis and exhibit a missed loop if one exists.

## Finite test

For the string AA, deleting either occurrence gives A. In a graph with labelled operations these are parallel edges. A score on the resulting string alone cannot distinguish the two. Contrast this with the paths from the empty string to AB through A or through B. Their intermediate states differ. A convention for repeat placements does not resolve that loop.

Enumerate binary strings of length at most $L$. First test whether the two orientations of every edge have opposite scores. Then quotient only the declared equivalent descriptions. For each connected graph compute the cycle rank $|E|-|V|+1$ and the rank of the proposed relation matrix over the reals. State whether the representation keeps parallel edges, terminal gaps and substitutions.

## Evaluation and failure cases

Check the candidate relation set against an independent spanning-tree cycle basis. Search for the shortest missed loop. Recompute scores at intermediate states when testing paths, and compare against a baseline that evaluates every edit from the initial state. Record the cost difference. Treat small length bounds as examples until there is an induction or a counterexample.

## What would justify a separate paper?

Characterize which local relations guarantee a common potential after identifying equivalent descriptions, or give an explicit obstruction and its effect on ranking. A faster scorer or additional edit benchmark belongs with LogiCA-Indel.

## Related studies and evidence

[GSE-COH-001](../COH-001-sparse-audits/) · [GSE-TRN-001](../../TRN-transfer/TRN-001-ranking-transfer/)

[LogiCA-Indel · GSE-COH-005](../COH-005-logica-indel/) · [Hodge-MLM · GSE-COH-004](../COH-004-hodge-mlm/) · [LogiCA · GSE-OBS-003](../../OBS-measurement/OBS-003-logica/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
