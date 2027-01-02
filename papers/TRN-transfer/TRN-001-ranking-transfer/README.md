# When Can an Old Ranking Answer a New Question?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [Journal of the Royal Statistical Society Series B: Statistical Methodology](https://academic.oup.com/jrsssb/pages/about) (proposed journal). The statistical contribution would be a criterion for deciding whether a change in outcome definition preserves a ranking or requires new paired measurements.

**Alternative** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/). Consider NeurIPS if the identification criterion leads to a general method for transferring rankings and quantifying uncertainty from incomplete panels.

**Verification** · Unverified

**GSE-TRN-001 · Proposed study**

[Evidence transfer, memory and scientific discovery](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Which changes of measurement protocol or objective preserve a choice made from archived rankings?**

## Proposed abstract

An old ranking may be useful under a change of units and misleading when the measured property changes. We ask what an archive must contain to tell these cases apart before paying for a new panel of measurements.

## Starting point

[Phenotype-LogiCA](../TRN-002-phenotype-logica/) studies changes of ordering between related outcomes. The [AbRank](https://github.com/AI-SysBio/AbRank) transfer and limited-budget tasks provide a separate retrospective setting. Use only archived outcomes with documented coverage.

Freeze the source ranking and divide the target tasks into changes of units, changes of measurement protocol, and changes of objective. Hide target labels. Compare retaining the ranking, calibrated scores, a joint predictive model and a small random sample of linked records. Test whether the target winner is recoverable and identify the comparisons that remain ambiguous. Account for clusters and overlap between panels.

## Finite test

For a strictly increasing transformation, an ordering is unchanged, including any ties. For a new objective, let two records have source scores $(0.8,0.6)$ and unobserved second scores $(0.2,0.9)$. If the objective puts weight $w$ on the first score and $1-w$ on the second, the first record wins exactly when $w>7/9$. A source ordering alone does not locate that boundary. A second world can reverse the hidden scores and remove the crossing.

Study intervals for the unknown second score and find which remaining comparisons can change the preferred action. Distinguish values that are intrinsically unrecorded from values hidden by the evaluator.

## Evaluation and failure cases

Hold source-task labels and target-task access fixed. Group related measurements before splitting. Compare a source ranking, a monotone recalibration, a predictive joint distribution and a small linked reference sample. Use complete panels for the first replay. For incomplete panels, report ranges over missing outcomes or a qualified cohort-specific result. Audit an unchanged objective as a negative control.

## What would justify a separate paper?

Give conditions under which the target ordering is identified from the source evidence, including a reversal when those conditions fail. If the main result is simply a storage-versus-revalidation curve, fold it into BED-005. Task selection belongs to BED-006.

## Related studies and evidence

[GSE-OBS-001](../../OBS-measurement/OBS-001-reference-data/) · [BED-005](../../BED-experimental-design/BED-005-cert-memory/) · [BED-006](../../BED-experimental-design/BED-006-objective-discovery/)

[Phenotype-LogiCA · GSE-TRN-002](../TRN-002-phenotype-logica/) · [LogiCA-Indel · GSE-COH-005](../../COH-consistency/COH-005-logica-indel/) · [AbRank · GSE-TRN-003](../TRN-003-abrank/) · [POMA · GSE-OBS-004](../../OBS-measurement/OBS-004-poma/) · [BindMode · GSE-TRN-004](../TRN-004-bindmode/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
