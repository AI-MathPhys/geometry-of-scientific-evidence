# GSE-OBS-006 · Calibrated-LogiCA

**Authorship** · Aurélien Pélissier (proposal). The paper byline is open.

**Target venue** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/) (proposed conference). The proposed loss connects representation learning to uncertainty estimation. The key test is whether calibration survives both class imbalance and missing positive labels.

**Alternative** · [Transactions on Machine Learning Research](https://www.jmlr.org/tmlr/). TMLR fits a narrower empirical analysis of the calibration trade-off across datasets.

**Verification** · Unverified

[**Read the proposal**](paper/proposal.md) · [OBS series](../) · [All papers](../../) · [Source document](https://github.com/AI-MathPhys/calibrated-logica/blob/42d6886d031f619f80017f445f536b738fc53441/docs/RESEARCH_PROPOSAL.md) · [Project](https://github.com/AI-MathPhys/calibrated-logica/tree/42d6886d031f619f80017f445f536b738fc53441)

## Calibration-Preserving Logit-Space Contrastive Alignment under Long-Tailed Imbalance and Positive-Unlabeled Mismatches

**Research proposal** · When can contrastive alignment preserve the interpretation of a conditional probability?

This proposal uses the name Calibrated-LogiCL for its objective. Its reference and sampling assumptions matter when a model score is reused under a different observation policy.

## Connection to the programme

Vary the population used as a reference, the prevalence of hidden matches and the availability of paired validation. Keep changes to the training sample distinct from independent measurements.

Related studies · [GSE-FND-001](../../FND-foundations/FND-001-conditional-errors/) · [GSE-OBS-001](../OBS-001-reference-data/) · [GSE-COH-001](../../COH-consistency/COH-001-sparse-audits/)

## Version and credit

The repository contains a research proposal. Its text is reproduced here with whitespace normalized. The link to preliminary results points to the original commit. The programme ID follows the work across revisions. Cite the copy you use with its original authorship and publication details.

[Source revision and checksums](provenance.json) · [Review for the next revision](review/human.md)
