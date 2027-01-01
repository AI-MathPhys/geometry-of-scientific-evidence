# Bayesian calibration research archive

[Three-model synthesis](synthesis/README.md) · [Formalization records](lean/README.md) · [Historical proof locations](historical.md)

This directory preserves the original inventory. The subsequent synthesis records a verification update for F061 and an ongoing dispute for F055. The Lean subdirectory contains the newer F061 module. The source manuscript has not changed.

[All 72 records](inventory.md) · [Manuscript at review](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/783ea1df5593f321dff37090f3afc103fb4a7e09/papers/02-bayesian-calibration/paper/main.pdf) · [Earlier manuscript](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.pdf) · [Finite checks](../verification/exploration_checks.md)

The index covers 42 campaign receipts, earlier evidence, initial screens and ten explicit additions covering manuscript results and diagnostic checks. There are 15 original theory investigations and three revised formulations. The 72 entries include repeated views of the same data, including pilot and full studies. They are not 72 independent tests.

## Reading the theory

The [binary frontier](arguments/F058.md) and [general answer capacity](arguments/F061.md) concern sets of acceptable actions and uninformative free observations. The [commitment split](arguments/F057.md) concerns one correct class, potentially informative free observations and independent purchase. The [noise transition](arguments/F063.md) uses a mean safeguard and permits selection conditional on the question. The distinctions matter when comparing conclusions.

Each argument links to its original proposal, mathematical audits, available reconstruction, qualifications and dispute state. These are historical research materials. In particular F057 covers a broader question than the reviewed draft's finite statements. A conflict flag applies to that reconstruction. It does not establish a counterexample to the manuscript. F067–F069 record later formulations of F070, F064 and F059. Read the changes before using an earlier proof.

## Reading the experiments

The [CIFAR](records/F043.json) and [wearable](records/F044.json) confirmations reopened the empirical savings claim. The [reproduction guide](../verification/commitment-evidence.md) identifies the underlying comparisons. The archive includes metrics, protocols where recorded, unfavorable results, and model assessments. It excludes raw external datasets, private sessions and transient work files.

## Integrity

Combine sources.json with the manuscript and reports objects and an items object keyed by each record filename without its extension. The inventory hash in hashes.json is SHA-256 over Python json.dumps with sort_keys=True and other defaults, encoded as UTF-8. Individual record hashes follow the same convention. The manuscript text in the review input is normalized for scientific assessment. Its source hash identifies the original TeX.
