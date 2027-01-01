# Lean research records

[Return to the archive](../README.md) · [Finite checks and shared model](../../verification/exploration_checks.md) · [Current manuscript lemmas](../../lean/CommitmentSplit.lean)

Each standalone file is a snapshot for one finding. Modules repeat declarations. Check them individually with Lean 4.36.0 and Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Source hashes and stored axiom reports are in the accompanying JSON. These are archived kernel runs. No new compilation is implied.

VERIFIED means the selected source passed the kernel and a model judged its coverage exact for the specified target. PARTIAL means the selected intermediate source passed the kernel and leaves obligations. Read the coverage assessment alongside the original assumptions and any later corrections. In particular, F059 predates the narrowed formulation F069. The broad F057 and F064 investigations have no corresponding complete module in this collection.

| Record | Original study | Coverage | Kernel and scope |
| --- | --- | --- | --- |
| [F055](F055.lean) | [adaptive_commit_split](../records/F055.json) | PARTIAL | [Round 3](F055.json) |
| [F056](F056.lean) | [binary_slack_split](../records/F056.json) | PARTIAL | [Round 11](F056.json) |
| [F058](F058.lean) | [complete_binary_frontier](../records/F058.json) | PARTIAL | [Round 9](F058.json) |
| [F059](F059.lean) | [fixed_bit_compatibility](../records/F059.json) | VERIFIED | [Round 9](F059.json) |
| [F060](F060.lean) | [informative_price_ceiling](../records/F060.json) | PARTIAL | [Round 30](F060.json) |
| [F061](F061.lean) | [k_answer_refit_frontier](../records/F061.json) | VERIFIED | [Round 33](F061.json) |
| [F062](F062.lean) | [label_count_price](../records/F062.json) | PARTIAL | [Round 8](F062.json) |
| [F063](F063.lean) | [noisy_refit_transition](../records/F063.json) | VERIFIED | [Round 16](F063.json) |
| [F065](F065.lean) | [refit_detection_rate](../records/F065.json) | PARTIAL | [Round 28](F065.json) |
| [F066](F066.lean) | [refit_only_price](../records/F066.json) | VERIFIED | [Round 23](F066.json) |
| [F067](F067.lean) | [revision_4735cfc5d1447c27_3](../records/F067.json) | PARTIAL | [Round 25](F067.json) |
| [F068](F068.lean) | [revision_565ec22db85a783d_2](../records/F068.json) | PARTIAL | [Round 18](F068.json) |
| [F069](F069.lean) | [revision_c6d57be0d4063137_2](../records/F069.json) | PARTIAL | [Round 25](F069.json) |
| [F070](F070.lean) | [robust_refit_price](../records/F070.json) | PARTIAL | [Round 26](F070.json) |
| [F071](F071.lean) | [separate_slack_law](../records/F071.json) | PARTIAL | [Round 24](F071.json) |
| [F072](F072.lean) | [sharp_refit_frontier](../records/F072.json) | PARTIAL | [Round 19](F072.json) |
