# COH · Geometry of conditional predictions

[Programme](../../README.md) · [All studies](../README.md) · [Companions](../../companions/) · [Shared tests](../../programme/Evaluation.md)

**When can local predictions, edit paths and partially observed trajectories be combined?**

A closed loop of local comparisons should return to its starting value if the scores arise from one potential. [Hodge-MLM](https://github.com/AI-MathPhys/hodge-mlm/tree/8f5bceb6b1461b8d3aadc4bda5661b61d9ded328) supplies the fixed-length case. [LogiCA-Indel](https://github.com/AI-SysBio/LogiCA-Indel/tree/63f0bfef3e7bb285030ddc753685584b77430e42) introduces changes of length and equivalent descriptions of the same edit. A sparse audit may miss the loop that matters.

**A different kind of path.** In [Diff-LogiCA](https://github.com/AI-SysBio/Diff-LogiCA/tree/51764fe172c759db9bfc39b896f303d5047e9990) the intermediate state can carry information about a noise process. [ClockCert](https://github.com/AI-MathPhys/non-markov-diffusion/tree/64085e2c9df95e595608a2ce80678ebd29dbdfcd) provides a setting in which the value of observing that process depends on the channel. A history effect can be legitimate. First establish whether the two paths were meant to represent the same observation.

**Boundary with [FND](../FND-foundations/).** A cycle test concerns compatibility. Claims about errors shared by compatible models require an independent reference.

## Proposed studies

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-COH-001 · What Can a Sparse Audit of Conditional Predictions Certify?](COH-001-sparse-audits/) | Which unqueried conditional odds can still reverse a specified comparison? | Proposal |
| [GSE-COH-002 · When Do Different Edit Histories Describe the Same Evidence?](COH-002-edit-histories/) | Which local relations suffice to make edit scores independent of their representation and order? | Proposal |
| [GSE-COH-003 · What Does the Diffusion Clock Tell the Decision Maker?](COH-003-diffusion-clocks/) | When can a record of noise events change which prediction or stopping rule is defensible? | Proposal with finite check |

Each folder contains a research plan, a test for a distinct contribution, pinned sources and a pending review record.
