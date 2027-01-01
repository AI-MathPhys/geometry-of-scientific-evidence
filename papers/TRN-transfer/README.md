# TRN · Evidence transfer and reuse

[Programme](../../README.md) · [All studies](../README.md) · [Companions](../../companions/) · [Shared tests](../../programme/Evaluation.md)

**What remains valid when the instrument, population or objective changes?**

When the measurement protocol changes, a rank reversal can be meaningful. [Phenotype-LogiCA](https://github.com/AI-SysBio/Phenotype-LogiCA/tree/6ab4e8f1bb9e49063419e52a762f6a1ff9c89044) compares related outcomes on common records. [AbRank](https://github.com/AI-SysBio/AbRank/tree/edb4a178fc125283cd9c920cb2c804db9cc18ee7) supplies distinct transfer and limited-budget tasks. [LogiCA-Indel](https://github.com/AI-SysBio/LogiCA-Indel/tree/63f0bfef3e7bb285030ddc753685584b77430e42) raises the additional question of which comparisons survive a change in the representation of an observation.

**Common experiment.** Freeze a source ranking, a joint predictive model and a small archive of linked outcomes before revealing the target property. A change of units should preserve an ordering. A change of objective need not.

**Boundary with [BED-005](../05-cert-memory/) and [BED-006](../06-objective-discovery/).** First ask whether the old evidence identifies the new ordering. BED-005 prices the additional evidence after storage. BED-006 evaluates the decision to propose a question in the first place.

## Proposed studies

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-TRN-001 · When Can an Old Ranking Answer a New Question?](TRN-001-ranking-transfer/) | Which changes of measurement protocol or objective preserve a choice made from archived rankings? | Proposal |

Each folder contains a research plan, a test for a distinct contribution, pinned sources and a pending review record.
