# OBS · Probabilistic representations and measurement

[Programme](../../README.md) · [All studies](../README.md) · [Companions](../../companions/) · [Shared tests](../../programme/Evaluation.md)

**What does a model score mean when the reference population or the observed context changes?**

A model can produce a sharper score after receiving context even when a change of units or of the reference population makes that score difficult to compare. [LogiCA](https://github.com/AI-SysBio/LogiCA/tree/468a395e82fa789235f1cad5ceba97a5244fadba) retains token-level outputs, [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d) extends the measurement space, and [Node-LogiCA](https://github.com/AI-SysBio/Node-LogiCA/tree/8df72e9aede20d07f223345a08085d5f3a7dd126) changes the information available at prediction time.

**Common experiment.** Freeze the cases and decision rule. First change only the unit or marginal reference. Then allow a graph to be purchased on selected cases. [Calibrated-LogiCA](https://github.com/AI-MathPhys/calibrated-logica/tree/42d6886d031f619f80017f445f536b738fc53441) and [Mixed-Measure MLM](https://github.com/AI-MathPhys/mixed-measure-mlm/tree/089649ca72247a749e059b39f64a8687e29c2d7f) motivate checks of the first change. Test the second against the availability flag alone.

**Boundary with [BED-002](../02-bayesian-calibration/).** BED asks if the question chosen for universal access is still usable under limited access. Here the costs come from estimating a reference or acquiring a particular type of input.

## Proposed studies

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-OBS-001 · How Much Reference Data Makes an Aligned Score Portable?](OBS-001-reference-data/) | Which changes in a joint decision can be detected from unpaired reference observations? | Proposal |
| [GSE-OBS-002 · When Is Graph Context Worth Acquiring?](OBS-002-graph-context/) | When does paying for a graph improve the decision beyond the information in its availability? | Proposal |

Each folder contains a research plan, a test for a distinct contribution, pinned sources and a pending review record.
