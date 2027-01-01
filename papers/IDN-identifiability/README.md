# IDN · Identifiability and dynamics

[Programme](../../README.md) · [All studies](../README.md) · [Companions](../../companions/) · [Shared tests](../../programme/Evaluation.md)

**Which observations distinguish mechanisms that recommend different interventions?**

Two explanations can forecast the same trajectory while disagreeing about a new intervention. [Causal-TIN](https://github.com/AI-MathPhys/causal-tin/tree/d79b511c79b29cab9504f61cf357b72e94c20f39) motivates the distinction between predictive dependence and intervention response. [MemDyn](https://github.com/AI-MathPhys/MemDyn/tree/514ff419c58018c9862cde6e39a63e25869184ab) and [MemGRN](https://github.com/AI-SysBio/MemGRN/tree/2ee32762d88d0814d8df0a1baaf8107c7ed4f70f) suggest controlled examples in which interaction strength and memory can compensate for each other.

**Common experiment.** Hold the observed histories fixed. Vary which intervention is permitted in the first study and which times are observed in the second. [Differentiable Renewal Networks](https://github.com/AI-MathPhys/diff-renewal-network/tree/5aafab5414946ef50e1c52d41ba3edcba002e5b0) supplies the distinction between preserving an output and preserving its parameter derivative. The decision may require neither full reconstruction nor every derivative.

**Boundary with [BED-003](../03-discovery-cert/).** Begin with a specified family and an exact observation law. BED-003 adds uncertainty about mechanisms outside that family.

## Proposed studies

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-IDN-001 · Which Interventions Distinguish Otherwise Equivalent Explanations?](IDN-001-intervention-menus/) | Which permitted interventions separate observationally identical systems with conflicting optimal actions? | Proposal |
| [GSE-IDN-002 · Which Observation Times Preserve the Value of an Intervention?](IDN-002-observation-times/) | Can an observation schedule preserve the action contrast while losing parameter sensitivity or trajectory detail? | Proposal |

Each folder contains a research plan, a test for a distinct contribution, pinned sources and a pending review record.
