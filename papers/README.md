# Research catalogue

[Programme](../README.md) · [Foundations](../programme/Foundations.md) · [Companion studies](../companions/) · [Shared tests](../programme/Evaluation.md) · [Registry](../registry.json)

**15 studies in six series.** The nine GSE proposals extend six BED records. Companion manuscripts, software projects and benchmarks have their own authorship and are listed separately. A proposal is a research question. Reproducing a small example does not establish a proposed method.

**Start with [GSE-FND-001](FND-foundations/FND-001-conditional-errors/).** Run the paired-record calculation, compare the consistency diagnostic against simple decision margins, then transfer the comparison to the thermal chamber. The existing [BED](BED-experimental-design/) work can proceed independently. Check the current version of BED-002 before using the original calibration proposal.

## How the series connect

Three routes lead from a scientific question to an experiment. A measurement study tests the operating cost of a predictor. A consistency study asks which model outputs can be combined. An identifiability study tests whether the proposed observation distinguishes the rival explanations at all.

```mermaid
flowchart TD
    F["FND · Which decisions must the evidence support?"]
    O["OBS · What is measured?"]
    C["COH · Which predictions agree?"]
    I["IDN · Which mechanisms can be distinguished?"]
    B["BED · Buy another test, act or abstain?"]
    T["TRN · Which claims transfer to the next question?"]
    F --> O
    F --> C
    F --> I
    O --> B
    C --> B
    I --> B
    B --> T
    T -.-> F
```

## I · Foundations

### [FND · Operational foundations of evidence](FND-foundations/)

Which differences between worlds change the best affordable plan?

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-FND-001 · Which Conditional Errors Change the Next Experiment?](FND-foundations/FND-001-conditional-errors/) | How much independent evidence is needed to check a plan proposed by a possibly inconsistent model? | Proposal with finite check |

## II · Learning from observations

### [OBS · Probabilistic representations and measurement](OBS-measurement/)

What does a model score mean when the reference population or the observed context changes?

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-OBS-001 · How Much Reference Data Makes an Aligned Score Portable?](OBS-measurement/OBS-001-reference-data/) | Which changes in a joint decision can be detected from unpaired reference observations? | Proposal |
| [GSE-OBS-002 · When Is Graph Context Worth Acquiring?](OBS-measurement/OBS-002-graph-context/) | When does paying for a graph improve the decision beyond the information in its availability? | Proposal |

### [COH · Geometry of conditional predictions](COH-consistency/)

When can local predictions, edit paths and partially observed trajectories be combined?

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-COH-001 · What Can a Sparse Audit of Conditional Predictions Certify?](COH-consistency/COH-001-sparse-audits/) | Which unqueried conditional odds can still reverse a specified comparison? | Proposal |
| [GSE-COH-002 · When Do Different Edit Histories Describe the Same Evidence?](COH-consistency/COH-002-edit-histories/) | Which local relations suffice to make edit scores independent of their representation and order? | Proposal |
| [GSE-COH-003 · What Does the Diffusion Clock Tell the Decision Maker?](COH-consistency/COH-003-diffusion-clocks/) | When can a record of noise events change which prediction or stopping rule is defensible? | Proposal with finite check |

## III · Interventions and experiments

### [IDN · Identifiability and dynamics](IDN-identifiability/)

Which observations distinguish mechanisms that recommend different interventions?

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-IDN-001 · Which Interventions Distinguish Otherwise Equivalent Explanations?](IDN-identifiability/IDN-001-intervention-menus/) | Which permitted interventions separate observationally identical systems with conflicting optimal actions? | Proposal |
| [GSE-IDN-002 · Which Observation Times Preserve the Value of an Intervention?](IDN-identifiability/IDN-002-observation-times/) | Can an observation schedule preserve the action contrast while losing parameter sensitivity or trajectory detail? | Proposal |

### [BED · Bayesian experimental design](BED-experimental-design/)

Which test is worth its cost, and when is there enough evidence to act?

| Study | Question | Starting material |
| --- | --- | --- |
| [BED-001 · Certify the Decision, Not the Outcome](01-dag-cert/) | Can we commit to a first step while the best final design is still unknown? | Preprint and code |
| [BED-002 · The Cost of Reusing Questions Under Selective Measurement](02-bayesian-calibration/) | When can a full-access question be reused under selective measurement? | Unified draft |
| [BED-003 · Discover What Matters](03-discovery-cert/) | Can we justify an intervention when the true mechanism might be missing? | Companion draft |
| [BED-004 · Certify the Policy, Not the Trajectory](04-policy-cert/) | When does the cost of verifying a policy depend on where policies disagree? | Companion draft |
| [BED-005 · Remember What Matters](05-cert-memory/) | How much memory saves a future experiment without weakening its guarantee? | Proposal |
| [BED-006 · Objective Discovery](06-objective-discovery/) | Can a system predict which scientific questions will repay their cost? | Proposal |

## IV · Evidence over time

### [TRN · Evidence transfer and reuse](TRN-transfer/)

What remains valid when the instrument, population or objective changes?

| Study | Question | Starting material |
| --- | --- | --- |
| [GSE-TRN-001 · When Can an Old Ranking Answer a New Question?](TRN-transfer/TRN-001-ranking-transfer/) | Which changes of measurement protocol or objective preserve a choice made from archived rankings? | Proposal |

## Publication and review

The [BED index](BED-experimental-design/) keeps the original study IDs, proposal, candidate venues and manuscript links. The [companion catalogue](../companions/) points to work maintained in AI-SysBio and AI-MathPhys. A new project needs a separate scientific claim and a comparison that could defeat it.

Record human review, automated review, proof coverage and public release independently. The [publication guide](../PUBLICATION_GUIDE.md) describes intake and the [templates](../templates/) supply the records. Check the local catalogue and exact illustrations with `python tools/check_programme.py`.
