# Shared tests for scientific evidence

[Programme](README.md) · [Foundations](Foundations.md) · [Programme catalogue](../papers/) · [BED protocol](../papers/BED-experimental-design/Evaluation.md) · [Publication guide](../contributing/PUBLICATION_GUIDE.md)

## Before a comparison

Write down the question, target population, possible worlds, admissible actions, available data at each step, interventions, risk tolerance, stopping rule and budget cap. State what an instrument costs, what a single independent observation is and how a failed measurement is charged. Freeze the evaluation split before using it to choose an audit.

In a **matched pair of worlds**, exhibit the observation law that agrees and the comparison that changes. For a positive identification result supply the smallest known separating measurement. If only a bound is known, report the gap to the best lower bound. If permitted observations cannot distinguish the worlds, report the resulting impossibility or abstention.

## What each study has to compare

| Study | Vary while holding access fixed | Closest control | Main outcome |
| --- | --- | --- | --- |
| [GSE-FND-001](../papers/FND-foundations/FND-001-conditional-errors/) | Loop errors and coherent bias separately | Decision margin without the loop diagnostic | Cost to reach the same error and completion |
| [GSE-OBS-001](../papers/OBS-measurement/OBS-001-reference-data/) | Units, target marginals and dependence | Transformed reference and paired validation | Cost of recovering a contrast sign |
| [GSE-OBS-002](../papers/OBS-measurement/OBS-002-graph-context/) | Graph quality, missingness, price and reuse | Availability only, pooled graph and shuffled correspondence | Net benefit after graph costs |
| [GSE-COH-001](../papers/COH-consistency/COH-001-sparse-audits/) | Locations of hidden edges | Complete cycle basis or uniform loop checks | Unresolved comparison width per query |
| [GSE-COH-002](../papers/COH-consistency/COH-002-edit-histories/) | Repeated symbols, allowed edits and length bound | Exhaustive cycles on tiny graphs | Unexplained path or representation disagreement |
| [GSE-COH-003](../papers/COH-consistency/COH-003-diffusion-clocks/) | Replacement, absorbing masks and clock access | Time-matched predictor without counts | Change in decision loss at fixed compute and coverage |
| [GSE-IDN-001](../papers/IDN-identifiability/IDN-001-intervention-menus/) | Permitted intervention set | Full graph identification and direct action comparison | Minimum cost to exclude unacceptable actions |
| [GSE-IDN-002](../papers/IDN-identifiability/IDN-002-observation-times/) | Observation times and response memory | Uniform sampling, prediction and sensitivity designs | Regret at equal sample cost |
| [BED](../papers/BED-experimental-design/) | Six controlled comparisons in the [BED evaluation](../papers/BED-experimental-design/Evaluation.md) | Use the current study-specific comparator | Cost, regret, completion or future value |
| [GSE-TRN-001](../papers/TRN-transfer/TRN-001-ranking-transfer/) | Protocol, property and available linked labels | Ranking alone and a simple recalibration | Target regret and ambiguity before validation |

## Three common evaluations

**Exact finite cases.** Enumerate possible worlds, actions and measurements. Compute the truth independently of the algorithm being tested. Include ties, changes of price, missing support, a case with no useful measurement and a case where the simplest method wins. Closed examples establish only the claims explicitly checked.

**Thermal chamber.** Use the pinned [Thermal chamber](https://github.com/AI-MathPhys/thermal-chamber-bench/tree/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7) as a common instrumented setting. Cross a biased sensor with an omitted fan interaction. Retain pre-choice records, data used by the selector, price, measurement failures, shared trajectory identifiers, sensor revision and the discarded options. Keep hidden truth in a separate evaluator. Do not count several continuations from one record as independent histories.

**Retrospective transfer.** Freeze models and split by independent context. When the data allow, mask a known complete panel, replay competing acquisition policies on the same records and score them against the held-out truth. In a sparse panel document unobserved outcomes and selection assumptions. Never count an unobserved result as a verified negative. Label this evidence retrospective.

## Acquisition, stopping and transfer

Compare selectors with an identical final test. Then compare stopping rules on appropriately sampled histories. Count model evaluations, linked observations, independent validation, retries, resets and preprocessing separately. Record whether an action opened access to later information. Preserve the entire menu when making a global claim.

Use normalized simulation rewards and start with the BED tolerances $\varepsilon=\delta=0.05$ where appropriate. These are planning values. Predeclare the evaluation law and completion target. Report false endorsements among **all** runs, completion by the cap, abstention, deployed regret and capped cost, with paired uncertainty across independent worlds. Include cost at comparable error and completion. Cheap abstention alone is insufficient.

A time-uniform confidence claim requires a valid sequential argument or a preallocated schedule of simultaneous checks. State the filtration, estimand and family of claims. Reusing a validation set after searching for a favourable test requires a new justification or independent evidence.

For transfer, freeze the contents, serialized size and digest of the archive before revealing questions. Keep an untouched set of future tasks, a separate executor and a budget for auditing rejected questions. Compare against doing nothing and collecting fresh evidence. The [six original BED briefs](../papers/BED-experimental-design/) retain their own proof obligations.

## Follow-up studies from DAG-Cert

Use the [archive comparison](research-notes/dag-cert/README.md) to distinguish prior results from proposed tests. For BED-007 report null cost and error in every placement. For GSE-IDN-008 report abstention at indistinguishable mechanisms and whether the safe region has interior. For BED-008 price computation separately and distinguish a posterior guarantee from uniform repeated-sampling safety. Freeze the evaluation families and the cost model before comparing methods.
