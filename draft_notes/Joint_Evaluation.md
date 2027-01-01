# Shared evaluation across the six original BED papers

[Programme](../README.md) · [Shared tests across all series](../programme/Evaluation.md) · [Original protocol, p. 11](Research_Programme.pdf#page=11) · [BED index](../papers/BED-experimental-design/)

For the [three DAG-Cert follow-ups](../programme/DAG-Cert.md), use the [additional evaluation criteria](../programme/Evaluation.md#follow-up-studies-from-dag-cert) and each proposal’s own error guarantee and cost model.

Use matched worlds to measure the value of a new observation. Start from the [thermal chamber simulator](https://github.com/AI-MathPhys/thermal-chamber-bench/tree/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7) and its [campaign archive](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py). Check its [sample data](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/results/sample_campaign_archive.jsonl) against the selected revision. Treat illustrative scenarios as design checks. Establish performance on a separate evaluation set.

## Comparisons to freeze before evaluation

| Paper | Change one factor at a time | Closest comparison | Primary outcome |
| --- | --- | --- | --- |
| [BED-001](../papers/BED-experimental-design/BED-001-dag-cert/) | Number of shared terminals and whether a shared terminal can win | Structured identification or best-leaf search with equal bounds | Cost to commit |
| [BED-002](../papers/BED-experimental-design/BED-002-bayesian-calibration/) | Purchase budget, reply noise and acceptable actions | Inherited question with refitted decisions versus full redesign | Purchase cost at the same accuracy target |
| [BED-003](../papers/BED-experimental-design/BED-003-discovery-cert/) | Mechanism availability, load and intervention price | Fixed-family calibration, causal optimization and direct testing | Intervention regret |
| [BED-004](../papers/BED-experimental-design/BED-004-policy-cert/) | Disagreement frequency and conditional harm | Paired or stratified trials with identical reset access | Verification cost |
| [BED-005](../papers/BED-experimental-design/BED-005-cert-memory/) | Archive capacity, drift and task novelty | Choice-only records and summaries at equal bytes | Fresh validation cost |
| [BED-006](../papers/BED-experimental-design/BED-006-objective-discovery/) | Source of questions and identity of executor | Fixed agenda, expert, novelty, random and no-search policies | Realized value after cost |

## Selective measurement in BED-002

The [unified candidate](../papers/BED-experimental-design/BED-002-bayesian-calibration/candidates/unified-9f48b28390fc2433/main.tex) studies whether a question designed for every case remains affordable when answers are bought selectively. Fix what is free, the reply channel, the acceptable actions, the target accuracy and the eligible question family. Compare inherited questions with refitted decision rules, inherited rules and full redesign. Check both feasibility and the cost of purchase. Count missed targets and report how often both methods reach the required quality. The current image and activity comparisons leave savings at matched accuracy unresolved.

Retain the [original sensor calibration problem](Research_Programme.tex#L260-L282) as a distinct test. Vary probe price, bias bound and reference access against robust and multi-fidelity acquisition with identical bias information. It does not test the selective-question theorem.

## Estimands and accounting

For decision $d$, objective $U$ and world $w$, use regret $R_U(d,w)=\max_{a} V_U(a,w)-V_U(d,w)$. A model can rank experiments by expected reduction in posterior regret per unit cost. Report the frequency of false endorsements separately. A model's posterior probability alone does not establish a repeated-sampling guarantee.

- Normalize simulated returns to $[0,1]$. Start with $\varepsilon=\delta=0.05$ and vary each. Freeze the evaluation law, valid actions, cap $K$, sampling unit, price schedule, seed split and completion target before the test.
- Report the fraction of **all runs** that endorse a decision with regret above $\varepsilon$, completion by the cap, abstention, deployment regret and capped cost. Count resets, validation, replay and failures. Assign the full budget to unfinished runs in Paper 5. Separate reward earned while learning from deployment value.
- Use binomial intervals for independent run indicators and paired intervals across matched worlds for costs and regret. Keep repeated continuations of one sampled history together. Use exact values where available and propagate uncertainty in the reference elsewhere. Compare savings only at comparable error and completion.
- For repeated claims, allocate $\delta_j$ before observing test $j$. A family bound requires conditional validity given the past and $\sum_j\delta_j\leq\delta$ on every run. For reused observations establish simultaneous coverage or use fresh data. A guarantee covers only the stated worlds, assumptions and claims.

## Separate test selection from stopping

Hold the final test fixed while comparing a joint predictive model, direct rewards and embedding-based exploration. Then vary the stopping rule on compatible histories with the same observation law. Retain discarded contenders in the global comparison unless a valid bound rules them out.

Compare continued exploration, checking the two leaders, switching halfway and switching by estimated regret reduction per cost. Train the switch on development worlds. Vary correlation error, reward noise and representation quality. Include shuffled embeddings and early screening failures. Cross sensor bias with the hidden fan interaction in a separate factorial experiment to distinguish calibration from discovery.

For retrospective multimodal checks, compare frozen predictors including a linear baseline. Compare joint error prediction, similarity, mean past loss and random selection on held-out contexts. Use a known signal to test metric sensitivity and describe the result as retrospective.

## Evidence to carry forward

Record the world and split, information available at selection, feasible alternatives, instrument version, sampling probability, independent trial and shared prefix IDs, rejected candidates, stopping bound, risk allocation, costs and outcome. Keep hidden oracle values in a separate evaluator. Extend the archive explicitly if a field is missing.

Use development campaigns to design the storage policy. Freeze serialized bytes and hashes before revealing future tasks. Keep test worlds and questions inaccessible to the proposer. For Paper 6, account separately for the cost of independently auditing rejected questions. Report failures and negative results alongside successful transfers.
