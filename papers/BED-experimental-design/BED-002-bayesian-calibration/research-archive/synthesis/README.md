# Which result should lead BED-002?

**The panel recommends developing the purchase frontier first, by two votes to one.** Preserve the [current classification manuscript](../../paper/main.pdf) as a separate article. The panel did not approve a rewrite or assess a new manuscript for spotlight or oral selection.

[Allocation and proof plan](allocation.md) · [All research records](../inventory.md) · [Historical proofs](../historical.md) · [Lean modules](../lean/README.md)

| Reviewer | First choice before the new proof check | Updated choice | Main reason |
| --- | --- | --- | --- |
| [Astra](astra.md) | Frontier | Frontier | The sharp price survives redesign of both decision rules. |
| [Neon](neon.md) | Classification | Classification | The existing manuscript and empirical protocols fit classification better. The frontier warrants its own theory article. |
| [Opus](opus.md) | Classification | Frontier | The checked general result resolves the largest uncertainty about readiness. |

Astra reconciled the reviews. This is a separate role and carries no additional vote. The reviewers agree on separating the settings. They still disagree about individual results. Of the 72 entries, 60 received at least two different placement recommendations. The chair assigned seven to the main text, six to the supplement, 38 to companion work and 21 to exclusion with reasons. All remain archived.

## Why the distinction matters

In the frontier setting several actions can be acceptable in one state, and free observations have the same distribution in every state. A decision maker can choose a question with up to k noiseless answers. Consider two ways of committing in advance. One requires the free and paid decisions to perform optimally in isolation. The other preserves a favorably selected question distribution that is optimal under compulsory review, while allowing both decision rules to change. The sharp worst-case ratio to the jointly optimized purchase rate is the same in both cases.

$$
\sup \frac{q_R}{q_J}=\sup \frac{q_S}{q_J}
=\frac{1}{1-(1-1/k)^{k-1}},\qquad k\geq 2.
$$

For one bit this gives a limiting factor of two. A finite instance can approach the bound. No admissible finite instance attains it. It is a worst-case statement. It does not predict a twofold saving on a classification benchmark.

The existing paper assumes one correct class and permits questions conditional on the free observation. A suitable noiseless question can then serve two different candidate pairs. These assumptions explain why favorable reuse can be free there. The inherited-lottery result, adaptive rules and observation noise deserve their own analysis. The [noise transition](../arguments/F063.md) is a particularly useful bridge between the classification question and the empirical safeguards.

## What is checked

The [recorded kernel checks and coverage assessment](../lean/F061.json) for F061 arrived during the panel review. The proposal, source and kernel receipt were matched by their recorded hashes. The table maps scientific claims to the archived Lean source. These checks concern the specified model. They do not certify literature priority, the whole manuscript or the neighboring results.

| Claim | Lean declaration |
| --- | --- |
| Common sharp supremum and finite nonattainment | [sharp_frontier](../lean/F061.lean#L3877-L3884) |
| Restriction on redirecting answers | [redirected_answer_cap](../lean/F061.lean#L1098) |
| Matching family | [refit_ratio_approach](../lean/F061.lean#L3791) |
| Operational equivalence and finite witness | [operational certificate](../lean/F061.lean#L6722) |
| Attainment of individual optimal rates | [attained certificate](../lean/F061.lean#L7362) |
| Limiting family and the ternary example | [limit certificate](../lean/F061.lean#L8275-L8283) |
| Common observation law | [measured certificate](../lean/F061.lean#L9440) |
| Sufficient tolerance and persistence | [slack](../lean/F061.lean#L9653) and [tolerance](../lean/F061.lean#L9935) certificates |

## Before writing

**The scope decision is complete. Drafting is on hold.** The historical proof text has been [recovered](../historical.md). Reconcile the older definitions of list coverage, favorable ties and branch constraints with the formulation above. Verify that the intended theorem statements use precisely the checked hypotheses.

1. Recheck [the binary fixed-rate frontier](../arguments/F058.md) at the transition and endpoints. The independent derivation matched, while Lean coverage is partial.
2. Audit [the tolerance split](../arguments/F056.md), especially the two branch floors, normalization and orientation of the finite example. Use [the corrected formulation](../arguments/F067.md) for the half-rate refinement. State the applicable tolerance range.
3. Preserve [the failed image study](../records/F043.json) and [the failed participant-transfer confirmation](../records/F044.json) as tests outside the theoretical model. Neither establishes practical savings at matched quality. Recheck group definitions and denominators before using supplementary numerical illustrations.
4. Check the closest literature before making priority claims. The outstanding adaptive dispute belongs to the classification work and does not determine the frontier result.

## Review history

The [initial reviews](initial.json) used the linked manuscript, full author arguments, comparison qualifications, historical claim summaries and empirical records. A freshness check detected the new F061 verification and a further unresolved F055 attempt. Each reviewer received its own assessment and the changed evidence for an [independent update](update.json). Each retained its original placements except for the entries explicitly amended. The final chair had all three complete original opinions and all three updates. The [combined record](review.json) and [allocation table](allocation.md) give the revised decisions. Initial narrative comments are historical wherever a later update supersedes them.

To reproduce the updated inventory hash, replace science_id and the two indicated items in the [original inventory](../README.md) using [the changed records](changed-records.json). No other evidence changed between the two snapshots. The [orchestrator revision](https://github.com/AI-MathPhys/paper-writer-orchestrator/commit/d156dbe43aa710ad79b8273dac0a37ee67a3681c) supplied the independent coverage review. A project-specific follow-up handled the incremental update. The main manuscript, source archive and experimental results remain unchanged.
