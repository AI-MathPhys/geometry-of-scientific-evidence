# One Bit, Two Decisions

This record covers drafting. See the [final scientific assessment](final-review.md) for the three independent votes on the revised manuscript.

**Research candidate, 30 December 2026.** [PDF](../paper/main.pdf) · [Source](../paper/main.tex) · [Evidence handoff](consolidation.md)

## What the reviews covered

The imported-manuscript run used the machine-learning track of [Paper Writer Orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator/commit/a00a87486489a3a71fe1195c6696eaa4a6407f04). A paper-specific adapter called the orchestrator's agents and applied its writing guide to LaTeX sections. The host edited and assembled the single source, checked the numerical tables and compiled the PDF. This was a drafting and review run, with no release or acceptance vote.

Astra drafted the main sections and proofs and reviewed each section separately. A visual director specified the graphical abstract and results display. Astra at maximum effort produced the vector drawings. Separate visual checks considered the rendered pages. The paper retains an uncaptioned graphical abstract and uses two numbered figures for the mechanism and participant-level transfer.

Astra, Neon and Opus reviewed the initial scientific draft. They agreed that the mathematical framing was sound on inspection and that the empirical evidence did not show a reliable reduction in purchases at matched performance. Astra and Neon identified missing reproduction details. Opus highlighted the limited implications of the noisy upper bound. All three called for reporting both adaptive wearable arms. Their [recorded comments](commitment-reviews.json) concern the draft they saw. The reviewers did not sign off on the final PDF.

## Changes following review

* The paper now reports all five wearable policies and separately identifies the mean accuracy safeguard, targets and failure loss. The full-budget comparison is descriptive. Its retrospective maxima cannot select a policy on a new participant.
* The empirical comparisons explicitly distinguish shared deterministic masks, routing, decoder refitting and branch-wise macro constraints. CIFAR separate refit drops the standalone constraints before deployment. The threshold studies have no branch-floor arm.
* The supplement specifies data splits, exclusion criteria, participant assignments, feature extraction, numerical tolerances and bootstrap conventions. The empirical studies use shared observations and the comparisons do not establish equivalence.
* The new inherited-lottery theorem separates existence from choosing among tied full-review optima. Astra and Opus separately checked that result and its weighted diagnostic. Linear programs reproduced both rates and compulsory accuracies for four label counts. The construction intentionally uses slack in the minimax criterion.
* The noise discussion distinguishes a weakening upper bound from a lower bound on actual costs. The growing noisy separation uses a decreasing error bound.

## Remaining checks

The [Lean module](../lean/CommitmentSplit.lean) checks the pair construction and scalar implications. It does not formalize the complete probability model, the policy reductions, or every argument in the appendix. A separate attempt to reconstruct a broader formulation stalled over the target specification. The analytic proof in this candidate is restricted to finite observations and label-valued replies. Human review of the manuscript, priority, theorem assumptions and evidence remains pending.
