# Final scientific review of One Bit, Two Decisions

30 December 2026 · BED-002 · [Manuscript](../paper/main.pdf) · [Report PDF](final-review.pdf) · [Full responses and rubric](final-review.json) · [Reproduction](../verification/commitment-evidence.md)

**All three reviewers place this manuscript at or above acceptance. None recommends spotlight or oral. All judged scientific desk risk low or very low and reported no acceptance-blocking error.**

| Reviewer | Effort | Rating | Confidence | Spotlight | Oral |
| --- | --- | --- | --- | --- | --- |
| Astra | high | Strong acceptance | High | No | No |
| Neon | high | Acceptance | High | No | No |
| Opus | xhigh | Acceptance | Medium | No | No |

### What convinced the panel

A question determines what information reaches the classifier. The decision rule determines how the classifier uses it. The panel found the distinction clear and the three proofs convincing on inspection. The disagreement concerns the reach of the results.

### Astra · Strong acceptance

Astra gives the most weight to the combination of exact reuse, a sharp order of growth for the cost of branch constraints, and the penalty for choosing the wrong full-review optimum. A more useful design would work before the eventual accuracy target is known.

### Neon · Acceptance

Neon values the conceptual distinction and candid negative results. The exact guarantee allows a different randomized question for each free observation. The real applications use a single deterministic question within each fitted task. That gap limits the practical conclusion.

### Opus · Acceptance

Opus sees a genuine theoretical contribution but questions the practical risk illustrated by Theorem 3. The expensive design throws away information that it could retain at the same worst-class score. A second selection criterion would discard this particular design.

*These are independent model assessments of the research draft on a five-tier scale. They are not conference decisions or estimates of acceptance probability.*

## Where the results hold

**A full-review score can conceal a large difference in cost. The unresolved question is whether that difference survives a sensible choice among tied designs.**

### Theorem 1 · A compatible question exists

With perfect replies, an independent purchase coin and unrestricted questions chosen after the free observation, a suitable optimal full-review lottery can support the minimum purchase rate. The coupling separates at most two pairs of labels. It uses the target-specific joint solution. It does not select one lottery for every later target.

### Theorem 2 · Standalone accuracy can be expensive

At a classwise target of one half, requiring the assisted and unassisted rules each to stay close to its own standalone optimum can multiply purchases by a factor of order min(K, 1/η). Here K counts classes and η is the allowed shortfall. The lower-bound construction already works with the free branch floor alone.

### Theorem 3 · Tied designs can behave differently

For 50 labels, two full-review designs each reach 52.08% worst-class accuracy. After refitting, one requires 7.41% review to reach the 50% target and the other requires 50%. The ratio is 6.75. These are exact-model quantities from a constructed example.

The second design asks constant questions on overlapping states. The first improves accuracy for group A without hurting group B at full review. This is why Opus and Neon ask whether the gap survives after eliminating designs that are worse somewhere and better nowhere. The objection narrows the interpretation of the example. It does not invalidate its arithmetic.

### What remains unverified

The reviewers did not establish priority against the literature. They suggested checking minimax quantizer design, equivalence of losses, list prediction and team decision theory. A separate attempt to reconstruct a broader result stalled over the target specification. The 15 compiled Lean lemmas cover the pairing construction and scalar steps. The full policy reductions remain analytic.

## What the comparisons identify

**The strongest experimental result is a limit on interpretation. The studies distinguish routing from question choice, but none establishes a saving at matched quality on new people.**

### Images · Section 3.2 and Table 1

At 50% review, joint design improved worst-class error by 2.182 percentage points over uniform routing and 0.124 points over full refitting. The latter missed the prespecified one-point margin. Joint design breached the macro-error allowance in 47 of 80 superclass-by-split cells. The four splits share images.

Full refit and separate refit report the same aggregate scores in all 16 jobs. Separate refit releases its decoder constraints before deployment. This comparison cannot measure the penalty for enforcing the standalone floors in Theorem 2.

### Three sensor archives · Section 3.3 and Table 3

In air monitoring, household load and phone motion, joint selection and refitting a full-access threshold produced identical fitted policies at both budgets. Differences from uniform routing reflect allowing routing to change with refitting. There is no separate branch-floor test in this comparison.

### Wearables · Sections 3.4–3.5 and Tables 2 and 4

Joint and separate design used the same binary question in all eight participant folds at their chosen budgets and at full purchase. This was mask 9, which groups sitting with descending stairs. The observation comes from the saved curves. The request difference therefore cannot be attributed to a change of question. Separate design also imposed branch-specific macro safeguards.

Joint requested 56.25% of answers versus 75% for separate design. It passed on zero participants versus one. With no paired successes, the matched-quality cost ratio is undefined. Even the fitted full-purchase policy missed the 75% class floor on all eight people. This describes transfer of the fitted rules, not the best possible policy on a new population.

*The panel read the artifacts without executing them. Separate local replays checked the two exact examples, 964 parameter cases, four inherited-lottery sizes, 40 wearable deployments, all 440 grid points and the six threshold comparisons. All 16 CIFAR jobs reproduced the stored scores within 1e-10. The replays add no independent observations.*

## What could change the rating

**The strongest next step is to turn the existence result into a rule for choosing a question before the target is known. The panel did not recommend another broad sweep of similar datasets.**

### First priority · Resolve the tie-breaking objection

Remove full-review solutions for which another feasible solution improves at least one class and hurts none. Determine whether the worst purchase ratio among the remaining optima can still grow with the class count. A separation or a bound for an explicit selection rule would answer the central objection.

Astra suggests randomizing the unused parts of each binary partition as one route to a uniform guarantee. Its fixed-noise construction is also a research lead. Neither suggestion has been independently established in this review. Distinguish an example with persistent errors from a guarantee for every noisy channel.

### Second priority · Test the same quantities as the theory

Use the existing count tables for a controlled diagnostic. Permit questions conditional on the free prediction, hold purchase rates constant and vary the branch floors. Separate these empirical-law calculations from held-out tests. For noisy replies the optimization must use reply-cell probabilities. A practical savings claim still requires a frozen feasible target and paired successes on fresh evaluation data.

### Writing and oral-level scope

Add a compact comparison of which policies may change the question, routing and decisions. State how the costly lottery uses constant questions in the main text. Explain the identical CIFAR scores and the shared wearable question. These edits improve clarity. Oral-level evidence would require a more general design principle or a convincing deployment consequence.

*All three reviewers received the same complete LaTeX and supporting data without prior votes. They reviewed source and figure specifications, not rendered page images. The draft has nine main pages, one reference page and ten supplementary pages. Human review remains pending.*

## Audit trail

Astra ran at high effort, Neon at high and Opus at xhigh. The models were configured as GPT-6.3 Astra, Gemini 4 Neon and Claude Opus 5.6. The five ratings run from below acceptance through acceptance, strong acceptance and spotlight to oral. The report preserves the individual judgments. No score was averaged into a tier.

The actual panel input included row summaries for the three threshold studies. The panel could not independently verify the bootstrap ranges from those summaries. The local audit subsequently replayed the fitted probabilities and 4,000 paired block resamples per archive. The reviewer comments in the JSON are preserved as received. The number of real-data archives is five, counting the phone and five-activity studies separately.

The [reviewed source](../paper/main.tex) and [reviewed PDF](../paper/main.pdf) are unchanged. The raw reviewer outputs concern this candidate. The [draft-stage record](commitment-split.md) documents an earlier review and the edits that preceded this one.

| File | SHA-256 |
| --- | --- |
| paper/main.tex | `f1aa5dfbfcd09b61ccf0748e87187e9e04d70c8be94c4789e9c59f3cfd4aeac5` |
| paper/main.pdf | `6aabbbce71d400f8c0fe3a058642af2023457e7083c6f72e493838d4b06e041b` |
| paper/neurips_2026.sty | `44e434a8686f64e7f79ab7c2cbf6eeb3d47576bed75b6bb1f60ee1ea47140cf2` |
