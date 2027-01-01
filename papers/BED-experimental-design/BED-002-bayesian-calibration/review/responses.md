# Response log for BED-002

[Current responses to the three-provider review](mixed.md) cover the joint-design bounds, transfer and remaining questions. The following log covers earlier work.

[Review report](report.md) · [Evidence](../verification/README.md) · [Literature](literature.md)

This record distinguishes checks run on the earlier manuscript, the reviewed candidate, and changes made after the research decision. None constitutes a human sign-off.

## Original manuscript

| Concern | Action | Remaining scope |
| --- | --- | --- |
| The stated Raman initialization would cost at least 69 units, exceeding a reported average of 45.34. | Withdrew that acquisition comparison. Reconstructed assignment of pure and mixture wells and evaluated frozen interval transfer instead. | The old cost figure is unresolved. It supplies no evidence for the new result. |
| The GLRT could stop on a different action from the recommendation. | Replaced the stopping rule with an anytime interval test that checks the specific action returned. Replayed every acquisition path independently from its tape. | This does not repair the old algorithm or its historical tables. |
| Unsupported assumptions on decision coordinates, singular designs and simultaneous winners. | Removed the asymptotic efficiency and elimination claims. Used the finite acceptable-set game and an explicit strict-exclusion feasibility test. | The new proofs require independent review. |
| Common measurement shifts can defeat internal falsification. | Removed any promise of detecting misspecification before a mistake. Added the shared-offset counterexample and out-of-setting transfer checks. | A separate source of information is needed to validate a common bias. |
| Apparent dominance over other decision designs. | Replayed the 60 paired worlds. The DDC-Joint minus KG regret interval includes zero. New comparisons name the ARED and multi-fidelity proxies. | No ranking of the full published methods follows. |

## Research requested by the chair

### 1. Show when the choice of instrument changes

The new proof compares the joint design to the explicit restriction that both branches must separately minimize their worst-case error. With a fixed purchase probability strictly between zero and one, equality of the joint value and the sum of separate risk bounds holds exactly when a least favorable distribution is shared. The four-state example forces the special state's error to attain both separate maxima, so the difference also holds for the policies themselves. At full completion and one-third error, a binary purchase costs 16/21 under separate optimization and 2/3 under joint optimization. The full label costs 32/45 in expectation at a price of 1.6. It lies strictly between them. The [general family](../verification/separation.csv) includes a five-percent error case. The comparator is restricted. A general randomized decision program can optimize the branches jointly.

### 2. Reconstruct the information available for the workflow problem

Supplied all 81 payoff rows, thresholded acceptance patterns, 15 subset minima and seven nonconstant binary partitions modulo complements. Rebuilt the finite linear programs using a different variable order. The solver-free checker passed 297 numerical certificates, including 170 infeasibility rays. The triple thresholds range from 0.062626 to 0.164899. The full-set minimum is 0.184343. These establish the four-way conflict at 0.175 on this table.

The stability check changes the interpretation. Only 83 of 4,000 task resamples show that conflict at 0.175. At 0.100 the WebShop split supports acceptable responses in 3,379 resamples, allowing responses to be refit. A partition and responses frozen on the historical tasks transferred poorly, with worst regret rising from 0.015 to 0.330. No new independent domain collection was used. The example illustrates the mechanism and cannot establish a population rate.

### 3. Recheck the policy and forecast evidence

Corrected the earlier zero-bias ablation. A shortcut used the signed interval margin even when the minimum absolute mean over the interval was zero. With zero bias the actual population criterion always holds. All 12,000 cases now receive a sufficiency forecast at every prefix, including the 1,391 previously undecided at four readings. The bias-aware 25-reading finding is unchanged.

The second 4,096-run price experiment used fresh seed 107923. The information ratio predicts nine. The observed fixed-rule costs nearly coincide at 15. There, the pilot-minus-reference difference is −1.83 with a paired normal half-width of 1.98. At prices 8 and 32 the pilot still loses to the better fixed rule. A general deployment advantage is unestablished. The trial records retain the sufficient statistics for reconstructing each price policy.

Every one of the 4,096 opposite-gap paths has a complete order of paid and cheap acquisitions. Recomputing the interval test by a second implementation reproduced the charged cost, purchases and first permitted recommendation. Regenerating the records with traces left all original outcome columns unchanged.

### 4. Audit empirical interval transfer

Resampled whole wells, with acquisition pairing preserved, and whole task columns within domain. Refit the radius on each resample. The middle 95 percent of fast-minus-slow Raman miss differences spanned 17.0 to 33.8 percentage points, with wrong endorsements changing by at most 0.08 points over those quantiles. Comparing WebShop to a balanced target of eight tasks gave a miss difference interval from −5.8 to 26.7 points. The workflow contrast remains descriptive. The paper retains this limitation.

### 5. Align the narrative and figures

The reader recognized the frequency question but missed the role of a reference's possible answers. The revised opening shows how tolerance changes the need to distinguish two states. The main figure compares a binary question with a full label. The figure reviewer requested a caption that states both service constraints, noise laws and the scope of optimization. The candidate includes those changes. The original transfer panels moved to the supplement. The first candidate's editorial reviews do not count as approval of these revisions.
