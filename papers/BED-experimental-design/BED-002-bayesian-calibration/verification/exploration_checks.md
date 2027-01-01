# Verification of the five exploratory purchase results

These checks establish finite instances and conditional lemmas. The general theorems remain provisional. None of the computations below measures performance on noisy human labels.

| Claim | Exact check | Remaining obligation |
| --- | --- | --- |
| Refitting after question commitment | The 24-action example needs joint purchase 1/2 and refitted purchase 17/26. Enumeration checks 26,688 states and 3,456 ordered refits of forced decoder ranges. | Formalize the family and limiting argument. An independent mathematical reconstruction matched them. |
| Higher-rate frontier | At joint purchase 1/2 the four-X example gives 3/5 after refitting. It has 638,976 states and 12,288 ordered refits. | Establish the universal envelope, limiting construction and nonattainment. The finite value 3/5 is below the proposed supremum 3/4. |
| Robustness to full-purchase slack | Thirty rational prior checks and ten stationary-point identities pass. Lean proves the cleared square inequality conditional on stationarity. | Justify the reusable mass, uniform deficit bound, refitting obstruction and sharp limiting constant for all admissible instances. |
| Noisy classification | All 784 pairs of edges admit simultaneous separation on eight labels. The local constraint check considers all 128 binary assignments up to reversal, including the constant assignment. Nine mixtures reproduce the proposed slack arithmetic. | Verify the complete stochastic argument including the general mean-error safeguard. The eight-label checks alone give no distributional guarantee. |
| Lower-rate frontier | At joint rate 1/5 the eight-X variant with paid success 5/6 gives refitted purchase 3/10. Enumeration checks 32,256 states and 2,904 ordered refits. | Prove the entire low-rate envelope. This finite example chooses six Z pairs to keep enumeration small. It does not attain the supremum. |

## Independent check of the refitting example

Given the construction and proposed values without the proof or dual priors, Neon independently derived the joint rate 1/2 and the restricted rate (14s+3)/(2(10s+3)) for all positive integers s. Astra compared the two derivations and recorded a match. In particular, the ratio tends to 7/5. The check supports the specified family under unrestricted binary questions. It establishes neither independent discovery of the construction nor sharpness across all instances. The first reconstruction used a different question menu and was excluded after the discrepancy was identified.

## Independent check of noisy classification

Neon independently recovered the noiseless equality, the eight-class slack curve and the conditional continuity bounds. Astra recorded a match with two qualifications. The definition of eligibility requires a nonempty question set, so for a singleton alphabet one must allow a constant question. The reported free accuracy 195/640 uses uniform class weights. The safeguard arguments retain the relevant margin or strictly feasible free-rule assumptions.

The pointwise Lean proof establishes that a single binary question preserves every correct prediction of either of two realized decoders when the response equals the label. Run `lean +leanprover/lean4:v4.36.0 ../lean/RefitCompatibility.lean` to check it. The coloring proof uses no axioms. The compatibility and noisy recoloring lemmas use only the three standard axioms listed below. Formalizing the randomized coupling, purchase masses, expected budget and risk bounds remains necessary.

## Shared finite probability model

[DecisionModel.lean](../lean/DecisionModel.lean) represents private randomness at a fixed observation by a finite lottery over plans. It constructs a Mathlib probability mass function from nonnegative real weights summing to one. The plan’s purchase flag, answer map and decoder may share the same random draw. The proof of `question_mass` bounds the purchased mass of every question event by its original mass. The success decomposition works even at zero and full purchase.

The theorem `dual_bound` lifts a pointwise bound on deterministic plan scores to a randomized policy. The specialization `refit_witness_threshold` derives the rate 17/26 from the specified score ceilings and success target. Establishing those ceilings from the entire optimal lottery face remains a distinct proof obligation.

Two arguments in [JointRootCert/NewMA.lean at the pinned dag-cert revision](https://github.com/AI-MathPhys/dag-cert/blob/4ad9933337e2e5cfbd36c0c409bff8edc76a751b/lean/JointRootCert/NewMA.lean#L2220-L2240) supplied the normalization and marginal lemmas. Their local adaptations support `iid_purchase`, which shows that selecting a fixed coordinate of independent draws preserves the purchase rate. The marginal formula assumes a product distribution. It cannot justify independence for arbitrary couplings.

All nine shared theorems passed the restricted kernel and axiom checks on Lean 4.36.0 with Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The standalone file also compiled against those imports. The same lemmas appear in several proof drafts, so they should be counted once. Complete proofs still require the application-specific constructions, optimization arguments and limiting steps.

## Scope and reproduction

Run `python -B exploration_checks.py` in this directory with Python 3.10 or later and assertions enabled. The script constructs the states directly. It computes dual range ceilings and tests every ordered refit of each forced range. Where the original decoder leaves an answer unconstrained, the check grants the refit the more favorable answer in each state. The unrestricted question model matters. A separate solution with a fixed eight-question menu cannot verify or refute the first result.

Run `lean +leanprover/lean4:v4.36.0 ../lean/ExplorationChecks.lean` from this directory. The local build passed. The axiom reports for `witness`, `upper_family`, `robust_square`, `noisy_budget` and `low_secant` list only `propext`, `Classical.choice` and `Quot.sound`. The lemmas formalize the witness threshold, finite-rate correction, stationary-point inequality, noisy budget bound and rare-purchase secant respectively. They assume the specified scalar hypotheses. Their proofs do not encode the entire decision problem or establish that the hypotheses follow from every allowed policy.
