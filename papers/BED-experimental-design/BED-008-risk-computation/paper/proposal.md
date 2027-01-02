# When Is a Tighter Risk Bound Worth Computing?

**BED-008** · Research proposal · Unverified · [Study record](../) · [Finite checks](../verification/) · [Source concordance](../../../../programme/research-notes/dag-cert/README.md)

## The decision behind the computation

A search algorithm can spend the next second integrating a posterior, opening a branch or collecting a new observation. A sharper risk bound can make a new measurement unnecessary. It can also report a more precise number and leave every decision unchanged. How many comparisons must the algorithm keep, and when should it stop refining?

The proposed paper studies an intermediate representation. Group several ways of defending the chosen action into a few scalar comparisons and integrate their joint failure event. We first ask how many comparisons suffice in a family where one provably fails. We then test a prospective rule for paying for additional computation. The second part is a pilot with a clear reason to stop if the added accuracy rarely changes decisions.

## Prior mathematics

Numbering follows the [extended manuscript](https://zenodo.org/records/24672266) accompanying the [versioned research archive](https://zenodo.org/records/24672858). Let $\mathcal F_t$ be the usable history. Fix an action $a$ at this history and a cover of its excluded outcomes by cells $c$. For every completion in cell $c$, matching policy $j$ supplies a feasible retained completion and a simultaneous upper bound on the excluded advantage. Write this affine bound as $A_{cj}(\theta)=\Delta_{cj}^\top\theta+\rho_{cj}$. Let $\eta_t$ cover the conditional probability of failure of the structural bounds.

### From one tail to a logical event

[Theorem E.1, p. 61](../../BED-001-dag-cert/paper/tex/main.tex#L3368) allows a sum of scalar tails. A retained mixture lower-bounds the best retained payoff. For a Gaussian posterior with gap vector of mean $\mu$ and covariance $C$, a fixed simplex weight $p$ gives tail $Q((\varepsilon-p^\top\mu)/\sqrt{p^\top Cp})$, where $Q$ is the standard normal survival function. Use a strict deterministic comparison at zero variance. On positive-margin directions the standardized margin can be optimized by scaling the nonnegative weights to unit margin and minimizing variance. Retain the best certifiable scalar comparator.

[P.11–P.13, pp. 233–234](../../BED-001-dag-cert/paper/tex/main.tex#L13747) exploit the fact that if a particular excluded outcome beats **every** retained outcome, it beats every matched one. Put

$$
H_c=\bigcap_j\{A_{cj}>\varepsilon\},\quad H=\bigcup_c H_c,\qquad
q_t(a)=\Pr(R_a>\varepsilon\mid\mathcal F_t)
\le\min(1,\eta_t+\Pr(H\mid\mathcal F_t)).
$$

The event is sufficient for an upper bound and may be strictly larger than true failure. Its probability is at most the sum of cell probabilities, each bounded by any one mixture tail. For strict inequalities $v_i^\top z>h_i$, nonnegative multipliers, at least one positive, imply the row with normal $\sum_i\lambda_i v_i$ and threshold at most $\sum_i\lambda_i h_i$. This allows verified removal of redundant rows and contained cells, as well as rejection of impossible cells when the combined normal vanishes and the combined threshold is nonnegative.

If all choices are measurable and each numerical upper bound is valid under the stated posterior model, stopping at a countable decision time only when the bound is at most $\delta$ gives

$$
\Pr(\text{wrong and return})\le\delta\,\Pr(\text{return}).
$$

Condition on each disjoint stopping event and sum. This concerns the joint posterior-generating model. A guarantee for each fixed parameter under repeated sampling needs a separate argument. A heuristic that picks which integral to evaluate is compatible with this logic only if the final bound is valid after selection.

### Cost and numerical direction

* [P.14, p. 235](../../BED-001-dag-cert/paper/tex/main.tex#L13911) reduces the Gaussian event to effective rank $r$. Classify boxes within $[-R,R]^r$ as inside, outside or unresolved. With $m$ rows and mesh $h$, the bracket width is bounded by $2r e^{-R^2/2}+mh\sqrt r$ before numerical rounding. A direct grid with $N$ divisions per axis costs $O(mrN^r)$. Charge unresolved and outside mass to the upper endpoint.
* [P.16–P.18, pp. 237–239](../../BED-001-dag-cert/paper/tex/main.tex#L14067) exploit a verified covariance $C=AA^\top+\operatorname{diag}(s_i^2)$. Conditional on common factors $Z$, rows have independent residuals. For one cell multiply their conditional tails, with deterministic indicators when $s_i=0$. For overlapping cells integrate a clipped sum or propagate the set of still-possible clauses through row thresholds. With $q_i$ distinct thresholds per row and maximum frontier width $w$, a diagram needs at most $2^w\sum_i(q_i+1)$ nonabsorbing transitions. Factor integration still scales exponentially with factor dimension. P.17 charges a one-sided transfer error for a verified surrogate law.
* [P.19, p. 239](../../BED-001-dag-cert/paper/tex/main.tex#L14124) connects symbolic exchanges and materialized witnesses to orthant bounds. Charge a separate wrong-variant probability or a suffix bonus failure probability when required. Keep the scalar fallback if the orthant calculation lacks a certified upper endpoint. A quadrature estimate or a small discrepancy across quasi-Monte Carlo runs alone cannot justify a stop.

These are public methods. Our question concerns a restricted family between one tail and the full event, followed by the operational value of its computation.

## Proposed representation and result

For each cell choose a matrix $W_c$ with $k_c$ nonnegative rows summing individually to one. Retain

$$
H_c(W_c)=\bigcap_{\ell=1}^{k_c}
\{(W_cA_c)_\ell>\varepsilon\}.
$$

Every original intersection implies this event. The covariance is $W_cC_cW_c^\top$. Disjoint supports give independence only under additional covariance conditions. Adding rows preserves inclusion. Replacing rows during regrouping may lose it. Keep the minimum of all validated upper bounds on the same current risk and recompute after any posterior change. Even a large value of $\Pr(H_c(W_c))$ alone cannot prove that the action is unsafe.

### Reconstructing the P.15 separation

In [P.15, p. 236](../../BED-001-dag-cert/paper/tex/main.tex#L13985) take $M=q^2$, integer $q\ge2$, and $\varepsilon=1/q$. Each suffix $u\in\{-1,+1\}^M$ yields features $(0,u)$ outside and $(-e_j,u)$ inside for $1\le j\le M$. Under $\theta=(\alpha,\xi)\sim N(0,I_{2M})$ with zero residual, the best excluded score is $\max_u u^\top\xi$ and the best retained score adds $\max_j(-\alpha_j)$. The gap is $\min_j\alpha_j$. The $2^M$ suffixes cancel. True failure probability is $Q(1/q)^M\le2^{-M}$. Any single convex average has variance $\|p\|_2^2\ge1/M$, hence tail at least $Q(1)\approx0.158655$. P.15 already proves that one mixture fails at $\delta=0.10$.

### Candidate refinement with two rows

Partition the indices as evenly as possible and take a uniform average in each group. For $m=\lfloor M/2\rfloor$, independence gives

$$
\Pr(H(W))=Q(\sqrt{m/M})Q(\sqrt{(M-m)/M})
\le Q(\sqrt{0.4})^2 <0.070 .
$$

Both fractions are at least $0.4$ for integers $M\ge4$. Thus the proposed minimum at risk 0.10 is **exactly two** within this class of certificates. The two rows use every policy. They differ from choosing only two original witnesses.

Let $k_*(M,\delta)$ be the minimum number of scalar mixtures whose joint tail is at most $\delta$ in this same posterior. Each test is increasing in independent coordinates. By positive association, including when weights overlap, their intersection has probability at least the product of marginal probabilities, hence at least $Q(1)^k$. For the reverse bound choose $k$ distinct singleton rows with probability $Q(1/q)^k\le2^{-k}$. Consequently, for $2^{-M}\le\delta\le0.10$,

$$
\left\lceil\frac{\log(1/\delta)}{\log(1/Q(1))}\right\rceil
\le k_*(M,\delta)\le\left\lceil\log_2(1/\delta)\right\rceil .
$$

Prove the association step by induction, conditioning on the last coordinate and using nonnegative covariance of two increasing functions of a single variable. Compare with the [Harris inequality](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=113). The statement counts rows at a fixed posterior. It says nothing yet about finding the weights cheaply or certifying a general correlated posterior.

### First extension under correlation

Use $\alpha_i=\sqrt{\rho}Z+\sqrt{1-\rho}E_i$ with independent standard normals and $0\le\rho<1$. For disjoint groups of sizes $m_\ell$, the exact joint probability reduces to

$$
\int_{\mathbb R}\varphi(z)
\prod_{\ell=1}^k Q\left(
\frac{(\varepsilon-\sqrt{\rho}z)\sqrt{m_\ell}}{\sqrt{1-\rho}}
\right)\,dz .
$$

A one-dimensional partition can enclose this integral using monotonicity on each interval and explicit tail mass. At $\rho=0$ recover the product above. At $\rho=1$ all rows coincide and even the full intersection has probability $Q(1/q)$. Study the transition with $M\rho$ fixed. For larger fixed $\rho>0$ the two large groups become nearly identical as $M$ grows. Compare against singleton rows, which retain idiosyncratic variance. Determine when balanced grouping is inferior. Any general optimality claim needs an argument that handles overlaps, unequal means and negative correlations.

## Archived evidence motivating a pilot

[Table 82, p. 173](../../BED-001-dag-cert/paper/main.pdf#page=173) and the v36 campaign records provide 500 matched runs per method below. The search experiment used $\varepsilon=0.08$, $\delta=0.05$, measurement price 1 and expansion price 2. The policy limits refer to individual witnesses. The grouping proposal and its illustrative 0.10 threshold were outside this experiment.

| Archived method | Mean measurements | Completed | Mean recorded search cost | Mean integration seconds |
| --- | ---: | ---: | ---: | ---: |
| Summed scalar tails | 23.418 | 498/500 | 103.206 | 0 recorded |
| 2 policies | 21.960 | 498/500 | 101.732 | 0.017895 |
| 4 policies | 21.772 | 498/500 | 101.544 | 0.387350 |
| 6 policies | 21.772 | 498/500 | 101.544 | 0.564451 |

Matching on depth, feature dimension and seed, **all 500 pairs** at four and six agree on measurement count, expansion count, completion and recorded search cost. The recorded probability at stopping changes in 56 pairs. This comparison does not recover the entire query sequence. In the separate cell study the median recorded tightness ratio for six policies in the tight regime was 99.4758. A large improvement on isolated cells need not move a stopping threshold. The exact-risk method has 400 runs with different coverage of the design grid. Avoid an unpaired comparison to its overall mean.

## A decision rule and a falsifiable study

At each frozen history compute the cheapest valid scalar bound. If it passes, stop. Otherwise estimate from development cases the probability that the next refinement will permit stopping or change the best acquisition. Compare expected savings to the measured cost of forming the rows and integrating them. Try balanced groups, then additional independent directions, then a full validated method subject to a time limit. On timeout use the last valid bound and continue sampling or abstain. Predictions control expenditure only. They cannot authorize a return.

1. **Analytic controls.** Reproduce P.15, the two-group calculation, duplicate policies, deterministic equalities, impossible cells and the common-factor limit. Compare nested and replacement rows. Verify bounds against exact small cases and interval enclosures. Cross-check the logical representation against [hybrid inference by message passing](https://proceedings.mlr.press/v119/zeng20a.html).
2. **Matched replay.** Hold the posterior, selected action and available witnesses fixed. Log the first level that passes, wasted refinements, numerical bracket widths, effective rank, frontier width, memory, and time including preparation. Retain unresolved histories. Replay measures computation at a fixed history.
3. **Prospective evaluation.** Hold out graph families and correlation regimes before fitting the spending rule. Run independent campaigns with common random inputs where possible. Compare scalar, best pair, fixed 2/4/6 witnesses, grouped mixtures, full validated integration and the spending rule. Repeat under model mismatch, reporting calibration separately. Record every changed query and return.
4. **Cost and failure criteria.** Predeclare prices for observations, expansions and seconds. Report each component and their priced sum, completion, wrong returns among all runs and among returns, and paired uncertainty by independent graph. Give the break-even price range. Count construction and failed integrations. Reject any numerical method with an unsafe upper endpoint. A lower bound on a surrogate event can justify abandoning that refinement, never rejecting the action by itself.

Advance to a standalone methods paper if the representation adds a substantive correlated result and a prospective policy changes decisions or lowers priced cost at matched safety and completion on held-out families. If the gain remains a cell-level calculation, report it as a technical extension of BED-001. [BED-007](../../BED-007-reveal-or-measure/) prices evidence collection. This study prices the computation that may make another observation unnecessary.
