# Which Conditional Errors Change the Next Experiment?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [Journal of the Royal Statistical Society Series B: Statistical Methodology](https://academic.oup.com/jrsssb/pages/about) (proposed journal). For a statistical methods audience, the contribution would be a sampling rule that bounds the risk of endorsing the wrong experiment when observations are costly to link.

**Alternative** · [Conference on Neural Information Processing Systems (NeurIPS)](https://neurips.cc/). Choose NeurIPS if the paper turns the audit into a general learning algorithm and measures how often it changes a model’s recommendation.

**Verification** · Unverified

**GSE-FND-001 · Proposed study**

[Operational foundations of scientific evidence](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**How much independent evidence is needed to check a plan proposed by a possibly inconsistent model?**

## Proposed abstract

Two predictors can disagree around a loop of conditional updates without changing any affordable decision. Two perfectly consistent predictors can recommend opposite uses of the same measurement. We ask when a scientist should spend the next unit of budget on a model query, a reference sample or a linked observation of two quantities. We will first identify the directions in which the evidence allows a decision to change. We will then compare methods for selecting informative audits under a common rule for endorsement. The target is the cost of a reliable decision at matched completion rates.

## Three questions that need different evidence

1. **Compatibility.** Could the local predictions all come from one probability law?
2. **Calibration.** Does that law describe the population and measurement process we care about?
3. **Decision.** Across the laws still plausible, can any affordable alternative improve the plan enough to matter?

A failure at the first question can motivate repair. Success there cannot answer the other two. In the opposite direction, a model can be useful for choosing the next test even while its probabilities remain unsuitable for authorizing a decision.

## The paired-record check

Let $X$ and $Y$ be binary. The reading $X$ is equally likely to be 0 or 1. Let the three possible data-generating laws be

$$
P_t(Y=1\mid X=x)=0.6+(2x-1)t,
\qquad t\in\{-0.3,0,0.3\}.
$$

Each joint table is positive. Its two full conditionals are compatible by construction. The product of the probability ratios around the binary square telescopes to one, so the log circulation is zero. The marginal laws are identical across the three tables. Predictions of the marginal event alone cannot distinguish them.

Under a reward of 100 points for a correct prediction, the three relevant plans have values

$$
V_{\rm skip}=60,\quad
V_{\rm follow}=50+100t-c,\quad
V_{\rm reverse}=50-100t-c.
$$

Skipping means always predicting 1. Following means buying the reading at price $c$ and predicting $X$. Reversing means buying it and predicting $1-X$. Constant predictions after paying are weakly dominated. The best score is $\max(60,50+100|t|-c)$. At price 10 there are three different unique optimal plans.

**Impossible observation.** Suppose unpaired samples come from independently sampled devices. Their joint likelihood is identical in all three worlds for any sample size. A randomized method forced to choose has the same distribution of reported plans in each world. Its three probabilities of choosing the respective correct plans sum to at most one. In some world its error is at least $2/3$. This bound concerns full completion. Allowing abstention requires reporting completion as well.

**Separating observation.** Take 35 independent, linked calibration pairs before deployment. Let $K$ count how often the binary signal and outcome agree. Then $K$ has the binomial law with parameters $35$ and $0.5+t$. Pick reverse for $K\leq11$, follow for $K\geq24$, and skip otherwise.

| True world | Exact probability of choosing incorrectly, rounded |
| --- | ---: |
| Direct | 3.435740% |
| Unrelated | 4.095959% |
| Reversed | 3.435740% |

Run `python verification/paired_records.py` from this folder. The standard-library script uses rational arithmetic for the probabilities and enumerates all six deterministic plans at prices 0 through 30. The three error calculations concern **only price 10**, the three stated worlds and a single fixed-size audit. The 35 observations are an upfront validation cost, separate from the price per future reading. No optimality of 35 is claimed. If arbitrary intermediate values of $t$ are possible, worlds on opposite sides of a decision boundary can be arbitrarily close. A uniform guarantee then needs a tolerance, a margin assumption or abstention.

## A mathematical route from LogiCA to Hodge-MLM

Consider two strictly positive conditional tables $q(y\mid x)$ and $r(x\mid y)$ on a finite full product and positive reference marginals $\mu(x)$ and $\nu(y)$. Compare the directional log ratios

$$
D(x,y)=\log\frac{q(y\mid x)}{\nu(y)}
       -\log\frac{r(x\mid y)}{\mu(x)}
       =\log\frac{\mu(x)q(y\mid x)}{\nu(y)r(x\mid y)}.
$$

- If $D=0$ pointwise, the two factorizations give the same joint law with the **specified** marginals. The converse holds too.
- If every rectangle difference $D(x,y)-D(x',y)-D(x,y')+D(x',y')$ vanishes, $D$ is a row term plus a column term. The conditionals then fit **some** joint law. To see this, write $D=a(x)+b(y)$. Rescale $\mu$ by $e^{-a}$ and $\nu$ by $e^b$. The two joint arrays coincide. Normalize by their common total.
- Even exact agreement with the specified marginals leaves open whether the joint law is correct. Every world in the sensor example passes both tests using its own conditionals and the same reference marginals.

This is an elementary baseline from [conditional compatibility](https://arxiv.org/abs/math/0405046). It relates [reference anchoring](../../OBS-measurement/OBS-006-calibrated-logica/) to the [cross-modal loop calculation](https://github.com/AI-MathPhys/hodge-mlm/blob/8f5bceb6b1461b8d3aadc4bda5661b61d9ded328/manuscript/hodge_mlm_manuscript.tex). It applies directly to genuine conditional tables for the same two variables. A masked token score, a pseudo-likelihood and a whole-object conditional distribution require different constructions. State which one is available. Structural zeros and incomplete graphs require support-specific cycle tests.

## A finite problem to solve first

Let $p$ be a distribution on a finite set of complete records. Available population measurements give $Ap=b$, including normalization. Let $g_\pi$ be the net payoff vector for a fixed plan $\pi$ on the complete records. For a candidate $\pi$ and rival $\pi'$ define $d=g_{\pi'}-g_\pi$. The range of the rival's advantage is the interval with endpoints

$$
\min_{p\geq0,\,Ap=b}d^\top p
\qquad\text{and}\qquad
\max_{p\geq0,\,Ap=b}d^\top p.
$$

If a strictly positive feasible $p$ exists, a contrast is point identified exactly when $d$ is in the row space of $A$. Otherwise a small move in a null direction with nonzero inner product with $d$ changes the contrast while preserving the measurements. Without strict positivity use the feasible face. Identifying the preferred plan is easier when the whole interval lies on one side of zero. This calculation is a baseline, as is replacing equalities with simultaneous confidence bands.

In the example the marginal constraints leave one degree of freedom. Measuring the agreement event $X=Y$ reveals it. In a larger problem, ask for the cheapest additional measurements that bound all rival advantages by $\varepsilon$. A query to a fixed model can reveal its scores. It only restricts the real distribution when an independently justified link between scores and outcomes is available. For intervention plans use a controlled model or explicit response assumptions. Ordinary observational rows do not supply the missing counterfactuals.

**Conjecture to test.** In structured families with bounded model error, the cost of external checks may depend chiefly on the unmeasured directions that can reverse a near-tied comparison. Find a family with a growing separation from learning the full joint law, and another in which all directions matter. Benchmark against [transductive experimental design](https://arxiv.org/abs/1906.08399) and [decision-region identification](https://personalrobotics.cs.washington.edu/publications/chen2015direct.pdf). A row-space observation or a generic linear programme alone would not establish novelty.

## First evaluation

| Stage | Fixed comparison | What could falsify the idea |
| --- | --- | --- |
| 1 · Finite worlds | Independently vary a conditional inconsistency, coherent error, decision margin and price. Add a large inconsistency in an irrelevant variable and an exactly coherent model with a reversed comparison. | An audit guided by large loop errors spends everything on the irrelevant variable. |
| 2 · Thermal chamber | Use the [existing simulator and archive](https://github.com/AI-MathPhys/thermal-chamber-bench/tree/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7). Fit the candidate predictors on separate runs. Cross sensor bias with a hidden fan interaction, then compare checks at fixed budget. | Direct measurement of the two leading choices matches the proposed policy after all screening costs. |
| 3 · Retrospective transfer | On a fully observed archived panel, hide outcomes and freeze the models. Decide which predictor to use on a held-out context. Compare paired error observations with separate error summaries. Keep a simple linear predictor eligible. | A margin-only or simple paired baseline achieves the same cost and completion. Results on archived data support only a retrospective claim. |

**Test selection.** Compare random checks, largest loop discrepancy, smallest estimated decision margin, uncertainty sampling, a model-based estimate of expected decision value per unit cost, and the proposed rule targeting plausible reversals. Include an ablation that removes the consistency diagnostic while keeping all other features and computation fixed. Compare against [active HodgeRank](https://arxiv.org/abs/1711.05957) on pairwise tasks where its assumptions apply.

**Endorsement.** Freeze the same independent final check across acquisition methods. Keep a fresh test set or prove simultaneous validity for reused data. Use a shared hidden evaluator, cost schedule and budget cap. On normalized simulations begin with the [BED protocol](../../BED-experimental-design/Evaluation.md) at $\varepsilon=\delta=0.05$. Report the fraction of all runs endorsing a plan with excessive regret, completion by the cap, abstention, regret and capped cost. Charge model queries, linked samples, resets, screening and failed runs. Estimate uncertainty across independent campaigns.

**Decision on the project.** Advance a methods claim only if the method reduces cost at comparable error and completion against a competitive decision-aware baseline, including the no-consistency ablation. A sharp lower bound on what internal audits cannot resolve could instead support a theoretical paper. If neither result holds, keep the example and tests as shared infrastructure.

## Related studies and evidence

[GSE-FND-003](../FND-003-predictive-distinctions/) asks which predictive differences a measurement budget can reveal when the laws are known. Here the audit must first learn which law can be trusted.

[GSE-OBS-001](../../OBS-measurement/OBS-001-reference-data/) · [GSE-COH-001](../../COH-consistency/COH-001-sparse-audits/) · [BED-001](../../BED-experimental-design/BED-001-dag-cert/)

[LogiCA · GSE-OBS-003](../../OBS-measurement/OBS-003-logica/) · [POMA · GSE-OBS-004](../../OBS-measurement/OBS-004-poma/) · [Hodge-MLM · GSE-COH-004](../../COH-consistency/COH-004-hodge-mlm/) · [Calibrated-LogiCA · GSE-OBS-006](../../OBS-measurement/OBS-006-calibrated-logica/) · [Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) · [Thermal chamber](https://github.com/AI-MathPhys/thermal-chamber-bench/tree/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7)

[Reproduction instructions](verification/README.md) cover the finite example. The broader research claims remain open. See the [source map](../../../programme/sources/README.md) for prior work.
