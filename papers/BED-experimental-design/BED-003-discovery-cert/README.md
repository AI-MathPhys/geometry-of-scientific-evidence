# Discover What Matters

**Authorship** · Aurélien Pélissier

**Target venue** · [International Conference on Machine Learning (ICML)](https://icml.cc/) (proposed conference). The study asks which intervention a learner can defend when its model family omits a mechanism. This links model misspecification to the choice of what to learn next.

**Alternative** · [Journal of Causal Inference](https://www.degruyterbrill.com/journal/key/jci/html). Choose the causal inference journal if the main result characterizes which intervention conclusions survive misspecification.

**Verification** · Unverified

[**Edit LaTeX**](paper/tex/main.tex) · [Project files](paper/tex/) · [Figures](paper/tex/figures/) · [Bibliography](paper/tex/references.bib) · [Build instructions](../../../contributing/tools/README.md#editing-a-manuscript)

*Decision-Directed Mechanism Discovery in M-Open Worlds*

[BED series](../) · [All studies](../../README.md) · **BED-003** · [Manuscript (PDF)](paper/main.pdf) · [Programme, p. 7](../../../programme/archive/original-bed/Research_Programme.pdf#page=7) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L284-L306) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L163-L165)

**Can we justify an intervention when the true mechanism might be missing?**

| Item | Plan |
| --- | --- |
| First task | Audit the working manuscript |
| Conference candidate | **ICML**. The companion project develops an ICML manuscript on causal interventions and model discovery. |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../../contributing/PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../../contributing/templates/) |

## Proposed abstract

With the fan switched off, two thermal models can agree at every observed load and recommend opposite interventions. We study how to decide whether the missing interaction warrants a new experiment. The proposed procedure bounds its effect on the preferred action, searches for rival explanations when a reversal remains possible and uses fresh interventions to check their consequences. We will compare decision loss, cost and abstention when the true mechanism is available, discoverable or excluded.

## Scope

The proposed fan effect is $cx-k$ at positive load $x$ and price $k$. At $x=1$ and $c=0.4$, increasing the price from 0.2 to 0.6 removes the reversal while leaving the predictive discrepancy fixed. Keep any $\varepsilon+2\eta$ regret statement conditional on a surviving model with uniform interventional utility error at most $\eta$.

## Starting evidence

The proposal describes an open study. The companion project now includes a working manuscript, archived comparisons and a formalization ledger. Check the manuscript against those artifacts before deciding which experiments to repeat.

- [Working manuscript](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/manuscript/discovery_cert_manuscript.pdf) · [LaTeX](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/manuscript/discovery_cert_manuscript.tex) · revision `ea9c10e`
- [Companion project](https://github.com/AI-MathPhys/discovery-cert/tree/ea9c10e513759b7e5d63c13951c8b24877b3b85b) · [Experimental record](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/REPRODUCIBILITY.md) · [Lean record](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/lean/STATEMENT_LEDGER.md)
- [Mechanism archive](https://github.com/AI-MathPhys/discovery-cert/blob/ea9c10e513759b7e5d63c13951c8b24877b3b85b/results/discovery_campaign_archive.jsonl) from Paper 3
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Reconstruct the fan example with passive observations only. Cross bias and missing interactions, then vary the price independently of load.
- [ ] Include the term from the outset, hide it in the search grammar, then remove it completely. Freeze proposed mechanisms before fresh randomized checks.
- [ ] Match costs and observation access for fixed-family DDC, direct tests, random exploration, Causal Entropy Optimization and a Model Discovery Agent baseline.
- [ ] Evaluate held-out intervention regret, false endorsements, abstention and cost together. Score symbolic recovery separately, retaining rejected mechanisms for later use.

## Limits on the claim

If the approximation error cannot be defended after adaptive search, validate the action with fresh direct evidence or abstain. A small residual on passive data cannot establish a uniform intervention bound.

## Relation to other papers

- [BED-002 · Learn What Matters](../BED-002-bayesian-calibration/) handles discrepancies within a stated family.
- [BED-004 · Certify the Policy, Not the Trajectory](../BED-004-policy-cert/) extends the evaluation to repeated control.
- [BED-005 · Remember What Matters](../BED-005-cert-memory/) retains rejected hypotheses and validation histories.
- [BED-006 · Objective Discovery](../BED-006-objective-discovery/) asks when even the objective should be reconsidered.

## Version history

The linked manuscript is prior work. Preserve its authorship, provenance and publication history. Record each new reviewed version using the [version table](../../../contributing/templates/version.md).
