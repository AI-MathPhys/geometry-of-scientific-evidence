# Which Observation Times Preserve the Value of an Intervention?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [SIAM Journal on Applied Dynamical Systems](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) (proposed journal). The dynamical systems question is how observation schedules change parameter sensitivity and the ranking of interventions.

**Alternative** · [Nature Computational Science](https://www.nature.com/natcomputsci/). A broader computational science case would require a reusable method for choosing observation times, demonstrated across different classes of dynamical systems.

**Verification** · Unverified

**GSE-IDN-002 · Proposed study**

[Identifiability, mechanisms and interventions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**Can an observation schedule preserve the action contrast while losing parameter sensitivity or trajectory detail?**

## Proposed abstract

Matching a trajectory on an observation grid may erase the timing information needed to compare interventions. We will compare which samples are required for accurate trajectories, useful parameter derivatives and reliable action choice.

## Starting point

[Differentiable renewal networks](../IDN-006-differentiable-renewal-networks/) distinguish trajectory preservation from sensitivity preservation. [MemDyn](../IDN-004-memdyn/) motivates examples with competing explanations based on persistent memory and interaction strength. [ClockCert](../IDN-007-clockcert/) poses a related question when the observer can see a clock count as well as the current state.

Construct two small simulated dynamical systems that fit the same observation grid. Contrast a representation optimized for prediction, one preserving parameter sensitivity and one preserving a specified intervention contrast. Charge for observation times and repeats. Include a case in which the mechanisms remain unknown but the preferred action is already identified.

## Finite test

Consider two completion clocks. By time 1 the completed fraction is $1/2$ or $1/4$. By time 2 both have reached $3/4$ and by time 3 both have completed. An observer who samples only at times 2 and 3 sees identical population curves. A payment of $3/8$ buys one unit of reward if completion occurred by time 1. The value of this plan changes sign between worlds. If the deadline moves to time 2 the choice agrees.

This finite example isolates observation loss. For a separate sensitivity control compare $f_\theta(t)=a(t)+\theta b(t)$ with the compressed $a(t)$ at $\theta=0$. Their predictions agree there while their derivatives differ whenever $b(t)\ne0$. Whether that difference changes an action depends on the specified intervention.

## Evaluation and failure cases

Compare a fixed observation grid, a grid selected for predictive error, one selected for parameter information and one selected to resolve a particular decision. In simulated response models vary the memory time scale independently of interaction strength. Include delayed inputs, an observation-time shift and a case where the same action is optimal under distinct mechanisms. Report trajectory error, derivative error and decision loss separately. Charge for additional samples and interventions under the same cost schedule.

## What would justify a separate paper?

Establish a strict separation among the three observation requirements in one common model, or identify conditions under which two of them coincide. A new time-series benchmark alone is insufficient.

## Related studies and evidence

[GSE-IDN-001](../IDN-001-intervention-menus/) · [GSE-COH-003](../../COH-consistency/COH-003-diffusion-clocks/) · [BED-004](../../BED-experimental-design/BED-004-policy-cert/)

[MemDyn · GSE-IDN-004](../IDN-004-memdyn/) · [Differentiable Renewal Networks · GSE-IDN-006](../IDN-006-differentiable-renewal-networks/) · [ClockCert · GSE-IDN-007](../IDN-007-clockcert/)

The finite example motivates the study. No new empirical result or formal verification is claimed. See the [source map](../../../programme/sources/README.md) for prior work.
