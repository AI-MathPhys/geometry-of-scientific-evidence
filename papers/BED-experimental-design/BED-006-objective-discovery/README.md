# Objective Discovery

**Authorship** · Aurélien Pélissier (proposal). The paper byline is open.

**Target venue** · [International Conference on Learning Representations (ICLR)](https://iclr.cc/) (proposed conference). The proposed evaluation asks whether an agent can learn to select useful research questions and whether those choices remain valuable with a different executor.

**Alternative** · [Transactions on Machine Learning Research](https://www.jmlr.org/tmlr/). TMLR fits a narrower evaluation of how well the proposed measure of question quality generalizes to new tasks.

**Verification** · Unverified

*Predicting the Value of a Scientific Question* · proposed subtitle

[BED series](../) · [All studies](../../README.md) · **BED-006** · [Programme, p. 10](../../../programme/archive/original-bed/Research_Programme.pdf#page=10) · [LaTeX passage](../../../programme/archive/original-bed/Research_Programme.tex#L359-L378) · [Closest comparison](../../../programme/archive/original-bed/Research_Programme.tex#L175-L177)

**Can a system predict which scientific questions will repay their cost?**

| Item | Plan |
| --- | --- |
| First task | Design a held-out evaluation |
| Conference candidate | **ICLR**. The study evaluates scientific agents, objective selection and generalization across executors and unseen environments. |
| Human manuscript review | [Pending for the next version](review/human.md) |
| Writing and records | [Generation guide](../../../contributing/PUBLICATION_GUIDE.md) · [Provenance](provenance.json) · [Templates](../../../contributing/templates/) |

## Proposed abstract

A laboratory optimizing energy consumption may overlook how long a controller takes to recover from an outage. We ask whether an agent can identify such questions before seeing the downstream tasks on which their answers will be useful. Each proposal links a measurable quantity and rival explanations to a decision that could change. We will compare predicted and realized reductions in loss after charging for search and execution, using independent executors, unseen task families and scenarios in which no new experiment is worthwhile.

## Scope

A human sets the domain, admissible experiments, resource limits and standard of value. Score a question by the mean reduction in hidden-task loss minus $\lambda C(g)$, with $\lambda$ fixed before proposal. No search scores zero. Declining after search still incurs proposal cost. The study measures value under this external criterion.

## Starting evidence

Write the hidden-task protocol and appoint independent evaluators before ranking questions. Use the frozen archive from Paper 5 and a version of DiscoveryWorld in which the initial question is withheld. Keep the task generator, ground truth and judging materials separate from the proposers.

- [Objective selection protocol](../../../programme/archive/original-bed/Research_Programme.tex#L364-L378) · [Archive design](../BED-005-cert-memory/)
- [Shared simulator and scenarios](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/docs/PROPOSAL.md)
- [Joint evaluation](../Evaluation.md) · [Campaign record schema](https://github.com/AI-MathPhys/thermal-chamber-bench/blob/23105c7dd388c15d0b1d8e15b246e01e9f4e14e7/src/thermal_chamber/archive.py)

## Research plan

- [ ] Require a measurable objective, falsifiable prediction, competing explanation, feasible test, value forecast and decision consequence for every proposal.
- [ ] Freeze downstream tasks, null worlds, cost conversion and budgets. Compare expert agendas, random feasible questions, novelty ranking, preference exploration where compatible and recursive goal branching.
- [ ] Have two independent executors test the same questions in matched worlds. Report paired net gains, ranking reversals, false discoveries on nulls and replication on unseen families.
- [ ] Audit a random subset of rejected questions with a separately accounted budget. Collect blinded ratings before and after execution and compare scientific judgments with realized decision value.

## Limits on the claim

A ranking that depends on one executor or fails to transfer to unseen tasks supports a narrower claim. Keep subjective ratings, calibration of forecasts and realized gains separate. A gain in one hidden task family does not establish universal scientific value.

## Relation to other papers

- [BED-003 · Discover What Matters](../BED-003-discovery-cert/) selects explanations once an objective is supplied.
- [BED-004 · Certify the Policy, Not the Trajectory](../BED-004-policy-cert/) provides rules for executing and evaluating policies.
- [BED-005 · Remember What Matters](../BED-005-cert-memory/) provides a frozen archive built before future questions are revealed.

## Version history

This folder begins with a proposal. Record each new reviewed version using the [version table](../../../contributing/templates/version.md).
