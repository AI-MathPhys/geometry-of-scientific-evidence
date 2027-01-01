# Verification for BED-002

[Current manuscript evidence and reproduction](commitment-evidence.md) · [Final review](../review/final-review.md)

## Earlier calibration candidate

[Automated review](../review/report.md) · [Response log](../review/responses.md)

The [CIFAR study](cifar/README.md) provides the new locked comparison, independent replay, transfer and exploratory checks. Run `python -B absolute.py` for the fixed-target construction. From `../lean` check `FactorTwo.lean` and `FixedRate.lean` with the same Lean toolchain as `Purchase.lean`. They verify rational implications conditional on the mathematical hypotheses. The general sharpness proofs are in the manuscript.

The question is how often a decision requires a reference and which distinctions the reference must reveal. This is a research candidate. The calculated workflow policies know a finite payoff table and lack a domain label. The experimental record gives no independent evidence that those payoffs will hold on future tasks.

## Evidence map

| Result | Code and records | Independent check or limitation |
| --- | --- | --- |
| Choosing a question under adaptive review | [CIFAR-100N studies](cifar100/README.md), [verification](cifar100/verify.py), [conditional sensitivity](cifar100/paired.py) | Exploratory studies on 20 related tasks in one archive. Development and evaluation use disjoint images. Later designs have seen earlier aggregate results. |
| External transfer and confidence-aware routing | [ImageNet-16H](imagenet16h/README.md), [protocol](imagenet16h/protocol.md), [replay](imagenet16h/replay.py) | The diagnostic flagged no settings in the transfer. Sixty settings share three groups of images. A separate six-response development check still missed the minimum coverage. |
| Which budgets favor joint selection? | [Exact example](routing/README.md), [disconnected intervals](routing/triangle.md), [Lean algebra](../lean/RoutingWitness.lean) | Direct optimization and exact finite checks. The rational gap lemmas have Lean proofs. The population derivations and interval construction have written proofs. |
| Choosing a question after the prediction | [Independent lotteries](routing/lottery/README.md), [direct solver](routing/lottery/check.py), [Lean](../lean/QuestionLottery.lean) | A finite mass criterion, sharp budget threshold and population family. The development-frequency calculation alone cannot establish a held-out gain. |
| Fixed-budget regret | [replay.py](replay.py), [paired.csv](paired.csv) | Nine methods, 60 paired worlds. Recompute paired intervals with [check.py](check.py). The global RMSE discrepancy is open. |
| Perfect and noisy purchases | [frontier.py](frontier.py), [frontier.csv](frontier.csv), [questions.csv](questions.csv) | The first two rows are analytic controls. The remaining rows use recorded workflow scores. Prices are probabilities of a purchase, with a 0.95 completion floor and 0.05 unconditional error ceiling. |
| Domain witnesses and binary partitions | [audit.py](audit.py), [tasks.csv](tasks.csv), [payoffs.csv](payoffs.csv), [subsets.csv](subsets.csv), [partitions.csv](partitions.csv) | Workflow IDs are zero based. Domain order is Seal tools, ToolAlpaca, ToolBench and WebShop. Read patterns as strings including leading zeros. A one in an acceptance pattern means the action qualifies. Partition 0001 isolates WebShop. |
| Optimization evidence | [certificates.py](certificates.py), [witnesses.json](witnesses.json) | Check all nine games, 36 full-label channels and 252 binary channels without running an optimizer. The 170 infeasibility witnesses are numerical Farkas rays. Residual tolerance is 1e-8. |
| Joint versus separate decision design | [audit.py](audit.py), [separation.csv](separation.csv), [Lean](../lean/Purchase.lean) | Constructed state families. Verify the joint risk at the analytic purchase floor with a second list optimization and dual check. The separate restriction is essential. |
| Follow-up controls | [controls.py](controls.py), [joint.csv](joint.csv), [channels.csv](channels.csv), [spikes.csv](spikes.csv) | Separate-policy tie breaking, ten-action control, all seven merged-label and bit-flip channels, parsing-family restriction and flagged-well exclusion. |
| Stability of a domain-specific choice | [stability.py](stability.py), [historical.csv](historical.csv), [resampling.csv](resampling.csv), [game_bootstrap.csv](game_bootstrap.csv) | 4,000 stratified resamples. The WebShop question is assessed on fixed domain groups, allowing new answers per replicate. The historical test freezes both partition and answers. |
| Sufficiency forecast | [forecast.py](forecast.py), [forecast.csv](forecast.csv) | Seed 173409. Counts are by truth class. The zero-bias ablation declares every mean sufficient. The test interval is pointwise. |
| Capped cost and completion | [policies.py](policies.py), [policies.csv](policies.csv), [traces.py](traces.py) | Every row contains the entire query order. C is cheap, R is reference. Reconstruct every stopping time from seed, tape and trace. Pair the same trial across policies. |
| Pilot near the cost crossover | [price.py](price.py), [price.csv](price.csv), [price_repeat.csv](price_repeat.csv), [trials.csv](trials.csv), [trials_repeat.csv](trials_repeat.csv) | Separate streams 9173 and 107923. Each trial stores the margin estimate and first passage times for both channels, with 1025 for no crossing. Times that exceed available budget cause abstention. The stored action is ignored then. |
| Transfer checks | [transfer.py](transfer.py), [transfer.csv](transfer.csv), [uncertainty.py](uncertainty.py), [transport_bootstrap.csv](transport_bootstrap.csv) | Empirical interval misses and decision errors have different denominators from conditional error. All rates in the resampling file are fractions of all eligible pairs. Darcy fields are simulated. |

## Reproducing the calculations

The companion input is [AI-MathPhys/bayesian-calibration at adca2db](https://github.com/AI-MathPhys/bayesian-calibration/tree/adca2db48f26ae29a795d35ce80c467b6869bfa9). Use a checkout of that commit with its data files. Scripts only read that checkout. The source programs identify the relevant archived methods and arrays. They do not download data or contact model providers. The verification environment used Windows, Python 3.13.12, NumPy 2.4.3, SciPy 1.17.1 and pandas 3.0.1. Companion tests used pytest 9.2.0. Run from this directory in a working copy. Reproduction replaces the corresponding output tables.

```powershell
$research = 'path/to/bayesian-calibration'
git -C $research rev-parse HEAD
python -B replay.py $research
python -B policies.py $research
python -B forecast.py
python -B price.py
python -B price.py --repeat
python -B transfer.py $research
python -B stability.py $research
python -B uncertainty.py $research
python -B audit.py $research
python -B controls.py $research
python -B certificates.py --solve
python -B certificates.py
python -B traces.py
python -B check.py
```

For an offline check using the committed records, only the last three commands are needed. The audit imports frontier and therefore also regenerates the full purchase grid. The LP checker collapses identical loss columns, reconstructs the constraints from the released table, and checks nonnegative primal and dual vectors with matching objectives or a nonnegative infeasibility witness. It needs no solver by default. Independent action traces use a separate inverse-normal implementation. These checks establish consistency of the supplied records. They cannot verify how original model outputs were scored.

## Inputs and reproducibility limits

- The 81-workflow archive contains historical and evaluation score arrays and task identifiers. It does not contain an end-to-end rerun of the underlying Qwen3 calls. A task resample keeps the 81 scores together. The eight-task balanced control samples two tasks per domain. Near-ties are classified on stored double-precision means with an inclusive tolerance, before display rounding.
- [Raman preparation](https://github.com/AI-MathPhys/bayesian-calibration/tree/adca2db48f26ae29a795d35ce80c467b6869bfa9/scripts) records the fingerprint range, well alignment and spike flags. See the slow and fast QC reports in the companion data directory. We use all 245 wells, including five for the pure spectral basis. No mixture crosses the split. The acquisition change includes aging. All well resampling is conditional on the fitted pure basis.
- For the simulation and policy comparison, the companion's exp1_controlled_theory.py, exp3_darcy_pde.py, exp13_real_multifidelity_and_audits.py and src/bayesiancalib specify the implementations. The ARED and multi-fidelity acquisition adaptations are proxies. The common certificate is implemented directly in policies.py. The test against reference-only was informative precisely because several methods made the same choices.
- Selected tolerances, prices and the constructed separation were explored after seeing results. The second price stream is a rerun on fresh simulated noise, with the same data-generating process. It is not independent external validation. The resampling intervals are descriptive and do not control multiple comparisons.
- All 25 companion tests passed. Regret means in the fixed-budget replay agreed within 1e-12. Global RMSE varied by up to 0.00615 across implementations or environments, with the cause unresolved. No asymptotic efficiency or universal algorithm ranking is claimed.

## Build and formal status

From `../paper`, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice. The figure paths and numeric bibliography are embedded in the source. Only the bundled NeurIPS style and standard TeX packages are required. The three publication statements are deliberately unfinished.

From `../lean`, run `lean +leanprover/lean4:v4.36.0 Purchase.lean`. The proofs cover rational mass inequalities and the four-state cost comparison conditional on specified risk constraints. They do not formalize probability spaces, the observation model, the minimax theorem, sample paths, measured data or the full paper. Earlier formalizations in the [companion ledger](https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/lean/STATEMENT_LEDGER.md) are separate.
