# What Does the Diffusion Clock Tell the Decision Maker?

**Authorship** · AI planned. AI-led drafting is provisional. The paper byline is open.

**Target venue** · [International Conference on Learning Representations (ICLR)](https://iclr.cc/) (proposed conference). The study asks how the representation of diffusion time affects a denoiser. The comparison between the current state and the full noise history gives a concrete way to test the proposed explanation.

**Alternative** · [Transactions on Machine Learning Research](https://www.jmlr.org/tmlr/). TMLR fits a focused investigation of whether the gain persists under a fixed stopping rule.

**Verification** · Unverified

**GSE-COH-003 · Proposed study**

[Geometry and consistency of conditional predictions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**When can a record of noise events change which prediction or stopping rule is defensible?**

## Proposed abstract

A denoiser can be evaluated at any noise level. A sequential comparison can be valid at a data-dependent stopping time. These are different properties. We ask when retaining the clock history changes which prediction is worth making, and whether the added value survives a fixed error requirement.

## Starting point

[Diff-LogiCA](../COH-006-diff-logica/) supplies conditional advice at varying noise levels. [ClockCert](../../IDN-identifiability/IDN-007-clockcert/) studies which information survives discrete noise and how to validate selected distributional comparisons. [POMA](../../OBS-measurement/OBS-004-poma/) supplies a way to summarize joint uncertainty. These projects use different assumptions about the information available at each step.

Study the value of observing the event history, conditional on the current noisy state and time. Equal terminal noise alone need not make two observation histories equivalent.

## Finite test

Take a fair hidden bit and an independent event with probability one half. In the replacement channel an event redraws the bit uniformly. In the absorbing channel it displays a mask. A correct guess pays 1, a wrong guess 0 and abstention pays $3/4$. Compare observing the output alone with also observing whether an event occurred.

With replacement, the displayed bit is correct with probability $3/4$. Knowing the event lets us predict on untouched cases and abstain on redrawn cases, for value $7/8$. With an absorbing mask the output already reveals the event, giving $7/8$ either way. The [enumeration](verification/clock_value.py) checks all four values and a no-abstention control. This one-event calculation does not establish a general non-Markovian result.

## Evaluation and failure cases

On finite symbolic data, compare histories with matched terminal corruption and different event timing. Hold model calls and access to clean validation data fixed. Include an absorbing process without remasking, then introduce remasking as a separate experiment. Evaluate a frozen prediction rule at prespecified times before allowing a stopping decision. For repeated monitoring specify the sequence of information available, the statistic under test and its time-uniform guarantee. Compare fixed-time, count-aware and equal-compute policies. Charge for logging counts.

## What would justify a separate paper?

Identify when a change in the admissible decision or history changes the value of a clock record, or derive a cost bound under a common validation rule. Reproducing an existing clock comparison or varying the denoiser alone is insufficient.

## Related studies and evidence

[GSE-IDN-002](../../IDN-identifiability/IDN-002-observation-times/) · [BED-004](../../BED-experimental-design/BED-004-policy-cert/) · [GSE-COH-001](../COH-001-sparse-audits/)

[Diff-LogiCA · GSE-COH-006](../COH-006-diff-logica/) · [ClockCert · GSE-IDN-007](../../IDN-identifiability/IDN-007-clockcert/) · [POMA · GSE-OBS-004](../../OBS-measurement/OBS-004-poma/) · [Hodge-MLM · GSE-COH-004](../COH-004-hodge-mlm/)

[Reproduction instructions](verification/README.md) cover the finite example. The broader research claims remain open. See the [source map](../../../programme/sources/README.md) for prior work.
