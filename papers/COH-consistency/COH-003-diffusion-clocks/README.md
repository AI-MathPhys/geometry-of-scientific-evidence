# What Does the Diffusion Clock Tell the Decision Maker?

**GSE-COH-003 · Proposed study**

[Geometry of conditional predictions](../) · [Catalogue](../../README.md) · [Shared tests](../../../programme/Evaluation.md) · [Provenance](provenance.json) · [Human review](review/human.md)

**When can a record of noise events change which prediction or stopping rule is defensible?**

## Proposed abstract

A denoiser can be evaluated at any noise level. A sequential comparison can be valid at a data-dependent stopping time. These are different properties. We ask when retaining the clock history changes which prediction is worth making, and whether the added value survives a fixed error requirement.

## Starting point

[Diff-LogiCA](https://github.com/AI-SysBio/Diff-LogiCA/tree/51764fe172c759db9bfc39b896f303d5047e9990) supplies conditional advice at varying noise levels. [ClockCert](https://github.com/AI-MathPhys/non-markov-diffusion/tree/64085e2c9df95e595608a2ce80678ebd29dbdfcd) studies which information survives discrete noise and how to validate selected distributional comparisons. [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d) supplies a way to summarize joint uncertainty. These projects use different assumptions about the information available at each step.

Study the value of observing the event history, conditional on the current noisy state and time. Equal terminal noise alone need not make two observation histories equivalent.

## Finite test

Take a fair hidden bit and an independent event with probability one half. In the replacement channel an event redraws the bit uniformly. In the absorbing channel it displays a mask. A correct guess pays 1, a wrong guess 0 and abstention pays $3/4$. Compare observing the output alone with also observing whether an event occurred.

With replacement, the displayed bit is correct with probability $3/4$. Knowing the event lets us predict on untouched cases and abstain on redrawn cases, for value $7/8$. With an absorbing mask the output already reveals the event, giving $7/8$ either way. The [enumeration](verification/clock_value.py) checks all four values and a no-abstention control. This one-event calculation does not establish a general non-Markovian result.

## Evaluation and failure cases

On finite symbolic data, compare histories with matched terminal corruption and different event timing. Hold model calls and access to clean validation data fixed. Include an absorbing process without remasking, then introduce remasking as a separate experiment. Evaluate a frozen prediction rule at prespecified times before allowing a stopping decision. For repeated monitoring specify the sequence of information available, the statistic under test and its time-uniform guarantee. Compare fixed-time, count-aware and equal-compute policies. Charge for logging counts.

## What would justify a separate paper?

Identify when a change in the admissible decision or history changes the value of a clock record, or derive a cost bound under a common validation rule. Reproducing an existing clock comparison or varying the denoiser alone is insufficient.

## Related studies and evidence

[GSE-IDN-002](../../IDN-identifiability/IDN-002-observation-times/) · [BED-004](../../04-policy-cert/) · [GSE-COH-001](../COH-001-sparse-audits/)

[Diff-LogiCA](https://github.com/AI-SysBio/Diff-LogiCA/tree/51764fe172c759db9bfc39b896f303d5047e9990) · [ClockCert](https://github.com/AI-MathPhys/non-markov-diffusion/tree/64085e2c9df95e595608a2ce80678ebd29dbdfcd) · [POMA](https://github.com/AI-SysBio/POMA/tree/43086ec15f1bafa08685be710fdfa2d964daee9d) · [Hodge-MLM](https://github.com/AI-MathPhys/hodge-mlm/tree/8f5bceb6b1461b8d3aadc4bda5661b61d9ded328)

[Reproduction instructions](verification/README.md) cover the finite example. The broader research claims remain open. See the [source map](../../../SOURCES.md) for prior work.
