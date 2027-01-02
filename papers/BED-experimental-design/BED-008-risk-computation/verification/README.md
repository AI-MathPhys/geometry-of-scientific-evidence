# BED-008 · Finite checks

[Proposal](../paper/proposal.md) · [Source code](grouped_tails.py) · [Shared archive checks](../../../../programme/research-notes/dag-cert/README.md#reproduce-the-comparison)

Run with Python 3.10 or later from the repository root with assertions enabled.

```sh
python papers/BED-experimental-design/BED-008-risk-computation/verification/grouped_tails.py
```

Check a rational tail inequality at the 0.10 threshold and evaluate the floating-point formulas for 298 square sizes. The scripts also check perfect correlation and the difference in reported mean integration times. These examples do not validate a production integrator.

The checks use the standard library. The proposed results are unverified. No Lean proof or human review is recorded for them.
