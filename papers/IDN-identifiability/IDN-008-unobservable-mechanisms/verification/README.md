# GSE-IDN-008 · Finite checks

[Proposal](../paper/proposal.md) · [Source code](invisible_slopes.py) · [Shared archive checks](../../../../programme/research-notes/dag-cert/README.md#reproduce-the-comparison)

Run with Python 3.10 or later from the repository root with assertions enabled.

```sh
python papers/IDN-identifiability/IDN-008-unobservable-mechanisms/verification/invisible_slopes.py
```

Compare one-dimensional slope matching with direct maximization over all breakpoints of the retained upper envelope. Test unbounded directions, a bounded interval, and two incompatible answers at one observation law. The finite cases do not establish a stopping or coverage theorem.

The checks use the standard library. The proposed results are unverified. No Lean proof or human review is recorded for them.
