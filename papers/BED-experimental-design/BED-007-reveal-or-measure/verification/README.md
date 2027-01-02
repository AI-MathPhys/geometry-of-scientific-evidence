# BED-007 · Finite checks

[Proposal](../paper/proposal.md) · [Source code](miss_probability.py) · [Shared archive checks](../../../../programme/research-notes/dag-cert/README.md#reproduce-the-comparison)

Run with Python 3.10 or later from the repository root with assertions enabled.

```sh
python papers/BED-experimental-design/BED-007-reveal-or-measure/verification/miss_probability.py
```

Enumerate all marked placements at three sizes and compare miss counts with the hypergeometric formula. A branching binary probe example includes repeated inspections and histories of different lengths. The final check pairs primal and dual feasible solutions in units of log 2. It does not solve the sequential decision problem.

The checks use the standard library. The proposed results are unverified. No Lean proof or human review is recorded for them.
