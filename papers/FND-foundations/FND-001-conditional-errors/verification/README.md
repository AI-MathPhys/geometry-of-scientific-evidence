# Finite check for GSE-FND-001

[Study](../README.md) · [Source](paired_records.py)

From the repository root run the following with Python 3.10 or later. The script uses only the standard library. Leave assertions enabled.

```sh
python papers/FND-foundations/FND-001-conditional-errors/verification/paired_records.py
```

The script compares the six deterministic plans at integer prices from 0 to 30. At price 10 it evaluates the exact binomial tails for 35 independent paired observations. Expected errors in the direct, unrelated and reversed worlds are 3.435740%, 4.095959% and 3.435740% respectively. This is a fixed audit on a specified three-world family. It gives no guarantee for adaptive stopping or other populations.
