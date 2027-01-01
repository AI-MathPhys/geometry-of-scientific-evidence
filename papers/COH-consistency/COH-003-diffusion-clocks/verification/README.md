# Finite check for GSE-COH-003

[Study](../README.md) · [Source](clock_value.py)

From the repository root run the following with Python 3.10 or later. The script uses only the standard library. Leave assertions enabled.

```sh
python papers/COH-consistency/COH-003-diffusion-clocks/verification/clock_value.py
```

The script enumerates an independent fair source bit, event and redraw. Check value before and after revealing the event. At abstention payoff 3/4 the gain is 1/8 for replacement and zero for masking. With guesses alone both gains vanish. This is a one-step decision calculation. It does not reproduce training, multi-step bridge results or sequential coverage.
