# Does scarcity change which sensor to read?

If a reading is useful on every case, it may seem natural to keep asking the same question when only some cases can be reviewed. We tested that intuition by offering a menu of binary measurements drawn from distinct physical channels or different points in time. Each study chose a single question for the whole population. All three chose the same question as the full-access procedure after refitting. The clearest gain came from deciding when to read the traffic meter.

| Decision | Development / evaluation | Purchase rate | Gain over adaptive refit | Gain over uniform querying | Change in mean error |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Valve condition](industrial.json) | 1,432 / 773 | 25% | 0 | +7.66 | +1.46 |
| [Air concentration](heterogeneous.json) | 3,931 / 3,252 | 75% | 0 | −0.16 | −0.19 |
| [Next-hour traffic volume](traffic.json) | 27,013 / 6,309 | 50% | 0 | +1.24 | −0.55 |

All contrasts are percentage points. Positive gains mean a reduction in the largest class-specific error. Positive mean changes are costs relative to the free prediction. The fitted policy allowed at most one extra point of mean error on development data. The hydraulic policy exceeded that limit on evaluation, and the gain over uniform querying ranged from −4.64 to +12.93 points in paired resampling. It fails the proposed criterion.

## What changed across applications?

* The [hydraulic test rig](https://doi.org/10.24432/C5CW21) supplied power, vibration, pressure and flow measurements. The chosen question concerned within-cycle variability in valve-branch pressure. The 13 evaluation blocks were unseen combinations of operating conditions on one rig. Transfer to other machines remains open.
* The [air monitoring archive](https://doi.org/10.24432/C59K5F) supplied four optional channels in addition to a five-level primary sensor reading. The split excludes one week before the evaluation period beginning November 2004. The evaluation reuses the same 3,252 hours as the previous air comparison. It tests a different menu of measurements. The archive carries a noncommercial research restriction.
* The [I-94 archive](https://doi.org/10.24432/C5X60B) supplied one station's volume and weather observations. The chosen question tested whether the current count exceeded a development cutoff. Development ended before 25 December 2017. Evaluation began in 2018, allowing an additional week to establish exact lags. Conflicting timestamps were excluded. The gain over uniform querying ranged from +0.92 to +1.89 points over paired resamples of 38 calendar weeks. Transfer to new stations remains open.

## Comparison and replay

The optimizer minimizes the worst class error under a constraint on mean error. A chooses the binary question and query probabilities together. AR refits the probabilities and both decoders for every question tied for best at full access. J chooses a question with the same query probability in each free state. All three adjust to the purchase budget in expectation using the unlabeled batch. Costs model access to information. Each range covers the middle 95% of 500 block resamples with fixed fits and rebalanced purchases. These are exploratory comparisons. Selection across applications and refitting uncertainty limit inference.

Each JSON file records the UCI source, terms, digest, frozen transform, development fit, audit and aggregate comparison. No archive records are included. From the [orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/509cb06ab617fbd6f27759d3465c95c3f2ed9bac) checkout with its [offline guest](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/main/docs/python-research.md) installed, run `python PATH_TO_THIS_DIRECTORY/verify.py`. The script fetches any missing public archives through the shared ledger. It replays the generated transforms in the guest and checks the split hashes, prepared rows and full numerical results. The recorded run used NumPy 2.4.3 and SciPy 1.17.1 on the host.
