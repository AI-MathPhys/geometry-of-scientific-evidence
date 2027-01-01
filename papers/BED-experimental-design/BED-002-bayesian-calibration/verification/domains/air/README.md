# One extra bit from an air sensor

Suppose a monitoring station always transmits a coarse reading from one sensor. For selected hours it can transmit one threshold bit from a second sensor. Should it change the threshold when it has fewer opportunities to ask? We replay this decision on hourly observations from an Italian monitoring station, using the co-located reference analyzer to score estimates of the carbon monoxide regime.

Both sensors were recorded together. The cost here is a hypothetical limit on the number of queries. The replay does not measure power consumption, network costs or the performance of an installed policy. The three regimes are empirical bins for an estimation task.

## Information available to the policy

Only complete development hours determine the cut points. For each channel we take the first observed value where the empirical cumulative fraction reaches the desired quantile. A value equal to the cut point enters the lower bin.

| Field | Source | Development cut points | Role |
| --- | --- | --- | --- |
| `y` | CO(GT) in mg/m³ | 1.3, 2.3 | Analyzer target for fitting and scoring |
| `m` | PT08.S2(NMHC) | 831, 1063 | Always visible, also the unassisted prediction |
| `h` | PT08.S1(CO) | 915, 1016, 1113, 1268 | Optional channel, available only as the answer to one question |

The three target and prediction bins are numbered from 0 to 2. The five optional bins run from 0 to 4. A policy can choose a threshold `k` from 1 through 4 and observe whether `h >= k`. For example, the answer at `k = 2` is yes exactly when PT08.S1(CO) exceeds 1016. Neither the full optional reading nor the target is visible before the decision.

## Time split and data quality

The pinned CSV has 9,357 dated rows after blank trailing lines are dropped. These span 10 March 2004 at 18:00 through 4 April 2005 at 14:00, one per hour. We use the timestamps in the file because the [UCI description](https://archive.ics.uci.edu/dataset/360/air%2Bquality) gives a different end date and count. We omit the entire week of 25–31 October 2004 between development and evaluation. An hour is eligible only if all three readings are present. We drop the archive's missing value code `-200` without imputation.

| Period | Available hours | Missing analyzer only | Missing both sensors only | Missing all three | Retained | Weeks represented |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Through 24 October 2004 | 5,478 | 1,399 | 115 | 33 | 3,931 | 33 |
| From 1 November 2004 | 3,711 | 241 | 215 | 3 | 3,252 | 23 |

The share of retained hours in the highest analyzer bin rises from 31.6% to 38.0%. Meanwhile the lowest bin of the always-visible channel rises from 33.5% to 43.3%. We keep the original frequencies. Seasonal differences, sensor drift and changing patterns of missingness could all contribute. Results apply to complete hours at this station. Adjacent readings are correlated, so the table carries a Monday-based week identifier for uncertainty analysis only.

## Reproduction and attribution

Run `python prepare.py OUTPUT --archive air+quality.zip` with the [UCI ZIP](https://archive.ics.uci.edu/static/public/360/air%2Bquality.zip). Alternatively, with the paper-writer-orchestrator checkout on `PYTHONPATH`, `python prepare.py OUTPUT` obtains the pinned archive through the shared data cache. The script validates the archive digest and writes `python-study.json` and `study-data.json`. Each row is `[split, group, y, m, h, block]`. Split 0 is development, split 1 is evaluation and all rows belong to group 0. The expected table SHA-256 is `f6aa0b350f06067e47d4733bc5ae8124e5787200dde3007f3747d045f1511e12`.

The source is S. Vito, [Air Quality](https://doi.org/10.24432/C59K5F), UCI Machine Learning Repository (2008). See also [De Vito et al. (2008)](https://doi.org/10.1016/j.snb.2007.09.060) for the original field calibration study. The repository lists CC BY 4.0 and includes a research-only notice. This research replay distributes the transformation code and aggregate counts. Retrieve the data from UCI under its terms.
