# When is a recent meter reading worth requesting?

At the start of an hour, a planner chooses a low, medium or high load band for the coming hour. The planner already knows the band recorded at the same time yesterday. A local meter can also answer one yes-or-no question about the hour that just finished. For example, after a high forecast, asking whether recent demand exceeded 1.18 kW may help distinguish persistent demand from a short peak. After a low forecast, a lower threshold might be more informative.

The replay asks whether adapting that threshold to yesterday’s reading improves decisions beyond simply choosing when to ask. A query costs one unit by assumption. The archive contains actual consumption, while the communication constraint and decision are modeled. Neither a lower band error nor fewer queries establishes a reduction in a household’s bill.

## Data and timing

We use the minute-average active power column from [Hebrail and Berard, Individual Household Electric Power Consumption](https://doi.org/10.24432/C58K54), distributed by the [UCI Machine Learning Repository](https://archive.ics.uci.edu/dataset/235/individual+household+electric+power+consumption) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). These readings come from one household in Sceaux, France. [The preparation script](prepare.py) transforms minute readings to hourly averages, encodes demand bands and constructs lagged observations in the archive’s recorded time. It checks consecutive minute stamps and uses only hours with 60 valid readings. There are 25,979 missing power readings across the archive.

We fixed the bands on 8,673 complete hours in 2007. The medium band starts at 0.3399 kW and the high band at about 1.3714 kW, the two tercile cutoffs. Four quintile cutoffs define the question menu at approximately 0.2792, 0.4560, 1.1792 and 1.9044 kW. Each cutoff is a nearest-rank empirical quantile, and a value equal to it belongs to the upper bin. The program compares exact sums of minute readings in watts before rounding any reported value.

The target hour starts at time t. The free observation uses the interval from t − 24 h to t − 23 h. The optional bit uses the interval from t − 1 h to t. The target is evaluated from t to t + 1 h. All three hours must be complete and belong to the same split. This excludes the first day of each split. We do not interpolate or balance classes.

| Period | Retained hours | Dropped for missing inputs or target | Low | Medium | High | Weekly blocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Policy development, 2008–09 | 17,313 | 207 | 4,112 | 7,430 | 5,771 | 105 |
| Evaluation, 2 January to 26 November 2010 | 7,468 | 425 | 1,321 | 3,585 | 2,562 | 47 |

The weekly blocks group nearby decisions for uncertainty estimates. Serial dependence may extend beyond a week. As some missing readings interrupt multiple examples, the analysis describes complete cases only. Future demand is hidden from the decision. A policy whose request rate is adjusted using the full evaluation distribution of yesterday’s band is an offline benchmark. An online implementation would need a fixed rate or a rate based only on the history available at each decision.

## Reproduce the table

Run with Python 3.10 or later. With the orchestrator importable as `pwo`, the first command retrieves the pinned UCI archive through its shared download cache. The second command uses an existing [UCI ZIP](https://archive.ics.uci.edu/static/public/235/individual+household+electric+power+consumption.zip) and requires only the standard library. Choose either command.

```sh
python prepare.py OUTPUT
python prepare.py OUTPUT --archive DOWNLOAD.zip
```

`inputs.json` records the download, transformations and split counts. `python-study.json` identifies the table by its digest. Rows in `study-data.json` are `[split, group, y, m, h, block]`. The split is 0 for development and 1 for evaluation. The single household has group 0. Both the target y and the day-lag observation m range from 0 to 2. The private meter reading h ranges from 0 to 4. The only permitted query is whether h is at least k for one chosen k from 1 through 4. The block index is reserved for uncertainty estimates.

The expected SHA-256 of the table is `d02b78573809b9383fed6836aedf4ed5f073eca893b00c98e15df0ca29457ab8`.
