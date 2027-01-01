# When is a gyroscope bit useful?

A phone has already estimated whether its wearer is walking on level ground, climbing stairs or descending. A second processing unit can send one bit about rotation. If only a fraction of windows can receive that bit, should the unit send the same comparison it would use at full coverage?

We replay paired accelerometer and gyroscope measurements from [UCI Human Activity Recognition Using Smartphones](https://archive.ics.uci.edu/dataset/240/human+activity+recognition+using+smartphones). The dataset contains annotated movements of 30 people carrying a phone at the waist. Both sensors recorded every window. The experiment models a charge per requested answer. It cannot establish a battery saving or the effects of switching the gyroscope on during a movement.

## People and windows

We condition on the three walking activities. A deployed system would need to identify movement separately before using this policy. UCI supplies 128 samples per window at 50 Hz, with consecutive windows overlapping by half. We separate participants before any fitting and use participants as blocks for uncertainty.

| Purpose | Participant IDs | Windows |
| --- | --- | ---: |
| Train sensor models and set score thresholds | 3, 6, 7, 8, 14, 19, 21, 23, 25, 27, 28, 29 | 1,851 |
| Fit query policy | 1, 5, 11, 15, 16, 17, 22, 26, 30 | 1,434 |
| Evaluate frozen policy | 2, 4, 9, 10, 12, 13, 18, 20, 24 | 1,387 |

The first two sets come from a fixed permutation of the official training IDs. The third is the official test set. Every development and evaluation participant has windows from all three classes. The nine evaluation participants limit how precisely the result can predict performance on new wearers.

## Signals and questions

The [preparation script](prepare.py) reads the filtered body acceleration and angular velocity signals separately. On each axis and on the vector magnitude, it computes the mean, standard deviation, standard deviation of first differences, three quantiles and five log spectral energies. It standardizes each feature on the sensor training set. A separate linear ridge model for each sensor predicts one-hot activity labels. The penalty is 0.01 under mean squared loss with an unpenalized intercept.

The always-available prediction is the activity with the highest accelerometer score. The optional score is the gyroscope model's upstairs score minus its downstairs score. Its training quintiles define five ordered bins. The policy can choose a threshold and receive one answer telling whether the bin reaches that threshold. It cannot see the bin when choosing which windows to query.

Each row stores the split, a constant group ID of zero, activity, accelerometer prediction, gyroscope bin and participant ID. Activity codes 0, 1 and 2 denote level walking, upstairs and downstairs. The program checks the archive digest, finite signal values, participant separation and category coverage. It writes only policy development and evaluation rows.

## Reproduction

Obtain the [original UCI archive](https://archive.ics.uci.edu/static/public/240/human+activity+recognition+using+smartphones.zip). Keep the outer ZIP intact. From this directory run the following command with Python and NumPy. The recorded environment was Python 3.13.12 and NumPy 2.4.3.

```sh
python prepare.py path/to/uci-har.zip output
```

| File | SHA-256 |
| --- | --- |
| Outer archive | `c00b803081a5c797cd5e4b83700a9810b38d53d9d84e01917e090e1fdbc81031` |
| `output/study-data.json` | `4a9bc1716baa46a8513f140f13850386115ad61dd683c84b2574ab11e7bcf1f6` |

The source is J. Reyes-Ortiz, D. Anguita, A. Ghio, L. Oneto and X. Parra (2013), [Human Activity Recognition Using Smartphones](https://doi.org/10.24432/C54S4K), UCI Machine Learning Repository, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Filtering, partitioning, derived scores and quantization are specific to this replay.
