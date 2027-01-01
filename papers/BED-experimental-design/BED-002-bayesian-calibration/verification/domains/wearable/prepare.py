"""Build the disjoint-person replay from the original UCI HAR smartphone archive."""
import argparse
import hashlib
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np


URL = "https://archive.ics.uci.edu/static/public/240/human+activity+recognition+using+smartphones.zip"
SHA256 = "c00b803081a5c797cd5e4b83700a9810b38d53d9d84e01917e090e1fdbc81031"
# First 12 IDs in default_rng(20261229).permutation(sorted(train_subjects)).
FEATURE_PEOPLE = (3, 6, 7, 8, 14, 19, 21, 23, 25, 27, 28, 29)
SCHEMA = (
    "UCI HAR. After split removal [group=0, y, m, h, block]. True activity y and accelerometer "
    "prediction m use 0 walking, 1 upstairs, 2 downstairs. The optional gyroscope score h is "
    "ordered from 0 through 4. A query chooses one threshold k in 1..4 and reveals only h >= k. "
    "The integer block denotes a person, for uncertainty only. Windows overlap within each person."
)
BRIEF = (
    "Determine whether the best one-bit gyroscope query depends on the budget for resolving ambiguous "
    "walking activities. Fit the policy on nine development participants and evaluate on nine unseen "
    "participants. Compare a joint choice to adaptive routing with the full-budget query refit. "
    "Use only m to route. Group uncertainty by person. A query is a unit of communication in an "
    "offline replay. The archive measured neither cost nor battery use."
)


def features(z, split, signal, keep):
    prefix = f"UCI HAR Dataset/{split}/Inertial Signals/{signal}_"
    axes = []
    for axis in "xyz":
        with z.open(f"{prefix}{axis}_{split}.txt") as f:
            values = np.loadtxt(f)
        if values.shape != (len(keep), 128) or not np.isfinite(values).all():
            raise ValueError("Invalid inertial signal")
        axes.append(values[keep])
    x = np.stack(axes, axis=1)
    x = np.concatenate((x, np.linalg.norm(x, axis=1, keepdims=True)), axis=1)
    power = np.abs(np.fft.rfft(x, axis=2)) ** 2
    # Bands use the same integer Fourier bins for both channels, excluding DC.
    bands = [np.log1p(power[:, :, a:b].sum(axis=2))
             for a, b in ((1, 4), (4, 8), (8, 16), (16, 32), (32, 65))]
    return np.hstack([x.mean(2), x.std(2), np.diff(x, axis=2).std(2),
                      *np.quantile(x, (0.1, 0.5, 0.9), axis=2), *bands])


def read_split(z, split):
    def column(name):
        with z.open(f"UCI HAR Dataset/{split}/{name}_{split}.txt") as f:
            return np.loadtxt(f, dtype=int)

    labels, people = column("y"), column("subject")
    if labels.shape != people.shape or set(labels) != set(range(1, 7)):
        raise ValueError("Invalid activity or subject labels")
    active = labels <= 3
    return (labels[active] - 1, people[active], features(z, split, "body_acc", active),
            features(z, split, "body_gyro", active))


def scores(train, y, *inputs):
    center, scale = train.mean(axis=0), train.std(axis=0)
    scale[scale == 0] = 1
    x = (train - center) / scale
    target = np.eye(3)[y]
    ridge = 0.01 * len(y) * np.eye(x.shape[1])
    weights = np.linalg.solve(x.T @ x + ridge, x.T @ (target - target.mean(axis=0)))
    return [((data - center) / scale) @ weights + target.mean(axis=0) for data in inputs]


def prepare(archive, output):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Expected the pinned UCI HAR archive")
    with ZipFile(archive) as outer, ZipFile(BytesIO(outer.read("UCI HAR Dataset.zip"))) as z:
        y, people, acc, gyro = read_split(z, "train")
        y_test, people_test, acc_test, gyro_test = read_split(z, "test")
    train = np.isin(people, FEATURE_PEOPLE)
    dev = ~train
    if (set(people[train]) != set(FEATURE_PEOPLE) or len(set(people[dev])) != 9
            or len(set(people_test)) != 9 or set(people) & set(people_test)):
        raise ValueError("Expected disjoint groups of 12, 9 and 9 participants")
    cheap = scores(acc[train], y[train], acc[dev], acc_test)
    gyro_scores = scores(gyro[train], y[train], gyro[train], gyro[dev], gyro_test)
    ordinal = [s[:, 1] - s[:, 2] for s in gyro_scores]
    cuts = np.quantile(ordinal[0], (0.2, 0.4, 0.6, 0.8))
    if not np.all(np.diff(cuts) > 0):
        raise ValueError("Gyroscope bins collapsed")
    rows = []
    for split, (labels, blocks) in enumerate(((y[dev], people[dev]), (y_test, people_test))):
        prediction = cheap[split].argmax(axis=1)
        response = np.searchsorted(cuts, ordinal[split + 1], side="right")
        if set(labels) != {0, 1, 2} or set(prediction) != {0, 1, 2} or set(response) != set(range(5)):
            raise ValueError("Missing class or sensor level")
        rows.extend([split, 0, int(a), int(b), int(c), int(d)]
                    for a, b, c, d in zip(labels, prediction, response, blocks, strict=True))
        print(split, "subjects", sorted(set(blocks.tolist())), "class counts", np.bincount(labels))
    data = json.dumps(rows, separators=(",", ":")).encode()
    config = dict(data_sha256=hashlib.sha256(data).hexdigest(), schema=SCHEMA, brief=BRIEF)
    output.mkdir(parents=True, exist_ok=True)
    (output / "study-data.json").write_bytes(data)
    (output / "python-study.json").write_bytes((json.dumps(config, indent=2) + "\n").encode())
    print("Feature-fit windows", int(train.sum()), "table SHA-256", config["data_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    prepare(args.archive, args.output)
