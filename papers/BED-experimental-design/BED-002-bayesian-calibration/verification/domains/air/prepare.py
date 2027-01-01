"""Create a time-forward telemetry replay from the UCI Air Quality archive."""
import argparse
from bisect import bisect_left
import csv
from datetime import datetime, timedelta
from hashlib import sha256
from io import TextIOWrapper
import json
from pathlib import Path
from zipfile import ZipFile


SOURCE = dict(
    url="https://archive.ics.uci.edu/static/public/360/air%2Bquality.zip",
    description="Environmental electronics and CO reference",
    citation="Vito, S. (2008), UCI Air Quality, DOI 10.24432/C59K5F",
    terms="Research use. Repository lists CC BY 4.0 and research only.",
    sha256="d4a64013fb385288a8a48d9d193ca7079b2e1bbddf6f8d458feb8c08ab2b8a2a",
)
FIELDS = ("CO(GT)", "PT08.S2(NMHC)", "PT08.S1(CO)")
START_HOLDOUT = datetime(2004, 11, 1)
END_DEV = START_HOLDOUT - timedelta(days=7)


def hours(archive):
    if sha256(archive.read_bytes()).hexdigest() != SOURCE["sha256"]:
        raise ValueError("Unexpected Air Quality archive digest")
    last = None
    with ZipFile(archive) as z, z.open("AirQualityUCI.csv") as f:
        for row in csv.DictReader(TextIOWrapper(f, encoding="latin-1"), delimiter=";"):
            if not any(row.values()):
                continue
            stamp = datetime.strptime(row["Date"] + " " + row["Time"], "%d/%m/%Y %H.%M.%S")
            if last is not None and stamp - last != timedelta(hours=1):
                raise ValueError("Unexpected time gap or repeated timestamp")
            last = stamp
            yield stamp, [float(row[k].replace(",", ".")) for k in FIELDS]


def cutpoints(values, levels):
    ordered = sorted(values)
    # Empirical inverse CDF. Tied values at a boundary enter the lower bin.
    cuts = [ordered[(i * len(ordered) - 1) // levels] for i in range(1, levels)]
    if len(set(cuts)) != len(cuts):
        raise ValueError("Duplicate cut points")
    return cuts


def dump(path, value):
    raw = (json.dumps(value, separators=(",", ":"), allow_nan=False) + "\n").encode()
    path.write_bytes(raw)
    return sha256(raw).hexdigest()


def prepare(archive, output):
    records = list(hours(archive))
    dev = [(t, x) for t, x in records if t < END_DEV]
    test = [(t, x) for t, x in records if t >= START_HOLDOUT]
    print("Time-stamped rows", len(records), "embargo", len(records) - len(dev) - len(test))
    complete = [[(t, x) for t, x in split if -200 not in x] for split in (dev, test)]
    cuts = [cutpoints((x[i] for _, x in complete[0]), k) for i, k in enumerate((3, 3, 5))]
    print("Frozen cut points", dict(zip(FIELDS, cuts)))
    rows = []
    for split, (original, clean) in enumerate(zip((dev, test), complete)):
        group = []
        for stamp, values in clean:
            y, m, h = (bisect_left(c, value) for c, value in zip(cuts, values))
            week = (stamp - START_HOLDOUT).days // 7 + 100
            group.append([split, 0, y, m, h, week])
        counts = [[sum(r[j] == c for r in group) for c in range(k)]
                  for j, k in enumerate((3, 3, 5), start=2)]
        if not all(counts[0]):
            raise ValueError("Missing CO target class")
        print("Split", split, "hours", len(original), "retained", len(group),
              "weeks", len({r[5] for r in group}), "counts", dict(zip(FIELDS, counts)))
        rows.extend(group)
    output.mkdir(parents=True, exist_ok=True)
    digest = dump(output / "study-data.json", rows)
    print("Table SHA-256", digest)
    dump(output / "python-study.json", dict(
        data_sha256=digest,
        schema=(
            "UCI Air Quality, Italy. Each post-split row [group,y,m,h,block] is one complete "
            "hour. Group 0. y=0..2 analyzer CO concentration regime (target only), m=0..2 "
            "always available PT08.S2(NMHC) regime and cheap prediction, h=0..4 PT08.S1(CO) "
            "bin seen ONLY through one paid bit h>=k for k in 1..4, block=calendar week "
            "(uncertainty only). Development empirical tertiles for y,m and quintiles for h, "
            "ties to lower bin. Through Oct 24 2004 for development, 7-day embargo, Nov 1 "
            "2004 onward for evaluation. Hours correlated. Keep observed prevalence."
        ),
        brief=(
            "Can budget-specific choice of a one-bit sensor threshold improve worst-regime "
            "error over adaptive routing with a full-budget threshold? Compare at equal "
            "query rates, include mean error and cheap prediction, and respect temporal "
            "drift. At decision time only m and the requested threshold bit are available. "
            "Block, label and unqueried sensor bins cannot guide a decision. Complete-case "
            "historical replay, a telemetry cost proxy with no measured field savings."
        ),
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archive", type=Path, help="Existing pinned ZIP for offline use")
    args = parser.parse_args()
    if args.archive is None:
        from pwo import datasets
        args.archive = Path(datasets.collect({"datasets": {"air": SOURCE}}, "air")["path"])
    prepare(args.archive, args.output)
