"""Prepare the chronological household power replay. No held-out inputs set the cutoffs."""
import argparse
from bisect import bisect_right
from datetime import datetime, timedelta
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

SOURCE = dict(
    url="https://archive.ics.uci.edu/static/public/235/individual+household+electric+power+consumption.zip",
    description="Minute power records for one French household",
    citation="Hebrail and Berard (2006), UCI, doi:10.24432/C58K54",
    terms="CC BY 4.0",
    sha256="9f84b46ade8a2d8e1286ec4b2b6c2987a45a755c59f263be3b3b3d10dfbda3ff",
)
SCHEMA = (
    "Post-split rows [group, y, m, h, block]. One household (group=0). The target y "
    "is the next hour's mean power band, m is the same hour yesterday's band "
    "(both 0,1,2), and h is the last completed hour's power quintile (0..4). "
    "Only m is free. Buy at most one bit h >= k with k in 1..4. Never observe h "
    "directly to route or predict. Block is a week index for uncertainty only."
)
BRIEF = (
    "Can a household energy planner choose a load band more reliably when the "
    "threshold requested from a smart meter depends on the day-lag forecast? "
    "Use UCI 235, DOI 10.24432/C58K54. All bands fixed on 2007. Policy development "
    "2008-09 and evaluation 2010. Compare joint design with adaptive routing of "
    "a threshold chosen for full coverage and constant-rate review at matched "
    "expected query rates. Report worst-band error, mean error and achieved rate. "
    "Use weekly blocks for uncertainty. This is a historical replay in one home. "
    "Costs represent access to information, not observed tariffs. Rebalancing on "
    "evaluation-wide m frequencies is an offline comparison only."
)
HOUR = timedelta(hours=1)
DAY = timedelta(days=1)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def hourly(path):
    """Return hourly sums of minute watts, omitting any incomplete hour."""
    if digest(path) != SOURCE["sha256"]:
        raise ValueError("Wrong UCI 235 archive digest")
    totals = {}
    missing = 0
    first = datetime(2006, 12, 16, 17, 24)
    end = datetime(2010, 11, 26, 21, 2)
    hour = first.replace(minute=0)
    minutes = [f"{v:02}:00".encode() for v in range(60)]
    with ZipFile(path) as source, source.open("household_power_consumption.txt") as stream:
        if not stream.readline().startswith(b"Date;Time;Global_active_power;"):
            raise ValueError("Unexpected meter columns")
        while hour <= end:
            prefix = f"{hour.day}/{hour.month}/{hour.year};{hour.hour:02}:".encode()
            count = total = 0
            first_minute = first.minute if hour < first else 0
            last_minute = end.minute if hour + HOUR > end else 59
            for minute in range(first_minute, last_minute + 1):
                stamp = prefix + minutes[minute] + b";"
                record = stream.readline()
                if not record.startswith(stamp):
                    raise ValueError(f"Missing or duplicated timestamp at {stamp!r}")
                value = record[len(stamp):].split(b";", 1)[0]
                if value in (b"?", b""):
                    missing += 1
                    continue
                kw, fraction = value.split(b".")
                if len(fraction) != 3:
                    raise ValueError("Expected kW with three fractional digits")
                total += int(kw) * 1000 + int(fraction)
                count += 1
            if count == 60:
                totals[hour] = total
            hour += HOUR
        if stream.read(1):
            raise ValueError("Unexpected rows after final timestamp")
    return totals, missing


def prepare(archive, out):
    data, missing = hourly(archive)
    calibration = sorted(p for t, p in data.items() if t.year == 2007)
    # Nearest-rank empirical quantiles. Values equal to a cutoff enter the upper bin.
    def cuts(n):
        return [calibration[(k * len(calibration) - 1) // n] for k in range(1, n)]

    bands, readings = cuts(3), cuts(5)
    qc = dict(source=SOURCE, missing_minutes=missing, calibration_hours=len(calibration),
              band_cutoffs_kw=[x / 60000 for x in bands],
              meter_cutoffs_kw=[x / 60000 for x in readings], splits=[])
    rows = []
    intervals = [(datetime(2008, 1, 1), datetime(2010, 1, 1)),
                 (datetime(2010, 1, 1), datetime(2010, 11, 26, 21))]
    for split, (start, stop) in enumerate(intervals):
        t = start + DAY
        counts, dropped, blocks = [0] * 3, 0, set()
        while t < stop:
            if t in data and t - HOUR in data and t - DAY in data:
                y = bisect_right(bands, data[t])
                m = bisect_right(bands, data[t - DAY])
                h = bisect_right(readings, data[t - HOUR])
                block = split * 1000 + (t - start - DAY).days // 7
                rows.append([split, 0, y, m, h, block])
                counts[y] += 1
                blocks.add(block)
            else:
                dropped += 1
            t += HOUR
        if not all(counts):
            raise ValueError("Required power band absent")
        qc["splits"].append(dict(split=split, counts=counts, retained=sum(counts),
                                 dropped=dropped, weeks=len(blocks)))
    out.mkdir(parents=True, exist_ok=True)
    table = out / "study-data.json"
    table.write_bytes((json.dumps(rows, separators=(",", ":")) + "\n").encode())
    qc["data_sha256"] = digest(table)
    config = dict(schema=SCHEMA, brief=BRIEF, data_sha256=qc["data_sha256"])
    for name, record in (("python-study.json", config), ("inputs.json", qc)):
        (out / name).write_bytes((json.dumps(record, indent=2) + "\n").encode())
    print(json.dumps(qc, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--archive", type=Path, help="Local UCI 235 ZIP, verified before reading")
    args = parser.parse_args()
    archive = args.archive
    if archive is None:
        from pwo.datasets import collect
        archive = Path(collect({"datasets": {"power": SOURCE}}, "power")["path"])
    prepare(archive, args.out)
