"""Run from the paper-writer-orchestrator checkout with its offline Python guest installed."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd()))
from pwo import bit_screen, branch_pool, datasets, python_guest, tabular
from pwo.common import check, read
from pwo.exploration import _hash


def replay(name):
    report = read(Path(__file__).with_name(name + ".json"))
    source, freeze = report["source"], report["freeze"]
    spec = freeze["adapter"]
    check(freeze["archive"] == source["sha256"] and freeze["source"] == source["id"], "Source mismatch")
    check(report["audit"]["pass"] and _hash(report["audit"]) == freeze["audit"], "Audit mismatch")
    check(_hash(report["fit"]) == freeze["fit"], "Fit mismatch")
    item = datasets.collect({"datasets": {source["id"]: dict(source, description=source["citation"])}},
                            source["id"])
    _, rows = tabular.read_table(Path(item["path"]), dict(members=spec["members"]))
    halves = branch_pool._partition(rows, spec["split"])
    check([_hash(h) for h in halves] == freeze["split_hashes"], "Raw split changed")
    state = python_guest.execute(spec["source"], "fit", halves[0], seed=71293, seconds=150)
    check(state == report["fit"]["state"], "Development fit changed")
    splits = []
    for part in halves:
        transformed = python_guest.execute(spec["source"], "score", part, state=state, seconds=150)
        checked = branch_pool._rows(transformed, part, True)
        splits.append([[0, *r[1:]] for r in checked])
    reconstructed = [[flag, *r] for flag, split in enumerate(splits) for r in split]
    check(_hash(reconstructed) == report["prepared_rows_sha256"], "Prepared observations changed")
    screen = bit_screen.screen(splits, spec["budget"])
    check(screen == report["screen"], "Screen differed. Check numerical library versions.")
    print(name, screen["metrics"], flush=True)


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=3) as workers:
        list(workers.map(replay, ["industrial", "heterogeneous", "traffic"]))
