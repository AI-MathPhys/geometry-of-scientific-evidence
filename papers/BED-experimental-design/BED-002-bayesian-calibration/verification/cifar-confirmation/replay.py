"""Audit the frozen CIFAR-100N contrasts. With --scores-only no source data are needed."""
from pathlib import Path
import json
import statistics
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
def read(path):
    return path.read_text(encoding="utf8")

protocol = json.loads(read(root/"calibration/protocol.json"))
results = json.loads(read(root/"results.json"))
assert len(results) == 16 and {(x["job"]["benchmark"], x["job"]["split"]) for x in results} == {
    (b, s) for b in protocol["benchmarks"] for s in protocol["splits"]}
if "--scores-only" not in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        src, dst = Path(tmp)/"job.json", Path(tmp)/"score.json"
        for row in results:
            src.write_text(json.dumps(dict(job=row["job"], protocol=protocol)), encoding="utf8")
            subprocess.run([sys.executable, "-I", "-B", "calibration/runner.py", src, dst],
                           check=True, cwd=root)
            actual = json.loads(read(dst))
            assert actual["job"] == row["job"] and actual["scores"].keys() == row["scores"].keys()
            assert max(abs(v-row["scores"][k]) for k,v in actual["scores"].items()) <= 1e-10
for b in protocol["benchmarks"]:
    rows = [r["scores"] for r in results if r["job"]["benchmark"] == b]
    print(b, {m: round(100*statistics.mean(r[m] for r in rows), 5) for m in rows[0]})
    if b.endswith("error"):
        print("full refit minus joint, percentage points", [round(100*(r["full_refit"]-r["joint"]), 5) for r in rows])
