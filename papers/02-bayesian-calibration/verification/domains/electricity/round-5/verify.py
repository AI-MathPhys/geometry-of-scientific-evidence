"""Replay the frozen electricity fit and evaluation using the orchestrator guest."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd()))
from pwo import python_guest, python_research
from pwo.common import check, digest, read
from pwo.exploration import _hash


def verify(workspace):
    here = Path(__file__).resolve().parent
    freeze = read(here / "freeze.json")
    program = here / "experiment.py"
    source = program.read_text(encoding="utf-8")
    config, splits = python_research._inputs(workspace.resolve())
    check(config == read(here / "application.json")["table"] and _hash(splits) == freeze["data_hash"],
          "Unexpected electricity table")
    audit = read(here / "audit.json")
    fit = read(here / "fit.json")
    check(audit["pass"] and _hash(audit) == freeze["audit_hash"] and _hash(fit) == freeze["fit_hash"]
          and digest(program) == freeze["source_hash"], "Unexpected program or fit")
    state = python_guest.execute(source, "fit", splits[0], seed=freeze["seed"], seconds=300)
    check(state == fit["state"], "Development fit changed")
    rows = python_guest.execute(source, "score", splits[1], state=state)
    result = python_research._summary(rows, freeze["design"]["metrics"], splits[1])
    check(rows == read(here / "rows.json") and result == read(here / "result.json")["result"],
          "Evaluation measurements changed")
    print("Verified", len(result["metrics"]), "metrics")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
