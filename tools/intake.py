"""Prepare a fresh local ML intake. No live agent, benchmark or submission."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DRAFT_NOTICE = (
    "Working draft for human review. The AI contribution record is pending. "
    "Human manuscript review and approval have not been recorded for this version."
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", help="Stable paper ID, for example BED-005")
    parser.add_argument("--orchestrator", type=Path, required=True,
                        help="Local Paper Writer Orchestrator checkout")
    parser.add_argument("--workspace", type=Path, required=True, help="New private directory")
    parser.add_argument("--source", type=Path, action="append", default=[],
                        help="Local working manuscript or evidence file. Repeat as needed.")
    args = parser.parse_args()
    index = {}
    for file in (ROOT / "papers").glob("*/provenance.json"):
        record = json.loads(file.read_text(encoding="utf-8"))
        index[record["manuscript"]["id"]] = (file.parent, record)
    if args.paper not in index:
        parser.error("Choose one of " + ", ".join(sorted(index)))
    folder, record = index[args.paper]
    pwo, work = args.orchestrator.resolve(), args.workspace.resolve()
    if not (pwo / "pwo/__main__.py").is_file():
        parser.error("Missing orchestrator checkout")
    if work.exists() or ROOT in work.parents or pwo in work.parents:
        parser.error("Choose a new workspace outside both checkouts")
    if any(not p.is_file() for p in args.source):
        parser.error("Each --source must name a local file")
    proposal = next(x for x in record["inputs"] if x["role"] == "proposal")
    tex = ROOT / proposal["path"]
    if hashlib.sha256(tex.read_bytes()).hexdigest() != proposal["sha256"]:
        parser.error("The proposal changed. Reconcile the recorded revision first.")
    revision = subprocess.check_output(
        ["git", "-C", str(pwo), "rev-parse", "HEAD"], text=True
    ).strip()
    cmd = [sys.executable, "-m", "pwo", "intake", str(work),
           "--profile", record["orchestrator"]["profile"],
           "--idea", record["question"],
           "--instructions", (
               f"{args.paper}. {record['question']} "
               'Follow the study brief and joint evaluation protocol. '
               'Distinguish inherited claims from new evidence. Identify prior versions '
               'and unresolved objections. Keep human review pending.'
           ),
           "--notes", str(folder / "README.md"),
           "--notes", str(tex),
           "--notes", str(ROOT / "draft_notes/Joint_Evaluation.md"),
           "--notes-query", record["manuscript"]["title"]]
    if not args.source:
        cmd.extend(["--goal", "plan"])
    for path in args.source:
        cmd.extend(["--source", str(path.resolve())])
    subprocess.run(cmd, cwd=pwo, check=True)
    # The upstream default declaration assumes completed author verification.
    # Override it in this newly initialized workspace only.
    config = work / "project.json"
    project = json.loads(config.read_text(encoding="utf-8"))
    project.setdefault("publication", {})["ai_use"] = DRAFT_NOTICE
    config.write_text(json.dumps(project, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"{args.paper} · Paper Writer Orchestrator {revision}")
    print(work / "intake/report.md")


if __name__ == "__main__":
    main()
