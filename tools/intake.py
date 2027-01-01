"""Prepare a fresh local ML intake. No live agent, benchmark or submission."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from programme import ROOT, catalogue, study

DRAFT_NOTICE = (
    "Working draft for human review. The AI contribution record is pending. "
    "Human manuscript review and approval have not been recorded for this version."
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", help="Stable paper ID, for example BED-005")
    parser.add_argument("--orchestrator", type=Path,
                        help="Local Paper Writer Orchestrator checkout")
    parser.add_argument("--workspace", type=Path, help="New private directory")
    parser.add_argument("--source", type=Path, action="append", default=[],
                        help="Local working manuscript or evidence file. Repeat as needed.")
    parser.add_argument("--dry-run", action="store_true",
                        help="Validate and display the selected study without running PWO")
    args = parser.parse_args()
    _, index = catalogue()
    if args.paper not in index:
        parser.error("Choose one of " + ", ".join(sorted(index)))
    row = index[args.paper]
    try:
        record, question, notes = study(row)
    except ValueError as exc:
        parser.error(str(exc))
    if any(not p.is_file() for p in args.source):
        parser.error("Each --source must name a local file")
    if args.dry_run:
        print(json.dumps({"id": args.paper, "title": row["title"], "question": question,
                          "notes": [p.relative_to(ROOT).as_posix() for p in notes],
                          "sources": [str(p.resolve()) for p in args.source]}, indent=2))
        return
    if not args.orchestrator or not args.workspace:
        parser.error("--orchestrator and --workspace are required unless using --dry-run")
    pwo, work = args.orchestrator.resolve(), args.workspace.resolve()
    if not (pwo / "pwo/__main__.py").is_file():
        parser.error("Missing orchestrator checkout")
    if work.exists() or ROOT in work.parents or pwo in work.parents:
        parser.error("Choose a new workspace outside both checkouts")
    revision = subprocess.check_output(
        ["git", "-C", str(pwo), "rev-parse", "HEAD"], text=True
    ).strip()
    cmd = [sys.executable, "-m", "pwo", "intake", str(work),
           "--profile", record["orchestrator"]["profile"],
           "--idea", question,
           "--instructions", (
               f"{args.paper}. {question} "
               'Follow the study brief and joint evaluation protocol. '
               'Distinguish inherited claims from new evidence. Identify prior versions '
               'and unresolved objections. Keep human review pending.'
           ),
           "--notes-query", row["title"]]
    for note in notes:
        cmd.extend(["--notes", str(note)])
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
