"""Build an editable manuscript by ID without touching archived PDFs."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from programme import ROOT, catalogue, local


def run(command, work, transcript):
    with transcript.open("ab") as log:
        result = subprocess.run(command, cwd=work, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f"{command[0]} failed. See {transcript}")


def build(row):
    entry = local(row["latex"], local(row["path"]))
    output = entry.parent.parent / "build"
    output.mkdir(exist_ok=True)
    transcript = output / "build.log"
    transcript.write_bytes(b"")
    with tempfile.TemporaryDirectory(prefix="gse-") as temp:
        work = Path(temp) / "tex"
        shutil.copytree(entry.parent, work, ignore=shutil.ignore_patterns(
            "build", "main.pdf", "*.aux", "*.log", "*.blg", "*.bbl", "*.out",
            "*.toc", "*.synctex.gz", "*.fls", "*.fdb_latexmk"))
        latex = ["pdflatex", "-no-shell-escape", "-halt-on-error",
                 "-interaction=nonstopmode", entry.name]
        run(latex, work, transcript)
        aux = (work / "main.aux").read_bytes()
        bibtex = b"\\bibdata{" in aux
        if bibtex:
            run(["bibtex", "main"], work, transcript)
        # Resolve citations before testing whether labels and page numbers have settled.
        for n in range(1, 5):
            run(latex, work, transcript)
            log = (work / "main.log").read_text(encoding="utf-8", errors="replace")
            if n == 1 and bibtex:
                continue
            if not re.search(r"Rerun to get|Please rerun|Label\(s\) may have changed|"
                             r"There were undefined (references|citations)|"
                             r"Citation .+ undefined|Reference .+ undefined", log):
                break
        else:
            raise SystemExit(f"Check unresolved citations or references in {transcript}")
        shutil.copyfile(work / "main.pdf", output / "main.pdf")
        print(f"{row['id']} built {(output / 'main.pdf').relative_to(ROOT)}")


if __name__ == "__main__":
    _, projects = catalogue()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=[k for k, v in projects.items() if v.get("latex")])
    args = parser.parse_args()
    try:
        build(projects[args.paper])
    except FileNotFoundError as exc:
        parser.error(f"Could not find {exc.filename}. Check the TeX installation and PATH.")
