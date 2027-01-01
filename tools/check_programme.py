"""Check the programme catalogue, study inputs, navigation and finite examples."""
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from urllib.parse import unquote, urlsplit

from programme import ROOT, catalogue, local, study


def require(value, message):
    if not value:
        raise ValueError(message)


def check_links(doc):
    content = doc.read_text(encoding="utf-8")
    for target in re.findall(r"\]\(([^)\n]+)\)", content):
        url = urlsplit(target)
        if url.scheme or url.netloc:
            continue
        path = (doc.parent / unquote(url.path)).resolve() if url.path else doc
        require(path.is_relative_to(ROOT) and path.exists(),
                f"{doc.relative_to(ROOT)}: broken link {target}")
        if path.is_dir():
            path /= "README.md"
        if url.fragment and path.suffix == ".md":
            headings = re.findall(r"^#+ (.+)$", path.read_text(encoding="utf-8"), re.M)
            anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
            require(unquote(url.fragment) in anchors, f"{doc.name}: missing heading {target}")


def main():
    registry, projects = catalogue()
    index = (ROOT / "papers/README.md").read_text(encoding="utf-8")
    records = {p for p in (ROOT / "papers").rglob("provenance.json")}
    require(records == {local(row["provenance"]) for row in projects.values()},
            "Registry and study provenance files disagree")
    companions = registry["companions"]
    pins = {c["repository"]: c["commit"] for c in companions}
    require(len(pins) == len(companions), "Duplicate companion repository")
    refs = local("companions/README.md").read_text(encoding="utf-8")
    for item in companions:
        repo, commit = item["repository"], item["commit"]
        require(re.fullmatch(r"[0-9a-f]{40}", commit) and f"{repo}/tree/{commit}" in refs,
                f"Missing companion pin for {repo}")
        if item["manuscript"]:
            require(f"{repo}/blob/{commit}/{item['manuscript']}" in refs, repo)
        require(item["studies"] and set(item["studies"]) <= projects.keys(),
                f"Unlinked companion: {repo}")
    for sid, row in projects.items():
        record, _, notes = study(row)
        folder = notes[0].parent
        require(folder / "provenance.json" == local(row["provenance"]), sid)
        series = local(registry["series"][row["series"]]["path"])
        listing = local("README.md", series).read_text(encoding="utf-8")
        require(sid in listing and row["title"] in listing and sid in index
                and row["title"] in index and row["title"] in notes[0].read_text(encoding="utf-8"),
                f"Missing ID or title for {sid}")
        review = record["review"]["human"]
        local(row.get("human_record", review["record"]), folder)
        status = record.get("unified_candidate", {}).get("human_review", review["status"])
        require(status == row["human_review"], f"Review status mismatch for {sid}")
        if row["series"] != "BED":
            require(folder.parent == series, f"Incorrect series path for {sid}")
            related = {i["repo"]: i["commit"] for i in record["inputs"]
                       if i["role"] == "related_work"}
            expected = {repo: sha for repo, sha in pins.items()
                        if repo.split("/")[-1] in row["companions"]}
            reverse = {c["repository"]: c["commit"] for c in companions if sid in c["studies"]}
            require(len(expected) == len(row["companions"]) and related == expected == reverse,
                    f"Companion mismatch for {sid}")
    # Prior reports and historical archives are immutable. Audit live navigation.
    docs = [ROOT / name for name in ("README.md", "SOURCES.md", "PUBLICATION_GUIDE.md",
            "tools/README.md", "templates/README.md", "draft_notes/README.md",
            "draft_notes/Joint_Evaluation.md", "companions/README.md", "papers/README.md")]
    docs += list((ROOT / "programme").glob("*.md"))
    docs += [ROOT / s["path"] / "README.md" for s in registry["series"].values()]
    for row in projects.values():
        folder = ROOT / row["path"]
        docs += ([folder / "README.md"] if row["series"] == "BED" else list(folder.rglob("*.md")))
        if "human_record" in row:
            docs.append(folder / row["human_record"])
    for doc in docs:
        check_links(doc)
    ET.parse(ROOT / "assets/price-of-evidence.svg")
    for sid, name in (("GSE-FND-001", "paired_records.py"), ("GSE-COH-003", "clock_value.py")):
        example = ROOT / projects[sid]["path"] / "verification" / name
        subprocess.run([sys.executable, "-I", str(example)], check=True)
    print(f"Checked {len(registry['series'])} series, {len(projects)} studies, "
          f"{len(companions)} companions and {len(docs)} documents.")


if __name__ == "__main__":
    main()
