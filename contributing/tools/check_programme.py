"""Check the programme catalogue, study inputs, navigation and finite examples."""
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from urllib.parse import unquote, urlsplit

from programme import ROOT, authorship_label, catalogue, local, study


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


def check_venue_guide(registry, projects):
    venues = registry["venues"]
    guide = local("contributing/PUBLICATION_GUIDE.md").read_text(encoding="utf-8")
    table = guide.split("## Publication venues\n", 1)[1].split("\n### ", 1)[0]
    types = {"journal": "Journal", "conference": "Conference proceedings"}
    targets = {r["target_venue"] for r in projects.values()}
    require(targets <= venues.keys(), "Unregistered target venue")
    require(table.count("\n| [") == len(targets), "Stale venue guide")
    for title, venue in venues.items():
        kind, short, url = venue["type"], venue["short"], venue["url"]
        require(kind in types and short and urlsplit(url).scheme == "https" and
                urlsplit(url).netloc, f"Missing venue type, abbreviation or link for {title}")
        if title not in targets:
            continue
        label = short if kind == "conference" else title
        links = " · ".join(f"[{r['name']}](../{r['path']}/)" for r in projects.values()
                           if r["target_venue"] == title)
        require(f"| [{label}]({url}) | {types[kind]} | {links} |" in table,
                f"Check venue guide for {title}")


def check_home(home, registry, projects):
    """Check the research questions, cross-listed examples and public deposits."""
    series = registry["series"]
    strategy = home.split("## Research strategy\n", 1)[-1].split("\n## ", 1)[0]
    examples = [line for line in strategy.splitlines() if line.startswith("| [**")]
    require(len(examples) == len(series), "Expected one research question per series")
    by_path = {r["path"] + "/": r for r in projects.values()}
    for key, group in series.items():
        count = sum(r["series"] == key for r in projects.values())
        prefix = f"| [**{key}**]({group['path']}/)"
        line = next((s for s in examples if s.startswith(prefix)), "")
        cells = [s.strip() for s in line.strip("|").split("|")]
        require(len(cells) == 4 and cells[1].endswith("?") and cells[3] == str(count),
                f"Stale overview for {key}")
        paths = re.findall(r"\]\(([^)]+)\)", cells[2])
        require(paths, f"No representative work for {key}")
        for path in paths:
            study_row = by_path.get(path)
            require(study_row and (study_row["series"] == key or
                                   key in study_row.get("also_in", [])),
                    f"Check example {path} in {key}")
    manuscripts = sum(bool(r.get("latex")) for r in projects.values())
    verified = [r for r in projects.values() if r.get("preprint_url")]
    progress = home.split("## Research progress\n", 1)[-1].split("\n### ", 1)[0]
    require(f"**{len(projects)} studies**" in progress, "Stale study total in README.md")
    totals = {"Manuscripts": manuscripts, "Research proposals": len(projects) - manuscripts,
              "Public preprints": len(verified), "Source repositories": len(registry["companions"])}
    for label, total in totals.items():
        require(f"| {label} | {total} |" in progress, f"Stale {label} count in README.md")
    deposits = home.split("## Human-verified preprints\n", 1)[-1].split("\n## ", 1)[0]
    listed = [line for line in deposits.splitlines() if line.startswith("| [")]
    require(len(listed) == len(verified), "Unexpected preprint count on the homepage")
    for row in verified:
        venue = registry["venues"][row["target_venue"]]
        prefix = (f"| [{row['id']}]({row['path']}/) | {row['name']} | "
                  f"[{venue['short']}]({venue['url']}) | [")
        require(any(line.startswith(prefix) and line.endswith(f"]({row['preprint_url']}) |")
                    for line in listed), f"Check homepage preprint for {row['id']}")


def check_publication(row, record, venues, index, listing, brief, cross_lists):
    sid = row["id"]
    authorship = row["authorship"]
    require(authorship in (None, "human", "AI") and
            bool(row["authors"]) == (authorship == "human") and
            row["authors"] == record["manuscript"]["authors"],
            f"Byline mismatch for {sid}")
    for field in ("authors", "working_byline", "proposal_authors"):
        if row.get(field) is not None:
            names = row[field]
            require(isinstance(names, list) and names and
                    all(isinstance(n, str) and n.strip() for n in names),
                    f"Invalid {field} for {sid}")
    require(sum(bool(row.get(field)) for field in
                ("authorship", "working_byline", "planned_authorship", "proposal_authors"))
            + (row.get("byline_status") == "anonymous") == 1,
            f"Conflicting or missing authorship for {sid}")
    require((row.get("byline_status") == "anonymous") == (row["status"] == "Anonymous draft")
            and (row.get("byline_status") == "provisional") == bool(row.get("working_byline"))
            and (bool(row.get("proposal_authors")) or bool(row.get("planned_authorship")))
            == (row["status"] in ("Proposal", "Research proposal")),
            f"Authorship inconsistent with draft status for {sid}")
    byline = authorship_label(row, full=True)
    require(f"**Authorship** · {byline}" in brief, f"Missing full byline for {sid}")
    title = row["target_venue"]
    venue = venues[title]
    link = f"[{venue['short']}]({venue['url']})"
    require(f"**Target venue** · [{title}]({venue['url']})" in brief and
            row["venue_rationale"] and row["venue_rationale"] in brief,
            f"Missing target venue or rationale for {sid}")
    alt = row.get("alternative_venue")
    require(bool(alt) == bool(row.get("alternative_rationale")) ==
            ("**Alternative** · " in brief), f"Incomplete venue alternative for {sid}")
    if alt:
        require(alt != title and alt in venues and
                f"**Alternative** · [{alt}]({venues[alt]['url']})" in brief and
                row["alternative_rationale"] in brief, f"Check alternative venue for {sid}")
    url = row.get("preprint_url")
    require(bool(url) == (row["status"] == "Preprint"), f"Preprint status mismatch for {sid}")
    expected = "human-verified" if url else "unverified"
    require(row.get("verification") == expected, f"Invalid verification for {sid}")
    label = f"[Human-verified]({url})" if url else "Unverified"
    if url:
        require(urlsplit(url).scheme == "https" and row.get("verification_scope"),
                f"Missing preprint URL or scope for {sid}")
    suffix = f"| {authorship_label(row)} | {label} | {link} |"
    for page in (index, listing, *cross_lists):
        lines = [line for line in page.splitlines()
                 if line.startswith((f"| [{sid}]", f"| [{sid} ·"))]
        require(len(lines) == 1 and lines[0].endswith(suffix),
                f"Authorship, verification or target venue mismatch for {sid}")
    require(f"**Verification** · {label}" in brief, f"Missing verification in {sid} brief")


def main():
    registry, projects = catalogue()
    check_venue_guide(registry, projects)
    require(not set(registry.get("retired_ids", [])) & projects.keys(),
            "A retired paper ID has been reused")
    papers = ROOT / "papers"
    series_dirs = {key: local(value["path"]) for key, value in registry["series"].items()}
    require({d for d in papers.iterdir() if d.is_dir()} == set(series_dirs.values()),
            "Only the registered series should be in papers/")
    require({d for d in papers.glob("*/*") if d.is_dir()} ==
            {local(row["path"]) for row in projects.values()},
            "Every paper folder needs one registered ID")
    index = (ROOT / "papers/README.md").read_text(encoding="utf-8")
    home = (ROOT / "README.md").read_text(encoding="utf-8")
    check_home(home, registry, projects)
    records = {p for p in (ROOT / "papers").rglob("provenance.json")}
    require(records == {local(row["provenance"]) for row in projects.values()},
            "Registry and study provenance files disagree")
    companions = registry["companions"]
    pins = {c["repository"]: c["commit"] for c in companions}
    require(len(pins) == len(companions), "Duplicate companion repository")
    refs = local("programme/sources/Repositories.md").read_text(encoding="utf-8")
    for item in companions:
        repo, commit = item["repository"], item["commit"]
        if "paper_id" in item:
            key = item["paper_id"]
            require(key in projects and key in item["studies"] and
                    f"[{key}](../../{projects[key]['path']}/)" in refs,
                    f"Missing local paper for {repo}")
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
        series = series_dirs[row["series"]]
        prefix = "" if row["series"] == "BED" else "GSE-"
        require(folder.parent == series and
                re.fullmatch(prefix + row["series"] + r"-\d{3}", sid)
                and folder.name.startswith(sid.removeprefix(prefix) + "-"),
                f"Incorrect ID or series path for {sid}")
        listing = local("README.md", series).read_text(encoding="utf-8")
        brief = notes[0].read_text(encoding="utf-8")
        require(f"[{sid}]({folder.relative_to(papers).as_posix()}/)" in index
                and f"]({folder.name}/)" in listing, f"Missing catalogue link for {sid}")
        if "document" in row:
            doc = local(row["document"], folder)
            if doc.suffix == ".pdf":
                require(row.get("latex") == "paper/tex/main.tex" and
                        record.get("latex", {}).get("entry") == row["latex"],
                        f"Missing LaTeX project for {sid}")
                source = local(row["latex"], folder)
                require(source.is_file() and
                        f"]({source.relative_to(papers).as_posix()})" in index and
                        f"]({source.relative_to(series).as_posix()})" in listing,
                        f"Missing source link for {sid}")
                text = source.read_text(encoding="utf-8")
                for names in re.findall(r"\\bibliography\{([^}]+)\}", text):
                    for name in names.split(","):
                        local(name.strip() + ".bib", source.parent)
            require(f"]({doc.relative_to(papers).as_posix()})" in index and
                    f"]({doc.relative_to(series).as_posix()})" in listing,
                    f"Missing direct document link for {sid}")
        cross_lists = []
        for other in row.get("also_in", []):
            cross = local("README.md", series_dirs[other]).read_text(encoding="utf-8")
            cross_lists.append(cross)
            require(f"[{sid}](../{folder.relative_to(papers).as_posix()}/)" in cross,
                    f"Missing {sid} in {other}")
        check_publication(row, record, registry["venues"], index, listing, brief, cross_lists)
        require(sid in listing and row["title"] in listing and sid in index
                and row["title"] in index and row["title"] in brief,
                f"Missing ID or title for {sid}")
        review = record["review"]["human"]
        local(row.get("human_record", review["record"]), folder)
        status = record.get("unified_candidate", {}).get("human_review", review["status"])
        require(status == row["human_review"], f"Review status mismatch for {sid}")
        if row["series"] != "BED" or "companions" in row:
            related = {i["repo"]: i["commit"] for i in record["inputs"]
                       if i["role"] == "related_work"}
            expected = {repo: sha for repo, sha in pins.items()
                        if repo.split("/")[-1] in row["companions"]}
            reverse = {c["repository"]: c["commit"] for c in companions if sid in c["studies"]}
            require(len(expected) == len(row["companions"]) and related == expected == reverse,
                    f"Companion mismatch for {sid}")
    docs = list(ROOT.glob("*.md"))
    for subtree in ("papers", "programme", "contributing"):
        local(f"{subtree}/README.md")
        docs.extend((ROOT / subtree).rglob("*.md"))
    for doc in docs:
        check_links(doc)
    for figure in local("programme/figures").glob("*.svg"):
        ET.parse(figure)
    for sid, name in (("GSE-FND-001", "paired_records.py"), ("GSE-FND-003", "panels.py"),
                      ("GSE-COH-003", "clock_value.py"),
                      ("BED-007", "miss_probability.py"),
                      ("GSE-IDN-008", "invisible_slopes.py"),
                      ("BED-008", "grouped_tails.py")):
        example = ROOT / projects[sid]["path"] / "verification" / name
        subprocess.run([sys.executable, "-I", str(example)], check=True)
    verified = sum(row["verification"] == "human-verified" for row in projects.values())
    conferences = sum(registry["venues"][r["target_venue"]]["type"] == "conference"
                      for r in projects.values())
    print(f"Checked {len(registry['series'])} series, {len(projects)} studies, "
          f"{conferences} conference and {len(projects) - conferences} journal recommendations, "
          f"{verified} human-verified preprints, "
          f"{len(companions)} companions and {len(docs)} documents.")


if __name__ == "__main__":
    main()
