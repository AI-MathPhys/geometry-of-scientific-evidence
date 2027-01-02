"""Read local study records and validate the sources used by intake."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def local(path, base=ROOT):
    resolved = (base / path).resolve()
    if not resolved.is_relative_to(base) or not resolved.exists():
        raise ValueError(f"Missing or invalid path under {base.name}: {path}")
    return resolved


def catalogue():
    registry = read_json(ROOT / "contributing/registry.json")
    indexed = {row["id"]: row for row in registry["projects"]}
    if len(indexed) != len(registry["projects"]):
        raise ValueError("Duplicate study identifier")
    return registry, indexed


def authorship_label(row, *, full=False, print_view=False):
    """Show the credited work separately from the plans for a future paper."""
    def names(people):
        if full:
            return ", ".join(people)
        return people[0] + (" et al." if len(people) > 1 else "")

    if row.get("authors"):
        label = names(row["authors"])
    elif row.get("proposal_authors"):
        label = names(row["proposal_authors"]) + " (proposal)"
    elif row.get("working_byline"):
        label = names(row["working_byline"]) + " (provisional)"
    elif row.get("byline_status") == "anonymous":
        label = "Anonymous"
    elif row.get("authorship") == "AI":
        label = row["drafted_by"] + " (AI draft)"
    elif row.get("planned_authorship") == "AI":
        label = "AI planned"
    else:
        raise ValueError(f"Missing authorship information for {row['id']}")
    if row.get("ai_assisted") and not print_view:
        label += " · AI-assisted"
    return label


def verify_hash(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Reconcile changed source before intake: {path.relative_to(ROOT)}")


def study(row):
    folder = local(row["path"])
    record = read_json(local("provenance.json", folder))
    if row["id"] != record["manuscript"]["id"]:
        raise ValueError(f"Wrong study at {row['path']}")
    proposal, = [x for x in record["inputs"] if x["role"] == "proposal"]
    source = local(proposal["path"])
    verify_hash(source, proposal["sha256"])
    for item in record["inputs"]:
        if item["role"] == "prior_mathematics":
            verify_hash(local(item["path"]), item["sha256"])
    copies = [i for i in record["inputs"] if "local_path" in i]
    if copies:
        copy, = copies
        if row.get("document") != copy["local_path"]:
            raise ValueError(f"Wrong document for {row['id']}")
        verify_hash(local(copy["local_path"], folder), copy["sha256"])
    elif row.get("document") and not row.get("candidate"):
        raise ValueError(f"Missing document provenance for {row['id']}")
    current = record.get("unified_candidate", record["manuscript"])
    if current["title"] != row["title"]:
        raise ValueError(f"Stale title for {row['id']}")
    if "directory" in current:
        if row.get("candidate") != current["directory"]:
            raise ValueError(f"Stale candidate for {row['id']}")
        directory = local(current["directory"], folder)
        if row.get("document") != current["directory"] + "/main.pdf":
            raise ValueError(f"Wrong candidate PDF for {row['id']}")
        for name, digest in current["sha256"].items():
            verify_hash(local(name, directory), digest)
    protocol = ("papers/BED-experimental-design/Evaluation.md" if row["series"] == "BED"
                else "programme/Evaluation.md")
    notes = [local("README.md", folder), source, local(protocol)]
    return record, row.get("question", record["question"]), notes
