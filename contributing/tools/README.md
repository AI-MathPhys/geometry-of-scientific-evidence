# Programme tools

[Contributing](../README.md) · [Programme](../../programme/) · [Catalogue](../../papers/) · [Publication guide](../PUBLICATION_GUIDE.md) · [Registry](../registry.json)

Run from the repository root using Python 3.10 or later. The registry, integrity checks, dry run and six finite examples use only the standard library.

```sh
python contributing/tools/check_programme.py
python contributing/tools/intake.py GSE-COH-003 --dry-run
python contributing/tools/intake.py GSE-OBS-003 --dry-run
python contributing/tools/intake.py BED-002 --dry-run
python contributing/tools/intake.py BED-007 --dry-run
python contributing/tools/intake.py GSE-IDN-008 --dry-run
python contributing/tools/intake.py BED-008 --dry-run
```

The checker compares the study and companion indexes with the local records, checks local Markdown links, verifies the hashes of manuscripts, proposals and candidate files, and executes the six finite calculations. It does not fetch private sources, reproduce companion benchmarks or certify a manuscript. Historical reviews and prior evidence stay at their recorded revisions.

The checker also compares [authorship and target venues](../PUBLICATION_GUIDE.md#authorship-and-target-venues) across the registry, paper briefs, series, cross-listings and catalogue. For a signed manuscript, keep `authors` in source order in both the registry and `manuscript.authors` in provenance. Use `authorship` for the current draft and `planned_authorship` for a proposed workflow. Keep proposal authors in `proposal_authors` and provisional names in `working_byline`. An anonymous draft has `byline_status` set to `anonymous` and no names.

Set `target_venue` to a full name from the registry’s `venues` map. Each entry has a `type` (`conference` for a conference with proceedings or `journal`), a short name and an official URL. Explain the recommendation in `venue_rationale`. When useful, pair `alternative_venue` with `alternative_rationale` to explain when the second option would be preferable. Keep the original submission plans separate. Update the paper page, catalogue, series and [venue guide](../PUBLICATION_GUIDE.md#publication-venues), then rebuild the printable plan.

The [DAG-Cert comparison](../../programme/research-notes/dag-cert/README.md#reproduce-the-comparison) is a separate run against the two Zenodo deposits and arXiv v1. It regenerates the result concordance and recomputes archived statistics.

## Editing a manuscript

Open the LaTeX link beside a PDF in the [catalogue](../../papers/). Each editable project has a `paper/tex/main.tex` entry point. Open the whole `tex/` directory in your editor, or upload its contents to Overleaf and select pdfLaTeX. No other repository is needed. For BED-002 the editable copy starts from the unified draft. Its earlier source and the frozen candidate stay separate.

From the repository root, use Python 3.10+ with pdfLaTeX and BibTeX on your path. A full TeX Live or MiKTeX installation provides the standard packages. For example, build LogiCA or DAG-Cert with

```sh
python contributing/tools/build_paper.py GSE-OBS-003
python contributing/tools/build_paper.py BED-001
```

The builder compiles a temporary copy with shell escape disabled. It runs BibTeX when the manuscript requests it, repeats LaTeX to resolve references and writes `paper/build/main.pdf` and `paper/build/build.log`. The catalogue PDF remains unchanged. If a build fails, the log records the latest attempt and any existing output PDF is from the last successful build.

Edit the included `.bib` files when the paper uses BibTeX. Other papers use `thebibliography` inside `main.tex`. Some figures and tables are drawn directly in LaTeX. External artwork and table inputs live alongside the entry point. The paper’s provenance record identifies the imported revision. Keep the archived version and its checksum intact while drafting.

## Earlier papers

Register an existing work in its own series using the same ID rules as a new proposal. Record its short name in `name`, the path relative to its folder in `document`, and other series in `also_in`. Add `paper_id` to the source entry only when that repository supplies a catalogue paper. For background programmes, use `studies` to identify the papers drawing on them. Reference this ID wherever the work appears.

Store the source repository, commit, path and checksums in an `original_document` input in `provenance.json`. Use `local_path` for the copy and `sha256` for its local digest. Keep the source digest in `source_sha256`. BED uses its existing `prior_manuscript` inputs or the unified candidate manifest. The checker verifies local copies offline. Intake accepts manuscript files through `--source`.

## Adding a study

1. Apply the [preprint verification rule](../PUBLICATION_GUIDE.md#preprint-verification) to the catalogue and registry. Give the study one home in its series. Write the question, finite example, closest comparator, failure case and a criterion for a separate paper. Initialize [provenance](../templates/provenance.json) and [human review](../templates/review/human.md).
2. Add its ID, title, relative paths, current status, human review status and companion repository names to the registry and update the two catalogues. Add companion pins in both directions. List each source as `related_work` in the study's inputs, with `repo`, `commit` and `path`.
3. Use one `proposal` input with its repository-relative path and SHA-256. GSE uses [Foundations](../../programme/Foundations.md) and the six original BED records keep the [original proposal](../../programme/archive/original-bed/Research_Programme.tex). For a new standalone proposal use its own `paper/proposal.md` and add `local_path` relative to the study folder. Pin the reviewed bytes with LF line endings. Reconcile affected briefs before updating any hashes.
4. Preview intake and run the checker. For actual planning, follow the [workspace guide](../PUBLICATION_GUIDE.md#prepare-a-workspace). Supply manuscript and data files explicitly. The current BED-002 metadata selects the unified question while preserving the earlier candidate and its review.

## Printable research plan

Install ReportLab 4 to rebuild the nine-page overview with `python contributing/tools/build_proposal.py`. It reads the registry and writes [the programme PDF](../../programme/Scientific_Evidence.pdf). Page 7 introduces the DAG-Cert follow-ups. Pages 8 and 9 list the papers, verification status, authorship and target venues. The [original BED proposal](../../programme/archive/original-bed/Research_Programme.pdf) has a separate [LaTeX build](../../programme/archive/original-bed/README.md).
