# Contributing to the research programme

[Home](../README.md) · [Papers](../papers/) · [Scientific framework](../programme/) · [Publication guide](PUBLICATION_GUIDE.md) · [Tools](tools/) · [Templates](templates/) · [Registry](registry.json)

Start with the [paper catalogue](../papers/). Each study has one ID and one working folder, including studies listed under several series. The folder contains the question, source history, available manuscript or proposal, verification notes and human review record.

## Choose a task

| Task | First step |
| --- | --- |
| Edit an existing manuscript | Open its **LaTeX** link in the catalogue. Follow the [build instructions](tools/README.md#editing-a-manuscript) to compile a separate working PDF. |
| Propose a study | Choose its [research series](../papers/README.md#how-the-series-connect), identify the closest comparator and describe a result that could overturn the claim. Follow [adding a study](tools/README.md#adding-a-study). |
| Check an experiment | Read the [shared tests](../programme/Evaluation.md) and the study’s verification notes. Record assumptions, observations, costs and stopping conditions. |
| Check a source or author credit | Find the [source revision](../programme/sources/Repositories.md), then compare it with the study’s `provenance.json` and [authorship record](PUBLICATION_GUIDE.md#authorship-and-target-venues). |
| Review a manuscript | Use the study’s own review record and [human review guidance](PUBLICATION_GUIDE.md#human-review). Identify the exact version and claims checked. |
| Update the catalogue | Edit the [registry](registry.json), series page and paper index together. Check the [venue guide](PUBLICATION_GUIDE.md#publication-venues) and [rebuild the printable programme](tools/README.md#printable-research-plan). |

## Check a change

Run these commands from the repository root with Python 3.10 or later. Both use the standard library.

```sh
python contributing/tools/check_programme.py
python contributing/tools/intake.py GSE-FND-001 --dry-run
```

The first command checks the catalogue, links, recorded file hashes and finite examples. The second previews one study’s inputs without creating a workspace. Replace `GSE-FND-001` with another paper ID to check that study.

To compile a manuscript with pdfLaTeX and BibTeX, or regenerate the overview with ReportLab 4, use the corresponding command below.

```sh
python contributing/tools/build_paper.py GSE-OBS-003
python contributing/tools/build_proposal.py
```

The manuscript build goes to the study’s `paper/build/` directory. Preserve the archived PDF and its checksum. The programme build updates the [shared overview](../programme/Scientific_Evidence.pdf).

## Before release

**Every new manuscript version requires human review before release.** The [preprint label](PUBLICATION_GUIDE.md#preprint-verification) applies only to the linked deposit. Record contributions, proof coverage and review for each revision separately. Use the [release checks](PUBLICATION_GUIDE.md#release-checks) before publication.
