# Manuscript and review templates

[Contributing](../README.md) · [Programme](../../programme/) · [Publication guide](../PUBLICATION_GUIDE.md) · [One-page LaTeX preview](preview.pdf)

The indexed studies already have their own brief, provenance and human review form. Complete those in place. Keep the original research plan and previous versions intact.

| File | Use |
| --- | --- |
| [Provenance](provenance.json) | Record pinned inputs, model contributions, human roles, checks and release evidence for each version. Unknown fields start empty. |
| [LaTeX example](paper/main.tex) · [Record](paper/record.tex) · [Disclosure](paper/disclosure.tex) | Adapt the statement to the actual work. Retain the detailed table with the paper or in the companion archive. |
| [Scientific review](review/report.md) · [Responses](review/responses.md) | Summarize automated assessments, then log each objection and recheck. |
| [Human review](review/human.md) | Obtain the reviewer's decision for the exact manuscript. The forms under `papers/` add study-specific questions. |
| [Verification](verification/README.md) | Map claims to evidence, commands and limitations. |
| [Version history](version.md) · [Citation](CITATION.cff.example) | Add the release to the paper README and create its citation after confirming the actual authors and public identifier. |

## Model contributions

Use a model key for each distinct model version and harness. Record each substantive contribution with the same key wherever it recurs. The example below illustrates two contributions to a single component. Example identifiers refer to no real run.

```json
{
  "models": [
    {"key": "m1", "configured_id": "gemini-4-neon", "reported_version": null, "harness": "agy"},
    {"key": "m2", "configured_id": "gpt-6.3-astra", "reported_version": null, "harness": "codex"}
  ],
  "contributions": [
    {"component": "preparation", "model": "m1", "task": "Initial methods draft", "evidence": ["D1"]},
    {"component": "preparation", "model": "m2", "task": "Methods revision", "evidence": ["D2"]}
  ]
}
```

Use components such as `investigation`, `study_design`, `implementation`, `analysis`, `preparation`, `scientific_review` and `formalization`. Link evidence IDs to the reviewed artifact or report. Keep confidential inputs and raw provider transcripts out of the public archive. Record the original authors' and reviewers' contributions separately.

## Rendering the example

Run `pdflatex -no-shell-escape -halt-on-error main.tex` twice from `contributing/templates/paper/`. The example shows an anonymous candidate with human review pending. It contains no results, authorship assignment or approval. The final human byline and named acknowledgments belong in the appropriate non-anonymous version.

The orchestrator's ML renderer supplies its own AI use heading. Provide the paragraph through `publication.ai_use` in `project.json`. Avoid adding a duplicate heading or editing a frozen snapshot. See the [publication settings](../PUBLICATION_GUIDE.md#byline-and-ai-use).
