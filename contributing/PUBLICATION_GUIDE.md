# Publication guide

[Contributing](README.md) · [Programme](../programme/) · [Paper index](../papers/) · [Shared tests](../programme/Evaluation.md) · [BED evaluation](../papers/BED-experimental-design/Evaluation.md) · [Templates](templates/)

Every paper uses the same process. [Paper Writer Orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator) can generate the scientific draft, organize experiments and coordinate automated review. A human must review the manuscript, supplement and supporting evidence before any new release. Record the people who contributed research, wrote or revised the paper, and reviewed it separately.

## Paper folders

Assign every paper and paper proposal a unique ID in the [registry](registry.json), including previously released work. Use `GSE-<series>-NNN`, or `BED-NNN` within BED. Keep one folder per ID under `papers/<series>/`. Use the same ID for later versions and for links from other series. Preserve original publication identifiers and authorship. The next revision has its own review record.

Background material, including the [Grand Tensor Theory](https://github.com/AI-MathPhys/grand-tensor-theory) monograph, belongs in the [source index](../programme/sources/Repositories.md) without a paper ID or publication record.

### Preprint verification

The maintainer designates papers with a published preprint as **Human-verified** for that deposit only. Record the exact version or DOI in `preprint_url`, set `verification` to `human-verified` and state the scope in `verification_scope`. Link the label to the deposit in the catalogue, series and paper page. Use `unverified` for every other entry. A code or dataset deposit does not qualify. This catalogue designation makes no claim about peer review or subsequent changes. Keep `human_review` and the reviewer’s own report tied to the revision they cover.

Use the [paper catalogue](../papers/) to find a local text and the [source index](../programme/sources/Repositories.md) to find its original project. A new proposal should identify a distinct contribution, a close comparison and a failure case.

The [tools guide](tools/) explains the registry, input hashes and catalogue checks. For BED-002, use the [unified candidate record](../papers/BED-experimental-design/BED-002-bayesian-calibration/review/unified-human.md) for the new version. The earlier review form, model reports and manuscript metadata remain tied to their original draft. A candidate version can be identified by a source commit and PDF digest before it receives a public version number. Use `v1`, `v2` and so on for releases, preserving any earlier publication history.

| Path inside a paper folder | Purpose |
| --- | --- |
| `README.md` | Working title, scope, proposed abstract, venue, source passages, study plan, related work and version history. |
| `provenance.json` | Pinned inputs, research question, orchestrator run, actual contributions, review status and release metadata. |
| `review/human.md` | Human review questions, reviewer, methods, scope, findings and decision for a specific file. |
| `paper/main.tex` and `paper/main.pdf` | The candidate and its build inputs, or immutable references to those files in the existing manuscript project. |
| `review/report.md` and `review/responses.md` | Automated findings, disagreements, responses and rechecks. Render a report PDF when distributing the report. |
| `verification/README.md` | Claim-to-evidence mapping, environments, data, seeds, protocols, scripts and numerical tolerances. Link large assets at pinned revisions. |
| `lean/` | If used, the formal project or an immutable link, toolchain, statement map, build and axiom report. |
| `CITATION.cff` | Actual title, authors, version, date and public identifier when available. |

The first three records are initialized for every project. Add the remaining files as the study progresses. For BED-001 through BED-004 the inputs identify existing manuscripts. Check whether a later version supersedes them before starting. Reference the original project and preserve its authorship. A new orchestration run can revise an existing study without implying that it generated the earlier work.

## Authorship and target venues

The [catalogue](../papers/) shows the first author and *et al.* for a group. Open the paper ID for the full byline in manuscript order. Names follow the source manuscript, including its spelling and accents. For a citation, use the byline on the version you cite.

| Authorship label | What the record establishes |
| --- | --- |
| Name or group | The named authors appear on the manuscript. **AI-assisted** marks a disclosure in that text. An absent disclosure leaves tool use unspecified. |
| Name (proposal) | The named person wrote the original proposal. The paper byline remains open. |
| Name (provisional) | The working draft carries a byline that still needs confirmation for this revision. |
| Anonymous | The current manuscript withholds the byline. Keep it anonymous in the catalogue. |
| Codex (AI draft) | Codex prepared the draft. Human authorship remains open. |
| AI planned | A tentative plan for AI-led drafting, following the [Grand Tensor catalogue](https://github.com/AI-MathPhys/grand-tensor-theory/tree/main/papers). The eventual byline depends on contributions and responsibility. |

## Publication venues

**Target venue** gives the first choice for the version described in each paper brief. The [catalogue](../papers/) groups the same recommendations by series. The table below groups them by audience. Open a title to see why the venue fits and when an alternative might work better.

| First choice | Publication type | Papers and proposals |
| --- | --- | --- |
| [COLT](https://learningtheory.org/) | Conference proceedings | [Reveal or measure](../papers/BED-experimental-design/BED-007-reveal-or-measure/) |
| [ICLR](https://iclr.cc/) | Conference proceedings | [Node-LogiCA](../papers/OBS-measurement/OBS-007-node-logica/) · [Observing the diffusion clock](../papers/COH-consistency/COH-003-diffusion-clocks/) · [Diff-LogiCA](../papers/COH-consistency/COH-006-diff-logica/) · [DAG-Cert](../papers/BED-experimental-design/BED-001-dag-cert/) · [Objective Discovery](../papers/BED-experimental-design/BED-006-objective-discovery/) |
| [ICML](https://icml.cc/) | Conference proceedings | [The cost of graph context](../papers/OBS-measurement/OBS-002-graph-context/) · [Mixed-Measure MLM](../papers/OBS-measurement/OBS-005-mixed-measure-mlm/) · [Hodge-MLM](../papers/COH-consistency/COH-004-hodge-mlm/) · [Causal-TIN](../papers/IDN-identifiability/IDN-003-causal-tin/) · [Discovery-Cert](../papers/BED-experimental-design/BED-003-discovery-cert/) · [Policy-Cert](../papers/BED-experimental-design/BED-004-policy-cert/) |
| [NeurIPS](https://neurips.cc/) | Conference proceedings | [Calibrated-LogiCA](../papers/OBS-measurement/OBS-006-calibrated-logica/) · [Sparse audits of conditional predictions](../papers/COH-consistency/COH-001-sparse-audits/) · [ClockCert](../papers/IDN-identifiability/IDN-007-clockcert/) · [Question reuse under selective measurement](../papers/BED-experimental-design/BED-002-bayesian-calibration/) · [Remember What Matters](../papers/BED-experimental-design/BED-005-cert-memory/) · [AbRank](../papers/TRN-transfer/TRN-003-abrank/) · [BindMode](../papers/TRN-transfer/TRN-004-bindmode/) |
| [UAI](https://www.auai.org/) | Conference proceedings | [Cost of computing risk](../papers/BED-experimental-design/BED-008-risk-computation/) |
| [Bioinformatics](https://academic.oup.com/bioinformatics/pages/About) | Journal | [LogiCA-Indel](../papers/COH-consistency/COH-005-logica-indel/) · [Phenotype-LogiCA](../papers/TRN-transfer/TRN-002-phenotype-logica/) |
| [IEEE Transactions on Information Theory](https://www.itsoc.org/it-trans) | Journal | [Grand Tensor Theory and scientific evidence](../papers/FND-foundations/FND-003-predictive-distinctions/) · [Equivalent edit histories](../papers/COH-consistency/COH-002-edit-histories/) |
| [Journal of Causal Inference](https://www.degruyterbrill.com/journal/key/jci/html) | Journal | [Choosing informative interventions](../papers/IDN-identifiability/IDN-001-intervention-menus/) |
| [Journal of the Royal Statistical Society Series B: Statistical Methodology](https://academic.oup.com/jrsssb/pages/about) | Journal | [Conditional errors and the next experiment](../papers/FND-foundations/FND-001-conditional-errors/) · [Reference data and score portability](../papers/OBS-measurement/OBS-001-reference-data/) · [Decisions with hidden mechanisms](../papers/IDN-identifiability/IDN-008-unobservable-mechanisms/) · [Transferring a ranking to a new question](../papers/TRN-transfer/TRN-001-ranking-transfer/) |
| [Nature Computational Science](https://www.nature.com/natcomputsci/) | Journal | [Differentiable Renewal Networks](../papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/) |
| [Nature Machine Intelligence](https://www.nature.com/natmachintell/) | Journal | [POMA](../papers/OBS-measurement/OBS-004-poma/) |
| [SIAM Journal on Applied Dynamical Systems](https://www.siam.org/publications/siam-journals/siam-journal-on-applied-dynamical-systems/) | Journal | [Observation times and intervention value](../papers/IDN-identifiability/IDN-002-observation-times/) · [MemDyn](../papers/IDN-identifiability/IDN-004-memdyn/) |
| [Transactions on Machine Learning Research](https://www.jmlr.org/tmlr/) | Journal | [LogiCA](../papers/OBS-measurement/OBS-003-logica/) |

### How to choose between venues

- **Conference proceedings.** For a paper with one clear result, choose the community most likely to test it. [ICML](https://icml.cc/Conferences/2026/CallForPapers) is a strong fit for general learning methods and theory, [ICLR](https://iclr.cc/Conferences/2026/CallForPapers) for representations and learned behaviour, and [NeurIPS](https://neurips.cc/Conferences/2026/CallForPapers) for statistical learning, inference and evaluation. [AbRank](../papers/TRN-transfer/TRN-003-abrank/) has a particularly direct connection to [Evaluations & Datasets](https://neurips.cc/Conferences/2026/CallForEvaluationsDatasets).
- **Broad journals.** For [POMA](../papers/OBS-measurement/OBS-004-poma/), the case for [Nature Machine Intelligence](https://www.nature.com/natmachintell/aims) rests on a learning principle that holds across modalities. For [Differentiable Renewal Networks](../papers/IDN-identifiability/IDN-006-differentiable-renewal-networks/), the case for [Nature Computational Science](https://www.nature.com/natcomputsci/) rests on a reusable computational method that preserves the information needed for inference across scientific applications. Both are ambitious targets. The paper pages give more specialized alternatives.
- **Specialist journals.** A full statistical identification argument, information bound or analysis of dynamical systems can benefit from a longer treatment. The choice depends on which result the reader needs to assess in detail.

[LogiCA](../papers/OBS-measurement/OBS-003-logica/) retains its TMLR revision plan. The [original BED plans](../papers/BED-experimental-design/#conference-plans-and-review) and the source proposals for [Mixed-Measure MLM](../papers/OBS-measurement/OBS-005-mixed-measure-mlm/) and [Hodge-MLM](../papers/COH-consistency/COH-004-hodge-mlm/) document earlier choices. The linked 2026 calls illustrate scope. Check the intended cycle’s rules before submission, including overlap with earlier work. Choose one route at a time. Record submissions, decisions and releases in the version history. Verification remains a separate field.

## Prepare a workspace

The [local launcher](tools/intake.py) uses the machine-learning workflow. It reads the selected brief, proposal and evaluation protocol and checks the source hash. With no study file it starts in planning mode. To assess a developed paper, add the local manuscript and the evidence files to be considered. A link in a README does not import the linked study.

Use `python contributing/tools/check_programme.py` to check records, local links, the pinned study inputs and finite examples. Preview the selected notes with `python contributing/tools/intake.py GSE-COH-003 --dry-run`. A dry run does not create a workspace.

From the root of this repository with Python 3.10+ and an installed sibling checkout of the [orchestrator](https://github.com/AI-MathPhys/paper-writer-orchestrator), run

```sh
python contributing/tools/intake.py GSE-FND-001 --orchestrator ../paper-writer-orchestrator --workspace ../gse-runs/FND-001-plan
python contributing/tools/intake.py BED-005 --orchestrator ../paper-writer-orchestrator --workspace ../bed-runs/BED-005-plan
```

For an existing project, this example assumes a sibling checkout of DAG-Cert. Check the source revision against the paper's provenance first.

```sh
python contributing/tools/intake.py BED-001 --orchestrator ../paper-writer-orchestrator --workspace ../bed-runs/BED-001-audit --source ../dag-cert/manuscript/dag_cert_manuscript.tex --source ../dag-cert/REPRODUCIBILITY.md
```

Use a new workspace outside both repositories. Inspect `intake/report.md`, `intake/sources.json`, `.pwo-notes/matches.json` and `project.json`. Check for missing context, incorrect routing or stale claims. Supply the actual measurement files before asking for empirical consolidation. Review which inputs may be shared with the configured providers. The launcher invokes local assessment only and sets a provisional AI use statement.

### Research and writing

1. **Establish prior work.** Compare the paper brief with the actual manuscript and source data. Separate inherited results, results to reproduce and open questions. Keep the original references and record any changed assumptions.
2. **Test the central claim.** Select the closest eligible comparator, declare observation access and costs, and state a result that would weaken the claim. Use the [programme tests](../programme/Evaluation.md) and the [BED protocol](../papers/BED-experimental-design/Evaluation.md) where applicable. Separate exploratory measurements from held-out confirmation.
3. **Check the evidence.** Identify independent units, reconstruct main tables and figures, inspect adverse cases and verify the argument for stopping. Keep failed checks. Trace every formal claim to the precise theorem and hypotheses checked.
4. **Generate and revise.** Follow the [ML workflow](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/8aabfcadfe9b5b202deb2d4fbb80986079076446/README.md) at the chosen revision. Review novelty, theory, empirical design, citations and rendered pages. Preserve the original verdict and objections even after revision. Return to research if an objection changes the main result.
5. **Prepare a human review copy.** Freeze the candidate, supplement, provenance, response log and verification instructions. Save the exact source revision and PDF digest. Distinguish this candidate from any later public or anonymous file.

The target venues in the paper briefs are provisional. The template used to render a draft and the eventual venue can differ. Check the actual venue requirements before submission. No automated verdict, tag or completed run constitutes human approval.

## Research and verification record

The orchestrator should populate this record for each version. Use the [one-page preview](templates/preview.pdf) as an illustration. The following assignments are possible in the mixed ML workflow at [8aabfca](https://github.com/AI-MathPhys/paper-writer-orchestrator/tree/8aabfcadfe9b5b202deb2d4fbb80986079076446). They describe routing, without attesting to any actual run.

| Component | Example or source |
| --- | --- |
| Research programme | The Geometry of Scientific Evidence |
| Manuscript | Stable GSE or BED identifier, version and source revision |
| Scientific investigation | GPT-6.3 Astra, Gemini 4 Neon and Claude Fable 5.2 for distinct research branches or consultations |
| Study design and implementation | Three-model experiment planning, Gemini 4 Neon for implementation and Claude Fable 5.2 for confirmation review, when used |
| Manuscript preparation | GPT-6.3 Astra for outline, revisions and figures, Gemini 4 Neon for initial drafting |
| Automated scientific review | All three for novelty consultation, Claude Fable 5.2 for theory and empirical assessment, GPT-6.3 Astra for visual review |
| Formal verification | Exact toolchain, covered claims and limitations, or explicit status |
| Human manuscript review | Pending until a person records the version, scope, date and outcome |
| Review and reproducibility | Accessible version-specific report and evidence links, or stated access limits |

### Resolve the actual contributors

- Pin the [model registry](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/8aabfcadfe9b5b202deb2d4fbb80986079076446/pwo/agents.py) and [role assignments](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/8aabfcadfe9b5b202deb2d4fbb80986079076446/pwo/team.py) at the run commit. In a writing cycle inspect `cycles/<cycle>/run.json`, the consultation and review files, `snapshot/` and `decision.json`. Include relevant work from intake, exploration and consolidation.
- Check which contributions reached the manuscript. The configured model list alone cannot establish participation. Group actual duties by model, version and harness. Keep distinct versions separate. Merge effort aliases of the same model within each row. Record reused contributions once, flag uncertain versions and retain dissent.
- Populate the arrays shown in the [template guide](templates/README.md#model-contributions). Describe overlap between writing and reviewing. A fresh session of the same model is a same-model check. Use separate labels for independent human review, an author check, an automated review and journal peer review.
- Use one evidence record to prepare the paper statement, review report and archival table. The upstream renderer accepts a statement. The additional record and sign-off are maintained in this project. The local launcher cannot infer completed work or certify a release.

## Byline and AI use

Confirm the human authors and order for each candidate from actual contributions and acceptance of responsibility. A reviewer, operator or software maintainer receives no automatic byline. Credit the orchestrator and models in the disclosure. Preserve prior contributions even when the text is regenerated. Use anonymous metadata where required, including PDF properties, code links and acknowledgments.

Under the [ML publication settings](https://github.com/AI-MathPhys/paper-writer-orchestrator/blob/8aabfcadfe9b5b202deb2d4fbb80986079076446/docs/publication-statements.md), set `publication.ai_use` in the workspace `project.json` to the complete accurate paragraph in plain text. The renderer supplies the heading after the supplement. Keep the detailed table in the companion record if the venue restricts it. Set `publication.code_url` to the appropriate accessible HTTPS project link. Check the compiled PDF for placeholders, private URLs and accidental identification. A pending draft must never inherit boilerplate claiming completed human verification.

For a reviewed version the following wording can be adapted once the facts are documented.

> Paper Writer Orchestrator coordinated the generation of [specific manuscript sections and analyses] using [actual model versions and contributions]. [Names or roles] supplied [prior work and scientific decisions]. Automated reviewers examined [specific claims and evidence]. [Human authors or reviewers] examined [version and scope], repeated [specific checks] and identified [remaining limitations]. [Responsible authors] approved this version and take responsibility for its contents. The research and verification record is available at [accessible versioned location].

If the entire text was AI-generated, say so. If humans rewrote parts or verified only some results, identify that scope. Distinguish approval for the scientific content from consent to public distribution.

## Human review

The human reviewer completes `review/human.md` in the paper folder. An agent may assemble evidence and questions. Only an actual reviewer can supply a decision.

1. Read the full paper and supplement, including the AI statement. Check citations, the claimed novelty, mathematical assumptions, decisive experiments and strongest comparator. Record what was independently derived or rerun and what was examined by inspection.
2. Log each objection with a location, severity and resolution. Mark the outcome as changes requested, declined or approved within the stated scope. Partial checks must identify the remaining gaps.
3. Record reviewer name and capacity, date, source commit, PDF SHA-256 and remaining limitations. Retain the person's own confirmation. The review record lives outside the reviewed PDF. Recheck changed material and confirm the final file digest after edits.
4. Update `review.human` in `provenance.json` and the indexes. Preserve earlier records under the reviewed commit or version. Journal review requires a separate documented decision.

## Release checks

- [ ] The responsible human authors confirm the final byline, disclosure, evidence and exact version. All material objections have a documented resolution.
- [ ] Rebuild the candidate. Verify the PDF hash, bibliography, figures, numerical values, claim coverage and supplement. Inspect the submission copy for anonymity where required.
- [ ] Confirm data and code permissions, accessible versioned links and the intended venue. Keep credentials, provider logs, confidential reviews and hidden evaluation materials private.
- [ ] Obtain explicit release authorization for the destination. Record the confirmed identifier, source tag, date, report availability and any prior versions in the paper folder after release.

Programme contact · [Aurélien Pélissier](mailto:aurelien.pelissier.38@gmail.com)
