# Three questions from the extended DAG-Cert manuscript

[Programme](../../../README.md) · [BED-001](../../../papers/BED-experimental-design/BED-001-dag-cert/) · [Compare all 146 results](results.csv) · [Reproduction script](../../../contributing/tools/verify_dag_review.py)

DAG-Cert asks when a first decision can be justified while the best outcome remains uncertain. The extended paper leaves three distinct research questions. Start with the question whose assumptions fit the application.

| Question | Prior results in the extended paper | New proposal and first test |
| --- | --- | --- |
| What evidence is worth buying? | [D.2–D.11](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=48), [N.1–N.16](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=175), Table 78 | [BED-007 · When to Reveal and When to Measure](../../../papers/BED-experimental-design/BED-007-reveal-or-measure/paper/proposal.md) derives a candidate high-confidence cost for sampling hidden subsets with noisy probes. Test the joint optimum against finite policies. |
| Which answers can the instrument support? | [E.4–E.6](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=64), [F.23–F.30](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=90), [P.1–P.10](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=222) | [GSE-IDN-008 · Which Decisions Survive Unobservable Mechanisms?](../../../papers/IDN-identifiability/IDN-008-unobservable-mechanisms/paper/proposal.md) asks when a robust action can be certified from finite samples. Test a boundary where almost all runs must abstain. |
| What is risk computation worth? | [E.1](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=61), [P.11–P.19](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf#page=233), Table 82 | [BED-008 · When Is a Tighter Risk Bound Worth Computing?](../../../papers/BED-experimental-design/BED-008-risk-computation/paper/proposal.md) studies how many grouped comparisons can decide a stopping test. Measure the price of refinement on new search problems. |

Each proposal has a different guarantee. BED-007 requires a correct decision with high probability for every placement and optimizes expected cost in a specified base world. GSE-IDN-008 allows abstention and asks when a uniformly safe rule can return. BED-008 controls posterior risk assuming a specified model. A direct comparison should first align those guarantees.

## Which version contains the mathematics?

* The [257-page preprint, Zenodo v1](https://zenodo.org/records/24672266) and the PDF in the [v2.0.2 software deposit](https://zenodo.org/records/24672858) match the [local PDF](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/main.pdf) byte for byte. Their SHA-256 is `f9d9cf58191f6d47209739336886746569d2d39c7f35035c40d86fc134b04c79`. All page and result numbers in the proposals refer to this edition.
* For reproducibility the new studies pin [DAG-Cert v2.0.2](https://github.com/AI-MathPhys/dag-cert/tree/25f9f81a8f91afaf1b1f9d3d7408ea4e803d6407). BED-001 retains its [previous source revision](https://github.com/AI-MathPhys/dag-cert/tree/4ad9933337e2e5cfbd36c0c409bff8edc76a751b). Its [editable LaTeX](../../../papers/BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex) provides the source links in the proposals.
* The [80-page arXiv v1](https://arxiv.org/abs/2612.02877v1) is the shorter presentation. BED-001’s programme verification label applies to its linked preprint. The new studies are **Unverified**.

The [concordance](results.csv) counts theorem, lemma, proposition, corollary and counterexample environments in source order. Of 146 extended results, 19 match after removing labels and normalizing whitespace, four retain their label with edited text, D.7 is relabeled and edited as C.7, and B.11 is narrowed to the progress result B.3. This accounts for all 25 numbered results in arXiv v1. Another 121 have no separate numbered match. Some may survive in surrounding text or proofs. Every result in the extended deposit is prior work regardless of the shorter paper’s organization.

The [archived Lean index](https://github.com/AI-MathPhys/dag-cert/blob/25f9f81a8f91afaf1b1f9d3d7408ea4e803d6407/lean/RESULTS_INDEX.md) reports 141 entries as proved and five as partial, namely C.9, E.4, P.7, P.14 and P.18. Read the scope column of the original index before relying on a formalization. This comparison reads its labels without rebuilding the proofs. No status carries over to a new conjecture, experiment or implementation.

## What the archived tables tell us

The [results folder](https://github.com/AI-MathPhys/dag-cert/tree/25f9f81a8f91afaf1b1f9d3d7408ea4e803d6407/results/bayesian_ucd_v1) contains the five CSV files used here. Each file is checked against its own manifest before aggregation.

| Experiment | Rows | Main comparison and limitation |
| --- | ---: | --- |
| v26 | 36,000 | Across 18 tiny catalogues, joint cost improves the mean cost ratio over discovery first. The state-based benchmark differs from the marginal relaxation in D.10. |
| v28 | 18,795 | Under exact opposing stopping, opposing-mixture acquisition completed 87.35% versus 66.17% for best leaf and required more mean runtime. Keep acquisition as a control in a cost study. |
| v34 intrinsic | 10,880 | Under a common local radius the contrast guard completed 282/320 against 250/320. Query choice and validity after subspace selection are separate issues. |
| v36 campaigns | 2,900 | Four and six individual policies had identical search costs in each of 500 matched pairs. The reported probabilities sometimes changed. |
| v36 cells | 3,000 | Isolated-cell improvements can be large. Use campaigns to measure savings and include integration time. |

The 71,575 rows include multiple methods, matched runs and individual cells. They are not independent experimental replications. The calculations aggregate existing results without executing the experiment code.

## Reproduce the comparison

Create a separate directory called `dag-inputs` outside the repository and save the following four versioned files using the names in the first column. The repository ZIP includes the tables used above. The standalone dataset and experimental-results ZIPs are unnecessary for this comparison.

| Local name | Source |
| --- | --- |
| `v2.zip` | [Zenodo code archive](https://zenodo.org/api/records/24672858/files/AI-MathPhys-dag-cert-v2.0.2.zip/content) |
| `zenodo.pdf` | [Zenodo extended preprint](https://zenodo.org/api/records/24672266/files/Certify_the_Decision_Not_the_Outcome_Preprint.pdf/content) |
| `arxivsrc.tar.gz` | [arXiv v1 source](https://arxiv.org/src/2612.02877v1) |
| `arxiv.pdf` | [arXiv v1 PDF](https://arxiv.org/pdf/2612.02877v1) |

From the GSE root, use Python 3.10 or later with assertions enabled. Install `pypdf` for PDF page checks. Without it the comparison checks source and tables only.

```sh
python contributing/tools/verify_dag_review.py ../dag-inputs
git diff --no-index -- programme/research-notes/dag-cert/results.csv ../dag-inputs/DAG-Cert-146-results.csv
python contributing/tools/check_programme.py
```

The first command writes only the CSV in the input directory. The second should produce no differences. The final command runs the local examples without downloading anything. The suggested treatment of each result is an editorial assessment. It does not establish novelty.
