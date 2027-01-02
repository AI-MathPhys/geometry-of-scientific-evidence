# Original BED research programme

[Programme home](../../../README.md) · [BED series](../../../papers/BED-experimental-design/) · [Wider framework](../../Foundations.md) · [Read the 13-page proposal](Research_Programme.pdf) · [LaTeX source](Research_Programme.tex) · [Bibliography](proposal.bib) · [Joint evaluation](../../../papers/BED-experimental-design/Evaluation.md)

Aurélien Pélissier's *Bayesian Experimental Design for Scientific Decisions* is the original six-paper plan. Its status statements describe the research at the time of drafting. The [BED paper index](../../../papers/BED-experimental-design/) tracks subsequent work.

| Pages | Contents | Source |
| --- | --- | --- |
| [1–3](Research_Programme.pdf#page=1) | Motivation, related work and decisive comparisons | [Opening](Research_Programme.tex#L60-L189) |
| [4](Research_Programme.pdf#page=4) | Research order, regret and stopping | [Framework](Research_Programme.tex#L191-L232) |
| [5–10](Research_Programme.pdf#page=5) | One study per page, in paper order | [Six proposals](Research_Programme.tex#L234-L379) |
| [11](Research_Programme.pdf#page=11) | Shared evaluation and order of work | [Protocol](Research_Programme.tex#L381-L419) |
| [12–13](Research_Programme.pdf#page=12) | References | [BibTeX](proposal.bib) |

## Source and build

`Research_Programme.tex` preserves the supplied text exactly. It matches `main.tex` in the [original source project at 8370252](https://github.com/Aurelien-Pelissier/bayesian-experimental-design-pillars-latex/tree/83702526066a50d41b8ef80ef87b377bd037a79b). The PDF, eight [figure sources](Figures/), bibliography and local TeX dependencies come from that revision. The [overview image](programme.png) reproduces Figure 2 on page 4. The conference style belongs to the proposal and leaves the publication venues open.

Rebuild a separate copy from the repository root with TeX Live, BibTeX and latexmk.

```sh
cd programme/archive/original-bed
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build Research_Programme.tex
```

The source SHA-256 is `32511a33ccf178e8356fd7af1d2ac196dda5ce6bddbf50e5f0aba2c0898d9578`. Keep the original proposal intact and record new decisions in the paper folders.
