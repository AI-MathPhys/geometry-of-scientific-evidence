# GSE-IDN-003 · Causal-TIN

**Authorship** · Aurélien Pélissier (proposal). The paper byline is open.

**Target venue** · [International Conference on Machine Learning (ICML)](https://icml.cc/) (proposed conference). The proposed analysis links what a masked decoder learns to the assumptions needed to interpret token dependencies causally. The distinction between information leakage and identifiable structure matters across model families.

**Alternative** · [Journal of Causal Inference](https://www.degruyterbrill.com/journal/key/jci/html). Choose the causal inference journal if the identification conditions and counterexamples stand independently of decoder architecture.

**Verification** · Unverified

[**Read the proposal**](paper/proposal.md) · [IDN series](../) · [All papers](../../) · [Source document](https://github.com/AI-MathPhys/causal-tin/blob/d79b511c79b29cab9504f61cf357b72e94c20f39/docs/RESEARCH_PROPOSAL.md) · [Project](https://github.com/AI-MathPhys/causal-tin/tree/d79b511c79b29cab9504f61cf357b72e94c20f39)

## Identifiable Sample-Specific Token Interaction Networks: Separating Self-Leakage, Markov Blankets, and Interventional Graphs in Masked Decoders

**Research proposal** · What can a masked prediction identify about an interaction graph?

Causal-TIN motivates the distinction between a fitted dependency and a response to an intervention. The proposed intervention-menu study asks what additional observations would resolve that distinction.

## Connection to the programme

Compare recovery of a conditional dependency with recovery of an intervention response in a declared model family. Include a case where the observations cannot identify the direction of an effect.

Related studies · [GSE-IDN-001](../IDN-001-intervention-menus/)

## Version and credit

The repository contains a research proposal. Its text is reproduced here with whitespace normalized. The programme ID follows the work across revisions. Cite the copy you use with its original authorship and publication details.

[Source revision and checksums](provenance.json) · [Review for the next revision](review/human.md)
