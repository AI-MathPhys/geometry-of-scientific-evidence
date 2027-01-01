# Matched review on CIFAR-100N

This evaluation asks whether optimizing a binary question improves worst-class error once a competing policy can refit its routing and decision rules. The human signal is a previously recorded noisy label. The study simulates a binary observation of that label. It does not measure how people answer new prompts.

## Reproduction

The registered command is the active Python interpreter followed by `-I -B calibration/runner.py`. The controller appends the input and output JSON paths. Place `protocol.json` next to the runner and `study-data.json` in the working directory. The archived study table has SHA-256 `95f8f980e24424c41ef9901f904ed1acde3ff245418da1579557ac846d9838e7`. The runner checks that digest on every invocation. The development environment uses NumPy 2.4.3 and SciPy 1.17.1.

## Sampling and controls

The table contains 49,000 deduplicated image records from 20 known superclasses with five fine labels each. The archived split has 245 development and 245 evaluation rows per fine label. The prediction is frozen zero-shot CLIP restricted to the known superclass. A sixth value of the human label marks answers outside that group.

Each job pairs every method on the same images. Besides the original and reverse split, the protocol includes two deterministic half splits stratified by fine label. These reuse images and the archive has informed earlier analyses. The split-level contrasts describe sensitivity only. No inference about independent replication or equivalence is warranted.

## Optimization and evaluation

Each group uses all 31 nontrivial masks up to complementation. The outside label always maps to zero. At either the quarter or half budget, each mask receives a fresh linear program over review probabilities and randomized decoder masses. The program minimizes worst-class error under the budget and a development macro-error cap one percentage point above the raw classifier.

Full refit restricts the mask to those attaining the best full-access minimax value. Near refit expands that set by one percentage point. Separate refit takes the full-optimal masks that best mix independently optimized free and paid decoders at the stated uniform budget. All three then refit both decoders and the routing rule without those standalone restrictions. Uniform optimizes across all masks with constant routing. Raw spends nothing. A fixed variable order, HiGHS dual simplex and a tie tolerance of 1e-7 determine the LP solutions. Tied choices prefer the separate, full and near sets in that order, then the smallest mask. Degenerate optimal decoders can differ across solver versions and variable orderings.

At evaluation, the deployment rule scales down routing if over budget or mixes in unconditional review if under budget. It uses only the unlabeled prediction frequencies. Unobserved decision rows and zero-mass branches default to the raw prediction. Randomized decisions are averaged analytically. The report gives each group equal weight and separately counts held-out macro-error breaches, even when the worst-class estimate improves.

The primary contrast requires over one percentage point of improvement against full refit at half review. All other comparisons are descriptive. Failure to clear the margin does not establish equivalence. The test covers deterministic question masks and randomized routing and decoding. It does not cover general randomized question lotteries or validate a worst-case theorem.
