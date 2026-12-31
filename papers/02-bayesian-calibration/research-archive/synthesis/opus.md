# Opus · frontier

[Reconciled allocation](allocation.md) · [Complete panel record](review.json)

## Updated recommendation

The list-game frontier should take the current paper slot. The unique-label classification manuscript should be kept intact as a separate article.

Novelty: F061 gives one sharp constant for every k of at least 2, namely 1/[1-(1-1/k)^(k-1)]. This equals 2 for one bit and 9/5 for three answers. The full penalty comes from committing to the question lottery alone, even when both decoders are redesigned. That is stronger than F008, which concerns separately designed branches. The classification headline is that reuse is free under unique labels, perfect replies and prediction-dependent bits. It is useful, but it rests on a short two-coloring argument, and its branch-floor price depends on a more specialized restriction.

Readiness: classification has a full draft but still needs a charter change, explicit proofs from F062 and F071, and missing protocols for F048 and F049. The frontier has no current draft. However, its headline is now proved by hand, independently reproduced and formally verified over its whole stated scope, and the F005 and F008 texts are recoverable. Formal verification alone does not decide the matter, because F063 on the classification side is also verified. The difference is that F061 covers the frontier's entire headline, while F057, the source of both main classification theorems, is still formally unverified.

Model fit: the charter asks for identical free laws and a factor of two for one bit, which is exactly the frontier model. F005, F008, F058, F061 and F067 share that setting, and the last three use the same question-wise purchase caps.

Evidence: classification fits the recorded data better, but those data mostly show small, unresolved or failed redesign gains. The frontier has no empirical confirmation and must be presented as theory.

A unified paper is still the wrong choice, because it would mix incompatible label, cost and reuse assumptions.

This reverses my earlier choice of lead but keeps the split into two articles. I had already treated F061 as a core result of Companion A, so verification adds certainty and readiness, not new content or empirical support. My first blocker was that the charter must be revised or the paper switched. With the chartered headline now verified in a stronger form, switching is the better resolution.

F061 does not certify F058, F067, F056 or any classification result. The new F055 attempt is unresolved: it neither refutes the result nor removes the three required repairs, and it did not drive the switch.

I would return to classification if the charter were deliberately changed to unique-label classification, or if a literature check found the F061 result already known. Placements below are relative to the frontier article. COMPANION covers the preserved classification article and the later reference-purchase and statistical papers. F066 stays in the supplement, now as a small overlapping-action witness for the frontier.

## Conditions

- Confirm the charter headline as the price of question commitment for every k of at least 2, with factor two at k=2. Remove the Raman and Darcy tests as support, since F037 evaluates no one-bit policy.
- Recover F005 and F008 from commit 8d8dba5 and reconcile their definitions with F061: identical free laws, compulsory completion, x<t<=y, exact full-purchase optimality, and purchase masses capped question by question.
- Map each manuscript claim to the exact verified statement in F061. Label every other theorem by its own status and do not extend F061's verification to it.
- State the limits of F061 beside the theorem. The supremum is not attained, and purchase rates vanish along the sharp family. Full-review slack of at least q_J*y restores the joint minimum. Any fixed positive slack therefore eventually removes the penalty along that family. This threshold is sufficient; its necessity is not proved.
- Before using F058 as a main theorem, determine whether its formalization stalled on a mathematical gap or only on implementation. Write its full proof and describe it as independently reproduced but not formally verified. The paper must stand without it.
- Use F067 only in its corrected form, at joint purchase rate one half and slack at most 0.0001 for the general supremum. Use F056 only after fixing its unused-branch, bit-orientation and informative-domain conventions.
- Complete a literature check on coverage, list decoding, correlation-gap and 1-1/e type bounds before claiming priority.
- Claim no practical saving or prevalence. Say that the recorded studies use unique labels, informative predictions or restricted noisy channels, so they do not test this theorem. Disclose briefly that their redesign gains were small, unresolved or reversed.
- State the unique-label boundary in the main text: under perfect replies and prediction-dependent bits, some optimal question lottery can be reused at no cost. Cite the classification work for it without duplicating its results.
- Archive the classification manuscript, proofs, data records and full negative-result ledger as a separate version, with its remaining blockers listed.

## Initial rationale

In classification with one correct label per state, perfect replies and questions that may depend on the free prediction, some full-review-optimal question lottery loses nothing when answers become scarce, provided both decoders are refitted. The proof is a two-coloring of the two candidate pairs. The same argument covers constant-rate purchase and, with question-wise thinning, any routing rule, any budget and an unchanged mean-error safeguard. Two other commitments are expensive. Inheriting an arbitrary full-review optimum can cost a factor linear in the label count K. Forcing each branch to stay near its own minimax optimum costs, at target one half, at most min{K-1, 1+1/(2 eta)}, where eta is the branch tolerance. The first factor is sharp at zero tolerance for each K of at least 3, and the second is sharp as K grows. The reuse guarantee needs its assumptions: overlapping acceptable actions, one mask fixed across predictions, or noisy replies combined with exact optimality can each break it. Recorded data show small or unresolved gains from redesign beyond refitting. They also show an in-sample premium for exact reuse that one point of slack nearly removes, and budgets that fail on unseen people.

Shared object: at each observation a paid binary decoder is a list of at most two actions. With unique labels, coloring the reply label serves two lists at once. With overlapping acceptable sets, the acceptable endpoints of two lists can be independent bits that one answer cannot carry. This explains why F057 and F063 give free reuse while F066, F058 and F061 give a price. Regimes: F002, F004, F057, F060, F062 and F071 use constant-rate purchase, with F071 also allowing general actions and channels. F055 and F068 charge the worst state under adaptive purchase. F063, F065, F069 and most experiments fix an average budget and measure error. These quantities must not be interchanged. Reuse conventions: the exact conditional lottery, question-wise thinning and redistribution over the support are different restrictions, and F068 shows that the choice can change the answer. Dependencies: F062 and F071 sharpen the two upper factors in current Theorem 2, F060 explains when that penalty vanishes, and F055 tests whether both conclusions survive adaptive purchase. Within Companion A, F005 supports F006, F008, F056, F058, F061 and F067. Corrections, not new results: F069 repairs F059, F068 repairs F064 and F067 repairs the audit of F070. F072 is contained in F058. Three effects must stay separate in the data. Selection changes the question, routing changes who is reviewed, and refitting changes the decoders. Most gains over uniform review come from routing with refitting. F049 is the only record that directly measures the paper's purchase ratios. It finds median exact-reuse premiums of about 1.12 and 1.20, nearly removed by one point of slack, and this partly contrary result is missing from the manuscript. F048 is the closest empirical analogue of the reuse theorem because its questions depend on the prediction. Duplicated evidence: F018, F019 and F047 share one development gap, F021, F022 and F024 share essentially one zero contrast, F025 repeats F012 to F014, and F026, F028, F034 and F036 describe one CIFAR-10H test. None of these is replication.

## Updated allocation

| Record | Destination | Reason |
| --- | --- | --- |
| [F001](../records/F001.json) | COMPANION | Explains a tie in the image experiment and is needed only with those results. |
| [F002](../records/F002.json) | COMPANION | Feasibility test for an inherited lottery under classwise floors belongs to the classification article. |
| [F003](../records/F003.json) | COMPANION | Imperfect-reference program belongs to the reference-purchase topic. Its signal model and proof must be recovered first. |
| [F004](../records/F004.json) | COMPANION | Inherited-optimum example uses unique labels and dominated slack, so it stays with the classification theorems. |
| [F005](../records/F005.json) | MAIN | Foundation of the frontier: a k-answer question acts as a list of at most k actions. Recover the original statement and proof. |
| [F006](../records/F006.json) | SUPPLEMENT | Criterion for when joint and mixed standalone values agree. Useful background for the list game, not a headline. |
| [F007](../records/F007.json) | COMPANION | Purchase floor with a completion requirement and error ceiling is a different objective, suited to the reference-purchase article. |
| [F008](../records/F008.json) | MAIN | Supplies the separate-design bound that F061 strengthens. Present it as the upper-bound step, not a competing headline. |
| [F009](../records/F009.json) | COMPANION | Sequential Gaussian certification with known noise and valid bias bounds is unrelated to one-bit reuse. Reference-purchase topic. |
| [F010](../records/F010.json) | COMPANION | Shows that the wearable contrast reflects decoders and budgets, not question redesign. |
| [F011](../records/F011.json) | COMPANION | Classification ledger: blog test shows no matched advantage. |
| [F012](../records/F012.json) | COMPANION | Classification ledger: air threshold study shows no gain from question choice. |
| [F013](../records/F013.json) | COMPANION | Classification ledger: household gain comes from routing with refitting only. |
| [F014](../records/F014.json) | COMPANION | Classification ledger: phone study uses one threshold throughout, with an uncertain routing gain. |
| [F015](../records/F015.json) | COMPANION | Classification ledger: the multi-channel air result reversed on held-out data and must stay visible. |
| [F016](../records/F016.json) | COMPANION | Classification ledger: hydraulic test ties the refit and breaches the mean-error allowance. |
| [F017](../records/F017.json) | COMPANION | Classification ledger: bike-demand test shows zero gain over refit. |
| [F018](../records/F018.json) | COMPANION | Classification ledger: failed structural diagnostic with a pooled gain near zero. |
| [F019](../records/F019.json) | EXCLUDE | Duplicate of F018 with the same gain and development gap. Cite its failed diagnostic in the F018 row. |
| [F020](../records/F020.json) | COMPANION | Classification ledger: negative mean gain with wide uncertainty. |
| [F021](../records/F021.json) | EXCLUDE | Duplicate of the F024 zero contrast and quarter-budget value on the same archive. Replaced by F024. |
| [F022](../records/F022.json) | COMPANION | Classification ledger: the locked-routing mechanism check reversed by 3.5 points. |
| [F023](../records/F023.json) | COMPANION | Classification ledger: single-room occupancy test shows zero gain over refit. |
| [F024](../records/F024.json) | COMPANION | Classification ledger: representative record for the zero half-budget contrast. |
| [F025](../records/F025.json) | EXCLUDE | Aggregate duplicate of F012 to F014. Fold its fitting protocol into the threshold-study methods. |
| [F026](../records/F026.json) | COMPANION | Frozen CIFAR-10H test is unresolved and belongs with the image evidence. |
| [F027](../records/F027.json) | EXCLUDE | Replay log for an earlier acquisition algorithm, with undefined policies and small mismatches. Not evidence for this question. |
| [F028](../records/F028.json) | COMPANION | Development fits are needed only to interpret F026. |
| [F029](../records/F029.json) | EXCLUDE | Forecast counts lack definitions of rules, truth and design. Recover the protocol before any use. |
| [F030](../records/F030.json) | COMPANION | Numerical values of the purchase floor and imperfect-reference price. Depends on F003 and F007. |
| [F031](../records/F031.json) | SUPPLEMENT | Finite list-game examples, including ties in all workflow cases. Keep the ties visible as evidence against prevalence. |
| [F032](../records/F032.json) | COMPANION | Reference-purchase topic: elaborate policies tie or lose to simple reference purchase. Keep as negative evidence. |
| [F033](../records/F033.json) | COMPANION | Reference-price crossover simulation. It studies certification cost, not question reuse. |
| [F034](../records/F034.json) | COMPANION | Frozen protocol must stay with the F026 test it governs. |
| [F035](../records/F035.json) | COMPANION | Feasibility of noisy binary questions under a completion requirement. Depends on the reference-purchase model. |
| [F036](../records/F036.json) | COMPANION | Numerical replay of F026 and F028; a computation check, not replication. |
| [F037](../records/F037.json) | COMPANION | Raman, workflow and Darcy error-radius failures test certification transfer. No one-bit policy is evaluated. |
| [F038](../records/F038.json) | EXCLUDE | Early blog screen superseded by the fuller F011 analysis of the same archive. |
| [F039](../records/F039.json) | EXCLUDE | Early air screen superseded by F015 and F012. Mention its near-zero result in the F015 row. |
| [F040](../records/F040.json) | EXCLUDE | Early hydraulic screen superseded by F016. It also failed the mean-error guard. |
| [F041](../records/F041.json) | EXCLUDE | Early bike screen superseded by F017. It also failed the mean-error guard. |
| [F042](../records/F042.json) | COMPANION | Classification ledger: traffic record shows zero gain over refit. |
| [F043](../records/F043.json) | COMPANION | Failed image confirmation tests classification redesign, not the frontier. Keep it prominent in that article. |
| [F044](../records/F044.json) | COMPANION | Failed transfer to new participants concerns classification budgets. Keep it prominent there. |
| [F045](../records/F045.json) | COMPANION | Classification ledger: household test refuted the proposed five-point review saving. |
| [F046](../records/F046.json) | COMPANION | Measures the value of prediction-dependent questions over fixed masks; gains are below one point. |
| [F047](../records/F047.json) | COMPANION | Main record of the fixed-mask null, sharing its development fit with F018. |
| [F048](../records/F048.json) | COMPANION | Closest empirical analogue of unique-label reuse. Its protocol must still be recovered. |
| [F049](../records/F049.json) | COMPANION | In-sample purchase premiums come from classification data and do not test the identical-law theorem. Its protocol must still be recovered. |
| [F050](../records/F050.json) | COMPANION | Classification ledger: wearable shared-lottery test was inconclusive. |
| [F051](../records/F051.json) | COMPANION | Limits the effect of tied optima in one air dataset and supports only the classification discussion. |
| [F052](../records/F052.json) | COMPANION | Exploratory quarter-budget signal must stay paired with the weaker later confirmation. |
| [F053](../records/F053.json) | COMPANION | Classification ledger: zero gap from identical policies cannot support equivalence. |
| [F054](../records/F054.json) | COMPANION | Classification ledger: routing gain reversed under transfer, with guard failure. |
| [F055](../records/F055.json) | COMPANION | Unique-label adaptive purchase belongs to the classification article. Still disputed: restrict tolerance to at most one, correct the noisy success identity and state conditional decoder independence. |
| [F056](../records/F056.json) | SUPPLEMENT | Tolerance laws across purchase rates support the robustness discussion. Conventions must be fixed because the comparison was only partial. |
| [F057](../records/F057.json) | COMPANION | Core of the classification article: noisy reuse bound and branch-floor price. The frontier only cites the unique-label contrast. |
| [F058](../records/F058.json) | MAIN | Gives the binary frontier at positive purchase rates, which F061 does not. Conditional on resolving the stalled formalization; otherwise move it to the supplement. |
| [F059](../records/F059.json) | EXCLUDE | Superseded by F069. The lottery claim fails when the partition is independent only of the observation. |
| [F060](../records/F060.json) | COMPANION | Total-variation control explains when classification branch floors are cheap. It is not part of the identical-law frontier. |
| [F061](../records/F061.json) | MAIN | Headline theorem: question commitment alone attains the sharp ratio for every k of at least 2. Formally verified over its stated scope; include the ternary 10/7 witness and the slack limits. |
| [F062](../records/F062.json) | COMPANION | Sharp K-1 branch-floor factor is specific to unique labels and informative predictions. |
| [F063](../records/F063.json) | COMPANION | Verified classification result on noiseless reuse and its failure under small noise. Preserve it as a lead theorem there. |
| [F064](../records/F064.json) | EXCLUDE | The printed divergent family has a wrong compulsory optimum. Replaced by the corrected F068. |
| [F065](../records/F065.json) | COMPANION | Minimax estimation of the redesign gap is a separate statistical question. Its informative example needs a conditional coupling. |
| [F066](../records/F066.json) | SUPPLEMENT | Finite witness that unique correctness matters: overlapping actions raise purchase from 1/2 to 17/26 despite refitting. |
| [F067](../records/F067.json) | MAIN | Short robustness theorem: the half-purchase penalty shrinks with the square root of slack. Hand-proved and independently matched, not formally verified. |
| [F068](../records/F068.json) | SUPPLEMENT | Scope boundary: informative adaptive purchase can make capped reuse unboundedly costly. Keep its different cost convention separate. |
| [F069](../records/F069.json) | COMPANION | Fixed-mask witness explains a restriction in the classification experiments. |
| [F070](../records/F070.json) | EXCLUDE | Same theorem as F067, whose revision repairs the disputed reconstruction and supplies exact finite rates. |
| [F071](../records/F071.json) | COMPANION | Sharp branch-tolerance factor belongs with F062. The freely designed one-bit version still needs an explicit proof. |
| [F072](../records/F072.json) | EXCLUDE | Contained in F058, which covers all positive joint rates including those from 1/3 to 1. |
