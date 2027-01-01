# The advantage of a different question can recur

A single threshold describes the budget at which a policy reaches its best possible error. Comparing two questions before either has reached that error is a different matter. Even with two available questions, either one can be preferable over several disconnected intervals of the review budget.

**Claim.** For every integer $n\ge1$ there is a finite classification problem and a menu of two fixed binary questions for which joint selection beats adaptive refitting of the unique fully paid optimum on exactly $n$ disjoint open budget intervals. Each rule can randomize when to review and how to decode. The question itself is fixed for the task, without mixing across questions. Review cost is one per reviewed instance. The decision is terminal. Both procedures minimize maximum class error with a common macro-error ceiling of one half.

## Construction

There is a central class $0$ and $2n$ leaf classes. Assign the leaves lengths $\ell_1=1$, $\ell_2=3$, and $\ell_i=4$ thereafter. Put

$$
 L=\sum_i\ell_i=8n-4,\qquad N=\sum_i i\ell_i,\qquad
 \pi_0=L/(2N),\qquad \pi_i=(i-1/2)\ell_i/N.
$$

The priors sum to one. A leaf $i$ always produces machine observation $i$. Class zero produces $i$ with probability $\ell_i/L$. Thus the marginal probability of observation $i$ is $i\ell_i/N$. Only the center and leaf $i$ can be correct there. An unaided fair guess between them has conditional error one half in every class. The macro ceiling is redundant at any minimax optimum.

The human response is the true class. Question $U$ asks whether it is a positive even integer, and $V$ asks whether it is a positive odd integer. Both answer zero on the center. A reviewed case is resolved exactly when the observed leaf belongs to the chosen parity. This restricted menu is essential. If a question could ask whether the class is nonzero, every reviewed instance could be resolved with the same question.

## Inverse cost

Fix target maximum error $r\in[0,1/2]$. A leaf must be guessed correctly with probability at least $1-r$. On a resolved leaf reviewed with probability $q_i$, the minimum unconditional action mass needed on the leaf in the free branch is $(1-r-q_i)_+$. The same free branch is used when class zero produces that observation. On an unresolved leaf, paying cannot help and the needed mass is $1-r$. These lower bounds are jointly attainable by decoding all resolved reviews correctly and assigning exactly the necessary free mass to each leaf. All remaining free mass goes to the center.

We may therefore restrict review to eligible leaves, with $q_i\le1-r$. The condition for the center is

$$
 \sum_{i\text{ eligible}}\ell_i q_i\ \ge\ L(1-2r).
$$

Write $x=L(1-2r)/(1-r)$. The review expenditure is $\sum_i i\ell_i q_i/N$. After rescaling by $1-r$, we must purchase $x$ units from the eligible leaves, each offering $\ell_i$ units at unit cost $i$. Denote the minimum total price by $C_u(x)$ and set it to infinity beyond capacity. Moving mass from a more expensive leaf to an unfilled cheaper leaf proves that the optimal order is increasing $i$. The minimum review budget for question $u$ is exactly

$$
 T_u(r)=\frac{1-r}{N} C_u(x),\qquad r(x)=\frac{L-x}{2L-x}.
$$

Question $U$ has capacity $4n-1$, strictly larger than the $4n-3$ of $V$. It is the unique optimum at full review. Along the frontier for $U$, the budget $b(x)=T_U(r(x))$ increases continuously and strictly from zero to its saturation budget.

## Counting the intervals

On their common feasible range the two prices start at zero. The marginal price for $U$ is initially two and rises by two at $x=3,7,11,\ldots$. For $V$ it starts at one and rises by two at $x=1,5,9,\ldots$. Their difference $C_U-C_V$ consequently has slope $+1,-1,+1,-1,\ldots$, alternating at the successive odd integers. Before the capacity of $V$, a positive price difference is equivalent to strict improvement by $V$ at the corresponding budget. Indeed the cost of achieving $r$ with $V$ is strictly smaller, and continuity allows a slightly smaller error. Conversely if $V$ achieves lower error it requires strictly less cost to attain $r$. At the capacity of $V$ further improvement by $V$ is impossible, even if its price is lower.

The strict intervals are thus the images under $b(x)$ of

$$
 4j<x<\min(4j+2,4n-3),\qquad j=0,\ldots,n-1.
$$

Beyond saturation of $U$ there can be no advantage. With three classes ($n=1$), joint selection helps exactly when $0<b<8/49$. Increasing the number of leaves produces any desired finite number of intervals.

The [independent numerical check](windows.py) solves the forward decision problem directly in action masses, with no inverse-price function in its LP. It checks 1,120 instances for one through eight intervals. This is an analytic construction with numerical verification. It has no claim of priority, empirical prevalence or full machine-checked proof.
