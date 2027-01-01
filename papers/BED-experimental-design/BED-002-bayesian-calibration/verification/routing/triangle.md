# Even an unrestricted choice of question can help intermittently

**Claim.** For every $n\ge1$ there is a finite classification problem with **three possible human responses** and exactly $n$ disjoint open intervals of review budgets on which choosing the question jointly improves the worst-class error over adaptive refitting of the best fully paid question. All eight deterministic Boolean functions of the response are allowed. One question is fixed for the task before observing the machine output. The fully paid optimum is unique up to complementation. Both procedures may randomize their review and terminal decisions. The common macro-error ceiling is one half.

The idea is to create three pairs of responses. A binary question can separate two pairs at most. One pair is so economical to review that every optimal question at a positive budget separates it. The other two compete for the remaining budget.

## The three pairs

Use a central class and $2n+1$ leaves. Distinguish the anchor leaf $a$ from ordinary leaves $1,\ldots,2n$. The ordinary leaves have lengths $\ell_1=1$, $\ell_2=3$ and $\ell_i=4$ thereafter. Put $D=8n-4$ and give the anchor length $\ell_a=D$. Write $L=2D$ for total length. Assign weights $w_a=1$, $w_i=2i$, and set $N=\sum_j w_j\ell_j$, summing over all leaves. Priors are

$$
\pi_{\rm center}=L/(2N),\qquad \pi_j=(w_j-1/2)\ell_j/N .
$$

A leaf always produces its own machine observation. The center produces observation $j$ with probability $\ell_j/L$. Observation $j$ therefore has marginal probability $w_j\ell_j/N$. At each observation the center and its leaf are the only two possible classes. The response depends on both class and observation.

| Machine observation | Response if center | Response if leaf |
| --- | ---: | ---: |
| Anchor | 1 | 2 |
| Even ordinary leaf | 0 | 1 |
| Odd ordinary leaf | 0 | 2 |

Up to complement, the nonconstant questions isolate response 1 ($U$), response 2 ($V$) or response 0 ($W$). $U$ resolves the anchor and all even leaves. $V$ resolves the anchor and all odd leaves. $W$ resolves the ordinary leaves only. A constant question resolves nothing.

## Reducing all questions to two

For a target worst-class error $r\in[0,1/2]$, define $x=L(1-2r)/(1-r)$ and $r(x)=(L-x)/(2L-x)$. Guessing fairly between the two possible classes is always feasible at $r=1/2$. Thus the macro ceiling never excludes a minimax optimum.

As in the [inverse-cost derivation](windows.md), a resolved leaf needs at least $(1-r-q_j)_+$ probability mass on its own action in the unreviewed branch. An unresolved leaf needs $1-r$ in total, irrespective of the review rate. Those same masses produce errors at the center. Correctly decoding resolved reviews attains these bounds simultaneously. We may take $0\le q_j\le1-r$ and pay only for resolved leaves. The center requires $\sum_j\ell_j q_j\ge L(1-2r)$. Consequently the least budget for question $u$ is $(1-r)C_u(x)/N$, where $C_u$ buys $x$ units from resolved leaves in order of increasing weight, with capacity $\ell_j$ and price $w_j$ per unit. Infeasible targets cost infinity.

$W$ has capacity $D$ at prices at least two. Both $U$ and $V$ can buy the entire first $D$ units at price one. Hence $W$ cannot improve the optimum anywhere. A constant question cannot help either. $U$ has total capacity $D+4n-1$, exceeding $D+4n-3$ for $V$. As all capacities can be exhausted at full review, $U$ is uniquely optimal there up to complement.

## Where joint selection helps

Both $U$ and $V$ have identical prices up to $x=D$. For $x=D+s$, each pays $D$ plus twice the corresponding ordinary price in the [two-question construction](windows.md). The unscaled ordinary price difference starts at zero with slope one and alternates slopes at successive odd integers. On the common interior of the two ranges, $V$ improves the error exactly where its price is lower. Indeed, strictly cheaper attainment leaves enough money for a slightly smaller error, while strictly smaller error requires strictly cheaper attainment of the original target. The last interval ends when $V$ exhausts its capacity. Its price is still lower there, but it cannot improve the error further.

Along the strictly increasing budget function $b(x)=(1-r(x))C_U(x)/N$, the strict intervals are therefore the images of

$$
 D+4j<x<D+\min(4j+2,4n-3),\qquad j=0,\ldots,n-1.
$$

Above saturation of $U$ no improvement is possible. For $n=1$ this gives exactly $4/27<b<32/99$. Tests at zero, one half and full review would all miss the advantage in this example.

The [direct check](triangle.py) solves 4,672 forward linear programs across all eight Boolean questions for one through eight intervals, including the endpoints. The argument concerns a fixed question and a known joint law. It allows dependence of the machine and human signals conditional on class. Allowing a different question at each machine observation, or a random mixture of questions across instances, changes the comparison. No claim of priority or empirical frequency is made.
