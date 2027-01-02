# When to Reveal and When to Measure

**BED-007** · Research proposal · Unverified · [Study record](../) · [Finite checks](../verification/) · [Source concordance](../../../../programme/research-notes/dag-cert/README.md)

## Question and claim to test

A search system can open a branch to see what exists or sample a noisy signal about which branch matters. A single inspection can rule out many possible worlds. Repeated signals can make entire regions of the search irrelevant. At high confidence, what is the least expensive combination?

We propose to derive the sharp leading cost on a family where structural discoveries are irreversible and statistical evidence is repeatable. The key observable is the probability that **all** inspections miss the hidden structure. Counting expected visits separately loses this probability. The main deliverable is a matching converse and policy, with a finite experiment showing when an asymptotic recommendation is premature.

## What DAG-Cert already establishes

The [extended manuscript](../../BED-001-dag-cert/paper/main.pdf) and [versioned supplement](https://zenodo.org/records/24672858) are prior work. Numbering here follows [Zenodo 24672266](https://zenodo.org/records/24672266).

**The decision and the frontier.** In a completed graph let $S(a)$ be the terminal outcomes reachable after action $a$ and $V_a=\max_{z\in S(a)}v_z$. Regret is $\max_b V_b-V_a$. An outcome already reachable under $a$ cannot witness positive regret against $a$. [D.2–D.7, pp. 48–55](../../BED-001-dag-cert/paper/tex/main.tex#L2861) extend cancellation to shared subtrees, compare excluded cells with feasible retained mixtures, and give screening, observation bounds and conditions for eventual progress. For a linear payoff, a mixture of retained feature vectors provides a lower bound on the retained maximum. A bound on the contrast with that mixture then controls a whole excluded cell. A small number of active contrasts can coexist with many unopened branches. D.8 gives an exponential separation in oracle access.

**Two sources of information.** [D.10, pp. 56–58](../../BED-001-dag-cert/paper/tex/main.tex#L3173) takes a base environment $\omega$ with a unique $\varepsilon$-good action and an alternative $\omega'$ where that action is bad. Before the first query in a distinguishing set $B$, legal queries and deterministic replies agree on shared histories. Censor the transcript when that query is chosen, before its reply. With $h$ the base probability of reaching this boundary and $N_x^{\rm pre}$ the preceding measurement count, write

$$
K=\sum_x \mathbb E_\omega N_x^{\rm pre}\,
D_{\rm KL}(P_{\omega,x}\Vert P_{\omega',x}).
$$

On the censored transcript, the event of returning the base answer without a hit has probabilities at least $1-\delta-h$ and at most $\delta$. Data processing gives

$$
K\ge L_\delta(h)=
\begin{cases}
\operatorname{kl}(1-\delta-h,\delta)&h<1-2\delta,\\
0&h\ge 1-2\delta,
\end{cases}
\qquad h+\sqrt{K/2}\ge1-2\delta .
$$

Here $\operatorname{kl}$ is binary relative entropy. For expansion probabilities $e_v$ and expected measurement counts $n_x$, minimize $\sum_v c_v e_v+\sum_x c_x n_x$ over $0\le e_v\le1$, $n_x\ge0$. Impose $e_v\le\sum_{u\in C}e_u$ for every necessary ancestor cut $C$. For each alternative use total measurement KL on the left and $L_\delta(\sum_{v\in B}e_v)$ on the right. Both substitutions relax the inequality.

Three distinctions will matter in the new work.

* With no statistical signal a hit is necessary with probability at least $1-2\delta$. In two worlds distinguished by one inspection, skip with probability $2\delta$ and guess uniformly when skipping. This attains the marginal bound. A certificate required on every realized path can force the full inspection cost.
* In the noisy address example with $2^d$ boxes, learning the address first takes $O(d\log(d/\delta))$ observations and one expansion. Requiring every expansion to precede every observation costs at least $2^d(1-2\delta)$ expected expansions in the all-zero case. This already establishes a benefit of interleaving.
* [D.11](../../BED-001-dag-cert/paper/tex/main.tex#L3242) separates direct observations from model-based envelopes. If a working residual bound fails, absence of a detector alarm alone cannot justify using an invalid envelope. Our proposed theorem starts with exact structural replies and specified probe laws.

**Why a fixed design benchmark is incomplete.** [N.1–N.6](../../BED-001-dag-cert/paper/tex/main.tex#L9501) compare a fixed answer against environments where it loses, using design-weighted divergences. N.7 separates a support margin from information. In [N.8, p. 183](../../BED-001-dag-cert/paper/tex/main.tex#L10105) the information rate is bounded below by $g^2/2$ for fixed $g>0$, yet some instance requires at least $(N+1)(1-2\delta)/2$ expected observations. [N.9–N.16](../../BED-001-dag-cert/paper/tex/main.tex#L10179) provide projection, pilot, frozen confirmation and safeguard arguments for a specified Gaussian design problem. In particular N.13 retains a design with rate at least $(1-k)^3/(1+2k)^2$ times the optimal rate on its good event, for the paper’s tuning parameter $k$. We borrow the separation of planning and safe fallback. The new cost must also account for a changing set of unseen objects.

## Proposed theorem for hidden subsets

There are $M$ directly accessible boxes. Under the null all are empty and only answer A is correct. Under alternative $(j,S)$, exactly the boxes in $S$ are marked, $|S|=k_j$, and only B is correct. Every placement is allowed. A noiseless inspection reads one bit. An independent, repeatable probe returns a draw from $P_0$ or $P_j$, independent of placement. Each operation costs one. Require almost sure termination and error at most $\delta$ **in every world**. Optimize expected cost **under the null**. Randomized policies may interleave operations.

Fix finitely many types with $k_j/M\to\rho_j\in(0,1)$. The probe laws are fixed and mutually absolutely continuous with finite second moments of the log ratios under the null. Write $a_j=-\log(1-\rho_j)$ and $d_j=D_{\rm KL}(P_0\Vert P_j)$. Take $L=\log(1/\delta)\to\infty$ with $L=o(M)$. Our candidate limit is

$$
\inf_{\pi}\mathbb E_0 C_\pi=L\,v_*+o(L),\qquad
v_*=\min_{x,y\ge0}\{x+y\mid a_jx+d_jy\ge1\ \text{for all }j\}.
$$

Here $xL$ represents distinct inspections and $yL$ probes. This is a proposal for a restricted family. It gives neither worst-case expected cost over placements nor a general theorem for implicit graphs.

### Converse to check

Average uniformly over placements *within* a type for the lower bound. On a null path let $T$ count distinct boxes, $N$ count probes and $Z_j=\sum_{i=1}^{N}\log(dP_0/dP_j)(Y_i)$. On no-hit paths the alternative mass relative to the null is

$$
e^{-Z_j} f_j(T),\qquad
f_j(t)=\frac{\binom{M-k_j}{t}}{\binom M t}
      =\prod_{s=0}^{t-1}\left(1-\frac{k_j}{M-s}\right).
$$

Indeed, the same observed history induces the same choice probabilities and internal randomization. For each realized history only placements avoiding its distinct inspections contribute. Repeated inspections supply no extra factor. Hit paths have no null counterpart. Prove the identity first on finite stopping histories and sum by stopping time.

It suffices to consider procedures with null expected cost $O(L)$ since a uniform inspection plan achieves that order. Set $G=\{\text{return A},T\le\sqrt{ML}\}$. Markov’s inequality gives $p=\Pr_0(G)=1-o(1)$. On $G$ all miss factors are positive for large $M$. The alternative probability of $G$ with no hit is at most $\delta$. Conditional Jensen gives

$$
p\log(p/\delta)
\le\mathbb E_0[\mathbf 1_G(Z_j-\log f_j(T))]
\le d_j\mathbb E_0N+1+(a_j+o(1))\mathbb E_0T .
$$

For the right side, $-\log f_j(t)\le(a_j+o(1))t$ uniformly below the cutoff. The likelihood martingale for the probes, stopped by the full policy, satisfies $\mathbb E_0 e^{-Z_j}\le1$ by truncation and Fatou. Thus the expected negative part of $Z_j$ is at most one. Predictable sampling and integrability give $\mathbb E_0 Z_j=d_j\mathbb E_0 N$. Dividing by $L$ gives every constraint, including those for statistically invisible types.

### Matching construction to check

1. Fix slack $\gamma>0$ and a minimizing pair. Round up $(1+\gamma)L(x,y)$. Inspect the prescribed number uniformly without replacement and decide B immediately on a hit. Collect the prescribed probes otherwise.
2. Decide A if every $Z_j-\log f_j(T)\ge\log(2/\delta)$. For each fixed placement the probability of a miss is exactly $f_j(T)$ by the uniform order. Integrating the likelihood over this acceptance region bounds the probability of a wrong A by $\delta/2$ for that placement.
3. If undecided, draw a fresh independent uniform subset of size $\lceil\log(2/\delta)/\min_j[-\log(1-k_j/M)]\rceil$ capped at $M$. Charge even repeated inspections. Decide B on any hit and A otherwise. This contributes at most $\delta/2$ further error. Under the null no hit is possible. Concentration for the finite list of probe sums makes fallback probability $o(1)$, so its expected cost is $o(L)$. Take the limit first and then send $\gamma$ to zero.

**A separating example.** Choose marked fractions $1/2,3/4$ and probe divergences $2\log2,\log2$, realized by unit-variance Gaussians with means $0$ and $\sqrt{2d_j}$. The constraints become $x+2y\ge1/\log2$ and $2x+y\ge1/\log2$. Adding them and taking equality yields $x=y=1/(3\log2)$. This predicts a one-third saving over the better pure rate. The marginal D.10 relaxation permits $e_i=1/\min_j k_j$ and zero probes for a cost near two. It cannot track exponentially small miss probabilities here.

## Evidence and experiments

[Table 78, pp. 166–168](../../BED-001-dag-cert/paper/main.pdf#page=166) provides a useful scale check. The archived v26 data cover 18 small catalogues, 36,000 policy runs and $\delta=0.10$. The mean recorded cost ratio to the finite **state-dependent** LP was 1.287062 for joint cost and 1.872142 for discovery first. Completion was 98.25% and 97.86%, with recorded error fractions 0.01889 and 0.01944. The state LP retains history that the marginal relaxation discards. These averages cannot establish the proposed limit.

| Test | Design and comparator | Outcome that changes the paper |
| --- | --- | --- |
| Finite correctness | Enumerate placements, inspect orders and binary probe histories for $M=4,8,12$. Compare no-hit mass with the product above. For a bounded horizon include forced completion by exhaustive inspection. | Any placement exceeding the error budget invalidates the rule. |
| Optimal cost | Solve a finite occupancy LP on remaining boxes, probe successes and probe count with one error constraint per type after symmetrization. Compare against unrestricted tiny trees before using the reduction. | A gap after symmetry reduction demands an explanation of the missing state. |
| Scaling | Vary $L$, $M/L$, marked fractions and probe strength. Compare inspection only, probe only when feasible, fixed order, interleaved and oracle-type policies. | Estimate null cost divided by $L$, fallback frequency, cost quantiles under each type and distance to both bounds. |
| Break symmetry | Vary box prices, restrict access by ancestor cuts, give some probes location information, then send $k_j/M$ to zero. | Recompute miss probabilities. Failure of the additive rate outside its domain determines the next theorem. |

Freeze test families before choosing slack. Report abstentions and truncated runs separately. Use exact probabilities where feasible and uncertainty intervals per world elsewhere. A simulation with no observed mistakes cannot establish a small uniform error guarantee.

## Scope and publication decision

Compare the proof to [active sequential testing](https://arxiv.org/abs/1203.4626), [sampling without replacement](https://arxiv.org/abs/2006.04347) and [noisy decision trees](https://arxiv.org/abs/2312.15357). Determine exactly which parts follow by conditioning or symmetrization. [BED-003](../../BED-003-discovery-cert/) considers missing mechanisms. This study assumes a specified family and prices access to evidence. Advance a separate paper if both inequalities survive review, the joint optimum strictly beats the best pure rate on a nondegenerate family and the contribution beyond existing testing results is explicit. Otherwise keep the finite comparison with BED-001.
