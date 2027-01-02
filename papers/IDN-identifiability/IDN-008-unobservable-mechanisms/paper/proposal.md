# Which Decisions Survive Unobservable Mechanisms?

**GSE-IDN-008** · Research proposal · Unverified · [Study record](../) · [Finite checks](../verification/) · [Source concordance](../../../../programme/research-notes/dag-cert/README.md)

## The problem

Two instruments can agree on every measurable contrast while assigning different values to a hidden mechanism. A scientist must choose a first action. Once that action is taken, several outcomes remain reachable. Could their collective advantage be identifiable when every comparison with a single outcome has unbounded uncertainty?

We propose three linked results. First, give an exact certificate for one action to be good throughout a class of observationally indistinguishable mechanisms. Second, characterize when a uniformly safe sequential procedure can actually return that action in finite time. Third, price a new instrument by the uncertainty it removes from the decision. The second question is essential. An action can be valid at a known observation law and almost impossible to certify from finite noisy data.

## What is inherited

Use [Zenodo 24672266](https://zenodo.org/records/24672266) for numbering and [24672858](https://zenodo.org/records/24672858) for the accompanying results. The local [BED-001 text](../../../BED-experimental-design/BED-001-dag-cert/paper/main.pdf) contains the same extended manuscript.

### Estimating a contrast

In the fixed Gaussian experiment $Y=X\theta+\eta$ with known covariance $\Omega\succ0$, put $V=X^\top\Omega^{-1}X$. [E.4–E.6, pp. 64–66](../../../BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex#L3498) distinguish three issues.

* A contrast $c^\top\theta$ is estimable throughout the unbounded model exactly when $c\in\operatorname{range}(V)$. Its minimum linear unbiased variance is $c^\top V^+c$. Outside that range an observationally invisible shift rules out any almost surely finite upper limit with positive uniform coverage.
* For $V=\left(\begin{smallmatrix}A&B\\B^\top&C\end{smallmatrix}\right)$ and target $(g,0)$, use $S=A-BC^+B^\top$. Estimability requires $g\in\operatorname{range}(S)$ and variance is $g^\top S^+g$. Deleting a singular nuisance block can exaggerate information.
* In the projected score formulation, write $b$ for the decision score, $D$ for nuisance coupling, $W=\rho I+A$ and $q=A^+g$ for a supported direction. With nuisance norm at most $R$, the upper support of the score set is
  $q^\top b+\beta\sqrt{q^\top Wq}+R\|Dq\|_2$,
  where $\beta^2=\log\det(I+A/\rho)+2\log(1/\delta)$ under the whitened conditional noise assumption. Shrinking the stochastic term can leave a nuisance floor. An unsupported direction has infinite support.

### When a panel erases information

For a predictable panel $p$ with design $X_p$, arbitrary common offset, and positive definite noise proxy $C_p$, [P.8–P.10, pp. 230–232](../../../BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex#L13629) use

$$
A_p=C_p^{-1}-
\frac{C_p^{-1}\mathbf1\mathbf1^\top C_p^{-1}}
     {\mathbf1^\top C_p^{-1}\mathbf1},
\qquad B_p=X_p^\top A_p X_p .
$$

Then $A_p\mathbf1=0$, $A_pC_pA_p=A_p$ and the score $X_p^\top A_pY$ has information proxy $B_p$. A vector is in $\ker B_p$ exactly when its predicted measurements within this panel are constant. P.9 requires positive aggregate information on the declared coordinates, pays for panels by log determinant gain per cost and uses verified checkpoint errors. We allow aggregate singularity on the original payoff coordinates.

[P.4–P.7](../../../BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex#L13299) track contrasts as the graph changes. P.6 bounds accumulated first-query increments by the log determinant ratio on the realized union of the spaces, at most $k_*\log(1+n\Lambda)$ under its assumptions. P.10 expresses a projected increment as $\log(1+s_x/(1+r_x))$ with $s_x$ the contrast component of leverage and $r_x$ the residual. This is pathwise accounting. A confidence set fitted after selecting the most favorable subspace still needs simultaneous validity. P.7 additionally requires validated checkpoint and progress conditions.

[The residual-flow LP in P.2, p. 224](../../../BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex#L13224) already maximizes an excluded advantage subject to anchor intervals and Lipschitz residuals. P.1–P.3 cover propagation, partial identification, fractional matches and safe combination of certificates. A new dual expression alone would be too small a contribution. The statistical boundary and sampling cost below are the proposed advance.

## Proposed geometry of an action

Take a known finite terminal set $Z$, nonempty supports $S(a)$ whose union is $Z$, and scores $\phi_z^\top\theta$. Allow a finite repeatable legal panel catalogue. In the Gaussian model with unrestricted per-panel offsets, let $H=\bigcap_p\ker B_p$, $U=H^\perp$. Assume the observable experiment identifies exactly $u=P_U\theta$ in the limit. Every $u+h$ with $h\in H$ remains possible. If absolute offsets, structural restrictions or prior bounds are available, recompute this class.

Write $b_z=\phi_z^\top u$, $g_z=P_H\phi_z$ and $R_a(\theta)=\max_{z\in Z}\phi_z^\top\theta-\max_{y\in S(a)}\phi_y^\top\theta$. For an excluded $z$ define

$$
D_{az}(u)= b_z-
\max_{\substack{p\in\Delta(S(a))\\\sum_y p_y g_y=g_z}}\sum_y p_y b_y .
$$

An infeasible match means $D_{az}=+\infty$. The proposed criterion for a *fixed* action is

$$
F_a(u)=\sup_{h\in H}R_a(u+h)
       =\max\left(\{0\}\cup\{D_{az}(u)\mid z\notin S(a)\}\right).
$$

**Argument to audit.** For one outsider maximize $t$ over $h,t$ subject to $t\le b_z-b_y+(g_z-g_y)^\top h$ for each retained $y$. The dual weights sum to one, cancel every invisible slope and minimize the weighted visible deficit. The primal is feasible. When the slope match exists, finite linear programming duality gives equality. Otherwise strict separation of $g_z$ from the finite retained convex hull sends every difference to infinity along a common direction. Taking a finite maximum commutes with the supremum. Mixture weights here witness the value of a retained maximum. They do not randomize the first action.

If $h$ belongs to a compact convex set $K$ instead, minimax gives the replacement

$$
D^K_{az}=\min_{p\in\Delta(S(a))}
\left[b_z-\sum_y p_y b_y+
\sigma_K\left(g_z-\sum_y p_y g_y\right)\right],
\qquad \sigma_K(v)=\sup_{h\in K}v^\top h .
$$

The support penalty for a radius-$R$ Euclidean ball is $R\|v\|_2$. Check compactness and the relationship between visible and hidden coordinates before applying this formula to an estimated constraint set.

## Proposed statistical results

### Identification, randomization and abstention

Let $A_\varepsilon(u,h)$ be the set of actions with regret at most $\varepsilon$. A deterministic common answer exists if $\min_a F_a(u)\le\varepsilon$. If the observable law is known exactly and one must always return, the best randomized error is

$$
e_*(u)=\min_{\lambda\in\Delta(\mathcal A)}
\max_{h\in H}\sum_{a\notin A_\varepsilon(u,h)}\lambda_a.
$$

The same law of the returned action must work for each indistinguishable mechanism. Conversely draw from a minimizing distribution. Reduce the maximum to the finitely many realizable good-action sets using the arrangement of terminal score comparisons and $\varepsilon$-shifted boundaries. Include faces where equality holds. With abstention allow subprobabilities of total mass $s$. Worst unconditional error is at least $s e_*(u)$. Report the conditional error among returns separately. Test this calculation against [multiple correct answers](https://arxiv.org/abs/1902.03475).

### Identification need not permit reliable stopping

Action A retains scores $h,-h$. B retains $x$. Only independent $N(x,1)$ measurements are legal. Each individual comparison $x\pm h$ ranges over the real line. Mixing the two retained slopes equally gives $F_A(x)=\max(0,x)$ and $F_B(x)=+\infty$. Thus A works for every hidden value when $x\le\varepsilon$.

Assume $\varepsilon\ge0$ and a rule with probability of ever returning a bad action at most $\delta<1/2$ for each $(x,h)$. For $x>\varepsilon$, setting $h=0$ makes A bad. For every finite $n$ the probability of returning A by $n$ is continuous in $x$ by total variation continuity of the Gaussian sample law, even with independent internal randomness. Let $x$ decrease to $\varepsilon$, then $n$ increase to infinity. At equality the probability of ever returning A is at most $\delta$. Choosing $|h|>2\varepsilon$ there makes B bad under the same observation law. Hence

$$
\Pr_{x=\varepsilon}(\text{ever return A or B})\le 2\delta .
$$

This obstacle persists at positive tolerance. Compare the exterior separation and zero-tolerance examples in F.23–F.30. Equality with a locally constant safe region need not cause failure. The issue here is approximation by incompatible laws.

### An achievable region and a cost question

Use a simultaneous confidence sequence $C_t$ on a fixed observable space. Return $a$ only if $\sup_{u'\in C_t}F_a(u')\le\varepsilon$. On simultaneous coverage the return is safe for every hidden mechanism. If the sets shrink to $u$ and some action is good throughout a relative neighborhood of $u$, the procedure eventually succeeds on those paths. For polyhedral $C_t$, maximize each outsider’s primal over $u'\in C_t,h,t'$ jointly. Require an outward upper bound on that LP before returning. With a new panel that alters $U$, start from a simultaneous full-model set or use independent confirmation.

For an explicit baseline, estimate the means of a fixed finite list of $m$ offset-free Gaussian rows with known variances $\sigma_i^2$. After $n$ observations of row $i$ use half-width $\sigma_i\sqrt{2\log(2m n(n+1)/\delta)/n}$. A union bound over rows and local sample sizes covers predictable selection under the repeatable Gaussian contract. Cycle through spanning rows with a positive minimum frequency. Intersect the resulting slabs in the observable space. This avoids assuming a bound on the invisible mechanism.

For a stable unique answer, study the cost-normalized rate

$$
I_a(u)=\sup_{w\ge0,\ \sum_p c_pw_p\le1}
\inf_{u':F_a(u')>\varepsilon}
\frac12\sum_p w_p (u-u')^\top B_p(u-u').
$$

Here $C_p$ must be the actual Gaussian covariance for the KL interpretation. On alternatives where $a$ can fail, choose a witnessing hidden mechanism. A change of measure bounds expected cost below by $\operatorname{kl}(1-\delta,\delta)/I_a(u)$ when the procedure returns this particular action with probability at least $1-\delta$ at $u$. Investigate attainment by pilot design and independent confirmation on the observable space. [N.13–N.16](../../../BED-experimental-design/BED-001-dag-cert/paper/tex/main.tex#L10659) give spanning-design comparators. Multiple safe answers and low completion require separate lower bounds.

## Evaluation and decision to publish

In archived v34 part B, holding the local projected radius fixed, the contrast rule completed 282 of 320 runs versus 250 for the ambient rule. With the common full-dimensional radius the counts were 86 and 79. Separate the choice of query from the coverage guarantee. These runs did not test the hidden-slope criterion.

1. Enumerate small rational supports with exact matches, infeasible matches, ties and bounded hidden intervals. Compare primal, dual, explicit witnesses and randomized values. Include an example where individually unestimable differences admit a common answer.
2. Vary distance to the boundary, rank, shared offsets, conditioning and panel cost. Test fixed cycles, full-parameter estimation, a design for all pairwise contrasts, the proposed action test and an oracle knowing $u$. Include [transductive linear design](https://arxiv.org/abs/1906.08399) and [structured identification](https://proceedings.mlr.press/v76/huang17a.html) where their assumptions hold.
3. Compare matched measurement streams with predeclared and adaptively selected coordinates. Publish false returns, abstentions, completion by budget, cost quantiles and uncertainty intervals for every regime. Include deliberately confounded panels as negative controls.

[IDN-001](../../IDN-001-intervention-menus/) asks which interventions distinguish explanations. [FND-003](../../../FND-foundations/FND-003-predictive-distinctions/) compares plans given predictive laws. Here the target is safe finite-sample action under persistent nonidentifiability. Advance a standalone paper if the boundary result extends to a useful class and matching rates or a strict cost separation survive. If only the LP remains, incorporate it into the existing identifiability programme.
