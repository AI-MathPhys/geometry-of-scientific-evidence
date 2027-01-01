# When must a question depend on the prediction?

Suppose a classifier sees an observation and can request a single bit of additional information. Two decisions are possible. It can select a question after seeing the observation. Alternatively, it can draw a question independently in advance and then decide whether to use it once it sees the observation. Both strategies can learn when to request help and how to decode the answer. At small budgets, the second strategy can often reproduce the first by declining questions that do not suit the observation. The following criterion specifies exactly when this works.

## Implementing review probabilities with an independent lottery

Fix a finite observation space with positive probabilities $p_m$, and a finite nonempty menu of deterministic binary questions $u$. A reviewed case costs one unit. All coins used by the decision maker are independent of the instance before conditioning on observed information. The response is drawn from a fixed joint law with the label and the machine observation. Asking a question reveals its bit. The decoder knows the machine observation, the question and whether review occurred.

Write $x_{mu}$ for the conditional probability of reviewing with question $u$ given observation $m$. Thus $x_{mu}\ge0$, $\sum_u x_{mu}\le1$, and the mean expenditure is $\sum_m p_m\sum_u x_{mu}$. Define

$$
 D(x)=\sum_u \max_m x_{mu}.
$$

**Implementation criterion.** An independent lottery followed by adaptive routing reproduces $x$ exactly if and only if $D(x)\le1$.

**Proof.** If the lottery probabilities are $\lambda_u$ and the conditional review rates are $q_{mu}$, then $x_{mu}=\lambda_u q_{mu}\le\lambda_u$. Summing the column maxima gives the necessary bound. Conversely give each question its column maximum and distribute the remaining probability arbitrarily. For $\lambda_u>0$ set $q_{mu}=x_{mu}/\lambda_u$, and set the rate to zero for unused questions. Both the reviewed and unreviewed probabilities match. Copy the original reviewed decoder and use the original unreviewed decoder whenever review is declined. This reproduces the classwise risks and expected cost. Conversely, a policy allowed to choose after observing $m$ can simulate any independent lottery, including any random choices by the decoder.

**Equality of optima.** Let $\mathcal X^\star$ be the review masses attained by optimal unrestricted policies meeting a fixed budget and the same macro-error ceiling. Assume feasibility. In the finite model the optimum is attained by compactness, for example using the [branch-action masses](../README.md). The independent lottery attains the same minimax risk exactly when

$$
 \min_{x\in\mathcal X^\star} D(x)\le1.
$$

The reverse implication uses an optimal lottery policy as the witness. To compute the minimum, first solve for the optimal worst-class error. Constrain error to that value, add variables $z_u\ge x_{mu}$ for every $m$, and minimize $\sum_u z_u$. Testing one arbitrary optimal solution can give a false separation when optimizers tie. A tolerance in the risk constraint enlarges the feasible set. A value close to one deserves a numerical sensitivity check. Neither a fitted value nor a solver tolerance supplies an out-of-sample guarantee.

There is also a version for a meaningful effect size. Let $d_\epsilon$ be the least $D$ among conditional policies within $\epsilon$ of optimal worst-class error, at the original budget and mean ceiling. By the same implementation argument, $d_\epsilon>1$ holds exactly when the independent lottery loses **more than** $\epsilon$ in worst-class error. For example, use $\epsilon=0.01$ to ask whether every lottery misses by more than one percentage point. This is a statement about the distribution used to fit the linear program.

**Small budgets.** If $b\le\min_m p_m$, every feasible mass table can be implemented. Indeed $D(x)\le\sum_{m,u}x_{mu}\le b/\min_m p_m$. With two or more observations and questions this budget is sharp for reproducing *every* table. Above it, assign one question to the least probable observation with probability one and a different question to another observation with any positive probability small enough to respect the budget. The sum of maxima exceeds one. Whether this table yields strictly lower risk depends on the response law.

## A bound on the cost of drawing the question early

Let $t_C,t_I$ be optimal conditional and independent worst-class risks, and let $t_0$ be the best risk without review under the same mean ceiling. Assume this free policy exists. For $\alpha=1/\max(1,d_\epsilon)$,

$$
0\le t_I-t_C\le (1-\alpha)(t_0-t_C)+\alpha\epsilon .
$$

Take a policy attaining $d_\epsilon$ and mix it with the free policy, drawing the first with probability $\alpha$. Its review table is scaled by $\alpha$, so its column maxima sum to at most one. The implementation criterion gives an independent lottery. The mean ceiling is preserved, and the maximum class error is at most the corresponding mixture of worst errors. If the budget must be spent exactly, add reviews on declined cases and ignore their answers. This last step requires a decoder that can retain the original free decision. At $\epsilon=0$ and $d_0>1$ the bound becomes $(1-1/d_0)(t_0-t_C)$. A large implementation cost can coexist with a small risk difference.

## An exact family of risk curves

Consider $k\ge1$ equally likely machine states. Independently of the state, the label $Y$ is a fair sign. Conditional on state $i$ and label $Y$, a human response $H$ consists of $k$ signs. Coordinate $i$ is $Y$ and the remaining signs are independent fair coins. Every deterministic Boolean question on these $k$ signs is available. Both policies minimize the larger of the two class errors under expected budget $b\in[0,1]$. A common mean-error ceiling of one half is feasible.

Let $S_j$ denote the sum of $j$ independent fair signs, with $S_0=0$. Define $F_k$ as the upper concave envelope of the points $(j,\mathbb E|S_j|)$ for $j=0,\ldots,k$. Equivalently, at $x$ take the largest average height over mixtures of the points with average horizontal coordinate $x$.

**Claim.** The optimal errors for conditional selection $C$ and an independent lottery $I$ are

$$
 R_C(b)=\frac{1-b}{2},\qquad
 R_I(b)=\frac{1-F_k(kb)/k}{2}.
$$

Thus conditional selection helps strictly exactly when $b>1/k$. The family exhibits an actual risk separation at every budget above the universal implementation threshold.

**Proof.** The observation and the routing decision alone reveal no class information. A conditional policy that queries coordinate $i$ whenever it reviews and guesses fairly otherwise attains the best possible mean error and has equal errors in both classes. This gives the first formula.

Encode an answer as a sign $u(H)$. Given machine state $i$, $H$ is marginally uniform on the sign cube and $Y=H_i$. Put $\rho_i(u)=\mathbb E[H_i u(H)]$ under that uniform law. A deterministic binary decoder can either return a constant, the bit or its negative. Its maximum correlation with $Y$ is therefore $|\rho_i(u)|$. Randomizing the decoder cannot improve that bound. Accuracy is half of one plus correlation.

Fix a question and imagine it is used on a subset $T$ of states. For this question the sum of attainable correlations over that subset satisfies

$$
 \sum_{i\in T}|\rho_i(u)|
 =\mathbb E\!\left[u(H)\sum_{i\in T} s_i H_i\right]
 \le \mathbb E|S_{|T|}|,
$$

where $s_i$ is the sign of the corresponding correlation, with either sign allowed at zero. The inequality follows pointwise, and changing a sign preserves the uniform law. For any vector of randomized review rates we can independently include each state $i$ in a subset with probability $q_{iu}$. This represents the same rates as a mixture of deterministic subsets. Averaging over subsets and lottery questions gives an expected subset size at most $kb$. The envelope is nondecreasing since adding an independent fair sign cannot lower expected absolute value. Consequently the best average correlation is at most $F_k(kb)/k$. Maximum class error is at least average error.

To attain the bound, mix the subset sizes on an upper supporting chord. For each positive size $j$ take a subset of $j$ states, ask for the sign of the sum of their coordinates, and review only in those states. Break a tied sum by the sign of the first selected coordinate. For size zero skip review. On reviewed cases return the answer. On all other cases guess fairly. The sum of correlations equals the expected absolute sum because ties contribute zero. Flipping every sign flips the answer, so both classes incur the same error. If two lottery outcomes use the same question, merge their probabilities and average their conditional review rates. The risk remains unchanged. This attains the second formula.

The first two points of the envelope lie on the diagonal. Every other point lies strictly below it because a sum of two or more fair signs has a positive probability of cancellation. Any mixture at $x>1$ has positive mass on such a point, proving strict separation.

## How much dependence is needed?

The sum of column maxima can be used as a continuous constraint. Impose $D(x)\le d$ on conditional policies and put $t=kb$. For $d>0$ the optimal worst-class error in this family is

$$
 R(b,d)=\frac{1-dF_k(\min\{k,t/d\})/k}{2}.
$$

For $d=0$ no review occurs and the error is $1/2$. The full independent lottery corresponds to $d=1$. The least value permitting the unrestricted conditional optimum is exactly $kb$. A positive gap at finite sample size is thus most informative when its size and robustness to estimation error are measured alongside the feasibility diagnostic.

To prove the lower bound on error let $v_u=\max_i x_{iu}$, and express the conditional review masses as $v_u q_{iu}$ with $q_{iu}\le1$. Add unused weight to bring the sum of weights to $d$. Divide these weights by $d$ and apply the subset argument to the normalized mixture. Its mean subset size is at most $\min(k,t/d)$. Multiplying back by $d$ gives the stated upper bound on correlation.

For attainment take the supporting mixture at that mean size and, conditional on each size, distribute weight uniformly among the subsets of that size. Multiply weights by $d$. In each machine state assign mass to the majority questions of just those subsets containing the state. Every row sum equals $d\min(k,t/d)/k\le b$. Each column maximum is bounded by the total assigned weight for its question, even after merging identical questions. Hence $D\le d$, and the same sign symmetry gives balanced errors. Since $F_k(x)=x$ exactly up to one on its domain, the optimum first reaches $(1-b)/2$ at $d=kb$.

## Two machine states

Here $F_2(x)=\min(x,1)$. Both policies achieve error $1/4$ at half review. At full review the conditional policy makes no errors, while the independent lottery still has error $1/4$. This example models a question selected **after** observing the state. In the [earlier budget-window problem](../triangle.md) one question is fixed for an entire task. The two problems give different predictions about the budgets where choice matters.

## Checks and scope

The [Lean proof](../../../lean/QuestionLottery.lean) establishes the rational table factorization in both directions for a finite nonempty menu and supplied attained column maxima. It also proves the sign, threshold and sharp upper bound for the algebraic two-state gap. The reduction from decision policies to masses and the general risk curve have written proofs above. Run `lean +leanprover/lean4:v4.37.1 ../../../lean/QuestionLottery.lean` from this directory.

The [direct numerical check](check.py) constructs classwise linear programs over every Boolean question with no correlation shortcut. It checks both risk functions at 25 budgets for each of $k=1,2,3$, including the threshold, then solves 195 more linear programs with explicit column-maximum constraints. Run `python check.py` with NumPy and SciPy. The mathematical argument applies for all finite $k$.

For the [CIFAR-100N study](../../cifar100/README.md), we counted only machine predictions on the development images. At a budget of one eighth, the minimum-frequency inequality guarantees that **every** feasible review table can be implemented independently on 12 of 20 tasks. At three eighths the inequality certifies none. This does not imply a positive gap on any of the remaining tasks. Whether the optimal table actually needs conditional choice is a separate optimization problem. The [task-level calculation](budget.json) uses exact fractions. Run `python budget.py OUTPUT/study-data.json` with the prepared CIFAR table to verify it.

These are population statements under a fixed response law. In archived image data we can partition a recorded response into two outcomes. That experiment cannot tell us how a person would answer a newly worded question. The construction gives an explicit mechanism and makes no claim about priority, empirical prevalence or generalization from a fitted distribution.
