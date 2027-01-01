# Earlier proof sources

[Source at the original commit](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex) · [Inventory](inventory.md)

The archival IDs identify summaries of the earlier paper. These extracts preserve the source material needed to recheck them. The earlier separate-design proof does not by itself establish the sharp price after decoder refitting. See [F061](arguments/F061.md) for that question.

Original source SHA-256 · fe4eefef73bfe9fc81e2c50ff345d320af406f35ddee7746e0d88dda2f6804d0

## F007 · Indistinguishability and the purchase floor

[Lines 576–637](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L576-L637)

```tex
\section{Methods}

\subsection{Actions resolved by the available probes}

Let $w$ denote a possible state of the system. The utility of action $a$ from a finite set $\calA$ is $U_a(w)$. We allow a loss of at most $\eps\geq 0$ relative to the best action. Write
\begin{equation}
 A_w=\{a\in\calA:\ \max_{b\in\calA} U_b(w)-U_a(w)\leq\eps\}.
 \label{eq:answers}
\end{equation}
We call a group $\calW$ of states indistinguishable if every adaptive policy sees the same distribution of cheap observation histories in those states, up to the first reference request. This includes any side information available to the policy. With independent noise of known law added to fixed probe means, it suffices that all cheap means agree. Equality of means alone would be insufficient if the states had different noise variances.

Consider a simulator with nominal utilities $u_a$ and an unknown discrepancy $\Delta$. In an affine model the utility is $u_a+v_a^\top\Delta$. Cheap probe $e$ has mean $m_e=\phi_e^\top\Delta+b_e$, with a fixed unknown bias $|b_e|\le B_e$. If all such biases are allowed independently and the discrepancy lies in a polyhedron $D$, the compatible discrepancies at a given mean vector $m$ form the set
\begin{equation}
 D(m)=\{\Delta\in D:\ |\phi_e^\top\Delta-m_e|\le B_e\ \text{for all cheap }e\}.
 \label{eq:compatible}
\end{equation}
A candidate action is acceptable throughout this set precisely when, for every challenger $b$,
\begin{equation}
 \sup_{\Delta\in D(m)}\{u_b-u_a+(v_b-v_a)^\top\Delta\}\le\eps .
 \label{eq:lp}
\end{equation}
Each comparison is a linear program. An unbounded contrast rules out that action. An empty set indicates a conflict with the model and triggers a separate check. When two gradients share a large component, that component disappears from their difference. This cancellation explains why calibrating all directions of the discrepancy can waste measurements.

For two actions let $g=U_a(w)-U_b(w)$. Suppose every gap in $[m-B,m+B]$ is compatible with cheap mean $m$ and none outside is possible. A common action exists exactly when $|m|+\eps\ge B$. Equality is delicate. The endpoint is acceptable, yet an arbitrarily small change in the observable mean can remove that common action when $B>\eps$. The population criterion alone provides no stopping time for noisy measurements.

\subsection{From acceptable actions to a purchase probability}

A policy may endorse an action or abstain. Let $C$ be the event of an endorsement by the deadline and $Q$ the event of buying at least one reference before termination. A purchase counts even if the policy later abstains. In every state we require
\begin{equation}
 \Prob_w(C)\ge\gamma,\qquad
 \Prob_w(C,\ \hat a\notin A_w)\le\delta .
 \label{eq:target}
\end{equation}
Thus $\gamma$ measures completion and $\delta$ limits the \emph{unconditional} probability of a wrong endorsement. Requiring a small error among completed cases would define a different problem. The deadline can be a cost cap. Noncompletion within it counts as abstention.

Suppose we are confined to one indistinguishable class. Given no further information, the best randomized choice has worst-case error
\begin{equation}
 \rho(\calW)=\min_{\pi\in\mathcal P(\calA)}
       \max_{w\in\calW}\ \sum_{a\notin A_w}\pi_a ,
 \label{eq:game}
\end{equation}
where $\mathcal P$ denotes probability distributions. Only the distinct acceptable sets matter, so the game is finite even for a continuous discrepancy. A value of zero means that some action is acceptable everywhere. Otherwise even the best lottery must make mistakes in at least one state.

\begin{theorem}[Minimum probability of a reference]\label{thm:purchase}
For any policy satisfying~\eqref{eq:target} on an indistinguishable class, the probability $q=\Prob_w(Q)$ is the same throughout the class. If $\rho>0$ then
\begin{equation}
 q\ \ge\ [\gamma-\delta/\rho]_+ .
 \label{eq:floor}
\end{equation}
For a known class and an affordable single reference that always supplies an acceptable action, equality is attainable. If $\rho=0$ the minimum for the known class is zero.
\end{theorem}

\begin{proof}
Run the policy until it either requests a reference or terminates. The law up to that point is common, including any randomization used by the policy. In particular the masses $x_a=\Prob_w(C,\hat a=a,Q^c)$ and the probability $q$ do not depend on $w$. Write $s=\sum_a x_a$. Completion requires $s+q\ge\gamma$. If $s>0$, apply~\eqref{eq:game} to the lottery $x/s$. In some state the policy makes an error without buying a reference with probability at least $s\rho$. This lower bounds its total error there. Thus $s\rho\le\delta$, also true when $s=0$, giving~\eqref{eq:floor}.

For equality, use a minimizing lottery with probability $s=\min\{\gamma,\delta/\rho\}$. With probability $\gamma-s$, buy the reference and follow its answer. Abstain with the remaining probability. If $\rho=0$, choose a common action directly.
\end{proof}

For two states requiring opposite actions, $\rho=1/2$. At $95\%$ completion and $5\%$ error the minimum purchase probability is $85\%$. Now let three states have acceptable sets $\{a,b\}$, $\{b,c\}$ and $\{a,c\}$. Any pair allows a certain answer, so no test based on a conflicting pair detects a problem. Across all three, the largest action probability is the worst-case error. A uniform lottery gives $\rho=1/3$, and the minimum purchase probability is $80\%$.

The distinction between a known class and an unknown mean is essential. The lower bound applies to each class within a larger model. Its attaining lottery may depend on the class, and learning which lottery to use can itself require observations. Nor does the result say that a randomized guess has been individually certified. A rule that insists on evidence for each endorsement can buy more often. If the first reference costs at least $c$, the bound implies expected expenditure of at least $c[\gamma-\delta/\rho]_+$ on references alone.

```

## F003 · A noisy reference

[Lines 638–657](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L638-L657)

```tex
\subsection{When a purchased signal may be wrong}

Consider a single opportunity to observe a finite signal $z$ with known law $K_{wz}$. Within a known class, assume that given the state the signal is independent of the cheap history and policy randomness, and no further informative observations are available. Let $x_a$ again be the unassisted endorsement mass. For a purchase probability $q$, let $y_{za}$ be $q$ times the probability of endorsing $a$ after signal $z$, averaged over histories on the purchase branch. The overall endorsement mass at $a$ is
\[
 h_{wa}=x_a+\sum_z K_{wz} y_{za}.
\]
\begin{proposition}[One imperfect reference]\label{prop:signal}
For a finite class, the minimum purchase probability is the optimum of the following linear program, with all variables nonnegative:
\begin{align}
 \text{minimize}\quad &q \nonumber\\
 \text{subject to}\quad
 &\sum_a x_a+q\le 1,\qquad \sum_a y_{za}\le q\quad\text{for each }z, \label{eq:signal}\\
 &\sum_a h_{wa}\ge\gamma,\qquad\sum_{a\notin A_w}h_{wa}\le\delta
       \quad\text{for each }w. \nonumber
\end{align}
Infeasibility means that even allowing a purchase on every run cannot meet both requirements with this information.
\end{proposition}
The first line of constraints allocates the mass remaining after abstention. The second measures completion and error under each possible signal law. To implement a feasible solution, use the unassisted masses first, and on a positive-mass purchase branch choose according to $y_{za}/q$ after observing $z$, abstaining with unused mass. This proves sufficiency. Averaging any policy over its common cheap histories gives the same variables, proving necessity. A signal whose rows coincide cannot improve the unassisted decision. Even a signal with distinct rows can be too noisy to meet the target.


```

## F005, F006 and F008 · List reduction, dual criterion and price

[Lines 658–702](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L658-L702)

```tex
\subsection{Designing a reference for the decision}

The reference need not identify the state. Suppose the designer can ask any one question with at most $k$ possible answers. The response is noiseless. The state is fixed before the policy draws its private coins. The question can depend on those coins. Its answer is the only additional information before the terminal decision. Without purchase the policy must act on the common history and private coins alone. For a list $S\subseteq\calA$ with $1\le |S|\le k$, a useful question is which action in the list is acceptable. If several qualify, return the first in a fixed ordering. If none qualifies, return the first anyway. The error event is exactly $S\cap A_w=\varnothing$. Define
\[
 \rho_k=\min_{\nu}\max_w\Prob_{S\sim\nu}\{S\cap A_w=\varnothing\},
\]
where $\nu$ ranges over distributions on these lists. In particular $\rho_1=\rho$.

\begin{theorem}[Designing the reference]\label{thm:menu}
For a known finite indistinguishable class, full completion and a fixed purchase probability $q$, the minimum worst-case error with one freely chosen $k$-answer question is
\begin{equation}
 \min_{\nu_1,\nu_k}
 \max_w\left\{(1-q)\Prob_{\nu_1}(S\cap A_w=\varnothing)
 +q\Prob_{\nu_k}(S\cap A_w=\varnothing)\right\},
 \label{eq:list}
\end{equation}
where $\nu_1$ selects singletons and $\nu_k$ lists of size at most $k$.
\end{theorem}

\begin{proof}
Condition on all random choices and the cheap history at the time of purchase. Without purchase the policy returns one action. With purchase, each possible answer leads to one action, hence the range contains at most $k$ actions. The policy must err whenever this list misses $A_w$. The law of the list before receiving an answer is common across states. Conversely the question constructed above realizes exactly this error for any chosen list.
\end{proof}

A perfect $k$-answer measurement therefore exists exactly when $k$ actions together cover the states. The paid branch is a randomized coverage problem, related to maximin reach under randomized seeding~\cite{becker}. Here we can also change the action taken without a measurement. This freedom matters when the two branches struggle on different states.

\paragraph{Joint versus separate design.}
Let $f_j(\lambda)$ be the smallest probability of missing an acceptable action with a list of size at most $j$ when the state has distribution $\lambda$. Let $J$ be the risk in~\eqref{eq:list}, $S$ the smallest risk when each lottery must be minimax on its own branch, and $H=(1-q)\rho_1+q\rho_k$ the sum of the weighted worst-case errors.
\begin{proposition}\label{prop:joint}
For $0<q<1$, $J\le S\le H$. Equality $J=H$ holds exactly when a state distribution maximizes both $f_1$ and $f_k$. Strict inequality $J<H$ alone need not imply $J<S$.
\end{proposition}
Restricting the lotteries gives the first inequality. Taking the worst state separately on each branch gives the second. By finite game duality $J=\max_\lambda\{(1-q)f_1(\lambda)+qf_k(\lambda)\}$. Compactness gives a maximizer. It attains $H$ exactly when both terms attain their individual maxima. Appendix~\ref{app:joint} gives a case with $J=S<H$ and a test for $J<S$.

\begin{theorem}[Cost of separate design]\label{thm:sharp}
Under Theorem~\ref{thm:menu}, let $x=1-\rho_1$, $y=1-\rho_k$, and require success at least $t$ in every state, where $x<t\le y$ and $k\ge2$. Let $q_J$ and $q_S$ be the minimum purchase probabilities under joint and separately minimax design, respectively, allowing the best tie breaking. Then
\[
 1\le \frac{q_S}{q_J}\le \frac{1}{1-(1-1/k)^{k-1}} .
\]
For every $k$ the upper bound is a sharp supremum over finite classes. In absolute terms,
\[
 q_S-q_J\le q_J(1-q_J)\le 1/4.
\]
The constant $1/4$ is sharp already for a bit at fixed target $t=3/4$.
\end{theorem}
A bit can nearly halve the number of purchases. This relative limit requires infrequent purchases. The largest absolute saving arises elsewhere, when a joint policy buys on half the cases. The two limits follow by testing the same policy against two different adversaries. One makes any single action unreliable. The other makes a list of $k$ actions unreliable. Appending random actions to a single choice connects these adversaries (Appendix~\ref{app:sharp}).

```

## F009 · Finite-sample validity

[Lines 708–727](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L708-L727)

```tex
\subsection{A finite-sample decision rule}

The purchase calculation describes what information is needed. To endorse an action on the basis of actual readings, we also need to account for sampling noise. Suppose there are $L$ channels, including references. Each supplies an independent stream of Gaussian readings with known standard deviation $\sigma_e$ and fixed mean. Each channel, including a reference, has a known direction $\phi_e$ and a mean of the affine form in~\eqref{eq:compatible}. For the first $n$ observations of channel $e$ use the radius
\begin{equation}
 r_e(n)=\frac{\sigma_e}{\sqrt n}\,
 \Phi^{-1}\!\left(1-\frac{\delta}{2L n(n+1)}\right),
 \label{eq:radius}
\end{equation}
where $\Phi$ denotes the standard normal distribution function. In~\eqref{eq:compatible} substitute the sample mean and increase $B_e$ by $r_e(n)$. Omit channels with no observations. An unbiased reference has $B_e=0$.

At each look, intersect the observed constraints. Require a nonempty set and return only an action that itself passes every comparison in~\eqref{eq:lp}. Otherwise continue within budget or abstain.

\begin{proposition}\label{prop:cs}
Under the independent Gaussian streams above with finite $L$, known $\sigma_e>0$, $0<\delta<1$, $\Delta\in D$, fixed valid bias limits and nonanticipating sampling, the probability of ever endorsing an unacceptable action is at most $\delta$.
\end{proposition}
The Gaussian tail probability allocated to each count is $\delta/(Ln(n+1))$. Summing over counts and channels bounds the probability of any miss by $\delta$, regardless of the order of queries. On the complementary event the actual discrepancy stays feasible throughout, so the returned action satisfies~\eqref{eq:answers}. This elementary confidence sequence~\cite{howard2021} gives error control under the model. It supplies no lower bound on completion.

Returning to the binary gap model, the same geometry gives a forecast before choosing whether to buy. Given an interval $I$ for the cheap mean, call the cheap measurement sufficient at population level if $\min_{m\in I}|m|+\eps\ge B$, and insufficient if $\max_{m\in I}|m|+\eps<B$. Otherwise leave the forecast open. This tests whether a common acceptable action exists at the true mean. It does not authorize acting without learning which action that is.


```

## Additional proofs and near-indistinguishability

[Lines 929–969](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L929-L969)

```tex
\section{Extended theory and proofs}
\label{app:theory}

\subsection{Computing the game without enumerating physical states}

Let $\calW$ be states with a common cheap observation law and $\calA$ a finite set of actions. In state $w$ the acceptable set $A_w$ contains the actions within $\eps$ of the best utility. For a lottery $\pi$ on actions, its worst error is the largest row of $L\pi$. Write $L_{wa}=\ind\{a\notin A_w\}$. One row for each distinct pattern suffices. With $\mathbf{1}$ a vector of ones, the primal program minimizes $r$ subject to $L\pi\le r\mathbf{1}$, $\pi\ge0$ and $\mathbf{1}^{\top}\pi=1$. The dual is
\[
 \rho=\max_{\lambda\in\mathcal P(\calW)}\ \min_a\sum_w\lambda_w L_{wa},
\]
where we choose one representative state per pattern. Equality follows from finite linear programming duality. A proposed lottery and an adversarial distribution with the same objective certify the answer without relying on a particular optimizer. If $\rho=0$, every action with positive mass in an optimal lottery belongs to every $A_w$. Conversely a common action yields a point mass with zero loss. These arguments also justify the zero case of Theorem~\ref{thm:purchase}.

There is a useful alternative interpretation. Let $F_w$ be the set of actions excluded in state $w$. Put nonnegative weights on actions so that the weight of every $F_w$ is at most one. For $\rho>0$ the largest possible total weight is $1/\rho$. Indeed, scaling an optimal lottery by $1/\rho$ gives a feasible packing. Conversely a packing of mass $M>0$ normalizes to a lottery of worst-case error at most $1/M$. This gives another derivation of the unassisted mass budget $\delta/\rho$.

In the affine model, the utility is $u_a+v_a^\top\Delta$ and $D(m)$ contains discrepancies that can give cheap means $m$ after allowing the bias bounds. We can compute the maximal excluded sets directly. Fix a proposed excluded subset $F$ and, for each $a\in F$, choose a challenger $b(a)$. Maximize a common slack $t\le1$ over $\Delta\in D(m)$ subject to
\[
 u_{b(a)}-u_a+(v_{b(a)}-v_a)^\top\Delta\ge\eps+t,\qquad a\in F .
\]
A positive optimum for any assignment witnesses simultaneous exclusion. Conversely any state excluding $F$ supplies challengers and a positive minimum slack over this finite set. Keeping only maximal feasible $F$ suffices since the weights are nonnegative. The test is exact, potentially exponential, and treats a tie at the tolerance as acceptable. One must distinguish infeasibility from a feasible optimum of zero. With a nonlinear approximation, uniform remainder bounds can enlarge the feasible comparison intervals. The resulting robust test can be conservative if the remainders are coupled. It cannot justify a sharp lower bound unless the conflicting worlds are actually attainable.

\subsection{Nearly indistinguishable states}

Fix a policy, a finite horizon and a baseline state $w_0$. Let the transcript include the decision to buy or, if the policy terminates without purchase, its answer or abstention. Suppose the total variation distance from the baseline transcript law to each other state's law is at most $\eta$. Let $Q$ denote purchase and $x_a$ the baseline probability of endorsing $a$ without purchase. Require completion at least $\gamma$ and unconditional error at most $\delta$ in each state. For any $w$ the event of endorsing outside $A_w$ without buying has baseline probability at most $\delta+\eta$, since its probability in $w$ is at most $\delta$. Normalizing the positive unassisted mass gives $\rho\sum_a x_a\le\max_w\sum_{a\notin A_w}x_a\le\delta+\eta$. Completion gives $\gamma\le\Prob_{w_0}(Q)+\sum_a x_a$. Thus
\[
 \Prob_{w_0}(Q)\ \ge\ [\gamma-(\delta+\eta)/\rho]_+
 \quad (\rho>0).
\]
This is a bound on the baseline purchase probability. Other states can have different rates. The comparison must stop before reading the reference.

For the Gaussian specialization require identical initial side-information laws and identical conditional laws of all transitions other than the cheap readings. An initial variable that reveals the state would invalidate this step. Suppose the cheap readings are conditionally independent Gaussians of known channel variances. If the mean difference divided by the corresponding standard deviation never exceeds $d$ in absolute value, each conditional observation contributes at most $d^2/2$ to relative entropy. The policy's conditional randomization is common. Padding after stopping by fixed symbols and using the chain rule, at most $T$ cheap observations contribute at most $Td^2/2$. Pinsker's inequality gives $\eta\le\min(1,d\sqrt T/2)$. This explains why small departures from equality can matter over a long horizon.

\subsection{What a noisy reading buys}
\label{app:price}

Take the two hypotheses $g=-0.2$ and $g=0.4$, with identical cheap laws and a single independent reference distributed as $N(g,0.22^2)$. The loss is one if the chosen action loses more than $\eps$ and zero otherwise. For $0\le\eps<0.2$ the correct answers are disjoint. At full completion the exact minimum worst-case error for purchase probability $q$ is
\[
 (1-q)/2+q\,\Phi(-0.3/0.22).
\]
To see this, use equal prior probabilities. No unassisted answer has average error below one half. On the paid branch the likelihood ratio crosses one at the midpoint $0.1$, and the two error probabilities coincide. A fair coin without the reference and this threshold with it attain the average lower bound in both states. At $\eps=0.05$ the error at $q=1$ is about $0.086$. For $\eps\ge0.2$ the positive action works in both states, so the minimum error is zero. The result concerns a single reference and a known two-state class. The sequential certification experiment allows many more states and repeated purchases.

For the separate price comparison, assume a positive true gap $g$, cheap mean $m$ and equal noise levels $\sigma$. The alternatives under which choosing the positive action is wrong have $g'<-\eps$. At unit cheap cost assume all $g'$ in that range and every bias in $[-B,B]$ are possible. The cheap means fill $(-\infty,B-\eps)$. Taking the squared distance to its closure gives the information for this channel. The infimum of Gaussian relative entropy from the cheap law to those alternatives is $[m+\eps-B]_+^2/(2\sigma^2)$. For a reference of cost $c$ the corresponding information per unit cost is $(g+\eps)^2/(2c\sigma^2)$. At $g=m=0.10$, $B=0.10$ and $\eps=0.05$, equality gives $c=9$. Reflection covers a negative gap. This calculation compares pure channels. A finite stopping threshold, overshoot and pilot cost can all move the observed crossover.

```

## F006 · Joint and separate optima

[Lines 970–988](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L970-L988)

```tex
\subsection{When a binary instrument is worth buying}
\label{app:joint}

For the restricted problem let $M_j$ be the polytope of lotteries on lists of length at most $j$ whose error is at most $\rho_j$ for every state. Replace the minimization defining $f_j(\lambda)$ by a minimum over $M_j$ to get $f_j^M(\lambda)$. Finite minimax duality over the vertices of these polytopes gives $S=\max_\lambda[(1-q)f_1^M(\lambda)+q f_k^M(\lambda)]$. Equivalently, $J<S$ exactly when no pair in $M_1\times M_k$ has weighted error at most $J$ in every state. This gives a linear feasibility test that allows optimal tie breaking.

\paragraph{Why comparing bounds is insufficient.}
Split ten actions into groups $X,Y$ of five. Include two states accepting exactly $X$ and $Y$, respectively. For every choice of one action in $X$ and three in $Y$, add a state excluding just those four. Include the reflected exclusions too. Uniform singleton sampling is minimax with risk $1/2$, certified by the first two states. A uniformly sampled cross-group pair has risk $3/25$. Under the uniform distribution on the added states a cross-group pair misses with probability $3/25$ and a same-group pair misses with probability $3/20$. Thus the cross-group rule is minimax. At $q=1/4$ these two rules give worst error $3/8$ on the first two states and $0.33$ on the others. The equal mixture of the first two states proves $J\ge3/8$. Hence $J=S=0.375$ while $H=0.405$.

\paragraph{Strict improvement over separate policies.}
Consider $n\ge3$ ordinary states and one special state. Only $a_0$ serves the special state, and ordinary state $i$ accepts every ordinary action except $a_i$. Use zero-one utility with tolerance zero. Compare full completion with error at most $1/n$. Let $p$ be the probability that a list contains $a_0$. A singleton misses the special state with probability $1-p$ and misses an average ordinary state with probability $p+(1-p)/n$. A two-action list has the same special error and ordinary error at least $p/n$ on average. The latter follows because a list with $a_0$ has room for just one ordinary action. Uniform choices among ordinary actions, without replacement, achieve each average simultaneously on all ordinary states.

Balancing the two errors separately yields
\[
 \rho_1=\frac{n}{2n-1},\qquad \rho_2=\frac{1}{n+1}.
\]
In each optimum the special-state error equals the worst-case value, since the opposing linear bounds cross at a unique $p$. Hence independently minimax branches incur exactly $(1-q)\rho_1+q\rho_2$, even when we choose their tie breaking. The best purchase probability under this restriction is $(\rho_1-1/n)/(\rho_1-\rho_2)$.

For the joint optimum use a uniform prior over all $n+1$ states as a lower-bound witness. A singleton misses at least two states. A pair misses at least one. Thus worst-case error is at least $(2-q)/(n+1)$, forcing $q\ge(n-1)/n$. Equality follows by choosing a uniform ordinary action without purchase and using a list of $a_0$ and a uniform ordinary action with purchase. At $q=(n-1)/n$ the special state fails exactly on the unassisted branch. Each ordinary state fails whenever its own action was sampled, with probability $1/n$. For $n=3$ the joint rate is $2/3$ and the separate rate is $16/21$. For $n=20$ it gives a $5\%$ error target with joint purchase probability $0.95$ versus $0.9949$ for the separately optimized design. In the four-state example, any full-label price strictly between $3/2$ and $12/7$ reverses the preferred instrument when the bit costs one. On the measured workflow grid we found no such gain at $q\in\{1/4,1/2,3/4\}$. The strict advantage here is a constructed example.

```

## F008 · Sharpness, fixed target and compression

[Lines 989–1051](https://github.com/AI-MathPhys/geometry-of-scientific-evidence/blob/8d8dba572225da56b8d371f19bec9cda3690f0b9/papers/02-bayesian-calibration/paper/main.tex#L989-L1051)

```tex
\subsection{Sharp bounds on savings from coordination}\label{app:sharp}

\begin{proof}[Proof of Theorem~\ref{thm:sharp}]
The unassisted minimax rule hits every acceptable set with probability at least $x$. Drawing it $k$ times independently and discarding duplicates gives $y\ge 1-(1-x)^k$. Mixing separately optimal branches thus gives $q_S\le(t-x)/(y-x)$. Against a least favorable prior for single actions, each action succeeds with probability at most $x$. The union bound limits any list to $\min(kx,1)$. Consequently
\[
 q_J\ge \frac{t-x}{\min((k-1)x,1-x)},\qquad
 \frac{q_S}{q_J}\le \frac{\min((k-1)x,1-x)}{1-(1-x)^k-x}.
\]
Here $0<x<1$ by finiteness, nonempty acceptable sets and $t>x$. Up to $x=1/k$ the ratio on the right increases because its denominator is concave and vanishes at zero. Above $1/k$ it equals $1/[1-(1-x)^{k-1}]$, which decreases. Evaluating at the junction proves the bound. The lower bound follows by inclusion of policies.

\emph{Why the bound is sharp.}
Fix $k$. Divide $kn$ actions into $k$ colors of equal size, with $n$ a sufficiently large multiple of $k$. Each pure state accepts one whole color. Include every mixed state accepting exactly $r=n/k+1$ actions in each color. The pure states force $x=1/k$ and every optimal singleton rule allocates $x$ to each color. Set $t=r/n$. Uniform singleton sampling attains $t$ on all mixed states. A paid list drawing one action uniformly and independently from each color hits every pure state and attains at least $t$ on mixed states. Hence $q_J=(t-x)/(1-x)$.

To control ties, let $m=n-r\ge k$. Under the uniform distribution on mixed states, a list with $d_i$ distinct actions of color $i$ misses with probability
\[
 \prod_{i=1}^{k}\prod_{j=0}^{d_i-1}\frac{m-j}{n-j}.
\]
The factors decrease strictly with $j$. Adding an action reduces the product, as does moving one from a smaller nonempty group to an equally large or larger group. Thus only lists of $k$ distinct actions of one color attain the largest average mixed-state success $M$. Uniformly choosing a color and then such a list gives success $M$ on every mixed state. We have $y<M$, since attaining $M$ would force all lists to be monochromatic, giving average pure-state success $x<y$.

If every pure state had slack under an optimal paid rule, mixing in a little of this monochromatic lottery would improve the minimum. Some pure state therefore binds for every paid optimum. On that state every optimal singleton rule has success $x$, forcing $q_S=(t-x)/(y-x)$ even with favorable tie breaking. Finally, $1-(1-x)^k\le y\le M$ and the displayed product gives $M\to1-(1-1/k)^k$ as $n\to\infty$. The claimed ratio follows.
\end{proof}

\paragraph{A bound at the actual purchase rate.}
In the limiting family $q_J$ tends to zero. A near doubling therefore need not imply a large absolute saving. The following refinement quantifies the distinction. Write $j=q_J$, $s=q_S$ and $u_0=(1-1/k)^{k-1}$. Then
\[
 s-j\ \le\ \frac{j(1-j)u_0}{ju_0+(1-j)(1-u_0)}
 \ \le\ j(1-j).
\]
For a bit this implies $s/j\le 2-j$. In particular the saving cannot exceed one quarter of all cases. We do not claim sharpness at a fixed positive rate.

To prove the refinement, take $a=1-x$, $u=a^{k-1}$, $A=y-x>0$, $m=\min((k-1)x,a)$ and $s_0=(t-x)/A$. The singleton prior above gives $s\le s_0\le jm/A$. Now consider a least favorable prior for lists of size at most $k$. If a fixed action succeeds with probability $z$ under this prior, appending $k-1$ independent draws from an optimal singleton rule gives success at least $1-(1-z)u$. This cannot exceed $y$. Thus the unassisted rule of the joint policy succeeds with probability at most $1-(1-y)/u$ under the same prior. Its paid rule achieves at most $y$, giving
\[
 t\le y-(1-j)(1-y)(1-u)/u,\qquad
 s_0\le 1-(1-j)(a/A-1)(1-u)/u.
\]
Use $1/A\ge s_0/(jm)$ in the last inequality. With $h=a(1-u)/m$, rearrangement gives
\[
 \frac{s_0}{j}-1\le\frac{(1-j)(1-h)}{ju+(1-j)h}.
\]
For $x\le1/k$, $h=(a+\cdots+a^{k-1})/(k-1)$. Both $u$ and $h$ decrease with $x$, so the bound increases. For $x\ge1/k$, $h=1-u$ and the bound decreases. At $x=1/k$ we obtain the stated expression. Finally $u_0\le1/2$ follows from $(1+1/(k-1))^{k-1}\ge2$.


\subsection{A sharp absolute saving at a fixed target}\label{app:absolute}
The quarter bound can be approached while keeping the service target at $t=3/4$ and the joint purchase rate at $1/2$. For even $n\ge4$ introduce two states $A_0,A_1$ and states $B(S,b_0,b_1)$ for every $n/2$-element subset $S$ of $\{1,\ldots,n\}$ and every pair of bits. Action $X_i$ succeeds on both $A$ states and on the $B$ states with $i\in S$. Action $Y_{gb}$ succeeds on $A_g$ alone among the two $A$ states and on the $B$ states with $b_g=b$.

Every action succeeds on half the $B$ states, and a uniform $X$ guarantees at least this success everywhere. Thus $x=1/2$ and reaching the target requires purchase at least half the time. On purchase choose a fair $g$ and offer the matched pair $\{Y_{g0},Y_{g1}\}$. This succeeds on every $B$ state and half the time on each $A$ state. Mixing it equally with the uniform $X$ rule gives $q_J=1/2$.

For distinct $X$ actions the probability of missing a uniform $B$ state is
$d=(n-2)/(4(n-1))$. Put $p=2d/(1+2d)$ and assign prior mass $p$ uniformly to the $A$ states and the rest uniformly to the $B$ states. Distinct $X$ pairs and matched $Y$ pairs both miss with probability $p/2=(1-p)d$. A mixed pair or two $Y$ actions from different groups miss on a quarter of the $B$ states, which is already enough for this lower bound. Shorter lists do no better. A lottery choosing a uniform distinct $X$ pair with probability $1-p$ and a uniform matched pair otherwise misses with probability $p/2$ in every state. Since the prior has full support, every optimal paid rule must attain this error everywhere.

The unaided optimum has success $1/2$ on average over $B$ under every tie breaking. Hence $q_S=(1/4)/(1/2-p/2)=1/2+d$. The saving $d$ tends to $1/4$. Even allowing each branch worst-case error up to $\eta$ above its own minimum, average paid error on $B$ is at least $p/2-p\eta/(1-p)$ by the same prior. The relaxed separate rate therefore satisfies
\[
 q_{S,\eta}\ \ge\ \frac{1/4}{1/2-p/2+p\eta/(1-p)}.
\]
For $n=6$ the game has ten actions and 82 states. The separate rate is $0.70$ and remains above $0.692$ at $\eta=0.01$. This example has a fixed positive gap even under approximate branch optimization.

\subsection{What a compressed reference must retain}

For a finite class write $H_a=\{w:a\in A_w\}$. A deterministic $k$-answer question partitions the states into at most $k$ cells. If every cell lies in some $H_a$, its answer resolves the decision. Conversely every family of at most $k$ covering sets yields a partition by assigning each state to the first covering set containing it. This proves the cover characterization even with ties. At zero error and full completion, randomization cannot rescue an inadequate list size because there are finitely many lists and every positive-mass list must cover every state.

At tolerance $0.025$ on the workflow table, one configuration can serve both Seal tools and ToolAlpaca. ToolBench and WebShop each require separate actions. The three domains ToolAlpaca, ToolBench and WebShop have disjoint acceptable sets. Under a uniform distribution over these three domains any two-action list fails on at least one. Choosing two of the three representative actions uniformly realizes the lower bound $1/3$. With three answers the risk is zero. These observations are about a decision using the given payoff table. They do not imply that an arbitrary binary sensor can implement the best partition.


```
