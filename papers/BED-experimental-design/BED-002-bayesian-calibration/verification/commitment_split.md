# The price of committing to a question or to a decision

## Finite model

There are \(K\) labels. State \(i\) has correct label \(i\) and specifies a joint law for a finite observation \(M\) and a reply \(H\) in the label set. Assume \(\Pr_i(H\ne i)\le e\) for each state. The reply need not be conditionally independent of the observation. A purchase, made before seeing the reply, supplies one bit \(Q(H)\). The question may depend on \(M\) and private coins. The agent must issue a decision in either branch. The purchase coin is independent, with rate \(b\). All success inequalities are statewise. No additional mean constraint is imposed.

Let \(x,y\) be optimal minimum success without and with compulsory purchase. Fix \(x<t\le y\) and let \(j=J\) be the least rate attaining \(t\). Finiteness gives a compact simplex of randomized plans in each branch and hence attainment. A zero-weight branch may be completed by any feasible standalone policy.

* \(S_\eta\) imposes conditional success floors \(x-\eta,y-\eta\) on the deployed free and paid rules.
* \(R\) requires the purchased question distribution at each observation to coincide with that of some compulsory policy attaining at least \(y-e\) in every state. Both decoders can be refitted. Equivalently, for some eligible lottery \(\pi_m\), the purchased mass of question \(q\) is \(b\pi_m(q)\).
* The thinned version \(R_T\) allows masses \(w_m(q)\le\pi_m(q)\) with \(\sum_q w_m(q)=b\) at every observation. A purchase may depend on the sampled question but cannot depend on its answer. The normalized deployed question distribution at positive rate is \(w_m/b\). This definition distinguishes conditional distributions from joint masses.

Because the free and paid branches may randomize independently at each observation, any thinned rule with constant marginal rate can be implemented in the unrestricted joint problem by sampling the normalized paid distribution after the purchase coin. Thus \(J\le R_T\le R\).

## Question reuse

**Theorem.** If \(y-t>e\), then
\[
1\le R_T/J\le R/J\le\frac{y-t}{y-t-(1-j)e}.
\]
For perfect replies \(R=J\), even at \(t=y\).

**Proof.** At each observation independently couple a deterministic realization of an optimal compulsory plan to one of a joint optimum. Include the potential decoder outputs for both answers in the private coins. Each paid decoder has at most two possible outputs. Join its two labels by an edge when distinct. A graph of at most two edges has a two-coloring. Ask for the color of the reported label. Each decoder returns its own candidate of that color, ignoring the answer for a singleton. On \(H=i\), every formerly correct decision stays correct. On the remaining event the loss is at most one. This is a one-sided dominance argument. It does not require all success vectors to be incidence vectors of pairs.

The resulting shared lottery admits compulsory success at least \(y-e\). Its joint plan retains success at least \(t-je\) because purchase was independent. Mix the compulsory plan into the joint one with probability
\[
\lambda=\frac{je}{y-t-(1-j)e}.
\]
The denominator exceeds \(je\), so this mixture is feasible. Its success is at least \(t\) and its rate is \(j+(1-j)\lambda\). Both paid plans have the same conditional question law, which is preserved by the mixture. Division by \(j>0\) proves the bound. At zero noise the common lottery already preserves both optima without mixing. ∎

## Decoder commitment

**Theorem.** For perfect replies, \(K\ge3,\ t=1/2,\ 0\le\eta\le1\), over all instances with \(x<t\le y\),
\[
\frac1{32}\min(K,1/\eta)\le \sup S_\eta/J\le \min(K-1,1/\eta).
\]
Read \(1/0\) as infinity.

**Upper bound.** Add a uniformly random different label to the free decision. A perfect bit distinguishes the resulting pair. Thus \(y-x\ge (1-x)/(K-1)\). Mixing standalone policies gives \(S_\eta\le(t-x)/(y-x)\), while \(j\ge(t-x)/(1-x)\). For the second bound, if \(j\ge\eta>0\), use \(S_\eta\le1\). Otherwise let \(U,V\) denote the joint free and paid success vectors and \(Y\) an optimal compulsory vector. From \((1-j)U+jV\ge t\) obtain \(U_i\ge t-j>x-\eta\). The paid rule \(\eta V+(1-\eta)Y\) meets its floor. At \(b=j/(j+(1-j)\eta)\), its combined success is the weighted average of the original joint vector and \(Y\) with unnormalized weights \(\eta,j(1-\eta)\). Hence \(b\le j/\eta\).

**Lower bound.** Write \(n=K-2\), with labels \(A_0,A_1,B_1,\ldots,B_n\). For \(1/n<p\le1/2\), state \(A_g\) emits a common A symbol with probability \(1-p\), otherwise a uniform symbol \((g,i)\). State \(B_i\) emits a revealing symbol with probability \(1/2-p\), a common B symbol with probability \(1/2\), and each \((g,i)\) with probability \(p/2\).

Let \(z\) be the average probability of guessing \(A_g\) on \((g,i)\). The average free successes within each group obey
\[
a\le (1-p)/2+pz,\qquad b\le1/2+1/(2n)-pz.
\]
Uniform guesses at shared symbols and the complementary choice \(B_i\) on overlaps attain both bounds equally within groups. Balancing gives \(x=1/2-(p-1/n)/4\). The best paid success averages are \(1,1/2+1/n\). At the common B symbol any deterministic binary decoder can be correct for at most two labels, and uniformly drawing a pair attains that average in every B state. Elsewhere the bit resolves the two candidates, or is unnecessary. Thus \(y=1/2+1/n\).

Summing the mixed group constraints and then attaining equality by \(pz=(p-j/(1-j))/2\) gives
\[
j=\frac{p-1/n}{1+p+1/n}.
\]
For \(n\ge16,\eta\le1/32\), set \(p=5/n+4\eta\). Then \(x=1/2-\eta-1/n\). The free floor on A and \(a+b\le 2x\) imply \(b\le1/2-1/n\). Even optimal paid B success forces purchase at least half the time. Equality follows with \(a=x-\eta,b=x+\eta\) and the same paid policy. In particular, the lower bound needs only the free floor. It gives
\[
S_\eta/J=(1+6/n+4\eta)/(8(\eta+1/n)).
\]
Since \(n\ge K/2\), this is at least \(\min(K,1/\eta)/24\). In the other parameter ranges the minimum is at most 32 and the trivial ratio one suffices. Feasible examples there have three indistinguishable labels and all others revealed. ∎

**Matched noise.** Let \(e=\eta=1/(4n)\) in this family. For any reply satisfying that error bound, the paid witness loses at most \(e\) per class. Before this loss its advantage over the joint free witness in each state was at least \(1/n\). Raising the joint rate to \(4j/3\) therefore suffices. The new compulsory optimum is at least \(1/2+3/(4n)\), so the reuse bound is at most \(3/2\). The two-output B ceiling still forces \(S_\eta\ge1/2\). Thus \(S_\eta/J'\ge3/(8j)\) for the noisy joint optimum \(J'\). This allows strictly positive noise shrinking with \(n\). It makes no claim of divergence for fixed noise.

## Exact witnesses and scope

For the six-label decoder example take \(n=4,p=1/2,\eta=1/64\). The free floor implies \(b\le29/64\) while paid B success is at most \(3/4\). This forces \(S_\eta\ge3/19\). Choosing \(z=11/32\) attains it. The unconstrained rate is \(1/7\), giving a ratio \(21/19\).

For a noisy example, B and C always share an observation. A joins it with probability \(5/13\) and is otherwise revealed. A and B are interchanged in the reply with probability \(1/20\) each, while C is reported correctly. At \(t=3/5\) the B,C sum forces \(j\ge1/5\), attained by asking whether the reply is C and guessing B or C uniformly for free. A succeeds on its revealing observation alone.

On the common symbol every deterministic paid success vector is dominated by BC, AC or AB, with respective successes \((0,1,1),(1,0,1),(19/20,19/20,0)\). To see the last case, success on both A and B with no C output requires separating the two reply labels. The reverse decoder is dominated by the forward one. If the question does not separate them and outputs no C, one of the first two strategies dominates. A singleton is covered by the same argument. In particular the weight assigned to AB in this dominating representation never exceeds the original separating mass.

For mixing weights \(u,v,w\), the best possible class errors are bounded below by \((5/13)(u+w/20),v+w/20,w\). A common error ceiling \(D\) therefore implies \(1\le18D/5+9w/10,\ w\le D\). The optimum \(D=2/9\) is attained at \((17/30,19/90,2/9)\). Eligibility allows \(D=49/180\), forcing separating mass at least \(1/45\), achieved by \((53/75,61/225,1/45)\). Use the C question for BC and AC and the B question for AB. Any separating question loses at least \(1/20\) in the B,C success sum since a C reply shares its bit with either A or B. The B,C sum is then at most \(2-1/900\) on purchase. This forces \(R\ge180/899\). Refit to B and C, assigning unconditional free mass \(2/5\) to B and the rest of the free mass to C, to attain the bound. Thinning can buy only C questions at rate \(1/5\), so \(R_T=J\) while \(R/J=900/899\).

## Scope of the reply model

The question-reuse proof also works when \(H\) can take values outside the label set in a measurable space with measurable label singletons. Extend each coloring by assigning every other reply color zero. This affects only the event already charged to the error bound. For this extension we require each randomized question to be jointly measurable in its private seed and the reply. We specify a shared question by an explicit common sampling procedure. No evaluation map on a space of all questions is needed.

Here is why the two optima used in the proof still exist. For fixed \(m\), write \(\nu_i(B)=P_i(M=m,H\in B)\) and \(\mu=\sum_i\nu_i\). A symbol of zero total mass can be discarded. Condition on the ordered pair of decoder outputs, which is chosen before the reply using private coins. The probability of bit one at reply \(h\) is now a measurable function \(f(h)\in[0,1]\). Conversely every such function is realized by comparing \(f(h)\) to a private uniform draw. For this pair the vector of paid successes is affine in the moments \((\int f\,d\nu_i)_i\). Their feasible set is compact. Indeed \(0\le f\le1\) defines a weak-star closed subset of the unit ball of \(L^\infty(\mu)\), compact by Banach–Alaoglu, and the densities \(d\nu_i/d\mu\) lie in \(L^1(\mu)\). Each moment is therefore weak-star continuous. Mixing over finitely many output pairs and summing over finitely many observations preserves compactness. Including the free simplex and the purchase rate gives attainment of \(y\) and \(J\). The constructed common lottery itself uses only finitely many colorings, so the upper bound is achieved or improved by a feasible reuse plan even if the constrained price is defined as an infimum.

The results allow unrestricted prediction-dependent questions. They do not imply that a fixed mask, a binding mean safeguard, adaptive purchasing or an arbitrary noisy instrument has the same guarantee. The [Lean companion](../lean/CommitmentSplit.lean) certifies the pair construction and scalar steps. The policy reductions above are analytic proofs. The [exact checker](check_commitment_split.py) tests the two rational examples and the parameterized family.
