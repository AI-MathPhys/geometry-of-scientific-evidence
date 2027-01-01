# When the best question changes with the review budget

A specialist can be the best source of information on the cases we choose to send to review. A generalist can be the best source when every case is reviewed. The distinction persists even if the generalist can allocate reviews optimally and refit every decoder. In a finite example with just two possible decisions and four possible human responses, the difference in worst-class error reaches ten percentage points. This is an existence result. The [CIFAR-100N measurements](../cifar100/README.md) assess how much room there is for such a difference on a real archive.

## A population comparison

Fix a finite joint distribution of a true class $Y$, a machine observation $M$, and a human response $H$, with every class having positive probability. Before seeing an instance choose a single deterministic binary question $u(H)$ from a finite menu. Given $M=m$, request review with probability $q_m$. Make a terminal decision from $m$ alone or from $(m,u(H))$ after review. Allow arbitrary randomized decoders. No further information arrives. A common ceiling on the average class error is feasible without review. Expected review cost is at most $b\in[0,1]$.

Let $T_u(b)$ be the minimum possible maximum class error for question $u$. Write $A(b)=\min_u T_u(b)$ and $R(b)=\min_{u\in S}T_u(b)$ for adaptive refitting on a fixed nonempty subset $S$ of the questions optimal at full review. Put $P=A(1)$. The set $S$ can implement a secondary tie rule. The numerical example below has a unique fully paid optimum up to bit complementation.

For a target maximum error $t$, let $C_u(t)$ be the minimum expected review cost for that question under both error constraints, with value $+\infty$ if infeasible. These costs are linear programs. Let $x_{ma}$ be the free action mass and $z_{mja}$ the paid action mass for bit $j$. Require nonnegative masses with $\sum_a x_{ma}=1-q_m$ and $\sum_a z_{mja}=q_m$ for each possible bit. Then class $y$ has success probability

$$
\sum_m P(m\mid y)x_{my}+
\sum_{m,j}P(m,u(H)=j\mid y)z_{mjy}.
$$

Here $P(\cdot\mid y)$ denotes a conditional probability. The scalar $P$ denotes the full-review optimum. The expected cost is $\sum_m P(m)q_m$. Dividing masses by the branch probabilities recovers valid decoders on positive-mass branches. Zero-mass branches can be arbitrary. Compactness gives attainment for every feasible target.

**Threshold.** The exact condition for equality is $\min_{u\in S} C_u(A(b))\le b$. Indeed, a feasible restricted policy at that target cannot beat the unrestricted optimum, and any attaining restricted optimum proves feasibility. In particular let $b_S=\min_{u\in S} C_u(P)$ and $b_A=\min_u C_u(P)$. The gap is strictly positive on $[b_A,b_S)$ and vanishes on $[b_S,1]$. It can also be positive below $b_A$. This inverse characterization assumes known population channels. Estimating which question to use from finite samples requires a separate analysis.

For $b_S>0$ and zero-review risk $T_0$, the gap satisfies

$$
0\le R(b)-A(b)\le R(b)-P
\le \max(0,1-b/b_S)(T_0-P).
$$

To see this, choose a restricted question attaining $b_S$. For $b<b_S$, randomize between its policy and the best free policy with probabilities $b/b_S$ and $1-b/b_S$. Both meet the average ceiling. The maximum class error of the mixture is bounded by the same mixture of maximum errors. For $b\ge b_S$, the restricted question attains $P$. When $b_S=0$ there is equality everywhere. Requiring an exact expected budget gives the same optimum because extra reviews may be discarded while preserving the original action probabilities. This uses the absence of additional restrictions on the decoders.

## An exact example with all binary questions available

Let $Y$ be a fair bit. The machine reveals only a type, hot with probability $p$, cold otherwise, independent of $Y$. Conditional on class and type, the response consists of two independent bits $(U,V)$. On hot cases $U=Y$, while on cold cases $U$ is a fair coin. On both types $V$ is correct with probability $(1+d)/2$. Assume $0<p<d<1$ and an average-error ceiling of at least $1/2$. A fixed Boolean function of $(U,V)$ is selected before seeing the type. The question cannot depend on the type. The routing decision and the decoder can.

**Claim.** The optimal errors over all questions and over the paid-optimal question with refitted routing and decoders are

$$
 A(b)=\frac{1-\max\{\min(b,p),bd\}}2,\qquad
 R(b)=\frac{1-bd}2.
$$

**Proof.** Given a type, let $D$ denote the absolute difference of the two probabilities of observing answer one under the two classes. Under equal priors, the best mean classification error for this answer is $(1-D)/2$, by adding the smaller class mass in each answer cell. Worst-class error is at least the mean. The type and the review event alone have zero discrimination. Thus for reviewed masses $x$ on hot and $y$ on cold cases, the worst-class error is at least $(1-xD_{\rm hot}-yD_{\rm cold})/2$.

The two coordinate questions attain these mean bounds in both classes by guessing fairly when unreviewed and returning the observed bit otherwise. Their best reviewed discrimination masses are $\min(b,p)$ and $bd$. For $U$, spend on hot cases first. For $V$, only the total matters.

It remains to exclude every other Boolean question. Up to complement, a two-cell event on the four response pairs is a coordinate or parity. Parity has zero discrimination because flipping the class flips both bits in distribution. For a one-cell event, let $r$ be the discrimination of $U$ on the given type, either one or zero. Its answer probability difference has absolute value $|\pm r\pm d|/2$, by conditional independence. This is at most $(r+d)/2$. Its reviewed discrimination is therefore at most the average of the two coordinate discriminations for that allocation. Complements have the same discrimination and constant questions have zero. Thus no question improves the formula. At full review $d>p$ makes $V$ uniquely optimal up to complement. This proves both expressions.

The gap is positive exactly for $0<b<p/d$, with maximum $p(1-d)/2$ at $b=p$. For $p=1/2$ and $d=3/5$, refitting the best fully paid question gives error $0.35$ at half review. Joint design gives $0.25$. Both methods reach $0.20$ at full review and coincide from $5/6$ onward, even though neither reaches $0.20$ before full review. A fixed review probability independent of type makes $V$ optimal for every positive budget. The strict gap in this example comes from coupling question choice to the allocation.

An informative free predictor can be added by revealing the true class at zero cost on an independent fraction $1-\lambda$ of cases. The remaining cases are exactly the experiment above. For $0<\lambda\le1$, each risk becomes $\lambda$ times its original value at budget $\min(1,b/\lambda)$, since spending on a revealed case cannot improve its zero error. The free macro error is $\lambda/2$. A ceiling at or above that value still allows all the attaining policies.

## Why a budget sweep matters

The example has a single interval of improvement. In general there can be **arbitrarily many separate intervals**, even if the recorded response has only three possible values and every deterministic binary question is available. The [construction with all questions](triangle.md) builds on a [two-question argument](windows.md). In the smallest instance of the construction the improvement occurs only between review rates of $4/27$ and $32/99$. Testing at a single conventional budget can miss the entire benefit. A population example gives a reason to vary the budget prospectively. It cannot predict which tasks will respond.

## Scope and verification

A [separate analysis of conditional questions](lottery/README.md) considers what happens when a policy may choose a different question after seeing the machine prediction. An independent lottery can already implement every such policy at sufficiently small budgets. The analysis gives the exact feasibility criterion, an example with a sharp threshold and direct numerical checks.

The example is stylized. It assumes a fixed binary partition, a type observed before review, known response laws and a terminal decision. Allowing the partition to depend on the observed type changes the problem. Saturation of a development objective cannot certify saturation on held-out images. A priority claim would require a separate literature comparison.

The [exact arithmetic check](check.py) enumerates all 16 Boolean functions and 121 rational budgets at the stated parameter values. The argument above covers the continuous parameter family. The [Lean module](../../lean/RoutingWitness.lean) proves the rational gap formula's sign, sharp upper bound, attainment, example values and a comparison lemma for singleton bits. The reduction from response probabilities, the inverse-cost argument and the interval constructions are outside this formalization.

Run the following commands here. The two direct optimization checks require NumPy and SciPy.

```sh
python check.py
python windows.py
python triangle.py
lean +leanprover/lean4:v4.37.1 ../../lean/RoutingWitness.lean
```
