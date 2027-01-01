# Research Proposal: Calibration-Preserving Logit-Space Contrastive Alignment under Long-Tailed Imbalance and Positive-Unlabeled Mismatches

**Author:** Aurélien Pélissier (2026)
**Affiliation / Repository:** AI-MathPhys · [`https://github.com/AI-MathPhys/calibrated-logica`](https://github.com/AI-MathPhys/calibrated-logica)

---

## 1. Executive Summary & Positioning Beyond Prior Work

Multimodal biological foundation models must simultaneously serve two distinct downstream roles: **(i) discriminative cross-modal alignment & interaction scoring** (e.g., ranking ligand–protein binding, TCR–peptide recognition, or drug–transcriptome response via Pointwise Mutual Information $\mathrm{PMI}(x, y)$), and **(ii) calibrated generative & evolutionary likelihood modeling** (e.g., zero-shot mutation-effect prediction $\Delta \log p_\theta(x^{\mathrm{mut}} \mid y) - \log p_\theta(x^{\mathrm{wt}} \mid y)$, de novo molecule/sequence generation, and uncertainty quantification).

### 1.1 Explicit Positioning Beyond LOGICA (`arXiv:2606.18703`)
**LOGICA** (Shao, Chen, Patel, Pélissier, Rodríguez Martínez, Nov 2026) introduced *native-head-preserving logit-space contrastive alignment* ($\mathcal{L}_{\mathrm{LogiCL}}$) for discrete biological language models, showing that scoring pairs directly through bidirectional native LM conditional log-probabilities $\mathrm{sim}(x, y) = r_\theta(x \mid y) + r_\phi(y \mid x)$ avoids the modality collapse and projection-head bottlenecks of CLIP-style embedding alignment across protein–ligand, TCR–peptide, and drug-resistance tasks.

However, LOGICA left four fundamental statistical-theory and mixed-modality questions unresolved. **Calibrated-LogiCL** attacks these four open problems directly:

| Research Axis | LOGICA (`arXiv:2606.18703`) | Unsolved Statistical / Structural Gap | Calibrated-LogiCL Solution |
|---|---|---|---|
| **1. Calibration vs. Alignment** | Hybrid $\mathcal{L}_{\mathrm{MLM}} + \lambda \mathcal{L}_{\mathrm{CL}}(\beta(r_\theta + r_\phi))$ | Unanchored native logits conflate $\mathrm{PMI}(x, y)$ with $\log p_X(x) + \log p_Y(y)$; increasing $\beta$ or $\lambda$ strictly distorts marginals & corrupts mutation ranking. | **Theorem 1:** Reference-Anchored PMI Gauge $\Delta r_\theta(x\mid y) = r_\theta(x\mid y) - r_{\mathrm{ref}}^X(x)$ uniquely recovers exact $\mathrm{PMI}(x, y)$ with **zero** marginal calibration drift for all $\lambda \ge 0$. |
| **2. PU False Negatives & Long Tails** | In-batch / shuffled synthetic negatives | Sparse biological assays contain hidden positives at rate $\pi^+ > 0$ (hard ceiling $-\log \pi^+$) and obey Zipfian skew starving rare scaffolds/contexts. | **Theorem 2:** Exact PU-debiased & propensity-weighted Calibrated-LogiCL removes ceiling compression and equalizes tail Fisher curvature without biasing PMI. |
| **3. Negative Sampling Efficiency** | Passive shuffling ($q_{\mathrm{neg}} = p_X \otimes p_Y$) | Popularity-shuffled negatives give $O(p_X p_Y) \to 0$ coverage to rare pairs; uniform negatives waste budget on easy background pairs. | **Theorem 3:** Globally convex A-optimal NCE experimental design yields exact water-filling active mismatches $q_{\mathrm{neg}}^*$, reducing rare-context variance by $3\times$ vs. shuffling. |
| **4. Mixed Continuous–Discrete** | Discrete token vocabularies only | Raw continuous log-densities $\log p_\theta(x \mid y)$ shift by $-\log|\det J_T(x)|$ under rescaling/log1p and suffer heteroscedastic variance hacking ($\sigma_y$ collapse/explosion). | **Theorem 4:** Radon–Nikodym Reference-Anchored LogiCL $\log \frac{p_\theta(x\mid y)}{p_{\mathrm{ref}}^X(x)}$ cancels Jacobians identically ($<10^{-13}$), enabling scale- and diffeomorphism-invariant gene-expression × perturbation alignment. |

### 1.2 Relationship to Broader Literature
- **InfoNCE / CLIP / SigLIP** (van den Oord et al., 2018; Radford et al., 2021; Zhai et al., 2023): Align separate embedding spaces via inner products $f(x)^\top g(y)$ through discarded projection heads. Although InfoNCE recovers PMI up to additive constants (Poole et al., 2019), it provides no calibrated conditional generative distribution $p_\theta(x \mid y)$ and cannot score zero-shot mutations without a separate LM head.
- **DPO / SimPO / ORPO** (Rafailov et al., 2023; Meng et al., 2024; Hong et al., 2024): DPO uses a log-probability ratio $\log \frac{\pi_\theta(y\mid x)}{\pi_{\mathrm{ref}}(y\mid x)}$ for *unidirectional* preference ranking in RLHF. Our Reference-Anchored PMI Gauge generalizes this reference-ratio principle to **bidirectional multimodal joint distributions** where $p_{\mathrm{ref}}^X(x)$ and $p_{\mathrm{ref}}^Y(y)$ are *unconditional marginals* (naturally available from massive unimodal biological pretraining corpora such as ESM/Evo/ChemBERTa), establishing exact equivalence between the Bayes-optimal contrastive ratio and the calibrated conditional generative model.
- **Debiased Contrastive Learning & nnPU** (Chuang et al., 2020; Elkan & Noto, 2008; du Plessis et al., 2015; Kiryo et al., 2017): Chuang et al. (2020) debiased InfoNCE in embedding space against class-collision false negatives. We derive the exact pointwise PMI ceiling compression law for native-head LogiCL, embed nnPU debiasing and propensity weighting directly into simplex-normalized conditional heads, and uncover a *simplex-bounded stabilization effect* when $\hat{\pi}^+ > \pi^+$.
- **Optimal Noise Distributions for NCE** (Gutmann & Hyvärinen, 2012; Chehab, Gramfort & Hyvärinen, 2022): Chehab et al. characterized optimal NCE noise for 1D/unweighted parameter estimation. Theorem 3 extends this to **long-tailed multimodal parametric PMI estimation with rare-context target matrices $M$**, proving global convexity of $\mathrm{Tr}(M \mathcal{I}_F(q)^{-1})$ over the simplex and deriving an exact KKT water-filling solver.

---

## 2. Formal Theory: Theorems 1–4 & Proof Sketches

Let $\mathcal{X}, \mathcal{Y}$ denote two modalities with ground-truth joint law $p(x, y) > 0$, marginals $p_X(x), p_Y(y)$, conditionals $p(x \mid y), p(y \mid x)$, and Pointwise Mutual Information
$$\mathrm{PMI}(x, y) := \log \frac{p(x, y)}{p_X(x)\, p_Y(y)} = \log \frac{p(x \mid y)}{p_X(x)} = \log \frac{p(y \mid x)}{p_Y(y)}.$$
A bidirectional native-head model parameterizes normalized conditionals $p_\theta(\cdot \mid y) \in \Delta(\mathcal{X})$ and $p_\phi(\cdot \mid x) \in \Delta(\mathcal{Y})$ with log-probabilities $r_\theta(x \mid y) = \log p_\theta(x \mid y)$ and $r_\phi(y \mid x) = \log p_\phi(y \mid x)$. Denote the conditional generative loss $\mathcal{L}_{\mathrm{MLM}}(\theta, \phi) = \mathbb{E}_{p}[ -r_\theta(x \mid y) - r_\phi(y \mid x) ]$, the binary logistic NCE contrastive risk with negative ratio $\nu > 0$ and proposal $q_{\mathrm{neg}}$:
$$\mathcal{L}_{\mathrm{NCE}}(u;\, p, q_{\mathrm{neg}}, \nu) := \mathbb{E}_{p}\!\left[\log(1 + \nu e^{-u(x,y)})\right] + \nu \, \mathbb{E}_{q_{\mathrm{neg}}}\!\left[\log(1 + \nu^{-1} e^{u(x,y)})\right],$$
and the induced model marginals $\bar{p}_\theta(x) := \sum_y p_Y(y) p_\theta(x \mid y)$, $\bar{p}_\phi(y) := \sum_x p_X(x) p_\phi(y \mid x)$.

---

### Theorem 1 (Bayes-Optimal Solution, Alignment–Calibration Tradeoff & Reference-Anchored PMI Gauge)

Consider a finite coupled distribution $p(x, y) > 0$ with negative proposal $q_{\mathrm{neg}} = p_X \otimes p_Y$.

1. **(Exact Stationarity & Inevitable Calibration Drift of Unanchored LogiCL).** Let $\mathcal{L}_{\mathrm{LogiCL}}(\theta, \phi; \beta, \lambda) = \mathcal{L}_{\mathrm{MLM}}(\theta, \phi) + \lambda \, \mathcal{L}_{\mathrm{CL}}(\beta s_{\mathrm{unanch}} - b)$ with unanchored score $s_{\mathrm{unanch}}(x, y) = r_\theta(x \mid y) + r_\phi(y \mid x)$, $\beta > 0$, $\lambda > 0$, and $\mathcal{L}_{\mathrm{CL}} \in \{\mathcal{L}_{\mathrm{NCE}}, \mathcal{L}_{\mathrm{InfoNCE}}\}$.
   - In the unidirectional InfoNCE case ($s = r_\theta$), the exact Bayes-optimal conditional $p_\theta^*(x \mid y)$ satisfies the pointwise fixed-point law
     $$p_\theta^*(x \mid y) + \lambda \beta \, \frac{p_X(x)\, p_\theta^*(x \mid y)^\beta}{\sum_{x'} p_X(x')\, p_\theta^*(x' \mid y)^\beta} = (1 + \lambda \beta)\, p(x \mid y),$$
     which at $\beta = 1$ admits the closed form $p_\theta^*(x \mid y) = \frac{(1 + \lambda)\, p(x \mid y)}{1 + (\lambda / Z_1(y))\, p_X(x)}$ — systematically suppressing frequent tokens ($p_X(x) > Z_1(y)$) and inflating rare tokens ($p_X(x) < Z_1(y)$).
   - In the bidirectional case, the true calibrated conditionals $(p(\cdot\mid\cdot), p(\cdot\mid\cdot))$ are a stationary point of $\mathcal{L}_{\mathrm{LogiCL}}$ at canonical PMI scale $\beta = \frac{1}{2}$ **if and only if** both $p_X$ and $p_Y$ are strictly uniform. Whenever $p_X$ or $p_Y$ is non-uniform, any $\lambda > 0$ induces strictly positive marginal and conditional calibration drift $\mathrm{KL}(p_X \| \bar{p}_\theta^*) + \mathrm{KL}(p_Y \| \bar{p}_\phi^*) > 0$ and $\mathbb{E}[\mathrm{KL}(p \| p_\theta^*)] > 0$, worsening monotonically as $\beta$ increases above $\frac{1}{2}$.

2. **(Zero-Drift Exact PMI Recovery via Reference-Anchored PMI Gauge).** Fix frozen marginal references $r_{\mathrm{ref}}^X(x) = \log p_X(x)$, $r_{\mathrm{ref}}^Y(y) = \log p_Y(y)$, and define
   $$\Delta r_\theta(x \mid y) := r_\theta(x \mid y) - r_{\mathrm{ref}}^X(x), \qquad \Delta r_\phi(y \mid x) := r_\phi(y \mid x) - r_{\mathrm{ref}}^Y(y),$$
   $$s_{\mathrm{anch}}(x, y) := \frac{1}{2}\big(\Delta r_\theta(x \mid y) + \Delta r_\phi(y \mid x)\big).$$
   Then for **every** contrastive weight $\lambda \ge 0$ (and even with $\mathcal{L}_{\mathrm{MLM}} \equiv 0$ under directional anchoring $\frac{1}{2}\mathcal{L}_{\mathrm{NCE}}(\Delta r_\theta) + \frac{1}{2}\mathcal{L}_{\mathrm{NCE}}(\Delta r_\phi)$), the **unique** global minimizer of $\mathcal{L}_{\mathrm{CalLogiCL}} = \mathcal{L}_{\mathrm{MLM}} + \lambda \, \mathcal{L}_{\mathrm{NCE}}(s_{\mathrm{anch}})$ is $(p_\theta^*, p_\phi^*) = (p(\cdot\mid\cdot), p(\cdot\mid\cdot))$, achieving **simultaneously**:
   - Exact PMI recovery: $\Delta r_\theta^*(x \mid y) = \Delta r_\phi^*(y \mid x) = s_{\mathrm{anch}}^*(x, y) = \mathrm{PMI}(x, y)$;
   - Exact conditional & marginal calibration: $\mathrm{KL}(p(\cdot\mid y) \| p_\theta^*(\cdot\mid y)) = 0$ and $\mathrm{KL}(p_X \| \bar{p}_\theta^*) = \mathrm{KL}(p_Y \| \bar{p}_\phi^*) = 0$.

**Proof Sketch.** Differentiating $\mathcal{L}_{\mathrm{NCE}}(u; p, q_{\mathrm{neg}}, \nu)$ w.r.t. $u(x, y)$ yields $-p(x, y)\frac{\nu e^{-u}}{1 + \nu e^{-u}} + \nu q_{\mathrm{neg}}(x, y)\frac{\nu^{-1} e^u}{1 + \nu^{-1} e^u} = 0 \iff u^*(x, y) = \log \frac{p(x,y)}{q_{\mathrm{neg}}(x,y)} = \mathrm{PMI}(x, y)$ (strictly convex in $u$). For Symmetric InfoNCE, $\mathcal{L}^{(Y\to X)}(u) = \mathbb{E}_y[\mathrm{KL}(p(\cdot\mid y) \| \tilde{p}_X(\cdot\mid y))] + \text{const}$ yields the same characterization up to an additive constant $C$. At the true conditionals, $s_{\mathrm{unanch}}(x, y) = 2\,\mathrm{PMI}(x, y) + \log p_X(x) + \log p_Y(y)$; thus $\beta s_{\mathrm{unanch}} - b = \mathrm{PMI} \iff (2\beta - 1)\mathrm{PMI} + \beta(\log p_X + \log p_Y) = b$, which at $\beta = 1/2$ requires $\log p_X + \log p_Y = \text{const}$ (uniformity). Conversely, at the true conditionals, $\Delta r_\theta = \Delta r_\phi = s_{\mathrm{anch}} = \mathrm{PMI}$ **simultaneously** attains the unique global minimum of $\mathcal{L}_{\mathrm{MLM}}$ and the unconstrained global minimum of $\mathcal{L}_{\mathrm{NCE}}$; moreover $p_X(x) e^{\mathrm{PMI}(x,y)} = p(x\mid y)$ lies automatically on the probability simplex, proving uniqueness even at $\mathcal{L}_{\mathrm{MLM}} = 0$ under directional anchoring. $\square$

*Corollary 1.1 (Reference Misspecification Bound).* If $p_{\mathrm{ref}}^X \neq p_X$ with $\mathrm{KL}(p_X \| p_{\mathrm{ref}}^X) \le \varepsilon$, the residual score shift at the true conditionals is $\log(p_X / p_{\mathrm{ref}}^X)$, bounding first-order calibration drift smoothly by $O(\varepsilon)$ (zero whenever unimodal pretraining accurately matches the marginal).

---

### Theorem 2 (PU False-Negative Compression, Exact Debiasing & Long-Tail Propensity Invariance)

Suppose positives follow $p^+(x, y)$, clean background negatives follow $p^-(x, y) = p_X(x) p_Y(y)$ with $\mathrm{PMI}^*(x, y) = \log \frac{p^+(x,y)}{p^-(x,y)}$, and the observed synthetic negative pool is PU-contaminated at rate $\pi^+ \in [0, 1)$:
$$q_U(x, y) = \pi^+ \, p^+(x, y) + (1 - \pi^+) \, p^-(x, y).$$

1. **(Exact False-Negative Ceiling Compression Law).** Naive NCE / Calibrated-LogiCL trained against $q_U$ converges to the biased score
   $$s_{\mathrm{naive}}^*(x, y) = \mathrm{PMI}^*(x, y) - \log\!\left(1 - \pi^+ + \pi^+ e^{\mathrm{PMI}^*(x, y)}\right) < -\log \pi^+ \qquad \forall (x, y).$$
   In particular, strong biological interactions ($\mathrm{PMI}^* \gg 0$) are compressed against a hard upper ceiling $-\log \pi^+$, while negative interactions are shifted upward by $-\log(1 - \pi^+)$.

2. **(Unbiased PU-Debiased & Propensity-Weighted Calibrated-LogiCL).** For any strictly positive propensity weight function $w(x, y) > 0$ (e.g., tempered inverse propensity $w_\alpha(x, y) \propto (p_X(x) p_Y(y))^{-\alpha}$) and assumed prior $\hat{\pi}^+ \in [0, 1)$, define
   $$\mathcal{L}_{\mathrm{PW\text{-}PU}}(s;\, w, \hat{\pi}^+) := \mathbb{E}_{p^+}\!\left[w(x,y)\left(\ell^+(s) - \frac{\nu \hat{\pi}^+}{1 - \hat{\pi}^+} \ell^-(s)\right)\right] + \frac{\nu}{1 - \hat{\pi}^+} \mathbb{E}_{q_U}\!\left[w(x,y)\, \ell^-(s)\right],$$
   where $\ell^+(u) = \log(1 + \nu e^{-u})$ and $\ell^-(u) = \log(1 + \nu^{-1} e^u)$.
   - When $\hat{\pi}^+ = \pi^+$, $\mathcal{L}_{\mathrm{PW\text{-}PU}}(s;\, w, \pi^+) = \mathbb{E}_{p^+}[w \ell^+(s)] + \nu \mathbb{E}_{p^-}[w \ell^-(s)]$ identically; the pointwise factor $w(x, y) > 0$ cancels at stationarity, yielding **exact** Bayes-optimal recovery $s^*(x, y) = \mathrm{PMI}^*(x, y)$ while multiplying tail curvature $H(x, y) = \frac{\nu p^+ p^-}{p^+ + \nu p^-}$ by $w(x, y)$ to eliminate rare-context $L_2$/capacity starvation.
   - Under prior misspecification $\hat{\pi}^+ \neq \pi^+$, the unconstrained stationary score obeys
     $$s^*(x, y; \hat{\pi}^+) = \mathrm{PMI}^*(x, y) - \log\!\left(\frac{1 - \pi^+}{1 - \hat{\pi}^+} + \frac{\pi^+ - \hat{\pi}^+}{1 - \hat{\pi}^+} e^{\mathrm{PMI}^*(x, y)}\right).$$
     For $\hat{\pi}^+ < \pi^+$ (underestimation), the denominator stays strictly positive everywhere and bias decreases monotonically as $\hat{\pi}^+ \uparrow \pi^+$. For $\hat{\pi}^+ > \pi^+$ (overestimation), pairs exceeding $e^{\mathrm{PMI}^*} \ge \frac{1 - \pi^+}{\hat{\pi}^+ - \pi^+}$ yield negative effective negative density, requiring non-negative PU stabilization (nnPU / cell-density flooring); notably, native simplex normalization $p_\theta(\cdot\mid y) \in \Delta(\mathcal{X})$ automatically bounds $\Delta r_\theta(x \mid y) \le -\log p_X(x)$, preventing unbounded divergence.

**Proof Sketch.** Substitute $q_U = \pi^+ p^+ + (1 - \pi^+) p^-$ into the effective negative density $\frac{q_U - \hat{\pi}^+ p^+}{1 - \hat{\pi}^+} = \frac{(\pi^+ - \hat{\pi}^+) p^+ + (1 - \pi^+) p^-}{1 - \hat{\pi}^+}$. Setting the pointwise derivative $w(x, y) \frac{-p^+ + q_{\mathrm{eff}} e^s}{1 + \nu^{-1} e^s} = 0$ immediately yields all three identities. $\square$

---

### Theorem 3 (Globally Convex Variance-Optimal Active Mismatch / Hard-Negative Sampling)

Consider a smooth parametric PMI model $s_\theta(x, y) = \theta^\top \phi(x, y)$ ($\theta \in \mathbb{R}^D$) estimated from $n_+$ positives drawn from $p(x, y)$ and $n_- = \nu n_+$ negatives drawn from a proposal $q_{\mathrm{neg}} \in \Delta(\mathcal{X} \times \mathcal{Y})$ via proposal-corrected Calibrated-LogiCL NCE:
$$\widehat{\mathcal{L}}(\theta;\, q_{\mathrm{neg}}) = \widehat{\mathbb{E}}_{p}\!\left[\ell^+\!\left(s_\theta - \log \tfrac{q_{\mathrm{neg}}}{p_X p_Y}\right)\right] + \nu \, \widehat{\mathbb{E}}_{q_{\mathrm{neg}}}\!\left[\ell^-\!\left(s_\theta - \log \tfrac{q_{\mathrm{neg}}}{p_X p_Y}\right)\right].$$

1. **(Proposal-Invariant Consistency & Exact Fisher Matrix).** For any strictly positive $q_{\mathrm{neg}}$, $\hat{\theta}$ is consistent for $\theta^*$ (exact PMI recovery) with NCE Fisher information matrix
   $$\mathcal{I}_F(q_{\mathrm{neg}}) = \sum_{x, y} \frac{\nu \, p(x, y) \, q_{\mathrm{neg}}(x, y)}{p(x, y) + \nu \, q_{\mathrm{neg}}(x, y)} \, \phi(x, y) \phi(x, y)^\top \in \mathbb{S}_{++}^D.$$
2. **(Global Convexity & Exact KKT Water-Filling Active Mismatches).** For any target evaluation matrix $M = \sum_{x, y} \omega(x, y) \phi(x, y) \phi(x, y)^\top \succeq 0$ (e.g., $\omega$ focused on rare contexts $y \in \mathcal{Y}_{\mathrm{rare}}$), the A-optimal asymptotic MSE functional
   $$\mathcal{V}(q) := \mathrm{Tr}\!\left(M \, \mathcal{I}_F(q)^{-1}\right)$$
   is **globally convex** over the probability simplex $\Delta(\mathcal{X} \times \mathcal{Y})$. Its global minimizer $q_{\mathrm{neg}}^*$ satisfies the exact KKT water-filling fixed-point equation
   $$q_{\mathrm{neg}}^*(x, y) = \frac{1}{\nu}\left(\sqrt{\frac{\nu \, h_{q^*}(x, y)}{\eta}} - 1\right)_+ p(x, y), \qquad h_q(x, y) := \big\| M^{1/2} \mathcal{I}_F(q)^{-1} \phi(x, y) \big\|_2^2,$$
   where $\eta > 0$ normalizes $\sum_{x, y} q_{\mathrm{neg}}^*(x, y) = 1$. In the saturated tabular limit ($\phi(x,y) = e_{x,y}$), this collapses identically to $q_{\mathrm{neg}}^*(x, y) \propto \sqrt{\omega(x, y)}$.

**Proof Sketch.** Each scalar harmonic weight $f_{x,y}(q) = \frac{\nu p q}{p + \nu q}$ satisfies $f''_{x,y}(q) = \frac{-2\nu^2 p^2}{(p + \nu q)^3} < 0$, so $q \mapsto \mathcal{I}_F(q)$ is matrix-concave. By Schur complements, $A \mapsto \mathrm{Tr}(M A^{-1})$ is matrix-convex and matrix-decreasing on $\mathbb{S}_{++}^D$; hence the composition $\mathcal{V}(q)$ is convex. Differentiating gives $-\frac{\partial \mathcal{V}}{\partial q(x,y)} = \frac{\nu p(x,y)^2}{(p(x,y) + \nu q(x,y))^2} h_q(x,y)$. Imposing simplex KKT conditions $-\frac{\partial \mathcal{V}}{\partial q(x,y)} \le \eta$ with equality on $\mathrm{supp}(q^*)$ solves directly for the water-filling formula. $\square$

---

### Theorem 4 (Coordinate-Invariant Mixed Continuous–Discrete Alignment via Radon–Nikodym Ratios)

Let $x \in \mathbb{R}^G$ be a continuous modality (e.g., gene expression) with Lebesgue density $p(x \mid y)$ and marginal $p_X(x)$, coupled to a discrete modality $y \in \mathcal{Y}$ with pmf $p(y \mid x)$ and marginal $p_Y(y)$. Let $\tilde{x} = T(x)$ be any $C^1$-diffeomorphism with Jacobian determinant $|\det J_T(x)| > 0$ (including affine rescaling $\tilde{x} = c \cdot x$ with $|\det J_T| = c^G$ and nonlinear gene-wise normalization such as $\log(1 + x)$ or $\mathrm{asinh}$).

1. **(Coordinate Failure & Variance Hacking of Unanchored Mixed LogiCL).** Under $\tilde{x} = T(x)$, the unanchored mixed score shifts pointwise by $-\log|\det J_T(x)|$:
   $$s_{\mathrm{naive}}(\tilde{x}, y) = \log p_\theta(\tilde{x} \mid y) + \log p_\phi(y \mid \tilde{x}) = s_{\mathrm{naive}}(x, y) - \log |\det J_T(x)|.$$
   - Without a learnable bias, affine rescaling shifts logits by $-G \log c$, collapsing contrastive decision boundaries and inducing severe heteroscedastic variance hacking ($\hat{\sigma}_y$ inflating or collapsing to offset $-G \log c$).
   - Even *with* a learnable scalar bias $b$, unanchored alignment remains distorted by the non-constant marginal log-density $\log p_X(x)$ (inducing severe variance hacking across heteroscedastic clusters) and fails to cancel $x$-dependent Jacobians $-\log |\det J_T(x)|$ under nonlinear transforms.

2. **(Exact Diffeomorphism Invariance of Radon–Nikodym Reference-Anchored LogiCL).** Define the Radon–Nikodym log-ratio gauge
   $$\Delta r_\theta(x \mid y) := \log \frac{p_\theta(x \mid y)}{p_{\mathrm{ref}}^X(x)} = \log \frac{\mathrm{d}\mathbb{P}_{\theta, X \mid Y=y}}{\mathrm{d}\mathbb{P}_{\mathrm{ref}, X}}(x), \qquad \Delta r_\phi(y \mid x) := \log \frac{p_\phi(y \mid x)}{p_{\mathrm{ref}}^Y(y)},$$
   $$s_{\mathrm{RN}}(x, y) := \frac{1}{2}\big(\Delta r_\theta(x \mid y) + \Delta r_\phi(y \mid x)\big).$$
   Under any pushforward diffeomorphism $\tilde{x} = T(x)$:
   - The Jacobian factor $|\det J_T(x)|^{-1}$ cancels **identically** in $\Delta r_\theta(\tilde{x} \mid y) = \Delta r_\theta(x \mid y)$, rendering $s_{\mathrm{RN}}(\tilde{x}, y)$ and $\mathcal{L}_{\mathrm{NCE}}(s_{\mathrm{RN}})$ strictly diffeomorphism-invariant;
   - The continuous NLL shifts only by the parameter-independent constant $\mathbb{E}[\log|\det J_T(x)|]$, making the entire joint optimization landscape $\mathcal{L}_{\mathrm{NLL}} + \lambda \mathcal{L}_{\mathrm{NCE}}(s_{\mathrm{RN}})$ **exact-equivariant**;
   - When $p_{\mathrm{ref}}^X = p_X$ and $p_{\mathrm{ref}}^Y = p_Y$, $(p_\theta^*, p_\phi^*) = (p(\cdot\mid\cdot), p(\cdot\mid\cdot))$ is the unique global minimizer for every $\lambda \ge 0$, recovering exact conditional means $\mu_y$, exact heteroscedastic variances $\Sigma_y$ (zero variance hacking), and exact $\mathrm{PMI}(x, y)$.

**Proof Sketch.** By change of variables, $p_{\tilde{X}\mid Y}(\tilde{x}\mid y) = p_{X\mid Y}(x\mid y)|\det J_T(x)|^{-1}$ and $p_{\tilde{X}}(\tilde{x}) = p_X(x)|\det J_T(x)|^{-1}$; taking the ratio cancels $|\det J_T(x)|^{-1}$ pointwise. By Bayes' rule, $\log \frac{p(x\mid y)}{p_X(x)} = \log \frac{p(y\mid x)}{p_Y(y)} = \mathrm{PMI}(x, y)$, so both $\mathcal{L}_{\mathrm{NLL}}$ and $\mathcal{L}_{\mathrm{NCE}}(s_{\mathrm{RN}})$ share the exact same unique global minimum $(p(\cdot\mid\cdot), p(\cdot\mid\cdot))$. $\square$

---

## 3. Planned Real Biological Benchmark Suite

Following full theoretical verification on controlled synthetic distributions (see [PRELIMINARY_RESULTS.md](https://github.com/AI-MathPhys/calibrated-logica/blob/42d6886d031f619f80017f445f536b738fc53441/docs/PRELIMINARY_RESULTS.md)), we will execute three biological benchmarks directly targeting Theorems 1–4:

1. **LINCS L1000 Transcriptional Perturbation Alignment (Theorems 2 & 4):**
   - *Modalities:* Continuous 978-landmark gene expression profiles $x \in \mathbb{R}^{978}$ (evaluated across raw fluorescence, quantile-normalized, z-scored, and nonlinear $\mathrm{asinh}$/$\log(1+x)$ scales) paired with discrete small-molecule SMILES strings $y$.
   - *Reference $p_{\mathrm{ref}}^X(x)$:* Unconditional flow/VAE or neural energy density trained on DMSO control + massive unpaired expression corpus; discrete $p_{\mathrm{ref}}^Y(y)$ from ChemBERTa/SELFIES LM.
   - *Audits:* Cross-normalization retrieval invariance, heteroscedastic variance calibration of generated post-perturbation profiles, and PU-debiased retrieval when unmeasured compound–cell pairs contaminate in-batch negatives.
2. **Perturb-seq / sci-Plex Single-Cell Response Alignment (Theorems 3 & 4):**
   - *Modalities:* Continuous single-cell transcriptomes (PCA/HVGs) paired with discrete CRISPR guides / dose-annotated perturbations exhibiting strong long-tailed cell-count imbalance.
   - *Audits:* Rare-perturbation PMI RMSE and active mismatch sample efficiency ($q_{\mathrm{neg}}^*$ vs. in-batch shuffling and uniform negatives) across fixed GPU forward-pass budgets.
3. **Rare-Scaffold BindingDB / ChEMBL Calibration Audit (Theorems 1 & 2):**
   - *Modalities:* Discrete protein sequences (ESM-2 / ProtLM head) paired with discrete ligand SMILES (ChemLM head), directly extending LOGICA's benchmark setting.
   - *Audits:* Evaluate **both** interaction retrieval (rare-scaffold AUROC / enrichment factor) **and** native-head calibration preservation (zero-shot ProteinGym DMS mutation-effect Spearman $\rho$, token marginal KL drift, and perplexity degradation) comparing Unanchored LOGICA vs. Reference-Anchored + PU-Debiased Calibrated-LogiCL.

---

## 4. Honest Scope Boundaries & Failure Modes

Rigorous statistical theory must state exactly where guarantees break down:
1. **Reference Marginal Shift ($p_{\mathrm{ref}} \neq p_{\mathrm{marginal}}$):** Theorem 1's exact zero-drift guarantee assumes $p_{\mathrm{ref}}^X = p_X$ on the paired data distribution. If unimodal pretraining suffers severe covariate shift relative to the multimodal assay domain, $p_{\mathrm{ref}}$ should be adapted on the unpaired assay marginals (e.g., via cheap unlabeled fine-tuning) before freezing; otherwise a bounded $O(\mathrm{KL}(p_X \| p_{\mathrm{ref}}^X))$ bias remains.
2. **PU Prior Misspecification ($\hat{\pi}^+ \neq \pi^+$):** As proved in Theorem 2 and verified in Experiment 2, PU debiasing is sensitive to $\hat{\pi}^+$. Underestimation ($\hat{\pi}^+ < \pi^+$) is uniformly safe and strictly improves over naive training; overestimation ($\hat{\pi}^+ > \pi^+$) triggers negative effective negative density on high-PMI pairs and requires nnPU / simplex stabilization. Estimating a conservative lower bound on $\pi^+$ (via Elkan–Noto or KM1/KM2 mixture-proportion estimators) is therefore recommended in practice.
3. **Pilot Estimation Noise in Active Mismatch Sampling:** Theorem 3's water-filling proposal $q_{\mathrm{neg}}^*$ requires an estimate $\hat{p}$ of the joint distribution. On ultra-sparse pairs with zero pilot counts, a naive unfloored plug-in proposal can starve unvisited cells; incorporating a small defensive uniform mixture floor ($\epsilon_{\mathrm{floor}} \in [0.03, 0.05]$) preserves consistency with negligible asymptotic variance penalty ($< 0.3\%$ in our preliminary check).
4. **High-Dimensional Continuous Marginal Anchors:** In Theorem 4, exact closed-form $p_{\mathrm{ref}}^X(x)$ is straightforward in low/moderate dimensions or Gaussian/flow latent spaces, whereas raw $20{,}000$-gene single-cell count spaces require either normalizing-flow marginal anchors or score-based density-ratio parameterizations that share the exact same Jacobian-cancellation property.
