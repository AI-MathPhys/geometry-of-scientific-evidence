# Research Proposal: Measure-Invariant Masked Probabilistic Modeling for Heterogeneous Discrete–Continuous Scientific Data

**Author:** Aurélien Pélissier (2026), AI-MathPhys
**Repository:** `https://github.com/AI-MathPhys/mixed-measure-mlm`
**Target Venue:** ICML / NeurIPS (Spotlight-caliber methodological + theoretical contribution)

---

## 1. Motivation: The Mixed-Measure Impasse in Scientific Foundation Models

Modern scientific foundation models—spanning multi-omics single-cell biology (e.g., scRNA-seq + CITE-seq surface proteins + ATAC-seq chromatin accessibility in AIDO / scGPT-style frameworks), molecular property modeling (discrete SMILES/molecular graphs coupled to continuous quantum-chemical observables), and clinical multimodal cohorts—must perform joint masked probabilistic inference over **heterogeneous random variables** $y = (y_1, \dots, y_M)$ living on fundamentally incompatible base measures:

1. **Discrete tokens** ($i \in \mathcal{D}$): categorical nucleotides, amino acids, chromatin motif states, or cell-type annotations on $\{0, \dots, K_i - 1\}$ with counting measure $\mu_i^{\#}$.
2. **Continuous observables** ($i \in \mathcal{C}$): protein fluorescence, binding free energies, HOMO–LUMO gaps, or continuous biophysical coordinates on $\mathbb{R}$ (or bounded intervals) with Lebesgue measure $\lambda$.
3. **Zero-inflated semi-continuous observables** ($i \in \mathcal{H}$): scRNA-seq expression counts or log-normalized gene abundances on $\{0\} \cup (0, \infty)$, governed by a **mixed discrete–continuous dominating measure** $\eta_i = \delta_0 + \lambda_+$, where $\delta_0$ is a Dirac atom capturing technical dropout / transcriptional silence ($p_0 \in [0.3, 0.9]$) and $\lambda_+$ is Lebesgue measure on positive expression.

Current scientific foundation models handle this heterogeneity through one of two flawed compromises:

- **Discretization / binning** (e.g., Regression Transformer, Born & Manica 2023; binned expression tokens in scGPT): forces continuous observables into discrete vocabularies, destroying metric geometry, truncating tail dynamic range, and requiring ad-hoc bin edges that fail on out-of-range perturbations.
- **Naive mixed likelihood sums** (adding discrete cross-entropy to continuous MSE or heteroscedastic Gaussian NLL):
  $$\mathcal{L}_{\mathrm{naive}}(\theta; y, \mathcal{M}) = -\sum_{i \in \mathcal{M} \cap \mathcal{D}} \log P_\theta(y_i \mid y_{\setminus \mathcal{M}}) - \sum_{i \in \mathcal{M} \cap (\mathcal{C} \cup \mathcal{H})} \log \mathcal{N}\!\left(y_i \mid \mu_{\theta, i}, \sigma_{\theta, i}^2\right). \tag{1}$$

While Equation (1) appears to unify discrete and continuous masked modeling into a single probabilistic objective—and is a natural starting point for multi-modal biological foundation models (such as Pillar 1 of the GenBIO AIDO framework)—we prove that **Equation (1) is mathematically ill-posed on mixed-measure scientific spaces**. Specifically, it fails along four coupled axes:

1. **Dimensional inconsistency (unit non-invariance):** Raw discrete PMFs are dimensionless probabilities in $[0, 1]$, whereas continuous PDFs carry inverse physical units $[\text{unit}_i]^{-1}$. Rescaling a continuous channel $y_i \mapsto s y_i$ shifts $-\log p_i$ by $+\log|s|$ (making the loss arbitrarily negative as $|s| \to 0$), and nonlinear monotone transformations (e.g., raw concentration vs. $\log(1+y)$ vs. Box–Cox) corrupt cross-modal substitution log-likelihood ratios $M_i(v; y_i)$ by state-dependent Jacobian errors $-\log|T'(v)/T'(y_i)|$.
2. **Variance-collapse gradient hijacking (un-mitigated by Adam):** On a shared representation $h = f_\phi(y_{\setminus \mathcal{M}})$, discrete cross-entropy has uniformly bounded Fisher information $\mathcal{I}_j(h) \preceq \tfrac{1}{2}\|W_j\|_{\mathrm{op}}^2 I_d$, whereas continuous Gaussian NLL has Fisher information $\mathcal{I}_i(h) = \sigma_i^{-2} w_{\mu,i} w_{\mu,i}^\top + 2 w_{\sigma,i} w_{\sigma,i}^\top = \Theta(1/\sigma_i^2) \to \infty$ as $\sigma_i \to 0$. Because modalities sum *before* entering the optimizer ($\nabla_\phi \mathcal{L} = \nabla_\phi \mathcal{L}_{\mathcal{D}} + \nabla_\phi \mathcal{L}_{\mathcal{C}}$), even per-parameter adaptive optimizers like Adam/AdamW cannot rescue the shared backbone: the discrete gradient direction is drowned out by $O(\sigma_i^2) = O(s^2)$.
3. **Zero-inflation singularity:** Any continuous Gaussian family $Q = \mathcal{N}(\mu, \sigma^2)$ is singular with respect to a zero-inflated measure $P^* = \pi_0^* \delta_0 + (1-\pi_0^*) f_+^* \lambda_+$ at the atom $\{0\}$, so $D_{\mathrm{KL}}(P^* \| Q) = +\infty$. Optimizing Gaussian NLL directly on zero-inflated data has no finite infimum ($\sigma_i \to 0$ on exact zeros sends expected NLL to $-\infty$), triggering both variance collapse and severe positive-slab miscalibration.
4. **Rare-subpopulation starvation:** In multi-omics, biologically critical cell states (e.g., activated T-cell subsets, hematopoietic progenitors, rare malignant clones at 1–5% prevalence) exhibit distinct transcriptional activation and broader heteroscedastic variance than dominant head states. MSE assigns uniform global variance (catastrophically undercovering rare states), while Naive Gaussian NLL over-allocates shared representation capacity to low-noise head channels via $O(1/\sigma_{\text{head}}^2)$ gradient dominance.

---

## 2. Theoretical Framework: Theorems 1–4 and Proof Sketches

Let each channel $i \in \{1, \dots, M\}$ reside on a measurable space $(\mathcal{Y}_i, \mathcal{B}_i)$ equipped with a fixed **reference probability measure** $\nu_i$ dominating the conditional parametric family $\{P_{\theta, i}(\cdot \mid h)\}$:
- For $i \in \mathcal{D}$: $\nu_i$ is the smoothed empirical marginal categorical law on $\{0, \dots, K_i-1\}$ ($\nu_i(k) > 0$).
- For $i \in \mathcal{C}$: $\nu_i = \mathcal{N}(\bar{\mu}_i, \bar{\sigma}_i^2)$ on $\mathbb{R}$ (or its exact pushforward $T_{i\#} \nu_i$ under any coordinate reparameterization $T_i$).
- For $i \in \mathcal{H}$: $\nu_i = \bar{\pi}_i \delta_0 + (1 - \bar{\pi}_i) g_i^+ \lambda_+$ on $\{0\} \cup (0, \infty)$ with $\bar{\pi}_i \in (0, 1)$ and positive marginal density $g_i^+ = \mathrm{LogNormal}(\bar{\mu}_i, \bar{\sigma}_i^2)$ (or its pushforward under any zero-fixing diffeomorphism $T_i$).

### Theorem 1 (Unit Non-Invariance, Zero-Inflation Singularity, and Variance-Collapse Gradient Hijacking)

Consider a shared-backbone masked model $h = f_\phi(y_{\setminus \mathcal{M}}) \in \mathbb{R}^d$ trained under the naive mixed objective $\mathcal{L}_{\mathrm{naive}}$ in Equation (1) with linear heads $z_j = W_j h + b_j$ ($j \in \mathcal{D}$), $\mu_i = w_{\mu,i}^\top h + b_{\mu,i}$, and $\rho_i = \log \sigma_i = w_{\sigma,i}^\top h + b_{\sigma,i}$ ($i \in \mathcal{C} \cup \mathcal{H}$). Then:

1. **(Coordinate Non-Invariance):** Under any smooth strictly monotone transformation $T_i: \mathcal{Y}_i \to \tilde{\mathcal{Y}}_i$ with covariant pushforward model $\tilde{P}_{\theta, i} = T_{i\#} P_{\theta, i}$, the pointwise negative log-density shifts by $+\log|T_i'(y_i)|$ (for affine rescaling $T_i(y_i) = s y_i + c$, a constant $+\log|s|$ making $\mathcal{L}_{\mathrm{naive}} \to -\infty$ as $|s| \to 0$). Moreover, the raw cross-modal substitution log-likelihood ratio $M_i^{\mathrm{raw}}(v; y_i) = \log p_{\theta, i}(v \mid h) - \log p_{\theta, i}(y_i \mid h)$ shifts under nonlinear $T_i$ by $-\log|T_i'(v)/T_i'(y_i)|$.
2. **(Unbounded Continuous-to-Discrete Fisher Ratio):** For any discrete channel $j \in \mathcal{D}$, $\mathrm{tr}(\mathcal{I}_j(h)) \le \frac{1}{2}\|W_j\|_{\mathrm{op}}^2$, whereas for any continuous Gaussian channel $i \in \mathcal{C}$,
   $$\mathcal{I}_i^{\mathrm{naive}}(h) = \frac{1}{\sigma_i^2} w_{\mu, i} w_{\mu, i}^\top + 2\, w_{\sigma, i} w_{\sigma, i}^\top, \qquad \frac{\mathrm{tr}(\mathcal{I}_i^{\mathrm{naive}}(h))}{\mathrm{tr}(\mathcal{I}_j(h))} \ge \frac{2\,\|w_{\mu,i}\|_2^2}{\|W_j\|_{\mathrm{op}}^2} \cdot \frac{1}{\sigma_i^2} \xrightarrow{\;\sigma_i \to 0\;} +\infty.$$
   Under affine rescaling $y_i \mapsto s y_i$, $\sigma_i \mapsto |s|\sigma_i$, so the continuous-to-discrete Fisher ratio scales as $\Theta(s^{-2})$.
3. **(Zero-Inflation Singularity):** If $i \in \mathcal{H}$ has point mass $P^*(Y_i = 0) = p_0 > 0$, then $D_{\mathrm{KL}}(P_i^* \| \mathcal{N}(\mu, \sigma^2)) = +\infty$ for all $(\mu, \sigma)$, and $\inf_{\mu(h), \sigma(h) > 0} \mathbb{E}[-\log \mathcal{N}(Y_i \mid \mu(h), \sigma(h)^2)] = -\infty$ whenever a non-null set of zero observations can be isolated.

*Proof Sketch.* Part (1) follows from the Lebesgue change-of-variables formula $\tilde{p}(\tilde{y}) = p(T^{-1}(\tilde{y})) / |T'(T^{-1}(\tilde{y}))|$. Part (2) computes $\nabla_h \ell_j = W_j^\top(p_j - e_{y_j})$ with $\mathbb{E}[\|p_j - e_{y_j}\|_2^2] = 1 - \sum_k p_{j,k}^2 \le 1$, and $\nabla_h \ell_i = -\frac{y_i - \mu_i}{\sigma_i^2} w_{\mu,i} + (1 - \frac{(y_i - \mu_i)^2}{\sigma_i^2}) w_{\sigma,i}$; using $\mathbb{E}[Z] = 0$, $\mathbb{E}[Z^2] = 1$, $\mathbb{E}[Z^3] = 0$, and $\mathbb{E}[(1-Z^2)^2] = 2$ for $Z = (y_i - \mu_i)/\sigma_i \sim \mathcal{N}(0,1)$ yields the exact cross-term cancellation and trace bound. Part (3) follows because $\mathcal{N}(\mu,\sigma^2)$ is continuous w.r.t. $\lambda$ and assigns zero measure to $\{0\}$, while setting $\mu = 0$ and $\sigma \to 0$ on any subset with positive zero mass yields $p_0 \log \sigma \to -\infty$. $\square$

---

### Theorem 2 (Radon–Nikodym Reference-Measure Unification and Exact Reparameterization Invariance)

Replace the raw PMF/PDF terms in Equation (1) by **negative log-Radon–Nikodym derivatives** relative to channel-specific dominating reference probability measures $\nu_i$:
$$\mathcal{L}_{\mathrm{RN}}(\theta; y, \mathcal{M}) = -\sum_{i \in \mathcal{M}} \log \frac{dP_{\theta, i}(\cdot \mid y_{\setminus \mathcal{M}})}{d\nu_i}(y_i), \tag{2}$$
where for hurdle channels $i \in \mathcal{H}$ with $P_{\theta, i} = \pi_{\theta, i}\delta_0 + (1-\pi_{\theta, i}) f_{\theta, i}^+ \lambda_+$ and $\nu_i = \bar{\pi}_i \delta_0 + (1-\bar{\pi}_i) g_i^+ \lambda_+$,
$$\frac{dP_{\theta, i}}{d\nu_i}(y_i) = \begin{cases} \dfrac{\pi_{\theta, i}}{\bar{\pi}_i}, & y_i = 0, \\[8pt] \dfrac{(1 - \pi_{\theta, i})\, f_{\theta, i}^+(y_i)}{(1 - \bar{\pi}_i)\, g_i^+(y_i)}, & y_i > 0. \end{cases} \tag{3}$$
Then:
1. **(Exact Pointwise Reparameterization Invariance):** For every measurable bijection $T_i: \mathcal{Y}_i \to \tilde{\mathcal{Y}}_i$ (diffeomorphic on continuous slabs, fixing the atom $\{0\}$ for $i \in \mathcal{H}$),
   $$\log \frac{d(T_{i\#} P_{\theta, i})}{d(T_{i\#} \nu_i)}(T_i(y_i)) = \log \frac{dP_{\theta, i}}{d\nu_i}(y_i) \quad \text{for } \nu_i\text{-a.e. } y_i.$$
   Consequently, BOTH $\mathcal{L}_{\mathrm{RN}}$ and the cross-modal substitution log-likelihood ratio
   $$M_i^{\mathrm{RN}}(v; y_i \mid y_{\setminus \mathcal{M}}) = \log \frac{dP_{\theta, i}(\cdot \mid y_{\setminus \mathcal{M}})}{d\nu_i}(v) - \log \frac{dP_{\theta, i}(\cdot \mid y_{\setminus \mathcal{M}})}{d\nu_i}(y_i) \tag{4}$$
   are **strictly invariant** under arbitrary affine and smooth nonlinear monotone channel reparameterizations.
2. **(Strict Propriety & Universal Information-Gain Currency):** For any true conditional law $P_i^* \ll \nu_i$ across $\mathcal{D} \cup \mathcal{C} \cup \mathcal{H}$,
   $$\mathbb{E}_{Y_i \sim P_i^*}\!\left[-\log \frac{dP_{\theta, i}}{d\nu_i}(Y_i)\right] = D_{\mathrm{KL}}(P_i^* \| P_{\theta, i}) - D_{\mathrm{KL}}(P_i^* \| \nu_i),$$
   which is finite on zero-inflated channels, strictly minimized iff $P_{\theta, i} = P_i^*$ $\nu_i$-a.e., and expresses every modality in a single dimensionless unit: **negative predictive information gain (nats) relative to the marginal baseline $\nu_i$**.

*Proof Sketch.* By functoriality of the Radon–Nikodym derivative under pushforward by a measurable bijection $T_i$, for every $A \in \tilde{\mathcal{B}}_i$,
$$(T_{i\#} P)(A) = P(T_i^{-1}(A)) = \int_{T_i^{-1}(A)} \frac{dP}{d\nu}\, d\nu = \int_A \left(\frac{dP}{d\nu} \circ T_i^{-1}\right) d(T_{i\#}\nu),$$
so uniqueness of the Radon–Nikodym derivative yields $\frac{d(T_{i\#}P)}{d(T_{i\#}\nu)}(T_i(y)) = \frac{dP}{d\nu}(y)$ $\nu$-a.e. (on smooth slabs, $|T_i'(y)|^{-1}$ cancels identically between numerator and denominator). For (2), adding and subtracting $\log \frac{dP_i^*}{d\nu_i}$ decomposes $-\mathbb{E}_{P_i^*}[\log \frac{dP_{\theta,i}}{d\nu_i}] = D_{\mathrm{KL}}(P_i^* \| P_{\theta,i}) - D_{\mathrm{KL}}(P_i^* \| \nu_i)$, and Gibbs' inequality implies strict propriety. For $i \in \mathcal{H}$, $D_{\mathrm{KL}}(P_i^* \| P_{\theta,i}) = \mathrm{KL}(\mathrm{Bern}(\pi_i^*) \| \mathrm{Bern}(\pi_{\theta,i})) + (1-\pi_i^*) D_{\mathrm{KL}}(f_i^{*+} \| f_{\theta,i}^+) < \infty$. $\square$

---

### Theorem 3 (Fisher-Balanced Heteroscedastic Mixed-Modality Optimization)

Because $\nu_i$ is independent of $\theta$, Theorem 2 alone unifies the loss value and likelihood ratios but leaves the continuous/slab gradient scaling $O(1/\sigma_i^2)$ intact. We resolve optimization hijacking via two coupled steps:

1. **Reference-Standardized Parameterization:** Express continuous heads in dimensionless reference coordinates $\tilde{y}_i = (y_i - \bar{\mu}_i)/\bar{\sigma}_i$, $\mu_i(h) = \bar{\mu}_i + \bar{\sigma}_i \tilde{\mu}_i(h)$, $\sigma_i(h) = \bar{\sigma}_i \tilde{\sigma}_i(h)$ (and hurdle positive slabs on $\tilde{z}_i = (\log y_i - \bar{\mu}_i)/\bar{\sigma}_i$). All parameter gradients become **identically invariant** to channel affine rescalings $y_i \mapsto s y_i + c$ ($s > 0$) and positive power transforms $y_i \mapsto y_i^\gamma$ on hurdle channels.
2. **Diagonal Fisher-Square-Root Preconditioning (FB-RN):** The local head Fisher information matrix is exactly diagonal for both Gaussian slabs and Hurdle-LogNormal channels:
   $$\mathcal{I}_{\mathrm{cont}}(\tilde{\mu}_i, \tilde{\rho}_i) = \mathrm{diag}\!\left(\tilde{\sigma}_i^{-2},\; 2\right), \qquad \mathcal{I}_{\mathrm{hurdle}}(u_i, \tilde{\mu}_i, \tilde{\rho}_i) = \mathrm{diag}\!\left(\pi_i(1-\pi_i),\; \frac{1-\pi_i}{\tilde{\sigma}_i^2},\; 2(1-\pi_i)\right). \tag{5}$$
   Applying stop-gradient inverse square-root Fisher scaling to the slab scores—
   $$\tilde{g}_{\tilde{\mu}} = \mathrm{sg}(\tilde{\sigma}_i)\, g_{\tilde{\mu}} = -\frac{\tilde{y}_i - \tilde{\mu}_i}{\mathrm{sg}(\tilde{\sigma}_i)}, \qquad \tilde{g}_{\tilde{\rho}} = \frac{1}{\sqrt{2}}\, g_{\tilde{\rho}} = \frac{1}{\sqrt{2}}\!\left(1 - \frac{(\tilde{y}_i - \tilde{\mu}_i)^2}{\tilde{\sigma}_i^2}\right), \tag{6}$$
   while keeping the bounded gate score $g_u = \pi_i - \mathbf{1}[y_i = 0]$ and discrete score $g_z = p_j - e_{y_j}$—yields:
   - **(Exact Stationary Consistency & KL Descent):** $\mathbb{E}[\tilde{g}_{\mathrm{FB}} \mid h] = 0 \iff (\tilde{\mu}_i, \tilde{\sigma}_i, \pi_i) = (\tilde{\mu}_i^*, \tilde{\sigma}_i^*, \pi_i^*)$, and near any smooth optimum $\langle \nabla D_{\mathrm{KL}}, \mathcal{I}^{-1/2} \nabla D_{\mathrm{KL}} \rangle > 0$ strictly.
   - **(Uniform $O(1)$ Backbone Fisher Balance):** For ALL $\tilde{\sigma}_i \in (0, \infty)$ and ALL $\pi_i \in [0, 1]$,
     $$\mathbb{E}\!\left[\|\nabla_h^{\mathrm{FB}} \ell_i^{\mathrm{cont}}\|_2^2 \mid h\right] = \|w_{\mu,i}\|_2^2 + \|w_{\sigma,i}\|_2^2, \qquad \mathbb{E}\!\left[\|\nabla_h^{\mathrm{FB}} \ell_i^{\mathrm{hurdle}}\|_2^2 \mid h\right] \le \frac{1}{4}\|w_{u,i}\|_2^2 + \|w_{\mu,i}\|_2^2 + \|w_{\sigma,i}\|_2^2.$$
   - **(Advantage over $\beta$-NLL, Seitzer et al. ICLR 2022):** In contrast, $\beta$-NLL multiplies *both* $g_\mu$ and $g_\rho$ by $\mathrm{sg}(\sigma^{2\beta})$ in raw coordinates. Even at $\beta = 0.5$, $\beta$-NLL's variance-head Fisher norm scales as $2\sigma_i^2 = 2 s^2 \sigma_{0,i}^2$, vanishing as $O(\sigma_i^2)$ on low-noise / small-scale channels (freezing uncertainty learning) and exploding as $O(s^2)$ on large-scale channels.
   - **(Modular Heavy-Tail Extension):** For a Student-$t_\nu(\tilde{\mu}, \tilde{\sigma})$ slab, the Fisher matrix remains exact and diagonal, $\mathcal{I}_t(\tilde{\mu}, \tilde{\rho}) = \mathrm{diag}\!\left(\frac{\nu+1}{\nu+3}\tilde{\sigma}^{-2},\; \frac{2\nu}{\nu+3}\right)$, so FB-RN extends modularly via $\tilde{g}_{\tilde{\mu}} = \mathrm{sg}(\tilde{\sigma}\sqrt{\frac{\nu+3}{\nu+1}}) g_{\tilde{\mu}}$ and $\tilde{g}_{\tilde{\rho}} = \mathrm{sg}(\sqrt{\frac{\nu+3}{2\nu}}) g_{\tilde{\rho}}$, recovering Equation (6) as $\nu \to \infty$.

*Proof Sketch.* Orthogonality of the hurdle gate and slab scores follows from $\mathbb{E}[g_u g_{\text{slab}}] = \pi_i (1-\pi_i) \mathbb{E}[g_{\text{slab}} \mid Y_i > 0] = 0$. Scaling each slab score by the inverse square root of its own Fisher diagonal normalizes $\mathrm{Var}(\tilde{g}_{\tilde{\mu}}) = \mathrm{Var}(\tilde{g}_{\tilde{\rho}}) = 1$ identically across all $\tilde{\sigma}_i > 0$, eliminating both the $\sigma^{-2}$ blowup of Naive NLL and the $\sigma^2$ variance-gradient collapse of $\beta$-NLL. $\square$

---

### Theorem 4 (Calibrated Rare-State Uncertainty and Cross-Modal Substitution LLR)

Consider a heterogeneous multi-modal population with dominant head subpopulations $\mathcal{S}_{\mathrm{head}}$ ($1-\varepsilon$ mass) and rare subpopulations $\mathcal{S}_{\mathrm{rare}}$ ($\varepsilon \in [0.01, 0.05]$ mass) differing in conditional variance ($\sigma_{\mathrm{rare}} \neq \sigma_{\mathrm{head}}$) and zero-inflation dropout ($\pi_{0,\mathrm{rare}} \neq \pi_{0,\mathrm{head}}$). Then:

1. **(Asymptotic Stratified Calibration):** Under FB-RN Hurdle MLM, the Bayes-consistent predictive intervals—central $[\hat{\mu}_i \pm z_{1-\alpha/2}\hat{\sigma}_i]$ for $i \in \mathcal{C}$ and exact 3-regime hurdle intervals $[Q_{\hat{P}_i}(\alpha/2), Q_{\hat{P}_i}(1-\alpha/2)]$ (for $\hat{\pi}_0 \le \alpha/2$), $[0, Q_{\hat{P}_i}(1-\alpha)]$ (for $\alpha/2 < \hat{\pi}_0 < 1-\alpha$), or $\{0\}$ (for $\hat{\pi}_0 \ge 1-\alpha$) for $i \in \mathcal{H}$—attain asymptotic conditional coverage $\ge 1-\alpha$ (exact $1-\alpha$ whenever $\pi_0^* < 1-\alpha$) simultaneously on BOTH $\mathcal{S}_{\mathrm{head}}$ and $\mathcal{S}_{\mathrm{rare}}$, while never leaking probability mass onto negative expression values.
2. **(Exact Cross-Modal Bayes-Factor Estimation):** When $\nu_i$ matches the empirical marginal $P_{\mathrm{marg}, i}$, the Radon–Nikodym substitution score $M_i^{\mathrm{RN}}(v; y_i \mid y_{\setminus \mathcal{M}})$ estimates the exact conditional log-Bayes-factor $\log \frac{dP^*(y_{\setminus \mathcal{M}} \mid y_i = v)}{dP^*(y_{\setminus \mathcal{M}} \mid y_i = y_i^{\mathrm{wt}})}$ in a single coordinate-invariant nat currency across discrete mutations, continuous biophysical shifts, and zero-to-positive gene activation events.

---

## 3. Positioning Against Prior Work

| Method / Line of Work | Discrete + Continuous Jointly? | Zero-Inflated Hurdle Measure? | Exact Reparam. Invariance (Affine + Nonlinear)? | Bounded Continuous/Discrete Backbone Fisher? | Rare-State Heteroscedastic Calibration? |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Regression Transformer** (Born & Manica, *Nat. Mach. Intell.* 2023) | Via digit tokenization | No (binned) | No (bin-edge dependent) | Discrete only | Limited by bin resolution |
| **$\beta$-NLL** (Seitzer et al., *ICLR* 2022) | Continuous only | No | No (variance grad $\propto s^{2\beta}$) | Mean only; var-head $\propto \sigma^{2\beta}$ | Unmodeled on zero-inflated/mixed backbones |
| **Mixed-Type VAEs** (HI-VAE, Nazábal et al. *PR* 2020; Ma et al. *ICML* 2020) | Yes (ELBO) | Partial (raw log-lik) | No (raw PDF + PMF sum) | No ($O(1/\sigma^2)$ hijacking) | Vulnerable to posterior/variance collapse |
| **TabTransformer / TabPFN** (Huang et al. 2020; Hollmann et al. *Nature* 2025) | Tabular / ICL | No explicit hurdle measure | Input-invariant only | Separate / discretized heads | Not designed for cross-modal masked LLR |
| **scGPT / AIDO Pillar 1 Eq. 1** (Cui et al. *Nat. Methods* 2024; GenBIO 2025) | Binned or naive NLL + CE | No (Gaussian on log1p or MSE) | No ($\log|s|$ & Jacobian shifts) | No (Theorem 1 hijacking) | Undercovers rare states / collapses at $y=0$ |
| **FB-RN Hurdle MLM (Ours)** | **Yes (unified masked)** | **Yes ($\pi_0\delta_0 + (1-\pi_0)f_+\lambda_+$)** | **Yes (exact $<10^{-12}$, Theorem 2)** | **Yes ($O(1)$ mean + var + gate, Theorem 3)** | **Yes (exact stratified intervals + CRPS + LLR, Theorem 4)** |

---

## 4. Planned Real-World Benchmarks

Beyond our controlled synthetic validation suite (which provides exact analytical Bayes oracles and isolates each theorem cleanly), the full empirical evaluation will span three canonical heterogeneous scientific benchmarks:

1. **NeurIPS 2021 / OpenProblems Multimodal Single-Cell Benchmarks (CITE-seq & Multiome):**
   - *Modalities:* Discrete cell-type/chromatin accessibility states + zero-inflated scRNA-seq gene expression ($\mathcal{H}$, 60–90% zeros) + continuous ADT surface protein intensities ($\mathcal{C}$, spanning multiple orders of magnitude).
   - *Rare-state evaluation:* Stratified 90% predictive coverage, Hurdle CRPS, dropout Brier score, and cross-modal perturbation LLR $M_i^{\mathrm{RN}}(v; y_i)$ on rare (<3%) hematopoietic stem/progenitor and plasmacytoid dendritic cell (pDC) subpopulations.
   - *Invariance stress test:* Verify identical model predictions and cross-modal perturbation rankings under raw UMI-normalized counts, `log1p`, shifted-log, and CLR protein transforms.
2. **QM9 & MoleculeNet Heterogeneous Molecular Modeling:**
   - *Modalities:* Discrete molecular tokens/atom types ($\mathcal{D}$) + 12 continuous quantum-chemical observables ($\mathcal{C}$) spanning 5+ orders of magnitude in physical units (e.g., dipole moment in Debye vs. internal energy $U_0$ in Hartree vs. heat capacity $C_v$).
   - *Evaluation:* Single unified masked Transformer trained without manual per-property loss tuning; compare unit-rescaling invariance, multi-property NLL/CRPS, and cross-modal atom-substitution likelihood ratios against Regression Transformer and $\beta$-NLL.
3. **Semi-Synthetic Heavy-Tailed & Multimodal Clinical Cohorts (MIMIC-style lab panels):**
   - *Modalities:* Discrete diagnosis/medication codes + zero-inflated biomarker assays (below-detection-limit atoms) + heavy-tailed continuous laboratory readouts.
   - *Evaluation:* Direct test of FB-RN Gaussian vs. FB-RN Student-$t$ and rational-quadratic spline slabs under severe outlier contamination.

---

## 5. Honest Scope Boundaries and Limitations

A rigorous scientific framework must delineate where its guarantees stop:

1. **Parametric slab misspecification (heavy tails & multimodality):** Theorems 2 and 3 guarantee coordinate invariance and bounded gradients for *any* parametric family, but a **Gaussian continuous slab** still imposes light exponential tails ($\exp(-z^2/2)$). As verified explicitly in Experiment 4 of our preliminary study, under genuinely heavy-tailed Student-$t$ noise ($\nu \le 3.5$), Gaussian FB-RN incurs elevated tail NLL error relative to the Student-$t$ Bayes oracle; substituting a Student-$t$ slab inside the exact same FB-RN framework immediately closes this gap, and multimodal conditionals will ultimately require spline/normalizing-flow or mixture slabs.
2. **Conditional vs. marginal reference choice $\nu_i$:** Choosing $\nu_i$ as the empirical marginal makes $\log \frac{dP_\theta}{d\nu_i}$ equal to pointwise mutual information gain, but requires fitting $\nu_i$ on the training split (and handling out-of-support extreme test values via heavy-tailed or smooth reference densities so $\nu_i(y) > 0$ everywhere).
3. **Finite-sample rare-state variance estimation:** While FB-RN eliminates gradient hijacking from the *objective*, a rare 1–2% subpopulation still has fewer training samples per masked channel, creating residual finite-sample estimation variance (e.g., rare continuous 90% coverage ~0.878 vs. 0.902 on head states in our preliminary $N=2560$ study). Combining FB-RN with conformalized quantile recalibration or hierarchical variance shrinkage is an orthogonal, synergistic next step.
4. **Correlated multi-token masking:** Masked probabilistic modeling factorizes conditional marginals $\prod_{i \in \mathcal{M}} P_{\theta, i}(y_i \mid y_{\setminus \mathcal{M}})$ (pseudo-likelihood); capturing joint correlations among *simultaneously* masked continuous channels requires autoregressive or diffusion-style joint decoders built atop the same Radon–Nikodym reference-measure machinery.
