# Bottleneck Decomposition of the Degree-2 Variance–Influence Constant

The previous unrestricted heterogeneous variance–influence bound $Q_2 < 86.92$ ($C = (2\sqrt{3}(1 + \sqrt{2}) + 24/25)^2 \approx 86.91984$) and binary heterogeneous bound $Q_2 < 62.224$ ($C = (4\sqrt{3} + 24/25)^2 \approx 62.22375$) stopped above two distinct architectural barriers: $69.9411$ (unrestricted) and $48$ (binary). Factorising the multiplicative constant reveals three independent losses and explains why breaking all three simultaneously yields $62.01877504 < 62.02$ (unrestricted, beating even the previous binary record) and $< 56.837 < 57$ (binary).

## 1. Three-Factor Decomposition of the Constant

Any proof of $\operatorname{Var}(f)^2 \le C B^2 M$ via coordinatewise Efron–Stein owner covers splits into three decoupled inequalities:

1. **Section-variation budget** $\sum_{i=1}^d \mathbb{E}_X[\sqrt{\operatorname{Var}_i(f)(X)}] \le U \cdot B$.
2. **Edge-owner increment cover** $\sum_{i=1}^d c_i \le K_{\mathrm{own}} \cdot B$, where each unordered pair $\{i, j\}$ is assigned to a single owner $i$ with $\|g_2(i, j, \cdot, b)\|_{L^2(p_i)} \le c_i$ for all $b$.
3. **Site-level shifted Hilbert inequality** $t_i \le \alpha u_i + \beta c_i$ linking $t_i = (\|a_{0,i}\|^2 + \sum_{j \in N_{\mathrm{own}}(i)} \mathbb{E}\|W_{i,j}\|^2)^{1/2}$ to $u_i = \mathbb{E}\|a_{0,i} + \sum_{j \in N_{\mathrm{own}}(i)} W_{i,j}\|$.

Summing over $i$ and applying $\operatorname{Var}(f) = \sum_i t_i^2 \le \sqrt{M} \sum_i t_i$ produces $C = (U \alpha + K_{\mathrm{own}} \beta)^2$.

## 2. Where the Previous Walls Sat

- **Simplex-switching loss ($U = 2(1+\sqrt{2}) \approx 4.8284$ unrestricted):** Pointwise one-sided switching over multi-letter alphabets lost a factor of $(1+\sqrt{2})/2$ relative to the binary constant $U = 4$. Even with $\beta = 0$ and $\alpha = \sqrt{3}$, this pinned unrestricted proofs at $(2\sqrt{3}(1+\sqrt{2}))^2 = 69.9411$.
- **Undirected matching loss ($K_{\mathrm{own}} = 4$ binary):** Assigning binary edges by symmetric greedy matching ignored the asymmetry between small-variance and large-variance Bernoulli coordinates, keeping $K_{\mathrm{own}} = 4$ even when every coordinate has $m_i \le 2$.
- **Fourth-moment Hölder ceiling ($\alpha = \sqrt{3} \approx 1.73205$):** Applying $(L^1, L^2, L^4)$ Hölder directly to the 4th-moment inequality $Q(\theta, x) \le 3 - 2\theta^4 + 4x\theta(1-\theta^2) + x^2(1-\theta^2)$ hits $\lim_{x \to 0^+} \sqrt{Q(0, x)} = \sqrt{3}$, forbidding any $\alpha < \sqrt{3}$ even as $c / t \to 0$. At $\alpha = \sqrt{3}$, the optimal coupled $\beta$ is $\approx 0.23801$, yielding $(4\sqrt{3} + 4 \cdot 0.23801)^2 \approx 62.0984$ (unrestricted) and $(4\sqrt{3} + \frac{3\sqrt{3}}{2}\cdot 0.23801)^2 \approx 56.95$ (binary).

## 3. How All Three Barriers Fall Together

| Component | Previous unrestricted | Previous binary | New unrestricted | New binary | Mechanism |
|---|---:|---:|---:|---:|---|
| Section budget $U$ | $2(1+\sqrt{2}) \approx 4.8284$ | $4$ | **$4$** | **$4$** | Integrated 4-point square-domain switching + Popoviciu–Span lemma |
| Owner cover $K_{\mathrm{own}}$ | $4$ | $4$ | **$4$** | **$\frac{3\sqrt{3}}{2} \approx 2.5981$** | Greedy matching (unrestricted); $q_i$-directed rooted forest + 2 star-forests (binary) |
| Site slope $\alpha$ | $\sqrt{3} \approx 1.7321$ | $\sqrt{3} \approx 1.7321$ | **$\frac{1729}{1000} = 1.729$** | **$\frac{1729}{1000} = 1.729$** | Pure-algebra square-root Bellman ($b = 25/16, k = 144/157, d = 127/250$) on $c/t \le 3/250$ |
| Site intercept $\beta$ | $\frac{24}{100} = 0.24$ | $\frac{24}{100} = 0.24$ | **$\frac{1199}{5000} = 0.2398$** | **$\frac{1199}{5000} = 0.2398$** | Two-square $\theta$-elimination + 5-interval positive degree-6 Bernstein certificate |
| Certified constant $C$ | $86.91984$ | $62.22375$ | **$\frac{24226084}{390625} = 62.01877504$** | **$< \frac{56837}{1000} = 56.837$** | Unconditional over all finite heterogeneous rational product spaces |

## 4. Obstructions and Sharpness Boundaries

1. **Asymptotic sharpness of the binary forest constant $8 B$:** A depth-$(n+1)$ $D$-ary branching tree attains $\sum_{e \in F} |\Delta(e)| / B = \frac{8n}{n+1}(1 - 1/D) \to 8$ (already $72/11 > 6$ at $D = n = 10$), proving that $K_{\mathrm{own}}^{\mathrm{bin}} = \frac{3\sqrt{3}}{2}$ cannot be lowered by tightening the star-forest bound on the $q_i$-directed forest alone.
2. **Saddle tightness of $(\alpha, \beta) = (1729/1000, 1199/5000)$:** At $(\theta, x) = (0.446922, 0.824463)$, lowering $\beta$ to $0.238$ violates $(1 - \beta x)^2 Q(\theta, x) \le \alpha^2$ (checked as a live negative control in `verify_q2_nonhilbert.py`).
3. **Hilbert-geometry dependence of super-heat smoothing:** Attempting to push $\alpha$ further toward the Gaussian limit $\sqrt{\pi/2} \approx 1.2533$ via rational super-heat kernels $F_p(z, v) = v^{p-\gamma_p}(v + a_p Q_\sigma(z))^{-p}$ relies strictly on Hilbert positivity ($\sigma \ge 0$): `NonHilbertKreinDuality.lean` proves an exact perfect-square curvature identity showing the super-heat operator is nonnegative for all Hilbert signatures yet turns strictly negative for every indefinite Krein signature ($\sigma_i > 0, \sigma_j < 0$) and every $p \ge 1$, even though parallelogram flatness (`midDefect = 0`) survives intact.
4. **Open gap:** The best explicit degree-2 lower bound formalised here is the 2-bit OR function ($C = 9/8$). Bridging the gap between $9/8$ and $56.837$ (binary) or $62.0188$ (unrestricted) requires either a sharper small-$x$ Bellman potential (approaching $\alpha \to \sqrt{\pi/2}$) or a non-Hilbert global functional that avoids splitting into separate section-budget and owner-cover stages.
