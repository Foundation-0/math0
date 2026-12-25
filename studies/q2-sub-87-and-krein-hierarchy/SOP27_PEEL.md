# Saddle, Sharpness, and Bottleneck Analysis for the $Q_2 < 87$ / Binary $Q_2 < 63$ Mechanism

This note dissects every inequality in `Q2Sub100Record.lean` to determine how close the certified constants

$$C_{\text{unres}} = \left(2\sqrt{3}(1+\sqrt{2}) + \frac{24}{25}\right)^2 \approx 86.919841 < 87, \qquad C_{\text{bin}} = \left(4\sqrt{3} + \frac{24}{25}\right)^2 \approx 62.223750 < 63$$

sit to the true continuous infimum of this proof mechanism, why $\beta = 6/25$ was chosen, and what exact structural barrier prevents dropping below $86$, $70$, or $60$ without changing the underlying inequality.

## 1. Why $\beta = 6/25$ and the exact continuous infimum of the SOS stage

At each coordinate $i$, the inductive shifted-Hilbert fourth-moment bound (`shifted_hilbert_moments`) and $(L^1, L^2, L^4)$ Hölder (`weighted_holder_l1_l2_l4`) give

$$t^2 = a^2 + s, \qquad t^6 \le u^2 q, \qquad q \le t^4 Q(\theta, x),$$

where $\theta = a/t \in [0, 1]$, $x = c/t \ge 0$, and

$$Q(\theta, x) = 3 - 2\theta^4 + 4\theta(1 - \theta^2)x + (1 - \theta^2)x^2.$$

A linear site estimate $t \le \alpha u + \beta c$ holds for all tuples satisfying these two constraints if and only if

$$(1 - \beta x)^2 Q(\theta, x) \le \alpha^2 \qquad \forall \theta \in [0, 1],\; x \in [0, 1/\beta].$$

Setting $(\theta, x) = (0, 0)$ yields $Q(0, 0) = 3$, forcing $\alpha \ge \sqrt{3}$. Summing across coordinates produces the global constant $C(\alpha, \beta) = (\alpha U + 4\beta)^2$, with $U = 2(1+\sqrt{2}) \approx 4.828427$ (unrestricted) or $U = 4$ (binary).

1. **Exact coupled bivariate infimum at $\alpha = \sqrt{3}$:**
   $$\beta^*(\sqrt{3}) = \sup_{\theta \in [0, 1],\, x > 0} \frac{1 - \sqrt{3 / Q(\theta, x)}}{x} \approx 0.23801333,$$
   attained at $(\theta^*, x^*) \approx (0.4469, 0.8245)$. Even with no relaxation loss at all, this gives $C_{\text{unres}}^* \approx 86.771729$ and $C_{\text{bin}}^* \approx 62.098443$.
2. **Joint $(\alpha, \beta)$ optimisation ($\alpha \ge \sqrt{3}$):** At the boundary $\alpha = \sqrt{3}$, numerical differentiation gives $\left.\frac{d\beta^*}{d\alpha}\right|_{\alpha=\sqrt{3}} \approx -0.562424$, hence
   $$\left.\frac{d}{d\alpha}\big(\alpha U + 4\beta^*(\alpha)\big)\right|_{\alpha=\sqrt{3}} = U + 4\left.\frac{d\beta^*}{d\alpha}\right|_{\sqrt{3}} \approx \begin{cases} +2.5787 > 0 & (U = 2(1+\sqrt{2})), \\ +1.7503 > 0 & (U = 4). \end{cases}$$
   Increasing $\alpha$ above $\sqrt{3}$ strictly worsens the global constant in both regimes; $\alpha = \sqrt{3}$ is the strict global boundary minimum.
3. **Decoupled two-step SOS and choice of $\beta = 6/25$:** Separating the bivariate inequality via $Q(\theta, x) \le 3 + A x + x^2$ requires $A \ge \max_{\theta \in [0,1]} \big(4\theta - (4 + 2\sqrt{2})\theta^3\big) = \frac{16}{3\sqrt{6(2+\sqrt{2})}} \approx 1.17835937$, whose exact Step-2 root is $\beta(A_{\min}) \approx 0.23909048$. Choosing the nearby low-height rational $A = 59/50 = 1.18$ shifts the Step-2 root to $\beta(59/50) \approx 0.23922099$; $\beta = 6/25 = 0.24$ is the simplest rational of denominator $25$ strictly above $0.239221$, admitting an explicit two-square SOS certificate with positive constant margin $20323/20544000$.

| SOS tightening level | $\beta$ | Unrestricted $C$ | Binary $C$ | Gain over $\beta = 6/25$ |
|---|---:|---:|---:|---:|
| Certified two-square rational SOS (`Q2Sub100Record.lean`) | $6/25 = 0.240000$ | $86.919841$ | $62.223750$ | — |
| Exact Step-2 root at $A = 59/50$ | $0.239221$ | $86.861748$ | $62.174600$ | $0.0581$ / $0.0492$ |
| Exact Step-2 root at $A_{\min}$ | $0.239090$ | $86.852018$ | $62.166368$ | $0.0678$ / $0.0574$ |
| Exact coupled bivariate infimum $\beta^*(\sqrt{3})$ | $0.238013$ | $86.771729$ | $62.098443$ | $0.1481$ / $0.1253$ |
| Hypothetical zero-owner floor ($\beta = 0$) | $0$ | $69.941125$ | $48.000000$ | $16.9787$ / $14.2238$ |

The total remaining slack in the entire $(\alpha, \beta)$ SOS stage is $0.1481$ unrestricted and $0.1253$ binary—less than $0.2\%$, and insufficient even to cross $86$ or $62$.

## 2. Sharpness audit of every upstream link

No other link in the current Hilbert-cover + pointwise-switching pipeline carries hidden factor-of-$2$ slack on arbitrary heterogeneous spaces:

- **Popoviciu Hilbert-norm bound (`pairFn_hilbert_norm_le_half_delta`):** $\| \operatorname{pairFn}_{ij}(\cdot, b) \|_{L^2(p_i)} \le \frac{1}{2}\Delta_{ij}$ loses a factor of $2$ on uniform $\{-1,+1\}$ marginals, yet is **asymptotically sharp** on heterogeneous spaces. Taking $A_i = A_j = \{0, 1\}$, $p_i = (1/2, 1/2)$, $p_j = (\varepsilon, 1-\varepsilon)$, and $\operatorname{pairFn}(a, b) = (2a-1)(1_{\{b=0\}} - \varepsilon)$ gives $\Delta_{ij} = 2$ whilst $\| \operatorname{pairFn}(\cdot, 0) \|_{L^2(p_i)} = 1 - \varepsilon \to \frac{1}{2}\Delta_{ij}$ as $\varepsilon \to 0$.
- **Matching mixed-difference sum (`matching_delta_sum_le_four_B`):** $\sum_{k=1}^m \Delta(u_k, v_k) \le 4B$ is **exact**, attained by $f(x, y) = \frac{1}{m}\sum_{k=1}^m x_k y_k$ on $\{-1, +1\}^{2m}$ ($B = 1$, $\Delta(u_k, v_k) = 4/m$, sum $= 4$).
- **Greedy matching vertex cover (`greedy_matching_cover`):** $\sum_i c_i \le 2 \sum_{e \in M} w(e)$ hits the **exact** vertex-cover-to-matching integrality ratio $2$ on $K_3$ with unit edge weights (maximum matching $1$, minimum max-cover $2$) and asymptotically on $K_n$ ($(n-1)/\lfloor n/2 \rfloor \to 2$).
- **Pointwise section budgets (`section_budget_simplex`, `section_budget_binary_square`):** On the simplex $\Delta$, $U = 2(1+\sqrt{2})$ is **sharp for this pointwise lemma** (`simplex_section_budget_sharpness` proves $|G|\le 1$ on the simplex and `simplex_section_budget_slope` the slope $4(1+\sqrt2)$ at the origin, via $G(s,t) = 2(1+\sqrt{2})(s-t) - (3+2\sqrt{2})(s^2-t^2)$). On the square $[0,1]^2$, $U = 4$ is likewise sharp for the pointwise lemma on the square (this witness is checked here by hand, not in Lean), attained by $G(s,t) = 4s(1-s) - 4t(1-t) \in [-1, 1]$ with $\partial_s G(0,0) - \partial_t G(0,0) = 8$ (halved by Popoviciu to $4$).
- **Shifted-Hilbert fourth moment (`shifted_hilbert_moments`):** The terms $3s^2$, $a^4$, $6a^2 s$, $4acs$, and $c^2 s$ are each individually attained—$3s^2$ by Gaussian limits, $a^4$ at $s = 0$, and $a^4 + 6a^2 s + 4acs + c^2 s$ by a single rare spike $W_1 \in \{c, -\frac{p}{1-p}c\}$ as $p \to 0$.

## 3. The exact one-equation structural wall

Because every component of the current chain is individually sharp or within $0.17\%$ of its exact saddle, any bound produced by this Hilbert-cover + $(L^1, L^2, L^4)$ architecture is trapped above the zero-owner floor:

$$\inf_{\alpha,\beta:\; (1-\beta x)^2 Q(\theta, x) \le \alpha^2} (\alpha U + 4\beta)^2 \;\ge\; (\sqrt{3}\, U)^2 \;=\; \begin{cases} 12(3 + 2\sqrt{2}) \approx 69.9411 & \text{(unrestricted)}, \\ 48 & \text{(binary)}. \end{cases}$$

Reaching $Q_2 < 60$ unrestricted (or closing the wider gap toward the $9/8$ two-bit OR lower bound) requires breaking at least one of two structural assumptions outside this envelope:

1. **The $(L^1, L^2, L^4)$ Hölder ceiling ($\alpha \ge \sqrt{3}$):** Replacing the fourth-moment Hölder step $t^6 \le u^2 q$ with a direct $L^1$–$L^2$ Khintchine or hypercontractive inequality for shifted Hilbert-valued independent sums would cut $\alpha$ from $\sqrt{3} \approx 1.7321$ toward Szarek's $\sqrt{2} \approx 1.4142$ (zero-owner floor $46.63$ unrestricted, $32$ binary) or the Gaussian limit $\sqrt{\pi/2} \approx 1.2533$ ($36.62$ unrestricted, $25.13$ binary).
2. **Pointwise worst-case section switching:** Replacing $\sup_x \sum_i s_i(x) \le U B$ with an integrated estimate directly on $\mathbb{E}[\sum_i s_i(X)]$—or bypassing the per-site $\sum_i \sqrt{e_i}$ linearisation altogether—is needed if the optimal unrestricted constant lies near small single digits.
