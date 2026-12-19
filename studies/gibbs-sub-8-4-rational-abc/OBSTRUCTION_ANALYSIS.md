# Structural Obstruction Analysis for the Rational `abc` Inner Slope

Peeling the exact constants inside the Witt-vector auxiliary polynomial engine of `lsernau/abc-lean` separates what can be achieved by pure auxiliary-polynomial accounting from the exact structural barriers that require modifying the outer vanishing / jet-elimination engine.

## 1. Exact scaling of the three-puncture Gibbs count

Set $A = p^m$ ($m = 2^l$), $B = b A$, $\beta = (\log 2) / B$, and parametrise the differential degree, margins, and cap in dimensionless units of $b$:

$$D = b l + x_0 b, \qquad i_1 = x_1 b, \qquad i_2 = x_2 b, \qquad u = y b, \qquad j = (y + x_2) b + O(1),$$

with $q_s = 2^{-x_0}$, $q_1 = 2^{-x_1}$, and $q_2 = 2^{-x_2}$. Because `Abc.FormBounds.threshold` raises `sizeBound = bound ^ (2*m + 7)` to a power proportional to `m + 1`, the double-exponential inner exponent grows as $2 \log_2 m + O(\log \log m) = 2 l + O(\log l)$. Since $D \ge j_{\text{eff}} (n + 2)$ requires $l \sim (j_{\text{eff}} / b) n$, the asymptotic rational `abc` inner slope is exactly

$$S = 2 \cdot \frac{j_{\text{eff}}}{b} = 2(y + x_2).$$

## 2. Progression of exact optima on stock upstream `abc-lean`

| Mechanism | Count inequality | Exact continuous infimum | Certified rational slope |
|---|---|---:|---:|
| Upstream coarse convexity + 4 pole series + $e = +1$ | $2(E(L) + 4 B q_s) < E(U)$ | $\approx 11.23$ | $12$ (and $1437/128$ via chart/range tuning) |
| Harmonic sandwich + free $e = +1$ + asymmetric $(i_1, i_2)$ (4 pole series) | $2(E(L) + P_+ + P_-) < E(U)$ | $8.397685$ | $26879 / 3200 = 8.3996875$ |
| **+ Infinity deduplication ($e < 0$ at $c=1$ free from $c=0$, 3 punctures $\{0,1,\infty\}$)** | $2(E(L) + P_+) + P_- < E(U)$ | **$7.644220$** | **$12233 / 1600 = 7.645625$** |
| + Exact continuous Gumbel law ($E_1$ for $E(L)$ and $\operatorname{Ein}$ for $P_+, P_-$) | $2(E_1(q_s q_1) + P_+^{\mathrm{Ein}}) + P_-^{\mathrm{Ein}} < E_1(q_s 2^{-y})$ | **$7.506560$** | open ($0.139$ gap below $12233/1600$) |

Why infinity deduplication works: for every $e < 0$ and any constant $c \in W_p(K)$,

$$c + u^e w = u^e \bigl(c u^{-e} + w\bigr),$$

and because $-e > 0$, $(u, w) \mapsto (u, c u^{-e} + w)$ is a polynomial Witt substitution (`hasPoleOrderLE_translate_of_neg`). Imposing negative-exponent poles once at $c = 0$ therefore enforces them at $c = 1$ with zero additional linear conditions, halving $P_-$ and making the optimal lower and upper margins equal ($q_1 = q_2 = 1 / (1 + q_s)$ under the linear tail bound).

## 3. Exact bare-form walls remaining below `7.50656`

Two distinct walls prevent pushing the slope below $7.50656$ (and certainly below $7$ or $6$) within the stock `Abc.FormBounds` + two-centre Gibbs architecture:

1. **Three-puncture Gibbs counting wall (kernel-certified in `gibbs_three_puncture_sharpness_wall`):**
   Adding $2\mu = 2\mathbb{E}_\beta[U]$ to both sides of $2(E(L) + P_+) + P_- < E(U)$ and applying $\mu \le H_m / \beta$ forces

   $$2 L + 2 P_+ + P_- < U + \frac{H_m}{\beta} + \frac{m e^{-\beta U}}{\beta}.$$

   Even replacing the linear union bound `tailBound m β c = m exp(-β c)` with the exact limiting Gumbel law $G_m = \sum_{j=1}^m \operatorname{Exp}(j) \stackrel{d}{=} \max_{1 \le k \le m} \operatorname{Exp}(1)$ (whose exact deficit is $E_1(m e^{-\beta c})/\beta$ and whose exact pole integrals are $\operatorname{Ein}(q_s q^e)/(e\beta)$), the global infimum over all $(x_0, x_1, x_2) \in \mathbb{R} \times \mathbb{R}_{>0}^2$ is $S_{\mathrm{Gumbel}} = 7.50655965\ldots$ (attained near $x_0 \approx 2.35$, $x_1 = x_2 \approx 0.25$). Furthermore, $\tau(x) = 1 - x$ symmetry ($P(1-x) = P(x)$) halves both unknowns and $c=0,1$ conditions identically, reproducing the same inequality with zero further gain.

2. **Quadratic depth-exponent wall in `FormBounds.threshold`:**
   The leading factor $2$ in $S = 2(j_{\text{eff}} / b)$ comes directly from the product of two linear-in-$m$ exponents: `(2*m + 7)` from `eliminationDegree` in `JetElimination` and `(m + 1)` from `InVanishingRange.degree_le` in `WittVanishing.Range`. Reducing $S$ substantially below $7.5$ (for example below $4$) therefore requires either replacing the independent single-variable Gibbs weight law / two-centre counting formulation or tightening the $O(m^2)$ exponent coupling between `JetElimination` and `WittVanishing.Range`.
