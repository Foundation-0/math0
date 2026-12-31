# Rate sharpness, hard-core fugacity phase transitions, and neighbor families

This note records exact rational follow-ups to the $k = 3$ Taletskii domination proof, verified by `verify_taletskii_neighbors.py` using pure standard-library `Fraction` arithmetic with zero `assert` statements.

## 1. Exact sharpness of the exchange base

### 1.1 Proof-window quartic

Combining the three rational lemmas of the $m = 3$ proof yields an exact open window for $t > 1$:

- **Restoration ceiling:** $2 > t^3$, $3/2 > t^2$, and $5/4 > t$ are pinned by $j = 1$ at $t_{\mathrm{hi}} = \sqrt{3/2} \approx 1.224745$ (bracketed by $153093/125000 < \sqrt{3/2} < 244949/200000$).

- **Allowance-1 pivot floor:** At $(d, h) = (2, 0)$ with one leaving edge ($e_u = 1$) and worst ratio-cube corner $(1, 1)$, the margin is $(4t^4 - 3t^3 - 2t - 1)/t^3$. Its unique positive root $r_{2,0} \approx 1.221912$ (bracketed by $152739/125000 < r_{2,0} < 1221913/1000000$) exceeds every other $(d, h)$ threshold.

- **All-$c \ge 2$ base:** With $(a, b) = (153/100, 487/500)$, both $tb > 1$ and $a b^5 t^2 > 2$ hold across $(r_{2,0}, \sqrt{3/2})$, certified down to $t = 611/500 = 1.2220$ at cutoff $d_0 = 9$.

Exhaustive Farey search proves that $t = 11/9$ is the unique rational with denominator $q < 49$ inside $(r_{2,0}, \sqrt{3/2})$ (next: $60/49$) and the unique rational with $q < 32$ inside $((11/5)^{1/4}, \sqrt{3/2})$ (next: $39/32$).

### 1.2 Extremal clique lower bounds

Over all cliques $K_n$ ($2 \le n \le 20$, $1 \le c \le n - 1$) and all 3,119 finite $(G, r)$ instances on $n \le 4$, the unit-allowance clique ratios are:

| Regime $m$ | Extremal clique ($c \equiv 1$) | Exact lower bound | Decimal | Gap to $11/9$ |
|---|---|---|---|---|
| $m = 0$ | $K_2$ ($F = 4, i = 3, C = 2$) | $(4/3)^{1/2}$ | 1.154701 | -5.52% |
| $m = 1$ | $K_3$ ($F = 7, i = 4, C = 3$) | $(7/4)^{1/3}$ | 1.205071 | -1.40% |
| $m = 2$ | $K_4$ ($F = 11, i = 5, C = 4$) | $(11/5)^{1/4}$ | 1.217883 | -0.355% |
| $m = 3$ | $K_4$ ($F = 11, i = 5, C = 4$) | $(11/5)^{1/4}$ | 1.217883 | -0.355% |

Because $11^5 \cdot 3^4 = 13{,}045{,}131 > 12{,}800{,}000 = 8^4 \cdot 5^5$, $K_4$ ($r \equiv 2$) strictly exceeds $K_5$ ($r \equiv 3$, $(8/3)^{1/5} \approx 1.216729$). In fact $n = 4$ uniquely maximizes $((1 + n + \binom{n}{2})/(n + 1))^{1/n}$ over all $n \ge 2$.

## 2. Hard-core fugacity phase transitions

For $\lambda > 0$, define the fugacity polynomials weighting omitted vertices identically to independent vertices:

$$Z_F(G, r; \lambda) = \sum_{D \text{ } r\text{-dom}} \lambda^{|V \setminus D|}, \qquad Z_I(G; \lambda) = \sum_{I \in \mathcal{I}(G)} \lambda^{|I|}.$$

At $\lambda = 1$, $Z_F = D_r(G)$ and $Z_I = i(G)$.

### 2.1 Low-fugacity rescue for higher demands

As $\lambda \to 0^+$, the restoration ceiling $t_{\mathrm{hi}}(\lambda) = (1 + \lambda)^{1/m} = 1 + \lambda/m + O(\lambda^2)$ grows linearly while clique excess grows quadratically as $1 + O(\lambda^2)$. Therefore every $k \ge 1$ satisfies the weighted inequality at sufficiently small fugacity.

Exact `Fraction` certificates verify the full three-lemma weighted induction at the following parameters:

| Regime | Fugacity $\lambda$ | Rate $t$ | Base $(a, b)$ | Cutoff $d_0$ | Scope |
|---|---|---|---|---|---|
| $m = 3$ | $1$ | $11/9$ | $(153/100, 487/500)$ | 9 | Main theorem |
| $m = 3$ | $1$ | $611/500$ | $(153/100, 487/500)$ | 9 | Tightened rate |
| $m = 3$ | $1/2$ | $1123/1000$ | $(129/100, 197/200)$ | 9 | Low fugacity |
| $m = 3$ | $51/50 = 1.02$ | $6131/5000$ | $(39/25, 971/1000)$ | 8 | Certified above $\lambda = 1$ |
| $m = 4$ | $1/10$ | $511/500$ | $(107/100, 499/500)$ | 17 | Rescues $k = 4$ |
| $m = 4$ | $13/100$ | $1031/1000$ | $(217/200, 997/1000)$ | 14 | Rescues $k = 4$ at $\lambda = 0.13$ |
| $m = 5$ | $1/50$ | $2007/2000$ | $(203/200, 4999/5000)$ | 38 | Rescues $k = 5$ at $\lambda = 0.02$ |

### 2.2 High-fugacity failure walls

Exact polynomial witnesses prove that $k = 3$ is a finite-fugacity phase in both the variable-demand and uniform regimes:

| Class | Witness graph and demands | Order $n$ | Failure threshold |
|---|---|---|---|
| $0 \le r_v \le 3$ | $2K_2$, $r = (0, 0, 1, 3)$ | 4 | $\lambda > \varphi = (1 + \sqrt{5})/2 \approx 1.618034$ |
| $1 \le r_v \le 3$ | $K_3 \sqcup K_2$, $r = (1, 1, 2, 1, 3)$ | 5 | $\lambda > 1 + \sqrt{2} \approx 2.414214$ |
| $1 \le r_v \le 3$ | $K_4(2,2,2,2) \sqcup 2K_2(1,3)$ | 8 | $\lambda > 1.06998347$ |
| Uniform $k = 3$ | $K_5 \sqcup 5\,\mathrm{subdiv}(K_{3,3})$ | 40 | $\lambda > 11.727489$ |
| Uniform $k = 3$ | $K_5 \sqcup 5\,\mathrm{subdiv}(K_4)$ | 30 | $\lambda > 109.148795$ |
| Uniform $k = 4$ | $K_6 \sqcup K_2$ | 8 | $\lambda > 2/3$ |
| Uniform $k = 4$ | $2K_6 \sqcup 3K_1$ | 15 | $\lambda \in (0.300181, 3.193994)$ |
| Uniform $k = 5$ | $(K_7 - e) \sqcup K_1$ | 8 | $\lambda \in (\varphi^{-2}, \varphi^2)$ |

Thus the variable-demand $k = 3$ phase boundary is bracketed in $\lambda_c^{\mathrm{var}}(3) \in [1.02, 1.069984]$, the uniform $k = 3$ boundary lies in $[1.02, 11.7275]$, and the uniform $k = 4$ boundary lies in $[0.13, 0.300181]$.

## 3. Neighbor combinatorial families

- **$k$-dependent sets $s_k(G)$:** Setting $c_v \equiv k$ in the weighted counting lemma gives $s_k(G) \le (11/9)^{k|V|} i(G)$ for every graph with $\Delta(G) \le k + 3$. At $k = 1$ (induced matchings, $\Delta \le 4$), $s_1(G) \le (11/9)^n i(G)$ holds across all 1,099 graphs on $n \le 5$ vertices, within 0.355% of $K_4$'s $(11/5)^{n/4}$.

- **$k$-defective 2-colorings $c_2^{(k)}(G)$:** Every $k$-defective 2-coloring restricts one color class to a $k$-dependent set, giving $c_2^{(k)}(G) \le s_k(G) \le (11/9)^{k|V|} i(G)$ when $\Delta(G) \le k + 3$.

- **Total $k$-domination $D_k^{\mathrm{tot}}(G)$:** When every $v \in V$ (including $v \in D$) must have at least $k$ neighbors in $D$ and $2|E| \le k|V|$, $D_k^{\mathrm{tot}}(G) = 1$ for $k$-regular graphs and $0$ otherwise, strictly below $i(G)$ for every nonempty graph (verified across 4,032 cases for $n \le 5, k = 1..5$).

- **Distance-2 $k$-domination $D_k^{(2)}(G)$:** Replacing adjacency by distance at most 2 breaks linear degree-sum conservation. On $K_{1,3}$ ($n = 4$, average degree $3/2 \le 2$), $K_{1,3}^2 = K_4$ gives $D_2^{(2)}(K_{1,3}) = 11 > i(K_{1,3}) = 9 > i(K_4) = 5$.
