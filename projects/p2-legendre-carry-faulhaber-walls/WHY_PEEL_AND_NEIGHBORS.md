# Why the Linear Wall Floor Breaks at $p^2$: Carry Cascades, Collinearity, and Neighbouring Obstructions

**Author:** Ahraz Arifuddin

---

## 1. The Counterexample That Breaks the Linear Law

For $p = 5$, applying the difference-operator filtration
$$D_K = \prod_{j=3}^{K} \left(\Delta - p^j \mathrm{id}\right)$$
to the binomial sequence $S(p^r; m, s, -4)$ at $s = 1, m = 0$ gives a Newton-order bound $\min_d g_p(d) - \lfloor (K + 1)/p \rfloor$ that stays nonnegative at every checked depth, $K = 3, 4, \dots, 22$ (twenty depths), relative to the naive filtration bound $B(K, r) = (K + 1)r - \binom{K - 1}{2}$. At $p = 7$ the same bound stays nonnegative at every checked depth, $K = 3, \dots, 46$ (forty-four depths). This is consistent with the linear floor, conditional on the Newton-order model; it does not check the actual filtered valuation at each depth, and direct sequence runs show that valuation above the floor (for example $p = 5$, $K = 5, 6$ and $p = 3$, $K = 3$). These are finite computations. No general proof is given for depths beyond these ranges.

It fails abruptly at $K = p^2 - 2$:

- At $p = 5$, $K = 23$, $r = 22$, the naive bound is $297$ and the linear floor predicts $293$. Exact evaluation gives $v_5(Z_{23}(22)) = 292$ with leading unit $2 \pmod 5$. At $K = 24$, $r = 23$, the naive bound is $322$, the linear floor predicts $317$, and the actual valuation is $316$ (unit $3 \pmod 5$).
- At $p = 7$, $K = 47$, $r = 46$, the naive bound is $1173$, the linear floor predicts $1167$, and the exact series drops to $1166$ (mode $d = 49$, order $41$, leading unit $3 \pmod 7$).

The failure was not found by pushing a brute-force table until something cracked; it emerged when the formal generating series $T(u) = \exp(\log T(u))$ was expanded up to degree $p^2$ alongside its logarithm. At $p = 5$, degree $10$ acquires order $8$ inside $T(u)$ even though $\log T(u)$ has no degree-$10$ term at all — the contribution comes purely from $L_5^2 / 2!$. Once exponentiation enters, the $p$-th power $L_p^p / p!$ at degree $d = p^2$ divides by $p!$, injecting an extra pole of order $v_p(p!) = 1$ that is invisible in any additive analysis of $\log T(u)$.

There is a straightforward methodological lesson here. Whenever a $p$-adic filtration acts on an exponential generating function or divided-power series, finite sweeps up to $O(p)$ can certify a false linear law with zero residual across dozens of depths. Falsification has to bracket the multiplicative carry-resonance stencil $K \in \{p^2 - 3, p^2 - 2, p^2 - 1, p^2, p^2 + 1\}$ — and for $p = 3$, the cubic resonance at $K = p^3 - 3 = 24$.

---

## 2. Peeling `292 vs 293` Down to Algebraic Bedrock

### Why $d = 25$ beats $d = 24$ at $K = 23$

The operator $D_K$ annihilates modes of degree $d \le K$, leaving surviving modes $d \ge K + 1$. Each surviving mode enters at $r = K - 1$ with effective Newton-polygon order
$$g_p(d) := d - v_p(d!).$$
Looking at the discrete step difference isolates the whole mechanism in one line:
$$g_p(d) - g_p(d - 1) = 1 - v_p(d).$$
When $p \nmid d$, $g_p$ climbs by $+1$. When $v_p(d) = 1$, $g_p$ holds flat ($+0$), tracing the familiar linear staircase of slope $1 - 1/p$ that $\lfloor (K + 1)/p \rfloor$ tracks. Whenever $v_p(d) = k \ge 2$, however, $g_p$ steps **backwards** by $-(k - 1)$:

- At $d = p^2$, $g_p(p^2 - 1) = p^2 - p$ while $g_p(p^2) = p^2 - p - 1$.
- At $K = p^2 - 3$, mode $d = p^2 - 2$ still survives with order $p^2 - p - 1$, tying $d = p^2$ so no break appears.
- At $K = p^2 - 2$, $D_K$ kills $d = p^2 - 2$. The new lead mode $d = p^2 - 1$ sits at order $p^2 - p$, and the higher mode $d = p^2$ undercuts it by $-1$ (provided its leading coefficient does not cancel modulo $p$).
- At $K = p^2 - 1$, $d = p^2$ becomes the lead mode itself and still sits $1$ below $p^2 - \lfloor p^2 / p \rfloor$.

The exact same backward step causes every prime power $d = p^k$ ($1 \le k \le p$) to telegraph its breakdown **$k - 1$ steps early**, at $K = p^k - k$: $K = p^2 - 2$ at $p^2$ and $K = p^3 - 3$ at $p^3$.

### Why exponentiation breaks past squarefree Bernoulli denominators

At the first wall $K = p - 1$, the pole at degree $d = p$ inside $\log T(u)$ comes from the Clausen–von Staudt denominator $v_p(B_{p-1}) = -1$. Bernoulli denominators remain squarefree ($v_p(B_{2k}) \ge -1$ for all $k$), so a purely additive series could never produce a carry cliff at $p^2$. The cliff is purely multiplicative: raising the single pole $L_p u^p$ to the $p$-th power inside $\exp(\log T(u))$ produces $(L_p u^p)^p / p!$. The numerator supplies $-p$ (already accounted for by the linear floor); the factorial denominator $1/p!$ injects the extra $-1$.

### Legendre carries and the exact surplus formula

By Legendre's identity (formalised without axioms in `LegendreCarryWalls.lean`),
$$(p - 1)\,v_p(d!) + s_p(d) = d,$$
where $s_p(d)$ is the base-$p$ digit sum of $d$. Under Kummer's carry interpretation, $v_p(d!)$ counts every base-$p$ carry generated when adding $1$ repeatedly $d$ times. The linear floor $\lfloor d/p \rfloor$ counts only first-column carries ($p^0 \to p^1$). Subtracting the two leaves the exact higher-order carry cascade:
$$v_p(d!) - \left\lfloor \frac{d}{p} \right\rfloor = v_p\!\left(\left\lfloor \frac{d}{p} \right\rfloor!\right).$$
At $d = p^k$ ($k \ge 1$), the base-$p$ expansion is $10\dots0_p$, attaining the sharp minimum $s_p(p^k) = 1$ and the exact carry surplus
$$\operatorname{surplus}_p(p^k) = \frac{p^{k-1} - 1}{p - 1} = 1 + p + \dots + p^{k-2}.$$
Hence the surplus is strictly $0$ at $k = 1$, strictly $1$ at $k = 2$ for every base $p \ge 2$, and $p + 1$ at $k = 3$ ($4$ for $p = 3$, $6$ for $p = 5$, $8$ for $p = 7$).

### Analytic bedrock: the Dwork / Artin–Hasse radius $p^{-1/(p-1)}$

Rewriting Legendre's identity directly for $g_p(d)$ gives
$$g_p(d) = \frac{p - 2}{p - 1}\,d + \frac{s_p(d)}{p - 1}.$$
This is the exact $p$-adic valuation of $p^d / d!$. Its limiting slope $1 - \frac{1}{p - 1} = \frac{p - 2}{p - 1}$ reflects the convergence radius $|u|_p < p^{-1/(p-1)}$ of the $p$-adic exponential $\exp(u) = \sum_{d \ge 0} u^d / d!$. Looking back from this form, the flaw in $\lfloor (K + 1)/p \rfloor$ is transparent: it implicitly assumed a radius $p^{-1/p}$ rather than $p^{-1/(p-1)}$. The slope gap
$$\frac{1}{p - 1} - \frac{1}{p} = \frac{1}{p(p - 1)}$$
accumulates to $1$ precisely at $d = p^2$ and to $\frac{p^{k-1} - 1}{p - 1}$ at $d = p^k$.

Replacing the broken linear floor with the Legendre-carry minimum
$$G_p^{\min}(K) := \min_{d \ge K + 1} g_p(d) = \min_{d \ge K + 1} \frac{(p - 2)d + s_p(d)}{p - 1}$$
turns the entire tower into an exact law. Because $g_p(d) \ge \frac{(p - 2)d + 1}{p - 1}$, the minimum over all $d \ge K + 1$ is always attained inside the finite interval $[K + 1, p^{\lceil \log_p(K + 1) \rceil}]$.

---

## 3. Five Neighbouring Findings and Corrections

### 3.1 Post-cliff rebound and the $p^3$ cliff

Immediately after $K = p^2 - 1$, $D_{p^2}$ kills the prime-power mode $d = p^2$ and the valuation rebounds **above** the linear floor before settling back:

- For $p = 5$: $K = 23, 24 \to -1$ (mode $25$, order $19$); $K = 25 \to +1$ (tying modes $26, 28$, order $22$ vs linear floor $21$); $K = 26 \to 0$; $K = 27 = 5^2 + 2 \to -1$ (mode $28$ from $L_5^5/5! \cdot L_3$); $K = 28, 29 \to -1$ (mode $30$). Continuing to $p^3$, $d = 125$ gives $v_5(125!) = 31$, order $94$ (leading unit $1$), surplus $6$, telegraphing at $K = 122 = 5^3 - 3$ (`diff = -5`) and reaching `-6` at $K = 124$.
- For $p = 7$: exact mirror behaviour — $0$ breaks for $K \le 46$, $-1$ cliff at $K = 47, 48$ ($d = 49$, order $41$, unit $3$), $+1$ rebound at $K = 49$ (tying modes $50, 52$), $0$ at $K = 50$, $-1$ at $K = 51$ (mode $52$).
- For $p = 3$: $d = 9$ hits surplus $1$ at $K = 7, 8$; $d = 18$ hits surplus $2$ at $K = 16, 17$; $d = 27 = 3^3$ hits $v_3(27!) = 13$, order $14$ (unit $2$), surplus $4$, telegraphing at $K = 24, 25, 26$ (`diff = -3, -4, -4`).
- For $p = 11$ and $p = 13$, direct modular evaluation confirms zero drops for $K < p - 1$ and the exact $-1$ drop at $K = p - 1$ ($p = 11, K = 10, r = 9 \to 62$ vs $63$; $p = 13, K = 12, r = 11 \to 87$ vs $88$).

### 3.2 Genus-1 CM families ($s \in \{3, 4, 6\}$): ordinary vs supersingular split and universal non-cancellation

For the three genus-1 CM families ($s = 3, 6$: $p \equiv 1 \pmod 3$ ordinary vs $p \equiv 2 \pmod 3$ supersingular; $s = 4$: $p \equiv 1 \pmod 4$ ordinary vs $p \equiv 3 \pmod 4$ supersingular), filtering additionally by the Frobenius polynomials $Q_j(t_s) = \Delta^2 - t_s p^j \Delta + p^{2j + 1}$ introduces the factor $(1 - a_p) \bmod p$ on the boundary mode $d = K + 1$.

A natural question is whether supersingular Hasse vanishing ($a_p \equiv 0 \pmod p$) or ordinary trace cancellation ($a_p \equiv 1 \pmod p$) can suppress or shift the $K = p - 1$ wall. It never can, for any prime $p \ge 5$:

- Each underlying elliptic curve $E_s / \mathbb{F}_p$ carries rational $2$-torsion, forcing $a_p = t_s$ to be **even**.
- By the Hasse bound $|a_p| < 2\sqrt{p}$, for all $p \ge 7$ we have $|a_p| < p - 1$, so $a_p \equiv 1 \pmod p$ is impossible (and for $p = 5$, the traces are $a_5 \in \{0, -2\}$, giving $1 - a_5 \in \{1, 3\} \not\equiv 0 \pmod 5$).

Consequently, $1 - a_p \not\equiv 0 \pmod p$ for every prime $p \ge 5$ (explicitly verified across all 24 primes $5 \le p \le 101$). Supersingular and ordinary primes hit the exact same $K = p - 1$ drop (including all three supersingular curves at $p = 11, K = 10, r = 28 \to 171$ vs $172$). The ordinary/supersingular split shows up purely in two places:

1. **Leading unit modulo $p$ when $d = K + 1$:** On the tropical boundary where the surviving mode is $d = K + 1$, ordinary primes multiply the supersingular leading unit by $(1 - a_p) \bmod p$. At $p = 5, m = 0, K = 4, r = 11$, supersingular $s = 3, 6$ give `[35, 2]` while ordinary $s = 4$ ($1 - a_5 = 3$) gives `[35, 1]`; at $K = 9, r = 26$, supersingular gives `[149, 4]` while ordinary gives `[149, 2]`.
2. **Boundary truncation at $r_0 = 3K - 2$:** At $p = 5, m = 0$, supersingular traces show zero deficit at $r = 10, 25$ whereas ordinary $s = 4$ already drops by $1$ at $r = 10$ and $2$ at $r = 25$.

The same split governs the CM $p^2$ cliff at $p = 5, m = 0$: at $K = 23, r = 68$, all three families drop to $867$ vs linear floor $868$ (CM base $872$) with identical unit $2 \pmod 5$ because $d = 25 > 24$ sits strictly off the $d = K + 1$ boundary. At $K = 24, r = 71$, all three drop to $940$ vs floor $941$ (base $946$), and because $d = 25 = K + 1$ now sits on the boundary, the leading unit splits cleanly: `3` for supersingular $s = 3, 6$ versus `4` for ordinary $s = 4$ ($3 \cdot 3 \equiv 4 \pmod 5$). One scope caveat is worth stating explicitly: at $m = 0$, $\binom{sk}{sk} = 1$, so the sequence itself is the central binomial sequence filtered by $D_K \prod Q_j(t_s)$; genuine $s$-dependent CM binomials ($m \ne 0$) are verified directly through $K = 9$ at $p = 5$ and $K = p - 1$ at $p = 5, 7, 11$.

### 3.3 Exact collinearity of $(p^k, g_p(p^k))$ — correcting a plausible intuition

It is tempting to guess that the lower hull through $(p^k, y_k)$ where $y_k = g_p(p^k)$ is strictly convex with segment slopes decreasing toward $(p - 2)/(p - 1)$. That guess is **false**. Because $(p - 1) y_k = (p - 2) p^k + 1$ for every $k \ge 0$, every consecutive chord $(p^k, y_k) \to (p^{k+1}, y_{k+1})$ has the **exact same constant slope**:
$$\frac{y_{k+1} - y_k}{p^{k+1} - p^k} = \frac{p - 2}{p - 1}.$$
All prime-power vertices $(p^k, y_k)$ are strictly collinear on the supporting line $(p - 1) y = (p - 2) x + 1$. What strictly decreases toward $(p - 2)/(p - 1)$ are the **origin-anchored chords** $(0, 0) \to (p^k, y_k)$, whose slopes are $\frac{p - 2}{p - 1} + \frac{1}{(p - 1) p^k}$. On the active filtration hull starting at $(3, 3)$ ($p \ge 5$), there is a single strictly convex corner at $(p, p - 1)$ (initial slope $\frac{p - 4}{p - 3} < \frac{p - 2}{p - 1}$), followed by the collinear ray through every $(p^k, y_k)$.

The closest off-power near-misses above this supporting line are precisely the integers with base-$p$ digit sum $s_p(d) = 2$ (that is, $d = 2p^k$ and $d = p^j + p^k$ with $j < k$), lying at exact vertical distance $\frac{1}{p - 1}$ above the ray.

### 3.4 $m$-shift antipodes and full-tower wall annihilation for $s = 2$

Sweeping the parameter $m$ at the $p = 5, K = 23, r = 22$ cliff exposes two sharply distinct cancellation regimes:

- **$s = 1$ (uniform lift tower around odd vanishing at $m = 1$):** Every checked $m \not\equiv 1 \pmod 5$ stays pinned at $v_5 = 292$. At $m = 1$, $S(x; 1, 1, -4) = 0$ identically for all odd $x$ (even $n = 2$ snaps straight back to `[292, 2]`). For $m \equiv 1 \pmod 5$ with $m \ne 1$, the valuation fits the lift law below on the checked values only; it is not proved for all $m$
  $$v_5(Z_{23}(22)) = 292 + v_5(m - 1), \qquad \text{leading unit } \equiv 3 \cdot \frac{m - 1}{5^{v_5(m - 1)}} \pmod 5,$$
  checked at $m \in \{-4, 26, 126\}$ (alongside all five residue classes $m \in \{0, 1, 2, 3, 4\}$).
- **$s = 2$ (full-tower mod-$p$ annihilation at $p = 5$ and $p = 7$, contrasting with $p = 11$ and $p = 13$):**
  - At $p = 5$, **every checked** $m \equiv 3 \pmod 5$ (checked at $K = 23, 24$ for $m = 3$ alongside all five residue classes $m \in \{0, 1, 2, 3, 4\}$, and across $K \in \{4, 9, 14\}$ for $m \in \{-2, 3, 8\}$) annihilates the wall tower: at $K = 23, r = 22$, the valuation jumps by $+5$ from $292$ straight to the naive bound `[297, 3]`; at $K = 24, r = 23$, it jumps by $+7$ from $316$ to `[323, 1]` (exceeding the naive bound $322$).
  - At $p = 7$, **every checked** $m \equiv 6 \pmod 7$ ($m \in \{-1, 6, 13\}$) annihilates both $K = 6$ and $K = 13$ with non-negative difference against the naive bound.
  - At $p = 11$, $m \equiv 2 \pmod{11}$ cancels at $K = 10$ **only** (`diff = 0` at $K = 10$, then `-1` immediately returns at $K = 11, 12, 13$).
  - At $p = 13$, **no** residue class cancels at $K = 12$ — all $13$ classes $m = 0, \dots, 12$ drop to $87$.

Both full-tower annihilators ($m \equiv -2 \pmod 5$ and $m \equiv -1 \pmod 7$) lie inside the boundary-vanishing locus where $2\binom{m+2}{2} \equiv 2\binom{m+3}{3} \equiv 0 \pmod p$, yet the mechanism that upgrades this congruence into full-tower annihilation at $p = 5$ and $p = 7$ while leaving $p = 11$ single-order and $p = 13$ uncanceled remains open.

### 3.5 Strict operator-level cross-domain classification

| Domain / Structure | Classification | Exact Basis or Obstruction |
|---|---|---|
| Tropical valuation cones & hypersurfaces ($\Sigma_{\mathrm{trop}}$) | **Exact isomorphism** | Filtration valuations $\min_i(\alpha_i)$ are literal tropicalisations; multiplicity $\ge 2$ on $\Sigma_{\mathrm{trop}}$ is the exact locus of ordinary CM unit shifts and $m$-shift cancellations. |
| Dwork / Artin–Hasse convergence radius $p^{-1/(p-1)}$ & Kummer carries | **Exact isomorphism** | $g_p(d) = \frac{p-2}{p-1}d + \frac{s_p(d)}{p-1}$ is the valuation of $p^d / d!$; prime powers achieve the sharp minimum $s_p(p^k) = 1$. |
| Clausen–von Staudt Bernoulli denominators | **Structural analogue with obstruction** | Supplies the $d = p$ pole in $\log T(u)$, but Bernoulli denominators are squarefree ($\le p^1$); the $p^2$ cliff comes purely from multiplicative exponentiation $L_p^p / p!$. |
| Euclidean lattice quantisation & sphere-packing bounds | **Rejected vocabulary analogy** | Shared labels ("walls", "floors", "carries", "hulls") obscure an incompatible metric: ultrametric $\mathbb{Q}_p$ valuations admit no typed operator morphism to Archimedean $\ell_2$ Voronoi distortion. |
