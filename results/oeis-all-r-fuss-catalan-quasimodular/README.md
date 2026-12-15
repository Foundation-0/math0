# All-$r$ Fuss–Catalan Quasimodular Family: Lagrange–Burgers Flow, Weierstrass–Eisenstein Exponential Identity, and All-Primes $p^2$ Cusp-Form Congruence

Paul D. Hanna's bivariate theta-series entries [OEIS A355350](https://oeis.org/A355350) ($r = 0$) and [OEIS A355360](https://oeis.org/A355360) ($r = 1$) sit inside a single one-parameter compositional flow over the quasimodular ring $\mathbb{Q}[E_2, E_4, E_6]$:
$$A_r(x, y) = A_0\!\left(x,\, y\, A_r(x, y)^r\right), \qquad r \in \mathbb{Q}.$$
Under the column normalisation $B_r(x, u) = A_r\!\left(x,\, u / (x P(x)^3)\right) = \sum_{k \ge 0} F_{r, k}(x)\, u^k$, where $P(x)^{-3} = \prod_{m \ge 1}(1 - x^m)^3 = \sum_{n \ge 0} (-1)^n (2n + 1)\, x^{n(n+1)/2}$ by Jacobi's cube identity, the family satisfies
$$u\, P(x)^{-3}\, B_r(x, u)^r = \sum_{n \ge 0} (-1)^n x^{n(n+1)/2}\!\left(B_r(x, u)^n - B_r(x, u)^{-(n+1)}\right).$$
Every column $F_{r, k}(x)$ for all $k \ge 1$ and all $r \in \mathbb{Q}$ belongs to the graded quasimodular ring $\widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{Q}[E_2, E_4, E_6]_{\le 2\lfloor(k-1)/2\rfloor}$ and admits a non-recursive closed exponential master formula in $\beta_k(r) = k r + \frac{k+2}{2}$ and the normalised Eisenstein series $E_{2m}$.

This package provides a self-contained, zero-`Mathlib` Lean `4.36.0` formalisation (`Init` only, `-DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, axioms strictly `[]` or `[propext]`, kernel-checked with `leanchecker --fresh`) together with an independent zero-shared-code exact-$\mathbb{Q}$ Python verifier (`verify.py`, standard library only).

---

## Attribution and Provenance

- **Paul D. Hanna** introduced the bivariate theta-series functional equations and conjectured the divisor-sum column formulas in [OEIS A355350](https://oeis.org/A355350) ($r = 0$) and [OEIS A355360](https://oeis.org/A355360) ($r = 1$).
- **Lucas Daniel Flowers** ([`lflowers01/oeis-a355350@64042aef`](https://github.com/lflowers01/oeis-a355350/tree/64042aef)) gave the first machine-checked quasimodular proof of Columns 3–5 of OEIS A355350 ($r = 0$). Zero code is copied from that repository; all Lean modules and exact-$\mathbb{Q}$ verification scripts here are written independently from first principles.
- **`Foundation-0/math0`** (`results/oeis-a355360/`) previously formalised Columns 1–2 of OEIS A355360 ($r = 1$). The present work unifies both entries into the full rational $r$-family, proves quasimodular closure for all $k \ge 1$ and all $r \in \mathbb{Q}$, gives exact symbolic formulas for Columns $k = 1..8$, resolves the root-collapse mechanism behind the perfect-square coefficient at $k = 5$, establishes the sharp onset of Ramanujan's discriminant cusp form $\Delta$ at $k = 13$, proves the Weierstrass–Eisenstein exponential identity for $H(w)$ together with the closed non-recursive Master Formula, and proves an all-primes $p \ge 5$ modulo-$p^2$ cusp-form congruence with exact witnesses at $p \in \{13, 17, 19\}$ and a sharp composite counterexample at $k = 21$.

---

## Main Results

### 1. General Spectral-Gap Lagrange–Burgers Threshold Law

Let $\mathcal{R}$ be any commutative $\mathbb{Q}$-algebra and $\Phi(u) = (1 - u)^{-1} + E(u) \in \mathcal{R}[[u]]$ with spectral gap $g \ge 1$, meaning $E(u) \in u^g \mathcal{R}[[u]]$. The compositional flow $\tilde{F}_r = \mathcal{L}_r(\Phi)$ uniquely determined by $\tilde{F}_r(u) = \Phi(u\,\tilde{F}_r(u)^r)$ obeys:

1. **Group law and inviscid Burgers PDE.** $\mathcal{L}_0(\Phi) = \Phi$, $\mathcal{L}_{r+s} = \mathcal{L}_r \circ \mathcal{L}_s$, and $U = \ln \tilde{F}_r$ satisfies the exact formal inviscid Burgers equation $\partial_r U = U \cdot (u\,\partial_u U)$ (equivalently $\partial_r U = U\,\partial_v U$ in $v = \ln u$).
2. **Exact binomial Lagrange–Bürmann expansion.** For every $k \ge 1$,
   $$[\,u^k\,]\,\tilde{F}_r(u) = C_k^{(r+1)} + \sum_{j=1}^{\lfloor k/g \rfloor} \frac{1}{j!}\left(\prod_{s=0}^{j-2}(rk - s)\right) [\,u^k\,]\!\left((1 - u)^{-(rk + 1 - j)} E(u)^j\right),$$
   where $C_k^{(r+1)} = \frac{1}{k}\binom{(r+1)k}{k-1}$ is the Fuss–Catalan polynomial.
3. **Window hierarchy and harmonic onsets.**
   - *Zero-defect window* ($1 \le k < g$): $F_{r, k} = C_k^{(r+1)} \cdot 1$.
   - *Linear universality window* ($g \le k < 2g$): $F_{r, k} = C_k^{(r+1)} \cdot 1 + [u^k]((1-u)^{-rk} E(u))$.
   - *Exact quadratic onset* ($k = 2g$): $F_{r, 2g} = C_{2g}^{(r+1)} \cdot 1 + [u^{2g}]((1-u)^{-2rg} E(u)) + g r\, e_g^2$. For $g = 3$ ($k = 6$), the nonlinear Burgers feedback is $+3 r\, e_3^2$, which vanishes over $\mathbb{Q}$ if and only if $r = 0$.
   - *Cubic onset for $g = 3$* ($k = 9$): the cubic Burgers harmonic is $+\frac{3 r (9 r - 1)}{2}\, e_3^3$.

### 2. All-$k$, All-$r$ Quasimodular Closure and Master Formula

Because the Jacobi cube exponents satisfy $\frac{n(n+1)}{2} = \frac{(2n+1)^2 - 1}{8}$, applying $\theta = x\frac{d}{dx}$ repeatedly to $P(x)^{-3}$ and using Ramanujan's differential algebra on $\mathbb{Q}[E_2, E_4, E_6]$,
$$\theta E_2 = \frac{E_2^2 - E_4}{12}, \qquad \theta E_4 = \frac{E_2 E_4 - E_6}{3}, \qquad \theta E_6 = \frac{E_2 E_6 - E_4^2}{2},$$
produces the covariant ladder
$$c_0 = 1, \qquad c_{m+1} = 8\,\theta c_m + E_2\, c_m \in \widetilde{M}_{2m+2}(\mathrm{SL}_2(\mathbb{Z})).$$
Setting $H(w) = \sum_{m \ge 0} \frac{c_m}{4^m (2m + 1)!}\, w^m$ and $\Psi_{k, j} = [w^j]\, H(w)^{-k} \in \widetilde{M}_{2j}(\mathrm{SL}_2(\mathbb{Z}))$, Lagrange–Bürmann inversion yields the unconditional **Master Formula** for all $k \ge 1$ and all $r \in \mathbb{Q}$:
$$F_{r, k} = \frac{1}{k} \sum_{j = 0}^{\lfloor (k-1)/2 \rfloor} \frac{\beta_k(r)^{k - 1 - 2j}}{(k - 1 - 2j)!}\,\Psi_{k, j}, \qquad \beta_k(r) = k r + \frac{k + 2}{2}.$$

Three immediate structural consequences are proved unconditionally for every $k \ge 1$:

- **Weight bound:** $F_{r, k} \in \widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}(\mathrm{SL}_2(\mathbb{Z}))$, with weight-$2j$ homogeneous projection $\mathrm{wt}_{2j}(F_{r, k}) = \frac{\beta_k(r)^{k-1-2j}}{k(k-1-2j)!}\Psi_{k, j}$.
- **Total vanishing of even columns:** at the rational root $r_* = -\frac{k+2}{2k}$ where $\beta_k(r_*) = 0$, every even column vanishes identically: $F_{-(k+2)/(2k),\, 2m} = 0$.
- **Pure top-weight odd columns:** at $r_* = -\frac{k+2}{2k}$, every odd column collapses to a single pure weight-$(k - 1)$ quasimodular form: $F_{-(k+2)/(2k),\, 2m+1} = \frac{1}{2m+1}\Psi_{2m+1, m} \in \widetilde{M}_{2m}(\mathrm{SL}_2(\mathbb{Z}))$.

---

### 3. Exact Symbolic All-$r$ Columns $k = 1..8$

Let $\Sigma_a(x) = \sum_{n \ge 1} \sigma_a(n)\, x^n$, so $E_2 = 1 - 24\Sigma_1$, $E_4 = 1 + 240\Sigma_3$, $E_6 = 1 - 504\Sigma_5$, and $\theta = x\frac{d}{dx}$. Writing $\beta_k = \beta_k(r) = k r + \frac{k+2}{2}$ and $C_k = C_k^{(r+1)} = \frac{1}{k}\binom{(r+1)k}{k-1}$:

| $k$ | $\beta_k(r)$ | Exact Eisenstein Basis ($E_2, E_4, E_6$) | Exact Divisor-Sum Basis ($C_k^{(r+1)}, \Sigma_a, \theta$) |
| :-: | :-: | :--- | :--- |
| $1$ | $r + \frac{3}{2}$ | $1$ | $1$ |
| $2$ | $2r + 2$ | $\frac{1}{2}\beta_2$ | $C_2$ |
| $3$ | $3r + \frac{5}{2}$ | $\frac{1}{6}\beta_3^2 - \frac{1}{24} E_2$ | $C_3 + \Sigma_1$ |
| $4$ | $4r + 3$ | $\frac{1}{24}\beta_4^3 - \frac{1}{24}\beta_4 E_2$ | $C_4 + \beta_4 \Sigma_1$ |
| $5$ | $5r + \frac{7}{2}$ | $\frac{1}{120}\beta_5^4 - \frac{1}{48}\beta_5^2 E_2 + \frac{5}{1152}E_2^2 + \frac{1}{2880}E_4$ | $C_5 + \frac{1}{2}\beta_5^2 \Sigma_1 - \frac{5}{4}\theta\Sigma_1 + \frac{9}{8}\Sigma_3$ |
| $6$ | $6r + 4$ | $\frac{1}{720}\beta_6^5 - \frac{1}{144}\beta_6^3 E_2 + \beta_6\!\left(\frac{1}{192}E_2^2 + \frac{1}{2880}E_4\right)$ | $C_6 + \frac{1}{6}\beta_6^3 \Sigma_1 - \frac{3}{2}\beta_6\,\theta\Sigma_1 + \frac{4}{3}\beta_6 \Sigma_3$ |
| $7$ | $7r + \frac{9}{2}$ | $\frac{1}{5040}\beta_7^6 - \frac{1}{576}\beta_7^4 E_2 + \beta_7^2\!\left(\frac{7}{2304}E_2^2 + \frac{1}{5760}E_4\right) - \frac{49}{82944}E_2^3 - \frac{7}{69120}E_2 E_4 - \frac{1}{181440}E_6$ | $C_7 + \frac{1}{24}\beta_7^4 \Sigma_1 - \frac{7}{8}\beta_7^2\theta\Sigma_1 + \frac{37}{48}\beta_7^2\Sigma_3 + \frac{49}{48}\theta^2\Sigma_1 - \frac{259}{192}\theta\Sigma_3 + \frac{45}{128}\Sigma_5$ |
| $8$ | $8r + 5$ | $\frac{1}{40320}\beta_8^7 - \frac{1}{2880}\beta_8^5 E_2 + \beta_8^3\!\left(\frac{1}{864}E_2^2 + \frac{1}{17280}E_4\right) + \beta_8\!\left(-\frac{1}{1296}E_2^3 - \frac{1}{8640}E_2 E_4 - \frac{1}{181440}E_6\right)$ | $C_8 + \frac{1}{120}\beta_8^5 \Sigma_1 - \frac{1}{3}\beta_8^3\theta\Sigma_1 + \frac{7}{24}\beta_8^3\Sigma_3 + \frac{4}{3}\beta_8\theta^2\Sigma_1 - \frac{7}{4}\beta_8\theta\Sigma_3 + \frac{9}{20}\beta_8\Sigma_5$ |

Specialising to $r = 0$ reproduces OEIS A355350 Columns 3–5 and extends them cleanly to Columns 6–8; specialising to $r = 1$ reproduces OEIS A355360 Columns 1–2 and gives exact formulas for Columns 3–8 (for example $F_{1, 5} = 42 + \frac{289}{8}\Sigma_1 - \frac{5}{4}\theta\Sigma_1 + \frac{9}{8}\Sigma_3$ and $F_{1, 6} = 132 + \frac{500}{3}\Sigma_1 - 15\theta\Sigma_1 + \frac{40}{3}\Sigma_3$).

---

### 4. Exact $k = 6$ Burgers Cube Completion via Ramanujan Closure

At $k = 6$, the spectral gap $g = 3$ reaches its first nonlinear threshold ($k = 2g$). Evaluating the strictly linear Lagrange window $[\,u^6\,]((1 - u)^{-6r} E(u))$ in the divisor-sum basis gives
$$\left(36 r^3 + 72 r^2 + \frac{191}{4} r + \frac{32}{3}\right)\Sigma_1 + \left(-\frac{15}{2} r - 6\right)\theta\Sigma_1 + \left(\frac{27}{4} r + \frac{16}{3}\right)\Sigma_3.$$
The linear window misses the exact cube $\frac{1}{6}(6r+4)^3 = 36r^3 + 72r^2 + 48r + \frac{32}{3}$ on $\Sigma_1$ by $\frac{1}{4} r$, and leaves mismatched $r$-slopes on $\theta\Sigma_1$ and $\Sigma_3$. Expanding the exact Burgers quadratic feedback $+3 r\,\Sigma_1^2$ through Ramanujan's quadratic closure
$$\Sigma_1^2 = \frac{1}{12}\Sigma_1 - \frac{1}{2}\theta\Sigma_1 + \frac{5}{12}\Sigma_3 \implies 3 r\,\Sigma_1^2 = \frac{r}{4}\Sigma_1 - \frac{3 r}{2}\theta\Sigma_1 + \frac{5 r}{4}\Sigma_3$$
closes all three channels simultaneously:
$$\frac{191}{4} + \frac{1}{4} = 48, \qquad -\frac{15}{2} - \frac{3}{2} = -9, \qquad \frac{27}{4} + \frac{5}{4} = 8,$$
recovering $\frac{4}{3}(3r + 2)^3 \Sigma_1 - \frac{3}{2}(6r + 4)\theta\Sigma_1 + \frac{4}{3}(6r + 4)\Sigma_3$ and breaking the $r$-invariance of the weight-4 coefficients that held at $k = 5$.

---

### 5. Why the $k = 5$ $\Sigma_1$-Coefficient is a Perfect Square (Structural Resolution)

Inspecting $F_{r, 5}$ in the divisor-sum basis shows that the coefficient of $\Sigma_1$ is the exact square $\frac{(10r + 7)^2}{8}$ (double root at $r = -\frac{7}{10}$, discriminant $0$). This is **not** a low-degree coincidence; it is a universal consequence of the graded weight-slice identity:

- By `masterFormula_weight_slice`, for every $k \ge 3$ and every positive weight $2j$ ($1 \le j \le \lfloor(k-1)/2\rfloor$), the homogeneous weight-$2j$ projection of $F_{r, k}$ is $\frac{\beta_k(r)^{k-1-2j}}{k(k-1-2j)!}\Psi_{k, j}$.
- Every positive-weight divisor-sum generator is homogeneous of a single weight $2w$ **modulo constants** $\mathbb{Q}\cdot 1$: $\Sigma_1 = \frac{1 - E_2}{24} \equiv -\frac{1}{24} E_2$, $\Sigma_3 = \frac{E_4 - 1}{240} \equiv \frac{1}{240} E_4$, $\Sigma_5 = \frac{1 - E_6}{504} \equiv -\frac{1}{504} E_6 \pmod{\mathbb{Q}}$, while every $\theta$-derivative ($\theta\Sigma_1, \theta^2\Sigma_1, \theta\Sigma_3, \dots$) is strictly homogeneous with zero constant term. Passing to the quotient $\mathbb{Q}[E_2, E_4, E_6]/\mathbb{Q}\cdot 1 = \bigoplus_{w \ge 1} \widetilde{M}_{2w}$, the change of basis between Eisenstein monomials and divisor-sum generators is strictly block-diagonal by weight, with rational entries independent of $r$.
- Consequently, every positive-weight divisor-sum basis coefficient of $F_{r, k}$ inherits the exact **pure power** $\beta_k(r)^{k-1-2j}$ from its weight block:
  - $k = 5$: $\Sigma_1$ has $\frac{1}{2}\beta_5^2 = \frac{1}{8}(10r + 7)^2$ (double root at $r = -\frac{7}{10}$, discriminant $0$).
  - $k = 6$: $\Sigma_1$ has $\frac{1}{6}\beta_6^3 = \frac{4}{3}(3r + 2)^3$ (triple root at $r = -\frac{2}{3}$); $\theta\Sigma_1$ and $\Sigma_3$ are linear multiples of $\beta_6$.
  - $k = 7$: $\Sigma_1$ has $\frac{1}{24}\beta_7^4$ (quadruple root at $r = -\frac{9}{14}$); $\theta\Sigma_1$ and $\Sigma_3$ are pure multiples of $\beta_7^2$.
  - $k = 8$: $\Sigma_1$ has $\frac{1}{120}\beta_8^5$ (quintuple root at $r = -\frac{5}{8}$); weight-4 terms are multiples of $\beta_8^3$; weight-6 terms are multiples of $\beta_8$.
- **Sharp contrast at weight $0$:** because $E_2(0) = E_4(0) = E_6(0) = 1$, evaluating $F_{r, k}$ at $x = 0$ mixes all weights $j = 0, \dots, \lfloor(k-1)/2\rfloor$ simultaneously. The resulting weight-$0$ coefficient is the Fuss–Catalan polynomial $C_k^{(r+1)} = \frac{1}{k}\binom{(r+1)k}{k-1}$, which never collapses to a pure power for $k \ge 3$ and instead has $k - 1$ distinct simple roots $r = -1 + \frac{s}{k}$ ($s = 0, 1, \dots, k - 2$).

---

### 6. Sharp Onset of Ramanujan's Discriminant Cusp Form $\Delta$ at $k = 13$

Because $F_{r, k} \in \widetilde{M}_{\le 2\lfloor(k-1)/2\rfloor}(\mathrm{SL}_2(\mathbb{Z}))$ and the space of cusp forms $S_{2w}(\mathrm{SL}_2(\mathbb{Z}))$ vanishes for all $2w \le 10$, no cusp form can occur in any column $k \le 12$ for any $r \in \mathbb{Q}$.

At $k = 13$, the weight-$12$ slice $\mathrm{wt}_{12}(F_{r, 13}) = \frac{1}{13}\Psi_{13, 6}$ is strictly $r$-invariant and carries a strictly nonzero component along Ramanujan's discriminant cusp form $\Delta = \frac{E_4^3 - E_6^2}{1728} = q\prod_{m \ge 1}(1 - q^m)^{24} = \sum_{n \ge 1}\tau(n) q^n$ under both canonical weight-$12$ splittings (with $E_{12} = \frac{441}{691} E_4^3 + \frac{250}{691} E_6^2$):

1. **Derivative splitting $\widetilde{M}_{12} = \mathbb{Q} E_{12} \oplus \mathbb{Q} \Delta \oplus \theta(\widetilde{M}_{10})$:**
   $$\mathrm{wt}_{12}(F_{r, 13}) = \frac{231}{54525952}\, E_{12} - \frac{109967}{150450048000}\, \Delta + \theta(P_{10}), \qquad P_{10} \in \widetilde{M}_{10}(\mathrm{SL}_2(\mathbb{Z})),$$
   where $109967 = 11 \times 13 \times 769$ is coprime to $150450048000$.
2. **Modular-ideal splitting $\widetilde{M}_{12} = \mathbb{Q} E_{12} \oplus \mathbb{Q} \Delta \oplus E_2 \widetilde{M}_{10}$:**
   $$\mathrm{wt}_{12}(F_{r, 13}) = \frac{162443}{86082335539200}\, E_{12} + \frac{32539}{40120012800}\, \Delta + E_2\, Q_{10}, \qquad Q_{10} \in \widetilde{M}_{10}(\mathrm{SL}_2(\mathbb{Z})),$$
   where $32539 = 13 \times 2503$ is coprime to $40120012800$.

Both splittings are formally proved in Lean (`k13_ramanujan_delta_decomp1`, `k13_ramanujan_delta_decomp2`, together with `isHomog_P10_k13` and `isHomog_Q10_k13`) and independently cross-checked in exact $q$-series against $\Delta(q) = q\prod_{m=1}^{24}(1 - q^m)^{24}$ in `verify.py`.

---

### 7. Weierstrass–Eisenstein Exponential Identity and All-Primes $p^2$ Cusp-Form Congruence

Both Ramanujan $\Delta$ numerators at $k = 13$ ($109967 = 11 \times 13 \times 769$ and $32539 = 13 \times 2503$) carry an unexpected factor of $13$. That divisibility is not a weight-12 coincidence; it is forced for every prime $p \ge 5$ by a closed exponential representation of the generating series $H(w)$.

#### 7.1. Closed Exponential Identity and Non-Recursive Master Formula

Because the covariant ladder $c_{m+1} = 8\theta c_m + E_2 c_m$ encodes the derivatives of the Weierstrass $\sigma$-function normalised by $z$, its generating series $H(w) = \sum_{m \ge 0} \frac{c_m}{4^m (2m + 1)!}\, w^m$ obeys the exact formal identity
$$\ln H(w) = \sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, w^m, \qquad H(w) = \exp\!\left(\sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, w^m\right)$$
in $\mathbb{Q}[E_2, E_4, E_6][[w]]$, where $B_{2m}$ are the Bernoulli numbers and $E_{2m}$ are the normalised Eisenstein series (proved formally in Lean as `hQM_eq_exp_weierstrassLog` and `logFPS_hQM_eq_weierstrassLog`, with `weierstrassLog_eq_bernoulli_eisenstein_1_to_10` matching the explicit Bernoulli–Eisenstein coefficients through weight $20$). Substituting $H(w)^{-k} = \exp(-k \ln H(w))$ into the Master Formula eliminates the covariant ladder altogether (`masterFormula_closed_exp_all_r`):
$$F_{r, k} = \frac{1}{k}\,[\,t^{k-1}\,]\exp\!\left(\beta_k(r)\, t - k \sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, t^{2m}\right), \qquad \forall k \ge 1,\ \forall r \in \mathbb{Q}.$$

#### 7.2. All-Primes $p \ge 5$ Modulo-$p^2$ Partition Congruence

At an odd prime $k = p \ge 5$ and top weight $w = p - 1$ ($n = (p - 1)/2$), expanding $\Psi_{p, (p-1)/2} = [w^{(p-1)/2}] \exp(-p \sum_{m \ge 1} L_m w^m)$ over integer partitions $\lambda \vdash (p - 1)/2$ separates cleanly by partition length $\ell(\lambda)$:

- **Length $\ell(\lambda) = 1$:** the single part $m = (p - 1)/2$ contributes $c_{\mathrm{main}}\, E_{p-1}$ with $c_{\mathrm{main}} = -\frac{p B_{p-1}}{(p-1)(p-1)!}$. Because $v_p(B_{p-1}) = -1$ by Clausen–von Staudt while $(p - 1)(p - 1)!$ is coprime to $p$, the explicit factor $-p$ cancels the denominator and leaves $c_{\mathrm{main}} \in \mathbb{Z}_{(p)}^\times$.
- **Length $\ell(\lambda) \ge 2$:** every part satisfies $m_i < (p - 1)/2$, so $L_{m_i} \in \mathbb{Z}_{(p)}[E_2, E_4, E_6]$ (`weierstrassLog_isZLoc_below`), while the partition carries the prefactor $(-p)^{\ell(\lambda)} \in p^2 \mathbb{Z}_{(p)}$ and divides only by factorials strictly below $p$ (`partition_len_ge_two_p2_div`).

Consequently, for **every** prime $p \ge 5$ (`all_primes_p2_congruence`),
$$\Psi_{p, (p-1)/2} \equiv c_{\mathrm{main}}\, E_{p-1} \pmod{p^2\,\mathbb{Z}_{(p)}[E_2, E_4, E_6]}.$$
Both canonical weight-$(p - 1)$ splittings preserve $\mathbb{Z}_{(p)}$-integrality (`kaneko_zagier_pk_splitting`): projecting modulo $E_2 \widetilde{M}_{p-3}$ sets $E_2 = 0$ directly, and eliminating $E_2$-layers modulo $\theta(\widetilde{M}_{p-3})$ divides only by the pivots $\frac{(p - 3) - a}{12}$ ($0 \le a \le (p - 3)/2$), all of which are $p$-adic units for $p \ge 5$. Hence, unconditionally for every prime $p \ge 5$ (`all_primes_cusp_eisenstein_p2_gap`), the top-weight slice decomposes as
$$\Psi_{p, (p-1)/2} = \tilde{a}_E\, E_{p-1} + C_{\mathrm{cusp}} + \theta(P_{p-3}),$$
where $\tilde{a}_E \in \mathbb{Z}_{(p)}^\times$ (exact closed form $a_E = \tilde{a}_E / p = \frac{(-1)^{(p-1)/2}\binom{p-1}{(p-1)/2}}{p \cdot 16^{(p-1)/2}}$), whereas **both** the holomorphic cusp form $C_{\mathrm{cusp}} \in S_{p-1}$ and the quasimodular remainder $P_{p-3} \in \widetilde{M}_{p-3}$ lie in $p^2 \mathbb{Z}_{(p)}[E_2, E_4, E_6]$. Dividing by $p$ for $\mathrm{wt}_{p-1}(F_{r, p}) = \frac{1}{p}\Psi_{p, (p-1)/2}$ shifts every valuation by $-1$, giving $v_p(a_E) = v_p(b_E) = -1$ and $v_p(\text{cusp}) \ge +1$ — an exact $+2$ $p$-adic gap between cusp and Eisenstein projections in both bases.

#### 7.3. Exact Prime Witnesses ($p \in \{13, 17, 19\}$), Weight-14 Sanity Check ($k = 15$), and Sharp Composite Counterexample ($k = 21$)

Normalising the unique weight-$w$ cusp eigenform as $\Delta$ ($w = 12$), $E_4 \Delta$ ($w = 16$), $E_6 \Delta$ ($w = 18$), and $E_4^2 \Delta$ ($w = 20$), the exact dual decompositions of $\mathrm{wt}_{k-1}(F_{r, k}) = \frac{1}{k}\Psi_{k, (k-1)/2}$ are proved formally in Lean (`AllRFussCatalan/WeierstrassPadic.lean`) and cross-verified in $q$-series through $q^{16}$ in `verify.py`:

| $k$ | Weight $w$ | Status | Exact $a_E$, $a_\Delta$, $b_E$, $b_\Delta$ on $\frac{1}{k}\Psi_{k,(k-1)/2}$ | Exact $p$-adic Valuations |
| :-: | :-: | :--- | :--- | :--- |
| $13$ | $12$ | Prime ($\dim S_{12} = 1$) | $a_E = \frac{231}{54525952}$, $a_\Delta = -\frac{109967}{150450048000}$, $b_E = \frac{162443}{86082335539200}$, $b_\Delta = \frac{32539}{40120012800}$ | $v_{13}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{13}(13 P_{10}) = \min v_{13}(13 Q_{10}) = 2$ |
| $15$ | $14$ | Composite ($\dim S_{14} = 0$) | $a_E = -\frac{143}{167772160}$, $b_E = -\frac{193}{2028876595200}$ (no cusp form: $M_{14} = \mathbb{Q} E_{14}$) | $v_3(a_E) = 0$, $v_5(a_E) = -1$, $v_3(b_E) = -5$, $v_5(b_E) = -2$ |
| $17$ | $16$ | Prime ($\dim S_{16} = 1$) | $a_E = \frac{6435}{36507222016}$, $a_\Delta = -\frac{102267937}{3531627447828480}$, $b_E = \frac{62339749}{9077580934152192000}$, $b_\Delta = \frac{8815843}{2587272855552000}$ | $v_{17}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{17}(17 P_{14}) = \min v_{17}(17 Q_{14}) = 2$ |
| $19$ | $18$ | Prime ($\dim S_{18} = 1$) | $a_E = -\frac{12155}{326417514496}$, $a_\Delta = \frac{140463325571}{24475200640450560000}$, $b_E = -\frac{6146823973}{15134596812465242112000}$, $b_\Delta = -\frac{2233632913}{33041520864608256000}$ | $v_{19}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{19}(19 P_{16}) = \min v_{19}(19 Q_{16}) = 2$ |
| $21$ | $20$ | **Composite counterexample** ($21 = 3 \cdot 7$) | $a_E = \frac{46189}{5772436045824}$, $a_\Delta = -\frac{3910439609}{2349155194660454400}$, $b_E = \frac{14691407}{521054464077987840000}$, $b_\Delta = \frac{1163673887}{84830604251627520000}$ | Primality is sharp: $v_7(a_\Delta) = v_7(b_\Delta) = 0$ ($v_7(21 a_\Delta) = v_7(21 b_\Delta) = 1$), $v_3(a_\Delta) = -6$, $v_5(a_\Delta) = -2$, $v_3(b_\Delta) = -4$, $v_5(b_\Delta) = -4$ |

---

## Prior-Art and Novelty Accounting

| Component | Classification | Notes and Prior Art |
| :--- | :---: | :--- |
| Lagrange–Bürmann inversion, Fuss–Catalan / Raney series, compositional Burgers flow, free-probability $S$-transform | Standard / Classical | Classical enumerative combinatorics and formal power series (Lagrange, Bürmann, Raney 1960, Voiculescu). |
| Quasimodular ring $\mathbb{Q}[E_2, E_4, E_6]$, Ramanujan's $\theta$-closure, Jacobi's cube identity | Standard / Classical | Jacobi (1829), Ramanujan (1916), Kaneko–Zagier (1995). |
| OEIS A355350 ($r = 0$) and OEIS A355360 ($r = 1$) definitions and conjectured column formulas | Prior Work | Paul D. Hanna (2022), plus sibling theta-series entries in OEIS `A355xxx`. |
| Machine-checked $r = 0$ Columns 3–5 (`A355350`) and $r = 1$ Columns 1–2 (`A355360`) | Prior Work | Lucas Daniel Flowers (`lflowers01/oeis-a355350@64042aef`); `Foundation-0/math0` `results/oeis-a355360/`. |
| General gap-$g$ Lagrange–Burgers threshold hierarchy over arbitrary commutative $\mathbb{Q}$-algebras (formalised in Pure-`Init` Lean 4) | New Synthesis & Formalisation | Explicit zero-defect, linear, quadratic ($+gr e_g^2$), and gap-3 cubic thresholds proved uniformly from `Init` alone. |
| Unified all-$r$ Master Formula for Hanna's family, all-$k$ quasimodular closure, explicit all-$r$ Columns $1..8$, $k = 6$ cube completion, $\beta_k$-monomial root-collapse theorem, and sharp $k = 13$ Ramanujan $\Delta$ onset | New Result & Formalisation | Unifies `A355350` and `A355360` into one rational parameter $r$; proves exact $k = 1..8$ symbolic formulas and sharp $k = 13$ $\Delta$-onset unconditionally. |
| Weierstrass–Eisenstein exponential identity $\ln H(w) = \sum_{m \ge 1}\frac{B_{2m}}{2m(2m)!} E_{2m} w^m$, closed non-recursive Master Formula, all-primes $p \ge 5$ modulo-$p^2$ congruence $\Psi_{p,(p-1)/2} \equiv c_{\mathrm{main}} E_{p-1} \pmod{p^2}$, exact $+2$ cusp-vs-Eisenstein gap, prime witnesses $p \in \{13, 17, 19\}$, and sharp composite counterexample at $k = 21$ | New Result & Formalisation | Classical Weierstrass $\sigma$/$\wp$ expansions and Clausen–von Staudt are classical ingredients; their exact combination with Hanna's covariant ladder yields the closed exponential Master Formula and the unconditional modulo-$p^2$ cusp-form congruence across all primes $p \ge 5$, falsified sharply at composite $k = 21$. |

---

## Lean 4 Formalisation Map

All modules compile under Lean `4.36.0` with zero external dependencies (`Init` only), `-DwarningAsError=true`, and default `maxRecDepth`:

| File | Contents | Key Formalised Theorems |
| :--- | :--- | :--- |
| `AllRFussCatalan/RatQ.lean` | Exact reduced rationals $\mathbb{Q}$, field laws, `DecidableEq` | `RatQ.mul_inv_cancel`, `RatQ.left_distrib` |
| `AllRFussCatalan/FPS.lean` | Formal power series over any `CommQAlg R`, $\exp$, $\ln$, fractional powers, composition, Lagrange–Bürmann infrastructure | `FPS.exp_log`, `FPS.comp_assoc`, `FPS.lagrange_inversion` |
| `AllRFussCatalan/LagrangeBurgers.lean` | Theorem 1: general spectral-gap compositional flow $\mathcal{L}_r(\Phi)$ | `lagrangeFlow_fixed`, `lagrangeFlow_unique`, `lagrangeFlow_group`, `lagrangeFlow_burgers_pde`, `lagrangeFlow_coeff_burmann`, `lagrangeFlow_binomial_expansion`, `lagrangeFlow_gap_truncated`, `lagrangeFlow_zero_defect_window`, `lagrangeFlow_linear_window`, `lagrangeFlow_quadratic_onset`, `lagrangeFlow_gap3_k6`, `lagrangeFlow_gap3_k9`, `voiculescu_S_transform_shift` |
| `AllRFussCatalan/QuasimodularRing.lean` | Theorem 2: canonical sparse $\mathbb{Q}[E_2, E_4, E_6]$, Ramanujan $\theta$, Jacobi exponent identity, covariant ladder, Master Formula | `jacobi_exponent_identity`, `covariant_ladder_from_diff_alg`, `QMod.theta_mul`, `masterFormula_eq_lagrangeFlow`, `masterFormula_weight_bound`, `masterFormula_weight_slice`, `masterFormula_even_vanish`, `masterFormula_odd_pure_top`, `masterFormula_6_eq_lagrangeBurgers_gap3`, `masterFormula_9_eq_lagrangeBurgers_gap3` |
| `AllRFussCatalan/ColumnsK1ToK8.lean` | Exact all-$r$ Columns $k = 1..8$ (both bases), $k = 6$ cube completion, root dichotomy, $k = 13$ Ramanujan $\Delta$ onset, `A355350`/`A355360` specialisations | `sigma1_sq_closure`, `column1_all_r` .. `column8_divisor_all_r`, `quadFeedback6_divisor`, `linPart6_divisor`, `k6_burgers_cube_completion`, `k5_sigma1_coeff_perfect_square`, `k6_sigma1_coeff_exact_cube`, `fussCatalan_distinct_roots`, `isHomog_P10_k13`, `isHomog_Q10_k13`, `k13_ramanujan_delta_decomp1`, `k13_ramanujan_delta_decomp2`, `a355350_columns_1_to_6`, `a355360_columns_1_to_6` |
| `AllRFussCatalan/WeierstrassPadic.lean` | Theorem 3: Weierstrass–Eisenstein exponential identity, closed non-recursive Master Formula, all-primes $p \ge 5$ modulo-$p^2$ partition congruence & Kaneko–Zagier $\mathbb{Z}_{(p)}$-splitting, exact witnesses $p \in \{13, 17, 19\}$, $k = 15$ ($\dim S_{14} = 0$), sharp composite counterexample $k = 21$ | `hQM_eq_exp_weierstrassLog`, `logFPS_hQM_eq_weierstrassLog`, `psiCoeff_eq_exp_weierstrassLog`, `masterFormula_closed_exp_all_r`, `bernoulliFull_recurrence_2_to_21`, `weierstrassLog_eq_bernoulli_eisenstein_1_to_10`, `weierstrassLog_isZLoc_below`, `partition_len_ge_two_p2_div`, `all_primes_p2_congruence`, `kaneko_zagier_pk_splitting`, `all_primes_cusp_eisenstein_p2_gap`, `cusp_space_wt14_trivial`, `witness_{13,17,19}_padic_valuations`, `composite_k21_counterexample` |
| `VerifyAxioms.lean` | `#print axioms` audit for all 107 exported theorems | Recorded verbatim in `axiom_audit.log` (`[]` or `[propext]` only) |

---

## Reproduction

```bash
# 1. Verify file checksums
sha256sum -c SHA256SUMS

# 2. Build Lean 4.36.0 package, check axioms, and run fresh kernel verification
lake build
lake env lean VerifyAxioms.lean | diff -u axiom_audit.log -
lake env leanchecker --fresh AllRFussCatalan

# 3. Run independent exact-Q Python oracle (3-mode parity + 10-mutant selftest + tests)
python3 -I -B verify.py --json --selftest
python3 -I -O -B verify.py --json --selftest
python3 -I -B -W error verify.py --json --selftest
python3 -I -B test_verify.py
```
