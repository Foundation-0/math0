# All-$r$ Fuss–Catalan Quasimodular Hierarchy: Lagrange–Burgers Flow, Sharp $k = 13$ Ramanujan $\Delta$ Onset, and All-Primes $p^2$ Cusp-Form Congruence

Paul D. Hanna's bilateral triangular-number equations ([OEIS A355350](https://oeis.org/A355350) at $r = 0$, [OEIS A355360](https://oeis.org/A355360) at $r = 1$) ask for a power series $A_r(x, y)$ solving
$$x y A_r(x, y)^r = \sum_{m \in \mathbb{Z}} (-1)^m x^{m(m+1)/2} A_r(x, y)^m.$$
Viewed column by column in $y$, the $r$-dependence is not an ad hoc family of recurrences; it is a one-parameter Lagrange compositional flow $F_r(u) = \Phi(u \cdot F_r(u)^r)$ acting on a single quasimodular seed $\Phi$. That single structural fact forces an exact closed-form hierarchy across every column $k \ge 1$ and every rational parameter $r \in \mathbb{Q}$ simultaneously. It explains why the divisor-sum defect enters cleanly at $k = 3$ (spectral gap $g = 3$), why quadratic self-interaction first switches on at $k = 6$ and collapses back into a pure cube $\frac{1}{6}\beta_6(r)^3 \Sigma_1$ through Ramanujan's $\Sigma_1^2$ closure, why the $\Sigma_1$-root collapses with multiplicity $k - 3$ across all $k \ge 4$ (at $k = 3$ the $\Sigma_1$-coefficient is the nonzero constant $\beta_3(r)^0/0! = 1$, which has no root) while the Fuss–Catalan roots remain simple, why Ramanujan's discriminant cusp form $\Delta = (E_4^3 - E_6^2)/1728$ enters sharply at $k = 13$ in weight $12$ with uniquely determined $r$-independent coefficients, and why the resulting cusp projections satisfy an unconditional modulo-$p^2$ congruence across every prime $p \ge 5$ that fails sharply at composite $k = 21$.

The entire algebraic development is formalised strictly inside **pure Lean `4.36.0` (`Init` only, zero external dependencies, `-DwarningAsError=true`, `autoImplicit = false`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`)**. Every module uses Lean 4's `module` system and passes independent kernel replay (`lake env leanchecker --fresh AllRFussCatalan`). The six computational core modules (`RatQ` through `WeierstrassPadic`) are fully constructive and depend at most on `propext`; `Defs`, `Bridge`, and `Sharpness` lift the hierarchy onto a proof-free public `Rat`/`QPoly` interface using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Two independent, standard-library-only exact-$\mathbb{Q}$ Python suites (`verify.py` / `test_verify.py` and `verification/verify.py`) cross-check the unformalised bivariate $q$-series bridge, the OEIS triangles, and all headline identities.

---

## From Hanna's Equation to the Master Formula

The link between Hanna's triangle $T_r(n, k) = [x^n y^k]\,A_r(x, y)$ and the formal objects proved here is
$$A_r(x, y) \;=\; \sum_{k \ge 0} F_{r, k}(x)\left(\frac{x\,y}{(x; x)_\infty^3}\right)^k, \qquad\text{equivalently}\qquad \sum_{n \ge 0} T_r(n, k)\,x^n \;=\; \frac{x^k\,F_{r, k}(x)}{(x; x)_\infty^{3k}},$$
where $F_{r, k}(x)$ is the Master Formula polynomial $F_{r, k} \in \mathbb{Q}[E_2, E_4, E_6]$ evaluated at the normalised Eisenstein $q$-series in $q = x$. The reduction proceeds in four steps:

1. **Bilateral expansion.** Writing $A = e^w$ and pairing $m \leftrightarrow -1 - m$, the right-hand side becomes $e^{-w/2} \sum_{m \ge 0} J_m(x)\,\frac{w^{2m+1}}{4^m (2m+1)!}$, where $J_m(x) = \sum_{n \ge 0} (-1)^n (2n+1)^{2m+1} x^{n(n+1)/2}$.
2. **Jacobi and Ramanujan.** By Jacobi's 1829 cube identity $J_0 = (x; x)_\infty^3$, so $8\theta J_0 = (E_2 - 1) J_0$; meanwhile $(2n+1)^2 = 8\cdot\frac{n(n+1)}{2} + 1$ gives $J_{m+1} = 8\theta J_m + J_m$. The abstract covariant ladder (`covariant_ladder_from_diff_alg`) then forces $J_m = c_m J_0$ for $c_m \in \mathbb{Q}[E_2, E_4, E_6]$.
3. **Reduction.** Hanna's equation collapses to $g_0(\log A) = u\,A^r$ with $u = x y / (x; x)_\infty^3$ and $g_0(w) = w\,e^{-w/2}\sum_{m \ge 0}\frac{c_m}{4^m (2m+1)!} w^{2m}$.
4. **Lagrange flow.** Defining the seed $\Phi$ by $\Phi(g_0(w)) = e^w$ turns the equation into $A = \Phi(u A^r)$, so $A = F_r(u)$ and `masterFormula_eq_lagrangeFlow` identifies its coefficients with the Master Formula.

Steps 2 (the abstract differential ladder) and 4 are proved formally in Lean. Step 1, the classical $q$-series facts in step 2, and the bivariate substitution in $\mathbb{Q}[[x, y]]$ are **not** formalised here; they are checked in exact rational arithmetic directly against Hanna's defining equation and both OEIS reference tables by [`verification/verify.py`](verification/README.md) (across eleven rational values of $r$ and all columns $k \le 13$) and `verify.py` (4-way exact match through $k = 8$, $n \le 24$, plus $q$-series witnesses through $k = 21$).

Immediate consequences of this bridge: column 1 is $x/(x; x)_\infty^3$ and column 2 is $(r + 1)\,x^2/(x; x)_\infty^6$ for every $r$, and the main diagonal $T_r(k, k)$ is the Fuss–Catalan number $C_k(r) = \frac{1}{k}\binom{(r+1)k}{k-1}$. Precisely, the **Fuss–Catalan diagonal** $C_k(r)$ is the **$q$-series constant term** of $F_{r, k}$: evaluating $F_{r, k} \in \mathbb{Q}[E_2, E_4, E_6]$ at the Eisenstein $q$-series and setting $q = 0$ amounts to setting $E_2 = E_4 = E_6 = 1$, and this gives $C_k(r)$; for example $C_3(0) = 1$. The **weight-zero projection** `QPoly.weightProj 0` is a different operation: it retains only the constant monomial $E_2^0 E_4^0 E_6^0$ of $F_{r, k}$ in the formal algebra. The two operations do not agree in general. At $k = 3$, $r = 0$ one has $F_{0, 3} = \frac{25}{24} - \frac{1}{24} E_2 = 1 + \Sigma_1$, so the weight-zero projection is $25/24$ while the Fuss–Catalan diagonal is $1$ (the term $\Sigma_1 = (1 - E_2)/24$ has constant monomial $1/24$ but vanishes at $E_2 = 1$). Throughout this README, "Fuss–Catalan diagonal" means the $q$-series constant term ($E_2 = E_4 = E_6 = 1$), and "weight-zero projection" means `weightProj 0` only.

---

## Scope and Honest Boundaries

Every theorem lives either over an arbitrary commutative $\mathbb{Q}$-algebra (`CommQAlg` internally, `CommQAlgOps` + `IsCommQAlg` on the public interface) or inside the formal graded Ramanujan differential algebra with derivation $\theta = q\frac{d}{dq}$:
$$\theta E_2 = \frac{E_2^2 - E_4}{12}, \qquad \theta E_4 = \frac{E_2 E_4 - E_6}{3}, \qquad \theta E_6 = \frac{E_2 E_6 - E_4^2}{2}.$$

Two representations are linked cleanly:
- **Constructive sparse kernel (`QMod` in `QuasimodularRing.lean`):** canonical sorted sparse polynomials in $\mathbb{Q}[E_2, E_4, E_6]$ over constructive reduced rationals `RatQ`, with decidable equality and axioms strictly `<= [propext]`.
- **Proof-free public interface (`QPoly := (Nat × Nat × Nat) → Rat` in `Defs.lean`):** as a type, `QPoly` is the formal power-series completion $\mathbb{Q}[[E_2, E_4, E_6]]$ (arbitrary coefficient maps, i.e. formal series with possibly unbounded weight support), which keeps the public definitions compact and proof-free. The statements therefore do **not** all concern bounded-weight elements; three scopes are distinguished:
  - **Derivation laws on the full completion.** The Ramanujan derivation laws of Theorem 2a (additivity, $\mathbb{Q}$-linearity, and the Leibniz rule for `QPoly.theta`, and the differential system for $E_2, E_4, E_6$) quantify over every coefficient map in `QPoly`, including formal series with unbounded weight support such as the series with coefficient $1$ at every monomial $E_2^n$.
  - **Bounded-weight columns.** The explicit Master Formula columns $F_{r, k}$, the closed forms for $k = 1..8$, and the elements $\Sigma_1, \Sigma_3, \Sigma_5, E_{12}, \Delta, \Psi_{k, j}$ have bounded weight, i.e. finite support in the polynomial subring $\mathbb{Q}[E_2, E_4, E_6]$; the weight-$10$ elements quantified in Theorems 4c and 4d are bounded by their homogeneity hypotheses.
  - **Abstract ladder and threshold law.** The Lagrange flow existence and group law, the spectral-gap threshold law, and the abstract covariant ladder `covariant_ladder_from_diff_alg` hold over any commutative $\mathbb{Q}$-algebra satisfying the stated derivation and recurrence hypotheses.
- **Bridge (`AllRFussCatalan/Bridge.lean`):** constructs the injective $\mathbb{Q}$-algebra homomorphism `qModToQPoly` (an embedding of $\mathbb{Q}[E_2, E_4, E_6]$ into `QPoly` intertwining $\theta$) and lifts the constructive theorems onto the public `Rat`/`QPoly` API.

All polynomial identities in $\mathbb{Q}[E_2, E_4, E_6]$ transfer directly to $q$-series via the standard Eisenstein evaluation homomorphism $\mathbb{Q}[E_2, E_4, E_6] \to \mathbb{Q}[[q]]$, which intertwines $\theta$ with $q\frac{d}{dq}$ by Ramanujan's theorem. What is **not** formalised in Lean here:
- the Eisenstein $q$-series evaluation homomorphism itself and Ramanujan's differential system on $q$-series,
- Jacobi's 1829 cube identity $\prod_{n \ge 1}(1 - q^n)^3 = \sum_{m \ge 0}(-1)^m (2m+1)\, q^{m(m+1)/2}$, and
- direct extraction of Hanna's bivariate integer coefficients $T_r(n, k)$ from the bilateral sum in $\mathbb{Z}[[x, y]]$ (steps 1 and 3 above).

`covariant_ladder_from_diff_alg` isolates that interface cleanly: given any commutative $\mathbb{Q}$-algebra with derivation $\theta$ and sequence $J_m$ satisfying $8\theta J_0 = (E_2 - 1) J_0$ and $J_{m+1} = 8\theta J_m + J_m$, it proves $J_m = c_m \cdot J_0$ for all $m$.

---

## Attribution and Prior Work

- **Paul D. Hanna** introduced the bilateral triangular-number functional equations and conjectured the divisor-sum column formulas in [OEIS A355350](https://oeis.org/A355350) ($r = 0$, June 2022) and [OEIS A355360](https://oeis.org/A355360) ($r = 1$, July 2022).
- **Lucas Daniel Flowers** ([`lflowers01/oeis-a355350@64042aef`](https://github.com/lflowers01/oeis-a355350/tree/64042aef)) developed an independent Mathlib-based formalisation establishing bivariate $\mathbb{Z}[[x, y]]$ existence and uniqueness for Hanna's all-$r$ family, Jacobi's 1829 cube identity, universal Columns 1–2, and $r = 0$ divisor-sum convolution formulas for Columns 3–5. The two developments share no code and are complementary: Flowers formalises the bivariate $q$-series and Jacobi cube bridge, whereas this package proves the formal graded quasimodular Master Formula across all $k$ and all $r \in \mathbb{Q}$, the general spectral-gap Lagrange–Burgers threshold law, exact all-$r$ Columns 1–8, the sharpness and direct-sum uniqueness theorems, the $k = 13$ Ramanujan $\Delta$ onset, the Weierstrass–Eisenstein exponential identity, and the all-primes $p^2$ cusp-form congruence.
- **`Foundation-0/math0`** (`results/oeis-a355360/` and `lean/Math0/Frontier/OEIS/A355360.lean`) previously formalised the $r = 1$ sibling conjectures for OEIS A355360 via modulo-$y^3$ quotient reduction.
- Classical ingredients: Jacobi (1829), Ramanujan (1916), Raney (1960), Kaneko–Zagier (1995), and Andrews–Rose (2013). No claim of mathematical priority beyond this formal presentation is made without an exhaustive literature review.

---

## Automation and AI Disclosure

The human author, **Ahraz Arifuddin**, directed the research, developed the arguments, selected and verified all theorem statements and scope boundaries, and assumes sole human authorship and maintenance responsibility. Material AI systems assisted in the work, with the following concrete roles: **Gemini** contributed to developing the mathematical arguments and derivation sketches; **Codex/GPT** drafted and repaired Lean 4 proofs; **Mistral/Vibe** handled repository orchestration, prose editing, and verification plumbing; and **Qwen** produced auxiliary proof attempts and exact-arithmetic cross-checks. All AI-generated output was reviewed, selected, and verified by the human author.

---

## Main Results

### 1. General Spectral-Gap Lagrange–Burgers Threshold Law

Let $\mathcal{R}$ be any commutative $\mathbb{Q}$-algebra and $\Phi(u) = (1 - u)^{-1} + E(u) \in \mathcal{R}[[u]]$ with spectral gap $g \ge 1$, meaning $E(u) \in u^g \mathcal{R}[[u]]$. The compositional flow $\tilde{F}_r = \mathcal{L}_r(\Phi)$ uniquely determined by $\tilde{F}_r(u) = \Phi(u\,\tilde{F}_r(u)^r)$ obeys:

1. **Group law and inviscid Burgers PDE.** $\mathcal{L}_0(\Phi) = \Phi$, $\mathcal{L}_{r+s} = \mathcal{L}_r \circ \mathcal{L}_s$, and $U = \ln \tilde{F}_r$ satisfies the exact formal inviscid Burgers equation $\partial_r U = U \cdot (u\,\partial_u U)$.
2. **Exact binomial Lagrange–Bürmann expansion.** For every $k \ge 1$,
   $$[u^k]\,\tilde{F}_r(u) = C_k(r) + \sum_{j=1}^{\lfloor k/g \rfloor} \frac{1}{j!}\left(\prod_{s=0}^{j-2}(rk - s)\right) [u^k]\!\left((1 - u)^{-(rk + 1 - j)} E(u)^j\right),$$
   where $C_k(r) = \frac{1}{k}\binom{(r+1)k}{k-1}$ is the Fuss–Catalan polynomial.
3. **Window hierarchy and harmonic onsets.**
   - *Zero-defect window* ($1 \le k < g$): $F_{r, k} = C_k(r)\cdot 1$.
   - *Linear universality window* ($g \le k < 2g$): $F_{r, k} = C_k(r)\cdot 1 + [u^k]((1-u)^{-rk} E(u))$.
   - *Sharp quadratic Burgers onset* ($k = 2g$): $F_{r, 2g} = C_{2g}(r)\cdot 1 + [u^{2g}]((1-u)^{-2rg} E(u)) + g r\, E_g^2$. For $g = 3$ ($k = 6$), the nonlinear Burgers feedback is $+3 r\, E_3^2$.
   - *Cubic onset for $g = 3$* ($k = 9$): the cubic Burgers harmonic is $+\frac{3 r (9r - 1)}{2}\, E_3^3$.

### 2. All-$k$, All-$r$ Quasimodular Closure and Master Formula

Applying the covariant ladder $c_0 = 1$, $c_{m+1} = 8\theta c_m + E_2 c_m \in \widetilde{M}_{2m+2}$ to $H(w) = \sum_{m \ge 0} \frac{c_m}{4^m (2m+1)!}\, w^m$ and setting $\Psi_{k, j} = [w^j]\, H(w)^{-k} \in \widetilde{M}_{2j}$, Lagrange–Bürmann inversion yields the unconditional **Master Formula** for all $k \ge 1$ and all $r \in \mathbb{Q}$:
$$F_{r, k} = \frac{1}{k}\sum_{j = 0}^{\lfloor (k-1)/2 \rfloor} \frac{\beta_k(r)^{k - 1 - 2j}}{(k - 1 - 2j)!}\,\Psi_{k, j}, \qquad \beta_k(r) = k r + \frac{k + 2}{2}.$$

Three immediate structural consequences hold unconditionally for every $k \ge 1$:
- **Weight grading:** $\mathrm{wt}(F_{r, k}) \le 2\lfloor(k-1)/2\rfloor$, with exact weight-$2j$ slice $\mathrm{wt}_{2j}(F_{r, k}) = \frac{\beta_k(r)^{k-1-2j}}{k(k-1-2j)!}\Psi_{k, j}$.
- **Critical-line even vanishing:** at $r_* = -\frac{1}{2} - \frac{1}{k}$ (where $\beta_k(r_*) = 0$), every even column vanishes identically: $F_{r_*, 2m} = 0$.
- **Critical-line odd collapse:** at the same rational root $r_* = -\frac{1}{2} - \frac{1}{k}$, every odd column collapses to the pure top-weight homogeneous form $F_{r_*, 2m+1} = \frac{1}{2m+1}\Psi_{2m+1, m} \in \widetilde{M}_{2m}$.

### 3. Exact Symbolic All-$r$ Columns $k = 1..8$, Spectral Gap $g = 3$, and $k = 6$ Cube Completion

Writing $\Sigma_1 = \frac{1 - E_2}{24}$, $\Sigma_3 = \frac{E_4 - 1}{240}$, $\Sigma_5 = \frac{1 - E_6}{504}$, $\beta_k = k r + \frac{k+2}{2}$, and $C_k = C_k(r)$:

| $k$ | $\beta_k(r)$ | Exact Eisenstein Basis ($E_2, E_4, E_6$) | Exact Divisor-Sum Basis ($C_k(r), \Sigma_a, \theta$) |
| :-: | :-: | :--- | :--- |
| $1$ | $r + \frac{3}{2}$ | $1$ | $1$ |
| $2$ | $2r + 2$ | $\frac{1}{2}\beta_2$ | $C_2$ |
| $3$ | $3r + \frac{5}{2}$ | $\frac{1}{6}\beta_3^2 - \frac{1}{24} E_2$ | $C_3 + \Sigma_1$ |
| $4$ | $4r + 3$ | $\frac{1}{24}\beta_4^3 - \frac{1}{24}\beta_4 E_2$ | $C_4 + \beta_4 \Sigma_1$ |
| $5$ | $5r + \frac{7}{2}$ | $\frac{1}{120}\beta_5^4 - \frac{1}{48}\beta_5^2 E_2 + \frac{5}{1152}E_2^2 + \frac{1}{2880}E_4$ | $C_5 + \frac{1}{2}\beta_5^2 \Sigma_1 - \frac{5}{4}\theta\Sigma_1 + \frac{9}{8}\Sigma_3$ |
| $6$ | $6r + 4$ | $\frac{1}{720}\beta_6^5 - \frac{1}{144}\beta_6^3 E_2 + \beta_6\!\left(\frac{1}{192}E_2^2 + \frac{1}{2880}E_4\right)$ | $C_6 + \frac{1}{6}\beta_6^3 \Sigma_1 - \frac{3}{2}\beta_6\,\theta\Sigma_1 + \frac{4}{3}\beta_6 \Sigma_3$ |
| $7$ | $7r + \frac{9}{2}$ | $\frac{1}{5040}\beta_7^6 - \frac{1}{576}\beta_7^4 E_2 + \beta_7^2\!\left(\frac{7}{2304}E_2^2 + \frac{1}{5760}E_4\right) - \frac{49}{82944}E_2^3 - \frac{7}{69120}E_2 E_4 - \frac{1}{181440}E_6$ | $C_7 + \frac{1}{24}\beta_7^4 \Sigma_1 - \frac{7}{8}\beta_7^2\theta\Sigma_1 + \frac{37}{48}\beta_7^2\Sigma_3 + \frac{49}{48}\theta^2\Sigma_1 - \frac{259}{192}\theta\Sigma_3 + \frac{45}{128}\Sigma_5$ |
| $8$ | $8r + 5$ | $\frac{1}{40320}\beta_8^7 - \frac{1}{2880}\beta_8^5 E_2 + \beta_8^3\!\left(\frac{1}{864}E_2^2 + \frac{1}{17280}E_4\right) + \beta_8\!\left(-\frac{1}{1296}E_2^3 - \frac{1}{8640}E_2 E_4 - \frac{1}{181440}E_6\right)$ | $C_8 + \frac{1}{120}\beta_8^5 \Sigma_1 - \frac{1}{3}\beta_8^3\theta\Sigma_1 + \frac{7}{24}\beta_8^3\Sigma_3 + \frac{4}{3}\beta_8\theta^2\Sigma_1 - \frac{7}{4}\beta_8\theta\Sigma_3 + \frac{9}{20}\beta_8\Sigma_5$ |

`quasimodular_seed_spectral_gap_proof` (`AllRFussCatalan/Sharpness.lean`) proves that the quasimodular seed satisfies $\Phi = (1 - u)^{-1} + E$ with $E_0 = E_1 = E_2 = 0$ and $E_3 = \Sigma_1 \ne 0$, fixing the spectral gap at exactly $g = 3$ and plugging Theorem 1 directly into column $k = 6$:
$$F_{r, 6} = C_6(r) + [u^6]\!\left((1 - u)^{-6r} E\right) + 3 r\,\Sigma_1^2.$$
The linear Lagrange window misses the exact cube $\frac{1}{6}\beta_6(r)^3 = 36r^3 + 72r^2 + 48r + \frac{32}{3}$ on $\Sigma_1$ by $\frac{1}{4} r$, and leaves mismatched $r$-slopes on $\theta\Sigma_1$ and $\Sigma_3$. Expanding $+3 r\,\Sigma_1^2$ through Ramanujan's quadratic closure $\Sigma_1^2 = \frac{1}{12}\Sigma_1 - \frac{1}{2}\theta\Sigma_1 + \frac{5}{12}\Sigma_3$ closes all three channels simultaneously into $\frac{1}{6}\beta_6(r)^3 \Sigma_1 - \frac{3}{2}\beta_6(r)\theta\Sigma_1 + \frac{4}{3}\beta_6(r)\Sigma_3$.

### 4. Universal $\Sigma_1$-Coefficient Law and Root-Collapse Dichotomy

At $k = 5$ and $k = 6$, the $\Sigma_1$-coefficients collapse to the pure powers $\frac{1}{8}(10r+7)^2$ and $\frac{4}{3}(3r+2)^3$. `sigma1_coefficient_all_columns_proof` (`AllRFussCatalan/Sharpness.lean`) proves this mechanism across every column $k \ge 3$ simultaneously: $\Psi_{k, 1} = -\frac{k}{24} E_2$ for all $k$, so for every $k \ge 3$ and every $r \in \mathbb{Q}$,
$$\mathrm{wt}_2(F_{r, k}) = \frac{\beta_k(r)^{k-3}}{(k - 3)!}\,\mathrm{wt}_2(\Sigma_1),$$
The coefficient law $\beta_k(r)^{k-3}/(k-3)!$ holds for every $k \ge 3$; for $k \ge 4$ it gives a single rational root $r = -\frac{1}{2} - \frac{1}{k}$ of multiplicity $k - 3$ on the critical hyperbola, while at $k = 3$ the coefficient is $\beta_3(r)^0/0! = 1$, a nonzero constant with no root. By contrast, the Fuss–Catalan diagonal is the $q$-series constant term obtained by setting $E_2 = E_4 = E_6 = 1$; this specialisation sums the contributions of every weight slice $2j$, $j = 0, \dots, \lfloor(k-1)/2\rfloor$, and produces the Fuss–Catalan polynomial $C_k(r)$ (it is not the weight-zero projection `weightProj 0`). `root_collapse_dichotomy_vs_fussCatalan_iff_proof` strengthens the dichotomy to an exact characterisation (`↔`): for every $k \ge 1$ and $r \in \mathbb{Q}$,
$$C_k(r) = 0 \iff \exists s < k - 1,\quad r = \frac{s}{k} - 1,$$
proving that those $k - 1$ distinct rational points are all the roots of $C_k(r)$ and hence every root is simple.

### 5. Sharp Onset of Ramanujan's $\Delta$ at $k = 13$ and Direct-Sum Uniqueness

Because $\mathrm{wt}(F_{r, k}) \le 2\lfloor(k-1)/2\rfloor$, every column $k \le 12$ has weight $\le 10$ (`k13_delta_onset_sharp_proof`), leaving no room for a cusp form. At $k = 13$, the weight-$12$ slice of $F_{r, 13}$ carries $\beta_{13}(r)^0 = 1$ and therefore equals the strictly $r$-independent element $\frac{1}{13}\Psi_{13, 6} \in \widetilde{M}_{12}$ for every $r \in \mathbb{Q}$.

Inside the 7-dimensional space $\widetilde{M}_{12}$, the $\Delta$-coefficient of an element depends on which 5-dimensional complement of $\mathbb{Q} E_{12} \oplus \mathbb{Q} \Delta$ is chosen (with $E_{12} = \frac{441}{691} E_4^3 + \frac{250}{691} E_6^2$ and $\Delta = \frac{E_4^3 - E_6^2}{1728}$). Two canonical complements are natural:
1. **Kaneko–Zagier derivative complement $\widetilde{M}_{12} = \mathbb{Q} E_{12} \oplus \mathbb{Q}\Delta \oplus \theta(\widetilde{M}_{10})$:**
   $$\frac{1}{13}\Psi_{13, 6} = \frac{231}{54525952}\, E_{12} - \frac{109967}{150450048000}\, \Delta + \theta(P_{10}), \qquad P_{10} \in \widetilde{M}_{10}.$$
2. **Depth-filtration complement $\widetilde{M}_{12} = \mathbb{Q} E_{12} \oplus \mathbb{Q}\Delta \oplus E_2 \widetilde{M}_{10}$:**
   $$\frac{1}{13}\Psi_{13, 6} = \frac{162443}{86082335539200}\, E_{12} + \frac{32539}{40120012800}\, \Delta + E_2\, Q_{10}, \qquad Q_{10} \in \widetilde{M}_{10}.$$

The two $\Delta$-coefficients differ (even in sign) because $\theta(\widetilde{M}_{10})$ and $E_2 \widetilde{M}_{10}$ are distinct 5-dimensional subspaces of $\widetilde{M}_{12}$ whose difference projects non-trivially onto $\mathbb{Q} E_{12} \oplus \mathbb{Q}\Delta$ (for instance $\theta(E_4 E_6) = \frac{5}{6} E_2 E_4 E_6 - \frac{1}{3} E_6^2 - \frac{1}{2} E_4^3$). `weight12_decompositions_unique_proof` proves that **both** sums are direct: the $E_{12}$-coefficient, the $\Delta$-coefficient, and the weight-10 remainder are uniquely determined in each decomposition, making both non-zero $\Delta$-coefficients well-defined invariants. `k13_ramanujan_delta_decomp1_rfree_proof` and `k13_ramanujan_delta_decomp2_rfree_proof` state both decompositions directly on $\frac{1}{13}\Psi_{13, 6}$ without a vacuous $r$-parameter, while `k13_delta_onset_sharp_proof` binds that slice to $\mathrm{wt}_{12}(F_{r, 13})$ for every $r \in \mathbb{Q}$ and forces every decomposition in either canonical sum to have those exact coefficients.

### 6. Weierstrass–Eisenstein Exponential Identity and All-Primes $p^2$ Cusp-Form Congruence

Both Ramanujan $\Delta$ numerators at $k = 13$ ($109967 = 11 \times 13 \times 769$ and $32539 = 13 \times 2503$) carry a factor of $13$. `AllRFussCatalan/WeierstrassPadic.lean` proves that this divisibility holds for every prime $p \ge 5$ via the closed exponential structure of $H(w)$.

#### 6.1. Closed Exponential Identity and Non-Recursive Master Formula

The covariant ladder encodes the normalised Weierstrass $\sigma$-function, so its generating series $H(w) = \sum_{m \ge 0} \frac{c_m}{4^m (2m+1)!}\, w^m$ satisfies the exact formal identity (`hQM_eq_exp_weierstrassLog`, `logFPS_hQM_eq_weierstrassLog`, matched to the explicit Bernoulli–Eisenstein coefficients through weight $20$ in `weierstrassLog_eq_bernoulli_eisenstein_1_to_10`):
$$\ln H(w) = \sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, w^m, \qquad H(w) = \exp\!\left(\sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, w^m\right).$$
Substituting $H(w)^{-k} = \exp(-k \ln H(w))$ eliminates the covariant ladder completely (`masterFormula_closed_exp_all_r`):
$$F_{r, k} = \frac{1}{k}\,[t^{k-1}]\exp\!\left(\beta_k(r)\, t - k \sum_{m \ge 1} \frac{B_{2m}}{2m\,(2m)!}\, E_{2m}\, t^{2m}\right), \qquad \forall k \ge 1,\ \forall r \in \mathbb{Q}.$$

#### 6.2. All-Primes $p \ge 5$ Modulo-$p^2$ Partition Congruence

At an odd prime $k = p \ge 5$ and top weight $w = p - 1$, expanding $\Psi_{p, (p-1)/2} = [w^{(p-1)/2}]\exp(-p \sum_{m \ge 1} L_m w^m)$ over integer partitions $\lambda \vdash (p-1)/2$ separates by partition length $\ell(\lambda)$:
- **Length $\ell(\lambda) = 1$:** the single part $m = (p-1)/2$ yields $c_{\mathrm{main}}\, E_{p-1}$ with $c_{\mathrm{main}} = -\frac{p B_{p-1}}{(p-1)(p-1)!} \in \mathbb{Z}_{(p)}^\times$ (since $v_p(B_{p-1}) = -1$ by Clausen–von Staudt).
- **Length $\ell(\lambda) \ge 2$:** every part has $m_i < (p-1)/2$, so $L_{m_i} \in \mathbb{Z}_{(p)}[E_2, E_4, E_6]$ (`weierstrassLog_isZLoc_below`), while the partition carries $(-p)^{\ell(\lambda)} \in p^2 \mathbb{Z}_{(p)}$ and divides only by factorials below $p$ (`partition_len_ge_two_p2_div`).

Thus, unconditionally for every prime $p \ge 5$ (`all_primes_p2_congruence`),
$$\Psi_{p, (p-1)/2} \equiv c_{\mathrm{main}}\, E_{p-1} \pmod{p^2\,\mathbb{Z}_{(p)}[E_2, E_4, E_6]}.$$
Both canonical weight-$(p-1)$ splittings preserve $\mathbb{Z}_{(p)}$-integrality (`kaneko_zagier_pk_splitting`), yielding (`all_primes_cusp_eisenstein_p2_gap`)
$$\Psi_{p, (p-1)/2} = \tilde{a}_E\, E_{p-1} + C_{\mathrm{cusp}} + \theta(P_{p-3}),$$
with $\tilde{a}_E \in \mathbb{Z}_{(p)}^\times$ (closed form $a_E = \tilde{a}_E / p = \frac{(-1)^{(p-1)/2}\binom{p-1}{(p-1)/2}}{p\cdot 16^{(p-1)/2}}$), whereas both $C_{\mathrm{cusp}} \in S_{p-1}$ and $P_{p-3} \in \widetilde{M}_{p-3}$ lie in $p^2 \mathbb{Z}_{(p)}[E_2, E_4, E_6]$. Dividing by $p$ for $\mathrm{wt}_{p-1}(F_{r, p}) = \frac{1}{p}\Psi_{p, (p-1)/2}$ gives $v_p(a_E) = v_p(b_E) = -1$ and $v_p(\text{cusp}) \ge +1$ — an exact $+2$ $p$-adic gap in both bases.

#### 6.3. Exact Prime Witnesses ($p \in \{13, 17, 19\}$), Weight-14 Check ($k = 15$), and Sharp Composite Counterexample ($k = 21$)

Normalising the unique weight-$w$ cusp eigenform as $\Delta$ ($w = 12$), $E_4\Delta$ ($w = 16$), $E_6\Delta$ ($w = 18$), and $E_4^2\Delta$ ($w = 20$):

| $k$ | Weight $w$ | Status | Exact $a_E$, $a_\Delta$, $b_E$, $b_\Delta$ on $\frac{1}{k}\Psi_{k,(k-1)/2}$ | Exact $p$-adic Valuations |
| :-: | :-: | :--- | :--- | :--- |
| $13$ | $12$ | Prime ($\dim S_{12} = 1$) | $a_E = \frac{231}{54525952}$, $a_\Delta = -\frac{109967}{150450048000}$, $b_E = \frac{162443}{86082335539200}$, $b_\Delta = \frac{32539}{40120012800}$ | $v_{13}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{13}(13 P_{10}) = \min v_{13}(13 Q_{10}) = 2$ |
| $15$ | $14$ | Composite ($\dim S_{14} = 0$) | $a_E = -\frac{143}{167772160}$, $b_E = -\frac{193}{2028876595200}$ ($M_{14} = \mathbb{Q} E_{14}$) | $v_3(a_E) = 0$, $v_5(a_E) = -1$, $v_3(b_E) = -5$, $v_5(b_E) = -2$ |
| $17$ | $16$ | Prime ($\dim S_{16} = 1$) | $a_E = \frac{6435}{36507222016}$, $a_\Delta = -\frac{102267937}{3531627447828480}$, $b_E = \frac{62339749}{9077580934152192000}$, $b_\Delta = \frac{8815843}{2587272855552000}$ | $v_{17}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{17}(17 P_{14}) = \min v_{17}(17 Q_{14}) = 2$ |
| $19$ | $18$ | Prime ($\dim S_{18} = 1$) | $a_E = -\frac{12155}{326417514496}$, $a_\Delta = \frac{140463325571}{24475200640450560000}$, $b_E = -\frac{6146823973}{15134596812465242112000}$, $b_\Delta = -\frac{2233632913}{33041520864608256000}$ | $v_{19}(a_E, a_\Delta, b_E, b_\Delta) = (-1, +1, -1, +1)$; on $\Psi$: $(0, +2, 0, +2)$; $\min v_{19}(19 P_{16}) = \min v_{19}(19 Q_{16}) = 2$ |
| $21$ | $20$ | **Composite counterexample** ($21 = 3 \cdot 7$) | $a_E = \frac{46189}{5772436045824}$, $a_\Delta = -\frac{3910439609}{2349155194660454400}$, $b_E = \frac{14691407}{521054464077987840000}$, $b_\Delta = \frac{1163673887}{84830604251627520000}$ | Primality is sharp: $v_7(a_\Delta) = v_7(b_\Delta) = 0$ ($v_7(21 a_\Delta) = v_7(21 b_\Delta) = 1$), $v_3(a_\Delta) = -6$, $v_5(a_\Delta) = -2$, $v_3(b_\Delta) = -4$, $v_5(b_\Delta) = -4$ |

---

## Lean 4 Architecture

All modules compile under Lean `4.36.0` (`module` system, `Init` only, `-DwarningAsError=true`, `autoImplicit = false`, default `maxRecDepth`):

| File | Role | Key Declarations |
| :--- | :--- | :--- |
| `Challenge.lean` | Self-contained, proof-free Palomar specification (`299` lines, `21` KiB, zero imports) | Shared definitions (byte-identical to `Defs.lean`) plus the 16 audited theorem statements in `FussCatalanQuasimodular` |
| `Solution.lean` | Comparator solution module discharging all 16 `Challenge.lean` theorems without `sorry` | All 16 theorems in `FussCatalanQuasimodular` (lifted via `Bridge` and `Sharpness`) |
| `comparator.json` | Palomar comparator manifest binding `Challenge` and `Solution` across all 16 theorems | `theorem_names` (16), `permitted_axioms` (`propext`, `Classical.choice`, `Quot.sound`) |
| `formalization.yaml` | Palomar v0.4 formalisation metadata, provenance, scope boundaries, and alignment table | All 16 `main_results` and `alignment.statements` |
| `AllRFussCatalan/Defs.lean` | Proof-free public definitions over Lean core `Rat` and `QPoly := (Nat × Nat × Nat) → Rat` | `CommQAlgOps`, `IsCommQAlg`, `QPoly`, `QPoly.theta`, `IsPhiQM`, `masterFormula`, `E12`, `Delta` |
| `AllRFussCatalan/RatQ.lean` | Constructive normalised rational arithmetic (`DecidableEq`, `<= [propext]`) | `RatQ.mul_inv_cancel`, `RatQ.left_distrib` |
| `AllRFussCatalan/FPS.lean` | Formal power series, $\exp$, $\ln$, rational powers, composition, Lagrange–Bürmann | `FPS.exp_log`, `FPS.comp_assoc`, `FPS.lagrange_inversion` |
| `AllRFussCatalan/LagrangeBurgers.lean` | General spectral-gap Lagrange–Burgers threshold law (`<= [propext]`) | `lagrangeFlow_fixed`, `lagrangeFlow_unique`, `lagrangeFlow_group`, `lagrangeFlow_burgers_pde`, `lagrangeFlow_zero_defect_window`, `lagrangeFlow_linear_window`, `lagrangeFlow_quadratic_onset`, `lagrangeFlow_gap3_k6`, `lagrangeFlow_gap3_k9`, `voiculescu_S_transform_shift` |
| `AllRFussCatalan/QuasimodularRing.lean` | Canonical sparse `QMod` representation of $\mathbb{Q}[E_2, E_4, E_6]$, covariant ladder, Master Formula, critical-line parity (`<= [propext]`) | `jacobi_exponent_identity`, `covariant_ladder_from_diff_alg`, `QMod.theta_mul`, `masterFormula_eq_lagrangeFlow`, `masterFormula_weight_bound`, `masterFormula_weight_slice`, `masterFormula_even_vanish`, `masterFormula_odd_pure_top` |
| `AllRFussCatalan/ColumnsK1ToK8.lean` | Exact all-$r$ Columns $k = 1..8$, $k = 6$ cube completion, root dichotomy, $k = 13$ $\Delta$ onset certificates (`<= [propext]`) | `sigma1_sq_closure`, `column1_all_r` .. `column8_divisor_all_r`, `k6_burgers_cube_completion`, `k13_ramanujan_delta_decomp1`, `k13_ramanujan_delta_decomp2`, `a355350_columns_1_to_6`, `a355360_columns_1_to_6` |
| `AllRFussCatalan/Bridge.lean` | Injective $\mathbb{Q}$-algebra homomorphism `qModToQPoly` (intertwining $\theta$) lifting constructive theorems onto `Defs.lean` | `qModToQPoly`, `qModToQPoly_injective`, `qModToQPoly_theta`, public proof lifts in `FussCatalanBridge` |
| `AllRFussCatalan/Sharpness.lean` | Direct-sum uniqueness, parameter-free 4a/4b, sharp $k = 13$ onset, universal $\Sigma_1$-law, exact $g = 3$ seed gap, exact `↔` Fuss–Catalan roots | `weight12_decompositions_unique_proof`, `k13_delta_onset_sharp_proof`, `k13_ramanujan_delta_decomp1_rfree_proof`, `k13_ramanujan_delta_decomp2_rfree_proof`, `sigma1_coefficient_all_columns_proof`, `quasimodular_seed_spectral_gap_proof`, `root_collapse_dichotomy_vs_fussCatalan_iff_proof` |
| `AllRFussCatalan/WeierstrassPadic.lean` | Companion module (kept `module`-clean alongside the 16-theorem Palomar surface): Weierstrass–Eisenstein exponential identity, closed Master Formula, all-primes $p \ge 5$ modulo-$p^2$ congruence, witnesses $k \in \{13, 15, 17, 19, 21\}$ (`<= [propext]`) | `hQM_eq_exp_weierstrassLog`, `masterFormula_closed_exp_all_r`, `all_primes_p2_congruence`, `kaneko_zagier_pk_splitting`, `all_primes_cusp_eisenstein_p2_gap`, `witness_{13,17,19}_padic_valuations`, `composite_k21_counterexample` |
| `AllRFussCatalan.lean` | Umbrella module re-exporting all nine submodules | `public import` of all nine modules |
| `VerifyAxioms.lean` | Constructive-core `#print axioms` audit (107 core theorems) | Matched verbatim against `axiom_audit.log` (`[]` or `[propext]` only) |
| `scripts/check.sh` | One-command end-to-end verification (build, hygiene, `Challenge`/`Solution`/metadata parity, kernel statement & axiom audit, `leanchecker --fresh Solution`, exact-$\mathbb{Q}$ Python check) | `LAKE_SERIAL=1 ./scripts/check.sh` |

---

## Reproduction

```bash
# 1. Verify file checksums
sha256sum -c SHA256SUMS

# 2. Run full Palomar-surface verification (build, hygiene, statement/kernel parity,
#    full axiom audit across Solution and all 6 constructive core modules,
#    leanchecker --fresh Solution, and verification/verify.py)
./scripts/check.sh

# 3. Also audit VerifyAxioms.lean, replay AllRFussCatalan, and run standalone exact-Q suite
lake env lean VerifyAxioms.lean | diff -u axiom_audit.log -
lake env leanchecker --fresh AllRFussCatalan
python3 -I -B verify.py --json --selftest
python3 -I -O -B verify.py --json --selftest
python3 -I -B -W error verify.py --json --selftest
python3 -I -B test_verify.py
```

---

## Licence

Released under the Apache-2.0 licence (see repository `LICENSE`). The two OEIS reference tables in `verification/data/` (`A355350.txt` and `A355360.txt`) are reproduced under the [OEIS End-User License Agreement](https://oeis.org/LICENSE).
