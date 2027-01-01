# Exact Stepanov-Wronskian Effective Height-Defect Bounds and Elliptic-Motive Converse Continuation

[RothVojtaConverseMotivesEngine.lean](RothVojtaConverseMotivesEngine.lean) is a standalone Lean 4.37.1 formalisation (`import Std` only, 3,492 lines, 268 kernel-checked theorems, zero Mathlib dependencies, zero `native_decide`, zero custom postulates) uniting function-field Diophantine height-defect bounds with the finite algebraic core of Weil's converse theorem for elliptic motives.

Two zero-shared-code exact rational verifiers ([verify_roth_vojta_converse.py](verify_roth_vojta_converse.py) and [independent_oracle_roth_vojta.py](independent_oracle_roth_vojta.py)) cross-check every polynomial identity, Padé approximant, Gaussian split, cyclotomic character table, and planted falsifier across three Python interpreter modes.

## 1. Flagship Theorem Map

Every theorem below compiles cleanly with `lean -o` (zero warnings) and replays from scratch in `leanchecker --fresh` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or `[]`).

| Pillar | Lean Declaration | Line | Formalised Mathematical Statement |
| :--- | :--- | :--- | :--- |
| A.1 | `QPolyWronskian.wronskian2_natDeg_le` | L1386 | Degree ceiling $\deg W(f,g) \le \deg f + \deg g - 1$ for $W(f,g) = f g' - f' g \ne 0$. |
| A.1 | `QPolyWronskian.wronskian2_natDeg_le_of_natDeg_eq` | L1421 | Equal-degree top cancellation $\deg W(f,g) \le \deg f + \deg g - 2$ when $\deg f = \deg g$ and lead coefficients match after scaling. |
| A.1 | `QPolyWronskian.wronskian2_eq_zero_iff_linDep` | L1504 | Exact linear-dependence criterion over $\mathbb{Q}$: $W(f,g) = 0 \iff \exists (c_1, c_2) \ne (0,0),\; c_1 f + c_2 g = 0$. |
| A.1 | `QPolyWronskian.wronskian2_ordAt_ge` | L1599 | Local order-drop inequality $\operatorname{ord}_a W(f,g) \ge \operatorname{ord}_a f + \operatorname{ord}_a g - 1$ at every rational site $a \in \mathbb{Q}$. |
| A.1 | `QPolyWronskian.linIndep3_of_wronskian3_ne_zero` | L1653 | Non-vanishing $3 \times 3$ Wronskian $W(f,g,h) \ne 0$ certifies $\mathbb{Q}$-linear independence of $(f,g,h)$. |
| A.1 | `QPolyWronskian.wronskian3_natDeg_le` | L1693 | Three-section degree ceiling $\deg W(f,g,h) \le \deg f + \deg g + \deg h - 3$. |
| A.1 | `QPolyWronskian.wronskian3_ordAt_ge` | L1740 | Three-section local order-drop bound $\operatorname{ord}_a W(f,g,h) \ge \operatorname{ord}_a f + \operatorname{ord}_a g + \operatorname{ord}_a h - 3$. |
| A.2 | `EffectiveRothVojta.effective_ff_liouville_bound` | L1883 | Effective function-field Liouville bound $m \le d \cdot H(p,q) + C_P$ scaling linearly with algebraic degree $d$. |
| A.2 | `EffectiveRothVojta.wronskian2_kummer_factorization` | L1905 | Exact Kummer factorisation $W(A q^d, B p^d) = p^{d-1} q^{d-1} (d A B\, W(q,p) - W(B,A) p q)$. |
| A.2 | `EffectiveRothVojta.effective_stepanov_roth_vojta_kummer_bound` | L1992 | Effective $d$-independent Stepanov-Osgood bound $m + \operatorname{ord}_a A \le \deg p + \deg q + \deg A + \deg B \le 2 H(p,q) + \deg A + \deg B$. |
| A.2 | `EffectiveRothVojta.cartan_subspace_wronskian3_height_defect` | L2122 | Effective three-section Cartan Subspace sum-of-orders bound $\sum_{a \in S} (\max_i m_a - 3) \le \deg f + \deg g + \deg h - 3$. |
| A.2 | `EffectiveRothVojta.stepanov_aux_section_budget_iff` | L2144 | Exact rational auxiliary-section threshold $Y < D + 1 \iff D + 1 - Y > 0$ compared against multipoint anchor steps. |
| A.2 | `EffectiveRothVojta.roth_multipoint_bounds_count_not_anchor_height` | L2180 | Multipoint contradiction bounds the count of large exceptions without bounding the first anchor height $H(p_1, q_1)$. |
| A.2 | `EffectiveRothVojta.vojta_mordell_curve_coercivity_dichotomy` | L2196 | Function-field Vojta/Mordell curve height trapping holds with uniform slope iff Euler characteristic $2g - 2 > 0$ ($g \ge 2$). |
| A.3 | `DilationDefectBridge.dilation_defect_coercivity_bridge` | L2313 | Exact morphism mapping Kummer-Wronskian height budgets into `P124Triple` and `coerciveTrap` residual floors. |
| A.3 | `DilationDefectBridge.witness_cubic_pade11_sharp` | L2331 | Certified $[1/1]$ Padé witness on $y^3 = 1 + t$: $m = 3$ saturates $2 H(p,q) + \deg A + \deg B = 3$. |
| A.3 | `DilationDefectBridge.witness_quintic_pade11_beats_liouville` | L2347 | Certified $[1/1]$ Padé witness on $y^5 = 1 + t$: Stepanov ceiling $3 < 6 = d H + \deg A$ beats Liouville at $H = 1$. |
| A.3 | `DilationDefectBridge.witness_quadratic_pade22_sharp` | L2361 | Certified $[2/2]$ Padé witness on $y^2 = 1 + t$: $m = 5$ saturates $2 H(p,q) + \deg A + \deg B = 5$. |
| A.3 | `DilationDefectBridge.witness_equal_degree_coercive_trap_sharpening` | L2377 | Equal-degree cancellation on $(1 - t) y^3 = 1 + t$ forces residual floor $\delta_\infty = 1 > 0$, tightening ceiling $4 \to 3$. |
| B.1 | `GaussianCMHeckeE5.GaussInt.unique_primary_associate` | L2525 | Every odd Gaussian integer $\pi \in \mathbb{Z}[i]$ has a unique unit associate $\epsilon \pi \equiv 1 \pmod{2 + 2i}$. |
| B.1 | `GaussianCMHeckeE5.e5_cm_frobenius_12_good_primes` | L2631 | Exact CM trace certificate $a_p(E_5) = 2 \chi_5(p) a_{\mathrm{prim}}$ and $a_p = 0$ ($p \equiv 3 \bmod 4$) across 12 good primes $p \in [3, 43]$. |
| B.1 | `GaussianCMHeckeE5.naive_untwisted_primary_falsified_at_29_and_41` | L2650 | Explicit falsifier at $p \in \{29, 41\}$ ($\chi_5(p) = +1$) killing the naive untwisted formula $-2 a_{\mathrm{prim}}$ on $E_5$. |
| B.1 | `GaussianCMHeckeE5.euler_factor_functional_eq_symmetry` | L2679 | Exact reciprocal Euler polynomial identity $X^2 L_p(E_5 \otimes \chi_D, (p X)^{-1}) = p^{-1} L_p(E_5 \otimes \chi_D, X)$ under $p \nmid D$. |
| B.1 | `GaussianCMHeckeE5.root_number_parity_forcing` | L2699 | Completed functional equation $f(s) = w f(2-s)$ with non-vanishing point forces $w \in \{+1, -1\}$ and $f(1) = 0$ when $w = -1$. |
| B.2 | `WeilConverseContinuation.dirichlet_orthogonality_all_six_moduli` | L3006 | Exact cyclotomic character orthogonality $\sum_\chi \chi(a)\bar{\chi}(b) = \varphi(q)\delta_{a \equiv b}$ in $\mathbb{Z}[\zeta_{12}]$ for $q \in \{3,4,5,7,8,12\}$ (`[]` axioms). |
| B.2 | `WeilConverseContinuation.weil_converse_coprime_coeff_uniqueness` | L3170 | Matching all $\chi$-twisted finite Dirichlet sums modulo $q$ uniquely determines every coprime Fourier/Dirichlet coefficient $c_n$. |
| B.2 | `WeilConverseContinuation.incomplete_real_twists_alias_mod5` | L3223 | Restricting modulo $5$ to real quadratic characters aliases $n \equiv 2$ and $n \equiv 3 \pmod 5$, breaking coefficient recovery. |
| B.2 | `WeilConverseContinuation.untwisted_two_sided_positivity_kills_odd_root_number` | L3309 | Two-sided untwisted positivity $A(t) \ge 0$ with $A(t_0) > 0$ forces $\Lambda(1) > 0$, contradicting $w = -1$. |
| B.2 | `WeilConverseContinuation.concrete_offline_witness_three_quarters_plus_i` | L3393 | Quartet $Q_{1/4,1}(z) = z^4 + \frac{15}{8} z^2 + \frac{289}{256}$ ($z = s - \frac{1}{2}$) satisfies functional symmetry and real positivity yet vanishes at $s_0 = \frac{3}{4} + i$. |
| B.2 | `WeilConverseContinuation.quartet_spectral_discriminant_dichotomy` | L3415 | Substituted quadratic $u = z^2$ has discriminant $\Delta_u = (\gamma_1^2 - \gamma_2^2)^2 \ge 0$ on-line versus $\Delta_u = -16 \sigma^2 \gamma^2 < 0$ off-line. |

## 2. Pillar A: Stepanov-Wronskian Height-Defect Bounds and Dilation Coercivity

### 2.1 Self-Contained Rational Polynomial Wronskians (`QPolyWronskian`)

`QPoly` represents univariate polynomials over $\mathbb{Q}$ as canonical trailing-zero-trimmed lists `List Rat`. Formal differentiation `deriv`, iterated derivatives `derivK`, horizontal Taylor shifts `shift a f = f(a + X)`, and site vanishing orders `ordAt a f` are built directly over `Std` and registered with `Lean.Grind.CommRing QPoly`.

For two sections $f, g \in \mathbb{Q}[t]$, the $2 \times 2$ Wronskian $W(f,g) = f g' - f' g$ cancels the top monomial term whenever $\deg f = \deg g$. Theorem `wronskian2_eq_zero_iff_linDep` proves by strong degree induction and leading-coefficient elimination that $W(f,g) = 0$ if and only if $f$ and $g$ are $\mathbb{Q}$-linearly dependent.

When $W(f,g) \ne 0$, shift invariance $W(f(a+X), g(a+X)) = (W(f,g))(a+X)$ yields the local order-drop bound $\operatorname{ord}_a W(f,g) \ge \operatorname{ord}_a f + \operatorname{ord}_a g - 1$ (`wronskian2_ordAt_ge`) and the global degree bound $\deg W(f,g) \le \deg f + \deg g - 1$ (`wronskian2_natDeg_le`).

For three sections $(f,g,h)$, minor expansion `wronskian3_eq_minor_expansion` proves that $W(f,g,h) \ne 0$ implies $\mathbb{Q}$-linear independence (`linIndep3_of_wronskian3_ne_zero`), degree ceiling $\deg W(f,g,h) \le \deg f + \deg g + \deg h - 3$, and local order drop $\operatorname{ord}_a W(f,g,h) \ge \operatorname{ord}_a f + \operatorname{ord}_a g + \operatorname{ord}_a h - 3$.

### 2.2 Kummer Factorisation and the Effective Stepanov-Osgood Bound (`EffectiveRothVojta`)

Consider a Kummer algebraic curve $B(t) y^d = A(t)$ ($d \ge 2$) over $\mathbb{Q}(t)$, a local power-series branch $y_M \in \mathbb{Q}[t]$ matching $B y_M^d \equiv A \pmod{(t - a)^m}$, and a rational approximant $p(t)/q(t)$ of projective height $H(p,q) = \max(\deg p, \deg q)$ satisfying $p - q y_M \equiv 0 \pmod{(t - a)^m}$ with $p(a) \ne 0, q(a) \ne 0$.

Naive elimination evaluates $B p^d - A q^d \equiv 0 \pmod{(t - a)^m}$, giving the function-field Liouville bound $m \le d \cdot H(p,q) + \max(\deg A, \deg B)$ (`effective_ff_liouville_bound`), whose slope $d$ degrades linearly with algebraic degree.

Applying $W(\cdot, \cdot)$ to the pair $(A q^d, B p^d)$ triggers an exact algebraic cancellation (`wronskian2_kummer_factorization`):

$$W(A q^d, B p^d) = p^{d-1} q^{d-1} E_d(A, B, p, q), \qquad E_d(A, B, p, q) = d A B\, W(q, p) - W(B, A) p q.$$

Dividing out the known $(d-1)$-fold factors $p^{d-1} q^{d-1}$ leaves the Stepanov-Osgood auxiliary polynomial $E_d$, whose degree satisfies $\deg E_d \le \deg p + \deg q + \deg A + \deg B - 1$ independently of $d$ (`stepanovAux_natDeg_le`).

Whenever $\deg A \not\equiv \deg B \pmod d$, the degrees of $A q^d$ and $B p^d$ are incongruent modulo $d$, forcing $W(A q^d, B p^d) \ne 0$ and $E_d \ne 0$ (`stepanovAux_ne_zero_of_deg_mod_ne`).

Because $B p^d - A q^d = (t - a)^m R(t)$ forces $(t - a)^{\operatorname{ord}_a A + m - 1} \mid E_d$, theorem `effective_stepanov_roth_vojta_kummer_bound` proves the $d$-independent height-defect inequality:

$$m + \operatorname{ord}_a A \le \deg p + \deg q + \deg A + \deg B \le 2 H(p,q) + \deg A + \deg B.$$

Summing the $3 \times 3$ Wronskian order-drop lemma across distinct rational places $a \in S$ yields the effective three-section Cartan Subspace inequality $\sum_{a \in S} (m_a - 3) \le \deg f + \deg g + \deg h - 3$ (`cartan_subspace_wronskian3_height_defect`).

### 2.3 Dilation-Defect Coercivity Bridge and Certified Padé Witnesses (`DilationDefectBridge`)

Mapping the Stepanov-Osgood budget into the `P1 + P2 + P4` coercivity structure (`P124Triple` and `coerciveTrap`) identifies the residual degree slack:

$$\delta_\infty = (\deg p + \deg q + \deg A + \deg B - 1) - \deg E_d \ge 0, \qquad (m + \operatorname{ord}_a A - 1) + \delta_\infty \le \deg p + \deg q + \deg A + \deg B - 1.$$

For curves of genus $g$, `vojta_mordell_curve_coercivity_dichotomy` and `vojtaCurveP124_valid_iff` prove that a uniform height ceiling holds if and only if the Euler characteristic margin $\chi = 2g - 2$ is strictly positive ($g \ge 2$). Four kernel-checked Padé witnesses demonstrate sharpness, Liouville separation, and strict `coerciveTrap` tightening:

| Witness Declaration | Curve Equation | Padé Pair $(p(t), q(t))$ at $a = 0$ | Contact $m$ | Stepanov Bound | Liouville Bound | Residual Floor $\delta_\infty$ |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `witness_cubic_pade11_sharp` | $y^3 = 1 + t$ | $(3 + 2t,\; 3 + t)$ | $3$ | $3$ (sharp) | $4$ | $0$ |
| `witness_quintic_pade11_beats_liouville` | $y^5 = 1 + t$ | $(5 + 3t,\; 5 + 2t)$ | $3$ | $3$ (sharp) | $6$ | $0$ |
| `witness_quadratic_pade22_sharp` | $y^2 = 1 + t$ | $(16 + 20t + 5t^2,\; 16 + 12t + t^2)$ | $5$ | $5$ (sharp) | $5$ | $0$ |
| `witness_equal_degree_coercive_trap_sharpening` | $(1 - t) y^3 = 1 + t$ | $(3 + t,\; 3 - t)$ | $3$ | $4 \to 3$ (via $\delta_\infty = 1$) | $4$ | $1 > 0$ |

In the fourth witness, $A(t) = 1 + t$ and $B(t) = 1 - t$ share equal degree $1$, while $p(t) = 3 + t$ and $q(t) = 3 - t$ also share equal degree $1$. Top-degree cancellation in $E_3 = -16 t^2$ drops $\deg E_3$ from $3$ to $2$, producing $\delta_\infty = 1 > 0$ and tightening the unsharpened bound $m \le 4$ down to the exact value $m = 3$.

## 3. Pillar B: CM Hecke Twists on $E_5$, Cyclotomic Weil Converse, and the Continuation Barrier

### 3.1 Gaussian Primary Splits and the $\chi_5$ CM Twist on $E_5$ (`GaussianCMHeckeE5`)

The curve $E_5 : y^2 = x^3 - 25x$ (conductor $N = 800$) has complex multiplication by $\mathbb{Z}[i]$ and bad reduction only at $p \in \{2, 5\}$. Over $\mathbb{Q}$, the substitution $x = 5 X, y = 25 Y$ identifies $E_5$ with the quadratic twist by $5$ of $E_1 : Y^2 = X^3 - X$.

In `GaussInt`, theorem `isPrimary_iff_mod_two_plus_two_i` characterises $\pi = a + b i \equiv 1 \pmod{2 + 2i}$ by $2 \mid b$ and $a + b \equiv 1 \pmod 4$, and `unique_primary_associate` proves that every odd norm element admits a unique primary associate among $\{ \pm \pi, \pm i \pi \}$.

For odd primes $p \equiv 3 \pmod 4$, pairing $(x, y) \leftrightarrow (-x, y)$ on $\mathbb{F}_p^\times$ when $-1 \notin (\mathbb{F}_p^\times)^2$ forces $\# E_5(\mathbb{F}_p) = p + 1$ and $a_p(E_5) = 0$ (`supersingular_paired_fibre_trace_zero`).

For split primes $p \equiv 1 \pmod 4$ ($p \ne 5$) with primary factor $\pi_{\mathrm{prim}} = a_{\mathrm{prim}} + b_{\mathrm{prim}} i$, the Größencharacter of $E_5$ twists $E_1$ by the Legendre symbol $\chi_5(p) = \left(\frac{5}{p}\right)$:

$$\pi_{E_5}(p) = -\chi_5(p)\, \pi_{\mathrm{prim}}(p), \qquad a_p(E_5) = -2 \operatorname{Re}(\pi_{E_5}(p)) = 2 \chi_5(p)\, a_{\mathrm{prim}}(p).$$

Theorem `e5_cm_frobenius_12_good_primes` certifies direct $\mathbb{F}_p$ point counts against this exact Gaussian split across all 12 good primes in $[3, 43]$:

| Good Prime $p$ | $p \bmod 4$ | $\# E_5(\mathbb{F}_p)$ | $a_p(E_5)$ | Primary $\pi_{\mathrm{prim}}$ | $\chi_5(p)$ | $E_5$ Frobenius $\pi_{E_5}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3, 7, 11, 19, 23, 31, 43$ | $3$ | $p + 1$ | $0$ | inert ($-p$) | $\pm 1$ | supersingular ($a_p = 0$) |
| $13$ | $1$ | $20$ | $-6$ | $3 + 2i$ | $-1$ | $3 + 2i$ |
| $17$ | $1$ | $20$ | $-2$ | $1 + 4i$ | $-1$ | $1 + 4i$ |
| $29$ | $1$ | $40$ | $-10$ | $-5 + 2i$ | $+1$ | $5 - 2i$ |
| $37$ | $1$ | $36$ | $+2$ | $-1 + 6i$ | $-1$ | $-1 + 6i$ |
| $41$ | $1$ | $32$ | $+10$ | $5 + 4i$ | $+1$ | $-5 - 4i$ |

At $p \in \{13, 17, 37\}$, $\chi_5(p) = -1$ makes $\pi_{E_5}$ coincide with $\pi_{\mathrm{prim}}$, whereas at $p \in \{29, 41\}$, $\chi_5(p) = +1$ flips the sign (`naive_untwisted_primary_falsified_at_29_and_41`).

Twisting further by $\chi_D$ preserves local Euler reciprocal symmetry $X^2 L_p((p X)^{-1}) = p^{-1} L_p(X)$ (`euler_factor_functional_eq_symmetry`) and forces $w(E_5 \otimes \chi_D) \in \{+1, -1\}$ (`root_number_parity_forcing`, `e5_twist_root_number_table`).

### 3.2 Exact Cyclotomic Weil Converse Kernel in $\mathbb{Z}[\zeta_{12}]$ (`WeilConverseContinuation`)

Every Dirichlet character modulo $q \in \{3, 4, 5, 7, 8, 12\}$ takes values in $\{0, \pm 1, \pm i, \pm \zeta_6, \pm \zeta_6^2\}$, all of which live inside the single four-coordinate integer ring `Cyclo12` $= \mathbb{Z}[\zeta_{12}] / (\zeta_{12}^4 - \zeta_{12}^2 + 1)$ without floating-point approximations (`zeta_minimal_poly_and_unit`).

Theorem `dirichlet_orthogonality_all_six_moduli` (depending on `[]`, zero axioms) verifies the complete character-sum identity across all six moduli simultaneously:

$$\sum_{\chi \bmod q} \chi(a)\, \overline{\chi(b)} = \begin{cases} \varphi(q) & \text{if } \gcd(a, q) = \gcd(b, q) = 1 \text{ and } a \equiv b \pmod q, \\ 0 & \text{otherwise.} \end{cases}$$

For any finite Dirichlet coefficient vector $(c_0, \dots, c_{N-1})$ with twisted sums $L(f, \chi) = \sum_{n < N} c_n \chi(n)$, theorem `weil_twisted_residue_projection` proves exact residue-class isolation $\sum_{\chi \bmod q} \overline{\chi(r)} L(f, \chi) = \varphi(q) \sum_{n \equiv r \bmod q} c_n$ whenever $\gcd(r, q) = 1$.

When $N \le q$, `weil_converse_coprime_coeff_uniqueness` proves that matching all $\varphi(q)$ twisted sums uniquely recovers every coprime coefficient $c_r$. Omitting complex characters breaks recovery: modulo $5$, restricting to the real characters $\{\chi_0, \chi_{\mathrm{quad}}\}$ collapses $r = 2$ and $r = 3$ into indistinguishable projections (`incomplete_real_twists_alias_mod5`).

### 3.3 The Analytic-Continuation-Over-The-Line Coercivity Obstruction

Weil's converse theorem turns a complete family of twisted functional equations $\Lambda(f \otimes \chi, s) = w_\chi \Lambda(f \otimes \bar{\chi}, 2 - s)$ into modular automorphy, continuing $L(E, s)$ across $\mathbb{C}$. Continuing **zero-freeness** across the vertical boundary $\operatorname{Re}(s) = 1/2$ requires a strictly stronger coercivity input:

1. **Odd-root-number barrier (`untwisted_two_sided_positivity_kills_odd_root_number`):** Any two-sided non-negative Mellin integrand $A(t) \ge 0$ with $A(t_0) > 0$ forces $\Lambda(1) > 0$, which is algebraically incompatible with odd analytic rank ($w = -1 \implies \Lambda(1) = 0$).

2. **Off-line quartet false-positivity trap (`continuation_over_the_line_positivity_obstruction`, `concrete_offline_witness_three_quarters_plus_i`):** In centred variable $z = s - 1/2$ (with $s \leftrightarrow 1 - s$ mapping $z \leftrightarrow -z$), any functional-equation-respecting off-line zero quartet $\{\pm \sigma \pm i \gamma\}$ ($\sigma, \gamma > 0$) has factor:

$$Q_{\sigma, \gamma}(z) = \bigl((z - \sigma)^2 + \gamma^2\bigr)\bigl((z + \sigma)^2 + \gamma^2\bigr) = z^4 + 2(\gamma^2 - \sigma^2) z^2 + (\sigma^2 + \gamma^2)^2.$$

At $(\sigma, \gamma) = (1/4, 1)$, $Q_{1/4, 1}(z) = z^4 + \frac{15}{8} z^2 + \frac{289}{256}$ satisfies $Q(-z) = Q(z)$ (and $-z Q(-z) = z Q(z)$ for $w = -1$), strict real-axis positivity $Q(z) \ge \frac{289}{256} > 0$, and positive even Taylor derivatives at $z = 0$.

Despite passing every real-axis symmetry and positivity check, $Q_{1/4, 1}(z)$ vanishes in `GaussRat` ($\mathbb{Q}[i]$) at $z_0 = \frac{1}{4} + i$, placing an off-line zero at $s_0 = \frac{3}{4} + i$ inside $\operatorname{Re}(s) > 1/2$.

3. **Spectral discriminant separation (`quartet_spectral_discriminant_dichotomy`):** Writing $Q(z) = P(z^2)$ in $u = z^2 = (s - 1/2)^2$, an on-line pair $\{\pm i \gamma_1, \pm i \gamma_2\}$ gives $P_{\mathrm{on}}(u) = (u + \gamma_1^2)(u + \gamma_2^2)$ with discriminant $\Delta_u = (\gamma_1^2 - \gamma_2^2)^2 \ge 0$.

An off-line quartet ($\sigma, \gamma \ne 0$) gives $\Delta_u = -16 \sigma^2 \gamma^2 < 0$ ($\Delta_u = -1$ at $(\sigma, \gamma) = (1/4, 1)$). Real-axis positivity probes only $u \ge 0$ and misses $\Delta_u < 0$; excluding $\Delta_u < 0$ requires global Frobenius and Stepanov spectral positivity.

## 4. Four-Level Causal Analysis

### 4.1 Pillar A Peel: Why Function-Field Stepanov Is Effective While Number-Field Roth Is Not

- **Level 1 (Surface disparity):** Over $\mathbb{Q}(t)$, `effective_stepanov_roth_vojta_kummer_bound` gives an explicit constant $C = \deg A + \deg B$ in $m \le 2 H(p,q) + C$ for every approximant $p/q$, whereas Roth's theorem over $\mathbb{Q}$ gives finiteness of $|x - p/q| < q^{-(2+\epsilon)}$ without bounding $\max(|p|, |q|)$.

- **Level 2 (Auxiliary mechanism):** Over $\mathbb{Q}(t)$, formal differentiation $D = d/dt$ acts on one approximant $(p, q)$ via $W(A q^d, B p^d)$. Over $\mathbb{Q}$, integers carry no non-trivial derivation; Roth must build a multipoint polynomial $F(X_1, \dots, X_k)$ evaluated across $k$ hypothetical approximants $(p_1/q_1, \dots, p_k/q_k)$.

- **Level 3 (Structural height coupling):** Roth's index non-vanishing step demands height gaps $\log q_{j+1} \gg \log q_j$ calibrated to the first anchor $h(p_1/q_1)$. As proved in `roth_multipoint_bounds_count_not_anchor_height`, contradiction bounds the count of exceptions above the anchor without bounding $h(p_1/q_1)$ itself.

- **Level 4 (Bare operator bedrock):** Effectivity requires a single-orbit coercive functional (`P124Triple` / `coerciveTrap`) $M \cdot H(p,q) - m + C \ge 0$ on one state $(p, q)$. `D = d/dt` supplies an operator on $\mathbb{Q}[t]$; multipoint compactness supplies only a cross-orbit operator on $k$-tuples, leaving the anchor free without an arithmetic derivation substitute (effective `abc` or Baker bounds).

### 4.2 Pillar B Peel: Why Twisted Converse Automorphy Cannot Alone Cross $\operatorname{Re}(s) = 1/2$

- **Level 1 (Surface disparity):** Complete Dirichlet character twists modulo $q$ recover modular automorphy and entire continuation across $\mathbb{C}$ (Weil's converse theorem), yet neither untwisted Mellin positivity nor functional-equation symmetry excludes zeros in $\operatorname{Re}(s) > 1/2$.

- **Level 2 (Projection versus zero-location mechanism):** Character twisting acts linearly on coefficients $c_n$ via $\sum_\chi \bar{\chi}(r) \chi(n) = \varphi(q)\delta_{n \equiv r}$ (`weil_twisted_residue_projection`), recovering the Fricke involution. Zero-freeness in $\operatorname{Re}(s) > 1/2$ is a nonlinear root-localization constraint on the Mellin transform.

- **Level 3 (Symmetry preservation by off-line quartets):** Reflection $s \leftrightarrow 1 - s$ ($z \leftrightarrow -z$) and conjugation $\bar{s}$ preserve four-element orbits $\{\pm \sigma \pm i \gamma\}$. For $0 < \sigma < \gamma$, all coefficients and real-axis values of $Q_{\sigma, \gamma}(z)$ stay positive (`concrete_offline_witness_three_quarters_plus_i`).

- **Level 4 (Bare operator bedrock):** Real-axis positivity tests $P(u)$ ($u = (s - 1/2)^2$) only on $u \in [0, \infty)$, whereas critical-line confinement requires roots on $u \in (-\infty, 0]$ ($\Delta_u \ge 0$ in `quartet_spectral_discriminant_dichotomy`). Enforcing $\Delta_u \ge 0$ requires self-adjoint Frobenius eigenvalues or Euler-product Rankin-Selberg positivity.

## 5. Scope Boundary and Claim Classification

| Classification | Scope in This Package |
| :--- | :--- |
| Classical foundations formalised from scratch over `Std` | $2 \times 2$ and $3 \times 3$ rational polynomial Wronskians, function-field Liouville and Stepanov-Osgood Kummer bounds, $\mathbb{Z}[i]$ unique primary associates mod $(2+2i)$, $E_5$ local Euler reciprocity, and finite Dirichlet character orthogonality. |
| New formal connections and explicit falsifier theorems | Exact morphism from Kummer-Wronskian height budgets to `P124Triple` / `coerciveTrap` with equal-degree residual sharpening ($\delta_\infty = 1$ on $(1-t)y^3 = 1+t$); $\chi_5$-twisted $E_5$ primary CM split across 12 good primes with explicit falsification of naive untwisted primary traces at $p \in \{29, 41\}$; zero-axiom $\mathbb{Z}[\zeta_{12}]$ six-modulus Weil converse projection kernel; explicit `GaussRat` off-line quartet witness $s_0 = 3/4 + i$ and $\Delta_u$ discriminant dichotomy isolating the $\operatorname{Re}(s) > 1/2$ continuation barrier. |
| Unconditional open conjectures | **None claimed.** This work proves exact algebraic, function-field, finite-field CM, and finite cyclotomic theorems only. |

**Explicit Non-Claims:** Nothing in this package claims or implies an effective number-field Roth theorem, effective number-field Subspace theorem, effective Mordell/Faltings height bound over $\mathbb{Q}$, integer `abc` conjecture, analytic convergence of infinite $L$-series over $\mathbb{C}$, Generalised Riemann Hypothesis, or Birch and Swinnerton-Dyer conjecture for $E_5$ or general elliptic curves.

## 6. Dual Exact Verification Summary

1. **Lean 4.37.1 Kernel Replay:** `lean -o RothVojtaConverseMotivesEngine.olean RothVojtaConverseMotivesEngine.lean` (`RC=0`, `0` warnings, `54/54` `#print axioms` clean) and `LEAN_PATH="." leanchecker --fresh RothVojtaConverseMotivesEngine` (`RC=0`).

2. **Primary Verifier ([verify_roth_vojta_converse.py](verify_roth_vojta_converse.py)):** Dense tuple polynomials, coordinate-pair $\mathbb{Z}[i]$, square-table $\mathbb{F}_p$ counts on $E_5$ across 44 good primes $p \le 200$ (24 supersingular, 20 ordinary), 4-tuple $\mathbb{Z}[\zeta_{12}]$ orthogonality across 307 cells ($q \in \{3,4,5,7,8,12\}$), and 11/11 negative controls killed.

3. **Zero-Shared-Code Independent Oracle ([independent_oracle_roth_vojta.py](independent_oracle_roth_vojta.py)):** Sparse `{exp: Fraction}` dicts, recursive $k \times k$ minor determinants, $2 \times 2$ matrix $\mathbb{Z}[i]$, Legendre character sums for $\# E_5(\mathbb{F}_p)$, $4 \times 4$ companion matrices of $\Phi_{12}(X) = X^4 - X^2 + 1$, $2 \times 2$ matrix $\mathbb{Q}[i]$, and 11/11 negative controls killed.

4. **Three-Mode Byte Parity:** Both scripts emit byte-identical `578`-byte stdout (`SHA-256: be24917106f34b101cc2c31abd320d1f4837e57573dfd83938e3a965445a2834`, `RC=0`, empty `stderr`, zero `assert`, zero `float`/`complex`) under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
