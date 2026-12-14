# Positive-Kernel Moment Cones, Schur-Complement Inertia Transfer, and Signed-Cone Dual Obstructions

Three positivity walls — trace-free degeneracy of harmonic Schur-complement operators built from unsigned pair-sum Gramians $Q = M^\top M$, failure of $q$-fold inverse-shortening lifts inside orthogonal Krawtchouk moment cones $K^\top D K = q^n D$, and near-origin sign reversal of spherical extrinsic-curvature traces across dimension $d = s + 2$ — share a recurring **structural analogy** (interpretation, not a single quantified abstract cone model): in each case, positivity persists across a family until a signed boundary pairing evaluates negatively against a nonnegative dual witness. Here we formalise both standalone abstract signed-cone / Schur-eigenmode lemmas (§1) and the three domain theorems with exact rational witnesses (§2) in Lean `4.36.0`'s bare `Init` kernel (`packages: []`, `warningAsError = true`, `102/102` public theorems and `112/112` total user theorems at **literal `[]` axioms**, verified cold via `leanchecker --fresh`); `master_positive_kernel_obstruction_cone_theorem` packages the three proved domain statements as a conjunction rather than quantifying over a single common cone model.

**Novelty: N0** (no priority claim).

## 1. Abstract Signed-Cone Dual Obstruction and Schur-Complement Inertia Transfer

Over the constructive ordered integral domain `Z`, pairing any two nonnegative vectors $y, z \in \mathbb{Z}_{\ge 0}^m$ yields $\langle y, z \rangle \ge 0$ (`dotListZ_nonneg_of_allNonneg`), so any nonnegative dual witness $y \ge 0$ with $\langle y, z \rangle < 0$ strictly obstructs cone membership $z \in \mathbb{Z}_{\ge 0}^m$ (`abstract_signed_cone_dual_obstruction`, `abstract_coordinate_negative_cone_obstruction`). In dual moment cones $K u \ge 0$, any multiplier $a \ge 0$ ($a_0 > 0$) whose transform $f = K^\top a$ is nonpositive on $\mathrm{supp}(u) \setminus \{0\}$ bounds total mass by $a_0 \sum_i u_i \le f_0 u_0$ (`abstract_moment_cone_weak_duality`), and structurally excluding an index $u_* = 0$ removes the sign constraint on $f_*$ (`abstract_punctured_support_sign_freedom`).

For a quadratic Gram operator $Q = M^\top M \succeq 0$ coupled in series with a positive scalar regulator $\gamma I$ ($k_1, \gamma > 0$) through $E(x, y) = k_1 \|M y\|_2^2 + \gamma \|x - y\|_2^2$, completing the square along any eigenmode $\mu \ge 0$ yields the exact cleared Schur sum-of-squares identity (`abstract_schur_eigenmode_sos_identity`):

$$(k_1 \mu + \gamma)\bigl(k_1 \mu \eta^2 + \gamma(c - \eta)^2\bigr) = k_1 \gamma \mu c^2 + \bigl((k_1 \mu + \gamma)\eta - \gamma c\bigr)^2.$$

Relaxing $y$ transfers strict positivity and kernel inertia identically (`abstract_schur_kernel_inertia_transfer`, `abstract_schur_resolvent_monotonicity`):

$$\min_y E(x, y) = 0 \iff M x = 0 \quad (\text{attained uniquely at } y = x), \qquad \text{equivalently } E(x, y) = 0 \iff \bigl(y = x \;\land\; M x = 0\bigr),$$

$$\mu_1 < \mu_2 \implies \frac{k_1 \gamma \mu_1}{k_1 \mu_1 + \gamma} < \frac{k_1 \gamma \mu_2}{k_1 \mu_2 + \gamma}.$$

## 2. Three Sharp Breakdown Walls as Signed-Cone Dual Obstructions

1. **Unsigned Pair-Sum Incidence Gram Cone ($Q = M^\top M$ on $\mathbf{1}^\perp$):** For $x^\top Q x = \sum_{(u, v) \in E} (x_u + x_v)^2 \ge 0$ (`pair_sum_gram_nonneg`, `pair_sum_gram_eq_zero_iff`), kernel membership requires anticommutation $x_v = -x_u$ across every pair (`walk_alternating_parity_law`). Any odd closed cycle of length $2m + 1$ telescopes to $x_{v_0} = -x_{v_0} \implies 2 x_{v_0} = 0 \implies x_{v_0} = 0$ (`odd_cycle_annihilates_pair_sum_kernel`), keeping $Q(k_1 Q + \gamma I)^{-1}$ strictly positive definite (`C_3`, `C_5`, Petersen). Conversely, a balanced bipartition ($|L| = |R|$) admits a nonzero trace-free $\pm 1$ kernel mode collapsing positivity on $\mathbf{1}^\perp$ (`C_4`, $Q_3$), whereas an unbalanced single-component bipartition (`K_{1, 3}`, kernel trace $-2 \neq 0$) couples its unique zero mode outside $\mathbf{1}^\perp$ (`pair_sum_gram_bipartite_vs_odd_cycle_certificates`).
2. **Orthogonal Krawtchouk Moment Cone ($K^\top D K = q^n D$ and Step-3 Top-Coordinate Wall):** Generated structurally in pure `Init` via $(1 - T)^w (1 + (q - 1)T)^{n - w}$ (`krawtchouk_weighted_orthogonality_q3_q7_certificates`), inverse-shortening lifts $u_w^{(n+1)} = \frac{n + 1}{n + 1 - w} u_w^{(n)}$ ($w \le n$) and $u_{n+1}^{(n+1)} = q \sum_{w=0}^n u_w^{(n)} - \sum_{w=0}^n u_w^{(n+1)}$ conserve $q$-fold mass and remain inside $\mathbb{Q}_{\ge 0}^{n+2}$ **if and only if** $u_{n+1}^{(n+1)} \ge 0$ (`abstract_inverse_shortening_lift_sum_and_cone_iff`). Starting from the extremal $(53, 7, 39)$ ray of mass $18155728136 / 277$, the lift stays strictly inside the cone at $n = 54$ ($u_{54}^{(54)} = 17283968 / 21329 > 0$) and $n = 55$ ($u_{55}^{(55)} = 96820872837 / 15512 > 0$, $49\times$ growth), then hits a sharp dual obstruction under $y = e_{56}$ at $n = 56$ (`krawtchouk_53_to_56_signed_cone_obstruction_certificate`):
   $$277 \, u_{56}^{(56)} = -20422967058 < 0,$$
   forcing the $n = 56$ cone optimum strictly below $7 \cdot \mu(55)$ (`6688465500717 / 505 < 7 * 889630678664 / 277`).
3. **Barycentric Two-Channel Curvature Cone ($\tau_{d, s}(\rho) = (s + 2 - d)(4 - \rho) + d \rho$ on $\rho \in (0, 4]$):** Homogeneous rearrangement transforms $4(s + 1 - d) - ((s + 2)\rho - 4) + 2 d \rho$ into the two-channel barycentric combination $(s + 2 - d)(4 - \rho) + d \rho$ (`barycentric_two_channel_trace_identity`). Because $4 - \rho \ge 0$ and $d \rho > 0$ on $(0, 4]$, $\tau_{d, s}(\rho) > 0$ holds universally whenever $d \le s + 2$ (`barycentric_cone_strict_pos_below_threshold`). Once $d \ge s + 3$, the first channel turns negative ($\alpha = s + 2 - d < 0$) and crosses zero at $\rho_* = \frac{4(d - s - 2)}{2d - s - 2} \in (0, 4)$, reversing cone positivity across $0 < \rho < \rho_*$ (`barycentric_cone_critical_zero_and_reversal_above_threshold`), certified on rational unit-sphere vectors in $S^4(\mathbb{Q})$ at $(d, s) = (4, 1)$ ($\rho_* = 4/5$) with traces $-2 < 0$ at $(4/5, 3/5, 0, 0, 0)$, $0$ at $(3/5, 4/5, 0, 0, 0)$, and $+6 > 0$ at $(0, 1, 0, 0, 0)$ (`s4q_unit_sphere_curvature_reversal_certificate`, `master_positive_kernel_obstruction_cone_theorem`).

## 3. Structural Analogy Across the Three Positivity Walls

The cross-domain parallel below is an interpretive synthesis linking the three separately proved domain theorems (the formal master theorem is their conjunction, not a single meta-theorem quantifying over all three models):

1. **Surface transitions:** Trace-free quadratic rigidity vanishes on bipartite graphs, $q^s$ moment growth breaks after $s = 2$ steps at $n = 56$, and spherical trace positivity fails at $d = 4$ for $s = 1$.
2. **Structural decomposition:** Each system is governed by a competition or lift across nonnegative basis channels: pair sums $(x_u + x_v)^2$ modulo $\mathbf{1}^\perp$, lifted low-degree weights $\frac{n+1}{n+1-w} u_w$ against total $q$-scaled mass, and boundary chord slack $(4 - \rho)$ against radial curvature $\rho$.
3. **Convex-cone geometry:** Global positivity requires the generator coefficients in an extremal positive basis ($M x$, orthant coordinates $u_w$, or interval endpoints $\rho \to 0^+$ vs $\rho = 4$) to remain simultaneously nonnegative.
4. **Shared dual pattern:** Extrapolating positivity across graph topologies, length extensions $n \to n + 1$, or ambient dimensions $d \to d + 1$ breaks down at the threshold where an extremal dual functional ($\pm 1$ parity mode, top-coordinate functional $e_{n+1}$, or $\rho \to 0^+$ endpoint limit $4(s + 2 - d)$) evaluates $\le 0$.

## 4. Explicit Falsifiers

- **Falsifier 1 (Schur-Gram inertia):** Any finite pair system with an odd cycle in every connected component and $k_1, \gamma > 0$ whose Schur operator $k_1 \gamma Q(k_1 Q + \gamma I)^{-1}$ admits a nonzero kernel vector, or any balanced bipartite component failing to vanish on $\mathbf{1}^\perp$.
- **Falsifier 2 (Orthogonal Krawtchouk lift):** Any vector $u \in \mathbb{Q}_{\ge 0}^{57}$ with nonnegative $(56, 7)$-Krawtchouk moments, $u_0 = 1$, and $u_1 = \dots = u_{38} = 0$ achieving $\sum_{w=0}^{56} u_w \ge 7 \cdot \frac{889630678664}{277}$.
- **Falsifier 3 (Barycentric dimension threshold):** Any integers $1 \le d \le s + 2$ and rational $\rho \in (0, 4]$ with $(s + 2 - d)(4 - \rho) + d \rho \le 0$, or any $d \ge s + 3$ and $0 < \rho < \frac{4(d - s - 2)}{2d - s - 2}$ with $(s + 2 - d)(4 - \rho) + d \rho \ge 0$.

## 5. Reproduction

```bash
cd studies/positive-kernel-obstruction-cone-lean
chmod +x reproduce.sh
./reproduce.sh
```
