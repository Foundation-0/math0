# Obstruction analysis: breaking the three-puncture wall, decoupling `FormBounds.threshold`, and the `Q_syz = 1` boundary

Three separate barriers govern how tightly an explicit rational `abc` inequality can be pushed on top of stock, unmodified [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`6b1a33c`) and how sharply it couples into Diophantine families via Belyi-type syzygies. Separating the analytic barriers from the packaging artifacts explains why the slope drops strictly below `7.5` (`11799/1600 = 7.374375`), why `E(42)` falls from `415` to `390` (against `593` upstream), and where the remaining ceilings genuinely sit.

## 1. Why one-variable three-puncture bounds stall above `7.55` — and how two-variable projective homogenization breaks through

In the one-variable affine auxiliary-polynomial setup on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$, a single polynomial $P(t)$ of weighted degree at most $M$ carries pole conditions at the three punctures $0$, $1$, and $\infty$ (after deduplicating the fourth series via $t \mapsto -t$, as in the `12233/1600 = 7.645625` bound). Under an exponential Gibbs weight $p_\alpha \propto e^{-\beta w(\alpha)}$ with $B = 1/\beta$, the expected support size minus the three puncture costs behaves like a one-variable log-sum-exp functional whose linear-tail ceiling is `7.644214` and whose exact nonlinear one-variable Gumbel ceiling is `7.552559`. No tuning of the one-variable truncation parameter $L/B$ or degree $M/B$ can cross `7.5` while all three puncture families share a single affine coordinate $t$, because every monomial $t^j$ pays full weight at $t = 0$ and at $t = \infty$ simultaneously while only offering one degree of freedom per weight shell.

Passing to a two-variable homogeneous auxiliary polynomial $P(X, Y)$ of weighted total degree $M$ on $\mathbb{P}^1$ changes the geometry of the constraint count. Under the $S_3$-symmetric projective transforms $(X, Y) \mapsto (X, Y)$, $(X - Y, Y)$, and $(Y, X)$, the three punctures $\{0, 1, \infty\}$ enter identically as pole orders on homogeneous coordinates, while the product Gibbs measure on pairs $(u_0, u_1)$ gains an explicit two-coordinate surplus:

- **Trimmed two-coordinate support:** counting pairs with $u_0 + u_1 \le M$ against two independent cutoffs $L$ gives a direct base budget $M - 2L$ plus an explicit cross-excess term $\mathbb{E}[\max(0, (u_0 - L) + (u_1 - L) - (M - 2L))]$ (Block 5, bounded below by $(2 \cdot 607/20000 + 997/100000)B$) and a low-weight complement saving $\mathbb{E}[\min(u_0, L) + \min(u_1, L) - \dots]$ (Block 6, bounded below by $(1543/100000)B$).
- **Exact six-block rational certificate (`DiscreteGumbelProjective.lean`):** setting $D = 3200\ell + 6900$, $M = 2D + 11799$, $L = 3200\ell + 7800$ (so $M - 2L = 9999$) and $B = 3200A$, the total constraint cost across higher-weight deficit, three identical projective puncture costs, and two boundary-excess terms satisfies

$$\text{LHS} = \left(\frac{185985}{100000} + 3 \cdot \frac{28011}{100000} + 2 \cdot \frac{1019}{4000}\right) B = \frac{40121}{12500} B = \frac{1283872}{400000} B,$$

whereas the available projective support budget satisfies

$$\text{RHS} = \left(\frac{9999}{3200} + 2 \cdot \frac{607}{20000} + \frac{997}{100000} + \frac{1543}{100000}\right) B = \frac{256863}{80000} B = \frac{1284315}{400000} B,$$

leaving a strict positive margin of $\frac{443}{400000} B = \frac{443}{125} A = +3.544 A > 0$ at exact rational slope

$$\frac{M - 2D}{1600} = \frac{11799}{1600} = 7.374375 < \frac{59}{8} < \frac{37}{5} < \frac{15}{2} < \frac{12233}{1600}.$$

In the projective engine, the dehomogenization lemma (`dehomogenize_ne_zero`, `aeval_dehomogenize`) plus Teichmüller Vandermonde extraction (`vandermonde_homogeneous_component`, `ratio_le_one_of_homogeneous_eliminant`) collapses the two-variable homogeneous eliminant back to the single rational point $X/Y \in \mathbb{Q} \setminus \{0, 1\}$ with no extra loss in the slope.

## 2. The stock `FormBounds.threshold` $O(m^2)$ wall and how the direct `ℚ`-projective atlas peels it

A second barrier controls the finite-index tower cutoffs $E(n)$ (such as $E(42)$ for Fermat–Catalan or $E(11)$ for Beal). Upstream `lsernau/abc-lean` feeds its auxiliary polynomial through the general `WittVanishing.hasVanishing_of_smallInterpolants` wrapper and its `DigitHeight.HeightScales` chain. We formalize the exact structural separation on stock upstream `DigitHeight.HeightScales` in `Sub74ProjectiveAbc.threshold_quadratic_m_wall`:

- `DigitHeight.HeightScales` alone already imposes $\log S.J \ge 2^{21} n \log(1000 n)$ ($\Omega(n \log n)$ in the Witt depth $n = m + 1$).
- Combining the stock scale-chain hypotheses of `WittVanishing.hasVanishing_of_smallInterpolants` ($k^{160 (s + 3)^2 a n} \le e$, $k^3 e \le S.W$, $S.L^{2^{21} n} \le S.J$) with `eliminationDegree (r_v * n) N ≤ k` algebraically forces

$$\log S.J \;\ge\; 2^{16}\bigl(3 + 160 (s + 3)^2 a n\bigr)(r_v n + 2)\,\log(r_v n N + 2),$$

which grows quadratically ($\Omega(n^2 \log(n N))$) in the Witt depth $n = m + 1$. Informally (this is prose, not a formalized theorem), if the stock `hasVanishing_of_smallInterpolants` scale chain is taken as given, the outer tower slope cannot drop below $2$ per bit of $\ell = \log_2 m$ without replacing the core `OneDenominator` / `JetElimination` exponent coupling itself.

Bypassing the generic wrapper without modifying a single upstream file requires building a direct `ℚ`-projective atlas (`projAtlas`) that calls stock `Atlas.affineAbsLogHeight_lt` directly:

- Each local chart (`projChartFamily_clearsPoles`, `projAtlas_local_chart`) uses the cleared pullback of the homogeneous projective polynomial with `μ 0 = X * Y⁻¹` and Teichmüller shifts, giving a decoupled atlas width of `15 * r + 13` (`projAtlas_width`), independent of $m = 2^\ell$ (in contrast with the quadratic $m^2$ coupling; see `threshold_decoupling_separation`).
- Because `r` is decoupled from $m = 2^\ell$, the parameter optimization (`projective_abc_of_params`, `projective_abc_of_Bexp`) chooses `r` independently of `l` at each index $n$, dropping `E(42)` from `415` (three-puncture wall) and `593` (upstream) down to `390`, `E(41)` from `408` / `581` to `383`, `E(15)` from `269` to `187`, `E(11)` from `221` to `157`, `E(5)` from `149` to `110`, `E(3)` from `125` to `94`, `E(1)` from `101` to `77`, and `E(0)` from `89` to `68`.

### What still limits further drops in $E(n)$ on stock `Atlas.affineAbsLogHeight_lt`

Decoupling the atlas width removes the wrapper overhead (`15 r + 13` instead of coupling `r` with `m`), leaving the intrinsic quadratic $\Omega(n^2 \log(n N))$ lower bound that follows *conditionally* from the stock `WittVanishing.hasVanishing_of_smallInterpolants` scale-chain hypotheses (`threshold_quadratic_m_wall` takes them as premises; it does not prove stock forces them). Dropping $E(42)$ below $300$ while keeping the proof strictly on top of unmodified `lsernau/abc-lean@6b1a33c` is, heuristically, obstructed by that $O(m^2)$ inner-exponent wall unless the core `OneDenominator` / `JetElimination` engine itself is rewritten.

## 3. Sharpness boundary at $Q_{\mathrm{syz}} = 1$ for Belyi–Syzygy fusion

For a three-fibre Belyi-type cover of degree $d$ on a curve of genus $g_X$ with outside ramification $R_{\mathrm{out}}$ and marked-factor savings $s$, Riemann–Hurwitz gives $w + s + 2g_X = d + 2 + R_{\mathrm{out}}$, so the syzygy quality ratio $Q_{\mathrm{syz}} = d / w$ satisfies

$$Q_{\mathrm{syz}} > 1 \iff s + 2g_X > 2 + R_{\mathrm{out}}$$

(`BelyiSyzygyCert.Q_syz_gt_one_iff`). Whenever $Q_{\mathrm{syz}} > 1$, the canonical index $n = \lfloor w / (d - w) \rfloor$ satisfies $1 + 1/(n + 1) < d/w$, and substituting our `11799/1600` (inheriting the upstream engine's validity) (or sharp point $E(n)$) bound eliminates the external `abc` hypothesis completely (`master_belyi_syzygy_abc_cutoff`, `master_belyi_syzygy_L_le`).

Conversely, `belyi_syzygy_sharpness_at_boundary` (and `belyi_syzygy_sharpness_wall_init`) establishes an exact negative control at $Q_{\mathrm{syz}} \le 1$: whenever $s + 2g_X \le 2 + R_{\mathrm{out}}$, we have $d \le w$, and for *every* slope $\lambda \ge 1$, *every* additive constant $E \ge 0$, and *every* scale $L \ge 0$, the exact realization $(h, \rho) = (dL, wL)$ satisfies $h \le \lambda \rho + E$. Therefore no improvement to the explicit `abc` constant — not even the full conjectural `abc` bound for every $\varepsilon > 0$ — can bound the scale $L$ on the boundary $Q_{\mathrm{syz}} = 1$, which is the regime of the exponent triples Beal $(3,3,3)$, Fermat–Catalan $(2,3,6)$ and $(2,4,4)$ and the exponents $\beta = 1/2$, $\theta = 1/2$. Note that `boundary_witnesses_Q_eq_one` only proves four rational-sum identities and one cert with $(d,w,s,g_X,R_{\mathrm{out}}) = (2,2,2,0,0)$; no cert is constructed for those families.
