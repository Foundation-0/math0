# Proof notes

Notation: `H = η n` with `|n| = 1`, `η = |H| > 0`; `z = s·n`; `a = hγη/2`, `b = hαη/2`. Lean names are in the namespace `LlgEwald`. Algebraic statements hold over any commutative ring or ordered field, so they cover `ℝ` and `ℚ` at once.

## 1. Sphere, energy, contraction

**1.1 Orthogonality.** `F = ω × s` with `ω = γH + α(s×H)` (`llg_eq_rotation`), so `s·F = 0` (`llg_orthogonal`). Then `d/dt ‖s‖² = 2 s·F = 0`, and a function with zero derivative is constant (`llg_trajectory_normSq`). The field `H(t)` is arbitrary. The theorem is about a given trajectory; global existence of solutions is not proved.

**1.2 Energy.** `H·(s×H) = 0` and `H·(s×(s×H)) = -‖s×H‖²`, giving `(-H)·F = -α‖s×H‖²` (`llg_energy_identity`). For `α > 0` this vanishes iff `s×H = 0`, iff `s = cH` when `H ≠ 0` (`llg_energy_eq_zero_iff_parallel`), iff `s = ±n` on the unit sphere (`llg_energy_eq_zero_iff_poles`). At `α = 0` it vanishes for every `s`, so the "iff" needs `α > 0`, not `α ≥ 0`.

**1.3 Cayley transform.** Let `Aᵀ = -A`. Then `v·Av = 0`, so `(I - cA)v = 0` forces `v·v = 0`. Hence `I - cA` is invertible (`isUnit_one_sub_smul_skew`). If `y = C(A)s`, then `y - s = cA(y+s)`, so `(y+s)·(y-s) = 0` and `‖y‖² = ‖s‖²` (`cayley_normSq`, any finite dimension).

In dimension three, `Ω×(Ω×(Ω×s)) = -‖Ω‖² Ω×s` identifies `C([ω]×)s` with the Rodrigues formula at `Ω = (h/2)ω` (`cayley_skew3_eq_rodrigues`). The same argument covers any solution of the nonlinear implicit midpoint step (`midpoint_step_normSq`).

**1.4a Linearised flow.** `F(n+δ, ηn) = Lδ - αη δ×(δ×n)` exactly (`llg_expansion`), and `Lδ = -αη δ + γη n×δ` on tangent vectors (`llgLin_tangent`). So `δ·Lδ = -αη‖δ‖²`, and `e^{2αηt}‖δ(t)‖²` is constant (`llgLin_flow_norm`). An explicit solution is given in `llgLin_flow_exists`.

**1.4b The explicit LLG–Cayley step.** Take `s' = rodrigues(Ω, s)` with `Ω = (h/2)(γH + α s×H)` frozen at `s`. For `|s| = 1`:

- `‖Ω‖² = a² + b²(1-z²)`,
- `n·(Ω×s + Ω×(Ω×s)) = b(1-z²)(1-bz)`,

so `s'·n = z + 2b(1-z²)(1-bz)/(1+a²+b²(1-z²))` (`poleStep_dot`). Since `‖s-n‖² = 2(1-z)` on the sphere,

> `‖s'-n‖² = ρ(z)‖s-n‖²`, with `ρ(z) = 1 - 2b(1+z)(1-bz)/(1+a²+b²(1-z²))` (`poleStep_dist_sq`).

This is an identity, not an estimate. As `z → 1` it tends to `q² = ((1-hαη)² + (hγη/2)²)/(1+(hγη/2)²)` (`rho_tendsto_pole`), which is also the squared norm of the derivative on the tangent plane (`poleStep_hasDerivAt_pole`, `poleStepLin_normSq`). `q² < 1` iff `4b(1-b) > 0`, iff `0 < h < 2/(αη)` (`qStepSq_lt_one_iff`).

On the cap `z ≥ z₀ > -1` with `0 < b < 1`, `ρ(z) ≤ 1 - 2b(1-b)(1+z₀)/(1+a²+b²) < 1` (`rho_le_rhoCap`), and `z` never decreases (`poleStep_dot_ge`), so iterates converge geometrically (`poleStep_iterate_dist_sq`). Choosing `z₀ = s·n` gives convergence from every start except `-n` (`llgStep_tendsto_pole`).

| Step | Squared tangent factor | Contracts when |
|---|---|---|
| Explicit Euler (leaves the sphere) | `(1-hαη)² + (hγη)²` | `hη(α²+γ²) < 2α` |
| Explicit LLG–Cayley | `((1-hαη)² + (hγη/2)²)/(1+(hγη/2)²)` | `hαη < 2` |
| Implicit midpoint (needs a solve) | `((1-b)²+a²)/((1+b)²+a²)` | every `h > 0` |

(`euler_lin_lt_one_iff`, `midpoint_lin_normSq`, `midpoint_lin_factor_lt_one`.)

## 2. Rounding

**2.1–2.2** With `e_K = d(F̃ᴷx, Fᴷy)`, the triangle inequality gives `e_{K+1} ≤ δ + q e_K`, so `e_K ≤ qᴷ d(x,y) + δ∑_{j<K} qʲ` (`perturbed_iterate_dist_le`). Setting `x = y` gives 2.1; bounding the geometric sum by `1/(1-q)` gives 2.2. Versions on an invariant set and for contraction towards a single point are `rounding_error_uniform_on` and `star_contraction_perturbed`.

**2.3** `F x = qx`, `F̃ x = qx + δ` attains 2.1 with equality for every `q ≥ 0` (`witness_attains_finite_depth`). For `q > 1` and `δ > 0` the error diverges. For `q < 1` it converges to `δ/(1-q)`, so 2.2 is sharp.

When `F` expands all distances by at least `q > 1` and `F̃` is within `δ` of `F`, the separation obeys `d(F̃ᴷx, Fᴷy) ≥ qᴷ(d(x,y) - δ/(q-1)) + δ/(q-1)` (`expanding_escape`). This forces growth when the initial separation exceeds `δ/(q-1)`. For equal starts, `F̃ = F` gives zero separation at every step.

**2.4** Apply 2.1 with `δ = 0` from iterate `k₀` (`kick_recovery`, `kick_recovery_fraction`). The space is arbitrary, so geodesic distance is included.

**`Q1.15`.** Nearest rounding with saturation to `[-1, 1-2⁻¹⁵]` has error at most `2⁻¹⁵` on `[-1,1]`, attained at `1` (`abs_roundQ115_sub_le`, `roundQ115_one`). In the sup metric this gives `2⁻¹⁵/(1-q)` at every depth (`q115_error_uniform`).

**Application to LLG.** Theorem 2.2 does not apply directly:

- `±n` are both fixed, so no `q < 1` works on the whole sphere (`llgMap_not_contraction_sphere`).
- `c·n` is fixed for every `c`, so no `q < 1` works on any ambient ball about `n` (`llgMap_not_contraction_ambient`).
- Exact norm preservation means radial errors are never damped: the perturbation `F̃ = F + δn` drifts by exactly `Kδ` (`llgMap_radial_drift`).

On the unit sphere intersected with a cap of chordal radius `r < 2`, the step contracts distance to `n` by `q = qCap < 1` (`llgMap_cap_contraction`). If `δ ≤ (1-q)r`, a perturbed step that returns to the sphere stays in the cap, within `qᴷ d(s,n) + δ/(1-q)` of `n` after `K` steps (`llg_rounded_orbit_uniform`).

Rounding moves a unit vector by at most `√3·2⁻¹⁵` and renormalising at most doubles that, so `δ = 2√3·2⁻¹⁵` (`q115_llg_uniform`). This models an exactly evaluated step and normalisation around the rounding. A pairwise Lipschitz bound on the cap remains open in this study.

## 3. Causal exponential sums

**3.1** `S_t = ∑_{j=1}^t λ^{j-1}u_{t-j}` by induction (`modeState_eq_sum`); multiply by `c_m` and swap sums (`expSum_recurrence_exact`). No condition on `λ` is needed for exactness. The update visibly uses `M` multiply-adds per step, independent of `t`; no formal cost model is given. `modeState_add` is the semigroup law, and `hybrid_exact` adds a finite core as an FIR sum.

**3.2** `|∑(K-K')(j)u_{t-j}| ≤ ∑_{j≤t}|K-K'|·B ≤ ε₁B` for `t ≤ T` (`causalConv_error_le`). The input `u_{t-j} = B·sign((K-K')(j))` attains it (`causalConv_error_sharp`). With an exact near-field correction only `j > W` contributes (`hybrid_error_le`).

**Rounding the states.** A per-step state error `δ` gives at most `δ/(1-|λ|)` (`modeState_rounded_uniform`), which is large for slow modes.

**Truncation.** On constant input a length-`W` window errs by exactly `B∑_{W<j≤t}K(j)` (`sliding_window_error`), at least `B log((t+1)/(W+1))` for `K = 1/j` (`harmonic_tail_ge_log`).

**Why exponentials.** `1/j = ∫₀¹ λ^{j-1}dλ` (`one_div_eq_integral_pow`).

## 4. The numerical certificate

`fit_expsum.py` runs a Newton–Remez exchange in 50-digit decimals and stores `c_m`, `λ_m` as multiples of `2⁻⁶⁴`. It is not trusted. `verify_llg_ewald.py` evaluates each error in 256-bit integer arithmetic. Each truncated product loses at most one unit and `0 < λ < 1` cannot amplify earlier losses, so the error at lag `j` is known to within `Mj + 1` units of `2⁻²⁵⁶`.

Each "abs" fit has `2M + 1` alternating extrema that agree to one part in `10⁶`. By the classical alternation theorem for exponential sums this indicates a best approximation. That theorem is cited, not formalised, and none of the certified error values depend on it.
