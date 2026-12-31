# Spherical LLG contraction, rounding stability, and causal exponential-sum convolution

This study uses Lean 4 with Mathlib to prove when a step for the Landau–Lifshitz–Gilbert (LLG) equation contracts toward a pole, how rounding affects repeated steps, and when a causal convolution can be computed with a fixed number of states. An exact arithmetic oracle checks examples and fit certificates.

The mathematics is classical or elementary. The nonlinear contraction identity for the explicit step was derived for this study. Its place in the literature is unverified. Human review of the proofs, code and text is pending.

Proof sketches and the map from claims to theorem names are in [PROOFS.md](PROOFS.md).

## Main results

`H = η n`, `|n| = 1`, `η = |H|`, `z = s·n`, `a = hγη/2`, `b = hαη/2`.

| Result | Lean theorem |
|---|---|
| `s · F(s,H) = 0`; `‖s(t)‖` constant for any time-dependent field | `llg_orthogonal`, `llg_trajectory_normSq` |
| `(-H) · F = -α‖s×H‖² ≤ 0`; for `α > 0`, zero iff `s ∥ H` | `llg_energy_identity`, `llg_energy_eq_zero_iff_parallel` |
| `‖C(A)s‖ = ‖s‖` for every skew `A`, any dimension; Rodrigues form over `ℝ` and `ℚ` | `cayley_normSq`, `rodrigues_normSq_real`, `rodrigues_normSq_rat` |
| Linearised flow: `‖δ(t)‖ = e^{-αηt}‖δ(0)‖` exactly | `llgLin_flow_norm` |
| Cayley step: `‖s'-n‖² = ρ(z)‖s-n‖²` on the whole sphere, `ρ = 1 - 2b(1+z)(1-bz)/(1+a²+b²(1-z²))` | `poleStep_dist_sq` |
| Local factor `q² = ((1-hαη)² + (hγη/2)²)/(1+(hγη/2)²)`; `q < 1` iff `0 < h < 2/(αη)`, for every `γ` | `rho_tendsto_pole`, `qStepSq_lt_one_iff` |
| In that window every start except `-n` converges to `n` | `llgStep_tendsto_pole` |
| Rounded orbit within `δ∑_{j<K} qʲ`, and within `δ/(1-q)` for `q < 1` | `rounding_error_finite_depth`, `rounding_error_uniform` |
| For `q > 1` the bound is attained and diverges | `expanding_witness`, `expanding_witness_diverges` |
| Kick residual at most `q^Δk` | `kick_recovery_fraction` |
| `M` recurrent states equal the exponential-kernel convolution, any commutative ring | `expSum_recurrence_exact`, `hybrid_exact` |
| Output error at most `ε₁B`, and this is attained | `causalConv_error_le`, `causalConv_error_sharp` |

## Scope of the bounds

Both poles are fixed, so the Cayley step fails to contract distances on the whole sphere. Its radial direction is neutral, and a biased `δ`-error can drift by exactly `Kδ` (`llgMap_radial_drift`). In the oracle's switching-field example, truncation without renormalisation loses about 17% of squared norm by step 4096.

On a spherical cap, the step contracts distance to the aligned pole. Rounding followed by renormalisation gives an error term bounded by `δ/(1-q)` at every depth, provided `δ ≤ (1-q)r` for cap radius `r` (`llg_rounded_orbit_uniform`, `q115_llg_uniform`). An affine example shows this bound is optimal for the general rounding theorem (`contracting_witness_tendsto`).

For maps that expand all distances by at least `q > 1`, separation grows once it exceeds `δ/(q-1)` under any perturbation of size at most `δ` (`expanding_escape`).

The fit certificates bound the errors on `1 ≤ j ≤ 4096`. The search supplies the parameters, and the oracle checks the errors independently.

## Exponential-sum fits

Certified errors against `K(j)` on `1 ≤ j ≤ 4096`. "abs" minimises the maximum error, "rel" the maximum relative error. The window column is truncation at `W = 2M` taps, the same number of stored parameters.

| `K(j)` | `M` | `ℓ∞` (abs) | `ℓ¹` (abs) | `ℓ¹` (rel) | `ℓ∞` window | `ℓ¹` window |
|---|---|---|---|---|---|---|
| `1/j` | 4 | 1.24e-03 | 2.36e+00 | 7.13e-01 | 0.111 | 6.18 |
| `1/j` | 8 | 1.95e-05 | 4.91e-02 | 1.40e-02 | 0.059 | 5.51 |
| `1/j` | 12 | 1.92e-07 | 4.99e-04 | 1.71e-04 | 0.040 | 5.12 |
| `j^{-1/2}` | 4 | 5.22e-03 | 1.26e+01 | 3.54e+00 | 0.333 | 122.18 |
| `j^{-1/2}` | 8 | 5.80e-05 | 1.50e-01 | 4.76e-02 | 0.243 | 119.88 |
| `j^{-1/2}` | 12 | 5.01e-07 | 1.30e-03 | 4.68e-04 | 0.200 | 118.11 |

With an exact 32-tap core and the tail fitted on `32 < j ≤ 4096`, `M = 12` reaches `ℓ¹` error 4.65e-07 for `1/j` and 1.73e-06 for `j^{-1/2}`. A plain window would have to keep every one of the 4096 lags to match.

Storing `λ` itself in `Q1.15` destroys the `M = 12` fits (`ℓ¹` becomes 0.030 and 2.1), because the slowest modes have `1-λ` near `10⁻⁴`. Full output: [oracle_output.txt](oracle_output.txt).

## Files

| File | Contents |
|---|---|
| `LlgEwald/Sphere.lean`, `Dynamics.lean`, `CayleyStep.lean` | Family 1 |
| `LlgEwald/Rounding.lean`, `LlgRounding.lean` | Family 2, and its application to LLG |
| `LlgEwald/ExpSum.lean` | Family 3 |
| `VerifyAxioms.lean`, `axiom_audit.txt` | `#print axioms` for all 118 theorems, plus a gate over every declaration |
| `verify_llg_ewald.py`, `oracle_output.txt` | Exact oracle (standard library, no floats) and its output |
| `fit_expsum.py`, `expsum_fits.json` | Fit generator (untrusted) and the dyadic parameters |

## Reproducing

Lean `v4.33.1` and Mathlib `v4.33.1`, the same pins as math0's `lean/`.

```bash
lake exe cache get          # Mathlib binaries, first time only
./verify_all.sh             # build, axiom audit, kernel replay, oracle in 3 modes, hygiene, checksums
./verify_all.sh --refit     # also regenerate the fits and compare byte for byte
```
