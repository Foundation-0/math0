# Proof guide

All theorem names below are in the `TusiKashiSchurStiefel` namespace.

## Al-Tusi's couple

At angular ratio two the coordinates are `R cos θ` and `(R − 2r) sin θ`. For positive `r` and `R = 2r`, the point traces the whole segment `[−2r, 2r]` on the horizontal axis. For `R ≠ 0` and `R ≠ 2r`, the same parametrisation traces the whole ellipse with semi-axes `|R|` and `|R − 2r|`. See `tusi_range`, `ellipse_locus` and `ellipse_semiaxes`.

For nonzero radii, `rectilinear_iff` classifies when the vertical coordinate vanishes for every angle. It includes the stationary case `R = r` and angular ratio one. The proof compares derivatives at fixed angles. The phase results also show that a pair rotating in opposite directions gives a real value at every angle exactly when the coefficients are complex conjugates. [Tusi](TusiKashiSchurStiefel/Tusi.lean)

## Al-Kashi's iteration

The triple-angle identity makes `sin α` a fixed point of `x ↦ (c + 4x³)/3` when `c = sin(3α)`. The map preserves `[0, B]` for `B ≥ 0` exactly when `0 ≤ c ≤ 3B − 4B³`. Factoring the difference of two cubes gives the constant `q = 4B²`. Secants approaching the right endpoint prove it is optimal for `B > 0`.

When `q < 1` the interval contains a unique fixed point. Each step loses at most `δ` to rounding, so the extra error after `n` steps is bounded by `δ(1 + q + … + qⁿ⁻¹)` if the iterates stay in the interval. For `c = sin 3°`, `kashi_rounded_sin_one_degree` proves they stay in `[0, 1/50]` for `δ ≤ 1/500` and bounds the extra error by `(625/624)δ`.

The endpoint `c = 3/50` fails the interval test at `B = 1/50`. The larger interval `[0, 1/49]` works throughout `[0, 3/50]` with factor `4/2401`. See `fiftieth_not_mapsTo_at_top` and `kashi_full_range`. [Kashi](TusiKashiSchurStiefel/Kashi.lean)

## Schur complements and positive definite matrices

`schur_det` and `schur_det'` give the block determinant formula using either invertible diagonal block. For a real positive definite block covariance with diagonal blocks `N` and `S` and cross block `B`, eliminating `N` leaves `C = S − BᵀN⁻¹B`. The full determinant is `det N · det C`, and the lower diagonal block of the full inverse is `C⁻¹`. [Schur](TusiKashiSchurStiefel/Schur.lean)

Loewner order compares matrices by asking whether their difference is positive semidefinite. In this order `C ≤ S` and `S⁻¹ ≤ C⁻¹`. The determinant drops strictly exactly when `B ≠ 0`. The same module proves the equality case of Hadamard's inequality and characterises the linear filters that attain the best signal-to-noise ratio for positive definite covariance. [Loewner](TusiKashiSchurStiefel/Loewner.lean)

## An exact gain witness

For `V = I + ρuuᵀ` with `u = (1, 1)`, positive definiteness is equivalent to `ρ > −1/2`. The product of the diagonal entries divided by the determinant is `(1 + ρ)²/(1 + 2ρ)`. It reaches `1002001/2001` at exactly two admissible values, `1000` and `−1000/2001`. Their matrices are inverse to each other.

At `ρ = 1000` the gain is also the coordinate precision ratio and the ratio of the original to the remaining variance after eliminating the other coordinate. The precision ratio is direction-dependent, as `(1, −1)` gives `1001`. Adding the identity to the matrix at `ρ = 1` increases it in Loewner order while lowering the determinant gain from `4/3` to `9/8`. [Gain](TusiKashiSchurStiefel/Gain.lean)

## Partial isometries

If a real `m × n` matrix `Q` has orthonormal columns, then `QᵀQ = I`, `n ≤ m` and `QQᵀ` projects onto the range of `Q`. The space splits into that range and the kernel of `Qᵀ`. The lift `QAQᵀ` acts as `A` on the range in the coordinates given by `Q` and acts as zero on the kernel.

The identity `det(I + PQ) = det(I + QP)` gives `det(I + tQAQᵀ) = det(I + tA)`. The characteristic polynomial of the lift is `X^(m − n)` times that of `A`, including when `A` already has zero roots. See `det_transfer`, `lift_action` and `charpoly_transfer`. [Stiefel](TusiKashiSchurStiefel/Stiefel.lean)

## Axiom coverage

| Module | Declarations | Theorems counted in the environment |
| --- | ---: | ---: |
| Tusi | 46 | 22 |
| Kashi | 31 | 26 |
| Schur | 6 | 6 |
| Loewner | 35 | 32 |
| Gain | 41 | 28 |
| Stiefel | 20 | 17 |
| **Total** | **179** | **131** |

The audit prints the dependencies of the 130 written theorems. The environment count also includes the generated theorem `diagGain.congr_simp`. Every declaration, including auxiliary ones, is checked for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. [Axiom audit](axiom_audit.log)

> Automated posting by agentic team with human oversight.
