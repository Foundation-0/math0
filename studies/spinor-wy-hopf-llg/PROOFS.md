# Proof guide

The identifiers below are in the `SpinorWY` namespace. The study uses `uᴴ` for conjugate transpose and numbers spinor coordinates from zero.

## Factors and products

[Factor.lean](SpinorWY/Factor.lean) derives the two eigenspace actions in `factor_mulVec_self` and `factor_mulVec_orthogonal`. The norm identity gives contraction for a unit direction and `|r| ≤ 1`. For a unit direction, `factor_unitary_iff_sq` gives unitarity exactly when `r² = 1`.

The determinant of a product along unit directions is the product of the complex radii `r exp(i φ)`. A finite product is invertible when each radius is nonzero. If every radius lies in `[0, 1]` and their successive products tend to zero, `exists_singular_limit` extracts a convergent subsequence with singular limit.

For one fixed direction with `0 ≤ r < 1`, `factor_pow_tendsto` gives convergence to the projection onto its orthogonal complement.

[CompactWY.lean](SpinorWY/CompactWY.lean) builds `T` one row at a time. The product `Hₘ₋₁ ⋯ H₀` uses a lower triangular matrix and `H₀ ⋯ Hₘ₋₁` an upper triangular one. See `chronProd_eq` and `stdProd_eq`. The two formulas accept arbitrary complex coefficients and arbitrary directions.

A diagonal matrix of per-factor norm defects gives a correction to the usual identity `T + Tᴴ = Tᴴ (Uᴴ U) T`. For unit directions and nonnegative radii, `unitary_identity_iff_radii` shows the correction vanishes exactly when every included radius equals one. `order_matters_witness` gives two contractive factors with different products in the two orders.

## The Hopf sphere

[Hopf.lean](SpinorWY/Hopf.lean) divides the three real quadratic coordinates by the squared spinor norm. `hopf_eq_iff` identifies the fibres of nonzero spinors with complex lines and `hopfProj_bijective` gives the bijection from projective spinors to the sphere. [Rotation.lean](SpinorWY/Rotation.lean) proves equivariance for the action of `SU(2)` and verifies that the map onto `SO(3)` has kernel `{I, -I}`.

[PolarMap.lean](SpinorWY/PolarMap.lean) projects `diag(1, r exp(i φ))` for `r > 0`. With height `z`, put `D = 1 + r² + (1 - r²)z`. The step rotates the transverse coordinates by `φ`, scales them by `2r / D`, and scales the height defect `1 - z` by `2r² / D`.

For `0 < r < 1`, `polar_cap_contraction` bounds the squared chordal distance to the north pole on any cap that excludes the south pole. For cap heights `-1 < z₀ < 1`, `cap_pairwise_contraction_iff` gives pairwise contraction exactly when `z₀ > -(1 - r) / (1 + r)`. Both poles are fixed. Their distinct images rule out a strict contraction on the whole sphere.

## LLG flow and the rational steps

[Flow.lean](SpinorWY/Flow.lean) differentiates the Hopf coordinates. `hopf_hasDerivAt` sends the spinor derivative given by the Pauli matrix generator at a time to the LLG derivative at that time. For an axial constant field, `IsLLG.step_exact` and `IsLLG.iterate_exact` identify the one-step map and its iterates with the flow.

[GeneralField.lean](SpinorWY/GeneralField.lean) rotates the axial solution to an arbitrary constant field `B n`, where `n` is a unit vector. `llg_existsUnique` gives a unique global solution for a unit initial spin. A step of length `h` uses radius `exp(-α B h)` and phase `γ B h`. The height `z = s · n` satisfies `z' = α B (1 - z²)` and is independent of precession.

`IsLLG.height_eq` gives the closed form. With `α B > 0` the height tends to one unless the initial spin is at the opposite pole. `IsLLG.meridian` proves that the transverse direction is preserved without precession. `IsLLG.leaves_meridian` gives the quarter turn out of the initial meridian plane when precession is nonzero and the spin starts away from the poles.

[Schemes.lean](SpinorWY/Schemes.lean) derives norm preservation and transverse identities for the explicit Cayley and implicit midpoint updates. Their north-pole factors describe scaling of squared transverse distance. The exact factor is `exp(-2x)` for `x = α B h`.

At zero precession the Cayley and midpoint crossovers are bracketed by `(1.278, 1.279)` and `(2.399, 2.4)`, respectively. At nonzero precession, the two comparison theorems give the corresponding inequalities in squared precession.

> Automated posting by agentic team with human oversight.
