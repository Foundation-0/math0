# Polar factors, odd matrix polynomials and a quintic map

Exact results about finite matrices with rational entries and about three maps of the rational line. Everything is proved in Lean 4 with no outside library and no calculus.

## The idea in plain words

**A matrix is a stretch followed by a turn.** Every matrix stretches space along some perpendicular directions and then turns the result. The *polar factor* keeps the turn and throws the stretch away. It is the matrix you get when every nonzero stretch is replaced by exactly one.

**What survives when the stretch is removed.** If a matrix sends a direction to zero, its polar factor does too. If a matrix is symmetric, or changes sign when transposed (*skew*), its polar factor is the same. The same holds for *odd polynomials*, which build new matrices from `X`, `X Xᵀ X`, `X Xᵀ X Xᵀ X` and so on.

**What does not survive.** Two matrices can be perpendicular when their entries are multiplied and added up. That total can be zero because large and small stretches cancel. Setting all stretches to one destroys the cancellation. The first module says exactly how large the resulting overlap can be.

**Mixing symmetric and skew parts.** Every square matrix is a symmetric part plus a skew part. Taking the polar factor of the sum is not the same as treating the parts one by one. In a two by two example the smaller part is ignored completely, and the answer jumps when the two parts have equal size. In a three by three example a skew entry appears where there was none.

**Turning without dividing.** A rotation can be built from a skew matrix by a formula that needs a matrix inverse. If the skew matrix is itself a polar factor, the inverse can be written out and a short formula is enough.

**Pushing stretches toward one.** Polar factors can be approached by applying a map to the stretches again and again. One quintic map studied here never settles: it keeps numbers inside a fixed interval but pushes them away from the crossing point inside it. Two other maps approach one, and the new error is about the cube of the old one.

## Terms

- **`⟨A, B⟩`**: the sum of products of matching entries (`frob`). `|A|² = ⟨A, A⟩`.
- **Polar factor** (`IsPolar G Q`): `G = Q H` with `H` symmetric and positive semidefinite, and `Qᵀ Q` the projection onto the range of `H`. A rational polar factor may not exist. If it exists it is unique (`IsPolar.unique`), and theorems quantify over every `Q` with this property.
- **Singular form**: `B = U diag(σ) Vᵀ`, where `U` and `V` have orthonormal columns and `σ > 0`. The number of columns `r` is the rank.
- **Odd polynomial** (`oddPoly c X`): `∑ c[j] X (Xᵀ X)^j` for a list `c` of rational numbers.
- **`s₁ = ∑ σ i`**, **`s₂ = ∑ (σ i)²`**.
- **Partial complex structure** (`PartialComplex J P`): `Jᵀ = -J` and `J² = -P`, with `P` an orthogonal projection.

## What is proved

Matrix sizes are arbitrary and finite unless stated. All names are in the namespace `PolarSubspace`.

### 0. The polar factor (`Polar.lean`)

| Lean theorem | Statement |
|---|---|
| `IsPolar.unique` | A matrix has at most one polar factor. The proof uses no eigenvalues |
| `isPolar_svd` | The polar factor of `U diag(σ) Vᵀ` is `U Vᵀ` |
| `IsPolar.right_null`, `IsPolar.left_null` | It kills whatever the matrix kills, on both sides |
| `IsPolar.symmetric`, `IsPolar.skew` | It is symmetric or skew if the matrix is |
| `IsPolar.partial_complex_structure` | For a skew matrix, `Q² = -P` with `P` an orthogonal projection |

### 1. Odd polynomials and lost orthogonality (`OddPolySubspace.lean`)

| Lean theorem | Statement |
|---|---|
| `oddPoly_right_null`, `oddPoly_left_null` | `X V = 0` gives `p(X) V = 0`. `Uᵀ X = 0` gives `Uᵀ p(X) = 0` |
| `oddPoly_symmetric`, `oddPoly_skew` | `p` keeps symmetric matrices symmetric and skew matrices skew |
| `oddIter_right_null`, `oddIter_left_null`, `oddIter_symmetric`, `oddIter_skew` | The same for any finite chain of odd polynomials |
| `oddPoly_svd` | `p(U diag(σ) Vᵀ) = U diag(p(σ)) Vᵀ` |
| `polar_leak_bound` | If `⟨A, B⟩ = 0` and `Q` is the polar factor of `B`: `⟨A, Q⟩² ≤ (1 - s₁²/(r s₂)) \|A\|² \|Q\|²` |
| `polar_leak_attained` | For every `r ≥ 2` a nonzero `A` gives equality |
| `polar_leak_strict`, `leak_lt` | For `r ≥ 2` the squared cosine is strictly below `1 - 1/r` |
| `leak_spiked` | One singular value `M > 0`, the others one: the value is `(r-1)(M-1)² / (r (M² + r - 1))` |
| `witness_rank_two`, `witness_rank_four`, `witnesses_are_maximal` | Cosines `3/5` (a two by two `B` with no zero entry) and `11/13`. Both are the largest for their singular values |
| `weight_conservation` | With `w = α/(λ + α)`: `∑ λ w + α ∑ w = α r` |
| `matrix_conservation`, `polar_conservation` | If `T` is symmetric and `T (C + α I) T = α I`, then `Δ = Q T` satisfies `tr(Δ C Δᵀ) + α \|Δ\|² = α \|Q\|²`, which is `α r` for a polar factor of rank `r` |
| `weight_quarter`, `matrix_quarter` | `λ w² ≤ α/4`, with equality only at `λ = α`. For diagonal `C` this gives `tr(Q S C S Qᵀ) ≤ (α/4) \|Q\|²` |

### 2. Mixing symmetric and skew parts (`HodgePolarObstruction.lean`)

| Lean theorem | Statement |
|---|---|
| `symmetric_part_censored` | For `G = [[s, k], [-k, -s]]` with `\|s\| < \|k\|`, every polar factor is skew and has zero product with the symmetric part |
| `skew_part_censored` | With `\|k\| < \|s\|` it is symmetric and has zero product with the skew part |
| `polar_jump` | Two values of `s` as close as desired have polar factors that differ by one in two entries |
| `saddle_polar_boundary` | At `s = k > 0` the polar factor is the average of the two one-sided values |
| `censoring_examples` | `(s, k) = (3, 4)` and `(4, 3)`: products `0` where separate treatment gives `6` |
| `polar_two_by_two` | For positive determinant the polar factor is `(t I + 2 k J) / c`, `c² = t² + 4 k²`, with `t` the trace |
| `skew_amplitude_moves` | Changing only the symmetric part moves the skew part of the polar factor from `4/5` to `8/17` |
| `cubic_split` | Symmetric half of `X Xᵀ X`: `S³ - (S K² + K² S - K S K)`. Skew half: `-K³ + (S² K + K S² - S K S)` |
| `ThreeByThree.new_axis` | An explicit `G` with zero entries at `(2,3)` and `(3,2)` whose polar factor has skew entry `-9/50` there |
| `ThreeByThree.coupling_entry`, `ThreeByThree.step_entry` | For the same `G`, the cubic coupling term is `252/25` there, and one step `(3/2) X - (1/2) X Xᵀ X` gives `-126/25` |
| `separate_channels_keep_zero` | For every three by three matrix, odd polynomials applied to the two parts separately keep a zero skew entry at zero |

### 3. The Cayley transform without an inverse (`CayleyRodrigues.lean`)

`R(τ) = I - 2τ/(1+τ²) J + 2τ²/(1+τ²) J²`, for every rational `τ`.

| Lean theorem | Statement |
|---|---|
| `PartialComplex.mul_right`, `PartialComplex.mul_left` | `J P = P J = J` follows from the definition |
| `cayley_left`, `cayley_right` | `(I + τ J) R(τ) = I - τ J = R(τ) (I + τ J)` |
| `cayley_unique` | `R(τ)` is the only solution, so it is the Cayley transform |
| `rodrigues_orthogonal`, `rodrigues_orthogonal'` | `Rᵀ R = I` and `R Rᵀ = I` |
| `rodrigues_fixes` | `J V = 0` gives `R(τ) V = V` |
| `gram_general` | For every skew `J`: `Rᵀ R = I + 4τ⁴/(1+τ²)² (J² + J⁴)` |
| `rodrigues_defect` | If `J² = -σ² P`: `Rᵀ R = I - 4τ⁴σ²(1-σ²)/(1+τ²)² P` |
| `rodrigues_orthogonal_iff` | For `τ ≠ 0`, `P ≠ 0`, `σ > 0`, this is `I` only when `σ = 1` |
| `polar_rodrigues` | All of this applies to the polar factor of a skew matrix |

### 4. The quintic map (`QuinticOscillationBand.lean`)

`f(x) = 3.4445 x - 4.7750 x³ + 2.0315 x⁵`.

| Lean theorem | Statement |
|---|---|
| `f_one` | `f(1) = 701/1000` |
| `sign_change`, `gap_decreasing`, `crossing_located` | `f(x) - x` changes sign exactly once on `[868/1000, 869/1000]`, and the crossing is located to any accuracy |
| `fixed_iff` | Zero is the only rational fixed point, so the crossing point is irrational |
| `quotient_lt`, `quotient_lt_wide` | `(f(y) - f(x))/(y - x) < -3/2` on that bracket, and `< -13/10` on `[86/100, 87/100]` |
| `leaves_bracket` | No rational orbit stays in the bracket from some time on |
| `band_lower`, `band_upper`, `band_invariant` | `17/25 ≤ x ≤ 57/50` gives `17/25 < f(x) < 57/50`. The lower bound holds for all `x ≥ 13/20` |
| `band_orbit` | Orbits that start in the band stay in it |
| `never_settles_at_one` | Of any two consecutive points of any orbit, one is at distance `1/10` or more from one |
| `escape_step`, `escape_unbounded` | `x ≥ 13/10` gives `f(x) > x + 1/5`, and the orbit increases beyond every bound |

### 5. Two cubic maps (`HalleyCubicPolar.lean`)

`h(x) = x (3 + x²)/(1 + 3 x²)` and `g₅(x) = (15 x - 10 x³ + 3 x⁵)/8`. The band is `[17/25, 57/50]`.

| Lean theorem | Statement |
|---|---|
| `h_sub` | `h(y) - h(x) = (y - x)(3 (1 - x y)² + (x - y)²) / ((1 + 3 x²)(1 + 3 y²))` |
| `h_strictMono` | `h` is strictly increasing on all rationals |
| `h_error`, `h_cubic` | `1 - h(x) = (1 - x)³/(1 + 3 x²)`, so the error is at most cubed |
| `h_improves` | For `x > 0`, `x ≠ 1`, one step moves strictly closer to one and stays on the same side |
| `h_band`, `h_one_step`, `h_two_steps`, `h_iter` | From the band: error below `1/72` after one step, below `10⁻⁶` after two, at most `(1/72)^(3^n)` after `n + 1` |
| `g5_error` | `1 - g₅(x) = (1/8)(1 - x)³ (8 + 9 x + 3 x²)` |
| `g5_sub`, `g5_strictMono` | An exact sum of squares for differences. `g₅` is strictly increasing on all rationals |
| `g5_band`, `g5_one_step`, `g5_two_steps` | From the band: error below `8/125` after one step and below `1/1000` after two |
| `g5_contracts` | On the band the new error is at most `1/5` of the old one, and at most `3` times its cube |
| `matrix_f`, `matrix_g5`, `matrix_g5_near_polar` | The matrix versions act on singular values. If these lie in the band, one step of `g₅` is within `(8/125)² r` of the polar factor in squared distance |

## Corrections found along the way

1. **The strict bound needs rank two or more.** For `r = 1` the largest squared cosine is `0`, which equals `1 - 1/1` (`leak_rank_one`).
2. **The fixed point is not rational.** A rational fixed point in `(868/1000, 869/1000)` does not exist (`fixed_iff`). The correct rational statement is one sign change that can be located to any accuracy.
3. **`-9/50` belongs to the polar factor, not to the cubic term.** For the three by three example the term `S² K + K S² - S K S` equals `252/25` at `(2,3)`.
4. **Separate treatment protects the skew entry only.** The symmetric entry can still fill in: `S³` is `-54522/3125` at `(2,3)` for the same example (`ThreeByThree.symmetric_cube_entry`).
5. **The orthogonality error is not a multiple of `I`.** It is a multiple of `P`. The scalar `1 - 4τ⁴σ²(1-σ²)/(1+τ²)²` applies on the range of `P` only (`rodrigues_defect_on_range`).
6. **`J P = P J = J` is not an extra assumption.** It follows from the other conditions.

## Scope

`N0` marks a textbook fact with a new Lean proof. `N1` marks an elementary consequence worked out here with explicit constants. No literature search was made for `N1`, and no priority is claimed for anything.

| Result | Level | Not covered |
|---|---|---|
| Null spaces, symmetry, action on singular values, uniqueness of the polar factor | `N0` | Existence of polar factors, which can fail over the rationals |
| Largest overlap after taking the polar factor | `N1` | Matrices whose singular form is not rational |
| Conservation law and quarter bound | `N1` | `matrix_quarter` assumes `C` is diagonal. `matrix_conservation` takes the square root `T` as given |
| Two by two and three by three mixing examples | `N1` | A general formula for the polar factor of `S + K` |
| Cubic split | `N0` | Higher odd powers |
| Cayley formula, orthogonality, fixed vectors | `N0` | Several different singular values at once, except through `gram_general` |
| Error of the unpolished formula | `N1` | The same |
| Quintic band, crossing, escape | `N1` | Periodic orbits, attraction to a cycle, and behaviour between `57/50` and `13/10` |
| Error and difference formulas for `h` and `g₅` | `N0` | |
| Constants on the band for `h` and `g₅` | `N1` | The matrix version of `h`, which needs an inverse |

Entries and orbits are rational throughout. Statements about irrational starting points are not formalized.

## Check it

Lean 4.37.1, no other packages:

```sh
cd certificates/polar_subspace_and_quintic
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh PolarSubspace
lake env lean Audit.lean
```

`Audit.lean` reads every declaration from the compiled library. It fails on a declared axiom and on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, so a `sorry` or a `native_decide` makes it fail. Each of these three faults was planted in a throwaway copy and rejected. The library states 269 theorems. The audit reports 273, because it also counts the four fields of `PartialComplex`.
