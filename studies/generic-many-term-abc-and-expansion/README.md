# Generic many-term abc, mixed Fermat–Catalan, and polynomial/Möbius expansion

Nine Lean 4 modules (72 public theorems, 2,379 lines) that fire directly on the
internal rank-1-pole logarithmic-Jacobian engine `New.Vojta.Inequality.LogJacobianBound`
from [lsernau/abc-lean](https://github.com/lsernau/abc-lean) (revision
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Apache-2.0), bypassing the black-box
`abc` wrapper endpoints. Two post-`abc` frontiers fall out of the same engine:
uniform additive–multiplicative expansion on one side, generic many-term `abc`
and mixed-exponent Fermat–Catalan on the other.

## Module inventory

### Expansion front (namespace `SumProduct`)

| Module | Theorems | Content |
|---|---|---|
| `AffineRefinement.lean` | 14 | Arbitrary-slope affine gauge `ρ : K → Kˣ`. Upgrades the upstream fixed-translation refinement to intercept-indexed affine maps `ρ(b)a + b` with zero dependence of the tower threshold on `ρ`. Defines `affineImage`, `affineLogDegree`, `NoAffineCut`, `affinePotential`. |
| `AffineExpansion.lean` | 7 | `lt_card_affine_or_lt_card_mul`: for any `ρ`, either `\|affineImage ρ A B\|` or `\|A·C\|` exceeds `\|A\|\|B\| N^(-1/(n+1))` once `N ≥ tower 9 (700(n+1) + d)`. The arithmetic obstruction is exactly the upstream theorem on units near one. |
| `ShiftedProducts.lean` | 3 | `shifted_products`: uniform `c·\|A\|^(2-ε) ≤ max(\|A·A\|, \|(A+t)·(A+t)\|)` over all nonzero shifts `t` and all fields of degree `≤ d`. |
| `IteratedShiftedProducts.lean` | 5 | `iterated_shifted_products`: `c·\|A\|^(h-ε) ≤ max(\|A^h\|, \|(A+t)^h\|)` for all `h ≥ 2`, with large-set exponent `h - (h-1)²/(n+1)` via quantifier swap. Also `iterated_two_shifts` and `iterated_two_affine`. |
| `PolynomialExpansion.lean` | 5 | `bounded_fibre_expansion` strips polynomiality to the bare operator (any `g, h` with bounded zeros/fibres). `polynomial_bivariate_expansion` gives coefficient-uniform `2-ε` for all `g ≠ 0`, `deg h ≥ 1`. `mul_add_sq_expansion` covers `y(a+y)`. `mobius_elementary_expansion` covers all four single-zero non-monomial `PGL₂` families. |

### Generic abc front (namespace `GenericAbc`)

| Module | Theorems | Content |
|---|---|---|
| `GenericHyperplaneJacobian.lean` | 8 | Maximal-minor hyperplane engine. `hyperplane_log_jacobians` builds the dual frame `V = [I \| -1]` and bounds every maximal minor by the same logarithmic Jacobian constant. `hyperplane_height_bound` closes via the product formula. |
| `GenericManyTermAbc.lean` | 11 | `generic_many_term_abc_explicit`: for `m ≥ 2`, `B ≥ 2`, `m ≤ 2^(B-1)`, `E ≥ inequalityConstant(m-1+[K:ℚ], B)`, nonzero `x` with `∑x_i = 0` and `¬HasRelationOfSize E (independentRatios x)`: `(1 - 1/B)·(logHeight x / [K:ℚ]) ≤ truncatedCount + log m + log(rootDiscr K) + E/B`. Simultaneous `1+ε` slopes on both radical and discriminant (`generic_many_term_abc_epsilon`, `generic_many_term_abc_int_of_eps`). Beats `AbcManyTerms` (`C(m,2)+ε`) and Browkin–Brzeziński (`2m-3+ε`) outside the explicit relation locus. |
| `GenericFermatCatalan.lean` | 9 | `generic_fermat_catalan_explicit`: for `σ = Σ 1/p_i < 1`, `1/B + σ < 1`, sharp local primitivity outside `S_bad`: `(1 - 1/B - σ)·(logHeight u / [K:ℚ]) ≤ truncatedCount S_bad + log m + log(rootDiscr K) + E/B`. `generic_diagonal_hypersurface_explicit` discharges primitivity automatically for equal exponents. Concrete surfaces: `generic_fermat_surface_five` (N=5, B=6, margin 1/30), `_six` (N=6, B=4, 1/12), `_eight` (N=8, B=3, 1/6), and primitive mixed `generic_mixed_4567_int` (x⁴+y⁵+z⁶=w⁷, B=5, margin 17/420). |

### Negative controls (namespace `Frontier`)

| Module | Theorems | Content |
|---|---|---|
| `FrontierNegativeControls.lean` | 10 | Four kernel-verified sharpness/falsifier results (below). |

## Negative controls and open boundaries

Four theorems certify that the hypotheses above are not artefacts of the proof
technique but genuine mathematical boundaries:

1. **Browkin–Brzeziński sharpness** (`browkin_brzezinski_*`): the family
   `x(k) = ((2^k-1)², -2^(2k), 2^(k+1), -1)` is primitive with sum zero, satisfies
   `HasRelationOfSize 4` (witness `V² + 4U + 4U² + 4UV = 0`, norm 13) and
   `HasRelationOfSize 3` in the `x₃`-chart (`V² - 4U = 0`, norm 5), and obeys
   `h(x) ≥ 2 log rad(x) - 2 log 2`. Relation exclusion is therefore necessary
   for any exponent below 2. **Unrestricted Browkin–Brzeziński remains open.**

2. **Constant-intercept sharpness** (`constant_intercept_gp_obstruction`): for
   `A_M = {2^i : i < M}`, both `\|A_M·A_M\| ≤ 2M-1` and `\|{ya + c}\| ≤ 2M-1`.
   The hypothesis `deg h ≥ 1` in the polynomial expansion theorem is sharp.

3. **Non-primitive mixed powers** (`crt_nonprimitive_4567_exists`,
   `crt_ratio_grid_dense`): the closed-form multiplier
   `λ = s^210 · t^84 · (s²+t+1)^300` solves `x⁴+y⁵+z⁶-w⁷ = 0` on the entire
   Zariski-dense ratio grid `(s² : t : 1 : -(s²+t+1))`. Local primitivity is
   essential for unequal exponents; **the non-primitive mixed case remains open.**

4. **Möbius Case 4 obstruction** (`mobius_case4_two_point_intersection`,
   `mobius_three_point_cancellation`): the curves `(c,d) = (1,1)` and `(2,9/10)`
   for `φ(a) = (a+1)/(a+2)` intersect at both `(3/2, 1)` and `(6/5, 4)`, blocking
   affine straightening. The three-point cancellation identity
   `z₀(z₂-z₁) = (R₀₁-R₀₂)c` eliminates the ghost root, but the exact discrepancy
   `Δ_N = 5(3N-10)/((N+5)(3N+10)) → 0` with `|c-c'| = 1` leaves **full Case 4
   PGL₂(F) Möbius expansion open** pending a separated-anchor clustering lemma.

## Verification

All results are kernel-verified under Lean `v4.36.0` with
`-DwarningAsError=true`, independently replayed by `leanchecker -v`, and audited
via `#print axioms` (all 72 theorems depend only on `propext`,
`Classical.choice`, `Quot.sound`). No proof holes, no additional axioms,
no unsafe code anywhere, including comments.

An independent exact-rational Python oracle (`verify_expansion_and_abc_oracle.py`,
standard library only, zero floats, zero bare asserts) cross-checks every finite
computation: set-product powers against multiset enumeration, Möbius normal
forms, 112 signed hyperplane minors, Browkin–Brzeziński relations for `k = 1..20`,
the CRT non-primitive grid, and the exact Möbius Case 4 discrepancy formula.

### Reproduce

```bash
# Pin Lean v4.36.0 and the upstream abc-lean oleans
BASE=/path/to/lsernau-abc-lean/repo
 export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)
OUT=/tmp/pr_olean && mkdir -m 700 "$OUT"
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

# Compile all 9 modules (dependency order) + kernel replay
for mod in AffineRefinement AffineExpansion ShiftedProducts IteratedShiftedProducts \
           PolynomialExpansion GenericHyperplaneJacobian GenericManyTermAbc \
           GenericFermatCatalan FrontierNegativeControls; do
  "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
done

# Exact-rational oracle, three independent modes (byte-identical output)
python3 -I -B verify_expansion_and_abc_oracle.py
python3 -I -O -B verify_expansion_and_abc_oracle.py
python3 -I -B -W error verify_expansion_and_abc_oracle.py
```

## License

Apache-2.0. See `LICENSE` and `NOTICE`. The upstream `New.Vojta.Inequality.LogJacobianBound`
and `New.Corollaries` infrastructure is credited to
[lsernau/abc-lean](https://github.com/lsernau/abc-lean) under Apache-2.0.
