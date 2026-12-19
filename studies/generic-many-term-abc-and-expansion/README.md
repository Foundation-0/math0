# Generic many-term abc, mixed Fermat–Catalan, and polynomial/Möbius expansion

**Status and scope.** The Lean sources and the Python oracle are committed here; the oracle is replayed in CI, but **the Lean modules are not built in CI** (no `lakefile`, `lean-toolchain` or `lake-manifest` is provided; the build below uses a hand-assembled `LEAN_PATH`). No axiom-audit output is stored in this repository. Every result is kernel-verified only relative to the imported abc-lean revision (`6b1a33c`), including `LogJacobianBound`: this study inherits upstream validity and does not re-audit it or prove `abc` independently.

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
| `GenericManyTermAbc.lean` | 11 | `generic_many_term_abc_explicit`: for `m ≥ 2`, `B ≥ 2`, `m ≤ 2^(B-1)`, `E ≥ inequalityConstant(m-1+[K:ℚ], B)`, nonzero `x` with `∑x_i = 0` and `¬HasRelationOfSize E (independentRatios x)`: `(1 - 1/B)·(logHeight x / [K:ℚ]) ≤ truncatedCount + log m + log(rootDiscr K) + E/B`. Simultaneous `1+ε` slopes on both radical and discriminant (`generic_many_term_abc_epsilon`, `generic_many_term_abc_int_of_eps`). In the relation-free regime the bound has exponent `1+ε`, to be compared with the `C(m,2)+ε` proved in upstream `AbcManyTerms`. The comparison is not like-for-like: the bound holds only for vectors with `¬HasRelationOfSize E`, where `E` is any number at least `inequalityConstant(m-1+[K:ℚ], B)` (this constant is not evaluated here and is large; the excluded set of `x` presumably contains infinitely many low-complexity families of solutions for `m ≥ 3`). Term-count convention: `x : Fin (m+1) → K` has `m+1` coordinates, so these exponents match the literature only if `m` is read as `m+1` terms. The Browkin–Brzeziński conjecture (`2n-3+ε` for `n` terms; Math. Comp. 1994) is open and no claim of proving or beating it is made. |
| `GenericFermatCatalan.lean` | 9 | `generic_fermat_catalan_explicit`: for `σ = Σ 1/p_i < 1`, `1/B + σ < 1`, sharp local primitivity outside `S_bad`: `(1 - 1/B - σ)·(logHeight u / [K:ℚ]) ≤ truncatedCount S_bad + log m + log(rootDiscr K) + E/B`. `generic_diagonal_hypersurface_explicit` discharges primitivity automatically for equal exponents. Concrete surfaces: `generic_fermat_surface_five` (N=5, B=6, margin 1/30), `_six` (N=6, B=4, 1/12), `_eight` (N=8, B=3, 1/6), and primitive mixed `generic_mixed_4567_int` (x⁴+y⁵+z⁶=w⁷, B=5, margin 17/420). |

### Negative controls (namespace `Frontier`)

| Module | Theorems | Content |
|---|---|---|
| `FrontierNegativeControls.lean` | 10 | Four groups of necessity/obstruction results (below); the closed form for `Δ_N` is not among the Lean statements. |

## Negative controls and open boundaries

Four groups of results show that some hypotheses cannot simply be dropped. They are
necessity statements for specific hypotheses, not sharpness results for the main bounds.

1. **Relation exclusion is necessary below exponent 2** (`browkin_brzezinski_*`): the family
   `x(k) = ((2^k-1)², -2^(2k), 2^(k+1), -1)` is primitive with sum zero, satisfies
   `HasRelationOfSize 4` (witness `V² + 4U + 4U² + 4UV = 0`, norm 13) and
   `HasRelationOfSize 3` in the `x₃`-chart (`V² - 4U = 0`, norm 5), and obeys
   `h(x) ≥ 2 log rad(x) - 2 log 2`. So a relation-exclusion hypothesis cannot be dropped for
   any exponent below 2 for 4 terms. This does **not** show sharpness of the Browkin–Brzeziński
   exponent (3 for 4 terms; this family only reaches 2), nor that the explicit size `E` is
   needed. The Browkin–Brzeziński conjecture itself is not addressed.

2. **Constant-intercept obstruction** (`constant_intercept_gp_obstruction`): for
   `A_M = {2^i : i < M}`, both `\|A_M·A_M\| ≤ 2M-1` and `\|{ya + c}\| ≤ 2M-1`.
   This shows the hypothesis `deg h ≥ 1` in the polynomial expansion theorem cannot be
   dropped (a constant intercept admits geometric progressions).

3. **A non-primitive mixed-power family** (`crt_nonprimitive_4567_exists`,
   `crt_ratio_grid_dense`). Two separate Lean statements: for all positive `s, t` there are
   positive `L > 1` and `x, y, z, w` with `L s² = x⁴`, `L t = y⁵`, `L = z⁶`,
   `L (s²+t+1) = w⁷` and `x⁴+y⁵+z⁶ = w⁷` (the multiplier is
   `L = s^210 · t^84 · (s²+t+1)^300`); and, separately, a polynomial-density statement on
   the ratio grid `(s², t)`. That the solutions lie on the Zariski-dense grid is the
   combination of the two, made in prose here, not in a single Lean theorem. Non-primitivity
   (a common factor) is not stated in the Lean statement; it follows from `L > 1`.
   In `generic_mixed_4567_int` the vector has `gcd = L ≠ 1`, so this family shows only that
   the `gcd = 1` hypothesis cannot be dropped from that theorem (the conclusion of the
   gcd-free version fails on this family). What this study does not address is any bound
   for non-primitive solutions under a different normalisation.

4. **A Möbius case that is not covered.** `mobius_case4_two_point_intersection` and
   `mobius_three_point_cancellation` are in Lean: the curves `(c,d) = (1,1)` and `(2,9/10)`
   for `φ(a) = (a+1)/(a+2)` intersect at both `(3/2, 1)` and `(6/5, 4)`, blocking affine
   straightening, and the three-point cancellation identity
   `z₀(z₂-z₁) = (R₀₁-R₀₂)c` eliminates the ghost root. The closed form
   `Δ_N = 5(3N-10)/((N+5)(3N+10)) → 0` with `|c-c'| = 1` is **not in Lean**: it is a
   Python-checked observation (exact rational spot checks at N = 10, 10², 10³, 10⁴ in the
   oracle). "Case 4" here means
   the general (non-elementary) `PGL₂` Möbius family not covered by
   `mobius_elementary_expansion`, which handles only the four single-zero non-monomial
   families. Full Möbius expansion for that family is open pending a separated-anchor
   clustering lemma.

## Verification

What is recorded in the repository: the Lean sources, with a `#print axioms` line for every
public theorem (72 of 72; `python3 -I -B check_axioms.py --static` checks this, and CI runs it),
and the Python oracle with checksums. What is **not** recorded: any Lean build log or axiom
output. The statements that the modules compile under Lean `v4.36.0` with
`-DwarningAsError=true`, replay under `leanchecker -v`, and that every theorem depends only on
`propext`, `Classical.choice` and `Quot.sound` are the authors' local results and are
reproducible only by running the recipe below, whose last step
(`check_axioms.py LOG`) fails unless every theorem has an axiom report using only those three
axioms. No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` appears in the sources.

An exact-rational Python oracle (`verify_expansion_and_abc_oracle.py`, standard library
only) cross-checks finite computations: set-product powers against multiset enumeration,
Möbius normal forms, 112 signed hyperplane minors, Browkin–Brzeziński relations for
`k = 1..20`, the CRT non-primitive grid, and the Möbius discrepancy formula at four values
of N. It checks finite instances and does not verify any Lean statement.

### Reproduce

```bash
# Pin Lean v4.36.0 and the upstream abc-lean oleans
# BASE: a checkout of https://github.com/lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
# with its Lake packages built (`lake exe cache get && lake build` there)
BASE=/path/to/lsernau-abc-lean/repo
 export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)
OUT=/tmp/pr_olean && mkdir -m 700 "$OUT"
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

# Compile all 9 modules (dependency order) + kernel replay
for mod in AffineRefinement AffineExpansion ShiftedProducts IteratedShiftedProducts \
           PolynomialExpansion GenericHyperplaneJacobian GenericManyTermAbc \
           GenericFermatCatalan FrontierNegativeControls; do
  "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean" | tee -a "$OUT/axioms.log"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
done
# Every public theorem has a report and only the three standard axioms appear
python3 -I -B check_axioms.py "$OUT/axioms.log"

# Exact-rational oracle, three independent modes (byte-identical output)
python3 -I -B verify_expansion_and_abc_oracle.py
python3 -I -O -B verify_expansion_and_abc_oracle.py
python3 -I -B -W error verify_expansion_and_abc_oracle.py
```

CI (`.github/workflows/generic-many-term-abc-and-expansion-ci.yml`) runs only the checksum, the static `#print axioms` coverage check and the three oracle modes. It does not run Lean.

## License

Apache-2.0. See `LICENSE` and `NOTICE`. The upstream `New.Vojta.Inequality.LogJacobianBound`
and `New.Corollaries` infrastructure is credited to
[lsernau/abc-lean](https://github.com/lsernau/abc-lean) under Apache-2.0.
