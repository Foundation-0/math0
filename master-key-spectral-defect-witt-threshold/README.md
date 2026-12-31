# Square-completion key, sharp spectral defect, and the binary Witt pole-cap jump

This folder has three Lean 4 modules. They use only Lean's core library (`Init`): no
Mathlib, no `sorry`, no `native_decide`, no new axioms. The toolchain is pinned to
`leanprover/lean4:v4.36.0`. There are 91 theorems: 51, 16 and 24 per module. A Python
verifier repeats the computations in exact integer and rational arithmetic.

## 1. `SpectralDefectKey.lean`

**Square completion.** Let `V` carry a symmetric bilinear form over `ℚ` that is positive
semidefinite. Write `‖x‖² = ⟨x,x⟩`. For `u ≠ 0`,

$$\Big(\tfrac{\|z\|^2}{u}+h\|z+t\|^2\Big)(1+hu)=h\|t\|^2+\tfrac{\|(1+hu)z+hu\,t\|^2}{u}.$$

So for `u > 0` and `h ≥ 0` we get `‖z‖²/u + h‖z+t‖² ≥ h‖t‖²/(1+hu)`. Equality holds at
`z = −hu t/(1+hu)`, so this is the exact infimum (`square_completion_lower`,
`square_completion_attained`).

**The key.** Suppose that for arbitrarily large `k`, some `h,u > 0` and `z` satisfy

$$\tfrac{\|z\|^2}{u}+h\|z+kt\|^2\le\frac{h(k^2D+Ck)}{1+hu}.$$

Then `‖t‖² ≤ D` (`key_obstruction`; an ε-version is `key_obstruction_eps`). Now take a
torsion-free source `L`, a map `P` compatible with multiples, and any `U : L → V`. Assume the
strict gap `D(v) < ‖Uv‖²` for `v ≠ 0`, and that every relation `P v = 0` pays this cost. Then
`n·P(v) = 0` with `n > 0` forces `v = 0` (`noTorsionRelation`). The strict gap cannot be
weakened. On `ℤ` with `Uv = v`, `D(v) = v²` and `P = 0`, the budget holds with equality,
yet every vector is a relation (`gap_is_necessary`).

**Sharp spectral defect.** Pad a spectrum to length `d` and set
`F(λ) = (Σλᵢ − dc)² + 2Σ(λᵢ − c)²`. If at least `k` entries vanish, in any positions, then

$$F(\lambda)\ \ge\ B_k=\frac{2kc^2(d+2)}{d-k+2}$$

(`spectral_defect`). The constant is attained by `k` zeros and `d−k` copies of
`c + kc/(d−k+2)` (`spectral_defect_tight`). For example, `d = 4`, `k = 1`, `c = 1/4` gives
`B = 3/20`, attained by `(3/10, 3/10, 3/10, 0)`. The proof uses the identity
`s·Δ = ((s+2)S − skc)² + 2(s+2)(sQ − S²)` together with Cauchy–Schwarz.

**Full-rank detection.** Each zero costs `c²`. So `Σ(λᵢ − c)² < c²` forces full rank, and
`diag(c,…,c,0)` is tight (`full_rank_of_second_moment`, `second_moment_tight`). In the same
way `F < B₁` forces full rank. Over a finite sample,
`#{rank ≤ d−k}·B_k ≤ Σ F` (`markov_count`), so a mean `F` below `B₁` gives a full-rank sample.

**Flag sandwich.** Count `W` by rows and by columns, which give the same total
(`double_count`). Then `2m ≤ W ≤ m + 𝒬` gives `m ≤ 𝒬`, and this is tight.

## 2. `WittPoleCapJump.lean`

Work in `F₂[x,y]` with weight `i+2j` on `x^i y^j`. Let `v₀` be the least weight and
`v₁(P) = v₀(P(1+x, y+x))`. Let `T` be the largest weight and `D = max(i+4j)`, the pole order.

**Integer region (all `g`).** `Region g T D :⇔ 4g ≤ 3T ∧ 2g ≤ D ∧ 8g ≤ 4T + D`. This holds
iff there are exponents with `G^aH^bX^c` profile `(3a+2b+c, 4a+3b+2c, 8a+4b+2c)` inside the
bounds. Here `G = y(y+x+x²)`, `H = y+x²+x³` and `X = x(x+1)`. The least `T` is
`⌈4g/3⌉ = (4g+2)/3` with no pole cap and `⌈7g/5⌉ = (7g+4)/5` with `D = T+g`. Both minima
are exact. **The jump** is `⌈7g/5⌉ − ⌈4g/3⌉ ≥ ⌊g/15⌋`, and the two thresholds coincide
exactly for `g ∈ {0,1,2,4,5,7,10}`.

**Lower bound from graph restriction (all `g`).** There are two stripping steps:

- Restricting to `y = x²+x³` forces `H ∣ P` when `D < 2g`.
- Restricting to `y = 0` and `y = x+x²` forces `G ∣ P` when `2T < 3g`.

These steps are the `GraphRestriction` hypotheses. From them, every admissible `(g,T,D)` lies
in the region (`lower`, `pole_wall`, `finite_wall`). The region itself satisfies both steps
(`region_satisfies_restriction`), so the hypotheses are consistent and the bound is sharp.

**Kernel-checked polynomial facts.** These use `decide +kernel` on `F₂[x,y]` stored as bit
masks.

- `G`, `H` and `X` have weights `(3,3,4,8)`, `(2,2,3,4)` and `(1,1,2,2)`.
- The witnesses `(GH)^{⌊g/5⌋}·{1, X, H, HX, H²}` and `G^{⌊g/3⌋}·{1, X, H}` attain both
  thresholds for every `1 ≤ g ≤ 50`.
- For `1 ≤ g ≤ 6`, exhaustive search finds no nonzero polynomial one step below either
  threshold.

## 3. `SparseRationalityAndWeighted.lean`

**Sparse rationality.** In the finite Burnside model, the fixed-point counts have mean one.
If the count is at least `αd` on a set of relative size at least `δ`, then `αdδ ≤ 1`
(`burnside_density`). So `αδ > 1/2` forces `d = 1` (`sparse_rationality`). The analytic
limit step is `scalar_comparison`. It takes the two Euler-product comparisons as hypotheses
(`α d a ≤ ℓ + C` and `a ≥ (δ−ε)ℓ` with `ℓ ≥ 1/ε`) and concludes `αdδ ≤ 1`.

The bound is sharp at `1/2`. The regular action of `ℤ/d` gives equality `αdδ = 1`. At
`d = 2`, the `ℚ(i)` case, this gives `α = 1` and `δ = 1/2` with `d ≠ 1` (`half_is_sharp`). A
kernel check confirms that `x²+1` has a root modulo an odd prime `q < 400` iff
`q ≡ 1 (mod 4)`. That holds for 37 of the 77 such primes. This is a sample, not a density
proof.

**Weighted dependence.** Write `Rᵢ = rᵢ²` with `rᵢ ≥ 0`, so no square roots occur.

- `weighted_separation`: if `‖U v‖² > 4β(Σ|vᵢ| rᵢ)²` for every nonzero `v ∈ ℤ^a`, then the
  key applies with this cost, which is not quadratic. Relations pay the cost, so none of them
  is torsion.
- Cauchy–Schwarz gives `(Σ|vᵢ|rᵢ)² ≤ a ΣRᵢvᵢ²`, so strict Loewner domination
  `Gram ≻ 4aβ diag(Rᵢ)` suffices (`loewner_implies_weighted`).
- The coefficient `4` is the limit `(1+θ)/θ ↓ 4` as `θ ↑ 1/3` (`theta_limit`, and it is
  sharp).
- Supporting lemmas: the retained-tilt inequality `t/(bM) + M/m ≤ 2`, the pairing bound, and
  the `9/8` gap that appears without pairing.

## Scope

- The spectral results concern the padded eigenvalue list. Passing from a PSD Gram matrix to
  its spectrum (the spectral theorem) is outside `Init` and is not formalized.
- For the Witt problem, the general lower bound is proved from the two graph-restriction
  steps, which are hypotheses here. The polynomial-level statements are kernel checks over
  finite ranges.
- The rationality result is proved in the finite model and in an abstract limit form. The
  Dedekind-zeta inputs are hypotheses.

## Reproduce

```sh
lake build --wfail                    # warningAsError = true is set in lakefile.toml
lake env lean CheckAxioms.lean        # every theorem: propext, Classical.choice, Quot.sound at most
lake env leanchecker -v SpectralDefectKey WittPoleCapJump SparseRationalityAndWeighted < /dev/null
for m in SpectralDefectKey WittPoleCapJump SparseRationalityAndWeighted; do
  lake env leanchecker --fresh $m < /dev/null; done
python3 -I -B verify_master_key_trio.py     # also -I -O -B and -I -B -W error: identical output
```

Recorded outputs: `build.txt`, `axioms.txt`, `leanchecker_v.txt`, `leanchecker_fresh.txt`,
`verify_output.txt` and `r4_parity.txt`.
