# Cyclic inconsistency, damped rotation and orientation

Four groups of exact results about finite matrices with rational entries, proved in Lean 4 with no outside library.

## The idea in plain words

**Measuring disagreement around loops.** Several sites are compared in pairs. The number `K i j` says how far site `i` is ahead of site `j`, so `K j i` is its negative. If every site had a score, each comparison would be a difference of two scores, and the comparisons around any triangle would add up to zero. When they do not, the comparisons contain a loop that no scoring can explain.

There are two natural ways to measure the total amount of looping. One adds up the squares of all triangle sums. The other finds the best scores, subtracts them, and measures what is left. The first theorem says these are the same measurement for any number of sites, up to one fixed factor. Nothing is lost and nothing is estimated.

**Two shrinking effects can grow together.** Take a point in the plane. One effect pulls it toward the centre, harder in some directions than in others. A second effect rotates it while also pulling it in. Each effect alone brings the point closer in one step. Applied together in the same step, they can push it away. The uneven pull bends the step sideways, and the rotation can add to that bend. If the pull is gentle enough, this happens only when the order of the two effects matters. A pull strong enough to overshoot the centre can cause it even when the order does not matter.

One growing step does not mean that the point escapes. In the main example, repeating the same step brings the point back in. The point does escape if the direction of the uneven pull changes at every step. The third group of theorems gives the exact limit on step size that rules out growth in every case.

**Symmetric rules cannot see direction.** Place sites on a circle and let each point to its clockwise neighbour, or let each point to its counterclockwise neighbour. A rule that treats a pair the same in both orders, and does not use the names of the sites, gives the same numbers for both circles. A rule that changes sign when the pair is swapped tells them apart.

## Terms

- **Skew**: `K i j = -K j i`.
- **P**: the matrix that subtracts the average, `I - (1/n) 1 1ᵀ`.
- **Triangle sum**: `ω(i,j,k) = K i j + K j k + K k i` (`cycleSum`).
- **Triangle curl** of any matrix `A`: `(A i j - A j i) + (A j k - A k j) + (A k i - A i k)` (`curl`).
- **Squared size** `‖A‖²`: the sum of squared entries (`frob A A`).
- **Weighted product**: `⟨u, v⟩ = ∑ d i u i v i` (`wdot`).
- **Step**: `T v = (1 - h m) v - h S v + h K v`, with step size `h`, damping `m`, potential `S` and rotation `K`.

## What is proved

Sizes are arbitrary and finite unless stated. All names are in the namespace `HodgeParseval`.

### 1. The energy identity

| Lean theorem | File | Statement |
|---|---|---|
| `parseval` | `Parseval` | For skew `K`: `∑ ω(i,j,k)² = 3 n ‖P K P‖²` over all ordered triples |
| `parseval_curl` | `Parseval` | For skew `K`, with the triangle curl: the constant is `12 n` |
| `parseval_general` | `Parseval` | For any `A`: `∑ curl² = 3 n ‖P (A - Aᵀ) P‖²` |
| `parseval_general_half` | `Parseval` | The same with the skew half `(A - Aᵀ)/2`: the constant is `12 n` |
| `sum_cycleSum` | `Parseval` | `∑ₖ ω(i,j,k) = n (P K P) i j` |
| `kernel_characterization` | `Decomposition` | All triangle sums vanish, exactly when `P K P = 0`, exactly when `K i j = a i - a j` |
| `split`, `split_orthogonal`, `split_pythagoras` | `Decomposition` | `K = [(I-P)K + K(I-P)] + P K P`, the parts are orthogonal, and squared sizes add |
| `split_unique`, `no_third_part` | `Decomposition` | The split into score differences and a skew part with zero row sums is unique |
| `curl_energy_is_distance` | `Decomposition` | `∑ ω²` is `3 n` times the least squared distance from `K` to a score difference. Row averages attain it |
| `square_three_curl`, `rate_three` | `ThreeSite` | For `n = 3`, `(P K P)² = -(1/12) curl²` on vectors with zero total |

### 2. Weighted geometry

| Lean theorem | File | Statement |
|---|---|---|
| `wSkew_iff` | `Weighted` | `K` is skew for the weighted product exactly when `D K` is skew |
| `zero_work` | `Weighted` | `⟨u, K u⟩ = 0` |
| `zero_work_channels` | `Weighted` | `⟨X, K X M⟩ = 0` for symmetric `M` |
| `wsplit`, `wsplit_unique`, `wsplit_orthogonal`, `wsplit_pythagoras` | `Weighted` | Every `T` splits uniquely into a self-adjoint and a skew part, and they are orthogonal |
| `energy_step`, `energy_descends` | `Weighted` | The self-adjoint part has the score `⟨x, S x⟩ / 2`. Its exact change per step is given, and it never rises for `h ρ ≤ 2` |
| `mixThenNormalize_balanced` | `Mixture` | Mix positive symmetric kernels, then divide by row sums: self-adjoint, zero skew part, zero cycle gap |
| `normalizeThenMix_unbalanced` | `Mixture` | Divide first, then mix: an explicit pair that no nonzero weights repair |

### 3. Damping, potential and rotation without commutation

The weights `d i` are nonnegative. `S` is self-adjoint with `0 ≤ S ≤ ρ`. `K` is skew with `‖K v‖ ≤ β ‖v‖`. No relation between `S K` and `K S` is assumed.

| Lean theorem | File | Statement |
|---|---|---|
| `step_expansion` | `Contraction` | Exact squared length. The only interaction term is `-2 h² ⟨S v, K v⟩` |
| `step_nonexpansive` | `Contraction` | If `h (m² + m ρ + β²) ≤ 2 m`, no vector gets longer |
| `step_rate` | `Contraction` | For `h ρ < 2`: `‖T v‖² ≤ (1 - ε) ‖v‖²`, `ε = 2 h (2 m - h (m² + m ρ + β²)) / (2 - h ρ)` |
| `trajectory_decay` | `Contraction` | The same rate at every step when `S` and `K` change with time |
| `step_bound`, `worst_case_iff` | `Contraction`, `Sharp` | The best factor for the whole class is `h ρ/2 + √((1 - h m - h ρ/2)² + h² β²)`, stated without the root |
| `nonexpansive_iff` | `Sharp` | For `h, m > 0`: every two-site step in the class is nonexpansive exactly when `h (m² + m ρ + β²) ≤ 2 m` |
| `commuting_bound` | `Contraction` | If `S` and `K` commute and `h ρ ≤ 2 (1 - h m)`, the factor is at most `(1 - h m)² + h² β²` |
| `frozen_factor_sq_le` | `Contraction` | The same number bounds the long-run factor of a repeated step, commuting or not |

The proof measures `S` from the middle of its range. Then `T v` is `(1 - h m - h ρ/2) v + h K v` plus `h (ρ/2 - S) v`. The first piece has a length known from zero work. The second is at most `h ρ/2` times `v`.

Examples with `h = 1`, and `m = 1/2` except in the last row:

| Example | Result | Lean theorem |
|---|---|---|
| `S = diag(1,0)`, turning rate `4/5` | potential alone `1/4`, rotation alone `89/100`, together `169/100` at `(1,1)` | `growing_step` |
| same bounds, any size | `169/100` is the worst possible | `growing_step_is_worst` |
| same step repeated | two steps multiply every vector by `-39/100` | `frozen_step_decays` |
| `S` alternates between `diag(1,0)` and `diag(0,1)` | squared length is exactly `2 (169/100)^t` | `runaway_grows` |
| `S = diag(1/2,0)`, turning rate `3/5` | `81/100` for every vector, attained at `(2,3)` | `contracting_step` |
| `m = 9/10`, `S = I`, turning rate `4/5`, which commute | potential alone `81/100`, rotation alone `13/20`, together `29/20` for every vector | `overshoot_grows` |

### 4. Orientation

| Lean theorem | File | Statement |
|---|---|---|
| `symmetric_rule_blind_normalized` | `Cycle` | A symmetric rule unchanged by reflections gives both orientations the same row-normalized matrix, for every `n ≥ 1` |
| `coincidence_rule_blind` | `Cycle` | The case of rules built from coincidences of sites, such as inner products of orthonormal site vectors |
| `polygon_blind` | `Cycle` | Kernels unchanged by a mirror symmetry, such as functions of distance on a regular polygon |
| `symmetric_iff_reflection` | `Cycle` | For kernels unchanged by rotating the cycle, symmetric and reflection invariant mean the same |
| `skewRule_separates` | `Cycle` | For every `n ≥ 3` a skew rule has circulation `n` on one orientation and `-n` on the other |
| `three_sites_separated`, `four_sites_separated` | `Cycle` | Triangle sums `3` against `-3`, and `2` against `-2` |
| `energy_blind` | `Cycle` | The squared curl energy is equal for both. Only the sign separates them |

## Corrections found along the way

1. **Constant.** It is `3 n` for the triangle sum of `K` and `12 n` for the triangle curl of `K`, which is twice as large. Both are proved.
2. **No harmonic part.** `P K P` is sometimes called harmonic. When every triangle is included there is no harmonic part (`no_third_part`). `P K P` is the part that carries the curl.
3. **The split formula needs skewness.** `(I-P)K + K(I-P)` counts the overall average twice for a general matrix (`split_needs_skew`).
4. **Which weighted matrix product.** The two parts are orthogonal for `∑ (d i / d j) A i j B i j`, the trace of `A* B`. Weighting only the rows fails: weights `1, 2` give `1/2` (`row_weighted_product_fails`).
5. **The step condition.** Bounding the interaction term on its own gives `h β² ≤ (2 m - h m²)(1 - h ρ / (2 (1 - h m)))`. This is sufficient but not exact, because `K v` is perpendicular to `v` and cannot fully align with `S v`. The exact condition is `h (m² + m ρ + β²) ≤ 2 m`. The first implies the second (`separate_bound_implies`), and `β = 2/3`, `ρ = 1/2` separates them (`exact_condition_gains`).
6. **Growth is not divergence.** The `169/100` step dies out when repeated. Divergence is proved for a changing potential.
7. **Non-commutation is not the only cause.** If `h ρ > 2 (1 - h m)`, the potential overshoots, and even commuting pieces that shrink alone can grow together at every step (`overshoot_grows`). For `h ρ ≤ 2 (1 - h m)`, commuting pieces cannot do this (`commuting_bound`), and repeating one step cannot diverge at a rate above the rotation-only factor (`frozen_factor_sq_le`).
8. **Symmetry alone does not hide orientation.** A symmetric rule that uses site names can separate the cycles (`symmetry_alone_is_not_enough`). Reflection invariance is needed too.

## Limits

- Entries are rational. Square roots appear only in this text.
- Necessity in `nonexpansive_iff` is proved with two sites. This shows that no better condition in `h, m, ρ, β` holds for all sizes. The routine extension of the examples by zeros to a fixed larger size is not formalized.
- A particular pair `S, K` can contract outside the condition. The theorem concerns the whole class.
- `frozen_factor_sq_le` covers planes with rational data on which the step acts as a scaled rotation. A general statement about complex eigenvalues is not formalized.
- The step is linear. Nothing is claimed when `S` and `K` depend on `v`.
- `polygon_blind` takes the mirror symmetry as a hypothesis. Coordinates of a regular polygon are not constructed.

## What is classical

The split of comparisons into scores and loops is the combinatorial Hodge decomposition on a complete graph. The weighted split, zero work and the triangle inequality behind the step bound are standard linear algebra. The Lean proofs are written from scratch. No priority is claimed for the statements.

## Check it

Lean 4.37.1, no other packages:

```sh
cd certificates/discrete_hodge_parseval
lake build
lake env leanchecker --fresh HodgeParseval
lake env lean Audit.lean
```

`Audit.lean` reads every declaration from the compiled library. It fails on a declared axiom and on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, so a `sorry` or a `native_decide` makes it fail. Each of these three faults was planted in a throwaway copy and rejected. The library has 162 theorems.
