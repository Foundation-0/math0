# Post-abc internal engine

The explicit rational abc constant can be reduced by controlling the actual Witt range multiplier in the threshold, while the short-tangent argument for vanishing sums allows a different parameterisation in which the complexity of the relations depends only on the arity. The latter separation gives a direct many-term height bound and exposes which part of the three-level exponential threshold is forced by the two-centre counting argument.

## Rational refinement

For positive coprime integers a, b with a + b = c, both rational modules prove

```text
c ≤ exp(2^(2^E(t))) · rad(abc)^(1 + 1/(t+1)),   t ∈ ℕ.
```

The two exponent functions (division in Lean is natural-number division) are

| Induction step | E(t) | Asymptotic slope |
| --- | --- | --- |
| 16 | min(⌊23t/2⌋+82, ⌊91t/8⌋+84) | 91/8 = 11.375 |
| 32 | min(⌊23t/2⌋+82, ⌊181t/16⌋+362) | 181/16 = 11.3125 |

The second branch at step 32 beats the corresponding step-16 branch for every t ≥ 4464, as proved by `RationalAbcStep32.strict`. Both proofs use depth l = ⌈2874(t+2)/512⌉ − 3 and bound the two linear factors by a factor of four in each induction step. For an even step size k, the analytical slope obtained by allowing a depth increment of ⌈2874k/512⌉ and two bits for those factors is (2⌈2874k/512⌉ + 2)/k. Its infimum as k grows is 1437/128 = 11.2265625. The Lean results here certify the two finite steps. The infimum describes the asymptotic slope of the counting estimate, with a step-dependent intercept and initial-case obligations.

Both rational files define `depth`, `exponent` and `factor`, and prove the following seven theorems in their respective namespaces.

- `factor_le`, `power_le`, `threshold` bound the polynomial factors, the full exponent of the threshold base and the resulting doubly exponential height allowance.
- `rational_height`, `log_le_of_add_eq`, `abc_explicit` carry this allowance from rational heights to the integer abc inequality.
- `strict` compares the step-16 constant with the previous slope-23/2 constant, and the step-32 second branch with the step-16 second branch.

## Many-term height bounds and the counting obstruction

In `InternalEngineBeyondAbc.lean` (namespace `InternalEngine`), the height budget is linear in q, with relation size fixed by n for sums of n+1 terms. Consequently the defined `tangentExponent n q` has analytical growth O(q log(q+1)) for fixed n. The bounds require κ ≥ 2 raised to the tangent exponent, with n, q ≥ 1.

- `parameters`, `short_vector`, `osculating_of_budget`, `height_of_osculating`, `solve_budget` implement the parameter choice, short tangent, extension to the sum-zero hyperplane and height comparison.
- `sUnit_height` bounds the projective height of a vanishing sum over a number field under the finite support, equal valuation outside that support and no proper nonempty vanishing subsum hypotheses. Writing C = n choose 2 and N for the truncated count of the support, the bound is the maximum of `(C + 1/q) * N` and `C * N + loss n * max 1 (2^κ * degreeDiscrError F κ / entryBound n (budget n q))`.
- `integer_height` bounds the logarithm of each absolute coordinate for a primitive integral solution, using log R for any positive multiple R of the radical of the product.
- `power_sum_index` bounds the index of a zero of a power sum with no proper nonempty vanishing subsum, positive projective height of the bases, nonzero coefficients and valuation equalities for coefficients and bases outside the finite support.
- `window_cost`, `twoCentre_obstruction`, `jet_depth_required` constrain the two-centre Gibbs-count window, imply 2i < j and 2D < max(4, 2l+1)j, and force m = 2^l ≥ 2^(n+2) under the slope requirement.
- `three_interval_gain`, `pole_charge`, `shifted_count_obstruction`, `shifted_depth`, `raw_threshold_floor` use the three successive dyadic tail estimates and the charged pole majorant. At the shared shift D = 16d(l+3), with B = 16dp^m, the count and margin force 59d < j, so j(t+2) ≤ D forces 16(l+3) > 59(t+2). The raw threshold is bounded below by `2^(2^(2l+1))` for m = 2^l, base X ≥ 2 and multiplier R ≥ 1.

The final obstruction concerns the specified one-vector, two-centre count and its raw threshold. Other choices of auxiliary polynomial, threshold or argument are open. The asymptotic descriptions of the defined exponents are analytical consequences of their formulas.

## Four-point witness

`FiniteNonTreeWitness.lean` defines the cycle metric on `Fin 4`, with adjacent distances one and opposite distances two. The three pairing sums are 4, 2, 2, giving a unique maximum and slack two. The violation survives uniform perturbations of the distances by less than 1/2.

The namespace `FiniteNonTreeWitness` contains the following theorems.

- `explicitDist_self`, `explicitDist_symm`, `explicitDist_nonneg`, `explicitDistR_self`, `explicitDistR_symm`, `explicitDistR_nonneg` give the basic distance identities and inequalities over the rationals and reals.
- `dist_01`, `dist_02`, `dist_03`, `dist_12`, `dist_13`, `dist_23`, `triangle_inequality` certify the distance values and every triangle.
- `diagonal_sum`, `side_sum_1`, `side_sum_2`, `four_point_violation`, `violation_slack`, `max_attained_once` certify the strict four-point inequality and its margin.
- `stability_under_perturbation`, `not_tree_four_point`, `geometric_shadow` certify stability and the failure of `TreeFourPointCondition`.

The witness exhibits the metric inequality behind the upstream `Tensor.HasNonTreeFunctional K` existence theorem. Realisation of these particular distances by a tensor functional remains open here. The accompanying Python oracle checks finite rational examples, including a discrete log-volume search whose candidate distances need not satisfy the triangle inequality. Its multiplicative ratio is an arithmetic check on the explicit metric.

## Reproduction

Use Lean `v4.36.0`. The rational modules depend on the modified range in the public `AbcImproved` study at commit `cf04df1db9ca0b7366fb674a7a3a9ae52e796c8c`. The other two modules use the original upstream range. Compile and check the modules separately because the modified range reuses upstream declaration names.

From the root of this repository, with `UPSTREAM` set to a checkout of [lsernau/abc-lean](https://github.com/lsernau/abc-lean) at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` whose Lake libraries and packages have been built, run the following in Bash. The upstream checkout's `lake-manifest.json` pins its dependencies. To prepare it, use `lake exe cache get` and `lake build` in that checkout.

```bash
set -euo pipefail
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
study=studies/post-abc-internal-engine
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
ref=cf04df1db9ca0b7366fb674a7a3a9ae52e796c8c
git fetch --depth 1 https://github.com/Foundation-0/math0.git "$ref"
mkdir -p "$out/dependency" "$out/AbcImproved"
git archive "$ref" studies/abc-improved/lean/AbcImproved |
    tar -x -C "$out/dependency" --strip-components=3
export LEAN_PATH="$out:$UPSTREAM/.lake/build/lib/lean"
for lib in "$UPSTREAM"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
for name in Range Defs GluedSystem Pullback Vanishing OnLine Count Slope; do
    "$LEAN_SYSROOT/bin/lean" --root="$out/dependency" \
        -o "$out/AbcImproved/$name.olean" "$out/dependency/AbcImproved/$name.lean"
done
for name in RationalAbcStep16 RationalAbcStep32 InternalEngineBeyondAbc FiniteNonTreeWitness; do
    "$LEAN_SYSROOT/bin/lean" --root="$study" -o "$out/$name.olean" "$study/$name.lean"
    "$LEAN_SYSROOT/bin/leanchecker" -v "$name"
done
python3 -I -B "$study/finite_nontree_oracle.py" > "$out/normal.txt"
python3 -I -O -B "$study/finite_nontree_oracle.py" > "$out/optimised.txt"
python3 -I -B -W error "$study/finite_nontree_oracle.py" > "$out/strict.txt"
cmp "$out/normal.txt" "$out/optimised.txt"
cmp "$out/normal.txt" "$out/strict.txt"
```

## Attribution

The rational refinements and many-term engine build upon the Witt and Vojta infrastructure in [lsernau/abc-lean](https://github.com/lsernau/abc-lean) (Apache-2.0), and the rational modules extend the modified range and slope analysis of the public `AbcImproved` study. See [NOTICE](NOTICE) for the source revisions and upstream notices.
