# Post-abc internal engine

**Status.** The Lean modules are written against Lean `v4.36.0` and the pinned upstream revisions below. They have not been compiled in CI: this repository's workflow for this study replays only the pure-Python oracle (three isolated modes plus checksums). The Lean build is a manual recipe (see Reproduction). The two failing Nat comparison proofs identified in independent review have been replaced with the suggested exhaustive modulo-16 split. A fresh full-module Lean/Mathlib build and axiom audit remain pending; no new compilation or axiom receipt is claimed in this revision. Validity of everything here is relative to the imported abc-lean revision and to `studies/abc-improved`; this study does not re-audit them.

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

The second branch at step 32 beats the corresponding step-16 branch for every t ≥ 4464, as proved by `RationalAbcStep32.strict`. That comparison is between the second branches only. On the full minima, `RationalAbcStep32.exponent_lt_step16` shows step 32 is strictly better for every t ≥ 4462; below that the comparison is mixed (checked numerically: step 32 is strictly worse for some t ≤ 4445, and only occasionally better for 4451 ≤ t ≤ 4461). So the practical gain of the 181/16 slope appears only at astronomically large t, around 4450 and beyond. The step-16 slope claim is stated by `RationalAbcStep16.second_branch_lt_first` (the 91n/8+84 branch is strictly below the 23n/2+82 branch for n ≥ 20, and `exponent_eq_second` shows it is the minimum for n ≥ 17; with natural-number division the branches tie at n = 17 and 19). Both proofs use depth l = ⌈2874(t+2)/512⌉ − 3 and bound the two linear factors by a factor of four in each induction step. For an even step size k, the analytical slope obtained by allowing a depth increment of ⌈2874k/512⌉ and two bits for those factors is (2⌈2874k/512⌉ + 2)/k. Its infimum as k grows is 1437/128 = 11.2265625. The Lean results here certify the two finite steps. The infimum describes the asymptotic slope of the counting estimate, with a step-dependent intercept and initial-case obligations.

Both rational files define `depth`, `exponent` and `factor`, and prove the following seven theorems in their respective namespaces. The step-16 file adds `exponent_eq_second` and `second_branch_lt_first`, and the step-32 file adds `exponent_lt_step16`.

- `factor_le`, `power_le`, `threshold` bound the polynomial factors, the full exponent of the threshold base and the resulting doubly exponential height allowance.
- `rational_height`, `log_le_of_add_eq`, `abc_explicit` carry this allowance from rational heights to the integer abc inequality.
- `strict` at step 16 shows only that the step-16 exponent is below the previous slope-23/2 exponent `23n/2+84` (this already follows from the first branch of the minimum, so it records the intercept change 84 to 82 and not the slope). At step 32 `strict` compares the second branches of steps 32 and 16.

## Many-term height bounds and the counting obstruction

In `InternalEngineBeyondAbc.lean` (namespace `InternalEngine`), the height budget is linear in q, with relation size fixed by n for sums of n+1 terms. Consequently the defined `tangentExponent n q` has analytical growth O(q log(q+1)) for fixed n. This describes the exponent only: the additive constants in `sUnit_height` and `integer_height` involve 2^κ with κ ≥ 2^(tangentExponent), which is doubly exponential in q log q, so these are not polynomial-quality height constants. The bounds require κ ≥ 2 raised to the tangent exponent, with n, q ≥ 1.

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

The four-cycle is the textbook non-tree metric. `FiniteNonTreeWitness.lean` imports only Mathlib and does not use the upstream `Tensor.HasNonTreeFunctional K` definition. The connection to that upstream theorem is by prose only, and realisation of these particular distances by a tensor functional remains open here.

The accompanying Python oracle (`finite_nontree_oracle.py`) checks, in exact rational arithmetic: (T1) two L1 valuation-distance examples, one satisfying the four-point condition and one (`[1,2,3,6]` over primes 2, 3) giving exactly the C4 metric, so valuation distances are not tree-like in general; (T2) the explicit metric violation; (T3) one log-volume label set, recorded as a non-example (no violation, triangle inequality fails); (T4) a search over log-volume candidate distances that finds four-point violations without requiring the triangle inequality, so it is not evidence about metrics; (T5) the ratio 2^slack = 4 derived from T2; (T6) all 2^6 corner perturbations at four values of ε < 1/2 (256 cases), asserting the four-point violation persists in every one (the triangle inequality is counted separately and is not claimed).

## Reproduction

Use Lean `v4.36.0`. The rational modules depend on the modified range in `studies/abc-improved`, which is on `main` as of commit `e9e3b1fa9aa70091d77058950a9a2271e1ce035a` (PR #199, squash-merged; the PR-branch commit `cf04df1` that earlier revisions pinned is not on `main`). If `studies/abc-improved` changes later, re-pin `ref` below to a commit whose `studies/abc-improved/lean/AbcImproved` you have checked. The other two modules use the original upstream range. Compile and check the modules separately because the modified range reuses upstream declaration names.

From the root of this repository, with `UPSTREAM` set to a checkout of [lsernau/abc-lean](https://github.com/lsernau/abc-lean) at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` whose Lake libraries and packages have been built, run the following in Bash. The upstream checkout's `lake-manifest.json` pins its dependencies. To prepare it, use `lake exe cache get` and `lake build` in that checkout.

```bash
set -euo pipefail
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
study=studies/post-abc-internal-engine
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
ref=e9e3b1fa9aa70091d77058950a9a2271e1ce035a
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
(cd "$study" && sha256sum -c SHA256SUMS)
python3 -I -B "$study/finite_nontree_oracle.py" > "$out/normal.txt"
python3 -I -O -B "$study/finite_nontree_oracle.py" > "$out/optimised.txt"
python3 -I -B -W error "$study/finite_nontree_oracle.py" > "$out/strict.txt"
cmp "$out/normal.txt" "$out/optimised.txt"
cmp "$out/normal.txt" "$out/strict.txt"
```

## Attribution

The rational refinements and many-term engine build upon the Witt and Vojta infrastructure in [lsernau/abc-lean](https://github.com/lsernau/abc-lean) (Apache-2.0), and the rational modules extend the modified range and slope analysis of the public `AbcImproved` study. See [NOTICE](NOTICE) for the source revisions and upstream notices.

## CI

`.github/workflows/post-abc-internal-engine-ci.yml` runs on Python 3.11, 3.12 and 3.13: `sha256sum -c SHA256SUMS`, then the oracle in the three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical output required. There is no Lean job: the build needs the pinned Mathlib and the abc-lean package built locally, plus the manual two-step compilation above because the modified range reuses upstream declaration names. No `lakefile.toml` or `lean-toolchain` is provided for this study.
