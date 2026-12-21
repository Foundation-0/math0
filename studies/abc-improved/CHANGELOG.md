# Changelog

Version ledger for the explicit `abc` constant and the package around it. `v0` is the upstream baseline, `v1` and `v2` are what this tree verifies, and the `v3+` items are planned, not started.

## v0 — upstream baseline (`lsernau/abc-lean@6b1a33c`, Apache-2.0)

- `Theorems.abc_explicit`: coprime positive `a + b = c` ⟹ `c ≤ exp(2^(2^(12n+89))) · rad(abc)^(1 + 1/(n+1))` for every `n : ℕ`.

## v1 — sharpened constant, consolidated package (this tree)

- Inner tower exponent tightened from `12n + 89` to `⌊23n/2⌋ + 84`: the explicit constant becomes `exp(2^(2^(⌊23n/2⌋+84)))`, proved strictly smaller than the upstream constant for every `n : ℕ` (`lean/AbcImproved/Comparison.lean`).
- Deliberately copied the sharpened chain and selected conditional consequences from merged #190, plus the Effective modules and scripts from merged #196. The original trees remain in place; the README lists the #190 material not carried over. Effective results still use the upstream theorem and constant.
- Verified on `leanprover/lean4:v4.36.0`: all 17 theorem-bearing modules pass `leanchecker -v`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`; zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`; both Python verifiers pass three interpreter configurations each.

## v2 — certificate-driven constants (`lean/AbcImproved/Tuned.lean`)

- `Abc.Tuned.abc_explicit_tuned`: coprime positive `a + b = c` ⟹ `c ≤ exp(2^(2^e(n))) · rad(abc)^(1 + 1/(n+1))`, with `e(n) = 75, 87, 99, 111, 123, 135, 147, 158, 170, 182, 193, 205, 216` for `n = 0, …, 12` and `e(n) = ⌊23n/2⌋ + 84` beyond (`Abc.Tuned.exponent`). Against v1 the table is lower by `9, 8, 8, 7, 7, 6, 6, 6, 6, 5, 6, 5, 6`. The case `n = 0` is `Abc.Tuned.abc_quadratic`: `c ≤ exp(2^(2^75)) · rad(abc)^2`.
- Three bookkeeping changes, no new mathematics. The count (`Abc.exists_aux`) and the range constant (`211815584`) are those of v1.
  1. The parameter tuple is chosen per `n`. `Abc.Tuned.sharp_rat_of_certificate` proves the height inequality for any `(d, u, b, l)` with `D = 16 d (l + 3)`, `j = u + 8 d + 1`, `r = b D`, `m = 2^l`, given six numerical side conditions; each table row is one call.
  2. The threshold is bounded from the exact product `n (2m + 7) · 211815584 · 4000 · r · (m + 1) ≤ 2^e`, with `bound ≤ 2^n`, instead of rounding each factor up to a power of two.
  3. The slope step is stated with the error its proof spends: `(48 (D + j) + 2) h / r` in place of `96 D h / r` (`Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight`). The proof in `OnLine.lean` pays `48 (D + j) ρ` from an excess `96 D ρ`; the new lemma keeps the difference. It does not need `j < D`.
- Every table entry is least for its certificate: a copy of the file with all thirteen entries lowered by one fails in all thirteen rows. For `n = 0` no tuple at all gives less than `75`. This is a floor within the certificate system (the six side conditions of `sharp_rat_of_certificate`), not for other proofs; `Abc.Tuned.endpoint_certificate` records the tuple that attains it, whose product is about `3.85 %` above `2^74`. The room condition forces `j > 89.52 d`, so the slope condition forces `l ≥ 9`; tuples with `d > 96` or `b > 256` then have `r > 18000` and a product above `2^76`; the rest are enumerated. For `n ≥ 1` the entries are the best with `d ≤ 96`, `b ≤ 256`. `scripts/verify_tuned_certificates.py` checks all of this in integer arithmetic and checks that its table is the one in the Lean file.
- What this says about the planned items below.
  - The range constant enters `log₂` of the threshold as a factor, so it only shifts `e(n)`: halving it lowers every entry by one, and no value of it changes the shape of the bound. At `n = 0` it accounts for `27.7` of the `74.1` bits; `4000 · (2m + 7)(m + 1)` accounts for `31`.
  - The count is scale-invariant in `d`: `D = 16 d (l + 3)` against `j > 89.52 d`, so only `ρ = j / (16 d)` matters, and `ρ → 5.595` as `d` grows. The slope of `e(n)` in `n` is `2ρ`, so its floor within the present count is about `11.19` (upstream `12`, v1 `11.5`).
  - The bound has three nested levels: a threshold `T` on the logarithmic height, `log₂ T` quadratic in the last Witt index `m`, and `m = 2^l` with `l` linear in `n` because the count gives a differential degree `D` that grows like `l = log₂ m`. A numeral can move `e(n)` but cannot remove a level. A level goes only if a count gives `j / D ≤ C / m^α` for some `α > 0`, in place of the present `j / D ≈ ρ / (l + 3)`.
- Two slopes, which are different statements. Upper: `e(n) ≤ ⌊23n/2⌋ + 84` for every `n` (`Abc.Tuned.exponent_le_closed_form`); beyond `n = 12` the table is this closed form. Lower: every certificate has `235 n + 387 ≤ 21 e`, so no certificate has slope below `235/21`. Whether certificates reach the lower slope for large `n` is not settled.

## v2.1 — why the degree is logarithmic (`lean/AbcImproved/StableLevel.lean`)

- No new bound for `abc`. The module explains the innermost level of the tower: the count of the upstream auxiliary polynomial weighs monomials by `exp(−β · level)` with the level `j p^j` on the Witt coordinate `j`, and the differential degree it affords is the mean weight under that law, a harmonic sum `≈ log m`.
- `Abc.StableLevel.IsStable.superadditive`: any level that Witt products keep has `p^j · lvl i + p^i · lvl j ≤ lvl (i + j)`, because `V^i[a] · V^j[b] = V^(i+j)[a^(p^j) b^(p^i)]` in characteristic `p`.
- `Abc.StableLevel.IsStable.levelWeight_le` and `Abc.StableLevel.isStable_levelWeight`: the upstream level `j p^j` is kept by products and is the least such level with `p ≤ lvl 1`.
- `Abc.StableLevel.IsStable.gibbsMeanWeight_le`: for every such level the Gibbs mean weight of the coordinates `1, …, m` is at most `(1 + log m) / β`. So no regrading of the coordinates turns the logarithm into a power of `m`.
- Not shown: a bound for the true rank of the linear system, which the count only estimates; and anything about levels with `lvl 1 = 0`. `scripts/verify_stable_level.py` checks in exact arithmetic, for `(p, m) = (2, 4), (3, 3), (5, 2)`, that the levels `κ_j p^j` kept by sums and products are exactly the nondecreasing ones with `κ_i + κ_j ≤ κ_(i+j)`, and that the level which charges only the coordinates `j > m / 2` is among them. With such a level the Gibbs factor does not pay for pole conditions in the low coordinates; whether they can be paid for otherwise is the open question behind the standing ambition below.

## v3+ — planned, not yet started

- Witt vanishing range: bring the `2^35`-scale range bottleneck identified in the upstream parameter analysis down to `2^k` for small `k`.
- Auxiliary polynomial sharpening: tighten the two-centre count parameters in `lean/AbcImproved/Count.lean`.
- Further effective Diophantine consequences, instantiating the sharpened constant in place of the upstream one.
- Standing ambition: collapse the double tower `exp(2^(2^(O(n))))` to `exp(2^(O(n)))`.
