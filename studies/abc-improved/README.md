# abc-improved

A maintained Lake package for sharpened explicit `abc` bounds and their effective Diophantine consequences, living in `Foundation-0/math0` as the ongoing home for that work. It consolidates two predecessor efforts — the sharpened bound with Erdős closures proposed in #190 and the effective Silverman / Hall–Pillai / Brocard consequences proposed in #196 — so the constants, the proofs that consume them, and the verification receipts move together in one tree.

## Lineage and attribution

The package pins [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at commit `6b1a33c` (Apache-2.0), a Lean rewriting of the public proof released by Alpöge et al. Upstream proves the explicit inequality `Theorems.abc_explicit`: for coprime positive integers with `a + b = c`, and every `n : ℕ`,

```
c ≤ exp(2^(2^(12n+89))) · rad(a·b·c)^(1 + 1/(n+1)).
```

This package reproves the inequality with the inner tower exponent tightened to `⌊23n/2⌋ + 84`, and proves in `lean/AbcImproved/Comparison.lean` that the resulting constant is strictly smaller than the upstream constant for every `n`. The nine proof modules under `lean/AbcImproved/` are modified copies of upstream files (`New.WittVanishing.*`, `New.Vojta.Abc.*`) with tightened constants; `Comparison.lean` and `Tuned.lean` are new. `Tuned.lean` proves the same inequality with a tabulated inner exponent `e(n)` for `n ≤ 12` (`75, 87, 99, 111, …`) from the same count and the same range constant; see the changelog for what changed and what did not. `PlainCount.lean` is new as well: it proves the case `n = 0` with the inner exponent `59` from a different count, in two Witt coordinates, and does not use the auxiliary polynomial of the other modules; two of its lemmas are copied from upstream `New.Vojta.Abc.SlopeTwo`. The copies reuse upstream names such as `Abc.abc_explicit_sharp`, so do not import an `AbcImproved` module and its matching upstream module in the same file. Statement signatures in `lean/Consequences/` follow `google-deepmind/formal-conjectures` (Apache-2.0). Full attribution is in `NOTICE`; the license is Apache-2.0 (see `LICENSE`).

## What was copied and what remains in place

This is a deliberate partial copy of already-merged #190 and #196, not a
move. The original trees and their CI stay in place so existing links, imports
and verification receipts continue to work. Use this package for the curated
sharpened chain and selected consequences; the older studies remain the sources
for the material not carried over here.

The #190 material left in `studies/abc-erdos-closures/` includes Erdős #977,
#935, #364 and #393; `FermatCatalanBealFromAbc`, `Erdos936Unconditional`,
`FCBridge`, `Wave4Factorial`, `SeedCatalytic`, `PQ07TightMoves`,
`PrintAxioms.lean` and `VERIFICATION_RECEIPT.md`.

The Effective modules still use the **upstream** constant, not the sharpened
one. Their conclusions inherit the validity of the upstream `abc` theorem;
they do not provide an independent proof of `abc`. The upstream Alpöge et al.
release is a publicly released Lean formalization, not a peer-reviewed result
for purposes of this study. The separate numeric comparison in
`Comparison.lean` only compares constants; the sharp inequality itself is
`Abc.abc_explicit_sharp`.

## Layout

| Path | Contents |
|---|---|
| `lean/AbcImproved.lean` | root facade: pure imports plus four `export`s, no theorems of its own |
| `lean/AbcImproved/` | the sharpened proof chain, 13 modules in all: the eleven of the original chain, plus `StableLevel.lean`, which explains the shape of the bound, and `PlainCount.lean`, the quadratic case from a count in two Witt coordinates |
| `lean/Effective/` | explicit quantitative consequences instantiating upstream `Theorems.abc_explicit` |
| `lean/Consequences/` | ABC-conditional Erdős closures; each theorem takes its `abc` hypothesis as an explicit argument |
| `scripts/` | exact-arithmetic Python checks of the numeric coefficients, of the certificate table of `Tuned.lean` and of the level statements of `StableLevel.lean`; and `verify_auxiliary_rank.py`, which solves the linear system of the auxiliary polynomial exactly for small parameters |

## Theorems

Status column: **sharp chain** = proved inside this package from the tightened constants, with no `abc` hypothesis; **via upstream `abc`** = unconditional in Lean but proved by instantiating `Theorems.abc_explicit` from `lsernau/abc-lean@6b1a33c`; **conditional** = the theorem takes an `AbcConjecture` / `FCAbc` hypothesis as an explicit argument.

| Theorem | File | Bound | Status |
|---|---|---|---|
| `Abc.abc_explicit_sharp`, `Abc.log_le_of_add_eq` | `lean/AbcImproved/Rational.lean` | coprime `a + b = c` ⟹ `c ≤ exp(2^(2^(⌊23n/2⌋+84))) · rad(abc)^(1+1/(n+1))` | sharp chain |
| `Abc.sharp_rat` | `lean/AbcImproved/Slope.lean` | `absLogHeight₁ x ≤ (1 + 1/(t+1)) · logRadical x + 2^(2^(⌊23t/2⌋+84))` for `x ∈ ℚ`, `x ≠ 0, 1` | sharp chain |
| `AbcImproved.abc_sharp_strictly_better_than_upstream` | `lean/AbcImproved/Comparison.lean` | `exp(2^(2^(⌊23n/2⌋+84))) < exp(2^(2^(12n+89)))` for every `n : ℕ` | sharp chain |
| `Abc.Tuned.abc_explicit_tuned`, `Abc.Tuned.log_le_of_add_eq`, `Abc.Tuned.sharp_rat` | `lean/AbcImproved/Tuned.lean` | coprime `a + b = c` ⟹ `c ≤ exp(2^(2^e(n))) · rad(abc)^(1+1/(n+1))` with `e(n) = 75, 87, 99, 111, 123, 135, 147, 158, 170, 182, 193, 205, 216` for `n = 0, …, 12` and `e(n) = ⌊23n/2⌋+84` for `n ≥ 13` (`Abc.Tuned.exponent`) | sharp chain |
| `Abc.Tuned.abc_quadratic` | `lean/AbcImproved/Tuned.lean` | coprime `a + b = c` ⟹ `c ≤ exp(2^(2^75)) · rad(abc)^2` | sharp chain |
| `Abc.Tuned.sharp_rat_of_certificate` | `lean/AbcImproved/Tuned.lean` | the height inequality with threshold `2^(2^e)` for any parameter tuple `(d, u, b, l)` and bounds `n`, `e` that satisfy six numerical side conditions | sharp chain |
| `Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight` | `lean/AbcImproved/Tuned.lean` | `(D − j) h < D (rad + avg δ) + (48 (D + j) + 2) h / r`, the slope step of `OnLine.lean` with the error its proof spends, and without `j < D` | sharp chain |
| `Abc.Tuned.exponent_le_closed_form`, `Abc.Tuned.exponent_add_five_le` | `lean/AbcImproved/Tuned.lean` | `e(n) ≤ ⌊23n/2⌋+84` for every `n`, and `e(n) + 5 ≤ ⌊23n/2⌋+84` for `n ≤ 12` | sharp chain |
| `Abc.Tuned.endpoint_certificate` | `lean/AbcImproved/Tuned.lean` | the tuple `(d, u, b, l, n, e) = (12, 981, 1, 9, 19, 75)` satisfies the six side conditions at `n = 0`, and its product `19616883228635332608000` lies strictly between `2^74` and `2^75` | sharp chain |
| `Abc.PlainCount.abc_quadratic`, `Abc.PlainCount.sharp_rat_two` | `lean/AbcImproved/PlainCount.lean` | coprime `a + b = c` ⟹ `c ≤ exp(2^(2^59)) · rad(abc)^2`; `absLogHeight₁ x ≤ 2 · logRadical x + 2^(2^59)` for `x ∈ ℚ`, `x ≠ 0, 1` | sharp chain |
| `Abc.PlainCount.exists_plain`, `Abc.PlainCount.exists_imitatesDifferential` | `lean/AbcImproved/PlainCount.lean` | for every prime `p` a polynomial `P ≠ 0` in the Witt coordinates `x₀, x₁` such that every term of `P(x)` and of `P(1 + x)` has weight `W` between `24 p` and `35 p` and `W + L ≤ 59 p` for its level `L`; it imitates the form `dx^24 x^11` in every chart with `e = 1` | sharp chain; `600 p + 30` unknowns against `2 · 300 p` conditions |
| `Abc.PlainCount.translate_mem_weightLE_add_levelWeight` | `lean/AbcImproved/PlainCount.lean` | a translation of Witt vectors does not raise the sum of the weight and the level of a jet polynomial | sharp chain |
| `Abc.PlainCount.sharp_rat_two_of_certificate`, `Abc.PlainCount.certificate` | `lean/AbcImproved/PlainCount.lean` | the height inequality with the factor `2` and threshold `2^(2^e)` for any chart cap `r` and bounds `n`, `e` that satisfy three numerical side conditions; `r = 1682`, `n = 17` give `e = 59`, and the product `436079146240512000` lies strictly between `2^58` and `2^59` | sharp chain |
| `Abc.StableLevel.IsStable.superadditive`, `Abc.StableLevel.IsStable.levelWeight_le` | `lean/AbcImproved/StableLevel.lean` | a level `lvl` on Witt coordinates that products over `𝔽_p[T]` keep has `p^j · lvl i + p^i · lvl j ≤ lvl (i + j)`; if also `p ≤ lvl 1` then `j p^j ≤ lvl j` | no `abc` bound; uses Mathlib's Witt vector identities |
| `Abc.StableLevel.isStable_levelWeight` | `lean/AbcImproved/StableLevel.lean` | the level `j p^j` of the upstream count is kept by products, so it is the least such level with `p ≤ lvl 1` | from upstream `WittVector.IsIsobaricWithPole.mul` |
| `Abc.StableLevel.IsStable.gibbsMeanWeight_le` | `lean/AbcImproved/StableLevel.lean` | for every such level and `β > 0` the Gibbs mean weight `∑_{j=1}^m p^j / (exp(β · lvl j) − 1)` is at most `(1 + log m) / β` | no `abc` bound |
| `silverman_non_wieferich_lower_bound`, `infinitely_many_non_wieferich`, `infinitely_many_non_wieferich_base2` | `lean/Effective/WieferichCount.lean` | at least `log X / (12 log a)` non-Wieferich primes `p ≤ X` for base `a` once `X ≥ X₀(a) = exp(12 · (2 log a + 4D/3))` with `D = 2^(2^101)`; hence infinitely many non-Wieferich primes | via upstream `abc` (at `n = 1`) |
| `effective_hall_explicit`, `hall_explicit_x`, `hall_conjecture` | `lean/Effective/HallPillai.lean` | `exp(−D n / r n) · x^(1/2 − 3/(n+2)) ≤ \|x³ − y²\|`, with `D n = 2^(2^(12n+89))`, `r n = 1 + 1/(n+1)`; weak Hall with an explicit positive constant for every `ε > 0` | via upstream `abc` |
| `weighted_pillai_explicit_bound`, `pillai_explicit_bound`, `pillai_finite` | `lean/Effective/HallPillai.lean` | `a^x − b^y = c ≠ 0` ⟹ `max(a^x, b^y) ≤ exp(36 · D 5) · \|c\|^42`; finitely many solutions for each `c` | via upstream `abc` |
| `brocard_explicit_bound`, `brocard_pairs_finite` | `lean/Effective/BrocardBound.lean` | `n! + 1 = m²` ⟹ `n ≤ 2^(2^101)`; finitely many Brocard pairs | via upstream `abc` (at `n = 1`) |
| `erdos_936_two_pow_add_one_of_abc` and three siblings | `lean/Consequences/ErdosPowerfulFromAbc.lean` | `{n : 2^n ± 1 powerful}` and `{n : n! ± 1 powerful}` are finite | conditional on `AbcConjecture` |
| `Erdos367.full_bound`, `erdos_367.variants.higher_full_parts_abc_two`, `erdos_367.variants.parts_i_of_abc` | `lean/Consequences/ErdosPowerfulBlocksFromAbc.lean` | products of full parts `B r` over consecutive blocks decay against `n^(1+ε)` | conditional on `FCAbc` |
| `Wave4.gap`, `Wave4.block_bound` | `lean/Consequences/Wave4ABC.lean`, `lean/Consequences/Wave4Block.lean` | a product over a consecutive block exceeds its radical by at most `n^(1+ε)` eventually | conditional on `FCAbc` |

The remaining `AbcImproved.*` modules (`Defs`, `GluedSystem`, `OnLine`, `Pullback`, `Range`, `Vanishing`, `Count`) are the supporting Witt-vanishing and auxiliary-polynomial machinery the sharp chain is built from.

## Verification

The path-scoped workflow checks the sharp and conditional libraries. The Effective library is outside that CI scope. See [the replay receipt](VERIFICATION_RECEIPT.md) for the exact commands and evidence. The Python scripts check the coefficient arithmetic, not Lean statements.

`AbcImproved.Tuned`, `AbcImproved.StableLevel` and `AbcImproved.PlainCount` were added after the report below. All three are in the `sharp` target of `scripts/check-package.sh` (build, `leanchecker -v`, axiom audit of eleven declarations); the receipt records the runs.

Scope of `PlainCount`. Its `59` is for the exponent `2` (`n = 0`) only: the count in two Witt coordinates needs `j / D` above about `0.4495`, the exponent `1 + 1/(n+1)` needs `j / D < 1/(n+2)`, and for `n ≥ 1` the two do not meet. Its charts have `e = 1`, which serves for `ℚ`; it is not a statement over number fields. That no pair `(D, j)` gives less than `59` with this count is checked by `scripts/verify_auxiliary_rank.py` for `D < 400`, not proved in Lean.

Two scope notes on `Tuned`. The floor `75` at `n = 0` is a statement about the certificate system, that is, about tuples that satisfy the six side conditions of `sharp_rat_of_certificate`; it is not a statement about other proofs. And two slopes should be kept apart: `e(n) ≤ ⌊23n/2⌋ + 84` is proved for every `n` (upper slope `23/2`, the v1 closed form, used for `n ≥ 13`), while every certificate needs `235 n + 387 ≤ 21 e` (lower slope `235/21 ≈ 11.19`). Whether certificates reach the lower slope for large `n` is open. The module docstring of `Tuned.lean` gives the argument for the floor.

Originally reported on `leanprover/lean4:v4.36.0`:

- `leanchecker -v` passes on all 17 theorem-bearing modules: the 10 `AbcImproved.*` modules including `Comparison`, the 3 `Effective.*` modules, and the 4 `Consequences.*` modules. The root `AbcImproved.lean` is a pure import/export facade and carries no theorems; an earlier layout that kept the comparison theorem inside the facade made `leanchecker` replay every module under the namespace prefix and segfault, which is why `Comparison.lean` is split out.
- `#print axioms` on the headline theorems reports only the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- A scan for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe` across the package finds zero occurrences.
- Both scripts in `scripts/` pass under three interpreter configurations each (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and contain no bare `assert`.

## Building

```sh
lake build                                             # fetches mathlib v4.36.0 and lsernau/abc-lean@6b1a33c per lake-manifest.json
lake env leanchecker -v AbcImproved.Comparison         # with leanchecker on PATH; repeat per module
python3 -I -B scripts/verify_brocard_bound.py
python3 -I -B scripts/verify_wieferich_threshold.py
python3 -I -B scripts/verify_tuned_certificates.py    # the table of Tuned.lean: least exponents, best in the search box, floor at n = 0
python3 -I -B scripts/verify_stable_level.py          # Witt sum and product polynomials for small p: which levels are kept
python3 -I -B scripts/verify_auxiliary_rank.py        # exact rank of the auxiliary system for m = 1, 2 and small p and the count of PlainCount.lean (about 90 s; --extended adds larger m = 2 cases, --grid-laws the laws of definiton#7)
```

## License

Apache-2.0. See `LICENSE` and `NOTICE` for the attribution to `lsernau/abc-lean@6b1a33c`, the Alpöge et al. release, and the Formal Conjectures authors.
