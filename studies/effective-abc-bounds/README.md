# Effective Quantitative `abc` Consequences: Silverman, Hall, Pillai, Brocard

Three Lean 4.36.0 modules deriving explicit, quantitative consequences of the
`abc` conjecture, plus standalone exact Python verification scripts.

## Upstream dependency

All three modules import `Theorems.Abc` and `Theorems.Bridge.Radical` from
[`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Lean `4.36.0`), and apply the cached
theorem `Theorems.abc_explicit`. **They inherit the validity of that upstream
`abc` theorem and do not provide an independent proof of `abc`.** Every
conclusion below is conditional on `abc` exactly as formalised there.

## Reproduce the Lean build

Install [Elan](https://github.com/leanprover/elan) and run from the repository root:

```sh
cd studies/effective-abc-bounds
lake exe cache get Mathlib  # optional Mathlib build cache
lake build EffectiveAbcBounds
for module in WieferichCount HallPillai BrocardBound; do
  lake env leanchecker "$module" || exit 1
done
```

The checked-in Lake manifest pins Lean dependencies, including Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the `Arithmetic`
package at the upstream commit above. There is no local-checkout dependency.
The first build compiles the upstream `Theorems.Abc` dependency and can take
substantially longer than the three local modules. The replay commands cover
the named local modules, not a fresh replay of their full import closure.

`WieferichCount.lean` uses `Real.log_natCast_le_log_natCast` from abc-lean's
`Lib.Growth.Logarithm`, through `Theorems.Abc`'s transitive imports. This identifier is not provided by plain
Mathlib at the pinned revision; do not substitute a Mathlib-only build or a
stub of the upstream theorem for the commands above.

## What is genuinely upgraded relative to `lsernau/abc-lean`

The upstream repository already contains qualitative results
(`infinite_non_wieferich`, `hall`, `pillai`, `brocard_finite`). These modules
replace existence and finiteness statements with explicit closed-form bounds:

1. **`lean/WieferichCount.lean`** — Silverman's quantitative counting lower
   bound. For `a ≥ 2` and `X ≥ X₀(a) = exp(12 * (2 * log a + 4 * D / 3))` with
   `D = 2^(2^101)`, the number of primes `p ≤ X` with `p ∤ a` and
   `p² ∤ a^(p−1) − 1` satisfies `log X / (12 * log a) ≤ (primes a X).card`.
   Infinitude of non-Wieferich primes (including base 2) follows as a corollary
   of the count, not as a separate argument.
2. **`lean/HallPillai.lean`** — explicit closed-form bounds with full gcd
   normalisation, across nine exported theorems. Hall:
   `exp(−D_n / r_n) * x^(1/2 − 3/(n+2)) ≤ |x³ − y²|` for all positive `x, y`
   with `x³ ≠ y²`, where `D_n = 2^(2^(12n+89))` and `r_n = 1 + 1/(n+1)`; the
   weak Hall conjecture for every `ε > 0` follows by choosing `n`. Pillai and
   weighted Pillai: for `a^x − b^y = c ≠ 0` with `a, b, x, y ≥ 2` and
   `(x, y) ≠ (2, 2)`, `max(a^x, b^y) ≤ exp(36 * D_5) * |c|^42`, with the
   coefficient-sensitive form `max(A a^x, B b^y) ≤ exp(36 * D_5) * (A B |c|)^42`;
   finiteness of solution tuples follows.
3. **`lean/BrocardBound.lean`** — an explicit upper bound for Brocard's
   equation: every solution of `n! + 1 = m²` satisfies `n ≤ 2^(2^101)`, and the
   set of solution pairs `(n, m)` is finite. The known solutions
   `4!+1 = 5²`, `5!+1 = 11²`, `7!+1 = 71²` are consistent with the bound.

## Verification scope

- Each module compiled with Lean `4.36.0` (`lean -o`, exit `0`) and passed
  module-level `leanchecker -v` replay (exit `0`). A full transitive
  `--fresh` replay of the Mathlib + `abc-lean` closure was **not** rerun here;
  replay covers the three local modules only.
- `#print axioms` on every exported theorem reports exactly
  `[propext, Classical.choice, Quot.sound]` (some BrocardBound helper lemmas
  report subsets of these). Zero `sorry`, `admit`, custom `axiom` declarations,
  or `native_decide`.
- `scripts/verify_wieferich_threshold.py` checks the logarithmic coefficients
  (`log X₀ = 24 log a + 16 D`, slope `1/12`) symbolically and validates the
  row/column counting argument on small exact instances (37 rows, 2409 columns).
- `scripts/verify_brocard_bound.py` confirms the only Brocard solutions through
  `n = 200` are `(4, 5)`, `(5, 11)`, `(7, 71)`, checks the factorial lower
  bound `(⌊n/2⌋+1)^(n−⌊n/2⌋) ≤ n!` exactly, and verifies the logarithmic
  coefficients `(16, 12, 4)` behind `n ≤ 2^(2^101)`.
- Both scripts pass 3× R4 verification — `python3 -I -B`, `python3 -I -O -B`,
  `python3 -I -B -W error` — all exit `0`, with no bare `assert` statements
  (failures raise explicitly).

## Honest scope

The constants are astronomically large (`D = 2^(2^101)`); these are
effectivity statements, not usable numeric bounds. Nothing here proves `abc`,
determines whether non-Wieferich primes have positive density, or settles
Brocard's problem — the bound `n ≤ 2^(2^101)` leaves an enormous finite search
space untouched.
