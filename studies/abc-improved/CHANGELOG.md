# Changelog

Version ledger for the explicit `abc` constant and the package around it. `v0` is the upstream baseline, `v1` is what this tree verifies, and the `v2+` items are planned, not started.

## v0 — upstream baseline (`lsernau/abc-lean@6b1a33c`, Apache-2.0)

- `Theorems.abc_explicit`: coprime positive `a + b = c` ⟹ `c ≤ exp(2^(2^(12n+89))) · rad(abc)^(1 + 1/(n+1))` for every `n : ℕ`.

## v1 — sharpened constant, consolidated package (this tree)

- Inner tower exponent tightened from `12n + 89` to `⌊23n/2⌋ + 84`: the explicit constant becomes `exp(2^(2^(⌊23n/2⌋+84)))`, proved strictly smaller than the upstream constant for every `n : ℕ` (`lean/AbcImproved/Comparison.lean`).
- Deliberately copied the sharpened chain and selected conditional consequences from merged #190, plus the Effective modules and scripts from merged #196. The original trees remain in place; the README lists the #190 material not carried over. Effective results still use the upstream theorem and constant.
- Verified on `leanprover/lean4:v4.36.0`: all 17 theorem-bearing modules pass `leanchecker -v`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`; zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe`; both Python verifiers pass three interpreter configurations each.

## v2+ — planned, not yet started

- Witt vanishing range: bring the `2^35`-scale range bottleneck identified in the upstream parameter analysis down to `2^k` for small `k`.
- Auxiliary polynomial sharpening: tighten the two-centre count parameters in `lean/AbcImproved/Count.lean`.
- Further effective Diophantine consequences, instantiating the sharpened constant in place of the upstream one.
- Standing ambition: collapse the double tower `exp(2^(2^(O(n))))` to `exp(2^(O(n)))`.
