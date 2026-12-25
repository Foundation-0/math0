# Selberg non-integrality: local arithmetic of Henriksson's degree-25 factor

A Lean 4.36.0 formalisation of local arithmetic facts about Henriksson's degree-25 local factor. 42 theorems, standard Mathlib imports only, no dependency on `abc` or any external conjecture. ("No external dependency" is about the imports; the tail theorems below carry explicit hypotheses.)

## The object

Henriksson's local polynomial ([hexagonmath.org/2612.03876v1](https://hexagonmath.org/2612.03876v1)):

```
P_t(X) = 1 - tX + tX^24 - X^25 = (1 - X) · Q_t(X)
```

with exact anti-reciprocity `X^25 · P_t(1/X) = -P_t(X)`. The factor `Q_t` is degree 24 and carries the arithmetic content.

## What is proved

**Explicit values of `Q_t`:**
- `Q_t(0) = 1`
- `Q_t(1) = 25 - 23t`
- `Q_t(-1) = 1 + t`

**Unit-circle control.** For `|t| ≤ 1` every root of `P_t` lies on the unit circle (`root_on_circle`), via the modulus identity `|1 - tX|² - |X - t|² = (1 - t²)(1 - |X|²)` together with reciprocity.

**Necessary parameter bound.** If all roots lie on the unit circle then `-1 ≤ t ≤ 25/23` (`unit_circle_parameter_bound`). This is a *necessary* condition only: outside this interval the intermediate value theorem on `Q_t` — using the explicit values above — produces an inner real root, and reciprocity an outer one. Lean does not prove the bound is attained: `root_on_circle` covers only `|t| ≤ 1`, so nothing in Lean shows all roots lie on the circle at `t = 25/23`. The endpoint check at `t = 25/23` (Sturm count: 11 interior roots, 1 boundary root of `Q_t`) is done only by the Python verifier, for that single rational value, and is not a Lean proof.

**Integral collapse.** `P_t ∈ ℤ[X]` if and only if `t ∈ ℤ` (`integral_coefficients_iff`; the coefficient of `X` is `-t`). The integer parameters for which all roots lie on the unit circle are exactly `t ∈ {-1, 0, 1}` (`integer_parameter_iff`).

**Cyclotomic classification.** At `t = -1, 0, 1` the roots are roots of unity of order dividing 24, 25, 48 respectively (`root_of_unity_*`). The headline result is `integral_unit_circle_rigidity`.

**Non-integrality wall.** Every `t` with `1 < t ≤ 12/11` is non-integral (`nonintegral_window`). For strict tails: for an arbitrary real sequence `t_p` indexed by primes, *assumed* to satisfy `|t_p| < 1`, being eventually integral forces being eventually zero (`tail_eventually_zero`); hence if infinitely many `t_p` are nonzero, infinitely many are non-integral (`infinitely_many_nonintegral_prime_coeffs`). Both are stated purely as hypotheses on the sequence `t_p`: nothing in Lean connects `t_p` to Henriksson's construction or to any Selberg-class function, so these are elementary lemmas about integers in `(-1, 1)`, not a statement about that construction.

**Finite-product core.** `∏_{p∈T} (1 - 1/p) > 0` for any finite set of primes `T` (`prod_one_sub_inv_prime_pos`).

## Rigidity contrast

The collapse of integral all-circle parameters to `t ∈ {-1, 0, 1}` sits in sharp contrast with Li & Zhang's `GL(2)` unramified-twist converse theorem ([arXiv:2612.25674v1](https://arxiv.org/abs/2612.25674v1)), where a much larger family of twists preserves the functional equation. Here the degree-25 anti-reciprocal shape leaves almost no room: integrality and the unit-circle condition together pin the parameter to three values.

## Scope

This is local and finite-product arithmetic only; its hypotheses (notably on the tail sequences) are stated above. It does not reprove analytic continuation of the Selberg class, nor the global construction of zeros off the critical line. Those remain open.

## Verification and CI

This study is its own Lake package: `lean/lakefile.toml`, `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), Mathlib pinned to the `v4.36.0` tag, and `lean/lake-manifest.json`. It is deliberately not part of `lean/Math0` or `catalog.json`: the repository root project pins Lean and Mathlib `v4.33.1` and its audit counts catalog statement checks. `.github/workflows/selberg-nonintegrality-ci.yml` runs on every change under this directory and:

1. installs the pinned toolchain and Mathlib cache, and checks `lean --version` is 4.36.0;
2. rejects `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque` in the Lean sources;
3. checks `lean/Audit.lean` has a `#print axioms` line for each of the 42 theorems;
4. runs `lake build` and `lake env lean Audit.lean`, failing unless every theorem reports no axioms or a subset of `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx` or a custom axiom fails the job);
5. runs `lake env leanchecker --fresh SelbergNonIntegrality`;
6. runs the Python verifier under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, requiring identical output.

The Lean file was written against Lean 4.36.0 by the author; earlier README text quoting local exit codes is replaced by the CI above, which is the repository's check. If it is red, the Lean claims are not established.

Reproduce locally (needs [elan](https://github.com/leanprover/elan)):

```bash
cd studies/selberg-nonintegrality/lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh SelbergNonIntegrality
cd ../scripts
for m in "-I -B" "-I -O -B" "-I -B -W error"; do python3 $m verify_selberg_nonintegrality.py; done
```

## Files

- `lean/SelbergNonIntegrality.lean` — the Lean formalisation
- `lean/Audit.lean` — `#print axioms` for every theorem, checked by CI
- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` — study-local pins
- `scripts/verify_selberg_nonintegrality.py` — exact-rational cross-check on samples: Sturm-sequence root counts at selected rational `t` (including the endpoint `t = 25/23`), cyclotomic cases and integer sign changes. It does not check the tail, finite-product or integral-coefficients theorems, so it is a spot check of the polynomial facts, not an independent verification of the file.
