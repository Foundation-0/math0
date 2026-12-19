# Unconditional Selberg non-integrality

A fully unconditional Lean 4.36.0 formalisation of the local arithmetic rigidity of Henriksson's degree-25 Selberg-class local factor. 42 theorems, standard Mathlib imports only, zero dependency on `abc` or any external conjecture.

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

**Sharp parameter bound.** If all roots lie on the unit circle then `-1 ≤ t ≤ 25/23` (`unit_circle_parameter_bound`). Outside this interval the intermediate value theorem on `Q_t` — using the explicit values above — produces an inner real root, and reciprocity an outer one.

**Integral collapse.** `P_t ∈ ℤ[X]` if and only if `t ∈ ℤ` (`integral_coefficients_iff`; the coefficient of `X` is `-t`). The integer parameters for which all roots lie on the unit circle are exactly `t ∈ {-1, 0, 1}` (`integer_parameter_iff`).

**Cyclotomic classification.** At `t = -1, 0, 1` the roots are roots of unity of order dividing 24, 25, 48 respectively (`root_of_unity_*`). The headline result is `integral_unit_circle_rigidity`.

**Non-integrality wall.** Every `t` with `1 < t ≤ 12/11` is non-integral (`nonintegral_window`). For strict tails: prime coefficients with `|t_p| < 1` that are eventually integral are eventually zero (`tail_eventually_zero`), so an unbounded nonzero tail forces infinitely many non-integral coefficients (`infinitely_many_nonintegral_prime_coeffs`).

**Finite-product core.** `∏_{p∈T} (1 - 1/p) > 0` for any finite set of primes `T` (`prod_one_sub_inv_prime_pos`).

## Rigidity contrast

The collapse of integral all-circle parameters to `t ∈ {-1, 0, 1}` sits in sharp contrast with Li & Zhang's `GL(2)` unramified-twist converse theorem ([arXiv:2612.25674v1](https://arxiv.org/abs/2612.25674v1)), where a much larger family of twists preserves the functional equation. Here the degree-25 anti-reciprocal shape leaves almost no room: integrality and the unit-circle condition together pin the parameter to three values.

## Scope

This is local and finite-product arithmetic only. It does not reprove analytic continuation of the Selberg class, nor the global construction of zeros off the critical line. Those remain open.

## Verification

- Lean `4.36.0` elaboration: exit `0`
- `leanchecker -v` on the compiled module: exit `0`
- `#print axioms` across all 42 theorems: confined to `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, `admit`, custom `axiom`, or `native_decide`
- Python exact-rational verifier (`scripts/verify_selberg_nonintegrality.py`): 3× R4 PASS under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`

## Files

- `lean/SelbergNonIntegrality.lean` — the Lean formalisation
- `scripts/verify_selberg_nonintegrality.py` — independent exact-rational Python cross-check (Sturm sequences, cyclotomic cases, sign changes)
