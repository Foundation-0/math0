# Witt carry versus degree-one border rank

This folder compares two ways of building a 3-tensor `E` over the field `F_p` from a fixed number `Δ` of rank-one pieces that cancel at the first order.

1. **Mod `p²` lifting.** `E` is in `L_Δ(p)` when some integer vectors give `∑ a_s ⊗ b_s ⊗ c_s ≡ p·E (mod p²)`.
2. **Degree-one border rank.** `E` is in `B_Δ(p)` when the same equation holds over the dual numbers `F_p[ε]/(ε²)`, with `ε` in place of `p`.

The only difference is the "carry". When you add integers that lift a sum which is zero mod `p`, the result is `p` times a tensor `κ(U)`.

Over the dual numbers there is no carry. So the fibre of `L_Δ(p)` above a cancelling tuple `U` is the shifted set `κ(U) + T(U)`, while the fibre of `B_Δ(p)` is the linear space `T(U)`.

Here `T(U)` is the tangent space: every tensor `∑ (a'_s ⊗ v_s ⊗ w_s + u_s ⊗ b'_s ⊗ w_s + u_s ⊗ v_s ⊗ c'_s)`.

## Result in one paragraph

We searched for a cancelling tuple whose carry escapes its tangent space, and found none. In every case we enumerated, `κ(U)` lies in `T(U)`.

By the lifting criterion proved in Lean, this gives `L_Δ(p) = B_Δ(p)` on every enumerated range. The Lean library proves the general reduction and the case `Δ = 1` for every prime and every shape.

It does not prove `Δ = 2` or `Δ = 3`, and it does not prove the statement for all `Δ`. That general statement stays open. The census below supports it.

## What is proved in Lean

The Lean library uses only the core library (Lean `v4.37.1`, no packages, no Mathlib). It contains no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Integers stand for field elements, and congruence mod `p` or mod `p²` is written as divisibility.

| Theorem | Statement |
|---|---|
| `lift_expand` | `∑ (u + p a)(v + p b)(w + p c) = ∑ u v w + p · tan + p² · R` |
| `witt_carry_coset_well_defined` | Changing the lift of a cancelling tuple moves its carry only by a tangent vector, mod `p`. So the class `[κ(U)]` in `F_p^{n1×n2×n3} / T(U)` is well defined. |
| `reach_iff_coset` | `E ∈ L_Δ(p)` exactly when `E − κ(U) ∈ T(U)` for some cancelling integer tuple `U` (for `p ≠ 0`). |
| `border_iff_fiber` | `E ∈ B_Δ(p)` exactly when `E ∈ T(U)` for some cancelling tuple `U`. |
| `reach_iff_border_of_carry_trivial` | If every cancelling `Δ`-tuple has `κ(U) ∈ T(U)`, then `L_Δ(p) = B_Δ(p)`. |
| `rank_le_reach`, `rank_le_border` | Every tensor of rank at most `Δ` lies in both sets. (Use `a_s = p·a`, or `u_s = 0` with `ε a'`.) |
| `carry_trivial_one` | For `Δ = 1` and any prime `p`, every cancelling tuple has `κ(U) ∈ T(U)`. |
| `reachModP2_iff_borderRank1_one` | `L_1(p) = B_1(p)` for every prime `p` and every shape. |
| `carry_nonzero_example` | The carry tensor itself can be nonzero while its class is zero (`p = 2`, `x₁ = x₂`). |

Primes enter through `EuclidPrime p`: `p > 1` and `p ∣ x·y` implies `p ∣ x` or `p ∣ y`.

Every headline theorem depends on a subset of `propext`, `Classical.choice` and `Quot.sound` (see `lean/PrintAxioms.lean`).

## What the computer search found

A rank-one tensor that is zero mod `p` because one factor is zero can be lifted with that factor equal to zero. It then adds nothing to the carry and only enlarges `T(U)`.

So it is enough to test tuples of nonzero rank-one tensors, for every smaller `Δ` as well. For `p = 2` the first tensor can be fixed to `e₁ ⊗ e₁ ⊗ e₁`, because the class is unchanged by invertible changes of basis.

| Shape | `p` | `Δ` tested | Cancelling multisets | Nonzero classes |
|---|---|---|---|---|
| 2x2x2 | 2 | 2 to 7 | 24,466 in total | 0 |
| 2x2x3 | 2 | 2 to 6 | 28,847 in total | 0 |
| 2x3x3 | 2 | 2 to 6 | 146,694 in total | 0 |
| 3x3x3 | 2 | 2 to 6 | 612,369 in total | 0 |
| 2x2x2 | 3 | 2 to 6 | 323,572 in total | 0 |
| 2x2x3 | 3 | 2 to 5 | 92,737 in total | 0 |
| 2x2x2 | 5 | 2 to 4 | 7,512 in total | 0 |

The full list is in `data/census.txt`. The `p = 3` and `p = 5` rows fix the first tensor in the same way.

For `p = 2` the carry has a simple form. With 0/1 lifts, `κ(U)` at an entry is the second elementary symmetric function `e₂` of the rank-one terms at that entry.

For `Δ = 4` this gives `κ ≡ e₂(x₁, x₂, x₃) (mod T(U))`, because `x₄` itself lies in `T(U)`. Even this quadratic carry was always absorbed.

## Independent check

`src/verify.py` shares no code with the search scripts. It does two things.

**Part A** builds both sets straight from their definitions, as sums of rank-one tensors over `Z/p²` and over `F_p[ε]/(ε²)`. They are equal for 2x2x2 with `p = 2` and `Δ = 1, 2, 3` (sizes 28, 244, 256), for 2x2x2 with `p = 3` and `Δ = 1, 2` (sizes 129, 5697), and for 1x2x3 with `p = 2` and `Δ = 1, 2, 3`.

**Part B** enumerates every cancelling multiset of nonzero rank-one tensors with no symmetry reduction. It uses lifts in `{p, ..., 2p − 1}`, which differ from the search scripts. It finds no nonzero class for 2x2x2 (`p = 2`, `Δ ≤ 5`; `p = 3`, `Δ ≤ 4`) and 2x2x3 (`p = 2`, `Δ ≤ 4`).

The script uses only the standard library and has no bare `assert`. Its output is identical under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Limits

- Lean proves equality only for `Δ = 1`. For `Δ = 2, 3` and above, the evidence is the finite census on the shapes listed.
- No separating tensor exists in the tested ranges, so there is no minimal witness to report.
- The general question stays open: is `κ(U) ∈ T(U)` for every cancelling tuple, every `Δ` and every prime?

## How to reproduce

```
cd lean
lake build --wfail
lake env lean PrintAxioms.lean
lake env leanchecker --fresh -v WittCarryBorderRank
cd ../src
python3 -I -B verify.py
python3 -I -B census_f2.py 3x3x3 5
python3 -I -B census_fp.py 2x2x2 3 4
```
