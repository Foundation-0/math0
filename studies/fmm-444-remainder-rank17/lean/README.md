# TcoreRank: rank bounds for the 4 × 4 remainder core in Lean

This package checks rank bounds for an 8 × 8 × 8 integer tensor `Tcore`. The tensor comes from a
split of the 4 × 4 matrix multiplication tensor. The development uses only the Lean 4.37.1 core
library (no Mathlib). Every declaration in namespace `TcoreRank` depends on no axiom beyond
`propext` and `Quot.sound`: no `sorry`, no `Classical.choice`, no `native_decide`, no compiler
trust axioms and no custom axioms.

## Objects

* `T444`: the 4 × 4 matrix multiplication tensor on `Fin 16 × Fin 16 × Fin 16`.
* `TA`: the sum of 32 fixed integer products.
* `TB = T444 - TA`: the remainder.
* `Tcore`: `TB` restricted to eight selected indices in each slot.

Rank is expressed by two predicates.

* `HasRank T k`: `T` is a sum of `k` rank-one tensors over the coefficient ring of `T`, so rank
  at most `k`. Over `𝔽₂` the tensor is `mapT IntHom.mod2 T`.
* `HasDyadicRank T k`: some `2^e T` is a sum of `k` integer rank-one tensors, which is rank at
  most `k` over `ℤ[1/2]`.

## What is proved

All statements below are bundled in `TcoreRank.summary` (file `TcoreRank/Summary.lean`).

| Statement | Lean name |
|---|---|
| `T444 = TA + TB` entrywise | `T444_split` |
| `HasRank TB k ↔ HasRank Tcore k` over `ℤ` | `snf_rank_equiv_int` |
| the same over `𝔽₂`, and over every commutative ring with a map from `ℤ` | `snf_rank_equiv_f2`, `snf_rank_equiv` |
| the same over `ℤ[1/2]` | `snf_dyadic_equiv` |
| `R_{ℤ[1/2]}(Tcore) ≤ 16` and `R_{ℤ[1/2]}(TB) ≤ 16` | `tcore_dyadic_rank_le_16`, `tb_dyadic_rank_le_16` |
| the 16 dyadic products have odd first and second factors | `dyadic16_odd` |
| `R_ℤ(Tcore) ≤ 17` and `R_ℤ(TB) ≤ 17` | `tcore_int_rank_le_17`, `tb_int_rank_le_17` |
| `R_{𝔽₂}(Tcore) ≤ 17` and `R_{𝔽₂}(TB) ≤ 17` | `tcore_f2_rank_le_17`, `tb_f2_rank_le_17` |
| `R_ℤ(T444) ≤ 49`, by an explicit 49-product integer formula | `fmm444_int_rank_le_49` |
| `14 ≤ R_{𝔽₂}(Tcore)` | `coreBin_rank_ge_14`, `tcore_f2_rank_ge_14` |
| `14 ≤ R_ℤ(Tcore)`, `14 ≤ R_{𝔽₂}(TB)`, `14 ≤ R_ℤ(TB)` | `tcore_int_rank_ge_14`, `tb_f2_rank_ge_14`, `tb_int_rank_ge_14` |

So in Lean: `14 ≤ R_{𝔽₂}(Tcore) ≤ R_ℤ(Tcore) ≤ 17`, `R_{𝔽₂}(Tcore) ≤ 17` and
`R_{ℤ[1/2]}(Tcore) ≤ 16`, with the same bounds for `TB`.

## How the proofs work

Rank equivalence. An integer 16 × 8 embedding `P_m` and the selection `Q_m` satisfy
`Q_m P_m = I`, `Tcore = (Q₀ ⊗ Q₁ ⊗ Q₂) TB` and `TB = (P₀ ⊗ P₁ ⊗ P₂) Tcore`. Contraction never
increases rank, so `TB` and `Tcore` have equal rank over every target ring.

Upper bounds. Explicit product lists are checked against the tensors entry by entry with kernel
`decide`. The 17 integer products have entries of absolute value at most two. The 16 dyadic
products sum to `4 Tcore`.

Lower bound 14, slices. Write `x ∈ 𝔽₂⁸` as a byte, bit `i` being coordinate `i`. The plane
`span{3, 20, 165}` has seven nonzero points. At each of them the contraction `Tcore(x, ·, ·)` is
an invertible 8 × 8 matrix over `𝔽₂`; the inverses are checked in the kernel.

Lower bound 14, weights. A general lemma (`slice_rank_le_weight`) shows that a decomposition with
first factors `a_r` must then have at least 8 indices with `⟨a_r, x⟩ = 1` for each such `x`.

Lower bound 14, counting. A linear functional equals one at no more than four of the seven
points, so `7 · 8 ≤ 4 k`, giving `k ≥ 14`. The integer bound follows by reducing a decomposition
modulo two.

## Why the lower bound stops at 14

The argument above averages slice-rank weight bounds in the first slot. During formalization we
computed what this family of constraints can give at best.

For the first slot, the linear programming relaxation of all slice-rank weight constraints has
optimum 14. So 14 is the limit of any averaging argument built from them, and the plane above
reaches it.

The integer version of the same constraints is satisfied by a multiset of 16 functionals, so even
an exact combinatorial use of first-slot slice ranks cannot reach 17.

Closing the gap from 14 to the exact value `R_{𝔽₂}(Tcore) = 17`, that is, excluding 15 and 16
binary products, is not part of this Lean proof. It belongs to the companion exact SAT and Z3
refutation in the parent study (`studies/fmm-444-remainder-rank17/`). This package proves nothing
about it.

## Files

| File | Contents |
|---|---|
| `TcoreRank/Basic.lean` | finite sums, tensors, `HasRank`, contraction lemmas |
| `TcoreRank/Data.lean` | integer data: the 32 fixed products, tables, witnesses |
| `TcoreRank/Model.lean` | `T444`, `TA`, `TB`, `Tcore` |
| `TcoreRank/Field.lean` | the field `𝔽₂`, ring maps from `ℤ`, rank transfer along them |
| `TcoreRank/SNF.lean` | rank equivalence of `TB` and `Tcore` over `ℤ`, `𝔽₂`, `ℤ[1/2]` |
| `TcoreRank/Witness.lean` | the 16, 17 and 49 product witnesses |
| `TcoreRank/Lower.lean` | the binary lower bound 14 |
| `TcoreRank/Summary.lean` | the bundled statement `TcoreRank.summary` |
| `AxiomAudit.lean` | sweeps every constant in `TcoreRank` with `collectAxioms` |

## Checking

With the Lean 4.37.1 toolchain (`lean-toolchain`):

```
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh TcoreRank
sha256sum -c SHA256SUMS
```

`AxiomAudit.lean` fails with an error if any constant in the namespace uses an axiom other than
`propext` and `Quot.sound`.
