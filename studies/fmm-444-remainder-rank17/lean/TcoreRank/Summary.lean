import TcoreRank.Witness
import TcoreRank.Lower

/-!
# Summary

One statement collecting the verified bounds. `R_A(T) ≤ k` is `HasRank` (or `HasDyadicRank` over
`ℤ[1/2]`); a lower bound `k₀ ≤ R_A(T)` is stated as `∀ k, HasRank T k → k₀ ≤ k`.
-/

namespace TcoreRank

theorem summary :
    -- the split of the 4 × 4 matrix multiplication tensor
    (∀ a b c, T444 a b c = TA a b c + TB a b c) ∧
    -- exact rank equivalence `TB ≅ Tcore` over `ℤ`, `𝔽₂` and `ℤ[1/2]`
    (∀ k, HasRank TB k ↔ HasRank Tcore k) ∧
    (∀ k, HasRank (mapT IntHom.mod2 TB) k ↔ HasRank (mapT IntHom.mod2 Tcore) k) ∧
    (∀ k, HasDyadicRank TB k ↔ HasDyadicRank Tcore k) ∧
    -- upper bounds
    HasDyadicRank Tcore 16 ∧ HasDyadicRank TB 16 ∧
    HasRank Tcore 17 ∧ HasRank TB 17 ∧
    HasRank (mapT IntHom.mod2 Tcore) 17 ∧ HasRank (mapT IntHom.mod2 TB) 17 ∧
    HasRank T444 49 ∧
    -- lower bounds
    (∀ k, HasRank coreBin k → 14 ≤ k) ∧
    (∀ k, HasRank (mapT IntHom.mod2 Tcore) k → 14 ≤ k) ∧
    (∀ k, HasRank Tcore k → 14 ≤ k) ∧
    (∀ k, HasRank (mapT IntHom.mod2 TB) k → 14 ≤ k) ∧
    (∀ k, HasRank TB k → 14 ≤ k) :=
  ⟨T444_split, snf_rank_equiv_int, snf_rank_equiv_f2, snf_dyadic_equiv,
    tcore_dyadic_rank_le_16, tb_dyadic_rank_le_16,
    tcore_int_rank_le_17, tb_int_rank_le_17, tcore_f2_rank_le_17, tb_f2_rank_le_17,
    fmm444_int_rank_le_49,
    fun _ => coreBin_rank_ge_14, fun _ => tcore_f2_rank_ge_14, fun _ => tcore_int_rank_ge_14,
    fun _ => tb_f2_rank_ge_14, fun _ => tb_int_rank_ge_14⟩

end TcoreRank
