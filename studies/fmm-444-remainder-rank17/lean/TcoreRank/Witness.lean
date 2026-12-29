import TcoreRank.SNF

/-!
# Upper bounds from explicit products

* 17 integer products for the core, with entries of absolute value at most two;
* their images under the embeddings give 17 products for `TB` and, with the 32 fixed products,
  an explicit 49-product integer formula for 4 × 4 matrix multiplication;
* reduction modulo two gives 17 binary products;
* 16 integer products whose sum is `4 Tcore`, the projections of the 16 fractional products of
  the source formula, give rank at most 16 over `ℤ[1/2]`.
-/

namespace TcoreRank

open Lean.Grind

/-- The 17 integer products sum to the core on all 512 entries. -/
theorem int17_sum : ∀ i j l : Fin 8, (tab Data.coreTable : Tensor Int 8 8 8) i j l =
    fsum 17 (fun r => fac Data.int17 0 r i * fac Data.int17 1 r j * fac Data.int17 2 r l) := by
  decide +kernel

theorem tcore_int_rank_le_17 : HasRank Tcore 17 :=
  ⟨fac Data.int17 0, fac Data.int17 1, fac Data.int17 2, fun i j l => by
    rw [Tcore_table]; exact int17_sum i j l⟩

/-- Every factor entry of the 17 products, and of their ambient images, lies in `{-2, …, 2}`. -/
theorem int17_height : Data.int17.all (fun t => t.all (fun v => v.all (fun x => x.natAbs ≤ 2))) ∧
    Data.formula49.all (fun t => t.all (fun v => v.all (fun x => x.natAbs ≤ 2))) := by decide

theorem tb_int_rank_le_17 : HasRank TB 17 := (snf_rank_equiv_int 17).mpr tcore_int_rank_le_17

theorem tcore_f2_rank_le_17 : HasRank (mapT IntHom.mod2 Tcore) 17 :=
  tcore_int_rank_le_17.map IntHom.mod2

theorem tb_f2_rank_le_17 : HasRank (mapT IntHom.mod2 TB) 17 := tb_int_rank_le_17.map IntHom.mod2

/-! ## The 49-product formula -/

/-- Its first 32 products are the fixed integral products. -/
theorem formula49_head : Data.formula49.take 32 = Data.termsA := by decide

/-- Its last 17 products are the embedded core products. -/
theorem formula49_tail : ∀ m : Fin 3, ∀ r : Fin 17, ∀ a : Fin 16,
    fac Data.formula49 m.val ⟨32 + r.val, by
      have := r.isLt; exact Nat.add_lt_add_left this 32⟩ a =
      mulVec (embedM m.val) (fac Data.int17 m.val r) a := by decide +kernel

/-- The 49 products sum to the matrix multiplication tensor on all 4,096 entries. -/
theorem formula49_sum : ∀ a b c, T444 a b c =
    fsum 49 (fun r => fac Data.formula49 0 r a * fac Data.formula49 1 r b *
      fac Data.formula49 2 r c) := by decide +kernel

theorem fmm444_int_rank_le_49 : HasRank T444 49 :=
  ⟨fac Data.formula49 0, fac Data.formula49 1, fac Data.formula49 2, formula49_sum⟩

theorem T444_split : ∀ a b c, T444 a b c = TA a b c + TB a b c := by
  intro a b c
  show T444 a b c = TA a b c + (T444 a b c - TA a b c)
  rw [Int.add_comm, Int.sub_add_cancel]

/-! ## Sixteen dyadic products -/

/-- Four times the core is a sum of 16 integer products. -/
theorem dyadic16_sum : ∀ i j l : Fin 8, 4 * (tab Data.coreTable : Tensor Int 8 8 8) i j l =
    fsum 16 (fun r => fac Data.dyadic16 0 r i * fac Data.dyadic16 1 r j *
      fac Data.dyadic16 2 r l) := by decide +kernel

/-- In each of the 16 products the first and second factors have an odd entry, so dividing them
by two leaves genuinely dyadic factors and the exponent two cannot be lowered term by term. -/
theorem dyadic16_odd : Data.dyadic16.all (fun t =>
    ((lget t 0 []).any fun x => !decide (x % 2 = 0)) &&
      ((lget t 1 []).any fun x => !decide (x % 2 = 0))) := by
  decide

theorem tcore_dyadic_rank_le_16 : HasDyadicRank Tcore 16 :=
  ⟨2, fac Data.dyadic16 0, fac Data.dyadic16 1, fac Data.dyadic16 2, fun i j l => by
    show 2 ^ 2 * Tcore i j l = _
    rw [Tcore_table]; exact dyadic16_sum i j l⟩

theorem tb_dyadic_rank_le_16 : HasDyadicRank TB 16 :=
  (snf_dyadic_equiv 16).mpr tcore_dyadic_rank_le_16

/-- The same bound for `TB` directly from the 16 fractional products of the source formula,
with their first two factors doubled. -/
theorem ambient16_sum : ∀ a b c : Fin 16, 4 * (tab Data.tbTable : Tensor Int 16 16 16) a b c =
    fsum 16 (fun r => fac Data.ambient16 0 r a * fac Data.ambient16 1 r b *
      fac Data.ambient16 2 r c) := by decide +kernel

end TcoreRank
