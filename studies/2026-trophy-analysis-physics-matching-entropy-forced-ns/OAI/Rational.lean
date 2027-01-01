import OAI.Oracle

namespace OAI.BalancedTransport.RationalCoding
noncomputable section

theorem ratNeg : Computable (fun q : ℚ => -q) :=
  (ratMul.comp (.const (-1)) Computable.id).of_eq fun _ => neg_one_mul _

theorem ratSub : Computable₂ (fun a b : ℚ => a - b) :=
  .mk <| (ratAdd.comp Computable.fst (ratNeg.comp Computable.snd)).of_eq
    fun _ => (sub_eq_add_neg ..).symm

theorem ratNat : Computable (fun n : ℕ => (n : ℚ)) := by
  refine (Computable.nat_rec (h := fun (_ : ℕ) (s : ℕ × ℚ) => s.2 + 1)
    Computable.id (.const 0) (.mk (ratAdd.comp (Computable.snd.comp Computable.snd)
      (.const 1)))).of_eq ?_
  intro n
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => rw [Nat.cast_succ, ← ih]; rfl

theorem invNat : Computable (fun a : ℕ => (a:ℚ)⁻¹) := by
  refine (Computable.nat_casesOn (h := fun (_ : ℕ) (k : ℕ) => (1:ℤ) / (↑(k + 1):ℚ))
    Computable.id (.const 0) (.mk (ratConstruct.comp (.const 1) Computable.snd))).of_eq ?_
  rintro (_ | n)
  · simp
  · simp

theorem invInt : Computable (fun a : ℤ => (a:ℚ)⁻¹) := by
  refine (ratSub.comp (invNat.comp intPos.to_comp) (invNat.comp intNeg.to_comp)).of_eq ?_
  intro z
  by_cases h : 0 ≤ z
  · simp [Int.toNat_eq_zero.mpr (neg_nonpos.mpr h)]
    exact_mod_cast Int.toNat_of_nonneg h
  · have h' : 0 ≤ -z := by omega
    simp [Int.toNat_eq_zero.mpr (le_of_not_ge h)]
    have hc : ((-z).toNat : ℚ) = ((-z:ℤ) : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h'
    rw [hc, Int.cast_neg, inv_neg, neg_neg]

theorem ratInv : Computable (fun a : ℚ => a⁻¹) := by
  refine (ratMul.comp (ratNat.comp den) (invInt.comp num)).of_eq ?_
  intro q
  rw [← div_eq_mul_inv, ← inv_div, Rat.num_div_den]
theorem ratDiv : Computable₂ (fun a b : ℚ => a / b) :=
  .mk <| (ratMul.comp Computable.fst (ratInv.comp Computable.snd)).of_eq
    fun _ => (div_eq_mul_inv ..).symm

theorem ratPow : Computable₂ (fun q : ℚ => fun n : ℕ => q ^ n) := by
  refine .mk <| (Computable.nat_rec (h := fun (p : ℚ × ℕ) (s : ℕ × ℚ) => s.2 * p.1)
    Computable.snd (.const 1) (.mk (ratMul.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)))).of_eq ?_
  rintro ⟨q,n⟩
  change Nat.rec (motive := fun _ => ℚ) 1 (fun _ v => v * q) n = q ^ n
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]

theorem ratLt : Computable₂ (fun a b : ℚ => decide (a < b)) := by
  have h := Primrec.nat_lt.decide.to_comp.comp (.const 0)
    (intPos.to_comp.comp (num.comp (ratSub.comp Computable.snd Computable.fst)))
  refine .mk <| h.of_eq ?_
  rintro ⟨a,b⟩
  simp [Rat.num_pos, sub_pos]

theorem ratLe : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := by
  refine .mk <| (ratLt.comp Computable.snd Computable.fst).computablePred.not.decide.of_eq ?_
  rintro ⟨a,b⟩
  simp

end
end OAI.BalancedTransport.RationalCoding
