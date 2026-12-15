module

public import Bala.Rigid

@[expose] public section

namespace Bala

/-- The zero parameter removes all dependence on the step. -/
theorem independentStep (s n : Nat) (z : Int) : v 0 s n z = v 0 1 n z := by
  unfold v B
  rw [Int.zero_mul]
  apply termsEq
  intro i _
  rw [zeroBin,zeroBin]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem fiveRoots (i : Fin 125)
    (h : (v 0 1 5 i.val - v 0 1 1 i.val) % 125 = 0) :
    i.val = 0 ∨ i.val = 49 ∨ i.val = 72 ∨ i.val = 121 ∨ i.val = 123 := by
  revert i
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem secondTest (s i : Nat) (lo : 1 ≤ s) (hi : s < 5)
    (roots : i = 0 ∨ i = 49 ∨ i = 72 ∨ i = 121 ∨ i = 123)
    (h : (v (-1) s 5 i - v (-1) s 1 i) % 125 = 0) :
    i = 0 ∨ s ≤ 2 ∧ i = 121 := by
  have casesS : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
    rcases Nat.le_succ_iff.mp (Nat.le_of_lt_succ hi) with h|h
    · rcases Nat.le_succ_iff.mp h with h|h
      · rcases Nat.le_succ_iff.mp h with h|h
        · exact Or.inl (Nat.le_antisymm h lo)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  clear lo hi
  revert h
  rcases roots with rfl|rfl|rfl|rfl|rfl <;>
    rcases casesS with rfl|rfl|rfl|rfl <;> decide +kernel

/-- Only the two permitted residue classes can pass depth one. -/
theorem firstFilter (s : Nat) (z : Int) (hs : 1 ≤ s) (h : ∀ m, First s 5 z m) :
    (125:Int) ∣ z ∨ s ≤ 2 ∧ (125:Int) ∣ z + 4 := by
  have nn := Int.emod_nonneg z (show (125:Int) ≠ 0 by decide)
  let i : Fin 125 := ⟨(z%125).toNat, (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos z (by decide))⟩
  have e : Mod 125 z i.val := by
    refine ⟨z/125,Int.sub_eq_iff_eq_add.mpr ?_⟩
    change z = 125*(z/125) + ↑(z%125).toNat
    rw [Int.toNat_of_nonneg nn,Int.mul_ediv_add_emod]
  have t (m : Int) : Mod 125 (v m s 5 i.val) (v m s 1 i.val) :=
    ((baseCongruence e m s 5).symm.trans (h m)).trans (baseCongruence e m s 1)
  have a := t 0
  rw [independentStep,independentStep s] at a
  have roots := fiveRoots i (Int.dvd_iff_emod_eq_zero.mp a)
  have b : i.val = 0 ∨ s ≤ 2 ∧ i.val = 121 := by
    cases Nat.lt_or_ge s 5 with
    | inl hi => exact secondTest s _ hs hi roots (Int.dvd_iff_emod_eq_zero.mp (t (-1)))
    | inr hi =>
      by_cases hz : (5:Int) ∣ i.val
      · have hd := Int.ofNat_dvd.mp (show (↑(5:Nat):Int) ∣ i.val from hz)
        left
        revert hd
        generalize i.val = u at roots ⊢
        rcases roots with rfl|rfl|rfl|rfl|rfl <;> decide
      · exact False.elim (firstWall fivePrime (by decide) hi hz t)
  rcases b with h0 | ⟨hs',h4⟩
  · rw [h0,Int.natCast_zero] at e
    exact Or.inl e.dvd
  · rw [h4] at e
    exact Or.inr ⟨hs',((e.add (Mod.refl _ 4)).trans (by unfold Mod; decide : Mod 125 (↑(121:Nat)+4) 0)).dvd⟩

end Bala
#print axioms Bala.independentStep
#print axioms Bala.fiveRoots
#print axioms Bala.secondTest
#print axioms Bala.firstFilter
