module

public import Bala.Local

@[expose] public section

namespace Bala

theorem reducedMinusFour (c : Base) (h : c.num + 4*↑c.den = 0) :
    c = integralBase (-4) := by
  have e : c.num = -4*↑c.den := by
    rw [Int.neg_mul,← Int.zero_sub]
    exact (Int.sub_eq_iff_eq_add'.mpr (by rw [Int.add_comm]; exact h.symm)).symm
  have hd : (c.den:Int) ∣ c.num := by rw [e]; exact Int.dvd_mul_left _ _
  have b := c.reduced c.den (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd)) (Nat.dvd_refl _)
  rw [b,Int.natCast_one,Int.mul_one] at e
  cases c with
  | mk a d pos red =>
    change a = -4 at e
    change d = 1 at b
    subst a
    subst d
    rfl

theorem minusFourRigidity (c : Base) (s : Nat) (hs : 1 ≤ s) (ht : TowerQ s c)
    (hu : ¬ (5:Int) ∣ c.num) : s ≤ 2 ∧ c = integralBase (-4) := by
  let x := c.num + 4*↑c.den
  let R := x.natAbs+1
  have h := rationalFiveNecessary c s R hs (Nat.succ_pos _) (restrictFive ht R)
  have nz : ¬ (5:Int)^(R+2) ∣ c.num := fun d => hu
    (Int.dvd_trans (by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _) d)
  obtain ⟨lo,hd⟩ := h.resolve_left nz
  refine ⟨lo,reducedMinusFour c ?_⟩
  have u : (5:Nat)^(R+2) ∣ x.natAbs := by
    apply Int.ofNat_dvd.mp
    rw [Int.natCast_pow]
    exact Int.dvd_natAbs.mpr hd
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt u
    (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right R 2))
      (Nat.lt_pow_self (by decide))))

theorem smallSteps {s : Nat} (hs : 1 ≤ s) (h : s ≤ 2) : s = 1 ∨ s = 2 := by
  rcases Nat.le_succ_iff.mp h with lo|e
  · exact Or.inl (Nat.le_antisymm lo hs)
  · exact Or.inr e

theorem rationalNumeratorIff (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c.num = 0 ∨ (s ≤ 2 ∧ c = integralBase (-4)) := by
  constructor
  · intro h
    cases Nat.lt_or_ge s 5 with
    | inr hi => exact Or.inl ((largeIff c s hi).mp h)
    | inl _ =>
      by_cases ha : (5:Int) ∣ c.num
      · exact Or.inl (zeroRigidity c s h ha)
      · exact Or.inr (minusFourRigidity c s hs h ha)
  · intro h
    apply rationalSufficient
    rcases h with hz|⟨lo,e⟩
    · exact Or.inl hz
    · exact Or.inr ⟨e,smallSteps hs lo⟩

/-- Universal classification for signed, reduced rational bases. -/
theorem rationalClassification (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c = integralBase 0 ∨ (s ≤ 2 ∧ c = integralBase (-4)) := by
  rw [rationalNumeratorIff c s hs]
  have e : c.num = 0 ↔ c = integralBase 0 :=
    ⟨reducedZero c,fun h => congrArg Base.num h⟩
  rw [e]

theorem integerClassification (a : Int) (s : Nat) (hs : 1 ≤ s) :
    Tower s a ↔ a = 0 ∨ (s ≤ 2 ∧ a = -4) := by
  rw [← rationalSpecialization,rationalClassification _ s hs]
  have e (b : Int) : integralBase a = integralBase b ↔ a = b :=
    ⟨fun h => congrArg Base.num h,congrArg integralBase⟩
  rw [e,e]

end Bala
#print axioms Bala.reducedMinusFour
#print axioms Bala.minusFourRigidity
#print axioms Bala.smallSteps
#print axioms Bala.rationalNumeratorIff
#print axioms Bala.rationalClassification
#print axioms Bala.integerClassification
