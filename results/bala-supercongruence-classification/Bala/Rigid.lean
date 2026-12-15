module

public import Bala.Perturb

@[expose] public section

namespace Bala

theorem cenUnit (r : Nat) : UnitMod 5 (central (5^r)) := by
  induction r with
  | zero => exact ⟨3,by unfold Mod; decide⟩
  | succ r ih =>
    have h := centralScale (level fivePrime (by decide) r)
      (n:=5^r) (by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.dvd_refl _)
    have v : Mod 5 (central (5^(r+1))) (central (5^r)) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      have d := Int.ofNat_dvd.mpr (level fivePrime (by decide) r).divides
      exact Int.dvd_trans (Int.dvd_trans d (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _))) h
    obtain ⟨x,hx⟩ := ih
    exact ⟨x,(v.right x).trans hx⟩

theorem previousC (n : Nat) (hn : 0 < n) :
    rate (n-1)*central (n-1) = ↑n*central n := by
  have h := centralStep (n-1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.symm

theorem fivePowerDvd {i j : Nat} (h : i ≤ j) : (5:Int)^i ∣ (5:Int)^j := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Int.pow_add]
  exact Int.dvd_mul_right _ _

/-- One lift only needs the single comparison with m = 0 and n = 1. -/
theorem liftAtZero (s r j : Nat) (z : Int) (hj : r+1 ≤ j) (hk : j ≤ r+2)
    (ht : Mod ((5:Int)^(3*(r+1))) (v 0 s (5^(r+1)) z) (v 0 s (5^r) z))
    (ha : (5:Int)^j ∣ z) : (5:Int)^(j+1) ∣ z := by
  let q : Int := (5:Int)^r
  let D := q*q*((5:Int)^j)*5
  let n := 5^r
  let N := 5^(r+1)
  have en : (n:Int) = q := Int.natCast_pow _ _
  have eN : (N:Int) = 5*q := by unfold N q; rw [Int.natCast_pow,Int.pow_succ,Int.mul_comm]; rfl
  have de : D = (5:Int)^(r+r+j+1) := by
    unfold D q
    rw [Int.pow_succ,Int.pow_add _ (r+r),Int.pow_add]
  have ee : D ∣ (5:Int)^(3*(r+1)) := by
    rw [de,show 3*(r+1)=r+r+(r+2)+1 by
      rw [Nat.succ_mul,Nat.two_mul,show (2:Nat)=1+1 by rfl]; ac_rfl]
    exact fivePowerDvd (Nat.succ_le_succ (Nat.add_le_add_left hk _))
  have hz : 5*q ∣ z := by
    have h := Int.dvd_trans (fivePowerDvd hj) ha
    rw [Int.pow_succ,Int.mul_comm] at h
    exact h
  have hu : UnitMod D 2 := by rw [de]; exact UnitMod.lift (show UnitMod 5 2 from ⟨3,by unfold Mod; decide⟩) _
  have pn : 0 < n := Nat.pow_pos (by decide)
  have pN : 0 < N := Nat.pow_pos (by decide)
  have A := linearApprox central pn (show q ∣ (n:Int) by rw [en]; exact Int.dvd_refl _) hz ha hu
  have B := linearApprox central pN (show q ∣ (N:Int) by rw [eN]; exact Int.dvd_mul_left _ _) hz ha hu
  have H : Mod D (v 0 s N z) (v 0 s n z) := Int.dvd_trans ee ht
  have C : Mod D (central N) (central n) := by
    have w := centralScale (level fivePrime (by decide) r)
      (n:=5^r) (by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.dvd_refl _)
    rw [← modulus,show (↑(5:Nat):Int)=5 by rfl,← Nat.pow_succ' ] at w
    exact Int.dvd_trans ee w
  rw [zeroTranslate,zeroTranslate] at H
  have E := ((B.symm.trans H).trans A).sub C
  rw [Int.add_comm (central N),Int.add_comm (central n),Int.add_sub_cancel,Int.add_sub_cancel] at E
  have R : UnitMod 5 (rate (N-1)) := by
    have f : rate (N-1) = 4*(N:Int)-2 := by
      unfold rate
      rw [Int.ofNat_sub pN,Int.natCast_one,Int.mul_sub,Int.mul_one,show (4:Int)=2+2 by rfl,← Int.sub_sub,Int.sub_add_cancel]
    rw [f,eN]
    have m := ((Mod.zero (Int.dvd_mul_right (5:Int) q)).left 4).sub (Mod.refl _ 2)
    rw [Int.mul_zero,Int.zero_sub] at m
    exact ⟨2,(m.right _).trans (by unfold Mod; decide)⟩
  have W := (E.left (rate (N-1))).left (rate (n-1))
  rw [Int.mul_left_comm (rate (N-1)) (z*↑N),previousC N pN,
    Int.mul_left_comm (rate (n-1)) (rate (N-1)),Int.mul_left_comm (rate (n-1)) (z*↑n),
    previousC n pn,eN,en] at W
  have d : D ∣ rate (n-1)*(z*(5*q)*(5*q*central N)) := by
    rw [show rate (n-1)*(z*(5*q)*(5*q*central N)) =
      (q*q*z*5)*(5*rate (n-1)*central N) by ac_rfl]
    exact Int.dvd_trans (Int.mul_dvd_mul (Int.mul_dvd_mul (Int.dvd_refl _) ha) (Int.dvd_refl _)) (Int.dvd_mul_right _ _)
  have k := (W.symm.trans (Mod.zero d)).dvd
  have qnz : q ≠ 0 := Int.pow_ne_zero (by decide)
  unfold D at k
  rw [Int.mul_assoc (q*q),show rate (N-1)*(z*q*(q*central n)) =
    (q*q)*(rate (N-1)*central n*z) by ac_rfl] at k
  have v := Int.dvd_of_mul_dvd_mul_left (Int.mul_ne_zero qnz qnz) k
  apply ((R.mul (cenUnit r)).lift (j+1)).drop
  rw [Int.pow_succ]
  exact v

theorem rigidStep (c : Base) (s r : Nat) (h : TowerQ s c)
    (ha : (5:Int)^(r+1) ∣ c.num) : (5:Int)^(r+2) ∣ c.num := by
  have un : ¬5 ∣ c.den := fun u => denominatorObstruction _ _ fivePrime (by decide) u h
  obtain ⟨i,hi⟩ := (fivePrime.unit un).lift (3*(r+1))
  let z := i*c.num
  have e := (hi.right c.num).symm
  rw [Int.one_mul,Int.mul_assoc] at e
  have ht := specializeQ c h fivePrime (by decide) 0 (r+1) (Nat.succ_pos _) e
  have zz := liftAtZero s r (r+1) z (Nat.le_refl _) (Nat.le_succ _) ht (Int.dvd_trans ha (Int.dvd_mul_left _ _))
  have b : (5:Int)^(r+2) ∣ (5:Int)^(3*(r+1)) := by
    rw [show 3*(r+1) = r+2+(r+r+1) by
      rw [Nat.succ_mul,Nat.two_mul,show (2:Nat)=1+1 by rfl]; ac_rfl,Int.pow_add _ (r+2)]
    exact Int.dvd_mul_right _ _
  have ed : Mod ((5:Int)^(r+2)) c.num (↑c.den*z) := Int.dvd_trans b e
  exact (ed.trans (Mod.zero (Int.dvd_trans zz (Int.dvd_mul_left _ _)))).dvd

theorem zeroRigidity (c : Base) (s : Nat) (h : TowerQ s c) (ha : (5:Int) ∣ c.num) :
    c.num = 0 := by
  have v (r : Nat) : (5:Int)^(r+1) ∣ c.num := by
    induction r with
    | zero => rw [Int.pow_one]; exact ha
    | succ r ih => exact rigidStep c s r h ih
  have t := Int.dvd_natAbs.mpr (v c.num.natAbs)
  have e : (5:Nat)^(c.num.natAbs+1) ∣ c.num.natAbs := by
    apply Int.ofNat_dvd.mp
    rw [Int.natCast_pow]
    exact t
  apply Int.natAbs_eq_zero.mp
  exact Nat.eq_zero_of_dvd_of_lt e (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide)))

theorem reducedZero (c : Base) (h : c.num = 0) : c = integralBase 0 := by
  have b := c.reduced c.den (by rw [h]; exact Nat.dvd_zero _) (Nat.dvd_refl _)
  cases c with
  | mk a d pos red =>
    change a = 0 at h
    change d = 1 at b
    subst a
    subst d
    rfl

theorem largeIff (c : Base) (s : Nat) (hs : 5 ≤ s) :
    TowerQ s c ↔ c.num = 0 := by
  constructor
  · intro h
    exact zeroRigidity c s h (rationalLarge c fivePrime (by decide) hs h)
  · intro h
    rw [reducedZero c h]
    exact rationalZero s

theorem rationalSufficient (c : Base) (s : Nat)
    (h : c.num = 0 ∨ c = integralBase (-4) ∧ (s = 1 ∨ s = 2)) :
    TowerQ s c := by
  cases h with
  | inl h => rw [reducedZero c h]; exact rationalZero _
  | inr h =>
    rw [h.1]
    exact (rationalSpecialization _ _).mpr (sufficient _ _ (Or.inr ⟨rfl,h.2⟩))
end Bala
#print axioms Bala.largeIff
#print axioms Bala.fivePowerDvd
#print axioms Bala.liftAtZero
#print axioms Bala.rigidStep
#print axioms Bala.cenUnit
#print axioms Bala.previousC
#print axioms Bala.zeroRigidity
#print axioms Bala.reducedZero
#print axioms Bala.rationalSufficient
