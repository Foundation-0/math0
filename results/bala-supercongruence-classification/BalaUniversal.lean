module

public import Bala.Reflection
public import Bala.Two
public import Bala.Reduction
public import Bala.Rational

@[expose] public section

namespace Bala
theorem oddSign {p q : Nat} (l : Level p q) (n : Nat) :
    (-1:Int)^(p*n) = (-1:Int)^n := by
  obtain ⟨h,e⟩ := (level l.prime l.big 0).odd
  rw [Nat.pow_one] at e
  rw [Int.pow_mul,e,Int.pow_succ,← Nat.two_mul,Int.pow_mul,show (-1:Int)^2 = 1 by rfl,Int.one_pow]
  rfl

theorem zeroParameterScale {p q n : Nat} (s : Nat) (l : Level p q) (hn : q ∣ p*n) :
    Mod (cube q) (B 0 s (p*n) (-4)) (B 0 s n (-4)) := by
  rw [zeroParameter,zeroParameter]
  unfold alt
  rw [oddSign l]
  exact (centralScale l hn).left _

theorem zeroParameterTower (s p n r : Nat) (hp : Prime p) (hb : 5 ≤ p) (hr : 1 ≤ r) :
    (p:Int)^(3*r) ∣ v 0 s (n*p^r) (-4) - v 0 s (n*p^(r-1)) (-4) := by
  unfold v
  rw [Int.zero_mul,Int.zero_mul,modulus]
  cases r with
  | zero => exact False.elim (Nat.not_le_of_gt (Nat.succ_pos _) hr)
  | succ r =>
    have e : n*p^(r+1) = p*(n*p^r) := by rw [Nat.pow_succ]; ac_rfl
    rw [e,Nat.succ_sub_one]
    apply zeroParameterScale s (level hp hb r)
    rw [← e]
    exact Nat.dvd_mul_left _ _

theorem fivePrime : Prime 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have h := Nat.le_of_dvd (show 0 < 5 by decide) hd
  have v := Nat.dvd_iff_mod_eq_zero.mp hd
  cases d with
  | zero => contradiction
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      cases d with
      | zero => contradiction
      | succ d =>
        cases d with
        | zero => contradiction
        | succ d =>
          cases d with
          | zero => contradiction
          | succ d =>
            cases d with
            | zero => exact Or.inr rfl
            | succ d => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le
                (show 5 < 6 by decide) (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.zero_le d)))))))) h)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
theorem stepThree : ¬ Tower 3 (-4) := by
  intro ht
  have h := Int.dvd_iff_emod_eq_zero.mp (ht 1 5 1 1 fivePrime (by decide) (by decide) (by decide))
  change (85:Int) = 0 at h
  contradiction
theorem stepFour : ¬ Tower 4 (-4) := by
  intro ht
  have h := Int.dvd_iff_emod_eq_zero.mp (ht 1 5 1 1 fivePrime (by decide) (by decide) (by decide))
  exact (by decide : (v 1 4 5 (-4)-v 1 4 1 (-4)) % 125 ≠ 0) h

theorem chooseRaise (M : Int) (j : Nat) :
    (↑(j+1):Int)*choose M (j+1) = (M-j)*choose M j := by
  unfold choose
  apply Int.eq_of_mul_eq_mul_left (facNZ j)
  rw [← Int.mul_assoc,← facStep,exactBin,Int.mul_left_comm (fac j),exactBin,
    Int.natCast_succ,← Int.sub_sub,riseHead]

/-- Cross-multiplied identity. No division by j, by the term, or by a unit. -/
theorem Urecurrence (M : Int) (j l : Nat) :
    (-rate l)*weight (U M (j+1+l)) (j+1) =
    (M-j)*rate j*↑(l+1)*U M (j+1+l) j := by
  unfold weight U
  rw [Nat.add_sub_cancel_left, Nat.add_assoc j 1, Nat.add_sub_cancel_left,Nat.add_comm 1 l]
  calc
    _ = (-rate l*alt l) * ((↑(j+1):Int)*central (j+1)) *
        ((↑(j+1):Int)*choose M (j+1)) := by ac_rfl
    _ = _ := by rw [← altStep,centralStep,chooseRaise]; unfold rate; ac_rfl

theorem UscaledDeep {p q n j : Nat} {M : Int} (l : Level p q) (hn : q ∣ p*n)
    (hm : (q:Int) ∣ p*M) (hj : q ∣ p*j) :
    Mod (cube q) (U (p*M) (p*n) (p*j)) (U M n j) := by
  have hd : q ∣ p*(n-j) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub hn hj
  have e : (q:Int) ∣ p*(M-j) := by
    rw [Int.mul_sub,← Int.natCast_mul]
    exact Int.dvd_sub hm (Int.ofNat_dvd.mpr hj)
  unfold U alt choose
  rw [← Nat.mul_sub,oddSign l,Int.natCast_mul,← Int.mul_sub]
  exact ((centralScale l hd).left _).mul ((centralScale l hj).mul (jacobsthal l hj e))

theorem rationalStepThree : ¬ TowerQ 3 (integralBase (-4)) :=
  fun h => stepThree ((rationalSpecialization _ _).mp h)
theorem rationalStepFour : ¬ TowerQ 4 (integralBase (-4)) :=
  fun h => stepFour ((rationalSpecialization _ _).mp h)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem fiveWitness (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 9) : (v 1 s 5 (-4)-v 1 s 1 (-4)) % 125 ≠ 0 := by
  have h9 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 8 from hi)
  cases h9 with
  | inr e => subst s; decide
  | inl hi =>
  have h8 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 7 from hi)
  cases h8 with
  | inr e => subst s; decide
  | inl hi =>
  have h7 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 6 from hi)
  cases h7 with
  | inr e => subst s; decide
  | inl hi =>
  have h6 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 5 from hi)
  cases h6 with
  | inr e => subst s; decide
  | inl hi =>
  have h5 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 4 from hi)
  cases h5 with
  | inr e => subst s; decide
  | inl hi =>
  have h4 := Nat.le_succ_iff.mp (show s ≤ Nat.succ 3 from hi)
  cases h4 with
  | inr e => subst s; decide
  | inl hi =>
  have e := Nat.le_antisymm hi lo
  subst s
  decide

theorem Mod.power {d a b : Int} (e : Mod d a b) (k : Nat) : Mod d (a^k) (b^k) := by
  induction k with
  | zero => rw [Int.pow_zero,Int.pow_zero]; exact Mod.refl _ _
  | succ k ih => rw [Int.pow_succ,Int.pow_succ]; exact ih.mul e

theorem baseCongruence {d a b : Int} (e : Mod d a b) (m : Int) (s n : Nat) :
    Mod d (v m s n a) (v m s n b) := by
  unfold v B terms
  have t (k : Nat) := (((e.power (n-k)).right (choose n k)).right
    (bin (m*n) (s*k))).right (central k)
  exact (t 0).add (sumMod (fun i _ _ => t i))

theorem nearbyFailures (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 9) (a : Int) (e : Mod 125 a (-4)) :
    ¬Tower s a := by
  intro h
  have z : Mod 125 (v 1 s 5 a) (v 1 s 1 a) :=
    h 1 5 1 1 fivePrime (by decide) (by decide) (by decide)
  have u := ((baseCongruence e 1 s 5).symm.trans z).trans (baseCongruence e 1 s 1)
  exact fiveWitness s lo hi (Int.dvd_iff_emod_eq_zero.mp u)

theorem excludedSteps (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 9) :
    ¬TowerQ s (integralBase (-4)) :=
  fun h => nearbyFailures s lo hi (-4) (Mod.refl _ _) ((rationalSpecialization _ _).mp h)
end Bala
#print axioms Bala.oddSign
#print axioms Bala.zeroParameterScale
#print axioms Bala.zeroParameterTower
#print axioms Bala.fivePrime
#print axioms Bala.stepThree
#print axioms Bala.stepFour
#print axioms Bala.chooseRaise
#print axioms Bala.Urecurrence
#print axioms Bala.UscaledDeep
#print axioms Bala.rationalStepThree
#print axioms Bala.rationalStepFour
#print axioms Bala.fiveWitness
#print axioms Bala.Mod.power
#print axioms Bala.baseCongruence
#print axioms Bala.nearbyFailures
#print axioms Bala.excludedSteps
