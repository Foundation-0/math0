module

public import Bala.Euler

@[expose] public section

namespace Bala

theorem twiceStep (X : Int) (l : Nat) :
    (↑(2*l+1):Int)*↑(l+1)*bin (2*X) (2*(l+1)) =
    (2*X+↑(2*l+1))*(X+↑(l+1))*bin (2*X) (2*l) := by
  have t := binStep (2*X) (2*l+1)
  rw [show 2*l+1+1=2*(l+1) by rw [Nat.mul_succ],Int.natCast_mul,
      show (↑(2:Nat):Int) = 2 by rfl,← Int.mul_add,Int.mul_assoc,Int.mul_assoc] at t
  have e := Int.eq_of_mul_eq_mul_left (show (2:Int) ≠ 0 by decide) t
  rw [Int.mul_assoc,e,Int.mul_left_comm,binStep,Int.mul_comm (X+_),Int.mul_assoc]
  ac_rfl

theorem Hprod (X : Int) (l : Nat) :
    bin X l*H X l = bin (2*X) (2*l)*central l := by
  induction l with
  | zero => rw [Hzero]; rfl
  | succ l ih =>
    have nz := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero l)
    have z : (↑(2*l+1):Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (Int.mul_ne_zero z nz) nz)
    have e : 4*X+rate l = 2*(2*X+↑(2*l+1)) := by
      unfold rate
      rw [Int.mul_add 2,Int.natCast_succ,Int.natCast_mul,Int.mul_add 2,← Int.mul_assoc,← Int.mul_assoc 2,
        Int.mul_one]; rfl
    have d : 4*(l:Int)+2 = 2*↑(2*l+1) := by
      rw [Int.natCast_succ,Int.natCast_mul,Int.mul_add,← Int.mul_assoc,Int.mul_one]; rfl
    calc
      _ = (↑(2*l+1):Int)*((↑(l+1)*bin X (l+1))*(↑(l+1)*H X (l+1))) := by ac_rfl
      _ = (↑(2*l+1):Int)*((X+↑(l+1))*(4*X+rate l)*(bin X l*H X l)) := by rw [binStep,Hstep]; ac_rfl
      _ = (↑(2*l+1)*↑(l+1)*bin (2*X) (2*(l+1)))*(↑(l+1)*central (l+1)) := by
        rw [ih,twiceStep,centralStep,e,d]; ac_rfl
      _ = _ := by ac_rfl

theorem binPosNZ (m l : Nat) : bin m l ≠ 0 := by
  have e (n : Nat) : rise m n ≠ 0 := by
    induction n with
    | zero => exact Int.one_ne_zero
    | succ n ih =>
      apply Int.mul_ne_zero ih
      change (m:Int)+↑(n+1) ≠ 0
      rw [← Int.natCast_add]
      exact Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  intro h
  apply e l
  rw [← exactBin,h,Int.mul_zero]

variable {p Q d i j : Nat} {X : Int}

theorem HscaleExact (L : Level p Q) (j : Nat) (nz : bin X j ≠ 0) :
    (strip p (p*X) (p*j)*S p (p*j))*H (p*X) (p*j) =
      strip p (2*(p*X)) (2*(p*j))*H X j := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide) L.big
  have h := scaleExact hp (2*j) (2*X)
  rw [Nat.mul_left_comm p 2,Int.mul_left_comm (p:Int) 2] at h
  have c := centralExact L j
  rw [← Nat.two_mul] at c
  apply Int.eq_of_mul_eq_mul_left nz
  calc
    _ = (strip p (p*X) (p*j)*bin X j)*S p (p*j)*H (p*X) (p*j) := by ac_rfl
    _ = (bin (2*(p*X)) (2*(p*j)))*((S p (p*j)*S p (p*j))*central (p*j)) := by
      rw [← scaleExact hp,show strip p 0 (p*j)*bin (p*X) (p*j)*S p (p*j)*H (p*X) (p*j) =
        (S p (p*j)*S p (p*j))*(bin (p*X) (p*j)*H (p*X) (p*j)) by unfold S; ac_rfl,Hprod]
      ac_rfl
    _ = strip p (2*(p*X)) (2*(p*j))*(bin (2*X) (2*j)*central j) := by
      rw [c,← Int.mul_assoc,Int.mul_comm _ (S p _),h,Int.mul_assoc]
    _ = _ := by rw [← Hprod]; ac_rfl

theorem stripXUnit (L : Level p Q) (X : Int) (n : Nat) :
    UnitMod (cube Q) (strip p (p*X) n) := by
  induction n with
  | zero => exact ⟨1,Mod.refl _ 1⟩
  | succ n ih =>
    apply ih.mul
    change UnitMod _ (piece p (p*X) (n+1))
    unfold piece
    by_cases h : p ∣ n+1
    · rw [ite_eq_left h]; exact ⟨1,Mod.refl _ 1⟩
    rw [ite_eq_right h]
    have ne : ¬ (p:Int) ∣ p*X+↑(n+1) := by
      intro u
      have v := Int.dvd_sub u (Int.dvd_mul_right (p:Int) X)
      rw [Int.add_comm,Int.add_sub_cancel] at v
      exact h (Int.ofNat_dvd.mp v)
    have z := L.cubes _ (show ¬p ∣ (p*X+↑(n+1)).natAbs from
      fun u => ne (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr u)))
    cases Int.natAbs_eq (p*X+↑(n+1)) with
    | inl e => rw [e]; exact z
    | inr e =>
      obtain ⟨w,hw⟩ := z
      exact ⟨-w,by rw [e,Int.neg_mul_neg]; exact hw⟩
end Bala
#print axioms Bala.twiceStep
#print axioms Bala.Hprod
#print axioms Bala.binPosNZ
#print axioms Bala.HscaleExact
#print axioms Bala.stripXUnit
