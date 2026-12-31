/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import DazePiWall.Pascal

namespace DazePiWall

/-- A nonnegative rational represented by an unreduced fraction. Keeping the
denominator positive and comparing by cross multiplication avoids reliance
on the normalized rational arithmetic implementation. -/
structure NatRatio where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NatRatio

/-- Exact equality as rational numbers. -/
def equiv (a b : NatRatio) : Prop := a.num * b.den = b.num * a.den

def ofNat (a : Nat) : NatRatio := ⟨a, 1, by decide⟩

instance : Mul NatRatio where
  mul a b := ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Division by a positive rational. -/
def divide (a b : NatRatio) (hb : 0 < b.num) : NatRatio :=
  ⟨a.num*b.den, a.den*b.num, Nat.mul_pos a.den_pos hb⟩

private theorem equiv_trans {a b c : NatRatio} (hab : a.equiv b) (hbc : b.equiv c) :
    a.equiv c := by
  unfold equiv at *
  apply Nat.eq_of_mul_eq_mul_right b.den_pos
  calc
    _ = (a.num*b.den)*c.den := by ac_rfl
    _ = (b.num*a.den)*c.den := by rw [hab]
    _ = (b.num*c.den)*a.den := by ac_rfl
    _ = (c.num*b.den)*a.den := by rw [hbc]
    _ = _ := by ac_rfl

private theorem equiv_mul_right {a b : NatRatio} (h : a.equiv b) (c : NatRatio) :
    (a*c).equiv (b*c) := by
  change (a.num*c.num)*(b.den*c.den) = (b.num*c.num)*(a.den*c.den)
  calc
    _ = (a.num*b.den)*(c.num*c.den) := by ac_rfl
    _ = (b.num*a.den)*(c.num*c.den) := by rw [h]
    _ = _ := by ac_rfl

end NatRatio

/-- The rational even-step ratio ω_(2m-1)/ω_(2m). -/
def evenSphereRatio (m : Nat) : NatRatio :=
  ⟨m * choose (2*m) m, 4^m, Nat.pow_pos (by decide)⟩

/-- Coefficient of 1/π in the odd-step ratio ω_(2m)/ω_(2m+1). -/
def oddSphereRatioPiCoeff (m : Nat) : NatRatio :=
  ⟨4^m, choose (2*m) m, centralChoose_pos m⟩

/-- Multiplying the two rational coefficients gives exactly m. -/
theorem sphereRatio_product (m : Nat) :
    (evenSphereRatio m * oddSphereRatioPiCoeff m).equiv (NatRatio.ofNat m) := by
  change (m * choose (2*m) m * 4^m) * 1 = m * (4^m * choose (2*m) m)
  rw [Nat.mul_one]
  ac_rfl

/-- Quotient of the rational coefficients, with denominator 16^m. -/
def sphereRatioQuotient (m : Nat) : NatRatio :=
  (evenSphereRatio m).divide (oddSphereRatioPiCoeff m) (Nat.pow_pos (by decide))

theorem sphereRatio_quotient (m : Nat) :
    (sphereRatioQuotient m).equiv
      ⟨m * (choose (2*m) m)^2, 16^m, Nat.pow_pos (by decide)⟩ := by
  change m * choose (2*m) m * choose (2*m) m * 16^m =
    m * (choose (2*m) m)^2 * (4^m * 4^m)
  rw [← Nat.mul_pow, show (4*4 : Nat) = 16 by decide, Nat.pow_succ, Nat.pow_one]
  ac_rfl

/-- The closed form of the Wallis partial product W(2m), using the indexing
of the adjacent continued-fraction result. -/
def wallisClosed (m : Nat) : NatRatio :=
  ⟨16^m, (2*m+1) * (choose (2*m) m)^2,
    Nat.mul_pos (by omega) (Nat.pow_pos (centralChoose_pos m))⟩

/-- The quotient is the scaled reciprocal of the Wallis closed form. -/
theorem sphereRatio_wallis (m : Nat) :
    (sphereRatioQuotient m * wallisClosed m).equiv ⟨m, 2*m+1, by omega⟩ := by
  change (m * choose (2*m) m * choose (2*m) m * 16^m) * (2*m+1) =
    m * ((4^m * 4^m) * ((2*m+1) * (choose (2*m) m)^2))
  rw [← Nat.mul_pow, show (4*4 : Nat) = 16 by decide, Nat.pow_succ, Nat.pow_one]
  ac_rfl

/-- Factor 4(m+1)^2/(4(m+1)^2-1), with the positive denominator factored. -/
def wallisFactor (m : Nat) : NatRatio :=
  ⟨(2*m+2)^2, (2*m+1)*(2*m+3), Nat.mul_pos (by omega) (by omega)⟩

/-- The Wallis closed form advances by exactly the next Wallis factor. -/
theorem wallisClosed_step (m : Nat) :
    (wallisClosed (m+1)).equiv (wallisClosed m * wallisFactor m) := by
  change 16^(m+1) * ((2*m+1) * (choose (2*m) m)^2 * ((2*m+1)*(2*m+3))) =
    (16^m * (2*m+2)^2) * ((2*(m+1)+1) * (choose (2*(m+1)) (m+1))^2)
  have hc := congrArg (fun x : Nat => x^2) (centralChoose_step m)
  simp only [Nat.mul_pow] at hc
  rw [show 4*m+2 = 2*(2*m+1) by omega, Nat.mul_pow] at hc
  rw [show 2*(m+1)+1 = 2*m+3 by omega,
    show 2*m+2 = 2*(m+1) by omega, Nat.mul_pow, Nat.pow_succ 16 m]
  change _ = 16^m * (4 * (m+1)^2) * _
  change _ = 4 * (2*m+1)^2 * (choose (2*m) m)^2 at hc
  calc
    _ = 16^m * 4 * (4 * (2*m+1)^2 * (choose (2*m) m)^2) * (2*m+3) := by
      rw [show 16^m * 16 = 16^m * (4*4) by rfl,
        show (2*m+1)^2 = (2*m+1)*(2*m+1) by simp [Nat.pow_succ]]
      ac_rfl
    _ = 16^m * 4 * ((m+1)^2 * (choose (2*(m+1)) (m+1))^2) * (2*m+3) := by
      rw [hc]
    _ = _ := by ac_rfl

/-- The usual finite Wallis product with m pairs of consecutive factors. -/
def wallisProduct : Nat → NatRatio
  | 0 => NatRatio.ofNat 1
  | m + 1 => wallisProduct m * wallisFactor m

/-- The recurrence identifies the rational closed form with the finite product. -/
theorem wallisProduct_eq_closed (m : Nat) : (wallisProduct m).equiv (wallisClosed m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := wallisClosed_step m
    exact NatRatio.equiv_trans (NatRatio.equiv_mul_right ih (wallisFactor m)) (Eq.symm h)

end DazePiWall
