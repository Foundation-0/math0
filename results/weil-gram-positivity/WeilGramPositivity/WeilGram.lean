/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace WeilGramPositivity

/-- Moment zero is the degree. For positive n the trace is q^n + 1 - N_n. -/
def gram (q : Int) (trace : Nat → Int) (i j : Nat) : Int :=
  q ^ min i j * trace (i-j + (j-i))

namespace Weil

abbrev Matrix := Nat → Nat → Int

def elliptic (p a : Int) : Matrix :=
  gram p (fun n => if n = 0 then 2 else a)

theorem elliptic_counts (p : Int) (N : Nat → Int) (i j : Nat)
    (hi : i < 2) (hj : j < 2) (h₀ : N 0 = 0) :
    elliptic p (p+1-N 1) i j = gram p (fun n => p^n + 1 - N n) i j := by
  have hi₂ : i = 0 ∨ i = 1 := by omega
  have hj₂ : j = 0 ∨ j = 1 := by omega
  rcases hi₂ with rfl|rfl <;> rcases hj₂ with rfl|rfl <;> simp [elliptic,gram,h₀,Int.pow_one]

def form₂ (M : Matrix) (x y : Int) :=
  x*(M 0 0*x + M 0 1*y) + y*(M 1 0*x + M 1 1*y)

theorem elliptic_identity (p a : Int) :
    form₂ (elliptic p a) a (-2) = 2*(4*p-a^2) := by
  simp [form₂, elliptic, gram]
  have e : 2*a + a*(-2) = 0 := by omega
  rw [e,Int.mul_zero,Int.pow_one,Int.pow_succ,Int.pow_one]
  omega

theorem hasse_of_psd (p a : Int) (h : ∀ x y, 0 ≤ form₂ (elliptic p a) x y) :
    a^2 ≤ 4*p := by
  have := h a (-2)
  rw [elliptic_identity] at this
  omega

/-- Newton traces for 1 - aT + bT² - qaT³ + q²T⁴. -/
def traces (q a b : Int) : Nat → Int
  | 0 => 4
  | 1 => a
  | 2 => a*a-2*b
  | 3 => a*(a*a-2*b)-b*a+3*q*a
  | n+4 => a*traces q a b (n+3) - b*traces q a b (n+2) +
      q*a*traces q a b (n+1) - q*q*traces q a b n

def quartic (q a b : Int) := gram q (traces q a b)

def row (M : Matrix) (i : Nat) (x y z w : Int) :=
  M i 0*x + M i 1*y + M i 2*z + M i 3*w

def form (M : Matrix) (x y z w : Int) :=
  x*row M 0 x y z w + y*row M 1 x y z w + z*row M 2 x y z w + w*row M 3 x y z w

def minor₂ (M : Matrix) (i j : Nat) := M i i*M j j - M i j*M j i

def det₃ (M : Matrix) (i j k a b c : Nat) :=
  M i a*(M j b*M k c-M j c*M k b) -
  M i b*(M j a*M k c-M j c*M k a) +
  M i c*(M j a*M k b-M j b*M k a)

def minor₃ (M : Matrix) (i j k : Nat) := det₃ M i j k i j k

def det (M : Matrix) :=
  M 0 0*det₃ M 1 2 3 1 2 3 - M 0 1*det₃ M 1 2 3 0 2 3 +
  M 0 2*det₃ M 1 2 3 0 1 3 - M 0 3*det₃ M 1 2 3 0 1 2

def reject := quartic 3 2 0

theorem schur_certificate :
    reject 0 0 = 4 ∧ minor₂ reject 0 1 = 44 ∧ minor₃ reject 0 1 2 = 1344 ∧
    0 < reject 0 0 ∧ 0 < minor₂ reject 0 1 ∧ 0 < minor₃ reject 0 1 2 ∧
    det reject = -84672 ∧ det reject = (-63)*minor₃ reject 0 1 2 ∧
    det reject / minor₃ reject 0 1 2 = -63 ∧
    det reject / minor₃ reject 0 1 2 < 0 ∧
    form reject (-4) 0 0 1 = -36 ∧ form reject (-4) 0 0 1 < 0 := by decide +kernel

/-- Completing squares independently recovers the Schur pivot with no division. -/
theorem elimination (x y z w : Int) :
    11*form reject x y z w =
    11*(2*x+y+2*z+13*w)^2 + (11*y+4*z-w)^2 + 21*(4*z-w)^2 - 11*63*w^2 := by
  simp [form,row,reject,quartic,gram,traces]
  grind

theorem leading_positive (x y z : Int) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < form reject x y z 0 := by
  have e := elimination x y z 0
  have pos (a : Int) : 0 ≤ a^2 ∧ (a^2 = 0 → a = 0) := by
    exact ⟨Int.sq_nonneg _, fun hz => by
      rw [Int.pow_succ,Int.pow_one] at hz
      exact (Int.mul_eq_zero.mp hz).elim id id⟩
  have := pos (2*x+y+2*z+13*0)
  have := pos (11*y+4*z-0)
  have := pos (4*z-0)
  omega

/-- Squaring Frobenius on X⁴ + 2X² + 9 gives (X² + 2X + 9)². -/
def accept := quartic 9 (-4) 22

theorem squared_frobenius (x : Int) :
    (x^4+2*x^2+9)^2 = (x^2)^4 - (-4)*(x^2)^3 + 22*(x^2)^2 - 9*(-4)*x^2 + 9^2 := by
  grind

theorem rank_two_form (x y z w : Int) :
    form accept x y z w = 4*(x-y-7*z+23*w)^2 + 32*(y-2*z-5*w)^2 := by
  simp [form,row,accept,quartic,gram,traces]
  grind

theorem accepted (x y z w : Int) : 0 ≤ form accept x y z w := by
  rw [rank_two_form]
  have := Int.sq_nonneg (x-y-7*z+23*w)
  have := Int.sq_nonneg (y-2*z-5*w)
  omega

theorem principal_minors :
    0 < accept 0 0 ∧ 0 < accept 1 1 ∧ 0 < accept 2 2 ∧ 0 < accept 3 3 ∧
    0 < minor₂ accept 0 1 ∧ 0 ≤ minor₂ accept 0 2 ∧ 0 ≤ minor₂ accept 0 3 ∧
    0 ≤ minor₂ accept 1 2 ∧ 0 ≤ minor₂ accept 1 3 ∧ 0 ≤ minor₂ accept 2 3 ∧
    minor₃ accept 0 1 2 = 0 ∧ minor₃ accept 0 1 3 = 0 ∧
    minor₃ accept 0 2 3 = 0 ∧ minor₃ accept 1 2 3 = 0 ∧ det accept = 0 := by
  decide +kernel

end Weil
end WeilGramPositivity
