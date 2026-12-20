prelude
import Bands

/-! Rational splitting certificates. Work in Q[e]/(e² - D) even if D is a
square. The presentation retains the two factors through a collision. -/
namespace Radical
open Lean.Grind Circle Bands

abbrev A := Rat × Rat

def D (t : Rat) := t^2-4

def mul (t : Rat) (z w : A) : A :=
  (z.1*w.1 + D t*z.2*w.2,z.1*w.2+z.2*w.1)

def star (t : Rat) (z : A) : A := if D t ≤ 0 then (z.1,-z.2) else z

def left (t : Rat) : A := (t,1)
def right (t : Rat) : A := (t,-1)

def value (t : Rat) (z : A) : A :=
  ((mul t z z).1-2*t*z.1+4,(mul t z z).2-2*t*z.2)

def minus (z w : A) : A := (z.1-w.1,z.2-w.2)
def On (t : Rat) (z : A) : Prop := mul t z (star t z) = (4,0)

/-- At D = 0, evaluation in a field kills the nilpotent coordinate. -/
def Coincide (t : Rat) (z w : A) : Prop :=
  z.1 = w.1 ∧ (D t = 0 ∨ z.2 = w.2)

theorem involution (t : Rat) (z w : A) :
    star t (star t z) = z ∧ star t (mul t z w) = mul t (star t z) (star t w) := by
  cases z
  cases w
  unfold star
  split <;> simp only [mul,Prod.mk.injEq] <;> grind

theorem factors (t : Rat) (z : A) :
    value t z = mul t (minus z (left t)) (minus z (right t)) := by
  simp only [value,mul,minus,left,right,D,Prod.mk.injEq]
  grind

theorem pair (t : Rat) :
    value t (left t) = (0,0) ∧ value t (right t) = (0,0) ∧
    mul t (left t) (right t) = (4,0) ∧ (Coincide t (left t) (right t) ↔ t^2 = 4) := by
  simp only [value,mul,left,right,D,Coincide,Prod.mk.injEq]
  grind

/-- This includes the split algebra and the double-root algebra. -/
theorem unit_test {t : Rat} {z : A} (hz : value t z = (0,0)) :
    On t z ↔ PSD t := by
  obtain ⟨x,y⟩ := z
  simp only [value,mul,Prod.mk.injEq] at hz
  rw [discriminant]
  have he : (x-t)*y = 0 := by grind
  have hd : D t = t^2-4 := rfl
  unfold On star
  split
  next h =>
    have hx : x = t := by
      rcases Rat.mul_eq_zero.mp he with hx|hy
      · grind
      have : (x-t)^2 = D t := by grind
      by_cases hxt : x-t = 0
      · grind
      have hp := OrderedRing.sq_pos hxt
      rw [this] at hp
      grind
    simp only [mul,Prod.mk.injEq]
    subst x
    grind
  next h =>
    simp only [mul,Prod.mk.injEq]
    have ht : t ≠ 0 := by
      intro ht
      subst t
      exact h (by decide +kernel)
    constructor
    · rintro ⟨h₁,h₂⟩
      have hy := Rat.mul_eq_zero.mp (show t*y = 0 by grind)
      have hx := Rat.mul_eq_zero.mp (show (x-t)*x = 0 by grind)
      grind
    · grind

theorem all_algebraic (t : Rat) :
    (∀ z, value t z = (0,0) → On t z) ↔ PSD t := by
  have hx := (pair t).1
  exact ⟨fun h => (unit_test hx).mp (h _ hx),fun h _ hz => (unit_test hz).mpr h⟩

/-- No field extension or extraction of a radical enters this test. -/
theorem rational_arcs (m n : Mat Rat) (k : Rat) :
    (∀ u v s : Rat, 0 ≤ u → 0 ≤ v → u+v ≠ 0 → s*(u+v) = k*v →
      ∀ z, value (tr (loop m n s)) z = (0,0) → On (tr (loop m n s)) z) ↔ Safe m n k := by
  simp only [all_algebraic]
  exact rational_test m n k

def miss (t : Rat) (z : A) := if mul t z (star t z) = (4,0) then 0 else 1

def escaped : List Rat → Nat
  | [] => 0
  | t::ts => miss t (left t) + miss t (right t) + escaped ts

theorem count (ts : List Rat) :
    escaped ts = 2*(ts.filter (fun t => decide ((4:Rat) < t^2))).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hl := (unit_test (pair t).1).trans (discriminant t)
    have hr := (unit_test (pair t).2.1).trans (discriminant t)
    unfold On at hl hr
    rw [escaped, ih, List.filter_cons]
    unfold miss
    by_cases he : (4:Rat) < t^2
    · have hx : ¬ t^2 ≤ 4 := Rat.not_le.mpr he
      simp [hl,hr,hx,he] <;> omega
    · have hx : t^2 ≤ 4 := Rat.not_lt.mp he
      simp [hl,hr,hx,he] <;> omega

end Radical

#print axioms Radical.involution
#print axioms Radical.factors
#print axioms Radical.pair
#print axioms Radical.unit_test
#print axioms Radical.all_algebraic
#print axioms Radical.rational_arcs
#print axioms Radical.count
