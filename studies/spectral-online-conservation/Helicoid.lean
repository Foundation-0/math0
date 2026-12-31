prelude
import Bands

namespace Helicoid
open Lean.Grind Bands

/-- At index n+1 this counts words of total size n in units of sizes one and two,
with the empty word at n = 0. -/
def fib : Nat → Rat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem addition (m n : Nat) :
    fib (m+n+1) = fib (m+1)*fib (n+1)+fib m*fib n := by
  suffices h : ∀ j, fib (m+j+1) = fib (m+1)*fib (j+1)+fib m*fib j ∧
      fib (m+j+2) = fib (m+1)*fib (j+2)+fib m*fib (j+1) from (h n).1
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero, fib]
    grind
  | succ j ih =>
    refine ⟨ih.2,?_⟩
    change fib (m+j+1+2) = fib (m+1)*fib (j+1+2)+fib m*fib (j+2)
    rw [fib, show fib (j+1+2) = fib (j+2)+fib (j+1) from fib.eq_3 (j+1)]
    rw [ih.2, ih.1, fib.eq_3 j]
    grind

theorem pascal_norm (m : Nat) :
    fib (m+1)^2 + fib m^2 = fib (2*m+1) := by
  rw [show 2*m = m+m by omega, addition]
  grind

def induced (R a x w : Rat) := x^2 + (R^2+a^2)*w^2

theorem induced_defect (R a x w : Rat) :
    induced R a x w = induced R 0 x w + a^2*w^2 := by unfold induced; grind

/-- Rotation invariance permits evaluation at angle zero. The normal
(0,-a,R) has squared length D. The second form paired with that
unnormalised normal has diagonal zero and mixed coefficient -a. -/
def curvature (R a : Rat) := -(a^2)/(R^2+a^2)^2

theorem gauss (R a : Rat) (hr : R ≠ 0) :
    curvature R a * (R^2+a^2)^2 = 0*0 - (-a)*(-a) := by
  have := OrderedRing.sq_pos hr
  have := OrderedRing.sq_nonneg (a:=a)
  have hd := OrderedRing.sq_pos (show R^2+a^2 ≠ 0 by grind)
  unfold curvature
  rw [Rat.div_mul_cancel (Ne.symm (Rat.lt_iff_le_and_ne.mp hd).2)]
  grind

def aperture (R ρ a : Rat) := 1/ρ - R/(R^2+a^2)
def frame (R ρ y a x v : Rat) := ρ*(v + y*aperture R ρ a*x)
def energy (R ρ y a x v : Rat) := x^2 + frame R ρ y a x v ^ 2
def tilt (R ρ y : Rat) := ρ*y/R

theorem determinant (ρ c : Rat) :
    (1+ρ^2*c^2)*ρ^2 - (ρ^2*c)^2 = ρ^2 := by grind

theorem shear_change (R ρ y a x v : Rat) (hr : R ≠ 0) :
    frame R ρ y a x v = frame R ρ y 0 x v + shift (tilt R ρ y) R a * x := by
  have ha := OrderedRing.sq_nonneg (a:=a)
  have hR := OrderedRing.sq_pos hr
  have he := shift_eq (tilt R ρ y) R a hr
  have ht : tilt R ρ y * R = ρ*y := Rat.div_mul_cancel hr
  have hd : R/(R^2+a^2)*(R^2+a^2) = R := Rat.div_mul_cancel (by grind)
  have hi : R/(R^2+0^2)*(R^2+0^2) = R := Rat.div_mul_cancel (by grind)
  have key : (frame R ρ y a x v - frame R ρ y 0 x v - shift (tilt R ρ y) R a*x) *
      (R^2*(R^2+a^2)) = 0 := by
    unfold frame aperture
    grind
  have := Rat.mul_pos hR (show 0 < R^2+a^2 by grind)
  have := Rat.mul_eq_zero.mp key
  grind

/-- A fixed tangent vector, specified in the zero-pitch orthonormal frame. -/
def velocity (R ρ y x w : Rat) := w/ρ-y*aperture R ρ 0*x

theorem flat_frame (R ρ y x w : Rat) (hρ : ρ ≠ 0) :
    frame R ρ y 0 x (velocity R ρ y x w) = w := by
  have : w/ρ*ρ = w := Rat.div_mul_cancel hρ
  unfold frame velocity
  grind

theorem defect (R ρ y a x w : Rat) (hr : R ≠ 0) (hρ : ρ ≠ 0) :
    let D := R^2+a^2
    let b := tilt R ρ y * x
    (energy R ρ y a x (velocity R ρ y x w) - (x^2+w^2))*D^2 =
      a^2*(2*w*b*D + a^2*b^2) := by
  dsimp only
  unfold energy
  rw [shear_change _ _ _ _ _ _ hr, flat_frame _ _ _ _ _ hρ]
  have := shift_eq (tilt R ρ y) R a hr
  grind

theorem pascal_limit (R ρ y : Rat) (hρ : ρ ≠ 0) (m : Nat) :
    energy R ρ y 0 (fib (m+1)) (velocity R ρ y (fib (m+1)) (fib m)) = fib (2*m+1) := by
  unfold energy
  rw [flat_frame _ _ _ _ _ hρ, pascal_norm]

theorem pascal_warp (R ρ y a : Rat) (hr : R ≠ 0) (hρ : ρ ≠ 0) (m : Nat) :
    let D := R^2+a^2
    let b := tilt R ρ y * fib (m+1)
    (energy R ρ y a (fib (m+1)) (velocity R ρ y (fib (m+1)) (fib m)) - fib (2*m+1))*D^2 =
      a^2*(2*fib m*b*D + a^2*b^2) := by
  have := defect R ρ y a (fib (m+1)) (fib m) hr hρ
  rw [pascal_norm] at this
  exact this

theorem pinch (q w b : Rat) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    let e := (w+q*b)^2-w^2
    (-q)*(w^2+2*b^2) ≤ e ∧ e ≤ q*(w^2+2*b^2) := by
  dsimp only
  have hl := Rat.mul_nonneg hq (OrderedRing.sq_nonneg (a:=w+b))
  have hu := Rat.mul_nonneg hq (OrderedRing.sq_nonneg (a:=w-b))
  have hs := Rat.mul_nonneg hq (OrderedRing.sq_nonneg (a:=b))
  have he := Rat.mul_nonneg (show 0 ≤ 1-q by grind) hs
  have hf := OrderedRing.sq_nonneg (a:=q*b)
  have plus : (w+q*b)^2-w^2 - q*(w^2+2*b^2) =
      -(q*(w-b)^2) - (1-q)*(q*b^2) := by grind
  have minus : (w+q*b)^2-w^2 + q*(w^2+2*b^2) =
      q*(w+b)^2 + q*b^2 + (q*b)^2 := by grind
  grind

theorem uniform_bound (R ρ y a x w : Rat) (hr : R ≠ 0) (hρ : ρ ≠ 0) :
    let e := energy R ρ y a x (velocity R ρ y x w) - (x^2+w^2)
    let B := a^2*(w^2 + 2*(tilt R ρ y*x)^2)
    (-B) ≤ R^2*e ∧ R^2*e ≤ B := by
  let q := a^2/(R^2+a^2)
  let b := tilt R ρ y*x
  have hu := OrderedRing.sq_pos hr
  have hv := OrderedRing.sq_nonneg (a:=a)
  have hd : 0 < R^2+a^2 := by grind
  have hq : q*(R^2+a^2) = a^2 := Rat.div_mul_cancel (by grind)
  have h₀ : 0 ≤ q := by
    have hk : 0 ≤ q*(R^2+a^2) := by rw [hq]; exact hv
    rw [OrderedRing.mul_nonneg_iff] at hk
    grind
  have h₁ : q ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [hq]
    grind
  have hs : shift (tilt R ρ y) R a * x = q*b := by
    unfold shift b q
    simp only [Rat.div_def]
    grind
  have hq' : R^2*q ≤ a^2 := by
    have := Rat.mul_nonneg h₀ hv
    have : R^2*q + q*a^2 = a^2 := by grind
    grind
  have hn : 0 ≤ w^2+2*b^2 := by
    have := OrderedRing.sq_nonneg (a:=w)
    have := OrderedRing.sq_nonneg (a:=b)
    grind
  have hub := Rat.mul_le_mul_of_nonneg_right hq' hn
  have hm := Rat.mul_le_mul_of_nonneg_left (pinch q w b h₀ h₁).1 (Rat.le_iff_lt_or_eq.mpr (.inl hu))
  have hp := Rat.mul_le_mul_of_nonneg_left (pinch q w b h₀ h₁).2 (Rat.le_iff_lt_or_eq.mpr (.inl hu))
  dsimp only
  unfold energy
  rw [shear_change _ _ _ _ _ _ hr, flat_frame _ _ _ _ _ hρ,hs]
  rw [show tilt R ρ y*x = b from rfl]
  rw [show x^2+(w+q*b)^2-(x^2+w^2) = (w+q*b)^2-w^2 by grind]
  rw [show R^2*(-q*(w^2+2*b^2)) = -(R^2*q*(w^2+2*b^2)) by grind] at hm
  rw [show R^2*(q*(w^2+2*b^2)) = R^2*q*(w^2+2*b^2) by grind] at hp
  grind

/-- For the usual screw surface, the cleared Gauss equation gives a sharp
curvature bound away from the axis. -/
theorem curvature_bound (R a : Rat) (hr : R ≠ 0) :
    -(a^2) ≤ curvature R a * R^4 ∧ curvature R a ≤ 0 := by
  have h := gauss R a hr
  have hu := OrderedRing.sq_pos hr
  have hv := OrderedRing.sq_nonneg (a:=a)
  have hd := OrderedRing.sq_pos (show R^2+a^2 ≠ 0 by grind)
  have he : curvature R a * (R^2+a^2)^2 = -(a^2) := by rw [h]; grind
  have hc : curvature R a ≤ 0 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [he]
    grind
  have hw : R^4 ≤ (R^2+a^2)^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 2*R^2+a^2 by grind) hv
    have : (R^2+a^2)^2 = R^4+(2*R^2+a^2)*a^2 := by grind
    grind
  have hh := Rat.mul_le_mul_of_nonneg_left hw (show 0 ≤ -curvature R a by grind)
  rw [Rat.neg_mul, Rat.neg_mul, he] at hh
  grind

end Helicoid

#print axioms Helicoid.addition
#print axioms Helicoid.pascal_norm
#print axioms Helicoid.induced_defect
#print axioms Helicoid.gauss
#print axioms Helicoid.determinant
#print axioms Helicoid.shear_change
#print axioms Helicoid.flat_frame
#print axioms Helicoid.defect
#print axioms Helicoid.pascal_limit
#print axioms Helicoid.pascal_warp
#print axioms Helicoid.pinch
#print axioms Helicoid.uniform_bound
#print axioms Helicoid.curvature_bound
