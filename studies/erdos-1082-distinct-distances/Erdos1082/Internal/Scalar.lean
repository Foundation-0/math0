/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public section

/-! Scalar inequalities (10)–(15) of the successive-deletion proof over an ordered ring. -/

open Lean Grind
namespace Erdos1082.Internal.Scalar
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem square (x : R) : 0 ≤ x*x := by
  have h : 0 ≤ x ∨ x ≤ 0 := by grind
  cases h with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by grind
    have h2 := OrderedRing.mul_nonneg h1 h1
    grind


/-- Equations (10)–(12) imply (13) in PEEL.md. With the scaling there,
    v means F² V, r means F² λ tr(UM), and a means FA. All denominators
    are cleared. The conclusion is four times the polynomial in (13). -/
theorem weighted (l j w p E Y F T a v r : R)
    (ha : a = l+w-j)
    (h10 : 4*v ≤ 4*p*(w-j) - 4*(w-j)*(w-j) + 4*(p+l)*j + (F-4*l)*(Y-j))
    (h11 : 6*r ≤ 2*(1+3*T)*a*l + 2*E*l + v)
    (h12 : 4*a*((1+T)*l-j) - (w+l*T)*(w+l*T) ≤ 8*r) :
    (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j - (F-4*l)*(Y-j)
      + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0 := by
  subst a
  grind

/-- Monotone replacements and completion of the square in (13).
    P is Q+ρ. The argument D is D_* from the test. -/
theorem reduce (l j w p E Y F T S e y L P D : R)
    (h13 : (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j
        - (F-4*l)*(Y-j) + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0)
    (hF : F ≤ 1) (hFl : 4*l ≤ F) (hj : 0 ≤ j) (hjY : j ≤ Y)
    (hY : Y ≤ y) (hyl : y ≤ l) (hB : 2*L-(y-j) ≤ 2*l)
    (hE : E ≤ e) (hp : p ≤ P) (hT : 0 ≤ T) (hS : T ≤ S)
    (hS' : 15*S ≤ 2) (hw : 0 ≤ w)
    (hD : 2*P+10*y-(2-9*S)*L ≤ 2*D) :
    (4-12*S-3*S*S)*l*l - 4*(2*e+(5-3*S)*j)*l + 16*j*j
      - (1-4*l)*(y-j) - 4*D*D ≤ 0 := by
  have hl : 0 ≤ l := by grind
  have he := OrderedRing.mul_le_mul_of_nonneg_right hE hl
  have hs := OrderedRing.mul_le_mul_of_nonneg_right hS hl
  have ht₁ := OrderedRing.mul_nonneg (show 0 ≤ S+T by grind) hl
  have ht₂ := OrderedRing.mul_nonneg (show 0 ≤ (12+3*(S+T))*l-12*j by grind)
    (show 0 ≤ S*l-T*l by grind)
  have hf₁ := OrderedRing.mul_le_mul_of_nonneg_left hY (show 0 ≤ F-4*l by grind)
  have hf₂ := OrderedRing.mul_le_mul_of_nonneg_right hF (show 0 ≤ y-j by grind)
  have hs₁ := OrderedRing.mul_le_mul_of_nonneg_left hB (show 0 ≤ 2-9*S by grind)
  have hs₂ := OrderedRing.mul_nonneg (show 0 ≤ S by grind) (show 0 ≤ y-j by grind)
  have hd : 2*p+10*j-(2-9*T)*l ≤ 2*D := by grind
  have hdw := OrderedRing.mul_le_mul_of_nonneg_right hd hw
  have hsquare := square (w-2*D)
  grind

/-- Replace l by B. In this lemma C is four times c in (14), and K is 5−3S. -/
theorem monotone (C K B l e j y D : R)
    (hC : 0 ≤ C) (hK' : K ≤ 5) (hj : 0 ≤ j) (hy : j ≤ y)
    (hl : B ≤ l) (hslope : 4*(2*e+5*y) ≤ 2*C*B)
    (h : C*l*l - 4*(2*e+K*j)*l + 16*j*j - (1-4*l)*(y-j) - 4*D*D ≤ 0) :
    C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hK' hj
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hl hC
  have h3 : 0 ≤ C*(l+B)-4*(2*e+K*j)+4*(y-j) := by grind
  have h4 := OrderedRing.mul_nonneg h3 (show 0 ≤ l-B by grind)
  grind

/-- Compare with the strict table test by shifting B to L and j to y. -/
theorem shift (C K B L e j y D d : R)
    (hC : C ≤ 4) (hK : 0 ≤ K) (he : 0 ≤ e) (hj : 0 ≤ j)
    (hy : y = j+2*d) (hl : L = B+d) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hslope : 1+32*y ≤ 2*K*(2*L-y))
    (h : C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0)
    (htest : 4*(2*e+K*y)*L + 4*D*D < C*L*L + 16*y*y) : False := by
  subst L
  subst y
  have h1 := OrderedRing.mul_nonneg hK hj
  have h2 := OrderedRing.mul_nonneg hK hd
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hC hb
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right hC hd
  have h5 : 0 ≤ -(2*C*B+C*d) + 4*(2*e+K*(j+2*d))
      + 8*K*B - 64*(j+2*d) + 64*d - 2 + 8*B := by grind
  have h6 := OrderedRing.mul_nonneg h5 hd
  grind

/-- Test (14) forces l < L - (y-j)/2, using (13) only when l > 0.
    d is (y-j)/2, P is Q+ρ, and D is D_*. -/
theorem test (l j w p E Y F T S e y L P D d : R)
    (h13 : 0 < l → (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j
        - (F-4*l)*(Y-j) + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0)
    (hF : F ≤ 1) (hFl : 4*l ≤ F) (hj : 0 ≤ j) (hjY : j ≤ Y)
    (hY : Y ≤ y) (he : 0 ≤ e) (hE : E ≤ e) (hp : p ≤ P) (hT : 0 ≤ T)
    (hS : T ≤ S) (hw : 0 ≤ w) (hd : y = j+2*d)
    (hS' : 15*S ≤ 2)
    (hslope₁ : 1+32*y ≤ 2*(5-3*S)*(2*L-y))
    (hslope₂ : 4*(2*e+5*y) ≤ (4-12*S-3*S*S-6*S)*(2*L-y))
    (hD : 2*P+10*y-(2-9*S)*L ≤ 2*D)
    (htest : 4*(2*e+(5-3*S)*y)*L+4*D*D < (4-12*S-3*S*S)*L*L+16*y*y) :
    l < L-d := by
  apply Std.not_le.mp
  intro hB
  have hs : 0 ≤ S := by grind
  have hK : 0 ≤ 5-3*S := by grind
  have h₀ : 0 ≤ 2*L-3*y := by
    apply Std.not_lt.mp
    intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left
      (show 2*L-y ≤ 2*y by grind) hK
    have h2 := OrderedRing.mul_nonneg hs (show 0 ≤ y by grind)
    grind
  have hl : 0 < l := by
    have h1 := OrderedRing.mul_nonneg hs (show 0 ≤ 2*L-y by grind)
    grind
  have hsq := OrderedRing.mul_nonneg hs hs
  have hsq₂ := OrderedRing.mul_le_mul_of_nonneg_left hS' hs
  have hC : 0 ≤ 4-12*S-3*S*S := by grind
  have h1 := reduce l j w p E Y F T S e y L P D (h13 hl) hF hFl hj hjY
    hY (by grind) (by grind) hE hp hT hS hS' hw hD
  have h2 := OrderedRing.mul_nonneg hs (show 0 ≤ 2*L-y by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left (show 2*L-y ≤ 2*(L-d) by grind) hC
  have h4 := monotone (4-12*S-3*S*S) (5-3*S) (L-d) l e j y D
    hC (by grind) hj (by grind) hB (by grind) h1
  exact shift (4-12*S-3*S*S) (5-3*S) (L-d) L e j y D d
    (by grind) hK he hj hd (by grind) (by grind) (by grind) hslope₁ h4 htest

/-- Combine the four supporting lines of the row cost into (15).
    r is c_v/n, P is Q+ρ. -/
theorem charge (r U W F f p P l L j y Y u : R)
    (hU : 4*U = F-4*l-4*p) (hW : 2*W ≤ F-2*U+2*Y-4*j)
    (hu : 4*u = f-4*L-4*P) (hp : p ≤ P) (hf : f ≤ F)
    (hj : j ≤ y) (hY : Y ≤ y) (hl : 2*l < 2*L-y+j)
    (h1 : U ≤ r) (h2 : 7*U-W ≤ 3*r) (h3 : 4*U-W ≤ r) (h4 : 6*U-2*W ≤ r) :
    u < r ∧ 16*u-f+2*y < 6*r ∧ 10*u-f+2*y < 2*r ∧ 8*u-f+2*y < r := by
  grind
end Erdos1082.Internal.Scalar
