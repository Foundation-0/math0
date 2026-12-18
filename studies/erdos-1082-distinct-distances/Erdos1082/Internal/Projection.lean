/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public section

/-! Scalar projection, endpoint and rejection steps of the earlier argument. -/

open Lean Grind
namespace Erdos1082.Internal.Projection
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem sq (x : R) : 0 ≤ x*x := by
  have h : 0 ≤ x ∨ 0 ≤ -x := by grind
  cases h with
  | inl a => exact OrderedRing.mul_nonneg a a
  | inr a =>
    have hs := OrderedRing.mul_nonneg a a
    grind

/-- Baseline (2),(4),(5) to (6), after clearing denominators. -/
theorem weighted (A l B r T V q u j h Z d : R)
    (hl : 0 < l) (hB : 0 ≤ B) (hj : 0 ≤ j)
    (ht : 0 ≤ T) (hh : -j ≤ h) (ha : A = l+h)
    (tr : 4*A*(l*(1+T)-B) - (h+j+l*T)*(h+j+l*T) ≤ 8*l*r)
    (var : V ≤ q*h - h*h + (q+u)*j)
    (upper : 6*l*r ≤ l*(2*(1+3*T)*A+3*Z)+V)
    (total : B ≤ Z)
    (dd : 2*q+6*Z+4*j-(2-9*T)*l ≤ 2*d) :
    (4-12*T-3*T*T)*l*l ≤ 4*((6*Z+j)*l + u*j + d*d) := by
  subst A
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right total (show 0 ≤ l by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right total (show 0 ≤ h+j by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right dd (show 0 ≤ h+j by grind)
  have h4 := OrderedRing.mul_nonneg hB hj
  have h5 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht hj) (show 0 ≤ l by grind)
  have h6 := sq j
  have h7 := sq (h+j-2*d)
  grind

theorem endpoint (D U M E : R) (diam : 1 ≤ 4*D)
    (hh : (D-M)*(1+U)*(1-U) ≤ 2*U*D*(1-U)+2*(U*M+E)*(1+U)) :
    (1-U)*(1-U) ≤ 4*M*(1+U)*(1+U) + 8*E*(1+U) := by
  have pos := OrderedRing.mul_le_mul_of_nonneg_right diam (sq (1-U))
  grind

theorem reject (L r c C b B d D : R)
    (hL : 0 < L) (hr : L ≤ r)
    (hc : c ≤ C) (hb : B ≤ b) (hd : D ≤ d)
    (hd0 : 0 ≤ d) (hc0 : 0 ≤ c)
    (gap : b*L+d < c*L*L)
    (necessary : C*r*r ≤ B*r+D) : False := by
  have hn : 0 ≤ L := by grind
  have hp : 0 < r := by grind
  have hm : 0 ≤ r := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hc (sq r)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hb hm
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (show c*r*r ≤ b*r+d by grind) hn
  have h4 := OrderedRing.mul_lt_mul_of_pos_right gap hp
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left hr hd0
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left hr
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc0 hn) hm)
  grind
end Erdos1082.Internal.Projection
