prelude
import Init.Grind
import Init.Grind.Ordered.Rat

/-! The Floquet variable is doubled. This keeps the discriminant test integral,
including both ramification values of the projective Cayley chart. -/

namespace Circle
open Lean.Grind Std

variable {K : Type} [CommRing K]

/-- Real and imaginary parts of 4 P((x+i y)/2) = 0 for P(z) = z² - t z + 1. -/
def Root (t x y : K) : Prop :=
  x^2 - y^2 - 2*t*x + 4 = 0 ∧ 2*(x-t)*y = 0

def UnitRoot (x y : K) : Prop := x^2 + y^2 = 4

def cayley (t u v : K) := (2-t)*u^2 - (2+t)*v^2

def bez (t x y : K) := (2-t)*x*y + (2+t)

/-- Bezoutian of the Cayley polynomial and the odd polynomial X. -/
theorem bezout (t x y : K) :
    cayley t x 1 * y - x * cayley t y 1 = (x-y)*bez t x y := by
  unfold cayley bez
  grind

/-- Clearing (u-i v)² for z = (u+i v)/(u-i v). -/
theorem cayley_pullback (t u v : K) :
    (u^2-v^2) - t*(u^2+v^2) + (u^2-v^2) = cayley t u v := by
  unfold cayley
  grind

/-- The homogeneous chart reaches -1 at u = 0 and +1 at v = 0. -/
theorem cayley_coordinates (u v : K) :
    (2*(u^2-v^2))^2 + (4*u*v)^2 = 4*(u^2+v^2)^2 := by grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def PSD (t : K) : Prop := ∀ u v : K, 0 ≤ (2-t)*u^2 + (2+t)*v^2

theorem psd_iff (t : K) : PSD t ↔ -2 ≤ t ∧ t ≤ 2 := by
  constructor
  · intro h
    have := h 1 0
    have := h 0 1
    grind
  · rintro ⟨hl, hr⟩ u v
    have := OrderedRing.mul_nonneg (show 0 ≤ 2-t by grind) (OrderedRing.sq_nonneg (a:=u))
    have := OrderedRing.mul_nonneg (show 0 ≤ 2+t by grind) (OrderedRing.sq_nonneg (a:=v))
    grind

theorem discriminant (t : K) : PSD t ↔ t^2 ≤ 4 := by
  rw [psd_iff]
  have := OrderedRing.mul_nonneg_iff (a:=2-t) (b:=2+t)
  have : (2-t)*(2+t) = 4-t^2 := by grind
  grind

theorem zero_product {x y : K} (h : x*y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact .inl hx
  by_cases hy : y = 0
  · exact .inr hy
  have := OrderedRing.mul_pos (OrderedRing.sq_pos hx) (OrderedRing.sq_pos hy)
  have : x^2*y^2 = 0 := by grind
  grind

theorem square_fibre {x y : K} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have := zero_product (show (x-y)*(x+y) = 0 by grind)
  grind

theorem root_cases (t x y : K) :
    Root t x y ↔ (x = t ∧ y^2 = 4-t^2) ∨ (y = 0 ∧ (x-t)^2 = t^2-4) := by
  unfold Root
  constructor
  · rintro ⟨h, k⟩
    have := zero_product (show (x-t)*y = 0 by grind)
    grind
  · grind

/-- No splitting or square-root hypothesis is needed to test an existing root. -/
theorem root_iff_psd {t x y : K} (h : Root t x y) : UnitRoot x y ↔ PSD t := by
  rw [discriminant]
  unfold UnitRoot
  rcases (root_cases t x y).mp h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
  · have := OrderedRing.sq_nonneg (a:=y)
    grind
  · constructor
    · intro e
      have : 2*(t*x) = 8 := by grind
      have ht : t*x = 4 := by grind
      have : (t-x)*x = 0 := by grind
      have := zero_product this
      grind
    · intro ht
      by_cases he : x-t = 0
      · grind
      have := OrderedRing.sq_pos he
      rw [hx] at this
      grind

/-- Two linear factors in the doubled variable. Sum and product are Vieta's
relations, followed by an exhaustive test against arbitrary complex points. -/
def Split (t x y u v : K) : Prop :=
  x+u = 2*t ∧ y+v = 0 ∧ x*u-y*v = 4 ∧ x*v+y*u = 0 ∧
  ∀ a b, Root t a b ↔ (a=x ∧ b=y) ∨ (a=u ∧ b=v)

theorem elliptic_split {t r : K} (hr : r^2 = 4-t^2) : Split t t r t (-r) := by
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  intro a b
  rw [root_cases]
  constructor
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · have := square_fibre (show b^2 = r^2 by grind)
      grind
    · have := OrderedRing.sq_nonneg (a:=a-t)
      rw [ha] at this
      have := OrderedRing.sq_nonneg (a:=r)
      have := square_fibre (show (a-t)^2 = (0:K)^2 by grind)
      have := square_fibre (show r^2 = (0:K)^2 by grind)
      grind
  · grind

theorem hyperbolic_split {t r : K} (hr : r^2 = t^2-4) :
    Split t (t+r) 0 (t-r) 0 := by
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  intro a b
  rw [root_cases]
  constructor
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · have := OrderedRing.sq_nonneg (a:=b)
      have := OrderedRing.sq_nonneg (a:=r)
      have := square_fibre (show b^2 = (0:K)^2 by grind)
      have := square_fibre (show r^2 = (0:K)^2 by grind)
      grind
    · have := square_fibre (show (a-t)^2 = r^2 by grind)
      grind
  · grind

def HasRadicals (K : Type) [CommRing K] [LE K] : Prop :=
  ∀ d : K, 0 ≤ d → ∃ r : K, r^2 = d

theorem splitting (rad : HasRadicals K) (t : K) : ∃ x y u v, Split t x y u v := by
  by_cases h : t^2 ≤ 4
  · obtain ⟨r,hr⟩ := rad (4-t^2) (by grind)
    exact ⟨_,_,_,_, elliptic_split hr⟩
  obtain ⟨r,hr⟩ := rad (t^2-4) (by grind)
  exact ⟨_,_,_,_, hyperbolic_split hr⟩

theorem all_roots (rad : HasRadicals K) (t : K) :
    (∀ x y, Root t x y → UnitRoot x y) ↔ PSD t := by
  obtain ⟨x,y,u,v,_,_,_,_,h⟩ := splitting rad t
  have hx := (h x y).mpr (.inl ⟨rfl,rfl⟩)
  exact ⟨fun g => (root_iff_psd hx).mp (g x y hx), fun g _ _ e => (root_iff_psd e).mpr g⟩

theorem collision {t x y u v : K} (h : Split t x y u v) :
    (x = u ∧ y = v) ↔ t^2 = 4 := by
  obtain ⟨hs,hi,hp,_,hr⟩ := h
  constructor
  · rintro ⟨rfl,rfl⟩
    have : x = t := by grind
    have : y = 0 := by grind
    grind
  · intro ht
    have hx := (root_cases _ _ _).mp ((hr x y).mpr (.inl ⟨rfl,rfl⟩))
    have hy : y = 0 := by
      by_cases he : y = 0
      · exact he
      have := OrderedRing.sq_pos he
      grind
    have hxt : x = t := by
      by_cases he : x-t = 0
      · grind
      have := OrderedRing.sq_pos he
      have hzero : (x-t)^2 = 0 := by grind
      rw [hzero] at this
      grind
    grind

/-- Incidence with the projective Cayley parameter [u:v]. -/
def Chart (x y u v : K) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ x*u+y*v = 2*u ∧ y*u-x*v = 2*v

theorem chart_iff (x y : K) : (∃ u v, Chart x y u v) ↔ UnitRoot x y := by
  unfold Chart UnitRoot
  constructor
  · rintro ⟨u,v,hn,ha,hb⟩
    have hz : (x^2+y^2-4)*(u^2+v^2) = 0 := by grind
    have := zero_product hz
    have hu := OrderedRing.sq_nonneg (a:=u)
    have hv := OrderedRing.sq_nonneg (a:=v)
    rcases hn with h|h <;> have := OrderedRing.sq_pos h <;> grind
  · intro h
    by_cases he : x = -2
    · have hy : y = 0 := by
        have := square_fibre (show y^2 = (0:K)^2 by grind)
        grind
      exact ⟨0,1,by grind⟩
    exact ⟨x+2,y,by grind⟩

theorem chart_root {t x y u v : K} (h : Chart x y u v) :
    Root t x y ↔ cayley t u v = 0 := by
  have hn := (chart_iff x y).mp ⟨_,_,h⟩
  obtain ⟨hne,hr,hi⟩ := h
  unfold UnitRoot at hn
  have hd : u^2+v^2 ≠ 0 := by
    have := OrderedRing.sq_nonneg (a:=u)
    have := OrderedRing.sq_nonneg (a:=v)
    rcases hne with h|h <;> have := OrderedRing.sq_pos h <;> grind
  have hc : cayley t u v = (x-t)*(u^2+v^2) := by unfold cayley; grind
  rw [hc]
  constructor
  · intro hz
    have ht := (discriminant t).mp ((root_iff_psd hz).mp hn)
    rcases (root_cases _ _ _).mp hz with h' | ⟨_,he⟩
    · rw [h'.1]
      grind
    by_cases heq : x-t = 0
    · grind
    have := OrderedRing.sq_pos heq
    rw [he] at this
    grind
  · intro hz
    have := zero_product hz
    unfold Root
    grind

/-- For z = s/(1-s), clearing the denominator detects Re s = 1/2. -/
theorem critical_line {x y σ τ : K}
    (hr : x*(1-σ)+y*τ = 2*σ) (hi : y*(1-σ)-x*τ = 2*τ)
    (hd : (1-σ)^2+τ^2 ≠ 0) : UnitRoot x y ↔ 2*σ = 1 := by
  have h : (x^2+y^2-4)*((1-σ)^2+τ^2) = 4*(2*σ-1) := by grind
  unfold UnitRoot
  constructor
  · intro he
    rw [he] at h
    have : 4*(2*σ-1) = 0 := by grind
    grind
  · intro he
    have := zero_product (show (x^2+y^2-4)*((1-σ)^2+τ^2) = 0 by grind)
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The normalised palindromic linear polynomial has only the root -1. -/
theorem linear_minimum (x y : K) (hx : x+2 = 0) (hy : y = 0) :
    UnitRoot x y := by unfold UnitRoot; grind

end Circle

#print axioms Circle.bezout
#print axioms Circle.cayley_pullback
#print axioms Circle.cayley_coordinates
#print axioms Circle.psd_iff
#print axioms Circle.discriminant
#print axioms Circle.zero_product
#print axioms Circle.square_fibre
#print axioms Circle.root_cases
#print axioms Circle.root_iff_psd
#print axioms Circle.elliptic_split
#print axioms Circle.hyperbolic_split
#print axioms Circle.splitting
#print axioms Circle.all_roots
#print axioms Circle.collision
#print axioms Circle.chart_iff
#print axioms Circle.chart_root
#print axioms Circle.critical_line
#print axioms Circle.linear_minimum
