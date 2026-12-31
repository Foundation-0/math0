import Sym2CubicHankel.HankelMomentCone

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace Sym2CubicHankel

/-!
# Cubic Skew Separators on the Symmetric and Asymmetric Moment Boxes

On the symmetric interval `[-2,2]` the reflection `x ↦ -x` preserves every
quadratic moment functional while negating the signed cubic skew `m3`.  On
the asymmetric `Sym^2` trace box `[-1,3]` the shifted Stieltjes forms
`E[(x+1)(a+bx)^2]` and `E[(3-x)(a+bx)^2]`, together with the box form
`E[(x+1)(3-x)(a+bx)^2]`, yield exact determinant inequalities coupling
`(m1,m2,m3,m4)` strictly.  We also isolate the sharp non-CM and CM
fourth-moment intervals, their strict interior Sato--Tate / CM points, and
explicit cubic and quartic polynomial separators.
-/

section SymmetricBox

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Reflection of a finite atomic law about the origin. -/
def flipLaw (μ : List (Pt K)) : List (Pt K) :=
  μ.map (fun p => (p.1, -p.2))

/-- A finite atomic probability law supported on the symmetric box `[-B,B]`. -/
def IsSymBoxLaw (B : K) (μ : List (Pt K)) : Prop :=
  (∀ p ∈ μ, 0 ≤ p.1) ∧ (∀ p ∈ μ, -B ≤ p.2 ∧ p.2 ≤ B) ∧ mom μ 0 = 1

theorem mom_flip_zero (μ : List (Pt K)) : mom (flipLaw μ) 0 = mom μ 0 := by
  unfold flipLaw mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem mom_flip_one (μ : List (Pt K)) : mom (flipLaw μ) 1 = - mom μ 1 := by
  unfold flipLaw mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem mom_flip_two (μ : List (Pt K)) : mom (flipLaw μ) 2 = mom μ 2 := by
  unfold flipLaw mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem mom_flip_three (μ : List (Pt K)) : mom (flipLaw μ) 3 = - mom μ 3 := by
  unfold flipLaw mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem mom_flip_four (μ : List (Pt K)) : mom (flipLaw μ) 4 = mom μ 4 := by
  unfold flipLaw mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem flipLaw_isSymBoxLaw {B : K} {μ : List (Pt K)} (hμ : IsSymBoxLaw B μ) :
    IsSymBoxLaw B (flipLaw μ) := by
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hμ.1 q hq
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hb := hμ.2.1 q hq
    constructor <;> grind
  · rw [mom_flip_zero]
    exact hμ.2.2

/-- Every quadratic functional is blind to the reflection, hence blind to the
    sign of the cubic skew. -/
theorem q2_flip_eq (μ : List (Pt K)) (h1 : mom μ 1 = 0) (a b : K) :
    q2 (flipLaw μ) a b = q2 μ a b := by
  rw [q2_expand, q2_expand, mom_flip_zero, mom_flip_one, mom_flip_two, h1]
  grind

theorem det1_flip_eq (μ : List (Pt K)) :
    det1 (flipLaw μ) = det1 μ := by
  unfold det1
  rw [mom_flip_two, mom_flip_one]
  grind

end SymmetricBox

/-- A concrete rational law on `[-2,2]` with moment tuple `(1,0,1,1,3)`. -/
def skewNC : List (Pt Rat) :=
  [((1 : Rat) / 3, -1), ((1 : Rat) / 2, 0), ((1 : Rat) / 6, 2)]

theorem skewNC_isSymBoxLaw : IsSymBoxLaw (2 : Rat) skewNC := by
  constructor
  · intro p hp
    simp only [skewNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [skewNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold skewNC mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem skewNC_moments :
    mom skewNC 0 = 1 ∧ mom skewNC 1 = 0 ∧ mom skewNC 2 = 1
      ∧ mom skewNC 3 = 1 ∧ mom skewNC 4 = 3 := by
  unfold skewNC mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- There is an exact rational pair of laws on the symmetric box `[-2,2]`
    with identical moments `(m0,m1,m2,m4)` but opposite non-zero cubic skew
    `m3 = ±1`.  No quadratic moment condition can tell them apart. -/
theorem quadratic_invisible_cubic_skew :
    ∃ μ ν : List (Pt Rat),
      IsSymBoxLaw 2 μ ∧ IsSymBoxLaw 2 ν ∧
      mom μ 0 = mom ν 0 ∧ mom μ 1 = mom ν 1 ∧ mom μ 2 = mom ν 2 ∧
      mom μ 4 = mom ν 4 ∧ mom μ 3 = 1 ∧ mom ν 3 = -1 := by
  refine ⟨skewNC, flipLaw skewNC, skewNC_isSymBoxLaw,
    flipLaw_isSymBoxLaw skewNC_isSymBoxLaw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mom_flip_zero]
  · rw [mom_flip_one]; rw [skewNC_moments.2.1]; grind
  · rw [mom_flip_two]
  · rw [mom_flip_four]
  · exact skewNC_moments.2.2.2.1
  · rw [mom_flip_three]; rw [skewNC_moments.2.2.2.1]

section AsymmetricBox

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- If a sum of non-negative terms is zero, every term is zero. -/
theorem sumL_eq_zero_of_nonneg (l : List K) (h : ∀ x ∈ l, 0 ≤ x) (hz : sumL l = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx
    simp only [sumL] at hz
    have ha : 0 ≤ a := h a (by simp)
    have ht : 0 ≤ sumL t := sumL_nonneg t (fun y hy => h y (by simp [hy]))
    have ha0 : a = 0 := by grind
    have ht0 : sumL t = 0 := by grind
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha0
    · exact ih (fun y hy => h y (by simp [hy])) ht0 x hx'

theorem sumL_map_eq_zero {α : Type} (l : List α) (f : α → K) (h : ∀ x ∈ l, f x = 0) :
    sumL (l.map f) = 0 := by
  induction l with
  | nil => simp only [List.map_nil, sumL]
  | cons a t ih =>
    simp only [List.map_cons, sumL]
    have ha := h a (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [ha, ht]; grind

theorem sumL_map_affine {α : Type} (l : List α) (f g : α → K) (c d : K) :
    sumL (l.map (fun x => c * f x - d * g x)) =
      c * sumL (l.map f) - d * sumL (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons a t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- Determinant inequality for any everywhere non-negative binary quadratic
    form with positive leading coefficient. -/
theorem quad_det_nonneg (A B C : K)
    (hq : ∀ a b, 0 ≤ A * a ^ 2 + 2 * B * a * b + C * b ^ 2)
    (hA : 0 < A) : B ^ 2 ≤ A * C := by
  have h := hq B (-A)
  have e : A * B ^ 2 + 2 * B * B * (-A) + C * (-A) ^ 2 = A * (A * C - B ^ 2) := by
    grind
  rw [e] at h
  have hn := nonneg_of_mul_pos_nonneg A (A * C - B ^ 2) hA h
  grind

/-- Coefficients of `E[(x+1)(a+bx)^2]`. -/
def lowA (μ : List (Pt K)) : K := mom μ 1 + mom μ 0
def lowB (μ : List (Pt K)) : K := mom μ 2 + mom μ 1
def lowC (μ : List (Pt K)) : K := mom μ 3 + mom μ 2

/-- Coefficients of `E[(3-x)(a+bx)^2]`. -/
def upA (μ : List (Pt K)) : K := 3 * mom μ 0 - mom μ 1
def upB (μ : List (Pt K)) : K := 3 * mom μ 1 - mom μ 2
def upC (μ : List (Pt K)) : K := 3 * mom μ 2 - mom μ 3

theorem low_quad_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) :
    0 ≤ lowA μ * a ^ 2 + 2 * lowB μ * a * b + lowC μ * b ^ 2 := by
  have h := lowQ_nonneg μ hμ a b
  rw [lowQ_expand] at h
  unfold lowA lowB lowC
  grind

theorem up_quad_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) :
    0 ≤ upA μ * a ^ 2 + 2 * upB μ * a * b + upC μ * b ^ 2 := by
  have h := upQ_nonneg μ hμ a b
  rw [upQ_expand] at h
  unfold upA upB upC
  grind

/-- The lower shifted Stieltjes determinant is non-negative, including the
    boundary case where all mass sits at `-1`. -/
theorem low_det_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) :
    (lowB μ) ^ 2 ≤ lowA μ * lowC μ := by
  have hA_nonneg : 0 ≤ lowA μ := by
    have h := lowQ_nonneg μ hμ 1 0
    rw [lowQ_expand] at h
    unfold lowA
    grind
  by_cases hA : 0 < lowA μ
  · exact quad_det_nonneg (lowA μ) (lowB μ) (lowC μ) (low_quad_nonneg μ hμ) hA
  · have hA0 : lowA μ = 0 := by grind
    have hq0 : lowQ μ 1 0 = lowA μ := by
      rw [lowQ_expand]; unfold lowA; grind
    have hzero : lowQ μ 1 0 = 0 := by rw [hq0]; exact hA0
    have hsum0 : sumL (μ.map (fun p : Pt K => p.1 * (p.2 + 1) * (1 + 0 * p.2) ^ 2)) = 0 := by
      unfold lowQ at hzero; exact hzero
    have hvals := sumL_eq_zero_of_nonneg _ (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hw := hμ.1 p hp
      have h1 : 0 ≤ p.2 + 1 := by have := (hμ.2.1 p hp).1; grind
      have hs : 0 ≤ (1 + 0 * p.2) ^ 2 := pow2_nonneg _
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hw h1) hs) hsum0
    have hterm : ∀ p ∈ μ, p.1 * (p.2 + 1) = 0 := by
      intro p hp
      have hv := hvals (p.1 * (p.2 + 1) * (1 + 0 * p.2) ^ 2)
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
      grind
    have hBzero : lowB μ = 0 := by
      unfold lowB mom
      rw [← sumL_map_add μ (fun p : Pt K => p.1 * p.2 ^ 2)
        (fun p : Pt K => p.1 * p.2 ^ 1)]
      apply sumL_map_eq_zero
      intro p hp
      have hpt := hterm p hp
      have e : p.1 * p.2 ^ 2 + p.1 * p.2 ^ 1 = (p.1 * (p.2 + 1)) * p.2 := by grind
      rw [e, hpt]; grind
    have hCzero : lowC μ = 0 := by
      unfold lowC mom
      rw [← sumL_map_add μ (fun p : Pt K => p.1 * p.2 ^ 3)
        (fun p : Pt K => p.1 * p.2 ^ 2)]
      apply sumL_map_eq_zero
      intro p hp
      have hpt := hterm p hp
      have e : p.1 * p.2 ^ 3 + p.1 * p.2 ^ 2 = (p.1 * (p.2 + 1)) * p.2 ^ 2 := by grind
      rw [e, hpt]; grind
    rw [hBzero, hCzero, hA0]
    grind

/-- The upper shifted Stieltjes determinant is non-negative, including the
    boundary case where all mass sits at `3`. -/
theorem up_det_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) :
    (upB μ) ^ 2 ≤ upA μ * upC μ := by
  have hA_nonneg : 0 ≤ upA μ := by
    have h := upQ_nonneg μ hμ 1 0
    rw [upQ_expand] at h
    unfold upA
    grind
  by_cases hA : 0 < upA μ
  · exact quad_det_nonneg (upA μ) (upB μ) (upC μ) (up_quad_nonneg μ hμ) hA
  · have hA0 : upA μ = 0 := by grind
    have hq0 : upQ μ 1 0 = upA μ := by
      rw [upQ_expand]; unfold upA; grind
    have hzero : upQ μ 1 0 = 0 := by rw [hq0]; exact hA0
    have hsum0 : sumL (μ.map (fun p : Pt K => p.1 * (3 - p.2) * (1 + 0 * p.2) ^ 2)) = 0 := by
      unfold upQ at hzero; exact hzero
    have hvals := sumL_eq_zero_of_nonneg _ (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hw := hμ.1 p hp
      have h3 : 0 ≤ 3 - p.2 := by have := (hμ.2.1 p hp).2; grind
      have hs : 0 ≤ (1 + 0 * p.2) ^ 2 := pow2_nonneg _
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hw h3) hs) hsum0
    have hterm : ∀ p ∈ μ, p.1 * (3 - p.2) = 0 := by
      intro p hp
      have hv := hvals (p.1 * (3 - p.2) * (1 + 0 * p.2) ^ 2)
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
      grind
    have hBzero : upB μ = 0 := by
      unfold upB mom
      have h := sumL_map_affine μ (fun p : Pt K => p.1 * p.2 ^ 1)
        (fun p : Pt K => p.1 * p.2 ^ 2) 3 1
      have hsplit : 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 1)) -
          sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) =
          sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 1) - p.1 * p.2 ^ 2)) := by
        symm
        calc sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 1) - p.1 * p.2 ^ 2))
            = sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 1) - 1 * (p.1 * p.2 ^ 2))) := by
              apply congrArg sumL
              apply List.map_congr_left
              intro p hp
              grind
          _ = 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 1)) -
                1 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) := h
          _ = 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 1)) -
                sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) := by grind
      rw [hsplit]
      apply sumL_map_eq_zero
      intro p hp
      have hpt := hterm p hp
      have e : 3 * (p.1 * p.2 ^ 1) - p.1 * p.2 ^ 2 = (p.1 * (3 - p.2)) * p.2 := by grind
      rw [e, hpt]; grind
    have hCzero : upC μ = 0 := by
      unfold upC mom
      have h := sumL_map_affine μ (fun p : Pt K => p.1 * p.2 ^ 2)
        (fun p : Pt K => p.1 * p.2 ^ 3) 3 1
      have hsplit : 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) -
          sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 3)) =
          sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 2) - p.1 * p.2 ^ 3)) := by
        symm
        calc sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 2) - p.1 * p.2 ^ 3))
            = sumL (μ.map (fun p : Pt K => 3 * (p.1 * p.2 ^ 2) - 1 * (p.1 * p.2 ^ 3))) := by
              apply congrArg sumL
              apply List.map_congr_left
              intro p hp
              grind
          _ = 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) -
                1 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 3)) := h
          _ = 3 * sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 2)) -
                sumL (μ.map (fun p : Pt K => p.1 * p.2 ^ 3)) := by grind
      rw [hsplit]
      apply sumL_map_eq_zero
      intro p hp
      have hpt := hterm p hp
      have e : 3 * (p.1 * p.2 ^ 2) - p.1 * p.2 ^ 3 = (p.1 * (3 - p.2)) * p.2 ^ 2 := by grind
      rw [e, hpt]; grind
    rw [hBzero, hCzero, hA0]
    grind

/-- The three shifted determinants together couple `(m1,m2,m3,m4)` strictly:
    the lower and upper Stieltjes forms bound `(m2,m3)` and the box form
    bounds `m4` above, while the finite Hankel form bounds `m4` below. -/
theorem shifted_determinants_couple (μ : List (Pt K)) (hμ : IsLaw μ)
    (hbox : 0 < boxA μ) :
    (lowB μ) ^ 2 ≤ lowA μ * lowC μ ∧
      (upB μ) ^ 2 ≤ upA μ * upC μ ∧
      (boxB μ) ^ 2 ≤ 4 * boxA μ * boxC μ := by
  exact ⟨low_det_nonneg μ hμ, up_det_nonneg μ hμ, box_discriminant μ hμ hbox⟩

end AsymmetricBox

section Separators

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Cubic separator `P(x) = (x+1)(x-1)^2`, non-negative on `[-1,3]`. -/
def cubicSep (x : K) : K := (x + 1) * (x - 1) ^ 2

theorem cubicSep_nonneg (x : K) (h : -1 ≤ x) : 0 ≤ cubicSep x := by
  unfold cubicSep
  have h1 : 0 ≤ x + 1 := by grind
  exact OrderedRing.mul_nonneg h1 (pow2_nonneg _)

theorem cubicSep_expect (μ : List (Pt K)) :
    sumL (μ.map (fun p => p.1 * cubicSep p.2)) =
      mom μ 3 - mom μ 2 - mom μ 1 + mom μ 0 := by
  have h1 : μ.map (fun p : Pt K => p.1 * cubicSep p.2) =
      μ.map (fun p : Pt K =>
        p.1 * (1 + (-1) * p.2 + (-1) * p.2 ^ 2 + 1 * p.2 ^ 3 + 0 * p.2 ^ 4)) := by
    apply List.map_congr_left
    intro p hp
    unfold cubicSep
    grind
  rw [h1, sumL_map_poly4]
  grind

/-- Explicit cubic separation: the mean of `P` equals `1` on non-CM data
    `(0,1,1)` and `2` on CM data `(0,2,3)`. -/
theorem cubicSep_nonCM_value (μ : List (Pt K)) (h0 : mom μ 0 = 1)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 1) (h3 : mom μ 3 = 1) :
    sumL (μ.map (fun p => p.1 * cubicSep p.2)) = 1 := by
  rw [cubicSep_expect, h0, h1, h2, h3]; grind

theorem cubicSep_CM_value (μ : List (Pt K)) (h0 : mom μ 0 = 1)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 2) (h3 : mom μ 3 = 3) :
    sumL (μ.map (fun p => p.1 * cubicSep p.2)) = 2 := by
  rw [cubicSep_expect, h0, h1, h2, h3]; grind

/-- Quartic boundary separator `Q(x) = (x+1)(3-x)(x-1)^2`, non-negative on
    `[-1,3]`, written in the exact iterated SOS/boundary-factor form. -/
def quarticSep (x : K) : K := (x + 1) * (3 - x) * (x - 1) ^ 2

theorem quarticSep_decomp (x : K) :
    quarticSep x = (x - 1) ^ 2 * ((x + 1) * (3 - x)) := by
  unfold quarticSep; grind

theorem quarticSep_nonneg (x : K) (h : -1 ≤ x ∧ x ≤ 3) : 0 ≤ quarticSep x := by
  have hb := boundary_nonneg_at h
  unfold quarticSep
  have hsq : 0 ≤ (x - 1) ^ 2 := pow2_nonneg _
  calc 0 ≤ (x - 1) ^ 2 * ((x + 1) * (3 - x)) := OrderedRing.mul_nonneg hsq hb
    _ = (x + 1) * (3 - x) * (x - 1) ^ 2 := by grind

theorem quarticSep_expect (μ : List (Pt K)) :
    sumL (μ.map (fun p => p.1 * quarticSep p.2)) =
      3 * mom μ 0 - 4 * mom μ 1 - 2 * mom μ 2 + 4 * mom μ 3 - mom μ 4 := by
  have hQ := boxQ_expand μ (-1) 1
  have hmap : sumL (μ.map (fun p => p.1 * quarticSep p.2)) = boxQ μ (-1) 1 := by
    unfold boxQ quarticSep
    apply congrArg sumL
    apply List.map_congr_left
    intro p hp
    grind
  rw [hmap, hQ]
  grind

/-- Exact separation between the non-CM and CM sharp fourth-moment intervals:
    every non-CM law of type `(0,1,1)` lies strictly below every CM law of
    type `(0,2,3)` in its fourth moment. -/
theorem nonCM_CM_fourth_moment_separation
    (μ ν : List (Pt K)) (hμ : IsLaw μ) (hν : IsLaw ν)
    (hμ1 : mom μ 1 = 0) (hμ2 : mom μ 2 = 1) (hμ3 : mom μ 3 = 1)
    (hν1 : mom ν 1 = 0) (hν2 : mom ν 2 = 2) (hν3 : mom ν 3 = 3) :
    mom μ 4 ≤ 9 / 2 ∧ 17 / 2 ≤ mom ν 4 ∧ mom μ 4 < mom ν 4 := by
  have h1 := nonCM_m4_interval μ hμ hμ1 hμ2 hμ3
  have h2 := CM_m4_interval ν hν hν1 hν2 hν3
  refine ⟨h1.2, h2.1, ?_⟩
  grind

/-- Every non-CM law with Sato--Tate fourth moment `3` sits strictly inside
    the open sharp interval `(2, 9/2)`. -/
theorem nonCM_strict_interior (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 1) (h3 : mom μ 3 = 1)
    (h4 : mom μ 4 = 3) :
    2 < mom μ 4 ∧ mom μ 4 < 9 / 2 := by
  have hi := nonCM_m4_interval μ hμ h1 h2 h3
  grind

/-- Every CM law with fourth moment `10` sits strictly inside the open sharp
    interval `(17/2, 11)`. -/
theorem CM_strict_interior (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 2) (h3 : mom μ 3 = 3)
    (h4 : mom μ 4 = 10) :
    17 / 2 < mom μ 4 ∧ mom μ 4 < 11 := by
  have hi := CM_m4_interval μ hμ h1 h2 h3
  grind

/-- A rational four-atom law on `[-1,3]` realizing the CM moment tuple
    `(m1,m2,m3,m4) = (0,2,3,10)` without any transcendental input. -/
def wCMInterior : List (Pt Rat) :=
  [((4 : Rat) / 7, -1), ((8 : Rat) / 95, -1 / 2),
    ((128 : Rat) / 805, 3 / 4), ((81 : Rat) / 437, 8 / 3)]

theorem wCMInterior_isLaw : IsLaw wCMInterior := by
  constructor
  · intro p hp
    simp only [wCMInterior, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wCMInterior, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold wCMInterior mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wCMInterior_moments :
    mom wCMInterior 0 = 1 ∧ mom wCMInterior 1 = 0 ∧ mom wCMInterior 2 = 2
      ∧ mom wCMInterior 3 = 3 ∧ mom wCMInterior 4 = 10 := by
  unfold wCMInterior mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- The Sato--Tate witness `wSTLaw` sits strictly inside `(2, 9/2)`, and the
    CM interior witness `wCMInterior` sits strictly inside `(17/2, 11)`. -/
theorem ST_and_CM_interior_witnesses :
    2 < mom wSTLaw 4 ∧ mom wSTLaw 4 < 9 / 2 ∧
    17 / 2 < mom wCMInterior 4 ∧ mom wCMInterior 4 < 11 := by
  have hst := nonCM_strict_interior wSTLaw wSTLaw_isLaw
    wSTLaw_moments.2.1 wSTLaw_moments.2.2.1 wSTLaw_moments.2.2.2.1
    wSTLaw_moments.2.2.2.2
  have hcm := CM_strict_interior wCMInterior wCMInterior_isLaw
    wCMInterior_moments.2.1 wCMInterior_moments.2.2.1
    wCMInterior_moments.2.2.2.1 wCMInterior_moments.2.2.2.2
  exact ⟨hst.1, hst.2, hcm.1, hcm.2⟩

end Separators

end Sym2CubicHankel
