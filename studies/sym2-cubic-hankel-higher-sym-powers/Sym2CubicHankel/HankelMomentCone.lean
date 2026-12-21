import Init

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace Sym2CubicHankel

/-- Finite sums over an ordered field, written recursively so that every
    sum-of-squares argument reduces to a structural induction. -/
def sumL {K : Type} [Field K] : List K → K
  | [] => 0
  | a :: t => a + sumL t

section OrderedField

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sumL_nil : sumL ([] : List K) = 0 := rfl

theorem sumL_cons (a : K) (t : List K) : sumL (a :: t) = a + sumL t := rfl

theorem sumL_nonneg (l : List K) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumL l := by
  induction l with
  | nil => simp only [sumL]; grind
  | cons a t ih =>
    simp only [sumL]
    have ha : 0 ≤ a := h a (by simp)
    have ht : 0 ≤ sumL t := ih (fun x hx => h x (by simp [hx]))
    grind

theorem sumL_append (l₁ l₂ : List K) :
    sumL (l₁ ++ l₂) = sumL l₁ + sumL l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, sumL]; grind
  | cons a t ih =>
    simp only [List.cons_append, sumL] at ih ⊢
    grind

theorem sumL_map_add {α : Type} (l : List α) (f g : α → K) :
    sumL (l.map (fun x => f x + g x)) = sumL (l.map f) + sumL (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons a t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem sumL_map_scale (l : List K) (c : K) (f : K → K) :
    sumL (l.map (fun x => c * f x)) = c * sumL (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons a t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

theorem sqNonneg (x : K) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    have e : (-x) * (-x) = x * x := by grind
    rw [← e]; exact hh

theorem pow2_eq (x : K) : x ^ 2 = x * x := by grind

theorem pow2_nonneg (x : K) : 0 ≤ x ^ 2 := by
  rw [pow2_eq]; exact sqNonneg x

theorem nonneg_of_mul_pos_nonneg (c x : K) (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hneg : 0 < -x := by grind
    have hpos : 0 < c * (-x) := OrderedRing.mul_pos hc hneg
    have e : c * (-x) = -(c * x) := by grind
    rw [e] at hpos
    grind

theorem mul_pos_of_pos (a b : K) (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

end OrderedField

/-- A point mass: weight first, atom second. -/
abbrev Pt (K : Type) := K × K

/-- The `k`-th raw moment of a finite weighted atomic law. -/
def mom {K : Type} [Field K] (μ : List (Pt K)) (k : Nat) : K :=
  sumL (μ.map (fun p => p.1 * p.2 ^ k))

/-- A finite atomic probability law supported on the closed interval `[-1, 3]`. -/
def IsLaw {K : Type} [Field K] [LE K] (μ : List (Pt K)) : Prop :=
  (∀ p ∈ μ, 0 ≤ p.1) ∧
  (∀ p ∈ μ, -1 ≤ p.2 ∧ p.2 ≤ 3) ∧
  mom μ 0 = 1

section Laws

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def mom0 (μ : List (Pt K)) : K := mom μ 0
def mom1 (μ : List (Pt K)) : K := mom μ 1
def mom2 (μ : List (Pt K)) : K := mom μ 2
def mom3 (μ : List (Pt K)) : K := mom μ 3
def mom4 (μ : List (Pt K)) : K := mom μ 4

theorem IsLaw.weight_nonneg {μ : List (Pt K)} (hμ : IsLaw μ) :
    ∀ p ∈ μ, 0 ≤ p.1 := hμ.1

theorem IsLaw.atom_bounds {μ : List (Pt K)} (hμ : IsLaw μ) :
    ∀ p ∈ μ, -1 ≤ p.2 ∧ p.2 ≤ 3 := hμ.2.1

theorem IsLaw.total_weight {μ : List (Pt K)} (hμ : IsLaw μ) : mom μ 0 = 1 := hμ.2.2

/-- The quadratic-form functional `E[(a + b x)^2]`. -/
def q2 (μ : List (Pt K)) (a b : K) : K :=
  sumL (μ.map (fun p => p.1 * (a + b * p.2) ^ 2))

/-- The cubic-coefficient functional `E[(a + b x + c x^2)^2]`. -/
def q3 (μ : List (Pt K)) (a b c : K) : K :=
  sumL (μ.map (fun p => p.1 * (a + b * p.2 + c * p.2 ^ 2) ^ 2))

/-- The boundary-weighted quadratic functional `E[(x+1)(3-x)(a+bx)^2]`. -/
def boxQ (μ : List (Pt K)) (a b : K) : K :=
  sumL (μ.map (fun p => p.1 * ((p.2 + 1) * (3 - p.2)) * (a + b * p.2) ^ 2))

/-- The lower-shift functional `E[(x+1)(a+bx)^2]`. -/
def lowQ (μ : List (Pt K)) (a b : K) : K :=
  sumL (μ.map (fun p => p.1 * (p.2 + 1) * (a + b * p.2) ^ 2))

/-- The upper-shift functional `E[(3-x)(a+bx)^2]`. -/
def upQ (μ : List (Pt K)) (a b : K) : K :=
  sumL (μ.map (fun p => p.1 * (3 - p.2) * (a + b * p.2) ^ 2))

theorem q2_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) : 0 ≤ q2 μ a b := by
  unfold q2
  apply sumL_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have hs : 0 ≤ (a + b * p.2) ^ 2 := pow2_nonneg _
  exact OrderedRing.mul_nonneg hw hs

theorem q3_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b c : K) : 0 ≤ q3 μ a b c := by
  unfold q3
  apply sumL_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have hs : 0 ≤ (a + b * p.2 + c * p.2 ^ 2) ^ 2 := pow2_nonneg _
  exact OrderedRing.mul_nonneg hw hs

theorem boundary_nonneg_at {x : K} (h : -1 ≤ x ∧ x ≤ 3) : 0 ≤ (x + 1) * (3 - x) := by
  have h1 : 0 ≤ x + 1 := by grind
  have h2 : 0 ≤ 3 - x := by grind
  exact OrderedRing.mul_nonneg h1 h2

theorem boxQ_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) : 0 ≤ boxQ μ a b := by
  unfold boxQ
  apply sumL_nonneg
  intro y hy
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have hbd : 0 ≤ (p.2 + 1) * (3 - p.2) := boundary_nonneg_at (hμ.2.1 p hp)
  have hwb : 0 ≤ p.1 * ((p.2 + 1) * (3 - p.2)) := OrderedRing.mul_nonneg hw hbd
  have hs : 0 ≤ (a + b * p.2) ^ 2 := pow2_nonneg _
  exact OrderedRing.mul_nonneg hwb hs

theorem lowQ_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) : 0 ≤ lowQ μ a b := by
  unfold lowQ
  apply sumL_nonneg
  intro y hy
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have h1 : 0 ≤ p.2 + 1 := by have := (hμ.2.1 p hp).1; grind
  have hw1 : 0 ≤ p.1 * (p.2 + 1) := OrderedRing.mul_nonneg hw h1
  have hs : 0 ≤ (a + b * p.2) ^ 2 := pow2_nonneg _
  exact OrderedRing.mul_nonneg hw1 hs

theorem upQ_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) (a b : K) : 0 ≤ upQ μ a b := by
  unfold upQ
  apply sumL_nonneg
  intro y hy
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  have hw : 0 ≤ p.1 := hμ.1 p hp
  have h3 : 0 ≤ 3 - p.2 := by have := (hμ.2.1 p hp).2; grind
  have hw3 : 0 ≤ p.1 * (3 - p.2) := OrderedRing.mul_nonneg hw h3
  have hs : 0 ≤ (a + b * p.2) ^ 2 := pow2_nonneg _
  exact OrderedRing.mul_nonneg hw3 hs

/-- Exact expansion of `E[(a+bx)^2]`. -/
theorem q2_expand (μ : List (Pt K)) (a b : K) :
    q2 μ a b = a ^ 2 * mom μ 0 + 2 * a * b * mom μ 1 + b ^ 2 * mom μ 2 := by
  unfold q2 mom
  have hp : (fun p : Pt K => p.1 * (a + b * p.2) ^ 2) =
      (fun p : Pt K => p.1 * (a + b * p.2) * (a + b * p.2)) := by
    funext p; grind
  rw [hp]
  have h1 : μ.map (fun p : Pt K => p.1 * (a + b * p.2) * (a + b * p.2)) =
      μ.map (fun p : Pt K =>
        (a ^ 2) * (p.1 * p.2 ^ 0) + (2 * a * b) * (p.1 * p.2 ^ 1) + (b ^ 2) * (p.1 * p.2 ^ 2)) := by
    apply List.map_congr_left
    intro p hp
    grind
  rw [h1]
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- Exact expansion of `E[(a+bx+cx^2)^2]`. -/
theorem q3_expand (μ : List (Pt K)) (a b c : K) :
    q3 μ a b c =
      a ^ 2 * mom μ 0 + 2 * a * b * mom μ 1 + (2 * a * c + b ^ 2) * mom μ 2
        + 2 * b * c * mom μ 3 + c ^ 2 * mom μ 4 := by
  unfold q3 mom
  have hp : (fun p : Pt K => p.1 * (a + b * p.2 + c * p.2 ^ 2) ^ 2) =
      (fun p : Pt K =>
        p.1 * (a + b * p.2 + c * p.2 ^ 2) * (a + b * p.2 + c * p.2 ^ 2)) := by
    funext p; grind
  rw [hp]
  have h1 : μ.map (fun p : Pt K =>
        p.1 * (a + b * p.2 + c * p.2 ^ 2) * (a + b * p.2 + c * p.2 ^ 2)) =
      μ.map (fun p : Pt K =>
        (a ^ 2) * (p.1 * p.2 ^ 0) + (2 * a * b) * (p.1 * p.2 ^ 1)
          + (2 * a * c + b ^ 2) * (p.1 * p.2 ^ 2)
          + (2 * b * c) * (p.1 * p.2 ^ 3) + (c ^ 2) * (p.1 * p.2 ^ 4)) := by
    apply List.map_congr_left
    intro p hp
    grind
  rw [h1]
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- A linear combination of raw moments up to degree four. -/
theorem sumL_map_poly4 (μ : List (Pt K)) (c0 c1 c2 c3 c4 : K) :
    sumL (μ.map (fun p => p.1 * (c0 + c1 * p.2 + c2 * p.2 ^ 2 + c3 * p.2 ^ 3 + c4 * p.2 ^ 4)))
      = c0 * mom μ 0 + c1 * mom μ 1 + c2 * mom μ 2 + c3 * mom μ 3 + c4 * mom μ 4 := by
  unfold mom
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- Pointwise degree-four expansion of the boundary polynomial. -/
theorem box_pointwise (x a b : K) :
    ((x + 1) * (3 - x)) * (a + b * x) ^ 2 =
      3 * a ^ 2 + (2 * a ^ 2 + 6 * a * b) * x
        + (-a ^ 2 + 4 * a * b + 3 * b ^ 2) * x ^ 2
        + (-2 * a * b + 2 * b ^ 2) * x ^ 3 + (-b ^ 2) * x ^ 4 := by
  grind

/-- Exact expansion of the boundary form `E[(x+1)(3-x)(a+bx)^2]`. -/
theorem boxQ_expand (μ : List (Pt K)) (a b : K) :
    boxQ μ a b =
      (3 * mom μ 0 + 2 * mom μ 1 - mom μ 2) * a ^ 2
        - (2 * mom μ 3 - 4 * mom μ 2 - 6 * mom μ 1) * a * b
        + (3 * mom μ 2 + 2 * mom μ 3 - mom μ 4) * b ^ 2 := by
  unfold boxQ
  have h1 : μ.map (fun p : Pt K => p.1 * ((p.2 + 1) * (3 - p.2)) * (a + b * p.2) ^ 2) =
      μ.map (fun p : Pt K => p.1 * (
        3 * a ^ 2 + (2 * a ^ 2 + 6 * a * b) * p.2
          + (-a ^ 2 + 4 * a * b + 3 * b ^ 2) * p.2 ^ 2
          + (-2 * a * b + 2 * b ^ 2) * p.2 ^ 3 + (-b ^ 2) * p.2 ^ 4)) := by
    apply List.map_congr_left
    intro p hp
    have := box_pointwise p.2 a b
    grind
  rw [h1, sumL_map_poly4]
  grind

/-- Exact expansion of the lower-shift form `E[(x+1)(a+bx)^2]`. -/
theorem lowQ_expand (μ : List (Pt K)) (a b : K) :
    lowQ μ a b =
      (mom μ 1 + mom μ 0) * a ^ 2
        + 2 * (mom μ 2 + mom μ 1) * a * b
        + (mom μ 3 + mom μ 2) * b ^ 2 := by
  unfold lowQ mom
  have hp : (fun p : Pt K => p.1 * (p.2 + 1) * (a + b * p.2) ^ 2) =
      (fun p : Pt K => p.1 * (p.2 + 1) * (a + b * p.2) * (a + b * p.2)) := by
    funext p; grind
  rw [hp]
  have h1 : μ.map (fun p : Pt K => p.1 * (p.2 + 1) * (a + b * p.2) * (a + b * p.2)) =
      μ.map (fun p : Pt K =>
        (a ^ 2) * (p.1 * p.2 ^ 0) + (a ^ 2 + 2 * a * b) * (p.1 * p.2 ^ 1)
          + (2 * a * b + b ^ 2) * (p.1 * p.2 ^ 2) + (b ^ 2) * (p.1 * p.2 ^ 3)) := by
    apply List.map_congr_left
    intro p hp
    grind
  rw [h1]
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- Exact expansion of the upper-shift form `E[(3-x)(a+bx)^2]`. -/
theorem upQ_expand (μ : List (Pt K)) (a b : K) :
    upQ μ a b =
      (3 * mom μ 0 - mom μ 1) * a ^ 2
        + 2 * (3 * mom μ 1 - mom μ 2) * a * b
        + (3 * mom μ 2 - mom μ 3) * b ^ 2 := by
  unfold upQ mom
  have hp : (fun p : Pt K => p.1 * (3 - p.2) * (a + b * p.2) ^ 2) =
      (fun p : Pt K => p.1 * (3 - p.2) * (a + b * p.2) * (a + b * p.2)) := by
    funext p; grind
  rw [hp]
  have h1 : μ.map (fun p : Pt K => p.1 * (3 - p.2) * (a + b * p.2) * (a + b * p.2)) =
      μ.map (fun p : Pt K =>
        (3 * a ^ 2) * (p.1 * p.2 ^ 0) + (6 * a * b - a ^ 2) * (p.1 * p.2 ^ 1)
          + (3 * b ^ 2 - 2 * a * b) * (p.1 * p.2 ^ 2) + (-b ^ 2) * (p.1 * p.2 ^ 3)) := by
    apply List.map_congr_left
    intro p hp
    grind
  rw [h1]
  induction μ with
  | nil => simp only [List.map_nil, sumL]; grind
  | cons p t ih =>
    simp only [List.map_cons, sumL] at ih ⊢
    grind

/-- First Hankel determinant `m2 - m1^2`. -/
def det1 (μ : List (Pt K)) : K := mom μ 2 - (mom μ 1) ^ 2

/-- Box-linear coefficient `3 m0 + 2 m1 - m2`. -/
def boxA (μ : List (Pt K)) : K := 3 * mom μ 0 + 2 * mom μ 1 - mom μ 2

/-- Box cross coefficient `2 m3 - 4 m2 - 6 m1`. -/
def boxB (μ : List (Pt K)) : K := 2 * mom μ 3 - 4 * mom μ 2 - 6 * mom μ 1

/-- Box quadratic coefficient `3 m2 + 2 m3 - m4`. -/
def boxC (μ : List (Pt K)) : K := 3 * mom μ 2 + 2 * mom μ 3 - mom μ 4

theorem det1_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) : 0 ≤ det1 μ := by
  have h := q2_nonneg μ hμ (-(mom μ 1)) 1
  rw [q2_expand] at h
  unfold det1
  have h0 := hμ.total_weight
  grind

theorem boxA_nonneg (μ : List (Pt K)) (hμ : IsLaw μ) : 0 ≤ boxA μ := by
  have h := boxQ_nonneg μ hμ 1 0
  rw [boxQ_expand] at h
  unfold boxA
  have h0 := hμ.total_weight
  grind

theorem box_identity (A B C : K) :
    A * B ^ 2 - B * (B * (2 * A)) + C * (2 * A) ^ 2 = A * (4 * A * C - B ^ 2) := by
  grind

theorem box_expanded_identity (m0 m1 m2 m3 m4 : K) :
    (3 * m0 + 2 * m1 - m2) * (2 * m3 - 4 * m2 - 6 * m1) ^ 2
      - (2 * m3 - 4 * m2 - 6 * m1) * (2 * m3 - 4 * m2 - 6 * m1)
          * (2 * (3 * m0 + 2 * m1 - m2))
      + (3 * m2 + 2 * m3 - m4) * (2 * (3 * m0 + 2 * m1 - m2)) ^ 2
    = (3 * m0 + 2 * m1 - m2) *
        (4 * (3 * m0 + 2 * m1 - m2) * (3 * m2 + 2 * m3 - m4)
          - (2 * m3 - 4 * m2 - 6 * m1) ^ 2) := by
  grind

/-- The box discriminant inequality: `B^2 ≤ 4 A C`. -/
theorem box_discriminant (μ : List (Pt K)) (hμ : IsLaw μ) (hA : 0 < boxA μ) :
    (boxB μ) ^ 2 ≤ 4 * boxA μ * boxC μ := by
  have h := boxQ_nonneg μ hμ (boxB μ) (2 * boxA μ)
  rw [boxQ_expand] at h
  have heq : (3 * mom μ 0 + 2 * mom μ 1 - mom μ 2) * (boxB μ) ^ 2
      - (2 * mom μ 3 - 4 * mom μ 2 - 6 * mom μ 1) * boxB μ * (2 * boxA μ)
      + (3 * mom μ 2 + 2 * mom μ 3 - mom μ 4) * (2 * boxA μ) ^ 2
      = boxA μ * (4 * boxA μ * boxC μ - (boxB μ) ^ 2) := by
    unfold boxA boxB boxC
    exact box_expanded_identity (mom μ 0) (mom μ 1) (mom μ 2) (mom μ 3) (mom μ 4)
  rw [heq] at h
  have hd : 0 ≤ 4 * boxA μ * boxC μ - (boxB μ) ^ 2 :=
    nonneg_of_mul_pos_nonneg (boxA μ) _ hA h
  grind

theorem q3_square_reduce (m0 m1 m2 m3 m4 b c : K) (h0 : m0 = 1) :
    (-(b * m1 + c * m2)) ^ 2 * m0 + 2 * (-(b * m1 + c * m2)) * b * m1
        + (2 * (-(b * m1 + c * m2)) * c + b ^ 2) * m2
        + 2 * b * c * m3 + c ^ 2 * m4
      = b ^ 2 * (m2 - m1 ^ 2) + 2 * b * c * (m3 - m1 * m2) + c ^ 2 * (m4 - m2 ^ 2) := by
  rw [h0]
  grind

theorem q3_d_e_reduce (m1 m2 m3 m4 d e : K)
    (hd : d = m2 - m1 ^ 2) (he : e = m3 - m1 * m2) :
    (-e) ^ 2 * d + 2 * (-e) * d * (m3 - m1 * m2) + d ^ 2 * (m4 - m2 ^ 2)
      = d * (d * m4 - (m3 ^ 2 - 2 * m1 * m2 * m3 + m2 ^ 3)) := by
  grind

/-- The exact lower Hankel bound for the fourth moment. -/
theorem m4_lower_bound (μ : List (Pt K)) (hμ : IsLaw μ)
    (hd : 0 < mom μ 2 - (mom μ 1) ^ 2) :
    (mom μ 3) ^ 2 - 2 * mom μ 1 * mom μ 2 * mom μ 3 + (mom μ 2) ^ 3
      ≤ (mom μ 2 - (mom μ 1) ^ 2) * mom μ 4 := by
  let d : K := mom μ 2 - (mom μ 1) ^ 2
  let e : K := mom μ 3 - mom μ 1 * mom μ 2
  let b : K := -e
  let c : K := d
  let a : K := -(b * mom μ 1 + c * mom μ 2)
  have hq := q3_nonneg μ hμ a b c
  rw [q3_expand] at hq
  have hred : a ^ 2 * mom μ 0 + 2 * a * b * mom μ 1 + (2 * a * c + b ^ 2) * mom μ 2
      + 2 * b * c * mom μ 3 + c ^ 2 * mom μ 4
      = b ^ 2 * (mom μ 2 - (mom μ 1) ^ 2) + 2 * b * c * (mom μ 3 - mom μ 1 * mom μ 2)
        + c ^ 2 * (mom μ 4 - (mom μ 2) ^ 2) := by
    unfold a
    exact q3_square_reduce (mom μ 0) (mom μ 1) (mom μ 2) (mom μ 3) (mom μ 4) b c hμ.total_weight
  rw [hred] at hq
  have hid : b ^ 2 * (mom μ 2 - (mom μ 1) ^ 2) + 2 * b * c * (mom μ 3 - mom μ 1 * mom μ 2)
        + c ^ 2 * (mom μ 4 - (mom μ 2) ^ 2)
      = d * (d * mom μ 4 - ((mom μ 3) ^ 2 - 2 * mom μ 1 * mom μ 2 * mom μ 3 + (mom μ 2) ^ 3)) := by
    unfold b c
    rw [show (mom μ 2 - (mom μ 1) ^ 2) = d from rfl,
        show (mom μ 3 - mom μ 1 * mom μ 2) = e from rfl]
    exact q3_d_e_reduce (mom μ 1) (mom μ 2) (mom μ 3) (mom μ 4) d e rfl rfl
  rw [hid] at hq
  have hd' : 0 < d := hd
  have hout := nonneg_of_mul_pos_nonneg d _ hd' hq
  unfold d at hout
  grind

/-- The exact upper box bound for the fourth moment. -/
theorem m4_upper_bound (μ : List (Pt K)) (hμ : IsLaw μ) (hA : 0 < boxA μ) :
    (boxB μ) ^ 2 ≤ 4 * boxA μ * boxC μ :=
  box_discriminant μ hμ hA

/-- Exact sharp fourth-moment interval for non-CM Sato--Tate data `(m1,m2,m3)=(0,1,1)`. -/
theorem nonCM_m4_interval (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 1) (h3 : mom μ 3 = 1) :
    2 ≤ mom μ 4 ∧ mom μ 4 ≤ 9 / 2 := by
  have hd : 0 < mom μ 2 - (mom μ 1) ^ 2 := by rw [h1, h2]; grind
  have hlow := m4_lower_bound μ hμ hd
  rw [h1, h2, h3] at hlow
  have hA : 0 < boxA μ := by
    unfold boxA
    rw [hμ.total_weight, h1, h2]
    grind
  have hup := box_discriminant μ hμ hA
  unfold boxA boxB boxC at hup
  rw [hμ.total_weight, h1, h2, h3] at hup
  grind

/-- Exact sharp fourth-moment interval for CM data `(m1,m2,m3)=(0,2,3)`. -/
theorem CM_m4_interval (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 2) (h3 : mom μ 3 = 3) :
    17 / 2 ≤ mom μ 4 ∧ mom μ 4 ≤ 11 := by
  have hd : 0 < mom μ 2 - (mom μ 1) ^ 2 := by rw [h1, h2]; grind
  have hlow := m4_lower_bound μ hμ hd
  rw [h1, h2, h3] at hlow
  have hA : 0 < boxA μ := by
    unfold boxA
    rw [hμ.total_weight, h1, h2]
    grind
  have hup := box_discriminant μ hμ hA
  unfold boxA boxB boxC at hup
  rw [hμ.total_weight, h1, h2, h3] at hup
  grind

/-- The tuple `(0,2,2)` forces `m4 = 6`; in particular `(0,2,2,7)` is infeasible. -/
theorem tuple_0_2_2_forces_six (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 2) (h3 : mom μ 3 = 2) :
    mom μ 4 = 6 := by
  have hd : 0 < mom μ 2 - (mom μ 1) ^ 2 := by rw [h1, h2]; grind
  have hlow := m4_lower_bound μ hμ hd
  rw [h1, h2, h3] at hlow
  have hA : 0 < boxA μ := by
    unfold boxA
    rw [hμ.total_weight, h1, h2]
    grind
  have hup := box_discriminant μ hμ hA
  unfold boxA boxB boxC at hup
  rw [hμ.total_weight, h1, h2, h3] at hup
  grind

theorem tuple_0_2_2_7_infeasible (μ : List (Pt K)) (hμ : IsLaw μ)
    (h1 : mom μ 1 = 0) (h2 : mom μ 2 = 2) (h3 : mom μ 3 = 2)
    (h4 : mom μ 4 = 7) : False := by
  have h6 := tuple_0_2_2_forces_six μ hμ h1 h2 h3
  grind

end Laws

/-- A rational three-atom law matching `(m1,m2,m3)=(0,1,1)` and attaining the
    sharp upper endpoint `m4 = 9/2`. -/
def wNCUpper : List (Pt Rat) :=
  [((5 : Rat) / 12, -1), ((8 : Rat) / 15, (1 : Rat) / 2), ((1 : Rat) / 20, 3)]

theorem wNCUpper_isLaw : IsLaw wNCUpper := by
  constructor
  · intro p hp
    simp only [wNCUpper, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wNCUpper, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold wNCUpper mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wNCUpper_moments :
    mom wNCUpper 0 = 1 ∧ mom wNCUpper 1 = 0 ∧ mom wNCUpper 2 = 1
      ∧ mom wNCUpper 3 = 1 ∧ mom wNCUpper 4 = 9 / 2 := by
  unfold wNCUpper mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- A rational three-atom law matching `(m1,m2,m3)=(0,2,3)` and attaining the
    sharp upper endpoint `m4 = 11`. -/
def wCMUpper : List (Pt Rat) :=
  [((5 : Rat) / 8, -1), ((1 : Rat) / 4, 1), ((1 : Rat) / 8, 3)]

theorem wCMUpper_isLaw : IsLaw wCMUpper := by
  constructor
  · intro p hp
    simp only [wCMUpper, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wCMUpper, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold wCMUpper mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wCMUpper_moments :
    mom wCMUpper 0 = 1 ∧ mom wCMUpper 1 = 0 ∧ mom wCMUpper 2 = 2
      ∧ mom wCMUpper 3 = 3 ∧ mom wCMUpper 4 = 11 := by
  unfold wCMUpper mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- A rational three-atom law realizing the exact Sato--Tate moment tuple
    `(0,1,1,3)` without any transcendental input. -/
def wSTLaw : List (Pt Rat) :=
  [((1 : Rat) / 3, -1), ((1 : Rat) / 2, 0), ((1 : Rat) / 6, 2)]

theorem wSTLaw_isLaw : IsLaw wSTLaw := by
  constructor
  · intro p hp
    simp only [wSTLaw, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wSTLaw, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold wSTLaw mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wSTLaw_moments :
    mom wSTLaw 0 = 1 ∧ mom wSTLaw 1 = 0 ∧ mom wSTLaw 2 = 1
      ∧ mom wSTLaw 3 = 1 ∧ mom wSTLaw 4 = 3 := by
  unfold wSTLaw mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- Both sharp endpoints of the non-CM interval are realized by actual laws. -/
theorem nonCM_upper_sharp :
    ∃ μ : List (Pt Rat), IsLaw μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 1 ∧ mom μ 3 = 1
      ∧ mom μ 4 = 9 / 2 :=
  ⟨wNCUpper, wNCUpper_isLaw, wNCUpper_moments.2.1, wNCUpper_moments.2.2.1,
    wNCUpper_moments.2.2.2.1, wNCUpper_moments.2.2.2.2⟩

theorem CM_upper_sharp :
    ∃ μ : List (Pt Rat), IsLaw μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 2 ∧ mom μ 3 = 3
      ∧ mom μ 4 = 11 :=
  ⟨wCMUpper, wCMUpper_isLaw, wCMUpper_moments.2.1, wCMUpper_moments.2.2.1,
    wCMUpper_moments.2.2.2.1, wCMUpper_moments.2.2.2.2⟩

section LowerBoundary

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The two-atom law supported at the roots of `x^2 - x - 1`, weighted to
    have total mass one and mean zero.  Its parameter `s` satisfies `s^2 = 5`. -/
def lawLowNC (s t : K) : List (Pt K) :=
  [((s + 1) * t / 2, -((s - 1) / 2)), ((s - 1) * t / 2, (s + 1) / 2)]

theorem bounds_sq_five (s : K) (hs : s ^ 2 = 5) (hpos : 0 < s) : 1 < s ∧ s < 3 := by
  have hposle : 0 ≤ s := by grind
  have hss : s * s = 5 := by
    have := pow2_eq s
    rw [this] at hs
    exact hs
  constructor
  · by_cases hle : s ≤ 1
    · have hm := OrderedRing.mul_le_mul_of_nonneg_right hle hposle
      have hm2 : s * s ≤ 1 * s := hm
      rw [hss] at hm2
      grind
    · grind
  · by_cases hle : s < 3
    · exact hle
    · have h3 : 3 ≤ s := by grind
      have hm := OrderedRing.mul_le_mul_of_nonneg_left h3 hposle
      have hm2 : s * 3 ≤ s * s := hm
      rw [hss] at hm2
      grind

theorem lawLowNC_isLaw (s t : K) (hs : s ^ 2 = 5) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) : IsLaw (lawLowNC s t) := by
  have hb := bounds_sq_five s hs hpos
  constructor
  · intro p hp
    simp only [lawLowNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      have hn : 0 < (s + 1) * t / 2 := by
        have h1 : 0 < s + 1 := by grind
        have h2 : 0 < (s + 1) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
    · rw [h]
      have hn : 0 < (s - 1) * t / 2 := by
        have h1 : 0 < s - 1 := by grind
        have h2 : 0 < (s - 1) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
  constructor
  · intro p hp
    simp only [lawLowNC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      constructor <;> grind
    · rw [h]
      constructor <;> grind
  · unfold lawLowNC mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem lawLowNC_moments (s t : K) (hs : s ^ 2 = 5) (hst : s * t = 1) :
    mom (lawLowNC s t) 0 = 1 ∧ mom (lawLowNC s t) 1 = 0 ∧ mom (lawLowNC s t) 2 = 1
      ∧ mom (lawLowNC s t) 3 = 1 ∧ mom (lawLowNC s t) 4 = 2 := by
  unfold lawLowNC mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- Generic lower endpoint for the non-CM interval: any ordered field carrying
    a square root of `5` realizes `(m1,m2,m3,m4) = (0,1,1,2)`. -/
theorem nonCM_lower_sharp_generic (s t : K) (hs : s ^ 2 = 5) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) :
    ∃ μ : List (Pt K), IsLaw μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 1 ∧ mom μ 3 = 1
      ∧ mom μ 4 = 2 := by
  refine ⟨lawLowNC s t, lawLowNC_isLaw s t hs hpos hst htpos, ?_, ?_, ?_, ?_⟩
  · exact (lawLowNC_moments s t hs hst).2.1
  · exact (lawLowNC_moments s t hs hst).2.2.1
  · exact (lawLowNC_moments s t hs hst).2.2.2.1
  · exact (lawLowNC_moments s t hs hst).2.2.2.2

/-- The two-atom law supported on the lower boundary of the CM moment cone;
    its parameter `s` satisfies `s^2 = 41/4`. -/
def lawLowCM (s t : K) : List (Pt K) :=
  [((s + 3 / 2) * t / 2, -((s - 3 / 2) / 2)), ((s - 3 / 2) * t / 2, (s + 3 / 2) / 2)]

theorem bounds_sq_41_4 (s : K) (hs : s ^ 2 = 41 / 4) (hpos : 0 < s) :
    (3 : K) / 2 < s ∧ s < 7 / 2 := by
  have hposle : 0 ≤ s := by grind
  have hss : s * s = 41 / 4 := by
    have := pow2_eq s
    rw [this] at hs
    exact hs
  constructor
  · by_cases hle : s ≤ 3 / 2
    · have h2 := OrderedRing.mul_le_mul_of_nonneg_left hle hposle
      have h4 : s * s ≤ (3 / 2) * s := by grind
      rw [hss] at h4
      grind
    · grind
  · by_cases hlt : s < 7 / 2
    · exact hlt
    · have hge : 7 / 2 ≤ s := by grind
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hge hposle
      rw [hss] at h1
      grind

theorem lawLowCM_isLaw (s t : K) (hs : s ^ 2 = 41 / 4) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) : IsLaw (lawLowCM s t) := by
  have hb := bounds_sq_41_4 s hs hpos
  constructor
  · intro p hp
    simp only [lawLowCM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      have hn : 0 < (s + 3 / 2) * t / 2 := by
        have h1 : 0 < s + 3 / 2 := by grind
        have h2 : 0 < (s + 3 / 2) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
    · rw [h]
      have hn : 0 < (s - 3 / 2) * t / 2 := by
        have h1 : 0 < s - 3 / 2 := by grind
        have h2 : 0 < (s - 3 / 2) * t := OrderedRing.mul_pos h1 htpos
        have h3 : 0 < (2 : K) := by grind
        grind
      grind
  constructor
  · intro p hp
    simp only [lawLowCM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]
      constructor <;> grind
    · rw [h]
      constructor <;> grind
  · unfold lawLowCM mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem lawLowCM_moments (s t : K) (hs : s ^ 2 = 41 / 4) (hst : s * t = 1) :
    mom (lawLowCM s t) 0 = 1 ∧ mom (lawLowCM s t) 1 = 0 ∧ mom (lawLowCM s t) 2 = 2
      ∧ mom (lawLowCM s t) 3 = 3 ∧ mom (lawLowCM s t) 4 = 17 / 2 := by
  unfold lawLowCM mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- Generic lower endpoint for the CM interval: any ordered field carrying a
    square root of `41/4` realizes `(m1,m2,m3,m4) = (0,2,3,17/2)`. -/
theorem CM_lower_sharp_generic (s t : K) (hs : s ^ 2 = 41 / 4) (hpos : 0 < s)
    (hst : s * t = 1) (htpos : 0 < t) :
    ∃ μ : List (Pt K), IsLaw μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 2 ∧ mom μ 3 = 3
      ∧ mom μ 4 = 17 / 2 := by
  refine ⟨lawLowCM s t, lawLowCM_isLaw s t hs hpos hst htpos, ?_, ?_, ?_, ?_⟩
  · exact (lawLowCM_moments s t hs hst).2.1
  · exact (lawLowCM_moments s t hs hst).2.2.1
  · exact (lawLowCM_moments s t hs hst).2.2.2.1
  · exact (lawLowCM_moments s t hs hst).2.2.2.2

end LowerBoundary

end Sym2CubicHankel
