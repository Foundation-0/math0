import Mathlib

/-!
Systematic conductor equations and the balanced order-six cut.
Status: uncompiled_source. Target: Lean 4.34.1 with Mathlib.
-/

namespace TransversalConferenceDichotomy

section Systematic

variable {K I J : Type*} [Field K]

/-- First row and first column after independent diagonal scaling. -/
def Normalised (A : I → J → K) (i₀ : I) (j₀ : J) : Prop :=
  (∀ j, A i₀ j = 1) ∧ (∀ i, A i j₀ = 1)

/-- Inclusion after multiplying the information and check positions by x and y. -/
def Multiplier (A B : I → J → K) (x : I → K) (y : J → K) : Prop :=
  ∀ i j, A i j * y j = x i * B i j

/-- For two normalised systematic matrices the solution space is zero or
the common scalar line. No dimension or support hypothesis on solutions. -/
theorem conductorDichotomy {A B : I → J → K} {i₀ : I} {j₀ : J}
    (ha : Normalised A i₀ j₀) (hb : Normalised B i₀ j₀)
    (x : I → K) (y : J → K) :
    Multiplier A B x y ↔
      ∃ t : K, (∀ i, x i = t) ∧ (∀ j, y j = t) ∧ (t = 0 ∨ A = B) := by
  constructor
  · intro h
    have hy (j : J) : y j = x i₀ := by
      simpa only [ha.1 j, hb.1 j, one_mul, mul_one] using h i₀ j
    have hx (i : I) : x i = x i₀ := by
      have he : y j₀ = x i := by
        simpa only [ha.2 i, hb.2 i, one_mul, mul_one] using h i j₀
      exact he.symm.trans (hy j₀)
    refine ⟨x i₀, hx, hy, ?_⟩
    by_cases ht : x i₀ = 0
    · exact Or.inl ht
    · right
      funext i j
      have he := h i j
      rw [hy j, hx i, mul_comm (x i₀) (B i j)] at he
      exact mul_right_cancel₀ ht he
  · rintro ⟨t, hx, hy, ht⟩ i j
    rw [hx i, hy j]
    rcases ht with h0 | he
    · simp [h0]
    · rw [he, mul_comm]

/-- A zero off-diagonal sector forces a reciprocal diagonal pair. -/
theorem determinantDichotomy (P : Prop) (a b c d : K)
    (hb : b = 0 ∨ P) (hc : c = 0 ∨ P) :
    a * d - b * c = 1 ↔
      (P ∧ a * d - b * c = 1) ∨ (¬P ∧ b = 0 ∧ c = 0 ∧ a * d = 1) := by
  by_cases hp : P
  · simp [hp]
  · simp [hp, hb.resolve_right hp, hc.resolve_right hp]

end Systematic

/-- Determinant of a symmetric three by three matrix with constant diagonal r
and upper entries u, v, w in row order, by expansion along the first row. -/
def symmetricDet (r u v w : ℚ) : ℚ :=
  r * (r * r - w * w) - u * (u * r - w * v) + v * (u * w - r * v)

/-- For G = 4I - v vᵀ with v = (x,y,z) a sign vector, det(tI - G/5). -/
theorem cutPolynomial (x y z t : ℚ) (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) :
    symmetricDet (t - 3/5) (x*y/5) (x*z/5) (y*z/5) =
      (t - 1/5) * (t - 4/5)^2 := by
  calc
    _ = (t - 3/5)^3 - (t - 3/5) * (x^2*y^2 + x^2*z^2 + y^2*z^2)/25
          + 2*x^2*y^2*z^2/125 := by
            unfold symmetricDet
            ring
    _ = _ := by rw [hx, hy, hz]; ring

/-- Coordinate of a vector killed by 4I + J in dimension six.
Here s is the coordinate sum and hs is the sum of the six equations. -/
theorem contractionZero {K : Type*} [Field K] (x s : K)
    (h4 : (4 : K) ≠ 0) (h10 : (10 : K) ≠ 0)
    (hs : 4 * s + 6 * s = 0) (hx : 4 * x + s = 0) : x = 0 := by
  have h : 10 * s = 0 := by
    calc
      _ = 4 * s + 6 * s := by ring
      _ = 0 := hs
  have h0 : s = 0 := (mul_eq_zero.mp h).resolve_left h10
  rw [h0, add_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left h4

theorem exponentGap : (8 : ℚ) / 5 - 88 / 57 = 16 / 285 := by
  norm_num

end TransversalConferenceDichotomy
