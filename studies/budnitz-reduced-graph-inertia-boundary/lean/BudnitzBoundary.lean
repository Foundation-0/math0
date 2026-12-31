import Init

namespace BudnitzBoundary

private theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem square_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h <;> exact h
  · intro h
    simp [h]

/-- The edge form is a nonnegative square, with precisely constant edge vectors in its kernel. -/
theorem matching_quadratic_form_sum_of_squares (x y : Int) :
    x*x - 2*x*y + y*y = (x-y)*(x-y) ∧
    0 ≤ x*x - 2*x*y + y*y ∧
    (x*x - 2*x*y + y*y = 0 ↔ x = y) := by
  have h : x*x - 2*x*y + y*y = (x-y)*(x-y) := by grind
  constructor
  · exact h
  constructor
  · rw [h]; exact square_nonneg (x-y)
  · rw [h, square_eq_zero_iff]; omega

/-- A positive rank-one shift adds the independent constraint that the sum vanishes. -/
theorem positive_shift_zero_iff (a x y s : Int) (ha : 0 < a) :
    (x-y)*(x-y) + a*s*s = 0 ↔ x = y ∧ s = 0 := by
  have hx := square_nonneg (x-y)
  have hs := square_nonneg s
  have hm : 0 ≤ a*(s*s) := Int.mul_nonneg (by omega) hs
  have ident : a*s*s = a*(s*s) := by grind
  constructor
  · intro h
    have hzero : (x-y)*(x-y) = 0 := by omega
    have hsum : a*(s*s) = 0 := by omega
    have heq : x = y := by have := (square_eq_zero_iff (x-y)).mp hzero; omega
    have hsq : s*s = 0 := by
      rcases Int.mul_eq_zero.mp hsum with hz | hz
      · omega
      · exact hz
    exact ⟨heq, (square_eq_zero_iff s).mp hsq⟩
  · rintro ⟨hxy, hs0⟩
    simp [hxy, hs0]

/-- A single matching-edge kernel vector is penalized by the positive shift. -/
theorem single_edge_positive_shift (a t : Int) (ha : 0 < a) (ht : t ≠ 0) :
    0 < a*(2*t)*(2*t) := by
  have hs : 0 < t*t := by
    have hn := square_nonneg t
    have hz : t*t ≠ 0 := by
      intro h
      exact ht ((square_eq_zero_iff t).mp h)
    omega
  have hp := Int.mul_pos ha hs
  have heq : a*(2*t)*(2*t) = 4*(a*(t*t)) := by grind
  rw [heq]
  omega

/-- Two edge kernel vectors with opposite weights have zero total coordinate sum. -/
theorem two_edge_kernel_witness (t : Int) :
    t+t+(-t)+(-t) = 0 ∧ (t-t)*(t-t) + ((-t)-(-t))*((-t)-(-t)) = 0 := by
  grind

/-- Arithmetic consequences of the two matching nullity formulas, conditional on those formulas. -/
theorem equality_cases_from_nullities (N r : Int) (hr : 0 ≤ r) :
    ((N - (if r = 0 then 0 else r-1) = N-1) ↔ r=2) ∧
    (((N-1) - (if r = 0 then 0 else r-1) = N-1) ↔ r=0 ∨ r=1) ∧
    ((N-r = N-1) ↔ r=1) ∧ (((N-1)-r = N-1) ↔ r=0) := by
  split <;> omega

end BudnitzBoundary
