import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace BlockLCM

/-- Any integral quadratic form separating the indicated target rules out
    the three integer coordinates with those uniform error bounds. -/
theorem separates (α β C H : ℝ) (U W V a b d : ℤ)
    (hu : |(U : ℝ)| ≤ H)
    (hw : |(W : ℝ) - α * U - β| ≤ C)
    (hv : |(V : ℝ) - α ^ 2 * U| ≤ C)
    (gap : ∀ j : ℤ, H * |(a : ℝ) + b * α + d * α ^ 2| +
          C * (|(b : ℝ)| + |(d : ℝ)|) < |(j : ℝ) - b * β|) : False := by
  apply (not_le_of_gt (gap (a * U + b * W + d * V)))
  push_cast
  have expr : (a : ℝ) * U + b * W + d * V - b * β =
      U * ((a : ℝ) + b * α + d * α ^ 2) +
      ((W : ℝ) - α * U - β) * b + ((V : ℝ) - α ^ 2 * U) * d := by ring
  rw [expr, mul_add C, ← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

/-- Bridge from the two centered estimates to the separating inequality.
    Here c = k^2 - 1, H = 3*2^(2*t), E = k^6/2^(2*s) in the application. -/
theorem centered (α β E H : ℝ) (x y c a b d : ℤ)
    (ha : 1 ≤ α) (hb : 2 * α * β = c * (α ^ 2 + 1))
    (hu : |3 * (x : ℝ) ^ 2 - c| ≤ H)
    (hsq : ((y : ℝ) - α * x) ^ 2 ≤ E)
    (hmean : |((y : ℝ) ^ 2 - c / 3) - α ^ 2 * ((x : ℝ) ^ 2 - c / 3)| ≤ 2 * E)
    (gap : ∀ j : ℤ, H * |(a : ℝ) + b * α + d * α ^ 2| +
          6 * E * (|(b : ℝ)| + |(d : ℝ)|) < |(j : ℝ) - b * β|) : False := by
  have he : 0 ≤ E := (sq_nonneg _).trans hsq
  have hv : |(3 * (y : ℝ) ^ 2 - c) - α ^ 2 * (3 * (x : ℝ) ^ 2 - c)| ≤ 6 * E := by
    rw [abs_le] at hmean ⊢
    constructor <;> linarith [hmean.1, hmean.2]
  have hw : |3 * (x : ℝ) * y - α * (3 * (x : ℝ) ^ 2 - c) - β| ≤ 6 * E := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * α by linarith)
    rw [← abs_of_pos (show 0 < 2 * α by linarith), ← abs_mul, abs_of_pos (show 0 < 2 * α by linarith)]
    rw [abs_le] at hv ⊢
    have ex := mul_le_mul_of_nonneg_right ha he
    have hz := sq_nonneg ((y : ℝ) - α * x)
    constructor <;> linarith [hv.1, hv.2]
  apply separates α β (6 * E) H (3*x^2-c) (3*x*y) (3*y^2-c) a b d
  · push_cast
    exact hu
  · push_cast
    exact hw
  · push_cast
    exact hv
  · exact gap

#print axioms centered
end BlockLCM
