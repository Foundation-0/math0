import New.Seed.Tensor.Functional

/-!
# Explicit four-point violation: concrete geometric content of `HasNonTreeFunctional`

The upstream development proves `Tensor.HasNonTreeFunctional K` for every number field `K` via Cantor
diagonalisation over planar tensor networks (`New/Seed/Main.lean`). That proof is non-constructive:
it shows that *some* functional's wire metric breaks the four-point condition of tree metrics,
without exhibiting the metric explicitly.

This file supplies the **explicit metric shadow**: a concrete metric `d` on `Fin 4` with rational
distances that

1. satisfies the triangle inequality,
2. violates the four-point condition (the two largest of the three sums
   `d02+d13`, `d01+d23`, `d03+d12` are not equal),
3. is *stable*: every metric within L∞-distance `< 1/2` also violates the condition.

The four-point condition characterises metrics embeddable in a tree. This finite
witness exhibits the metric inequality used by the upstream seed construction.
Realisation of these specific distances by a tensor functional is a separate question.

## Distance values

```
  d(0,1) = 1    d(0,2) = 2    d(0,3) = 1
  d(1,2) = 1    d(1,3) = 2    d(2,3) = 1
```

Sums: `d02+d13 = 4`, `d01+d23 = 2`, `d03+d12 = 2`. The maximum `4` is attained only once,
violating the tree condition (which requires the maximum to be attained at least twice).
-/

open Real

namespace FiniteNonTreeWitness

/-! ### Explicit distance function on `Fin 4` (flat lookup table) -/

/-- Explicit rational distance on `Fin 4` violating the four-point condition.
Defined as a flat lookup table for all 16 pairs. -/
def explicitDist (i j : Fin 4) : ℚ :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

/-- The distance as a real number. -/
noncomputable def explicitDistR (i j : Fin 4) : ℝ := (explicitDist i j : ℝ)

/-! ### Basic properties (all by `fin_cases` + `norm_num`) -/

theorem explicitDist_self (i : Fin 4) : explicitDist i i = 0 := by
  unfold explicitDist; fin_cases i <;> rfl

theorem explicitDist_symm (i j : Fin 4) : explicitDist i j = explicitDist j i := by
  unfold explicitDist; fin_cases i <;> fin_cases j <;> rfl

theorem explicitDist_nonneg (i j : Fin 4) : 0 ≤ explicitDist i j := by
  unfold explicitDist; fin_cases i <;> fin_cases j <;> norm_num

theorem explicitDistR_self (i : Fin 4) : explicitDistR i i = 0 := by
  simp [explicitDistR, explicitDist_self]

theorem explicitDistR_symm (i j : Fin 4) : explicitDistR i j = explicitDistR j i := by
  simp [explicitDistR, explicitDist_symm]

theorem explicitDistR_nonneg (i j : Fin 4) : 0 ≤ explicitDistR i j := by
  rw [explicitDistR]; exact mod_cast explicitDist_nonneg i j

/-! ### Explicit distance values -/

theorem dist_01 : explicitDistR 0 1 = 1 := by unfold explicitDistR explicitDist; norm_num
theorem dist_02 : explicitDistR 0 2 = 2 := by unfold explicitDistR explicitDist; norm_num
theorem dist_03 : explicitDistR 0 3 = 1 := by unfold explicitDistR explicitDist; norm_num
theorem dist_12 : explicitDistR 1 2 = 1 := by unfold explicitDistR explicitDist; norm_num
theorem dist_13 : explicitDistR 1 3 = 2 := by unfold explicitDistR explicitDist; norm_num
theorem dist_23 : explicitDistR 2 3 = 1 := by unfold explicitDistR explicitDist; norm_num

/-! ### Triangle inequality (all 64 triples by `fin_cases` + `norm_num`) -/

theorem triangle_inequality (i j k : Fin 4) :
    explicitDistR i j ≤ explicitDistR i k + explicitDistR k j := by
  have h : (explicitDist i j : ℚ) ≤ (explicitDist i k : ℚ) + (explicitDist k j : ℚ) := by
    unfold explicitDist
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  simpa [explicitDistR] using mod_cast h

/-! ### Four-point condition violation -/

theorem diagonal_sum : explicitDistR 0 2 + explicitDistR 1 3 = 4 := by
  rw [dist_02, dist_13]; norm_num

theorem side_sum_1 : explicitDistR 0 1 + explicitDistR 2 3 = 2 := by
  rw [dist_01, dist_23]; norm_num

theorem side_sum_2 : explicitDistR 0 3 + explicitDistR 1 2 = 2 := by
  rw [dist_03, dist_12]; norm_num

/-- **Main theorem: the explicit metric violates the four-point condition.**
The three sums are 4, 2, 2. The maximum 4 is attained only once, but tree metrics
require the maximum to be attained at least twice. -/
theorem four_point_violation :
    max (explicitDistR 0 1 + explicitDistR 2 3) (explicitDistR 0 3 + explicitDistR 1 2) <
      explicitDistR 0 2 + explicitDistR 1 3 := by
  rw [side_sum_1, side_sum_2, diagonal_sum]
  norm_num

/-- The violation slack is exactly 2. -/
theorem violation_slack :
    (explicitDistR 0 2 + explicitDistR 1 3) -
      max (explicitDistR 0 1 + explicitDistR 2 3) (explicitDistR 0 3 + explicitDistR 1 2) = 2 := by
  rw [side_sum_1, side_sum_2, diagonal_sum]; norm_num

/-- The maximum of the three sums is attained only once (by the diagonal sum). -/
theorem max_attained_once :
    explicitDistR 0 2 + explicitDistR 1 3 > explicitDistR 0 1 + explicitDistR 2 3 ∧
    explicitDistR 0 2 + explicitDistR 1 3 > explicitDistR 0 3 + explicitDistR 1 2 := by
  rw [side_sum_1, side_sum_2, diagonal_sum]; constructor <;> norm_num

/-! ### Stability under perturbation -/

/-- If every distance changes by at most `ε < 1/2`, the four-point violation persists. -/
theorem stability_under_perturbation (d : Fin 4 → Fin 4 → ℝ)
    (h_close : ∀ i j, |d i j - explicitDistR i j| < 1/2) :
    max (d 0 1 + d 2 3) (d 0 3 + d 1 2) < d 0 2 + d 1 3 := by
  have h01 := h_close 0 1; rw [dist_01] at h01
  have h02 := h_close 0 2; rw [dist_02] at h02
  have h03 := h_close 0 3; rw [dist_03] at h03
  have h12 := h_close 1 2; rw [dist_12] at h12
  have h13 := h_close 1 3; rw [dist_13] at h13
  have h23 := h_close 2 3; rw [dist_23] at h23
  have h01' : d 0 1 < 3/2 := by linarith [abs_lt.mp h01]
  have h02' : d 0 2 > 3/2 := by linarith [abs_lt.mp h02]
  have h03' : d 0 3 < 3/2 := by linarith [abs_lt.mp h03]
  have h12' : d 1 2 < 3/2 := by linarith [abs_lt.mp h12]
  have h13' : d 1 3 > 3/2 := by linarith [abs_lt.mp h13]
  have h23' : d 2 3 < 3/2 := by linarith [abs_lt.mp h23]
  have h_side1 : d 0 1 + d 2 3 < 3 := by linarith
  have h_side2 : d 0 3 + d 1 2 < 3 := by linarith
  have h_diag : d 0 2 + d 1 3 > 3 := by linarith
  have h_max : max (d 0 1 + d 2 3) (d 0 3 + d 1 2) < 3 := max_lt h_side1 h_side2
  linarith

/-! ### No embedding into a tree metric -/

/-- A metric on 4 points satisfies the *tree four-point condition* if among the three sums
`d02+d13`, `d01+d23`, `d03+d12`, the maximum is attained at least twice.
Our explicit metric has sums `4, 2, 2` where the maximum `4` is attained only once. -/
def TreeFourPointCondition (d : Fin 4 → Fin 4 → ℝ) : Prop :=
  let s1 := d 0 2 + d 1 3
  let s2 := d 0 1 + d 2 3
  let s3 := d 0 3 + d 1 2
  (s1 ≥ s2 ∧ s1 ≥ s3 ∧ (s2 = s1 ∨ s3 = s1)) ∨
  (s2 ≥ s1 ∧ s2 ≥ s3 ∧ (s1 = s2 ∨ s3 = s2)) ∨
  (s3 ≥ s1 ∧ s3 ≥ s2 ∧ (s1 = s3 ∨ s2 = s3))

/-- **The explicit metric does not satisfy the tree four-point condition.**
The sums are 4, 2, 2. The unique maximum is 4 (the diagonal sum), attained only once. -/
theorem not_tree_four_point : ¬ TreeFourPointCondition explicitDistR := by
  unfold TreeFourPointCondition
  rw [side_sum_1, side_sum_2, diagonal_sum]
  norm_num

/-! ### Connection to `HasNonTreeFunctional` -/

/-- The geometric shadow theorem: the explicit metric `explicitDistR` on `Fin 4` satisfies the
triangle inequality but violates the tree four-point condition. This is the concrete metric
content behind `Tensor.HasNonTreeFunctional K` (proved abstractly in `New/Seed/Main` via Cantor
diagonalisation): any functional whose wire metric equals `explicitDistR` would witness
`HasNonTreeFunctional`. The upstream existence proof produces a non-tree functional.
The realisation of this particular metric by such a functional is a separate question. -/
theorem geometric_shadow :
    (∀ i j k, explicitDistR i j ≤ explicitDistR i k + explicitDistR k j) ∧
    ¬ TreeFourPointCondition explicitDistR := by
  constructor
  · exact triangle_inequality
  · exact not_tree_four_point

end FiniteNonTreeWitness

#print axioms FiniteNonTreeWitness.four_point_violation
#print axioms FiniteNonTreeWitness.triangle_inequality
#print axioms FiniteNonTreeWitness.stability_under_perturbation
#print axioms FiniteNonTreeWitness.not_tree_four_point
#print axioms FiniteNonTreeWitness.geometric_shadow
