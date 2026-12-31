import KrawtchoukZero.Fast
/-!
# Kernel-checked values

The boundary test of the formal statement, and explicit zeros just outside the
conjecture region showing how the hypotheses `9 ≤ A` and `2k + 9 ≤ A + B` are used.
Each value is checked by `decide +kernel` on the fast evaluator `row`.
-/

namespace KrawtchoukZero

theorem boundary : coeff 9 18 9 = -1709 := by
  rw [coeff_eq_entry]; decide +kernel

/-- `m = A + B - 2k = 8`, the zeros quoted in the question. -/
theorem zero_19_113_62 : coeff 19 113 62 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_31_183_103 : coeff 31 183 103 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_113_661_383 : coeff 113 661 383 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

/-- `m = 6`, `m = 5`, `m = 4`, `m = 3`, `m = 0`. -/
theorem zero_34_480_254 : coeff 34 480 254 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_23_44_31 : coeff 23 44 31 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_14_84_47 : coeff 14 84 47 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_10_31_19 : coeff 10 31 19 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_9_9_9 : coeff 9 9 9 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

/-- Small `A` with `m ≥ 9`: `A = 2, 3, 5, 6, 7`. -/
theorem zero_2_79_36 : coeff 2 79 36 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_3_31_12 : coeff 3 31 12 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_5_62_28 : coeff 5 62 28 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_6_339_155 : coeff 6 339 155 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

theorem zero_7_1022_496 : coeff 7 1022 496 = 0 := by
  rw [coeff_eq_entry]; decide +kernel

/-- The `m = 8` hypothesis is needed: a zero with `9 ≤ A ≤ k` and `2k + 8 = A + B`. -/
theorem sharp_m : ∃ A B k : Nat, 9 ≤ A ∧ A ≤ k ∧ 2 * k + 8 = A + B ∧ coeff A B k = 0 :=
  ⟨19, 113, 62, by decide, by decide, by decide, zero_19_113_62⟩

/-- Below `A = 8` the hypothesis `9 ≤ A` is needed: a zero with `A = 7 ≤ k`, `m = 37`. -/
theorem sharp_A7 : ∃ A B k : Nat, A = 7 ∧ A ≤ k ∧ 2 * k + 9 ≤ A + B ∧ coeff A B k = 0 :=
  ⟨7, 1022, 496, rfl, by decide, by decide, zero_7_1022_496⟩

end KrawtchoukZero
