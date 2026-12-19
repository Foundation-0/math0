import Erdos1073Partial

namespace Erdos1073

/-- A symmetric nonnegative kernel has triangle mass at most the cube of
its Hilbert–Schmidt norm. Loops and repeated indices are included. -/
theorem triangle {s : Finset ℕ} (f : ℕ → ℕ → ℝ)
    (symm : ∀ i j, f i j = f j i) (hn : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j * f j k * f k i) ≤
    (∑ i ∈ s, ∑ j ∈ s, (f i j)^2) *
    Real.sqrt (∑ i ∈ s, ∑ j ∈ s, (f i j)^2) := by
  let d : ℕ → ℝ := fun i => Real.sqrt (∑ j ∈ s, (f i j)^2)
  have dsq (i : ℕ) : (d i)^2 = ∑ j ∈ s, (f i j)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (f i j))
  have pair (i j : ℕ) :
      (∑ k ∈ s, f i j * f j k * f k i) ≤ d i * (f i j * d j) := by
    calc
      _ = f i j * ∑ k ∈ s, f i k * f j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [symm k i]
        ring
      _ ≤ f i j * (d i * d j) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s (f i) (f j)) (hn i j)
      _ = _ := by ring
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j ∈ s, d i * (f i j * d j) := Finset.sum_le_sum fun j _ => pair i j
    _ = d i * (∑ j ∈ s, f i j * d j) := (Finset.mul_sum ..).symm
    _ ≤ d i * (d i * Real.sqrt (∑ j ∈ s, (d j)^2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s (f i) d)
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← pow_two]
      simp_rw [dsq]

#print axioms triangle

end Erdos1073
