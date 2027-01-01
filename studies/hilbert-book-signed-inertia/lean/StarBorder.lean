import CatZeroCone

/-! Signed border of a normalized finite star. -/
noncomputable section
open scoped BigOperators RealInnerProductSpace
open CatZeroCone
namespace HilbertBook

variable {ι : Type*} [Fintype ι]

def pivot (R : ℝ) (c : ι → ℝ) : ℝ :=
  R^2 - (∑ i, c i ^ 2) / 2 + (∑ i, c i)^2 / (2 * (Fintype.card ι - 2 : ℝ))

/-- Remove the sole possible positive coordinate by a star column shear. -/
theorem shear {R : ℝ} (hR : 0 ≤ R) (c : ι → ℝ)
    (box : ∀ i, -R ≤ c i ∧ c i ≤ R)
    (opp : ∀ i j, i ≠ j → c i + c j ≤ 0) :
    ∃ (a : ℝ) (d : ι → ℝ), 0 ≤ a ∧ a ≤ R ∧ (∀ i, 0 ≤ d i ∧ d i ≤ R - a) ∧
      (∑ i, c i) = -(∑ i, d i) - (Fintype.card ι - 2 : ℝ) * a ∧
      (∑ i, c i^2) = (∑ i, d i^2) + 2 * a * (∑ i, d i) + Fintype.card ι * a^2 := by
  classical
  by_cases h : ∃ i, 0 < c i
  · obtain ⟨j, hj⟩ := h
    let d := fun i => if i = j then 0 else -c i - c j
    refine ⟨c j, d, hj.le, (box j).2, ?_, ?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · simp [d, hij, (box j).2]
      · simp only [d, ite_eq_right hij]
        constructor <;> linarith [(box i).1, opp i j hij]
    · have he (i) : c i = -d i - c j + (if i = j then 2 * c j else 0) := by
        by_cases hij : i = j <;> simp [d, hij]; ring
      calc
        _ = ∑ i, (-d i - c j + (if i = j then 2 * c j else 0)) :=
          Finset.sum_congr rfl fun i _ => he i
        _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
    · have he (i) : c i ^ 2 = d i ^ 2 + 2 * c j * d i + c j ^ 2 := by
        by_cases hij : i = j <;> simp [d, hij]; ring
      calc
        _ = ∑ i, (d i ^ 2 + 2 * c j * d i + c j ^ 2) :=
          Finset.sum_congr rfl fun i _ => he i
        _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  · push Not at h
    refine ⟨0, fun i => -c i, le_rfl, hR, fun i => ?_, by simp, by simp⟩
    constructor <;> linarith [(box i).1, h i]

theorem pivot_remainder {R : ℝ} (hR : 0 ≤ R) (c : ι → ℝ)
    (hn : 2 < Fintype.card ι)
    (box : ∀ i, -R ≤ c i ∧ c i ≤ R)
    (opp : ∀ i j, i ≠ j → c i + c j ≤ 0) :
    let k := (Fintype.card ι : ℝ) - 2
    ∃ (a : ℝ) (d : ι → ℝ), 0 ≤ a ∧ a ≤ R ∧ (∀ i, 0 ≤ d i ∧ d i ≤ R - a) ∧
      8 * k * pivot R c =
        k * ((8 - k) * (R - a)^2 + 16 * a * (R - a)) +
        (2 * (∑ i, d i) - k * (R - a))^2 +
        4 * k * (∑ i, d i * (R - a - d i)) := by
  obtain ⟨a, d, ha, har, hd, hs, hq⟩ := shear hR c box opp
  refine ⟨a, d, ha, har, hd, ?_⟩
  have hk : 0 < (Fintype.card ι : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hu : (∑ i, d i * (R - a - d i)) = (∑ i, d i) * (R - a) - ∑ i, d i^2 := by
    simp only [mul_sub (d _) (R - a), Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [pivot, hs, hq, hu]
  field_simp
  ring

theorem pivot_nonneg {R : ℝ} (hR : 0 ≤ R) (c : ι → ℝ)
    (hn : 2 < Fintype.card ι) (ht : Fintype.card ι ≤ 10)
    (box : ∀ i, -R ≤ c i ∧ c i ≤ R)
    (opp : ∀ i j, i ≠ j → c i + c j ≤ 0) : 0 ≤ pivot R c := by
  obtain ⟨a, d, ha, har, hd, he⟩ := pivot_remainder hR c hn box opp
  have hk : 0 < (Fintype.card ι : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hl : 0 ≤ 8 - ((Fintype.card ι : ℝ) - 2) := by
    have : (Fintype.card ι : ℝ) ≤ 10 := by exact_mod_cast ht
    linarith
  have hr := sub_nonneg.mpr har
  have hu : 0 ≤ ∑ i, d i * (R - a - d i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i).1 (sub_nonneg.mpr (hd i).2)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 8 * ((Fintype.card ι : ℝ) - 2) by positivity)
  rw [he]
  positivity

theorem cone_pivot_nonneg {X : Type*} [CatZeroCone X] (x : ι → X) (Y : X)
    (hn : 2 < Fintype.card ι) (ht : Fintype.card ι ≤ 10)
    (unit : ∀ i, ‖x i‖ = 1) (opp : ∀ i j, i ≠ j → x i ∔ x j = 0) :
    0 ≤ pivot ‖Y‖ (fun i => ⟪Y, x i⟫) := by
  apply pivot_nonneg (CatZeroCone.norm_nonneg _) _ hn ht
  · intro i
    constructor
    · have h := dist_triangle Y 0 (x i)
      rw [dist_comm 0, ← CatZeroCone.norm_def, ← CatZeroCone.norm_def, unit] at h
      have he := pow_le_pow_left₀ dist_nonneg h 2
      rw [dist_sq_eq, unit] at he
      linarith
    · simpa [unit] using inner_le_norm_mul_norm Y (x i)
  · intro i j hij
    simpa only [opp i j hij, CatZeroCone.inner_zero_right] using inner_add_inner_le Y (x i) (x j)

theorem pivot_eleven : pivot 1 ![0,0,0,0,0,0,-1,-1,-1,-1,-1] = -1/9 := by
  norm_num [pivot, Fin.sum_univ_succ]

#print axioms pivot_remainder
#print axioms cone_pivot_nonneg
#print axioms pivot_eleven
end HilbertBook
