import OAI.Transport

namespace OAI.BalancedTransport

noncomputable section

def q (x : Space) : ℝ := (x 0 - 2)^2 + (x 1)^2 + (x 2)^2

def rot (t : ℝ) (a : Space) : Space :=
  ![2 + (a 0 - 2) * Real.cos t - a 1 * Real.sin t,
    (a 0 - 2) * Real.sin t + a 1 * Real.cos t, a 2]

def spin (c d : ℝ → ℝ) : Velocity :=
  fun t x => ![-(d t * c (q x)) * x 1, (d t * c (q x)) * (x 0 - 2), 0]

def swirl (c A : ℝ → ℝ) : MaterialFlow :=
  fun t a => rot (A t * c (q a)) a

theorem q_rot (t : ℝ) (a : Space) : q (rot t a) = q a := by
  simp [q, rot]
  linear_combination ((a 0 - 2)^2 + (a 1)^2) * Real.sin_sq_add_cos_sq t

theorem rot_zero (a : Space) : rot 0 a = a := by
  funext i
  fin_cases i <;> simp [rot]

theorem swirl_isMaterialFlow (c d A : ℝ → ℝ) (h0 : A 0 = 0)
    (hder : ∀ t, 0 ≤ t → HasDerivAt A (d t) t) :
    IsMaterialFlow (spin c d) (swirl c A) := by
  constructor
  · intro a
    simp [swirl, h0, rot_zero]
  intro a t ht
  apply HasDerivAt.hasDerivWithinAt
  unfold swirl spin
  rw [q_rot]
  have h := (hder t ht).mul_const (c (q a))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · have hx := ((h.cos.const_mul (a 0 - 2)).const_add 2).sub (h.sin.const_mul (a 1))
    convert hx using 1
    · rfl
    simp [rot]
    ring
  · have hy := (h.sin.const_mul (a 0 - 2)).add (h.cos.const_mul (a 1))
    convert hy using 1
    · rfl
    simp [rot]
    ring
  · exact hasDerivAt_const t (a 2)

theorem q_fixedLabel : q fixedLabel = 4 := by
  norm_num [q, fixedLabel]

theorem swirl_observer_iff (c A : ℝ → ℝ) (h : ℝ) (hc : c 4 = 1)
    (hh : 0 ≤ h) (hs : h ≤ 1 / 2) (hA : ∀ t, 0 ≤ t → A t ∈ Set.Icc 0 (Real.pi / 2 + h))
    (h1 : A 1 = Real.pi / 2 + h) :
    (∃ t : ℝ, 0 ≤ t ∧ swirl c A t fixedLabel ∈ observer) ↔ 0 < h := by
  constructor
  · rintro ⟨t, ht, hx⟩
    have hx0 : swirl c A t fixedLabel 0 < 2 := (hx 0 (Set.mem_univ _)).2
    rw [swirl, q_fixedLabel, hc, mul_one] at hx0
    norm_num [rot, fixedLabel] at hx0
    by_contra! hnp
    have heq := le_antisymm hnp hh
    have hc0 := Real.cos_nonneg_of_mem_Icc (x := A t)
      ⟨by linarith [(hA t ht).1, Real.pi_pos], by simpa [heq] using (hA t ht).2⟩
    linarith
  · intro hp
    have hsin := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
    have hc0 := Real.cos_nonneg_of_mem_Icc (x := h)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hcos : Real.cos h < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq h, sq_pos_of_pos hsin]
    refine ⟨1, zero_le_one, ?_⟩
    rw [swirl, q_fixedLabel, hc, mul_one, h1, add_comm (Real.pi / 2) h]
    intro i _
    fin_cases i <;>
      norm_num [rot, fixedLabel, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] <;>
      constructor <;> linarith [Real.sin_le_one h]

end

end OAI.BalancedTransport
