import Common
/- Apache-2.0. The cut integral and concentration argument are adapted from
Rafał Wiktorowicz (NovaraX), novarax-z4265-simple-or-double-v2, 2026-12-24.
We generalise both degrees and integrate the hat using beta moments. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67.FullBasis
open MarkedMixed MarkedGram

def tap (j : ℕ) := monoTapPoly j (1/2)
def mark (c : ℕ) := (Polynomial.X : Polynomial ℝ) ^ c
def gap (x : ℝ) : ℝ := 1/2 - min x (1/2)

theorem gap_zero : gap 0 = 1/2 := by
  unfold gap
  rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/2), sub_zero]

theorem cut_moment (a b : ℕ) (hb : b ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..1, y^a * gap (x + 1/2*y)^b) =
      (1/2)^b * (((MarkedGram.beta01_q a b : ℚ) : ℝ) * (2 * gap x)^(a+b+1)) := by
  let u := 2 * gap x
  have hu0 : 0 ≤ u := by
    unfold u gap
    linarith [min_le_right x ((1:ℝ)/2)]
  have hu1 : u ≤ 1 := by
    unfold u gap
    linarith [le_min hx (by norm_num : (0:ℝ) ≤ 1/2)]
  let f : ℝ → ℝ := fun y => y^a * gap (x + 1/2*y)^b
  have hf : Continuous f := by unfold f gap; fun_prop
  have hlo : (∫ y in (0:ℝ)..u, f y) = (1/2)^b * ∫ y in (0:ℝ)..u, y^a * (u-y)^b := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hu0] at hy
    have e : gap (x + 1/2*y) = 1/2 * (u-y) := by
      have hy0 := hy.1
      have hy1 := hy.2
      unfold u gap at hy1 ⊢
      by_cases h : x ≤ 1/2
      · rw [min_eq_left h] at hy1 ⊢
        rw [min_eq_left (by linarith : x + 1/2*y ≤ 1/2)]
        ring
      · rw [min_eq_right (le_of_not_ge h)] at hy1 ⊢
        rw [min_eq_right (by linarith : 1/2 ≤ x + 1/2*y)]
        linarith
    dsimp only [f]
    rw [e, mul_pow]
    ring
  have hhi : (∫ y in u..1, f y) = 0 := by
    calc _ = ∫ _y in u..(1 : ℝ), (0:ℝ) := by
            refine intervalIntegral.integral_congr fun y hy => ?_
            rw [Set.uIcc_of_le hu1] at hy
            have hy0 := hy.1
            unfold u gap at hy0
            have h : 1/2 ≤ x + 1/2*y := by linarith [min_le_left x ((1:ℝ)/2)]
            dsimp only [f, gap]
            rw [min_eq_right h, sub_self, zero_pow hb, mul_zero]
         _ = 0 := by simp
  change (∫ y in (0:ℝ)..1, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 u)
    (hf.intervalIntegrable u 1), hlo, hhi, add_zero, MarkedGram.integral_pow_mul_sub_pow]

theorem tap_value (j : ℕ) (x : ℝ) : BCont.PtC (tap j) (1/2) x = gap x ^ j := by
  simp only [BCont.PtC, tap, monoTapPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, gap, ← mul_pow]
  congr 1
  ring

theorem tap_int (j : ℕ) (x : ℝ) :
    BCont.PtInt (tap j) (1/2) x = gap x ^ (j+1) / ((j:ℝ)+1) := by
  simp only [BCont.PtInt, tap, monoTapPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
  have e : gap x = 1/2 * (1 - min x (1/2) / (1/2)) := by unfold gap; ring
  rw [e, mul_pow, pow_succ (1/2:ℝ)]
  ring

theorem mark_value (c : ℕ) (x : ℝ) : (mark c).eval x = x^c := by
  rw [mark, Polynomial.eval_pow, Polynomial.eval_X]

theorem convolution (a b : ℕ) (hb : b ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    1/2 * (∫ y in (0 : ℝ)..1, (1/2*y)^a * gap (x + 1/2*y)^b) =
      (beta01_q a b : ℝ) * gap x ^ (a+b+1) := by
  simp only [mul_pow, mul_assoc]
  rw [intervalIntegral.integral_const_mul, cut_moment a b hb hx, mul_pow, pow_succ (2:ℝ), pow_add]
  rw [show (1/2:ℝ)^a = (2^a)⁻¹ by simp, show (1/2:ℝ)^b = (2^b)⁻¹ by simp]
  field_simp

theorem first_mark (j c : ℕ) (hj : j ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    f1GC (tap j) (mark c) (1/2) x = (beta01_q c j : ℝ) * gap x ^ (c+j+1) := by
  simp only [f1GC, mark_value, tap_value]
  exact convolution c j hj hx

theorem second_mark (j c : ℕ) (hj : j ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    f2GC (tap j) (mark c) (1/2) x = (beta01_q (c+1) j : ℝ) * gap x ^ (c+j+1+1) := by
  simp only [f2GC, mark_value, tap_value, ← pow_succ']
  rw [show c+j+1+1 = c+1+j+1 by omega]
  exact convolution (c+1) j hj hx

theorem first_mark_int (j c : ℕ) (hj : j ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    If1GC (tap j) (mark c) (1/2) x =
      (beta01_q c j : ℝ) * (beta01_q 0 (c+j+1) : ℝ) * gap x ^ (c+j+1+1) := by
  have e : (∫ y in (0:ℝ)..1, f1GC (tap j) (mark c) (1/2) (x + 1/2*y)) =
      ∫ y in (0:ℝ)..1, (beta01_q c j : ℝ) * ((1/2*y)^0 * gap (x + 1/2*y)^(c+j+1)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    rw [first_mark j c hj (x := x + 1/2*y) (by linarith [hy.1]), pow_zero, one_mul]
  rw [If1GC, e, intervalIntegral.integral_const_mul, mul_left_comm,
    convolution 0 _ (Nat.succ_ne_zero _) hx, zero_add, mul_assoc]

def tailC (j c : ℕ) : ℚ := beta01_q c j * beta01_q 0 (c+j+1) - beta01_q (c+1) j / 2
def slope (j c : ℕ) : ℚ := beta01_q c j * (1/2)^(c+j+1)
def mass (j c : ℕ) : ℚ := -slope j c - tailC j c * (1/2)^(c+j+1+1)
theorem concentrated (j c : ℕ) {K : Kern} {d : ℕ} (hK : sd2_Conc K d) :
    DeltaG (tap j) (mark c) (1/2) 1 K = (d.factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin d → ℝ), K.f d u * DdG (tap j) (mark c) (1/2) d u := by
  have hdil : ∀ r (u : Fin r → ℝ), (K.dilate 1).f r u = K.f r u := fun r u => by
    simp [Kern.dilate]
  unfold DeltaG
  rw [tsum_eq_single d]
  · simp only [hdil]
  · intro r hr
    simp [hdil, hK r hr]

theorem marked_one (j c : ℕ) (hj : j ≠ 0) :
    DeltaG (tap j) (mark c) (1/2) 1 1 = (mass j c : ℝ) := by
  have tap_zero : (tap j).eval 0 = 0 := monoTapPoly_eval_zero (Nat.one_le_iff_ne_zero.mpr hj) (1/2)
  rw [concentrated j c sd2_one_conc, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have hIci : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := Set.eq_univ_of_forall fun x => fun i => i.elim0
  rw [hIci, Measure.restrict_univ, WPD.MMAux.integral_fin0, Kern.one_f, ite_eq_left rfl, one_mul,
    DdG_eq_DdGC tap_zero (by norm_num) (fun i => i.elim0), DdGC, sd2_univ_fin0, Finset.sum_singleton]
  have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
  simp only [Finset.compl_empty, hempty, Finset.sum_empty, Finset.card_empty, pow_zero,
    neg_zero, zero_mul, zero_add, one_mul, first_mark j c hj (le_refl 0), second_mark j c hj (le_refl 0),
    first_mark_int j c hj (le_refl 0), gap_zero]
  unfold mass slope tailC
  push_cast
  ring

theorem marked_point (j c : ℕ) (hj : j ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    DdG (tap j) (mark c) (1/2) 1 (fun _ => x) =
      (mass j c : ℝ) + slope j c * x + x^c * (gap x^j / 2 + gap x^(j+1) / ((j:ℝ)+1)) +
      beta01_q c j * gap x^(c+j+1) + tailC j c * gap x^(c+j+1+1) := by
  have tap_zero : (tap j).eval 0 = 0 := monoTapPoly_eval_zero (Nat.one_le_iff_ne_zero.mpr hj) (1/2)
  rw [DdG_eq_DdGC tap_zero (by norm_num) (fun _ => hx), DdGC, sd2_univ_fin1,
    Finset.sum_pair (show (∅ : Finset (Fin 1)) ≠ Finset.univ from
      (Finset.univ_nonempty (α := Fin 1)).ne_empty.symm)]
  simp only [Finset.compl_univ, Finset.compl_empty, Finset.sum_empty, Finset.card_empty,
    Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one, neg_zero, zero_mul, zero_add,
    pow_zero, pow_one, one_mul, mark_value, tap_value, tap_int,
    first_mark j c hj (le_refl 0), second_mark j c hj (le_refl 0), first_mark_int j c hj (le_refl 0),
    first_mark j c hj hx, second_mark j c hj hx, first_mark_int j c hj hx]
  rw [gap_zero]
  unfold mass slope tailC
  push_cast
  ring
end Distinct67.FullBasis
end
