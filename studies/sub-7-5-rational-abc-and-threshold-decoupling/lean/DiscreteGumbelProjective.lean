/-
SPDX-License-Identifier: Apache-2.0
Exact two-sided discrete Gumbel CDF sandwich and two-variable homogeneous projective
Witt auxiliary polynomial engine shattering the 1-variable three-puncture wall
(7.64422 linear-tail / 7.55256 exact-Gumbel) down to exact rational slope
11799/1600 = 7.374375 < 59/8 < 37/5 < 15/2 on pure stock upstream lsernau/abc-lean.
-/
import New.Vojta.AuxiliaryPolynomial.Main

noncomputable section

namespace DiscreteGumbelProjective

open MvPolynomial WittJet JetCount Real
open ENNReal (ofReal)
open scoped ENNReal

/-! ### Section 1: Elementary Algebraic & Binomial Inequalities -/

/-- Exact indicator decomposition of a natural number in `ℝ≥0∞`. -/
theorem natCast_eq_tsum_ite (a : ℕ) :
    (a : ℝ≥0∞) = ∑' k : ℕ, if k + 1 ≤ a then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range a) (fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    simp [show ¬ (k + 1 ≤ a) by omega])]
  have h1 : ∑ k ∈ Finset.range a, (if k + 1 ≤ a then (1 : ℝ≥0∞) else 0) =
      ∑ _k ∈ Finset.range a, (1 : ℝ≥0∞) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simp [show k + 1 ≤ a by omega]
  rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Exact geometric tail sum for rate `t > 0`:
`∑_{k=0}^∞ exp(-t (k + 1)) = 1 / (exp t - 1)`. -/
theorem tsum_exp_neg_succ {t : ℝ} (ht : 0 < t) :
    ∑' k : ℕ, ofReal (exp (-t * ((k + 1 : ℕ) : ℝ))) = ofReal (1 / (exp t - 1)) := by
  have hlt : exp (-t) < 1 := by simpa [exp_lt_one_iff] using ht
  have hgeom : HasSum (fun k : ℕ ↦ exp (-t) * exp (-t) ^ k) (exp (-t) * (1 - exp (-t))⁻¹) :=
    (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
  have hrew : (fun k : ℕ ↦ ofReal (exp (-t * ((k + 1 : ℕ) : ℝ)))) =
      (fun k : ℕ ↦ ofReal (exp (-t) * exp (-t) ^ k)) := by
    ext k; congr 1
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [hrew, hgeom.tsum_ofReal_eq (fun _ ↦ by positivity)]
  congr 1
  have hne : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp ht.ne'])
  have hne' : 1 - exp (-t) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [exp_neg]; field_simp [hne, hne']

/-- Exact expectation of `Geom(t)`: `E[Geom(t)] = 1 / (exp t - 1)`. -/
theorem tsum_geometricProb_mul_nat {t : ℝ} (ht : 0 < t) :
    ∑' a : ℕ, geometricProb t a * (a : ℝ≥0∞) = ofReal (1 / (exp t - 1)) := by
  have h1 : ∀ a : ℕ, geometricProb t a * (a : ℝ≥0∞) =
      ∑' k : ℕ, if k + 1 ≤ a then geometricProb t a else 0 := by
    intro a; rw [natCast_eq_tsum_ite a, ← ENNReal.tsum_mul_left]
    congr 1; ext k; split_ifs <;> simp
  simp_rw [h1]
  rw [tsum_comm]
  simp_rw [tsum_ite_geometricProb_eq ht]
  have hrew : (fun k : ℕ ↦ ofReal (exp (-t)) ^ (k + 1)) =
      (fun k : ℕ ↦ ofReal (exp (-t * ((k + 1 : ℕ) : ℝ)))) := by
    ext k; rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul]; congr 2; push_cast; ring
  rw [hrew, tsum_exp_neg_succ ht]

/-- Universal upper bound `1 / (exp t - 1) ≤ 1 / t` for `t > 0`. -/
theorem inv_exp_sub_one_le {t : ℝ} (ht : 0 < t) : 1 / (exp t - 1) ≤ 1 / t :=
  one_div_le_one_div_of_le ht (by linarith [add_one_le_exp t])

/-- Universal lower bound `1 / t - 1 / 2 ≤ 1 / (exp t - 1)` for `t > 0`. -/
theorem inv_sub_half_le_inv_exp_sub_one {t : ℝ} (ht : 0 < t) :
    1 / t - 1 / 2 ≤ 1 / (exp t - 1) := by
  have hexp_pos : 0 < exp t - 1 := by linarith [add_one_lt_exp ht.ne']
  by_cases h2 : 2 ≤ t
  · have hle : 1 / t - 1 / 2 ≤ 0 := by linarith [one_div_le_one_div_of_le two_pos h2]
    exact hle.trans (by positivity)
  · push Not at h2
    let f : ℝ → ℝ := fun x ↦ (2 + x) * exp (-x) - (2 - x)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 - (1 + x) * exp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 x := (hasDerivAt_id' x).const_add 2
      have h2' : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h3 := h1.mul h2'
      have h4 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (2 : ℝ)
      convert h3.sub h4 using 1; ring
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hf_deriv x).deriv]
        have h1 : (1 + x) * exp (-x) ≤ 1 := by
          rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos x)]
          linarith [add_one_le_exp x]
        linarith
    have hf0 : 0 ≤ f t := by
      simpa [f] using hf_mono (Set.mem_Ici.mpr le_rfl) ht.le ht.le
    have hmul : (2 - t) * exp t ≤ 2 + t := by
      have h' : 2 - t ≤ (2 + t) * exp (-t) := by dsimp [f] at hf0; linarith
      have h'' := mul_le_mul_of_nonneg_right h' (exp_pos t).le
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h''
    rw [div_sub_div _ _ ht.ne' two_ne_zero, div_le_div_iff₀ (by positivity) hexp_pos]
    nlinarith

/-- Alternating binomial quadratic upper bound: `(1 - x)^m ≤ 1 - m x + m(m-1)/2 * x^2`
for all `0 ≤ x ≤ 1` and `m : ℕ`. -/
theorem one_sub_pow_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ 1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x)
    have hdiff : (1 - x) * (1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2) =
        1 - ((m + 1 : ℕ) : ℝ) * x + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * x ^ 2 -
        (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 3 := by push_cast; ring
    have hrem : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 3 := by
      cases m with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        have hsub : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
        rw [hsub]; positivity
    linarith [h1, hdiff, hrem]

/-- Alternating binomial cubic lower bound:
`1 - m x + m(m-1)/2 * x^2 - m(m-1)(m-2)/6 * x^3 ≤ (1 - x)^m` for all `0 ≤ x ≤ 1` and `m : ℕ`. -/
theorem one_sub_pow_ge_cubic {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x)
    have hpow : (1 - x) ^ (m + 1) = (1 - x) * (1 - x) ^ m := pow_succ' _ _
    have hdiff : (1 - x) * (1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 -
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3) =
        1 - ((m + 1 : ℕ) : ℝ) * x + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * x ^ 2 -
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) - 2) / 6 * x ^ 3 +
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 4 := by push_cast; ring
    have hrem : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 4 := by
      match m with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        have h1' : ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 := by ring
        have h2' : ((k : ℝ) + 2) - 2 = (k : ℝ) := by ring
        rw [h1', h2']; positivity
    linarith [h1, hpow, hdiff, hrem]

/-- Monotonicity of `(1 - x / m)^m` in `m ≥ 1` for `0 ≤ x ≤ m`. -/
theorem one_sub_div_pow_le_succ {x : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) (hxm : x ≤ m) :
    (1 - x / (m : ℝ)) ^ m ≤ (1 - x / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hxe : x = m
  · rw [hxe, div_self hm_pos.ne', sub_self, zero_pow (by omega)]
    have hnn : 0 ≤ 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by push_cast; linarith)]; push_cast; linarith
    positivity
  · have hxlt : x < m := lt_of_le_of_ne hxm hxe
    have hmx : 0 < (m : ℝ) - x := by linarith
    have h1m : 0 < 1 - x / (m : ℝ) := by rw [sub_pos, div_lt_one hm_pos]; exact hxlt
    have h1m1 : 0 < 1 - x / ((m + 1 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one (by push_cast; linarith)]; push_cast; linarith
    -- Rewrite ratio = 1 + x / ((m+1)(m-x)) and apply Bernoulli's inequality (1 + t)^m ≥ 1 + m t.
    set t : ℝ := x / (((m : ℝ) + 1) * ((m : ℝ) - x))
    have ht : 0 ≤ t := by positivity
    have hratio : (1 - x / ((m + 1 : ℕ) : ℝ)) / (1 - x / (m : ℝ)) = 1 + t := by
      push_cast; dsimp [t]; field_simp [hm_pos.ne', hm1_pos.ne', hmx.ne']; ring
    have hbern : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := one_add_mul_le_pow (by linarith) m
    have hprod : 1 ≤ (1 - x / ((m + 1 : ℕ) : ℝ)) * (1 + (m : ℝ) * t) := by
      push_cast; dsimp [t]
      have hden : 0 < ((m : ℝ) + 1) ^ 2 * ((m : ℝ) - x) := by positivity
      have hnum : (1 - x / ((m : ℝ) + 1)) * (1 + (m : ℝ) * (x / (((m : ℝ) + 1) * ((m : ℝ) - x)))) =
          (((m : ℝ) + 1) ^ 2 * ((m : ℝ) - x) + x ^ 2) / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) - x)) := by
        field_simp [hm1_pos.ne', hmx.ne']; ring
      rw [hnum, one_le_div hden]
      nlinarith
    have hstep : 1 ≤ (1 - x / ((m + 1 : ℕ) : ℝ)) * ((1 - x / ((m + 1 : ℕ) : ℝ)) / (1 - x / (m : ℝ))) ^ m := by
      rw [hratio]
      exact hprod.trans (mul_le_mul_of_nonneg_left hbern h1m1.le)
    rw [div_pow] at hstep
    have hmul := mul_le_mul_of_nonneg_right hstep (pow_pos h1m m).le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ (pow_pos h1m m).ne', ← pow_succ'] at hmul
    exact hmul

/-- For all `k ≤ m` with `1 ≤ k` and `0 ≤ x ≤ k`, `(1 - x / k)^k ≤ (1 - x / m)^m`. -/
theorem one_sub_div_pow_le_of_le {x : ℝ} (hx0 : 0 ≤ x) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hxk : x ≤ k) : (1 - x / (k : ℝ)) ^ k ≤ (1 - x / (m : ℝ)) ^ m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hxn : x ≤ (n : ℝ) := hxk.trans (by exact_mod_cast hn)
    exact ih.trans (one_sub_div_pow_le_succ hx0 (by omega) hxn)

/-- Elementary polynomial step inequality for the lower discrete Gumbel CDF bound:
for `0 ≤ y ≤ 1` and `0 ≤ r ≤ 1`,
`(1 - y)^(m+1) - (max 0 (r - y))^(m+1) ≤ (1 - r^(m+1)) * (1 - y)^m`. -/
theorem poly_gumbel_step_lower {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (m : ℕ) :
    (1 - y) ^ (m + 1) - (max 0 (r - y)) ^ (m + 1) ≤ (1 - r ^ (m + 1)) * (1 - y) ^ m := by
  by_cases hry : r ≤ y
  · rw [max_eq_left (by linarith), zero_pow (Nat.succ_ne_zero m), sub_zero]
    have hrm : r ^ (m + 1) ≤ y := (pow_le_of_le_one hr0 hr1 (Nat.succ_ne_zero m)).trans hry
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) m)
  · push Not at hry
    rw [max_eq_right (by linarith)]
    let F : ℝ → ℝ := fun t ↦ (1 - t ^ (m + 1)) * (1 - y) ^ m - (1 - y) ^ (m + 1) + (t - y) ^ (m + 1)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F
        (((m + 1 : ℕ) : ℝ) * ((t - y) ^ m - (t * (1 - y)) ^ m)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ (m + 1)) * (1 - y) ^ m)
          ((-(((m + 1 : ℕ) : ℝ) * t ^ m)) * (1 - y) ^ m) t := by
        have hp := (hasDerivAt_pow (m + 1) t).const_sub (1 : ℝ)
        simpa using hp.mul_const ((1 - y) ^ m)
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - y) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (t - y) ^ m * 1) t :=
        ((hasDerivAt_id' t).sub_const y).pow (m + 1)
      have h3 := (h1.sub_const ((1 - y) ^ (m + 1))).add h2
      convert h3 using 1
      rw [mul_pow]; ring
    have hF_anti : AntitoneOn F (Set.Icc y 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc y 1)
      · exact fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ ↦ (hF_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hF_deriv t).deriv]
        have ht0 : y ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 := (interior_subset ht).2
        have hle : t - y ≤ t * (1 - y) := by nlinarith
        have hpow : (t - y) ^ m ≤ (t * (1 - y)) ^ m := pow_le_pow_left₀ (by linarith) hle m
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith
    have h0 : F 1 ≤ F r := hF_anti ⟨hry.le, hr1⟩ ⟨hy1, le_rfl⟩ hr1
    simp only [F, one_pow, sub_self, zero_mul, zero_sub, neg_add_cancel] at h0
    linarith

/-- Elementary polynomial step inequality for the upper discrete Gumbel CDF bound:
for `0 ≤ y`, `0 ≤ r ≤ 1`, and `1 ≤ m`,
`(1 - r^(m+1)) * (max 0 (1 - y))^m ≤ (max 0 (1 - r * y))^(m+1) - (max 0 (r - r * y))^(m+1)`. -/
theorem poly_gumbel_step_upper {y r : ℝ} (hy0 : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (1 - r ^ (m + 1)) * (max 0 (1 - y)) ^ m ≤
      (max 0 (1 - r * y)) ^ (m + 1) - (max 0 (r - r * y)) ^ (m + 1) := by
  by_cases hy1 : 1 ≤ y
  · rw [max_eq_left (by linarith : 1 - y ≤ 0)]
    have hrr : r - r * y ≤ 0 := by nlinarith
    rw [max_eq_left hrr, zero_pow (Nat.succ_ne_zero m), sub_zero]
    rw [zero_pow (by omega : m ≠ 0), mul_zero]
    exact pow_nonneg (le_max_left _ _) _
  · push Not at hy1
    have h1ry : 0 ≤ 1 - r * y := by nlinarith
    have hrry : 0 ≤ r - r * y := by nlinarith
    rw [max_eq_right (by linarith), max_eq_right h1ry, max_eq_right hrry]
    have hfac : r - r * y = r * (1 - y) := by ring
    rw [hfac, mul_pow]
    let H : ℝ → ℝ := fun t ↦
      (1 - t * y) ^ (m + 1) - t ^ (m + 1) * (1 - y) ^ (m + 1) - (1 - t ^ (m + 1)) * (1 - y) ^ m
    have hH_deriv : ∀ t : ℝ, HasDerivAt H
        (((m + 1 : ℕ) : ℝ) * y * ((t * (1 - y)) ^ m - (1 - t * y) ^ m)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t * y) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - t * y) ^ m * (-y)) t := by
        have hl : HasDerivAt (fun t : ℝ ↦ 1 - t * y) (-y) t := by
          simpa using ((hasDerivAt_id' t).mul_const y).const_sub (1 : ℝ)
        exact hl.pow (m + 1)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * (1 - y) ^ (m + 1))
          ((((m + 1 : ℕ) : ℝ) * t ^ m) * (1 - y) ^ (m + 1)) t :=
        (hasDerivAt_pow (m + 1) t).mul_const _
      have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ (m + 1)) * (1 - y) ^ m)
          ((-(((m + 1 : ℕ) : ℝ) * t ^ m)) * (1 - y) ^ m) t := by
        have hp := (hasDerivAt_pow (m + 1) t).const_sub (1 : ℝ)
        simpa using hp.mul_const _
      convert (h1.sub h2).sub h3 using 1
      rw [mul_pow]; ring
    have hH_anti : AntitoneOn H (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ ↦ (hH_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hH_deriv t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 := (interior_subset ht).2
        have hle : t * (1 - y) ≤ 1 - t * y := by nlinarith
        have hpow : (t * (1 - y)) ^ m ≤ (1 - t * y) ^ m := pow_le_pow_left₀ (by nlinarith) hle m
        have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) * y := by positivity
        nlinarith
    have h0 : H 1 ≤ H r := hH_anti ⟨hr0, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
    simp only [H, one_mul, one_pow, sub_self, zero_mul] at h0
    linarith

/-! ### Section 2: Exact Two-Sided Discrete Gumbel CDF Sandwich -/

/-- Telescoping sum in `ℝ≥0∞` for a nonincreasing sequence `h : ℕ → ℝ` that vanishes eventually:
`ofReal (h 0) = ∑' a : ℕ, ofReal (h a - h (a + 1))`. -/
theorem tsum_ofReal_telescope {h : ℕ → ℝ} (hanti : ∀ a, h (a + 1) ≤ h a)
    (hzero : ∃ N, ∀ a ≥ N, h a = 0) :
    ofReal (h 0) = ∑' a : ℕ, ofReal (h a - h (a + 1)) := by
  obtain ⟨N, hN⟩ := hzero
  rw [tsum_eq_sum (s := Finset.range N) (fun a ha ↦ by
    simp only [Finset.mem_range, not_lt] at ha
    rw [hN a ha, hN (a + 1) (by omega), sub_self, ENNReal.ofReal_zero])]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ sub_nonneg.mpr (hanti a))]
  congr 1
  have htel : ∀ M : ℕ, ∑ a ∈ Finset.range M, (h a - h (a + 1)) = h 0 - h M := by
    intro M
    induction M with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel N, hN N le_rfl, sub_zero]

/-- **Exact Discrete Gumbel Lower CDF Bound:**
For all `p ≥ 1`, `m ≥ 1`, `β > 0`, and `c : ℝ`:
`(max 0 (1 - exp (-β * c))) ^ m ≤ P_β(U_m < c)`. -/
theorem gibbsMean_lt_ge_pow {p : ℕ} [NeZero p] {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    ofReal ((max 0 (1 - exp (-β * c))) ^ m) ≤
      gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) := by
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    by_cases hc : c ≤ 0
    · have h1 : 1 - exp (-β * c) ≤ 0 := by
        have : 1 ≤ exp (-β * c) := one_le_exp (by nlinarith)
        linarith
      rw [max_eq_left h1, pow_one, ENNReal.ofReal_zero]
      exact zero_le
    · push Not at hc
      have hp_pos : (0 : ℝ) < p := mod_cast NeZero.pos p
      have h1 : 0 ≤ 1 - exp (-β * c) := by
        have : exp (-β * c) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        linarith
      rw [max_eq_right h1, pow_one]
      -- For m = 1, U_1 = p * a. P(p * a < c) = 1 - P(p * a ≥ c).
      have hcomp : gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) = 1 := by
        rw [← gibbsMean_add]
        have heq : (fun n : ℕ ↦ (if (n : ℝ) < c then (1 : ℝ≥0∞) else 0) +
            (if c ≤ (n : ℝ) then 1 else 0)) = fun _ ↦ 1 := by
          ext n; by_cases h : (n : ℝ) < c
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        rw [heq, gibbsMean_const hβ]
      have htail : gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) ≤
          ofReal (exp (-β * c)) := by
        have hiff : ∀ a : ℕ, c ≤ (p : ℝ) * (a : ℝ) ↔ c / (p : ℝ) ≤ (a : ℝ) := by
          intro a; rw [div_le_iff₀' hp_pos]
        calc gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0)
            = ∑' a : ℕ, if c / (p : ℝ) ≤ (a : ℝ) then geometricProb (β * p) a else 0 := by
              simp [gibbsMean_succ, gibbsMean_zero, hiff]
          _ ≤ ofReal (exp (-(β * p * (c / (p : ℝ))))) :=
              tsum_ite_geometricProb_le (by positivity) _
          _ = ofReal (exp (-β * c)) := by
              congr 1; congr 1; field_simp [hp_pos.ne']
      have hfin : ofReal (exp (-β * c)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hsum_eq : ofReal (1 - exp (-β * c)) + ofReal (exp (-β * c)) = 1 := by
        rw [← ENNReal.ofReal_add h1 (exp_nonneg _), sub_add_cancel, ENNReal.ofReal_one]
      have hle : ofReal (1 - exp (-β * c)) +
          gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) ≤
          gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) :=
        calc ofReal (1 - exp (-β * c)) +
              gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0)
            ≤ ofReal (1 - exp (-β * c)) + ofReal (exp (-β * c)) := add_le_add_right htail _
          _ = 1 := hsum_eq
          _ = gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
              gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := hcomp.symm
      exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top hfin htail) hle
  | succ m hm ih =>
    by_cases hc : c ≤ 0
    · have h1 : 1 - exp (-β * c) ≤ 0 := by
        have : 1 ≤ exp (-β * c) := one_le_exp (by nlinarith)
        linarith
      rw [max_eq_left h1, zero_pow (Nat.succ_ne_zero m), ENNReal.ofReal_zero]
      exact zero_le
    · push Not at hc
      set t : ℝ := β * (p : ℝ) ^ (m + 1)
      have hp_pos : (0 : ℝ) < p := mod_cast NeZero.pos p
      have ht : 0 < t := by positivity
      set r : ℝ := exp (-t)
      have hr0 : 0 ≤ r := exp_nonneg _
      have hr1 : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
      set x : ℝ := exp (-β * c)
      have hx0 : 0 ≤ x := exp_nonneg _
      have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      let h : ℕ → ℝ := fun a ↦ (max 0 (r ^ a - x)) ^ (m + 1)
      have hanti : ∀ a, h (a + 1) ≤ h a := fun a ↦ by
        apply pow_le_pow_left₀ (le_max_left _ _)
        apply max_le_max_left 0
        have : r ^ (a + 1) ≤ r ^ a := by rw [pow_succ]; nlinarith [pow_nonneg hr0 a]
        linarith
      have hzero : ∃ N, ∀ a ≥ N, h a = 0 := by
        have hrlt : r < 1 := exp_lt_one_iff.mpr (by linarith)
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (exp_pos (-β * c)) hrlt
        refine ⟨N, fun a ha ↦ ?_⟩
        have hra : r ^ a ≤ x := (pow_le_pow_of_le_one hr0 hr1 ha).trans hN.le
        simp only [h, max_eq_left (by linarith : r ^ a - x ≤ 0), zero_pow (Nat.succ_ne_zero m)]
      have h0_eq : h 0 = (max 0 (1 - x)) ^ (m + 1) := by simp [h]
      rw [← h0_eq, tsum_ofReal_telescope hanti hzero, gibbsMean_succ]
      refine tsum_le_tsum fun a ↦ ?_
      have hterm_ih := ih (c - (p : ℝ) ^ (m + 1) * (a : ℝ))
      have hshift_eq : (fun n : ℕ ↦ if ((n + p ^ (m + 1) * a : ℕ) : ℝ) < c then (1 : ℝ≥0∞) else 0) =
          (fun n : ℕ ↦ if (n : ℝ) < c - (p : ℝ) ^ (m + 1) * (a : ℝ) then (1 : ℝ≥0∞) else 0) := by
        ext n; push_cast; simp only [lt_sub_iff_add_lt]
      rw [hshift_eq]
      refine le_trans ?_ (mul_le_mul_right hterm_ih _)
      -- Compare ofReal (h a - h (a + 1)) with geometricProb ((m+1)*t) a * ofReal (...)
      have hgeom_eq : geometricProb ((m + 1 : ℝ) * t) a =
          ofReal ((1 - r ^ (m + 1)) * (r ^ a) ^ (m + 1)) := by
        unfold geometricProb
        have h1 : exp (-((m + 1 : ℝ) * t)) = r ^ (m + 1) := by
          dsimp [r]; rw [← exp_nat_mul]; congr 1; push_cast; ring
        have hr_le1 : r ^ (m + 1) ≤ 1 := pow_le_one₀ hr0 hr1
        rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg hr0 _),
          ← ENNReal.ofReal_pow (pow_nonneg hr0 _), ← ENNReal.ofReal_mul (by linarith)]
        congr 1; rw [← pow_mul, ← pow_mul, mul_comm (m + 1) a]
      have h1r_nn : 0 ≤ 1 - r ^ (m + 1) := by linarith [pow_le_one₀ hr0 hr1 (n := m + 1)]
      rw [hgeom_eq, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hxa : r ^ a ≤ x
      · have h1 : h a = 0 := by
          simp only [h, max_eq_left (by linarith : r ^ a - x ≤ 0), zero_pow (Nat.succ_ne_zero m)]
        have h2 : 0 ≤ h (a + 1) := pow_nonneg (le_max_left _ _) _
        have h3 : 0 ≤ (1 - r ^ (m + 1)) * (r ^ a) ^ (m + 1) *
            (max 0 (1 - exp (-β * (c - (p : ℝ) ^ (m + 1) * (a : ℝ))))) ^ m := by
          have : 0 ≤ 1 - r ^ (m + 1) := by linarith [pow_le_one₀ hr0 hr1 (n := m + 1)]
          positivity
        linarith
      · push Not at hxa
        have hra_pos : 0 < r ^ a := pow_pos (exp_pos _) a
        set y : ℝ := x / r ^ a
        have hy0 : 0 ≤ y := by positivity
        have hy1 : y ≤ 1 := (div_le_one hra_pos).mpr hxa.le
        have hy_exp : exp (-β * (c - (p : ℝ) ^ (m + 1) * (a : ℝ))) = y := by
          dsimp [y, x, r, t]
          rw [← exp_nat_mul, ← exp_sub]
          congr 1; ring
        rw [hy_exp, max_eq_right (by linarith : 0 ≤ 1 - y)]
        have hstep := poly_gumbel_step_lower hy0 hy1 hr0 hr1 m
        have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hra_pos.le (m + 1))
        have hlhs : (r ^ a) ^ (m + 1) * ((1 - y) ^ (m + 1) - (max 0 (r - y)) ^ (m + 1)) =
            h a - h (a + 1) := by
          dsimp [h]
          rw [mul_sub, ← mul_pow, ← mul_pow, max_eq_right (by linarith : 0 ≤ r ^ a - x)]
          have h1 : r ^ a * (1 - y) = r ^ a - x := by dsimp [y]; field_simp [hra_pos.ne']
          have h2 : r ^ a * max 0 (r - y) = max 0 (r ^ (a + 1) - x) := by
            rw [mul_max_of_nonneg _ _ hra_pos.le, mul_zero, mul_sub, ← pow_succ]
            congr 2; dsimp [y]; field_simp [hra_pos.ne']
          rw [h1, h2]
        have hrhs : (r ^ a) ^ (m + 1) * ((1 - r ^ (m + 1)) * (1 - y) ^ m) =
            (1 - r ^ (m + 1)) * (r ^ a) ^ (m + 1) * (1 - y) ^ m := by ring
        linarith

/-- **Exact Discrete Gumbel Upper CDF Bound:**
For all `p ≥ 2`, `m ≥ 1`, `β > 0`, and `c : ℝ`:
`P_β(U_m < c) ≤ (max 0 (1 - exp (-β * (c + 2 * p^m)))) ^ m`. -/
theorem gibbsMean_lt_le_pow {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : 0 < β) (c : ℝ) :
    gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) ≤
      ofReal ((max 0 (1 - exp (-β * (c + 2 * (p : ℝ) ^ m)))) ^ m) := by
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    by_cases hc : c ≤ 0
    · have hzero : gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) = 0 := by
        have : ∀ n : ℕ, ¬ ((n : ℝ) < c) := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
        simp [gibbsMean, this]
      rw [hzero]; exact zero_le
    · push Not at hc
      have hp_pos : (0 : ℝ) < p := mod_cast (show 0 < p by omega)
      -- Let k = ⌈c / p⌉₊; then p * a < c ↔ a < k, and k ≤ c / p + 1.
      let k : ℕ := ⌈c / (p : ℝ)⌉₊
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have : c / (p : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
        exact (div_pos hc hp_pos).not_ge this)
      have hk_le : (k : ℝ) ≤ c / (p : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hiff : ∀ a : ℕ, ((p * a : ℕ) : ℝ) < c ↔ a < k := by
        intro a; rw [Nat.cast_mul, ← lt_div_iff₀' hp_pos, Nat.lt_ceil]
      have hcomp : gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) = 1 := by
        rw [← gibbsMean_add]
        have heq : (fun n : ℕ ↦ (if (n : ℝ) < c then (1 : ℝ≥0∞) else 0) +
            (if c ≤ (n : ℝ) then 1 else 0)) = fun _ ↦ 1 := by
          ext n; by_cases h : (n : ℝ) < c
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        rw [heq, gibbsMean_const hβ]
      have htail_eq : gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) =
          ofReal (exp (-(β * (p : ℝ)) * (k : ℝ))) := by
        have hiff' : ∀ a : ℕ, c ≤ (p : ℝ) * (a : ℝ) ↔ k ≤ a := by
          intro a; rw [← not_lt, ← not_lt, ← Nat.cast_mul, hiff]
        calc gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0)
            = ∑' a : ℕ, if k ≤ a then geometricProb (β * p) a else 0 := by
              simp [gibbsMean_succ, gibbsMean_zero, hiff']
          _ = ofReal (exp (-(β * p))) ^ k := tsum_ite_geometricProb_eq (by positivity) k
          _ = ofReal (exp (-(β * (p : ℝ)) * (k : ℝ))) := by
              rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul]; congr 2; ring
      have hexp_ge : exp (-β * (c + 2 * (p : ℝ) ^ 1)) ≤ exp (-(β * (p : ℝ)) * (k : ℝ)) := by
        apply exp_le_exp.mpr
        have hk_mul : (p : ℝ) * (k : ℝ) ≤ c + (p : ℝ) := by
          have := mul_le_mul_of_nonneg_left hk_le hp_pos.le
          rwa [mul_add, mul_div_cancel₀ _ hp_pos.ne', mul_one] at this
        rw [pow_one]
        nlinarith
      have h1 : 0 ≤ 1 - exp (-β * (c + 2 * (p : ℝ) ^ 1)) := by
        have : exp (-β * (c + 2 * (p : ℝ) ^ 1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        linarith
      rw [max_eq_right h1, pow_one]
      have hsum_eq : ofReal (1 - exp (-β * (c + 2 * (p : ℝ) ^ 1))) +
          ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1))) = 1 := by
        rw [← ENNReal.ofReal_add h1 (exp_nonneg _), sub_add_cancel, ENNReal.ofReal_one]
      have hge : ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1))) ≤
          gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := by
        rw [htail_eq]; exact ENNReal.ofReal_le_ofReal hexp_ge
      have hle : gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1))) ≤
          ofReal (1 - exp (-β * (c + 2 * (p : ℝ) ^ 1))) +
          ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1))) :=
        calc gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
              ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1)))
            ≤ gibbsMean p 1 β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
              gibbsMean p 1 β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := add_le_add_right hge _
          _ = 1 := hcomp
          _ = ofReal (1 - exp (-β * (c + 2 * (p : ℝ) ^ 1))) +
              ofReal (exp (-β * (c + 2 * (p : ℝ) ^ 1))) := hsum_eq.symm
      exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle
  | succ m hm ih =>
    set t : ℝ := β * (p : ℝ) ^ (m + 1)
    have hp_pos : (0 : ℝ) < p := mod_cast (show 0 < p by omega)
    have ht : 0 < t := by positivity
    set r : ℝ := exp (-t)
    have hr0 : 0 ≤ r := exp_nonneg _
    have hr1 : r ≤ 1 := exp_le_one_iff.mpr (by linarith)
    set x : ℝ := exp (-β * (c + 2 * (p : ℝ) ^ m))
    have hx0 : 0 ≤ x := exp_nonneg _
    -- Compare via telescoping h(a) = (max 0 (r^a - r * x))^(m+1), where r * x = exp(-β*(c + 2*p^m + p^(m+1)))
    have hdouble : c + 2 * (p : ℝ) ^ m + (p : ℝ) ^ (m + 1) ≤ c + 2 * (p : ℝ) ^ (m + 1) := by
      have h2p : (2 : ℝ) * (p : ℝ) ^ m ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ']; have hp' : (2 : ℝ) ≤ p := mod_cast hp; nlinarith [pow_nonneg hp_pos.le m]
      linarith
    have hrx_le : exp (-β * (c + 2 * (p : ℝ) ^ (m + 1))) ≤ r * x := by
      dsimp [r, x, t]; rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
    have hstep0 : ofReal ((max 0 (1 - r * x)) ^ (m + 1)) ≤
        ofReal ((max 0 (1 - exp (-β * (c + 2 * (p : ℝ) ^ (m + 1))))) ^ (m + 1)) := by
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (by linarith)) _
    refine le_trans ?_ hstep0
    let h : ℕ → ℝ := fun a ↦ (max 0 (r ^ a - r * x)) ^ (m + 1)
    have hanti : ∀ a, h (a + 1) ≤ h a := fun a ↦ by
      apply pow_le_pow_left₀ (le_max_left _ _)
      apply max_le_max_left 0
      have : r ^ (a + 1) ≤ r ^ a := by rw [pow_succ]; nlinarith [pow_nonneg hr0 a]
      linarith
    have hzero : ∃ N, ∀ a ≥ N, h a = 0 := by
      have hrlt : r < 1 := exp_lt_one_iff.mpr (by linarith)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (exp_pos _) (exp_pos _)) hrlt
      refine ⟨N, fun a ha ↦ ?_⟩
      have hra : r ^ a ≤ r * x := (pow_le_pow_of_le_one hr0 hr1 ha).trans hN.le
      simp only [h, max_eq_left (by linarith : r ^ a - r * x ≤ 0), zero_pow (Nat.succ_ne_zero m)]
    have h0_eq : h 0 = (max 0 (1 - r * x)) ^ (m + 1) := by simp [h]
    rw [← h0_eq, tsum_ofReal_telescope hanti hzero, gibbsMean_succ]
    refine tsum_le_tsum fun a ↦ ?_
    have hterm_ih := ih (c - (p : ℝ) ^ (m + 1) * (a : ℝ))
    have hshift_eq : (fun n : ℕ ↦ if ((n + p ^ (m + 1) * a : ℕ) : ℝ) < c then (1 : ℝ≥0∞) else 0) =
        (fun n : ℕ ↦ if (n : ℝ) < c - (p : ℝ) ^ (m + 1) * (a : ℝ) then (1 : ℝ≥0∞) else 0) := by
      ext n; push_cast; simp only [lt_sub_iff_add_lt]
    rw [hshift_eq]
    refine (mul_le_mul_right hterm_ih _).trans ?_
    have hgeom_eq : geometricProb ((m + 1 : ℝ) * t) a =
        ofReal ((1 - r ^ (m + 1)) * (r ^ a) ^ (m + 1)) := by
      unfold geometricProb
      have h1 : exp (-((m + 1 : ℝ) * t)) = r ^ (m + 1) := by
        dsimp [r]; rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hr_le1 : r ^ (m + 1) ≤ 1 := pow_le_one₀ hr0 hr1
      rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pow_nonneg hr0 _),
        ← ENNReal.ofReal_pow (pow_nonneg hr0 _), ← ENNReal.ofReal_mul (by linarith)]
      congr 1; rw [← pow_mul, ← pow_mul, mul_comm (m + 1) a]
    have h1r_nn : 0 ≤ 1 - r ^ (m + 1) := by linarith [pow_le_one₀ hr0 hr1 (n := m + 1)]
    rw [hgeom_eq, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hra_pos : 0 < r ^ a := pow_pos (exp_pos _) a
    set y : ℝ := x / r ^ a
    have hy0 : 0 ≤ y := by positivity
    have hy_exp : exp (-β * (c - (p : ℝ) ^ (m + 1) * (a : ℝ) + 2 * (p : ℝ) ^ m)) = y := by
      dsimp [y, x, r, t]
      rw [← exp_nat_mul, ← exp_sub]
      congr 1; ring
    rw [hy_exp]
    have hstep := poly_gumbel_step_upper hy0 hr0 hr1 hm
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hra_pos.le (m + 1))
    have hlhs : (r ^ a) ^ (m + 1) * ((1 - r ^ (m + 1)) * (max 0 (1 - y)) ^ m) =
        (1 - r ^ (m + 1)) * (r ^ a) ^ (m + 1) * (max 0 (1 - y)) ^ m := by ring
    have hrhs : (r ^ a) ^ (m + 1) * ((max 0 (1 - r * y)) ^ (m + 1) - (max 0 (r - r * y)) ^ (m + 1)) =
        h a - h (a + 1) := by
      dsimp [h]
      rw [mul_sub, ← mul_pow, ← mul_pow]
      have h1 : r ^ a * max 0 (1 - r * y) = max 0 (r ^ a - r * x) := by
        rw [mul_max_of_nonneg _ _ hra_pos.le, mul_zero, mul_sub, mul_one]
        congr 2; dsimp [y]; field_simp [hra_pos.ne']
      have h2 : r ^ a * max 0 (r - r * y) = max 0 (r ^ (a + 1) - r * x) := by
        rw [mul_max_of_nonneg _ _ hra_pos.le, mul_zero, mul_sub, ← pow_succ]
        congr 2; dsimp [y]; field_simp [hra_pos.ne']
      rw [h1, h2]
    linarith

/-- Complement identity: `P_β(U_m < c) + P_β(U_m ≥ c) = 1`. -/
theorem gibbsMean_lt_add_ge {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
      gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) = 1 := by
  rw [← gibbsMean_add]
  have heq : (fun n : ℕ ↦ (if (n : ℝ) < c then (1 : ℝ≥0∞) else 0) +
      (if c ≤ (n : ℝ) then 1 else 0)) = fun _ ↦ 1 := by
    ext n; by_cases h : (n : ℝ) < c
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  rw [heq, gibbsMean_const hβ]

/-- **Exact Discrete Gumbel Upper Tail Bound:**
For `p ≥ 1`, `m ≥ 1`, `β > 0`, and `c ≥ 0`:
`P_β(U_m ≥ c) ≤ 1 - (1 - exp (-β * c))^m`. -/
theorem gibbsMean_tail_le_one_sub_pow {p : ℕ} [NeZero p] {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c) :
    gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) ≤
      ofReal (1 - (1 - exp (-β * c)) ^ m) := by
  have hx1 : exp (-β * c) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ 1 - exp (-β * c) := by linarith
  have hpow1 : (1 - exp (-β * c)) ^ m ≤ 1 := pow_le_one₀ h1 (by linarith [exp_nonneg (-β * c)])
  have hlt := gibbsMean_lt_ge_pow (p := p) hm hβ c
  rw [max_eq_right h1] at hlt
  have hcomp := gibbsMean_lt_add_ge (p := p) (m := m) hβ c
  have hsum : ofReal ((1 - exp (-β * c)) ^ m) + ofReal (1 - (1 - exp (-β * c)) ^ m) = 1 := by
    rw [← ENNReal.ofReal_add (pow_nonneg h1 m) (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hle : ofReal ((1 - exp (-β * c)) ^ m) +
      gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) ≤
      ofReal ((1 - exp (-β * c)) ^ m) + ofReal (1 - (1 - exp (-β * c)) ^ m) :=
    calc ofReal ((1 - exp (-β * c)) ^ m) +
          gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0)
        ≤ gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := add_le_add_left hlt _
      _ = 1 := hcomp
      _ = ofReal ((1 - exp (-β * c)) ^ m) + ofReal (1 - (1 - exp (-β * c)) ^ m) := hsum.symm
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hle

/-- **Exact Discrete Gumbel Lower Tail Bound:**
For `p ≥ 2`, `m ≥ 1`, `β > 0`, and `0 ≤ c + 2 * p^m`:
`1 - (1 - exp (-β * (c + 2 * p^m)))^m ≤ P_β(U_m ≥ c)`. -/
theorem gibbsMean_tail_ge_one_sub_pow {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c + 2 * (p : ℝ) ^ m) :
    ofReal (1 - (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) ≤
      gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := by
  have hx1 : exp (-β * (c + 2 * (p : ℝ) ^ m)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ 1 - exp (-β * (c + 2 * (p : ℝ) ^ m)) := by linarith
  have hpow1 : (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m ≤ 1 :=
    pow_le_one₀ h1 (by linarith [exp_nonneg (-β * (c + 2 * (p : ℝ) ^ m))])
  have hlt := gibbsMean_lt_le_pow (p := p) hp hm hβ c
  rw [max_eq_right h1] at hlt
  have hcomp := gibbsMean_lt_add_ge (p := p) (m := m) hβ c
  have hsum : ofReal ((1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) +
      ofReal (1 - (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) = 1 := by
    rw [← ENNReal.ofReal_add (pow_nonneg h1 m) (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hle : gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
      ofReal (1 - (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) ≤
      gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
      gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) :=
    calc gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          ofReal (1 - (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m)
        ≤ ofReal ((1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) +
          ofReal (1 - (1 - exp (-β * (c + 2 * (p : ℝ) ^ m))) ^ m) := add_le_add_left hlt _
      _ = 1 := hsum
      _ = gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) +
          gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := hcomp.symm
  exact ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt) hle

/-! ### Section 3: Exact Higher-Weight Mean, Harmonic Lower Bound, and Tail-Expectation Bounds -/

/-- Expected higher weight `E[U_m]` under the Gibbs law. -/
def meanHigherWeight (p m : ℕ) (β : ℝ) : ℝ≥0∞ :=
  gibbsMean p m β (fun n ↦ (n : ℝ≥0∞))

/-- Expected upper excess `E[(U_m - L)_+]` under the Gibbs law. -/
def meanExcess (p m : ℕ) (β : ℝ) (L : ℕ) : ℝ≥0∞ :=
  gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞))

/-- Exact zero-subtraction balance identity:
`E[(L - U_m)_+] + E[U_m] = L + E[(U_m - L)_+]`. -/
theorem meanDeficit_add_meanHigherWeight {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (L : ℕ) :
    meanDeficit p m β L + meanHigherWeight p m β = (L : ℝ≥0∞) + meanExcess p m β L := by
  unfold meanDeficit meanHigherWeight meanExcess
  rw [← gibbsMean_add, ← gibbsMean_const (p := p) (m := m) hβ (L : ℝ≥0∞), ← gibbsMean_add]
  congr 1; ext n
  exact_mod_cast (show (L - n : ℕ) + n = L + (n - L : ℕ) by omega)

/-- The `m`-th harmonic number `H_m = ∑_{k=1}^m 1 / k` as a real number. -/
def harmonicReal (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)

/-- Exact closed form for `E[U_m]`:
`E[U_m] = ∑_{k=1}^m p^k / (exp (k β p^k) - 1)`. -/
theorem meanHigherWeight_eq_sum {p : ℕ} [NeZero p] (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    meanHigherWeight p m β =
      ofReal (∑ k ∈ Finset.range m,
        (p : ℝ) ^ (k + 1) / (exp (((k + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (k + 1)) - 1)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast NeZero.pos p
  induction m with
  | zero => simp [meanHigherWeight, gibbsMean_zero]
  | succ m ih =>
    unfold meanHigherWeight at ih ⊢
    rw [gibbsMean_succ, Finset.sum_range_succ]
    have hstep : ∀ a : ℕ,
        gibbsMean p m β (fun n ↦ ((n + p ^ (m + 1) * a : ℕ) : ℝ≥0∞)) =
          gibbsMean p m β (fun n ↦ (n : ℝ≥0∞)) + ((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞) := by
      intro a
      have heq : (fun n : ℕ ↦ ((n + p ^ (m + 1) * a : ℕ) : ℝ≥0∞)) =
          (fun n : ℕ ↦ (n : ℝ≥0∞) + ((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞)) := by
        ext n; push_cast; rfl
      rw [heq, gibbsMean_add, gibbsMean_const hβ]
    simp_rw [hstep, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right]
    set t : ℝ := ((m + 1 : ℕ) : ℝ) * (β * (p : ℝ) ^ (m + 1))
    have ht : 0 < t := by positivity
    have hprob1 : ∑' a : ℕ, geometricProb t a = 1 := by
      simpa using tsum_ite_geometricProb_eq ht 0
    have hgeom_sum : ∑' a : ℕ, geometricProb t a * (((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞)) =
        ofReal ((p : ℝ) ^ (m + 1) / (exp (((m + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (m + 1)) - 1)) := by
      have hre : (fun a : ℕ ↦ geometricProb t a * (((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞))) =
          (fun a : ℕ ↦ ((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (geometricProb t a * (a : ℝ≥0∞))) := by
        ext a; ring
      rw [hre, ENNReal.tsum_mul_left, tsum_geometricProb_mul_nat ht]
      have hnat : ((p ^ (m + 1) : ℕ) : ℝ≥0∞) = ofReal ((p : ℝ) ^ (m + 1)) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [hnat, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [t]; rw [mul_one_div, mul_assoc]
    have hrew_t : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [show ((m : ℝ) + 1) * (β * (p : ℝ) ^ (m + 1)) = t by dsimp [t]; rw [hrew_t]]
    rw [hprob1, one_mul, ih, hgeom_sum]
    rw [← ENNReal.ofReal_add]
    · apply Finset.sum_nonneg; intro k _
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (k + 1) := by positivity
      have hexp : 0 < exp (((k + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (k + 1)) - 1 := by
        linarith [add_one_lt_exp hpos.ne']
      positivity
    · have hpos : 0 < ((m + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (m + 1) := by positivity
      have hexp : 0 < exp (((m + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (m + 1)) - 1 := by
        linarith [add_one_lt_exp hpos.ne']
      positivity

/-- Sum of powers `∑_{k=1}^m p^k ≤ 2 * p^m` for `p ≥ 2`. -/
theorem sum_pow_le_two_mul_pow {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ k ∈ Finset.range m, (p : ℝ) ^ (k + 1) ≤ 2 * (p : ℝ) ^ m := by
  have hp' : (2 : ℝ) ≤ p := mod_cast hp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpm : 0 ≤ (p : ℝ) ^ m := by positivity
    nlinarith

/-- Universal lower bound on `E[U_m]`:
`H_m / β - p^m ≤ E[U_m]` for all `p ≥ 2`, `m : ℕ`, `β > 0`. -/
theorem meanHigherWeight_ge {p : ℕ} [NeZero p] (hp : 2 ≤ p) (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    ofReal (harmonicReal m / β - (p : ℝ) ^ m) ≤ meanHigherWeight p m β := by
  rw [meanHigherWeight_eq_sum m hβ]
  apply ENNReal.ofReal_le_ofReal
  have hp_pos : (0 : ℝ) < p := mod_cast (show 0 < p by omega)
  have hterm : ∀ k ∈ Finset.range m,
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) / β - (p : ℝ) ^ (k + 1) / 2 ≤
        (p : ℝ) ^ (k + 1) / (exp (((k + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (k + 1)) - 1) := by
    intro k _
    set t : ℝ := ((k + 1 : ℕ) : ℝ) * β * (p : ℝ) ^ (k + 1)
    have ht : 0 < t := by positivity
    have h1 := inv_sub_half_le_inv_exp_sub_one ht
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p : ℝ) ^ (k + 1) by positivity)
    have hlhs : (p : ℝ) ^ (k + 1) * (1 / t - 1 / 2) =
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) / β - (p : ℝ) ^ (k + 1) / 2 := by
      dsimp [t]; field_simp [hp_pos.ne', hβ.ne']
    have hrhs : (p : ℝ) ^ (k + 1) * (1 / (exp t - 1)) = (p : ℝ) ^ (k + 1) / (exp t - 1) := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
  have hpow := sum_pow_le_two_mul_pow hp m
  unfold harmonicReal
  linarith

/-- Trapezoid inequality for `log(1 + t)`: for `t ≥ 0`,
`log (1 + t) ≤ (t / 2) * (1 + 1 / (1 + t))`. -/
theorem log_one_add_le_trapezoid {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t / 2 * (1 + 1 / (1 + t)) := by
  let g : ℝ → ℝ := fun x ↦ x / 2 * (1 + 1 / (1 + x)) - Real.log (1 + x)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + 1 / (1 + x)) (-1 / (1 + x) ^ 2) x := by
      have hi : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-1 / (1 + x) ^ 2) x :=
        ((hasDerivAt_id' x).const_add (1 : ℝ)).inv h1x.ne'
      simpa [one_div] using hi.const_add (1 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x.ne'
    convert (h1.mul h2).sub h3 using 1
    field_simp [h1x.ne']; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x (interior_subset hx)).deriv]
      positivity
  have h0 : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, zero_div, zero_mul, add_zero, Real.log_one, sub_self] at h0
  linarith

/-- Monotonicity of `H_m - log m - 1 / (2 m)` for `m ≥ 1`. -/
theorem harmonicReal_sub_log_sub_inv_mono {k : ℕ} (hk : 1 ≤ k) :
    harmonicReal k - Real.log k - 1 / (2 * (k : ℝ)) ≤
      harmonicReal (k + 1) - Real.log ((k + 1 : ℕ) : ℝ) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (1 + 1 / (k : ℝ)) := by
    rw [← Real.log_div (by push_cast; linarith) hk_pos.ne']
    congr 1; push_cast; field_simp [hk_pos.ne']
  have htrap := log_one_add_le_trapezoid (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
  have hsimp : (1 / (k : ℝ)) / 2 * (1 + 1 / (1 + 1 / (k : ℝ))) =
      1 / (2 * (k : ℝ)) + 1 / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk_pos.ne', hk1_pos.ne']
  rw [hsimp] at htrap
  have hharm : harmonicReal (k + 1) = harmonicReal k + 1 / ((k + 1 : ℕ) : ℝ) := by
    unfold harmonicReal; rw [Finset.sum_range_succ]
  rw [hharm]
  push_cast at hlog ⊢
  have hdiff : 1 / ((k : ℝ) + 1) + 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) =
      1 / (2 * (k : ℝ)) + 1 / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk_pos.ne', hk1_pos.ne']; ring
  linarith

/-- Fast block-grouped lower bound `H_64 ≥ 474389086 / 100000000`. -/
theorem harmonicReal_64_ge : (474389086 / 100000000 : ℝ) ≤ harmonicReal 64 := by
  have hblk (a : ℕ) :
      ∑ k ∈ Finset.range 8, (1 : ℝ) / (((a + k) + 1 : ℕ) : ℝ) =
        1 / ((a + 1 : ℕ) : ℝ) + 1 / ((a + 2 : ℕ) : ℝ) + 1 / ((a + 3 : ℕ) : ℝ) +
        1 / ((a + 4 : ℕ) : ℝ) + 1 / ((a + 5 : ℕ) : ℝ) + 1 / ((a + 6 : ℕ) : ℝ) +
        1 / ((a + 7 : ℕ) : ℝ) + 1 / ((a + 8 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hsplit : harmonicReal 64 =
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((0 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((8 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((16 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((24 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((32 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((40 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((48 + k) + 1 : ℕ) : ℝ)) +
      (∑ k ∈ Finset.range 8, (1 : ℝ) / (((56 + k) + 1 : ℕ) : ℝ)) := by
    unfold harmonicReal
    have hstep (n : ℕ) : ∑ k ∈ Finset.range (n + 8), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.range 8, (1 : ℝ) / (((n + k) + 1 : ℕ) : ℝ) := Finset.sum_range_add _ n 8
    rw [show (64 : ℕ) = 56 + 8 by rfl, hstep 56,
        show (56 : ℕ) = 48 + 8 by rfl, hstep 48,
        show (48 : ℕ) = 40 + 8 by rfl, hstep 40,
        show (40 : ℕ) = 32 + 8 by rfl, hstep 32,
        show (32 : ℕ) = 24 + 8 by rfl, hstep 24,
        show (24 : ℕ) = 16 + 8 by rfl, hstep 16,
        show (16 : ℕ) = 8 + 8 by rfl, hstep 8]
    simp only [zero_add]
  rw [hsplit, hblk 0, hblk 8, hblk 16, hblk 24, hblk 32, hblk 40, hblk 48, hblk 56]
  have b0 : (271785714 / 100000000 : ℝ) ≤
      1 / ((0 + 1 : ℕ) : ℝ) + 1 / ((0 + 2 : ℕ) : ℝ) + 1 / ((0 + 3 : ℕ) : ℝ) +
      1 / ((0 + 4 : ℕ) : ℝ) + 1 / ((0 + 5 : ℕ) : ℝ) + 1 / ((0 + 6 : ℕ) : ℝ) +
      1 / ((0 + 7 : ℕ) : ℝ) + 1 / ((0 + 8 : ℕ) : ℝ) := by norm_num
  have b1 : (66287185 / 100000000 : ℝ) ≤
      1 / ((8 + 1 : ℕ) : ℝ) + 1 / ((8 + 2 : ℕ) : ℝ) + 1 / ((8 + 3 : ℕ) : ℝ) +
      1 / ((8 + 4 : ℕ) : ℝ) + 1 / ((8 + 5 : ℕ) : ℝ) + 1 / ((8 + 6 : ℕ) : ℝ) +
      1 / ((8 + 7 : ℕ) : ℝ) + 1 / ((8 + 8 : ℕ) : ℝ) := by norm_num
  have b2 : (39522918 / 100000000 : ℝ) ≤
      1 / ((16 + 1 : ℕ) : ℝ) + 1 / ((16 + 2 : ℕ) : ℝ) + 1 / ((16 + 3 : ℕ) : ℝ) +
      1 / ((16 + 4 : ℕ) : ℝ) + 1 / ((16 + 5 : ℕ) : ℝ) + 1 / ((16 + 6 : ℕ) : ℝ) +
      1 / ((16 + 7 : ℕ) : ℝ) + 1 / ((16 + 8 : ℕ) : ℝ) := by norm_num
  have b3 : (28253701 / 100000000 : ℝ) ≤
      1 / ((24 + 1 : ℕ) : ℝ) + 1 / ((24 + 2 : ℕ) : ℝ) + 1 / ((24 + 3 : ℕ) : ℝ) +
      1 / ((24 + 4 : ℕ) : ℝ) + 1 / ((24 + 5 : ℕ) : ℝ) + 1 / ((24 + 6 : ℕ) : ℝ) +
      1 / ((24 + 7 : ℕ) : ℝ) + 1 / ((24 + 8 : ℕ) : ℝ) := by norm_num
  have b4 : (22004784 / 100000000 : ℝ) ≤
      1 / ((32 + 1 : ℕ) : ℝ) + 1 / ((32 + 2 : ℕ) : ℝ) + 1 / ((32 + 3 : ℕ) : ℝ) +
      1 / ((32 + 4 : ℕ) : ℝ) + 1 / ((32 + 5 : ℕ) : ℝ) + 1 / ((32 + 6 : ℕ) : ℝ) +
      1 / ((32 + 7 : ℕ) : ℝ) + 1 / ((32 + 8 : ℕ) : ℝ) := by norm_num
  have b5 : (18025413 / 100000000 : ℝ) ≤
      1 / ((40 + 1 : ℕ) : ℝ) + 1 / ((40 + 2 : ℕ) : ℝ) + 1 / ((40 + 3 : ℕ) : ℝ) +
      1 / ((40 + 4 : ℕ) : ℝ) + 1 / ((40 + 5 : ℕ) : ℝ) + 1 / ((40 + 6 : ℕ) : ℝ) +
      1 / ((40 + 7 : ℕ) : ℝ) + 1 / ((40 + 8 : ℕ) : ℝ) := by norm_num
  have b6 : (15267217 / 100000000 : ℝ) ≤
      1 / ((48 + 1 : ℕ) : ℝ) + 1 / ((48 + 2 : ℕ) : ℝ) + 1 / ((48 + 3 : ℕ) : ℝ) +
      1 / ((48 + 4 : ℕ) : ℝ) + 1 / ((48 + 5 : ℕ) : ℝ) + 1 / ((48 + 6 : ℕ) : ℝ) +
      1 / ((48 + 7 : ℕ) : ℝ) + 1 / ((48 + 8 : ℕ) : ℝ) := by norm_num
  have b7 : (13242154 / 100000000 : ℝ) ≤
      1 / ((56 + 1 : ℕ) : ℝ) + 1 / ((56 + 2 : ℕ) : ℝ) + 1 / ((56 + 3 : ℕ) : ℝ) +
      1 / ((56 + 4 : ℕ) : ℝ) + 1 / ((56 + 5 : ℕ) : ℝ) + 1 / ((56 + 6 : ℕ) : ℝ) +
      1 / ((56 + 7 : ℕ) : ℝ) + 1 / ((56 + 8 : ℕ) : ℝ) := by norm_num
  linarith

/-- Explicit lower bound `H_m - log m ≥ 577195 / 1000000` for all `m ≥ 64`. -/
theorem harmonicReal_sub_log_ge_64 {m : ℕ} (hm : 64 ≤ m) :
    (577195 / 1000000 : ℝ) ≤ harmonicReal m - Real.log m := by
  have hstep : ∀ n : ℕ, 64 ≤ n →
      harmonicReal 64 - Real.log 64 - 1 / (2 * (64 : ℝ)) ≤
        harmonicReal n - Real.log n - 1 / (2 * (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (harmonicReal_sub_log_sub_inv_mono (by omega))
  have hm_pos : (0 : ℝ) < m := mod_cast (show 0 < m by omega)
  have h1 := hstep m hm
  have h64_val : (474389086 / 100000000 : ℝ) ≤ harmonicReal 64 := harmonicReal_64_ge
  have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hln2 : Real.log 2 < 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hbase : (577195 / 1000000 : ℝ) ≤ harmonicReal 64 - Real.log 64 - 1 / (2 * (64 : ℝ)) := by
    rw [hlog64]; linarith
  have hinv_pos : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  linarith

/-- Layer-cake identity for `meanExcess`:
`E[(U_m - L)_+] = ∑_{k=0}^∞ P_β(U_m ≥ L + k + 1)`. -/
theorem meanExcess_eq_tsum_tail {p m : ℕ} (β : ℝ) (L : ℕ) :
    meanExcess p m β L =
      ∑' k : ℕ, gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) then 1 else 0) := by
  unfold meanExcess gibbsMean
  have hrew : ∀ α : Fin m → ℕ,
      gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β α *
        ((higherWeight p α - L : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β α *
        (if ((L + k + 1 : ℕ) : ℝ) ≤ (higherWeight p α : ℝ) then 1 else 0) := by
    intro α
    rw [natCast_eq_tsum_ite (higherWeight p α - L), ← ENNReal.tsum_mul_left]
    congr 1; ext k
    have hiff : k + 1 ≤ higherWeight p α - L ↔ ((L + k + 1 : ℕ) : ℝ) ≤ (higherWeight p α : ℝ) := by
      rw [Nat.cast_le]; omega
    simp [hiff]
  simp_rw [hrew]
  exact tsum_comm

/-- Exact 3-term cubic upper bound on `E[(U_m - L)_+]` for `m ≥ 64`, `0 < β ≤ 1`,
`q = m * exp (-β * L) ≤ 1`:
`E[(U_m - L)_+] ≤ (q - (63/64) * (1 - β) * q^2 / 4 + q^3 / 18) / β`. -/
theorem meanExcess_le_cubic {p : ℕ} [NeZero p] {m : ℕ} (hm : 64 ≤ m) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (L : ℕ) :
    let q : ℝ := (m : ℝ) * exp (-β * (L : ℝ))
    meanExcess p m β L ≤
      ofReal ((q - (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 + q ^ 3 / 18) / β) := by
  intro q
  rw [meanExcess_eq_tsum_tail]
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := mod_cast (show 0 < m by omega)
  have h63 : (63 / 64 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (mod_cast hm)
    linarith
  have hterm : ∀ k : ℕ,
      gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) then 1 else 0) ≤
        ofReal ((m : ℝ) * exp (-β * ((L + k + 1 : ℕ) : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)) +
          (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ))) := by
    intro k
    refine (gibbsMean_tail_le_one_sub_pow (p := p) hm1 hβ (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    set x : ℝ := exp (-β * ((L + k + 1 : ℕ) : ℝ))
    have hx0 : 0 ≤ x := exp_nonneg _
    have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (L + k + 1)])
    have hcub := one_sub_pow_ge_cubic hx1 m
    have hx2 : x ^ 2 = exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)) := by
      dsimp [x]; rw [sq, ← exp_add]; congr 1; ring
    have hx3 : x ^ 3 = exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ)) := by
      dsimp [x]; rw [pow_succ, sq, ← exp_add, ← exp_add]; congr 1; ring
    have hm3 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) ^ 3 := by
      have hm2 : (2 : ℝ) ≤ m := mod_cast (show 2 ≤ m by omega)
      nlinarith
    have h3le : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (m : ℝ) ^ 3 / 6 * x ^ 3 := by
      gcongr
    rw [← hx2, ← hx3]
    linarith
  -- Sum the 3 geometric series in ℝ via HasSum.
  have hge1 : HasSum (fun k : ℕ ↦ (m : ℝ) * exp (-β * ((L + k + 1 : ℕ) : ℝ)))
      (q / (exp β - 1)) := by
    have hlt : exp (-β) < 1 := by simpa [exp_lt_one_iff] using hβ
    have h1 : HasSum (fun k : ℕ ↦ exp (-β) * exp (-β) ^ k) (exp (-β) * (1 - exp (-β))⁻¹) :=
      (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
    have h2 := h1.mul_left ((m : ℝ) * exp (-β * (L : ℝ)))
    convert h2 using 1
    · ext k; rw [mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 2; push_cast; ring
    · dsimp [q]
      have hne1 : exp β - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp hβ.ne'])
      have hne2 : 1 - exp (-β) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [exp_neg]; field_simp [hne1, hne2]
  have hge2 : HasSum (fun k : ℕ ↦ (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)))
      ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)) / (exp (2 * β) - 1)) := by
    have h2β : 0 < 2 * β := by positivity
    have hlt : exp (-(2 * β)) < 1 := by simpa [exp_lt_one_iff] using h2β
    have h1 : HasSum (fun k : ℕ ↦ exp (-(2 * β)) * exp (-(2 * β)) ^ k)
        (exp (-(2 * β)) * (1 - exp (-(2 * β)))⁻¹) :=
      (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
    have h2 := h1.mul_left ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)))
    convert h2 using 1
    · ext k; rw [mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 2; push_cast; ring
    · have hne1 : exp (2 * β) - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp h2β.ne'])
      have hne2 : 1 - exp (-(2 * β)) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [exp_neg]; field_simp [hne1, hne2]
  have hge3 : HasSum (fun k : ℕ ↦ (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ)))
      (q ^ 3 / 6 / (exp (3 * β) - 1)) := by
    have h3β : 0 < 3 * β := by positivity
    have hlt : exp (-(3 * β)) < 1 := by simpa [exp_lt_one_iff] using h3β
    have h1 : HasSum (fun k : ℕ ↦ exp (-(3 * β)) * exp (-(3 * β)) ^ k)
        (exp (-(3 * β)) * (1 - exp (-(3 * β)))⁻¹) :=
      (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
    have h2 := h1.mul_left ((m : ℝ) ^ 3 / 6 * exp (-(3 * β) * (L : ℝ)))
    convert h2 using 1
    · ext k; rw [mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 2; push_cast; ring
    · dsimp [q]
      have hne1 : exp (3 * β) - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp h3β.ne'])
      have hne2 : 1 - exp (-(3 * β)) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hq3 : ((m : ℝ) * exp (-β * (L : ℝ))) ^ 3 = (m : ℝ) ^ 3 * exp (-(3 * β) * (L : ℝ)) := by
        rw [mul_pow, ← exp_nat_mul]; congr 2; ring
      rw [hq3, exp_neg]; field_simp [hne1, hne2]
  have hsum_all := (hge1.sub hge2).add hge3
  have hterm_nn : ∀ k : ℕ,
      0 ≤ (m : ℝ) * exp (-β * ((L + k + 1 : ℕ) : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)) +
        (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ)) := by
    intro k
    set x : ℝ := exp (-β * ((L + k + 1 : ℕ) : ℝ))
    have hx0 : 0 ≤ x := exp_nonneg _
    have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (L + k + 1)])
    have hcub := one_sub_pow_ge_cubic hx1 m
    have hpow1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hx2 : x ^ 2 = exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)) := by
      dsimp [x]; rw [sq, ← exp_add]; congr 1; ring
    have hx3 : x ^ 3 = exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ)) := by
      dsimp [x]; rw [pow_succ, sq, ← exp_add, ← exp_add]; congr 1; ring
    have hm3 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) ^ 3 := by
      have hm2 : (2 : ℝ) ≤ m := mod_cast (show 2 ≤ m by omega)
      nlinarith
    have h3le : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (m : ℝ) ^ 3 / 6 * x ^ 3 := by
      gcongr
    rw [← hx2, ← hx3]; linarith
  calc ∑' k : ℕ, gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) then 1 else 0)
      ≤ ∑' k : ℕ, ofReal ((m : ℝ) * exp (-β * ((L + k + 1 : ℕ) : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((L + k + 1 : ℕ) : ℝ)) +
          (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((L + k + 1 : ℕ) : ℝ))) := tsum_le_tsum hterm
    _ = ofReal (q / (exp β - 1) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)) / (exp (2 * β) - 1) +
          q ^ 3 / 6 / (exp (3 * β) - 1)) := hsum_all.tsum_ofReal_eq hterm_nn
    _ ≤ ofReal ((q - (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 + q ^ 3 / 18) / β) := by
        apply ENNReal.ofReal_le_ofReal
        have hq0 : 0 ≤ q := by positivity
        have hb1 : q / (exp β - 1) ≤ q / β := by
          rw [div_eq_mul_one_div q, div_eq_mul_one_div q]
          exact mul_le_mul_of_nonneg_left (inv_exp_sub_one_le hβ) hq0
        have hb3 : q ^ 3 / 6 / (exp (3 * β) - 1) ≤ q ^ 3 / 18 / β := by
          have h1 := inv_exp_sub_one_le (show 0 < 3 * β by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q ^ 3 / 6 by positivity)
          linarith [show q ^ 3 / 6 * (1 / (exp (3 * β) - 1)) = q ^ 3 / 6 / (exp (3 * β) - 1) by ring,
            show q ^ 3 / 6 * (1 / (3 * β)) = q ^ 3 / 18 / β by ring]
        have hb2 : (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 / β ≤
            (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)) / (exp (2 * β) - 1) := by
          have hq2 : q ^ 2 = (m : ℝ) ^ 2 * exp (-(2 * β) * (L : ℝ)) := by
            dsimp [q]; rw [mul_pow, ← exp_nat_mul]; congr 2; ring
          have hmfac : (63 / 64 : ℝ) * q ^ 2 / 2 ≤
              (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)) := by
            rw [hq2]
            have h1 : (63 / 64 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
              have : (64 : ℝ) ≤ m := mod_cast hm; nlinarith
            have he0 : 0 ≤ exp (-(2 * β) * (L : ℝ)) := exp_nonneg _
            nlinarith
          have hinv2 : (1 - β) / (2 * β) ≤ 1 / (exp (2 * β) - 1) := by
            have := inv_sub_half_le_inv_exp_sub_one (show 0 < 2 * β by positivity)
            have heq : 1 / (2 * β) - 1 / 2 = (1 - β) / (2 * β) := by field_simp [hβ.ne']
            linarith
          have h1b0 : 0 ≤ (1 - β) / (2 * β) := div_nonneg (by linarith) (by positivity)
          calc (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 / β
              = ((63 / 64 : ℝ) * q ^ 2 / 2) * ((1 - β) / (2 * β)) := by ring
            _ ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ))) * (1 / (exp (2 * β) - 1)) :=
                mul_le_mul hmfac hinv2 h1b0 (by
                  have : (1 : ℝ) ≤ m := mod_cast hm1; positivity)
            _ = (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (L : ℝ)) / (exp (2 * β) - 1) := by ring
        have hrhs : (q - (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 + q ^ 3 / 18) / β =
            q / β - (63 / 64 : ℝ) * (1 - β) * q ^ 2 / 4 / β + q ^ 3 / 18 / β := by ring
        linarith

/-- Quadratic lower bound on `P_β(U_m ≥ c)`:
for `p ≥ 2`, `m ≥ 1`, `β > 0`, `0 ≤ c + 2 p^m`, with `q = m * exp (-β * (c + 2 p^m))`:
`q - q^2 / 2 ≤ P_β(U_m ≥ c)`. -/
theorem gibbsMean_tail_ge_quad {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c + 2 * (p : ℝ) ^ m) :
    let q : ℝ := (m : ℝ) * exp (-β * (c + 2 * (p : ℝ) ^ m))
    ofReal (q - q ^ 2 / 2) ≤ gibbsMean p m β (fun n ↦ if c ≤ (n : ℝ) then 1 else 0) := by
  intro q
  refine le_trans ?_ (gibbsMean_tail_ge_one_sub_pow (p := p) hp hm hβ hc)
  apply ENNReal.ofReal_le_ofReal
  set x : ℝ := exp (-β * (c + 2 * (p : ℝ) ^ m))
  have hx0 : 0 ≤ x := exp_nonneg _
  have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hquad := one_sub_pow_le_quad hx0 hx1 m
  have hq2 : (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 ≤ q ^ 2 / 2 := by
    have : q ^ 2 = (m : ℝ) ^ 2 * x ^ 2 := by dsimp [q]; rw [mul_pow]
    rw [this]; nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) m]
  linarith

/-- Quadratic lower bound on `E[(U_m - L)_+]` for `p ≥ 2`, `m ≥ 1`, `β > 0`, `L : ℕ`,
with `q = m * exp (-β * (L + 2 p^m))`:
`q * (1 / β - 1 / 2) - q^2 / (4 β) ≤ E[(U_m - L)_+]`. -/
theorem meanExcess_ge_quad {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : 0 < β) (L : ℕ) :
    let q : ℝ := (m : ℝ) * exp (-β * ((L : ℝ) + 2 * (p : ℝ) ^ m))
    ofReal (q * (1 / β - 1 / 2) - q ^ 2 / (4 * β)) ≤ meanExcess p m β L := by
  intro q
  rw [meanExcess_eq_tsum_tail]
  set s : ℝ := (L : ℝ) + 2 * (p : ℝ) ^ m
  have hs0 : 0 ≤ s := by positivity
  -- Use q_k = m * exp(-β*(s + k + 1)); bound sum of ofReal (q_k - q_k^2/2).
  have hterm : ∀ k : ℕ,
      ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
        q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) ≤
      gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) then 1 else 0) := by
    intro k
    have hq_k : (m : ℝ) * exp (-β * (((L + k + 1 : ℕ) : ℝ) + 2 * (p : ℝ) ^ m)) =
        q * exp (-β * ((k + 1 : ℕ) : ℝ)) := by
      dsimp [q]; rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
    have hq_k2 : (q * exp (-β * ((k + 1 : ℕ) : ℝ))) ^ 2 / 2 =
        q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ)) := by
      rw [mul_pow, ← exp_nat_mul]; ring_nf
    rw [← hq_k2, ← hq_k]
    exact gibbsMean_tail_ge_quad (p := p) hp hm hβ (by positivity)
  have hge1 : HasSum (fun k : ℕ ↦ q * exp (-β * ((k + 1 : ℕ) : ℝ))) (q / (exp β - 1)) := by
    have hlt : exp (-β) < 1 := by simpa [exp_lt_one_iff] using hβ
    have h1 : HasSum (fun k : ℕ ↦ exp (-β) * exp (-β) ^ k) (exp (-β) * (1 - exp (-β))⁻¹) :=
      (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
    convert h1.mul_left q using 1
    · ext k; rw [← exp_nat_mul, ← exp_add]; congr 2; push_cast; ring
    · have hne1 : exp β - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp hβ.ne'])
      have hne2 : 1 - exp (-β) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [exp_neg]; field_simp [hne1, hne2]
  have hge2 : HasSum (fun k : ℕ ↦ q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ)))
      (q ^ 2 / 2 / (exp (2 * β) - 1)) := by
    have h2β : 0 < 2 * β := by positivity
    have hlt : exp (-(2 * β)) < 1 := by simpa [exp_lt_one_iff] using h2β
    have h1 : HasSum (fun k : ℕ ↦ exp (-(2 * β)) * exp (-(2 * β)) ^ k)
        (exp (-(2 * β)) * (1 - exp (-(2 * β)))⁻¹) :=
      (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
    convert h1.mul_left (q ^ 2 / 2) using 1
    · ext k; rw [← exp_nat_mul, ← exp_add]; congr 2; push_cast; ring
    · have hne1 : exp (2 * β) - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp h2β.ne'])
      have hne2 : 1 - exp (-(2 * β)) ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [exp_neg]; field_simp [hne1, hne2]
  have hsum_ge : ofReal (q / (exp β - 1) - q ^ 2 / 2 / (exp (2 * β) - 1)) ≤
      ∑' k : ℕ, ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
        q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) := by
    have h1 := hge1.tsum_ofReal_eq (fun _ ↦ by positivity)
    have h2 := hge2.tsum_ofReal_eq (fun _ ↦ by positivity)
    have hadd_le : ∀ k : ℕ,
        ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ))) ≤
          ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
            q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) +
          ofReal (q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) := by
      intro k
      calc ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)))
          = ofReal ((q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
              q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) +
              q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) := by congr 1; ring
        _ ≤ ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
              q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) +
            ofReal (q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) := ENNReal.ofReal_add_le
    have htsum_add : ofReal (q / (exp β - 1)) ≤
        (∑' k : ℕ, ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
          q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ)))) +
        ofReal (q ^ 2 / 2 / (exp (2 * β) - 1)) := by
      rw [← h1, ← h2, ← tsum_add]
      exact tsum_le_tsum hadd_le
    by_cases hnn : 0 ≤ q / (exp β - 1) - q ^ 2 / 2 / (exp (2 * β) - 1)
    · refine ENNReal.le_of_add_le_add_right (a := ofReal (q ^ 2 / 2 / (exp (2 * β) - 1)))
          ENNReal.ofReal_ne_top ?_
      have hsub_eq : ofReal (q / (exp β - 1) - q ^ 2 / 2 / (exp (2 * β) - 1)) +
          ofReal (q ^ 2 / 2 / (exp (2 * β) - 1)) = ofReal (q / (exp β - 1)) := by
        rw [← ENNReal.ofReal_add hnn (by
          have hpos : 0 < 2 * β := by positivity
          have : 0 < exp (2 * β) - 1 := by linarith [add_one_lt_exp hpos.ne']
          positivity), sub_add_cancel]
      exact hsub_eq.le.trans htsum_add
    · push Not at hnn
      rw [ENNReal.ofReal_eq_zero.mpr hnn.le]
      exact zero_le
  calc ofReal (q * (1 / β - 1 / 2) - q ^ 2 / (4 * β))
      ≤ ofReal (q / (exp β - 1) - q ^ 2 / 2 / (exp (2 * β) - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : q * (1 / β - 1 / 2) ≤ q / (exp β - 1) := by
          rw [div_eq_mul_one_div q]
          exact mul_le_mul_of_nonneg_left (inv_sub_half_le_inv_exp_sub_one hβ) (by positivity)
        have h2 : q ^ 2 / 2 / (exp (2 * β) - 1) ≤ q ^ 2 / (4 * β) := by
          have := mul_le_mul_of_nonneg_left (inv_exp_sub_one_le (show 0 < 2 * β by positivity))
            (show 0 ≤ q ^ 2 / 2 by positivity)
          linarith [show q ^ 2 / 2 * (1 / (exp (2 * β) - 1)) = q ^ 2 / 2 / (exp (2 * β) - 1) by ring,
            show q ^ 2 / 2 * (1 / (2 * β)) = q ^ 2 / (4 * β) by ring]
        linarith
    _ ≤ ∑' k : ℕ, ofReal (q * exp (-β * ((k + 1 : ℕ) : ℝ)) -
          q ^ 2 / 2 * exp (-(2 * β) * ((k + 1 : ℕ) : ℝ))) := hsum_ge
    _ ≤ ∑' k : ℕ, gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) then 1 else 0) :=
        tsum_le_tsum hterm

/-- Monotonicity-based lower bound on `P_β(U_m < c)`:
for `m ≥ 2`, `β > 0`, `q = m * exp (-β * c) ≤ 2`:
`(1 - q / 2)^2 ≤ P_β(U_m < c)`. -/
theorem gibbsMean_lt_ge_pow2 {p : ℕ} [NeZero p] {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β)
    (c : ℝ) (hq2 : (m : ℝ) * exp (-β * c) ≤ 2) :
    ofReal ((1 - (m : ℝ) * exp (-β * c) / 2) ^ 2) ≤
      gibbsMean p m β (fun n ↦ if (n : ℝ) < c then 1 else 0) := by
  refine le_trans ?_ (gibbsMean_lt_ge_pow (p := p) (by omega) hβ c)
  apply ENNReal.ofReal_le_ofReal
  set q : ℝ := (m : ℝ) * exp (-β * c)
  have hm_pos : (0 : ℝ) < m := mod_cast (show 0 < m by omega)
  have hq0 : 0 ≤ q := by positivity
  have hqm : q ≤ m := hq2.trans (mod_cast hm)
  have h1qm : 0 ≤ 1 - exp (-β * c) := by
    have : exp (-β * c) = q / (m : ℝ) := by dsimp [q]; field_simp [hm_pos.ne']
    rw [this, sub_nonneg, div_le_one hm_pos]; exact hqm
  rw [max_eq_right h1qm]
  have hq_div : exp (-β * c) = q / (m : ℝ) := by dsimp [q]; field_simp [hm_pos.ne']
  rw [hq_div]
  simpa using one_sub_div_pow_le_of_le hq0 (k := 2) (m := m) (by omega) hm (by simpa using hq2)

/-! ### Section 4: Two-Variable Homogeneous Projective `P(X, Y)` Engine -/

/-- Two-variable independent Gibbs expectation `E_{U₀, U₁}[f U₀ U₁]`. -/
def gibbsMean₂ (p m : ℕ) (β : ℝ) (f : ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  gibbsMean p m β fun u₀ ↦ gibbsMean p m β fun u₁ ↦ f u₀ u₁

theorem gibbsMean₂_mono {p m : ℕ} {β : ℝ} {f g : ℕ → ℕ → ℝ≥0∞}
    (hle : ∀ u₀ u₁, f u₀ u₁ ≤ g u₀ u₁) :
    gibbsMean₂ p m β f ≤ gibbsMean₂ p m β g :=
  gibbsMean_mono fun u₀ ↦ gibbsMean_mono fun u₁ ↦ hle u₀ u₁

theorem gibbsMean₂_add {p m : ℕ} {β : ℝ} (f g : ℕ → ℕ → ℝ≥0∞) :
    gibbsMean₂ p m β (fun u₀ u₁ ↦ f u₀ u₁ + g u₀ u₁) =
      gibbsMean₂ p m β f + gibbsMean₂ p m β g := by
  unfold gibbsMean₂
  simp_rw [gibbsMean_add]

theorem gibbsMean₂_const {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (c : ℝ≥0∞) :
    gibbsMean₂ p m β (fun _ _ ↦ c) = c := by
  unfold gibbsMean₂
  simp_rw [gibbsMean_const hβ]

theorem gibbsMean₂_fst {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (f : ℕ → ℝ≥0∞) :
    gibbsMean₂ p m β (fun u₀ _ ↦ f u₀) = gibbsMean p m β f := by
  unfold gibbsMean₂
  simp only [gibbsMean_const hβ]

theorem gibbsMean₂_snd {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (g : ℕ → ℝ≥0∞) :
    gibbsMean₂ p m β (fun _ u₁ ↦ g u₁) = gibbsMean p m β g :=
  gibbsMean_const hβ _

theorem gibbsMean₂_mul_sep {p m : ℕ} {β : ℝ} (f g : ℕ → ℝ≥0∞) :
    gibbsMean₂ p m β (fun u₀ u₁ ↦ f u₀ * g u₁) =
      gibbsMean p m β f * gibbsMean p m β g := by
  unfold gibbsMean₂
  simp_rw [gibbsMean_const_mul]
  rw [mul_comm, ← gibbsMean_const_mul]
  congr 1; ext u₀; rw [mul_comm]

theorem gibbsMean₂_finset_sum {p m : ℕ} {β : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℕ → ℝ≥0∞) :
    gibbsMean₂ p m β (fun u₀ u₁ ↦ ∑ k ∈ s, f k u₀ u₁) =
      ∑ k ∈ s, gibbsMean₂ p m β (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [gibbsMean₂, gibbsMean]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [gibbsMean₂_add, ih]

/-- Expected cardinality of a coupled 2-variable set of Witt monomials in `Fin 2`. -/
theorem expectedCard_proj_eq {p m : ℕ} [NeZero p] (β : ℝ) (R : ℕ → ℕ → ℕ → ℕ → Prop) :
    expectedCard (levelWeight p (m + 1)) β
        {a : WittIndex (Fin 2) (m + 1) →₀ ℕ |
          R (a ⟨0, 0⟩) (multidegree p a 0) (a ⟨1, 0⟩) (multidegree p a 1)} =
      gibbsMean₂ p m β fun u₀ u₁ ↦
        {(c₀, c₁) : ℕ × ℕ | R c₀ (c₀ + u₀) c₁ (c₁ + u₁)}.encard := by
  classical
  obtain ⟨E, E_zero, E_succ⟩ :
      ∃ E : (Fin 2 → ℕ × (Fin m → ℕ)) ≃ (WittIndex (Fin 2) (m + 1) →₀ ℕ),
        (∀ x l, E x ⟨l, 0⟩ = (x l).1) ∧ ∀ x l (j : Fin m), E x ⟨l, j.succ⟩ = (x l).2 j :=
    ⟨(Equiv.piCongrRight fun _ ↦ Fin.consEquiv _).trans
      ((Equiv.piCurry fun _ _ ↦ ℕ).symm.trans Finsupp.equivFunOnFinite.symm),
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have degree_eq (x l) : multidegree p (E x) l = (x l).1 + higherWeight p (x l).2 := by
    simp [multidegree_apply, Fin.sum_univ_succ, E_zero, E_succ, higherWeight, mul_comm]
  let prob (a : WittIndex (Fin 2) (m + 1) →₀ ℕ) := gibbsProb (levelWeight p (m + 1)) β a
  let law := gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β
  have prob_eq (x) : prob (E x) = law (x 0).2 * law (x 1).2 := by
    simp [prob, law, gibbsProb, Finset.prod_filter, Fintype.prod_sigma, Fin.prod_univ_succ,
      levelWeight, E_succ, NeZero.ne p]
  let e2 : (ℕ × (Fin m → ℕ)) × (ℕ × (Fin m → ℕ)) ≃ (Fin 2 → ℕ × (Fin m → ℕ)) :=
    { toFun := fun ⟨y₀, y₁⟩ ↦ ![y₀, y₁]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by funext i; fin_cases i <;> rfl }
  let e3 : ((Fin m → ℕ) × (Fin m → ℕ)) × (ℕ × ℕ) ≃
      (ℕ × (Fin m → ℕ)) × (ℕ × (Fin m → ℕ)) :=
    { toFun := fun ⟨⟨α₀, α₁⟩, ⟨c₀, c₁⟩⟩ ↦ ⟨⟨c₀, α₀⟩, ⟨c₁, α₁⟩⟩
      invFun := fun ⟨⟨c₀, α₀⟩, ⟨c₁, α₁⟩⟩ ↦ ⟨⟨α₀, α₁⟩, ⟨c₀, c₁⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  calc expectedCard (levelWeight (ι := Fin 2) p (m + 1)) β
        {a | R (a ⟨0, 0⟩) (multidegree p a 0) (a ⟨1, 0⟩) (multidegree p a 1)}
      = ∑' x : Fin 2 → ℕ × (Fin m → ℕ),
          if R (x 0).1 ((x 0).1 + higherWeight p (x 0).2)
              (x 1).1 ((x 1).1 + higherWeight p (x 1).2)
          then law (x 0).2 * law (x 1).2 else 0 := by
        rw [expectedCard, tsum_subtype _ prob, ← E.tsum_eq]
        simp [Set.indicator, E_zero, prob_eq, degree_eq]
    _ = ∑' y : ((Fin m → ℕ) × (Fin m → ℕ)) × (ℕ × ℕ),
          if R y.2.1 (y.2.1 + higherWeight p y.1.1)
              y.2.2 (y.2.2 + higherWeight p y.1.2)
          then law y.1.1 * law y.1.2 else 0 := by
        rw [← (e3.trans e2).tsum_eq]
        rfl
    _ = ∑' α : (Fin m → ℕ) × (Fin m → ℕ),
          ∑' c : ℕ × ℕ,
            if R c.1 (c.1 + higherWeight p α.1) c.2 (c.2 + higherWeight p α.2)
            then law α.1 * law α.2 else 0 := tsum_prod'
    _ = ∑' α : (Fin m → ℕ) × (Fin m → ℕ),
          (law α.1 * law α.2) *
            {(c₀, c₁) : ℕ × ℕ |
              R c₀ (c₀ + higherWeight p α.1) c₁ (c₁ + higherWeight p α.2)}.encard := by
        congr 1; ext α
        exact tsum_ite_eq_mul_encard
          (fun c : ℕ × ℕ ↦ R c.1 (c.1 + higherWeight p α.1) c.2 (c.2 + higherWeight p α.2))
          (law α.1 * law α.2)
    _ = gibbsMean₂ p m β fun u₀ u₁ ↦
          {(c₀, c₁) : ℕ × ℕ | R c₀ (c₀ + u₀) c₁ (c₁ + u₁)}.encard := by
        unfold gibbsMean₂ gibbsMean
        rw [tsum_prod']
        congr 1; ext α₀
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext α₁; ring

/-- Zero-subtraction pointwise lower bound for the 2-variable trim excess `(A + B - Δ)_+`. -/
theorem pointwise_trim_excess_ge (A B Δ N : ℕ) (u : ℕ → ℕ) (hu0 : u 0 = 0)
    (humono : ∀ k < N, u k ≤ u (k + 1)) (huN : u N ≤ Δ) :
    (A - Δ) + (B - Δ) +
      ∑ k ∈ Finset.range N, (if u (k + 1) ≤ A ∧ Δ - u k ≤ B then u (k + 1) - u k else 0) ≤
      A + B - Δ := by
  have hsum : ∀ n ≤ N,
      ∑ k ∈ Finset.range n, (if u (k + 1) ≤ A ∧ Δ - u k ≤ B then u (k + 1) - u k else 0) ≤
        min A (u n) - (Δ - B) := by
    intro n hn
    induction n with
    | zero => simp [hu0]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := humono k (by omega)
      have ih' := ih (by omega)
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        omega
      · omega
  have hN := hsum N le_rfl
  omega

/-- Zero-subtraction pointwise lower bound for `min A B`. -/
theorem pointwise_min_save_ge (A B N : ℕ) (s : ℕ → ℕ) (hs0 : s 0 = 0)
    (hsmono : ∀ k < N, s k ≤ s (k + 1)) :
    ∑ k ∈ Finset.range N, (if s (k + 1) ≤ A ∧ s (k + 1) ≤ B then s (k + 1) - s k else 0) ≤
      min A B := by
  have hsum : ∀ n ≤ N,
      ∑ k ∈ Finset.range n, (if s (k + 1) ≤ A ∧ s (k + 1) ≤ B then s (k + 1) - s k else 0) ≤
        min (min A B) (s n) := by
    intro n hn
    induction n with
    | zero => simp [hs0]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := hsmono k (by omega)
      have ih' := ih (by omega)
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        omega
      · omega
  exact (hsum N le_rfl).trans (min_le_left _ _)

/-- The trimmed homogeneous unknown set `S_trim = {d₀ + d₁ = M ∧ L ≤ d₀ ∧ L ≤ d₁}`. -/
def projTrimSet (p m L M : ℕ) : Set (WittIndex (Fin 2) (m + 1) →₀ ℕ) :=
  {a | multidegree p a 0 + multidegree p a 1 = M ∧ L ≤ multidegree p a 0 ∧ L ≤ multidegree p a 1}

/-- The middle-puncture low-weight forbidden set `{d₀ + d₁ = M ∧ d₀ < L}`. -/
def projLowSet (p m L M : ℕ) : Set (WittIndex (Fin 2) (m + 1) →₀ ℕ) :=
  {a | multidegree p a 0 + multidegree p a 1 = M ∧ multidegree p a 0 < L}

/-- Exact lower bound on `expectedCard (projTrimSet p m L M)` in zero-subtraction form:
`(M - 2L) + E[((U₀ - L) + (U₁ - L) - (M - 2L))_+] ≤ expectedCard (projTrimSet) + 2 E[(U - L)_+]`. -/
theorem expectedCard_projTrimSet_ge {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) (L M : ℕ) :
    ((M - 2 * L : ℕ) : ℝ≥0∞) +
      gibbsMean₂ p m β (fun u₀ u₁ ↦ ((((u₀ - L) + (u₁ - L)) - (M - 2 * L) : ℕ) : ℝ≥0∞)) ≤
      expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L M) +
        2 * meanExcess p m β L := by
  have hcard : expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L M) =
      gibbsMean₂ p m β fun u₀ u₁ ↦
        {(c₀, c₁) : ℕ × ℕ | (c₀ + u₀) + (c₁ + u₁) = M ∧ L ≤ c₀ + u₀ ∧ L ≤ c₁ + u₁}.encard :=
    expectedCard_proj_eq β (fun _ d₀ _ d₁ ↦ d₀ + d₁ = M ∧ L ≤ d₀ ∧ L ≤ d₁)
  rw [hcard]
  have h2ex : 2 * meanExcess p m β L =
      gibbsMean₂ p m β (fun u₀ u₁ ↦ ((u₀ - L : ℕ) : ℝ≥0∞) + ((u₁ - L : ℕ) : ℝ≥0∞)) := by
    rw [gibbsMean₂_add, gibbsMean₂_fst hβ, gibbsMean₂_snd hβ, two_mul]; rfl
  rw [h2ex, ← gibbsMean₂_add, ← gibbsMean₂_const (p := p) (m := m) hβ ((M - 2 * L : ℕ) : ℝ≥0∞),
    ← gibbsMean₂_add]
  apply gibbsMean₂_mono; intro u₀ u₁
  have hcnt : ((M - 2 * L - ((u₀ - L) + (u₁ - L)) : ℕ) : ℝ≥0∞) ≤
      {(c₀, c₁) : ℕ × ℕ | (c₀ + u₀) + (c₁ + u₁) = M ∧ L ≤ c₀ + u₀ ∧ L ≤ c₁ + u₁}.encard := by
    let S : Set (ℕ × ℕ) :=
      {(c₀, c₁) : ℕ × ℕ | (c₀ + u₀) + (c₁ + u₁) = M ∧ L ≤ c₀ + u₀ ∧ L ≤ c₁ + u₁}
    let f : ℕ → ℕ × ℕ := fun k ↦ (max L u₀ + k - u₀, M - (max L u₀ + k) - u₁)
    have hfin : (((Finset.range (M - 2 * L - ((u₀ - L) + (u₁ - L)))).image f : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) ⊆ S := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      change ((max L u₀ + k - u₀) + u₀) + ((M - (max L u₀ + k) - u₁) + u₁) = M ∧
        L ≤ (max L u₀ + k - u₀) + u₀ ∧ L ≤ (M - (max L u₀ + k) - u₁) + u₁
      omega
    have hinj : Set.InjOn f ↑(Finset.range (M - 2 * L - ((u₀ - L) + (u₁ - L)))) := by
      intro a _ b _ hab
      have h1 : max L u₀ + a - u₀ = max L u₀ + b - u₀ := congrArg Prod.fst hab
      omega
    have hle : (((Finset.range (M - 2 * L - ((u₀ - L) + (u₁ - L)))).image f : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)).encard ≤ S.encard := Set.encard_le_encard hfin
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj, Finset.card_range] at hle
    exact mod_cast hle
  have hcast : ((M - 2 * L : ℕ) : ℝ≥0∞) + ((((u₀ - L) + (u₁ - L)) - (M - 2 * L) : ℕ) : ℝ≥0∞) =
      ((M - 2 * L - ((u₀ - L) + (u₁ - L)) : ℕ) : ℝ≥0∞) +
        (((u₀ - L : ℕ) : ℝ≥0∞) + ((u₁ - L : ℕ) : ℝ≥0∞)) := by
    exact_mod_cast (by omega : (M - 2 * L) + (((u₀ - L) + (u₁ - L)) - (M - 2 * L)) =
      (M - 2 * L - ((u₀ - L) + (u₁ - L))) + ((u₀ - L) + (u₁ - L)))
  rw [hcast]
  gcongr

/-- Exact upper bound on `expectedCard (projLowSet p m L M)` in zero-subtraction form:
`expectedCard (projLowSet) + E[min (L - U₀) (U₁ - (M + 1 - L))] ≤ E[(L - U₀)_+]`. -/
theorem expectedCard_projLowSet_add_le {p m : ℕ} [NeZero p] {β : ℝ} (hβ : 0 < β) {L M : ℕ}
    (hLM : L ≤ M + 1) :
    expectedCard (levelWeight p (m + 1)) β (projLowSet p m L M) +
      gibbsMean₂ p m β (fun u₀ u₁ ↦ ((min (L - u₀) (u₁ - (M + 1 - L)) : ℕ) : ℝ≥0∞)) ≤
      meanDeficit p m β L := by
  have hcard : expectedCard (levelWeight p (m + 1)) β (projLowSet p m L M) =
      gibbsMean₂ p m β fun u₀ u₁ ↦
        {(c₀, c₁) : ℕ × ℕ | (c₀ + u₀) + (c₁ + u₁) = M ∧ c₀ + u₀ < L}.encard :=
    expectedCard_proj_eq β (fun _ d₀ _ d₁ ↦ d₀ + d₁ = M ∧ d₀ < L)
  rw [hcard, ← gibbsMean₂_add]
  unfold meanDeficit
  rw [← gibbsMean₂_fst (p := p) (m := m) hβ (fun u₀ ↦ ((L - u₀ : ℕ) : ℝ≥0∞))]
  apply gibbsMean₂_mono; intro u₀ u₁
  let S : Set (ℕ × ℕ) := {(c₀, c₁) : ℕ × ℕ | (c₀ + u₀) + (c₁ + u₁) = M ∧ c₀ + u₀ < L}
  have hsub : S ⊆ ((Finset.range (min (L - u₀) (M + 1 - u₁ - u₀))).image
      (fun c₀ ↦ (c₀, M - (c₀ + u₀) - u₁)) : Set (ℕ × ℕ)) := by
    rintro ⟨c₀, c₁⟩ ⟨hsum, hlt⟩
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨c₀, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]; omega
    · exact Prod.ext rfl (by omega)
  have hcnt : S.encard ≤ ((min (L - u₀) (M + 1 - u₁ - u₀) : ℕ) : ℝ≥0∞) := by
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((Finset.range (min (L - u₀) (M + 1 - u₁ - u₀))).image
        (fun c₀ ↦ (c₀, M - (c₀ + u₀) - u₁))).card ≤ min (L - u₀) (M + 1 - u₁ - u₀) :=
      (Finset.card_image_le).trans (by rw [Finset.card_range])
    exact_mod_cast h1.trans (Nat.cast_le.mpr h2)
  calc S.encard + ((min (L - u₀) (u₁ - (M + 1 - L)) : ℕ) : ℝ≥0∞)
      ≤ ((min (L - u₀) (M + 1 - u₁ - u₀) : ℕ) : ℝ≥0∞) +
          ((min (L - u₀) (u₁ - (M + 1 - L)) : ℕ) : ℝ≥0∞) := by gcongr
    _ ≤ ((L - u₀ : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (show min (L - u₀) (M + 1 - u₁ - u₀) +
          min (L - u₀) (u₁ - (M + 1 - L)) ≤ L - u₀ by omega)

/-- The three projective puncture coordinate maps on `(X, Y)`:
`0 ↦ (X, Y)`, `1 ↦ (Y - X, Y)` (shear), `2 ↦ (Y, X)` (swap). -/
def projMap (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] :
    Fin 3 → Fin 2 → MvPolynomial (Fin 2) (WittVector p K)
  | 0 => ![X 0, X 1]
  | 1 => ![X 1 - X 0, X 1]
  | 2 => ![X 1, X 0]

/-- The corresponding algebra endomorphism of `JetRing K (Fin 2) (m + 1)`. -/
def projTransform (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] {m : ℕ} (c : Fin 3) :
    JetRing K (Fin 2) (m + 1) →ₐ[K] JetRing K (Fin 2) (m + 1) :=
  pullback (m + 1) (projMap p K c)

theorem projTransform_mem_levelWeight {p m : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (c : Fin 3) (s : ℕ) :
    Set.MapsTo (projTransform p K (m := m) c).toLinearMap
      (weightLE K (levelWeight (ι := Fin 2) p (m + 1)) s)
      (weightLE K (levelWeight (ι := Fin 2) p (m + 1)) s) :=
  fun _ hP ↦ pullback_mem_weightLE_levelWeight _ hP

/-- Every projective map preserves total weight `M` and maps `projTrimSet L M` into `{d₀ + d₁ = M ∧ L ≤ d₁}`. -/
theorem projTransform_support_spec {p m L M : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (c : Fin 3) {P : JetRing K (Fin 2) (m + 1)} (hP : P ∈ restrictSupport K (projTrimSet p m L M))
    {α} (hα : α ∈ (projTransform p K c P).support) :
    multidegree p α 0 + multidegree p α 1 = M ∧ L ≤ multidegree p α 1 ∧
      (c ≠ 1 → L ≤ multidegree p α 0) := by
  have hP_mem : ∀ γ ∈ P.support, multidegree p γ 0 + multidegree p γ 1 = M ∧
      L ≤ multidegree p γ 0 ∧ L ≤ multidegree p γ 1 := fun γ hγ ↦ hP hγ
  -- Total weight `ω₁ = fun _ ↦ 1`:
  let ω₁ : Fin 2 → ℕ := fun _ ↦ 1
  have htot_eq (γ : WittIndex (Fin 2) (m + 1) →₀ ℕ) :
      γ.weight (coordWeight p (m + 1) ω₁) = multidegree p γ 0 + multidegree p γ 1 := by
    rw [← weight_multidegree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [ω₁, Fin.sum_univ_two]
  have hP_le : P ∈ weightLE K (coordWeight p (m + 1) ω₁) M :=
    mem_weightLE.2 fun γ hγ ↦ by rw [htot_eq]; exact (hP_mem γ hγ).1.le
  have hP_ge : P ∈ weightGE K (coordWeight p (m + 1) ω₁) M :=
    mem_weightGE.2 fun γ hγ ↦ by rw [htot_eq]; exact (hP_mem γ hγ).1.ge
  have hmap_le : ∀ i : Fin 2, projMap p K c i ∈ weightLE (WittVector p K) ω₁ 1 := by
    intro i
    fin_cases c <;> fin_cases i <;> dsimp [projMap]
    · exact X_mem_weightLE (w := ω₁) 0
    · exact X_mem_weightLE (w := ω₁) 1
    · exact sub_mem (X_mem_weightLE (w := ω₁) 1) (X_mem_weightLE (w := ω₁) 0)
    · exact X_mem_weightLE (w := ω₁) 1
    · exact X_mem_weightLE (w := ω₁) 1
    · exact X_mem_weightLE (w := ω₁) 0
  have hmap_ge : ∀ i : Fin 2, projMap p K c i ∈ weightGE (WittVector p K) ω₁ 1 := by
    intro i
    fin_cases c <;> fin_cases i <;> dsimp [projMap]
    · exact X_mem_weightGE (w := ω₁) 0
    · exact X_mem_weightGE (w := ω₁) 1
    · exact sub_mem (X_mem_weightGE (w := ω₁) 1) (X_mem_weightGE (w := ω₁) 0)
    · exact X_mem_weightGE (w := ω₁) 1
    · exact X_mem_weightGE (w := ω₁) 1
    · exact X_mem_weightGE (w := ω₁) 0
  have htot_α : multidegree p α 0 + multidegree p α 1 = M := le_antisymm
    (by rw [← htot_eq]; exact mem_weightLE.1 (pullback_mem_weightLE hmap_le hP_le) α hα)
    (by rw [← htot_eq]; exact mem_weightGE.1 (pullback_mem_weightGE hmap_ge hP_ge) α hα)
  let ωY : Fin 2 → ℕ := fun i ↦ if i = 1 then 1 else 0
  let ωX : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  have hY_eq (γ : WittIndex (Fin 2) (m + 1) →₀ ℕ) :
      γ.weight (coordWeight p (m + 1) ωY) = multidegree p γ 1 := by
    rw [← weight_multidegree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [ωY]
  have hX_eq (γ : WittIndex (Fin 2) (m + 1) →₀ ℕ) :
      γ.weight (coordWeight p (m + 1) ωX) = multidegree p γ 0 := by
    rw [← weight_multidegree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [ωX]
  have hP_geY : P ∈ weightGE K (coordWeight p (m + 1) ωY) L :=
    mem_weightGE.2 fun γ hγ ↦ by rw [hY_eq]; exact (hP_mem γ hγ).2.2
  have hP_geX : P ∈ weightGE K (coordWeight p (m + 1) ωX) L :=
    mem_weightGE.2 fun γ hγ ↦ by rw [hX_eq]; exact (hP_mem γ hγ).2.1
  have hge1 : L ≤ multidegree p α 1 := by
    rw [← hY_eq]
    fin_cases c
    · refine mem_weightGE.1 (pullback_mem_weightGE (ω := ωY) (ω' := ωY) (fun i ↦ ?_) hP_geY) α hα
      fin_cases i <;> dsimp [projMap]
      · exact mem_weightGE.2 fun _ _ ↦ Nat.zero_le _
      · exact X_mem_weightGE (w := ωY) 1
    · refine mem_weightGE.1 (pullback_mem_weightGE (ω := ωY) (ω' := ωY) (fun i ↦ ?_) hP_geY) α hα
      fin_cases i <;> dsimp [projMap]
      · exact mem_weightGE.2 fun _ _ ↦ Nat.zero_le _
      · exact X_mem_weightGE (w := ωY) 1
    · refine mem_weightGE.1 (pullback_mem_weightGE (ω := ωY) (ω' := ωX) (fun i ↦ ?_) hP_geX) α hα
      fin_cases i <;> dsimp [projMap]
      · exact X_mem_weightGE (w := ωY) 1
      · exact mem_weightGE.2 fun _ _ ↦ Nat.zero_le _
  refine ⟨htot_α, hge1, fun hne ↦ ?_⟩
  rw [← hX_eq]
  fin_cases c
  · refine mem_weightGE.1 (pullback_mem_weightGE (ω := ωX) (ω' := ωX) (fun i ↦ ?_) hP_geX) α hα
    fin_cases i <;> dsimp [projMap]
    · exact X_mem_weightGE (w := ωX) 0
    · exact mem_weightGE.2 fun _ _ ↦ Nat.zero_le _
  · exact absurd rfl hne
  · refine mem_weightGE.1 (pullback_mem_weightGE (ω := ωX) (ω' := ωY) (fun i ↦ ?_) hP_geY) α hα
    fin_cases i <;> dsimp [projMap]
    · exact mem_weightGE.2 fun _ _ ↦ Nat.zero_le _
    · exact X_mem_weightGE (w := ωX) 0

/-- **Free `k = 1` pole lemma:** Every jet polynomial `F` has pole order `≤ 0` along
`(X, Y) = (u w₁, w₂)`. -/
theorem hasPoleOrderLE_proj_one {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (F : JetRing K (Fin 2) (m + 1)) :
    HasPoleOrderLE p 0 ![(1 : ℤ), 0] F := by
  refine ⟨scalePullback p ![1, 0] F, fun S _ _ _ u w ↦ ?_⟩
  simp only [zpow_zero, Units.val_one, map_one, one_mul, scalePullback, eval_pullback]
  refine congrArg (fun f ↦ eval K (m + 1) f F) ?_
  funext l
  fin_cases l <;> simp [valueAt]

/-- **Upgraded pole-cost lemma with exact discrete Gumbel upper tail AND second-coordinate
retention:** For `ι = Fin 2`, `p ≥ 2`, `m ≥ 1`, `d : Fin 2 →₀ ℕ`, forbidding higher weight `> c`
in vector `0` among monomials of multidegree `d` costs at most
`P_β(U_m ≥ c) * P_β(U_m < d 1 + 1)`. -/
theorem costLE_higherWeight_le_proj {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) (d : Fin 2 →₀ ℕ) {c : ℕ} :
    CostLE (levelWeight p (m + 1)) β
      (fun F : JetRing K (Fin 2) (m + 1) ↦
        ∀ α ∈ F.support, multidegree p α = d → multidegree p α 0 ≤ α ⟨0, 0⟩ + c)
      (ofReal (1 - (1 - exp (-β * (c : ℝ))) ^ m) *
        ofReal ((max 0 (1 - exp (-β * ((d 1 : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m)) := by
  let Bad (l : Fin 2) (h total : ℕ) := total = d l ∧ (l = 0 → h + c < total)
  let forbidden :=
    {α : WittIndex (Fin 2) (m + 1) →₀ ℕ | ∀ l, Bad l (α ⟨l, 0⟩) (multidegree p α l)}
  have mem_iff (α) : α ∈ forbidden ↔ multidegree p α = d ∧ α ⟨0, 0⟩ + c < multidegree p α 0 := by
    simp [forbidden, Bad, forall_and, Finsupp.ext_iff]
  refine (costLE_notMem forbidden).mono (by simp [mem_iff]) ?_
  have count0 (g : ℕ) :
      ({h | Bad 0 h (h + g)}.encard : ℝ≥0∞) ≤ if (c : ℝ) ≤ (g : ℝ) then 1 else 0 := by
    split_ifs with hc
    · exact mod_cast Set.encard_le_one_iff.2 (by intro a b ha hb; dsimp [Bad] at ha hb; omega)
    · have hemp : {h | Bad 0 h (h + g)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Bad]
        intro ⟨_, hlt⟩
        have hlt0 := hlt trivial
        have hlt' : c < g := by omega
        exact hc (mod_cast hlt'.le)
      simp [hemp]
  have count1 (g : ℕ) :
      ({h | Bad 1 h (h + g)}.encard : ℝ≥0∞) ≤ if (g : ℝ) < (d 1 : ℝ) + 1 then 1 else 0 := by
    split_ifs with hd
    · exact mod_cast Set.encard_le_one_iff.2 (by intro a b ha hb; dsimp [Bad] at ha hb; omega)
    · have hemp : {h | Bad 1 h (h + g)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Bad]
        intro ⟨heq, _⟩
        have hlt' : g < d 1 + 1 := by omega
        exact hd (by exact_mod_cast hlt')
      simp [hemp]
  calc expectedCard (levelWeight p (m + 1)) β forbidden
      = ∏ l : Fin 2, gibbsMean p m β fun g ↦ ({h | Bad l h (h + g)}.encard : ℝ≥0∞) :=
        expectedCard_forall Bad
    _ = (gibbsMean p m β fun g ↦ ({h | Bad 0 h (h + g)}.encard : ℝ≥0∞)) *
        (gibbsMean p m β fun g ↦ ({h | Bad 1 h (h + g)}.encard : ℝ≥0∞)) := Fin.prod_univ_two _
    _ ≤ (gibbsMean p m β fun g ↦ if (c : ℝ) ≤ (g : ℝ) then 1 else 0) *
        (gibbsMean p m β fun g ↦ if (g : ℝ) < (d 1 : ℝ) + 1 then 1 else 0) :=
        mul_le_mul' (gibbsMean_mono count0) (gibbsMean_mono count1)
    _ ≤ ofReal (1 - (1 - exp (-β * (c : ℝ))) ^ m) *
        ofReal ((max 0 (1 - exp (-β * ((d 1 : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m) :=
        mul_le_mul' (gibbsMean_tail_le_one_sub_pow hm hβ (Nat.cast_nonneg c))
          (gibbsMean_lt_le_pow (Fact.out : p.Prime).two_le hm hβ _)

/-- **Upgraded pole-cost lemma for a multihomogeneous projective component** along
`(X, Y) = (u^k w₁, w₂)` (`2 ≤ k < p`) with pole order `D - D * k` and second-coordinate retention
`d 1 ≤ maxY`. -/
theorem costLE_hasPoleOrderLE_proj {p m D maxY : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k < p)
    (d : Fin 2 →₀ ℕ) (hd0 : D * p ^ m ≤ d 0) (hd1 : d 1 ≤ maxY) :
    CostLE (levelWeight p (m + 1)) β
      (fun F : JetRing K (Fin 2) (m + 1) ↦
        F.IsWeightedHomogeneous (coordWeight p (m + 1) (Finsupp.single · 1)) d →
          HasPoleOrderLE p ((D : ℤ) - (D : ℤ) * (k : ℤ)) ![(k : ℤ), 0] F)
      (ofReal (1 - (1 - exp (-β * ((D * p ^ m + (d 0 - D * p ^ m) * k : ℕ) : ℝ))) ^ m) *
        ofReal ((max 0 (1 - exp (-β * ((maxY : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m)) := by
  let e : Fin 2 → ℤ := ![(k : ℤ), 0]
  let n : Fin 2 → ℕ := ![p ^ m + k, p ^ m]
  have hn : ∀ l : Fin 2, (n l : ℤ) = p ^ m + e l := by
    intro l; fin_cases l <;> simp [n, e]
  have he : ∀ l : Fin 2, (e l).natAbs < p := by
    intro l; fin_cases l <;> simp [e, hkp, (Fact.out : p.Prime).pos]
  have hne : e 0 ≠ 0 := by simp [e]; omega
  let d_slice : Fin 2 →₀ ℕ := d.weight (sliceExponent n 0)
  have hd_slice1 : d_slice 1 = d 1 := by
    dsimp [d_slice]
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
    simp [sliceExponent]
  have hc_eq : (((D : ℤ) - (D : ℤ) * (k : ℤ)) * (p : ℤ) ^ m + d.weight e : ℤ) =
      ((D * p ^ m + (d 0 - D * p ^ m) * k : ℕ) : ℤ) := by
    have hwe : d.weight e = (d 0 : ℤ) * (k : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
      simp [e]
    rw [hwe]
    have hsub : ((d 0 - D * p ^ m : ℕ) : ℤ) = (d 0 : ℤ) - (D * p ^ m : ℕ) :=
      Int.ofNat_sub hd0
    push_cast [hsub]; ring
  have hlevel (s : ℕ) {F : JetRing K (Fin 2) (m + 1)}
      (hF : F ∈ weightLE K (levelWeight (ι := Fin 2) p (m + 1)) s) :
      slicePullback p n 0 F ∈ weightLE K (levelWeight (ι := Fin 2) p (m + 1)) s :=
    pullback_mem_weightLE_levelWeight _ hF
  have hcost := (costLE_higherWeight_le_proj (p := p) (K := K) hm hβ d_slice
    (c := D * p ^ m + (d 0 - D * p ^ m) * k)).comp (Φ := (slicePullback p n 0).toLinearMap) hlevel
  refine hcost.mono (fun F low form ↦ ?_) ?_
  · refine hasPoleOrderLE_of_slicePullback form (by omega) he hne hn (fun α hα ↦ ?_)
    change ((multidegree p α 0 : ℤ)) ≤ (α ⟨0, 0⟩ : ℤ) +
      (((D : ℤ) - (D : ℤ) * (k : ℤ)) * (p : ℤ) ^ m + d.weight e)
    rw [hc_eq]
    have hle := low α hα (multidegree_of_mem_support_slicePullback form hα)
    exact_mod_cast hle
  · rw [hd_slice1]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le_max_left 0
    have hd1' : (d 1 : ℝ) ≤ (maxY : ℝ) := mod_cast hd1
    have hexp : exp (-β * ((maxY : ℝ) + 1 + 2 * (p : ℝ) ^ m)) ≤
        exp (-β * ((d 1 : ℝ) + 1 + 2 * (p : ℝ) ^ m)) :=
      exp_le_exp.mpr (by nlinarith)
    linarith

/-! ### Section 5: Double Pole Sum & Exact Rational `11799/1600` Certificate -/

/-- The logarithmic tail `∑_{j=0}^∞ r^(j+2) / (j+2) = -log (1 - r) - r` for `0 ≤ r < 1`. -/
def logTail2 (r : ℝ) : ℝ := ∑' j : ℕ, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)

theorem summable_logTail2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2))
  have hden : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 2 by omega)
  calc r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) ≤ r ^ (j + 2) / 1 := by gcongr
    _ = r ^ 2 * r ^ j := by rw [div_one, pow_add, mul_comm]

theorem logTail2_ge_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) ≤ logTail2 r :=
  (summable_logTail2 hr0 hr1).sum_le_tsum (Finset.range N) (fun j _ ↦ by positivity)

theorem logTail2_le_sum_add_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    logTail2 r ≤ (∑ j ∈ Finset.range N, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) +
      r ^ (N + 2) / (((N + 2 : ℕ) : ℝ) * (1 - r)) := by
  have hs := summable_logTail2 hr0 hr1
  unfold logTail2
  rw [← hs.sum_add_tsum_nat_add N]
  gcongr
  have hgeom : HasSum (fun j : ℕ ↦ (r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * r ^ j)
      ((r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hterm : ∀ j : ℕ, r ^ (j + N + 2) / ((j + N + 2 : ℕ) : ℝ) ≤
      (r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * r ^ j := by
    intro j
    have hden : ((N + 2 : ℕ) : ℝ) ≤ ((j + N + 2 : ℕ) : ℝ) := mod_cast (show N + 2 ≤ j + N + 2 by omega)
    have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    calc r ^ (j + N + 2) / ((j + N + 2 : ℕ) : ℝ)
        ≤ r ^ (j + N + 2) / ((N + 2 : ℕ) : ℝ) := by gcongr
      _ = (r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * r ^ j := by
          rw [show j + N + 2 = (N + 2) + j by omega, pow_add]; ring
  calc ∑' j : ℕ, r ^ (j + N + 2) / ((j + N + 2 : ℕ) : ℝ)
      ≤ ∑' j : ℕ, (r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * r ^ j :=
        (hs.comp_injective (add_left_injective N)).tsum_le_tsum hterm hgeom.summable
    _ = (r ^ (N + 2) / ((N + 2 : ℕ) : ℝ)) * (1 - r)⁻¹ := hgeom.tsum_eq
    _ = r ^ (N + 2) / (((N + 2 : ℕ) : ℝ) * (1 - r)) := by rw [← div_eq_mul_inv, div_div]

theorem logTail2_mono {r₁ r₂ : ℝ} (hr10 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr21 : r₂ < 1) :
    logTail2 r₁ ≤ logTail2 r₂ := by
  have hr11 : r₁ < 1 := h12.trans_lt hr21
  exact (summable_logTail2 hr10 hr11).tsum_le_tsum
    (fun j ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr10 h12 _) (by positivity))
    (summable_logTail2 (hr10.trans h12) hr21)

/-- Elementary geometric-denominator bounds for `t > 0`:
`1 / t ≤ 1 / (1 - exp (-t)) ≤ 1 / t + 1`. -/
theorem inv_le_inv_one_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    1 / t ≤ 1 / (1 - exp (-t)) := by
  have h1 : 0 < 1 - exp (-t) := sub_pos.mpr (by simpa [exp_lt_one_iff] using ht)
  have h2 : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  exact one_div_le_one_div_of_le h1 h2

theorem inv_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) ≤ 1 / t + 1 := by
  have h1 : 0 < 1 - exp (-t) := sub_pos.mpr (by simpa [exp_lt_one_iff] using ht)
  have h2 : 0 < exp t - 1 := by linarith [add_one_lt_exp ht.ne']
  have heq : 1 / (1 - exp (-t)) = 1 + 1 / (exp t - 1) := by
    rw [exp_neg]; field_simp [h1.ne', h2.ne', (exp_pos t).ne']; ring
  rw [heq]; linarith [inv_exp_sub_one_le ht]

/-- **Inner pole sum over `r ≥ 0` for fixed `k ≥ 2`** using our 3-term cubic bound:
for `m ≥ 64`, `β > 0`, `k ≥ 2`, `D_w, i1_w : ℕ`, with `qD = m * exp (-β * D_w)` and
`z = exp (-β * i1_w)`:
`∑_{r=0}^∞ (1 - (1 - exp(-β(D_w + k(i1_w + r))))^m) ≤ qD z^k (1/(kβ) + 1) - (63/64) qD^2 z^(2k)/(4kβ) + qD^3 z^(3k)/6 * (1/(3kβ) + 1)`. -/
theorem pole_inner_sum_le_cubic {m : ℕ} (hm : 64 ≤ m) {β : ℝ} (hβ : 0 < β)
    {k : ℕ} (hk : 2 ≤ k) (D_w i1_w : ℕ) :
    let qD : ℝ := (m : ℝ) * exp (-β * (D_w : ℝ))
    let z : ℝ := exp (-β * (i1_w : ℝ))
    ∑' r : ℕ, ofReal (1 - (1 - exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ))) ^ m) ≤
      ofReal (qD * z ^ k * (1 / ((k : ℝ) * β) + 1) -
        (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / (4 * (k : ℝ) * β) +
        qD ^ 3 * z ^ (3 * k) / 6 * (1 / (3 * (k : ℝ) * β) + 1)) := by
  intro qD z
  have hk_pos : (0 : ℝ) < k := mod_cast (show 0 < k by omega)
  have hm_pos : (0 : ℝ) < m := mod_cast (show 0 < m by omega)
  have hterm : ∀ r : ℕ,
      ofReal (1 - (1 - exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ))) ^ m) ≤
        ofReal ((m : ℝ) * exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) +
          (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ))) := by
    intro r
    apply ENNReal.ofReal_le_ofReal
    set x : ℝ := exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ))
    have hx0 : 0 ≤ x := exp_nonneg _
    have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ ((D_w + (i1_w + r) * k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
    have hcub := one_sub_pow_ge_cubic hx1 m
    have hx2 : x ^ 2 = exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) := by
      dsimp [x]; rw [sq, ← exp_add]; congr 1; ring
    have hx3 : x ^ 3 = exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) := by
      dsimp [x]; rw [pow_succ, sq, ← exp_add, ← exp_add]; congr 1; ring
    have hm3 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) ^ 3 := by
      have hm2 : (2 : ℝ) ≤ m := mod_cast (show 2 ≤ m by omega)
      nlinarith
    have h3le : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (m : ℝ) ^ 3 / 6 * x ^ 3 := by
      gcongr
    rw [← hx2, ← hx3]; linarith
  have hterm_nn : ∀ r : ℕ,
      0 ≤ (m : ℝ) * exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) -
        (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) +
        (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) := by
    intro r
    set x : ℝ := exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ))
    have hx0 : 0 ≤ x := exp_nonneg _
    have hx1 : x ≤ 1 := exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ ((D_w + (i1_w + r) * k : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
    have hcub := one_sub_pow_ge_cubic hx1 m
    have hpow1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hx2 : x ^ 2 = exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) := by
      dsimp [x]; rw [sq, ← exp_add]; congr 1; ring
    have hx3 : x ^ 3 = exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) := by
      dsimp [x]; rw [pow_succ, sq, ← exp_add, ← exp_add]; congr 1; ring
    have hm3 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ (m : ℝ) ^ 3 := by
      have hm2 : (2 : ℝ) ≤ m := mod_cast (show 2 ≤ m by omega)
      nlinarith
    have h3le : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (m : ℝ) ^ 3 / 6 * x ^ 3 := by
      gcongr
    rw [← hx2, ← hx3]; linarith
  have hs1 : HasSum (fun r : ℕ ↦ (m : ℝ) * exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ)))
      (qD * z ^ k / (1 - exp (-((k : ℝ) * β)))) := by
    have hkβ : 0 < (k : ℝ) * β := by positivity
    have hlt : exp (-((k : ℝ) * β)) < 1 := by simpa [exp_lt_one_iff] using hkβ
    have h1 := (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left (qD * z ^ k)
    convert h1 using 1
    · ext r; dsimp [qD, z]
      rw [mul_assoc, mul_assoc, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
      congr 2; push_cast; ring
    · rw [div_eq_mul_inv]
  have hs2 : HasSum (fun r : ℕ ↦ (m : ℝ) * ((m : ℝ) - 1) / 2 *
        exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)))
      ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k) /
        (1 - exp (-(2 * (k : ℝ) * β)))) := by
    have hkβ : 0 < 2 * (k : ℝ) * β := by positivity
    have hlt : exp (-(2 * (k : ℝ) * β)) < 1 := by simpa [exp_lt_one_iff] using hkβ
    have h1 := (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left
      ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k))
    convert h1 using 1
    · ext r; dsimp [z]
      rw [mul_assoc, mul_assoc, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
      congr 2; push_cast; ring
    · rw [div_eq_mul_inv]
  have hs3 : HasSum (fun r : ℕ ↦ (m : ℝ) ^ 3 / 6 *
        exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)))
      (qD ^ 3 * z ^ (3 * k) / 6 / (1 - exp (-(3 * (k : ℝ) * β)))) := by
    have hkβ : 0 < 3 * (k : ℝ) * β := by positivity
    have hlt : exp (-(3 * (k : ℝ) * β)) < 1 := by simpa [exp_lt_one_iff] using hkβ
    have h1 := (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left (qD ^ 3 * z ^ (3 * k) / 6)
    convert h1 using 1
    · ext r; dsimp [qD, z]
      have hq3 : ((m : ℝ) * exp (-β * (D_w : ℝ))) ^ 3 = (m : ℝ) ^ 3 * exp (-(3 * β) * (D_w : ℝ)) := by
        rw [mul_pow, ← exp_nat_mul]; congr 2; ring
      rw [hq3]
      calc (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ))
          = (m : ℝ) ^ 3 / 6 * (exp (-(3 * β) * (D_w : ℝ)) *
              (exp (-β * (i1_w : ℝ)) ^ (3 * k) * exp (-(3 * (k : ℝ) * β)) ^ r)) := by
            congr 1; rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
        _ = (m : ℝ) ^ 3 * exp (-(3 * β) * (D_w : ℝ)) * exp (-β * (i1_w : ℝ)) ^ (3 * k) / 6 *
              exp (-(3 * (k : ℝ) * β)) ^ r := by ring
    · rw [div_eq_mul_inv]
  have hall := (hs1.sub hs2).add hs3
  calc ∑' r : ℕ, ofReal (1 - (1 - exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ))) ^ m)
      ≤ ∑' r : ℕ, ofReal ((m : ℝ) * exp (-β * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ)) +
          (m : ℝ) ^ 3 / 6 * exp (-(3 * β) * ((D_w + (i1_w + r) * k : ℕ) : ℝ))) :=
        tsum_le_tsum hterm
    _ = ofReal (qD * z ^ k / (1 - exp (-((k : ℝ) * β))) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k) /
            (1 - exp (-(2 * (k : ℝ) * β))) +
          qD ^ 3 * z ^ (3 * k) / 6 / (1 - exp (-(3 * (k : ℝ) * β)))) :=
        hall.tsum_ofReal_eq hterm_nn
    _ ≤ ofReal (qD * z ^ k * (1 / ((k : ℝ) * β) + 1) -
          (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / (4 * (k : ℝ) * β) +
          qD ^ 3 * z ^ (3 * k) / 6 * (1 / (3 * (k : ℝ) * β) + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hb1 : qD * z ^ k / (1 - exp (-((k : ℝ) * β))) ≤
            qD * z ^ k * (1 / ((k : ℝ) * β) + 1) := by
          rw [div_eq_mul_one_div (qD * z ^ k)]
          exact mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le (by positivity)) (by positivity)
        have hb3 : qD ^ 3 * z ^ (3 * k) / 6 / (1 - exp (-(3 * (k : ℝ) * β))) ≤
            qD ^ 3 * z ^ (3 * k) / 6 * (1 / (3 * (k : ℝ) * β) + 1) := by
          rw [div_eq_mul_one_div (qD ^ 3 * z ^ (3 * k) / 6)]
          exact mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le (by positivity)) (by positivity)
        have hb2 : (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / (4 * (k : ℝ) * β) ≤
            (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k) /
              (1 - exp (-(2 * (k : ℝ) * β))) := by
          have hq2 : qD ^ 2 = (m : ℝ) ^ 2 * exp (-(2 * β) * (D_w : ℝ)) := by
            dsimp [qD]; rw [mul_pow, ← exp_nat_mul]; congr 2; ring
          have hmfac : (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / 2 ≤
              (m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k) := by
            rw [hq2]
            have h1 : (63 / 64 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
              have : (64 : ℝ) ≤ m := mod_cast hm; nlinarith
            have hez : 0 ≤ exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k) := by positivity
            nlinarith
          have hinv : 1 / (2 * (k : ℝ) * β) ≤ 1 / (1 - exp (-(2 * (k : ℝ) * β))) :=
            inv_le_inv_one_sub_exp_neg (by positivity)
          calc (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / (4 * (k : ℝ) * β)
              = ((63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * k) / 2) * (1 / (2 * (k : ℝ) * β)) := by ring
            _ ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2 * exp (-(2 * β) * (D_w : ℝ)) * z ^ (2 * k)) *
                  (1 / (1 - exp (-(2 * (k : ℝ) * β)))) :=
                mul_le_mul hmfac hinv (by positivity) (by
                  have : (1 : ℝ) ≤ m := mod_cast (show 1 ≤ m by omega); positivity)
            _ = _ := by ring
        linarith

/-- **Double pole sum over `k ≥ 2` and `r ≥ 0`:**
`∑_{j=0}^∞ ∑_{r=0}^∞ (1 - (1 - exp(-β(D_w + (i1_w + r)(j + 2))))^m) ≤ ofReal (qD (logTail2 z / β + z^2/(1-z)) - (63/64) qD^2 logTail2(z^2)/(4β) + qD^3 (logTail2(z^3)/(18β) + z^6/(6(1-z^3))))`. -/
theorem pole_double_sum_le_cubic {m : ℕ} (hm : 64 ≤ m) {β : ℝ} (hβ : 0 < β)
    (D_w : ℕ) {i1_w : ℕ} (hi1 : 0 < i1_w) :
    let qD : ℝ := (m : ℝ) * exp (-β * (D_w : ℝ))
    let z : ℝ := exp (-β * (i1_w : ℝ))
    ∑' j : ℕ, ∑' r : ℕ,
        ofReal (1 - (1 - exp (-β * ((D_w + (i1_w + r) * (j + 2) : ℕ) : ℝ))) ^ m) ≤
      ofReal (qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
        (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
        qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3)))) := by
  intro qD z
  have hz0 : 0 ≤ z := exp_nonneg _
  have hz1 : z < 1 := by
    dsimp [z]; rw [exp_lt_one_iff]
    have : (0 : ℝ) < i1_w := mod_cast hi1; nlinarith
  have hz2_lt : z ^ 2 < 1 := by nlinarith
  have hz3_lt : z ^ 3 < 1 := by nlinarith [sq_nonneg z]
  have hs1a : HasSum (fun j : ℕ ↦ qD * (z ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / β)
      (qD * (logTail2 z / β)) := by
    have h := ((summable_logTail2 hz0 hz1).hasSum.mul_left qD).div_const β
    convert h using 1; unfold logTail2; ring
  have hs1b : HasSum (fun j : ℕ ↦ qD * z ^ (j + 2)) (qD * (z ^ 2 / (1 - z))) := by
    have h := (hasSum_geometric_of_lt_one hz0 hz1).mul_left (qD * z ^ 2)
    convert h using 1
    · ext j; rw [pow_add, mul_assoc, mul_comm (z ^ j)]; ring
    · rw [div_eq_mul_inv]; ring
  have hs2 : HasSum (fun j : ℕ ↦ (63 / 64 : ℝ) * qD ^ 2 * ((z ^ 2) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (4 * β))
      ((63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β)) := by
    have h := ((summable_logTail2 (sq_nonneg z) hz2_lt).hasSum.mul_left ((63 / 64 : ℝ) * qD ^ 2)).div_const (4 * β)
    convert h using 1; unfold logTail2; ring
  have hs3a : HasSum (fun j : ℕ ↦ qD ^ 3 * ((z ^ 3) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (18 * β))
      (qD ^ 3 * (logTail2 (z ^ 3) / (18 * β))) := by
    have h := ((summable_logTail2 (pow_nonneg hz0 3) hz3_lt).hasSum.mul_left (qD ^ 3)).div_const (18 * β)
    convert h using 1; unfold logTail2; ring
  have hs3b : HasSum (fun j : ℕ ↦ qD ^ 3 * (z ^ 3) ^ (j + 2) / 6)
      (qD ^ 3 * (z ^ 6 / (6 * (1 - z ^ 3)))) := by
    have h := (hasSum_geometric_of_lt_one (pow_nonneg hz0 3) hz3_lt).mul_left (qD ^ 3 * z ^ 6 / 6)
    convert h using 1
    · ext j; rw [pow_add, show (z ^ 3) ^ 2 = z ^ 6 by ring]; ring
    · field_simp [(sub_pos.mpr hz3_lt).ne']
  have hall := (((hs1a.add hs1b).sub hs2).add hs3a).add hs3b
  have hterm_eq : ∀ j : ℕ,
      qD * z ^ (j + 2) * (1 / (((j + 2 : ℕ) : ℝ) * β) + 1) -
        (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * (j + 2)) / (4 * ((j + 2 : ℕ) : ℝ) * β) +
        qD ^ 3 * z ^ (3 * (j + 2)) / 6 * (1 / (3 * ((j + 2 : ℕ) : ℝ) * β) + 1) =
      qD * (z ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / β + qD * z ^ (j + 2) -
        (63 / 64 : ℝ) * qD ^ 2 * ((z ^ 2) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (4 * β) +
        qD ^ 3 * ((z ^ 3) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (18 * β) +
        qD ^ 3 * (z ^ 3) ^ (j + 2) / 6 := by
    intro j
    rw [show z ^ (2 * (j + 2)) = (z ^ 2) ^ (j + 2) by rw [pow_mul],
        show z ^ (3 * (j + 2)) = (z ^ 3) ^ (j + 2) by rw [pow_mul]]
    ring
  have hterm_nn : ∀ j : ℕ,
      0 ≤ qD * (z ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / β + qD * z ^ (j + 2) -
        (63 / 64 : ℝ) * qD ^ 2 * ((z ^ 2) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (4 * β) +
        qD ^ 3 * ((z ^ 3) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (18 * β) +
        qD ^ 3 * (z ^ 3) ^ (j + 2) / 6 := by
    intro j
    rw [← hterm_eq j]
    -- Positivity follows from `pole_inner_sum_le_cubic`: LHS ≥ 0 (if all terms were <0, LHS would be ≤ 0; actually direct AM-GM: a - b + c ≥ 0!).
    set u : ℝ := qD * z ^ (j + 2)
    have hu : 0 ≤ u := by positivity
    have hquad : (63 / 64 : ℝ) * u ^ 2 / 4 ≤ u + u ^ 3 / 18 := by
      -- (u - 3/2)^2 * u ≥ 0 → u^3/18 + u ≥ 2*sqrt(1/18) u^2 = (sqrt(2)/3) u^2 ≈ 0.4714 u^2 > 0.25 u^2!
      nlinarith [sq_nonneg (u - 3)]
    have hden : 0 < ((j + 2 : ℕ) : ℝ) * β := by positivity
    have h1 : (63 / 64 : ℝ) * u ^ 2 / (4 * ((j + 2 : ℕ) : ℝ) * β) ≤
        u / (((j + 2 : ℕ) : ℝ) * β) + u ^ 3 / (18 * ((j + 2 : ℕ) : ℝ) * β) := by
      have := div_le_div_of_nonneg_right hquad hden.le
      linarith [show (63 / 64 : ℝ) * u ^ 2 / 4 / (((j + 2 : ℕ) : ℝ) * β) =
          (63 / 64 : ℝ) * u ^ 2 / (4 * ((j + 2 : ℕ) : ℝ) * β) by ring,
        show (u + u ^ 3 / 18) / (((j + 2 : ℕ) : ℝ) * β) =
          u / (((j + 2 : ℕ) : ℝ) * β) + u ^ 3 / (18 * ((j + 2 : ℕ) : ℝ) * β) by ring]
    have hu2 : qD ^ 2 * z ^ (2 * (j + 2)) = u ^ 2 := by
      have : z ^ (2 * (j + 2)) = (z ^ (j + 2)) ^ 2 := by rw [mul_comm 2, pow_mul]
      rw [this, ← mul_pow]
    have hu3 : qD ^ 3 * z ^ (3 * (j + 2)) = u ^ 3 := by
      have : z ^ (3 * (j + 2)) = (z ^ (j + 2)) ^ 3 := by rw [mul_comm 3, pow_mul]
      rw [this, ← mul_pow]
    have hrew : qD * z ^ (j + 2) * (1 / (((j + 2 : ℕ) : ℝ) * β) + 1) -
          (63 / 64 : ℝ) * qD ^ 2 * z ^ (2 * (j + 2)) / (4 * ((j + 2 : ℕ) : ℝ) * β) +
          qD ^ 3 * z ^ (3 * (j + 2)) / 6 * (1 / (3 * ((j + 2 : ℕ) : ℝ) * β) + 1) =
        u * (1 / (((j + 2 : ℕ) : ℝ) * β) + 1) -
          (63 / 64 : ℝ) * u ^ 2 / (4 * ((j + 2 : ℕ) : ℝ) * β) +
          u ^ 3 / 6 * (1 / (3 * ((j + 2 : ℕ) : ℝ) * β) + 1) := by
      rw [← hu2, ← hu3]; dsimp [u]; ring
    rw [hrew]
    have hrest : 0 ≤ u + u ^ 3 / 6 := by positivity
    linarith [show u * (1 / (((j + 2 : ℕ) : ℝ) * β) + 1) = u / (((j + 2 : ℕ) : ℝ) * β) + u by ring,
      show u ^ 3 / 6 * (1 / (3 * ((j + 2 : ℕ) : ℝ) * β) + 1) =
        u ^ 3 / (18 * ((j + 2 : ℕ) : ℝ) * β) + u ^ 3 / 6 by ring]
  have hsum_eq : qD * (logTail2 z / β) + qD * (z ^ 2 / (1 - z)) -
      (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
      qD ^ 3 * (logTail2 (z ^ 3) / (18 * β)) + qD ^ 3 * (z ^ 6 / (6 * (1 - z ^ 3))) =
      qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
      (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
      qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3))) := by ring
  calc ∑' j : ℕ, ∑' r : ℕ,
        ofReal (1 - (1 - exp (-β * ((D_w + (i1_w + r) * (j + 2) : ℕ) : ℝ))) ^ m)
      ≤ ∑' j : ℕ, ofReal (qD * (z ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / β + qD * z ^ (j + 2) -
          (63 / 64 : ℝ) * qD ^ 2 * ((z ^ 2) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (4 * β) +
          qD ^ 3 * ((z ^ 3) ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) / (18 * β) +
          qD ^ 3 * (z ^ 3) ^ (j + 2) / 6) :=
        tsum_le_tsum fun j ↦ by rw [← hterm_eq j]; exact pole_inner_sum_le_cubic hm hβ (by omega) D_w i1_w
    _ = _ := by rw [← hsum_eq]; exact hall.tsum_ofReal_eq hterm_nn

/-- **One-puncture projective pole cost:** On polynomials supported in `{d₀ + d₁ = M_w ∧ L_w ≤ d₀ ∧ L_w ≤ d₁}`
with `L_w = D * p^m + i1_w` (`0 < i1_w`), satisfying `HasPoleOrderLE` for all `0 ≤ k < p` costs at most
`ofReal ((max 0 (1 - exp(-β(M_w - L_w + 1 + 2 p^m))))^m) * pole_double_sum`. -/
theorem costLE_proj_one_puncture {p m D i1_w M_w : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] (hm : 64 ≤ m) {β : ℝ} (hβ : 0 < β) (hi1 : 0 < i1_w) :
    let L_w := D * p ^ m + i1_w
    let qD : ℝ := (m : ℝ) * exp (-β * ((D * p ^ m : ℕ) : ℝ))
    let z : ℝ := exp (-β * (i1_w : ℝ))
    CostLE (levelWeight p (m + 1)) β
      (fun F : JetRing K (Fin 2) (m + 1) ↦
        (∀ α ∈ F.support, multidegree p α 0 + multidegree p α 1 = M_w ∧
          L_w ≤ multidegree p α 0 ∧ L_w ≤ multidegree p α 1) →
        ∀ k : ℕ, k < p →
          HasPoleOrderLE p (if k = 0 then 0 else (D : ℤ) - (D : ℤ) * (k : ℤ))
            ![(k : ℤ), 0] F)
      (ofReal ((max 0 (1 - exp (-β * (((M_w - L_w : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m) *
        ofReal (qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
          (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
          qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3))))) := by
  intro L_w qD z
  let p2 : ℝ≥0∞ :=
    ofReal ((max 0 (1 - exp (-β * (((M_w - L_w : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m)
  -- For each k : Fin p, handle k = 0 (free), k = 1 (free), and k ≥ 2 (sum over r : Finset.range (M_w + 1)).
  let cost_k (k : Fin p) : ℝ≥0∞ :=
    if h2 : 2 ≤ k.val then
      ∑' r : ℕ, ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * k.val : ℕ) : ℝ))) ^ m) * p2
    else 0
  have hper_k (k : Fin p) :
      CostLE (levelWeight p (m + 1)) β
        (fun F : JetRing K (Fin 2) (m + 1) ↦
          (∀ α ∈ F.support, multidegree p α 0 + multidegree p α 1 = M_w ∧
            L_w ≤ multidegree p α 0 ∧ L_w ≤ multidegree p α 1) →
          HasPoleOrderLE p (if k.val = 0 then 0 else (D : ℤ) - (D : ℤ) * (k.val : ℤ))
            ![(k.val : ℤ), 0] F)
        (cost_k k) := by
    by_cases hk0 : k.val = 0
    · refine ⟨Empty, nofun, nofun, nofun, by simp, fun F _ _ ↦ ?_⟩
      simp only [hk0, ↓reduceIte, Nat.cast_zero]
      have hz0 : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [hz0]; exact hasPoleOrderLE_zero
    · by_cases hk1 : k.val = 1
      · refine ⟨Empty, nofun, nofun, nofun, by simp, fun F _ _ ↦ ?_⟩
        simp only [hk1, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, sub_self]
        exact hasPoleOrderLE_proj_one F
      · have hk2 : 2 ≤ k.val := by omega
        have hcost_k : cost_k k =
            ∑' r : ℕ, ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * k.val : ℕ) : ℝ))) ^ m) * p2 := by
          simp [cost_k, hk2]
        rw [hcost_k]
        simp only [hk0, ↓reduceIte]
        let deg (r : ℕ) : Fin 2 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm ![L_w + r, M_w - (L_w + r)]
        have hcomp : ∀ r : ℕ,
            CostLE (levelWeight p (m + 1)) β
              (fun F : JetRing K (Fin 2) (m + 1) ↦
                F.IsWeightedHomogeneous (coordWeight p (m + 1) (Finsupp.single · 1)) (deg r) →
                  HasPoleOrderLE p ((D : ℤ) - (D : ℤ) * (k.val : ℤ)) ![(k.val : ℤ), 0] F)
              (ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * k.val : ℕ) : ℝ))) ^ m) * p2) := by
          intro r
          have hd0 : D * p ^ m ≤ deg r 0 := by simp [deg, L_w]; omega
          have hd1 : deg r 1 ≤ M_w - L_w := by simp [deg]; omega
          have hsub : deg r 0 - D * p ^ m = i1_w + r := by simp [deg, L_w]; omega
          simpa only [hsub, p2] using
            costLE_hasPoleOrderLE_proj (p := p) (K := K) (D := D) (maxY := M_w - L_w)
              (by omega) hβ hk2 k.isLt (deg r) hd0 hd1
        have hhom := CostLE.of_isWeightedHomogeneous (w := coordWeight p (m + 1) (Finsupp.single · 1))
          deg (fun s P hp ↦ HasPoleOrderLE.sum s P hp) hcomp
        refine hhom.mono (fun F hF hsupp ↦ hF fun α hα ↦ ?_) le_rfl
        obtain ⟨hsum, hge0, hge1⟩ := hsupp α hα
        refine ⟨multidegree p α 0 - L_w, ?_⟩
        have hmd : α.weight (coordWeight p (m + 1) (Finsupp.single · 1)) = multidegree p α := rfl
        rw [hmd]
        ext i; fin_cases i
        · simp [deg]; omega
        · simp [deg]; omega
  refine (CostLE.forall hper_k).mono (fun F hF hsupp k hk ↦ hF ⟨k, hk⟩ hsupp) ?_
  have hsum_le : ∑' k : Fin p, cost_k k ≤
      p2 * ∑' j : ℕ, ∑' r : ℕ,
        ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * (j + 2) : ℕ) : ℝ))) ^ m) := by
    let g : ℕ → ℝ≥0∞ := fun k ↦
      if 2 ≤ k then
        ∑' r : ℕ, ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * k : ℕ) : ℝ))) ^ m) * p2
      else 0
    have h1 : ∑' k : Fin p, cost_k k = ∑' k : Fin p, g k.val :=
      tsum_congr fun k ↦ by simp [cost_k, g]
    have h2 : ∑' k : Fin p, g k.val ≤ ∑' k : ℕ, g k :=
      tsum_comp_le_tsum_of_injective Fin.val_injective g
    have h3 : ∑' k : ℕ, g k = ∑' j : ℕ, g (j + 2) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun j ↦ j.val + 2)
        (fun a b h ↦ Subtype.ext (by dsimp at h; omega)) ?_ (fun _ ↦ rfl)
      intro k hk
      have hk2 : 2 ≤ k := by
        by_contra hlt; apply hk; simp [g, hlt]
      refine ⟨⟨k - 2, ?_⟩, by dsimp; omega⟩
      simp only [Function.mem_support] at hk ⊢
      rwa [show k - 2 + 2 = k by omega]
    have h4 : ∑' j : ℕ, g (j + 2) =
        p2 * ∑' j : ℕ, ∑' r : ℕ,
          ofReal (1 - (1 - exp (-β * ((D * p ^ m + (i1_w + r) * (j + 2) : ℕ) : ℝ))) ^ m) := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext j
      have : 2 ≤ j + 2 := by omega
      simp only [g, this, ↓reduceIte, ← ENNReal.tsum_mul_left]
      congr 1; ext r; rw [mul_comm]
    exact h1.le.trans (h2.trans (h3.trans h4).le)
  exact hsum_le.trans (mul_le_mul_right (pole_double_sum_le_cubic hm hβ (D * p ^ m) hi1) p2)

/-! ### Section 6: Exact Dyadic & Geometric-Sum Lemmas and the Sub-7.375 Certificate -/

theorem exp_neg_dyadic {B : ℝ} (hB : 0 < B) (r : ℝ) :
    exp (-(Real.log 2 / B) * (r * B)) = (2 : ℝ) ^ (-r) := by
  rw [Real.rpow_def_of_pos two_pos]
  congr 1; field_simp [hB.ne']

theorem rpow_two_neg_le_of_pow {a b : ℕ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q)
    (h : (1 : ℝ) ≤ (2 : ℝ) ^ a * q ^ b) :
    (2 : ℝ) ^ (-(a : ℝ) / (b : ℝ)) ≤ q := by
  refine le_of_pow_le_pow_left₀ hb.ne' hq ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_mul_cancel₀ _ hb', Real.rpow_neg two_pos.le, Real.rpow_natCast]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)

theorem le_rpow_two_neg_of_pow {a b : ℕ} (hb : 0 < b) {q : ℝ} (_hq : 0 ≤ q)
    (h : (2 : ℝ) ^ a * q ^ b ≤ 1) :
    q ≤ (2 : ℝ) ^ (-(a : ℝ) / (b : ℝ)) := by
  refine le_of_pow_le_pow_left₀ hb.ne' (Real.rpow_nonneg two_pos.le _) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_mul_cancel₀ _ hb', Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_eq_one_div]
  exact (le_div_iff₀' (by positivity)).mpr (by linarith)

theorem rpow_two_pos_le_of_pow {a b : ℕ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q)
    (h : (2 : ℝ) ^ a ≤ q ^ b) :
    (2 : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ q := by
  refine le_of_pow_le_pow_left₀ hb.ne' hq ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_mul_cancel₀ _ hb', Real.rpow_natCast]
  exact h

theorem le_rpow_two_pos_of_pow {a b : ℕ} (hb : 0 < b) {q : ℝ}
    (h : q ^ b ≤ (2 : ℝ) ^ a) :
    q ≤ (2 : ℝ) ^ ((a : ℝ) / (b : ℝ)) := by
  refine le_of_pow_le_pow_left₀ hb.ne' (Real.rpow_nonneg two_pos.le _) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_mul_cancel₀ _ hb', Real.rpow_natCast]
  exact h

theorem one_sub_inv_le_rpow_two (n : ℕ) (hn : 0 < n) :
    ((n : ℝ) / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) := by
  refine le_rpow_two_neg_of_pow (a := 1) (b := n) hn (by positivity) ?_
  have h1 := one_add_mul_le_pow (a := (1 / (n : ℝ))) (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]) n
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by field_simp
  have h3 : (1 : ℝ) + (n : ℝ) * (1 / (n : ℝ)) = 2 := by rw [mul_one_div_cancel hn']; norm_num
  rw [h2, h3] at h1
  have hinv : ((n : ℝ) / ((n : ℝ) + 1)) ^ n = ((((n : ℝ) + 1) / (n : ℝ)) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  have hpos : (0 : ℝ) < (((n : ℝ) + 1) / (n : ℝ)) ^ n := pow_pos (by positivity) n
  rw [pow_one, hinv]
  exact (mul_inv_le_iff₀ hpos).mpr (by linarith)

theorem sh1_lo_le_rpow : (3200 / 3201 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3200) := by
  have h := one_sub_inv_le_rpow_two 3200 (by omega)
  simpa [neg_div] using (by norm_num at h; exact h : (3200 / 3201 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3200 : ℝ)))

theorem quad_nonneg_of_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ x - x ^ 2 / 2 := by
  nlinarith

private theorem cert_a2_R23_le_one :
    ((529 / 25000 : ℝ) * (3200 / 3201)) * (2181 / 2000) ^ 23 ≤ 1 := by norm_num

private theorem cert_b1_Rh19_le_two :
    ((18461 / 100000 : ℝ) * (5453 / 5000)) * (5453 / 5000) ^ 19 ≤ 2 := by norm_num

private theorem cert_qL_u : (2 : ℝ) ^ (-(39 : ℝ) / 16) ≤ 18461 / 100000 :=
  rpow_two_neg_le_of_pow (a := 39) (b := 16) (by omega) (by norm_num) (by norm_num)

private theorem cert_qL_l : (923 / 5000 : ℝ) ≤ (2 : ℝ) ^ (-(39 : ℝ) / 16) :=
  le_rpow_two_neg_of_pow (a := 39) (b := 16) (by omega) (by norm_num) (by norm_num)

private theorem cert_qD_u : (2 : ℝ) ^ (-(69 : ℝ) / 32) ≤ 11217 / 50000 :=
  rpow_two_neg_le_of_pow (a := 69) (b := 32) (by omega) (by norm_num) (by norm_num)

private theorem cert_qD_l : (22433 / 100000 : ℝ) ≤ (2 : ℝ) ^ (-(69 : ℝ) / 32) :=
  le_rpow_two_neg_of_pow (a := 69) (b := 32) (by omega) (by norm_num) (by norm_num)

private theorem cert_z_u : (2 : ℝ) ^ (-(9 : ℝ) / 32) ≤ 5143 / 6250 :=
  rpow_two_neg_le_of_pow (a := 9) (b := 32) (by omega) (by norm_num) (by norm_num)

private theorem cert_z_l : (82287 / 100000 : ℝ) ≤ (2 : ℝ) ^ (-(9 : ℝ) / 32) :=
  le_rpow_two_neg_of_pow (a := 9) (b := 32) (by omega) (by norm_num) (by norm_num)

private theorem cert_qML_u : (2 : ℝ) ^ (-(89 : ℝ) / 16) ≤ 2117 / 100000 :=
  rpow_two_neg_le_of_pow (a := 89) (b := 16) (by omega) (by norm_num) (by norm_num)

private theorem cert_qML_l : (529 / 25000 : ℝ) ≤ (2 : ℝ) ^ (-(89 : ℝ) / 16) :=
  le_rpow_two_neg_of_pow (a := 89) (b := 16) (by omega) (by norm_num) (by norm_num)

private theorem cert_r8_l : (917 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 8) :=
  le_rpow_two_neg_of_pow (a := 1) (b := 8) (by omega) (by norm_num) (by norm_num)

private theorem cert_r8inv_lo : (2181 / 2000 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) :=
  le_rpow_two_pos_of_pow (a := 1) (b := 8) (by omega) (by norm_num)

private theorem cert_r8inv_hi : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 5453 / 5000 :=
  rpow_two_pos_le_of_pow (a := 1) (b := 8) (by omega) (by norm_num) (by norm_num)

private def cert_P2_c : ℝ :=
  1 - (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 +
    ((529 / 25000 : ℝ) * (3200 / 3201) ^ 2) ^ 2 / 2

private def cert_S_c : ℝ :=
  (11217 / 50000 : ℝ) * ((90823 / 100000) / (693147180 / 1000000000) +
      (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000) -
    (63 / 64 : ℝ) * (22433 / 100000) ^ 2 * (1416 / 3125) / (4 * (693147181 / 1000000000)) +
    (11217 / 50000 : ℝ) ^ 3 * ((5149 / 20000) / (18 * (693147180 / 1000000000)) +
      (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000)

private theorem cert_P2_c_nonneg : 0 ≤ cert_P2_c := by unfold cert_P2_c; norm_num

private theorem cert_S_c_nonneg : 0 ≤ cert_S_c := by unfold cert_S_c; norm_num

private theorem cert_block3_const_le : cert_P2_c * cert_S_c ≤ 28011 / 100000 := by
  unfold cert_P2_c cert_S_c; norm_num

theorem geom_sum_div_eq {q : ℝ} (hq : q ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j = (1 - q ^ N) / (1 - q) := by
  have h := geom_sum_mul q N
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [eq_div_iff hne]
  linarith

theorem quad_mono_on_Icc {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    a - a ^ 2 / 2 ≤ b - b ^ 2 / 2 := by
  nlinarith

theorem logTail2_S1_le : logTail2 (5143 / 6250 : ℝ) ≤ 90823 / 100000 := by
  have hle := logTail2_le_sum_add_tail (r := 5143 / 6250) (by norm_num) (by norm_num) 25
  set r : ℝ := 5143 / 6250
  have hsplit : ∑ j ∈ Finset.range 25, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
      (∑ i ∈ Finset.range 5, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 5, r ^ ((5 + i) + 2) / (((5 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 5, r ^ ((10 + i) + 2) / (((10 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 5, r ^ ((15 + i) + 2) / (((15 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 5, r ^ ((20 + i) + 2) / (((20 + i) + 2 : ℕ) : ℝ)) := by
    have hstep (n : ℕ) : ∑ j ∈ Finset.range (n + 5), r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range n, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) +
        ∑ i ∈ Finset.range 5, r ^ ((n + i) + 2) / (((n + i) + 2 : ℕ) : ℝ) :=
      Finset.sum_range_add _ n 5
    rw [show (25 : ℕ) = 20 + 5 by rfl, hstep 20,
        show (20 : ℕ) = 15 + 5 by rfl, hstep 15,
        show (15 : ℕ) = 10 + 5 by rfl, hstep 10,
        show (10 : ℕ) = 5 + 5 by rfl, hstep 5]
    simp only [zero_add]
  have b0 : ∑ i ∈ Finset.range 5, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ) ≤ 766130 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b1 : ∑ i ∈ Finset.range 5, r ^ ((5 + i) + 2) / (((5 + i) + 2 : ℕ) : ℝ) ≤ 106882 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b2 : ∑ i ∈ Finset.range 5, r ^ ((10 + i) + 2) / (((10 + i) + 2 : ℕ) : ℝ) ≤ 25140 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b3 : ∑ i ∈ Finset.range 5, r ^ ((15 + i) + 2) / (((15 + i) + 2 : ℕ) : ℝ) ≤ 6906 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b4 : ∑ i ∈ Finset.range 5, r ^ ((20 + i) + 2) / (((20 + i) + 2 : ℕ) : ℝ) ≤ 2050 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have btail : r ^ 27 / (((25 + 2 : ℕ) : ℝ) * (1 - r)) ≤ 1083 / 1000000 := by
    dsimp [r]; norm_num
  linarith

theorem logTail2_S2_ge : (1416 / 3125 : ℝ) ≤ logTail2 (67711 / 100000 : ℝ) := by
  have hge := logTail2_ge_sum (r := 67711 / 100000) (by norm_num) (by norm_num) 16
  set r : ℝ := 67711 / 100000
  have hsplit : ∑ j ∈ Finset.range 16, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
      (∑ i ∈ Finset.range 4, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 4, r ^ ((4 + i) + 2) / (((4 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 4, r ^ ((8 + i) + 2) / (((8 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 4, r ^ ((12 + i) + 2) / (((12 + i) + 2 : ℕ) : ℝ)) := by
    have hstep (n : ℕ) : ∑ j ∈ Finset.range (n + 4), r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range n, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) +
        ∑ i ∈ Finset.range 4, r ^ ((n + i) + 2) / (((n + i) + 2 : ℕ) : ℝ) :=
      Finset.sum_range_add _ n 4
    rw [show (16 : ℕ) = 12 + 4 by rfl, hstep 12,
        show (12 : ℕ) = 8 + 4 by rfl, hstep 8,
        show (8 : ℕ) = 4 + 4 by rfl, hstep 4]
    simp only [zero_add]
  have b0 : (413735 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 4, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ) := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b1 : (34231 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 4, r ^ ((4 + i) + 2) / (((4 + i) + 2 : ℕ) : ℝ) := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b2 : (4530 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 4, r ^ ((8 + i) + 2) / (((8 + i) + 2 : ℕ) : ℝ) := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b3 : (696 / 1000000 : ℝ) ≤ ∑ i ∈ Finset.range 4, r ^ ((12 + i) + 2) / (((12 + i) + 2 : ℕ) : ℝ) := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  linarith

theorem logTail2_S3_le : logTail2 (5572 / 10000 : ℝ) ≤ 5149 / 20000 := by
  have hle := logTail2_le_sum_add_tail (r := 5572 / 10000) (by norm_num) (by norm_num) 12
  set r : ℝ := 5572 / 10000
  have hsplit : ∑ j ∈ Finset.range 12, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
      (∑ i ∈ Finset.range 4, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 4, r ^ ((4 + i) + 2) / (((4 + i) + 2 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range 4, r ^ ((8 + i) + 2) / (((8 + i) + 2 : ℕ) : ℝ)) := by
    have hstep (n : ℕ) : ∑ j ∈ Finset.range (n + 4), r ^ (j + 2) / ((j + 2 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range n, r ^ (j + 2) / ((j + 2 : ℕ) : ℝ)) +
        ∑ i ∈ Finset.range 4, r ^ ((n + i) + 2) / (((n + i) + 2 : ℕ) : ℝ) :=
      Finset.sum_range_add _ n 4
    rw [show (12 : ℕ) = 8 + 4 by rfl, hstep 8,
        show (8 : ℕ) = 4 + 4 by rfl, hstep 4]
    simp only [zero_add]
  have b0 : ∑ i ∈ Finset.range 4, r ^ ((0 + i) + 2) / (((0 + i) + 2 : ℕ) : ℝ) ≤ 247742 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b1 : ∑ i ∈ Finset.range 4, r ^ ((4 + i) + 2) / (((4 + i) + 2 : ℕ) : ℝ) ≤ 9107 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have b2 : ∑ i ∈ Finset.range 4, r ^ ((8 + i) + 2) / (((8 + i) + 2 : ℕ) : ℝ) ≤ 548 / 1000000 := by
    dsimp [r]; norm_num [Finset.sum_range_succ]
  have btail : r ^ 14 / (((12 + 2 : ℕ) : ℝ) * (1 - r)) ≤ 45 / 1000000 := by
    dsimp [r]; norm_num
  linarith

/-- Closed-form numerical check for the `trim_cross` geometric sum (`N = 24`). -/
theorem trim_cross_geom_ge :
    let a1 : ℝ := (923 / 5000) * (3200 / 3201) ^ 2
    let a2 : ℝ := (529 / 25000) * (3200 / 3201)
    let r : ℝ := 917 / 1000
    let R : ℝ := 2181 / 2000
    (997 / 100000 : ℝ) ≤
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range 24,
        ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
        (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2) := by
  intro a1 a2 r R
  set c1 : ℝ := a1 * r
  set c2 : ℝ := a2
  have hexpand : ∀ j : ℕ,
      (c1 * r ^ j - (c1 * r ^ j) ^ 2 / 2) * (c2 * R ^ j - (c2 * R ^ j) ^ 2 / 2) =
        c1 * c2 * (r * R) ^ j - c1 * c2 ^ 2 / 2 * (r * R ^ 2) ^ j -
        c1 ^ 2 * c2 / 2 * (r ^ 2 * R) ^ j + c1 ^ 2 * c2 ^ 2 / 4 * (r ^ 2 * R ^ 2) ^ j := by
    intro j
    have hr2 : (r ^ j) ^ 2 = (r ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    have hR2 : (R ^ j) ^ 2 = (R ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    rw [mul_pow c1, mul_pow c2, hr2, hR2, mul_pow r R, mul_pow r (R ^ 2),
        mul_pow (r ^ 2) R, mul_pow (r ^ 2) (R ^ 2)]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [geom_sum_div_eq (by dsimp [r, R]; norm_num),
      geom_sum_div_eq (by dsimp [r, R]; norm_num),
      geom_sum_div_eq (by dsimp [r, R]; norm_num),
      geom_sum_div_eq (by dsimp [r, R]; norm_num)]
  dsimp [c1, c2, a1, a2, r, R]
  norm_num

/-- Closed-form numerical check for the `min_save` geometric sum (`N = 20`, `pow2`). -/
theorem min_save_geom_ge :
    let b1 : ℝ := (18461 / 100000) * (5453 / 5000)
    let b2 : ℝ := (529 / 25000) * (3200 / 3201) ^ 2 * (917 / 1000)
    let r : ℝ := 917 / 1000
    let Rh : ℝ := 5453 / 5000
    (1543 / 100000 : ℝ) ≤
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range 20,
        (1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2) := by
  intro b1 b2 r Rh
  have hexpand_gen : ∀ (x1 x2 xr xRh : ℝ) (j : ℕ),
      (1 - x1 * xRh ^ j / 2) ^ 2 * (x2 * xr ^ j - (x2 * xr ^ j) ^ 2 / 2) =
        x2 * xr ^ j - x2 ^ 2 / 2 * (xr ^ 2) ^ j -
        x1 * x2 * (xRh * xr) ^ j + x1 * x2 ^ 2 / 2 * (xRh * xr ^ 2) ^ j +
        x1 ^ 2 * x2 / 4 * (xRh ^ 2 * xr) ^ j - x1 ^ 2 * x2 ^ 2 / 8 * (xRh ^ 2 * xr ^ 2) ^ j := by
    intro x1 x2 xr xRh j
    have hr2 : (xr ^ j) ^ 2 = (xr ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    have hRh2 : (xRh ^ j) ^ 2 = (xRh ^ 2) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]
    rw [mul_pow x2, hr2, mul_pow xRh xr, mul_pow xRh (xr ^ 2),
        mul_pow (xRh ^ 2) xr, mul_pow (xRh ^ 2) (xr ^ 2), ← hRh2]
    ring
  have hexpand := hexpand_gen b1 b2 r Rh
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [geom_sum_div_eq (by dsimp [r]; norm_num),
      geom_sum_div_eq (by dsimp [r]; norm_num),
      geom_sum_div_eq (by dsimp [r, Rh]; norm_num),
      geom_sum_div_eq (by dsimp [r, Rh]; norm_num),
      geom_sum_div_eq (by dsimp [r, Rh]; norm_num),
      geom_sum_div_eq (by dsimp [r, Rh]; norm_num)]
  dsimp [b1, b2, r, Rh]
  norm_num

private theorem cert_exp_shift {p l m : ℕ} [NeZero p] (hm : m = 2 ^ l) (c : ℝ) :
    let B : ℕ := 3200 * p ^ m
    (m : ℝ) * exp (-(Real.log 2 / (B : ℝ)) * ((l : ℝ) * (B : ℝ) + (c / 3200) * (B : ℝ))) =
      (2 : ℝ) ^ (-c / 3200) := by
  intro B
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    dsimp [B]; have : 0 < p ^ m := NeZero.pos _; positivity
  have hm_cast : (m : ℝ) = (2 : ℝ) ^ (l : ℝ) := by rw [hm]; push_cast; rw [Real.rpow_natCast]
  have hsplit : -(Real.log 2 / (B : ℝ)) * ((l : ℝ) * (B : ℝ) + (c / 3200) * (B : ℝ)) =
      -(Real.log 2 / (B : ℝ)) * ((l : ℝ) * (B : ℝ)) +
      -(Real.log 2 / (B : ℝ)) * ((c / 3200) * (B : ℝ)) := by ring
  rw [hm_cast, hsplit, exp_add, exp_neg_dyadic hB_pos, exp_neg_dyadic hB_pos,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, add_neg_cancel_left, neg_div]

private theorem cert_exp_nat_shift {p l m : ℕ} [NeZero p] (hm : m = 2 ^ l) (c : ℕ) :
    let B : ℕ := 3200 * p ^ m
    (m : ℝ) * exp (-(Real.log 2 / (B : ℝ)) * (((3200 * l + c) * p ^ m : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(c : ℝ) / 3200) := by
  intro B
  convert cert_exp_shift (p := p) hm (c : ℝ) using 2
  dsimp [B]; push_cast; ring

private theorem cert_block1_excess {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    meanExcess p m (Real.log 2 / (B : ℝ)) ((3200 * l + 7800) * A) ≤
      ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) := by
  intro A B
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hA1000 : 1000 ≤ A := by
    have h1 : 2 ^ 64 ≤ p ^ m :=
      (Nat.pow_le_pow_left hp2 64).trans (Nat.pow_le_pow_right (by omega) hm64)
    have h2 : 1000 ≤ 2 ^ 64 := by norm_num
    omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_min : (3200000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 3200000 ≤ B by omega)
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hln2_lo : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 ≤ 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hβ : 0 < β := by positivity
  have hβ_le : β ≤ 693147181 / 1000000000 / 3200000 := by dsimp [β]; gcongr
  have hqL_u := cert_qL_u
  have hqL_l := cert_qL_l
  refine (meanExcess_le_cubic hm64 hβ (hβ_le.trans (by norm_num)) _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hqL_eq : (m : ℝ) * exp (-β * (((3200 * l + 7800) * A : ℕ) : ℝ)) = (2 : ℝ) ^ (-(39 : ℝ) / 16) := by
    have h1 := cert_exp_nat_shift (p := p) hm 7800
    dsimp [β, B, A] at h1 ⊢; rw [h1]; congr 1; norm_num
  rw [hqL_eq]
  set qL : ℝ := (2 : ℝ) ^ (-(39 : ℝ) / 16)
  have hqL_pos : 0 ≤ qL := Real.rpow_nonneg two_pos.le _
  have h1b : (1 - 693147181 / 1000000000 / 3200000 : ℝ) ≤ 1 - β := by linarith
  have hnum : qL - (63 / 64 : ℝ) * (1 - β) * qL ^ 2 / 4 + qL ^ 3 / 18 ≤
      (18461 / 100000 : ℝ) -
      (63 / 64 : ℝ) * (1 - 693147181 / 1000000000 / 3200000) * (923 / 5000) ^ 2 / 4 +
      (18461 / 100000) ^ 3 / 18 := by
    have hsq : (923 / 5000 : ℝ) ^ 2 ≤ qL ^ 2 := by nlinarith
    have hcb : qL ^ 3 ≤ (18461 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ hqL_pos hqL_u 3
    have hmid : (63 / 64 : ℝ) * (1 - 693147181 / 1000000000 / 3200000) * (923 / 5000) ^ 2 / 4 ≤
        (63 / 64 : ℝ) * (1 - β) * qL ^ 2 / 4 := by
      have hmul := mul_le_mul h1b hsq (by norm_num) (by linarith)
      nlinarith
    linarith
  have hdiv : (qL - (63 / 64 : ℝ) * (1 - β) * qL ^ 2 / 4 + qL ^ 3 / 18) / β =
      (qL - (63 / 64 : ℝ) * (1 - β) * qL ^ 2 / 4 + qL ^ 3 / 18) / Real.log 2 * (B : ℝ) := by
    dsimp [β]; field_simp [hB_pos.ne', (Real.log_pos one_lt_two).ne']
  rw [hdiv]
  apply mul_le_mul_of_nonneg_right _ hB_pos.le
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have hcheck : (18461 / 100000 : ℝ) -
      (63 / 64 : ℝ) * (1 - 693147181 / 1000000000 / 3200000) * (923 / 5000) ^ 2 / 4 +
      (18461 / 100000) ^ 3 / 18 ≤ (1019 / 4000 : ℝ) * (693147180 / 1000000000) := by norm_num
  nlinarith

private theorem cert_block2_deficit {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    meanDeficit p m (Real.log 2 / (B : ℝ)) ((3200 * l + 7800) * A) ≤
      ofReal ((185985 / 100000 : ℝ) * (B : ℝ)) := by
  intro A B
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hA_pos : 0 < A := NeZero.pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hβ : 0 < β := by positivity
  have hln2_hi : Real.log 2 ≤ 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hBlock1 := cert_block1_excess (p := p) hl hm
  have hbal := meanDeficit_add_meanHigherWeight (p := p) (m := m) hβ ((3200 * l + 7800) * A)
  have hHW_ge : ofReal (((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ)) ≤
      meanHigherWeight p m β := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (meanHigherWeight_ge hp2 m hβ)
    have hH := harmonicReal_sub_log_ge_64 hm64
    have hlogm : Real.log (m : ℝ) = (l : ℝ) * Real.log 2 := by
      rw [hm]; push_cast; rw [Real.log_pow]
    have hdiv : harmonicReal m / β = harmonicReal m / Real.log 2 * (B : ℝ) := by
      dsimp [β]; field_simp [hB_pos.ne', (Real.log_pos one_lt_two).ne']
    have hA_eq : ((p : ℝ) ^ m) = (1 / 3200 : ℝ) * (B : ℝ) := by
      dsimp [B, A]; push_cast; ring
    rw [hdiv, hA_eq]
    have hH_div : (l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) ≤
        harmonicReal m / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      have : (577195 / 1000000 : ℝ) / (693147181 / 1000000000) * Real.log 2 ≤ 577195 / 1000000 := by
        nlinarith
      linarith
    nlinarith
  have hL_cast : (((3200 * l + 7800) * A : ℕ) : ℝ≥0∞) = ofReal (((l : ℝ) + 39 / 16) * (B : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]; congr 1; dsimp [B]; push_cast; ring
  have hsum_le : meanDeficit p m β ((3200 * l + 7800) * A) +
      ofReal (((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ)) ≤
      ofReal ((185985 / 100000 : ℝ) * (B : ℝ)) +
      ofReal (((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ)) := by
    calc meanDeficit p m β ((3200 * l + 7800) * A) +
          ofReal (((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ))
        ≤ meanDeficit p m β ((3200 * l + 7800) * A) + meanHigherWeight p m β := by gcongr
      _ = (((3200 * l + 7800) * A : ℕ) : ℝ≥0∞) + meanExcess p m β ((3200 * l + 7800) * A) := hbal
      _ ≤ ofReal (((l : ℝ) + 39 / 16) * (B : ℝ)) + ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) := by
          rw [hL_cast]; gcongr
      _ = ofReal ((((l : ℝ) + 39 / 16) + 1019 / 4000) * (B : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ofReal ((185985 / 100000 + ((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200)) * (B : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hc : (39 / 16 : ℝ) + 1019 / 4000 ≤
              185985 / 100000 + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200 := by norm_num
          nlinarith
      _ = ofReal ((185985 / 100000 : ℝ) * (B : ℝ)) +
          ofReal (((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ)) := by
          have hnn1 : 0 ≤ ((l : ℝ) + (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200) * (B : ℝ) := by
            have h1 : (0 : ℝ) ≤ (577195 / 1000000 : ℝ) / (693147181 / 1000000000) - 1 / 3200 := by norm_num
            have h2 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
            nlinarith
          rw [← ENNReal.ofReal_add (by positivity) hnn1]
          congr 1; ring
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum_le

private theorem cert_block3_pole {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    let β : ℝ := Real.log 2 / (B : ℝ)
    ofReal ((max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m) *
      ofReal (((m : ℝ) * exp (-β * (((3200 * l + 6900) * A : ℕ) : ℝ))) *
          (logTail2 (exp (-β * ((900 * A : ℕ) : ℝ))) / β +
            exp (-β * ((900 * A : ℕ) : ℝ)) ^ 2 / (1 - exp (-β * ((900 * A : ℕ) : ℝ)))) -
        (63 / 64 : ℝ) * ((m : ℝ) * exp (-β * (((3200 * l + 6900) * A : ℕ) : ℝ))) ^ 2 *
          logTail2 (exp (-β * ((900 * A : ℕ) : ℝ)) ^ 2) / (4 * β) +
        ((m : ℝ) * exp (-β * (((3200 * l + 6900) * A : ℕ) : ℝ))) ^ 3 *
          (logTail2 (exp (-β * ((900 * A : ℕ) : ℝ)) ^ 3) / (18 * β) +
            exp (-β * ((900 * A : ℕ) : ℝ)) ^ 6 / (6 * (1 - exp (-β * ((900 * A : ℕ) : ℝ)) ^ 3)))) ≤
    ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) := by
  intro A B β
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hm1 : 1 ≤ m := by omega
  have hA1000 : 1000 ≤ A := by
    have h1 : 2 ^ 64 ≤ p ^ m :=
      (Nat.pow_le_pow_left hp2 64).trans (Nat.pow_le_pow_right (by omega) hm64)
    have h2 : 1000 ≤ 2 ^ 64 := by norm_num
    omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_min : (3200000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 3200000 ≤ B by omega)
  have hln2_lo : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 ≤ 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hβ : 0 < β := by positivity
  have hqD_u := cert_qD_u
  have hqD_l := cert_qD_l
  have hz_u := cert_z_u
  have hz_l := cert_z_l
  have hqML_l := cert_qML_l
  have hp2_le : (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m ≤
      1 - (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 + ((529 / 25000) * (3200 / 3201) ^ 2) ^ 2 / 2 := by
    have harg_le : (((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m ≤
        (l : ℝ) * (B : ℝ) + ((17802 : ℝ) / 3200) * (B : ℝ) := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
      have hpm : (p : ℝ) ^ m = (A : ℝ) := by dsimp [A]; push_cast; rfl
      rw [hpm]; dsimp [B]; push_cast; linarith
    have hexp_ge : ((529 / 25000 : ℝ) * (3200 / 3201) ^ 2) / (m : ℝ) ≤
        exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)) := by
      have hm_pos : (0 : ℝ) < m := by positivity
      rw [div_le_iff₀' hm_pos]
      have h1 : (m : ℝ) * exp (-β * ((l : ℝ) * (B : ℝ) + ((17802 : ℝ) / 3200) * (B : ℝ))) ≤
          (m : ℝ) * exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [harg_le])) hm_pos.le
      have h2 : (m : ℝ) * exp (-β * ((l : ℝ) * (B : ℝ) + ((17802 : ℝ) / 3200) * (B : ℝ))) =
          (2 : ℝ) ^ (-(89 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 := by
        have hs := cert_exp_shift (p := p) hm 17802
        dsimp [β, B, A] at hs ⊢; rw [hs]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; norm_num
      have h3 : (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 ≤
          (2 : ℝ) ^ (-(89 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 :=
        mul_le_mul hqML_l (pow_le_pow_left₀ (by norm_num) sh1_lo_le_rpow 2) (by norm_num)
          (Real.rpow_nonneg two_pos.le _)
      linarith
    set x0 : ℝ := ((529 / 25000 : ℝ) * (3200 / 3201) ^ 2) / (m : ℝ)
    have hx0_nn : 0 ≤ x0 := by positivity
    have hx0_le1 : x0 ≤ 1 := by
      dsimp [x0]; rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := mod_cast hm1
      have : (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 ≤ 1 := by norm_num
      linarith
    have hmax : max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m))) ≤ 1 - x0 :=
      max_le (by linarith) (by linarith)
    calc (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m
        ≤ (1 - x0) ^ m := pow_le_pow_left₀ (le_max_left _ _) hmax m
      _ ≤ 1 - (m : ℝ) * x0 + (m : ℝ) * ((m : ℝ) - 1) / 2 * x0 ^ 2 :=
          one_sub_pow_le_quad hx0_nn hx0_le1 m
      _ ≤ 1 - (m : ℝ) * x0 + ((m : ℝ) * x0) ^ 2 / 2 := by
          have : (m : ℝ) * ((m : ℝ) - 1) / 2 * x0 ^ 2 ≤ ((m : ℝ) * x0) ^ 2 / 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg x0, Nat.cast_nonneg (α := ℝ) m]
          linarith
      _ = 1 - (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 +
          ((529 / 25000 : ℝ) * (3200 / 3201) ^ 2) ^ 2 / 2 := by
          have hmx : (m : ℝ) * x0 = (529 / 25000 : ℝ) * (3200 / 3201) ^ 2 := by
            dsimp [x0]; field_simp [(show (m : ℝ) ≠ 0 by positivity)]
          rw [hmx]
  have hqD_eq : (m : ℝ) * exp (-β * (((3200 * l + 6900) * A : ℕ) : ℝ)) = (2 : ℝ) ^ (-(69 : ℝ) / 32) := by
    have h1 := cert_exp_nat_shift (p := p) hm 6900
    dsimp [β, B, A] at h1 ⊢; rw [h1]; congr 1; norm_num
  have hz_eq : exp (-β * ((900 * A : ℕ) : ℝ)) = (2 : ℝ) ^ (-(9 : ℝ) / 32) := by
    have : -β * ((900 * A : ℕ) : ℝ) = -(Real.log 2 / (B : ℝ)) * ((9 / 32 : ℝ) * (B : ℝ)) := by
      dsimp [β, B]; push_cast; ring
    rw [this, exp_neg_dyadic hB_pos]; congr 1; norm_num
  rw [hqD_eq, hz_eq]
  set qD : ℝ := (2 : ℝ) ^ (-(69 : ℝ) / 32)
  set z : ℝ := (2 : ℝ) ^ (-(9 : ℝ) / 32)
  have hqD0 : 0 ≤ qD := Real.rpow_nonneg two_pos.le _
  have hz0 : 0 ≤ z := Real.rpow_nonneg two_pos.le _
  have hS1 : logTail2 z ≤ 90823 / 100000 :=
    (logTail2_mono hz0 hz_u (by norm_num)).trans logTail2_S1_le
  have hS2 : (1416 / 3125 : ℝ) ≤ logTail2 (z ^ 2) := by
    have hz2 : (67711 / 100000 : ℝ) ≤ z ^ 2 := by
      calc (67711 / 100000 : ℝ) ≤ (82287 / 100000 : ℝ) ^ 2 := by norm_num
        _ ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz_l 2
    have hz2_lt : z ^ 2 < 1 := by
      have : z ^ 2 ≤ (5143 / 6250 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz_u 2
      linarith [show (5143 / 6250 : ℝ) ^ 2 < 1 by norm_num]
    exact logTail2_S2_ge.trans (logTail2_mono (by norm_num) hz2 hz2_lt)
  have hS3 : logTail2 (z ^ 3) ≤ 5149 / 20000 := by
    have hz3 : z ^ 3 ≤ 5572 / 10000 := by
      calc z ^ 3 ≤ (5143 / 6250 : ℝ) ^ 3 := pow_le_pow_left₀ hz0 hz_u 3
        _ ≤ 5572 / 10000 := by norm_num
    exact (logTail2_mono (pow_nonneg hz0 3) hz3 (by norm_num)).trans logTail2_S3_le
  have hG1 : z ^ 2 / (1 - z) ≤ (5143 / 6250 : ℝ) ^ 2 / (1 - 5143 / 6250) := by
    have h1 : 0 < 1 - (5143 / 6250 : ℝ) := by norm_num
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hz0 hz_u 2) h1 (by linarith)
  have hG3 : z ^ 6 / (6 * (1 - z ^ 3)) ≤ (5143 / 6250 : ℝ) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) := by
    have h1 : 0 < 6 * (1 - (5143 / 6250 : ℝ) ^ 3) := by norm_num
    have hz3 : z ^ 3 ≤ (5143 / 6250 : ℝ) ^ 3 := pow_le_pow_left₀ hz0 hz_u 3
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hz0 hz_u 6) h1 (by linarith)
  have hinvβ_u : 1 / β ≤ (B : ℝ) / (693147180 / 1000000000) := by
    dsimp [β]; rw [one_div_div]; gcongr
  have hinvβ_l : (B : ℝ) / (693147181 / 1000000000) ≤ 1 / β := by
    dsimp [β]; rw [one_div_div]; gcongr
  have h1B : (1 : ℝ) ≤ (B : ℝ) / 3200000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have ht1 : qD * (logTail2 z / β + z ^ 2 / (1 - z)) ≤
      (11217 / 50000 : ℝ) * ((90823 / 100000) / (693147180 / 1000000000) +
        (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000) * (B : ℝ) := by
    have ha : logTail2 z / β ≤ (90823 / 100000) / (693147180 / 1000000000) * (B : ℝ) := by
      rw [div_eq_mul_one_div (logTail2 z)]
      have := mul_le_mul hS1 hinvβ_u (by positivity) (by norm_num)
      linarith [show (90823 / 100000 : ℝ) * ((B : ℝ) / (693147180 / 1000000000)) =
          (90823 / 100000) / (693147180 / 1000000000) * (B : ℝ) by ring]
    have hb : z ^ 2 / (1 - z) ≤ (5143 / 6250 : ℝ) ^ 2 / (1 - 5143 / 6250) / 3200000 * (B : ℝ) := by
      have := mul_le_mul hG1 h1B (by norm_num) (by norm_num)
      linarith [show ((5143 / 6250 : ℝ) ^ 2 / (1 - 5143 / 6250)) * ((B : ℝ) / 3200000) =
          (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000 * (B : ℝ) by ring]
    have hab : logTail2 z / β + z ^ 2 / (1 - z) ≤
        ((90823 / 100000) / (693147180 / 1000000000) +
          (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000) * (B : ℝ) := by linarith
    have hnn : 0 ≤ logTail2 z / β + z ^ 2 / (1 - z) := by
      have hlt1 : 0 < 1 - z := by linarith [show (5143 / 6250 : ℝ) < 1 by norm_num]
      have hl0 : 0 ≤ logTail2 z := tsum_nonneg fun _ ↦ by positivity
      positivity
    have := mul_le_mul hqD_u hab hnn (by norm_num)
    linarith [show (11217 / 50000 : ℝ) * (((90823 / 100000) / (693147180 / 1000000000) +
        (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000) * (B : ℝ)) =
        (11217 / 50000 : ℝ) * ((90823 / 100000) / (693147180 / 1000000000) +
        (5143 / 6250) ^ 2 / (1 - 5143 / 6250) / 3200000) * (B : ℝ) by ring]
  have ht2 : (63 / 64 : ℝ) * (22433 / 100000) ^ 2 * (1416 / 3125) /
        (4 * (693147181 / 1000000000)) * (B : ℝ) ≤
      (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) := by
    have hq2 : (22433 / 100000 : ℝ) ^ 2 ≤ qD ^ 2 := pow_le_pow_left₀ (by norm_num) hqD_l 2
    have hmul1 : (22433 / 100000 : ℝ) ^ 2 * (1416 / 3125) ≤ qD ^ 2 * logTail2 (z ^ 2) :=
      mul_le_mul hq2 hS2 (by norm_num) (sq_nonneg qD)
    have hmul2 : ((22433 / 100000 : ℝ) ^ 2 * (1416 / 3125)) * ((B : ℝ) / (693147181 / 1000000000)) ≤
        (qD ^ 2 * logTail2 (z ^ 2)) * (1 / β) :=
      mul_le_mul hmul1 hinvβ_l (by positivity) (by
        have : 0 ≤ logTail2 (z ^ 2) := tsum_nonneg fun _ ↦ by positivity
        positivity)
    linarith [show (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) =
        (63 / 256 : ℝ) * ((qD ^ 2 * logTail2 (z ^ 2)) * (1 / β)) by ring,
      show (63 / 64 : ℝ) * (22433 / 100000) ^ 2 * (1416 / 3125) /
          (4 * (693147181 / 1000000000)) * (B : ℝ) =
        (63 / 256 : ℝ) * (((22433 / 100000) ^ 2 * (1416 / 3125)) * ((B : ℝ) / (693147181 / 1000000000))) by ring]
  have ht3 : qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3))) ≤
      (11217 / 50000 : ℝ) ^ 3 * ((5149 / 20000) / (18 * (693147180 / 1000000000)) +
        (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000) * (B : ℝ) := by
    have ha : logTail2 (z ^ 3) / (18 * β) ≤
        (5149 / 20000) / (18 * (693147180 / 1000000000)) * (B : ℝ) := by
      have := mul_le_mul hS3 hinvβ_u (by positivity) (by norm_num)
      linarith [show logTail2 (z ^ 3) / (18 * β) = (1 / 18 : ℝ) * (logTail2 (z ^ 3) * (1 / β)) by ring,
        show (5149 / 20000 : ℝ) / (18 * (693147180 / 1000000000)) * (B : ℝ) =
          (1 / 18 : ℝ) * ((5149 / 20000) * ((B : ℝ) / (693147180 / 1000000000))) by ring]
    have hb : z ^ 6 / (6 * (1 - z ^ 3)) ≤
        (5143 / 6250 : ℝ) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000 * (B : ℝ) := by
      have := mul_le_mul hG3 h1B (by norm_num) (by norm_num)
      linarith [show ((5143 / 6250 : ℝ) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3))) * ((B : ℝ) / 3200000) =
          (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000 * (B : ℝ) by ring]
    have hab : logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3)) ≤
        ((5149 / 20000) / (18 * (693147180 / 1000000000)) +
          (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000) * (B : ℝ) := by linarith
    have hnn : 0 ≤ logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3)) := by
      have hz3 : z ^ 3 ≤ (5143 / 6250 : ℝ) ^ 3 := pow_le_pow_left₀ hz0 hz_u 3
      have hlt1 : 0 < 1 - z ^ 3 := by linarith [show (5143 / 6250 : ℝ) ^ 3 < 1 by norm_num]
      have hl0 : 0 ≤ logTail2 (z ^ 3) := tsum_nonneg fun _ ↦ by positivity
      positivity
    have hq3 : qD ^ 3 ≤ (11217 / 50000 : ℝ) ^ 3 := pow_le_pow_left₀ hqD0 hqD_u 3
    have := mul_le_mul hq3 hab hnn (by norm_num)
    linarith [show (11217 / 50000 : ℝ) ^ 3 * (((5149 / 20000) / (18 * (693147180 / 1000000000)) +
        (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000) * (B : ℝ)) =
        (11217 / 50000 : ℝ) ^ 3 * ((5149 / 20000) / (18 * (693147180 / 1000000000)) +
        (5143 / 6250) ^ 6 / (6 * (1 - (5143 / 6250) ^ 3)) / 3200000) * (B : ℝ) by ring]
  rw [← ENNReal.ofReal_mul (pow_nonneg (le_max_left _ _) m)]
  apply ENNReal.ofReal_le_ofReal
  have hp2_le' : (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m ≤ cert_P2_c :=
    hp2_le
  have hS_le : qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
      (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
      qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3))) ≤ cert_S_c * (B : ℝ) := by
    rw [cert_S_c]; linarith
  have hP2S : cert_P2_c * cert_S_c ≤ 28011 / 100000 := cert_block3_const_le
  have hP2_nn : 0 ≤ (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m :=
    pow_nonneg (le_max_left _ _) m
  calc (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m *
        (qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
          (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
          qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3))))
      ≤ cert_P2_c * (cert_S_c * (B : ℝ)) := by
        by_cases hneg : 0 ≤ qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
            (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
            qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3)))
        · exact mul_le_mul hp2_le' hS_le hneg cert_P2_c_nonneg
        · push Not at hneg
          have h01 : (max 0 (1 - exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m *
              (qD * (logTail2 z / β + z ^ 2 / (1 - z)) -
                (63 / 64 : ℝ) * qD ^ 2 * logTail2 (z ^ 2) / (4 * β) +
                qD ^ 3 * (logTail2 (z ^ 3) / (18 * β) + z ^ 6 / (6 * (1 - z ^ 3)))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hP2_nn hneg.le
          have h02 : 0 ≤ cert_P2_c * (cert_S_c * (B : ℝ)) :=
            mul_nonneg cert_P2_c_nonneg (mul_nonneg cert_S_c_nonneg hB_pos.le)
          linarith
    _ = (cert_P2_c * cert_S_c) * (B : ℝ) := by ring
    _ ≤ (28011 / 100000 : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hP2S hB_pos.le

private theorem cert_block4_excess_ML {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    ofReal ((607 / 20000 : ℝ) * (B : ℝ)) ≤
      meanExcess p m (Real.log 2 / (B : ℝ)) ((3200 * l + 17799) * A) := by
  intro A B
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hm1 : 1 ≤ m := by omega
  have hA1000 : 1000 ≤ A := by
    have h1 : 2 ^ 64 ≤ p ^ m :=
      (Nat.pow_le_pow_left hp2 64).trans (Nat.pow_le_pow_right (by omega) hm64)
    have h2 : 1000 ≤ 2 ^ 64 := by norm_num
    omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_min : (3200000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 3200000 ≤ B by omega)
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hln2_lo : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 ≤ 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hβ : 0 < β := by positivity
  have hqML_u := cert_qML_u
  have hqML_l := cert_qML_l
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (meanExcess_ge_quad hp2 hm1 hβ ((3200 * l + 17799) * A))
  have hqML_eq : (m : ℝ) * exp (-β * ((((3200 * l + 17799) * A : ℕ) : ℝ) + 2 * (p : ℝ) ^ m)) =
      (2 : ℝ) ^ (-(89 : ℝ) / 16) * (2 : ℝ) ^ (-(1 : ℝ) / 3200) := by
    have harg : ((((3200 * l + 17799) * A : ℕ) : ℝ) + 2 * (p : ℝ) ^ m) =
        (l : ℝ) * (B : ℝ) + ((17801 : ℝ) / 3200) * (B : ℝ) := by
      have hpm : (p : ℝ) ^ m = (A : ℝ) := by dsimp [A]; push_cast; rfl
      rw [hpm]; dsimp [B]; push_cast; ring
    rw [harg]
    have hs := cert_exp_shift (p := p) hm 17801
    dsimp [β, B, A] at hs ⊢; rw [hs, ← Real.rpow_add two_pos]; congr 1; norm_num
  rw [hqML_eq]
  set qS : ℝ := (2 : ℝ) ^ (-(89 : ℝ) / 16) * (2 : ℝ) ^ (-(1 : ℝ) / 3200)
  have hqS_lo : (529 / 25000 : ℝ) * (3200 / 3201) ≤ qS :=
    mul_le_mul hqML_l sh1_lo_le_rpow (by norm_num) (Real.rpow_nonneg two_pos.le _)
  have hqS_hi : qS ≤ 2117 / 100000 := by
    have hle1 : (2 : ℝ) ^ (-(1 : ℝ) / 3200) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
    calc qS ≤ (2 : ℝ) ^ (-(89 : ℝ) / 16) * 1 := mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg two_pos.le _)
      _ ≤ 2117 / 100000 := by linarith
  have hinvβ_l : (B : ℝ) / (693147181 / 1000000000) ≤ 1 / β := by dsimp [β]; rw [one_div_div]; gcongr
  have hinvβ_u : 1 / β ≤ (B : ℝ) / (693147180 / 1000000000) := by dsimp [β]; rw [one_div_div]; gcongr
  have h1B : (1 : ℝ) ≤ (B : ℝ) / 3200000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have ht1 : ((529 / 25000 : ℝ) * (3200 / 3201)) *
      (1 / (693147181 / 1000000000) - 1 / (2 * 3200000)) * (B : ℝ) ≤ qS * (1 / β - 1 / 2) := by
    have hfac : (1 / (693147181 / 1000000000) - 1 / (2 * 3200000) : ℝ) * (B : ℝ) ≤ 1 / β - 1 / 2 := by
      linarith [show (B : ℝ) / (693147181 / 1000000000) - (1 / 2 : ℝ) * ((B : ℝ) / 3200000) =
          (1 / (693147181 / 1000000000) - 1 / (2 * 3200000)) * (B : ℝ) by ring]
    have hfac_nn : 0 ≤ (1 / (693147181 / 1000000000) - 1 / (2 * 3200000) : ℝ) * (B : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (693147181 / 1000000000) - 1 / (2 * 3200000) := by norm_num
      positivity
    have := mul_le_mul hqS_lo hfac hfac_nn (by positivity)
    linarith [show ((529 / 25000 : ℝ) * (3200 / 3201)) *
        ((1 / (693147181 / 1000000000) - 1 / (2 * 3200000)) * (B : ℝ)) =
        ((529 / 25000 : ℝ) * (3200 / 3201)) *
        (1 / (693147181 / 1000000000) - 1 / (2 * 3200000)) * (B : ℝ) by ring]
  have ht2 : qS ^ 2 / (4 * β) ≤ (2117 / 100000 : ℝ) ^ 2 / (4 * (693147180 / 1000000000)) * (B : ℝ) := by
    have hq2 : qS ^ 2 ≤ (2117 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hqS_hi 2
    have := mul_le_mul hq2 hinvβ_u (by positivity) (by norm_num)
    linarith [show qS ^ 2 / (4 * β) = (1 / 4 : ℝ) * (qS ^ 2 * (1 / β)) by ring,
      show (2117 / 100000 : ℝ) ^ 2 / (4 * (693147180 / 1000000000)) * (B : ℝ) =
        (1 / 4 : ℝ) * ((2117 / 100000) ^ 2 * ((B : ℝ) / (693147180 / 1000000000))) by ring]
  have hc : (607 / 20000 : ℝ) ≤ ((529 / 25000 : ℝ) * (3200 / 3201)) *
      (1 / (693147181 / 1000000000) - 1 / (2 * 3200000)) -
      (2117 / 100000 : ℝ) ^ 2 / (4 * (693147180 / 1000000000)) := by norm_num
  nlinarith

private theorem cert_block5_trim_save {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    let L_w : ℕ := (3200 * l + 7800) * A
    let Delta_w : ℕ := 9999 * A
    ofReal ((2 * (607 / 20000 : ℝ) + 997 / 100000) * (B : ℝ)) ≤
      gibbsMean₂ p m (Real.log 2 / (B : ℝ))
        (fun u₀ u₁ ↦ ((((u₀ - L_w) + (u₁ - L_w)) - Delta_w : ℕ) : ℝ≥0∞)) := by
  intro A B L_w Delta_w
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hm1 : 1 ≤ m := by omega
  have hA_pos : 0 < A := NeZero.pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hβ : 0 < β := by positivity
  have hBlock4 := cert_block4_excess_ML (p := p) hl hm
  have hqL_l := cert_qL_l
  have hqML_l := cert_qML_l
  have hr8_l := cert_r8_l
  have hr8inv_lo := cert_r8inv_lo
  let u_grid : ℕ → ℕ := fun k ↦ 400 * k * A
  have hpt (u₀ u₁ : ℕ) :
      ((u₀ - (L_w + Delta_w) : ℕ) : ℝ≥0∞) + ((u₁ - (L_w + Delta_w) : ℕ) : ℝ≥0∞) +
        ∑ j ∈ Finset.range 24,
          ((400 * A : ℕ) : ℝ≥0∞) *
            (if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then (1 : ℝ≥0∞) else 0) *
            (if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0) ≤
      ((((u₀ - L_w) + (u₁ - L_w)) - Delta_w : ℕ) : ℝ≥0∞) := by
    have hstep := pointwise_trim_excess_ge (u₀ - L_w) (u₁ - L_w) Delta_w 24 u_grid
      (by simp [u_grid])
      (fun k _ ↦ Nat.mul_le_mul_right A (by omega))
      (Nat.mul_le_mul_right A (by omega))
    have hcast : ((u₀ - L_w - Delta_w : ℕ) : ℝ≥0∞) + ((u₁ - L_w - Delta_w : ℕ) : ℝ≥0∞) +
        ∑ j ∈ Finset.range 24,
          ((if u_grid (j + 1) ≤ u₀ - L_w ∧ Delta_w - u_grid j ≤ u₁ - L_w
            then u_grid (j + 1) - u_grid j else 0 : ℕ) : ℝ≥0∞) ≤
        ((((u₀ - L_w) + (u₁ - L_w)) - Delta_w : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hstep
    refine le_trans ?_ hcast
    have h1 : u₀ - (L_w + Delta_w) = u₀ - L_w - Delta_w := by omega
    have h2 : u₁ - (L_w + Delta_w) = u₁ - L_w - Delta_w := by omega
    rw [h1, h2]
    gcongr with j hj
    have hj24 : j < 24 := Finset.mem_range.mp hj
    have hdu : u_grid (j + 1) - u_grid j = 400 * A := by
      dsimp [u_grid]; rw [← Nat.sub_mul]; exact congrArg (· * A) (by omega)
    have hle_D : u_grid j ≤ Delta_w := Nat.mul_le_mul_right A (by omega)
    rw [hdu]
    split_ifs with h1 h2 h3
    · simp
    · exfalso; apply h3
      have h1' : L_w + u_grid (j + 1) ≤ u₀ := by exact_mod_cast h1
      have h2' : L_w + Delta_w - u_grid j ≤ u₁ := by exact_mod_cast h2
      constructor <;> omega
    all_goals simp
  have hmean_ge := gibbsMean₂_mono (p := p) (m := m) (β := β) hpt
  rw [gibbsMean₂_add, gibbsMean₂_add, gibbsMean₂_fst hβ, gibbsMean₂_snd hβ,
      gibbsMean₂_finset_sum] at hmean_ge
  set a1 : ℝ := (923 / 5000) * (3200 / 3201) ^ 2
  set a2 : ℝ := (529 / 25000) * (3200 / 3201)
  set r : ℝ := 917 / 1000
  set R : ℝ := 2181 / 2000
  have hcross_term : ∀ j ∈ Finset.range 24,
      ofReal ((1 / 8 : ℝ) * (B : ℝ) *
        (((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
          (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2))) ≤
      gibbsMean₂ p m β (fun u₀ u₁ ↦
        ((400 * A : ℕ) : ℝ≥0∞) *
          (if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then (1 : ℝ≥0∞) else 0) *
          (if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) := by
    intro j hj
    have hj24 : j < 24 := Finset.mem_range.mp hj
    have hsep : gibbsMean₂ p m β (fun u₀ u₁ ↦
          ((400 * A : ℕ) : ℝ≥0∞) *
            (if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then (1 : ℝ≥0∞) else 0) *
            (if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) =
        ((400 * A : ℕ) : ℝ≥0∞) *
          (gibbsMean p m β (fun u₀ ↦ if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then 1 else 0)) *
          (gibbsMean p m β (fun u₁ ↦ if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then 1 else 0)) := by
      rw [gibbsMean₂_mul_sep, gibbsMean_const_mul]
    rw [hsep]
    have h400 : ((400 * A : ℕ) : ℝ≥0∞) = ofReal ((1 / 8 : ℝ) * (B : ℝ)) := by
      rw [← ENNReal.ofReal_natCast]; congr 1; dsimp [B]; push_cast; ring
    set q1 : ℝ := (m : ℝ) * exp (-β * ((((L_w + 400 * (j + 1) * A : ℕ) : ℝ)) + 2 * (p : ℝ) ^ m))
    have hq1_eq : q1 = (2 : ℝ) ^ (-(39 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 *
        ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (j + 1) := by
      dsimp [q1]
      have harg : ((((L_w + 400 * (j + 1) * A : ℕ) : ℝ)) + 2 * (p : ℝ) ^ m) =
          (l : ℝ) * (B : ℝ) + ((7802 + 400 * (j + 1 : ℕ) : ℝ) / 3200) * (B : ℝ) := by
        have hpm : (p : ℝ) ^ m = (A : ℝ) := by dsimp [A]; push_cast; rfl
        rw [hpm]; dsimp [L_w, B]; push_cast; ring
      rw [harg]
      have hs := cert_exp_shift (p := p) hm (7802 + 400 * (j + 1 : ℕ) : ℝ)
      dsimp [β, B, A] at hs ⊢; rw [hs]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3200)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 8)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hq1_lo : (a1 * r) * r ^ j ≤ q1 := by
      rw [hq1_eq, show (a1 * r) * r ^ j = a1 * r ^ (j + 1) by rw [pow_succ']; ring]
      dsimp [a1, r]
      exact mul_le_mul
        (mul_le_mul hqL_l (pow_le_pow_left₀ (by norm_num) sh1_lo_le_rpow 2) (by norm_num)
          (Real.rpow_nonneg two_pos.le _))
        (pow_le_pow_left₀ (by norm_num) hr8_l (j + 1)) (by positivity) (by positivity)
    have hq1_le1 : q1 ≤ 1 := by
      rw [hq1_eq]
      have h1 : (2 : ℝ) ^ (-(39 : ℝ) / 16) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
      have h2 : ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 ≤ 1 :=
        pow_le_one₀ (Real.rpow_nonneg two_pos.le _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
      have h3 : ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (j + 1) ≤ 1 :=
        pow_le_one₀ (Real.rpow_nonneg two_pos.le _) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
      calc (2 : ℝ) ^ (-(39 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 * ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (j + 1)
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
        _ = 1 := by ring
    set q2 : ℝ := (m : ℝ) * exp (-β * ((((L_w + Delta_w - 400 * j * A : ℕ) : ℝ)) + 2 * (p : ℝ) ^ m))
    have hq2_eq : q2 = (2 : ℝ) ^ (-(89 : ℝ) / 16) * (2 : ℝ) ^ (-(1 : ℝ) / 3200) *
        ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ j := by
      dsimp [q2]
      have hsub_nat : L_w + Delta_w - 400 * j * A = (3200 * l + 17799 - 400 * j) * A :=
        calc L_w + Delta_w - 400 * j * A
            = ((3200 * l + 7800) + 9999 - 400 * j) * A := by
                dsimp [L_w, Delta_w]; rw [← Nat.add_mul, ← Nat.sub_mul]
          _ = (3200 * l + 17799 - 400 * j) * A := congrArg (· * A) (by omega)
      have harg : ((((L_w + Delta_w - 400 * j * A : ℕ) : ℝ)) + 2 * (p : ℝ) ^ m) =
          (l : ℝ) * (B : ℝ) + (((17801 : ℝ) - 400 * (j : ℝ)) / 3200) * (B : ℝ) := by
        rw [hsub_nat]
        have hpm : (p : ℝ) ^ m = (A : ℝ) := by dsimp [A]; push_cast; rfl
        rw [hpm]; dsimp [B]
        have hjle : 400 * j ≤ 3200 * l + 17799 := by omega
        push_cast [Nat.cast_sub hjle]; ring
      rw [harg]
      have hs := cert_exp_shift (p := p) hm ((17801 : ℝ) - 400 * (j : ℝ))
      dsimp [β, B, A] at hs ⊢; rw [hs]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring
    have hq2_lo : a2 * R ^ j ≤ q2 := by
      rw [hq2_eq]; dsimp [a2, R]
      exact mul_le_mul
        (mul_le_mul hqML_l sh1_lo_le_rpow (by norm_num) (Real.rpow_nonneg two_pos.le _))
        (pow_le_pow_left₀ (by norm_num) hr8inv_lo j) (by positivity) (by positivity)
    have hq2_le1 : q2 ≤ 1 := by
      rw [hq2_eq]
      have h1 : (2 : ℝ) ^ (-(89 : ℝ) / 16) * (2 : ℝ) ^ (-(1 : ℝ) / 3200) *
          ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ j = (2 : ℝ) ^ (-(89 : ℝ) / 16 - 1 / 3200 + (j : ℝ) / 8) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; ring
      rw [h1]
      have hj' : (j : ℝ) ≤ 23 := mod_cast (show j ≤ 23 by omega)
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hp1 : ofReal ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) ≤
        gibbsMean p m β (fun u₀ ↦ if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then 1 else 0) :=
      (ENNReal.ofReal_le_ofReal (quad_mono_on_Icc hq1_lo hq1_le1)).trans
        (gibbsMean_tail_ge_quad hp2 hm1 hβ (by positivity))
    have hp2 : ofReal (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2) ≤
        gibbsMean p m β (fun u₁ ↦ if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then 1 else 0) :=
      (ENNReal.ofReal_le_ofReal (quad_mono_on_Icc hq2_lo hq2_le1)).trans
        (gibbsMean_tail_ge_quad hp2 hm1 hβ (by positivity))
    have h1nn : 0 ≤ (a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2 :=
      quad_nonneg_of_Icc (by positivity) (hq1_lo.trans hq1_le1)
    rw [h400]
    calc ofReal ((1 / 8 : ℝ) * (B : ℝ) *
            (((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
              (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2)))
        = ofReal ((1 / 8 : ℝ) * (B : ℝ)) *
            ofReal ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
              ofReal (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1nn, ← mul_assoc]
      _ ≤ _ := mul_le_mul' (mul_le_mul_right hp1 _) hp2
  have hcross_sum : ofReal ((997 / 100000 : ℝ) * (B : ℝ)) ≤
      ∑ j ∈ Finset.range 24, gibbsMean₂ p m β (fun u₀ u₁ ↦
        ((400 * A : ℕ) : ℝ≥0∞) *
          (if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then (1 : ℝ≥0∞) else 0) *
          (if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) := by
    have hnn_term : ∀ j ∈ Finset.range 24,
        0 ≤ (1 / 8 : ℝ) * (B : ℝ) *
          (((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
            (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2)) := by
      intro j hj
      have hj24 : j < 24 := Finset.mem_range.mp hj
      have h1 : (a1 * r) * r ^ j ≤ 1 := by
        have hpow : r ^ j ≤ 1 := pow_le_one₀ (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
        have har : a1 * r ≤ 1 := by dsimp [a1, r]; norm_num
        calc (a1 * r) * r ^ j ≤ 1 * 1 := mul_le_mul har hpow (by positivity) (by norm_num)
          _ = 1 := by ring
      have h2 : a2 * R ^ j ≤ 1 := by
        have hj' : j ≤ 23 := by omega
        have hpow : R ^ j ≤ R ^ 23 := pow_le_pow_right₀ (by dsimp [R]; norm_num) hj'
        exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans cert_a2_R23_le_one
      have h1nn : 0 ≤ (a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2 :=
        quad_nonneg_of_Icc (by positivity) h1
      have h2nn : 0 ≤ a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2 :=
        quad_nonneg_of_Icc (by positivity) h2
      positivity
    calc ofReal ((997 / 100000 : ℝ) * (B : ℝ))
        ≤ ofReal ((1 / 8 : ℝ) * (B : ℝ) * ∑ j ∈ Finset.range 24,
            ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
            (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hg := trim_cross_geom_ge
          have hmul := mul_le_mul_of_nonneg_right hg hB_pos.le
          linarith [show (1 / 8 : ℝ) * (B : ℝ) * ∑ j ∈ Finset.range 24,
              ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
              (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2) =
              ((1 / 8 : ℝ) * ∑ j ∈ Finset.range 24,
              ((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
              (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2)) * (B : ℝ) by ring]
      _ = ∑ j ∈ Finset.range 24, ofReal ((1 / 8 : ℝ) * (B : ℝ) *
            (((a1 * r) * r ^ j - ((a1 * r) * r ^ j) ^ 2 / 2) *
              (a2 * R ^ j - (a2 * R ^ j) ^ 2 / 2))) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn_term]
      _ ≤ _ := Finset.sum_le_sum hcross_term
  have hLDel : L_w + Delta_w = (3200 * l + 17799) * A :=
    calc L_w + Delta_w = ((3200 * l + 7800) + 9999) * A := by dsimp [L_w, Delta_w]; rw [← Nat.add_mul]
      _ = (3200 * l + 17799) * A := congrArg (· * A) (by omega)
  calc ofReal ((2 * (607 / 20000 : ℝ) + 997 / 100000) * (B : ℝ))
      = ofReal ((607 / 20000 : ℝ) * (B : ℝ)) + ofReal ((607 / 20000 : ℝ) * (B : ℝ)) +
        ofReal ((997 / 100000 : ℝ) * (B : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ meanExcess p m β (L_w + Delta_w) + meanExcess p m β (L_w + Delta_w) +
        ∑ j ∈ Finset.range 24, gibbsMean₂ p m β (fun u₀ u₁ ↦
          ((400 * A : ℕ) : ℝ≥0∞) *
            (if (((L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₀ : ℝ)) then (1 : ℝ≥0∞) else 0) *
            (if (((L_w + Delta_w - 400 * j * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) := by
        rw [hLDel]; exact add_le_add (add_le_add hBlock4 hBlock4) (by rwa [← hLDel])
    _ ≤ _ := hmean_ge

private theorem cert_block6_min_save {p l m : ℕ} [Fact p.Prime] (hl : 6 ≤ l) (hm : m = 2 ^ l) :
    let A : ℕ := p ^ m
    let B : ℕ := 3200 * A
    let L_w : ℕ := (3200 * l + 7800) * A
    let M_w : ℕ := (6400 * l + 25599) * A
    ofReal ((1543 / 100000 : ℝ) * (B : ℝ)) ≤
      gibbsMean₂ p m (Real.log 2 / (B : ℝ))
        (fun u₀ u₁ ↦ ((min (L_w - u₀) (u₁ - (M_w + 1 - L_w)) : ℕ) : ℝ≥0∞)) := by
  intro A B L_w M_w
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hm1 : 1 ≤ m := by omega
  have hA_pos : 0 < A := NeZero.pos _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hβ : 0 < β := by positivity
  have hqL_u := cert_qL_u
  have hqML_l := cert_qML_l
  have hr8_l := cert_r8_l
  have hr8inv_hi := cert_r8inv_hi
  have hML1 : M_w + 1 - L_w = (3200 * l + 17799) * A + 1 := by
    have hsub : M_w - L_w = (3200 * l + 17799) * A := by
      dsimp [M_w, L_w]; rw [← Nat.sub_mul]; exact congrArg (· * A) (by omega)
    have hle : L_w ≤ M_w := Nat.mul_le_mul_right A (by omega)
    omega
  let s_grid : ℕ → ℕ := fun k ↦ 400 * k * A
  have hpt (u₀ u₁ : ℕ) :
      ∑ j ∈ Finset.range 20,
        ((400 * A : ℕ) : ℝ≥0∞) *
          (if ((u₀ : ℝ) < ((L_w - 400 * (j + 1) * A : ℕ) : ℝ)) then (1 : ℝ≥0∞) else 0) *
          (if (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0) ≤
      ((min (L_w - u₀) (u₁ - (M_w + 1 - L_w)) : ℕ) : ℝ≥0∞) := by
    have hstep := pointwise_min_save_ge (L_w - u₀) (u₁ - (M_w + 1 - L_w)) 20 s_grid
      (by simp [s_grid]) (fun k _ ↦ Nat.mul_le_mul_right A (by omega))
    have hcast : ∑ j ∈ Finset.range 20,
        ((if s_grid (j + 1) ≤ L_w - u₀ ∧ s_grid (j + 1) ≤ u₁ - (M_w + 1 - L_w)
          then s_grid (j + 1) - s_grid j else 0 : ℕ) : ℝ≥0∞) ≤
        ((min (L_w - u₀) (u₁ - (M_w + 1 - L_w)) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hstep
    refine le_trans ?_ hcast
    apply Finset.sum_le_sum; intro j hj
    have hj20 : j < 20 := Finset.mem_range.mp hj
    have hds : s_grid (j + 1) - s_grid j = 400 * A := by
      dsimp [s_grid]; rw [← Nat.sub_mul]; exact congrArg (· * A) (by omega)
    have hLge : 400 * (j + 1) * A ≤ L_w := Nat.mul_le_mul_right A (by omega)
    rw [hds]
    split_ifs with h1 h2 h3
    · simp
    · exfalso; apply h3
      have h1' : u₀ < L_w - 400 * (j + 1) * A := by exact_mod_cast h1
      have h2' : M_w + 1 - L_w + 400 * (j + 1) * A ≤ u₁ := by exact_mod_cast h2
      dsimp [s_grid]; constructor <;> omega
    all_goals simp
  have hmean_ge := gibbsMean₂_mono (p := p) (m := m) (β := β) hpt
  rw [gibbsMean₂_finset_sum] at hmean_ge
  set b1 : ℝ := (18461 / 100000) * (5453 / 5000)
  set b2 : ℝ := (529 / 25000) * (3200 / 3201) ^ 2 * (917 / 1000)
  set r : ℝ := 917 / 1000
  set Rh : ℝ := 5453 / 5000
  have hmin_term : ∀ j ∈ Finset.range 20,
      ofReal ((1 / 8 : ℝ) * (B : ℝ) *
        ((1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2))) ≤
      gibbsMean₂ p m β (fun u₀ u₁ ↦
        ((400 * A : ℕ) : ℝ≥0∞) *
          (if ((u₀ : ℝ) < ((L_w - 400 * (j + 1) * A : ℕ) : ℝ)) then (1 : ℝ≥0∞) else 0) *
          (if (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) := by
    intro j hj
    have hj20 : j < 20 := Finset.mem_range.mp hj
    have hsep : gibbsMean₂ p m β (fun u₀ u₁ ↦
          ((400 * A : ℕ) : ℝ≥0∞) *
            (if ((u₀ : ℝ) < ((L_w - 400 * (j + 1) * A : ℕ) : ℝ)) then (1 : ℝ≥0∞) else 0) *
            (if (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then (1 : ℝ≥0∞) else 0)) =
        ((400 * A : ℕ) : ℝ≥0∞) *
          (gibbsMean p m β (fun u₀ ↦ if ((u₀ : ℝ) < ((L_w - 400 * (j + 1) * A : ℕ) : ℝ)) then 1 else 0)) *
          (gibbsMean p m β (fun u₁ ↦ if (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then 1 else 0)) := by
      rw [gibbsMean₂_mul_sep, gibbsMean_const_mul]
    rw [hsep]
    have h400 : ((400 * A : ℕ) : ℝ≥0∞) = ofReal ((1 / 8 : ℝ) * (B : ℝ)) := by
      rw [← ENNReal.ofReal_natCast]; congr 1; dsimp [B]; push_cast; ring
    set y1 : ℝ := (m : ℝ) * exp (-β * ((L_w - 400 * (j + 1) * A : ℕ) : ℝ))
    have hy1_eq : y1 = (2 : ℝ) ^ (-(39 : ℝ) / 16) * ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ (j + 1) := by
      dsimp [y1]
      have hsub_nat : L_w - 400 * (j + 1) * A = (3200 * l + 7800 - 400 * (j + 1)) * A := by
        dsimp [L_w]; rw [← Nat.sub_mul]
      have harg : ((L_w - 400 * (j + 1) * A : ℕ) : ℝ) =
          (l : ℝ) * (B : ℝ) + (((7800 : ℝ) - 400 * ((j + 1 : ℕ) : ℝ)) / 3200) * (B : ℝ) := by
        rw [hsub_nat]; dsimp [B]
        have hle1 : 400 * (j + 1) ≤ 3200 * l + 7800 := by omega
        push_cast [Nat.cast_sub hle1]; ring
      rw [harg]
      have hs := cert_exp_shift (p := p) hm ((7800 : ℝ) - 400 * ((j + 1 : ℕ) : ℝ))
      dsimp [β, B, A] at hs ⊢; rw [hs]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hy1_hi : y1 ≤ b1 * Rh ^ j := by
      rw [hy1_eq, show b1 * Rh ^ j = (18461 / 100000 : ℝ) * Rh ^ (j + 1) by dsimp [b1]; rw [pow_succ']; ring]
      exact mul_le_mul hqL_u (pow_le_pow_left₀ (Real.rpow_nonneg two_pos.le _) hr8inv_hi (j + 1))
        (by positivity) (by norm_num)
    have hb1_lt2 : b1 * Rh ^ j ≤ 2 := by
      have hj' : j ≤ 19 := by omega
      have hpow : Rh ^ j ≤ Rh ^ 19 := pow_le_pow_right₀ (by dsimp [Rh]; norm_num) hj'
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans cert_b1_Rh19_le_two
    have hp1 : ofReal ((1 - b1 * Rh ^ j / 2) ^ 2) ≤
        gibbsMean p m β (fun u₀ ↦ if ((u₀ : ℝ) < ((L_w - 400 * (j + 1) * A : ℕ) : ℝ)) then 1 else 0) := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (gibbsMean_lt_ge_pow2 (by omega) hβ _ (hy1_hi.trans hb1_lt2))
      have h0 : 0 ≤ 1 - b1 * Rh ^ j / 2 := sub_nonneg.mpr (div_le_one_of_le₀ hb1_lt2 (by norm_num))
      have hle : 1 - b1 * Rh ^ j / 2 ≤ 1 - y1 / 2 :=
        sub_le_sub_left (div_le_div_of_nonneg_right hy1_hi (by norm_num)) 1
      exact pow_le_pow_left₀ h0 hle 2
    set y2 : ℝ := (m : ℝ) * exp (-β * (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) + 2 * (p : ℝ) ^ m))
    have hy2_lo : b2 * r ^ j ≤ y2 := by
      have harg_le : (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) + 2 * (p : ℝ) ^ m) ≤
          (l : ℝ) * (B : ℝ) + ((17802 + 400 * ((j + 1 : ℕ) : ℝ)) / 3200) * (B : ℝ) := by
        rw [hML1]
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := mod_cast (show 1 ≤ A by omega)
        have hpm : (p : ℝ) ^ m = (A : ℝ) := by dsimp [A]; push_cast; rfl
        rw [hpm]; dsimp [B]; push_cast; linarith
      have hge1 : (m : ℝ) * exp (-β * ((l : ℝ) * (B : ℝ) +
            ((17802 + 400 * ((j + 1 : ℕ) : ℝ)) / 3200) * (B : ℝ))) ≤ y2 :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [harg_le])) (Nat.cast_nonneg m)
      have heq1 : (m : ℝ) * exp (-β * ((l : ℝ) * (B : ℝ) +
            ((17802 + 400 * ((j + 1 : ℕ) : ℝ)) / 3200) * (B : ℝ))) =
          (2 : ℝ) ^ (-(89 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 *
            ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (j + 1) := by
        have hs := cert_exp_shift (p := p) hm (17802 + 400 * ((j + 1 : ℕ) : ℝ))
        dsimp [β, B, A] at hs ⊢; rw [hs]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3200)), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 8)), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      have hlo1 : b2 * r ^ j ≤ (2 : ℝ) ^ (-(89 : ℝ) / 16) * ((2 : ℝ) ^ (-(1 : ℝ) / 3200)) ^ 2 *
          ((2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (j + 1) := by
        rw [show b2 * r ^ j = ((529 / 25000 : ℝ) * (3200 / 3201) ^ 2) * r ^ (j + 1) by
          dsimp [b2, r]; rw [pow_succ']; ring]
        exact mul_le_mul
          (mul_le_mul hqML_l (pow_le_pow_left₀ (by norm_num) sh1_lo_le_rpow 2) (by norm_num)
            (Real.rpow_nonneg two_pos.le _))
          (pow_le_pow_left₀ (by dsimp [r]; norm_num) hr8_l (j + 1))
          (by positivity) (by positivity)
      exact hlo1.trans (heq1.symm.trans_le hge1)
    have hy2_le1 : y2 ≤ 1 := by
      have harg_ge : (l : ℝ) * (B : ℝ) + (0 / 3200) * (B : ℝ) ≤
          (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) + 2 * (p : ℝ) ^ m) := by
        rw [hML1]; dsimp [B]; push_cast
        have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        have : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
      calc y2 ≤ (m : ℝ) * exp (-β * ((l : ℝ) * (B : ℝ) + (0 / 3200) * (B : ℝ))) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [harg_ge])) (Nat.cast_nonneg m)
        _ = 1 := by
            have hs := cert_exp_shift (p := p) hm 0
            dsimp [β, B, A] at hs ⊢; rw [hs]; norm_num
    have hp2 : ofReal (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2) ≤
        gibbsMean p m β (fun u₁ ↦ if (((M_w + 1 - L_w + 400 * (j + 1) * A : ℕ) : ℝ) ≤ (u₁ : ℝ)) then 1 else 0) :=
      (ENNReal.ofReal_le_ofReal (quad_mono_on_Icc hy2_lo hy2_le1)).trans
        (gibbsMean_tail_ge_quad hp2 hm1 hβ (by positivity))
    rw [h400]
    calc ofReal ((1 / 8 : ℝ) * (B : ℝ) *
            ((1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2)))
        = ofReal ((1 / 8 : ℝ) * (B : ℝ)) *
            ofReal ((1 - b1 * Rh ^ j / 2) ^ 2) * ofReal (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc]
      _ ≤ _ := mul_le_mul' (mul_le_mul_right hp1 _) hp2
  have hnn_term : ∀ j ∈ Finset.range 20,
      0 ≤ (1 / 8 : ℝ) * (B : ℝ) *
        ((1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2)) := by
    intro j _
    have h2 : b2 * r ^ j ≤ 1 := by
      have hpow : r ^ j ≤ 1 := pow_le_one₀ (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
      have hb2 : b2 ≤ 1 := by dsimp [b2]; norm_num
      calc b2 * r ^ j ≤ 1 * 1 := mul_le_mul hb2 hpow (by positivity) (by norm_num)
        _ = 1 := by ring
    have h2nn : 0 ≤ b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2 :=
      quad_nonneg_of_Icc (by positivity) h2
    positivity
  calc ofReal ((1543 / 100000 : ℝ) * (B : ℝ))
      ≤ ofReal ((1 / 8 : ℝ) * (B : ℝ) * ∑ j ∈ Finset.range 20,
          (1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hg := min_save_geom_ge
        have hmul := mul_le_mul_of_nonneg_right hg hB_pos.le
        linarith [show (1 / 8 : ℝ) * (B : ℝ) * ∑ j ∈ Finset.range 20,
            (1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2) =
            ((1 / 8 : ℝ) * ∑ j ∈ Finset.range 20,
            (1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2)) * (B : ℝ) by ring]
    _ = ∑ j ∈ Finset.range 20, ofReal ((1 / 8 : ℝ) * (B : ℝ) *
          ((1 - b1 * Rh ^ j / 2) ^ 2 * (b2 * r ^ j - (b2 * r ^ j) ^ 2 / 2))) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg hnn_term]
    _ ≤ _ := (Finset.sum_le_sum hmin_term).trans hmean_ge

/-- **Master Sub-7.375 Two-Variable Homogeneous Projective Auxiliary Polynomial Theorem:**
For every prime `p`, every `l ≥ 6`, `m = 2^l`, `D = 3200 * l + 6900`, and `M = 2 * D + 11799`
(exact asymptotic slope `2 * 11799 / 3200 = 11799/1600 = 7.374375 < 59/8 < 37/5 < 15/2`),
there exists a nonzero total-weight homogeneous jet polynomial `P(X, Y)` of total weight `M * p^m`
that simultaneously satisfies the differential pole order `D - D * k` (with `k = 0, 1` free!)
along all three projective punctures `(X, Y)`, `(Y - X, Y)`, and `(Y, X)` for all `0 ≤ k < p`. -/
theorem exists_projective_auxiliary_sub_7_375 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {l m D M : ℕ} (hl : 6 ≤ l) (hm : m = 2 ^ l)
    (hD : D = 3200 * l + 6900) (hM : M = 2 * D + 11799) :
    ∃ P : JetRing K (Fin 2) (m + 1),
      P ≠ 0 ∧
      (∀ α ∈ P.support, multidegree p α 0 + multidegree p α 1 = M * p ^ m) ∧
      (∀ c : Fin 3, ∀ k : ℕ, k < p →
        HasPoleOrderLE p (if k = 0 then 0 else (D : ℤ) - (D : ℤ) * (k : ℤ))
          ![(k : ℤ), 0] (projTransform p K c P)) := by
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  set A : ℕ := p ^ m
  have hA_pos : 0 < A := NeZero.pos _
  set B : ℕ := 3200 * A
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  set β : ℝ := Real.log 2 / (B : ℝ)
  have hβ : 0 < β := by positivity
  set i1_w : ℕ := 900 * A
  set L_w : ℕ := D * A + i1_w
  set M_w : ℕ := M * A
  have hi1_pos : 0 < i1_w := by dsimp [i1_w]; omega
  have hD_eq : D * A = (3200 * l + 6900) * A := by rw [hD]
  have hL_eq : L_w = (3200 * l + 7800) * A :=
    calc L_w = ((3200 * l + 6900) + 900) * A := by dsimp [L_w, i1_w]; rw [hD, ← Nat.add_mul]
      _ = (3200 * l + 7800) * A := congrArg (· * A) (by omega)
  have hM_eq : M_w = (6400 * l + 25599) * A := by
    dsimp [M_w]; rw [hM, hD]; exact congrArg (· * A) (by omega)
  have hML_eq : M_w - L_w = (3200 * l + 17799) * A := by
    rw [hM_eq, hL_eq, ← Nat.sub_mul]; exact congrArg (· * A) (by omega)
  have hDelta_eq : M_w - 2 * L_w = 9999 * A := by
    rw [hM_eq, hL_eq, ← mul_assoc, ← Nat.sub_mul]; exact congrArg (· * A) (by omega)
  have hLM_le : L_w ≤ M_w + 1 := by
    rw [hL_eq, hM_eq]; exact (Nat.mul_le_mul_right A (by omega)).trans (Nat.le_succ _)
  have hBlock1 : meanExcess p m β L_w ≤ ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) := by
    rw [hL_eq]; exact cert_block1_excess hl hm
  have hBlock2 : meanDeficit p m β L_w ≤ ofReal ((185985 / 100000 : ℝ) * (B : ℝ)) := by
    rw [hL_eq]; exact cert_block2_deficit hl hm
  have hBlock3 := cert_block3_pole (p := p) hl hm
  have hBlock5 : ofReal ((2 * (607 / 20000 : ℝ) + 997 / 100000) * (B : ℝ)) ≤
      gibbsMean₂ p m β (fun u₀ u₁ ↦ ((((u₀ - L_w) + (u₁ - L_w)) - (M_w - 2 * L_w) : ℕ) : ℝ≥0∞)) := by
    rw [hDelta_eq, hL_eq]; exact cert_block5_trim_save hl hm
  have hBlock6 : ofReal ((1543 / 100000 : ℝ) * (B : ℝ)) ≤
      gibbsMean₂ p m β (fun u₀ u₁ ↦ ((min (L_w - u₀) (u₁ - (M_w + 1 - L_w)) : ℕ) : ℝ≥0∞)) := by
    rw [hL_eq, hM_eq]; exact cert_block6_min_save hl hm
  -- Assemble the combined CostLE condition:
  let midLow := (costLE_notMem (K := K) (ω := levelWeight (ι := Fin 2) p (m + 1)) (β := β)
      (projLowSet p m L_w M_w)).comp (projTransform_mem_levelWeight (K := K) (m := m) 1)
  have hpole_one :
      CostLE (levelWeight (ι := Fin 2) p (m + 1)) β
        (fun F : JetRing K (Fin 2) (m + 1) ↦
          (∀ α ∈ F.support, multidegree p α 0 + multidegree p α 1 = M_w ∧
            L_w ≤ multidegree p α 0 ∧ L_w ≤ multidegree p α 1) →
          ∀ k : ℕ, k < p →
            HasPoleOrderLE p (if k = 0 then 0 else (D : ℤ) - (D : ℤ) * (k : ℤ))
              ![(k : ℤ), 0] F)
        (ofReal ((28011 / 100000 : ℝ) * (B : ℝ))) := by
    refine (costLE_proj_one_puncture (p := p) (K := K) (D := D) (i1_w := i1_w) (M_w := M_w)
        hm64 hβ hi1_pos).mono (fun _ h ↦ h) ?_
    change ofReal ((max 0 (1 - exp (-β * (((M_w - L_w : ℕ) : ℝ) + 1 + 2 * (p : ℝ) ^ m)))) ^ m) * _ ≤ _
    rw [hML_eq, hD_eq]
    exact hBlock3
  let pole_c (c : Fin 3) := hpole_one.comp (projTransform_mem_levelWeight (K := K) (m := m) c)
  have hpoles_all :
      CostLE (levelWeight (ι := Fin 2) p (m + 1)) β
        (fun P : JetRing K (Fin 2) (m + 1) ↦
          ∀ c : Fin 3,
            (∀ α ∈ (projTransform p K c P).support,
              multidegree p α 0 + multidegree p α 1 = M_w ∧
                L_w ≤ multidegree p α 0 ∧ L_w ≤ multidegree p α 1) →
            ∀ k : ℕ, k < p →
              HasPoleOrderLE p (if k = 0 then 0 else (D : ℤ) - (D : ℤ) * (k : ℤ))
                ![(k : ℤ), 0] (projTransform p K c P))
        (3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ))) := by
    refine (CostLE.forall pole_c).mono (fun _ h ↦ h) ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  have hall_cost := midLow.and hpoles_all
  have hlt : expectedCard (levelWeight p (m + 1)) β (projLowSet p m L_w M_w) +
        3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) <
      expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L_w M_w) := by
    let MS : ℝ≥0∞ := gibbsMean₂ p m β (fun u₀ u₁ ↦ ((min (L_w - u₀) (u₁ - (M_w + 1 - L_w)) : ℕ) : ℝ≥0∞))
    let EX2 : ℝ≥0∞ := 2 * meanExcess p m β L_w
    have hstrict : (expectedCard (levelWeight p (m + 1)) β (projLowSet p m L_w M_w) +
          3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ))) + (MS + EX2) <
        expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L_w M_w) + (MS + EX2) := by
      have hLHS : (expectedCard (levelWeight p (m + 1)) β (projLowSet p m L_w M_w) +
            3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ))) + (MS + EX2) ≤
          ofReal (((185985 / 100000 : ℝ) + 3 * (28011 / 100000) + 2 * (1019 / 4000)) * (B : ℝ)) := by
        have hlow := expectedCard_projLowSet_add_le (p := p) (m := m) hβ hLM_le
        calc (expectedCard (levelWeight p (m + 1)) β (projLowSet p m L_w M_w) +
                3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ))) + (MS + EX2)
            = (expectedCard (levelWeight p (m + 1)) β (projLowSet p m L_w M_w) + MS) +
              3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) + 2 * meanExcess p m β L_w := by ring
          _ ≤ meanDeficit p m β L_w + 3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) +
              2 * ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) :=
              add_le_add (add_le_add_left hlow _) (mul_le_mul_right hBlock1 2)
          _ ≤ ofReal ((185985 / 100000 : ℝ) * (B : ℝ)) + 3 * ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) +
              2 * ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) :=
              add_le_add_left (add_le_add_left hBlock2 _) _
          _ = ofReal (((185985 / 100000 : ℝ) + 3 * (28011 / 100000) + 2 * (1019 / 4000)) * (B : ℝ)) := by
              have h3 : (3 : ℝ≥0∞) * ofReal ((28011 / 100000 : ℝ) * (B : ℝ)) =
                  ofReal (3 * ((28011 / 100000 : ℝ) * (B : ℝ))) := by
                rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
              have h2 : (2 : ℝ≥0∞) * ofReal ((1019 / 4000 : ℝ) * (B : ℝ)) =
                  ofReal (2 * ((1019 / 4000 : ℝ) * (B : ℝ))) := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              rw [h3, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hRHS : ofReal (((9999 / 3200 : ℝ) + 2 * (607 / 20000) + 997 / 100000 + 1543 / 100000) * (B : ℝ)) ≤
          expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L_w M_w) + (MS + EX2) := by
        have htrim := expectedCard_projTrimSet_ge (p := p) (m := m) hβ L_w M_w
        have hD_cast : ((M_w - 2 * L_w : ℕ) : ℝ≥0∞) = ofReal ((9999 / 3200 : ℝ) * (B : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, hDelta_eq]; congr 1; dsimp [B]; push_cast; ring
        calc ofReal (((9999 / 3200 : ℝ) + 2 * (607 / 20000) + 997 / 100000 + 1543 / 100000) * (B : ℝ))
            = ofReal ((9999 / 3200 : ℝ) * (B : ℝ)) +
              ofReal ((2 * (607 / 20000 : ℝ) + 997 / 100000) * (B : ℝ)) +
              ofReal ((1543 / 100000 : ℝ) * (B : ℝ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ (((M_w - 2 * L_w : ℕ) : ℝ≥0∞) +
                gibbsMean₂ p m β (fun u₀ u₁ ↦ ((((u₀ - L_w) + (u₁ - L_w)) - (M_w - 2 * L_w) : ℕ) : ℝ≥0∞))) + MS := by
              rw [← hD_cast]
              exact add_le_add (add_le_add_right hBlock5 _) hBlock6
          _ ≤ (expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L_w M_w) + EX2) + MS :=
              add_le_add_left htrim _
          _ = expectedCard (levelWeight p (m + 1)) β (projTrimSet p m L_w M_w) + (MS + EX2) := by ring
      have hgap : ((185985 / 100000 : ℝ) + 3 * (28011 / 100000) + 2 * (1019 / 4000)) * (B : ℝ) <
          ((9999 / 3200 : ℝ) + 2 * (607 / 20000) + 997 / 100000 + 1543 / 100000) * (B : ℝ) := by
        have : (185985 / 100000 : ℝ) + 3 * (28011 / 100000) + 2 * (1019 / 4000) <
            (9999 / 3200 : ℝ) + 2 * (607 / 20000) + 997 / 100000 + 1543 / 100000 := by norm_num
        nlinarith
      exact hLHS.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgap |>.trans_le hRHS)
    by_contra hge
    push Not at hge
    exact hstrict.not_ge (add_le_add_left hge _)
  obtain ⟨P, hP_mem, hP_ne, hmid, hpoles⟩ := hall_cost.exists_ne_zero_of_lt_expectedCard hβ hlt
  refine ⟨P, hP_ne, fun α hα ↦ (hP_mem hα).1, fun c k hk ↦ ?_⟩
  refine hpoles c (fun α hα ↦ ?_) k hk
  obtain ⟨htot, hge1, hge0_ne⟩ := projTransform_support_spec c hP_mem hα
  refine ⟨htot, ?_, hge1⟩
  by_cases hc1 : c = 1
  · subst hc1
    have hnot := hmid α hα
    simp only [projLowSet, Set.mem_ofPred_eq, not_and, not_lt] at hnot
    exact hnot htot
  · exact hge0_ne hc1

end DiscreteGumbelProjective

