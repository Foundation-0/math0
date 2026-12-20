/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import HasseWeilFE

/-! # The central order of the Hasse–Weil L-function over ℚ

The functional equation is for the removable completion. Near 1 its extra factor
is an analytic unit, so the first nonzero derivative detects the order of L itself.
-/
noncomputable section
namespace Math0.HasseWeilParity

open Filter Topology Math0.HasseWeilFE
open scoped Real

variable {N : ℕ} {L : ℂ → ℂ} {w : ℂ}

private theorem archFactor_unit (hN : 0 < N) :
    AnalyticAt ℂ (arch N * Complex.Gamma) 1 ∧ (arch N * Complex.Gamma) 1 ≠ 0 := by
  have hc : ((√N / (2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have ha : Differentiable ℂ (arch N) := differentiable_id.const_cpow (Or.inl hc)
  have hg : AnalyticAt ℂ Complex.Gamma 1 := by
    simpa only [inv_inv] using
      (Complex.differentiable_one_div_Gamma.analyticAt 1).fun_inv (by simp)
  refine ⟨(ha.analyticAt 1).mul hg, ?_⟩
  simpa only [Pi.mul_apply, arch, Complex.cpow_one, Complex.Gamma_one, mul_one] using hc

/-- The punctured limit agrees locally with the product at the center. -/
private theorem lambda_germ (hN : 0 < N) (hL : AnalyticAt ℂ L 1) :
    Lambda N L =ᶠ[𝓝 1] arch N * Complex.Gamma * L := by
  filter_upwards [((archFactor_unit hN).1.mul hL).eventually_continuousAt] with s hs
  exact (hs.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- The sign −1 forces both central values to vanish. -/
theorem rootNumber_neg_one_vanishes (hN : 0 < N) (hL : AnalyticAt ℂ L 1)
    (hfe : ∀ s, Lambda N L (2 - s) = w * Lambda N L s) (hw : w = -1) :
    Lambda N L 1 = 0 ∧ L 1 = 0 := by
  have he := hfe 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num, hw, neg_one_mul] at he
  have hz : Lambda N L 1 = 0 := by linear_combination he / 2
  refine ⟨hz, ?_⟩
  rw [(lambda_germ hN hL).eq_of_nhds, Pi.mul_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_left (archFactor_unit hN).2

/-- The value at 4 rules out infinite order by the identity theorem. -/
theorem analyticOrderAt_ne_top (hL : ∀ z, AnalyticAt ℂ L z) (h4 : 1 / 3 ≤ ‖L 4‖) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro ht
  have hzero := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL).mp ht
  norm_num [hzero] at h4

/-- Completion preserves the order at the center, including infinite order. -/
theorem analyticOrderAt_Lambda (hN : 0 < N) (hL : AnalyticAt ℂ L 1) :
    analyticOrderAt (Lambda N L) 1 = analyticOrderAt L 1 := by
  obtain ⟨ha, hu⟩ := archFactor_unit hN
  rw [analyticOrderAt_congr (lambda_germ hN hL), analyticOrderAt_mul ha hL,
    ha.analyticOrderAt_eq_zero.mpr hu, zero_add]

/-- Reflection acts on the derivative of order r by the scalar (−1)^r. -/
private theorem reflected_deriv (hfe : ∀ s, Lambda N L (2 - s) = w * Lambda N L s)
    (r : ℕ) :
    (-1 : ℂ) ^ r * iteratedDeriv r (Lambda N L) 1 = w * iteratedDeriv r (Lambda N L) 1 := by
  have he := congrArg (fun f : ℂ → ℂ => iteratedDeriv r f 1) (funext hfe)
  simpa only [iteratedDeriv_comp_const_sub, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num,
    iteratedDeriv_const_mul_field] using he

/-- The first nonzero derivative determines the sign of the functional equation. -/
theorem analyticOrder_parity (hN : 0 < N) (hL : AnalyticAt ℂ L 1)
    (hfin : analyticOrderAt L 1 ≠ ⊤)
    (hfe : ∀ s, Lambda N L (2 - s) = w * Lambda N L s) :
    (-1 : ℂ) ^ analyticOrderNatAt L 1 = w := by
  have ha : AnalyticAt ℂ (Lambda N L) 1 :=
    ((archFactor_unit hN).1.mul hL).congr (lambda_germ hN hL).symm
  have hr : analyticOrderAt (Lambda N L) 1 = ↑(analyticOrderNatAt L 1) :=
    (analyticOrderAt_Lambda hN hL).trans (Nat.cast_analyticOrderNatAt hfin).symm
  have hn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp hr).2
  exact mul_right_cancel₀ hn (reflected_deriv hfe _)

/-- Both descriptions of the sign in terms of even and odd analytic order. -/
theorem parity_iff (h : (-1 : ℂ) ^ analyticOrderNatAt L 1 = w) :
    (w = 1 ↔ Even (analyticOrderNatAt L 1)) ∧ (w = -1 ↔ Odd (analyticOrderNatAt L 1)) := by
  rw [← h]
  exact ⟨neg_one_pow_eq_one_iff_even (by norm_num), neg_one_pow_eq_neg_one_iff_odd (by norm_num)⟩

/-- Analytic parity for every elliptic curve over ℚ, with the same continuation,
level and sign throughout. -/
theorem analyticParity (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : ℂ) (L : ℂ → ℂ), 1 < N ∧ (w = 1 ∨ w = -1) ∧
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (∀ s, Lambda N L (2 - s) = w * Lambda N L s) ∧ analyticOrderAt L 1 ≠ ⊤ ∧
      (-1 : ℂ) ^ analyticOrderNatAt L 1 = w ∧ (w = -1 → L 1 = 0) := by
  obtain ⟨N, w, L, hN, hw, _, hL, _, he, _, hfe, h4, _⟩ := certified E
  have hpos : 0 < N := by omega
  have hfin := analyticOrderAt_ne_top hL h4
  exact ⟨N, w, L, hN, hw, hL, fun s hs => (he s hs).2, hfe, hfin,
    analyticOrder_parity hpos (hL 1) hfin hfe,
    fun h => (rootNumber_neg_one_vanishes hpos (hL 1) hfe h).2⟩

end Math0.HasseWeilParity
