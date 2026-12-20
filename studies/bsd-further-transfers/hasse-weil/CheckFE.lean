import HasseWeilFE
import ModularityObstruction
import HasseWeilParity
import ModularityRat
import HasseWeilZeros
import HasseWeilRealAxis
import HasseWeilGlobalParity
import Lean.Util.CollectAxioms

/-! Statement checks and allowed axioms for the functional equation, parity, modularity, obstruction, zeros and real axis. -/

example (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ,
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (∀ s, Math0.HasseWeilFE.Lambda N L (2 - s) = w * Math0.HasseWeilFE.Lambda N L s) :=
  Math0.HasseWeilFE.functionalEquation E

example (E : WeierstrassCurve ℚ) [E.IsElliptic] : ¬ ModularityConjecture.modularityConjecture E :=
  ModularityConjecture.refute E

open Lean in
run_cmd do
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in #[``Math0.HasseWeilFE.functionalEquation, ``Math0.HasseWeilFE.certified,
      ``Math0.HasseWeilFE.Realized.right, ``Math0.HasseWeilFE.Realized.support,
      ``Math0.HasseWeilFE.raw_impossible, ``Math0.HasseWeilFE.widthOneLaws,
      ``Math0.HasseWeilParity.analyticParity, ``Math0.HasseWeilParity.rootNumber_neg_one_vanishes,
      ``Math0.HasseWeilParity.analyticOrderAt_ne_top, ``Math0.HasseWeilParity.analyticOrderAt_Lambda,
      ``Math0.HasseWeilParity.analyticOrder_parity, ``Math0.HasseWeilParity.parity_iff,
      ``Math0.ModularityRat.modularity_rat, ``Math0.ModularityRat.modularity_rat_all,
      ``Math0.ModularityRat.eulerAp_eq_LFunction, ``WeierstrassCurve.eulerAp_of_goodReduction,
      ``WeierstrassCurve.eulerAp_eq_neg_coeff, ``WeierstrassCurve.localPolynomial_variableChange,
      ``WeierstrassCurve.eulerAp_variableChange, ``WeierstrassCurve.eulerAp_good_integral,
      ``WeierstrassCurve.eulerAp_of_integral,
      ``ModularityConjecture.refute, ``ModularityConjecture.ap_of_smooth_raw,
      ``ModularityConjecture.smallPrimes, ``ModularityConjecture.goodExamples,
      ``ModularityConjecture.ratRed_of_dvd,
      ``Math0.HasseWeilZeros.continuation,
      ``Math0.HasseWeilZeros.LSeries_ne_zero_of_three_halves_lt,
      ``Math0.HasseWeilZeros.lambda_ne_zero_outside_critical_strip,
      ``Math0.HasseWeilZeros.lambda_zero_mem_critical_strip,
      ``Math0.HasseWeilZeros.trivial_zeros_iff,
      ``Math0.HasseWeilZeros.trivial_zero_simple,
      ``Math0.HasseWeilZeros.trivial_zero_deriv,
      ``Math0.HasseWeilZeros.lambda_reflect_eq_zero_iff,
      ``Math0.HasseWeilZeros.analyticOrderAt_lambda_reflect,
      ``Math0.HasseWeilZeros.analyticOrderAt_lambda_ne_top,
      ``Math0.HasseWeilRealAxis.L_conj,
      ``Math0.HasseWeilRealAxis.lambda_conj,
      ``Math0.HasseWeilRealAxis.L_real_im,
      ``Math0.HasseWeilRealAxis.lambda_real_im,
      ``Math0.HasseWeilRealAxis.L_pos_of_three_halves_lt,
      ``Math0.HasseWeilRealAxis.lambda_pos_of_three_halves_lt,
      ``Math0.HasseWeilRealAxis.lambda_real_sign_of_lt_half,
      ``Math0.HasseWeilRealAxis.deriv_L_zero_eq_LSeries_two,
      ``Math0.HasseWeilRealAxis.deriv_L_zero_real_im,
      ``Math0.HasseWeilRealAxis.sign_eq_one_iff_deriv_L_zero_pos,
      ``Math0.HasseWeilRealAxis.sign_eq_neg_one_iff_deriv_L_zero_neg,
      ``Math0.HasseWeilRealAxis.trivial_zero_deriv_sign,
      ``Math0.HasseWeilRealAxis.analyticOrderAt_lambda_conj,
      ``Math0.HasseWeilRealAxis.analyticOrderAt_lambda_reflect_conj,
      ``Math0.HasseWeilRealAxis.finite_zeros_of_abs_im_le,
      ``Math0.HasseWeilRealAxis.finite_L_zeros_in_strip_of_abs_im_le,
      ``Math0.HasseWeilGlobalParity.meromorphicOrderAt_L_one,
      ``Math0.HasseWeilGlobalParity.analyticOrderAt_L_one,
      ``Math0.HasseWeilGlobalParity.rank_eq_analyticOrderNatAt_L_one,
      ``Math0.HasseWeilGlobalParity.global_parity_conjecture,
      ``Math0.HasseWeilGlobalParity.even_rank_iff_sign_eq_one,
      ``Math0.HasseWeilGlobalParity.odd_rank_iff_sign_eq_neg_one,
      ``Math0.HasseWeilGlobalParity.rank_pos_of_sign_eq_neg_one,
      ``Math0.HasseWeilGlobalParity.central_nonvanishing_iff_rank_zero,
      ``Math0.HasseWeilGlobalParity.infinite_points_of_sign_eq_neg_one,
      ``Math0.HasseWeilGlobalParity.two_le_rank_of_central_zero_and_sign_one,
      ``Math0.HasseWeilGlobalParity.rank_one_of_simple_central_zero,
      ``Math0.HasseWeilGlobalParity.deriv_L_zero_determines_rank_parity,
      ``Math0.HasseWeilGlobalParity.central_nonvanishing_iff_finite_points_of_rank_eq,
      ``Math0.HasseWeilGlobalParity.central_nonvanishing_iff_finite_points] do
    let actual ← collectAxioms theoremName
    unless actual.size == expected.size && expected.all actual.contains do
      throwError "unexpected axioms for {theoremName}: {actual}"
  logInfo "Hasse–Weil functional equation, analytic parity, modularity, obstruction, zeros and real axis: checks passed"

#check Math0.HasseWeilFE.functionalEquation
#check Math0.HasseWeilFE.certified
#check Math0.HasseWeilParity.analyticParity
#check Math0.HasseWeilParity.rootNumber_neg_one_vanishes
#check Math0.ModularityRat.modularity_rat
#check WeierstrassCurve.eulerAp_of_goodReduction
#check ModularityConjecture.refute

#print axioms Math0.HasseWeilFE.functionalEquation
#print axioms Math0.HasseWeilFE.certified
#print axioms Math0.HasseWeilParity.analyticParity
#print axioms Math0.HasseWeilParity.rootNumber_neg_one_vanishes
#print axioms Math0.ModularityRat.modularity_rat
#print axioms WeierstrassCurve.eulerAp_of_goodReduction
#print axioms ModularityConjecture.refute

#print axioms Math0.HasseWeilFE.Realized.right
#print axioms Math0.HasseWeilFE.Realized.support
#print axioms Math0.HasseWeilFE.raw_impossible
#print axioms Math0.HasseWeilFE.widthOneLaws
#print axioms Math0.HasseWeilParity.analyticOrderAt_ne_top
#print axioms Math0.HasseWeilParity.analyticOrderAt_Lambda
#print axioms Math0.HasseWeilParity.analyticOrder_parity
#print axioms Math0.HasseWeilParity.parity_iff
#print axioms Math0.ModularityRat.modularity_rat_all
#print axioms Math0.ModularityRat.eulerAp_eq_LFunction
#print axioms WeierstrassCurve.eulerAp_eq_neg_coeff
#print axioms WeierstrassCurve.localPolynomial_variableChange
#print axioms WeierstrassCurve.eulerAp_variableChange
#print axioms WeierstrassCurve.eulerAp_good_integral
#print axioms WeierstrassCurve.eulerAp_of_integral
#print axioms ModularityConjecture.ap_of_smooth_raw
#print axioms ModularityConjecture.smallPrimes
#print axioms ModularityConjecture.goodExamples
#print axioms ModularityConjecture.ratRed_of_dvd

section Zeros

open Math0.HasseWeilZeros Math0.HasseWeilFE
variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic]
local notation "F" => Lambda (level E) (L E)

#check (@continuation E e :
    1 < level E ∧ (sign E = 1 ∨ sign E = -1) ∧ Realized E (level E) (sign E) (L E) ∧
    (∀ z, AnalyticAt ℂ (L E) z) ∧ (∀ z, AnalyticAt ℂ F z) ∧
    (∀ s : ℂ, 3 / 2 < s.re → L E s = E.LSeries s) ∧ ∀ s, F (2 - s) = sign E * F s)
#check (@LSeries_ne_zero_of_three_halves_lt E e :
    ∀ {s : ℂ}, 3 / 2 < s.re → E.LSeries s ≠ 0 ∧ L E s ≠ 0 ∧ F s ≠ 0)
#check (@lambda_ne_zero_outside_critical_strip E e :
    ∀ {s : ℂ}, s.re < 1 / 2 ∨ 3 / 2 < s.re → F s ≠ 0)
#check (@lambda_zero_mem_critical_strip E e : ∀ {s : ℂ}, F s = 0 → 1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2)
#check (@trivial_zeros_iff E e : ∀ {s : ℂ}, s.re < 1 / 2 → (L E s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ)))
#check (@trivial_zero_simple E e :
    ∀ k : ℕ, L E (-k) = 0 ∧ analyticOrderAt (L E) (-k) = 1 ∧ deriv (L E) (-k) ≠ 0)
#check (@trivial_zero_deriv E e :
    ∀ k : ℕ, deriv (L E) (-k) = F (-k) * (arch (level E) (-k))⁻¹ *
      ((-1 : ℂ) ^ k * k.factorial))
#check (@lambda_reflect_eq_zero_iff E e : ∀ s : ℂ, F (2 - s) = 0 ↔ F s = 0)
#check (@analyticOrderAt_lambda_reflect E e :
    ∀ s : ℂ, analyticOrderAt F (2 - s) = analyticOrderAt F s)
#check (@analyticOrderAt_lambda_ne_top E e : ∀ s : ℂ, analyticOrderAt F s ≠ ⊤)

end Zeros

#print axioms Math0.HasseWeilZeros.continuation
#print axioms Math0.HasseWeilZeros.LSeries_ne_zero_of_three_halves_lt
#print axioms Math0.HasseWeilZeros.lambda_ne_zero_outside_critical_strip
#print axioms Math0.HasseWeilZeros.lambda_zero_mem_critical_strip
#print axioms Math0.HasseWeilZeros.trivial_zeros_iff
#print axioms Math0.HasseWeilZeros.trivial_zero_simple
#print axioms Math0.HasseWeilZeros.trivial_zero_deriv
#print axioms Math0.HasseWeilZeros.lambda_reflect_eq_zero_iff
#print axioms Math0.HasseWeilZeros.analyticOrderAt_lambda_reflect
#print axioms Math0.HasseWeilZeros.analyticOrderAt_lambda_ne_top

section RealAxis

open Math0.HasseWeilFE Math0.HasseWeilZeros Math0.HasseWeilRealAxis
variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic]
local notation "F" => Lambda (level E) (L E)
#check (@L_conj E e : ∀ s : ℂ, L E (starRingEnd ℂ s) = starRingEnd ℂ (L E s))
#check (@lambda_conj E e : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s))
#check (@L_real_im E e : ∀ t : ℝ, (L E t).im = 0)
#check (@lambda_real_im E e : ∀ t : ℝ, (F t).im = 0)
#check (@L_pos_of_three_halves_lt E e : ∀ {t : ℝ}, 3 / 2 < t → 0 < (L E t).re)
#check (@lambda_pos_of_three_halves_lt E e : ∀ {t : ℝ}, 3 / 2 < t → 0 < (F t).re)
#check (@lambda_real_sign_of_lt_half E e : ∀ {t : ℝ}, t < 1 / 2 → 0 < (sign E * F t).re)
#check (@deriv_L_zero_eq_LSeries_two E e :
    deriv (L E) 0 = sign E * ((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2)
#check (@deriv_L_zero_real_im E e : (deriv (L E) 0).im = 0)
#check (@sign_eq_one_iff_deriv_L_zero_pos E e : sign E = 1 ↔ 0 < (deriv (L E) 0).re)
#check (@sign_eq_neg_one_iff_deriv_L_zero_neg E e : sign E = -1 ↔ (deriv (L E) 0).re < 0)
#check (@trivial_zero_deriv_sign E e :
    ∀ k : ℕ, (deriv (L E) (-k)).im = 0 ∧ 0 < (sign E * (-1 : ℂ) ^ k * deriv (L E) (-k)).re)
#check (@analyticOrderAt_lambda_conj E e :
    ∀ s : ℂ, analyticOrderAt F (starRingEnd ℂ s) = analyticOrderAt F s)
#check (@analyticOrderAt_lambda_reflect_conj E e :
    ∀ s : ℂ, analyticOrderAt F (2 - starRingEnd ℂ s) = analyticOrderAt F s)
#check (@finite_zeros_of_abs_im_le E e : ∀ T : ℝ, Set.Finite {s : ℂ | F s = 0 ∧ |s.im| ≤ T})
#check (@finite_L_zeros_in_strip_of_abs_im_le E e :
    ∀ T : ℝ, Set.Finite {s : ℂ | L E s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im| ≤ T})

end RealAxis

#print axioms Math0.HasseWeilRealAxis.L_conj
#print axioms Math0.HasseWeilRealAxis.lambda_conj
#print axioms Math0.HasseWeilRealAxis.L_real_im
#print axioms Math0.HasseWeilRealAxis.lambda_real_im
#print axioms Math0.HasseWeilRealAxis.L_pos_of_three_halves_lt
#print axioms Math0.HasseWeilRealAxis.lambda_pos_of_three_halves_lt
#print axioms Math0.HasseWeilRealAxis.lambda_real_sign_of_lt_half
#print axioms Math0.HasseWeilRealAxis.deriv_L_zero_eq_LSeries_two
#print axioms Math0.HasseWeilRealAxis.deriv_L_zero_real_im
#print axioms Math0.HasseWeilRealAxis.sign_eq_one_iff_deriv_L_zero_pos
#print axioms Math0.HasseWeilRealAxis.sign_eq_neg_one_iff_deriv_L_zero_neg
#print axioms Math0.HasseWeilRealAxis.trivial_zero_deriv_sign
#print axioms Math0.HasseWeilRealAxis.analyticOrderAt_lambda_conj
#print axioms Math0.HasseWeilRealAxis.analyticOrderAt_lambda_reflect_conj
#print axioms Math0.HasseWeilRealAxis.finite_zeros_of_abs_im_le
#print axioms Math0.HasseWeilRealAxis.finite_L_zeros_in_strip_of_abs_im_le

section GlobalParity

open Math0.HasseWeilGlobalParity

variable (E : WeierstrassCurve ℚ) [e : E.IsElliptic] (hbsd : WeakBSDEndpoint E)
local notation "r" => Module.finrank ℤ E.toAffine.Point
#check (@meromorphicOrderAt_L_one E e hbsd : meromorphicOrderAt (L E) 1 = r)
#check (@analyticOrderAt_L_one E e hbsd : analyticOrderAt (L E) 1 = (r : ℕ∞))
#check (@rank_eq_analyticOrderNatAt_L_one E e hbsd : r = analyticOrderNatAt (L E) 1)
#check (@global_parity_conjecture E e hbsd : (-1 : ℂ) ^ r = sign E)
#check (@even_rank_iff_sign_eq_one E e hbsd : Even r ↔ sign E = 1)
#check (@odd_rank_iff_sign_eq_neg_one E e hbsd : Odd r ↔ sign E = -1)
#check (@rank_pos_of_sign_eq_neg_one E e hbsd : sign E = -1 → 1 ≤ r)
#check (@central_nonvanishing_iff_rank_zero E e hbsd : L E 1 ≠ 0 ↔ r = 0)
#check (@infinite_points_of_sign_eq_neg_one E e hbsd : sign E = -1 → Infinite E.toAffine.Point)
#check (@two_le_rank_of_central_zero_and_sign_one E e hbsd : L E 1 = 0 → sign E = 1 → 2 ≤ r)
#check (@rank_one_of_simple_central_zero E e hbsd : L E 1 = 0 → deriv (L E) 1 ≠ 0 →
  r = 1 ∧ sign E = -1)
#check (@deriv_L_zero_determines_rank_parity E e hbsd :
  (Even r ↔ 0 < (deriv (L E) 0).re) ∧ (Odd r ↔ (deriv (L E) 0).re < 0) ∧
  ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point))
#check (@central_nonvanishing_iff_finite_points_of_rank_eq E e hbsd :
  Module.rank ℤ E.toAffine.Point = (r : Cardinal) → (L E 1 ≠ 0 ↔ Finite E.toAffine.Point))
variable [fg : Module.Finite ℤ E.toAffine.Point]
#check (@central_nonvanishing_iff_finite_points E e hbsd fg : L E 1 ≠ 0 ↔ Finite E.toAffine.Point)

end GlobalParity

#print axioms Math0.HasseWeilGlobalParity.meromorphicOrderAt_L_one
#print axioms Math0.HasseWeilGlobalParity.analyticOrderAt_L_one
#print axioms Math0.HasseWeilGlobalParity.rank_eq_analyticOrderNatAt_L_one
#print axioms Math0.HasseWeilGlobalParity.global_parity_conjecture
#print axioms Math0.HasseWeilGlobalParity.even_rank_iff_sign_eq_one
#print axioms Math0.HasseWeilGlobalParity.odd_rank_iff_sign_eq_neg_one
#print axioms Math0.HasseWeilGlobalParity.rank_pos_of_sign_eq_neg_one
#print axioms Math0.HasseWeilGlobalParity.central_nonvanishing_iff_rank_zero
#print axioms Math0.HasseWeilGlobalParity.infinite_points_of_sign_eq_neg_one
#print axioms Math0.HasseWeilGlobalParity.two_le_rank_of_central_zero_and_sign_one
#print axioms Math0.HasseWeilGlobalParity.rank_one_of_simple_central_zero
#print axioms Math0.HasseWeilGlobalParity.deriv_L_zero_determines_rank_parity
#print axioms Math0.HasseWeilGlobalParity.central_nonvanishing_iff_finite_points_of_rank_eq
#print axioms Math0.HasseWeilGlobalParity.central_nonvanishing_iff_finite_points
