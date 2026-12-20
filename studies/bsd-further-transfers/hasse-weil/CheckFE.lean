import HasseWeilFE
import ModularityObstruction
import HasseWeilParity
import ModularityRat
import Lean.Util.CollectAxioms

/-! Statement checks and allowed axioms for the functional equation, parity, modularity and obstruction. -/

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
      ``ModularityConjecture.ratRed_of_dvd] do
    let actual ← collectAxioms theoremName
    unless actual.size == expected.size && expected.all actual.contains do
      throwError "unexpected axioms for {theoremName}: {actual}"
  logInfo "Hasse–Weil functional equation, analytic parity, modularity and obstruction: checks passed"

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
