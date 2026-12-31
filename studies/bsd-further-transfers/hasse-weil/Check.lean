import HasseWeilRat
import Lean.Util.CollectAxioms

/-! Fails unless the theorem has the stated type, written here with Mathlib terms only, and uses
no axiom other than `propext`, `Classical.choice` and `Quot.sound`. The pattern follows
`checks/Proof.lean` in bsd-further. -/

example (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s :=
  Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat E

open Lean in
run_cmd do
  for ax in ← collectAxioms ``Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo "Hasse–Weil over ℚ: axiom check passed"

#print axioms Math0.HasseWeilRat.exists_hasAnalyticContinuation_rat
