/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.

`atlas_tune` below is copied from OAI/NumberTheory/BSD/WeakBSD.lean in bsd-further
(https://github.com/1337isnot1337/bsd-further, commit 1446e4a), where it is private. That file
is modified by the bsd-further project from OpenAI Math, result 386, and carries the notice
"Copyright 2026 The Formal Conjectures Authors", Apache License, Version 2.0.
-/
module

public import Mathlib
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Analytic
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
import OAI.NumberTheory.BSD.AtlasEuler

/-!
# The Hasse–Weil conjecture over ℚ, from part of the weak BSD proof

The L-series of an elliptic curve over ℚ extends to an entire function. math0's pinned
formal-conjectures (commit `c77fdd4`) states this as `HasseWeil.exists_hasAnalyticContinuation_rat`
with the label "research solved" and no proof.

The proof of weak BSD in bsd-further obtains exactly this on the way: modularity gives a
weight-two cusp form, a Mellin transform continues its L-function, and a comparison of Euler
factors identifies that L-function with Mathlib's `E.LSeries`. The three steps are the first three
lines of the proof of `WeierstrassCurve.Affine.Rat.weakBSD`. This file runs them without the
rest, so it imports 1,405 of the 14,016 modules the full theorem needs.

The statement is written with Mathlib terms only. It unfolds the upstream definition
`HasseWeil.HasAnalyticContinuation E L`, which is
`(∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s`.
-/

namespace Math0.HasseWeilRat

open OAI.NumberTheory
open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.Transcendence.Modularity
open WeierstrassCurve
open scoped OAI.NumberTheory.BSD.RADCOM

open IsLocalRing NumberField IsDedekindDomain Rat.HeightOneSpectrum in
/-- Transport the local polynomials at every prime before taking the Euler product. -/
private theorem atlas_tune (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) :
    ((↑) ∘ E.LFunction : ℕ → ℂ) = A.tune := by
  suffices E.LFunction = (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) by rw [this]; rfl
  rw [LFunction, A.coeff_euler (primesEquiv (R := 𝓞 ℚ))]
  apply congrArg
  ext1 v
  let q := primesEquiv v
  let i := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let j := (adicCompletion.padicEquiv v).toRingEquiv
  have hc : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = q.val :=
    (Nat.card_congr (ResidueField.mapEquiv i).toEquiv).trans
      ((Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _))
  have hE : (E.baseChange (v.adicCompletion ℚ)).map j.toRingHom = E.baseChange ℚ_[q] :=
    congrArg E.map (show j.toRingHom.comp (algebraMap ℚ _) = algebraMap ℚ ℚ_[q] from
      Subsingleton.elim ..)
  have : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  have ht := EC.localPair_transport (E.baseChange (v.adicCompletion ℚ)) i j (RingHom.ext
    (adicCompletionIntegers.coe_padicIntEquiv_apply v))
  rw [hE] at ht
  rw [localEulerFactor, localPowerSeries, EC.localPolynomial_eq, hc, ← ht,
    ← EC.localPolynomial_eq, hp]

/-- The **Hasse–Weil conjecture over ℚ**: the L-series of an elliptic curve over ℚ has an
analytic continuation to all of ℂ. -/
public theorem exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
  obtain ⟨A, hA, hp⟩ := RankCircuits.LT.modularity E inferInstance
  obtain ⟨L, hL, hseries, _⟩ := BSD.RADCOM.C09.Energy.Elliptic.continuation hA hp
  exact ⟨L, fun z => hL.1.analyticAt z, fun s hs => by
    rw [hseries s hs, WeierstrassCurve.LSeries, atlas_tune E A hp]⟩

end Math0.HasseWeilRat
