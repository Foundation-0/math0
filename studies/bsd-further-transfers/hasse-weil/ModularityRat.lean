/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import HasseWeilFE

/-! # Width-one modularity over ℚ

Use the local polynomial of a minimal equation at each prime, independently of the
rational equation presented. Fourier coefficients are taken at infinity with period one.
-/
noncomputable section

open OAI.NumberTheory.Transcendence.Modularity

namespace WeierstrassCurve

/-- The negative linear coefficient of the local Euler polynomial. The value at
nonprimes is set to zero. -/
def eulerAp (E : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    (-((E.baseChange ℚ_[p]).localPolynomial ℤ_[p]).coeff 1)
  else 0

variable (E : WeierstrassCurve ℚ)

theorem eulerAp_eq_neg_coeff (p : ℕ) [hp : Fact p.Prime] :
    E.eulerAp p = -((E.baseChange ℚ_[p]).localPolynomial ℤ_[p]).coeff 1 := by
  rw [eulerAp, dite_eq_left hp.out]

variable [E.IsElliptic]

/-- A rational change of Weierstrass coordinates preserves the entire Euler polynomial.
The minimal integral model of E is also a model of the changed equation. -/
theorem localPolynomial_variableChange (v : VariableChange ℚ) (p : ℕ) [Fact p.Prime] :
    ((v • E).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      (E.baseChange ℚ_[p]).localPolynomial ℤ_[p] := by
  have : (E.baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  have : ((v • E).baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  have hm := EC.isModel ℤ_[p] (E.baseChange ℚ_[p])
  have hm' : EC.IsModel ((v • E).baseChange ℚ_[p]) (EC.model ℤ_[p] (E.baseChange ℚ_[p])) := by
    obtain ⟨u, hu⟩ := hm.iso
    refine ⟨⟨u * (v.map (algebraMap ℚ ℚ_[p]))⁻¹, ?_⟩, hm.eco⟩
    rw [mul_smul, baseChange, ← map_variableChange, inv_smul_smul]
    exact hu
  rw [EC.localPolynomial_eq, EC.localPolynomial_eq, hm'.localPair_eq, hm.localPair_eq]

/-- Invariance under every ℚ-isomorphism given by an admissible variable change. -/
theorem eulerAp_variableChange (v : VariableChange ℚ) (p : ℕ) :
    (v • E).eulerAp p = E.eulerAp p := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [eulerAp_eq_neg_coeff, eulerAp_eq_neg_coeff, localPolynomial_variableChange]
  · simp [eulerAp, hp]

omit [E.IsElliptic] in
open Polynomial in
private theorem eulerAp_eq_localPair (p : ℕ) [Fact p.Prime] :
    E.eulerAp p = (EC.localPair ℤ_[p] (E.baseChange ℚ_[p])).1 := by
  rw [eulerAp_eq_neg_coeff, EC.localPolynomial_eq]
  norm_num [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]

/-- Any integral model with smooth special fiber gives the trace by counting projective
points over the prime field. The model may be obtained by a change over ℚₚ. -/
theorem eulerAp_good_integral (p : ℕ) [Fact p.Prime] (M : WeierstrassCurve ℤ_[p])
    (hM : ∃ v : VariableChange ℚ_[p], v • E.baseChange ℚ_[p] = M.baseChange ℚ_[p])
    (hg : (M.map PadicInt.toZMod).IsElliptic) :
    E.eulerAp p = (p : ℤ) + 1 - Nat.card (M.map PadicInt.toZMod).toProjective.Point := by
  classical
  have : (E.baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  have hΔ := (M.map PadicInt.toZMod).isUnit_Δ.ne_zero
  have : M.IsElliptic := by
    rw [isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    rwa [map_Δ] at hΔ
  have hm : EC.IsModel (E.baseChange ℚ_[p]) M := ⟨hM, EC.economical_good ℤ_[p] ℚ_[p] M⟩
  have hred : EC.localPair ℤ_[p] (E.baseChange ℚ_[p]) = EC.redPair (M.map PadicInt.toZMod) := by
    rw [hm.localPair_eq, ← EC.redPair_equiv _ PadicInt.residueField, map_map,
      PadicInt.toZMod_eq_residueField_comp_residue]
  rw [eulerAp_eq_localPair, hred, EC.redPair, ite_eq_left hΔ, Nat.card_zmod,
    Nat.card_congr (Projective.Point.toAffineAddEquiv (M.map PadicInt.toZMod).toProjective).toEquiv]

/-- At a prime of good reduction one can take Mathlib's minimal equation itself. -/
theorem eulerAp_of_goodReduction (p : ℕ) [Fact p.Prime]
    (hg : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    E.eulerAp p = (p : ℤ) + 1 - Nat.card
      ((((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).map
        PadicInt.residueField.toRingHom).toProjective.Point := by
  have : (E.baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  have := (hasGoodReduction_iff_isElliptic_reduction ℤ_[p]).mp hg
  rw [reduction, map_map, ← PadicInt.toZMod_eq_residueField_comp_residue]
  refine E.eulerAp_good_integral p _ (EC.isModel ℤ_[p] (E.baseChange ℚ_[p])).iso ?_
  rw [PadicInt.toZMod_eq_residueField_comp_residue, ← map_map]
  rw [isElliptic_iff, map_Δ]
  exact ((isElliptic_iff _).mp this).map _

/-- For an integral equation with smooth reduction the formula uses ordinary
coefficient reduction modulo p. -/
theorem eulerAp_of_integral (W : WeierstrassCurve ℤ) (hW : W.baseChange ℚ = E)
    (p : ℕ) [Fact p.Prime] (hg : (W.baseChange (ZMod p)).IsElliptic) :
    E.eulerAp p = (p : ℤ) + 1 - Nat.card (W.baseChange (ZMod p)).toProjective.Point := by
  have hbase : E.baseChange ℚ_[p] = (W.baseChange ℤ_[p]).baseChange ℚ_[p] := by
    rw [← hW, baseChange, baseChange, baseChange, baseChange, map_map, map_map]
    exact congrArg W.map (Subsingleton.elim ..)
  have hred : (W.baseChange ℤ_[p]).map PadicInt.toZMod = W.baseChange (ZMod p) := by
    rw [baseChange, baseChange, map_map]
    exact congrArg W.map (Subsingleton.elim ..)
  rw [← hred] at hg ⊢
  exact E.eulerAp_good_integral p _ ⟨1, (one_smul _ _).trans hbase⟩ hg

end WeierstrassCurve

namespace Math0.ModularityRat

open UpperHalfPlane CongruenceSubgroup Math0.HasseWeilFE WeierstrassCurve
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped ModularForm OAI.NumberTheory.BSD.RADCOM

/-- Fourier coefficient for the local parameter exp(2πiz) at infinity. -/
def width1Coeff {N : ℕ} (f : CuspForm (Gamma0 N) 2) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

/-- Weight-two eigenform laws at width one, including the recurrence at primes of the level. -/
def IsNormalisedWidth1Eigenform (N : ℕ) (f : CuspForm (Gamma0 N) 2) : Prop :=
  let a := width1Coeff f
  a 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
    (∀ p k : ℕ, p.Prime → (N : ZMod p) ≠ 0 →
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
    ∀ p k : ℕ, p.Prime → (N : ZMod p) = 0 →
      a (p ^ (k + 1)) = a p * a (p ^ k)

private theorem eigenform_of_score {N : ℕ} {A : Atlas} (hn : A.StrongAt N)
    {f : CuspForm (Gamma0 N) 2} (hs : Score f A.tune) :
    IsNormalisedWidth1Eigenform N f := by
  obtain ⟨h1, hm, hg, hb⟩ := widthOneLaws hn hs
  refine ⟨h1, fun m n h => hm n m h.symm, ?_, ?_⟩
  · intro p k hp h
    simpa [width1Coeff] using hg p (k + 2) hp (by omega) h
  · intro p k hp h
    have hpow (i : ℕ) : width1Coeff f (p ^ i) = width1Coeff f p ^ i := by
      match i with
      | 0 => simpa using (show width1Coeff f 1 = 1 from h1)
      | 1 => simp
      | i + 2 => exact hb p (i + 2) hp (by omega) h
    rw [hpow, hpow, pow_succ']

open Polynomial in
private theorem prime_data {N : ℕ} {A : Atlas} (hn : A.StrongAt N)
    {f : CuspForm (Gamma0 N) 2} (hs : Score f A.tune) {E : WeierstrassCurve ℚ}
    (he : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (p : ℕ) [hp : Fact p.Prime] :
    width1Coeff f p = E.eulerAp p ∧
      (E.baseChange ℚ_[p]).localPolynomial ℤ_[p] =
        1 - C (E.eulerAp p) * X + C (if (N : ZMod p) = 0 then 0 else (p : ℤ)) * X ^ 2 := by
  let : NeZero N := ⟨hn.pos.ne'⟩
  let q : Nat.Primes := ⟨p, hp.out⟩
  have hpoly : (E.baseChange ℚ_[p]).localPolynomial ℤ_[p] = A.poly q := he q
  have ht : E.eulerAp p = A.trace q := by
    rw [eulerAp_eq_neg_coeff, hpoly, Atlas.poly]
    norm_num [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
  have hc : width1Coeff f p = (A.coeff p : ℂ) :=
    (ModularFormClass.qExpansion_coeff_unique (f := f) (c := A.tune) one_pos
      (by simp) (fun z => hs z) p).symm
  have hg : A.good q ↔ (N : ZMod p) ≠ 0 := by
    rw [hn.good, Nat.factorization_eq_zero_iff, Ne, ZMod.natCast_eq_zero_iff]
    simp [q, hp.out, hn.pos.ne']
  constructor
  · rw [hc, ht, show A.coeff p = A.trace q from A.coeff_prime q]
  · rw [hpoly, Atlas.poly, ht, Atlas.det]
    simp [hg, q]

open Polynomial in
/-- The same form recovers every Dirichlet coefficient and the local polynomial at
every prime. The level is supported exactly at the primes of bad reduction. -/
theorem modularity_rat_all (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), 1 < (N : ℕ) ∧
      IsNormalisedWidth1Eigenform N f ∧ (∀ n, width1Coeff f n = (E.LFunction n : ℂ)) ∧
      ∀ (p : ℕ) [Fact p.Prime], width1Coeff f p = E.eulerAp p ∧
        (E.baseChange ℚ_[p]).localPolynomial ℤ_[p] =
          1 - C (E.eulerAp p) * X + C (if (N : ZMod p) = 0 then 0 else (p : ℤ)) * X ^ 2 ∧
        ((N : ZMod p) ≠ 0 ↔ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) := by
  obtain ⟨N, w, L, hN, _, hr, _⟩ := certified E
  have supp := hr.support
  obtain ⟨A, f, hn, he, hs, hc, _⟩ := hr
  refine ⟨⟨N, hn.pos⟩, f, hN, eigenform_of_score hn hs, hc, ?_⟩
  intro p hp
  obtain ⟨ha, hpoly⟩ := prime_data hn hs he p
  refine ⟨ha, hpoly, ?_⟩
  change (N : ZMod p) ≠ 0 ↔ _
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact supp ⟨p, hp.out⟩

/-- Width-one modularity at the primes away from the level. -/
theorem modularity_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), 1 < (N : ℕ) ∧
      IsNormalisedWidth1Eigenform N f ∧
      ∀ p : ℕ, p.Prime → (N : ZMod p) ≠ 0 → width1Coeff f p = E.eulerAp p := by
  obtain ⟨N, f, hN, hf, _, hp⟩ := modularity_rat_all E
  refine ⟨N, f, hN, hf, ?_⟩
  intro p h _
  let : Fact p.Prime := ⟨h⟩
  exact (hp p).1

/-- The trace is the prime coefficient of Mathlib's global L-function, also at bad primes. -/
theorem eulerAp_eq_LFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime) :
    E.eulerAp p = E.LFunction p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, _, _, hc, he⟩ := modularity_rat_all E
  exact Int.cast_injective (α := ℂ) ((he p).1.symm.trans (hc p))

end Math0.ModularityRat
