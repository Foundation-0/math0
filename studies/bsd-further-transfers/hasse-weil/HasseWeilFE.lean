/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.

`atlas_tune` below is copied from OAI/NumberTheory/BSD/WeakBSD.lean in bsd-further
(https://github.com/1337isnot1337/bsd-further, commit 1446e4a2e8e4e4ca21710aa47ace935c2db14e9f), where it is private. That file
is modified by the bsd-further project from OpenAI Math, result 386, and carries the notice
"Copyright 2026 The Formal Conjectures Authors", Apache License, Version 2.0.
-/
import Mathlib
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.BSD.RADCOM.Prime
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
import OAI.NumberTheory.BSD.AtlasEuler

/-!
# The Hasse–Weil functional equation over ℚ

The modularity theorem from bsd-further yields a normalized weight-two cusp form whose
coefficients agree with the arithmetic function defining Mathlib's `E.LSeries` at every index.
Its Mellin transform supplies an entire completion and the Fricke eigenvalue supplies the sign.

The level has the exact bad-prime support of the curve, with multiplicative primes of exponent
one and additive primes of exponent at least two. The result leaves the exact additive exponents
and equality with the arithmetic conductor open. The completion takes the removable values at
Gamma poles, where the literal product using Lean's totalized `Complex.Gamma` vanishes.
-/
noncomputable section
namespace Math0.HasseWeilFE

open Filter Topology CongruenceSubgroup UpperHalfPlane
open scoped Real ModularForm
open OAI.NumberTheory OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.Modularity
open WeierstrassCurve
open scoped OAI.NumberTheory.BSD.RADCOM

/-- The archimedean scaling factor at level `N`. -/
def arch (N : ℕ) (s : ℂ) : ℂ := ((√N / (2 * π) : ℝ) : ℂ) ^ s

/-- The completed L-function, defined by the punctured limit of the Gamma product. -/
def Lambda (N : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  limUnder (𝓝[≠] s) (fun z => arch N z * Complex.Gamma z * L z)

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

private theorem scale_eq (N : ℕ) (s : ℂ) : scale N s = arch N s := by
  rw [scale, arch, ← inv_div, Complex.ofReal_inv, Complex.inv_cpow,
    Complex.cpow_neg, inv_inv]
  rw [Complex.arg_ofReal_of_nonneg (by positivity)]
  exact Real.pi_ne_zero.symm

private theorem gamma_off (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, Complex.Gamma z ≠ 0 := by
  have hd := Complex.differentiable_one_div_Gamma
  rcases (hd.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have ha : AnalyticOnNhd ℂ (fun z => (Complex.Gamma z)⁻¹) Set.univ :=
      fun z _ => hd.analyticAt z
    have he : (fun z => (Complex.Gamma z)⁻¹) = (fun _ => (0 : ℂ)) :=
      ha.eq_of_eventuallyEq analyticOnNhd_const h
    simpa using congrFun he 1
  · simpa using h

private theorem lambda_eq {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}
    (hd : Differentiable ℂ (completed f)) : Lambda N (plain f) = completed f := by
  funext s
  apply Tendsto.limUnder_eq
  refine ((hd.continuous.tendsto s).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [gamma_off s] with z hz
  rw [← scale_eq, plain]
  have hn := scale_ne (N := N) z
  field_simp

/-- Separate the first term and dominate the tail by the Basel series. -/
private theorem four_bound (A : Atlas) : (1 : ℝ) / 3 ≤ ‖LSeries A.tune 4‖ := by
  let t := LSeries.term A.tune 4
  have ht : Summable t := A.tune_summable (by norm_num)
  have hs := ht.sum_add_tsum_nat_add 2
  have h1 : ∑ i ∈ Finset.range 2, t i = 1 := by
    simp [Finset.sum_range_succ, t, LSeries.term, Atlas.tune]
  rw [h1] at hs
  have hz := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at hz
  norm_num [Finset.sum_range_succ] at hz
  have hu : Summable (fun n : ℕ => ‖t (n+2)‖) := ((summable_nat_add_iff 2).mpr ht).norm
  have hb : ‖∑' n : ℕ, t (n+2)‖ ≤ ∑' n : ℕ, 1 / ((↑(n+2 : ℕ) : ℝ) ^ 2) := by
    refine (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum ?_
      ((summable_nat_add_iff 2).mpr hasSum_zeta_two.summable))
    intro n
    have hc : |(A.coeff (n+2) : ℝ)| ≤ (↑(n+2 : ℕ) : ℝ)^2 := by
      exact_mod_cast A.coeff_growth (n+2)
    unfold t
    rw [LSeries.norm_term_eq, ite_eq_right (by omega), Atlas.tune, Complex.norm_intCast,
      show (4 : ℂ).re = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    apply (div_le_div_of_nonneg_right hc (by positivity)).trans
    have hp : (↑(n+2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have hp : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  push_cast at hb
  simp only [one_div] at hb
  have hl := norm_sub_le (∑' i, t i) (∑' n : ℕ, t (n+2))
  rw [← hs, add_sub_cancel_right, norm_one, hs] at hl
  change 1 / 3 ≤ ‖∑' i, t i‖
  linarith

private theorem level_gt_one {N : ℕ} (h : 0 < N) (f : CuspForm (Gamma0 N) 2)
    (hn : (qExpansion 1 f).coeff 1 = 1) : 1 < N := by
  by_contra! hle
  obtain rfl : N = 1 := by omega
  have ht : Gamma0 1 = CongruenceSubgroup.Gamma 1 := by
    rw [Gamma_one_top, eq_top_iff]
    intro x _
    rw [Gamma0_mem]
    exact Subsingleton.elim _ _
  have hf : f = 0 := by
    clear hn
    revert f
    rw [ht, Gamma_one_coe_eq_SL]
    exact rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  rw [hf] at hn
  change (qExpansion 1 0).coeff 1 = 1 at hn
  rw [qExpansion_zero, map_zero] at hn
  exact zero_ne_one hn

/-- The level, Fricke eigenspace, local data and Mellin integral belong to the same witness. -/
def Realized (E : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ) (L : ℂ → ℂ) : Prop :=
  ∃ (A : Atlas) (f : CuspForm (Gamma0 N) 2), A.StrongAt N ∧
    (∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) ∧
    Score f A.tune ∧ (∀ n, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    fricke N f = -w • (f : ℍ → ℂ) ∧ L = plain f ∧ Lambda N L = completed f

/-- Entire continuation and completion, signed reflection, convergence, and nonvanishing at 4
for a single modular witness. -/
theorem certified (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : ℂ) (L : ℂ → ℂ), 1 < N ∧ (w = 1 ∨ w = -1) ∧ Realized E N w L ∧
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ z, AnalyticAt ℂ (Lambda N L) z) ∧
      (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s) ∧
      (∀ s : ℂ, Complex.Gamma s ≠ 0 → Lambda N L s = arch N s * Complex.Gamma s * L s) ∧
      (∀ s, Lambda N L (2 - s) = w * Lambda N L s) ∧
      1 / 3 ≤ ‖L 4‖ ∧ Lambda N L 4 ≠ 0 := by
  obtain ⟨A, ⟨N, hn⟩, he⟩ := RankCircuits.LT.modularity E inferInstance
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with hf|hf
    · exact ⟨-1, Or.inr rfl, by simpa using hf⟩
    · exact ⟨1, Or.inl rfl, by simpa using hf⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl|rfl <;> simp) hw'
  have hc (n : ℕ) : (qExpansion 1 f).coeff n = A.tune n :=
    (ModularFormClass.qExpansion_coeff_unique (f := f) (c := A.tune) one_pos
      (by simp) (fun z => hs z) n).symm
  have hN := level_gt_one hn.pos f (by rw [hc]; simp [Atlas.tune])
  have ht := atlas_tune E A he
  have hb : 1 / 3 ≤ ‖plain f 4‖ := by
    rw [plain_eq hs (by norm_num : 3/2 < (4 : ℂ).re)]
    exact four_bound A
  refine ⟨N, w, plain f, hN, hw, ⟨A, f, hn, he, hs, ?_, hw', rfl, lambda_eq hd⟩,
    (plain_diff hd).analyticAt, ?_, ?_, ?_, ?_, hb, ?_⟩
  · intro n
    exact (hc n).trans (congrFun ht n).symm
  · rw [lambda_eq hd]
    exact hd.analyticAt
  · intro s h
    rw [WeierstrassCurve.LSeries, ht]
    exact ⟨A.tune_summable h, plain_eq hs h⟩
  · intro s hg
    rw [lambda_eq hd, ← scale_eq, plain]
    have := scale_ne (N := N) s
    field_simp
  · rw [lambda_eq hd]
    exact hf
  · rw [lambda_eq hd, plain_complete (by norm_num : 0 < (4 : ℂ).re)]
    exact mul_ne_zero (mul_ne_zero (scale_ne _) (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hb))

/-- Hasse–Weil functional equation over ℚ with a removable completion. -/
theorem functionalEquation (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ,
      (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (∀ s, Lambda N L (2 - s) = w * Lambda N L s) := by
  obtain ⟨N, w, L, hN, hw, _, ha, _, he, _, hf, _⟩ := certified E
  exact ⟨N, by omega, w, hw, L, ha, fun s h => (he s h).2, hf⟩

/-- On the half-plane of convergence, the completion is the Gamma product of `E.LSeries`. -/
theorem Realized.right {E : WeierstrassCurve ℚ} [E.IsElliptic] {N : ℕ} {w : ℂ} {L : ℂ → ℂ}
    (h : Realized E N w L) {s : ℂ} (hσ : 3/2 < s.re) :
    Lambda N L s = arch N s * Complex.Gamma s * E.LSeries s := by
  obtain ⟨A, f, hn, hp, hs, _, _, _, hΛ⟩ := h
  let : NeZero N := ⟨hn.pos.ne'⟩
  rw [hΛ, equals_L hs hσ, scale_eq, WeierstrassCurve.LSeries, atlas_tune E A hp]

open Polynomial in
/-- The level is divisible by exactly the primes of bad reduction, including 2 and 3. -/
theorem Realized.support {E : WeierstrassCurve ℚ} {N : ℕ} {w : ℂ} {L : ℂ → ℂ}
    (h : Realized E N w L) (q : Nat.Primes) :
    ¬ q.val ∣ N ↔ ((E.baseChange ℚ_[q]).minimal ℤ_[q]).HasGoodReduction ℤ_[q] := by
  classical
  obtain ⟨A, _, hn, hp, _⟩ := h
  have hi : A.good q ↔ ¬ q.val ∣ N := by
    rw [hn.good, Nat.factorization_eq_zero_iff]
    simp [q.property, hn.pos.ne']
  rw [← hi]
  have hd := congrArg (fun F : ℤ[X] => F.coeff 2) (hp q)
  have hc : Nat.card (IsLocalRing.ResidueField ℤ_[q]) = q.val :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)
  have hq : (q.val : ℤ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  simp only [localPolynomial, hc, Atlas.poly, Atlas.det] at hd
  split_ifs at hd <;>
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X] at hd <;>
    norm_num at hd <;>
    first | exact iff_of_true (by assumption) (by assumption)
          | exact iff_of_false (by assumption) (by assumption)
          | exact (hq hd).elim | exact (hq hd.symm).elim
          | exact (q.property.ne_zero hd).elim

/-- The literal, totalized product cannot satisfy the global reflection. -/
theorem raw_impossible (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) (hN : 0 < N) (w : ℂ) (hw : w ≠ 0) (L : ℂ → ℂ)
    (agree : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) :
    ¬ ∀ s : ℂ, arch N (2 - s) * Complex.Gamma (2 - s) * L (2 - s) =
      w * (arch N s * Complex.Gamma s * L s) := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨_, _, Q, _, _, _, _, _, hQ, _, _, hb, _⟩ := certified E
  have h4 : 3 / 2 < (4 : ℂ).re := by norm_num
  have hl : L 4 ≠ 0 := by
    rw [agree 4 h4, ← (hQ 4 h4).2]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hb)
  intro he
  have hh := he 4
  rw [show (2 : ℂ) - 4 = -(↑(2 : ℕ) : ℂ) by norm_num, Complex.Gamma_neg_nat_eq_zero,
    mul_zero, zero_mul, ← scale_eq] at hh
  exact (mul_ne_zero hw (mul_ne_zero (mul_ne_zero (scale_ne _)
    (Complex.Gamma_ne_zero_of_re_pos (by norm_num))) hl)) hh.symm

/-- The four normalized eigenform coefficient laws for weight two at the width-one cusp
of `Gamma0 N`. -/
theorem widthOneLaws {N : ℕ} {A : Atlas} (hn : A.StrongAt N)
    {f : CuspForm (Gamma0 N) 2} (hs : Score f A.tune) :
    let a := fun n => (qExpansion 1 f).coeff n
    a 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → a (n*m) = a n * a m) ∧
    (∀ p r : ℕ, p.Prime → 2 ≤ r → (N : ZMod p) ≠ 0 →
      a (p^r) = a p * a (p^(r-1)) - (p : ℂ)^((2 : ℤ)-1) * a (p^(r-2))) ∧
    ∀ p r : ℕ, p.Prime → 2 ≤ r → (N : ZMod p) = 0 → a (p^r) = (a p)^r := by
  let : NeZero N := ⟨hn.pos.ne'⟩
  have hc (n : ℕ) : (qExpansion 1 f).coeff n = (A.coeff n : ℂ) :=
    (ModularFormClass.qExpansion_coeff_unique (f := f) (c := A.tune) one_pos
      (by simp) (fun z => hs z) n).symm
  have hg (p : ℕ) (hp : p.Prime) : A.good ⟨p,hp⟩ ↔ (N : ZMod p) ≠ 0 := by
    refine (hn.good ⟨p,hp⟩).trans ?_
    change N.factorization p = 0 ↔ _
    rw [Nat.factorization_eq_zero_iff, Ne, ZMod.natCast_eq_zero_iff]
    simp [hp, hn.pos.ne']
  dsimp only
  simp only [hc]
  refine ⟨by simp, fun m n h => by rw [A.coeff_mul h.symm, Int.cast_mul], ?_, ?_⟩
  · intro p r hp hr h
    let q : Nat.Primes := ⟨p,hp⟩
    have hq : A.good q := (hg p hp).mpr h
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    have hpp (i : ℕ) : A.coeff (p^i) = A.pp q i := A.coeff_pp q i
    have ht : A.coeff p = A.trace q := A.coeff_prime q
    rw [ht, hpp, hpp, hpp, Atlas.pp, Atlas.det, ite_eq_left hq]
    norm_num [q]
  · intro p r hp _ h
    let q : Nat.Primes := ⟨p,hp⟩
    have hq : ¬A.good q := fun h' => (hg p hp).mp h' h
    have ht : A.coeff p = A.trace q := A.coeff_prime q
    rw [ht, show A.coeff (p^r) = A.pp q r from A.coeff_pp q r, A.pp_bad q hq, Int.cast_pow]

end Math0.HasseWeilFE
