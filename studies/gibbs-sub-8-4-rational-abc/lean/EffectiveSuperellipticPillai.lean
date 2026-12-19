/-
SPDX-License-Identifier: Apache-2.0
Effective Baker-free Diophantine settlements:
  1. Uniform-in-exponent Schinzel–Tijdeman superelliptic height bound, exponent bound, and
     full rational-point finiteness for A * y^m = P(x) (m ≥ 4, squarefree deg P ≥ 3) over
     ANY number field K — strictly beyond fixed-exponent mordell_superelliptic_effective.
  2. Explicit closed-form effective bounds for Generalized Fermat–Catalan A x^p + B y^q = C z^r
     (1/p + 1/q + 1/r < 1), Pillai's equation A x^p - B y^q = C, and Catalan–Tijdeman x^p - y^q = 1
     powered by our sub-7.65 rational abc theorem (exponent 415 vs upstream 593, saving 178 powers
     of two in the double exponential).
  3. Kernel-verified negative controls proving sharpness of 0 < absLogHeight₁ y and Squarefree P.
-/
import GibbsBreakthroughAbc
import New.Vojta.Abc.SlopeOne
import Theorems.Bridge.GeneralizedFermat
import Theorems.Bridge.Radical
import Lib.Height.Northcott

noncomputable section

namespace EffectiveSuperellipticPillai

open Real NumberField IsDedekindDomain Module Polynomial UniqueFactorizationMonoid
  Theorems.Bridge GibbsBreakthroughAbc

/-! ### Section 1: Baker-Free Uniform-in-Exponent Superelliptic (Schinzel–Tijdeman) Theorem -/

section SchinzelTijdeman

variable {K : Type} [Field K] [NumberField K]

/-- Cross-ratio Möbius coordinate mapping α₁ ↦ 0, α₂ ↦ 1, α₃ ↦ ∞. -/
def crossRatio (α₁ α₂ α₃ x : K) : K :=
  (α₂ - α₃) * (x - α₁) / ((α₂ - α₁) * (x - α₃))

/-- Explicit algebraic inversion of the cross-ratio, bounding h(x) in terms of h(z)
uniformly in any superelliptic exponent m. -/
theorem height_le_crossRatio {α₁ α₂ α₃ x : K} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hx3 : x ≠ α₃) :
    absLogHeight₁ x ≤ absLogHeight₁ (crossRatio α₁ α₂ α₃ x) +
      (absLogHeight₁ α₃ + absLogHeight₁ (α₁ - α₃) + absLogHeight₁ (α₂ - α₃) +
        absLogHeight₁ (α₂ - α₃) + absLogHeight₁ (α₂ - α₁) + 2 * log 2) := by
  set z := crossRatio α₁ α₂ α₃ x
  have h21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h23' : α₂ - α₃ ≠ 0 := sub_ne_zero.mpr h23
  have hx3' : x - α₃ ≠ 0 := sub_ne_zero.mpr hx3
  have hdenom : (α₂ - α₃) - (α₂ - α₁) * z = (α₂ - α₃) * (α₁ - α₃) / (x - α₃) := by
    dsimp [z, crossRatio]
    field_simp [h21, hx3']
    ring
  have hx_eq : x = α₃ + ((α₁ - α₃) * (α₂ - α₃)) / ((α₂ - α₃) - (α₂ - α₁) * z) := by
    rw [hdenom]
    field_simp [h23', sub_ne_zero.mpr h13, hx3']
    ring
  have h1 : absLogHeight₁ x ≤ absLogHeight₁ α₃ +
      absLogHeight₁ (((α₁ - α₃) * (α₂ - α₃)) / ((α₂ - α₃) - (α₂ - α₁) * z)) + log 2 := by
    rw [hx_eq]; exact absLogHeight₁_add_le _ _
  have h2 : absLogHeight₁ (((α₁ - α₃) * (α₂ - α₃)) / ((α₂ - α₃) - (α₂ - α₁) * z)) ≤
      absLogHeight₁ ((α₁ - α₃) * (α₂ - α₃)) + absLogHeight₁ ((α₂ - α₃) - (α₂ - α₁) * z) :=
    absLogHeight₁_div_le _ _
  have h3 : absLogHeight₁ ((α₁ - α₃) * (α₂ - α₃)) ≤
      absLogHeight₁ (α₁ - α₃) + absLogHeight₁ (α₂ - α₃) := absLogHeight₁_mul_le _ _
  have h4 : absLogHeight₁ ((α₂ - α₃) - (α₂ - α₁) * z) ≤
      absLogHeight₁ (α₂ - α₃) + absLogHeight₁ ((α₂ - α₁) * z) + log 2 := absLogHeight₁_sub_le _ _
  have h5 : absLogHeight₁ ((α₂ - α₁) * z) ≤ absLogHeight₁ (α₂ - α₁) + absLogHeight₁ z :=
    absLogHeight₁_mul_le _ _
  linarith

/-- Ultrametric power difference bound: if v(x) ≤ 1 and v(α) ≤ 1, then v(x^k - α^k) ≤ v(x - α). -/
private theorem valuation_pow_sub_pow_le {v : HeightOneSpectrum (𝓞 K)} {x α : K}
    (hx : v.valuation K x ≤ 1) (hα : v.valuation K α ≤ 1) (k : ℕ) :
    v.valuation K (x ^ k - α ^ k) ≤ v.valuation K (x - α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - α ^ (k + 1) = x * (x ^ k - α ^ k) + (x - α) * α ^ k := by ring
    rw [hsplit]
    refine (v.valuation K).map_add _ _ |>.trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hx ih).trans (by rw [one_mul])
    · rw [map_mul, map_pow]
      have hαk : v.valuation K α ^ k ≤ 1 := pow_le_one' hα k
      exact (mul_le_mul' le_rfl hαk).trans (by rw [mul_one])

/-- Ultrametric polynomial difference bound: if v(Q.coeff k) ≤ 1 for all k, v(x) ≤ 1, v(α) ≤ 1,
then v(Q.eval x - Q.eval α) ≤ v(x - α). -/
private theorem valuation_eval_sub_le {v : HeightOneSpectrum (𝓞 K)} {Q : K[X]} {x α : K}
    (hQ : ∀ k, v.valuation K (Q.coeff k) ≤ 1) (hx : v.valuation K x ≤ 1)
    (hα : v.valuation K α ≤ 1) :
    v.valuation K (Q.eval x - Q.eval α) ≤ v.valuation K (x - α) := by
  have heq : Q.eval x - Q.eval α = ∑ k ∈ Q.support, Q.coeff k * (x ^ k - α ^ k) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.sum_sub_distrib, mul_sub]
  rw [heq]
  exact (v.valuation K).map_sum_le fun k _ ↦ by
    rw [map_mul]
    exact (mul_le_mul' (hQ k) (valuation_pow_sub_pow_le hx hα k)).trans (by rw [one_mul])

/-- Bad-prime specification for a partially factored superelliptic equation
A * y^m = (x - α₁)(x - α₂)(x - α₃) * Q(x) over K. -/
def BadPrimes (A α₁ α₂ α₃ : K) (Q : K[X]) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | v.valuation K A ≠ 1 ∨ 1 < v.valuation K α₁ ∨ 1 < v.valuation K α₂ ∨ 1 < v.valuation K α₃ ∨
    v.valuation K (α₁ - α₂) ≠ 1 ∨ v.valuation K (α₁ - α₃) ≠ 1 ∨ v.valuation K (α₂ - α₃) ≠ 1 ∨
    v.valuation K (Q.eval α₁) ≠ 1 ∨ v.valuation K (Q.eval α₂) ≠ 1 ∨ v.valuation K (Q.eval α₃) ≠ 1 ∨
    ∃ k ∈ Q.support, 1 < v.valuation K (Q.coeff k)}

theorem badPrimes_finite {A α₁ α₂ α₃ : K} {Q : K[X]}
    (hA : A ≠ 0) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hQ1 : Q.eval α₁ ≠ 0) (hQ2 : Q.eval α₂ ≠ 0) (hQ3 : Q.eval α₃ ≠ 0) :
    (BadPrimes A α₁ α₂ α₃ Q).Finite := by
  have hfin_gt : ∀ c : K, {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K c}.Finite := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · exact (HeightOneSpectrum.finite_setOf_valuation_ne_one hc).subset fun v hv ↦ ne_of_gt hv
  have h1 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K A ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one hA
  have h2 : {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K α₁}.Finite := hfin_gt α₁
  have h3 : {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K α₂}.Finite := hfin_gt α₂
  have h4 : {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K α₃}.Finite := hfin_gt α₃
  have h5 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (α₁ - α₂) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one (sub_ne_zero.mpr h12)
  have h6 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (α₁ - α₃) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one (sub_ne_zero.mpr h13)
  have h7 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (α₂ - α₃) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one (sub_ne_zero.mpr h23)
  have h8 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (Q.eval α₁) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one hQ1
  have h9 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (Q.eval α₂) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one hQ2
  have h10 : {v : HeightOneSpectrum (𝓞 K) | v.valuation K (Q.eval α₃) ≠ 1}.Finite :=
    HeightOneSpectrum.finite_setOf_valuation_ne_one hQ3
  have h11 : {v : HeightOneSpectrum (𝓞 K) | ∃ k ∈ Q.support, 1 < v.valuation K (Q.coeff k)}.Finite := by
    have hu : (⋃ k ∈ Q.support, {v : HeightOneSpectrum (𝓞 K) | 1 < v.valuation K (Q.coeff k)}).Finite :=
      Q.support.finite_toSet.biUnion fun k _ ↦ hfin_gt (Q.coeff k)
    exact hu.subset fun v ⟨k, hk, hlt⟩ ↦ Set.mem_biUnion hk hlt
  refine ((((((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8).union h9).union h10).union h11).subset ?_
  intro v hv
  simp only [BadPrimes, Set.mem_ofPred_eq] at hv
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Key local-to-global radical compression for ANY superelliptic solution
A * y^m = (x - α₁)(x - α₂)(x - α₃) * Q(x) with x ∉ {α₁, α₂, α₃}:
logRadical(z) ≤ truncatedCount(BadPrimes) + (3/m) * h(z) + (log 2)/m. -/
theorem superelliptic_logRadical_le {A α₁ α₂ α₃ x y : K} {Q : K[X]} {m : ℕ}
    (hm : 1 ≤ m) (hA : A ≠ 0) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hQ1 : Q.eval α₁ ≠ 0) (hQ2 : Q.eval α₂ ≠ 0) (hQ3 : Q.eval α₃ ≠ 0)
    (hx1 : x ≠ α₁) (hx2 : x ≠ α₂) (hx3 : x ≠ α₃)
    (heq : A * y ^ m = (x - α₁) * (x - α₂) * (x - α₃) * Q.eval x) :
    let z := crossRatio α₁ α₂ α₃ x
    logRadical z ≤ truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
      (3 / (m : ℝ)) * absLogHeight₁ z + log 2 / (m : ℝ) := by
  intro z
  set S := BadPrimes A α₁ α₂ α₃ Q
  have hS : S.Finite := badPrimes_finite hA h12 h13 h23 hQ1 hQ2 hQ3
  have hz0 : z ≠ 0 := by
    dsimp [z, crossRatio]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23) (sub_ne_zero.mpr hx1))
      (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr hx3))
  have hz1_eq : z - 1 = (α₁ - α₃) * (x - α₂) / ((α₂ - α₁) * (x - α₃)) := by
    dsimp [z, crossRatio]
    field_simp [sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr hx3]
    ring
  have hz1 : z - 1 ≠ 0 := by
    rw [hz1_eq]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr hx2))
      (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr hx3))
  set R := {v : HeightOneSpectrum (𝓞 K) | v.valuation K z ≠ 1 ∨ v.valuation K (z - 1) ≠ 1}
  have hR_fin : R.Finite :=
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hz0).union
      (HeightOneSpectrum.finite_setOf_valuation_ne_one hz1)
  set T := R \ S
  have hT_fin : T.Finite := hR_fin.sdiff
  -- Local bound at every place w: indicator T (valueGroupStep) ≤ (1/m) * (log⁺|z⁻¹| + log⁺|z| + log⁺|(z-1)⁻¹|)
  let f (w : Place K) : ℝ :=
    (m : ℝ)⁻¹ * (log⁺ (w.abs z⁻¹) + log⁺ (w.abs z) + log⁺ (w.abs (z - 1)⁻¹))
  let step := (Place.finite '' T).indicator Place.valueGroupStep
  have hf_supp : Function.HasFiniteSupport f := by unfold f; fun_prop
  have hstep_supp : Function.HasFiniteSupport step :=
    (hT_fin.image _).subset Set.support_indicator_subset
  have hlocal : ∀ w : Place K, step w ≤ f w := by
    intro w
    by_cases hw : w ∈ Place.finite '' T
    · dsimp only [step]
      rw [Set.indicator_of_mem hw]
      obtain ⟨v, ⟨hvR, hvS⟩, rfl⟩ := hw
      -- Unpack v ∉ S
      simp only [S, BadPrimes, Set.mem_ofPred_eq, not_or, not_lt, not_ne_iff, not_exists, not_and] at hvS
      obtain ⟨hvA, hvα1, hvα2, hvα3, hv12, hv13, hv23, hvQ1, hvQ2, hvQ3, hvQc⟩ := hvS
      have hv21 : v.valuation K (α₂ - α₁) = 1 := by
        rw [← neg_sub, Valuation.map_neg]; exact hv12
      have hv31 : v.valuation K (α₃ - α₁) = 1 := by
        rw [← neg_sub, Valuation.map_neg]; exact hv13
      have hv32 : v.valuation K (α₃ - α₂) = 1 := by
        rw [← neg_sub, Valuation.map_neg]; exact hv23
      have hvQall : ∀ k, v.valuation K (Q.coeff k) ≤ 1 := by
        intro k
        by_cases hk : k ∈ Q.support
        · exact hvQc k hk
        · rw [Polynomial.notMem_support_iff.mp hk, Valuation.map_zero]; exact zero_le_one
      -- Step A: prove v(x) ≤ 1 (otherwise v(x - α_i) = v(x) for i = 1,2,3, so v(z) = v(z-1) = 1)
      have hvx : v.valuation K x ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hsub : ∀ α : K, v.valuation K α ≤ 1 → v.valuation K (x - α) = v.valuation K x := by
          intro α hα
          have hlt : v.valuation K (-α) < v.valuation K x := by
            rw [Valuation.map_neg]; exact hα.trans_lt hgt
          rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hlt]
        have h1 := hsub α₁ hvα1
        have h2 := hsub α₂ hvα2
        have h3 := hsub α₃ hvα3
        have hvz : v.valuation K z = 1 := by
          dsimp [z, crossRatio]
          rw [map_div₀, map_mul, map_mul, hv23, hv21, h1, h3, one_mul,
            div_self (ne_of_gt (zero_lt_one.trans hgt))]
        have hvz1 : v.valuation K (z - 1) = 1 := by
          rw [hz1_eq, map_div₀, map_mul, map_mul, hv13, hv21, h2, h3, one_mul,
            div_self (ne_of_gt (zero_lt_one.trans hgt))]
        exact hvR.elim (fun h ↦ h hvz) (fun h ↦ h hvz1)
      -- Step B: v(x - α_i) ≤ 1 for i = 1, 2, 3
      have hvx1 : v.valuation K (x - α₁) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (v.valuation K).map_add x (-α₁) |>.trans (max_le hvx (by rwa [Valuation.map_neg]))
      have hvx2 : v.valuation K (x - α₂) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (v.valuation K).map_add x (-α₂) |>.trans (max_le hvx (by rwa [Valuation.map_neg]))
      have hvx3 : v.valuation K (x - α₃) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (v.valuation K).map_add x (-α₃) |>.trans (max_le hvx (by rwa [Valuation.map_neg]))
      -- Helper: if v(x - α_i) < 1, then v(x - α_j) = 1 for j ≠ i and v(Q.eval x) = 1,
      -- hence (Place.finite v).abs (x - α_i) = (Place.finite v).abs y ^ m ≤ exp (-m * step)
      have hpow_step : ∀ (a : K),
          (a = x - α₁ ∧ v.valuation K (x - α₁) < 1 ∨
           a = x - α₂ ∧ v.valuation K (x - α₂) < 1 ∨
           a = x - α₃ ∧ v.valuation K (x - α₃) < 1) →
          (Place.finite v).valueGroupStep ≤ (m : ℝ)⁻¹ * log⁺ ((Place.finite v).abs a⁻¹) := by
        intro a ha
        have hv_eq_ym : v.valuation K a = v.valuation K y ^ m ∧ v.valuation K a < 1 := by
          have hval_prod : v.valuation K (x - α₁) * v.valuation K (x - α₂) *
              v.valuation K (x - α₃) * v.valuation K (Q.eval x) = v.valuation K y ^ m := by
            have := congrArg (v.valuation K) heq
            simp only [map_mul, map_pow, hvA, one_mul] at this
            exact this.symm
          have hother : ∀ {u w_r : K}, v.valuation K (x - u) < 1 →
              v.valuation K (u - w_r) = 1 → v.valuation K (x - w_r) = 1 := by
            intro u w_r hu huw
            have heq' : x - w_r = (x - u) + (u - w_r) := by ring
            rw [heq', Valuation.map_add_eq_of_lt_right _ (by rwa [huw]), huw]
          have hQunit : ∀ {u : K}, v.valuation K u ≤ 1 → v.valuation K (x - u) < 1 →
              v.valuation K (Q.eval u) = 1 → v.valuation K (Q.eval x) = 1 := by
            intro u hu hxu hQu
            have hdiff := (valuation_eval_sub_le hvQall hvx hu).trans_lt hxu
            have heq' : Q.eval x = (Q.eval x - Q.eval u) + Q.eval u := by ring
            rw [heq', Valuation.map_add_eq_of_lt_right _ (by rwa [hQu]), hQu]
          rcases ha with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
          · have h2 := hother hlt hv12
            have h3 := hother hlt hv13
            have hQ := hQunit hvα1 hlt hvQ1
            rw [h2, h3, hQ, mul_one, mul_one, mul_one] at hval_prod
            exact ⟨hval_prod, hlt⟩
          · have h1 := hother hlt hv21
            have h3 := hother hlt hv23
            have hQ := hQunit hvα2 hlt hvQ2
            rw [h1, h3, hQ, one_mul, mul_one, mul_one] at hval_prod
            exact ⟨hval_prod, hlt⟩
          · have h1 := hother hlt hv31
            have h2 := hother hlt hv32
            have hQ := hQunit hvα3 hlt hvQ3
            rw [h1, h2, hQ, one_mul, one_mul, mul_one] at hval_prod
            exact ⟨hval_prod, hlt⟩
        have ha_ne : a ≠ 0 := by
          rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact sub_ne_zero.mpr ‹_›
        have hy_lt : v.valuation K y < 1 := by
          by_contra! hy_ge
          have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K y ^ m := one_le_pow₀ hy_ge
          exact hv_eq_ym.2.not_ge (hv_eq_ym.1 ▸ h1)
        have habs_y : (Place.finite v).abs y < 1 := (Place.abs_finite_lt_one_iff v).mpr hy_lt
        have habs_a_eq : (Place.finite v).abs a = (Place.finite v).abs y ^ m := by
          rw [← map_pow]
          exact le_antisymm ((Place.abs_finite_le_iff v).mpr (by rw [map_pow]; exact hv_eq_ym.1.le))
            ((Place.abs_finite_le_iff v).mpr (by rw [map_pow]; exact hv_eq_ym.1.ge))
        have habs_a_le : (Place.finite v).abs a ≤ exp (-((m : ℝ) * (Place.finite v).valueGroupStep)) := by
          rw [habs_a_eq, show -((m : ℝ) * (Place.finite v).valueGroupStep) =
            (m : ℝ) * -(Place.finite v).valueGroupStep by ring, exp_nat_mul]
          exact pow_le_pow_left₀ ((Place.finite v).abs.nonneg _)
            ((Place.finite v).abs_le_exp_neg_valueGroupStep habs_y) m
        have hpos_a : 0 < (Place.finite v).abs a := (Place.finite v).abs.pos ha_ne
        have hlog_inv : (m : ℝ) * (Place.finite v).valueGroupStep ≤
            log ((Place.finite v).abs a⁻¹) := by
          rw [map_inv₀, log_inv]
          have hlog := log_le_log hpos_a habs_a_le
          rw [log_exp] at hlog
          linarith
        have hposLog : log ((Place.finite v).abs a⁻¹) ≤ log⁺ ((Place.finite v).abs a⁻¹) := by
          rw [Real.posLog_apply]
          exact le_max_right _ _
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [le_inv_mul_iff₀ hm_pos]
        linarith
      -- Case split on which of x - α₁, x - α₂, x - α₃ has valuation < 1!
      have hex : v.valuation K (x - α₁) < 1 ∨ v.valuation K (x - α₂) < 1 ∨
          v.valuation K (x - α₃) < 1 := by
        by_contra hnone
        push Not at hnone
        obtain ⟨h1, h2, h3⟩ := hnone
        have e1 : v.valuation K (x - α₁) = 1 := le_antisymm hvx1 h1
        have e2 : v.valuation K (x - α₂) = 1 := le_antisymm hvx2 h2
        have e3 : v.valuation K (x - α₃) = 1 := le_antisymm hvx3 h3
        have hvz : v.valuation K z = 1 := by
          dsimp [z, crossRatio]; simp [map_div₀, map_mul, hv23, hv21, e1, e3]
        have hvz1 : v.valuation K (z - 1) = 1 := by
          rw [hz1_eq]; simp [map_div₀, map_mul, hv13, hv21, e2, e3]
        exact hvR.elim (fun h ↦ h hvz) (fun h ↦ h hvz1)
      have hpos_f : ∀ a : ℝ, 0 ≤ a → ∀ b c : ℝ, 0 ≤ b → 0 ≤ c →
          (m : ℝ)⁻¹ * a ≤ (m : ℝ)⁻¹ * (a + b + c) := fun _ _ _ _ _ _ ↦ by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnn1 : 0 ≤ log⁺ ((Place.finite v).abs z⁻¹) := posLog_nonneg
      have hnn2 : 0 ≤ log⁺ ((Place.finite v).abs z) := posLog_nonneg
      have hnn3 : 0 ≤ log⁺ ((Place.finite v).abs (z - 1)⁻¹) := posLog_nonneg
      rcases hex with h1 | h2 | h3
      · -- v(x - α₁) < 1 => v(x - α₃) = 1, so |z| = |x - α₁|
        have e3 : v.valuation K (x - α₃) = 1 := by
          have heq' : x - α₃ = (x - α₁) + (α₁ - α₃) := by ring
          rw [heq', Valuation.map_add_eq_of_lt_right _ (by rwa [hv13]), hv13]
        have habs_eq : (Place.finite v).abs z⁻¹ = (Place.finite v).abs (x - α₁)⁻¹ := by
          have hvz_eq : v.valuation K z⁻¹ = v.valuation K (x - α₁)⁻¹ := by
            dsimp [z, crossRatio]; simp [map_inv₀, map_div₀, map_mul, hv23, hv21, e3]
          exact le_antisymm ((Place.abs_finite_le_iff v).mpr hvz_eq.le)
            ((Place.abs_finite_le_iff v).mpr hvz_eq.ge)
        have hstep := hpow_step (x - α₁) (Or.inl ⟨rfl, h1⟩)
        rw [← habs_eq] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · -- v(x - α₂) < 1 => v(x - α₃) = 1, so |z - 1| = |x - α₂|
        have e3 : v.valuation K (x - α₃) = 1 := by
          have heq' : x - α₃ = (x - α₂) + (α₂ - α₃) := by ring
          rw [heq', Valuation.map_add_eq_of_lt_right _ (by rwa [hv23]), hv23]
        have habs_eq : (Place.finite v).abs (z - 1)⁻¹ = (Place.finite v).abs (x - α₂)⁻¹ := by
          have hvz_eq : v.valuation K (z - 1)⁻¹ = v.valuation K (x - α₂)⁻¹ := by
            rw [hz1_eq]; simp [map_inv₀, map_div₀, map_mul, hv13, hv21, e3]
          exact le_antisymm ((Place.abs_finite_le_iff v).mpr hvz_eq.le)
            ((Place.abs_finite_le_iff v).mpr hvz_eq.ge)
        have hstep := hpow_step (x - α₂) (Or.inr (Or.inl ⟨rfl, h2⟩))
        rw [← habs_eq] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · -- v(x - α₃) < 1 => v(x - α₁) = 1, so |z| = |(x - α₃)⁻¹|
        have e1 : v.valuation K (x - α₁) = 1 := by
          have heq' : x - α₁ = (x - α₃) + (α₃ - α₁) := by ring
          rw [heq', Valuation.map_add_eq_of_lt_right _ (by rwa [hv31]), hv31]
        have habs_eq : (Place.finite v).abs z = (Place.finite v).abs (x - α₃)⁻¹ := by
          have hvz_eq : v.valuation K z = v.valuation K (x - α₃)⁻¹ := by
            dsimp [z, crossRatio]; simp [map_div₀, map_mul, map_inv₀, hv23, hv21, e1]
          exact le_antisymm ((Place.abs_finite_le_iff v).mpr hvz_eq.le)
            ((Place.abs_finite_le_iff v).mpr hvz_eq.ge)
        have hstep := hpow_step (x - α₃) (Or.inr (Or.inr ⟨rfl, h3⟩))
        rw [← habs_eq] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · dsimp only [step]
      rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (by positivity) (add_nonneg (add_nonneg posLog_nonneg posLog_nonneg) posLog_nonneg)
  -- Average over all places
  have havg : truncatedCount T ≤ (3 / (m : ℝ)) * absLogHeight₁ z + log 2 / (m : ℝ) := by
    have h1 := placeAverage_mono hlocal hstep_supp hf_supp
    have hstep_avg : placeAverage step = truncatedCount T := by
      simp [step, placeAverage_indicator_valueGroupStep]
    have hf_avg : placeAverage f =
        (m : ℝ)⁻¹ * (absLogHeight₁ z⁻¹ + absLogHeight₁ z + absLogHeight₁ (z - 1)⁻¹) := by
      unfold f
      rw [placeAverage_const_mul, placeAverage_add (by fun_prop) (by fun_prop),
        placeAverage_add (by fun_prop) (by fun_prop),
        ← absLogHeight₁_eq_placeAverage, ← absLogHeight₁_eq_placeAverage,
        ← absLogHeight₁_eq_placeAverage]
    rw [hstep_avg, hf_avg, absLogHeight₁_inv, absLogHeight₁_inv] at h1
    have hz_sub : absLogHeight₁ (z - 1) ≤ absLogHeight₁ z + log 2 := by
      simpa [absLogHeight₁_one] using absLogHeight₁_sub_le z 1
    have h2 : (m : ℝ)⁻¹ * (absLogHeight₁ z + absLogHeight₁ z + absLogHeight₁ (z - 1)) ≤
        (3 / (m : ℝ)) * absLogHeight₁ z + log 2 / (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      calc (m : ℝ)⁻¹ * (absLogHeight₁ z + absLogHeight₁ z + absLogHeight₁ (z - 1))
          ≤ (m : ℝ)⁻¹ * (absLogHeight₁ z + absLogHeight₁ z + (absLogHeight₁ z + log 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hm_nn
        _ = (3 / (m : ℝ)) * absLogHeight₁ z + log 2 / (m : ℝ) := by ring
    exact h1.trans h2
  -- Combine R ⊆ S ∪ T
  have hcover : R ⊆ S ∪ T := fun v hv ↦ by
    by_cases h : v ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hv, h⟩
  have hmono : truncatedCount R ≤ truncatedCount (S ∪ T) := by
    have hle := Set.indicator_le_indicator_of_subset (Set.image_mono (f := Place.finite) hcover)
      (show (0 : Place K → ℝ) ≤ Place.valueGroupStep from fun w ↦ w.valueGroupStep_nonneg)
    have hpm := placeAverage_mono hle ((hR_fin.image _).subset Set.support_indicator_subset)
      (((hS.union hT_fin).image _).subset Set.support_indicator_subset)
    rw [placeAverage_indicator_valueGroupStep, placeAverage_indicator_valueGroupStep] at hpm
    simpa only [Set.mem_image, Place.finite.injEq, exists_eq_right, Set.ofPred_mem_eq] using hpm
  change truncatedCount R ≤ _
  linarith [hmono, truncatedCount_union_le (hS.union hT_fin), havg]

/-- **THEOREM — Baker-Free Uniform-in-Exponent Superelliptic Height Bound.**
For ANY number field K, ANY m ≥ 4 (UNIFORM IN m!), and ANY K-rational point (x, y) on
A * y^m = (x - α₁)(x - α₂)(x - α₃) * Q(x) with α₁, α₂, α₃ distinct and Q(αᵢ) ≠ 0,
the height h(x) is explicitly bounded INDEPENDENTLY OF m. -/
theorem schinzel_tijdeman_height_bound {A α₁ α₂ α₃ x y : K} {Q : K[X]} {m : ℕ}
    (hm : 4 ≤ m) (hA : A ≠ 0) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hQ1 : Q.eval α₁ ≠ 0) (hQ2 : Q.eval α₂ ≠ 0) (hQ3 : Q.eval α₃ ≠ 0)
    (heq : A * y ^ m = (x - α₁) * (x - α₂) * (x - α₃) * Q.eval x) :
    absLogHeight₁ x ≤ max (max (absLogHeight₁ α₁) (absLogHeight₁ α₂)) (max (absLogHeight₁ α₃)
      ((32 / 5 : ℝ) * ((9 / 8 : ℝ) * truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
          (9 / 32 : ℝ) * log 2 + 2 ^ 166 * log (rootDiscr K) +
          2 ^ 2 ^ 173 * (1 + log (finrank ℚ K)) ^ 2 ^ 73) +
        (absLogHeight₁ α₃ + absLogHeight₁ (α₁ - α₃) + absLogHeight₁ (α₂ - α₃) +
          absLogHeight₁ (α₂ - α₃) + absLogHeight₁ (α₂ - α₁) + 2 * log 2))) := by
  by_cases hx1 : x = α₁
  · subst hx1; exact (le_max_left _ _).trans (le_max_left _ _)
  by_cases hx2 : x = α₂
  · subst hx2; exact (le_max_right _ _).trans (le_max_left _ _)
  by_cases hx3 : x = α₃
  · subst hx3; exact (le_max_left _ _).trans (le_max_right _ _)
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  set z := crossRatio α₁ α₂ α₃ x
  have hz0 : z ≠ 0 := by
    dsimp [z, crossRatio]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23) (sub_ne_zero.mpr hx1))
      (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr hx3))
  have hz1 : z ≠ 1 := by
    intro h
    have hsub : z - 1 = 0 := sub_eq_zero.mpr h
    have hz1_eq : z - 1 = (α₁ - α₃) * (x - α₂) / ((α₂ - α₁) * (x - α₃)) := by
      dsimp [z, crossRatio]; field_simp [sub_ne_zero.mpr h12.symm, sub_ne_zero.mpr hx3]; ring
    rw [hz1_eq] at hsub
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr hx2))
      (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr hx3)) hsub
  have habc := Abc.abc_inequality_slope_one 7 (F := K) hz0 hz1
  have hrad := superelliptic_logRadical_le (by omega : 1 ≤ m) hA h12 h13 h23 hQ1 hQ2 hQ3
    hx1 hx2 hx3 heq
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h3m : 3 / (m : ℝ) ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm4
  have hl2m : log 2 / (m : ℝ) ≤ log 2 / 4 :=
    div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hm4
  have hrad4 : logRadical z ≤ truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
      (3 / 4 : ℝ) * absLogHeight₁ z + log 2 / 4 := by
    have hhz := absLogHeight₁_nonneg z
    have hmul : (3 / (m : ℝ)) * absLogHeight₁ z ≤ (3 / 4 : ℝ) * absLogHeight₁ z :=
      mul_le_mul_of_nonneg_right h3m hhz
    linarith only [hrad, hmul, hl2m]
  set C₁ : ℝ := 2 ^ 166 * log (rootDiscr K)
  set C₂ : ℝ := 2 ^ 2 ^ 173 * (1 + log (finrank ℚ K)) ^ 2 ^ 73
  have habc' : absLogHeight₁ z ≤ (9 / 8 : ℝ) * logRadical z + C₁ + C₂ := by
    have h98 : (1 + 1 / (((7 : ℕ) : ℝ) + 1) : ℝ) = 9 / 8 := by norm_num
    rw [h98] at habc
    exact habc
  change absLogHeight₁ x ≤ (32 / 5 : ℝ) * ((9 / 8 : ℝ) * truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
      (9 / 32 : ℝ) * log 2 + C₁ + C₂) +
      (absLogHeight₁ α₃ + absLogHeight₁ (α₁ - α₃) + absLogHeight₁ (α₂ - α₃) +
        absLogHeight₁ (α₂ - α₃) + absLogHeight₁ (α₂ - α₁) + 2 * log 2)
  clear habc
  clear_value C₁ C₂
  have hz_bound : absLogHeight₁ z ≤ (32 / 5 : ℝ) * ((9 / 8 : ℝ) * truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
      (9 / 32 : ℝ) * log 2 + C₁ + C₂) := by
    linarith only [habc', hrad4]
  have hx_bound := height_le_crossRatio h12 h13 h23 hx3
  linarith only [hz_bound, hx_bound]

/-- Helper: finiteness of {(x, y, m) | 4 ≤ m ∧ 0 < absLogHeight₁ y ∧ A * y^m = P.eval x}
when P has 3 distinct roots in K. -/
theorem schinzel_tijdeman_finite_of_three_roots {A α₁ α₂ α₃ : K} {Q : K[X]}
    (hA : A ≠ 0) (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hQ1 : Q.eval α₁ ≠ 0) (hQ2 : Q.eval α₂ ≠ 0) (hQ3 : Q.eval α₃ ≠ 0) :
    {(x, y, m) : K × K × ℕ | 4 ≤ m ∧ 0 < absLogHeight₁ y ∧
      A * y ^ m = (x - α₁) * (x - α₂) * (x - α₃) * Q.eval x}.Finite := by
  set Hx := max (max (absLogHeight₁ α₁) (absLogHeight₁ α₂)) (max (absLogHeight₁ α₃)
      ((32 / 5 : ℝ) * ((9 / 8 : ℝ) * truncatedCount (BadPrimes A α₁ α₂ α₃ Q) +
          (9 / 32 : ℝ) * log 2 + 2 ^ 166 * log (rootDiscr K) +
          2 ^ 2 ^ 173 * (1 + log (finrank ℚ K)) ^ 2 ^ 73) +
        (absLogHeight₁ α₃ + absLogHeight₁ (α₁ - α₃) + absLogHeight₁ (α₂ - α₃) +
          absLogHeight₁ (α₂ - α₃) + absLogHeight₁ (α₂ - α₁) + 2 * log 2)))
  have hfin_x : {x : K | absLogHeight₁ x ≤ Hx}.Finite := finite_setOf_absLogHeight₁_le K Hx
  -- Project onto x; each fiber over a fixed x is finite by Northcott on y and uniqueness of m!
  refine Set.Finite.of_finite_fibers Prod.fst (hfin_x.subset ?_) fun x _ ↦ ?_
  · rintro _ ⟨⟨x, y, m⟩, ⟨hm, _, heq⟩, rfl⟩
    exact schinzel_tijdeman_height_bound hm hA h12 h13 h23 hQ1 hQ2 hQ3 heq
  · set B := ((x - α₁) * (x - α₂) * (x - α₃) * Q.eval x) / A
    have hfin_y : {y : K | absLogHeight₁ y ≤ absLogHeight₁ B}.Finite :=
      finite_setOf_absLogHeight₁_le K (absLogHeight₁ B)
    refine Set.Finite.of_finite_fibers (fun t : K × K × ℕ ↦ t.2.1) (hfin_y.subset ?_) fun y _ ↦ ?_
    · rintro _ ⟨⟨_, y, m⟩, ⟨⟨hm, hy, heq⟩, rfl⟩, rfl⟩
      have hB : y ^ m = B := by dsimp [B]; rw [← heq, mul_div_cancel_left₀ _ hA]
      have hhm : (m : ℝ) * absLogHeight₁ y = absLogHeight₁ B := by
        rw [← hB, absLogHeight₁_pow]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      show absLogHeight₁ y ≤ absLogHeight₁ B
      rw [← hhm]
      exact le_mul_of_one_le_left hy.le hm1
    · -- For fixed x and fixed y with 0 < h(y), m is uniquely determined as h(B) / h(y)!
      by_cases hy0 : 0 < absLogHeight₁ y
      · refine (Set.finite_singleton (x, y, Nat.floor (absLogHeight₁ B / absLogHeight₁ y))).subset ?_
        rintro ⟨x', y', m⟩ ⟨⟨⟨hm, _, heq⟩, hx'⟩, hy'⟩
        change x' = x at hx'
        change y' = y at hy'
        subst x' y'
        have hB : y ^ m = B := by dsimp [B]; rw [← heq, mul_div_cancel_left₀ _ hA]
        have hhm : (m : ℝ) = absLogHeight₁ B / absLogHeight₁ y := by
          rw [eq_div_iff hy0.ne', ← absLogHeight₁_pow, hB]
        have hm_eq : m = Nat.floor (absLogHeight₁ B / absLogHeight₁ y) := by
          rw [← hhm, Nat.floor_natCast]
        simp [hm_eq]
      · refine Set.finite_empty.subset ?_
        rintro ⟨_, y', _⟩ ⟨⟨⟨_, hy, _⟩, _⟩, hy'⟩
        change y' = y at hy'
        subst hy'
        exact hy0 hy

/-- **MAIN THEOREM — Full Baker-Free Rational-Point Schinzel–Tijdeman Superelliptic Finiteness.**
For EVERY number field K, EVERY nonzero A ∈ K, and EVERY squarefree polynomial P ∈ K[X] of
degree ≥ 3 (not assumed to split over K), the set of ALL triples (x, y, m) ∈ K × K × ℕ with
m ≥ 4, 0 < absLogHeight₁ y (i.e., y not zero or a root of unity), and A * y^m = P(x) is FINITE. -/
theorem schinzel_tijdeman_finite {A : K} (hA : A ≠ 0) {P : K[X]}
    (hsq : Squarefree P) (hdeg : 3 ≤ P.natDegree) :
    {(x, y, m) : K × K × ℕ | 4 ≤ m ∧ 0 < absLogHeight₁ y ∧ A * y ^ m = P.eval x}.Finite := by
  classical
  let L := P.SplittingField
  let φ : K →+* L := algebraMap K L
  have hφ_inj : Function.Injective φ := φ.injective
  have : CharZero L := charZero_of_injective_algebraMap hφ_inj
  have : Module.Finite ℚ L := Module.Finite.trans K L
  have : NumberField L := {}
  set PL : L[X] := P.map φ
  have hP_sep : P.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hPL_sep : PL.Separable := hP_sep.map
  have hPL_sq : Squarefree PL := PerfectField.separable_iff_squarefree.mp hPL_sep
  have hPL_splits : PL.Splits := Polynomial.SplittingField.splits P
  have hPL_nodup : PL.roots.Nodup := Polynomial.nodup_roots hPL_sep
  have hPL_card : 3 ≤ PL.roots.card := by
    rw [← hPL_splits.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective hφ_inj]
    exact hdeg
  -- Extract 3 distinct roots α₁, α₂, α₃ ∈ L
  have hfin_card : 3 ≤ PL.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hPL_nodup]; exact hPL_card
  obtain ⟨α₁, hα₁⟩ := Finset.card_pos.mp (by omega : 0 < PL.roots.toFinset.card)
  have hcard2 : 2 ≤ (PL.roots.toFinset.erase α₁).card := by
    rw [Finset.card_erase_of_mem hα₁]; omega
  obtain ⟨α₂, hα₂⟩ := Finset.card_pos.mp (by omega : 0 < (PL.roots.toFinset.erase α₁).card)
  have hcard3 : 1 ≤ ((PL.roots.toFinset.erase α₁).erase α₂).card := by
    rw [Finset.card_erase_of_mem hα₂]; omega
  obtain ⟨α₃, hα₃⟩ := Finset.card_pos.mp (by omega : 0 < ((PL.roots.toFinset.erase α₁).erase α₂).card)
  have h12 : α₁ ≠ α₂ := (Finset.mem_erase.mp hα₂).1.symm
  have h23 : α₂ ≠ α₃ := (Finset.mem_erase.mp hα₃).1.symm
  have h13 : α₁ ≠ α₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hα₃).2).1.symm
  have hr1 : α₁ ∈ PL.roots := Multiset.mem_toFinset.mp hα₁
  have hr2 : α₂ ∈ PL.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hα₂).2
  have hr3 : α₃ ∈ PL.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hα₃).2).2
  -- Factor PL = (X - C α₁) * (X - C α₂) * (X - C α₃) * Q
  have hPL_ne : PL ≠ 0 := hPL_sq.ne_zero
  have hdvd1 : X - C α₁ ∣ PL := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hr1)
  obtain ⟨Q₁, hQ₁⟩ := hdvd1
  have hr2_Q1 : Q₁.IsRoot α₂ := by
    have h0 := Polynomial.isRoot_of_mem_roots hr2
    rw [Polynomial.IsRoot, hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr2_Q1
  have hr3_Q2 : Q₂.IsRoot α₃ := by
    have h0 := Polynomial.isRoot_of_mem_roots hr3
    rw [Polynomial.IsRoot, hQ₁, hQ₂, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C] at h0
    have hne : (α₃ - α₁) * (α₃ - α₂) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
    rw [← mul_assoc] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr3_Q2
  have hPL_fac : PL = (X - C α₁) * (X - C α₂) * (X - C α₃) * Q := by
    rw [hQ₁, hQ₂, hQ]; ring
  have hQ_ne : ∀ {α : L}, (X - C α) ∣ (X - C α₁) * (X - C α₂) * (X - C α₃) → Q.eval α ≠ 0 := by
    intro α hdvd hzero
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hzero
    obtain ⟨T, hT⟩ := hdvd
    have hsq_dvd : (X - C α) * (X - C α) ∣ PL := by
      refine ⟨T * R, ?_⟩
      rw [hPL_fac, hT, hR]; ring
    have hunit := hPL_sq (X - C α) hsq_dvd
    have hdeg1 : (X - C α : L[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C α
    have hdeg0 : (X - C α : L[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  have hQ1_ne : Q.eval α₁ ≠ 0 := hQ_ne ⟨(X - C α₂) * (X - C α₃), by ring⟩
  have hQ2_ne : Q.eval α₂ ≠ 0 := hQ_ne ⟨(X - C α₁) * (X - C α₃), by ring⟩
  have hQ3_ne : Q.eval α₃ ≠ 0 := hQ_ne ⟨(X - C α₁) * (X - C α₂), by ring⟩
  have hfin_L := schinzel_tijdeman_finite_of_three_roots (K := L)
    (map_ne_zero_iff φ hφ_inj |>.mpr hA) h12 h13 h23 hQ1_ne hQ2_ne hQ3_ne
  let embed : K × K × ℕ → L × L × ℕ := fun t ↦ (φ t.1, φ t.2.1, t.2.2)
  have hembed_inj : Function.Injective embed := fun a b hab ↦ by
    simp only [embed, Prod.mk.injEq] at hab
    exact Prod.ext (hφ_inj hab.1) (Prod.ext (hφ_inj hab.2.1) hab.2.2)
  refine (hfin_L.preimage hembed_inj.injOn).subset ?_
  rintro ⟨x, y, m⟩ ⟨hm, hy, heq⟩
  refine ⟨hm, by simpa [embed, φ] using hy, ?_⟩
  have hmap := congrArg φ heq
  simp only [map_mul, map_pow] at hmap
  have heval : φ (P.eval x) = PL.eval (φ x) := by
    dsimp [PL]; exact (Polynomial.eval_map_apply φ x).symm
  rw [heval, hPL_fac] at hmap
  simpa [embed, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hmap

end SchinzelTijdeman

/-! ### Section 2: Explicit Effective Generalized Fermat–Catalan & Pillai–Tijdeman from Sub-7.65 abc -/

/-- Exact evaluation of our sub-7.65 rational abc exponent at n = 42: exponent 42 = 415
(compared to upstream 12 * 42 + 89 = 593, saving 178 powers of two in the double exponent). -/
theorem exponent_42_eq : GibbsBreakthroughAbc.exponent 42 = 415 := by
  have hd : GibbsBreakthroughAbc.depth 42 = 166 := by decide
  have hlog : ((166 + 23) * (166 + 3)).log2 = 14 := by
    have hge : 14 ≤ ((166 + 23) * (166 + 3)).log2 :=
      (Nat.le_log2 (by norm_num)).mpr (by norm_num)
    have hlt : ((166 + 23) * (166 + 3)).log2 < 15 := by
      by_contra! h
      have hpow : 2 ^ 15 ≤ (166 + 23) * (166 + 3) :=
        (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by norm_num))
      omega
    omega
  unfold GibbsBreakthroughAbc.exponent
  rw [hd, hlog]

/-- **EXPLICIT EFFECTIVE GENERALIZED FERMAT–CATALAN THEOREM (Sub-7.65 abc Powered).**
For ALL positive integers A, B, C, x, y, z, p, q, r with gcd(x, gcd(y, z)) = 1,
1/p + 1/q + 1/r < 1, and A x^p + B y^q = C z^r:
  C * z^r ≤ exp(903 * 2^2^415) * (A * B * C)^1827. -/
theorem effective_generalized_fermat_catalan {A B C x y z p q r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (coprime : x.gcd (y.gcd z) = 1)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (sum_lt : (1 / p + 1 / q + 1 / r : ℚ) < 1)
    (add_eq : A * x ^ p + B * y ^ q = C * z ^ r) :
    (C * z ^ r : ℝ) ≤ exp (903 * (2 : ℝ) ^ 2 ^ 415) * ((A * B * C : ℕ) : ℝ) ^ (1827 : ℕ) := by
  set D := A * B * C
  have hD_pos : 0 < D := by positivity
  set M := C * z ^ r
  have hM_pos : 0 < M := by positivity
  set a := A * x ^ p
  set b := B * y ^ q
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  set g := a.gcd b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
  have hg_dvd_D : g ∣ D := gcd_dvd_mul_mul_of_add_eq coprime add_eq
  have hg_le_D : g ≤ D := Nat.le_of_dvd hD_pos hg_dvd_D
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  have hg_dvd_M : g ∣ M := add_eq ▸ (Nat.gcd_dvd_left a b).add (Nat.gcd_dvd_right a b)
  obtain ⟨c', hc'⟩ := hg_dvd_M
  have ha'_pos : 0 < a' := by nlinarith
  have hb'_pos : 0 < b' := by nlinarith
  have hc'_pos : 0 < c' := by nlinarith
  have hcop' : a'.Coprime b' := by
    have h1 := Nat.gcd_mul_left g a' b'
    rw [← ha', ← hb'] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.symm.trans (mul_one g).symm)
  have hadd' : a' + b' = c' := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [mul_add, ← ha', ← hb', ← hc']
    exact add_eq
  -- Apply our sub-7.65 rational abc at n = 42 (exponent 42 = 415, slope 1 + 1/43 = 44/43)
  have habc := abc_explicit_sub_7_65 42 ha'_pos hb'_pos hcop' hadd'
  rw [exponent_42_eq] at habc
  have hrad_dvd : (radical (a' * b' * c') : ℕ) ∣ (radical (a * b * M) : ℕ) :=
    radical_dvd_radical ⟨g ^ 3, by
      change a = g * a' at ha'; change b = g * b' at hb'; rw [ha', hb', hc']; ring⟩
      (by positivity : a * b * M ≠ 0)
  have hrad_le1 : radical (a' * b' * c') ≤ radical (a * b * M) :=
    Nat.le_of_dvd (Nat.radical_pos _) hrad_dvd
  have hrad_le2 : radical (a * b * M) ≤ D * (x * y * z) := by
    have hprod : a * b * M = (x ^ p * y ^ q * z ^ r) * D ^ 1 := by dsimp [a, b, M, D]; ring
    rw [hprod, mul_comm D]
    exact (radical_mul_pow_le _ hD_pos.ne' 1).trans
      (Nat.mul_le_mul_right D (radical_pow_mul_pow_mul_pow_le hx hy hz p q r))
  have hrad_le : ((radical (a' * b' * c') : ℕ) : ℝ) ≤ (D : ℝ) * ((x * y * z : ℕ) : ℝ) := by
    exact_mod_cast hrad_le1.trans hrad_le2
  have hxyz42 : (x * y * z) ^ 42 ≤ M ^ 41 := by
    have hx_le : x ^ p ≤ M := (Nat.le_mul_of_pos_left _ hA).trans (by omega)
    have hy_le : y ^ q ≤ M := (Nat.le_mul_of_pos_left _ hB).trans (by omega)
    have hz_le : z ^ r ≤ M := Nat.le_mul_of_pos_left _ hC
    exact mul_mul_pow_le_pow hp hq hr sum_lt hM_pos hx_le hy_le hz_le
  have hxyz_rpow : ((x * y * z : ℕ) : ℝ) ≤ (M : ℝ) ^ (41 / 42 : ℝ) := by
    have h1 : ((x * y * z : ℕ) : ℝ) ^ (42 : ℝ) ≤ (M : ℝ) ^ (41 : ℝ) := by exact_mod_cast hxyz42
    calc ((x * y * z : ℕ) : ℝ)
        = (((x * y * z : ℕ) : ℝ) ^ (42 : ℝ)) ^ ((42 : ℝ)⁻¹) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ (by norm_num), Real.rpow_one]
      _ ≤ ((M : ℝ) ^ (41 : ℝ)) ^ ((42 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (M : ℝ) ^ (41 / 42 : ℝ) := by rw [← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
  -- Multiply habc by g ≤ D and combine powers of M
  have hM_eq : (M : ℝ) = (g : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
  have hslope : (1 + 1 / ((42 : ℕ) + 1) : ℝ) = 44 / 43 := by norm_num
  rw [hslope] at habc
  set E : ℝ := (2 : ℝ) ^ 2 ^ 415
  have hM_le : (M : ℝ) ≤ exp E * (D : ℝ) ^ (87 / 43 : ℝ) * (M : ℝ) ^ (902 / 903 : ℝ) := by
    have hg_r : (g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hg_le_D
    have hD_rpos : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
    calc (M : ℝ)
        = (g : ℝ) * (c' : ℝ) := hM_eq
      _ ≤ (D : ℝ) * (exp E * ((radical (a' * b' * c') : ℕ) : ℝ) ^ (44 / 43 : ℝ)) :=
          mul_le_mul hg_r habc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (D : ℝ) * (exp E * ((D : ℝ) * ((x * y * z : ℕ) : ℝ)) ^ (44 / 43 : ℝ)) := by
          gcongr
      _ = exp E * ((D : ℝ) * (D : ℝ) ^ (44 / 43 : ℝ)) * ((x * y * z : ℕ) : ℝ) ^ (44 / 43 : ℝ) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
      _ ≤ exp E * ((D : ℝ) * (D : ℝ) ^ (44 / 43 : ℝ)) * ((M : ℝ) ^ (41 / 42 : ℝ)) ^ (44 / 43 : ℝ) := by
          gcongr
      _ = exp E * (D : ℝ) ^ (87 / 43 : ℝ) * (M : ℝ) ^ (902 / 903 : ℝ) := by
          have hDpow : (D : ℝ) * (D : ℝ) ^ (44 / 43 : ℝ) = (D : ℝ) ^ (87 / 43 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
            rw [← Real.rpow_add hD_rpos]
            norm_num
          have hMpow : ((M : ℝ) ^ (41 / 42 : ℝ)) ^ (44 / 43 : ℝ) = (M : ℝ) ^ (902 / 903 : ℝ) := by
            rw [← Real.rpow_mul hM_rpos.le]
            norm_num
          rw [hDpow, hMpow]
  -- Cancel M^(902/903) and raise both sides to the 903-th power
  have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hD_rpos : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hM_root : (M : ℝ) ^ (1 / 903 : ℝ) ≤ exp E * (D : ℝ) ^ (87 / 43 : ℝ) := by
    have hsplit : (M : ℝ) = (M : ℝ) ^ (1 / 903 : ℝ) * (M : ℝ) ^ (902 / 903 : ℝ) := by
      rw [← Real.rpow_add hM_rpos]; norm_num
    nth_rw 1 [hsplit] at hM_le
    exact le_of_mul_le_mul_right hM_le (Real.rpow_pos_of_pos hM_rpos _)
  have hpow903 := Real.rpow_le_rpow (Real.rpow_nonneg hM_rpos.le _) hM_root (by norm_num : (0 : ℝ) ≤ 903)
  rw [← Real.rpow_mul hM_rpos.le, show (1 / 903 : ℝ) * 903 = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (exp_pos _).le (Real.rpow_nonneg hD_rpos.le _),
    ← Real.exp_mul, mul_comm E 903,
    ← Real.rpow_mul hD_rpos.le, show (87 / 43 : ℝ) * 903 = (1827 : ℕ) by norm_num,
    Real.rpow_natCast] at hpow903
  simpa only [M, D, E, Nat.cast_mul, Nat.cast_pow] using hpow903

/-- **EXPLICIT EFFECTIVE PILLAI–TIJDEMAN THEOREM (Sub-7.65 abc Powered).**
For ALL positive A, B, C and integers x, y, p, q > 1 with (p, q) ≠ (2, 2) and A x^p = B y^q + C:
both A x^p and the exponents p, q are explicitly bounded in closed form! -/
theorem effective_pillai_bound {A B C x y p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 1 < x) (hy : 1 < y) (hp : 1 < p) (hq : 1 < q) (hpq : (p, q) ≠ (2, 2))
    (heq : A * x ^ p = B * y ^ q + C) :
    (A * x ^ p : ℝ) ≤ exp (903 * (2 : ℝ) ^ 2 ^ 415) * ((B * C * A : ℕ) : ℝ) ^ (1827 : ℕ) ∧
    (p : ℝ) ≤ (903 * (2 : ℝ) ^ 2 ^ 415 + 1827 * log (B * C * A : ℕ)) / log 2 ∧
    (q : ℝ) ≤ (903 * (2 : ℝ) ^ 2 ^ 415 + 1827 * log (B * C * A : ℕ)) / log 2 := by
  have hsum_lt : (1 / q + 1 / (7 : ℕ) + 1 / p : ℚ) < 1 := by
    have le_inv {j k : ℕ} (hj : 0 < j) (hk : j ≤ k) : (1 / k : ℚ) ≤ 1 / j := by gcongr
    obtain h3 | h3 : 3 ≤ p ∨ 3 ≤ q := by grind
    all_goals linarith [le_inv two_pos hp, le_inv two_pos hq, le_inv three_pos h3]
  have hmain := effective_generalized_fermat_catalan hB hC hA
    (by omega : 0 < y) one_pos (by omega : 0 < x)
    (by simp : y.gcd ((1 : ℕ).gcd x) = 1)
    (by omega : 0 < q) (by decide : 0 < 7) (by omega : 0 < p)
    hsum_lt (by simpa using heq.symm)
  have hD_pos : (0 : ℝ) < (B * C * A : ℕ) := by positivity
  have hln2 : 0 < log 2 := Real.log_pos one_lt_two
  set E : ℝ := (2 : ℝ) ^ 2 ^ 415
  change (A * x ^ p : ℝ) ≤ exp (903 * E) * ((B * C * A : ℕ) : ℝ) ^ (1827 : ℕ) ∧
    (p : ℝ) ≤ (903 * E + 1827 * log (B * C * A : ℕ)) / log 2 ∧
    (q : ℝ) ≤ (903 * E + 1827 * log (B * C * A : ℕ)) / log 2
  have hmain' : (A * x ^ p : ℝ) ≤ exp (903 * E) * ((B * C * A : ℕ) : ℝ) ^ (1827 : ℕ) := hmain
  clear hmain
  clear_value E
  have hlog_bound : ∀ k : ℕ, (2 ^ k : ℝ) ≤ (A * x ^ p : ℝ) →
      (k : ℝ) ≤ (903 * E + 1827 * log (B * C * A : ℕ)) / log 2 := by
    intro k hk
    have h1 : (2 : ℝ) ^ k ≤ exp (903 * E) * ((B * C * A : ℕ) : ℝ) ^ (1827 : ℕ) :=
      hk.trans hmain'
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at hlog
    rw [le_div_iff₀ hln2]
    push_cast at hlog ⊢
    linarith only [hlog]
  refine ⟨hmain', hlog_bound p ?_, hlog_bound q ?_⟩
  · have h1 : 2 ^ p ≤ A * x ^ p :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ x) p).trans (Nat.le_mul_of_pos_left _ hA)
    exact_mod_cast h1
  · have h1 : 2 ^ q ≤ B * y ^ q :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ y) q).trans (Nat.le_mul_of_pos_left _ hB)
    have h2 : 2 ^ q ≤ A * x ^ p := h1.trans (by omega)
    exact_mod_cast h2

/-- **EXPLICIT EFFECTIVE CATALAN–TIJDEMAN EXPONENT BOUND.**
For ALL x, y, p, q > 1 with x^p - y^q = 1, max(p, q) ≤ 903 * 2^2^415 / log 2. -/
theorem effective_catalan_tijdeman_bound {x y p q : ℕ}
    (hx : 1 < x) (hy : 1 < y) (hp : 1 < p) (hq : 1 < q)
    (heq : x ^ p = y ^ q + 1) :
    (p : ℝ) ≤ 903 * (2 : ℝ) ^ 2 ^ 415 / log 2 ∧
    (q : ℝ) ≤ 903 * (2 : ℝ) ^ 2 ^ 415 / log 2 := by
  by_cases hpq : (p, q) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    -- x^2 = y^2 + 1 has no solution with x, y > 1!
    have hlt : y < x := lt_of_pow_lt_pow_left₀ 2 x.zero_le (by omega)
    nlinarith
  · have h := effective_pillai_bound one_pos one_pos one_pos hx hy hp hq hpq (by simpa using heq)
    rw [mul_one, mul_one, Nat.cast_one, Real.log_one, mul_zero, add_zero] at h
    exact h.2

/-! ### Section 3: Kernel-Verified Negative Controls (Sharpness) -/

/-- Negative Control 1: Sharpness of 0 < absLogHeight₁ y in Schinzel–Tijdeman.
At y = 1 (absLogHeight₁ 1 = 0), P(x) = (x - 1)(x - 2)(x - 3) + 1 has infinitely many solutions
(1, 1, m) for EVERY m ≥ 4. -/
theorem schinzel_tijdeman_unit_sharp (m : ℕ) (hm : 4 ≤ m) :
    let P : ℚ[X] := (X - C 1) * (X - C 2) * (X - C 3) + 1
    4 ≤ m ∧ absLogHeight₁ (1 : ℚ) = 0 ∧ (1 : ℚ) * (1 : ℚ) ^ m = P.eval 1 := by
  refine ⟨hm, absLogHeight₁_one, ?_⟩
  simp

/-- Negative Control 2: Sharpness of Squarefree P in Schinzel–Tijdeman.
For the non-squarefree cubic P(x) = x^3, for EVERY k ≥ 2, (x, y, m) = (2^k, 2^3, k) —
specifically (2^(3*k), 2^9, k) or (2^k, 2, 3*k) — gives infinitely many triples (2^k, 2, 3*k)
with 3*k ≥ 4, 0 < absLogHeight₁ 2, and 1 * 2^(3*k) = P(2^k)! -/
theorem schinzel_tijdeman_nonsquarefree_sharp (k : ℕ) (hk : 2 ≤ k) :
    let P : ℚ[X] := X ^ 3
    4 ≤ 3 * k ∧ 0 < absLogHeight₁ (2 : ℚ) ∧
      (1 : ℚ) * (2 : ℚ) ^ (3 * k) = P.eval ((2 : ℚ) ^ k) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, absLogHeight₁_natCast]
    exact Real.log_pos (by norm_num)
  · simp only [Polynomial.eval_pow, Polynomial.eval_X, one_mul, ← pow_mul, mul_comm 3 k]

#print axioms height_le_crossRatio
#print axioms badPrimes_finite
#print axioms superelliptic_logRadical_le
#print axioms schinzel_tijdeman_height_bound
#print axioms schinzel_tijdeman_finite_of_three_roots
#print axioms schinzel_tijdeman_finite
#print axioms exponent_42_eq
#print axioms effective_generalized_fermat_catalan
#print axioms effective_pillai_bound
#print axioms effective_catalan_tijdeman_bound
#print axioms schinzel_tijdeman_unit_sharp
#print axioms schinzel_tijdeman_nonsquarefree_sharp

end EffectiveSuperellipticPillai
