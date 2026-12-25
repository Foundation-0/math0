/-
SPDX-License-Identifier: Apache-2.0
Universal (m+1)-term varying-exponent Fermat–Catalan effective height bounds & finiteness
for all m >= 2 via an elementary Egyptian-fraction gap theorem, plus explicit 5-term benchmark
settlements (x^5 + y^6 + z^7 + w^8 = u^9, 5-term Fermat N >= 6, 5-term generalized Beal p_i >= 6)
and kernel-verified negative controls proving sharpness of primitivity and relation exclusion.
Builds on GenericFermatCatalan (Apache-2.0).
-/
import GenericFermatCatalan

noncomputable section

namespace MultiTermFermatCatalan

open NumberField IsDedekindDomain Real Module Size Vojta UniqueFactorizationMonoid GenericAbc

/-! ### Section 1: Elementary Egyptian-Fraction Gap Theorem (All Arities) -/

/-- Explicit denominator bound for the gap 1 - ∑_{i < k} 1/p_i > 0. -/
def egyptianDenom : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => max (b * ((k + 1) * b + 1)) (egyptianDenom k ((k + 1) * b * b))

theorem egyptianDenom_mono : ∀ k {b₁ b₂ : ℕ}, b₁ ≤ b₂ → egyptianDenom k b₁ ≤ egyptianDenom k b₂
  | 0, _, _, h => h
  | k + 1, b₁, b₂, h => by
    unfold egyptianDenom
    apply max_le_max
    · exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left (k + 1) h) 1)
    · exact egyptianDenom_mono k (Nat.mul_le_mul (Nat.mul_le_mul_left (k + 1) h) h)

theorem one_le_egyptianDenom : ∀ k {b : ℕ}, 1 ≤ b → 1 ≤ egyptianDenom k b
  | 0, _, hb => hb
  | k + 1, b, hb => by
    unfold egyptianDenom
    have h1 : 1 ≤ b * ((k + 1) * b + 1) := Nat.mul_pos hb (Nat.succ_pos _)
    exact h1.trans (le_max_left _ _)

/-- Exact recursive gap theorem: for any positive rational a/b and k positive integers p_i
with ∑ (1/p_i) < a/b, the gap a/b - ∑ (1/p_i) is at least 1 / egyptianDenom k b. -/
theorem egyptian_gap_aux : ∀ (k a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ (p : Fin k → ℕ), (∀ i, 0 < p i) →
    (∑ i, (p i : ℚ)⁻¹) < (a : ℚ) / b →
    (1 : ℚ) / egyptianDenom k b ≤ (a : ℚ) / b - ∑ i, (p i : ℚ)⁻¹
  | 0, a, b, ha, hb, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, egyptianDenom]
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    exact div_le_div_of_nonneg_right (by exact_mod_cast ha) hb'.le
  | k + 1, a, b, ha, hb, p, hp, hsum => by
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
    by_cases hbig : (k + 1) * b < p i₀
    · -- All p_i >= (k+1)*b + 1
      have hterm : ∀ i : Fin (k + 1), (p i : ℚ)⁻¹ ≤ (((k + 1) * b + 1 : ℕ) : ℚ)⁻¹ := by
        intro i
        have hpi : (k + 1) * b + 1 ≤ p i := by have := hmin i (Finset.mem_univ i); omega
        exact inv_anti₀ (by positivity) (by exact_mod_cast hpi)
      have hsum_le : ∑ i : Fin (k + 1), (p i : ℚ)⁻¹ ≤
          ((k + 1 : ℕ) : ℚ) / (((k + 1) * b + 1 : ℕ) : ℚ) := by
        calc ∑ i : Fin (k + 1), (p i : ℚ)⁻¹
            ≤ ∑ _i : Fin (k + 1), (((k + 1) * b + 1 : ℕ) : ℚ)⁻¹ :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ((k + 1 : ℕ) : ℚ) / (((k + 1) * b + 1 : ℕ) : ℚ) := by
              simp [div_eq_mul_inv]
      have h1 : (1 : ℚ) / egyptianDenom (k + 1) b ≤
          (1 : ℚ) / ((b * ((k + 1) * b + 1) : ℕ) : ℚ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast le_max_left (b * ((k + 1) * b + 1)) (egyptianDenom k ((k + 1) * b * b))
      have h2 : (1 : ℚ) / ((b * ((k + 1) * b + 1) : ℕ) : ℚ) =
          (1 : ℚ) / b - ((k + 1 : ℕ) : ℚ) / (((k + 1) * b + 1 : ℕ) : ℚ) := by
        push_cast
        have hd : ((k : ℚ) + 1) * b + 1 ≠ 0 := by positivity
        field_simp [hb'.ne', hd]
        ring
      have h3 : (1 : ℚ) / b ≤ (a : ℚ) / b :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) hb'.le
      linarith
    · -- p i₀ <= (k + 1) * b: peel off i₀ and apply induction hypothesis to Fin k via succAbove
      have hle : p i₀ ≤ (k + 1) * b := by omega
      have hsplit : ∑ i : Fin (k + 1), (p i : ℚ)⁻¹ =
          (p i₀ : ℚ)⁻¹ + ∑ j : Fin k, (p (i₀.succAbove j) : ℚ)⁻¹ := by
        rw [← Fin.sum_univ_succAbove (fun i ↦ (p i : ℚ)⁻¹) i₀]
      have hpi₀_pos : (0 : ℚ) < p i₀ := by exact_mod_cast hp i₀
      have hrem_nn : (0 : ℚ) ≤ ∑ j : Fin k, (p (i₀.succAbove j) : ℚ)⁻¹ :=
        Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
      have hpi₀_lt : (p i₀ : ℚ)⁻¹ < (a : ℚ) / b := by linarith
      have ha'_pos : b < a * p i₀ := by
        have hmul : (b : ℚ) < (a : ℚ) * (p i₀ : ℚ) := by
          rw [inv_eq_one_div, div_lt_div_iff₀ hpi₀_pos hb'] at hpi₀_lt
          linarith
        exact_mod_cast hmul
      set a' := a * p i₀ - b
      set b' := b * p i₀
      have ha' : 1 ≤ a' := by omega
      have hb'1 : 1 ≤ b' := Nat.mul_pos hb (hp i₀)
      have hsub_eq : (a : ℚ) / b - (p i₀ : ℚ)⁻¹ = (a' : ℚ) / b' := by
        have ha'_cast : (a' : ℚ) = (a : ℚ) * (p i₀ : ℚ) - (b : ℚ) := by
          dsimp [a']; rw [Nat.cast_sub ha'_pos.le, Nat.cast_mul]
        have hb'_cast : (b' : ℚ) = (b : ℚ) * (p i₀ : ℚ) := by dsimp [b']; push_cast; rfl
        rw [ha'_cast, hb'_cast]
        field_simp [hb'.ne', hpi₀_pos.ne']
      have hsum' : ∑ j : Fin k, (p (i₀.succAbove j) : ℚ)⁻¹ < (a' : ℚ) / b' := by linarith
      have hih := egyptian_gap_aux k a' b' ha' hb'1 (fun j ↦ p (i₀.succAbove j))
        (fun j ↦ hp _) hsum'
      have hden_le : egyptianDenom k b' ≤ egyptianDenom (k + 1) b := by
        have hb'_le : b' ≤ (k + 1) * b * b := by dsimp [b']; nlinarith
        exact (egyptianDenom_mono k hb'_le).trans (le_max_right _ _)
      have hinv_le : (1 : ℚ) / egyptianDenom (k + 1) b ≤ (1 : ℚ) / egyptianDenom k b' := by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < egyptianDenom k b' from one_le_egyptianDenom k hb'1)
        · exact_mod_cast hden_le
      linarith

/-- Real-valued universal Egyptian-fraction gap: for ANY positive integers p_0, ..., p_m with
∑ (1/p_i) < 1, we have 1 - ∑ (1/p_i) ≥ 1 / egyptianDenom (m + 1) 1. -/
theorem egyptian_gap_real {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, (p i : ℝ)⁻¹ < 1) :
    (1 : ℝ) / (egyptianDenom (m + 1) 1 : ℝ) ≤ 1 - ∑ i, (p i : ℝ)⁻¹ := by
  have hsum_q : (∑ i, (p i : ℚ)⁻¹) < (1 : ℚ) / 1 := by
    have hcast : (((∑ i, (p i : ℚ)⁻¹) : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by
      simpa [Rat.cast_sum] using hsum
    have := Rat.cast_lt (K := ℝ).mp hcast
    simpa using this
  have hq := egyptian_gap_aux (m + 1) 1 1 le_rfl le_rfl p hp hsum_q
  have hr : (((1 : ℚ) / egyptianDenom (m + 1) 1 : ℚ) : ℝ) ≤
      (((1 : ℚ) / 1 - ∑ i, (p i : ℚ)⁻¹ : ℚ) : ℝ) := Rat.cast_le.mpr hq
  simpa [Rat.cast_sum] using hr

/-! ### Section 2: Universal (m+1)-Term Varying-Exponent Fermat–Catalan Theorem (All m ≥ 2) -/

/-- Universal precision parameter B_m depending ONLY on arity m (independent of exponents p_i). -/
def universalB (m : ℕ) : ℕ := max (m + 1) (2 * egyptianDenom (m + 1) 1)

/-- Single fixed relation-locus size E_m for ALL varying-exponent (m+1)-term Fermat–Catalan
equations simultaneously. -/
def universalE (m : ℕ) : ℕ := inequalityConstant m (universalB m)

/-- Universal (m+1)-term varying-exponent Fermat–Catalan explicit height bound.
Works simultaneously for ALL exponent vectors p : Fin (m+1) → ℕ with ∑ (1/p_i) < 1
outside the single fixed exceptional locus HasRelationOfSize (universalE m). -/
theorem universal_fermat_catalan_bound {m : ℕ} (hm : 2 ≤ m)
    {c z : Fin (m + 1) → ℤ} {p : Fin (m + 1) → ℕ}
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) (hp : ∀ i, 0 < p i)
    (hsum_inv : ∑ i, (p i : ℝ)⁻¹ < 1) :
    let u := fun i ↦ c i * z i ^ p i
    Finset.univ.gcd u = 1 → ∑ i, u i = 0 →
    ¬ HasRelationOfSize (universalE m) (independentRatios (Int.cast ∘ u : _ → ℚ)) →
    ∀ i, |(u i : ℝ)| ≤ exp ((2 * (egyptianDenom (m + 1) 1 : ℝ)) *
      (log (radical (∏ j, c j).natAbs : ℕ) + log m +
        (universalE m : ℝ) / (universalB m : ℝ))) := by
  intro u hgcd hsum hfree i
  set D := egyptianDenom (m + 1) 1
  set B := universalB m
  set E := universalE m
  have hD_pos : 0 < D := one_le_egyptianDenom (m + 1) le_rfl
  have hB_ge_m : m + 1 ≤ B := le_max_left (m + 1) (2 * D)
  have hB2 : 2 ≤ B := le_trans (by omega) hB_ge_m
  have hroom : m ≤ 2 ^ (B - 1) := by
    have h1 : m ≤ B - 1 := by omega
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos h1)
  have hgap := egyptian_gap_real hp hsum_inv
  have hB_ge : (2 * D : ℝ) ≤ B := by
    exact_mod_cast le_max_right (m + 1) (2 * D)
  have h1B : 1 / (B : ℝ) ≤ 1 / (2 * (D : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hB_ge
  have hmargin_ge : 1 / (2 * (D : ℝ)) ≤ 1 - 1 / (B : ℝ) - ∑ j, (p j : ℝ)⁻¹ := by
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hhalf : (1 : ℝ) / D - 1 / (2 * (D : ℝ)) = 1 / (2 * (D : ℝ)) := by field_simp; ring
    linarith
  have hmargin : 0 < 1 - 1 / (B : ℝ) - ∑ j, (p j : ℝ)⁻¹ :=
    lt_of_lt_of_le (by positivity) hmargin_ge
  have hbound := generic_fermat_catalan_int (m := m) (B := B) (E := E)
    hm hB2 hroom le_rfl hc hz hp hmargin hgcd hsum hfree i
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hnum_nn : 0 ≤ log (radical (∏ j, c j).natAbs : ℕ) + log m + (E : ℝ) / (B : ℝ) := by
    have hrad : (1 : ℝ) ≤ (radical (∏ j, c j).natAbs : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := (∏ j, c j).natAbs))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : 0 ≤ log (radical (∏ j, c j).natAbs : ℕ) := log_nonneg hrad
    have h2 : 0 ≤ log (m : ℝ) := log_nonneg hm1
    have h3 : 0 ≤ (E : ℝ) / (B : ℝ) := by positivity
    linarith
  have hdiv : (log (radical (∏ j, c j).natAbs : ℕ) + log m + (E : ℝ) / (B : ℝ)) /
      (1 - 1 / (B : ℝ) - ∑ j, (p j : ℝ)⁻¹) ≤
      (log (radical (∏ j, c j).natAbs : ℕ) + log m + (E : ℝ) / (B : ℝ)) / (1 / (2 * (D : ℝ))) :=
    div_le_div_of_nonneg_left hnum_nn (by positivity) hmargin_ge
  refine hdiv.trans (le_of_eq ?_)
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-- Helper: a set of integer tuples with uniformly bounded absolute values is finite. -/
private theorem finite_of_abs_le {m : ℕ} {S : Set (Fin (m + 1) → ℤ)} {M : ℝ}
    (hM : ∀ u ∈ S, ∀ i, |(u i : ℝ)| ≤ M) : S.Finite := by
  set N : ℤ := (⌈M⌉₊ : ℤ)
  refine (Set.Finite.pi' fun _ : Fin (m + 1) ↦ Set.finite_Icc (-N) N).subset ?_
  intro u hu i
  have hle : |(u i : ℝ)| ≤ (N : ℝ) := (hM u hu i).trans (Nat.le_ceil M)
  have h1 : -(N : ℝ) ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ (N : ℝ) := abs_le.mp hle
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

/-- **MAIN THEOREM — Universal (m+1)-Term Varying-Exponent Fermat–Catalan Finiteness.**
For EVERY arity m ≥ 2 and fixed nonzero integer coefficients c_0, ..., c_m, there are only
FINITELY MANY primitive integer tuples u_i = c_i z_i^{p_i} summing to zero across ALL
varying exponent tuples (p_0, ..., p_m) with ∑ (1/p_i) < 1 simultaneously, outside the
single fixed exceptional locus HasRelationOfSize (universalE m). -/
theorem universal_fermat_catalan_finite {m : ℕ} (hm : 2 ≤ m) {c : Fin (m + 1) → ℤ}
    (hc : ∀ i, c i ≠ 0) :
    {u : Fin (m + 1) → ℤ | Finset.univ.gcd u = 1 ∧ ∑ i, u i = 0 ∧
      ¬ HasRelationOfSize (universalE m) (independentRatios (Int.cast ∘ u : _ → ℚ)) ∧
      ∃ (z : Fin (m + 1) → ℤ) (p : Fin (m + 1) → ℕ),
        (∀ i, z i ≠ 0) ∧ (∀ i, 0 < p i) ∧ (∑ i, (p i : ℝ)⁻¹ < 1) ∧
        ∀ i, u i = c i * z i ^ p i}.Finite := by
  refine finite_of_abs_le (M := exp ((2 * (egyptianDenom (m + 1) 1 : ℝ)) *
      (log (radical (∏ j, c j).natAbs : ℕ) + log m +
        (universalE m : ℝ) / (universalB m : ℝ)))) ?_
  rintro u ⟨hgcd, hsum, hfree, z, p, hz, hp, hinv, hu⟩ i
  have hueq : u = fun j ↦ c j * z j ^ p j := funext hu
  subst hueq
  exact universal_fermat_catalan_bound hm hc hz hp hinv hgcd hsum hfree i

/-! ### Section 3: Explicit 5-Term & General-Arity Benchmark Settlements -/

/-- Benchmark 1: 5-term mixed hypersurface c₀ x⁵ + c₁ y⁶ + c₂ z⁷ + c₃ w⁸ + c₄ u⁹ = 0.
Uses tight precision B = 5 with exact margin 1 - 1/5 - (1/5 + 1/6 + 1/7 + 1/8 + 1/9) = 137/2520. -/
theorem generic_mixed_56789_bound {E : ℕ} {c z : Fin 5 → ℤ} (hE : inequalityConstant 4 5 ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    let u := fun i ↦ c i * z i ^ (![5, 6, 7, 8, 9] : Fin 5 → ℕ) i
    Finset.univ.gcd u = 1 → ∑ i, u i = 0 →
    ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) →
    ∀ i, |(u i : ℝ)| ≤ exp ((log (radical (∏ j, c j).natAbs : ℕ) + log 4 + E / (5 : ℝ)) /
      (137 / 2520)) := by
  intro u hgcd hsum hfree i
  let q : Fin 5 → ℕ := ![5, 6, 7, 8, 9]
  have hmargin : 1 - 1 / ((5 : ℕ) : ℝ) - ∑ j, (q j : ℝ)⁻¹ = 137 / 2520 := by
    norm_num [Fin.sum_univ_five, q]
  have hbound := generic_fermat_catalan_int (p := q) (m := 4) (B := 5) (E := E)
    (by decide) (by decide) (by decide) hE hc hz (by decide) (by rw [hmargin]; norm_num)
    hgcd hsum hfree i
  rw [hmargin] at hbound
  simpa only [Nat.cast_ofNat] using hbound

/-- Explicit finiteness of primitive generic solutions to x⁵ + y⁶ + z⁷ + w⁸ = u⁹. -/
theorem generic_56789_finite {E : ℕ} (hE : inequalityConstant 4 5 ≤ E) :
    {u : Fin 5 → ℤ | Finset.univ.gcd u = 1 ∧
      ∃ x y z w v : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ v ≠ 0 ∧
        u = ![x ^ 5, y ^ 6, z ^ 7, w ^ 8, -(v ^ 9)] ∧
        x ^ 5 + y ^ 6 + z ^ 7 + w ^ 8 = v ^ 9 ∧
        ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ))}.Finite := by
  let c : Fin 5 → ℤ := ![1, 1, 1, 1, -1]
  have hc : ∀ i, c i ≠ 0 := by decide
  refine finite_of_abs_le (M := exp ((log (radical (∏ j, c j).natAbs : ℕ) + log 4 + E / (5 : ℝ)) /
    (137 / 2520))) ?_
  rintro u ⟨hgcd, x, y, z, w, v, hx, hy, hz, hw, hv, rfl, heq, hfree⟩ i
  let zv : Fin 5 → ℤ := ![x, y, z, w, v]
  have hzv : ∀ j, zv j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  have hu_eq : (![x ^ 5, y ^ 6, z ^ 7, w ^ 8, -(v ^ 9)] : Fin 5 → ℤ) =
      fun j ↦ c j * zv j ^ (![5, 6, 7, 8, 9] : Fin 5 → ℕ) j := by
    ext j; fin_cases j <;> simp [c, zv]
  have hsum : ∑ j : Fin 5, c j * zv j ^ (![5, 6, 7, 8, 9] : Fin 5 → ℕ) j = 0 := by
    simp only [Fin.sum_univ_five, c, zv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  rw [hu_eq] at hgcd hfree ⊢
  exact generic_mixed_56789_bound hE hc hzv hgcd hsum hfree i

/-- Benchmark 2: General (m+1)-term varying-exponent Generalized Beal hypersurface
∑_{i=0}^m c_i z_i^{p_i} = 0 with all p_i ≥ m + 2, with tight precision B = m + 3
and uniform margin ≥ 1 / ((m + 2)(m + 3)). -/
theorem generic_generalized_beal_bound {m E : ℕ} (hm : 2 ≤ m)
    (hE : inequalityConstant m (m + 3) ≤ E)
    {c z : Fin (m + 1) → ℤ} {p : Fin (m + 1) → ℕ}
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) (hp : ∀ i, m + 2 ≤ p i) :
    let u := fun i ↦ c i * z i ^ p i
    Finset.univ.gcd u = 1 → ∑ i, u i = 0 →
    ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) →
    ∀ i, |(u i : ℝ)| ≤ exp ((((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) *
      (log (radical (∏ j, c j).natAbs : ℕ) + log m + (E : ℝ) / ((m + 3 : ℕ) : ℝ))) := by
  intro u hgcd hsum hfree i
  have hroom : m ≤ 2 ^ (m + 3 - 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hsum_le : ∑ j : Fin (m + 1), (p j : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    calc ∑ j : Fin (m + 1), (p j : ℝ)⁻¹
        ≤ ∑ _j : Fin (m + 1), ((m + 2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦ inv_anti₀ (by positivity) (by exact_mod_cast hp j)
      _ = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by simp [div_eq_mul_inv]
  have hmargin_ge : 1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤
      1 - 1 / ((m + 3 : ℕ) : ℝ) - ∑ j, (p j : ℝ)⁻¹ := by
    have hident : 1 - 1 / ((m + 3 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
        1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith
  have hmargin : 0 < 1 - 1 / ((m + 3 : ℕ) : ℝ) - ∑ j, (p j : ℝ)⁻¹ :=
    lt_of_lt_of_le (by positivity) hmargin_ge
  have hbound := generic_fermat_catalan_int (m := m) (B := m + 3) (E := E)
    hm (by omega) hroom hE hc hz (fun j ↦ by have := hp j; omega) hmargin hgcd hsum hfree i
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hnum_nn : 0 ≤ log (radical (∏ j, c j).natAbs : ℕ) + log m +
      (E : ℝ) / ((m + 3 : ℕ) : ℝ) := by
    have hrad : (1 : ℝ) ≤ (radical (∏ j, c j).natAbs : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := (∏ j, c j).natAbs))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h1 : 0 ≤ log (radical (∏ j, c j).natAbs : ℕ) := log_nonneg hrad
    have h2 : 0 ≤ log (m : ℝ) := log_nonneg hm1
    have h3 : 0 ≤ (E : ℝ) / ((m + 3 : ℕ) : ℝ) := by positivity
    linarith
  have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity) hmargin_ge
  refine hdiv.trans (le_of_eq ?_)
  have hden : (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hden]

/-- Benchmark 3: Explicit finiteness of ALL 5-term Generalized Beal solutions
∑_{i=0}^4 c_i z_i^{p_i} = 0 with varying p_i ≥ 6 (tight B = 7, uniform margin 1/42). -/
theorem generic_five_term_beal_finite {E : ℕ} (hE : inequalityConstant 4 7 ≤ E)
    {c : Fin 5 → ℤ} (hc : ∀ i, c i ≠ 0) :
    {u : Fin 5 → ℤ | Finset.univ.gcd u = 1 ∧ ∑ i, u i = 0 ∧
      ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) ∧
      ∃ (z : Fin 5 → ℤ) (p : Fin 5 → ℕ),
        (∀ i, z i ≠ 0) ∧ (∀ i, 6 ≤ p i) ∧ ∀ i, u i = c i * z i ^ p i}.Finite := by
  refine finite_of_abs_le (M := exp ((((4 + 2 : ℕ) : ℝ) * ((4 + 3 : ℕ) : ℝ)) *
      (log (radical (∏ j, c j).natAbs : ℕ) + log (4 : ℕ) + (E : ℝ) / ((4 + 3 : ℕ) : ℝ)))) ?_
  rintro u ⟨hgcd, hsum, hfree, z, p, hz, hp, hu⟩ i
  have hueq : u = fun j ↦ c j * z j ^ p j := funext hu
  subst hueq
  exact generic_generalized_beal_bound (m := 4) (by decide) hE hc hz hp hgcd hsum hfree i

/-! ### Section 4: Kernel-Verified Negative Controls (Sharpness) -/

/-- Negative Control 1 (Non-primitivity on x⁵ + y⁶ + z⁷ + w⁸ = u⁹):
Explicit infinite family of positive integer solutions to x⁵ + y⁶ + z⁷ + w⁸ = u⁹
with strictly increasing coordinates, proving that primitivity (gcd = 1) is essential. -/
theorem nonprimitive_56789_infinite (t : ℕ) (ht : 1 ≤ t) :
    let x : ℤ := (t : ℤ) ^ 504 * 2 ^ 336 * 5 ^ 144
    let y : ℤ := (t : ℤ) ^ 420 * 2 ^ 280 * 5 ^ 120
    let z : ℤ := (t : ℤ) ^ 360 * 2 ^ 240 * 5 ^ 103
    let w : ℤ := (t : ℤ) ^ 315 * 2 ^ 210 * 5 ^ 90
    let u : ℤ := (t : ℤ) ^ 280 * 2 ^ 187 * 5 ^ 80
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ 0 < u ∧
      x ^ 5 + y ^ 6 + z ^ 7 + w ^ 8 = u ^ 9 := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  set P : ℤ := (t : ℤ) ^ 2520 * (2 : ℤ) ^ 1680 * (5 : ℤ) ^ 720
  have hx : ((t : ℤ) ^ 504 * 2 ^ 336 * 5 ^ 144) ^ 5 = P := by
    simp only [mul_pow, ← pow_mul, P]
  have hy : ((t : ℤ) ^ 420 * 2 ^ 280 * 5 ^ 120) ^ 6 = P := by
    simp only [mul_pow, ← pow_mul, P]
  have hz : ((t : ℤ) ^ 360 * 2 ^ 240 * 5 ^ 103) ^ 7 = 5 * P := by
    simp only [mul_pow, ← pow_mul, P]
    rw [show 360 * 7 = 2520 by decide, show 240 * 7 = 1680 by decide,
      show 103 * 7 = 720 + 1 by decide, pow_add, pow_one, ← mul_assoc, mul_comm _ (5 : ℤ)]
  have hw : ((t : ℤ) ^ 315 * 2 ^ 210 * 5 ^ 90) ^ 8 = P := by
    simp only [mul_pow, ← pow_mul, P]
  have hu : ((t : ℤ) ^ 280 * 2 ^ 187 * 5 ^ 80) ^ 9 = 8 * P := by
    simp only [mul_pow, ← pow_mul, P]
    rw [show 280 * 9 = 2520 by decide, show 187 * 9 = 1680 + 3 by decide,
      show 80 * 9 = 720 by decide, pow_add, show (2 : ℤ) ^ 3 = 8 by decide]
    rw [mul_comm ((2 : ℤ) ^ 1680) 8, ← mul_assoc ((t : ℤ) ^ 2520) 8,
      mul_comm ((t : ℤ) ^ 2520) 8, mul_assoc 8, mul_assoc 8]
  rw [hx, hy, hz, hw, hu]
  generalize P = q
  ring

/-- Negative Control 2 (Relation exclusion on multi-term Fermat hypersurfaces):
For any N and t ≥ 1, u(t) = ![t^N, -(t^N), 1, -1] is primitive, sums to 0,
has all coordinates nonzero, grows without bound, and lies in HasRelationOfSize 2 (y₀ + 1 = 0),
proving that excluding HasRelationOfSize E is essential even for primitive solutions. -/
theorem relation_locus_4term_fermat_infinite (N t : ℕ) (ht : 1 ≤ t) :
    let u : Fin 4 → ℤ := ![(t : ℤ) ^ N, -((t : ℤ) ^ N), 1, -1]
    Finset.univ.gcd u = 1 ∧ ∑ i, u i = 0 ∧ (∀ i, u i ≠ 0) ∧
      HasRelationOfSize 2 (independentRatios (Int.cast ∘ u : _ → ℚ)) := by
  intro u
  have ht_pos : (0 : ℤ) < t := by exact_mod_cast ht
  have htN_ne : (t : ℤ) ^ N ≠ 0 := pow_ne_zero N ht_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdvd : Finset.univ.gcd u ∣ u 2 := Finset.gcd_dvd (Finset.mem_univ (2 : Fin 4))
    have h1 : Finset.univ.gcd u ∣ 1 := by simpa [u] using hdvd
    exact Finset.normalize_gcd.symm.trans (normalize_eq_one.mpr (isUnit_of_dvd_one h1))
  · simp [u, Fin.sum_univ_four]
  · intro i; fin_cases i <;> simp [u, htN_ne]
  · refine ⟨MvPolynomial.X 0 + 1, ?_, ?_, ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℤ))) h0
      simp at this
    · have hX : IsSignedMonomialSum (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ))
          1 1 (MvPolynomial.X 0) := IsSignedMonomialSum.of_mem ⟨0, rfl⟩
      exact mem_smallPolyValues_range_X.mp
        ((hX.add IsSignedMonomialSum.one).mono (N' := 2 ^ 2) (d' := 2) (by decide) (by decide))
    · have h0 : independentRatios (Int.cast ∘ u : _ → ℚ) 0 = -1 := by
        change ((u 1 : ℤ) : ℚ) / ((u 0 : ℤ) : ℚ) = -1
        have hq : ((t : ℚ) ^ N) ≠ 0 := by positivity
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_pow,
          Int.cast_natCast]
        rw [neg_div, div_self hq]
      simp [h0]

#print axioms egyptianDenom_mono
#print axioms one_le_egyptianDenom
#print axioms egyptian_gap_aux
#print axioms egyptian_gap_real
#print axioms universal_fermat_catalan_bound
#print axioms universal_fermat_catalan_finite
#print axioms generic_mixed_56789_bound
#print axioms generic_56789_finite
#print axioms generic_generalized_beal_bound
#print axioms generic_five_term_beal_finite
#print axioms nonprimitive_56789_infinite
#print axioms relation_locus_4term_fermat_infinite

end MultiTermFermatCatalan
