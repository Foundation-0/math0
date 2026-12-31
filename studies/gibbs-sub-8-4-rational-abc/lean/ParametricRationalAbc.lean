/-
SPDX-License-Identifier: Apache-2.0
Universal parametric arbitrary-step rational abc theorem on pure stock upstream lsernau/abc-lean.
Unifies every finite-step rational envelope (k ≥ 1) for the three-puncture Gibbs engine
(63/8 at k = 16, 31/4 at k = 32, 123/16 at k = 64, 491/64 at k = 128) converging to the exact
asymptotic infimum 12233/1600 = 7.645625, proves the ε-sharp rational abc theorem at
12233/1600 + ε for every ε > 0, certifies that no finite-step linear envelope attains the
infimum, and algebraically unifies the earlier 1437/128 rational-step family (91/8, 181/16,
361/32, 45/4) while proving strict domination for all n ≥ 27.
-/
import GibbsBreakthroughAbc

noncomputable section
open Real NumberField UniqueFactorizationMonoid Filter Topology GibbsBreakthroughAbc

namespace ParametricRationalAbc

/-- Numerator of the k-step rational slope for the three-puncture Gibbs engine:
stepSlopeNum k / k specialises to 63/8 (k = 16), 31/4 (k = 32), 123/16 (k = 64), 491/64 (k = 128). -/
def stepSlopeNum (k : ℕ) : ℕ := 2 * ((24466 * k + 6399) / 6400) + 2

/-- Explicit closed-form offset for the k-step linear envelope. -/
def stepOffset (k : ℕ) : ℕ :=
  2 * ((24466 * (k + 2) + 6399) / 6400) + 2 * (4 * k + 30).log2 + 71

/-- Parametric k-step linear exponent unifying all finite-step induction branches. -/
def stepExponent (k n : ℕ) : ℕ := stepSlopeNum k * n / k + stepOffset k

theorem stepSlopeNum_16 : (stepSlopeNum 16 : ℚ) / 16 = 63 / 8 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_32 : (stepSlopeNum 32 : ℚ) / 32 = 31 / 4 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_64 : (stepSlopeNum 64 : ℚ) / 64 = 123 / 16 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_128 : (stepSlopeNum 128 : ℚ) / 128 = 491 / 64 := by norm_num [stepSlopeNum]

/-- Elementary domination of the sublinear Gibbs exponent by EVERY k-step linear envelope (k ≥ 1). -/
theorem exponent_le_stepExponent {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    GibbsBreakthroughAbc.exponent n ≤ stepExponent k n := by
  set q := n / k
  set r := n % k
  have hdiv : n = k * q + r := (Nat.div_add_mod n k).symm
  have hr : r < k := Nat.mod_lt n (by omega)
  have hdepth : GibbsBreakthroughAbc.depth n ≤
      q * ((24466 * k + 6399) / 6400) + (24466 * (k + 2) + 6399) / 6400 := by
    unfold GibbsBreakthroughAbc.depth
    have hk1 : 24466 * k ≤ 6400 * ((24466 * k + 6399) / 6400) := by omega
    have hq1 : q * (24466 * k) ≤ 6400 * (q * ((24466 * k + 6399) / 6400)) := by
      have := Nat.mul_le_mul_left q hk1
      linarith
    have hn1 : 24466 * (n + 2) - 16000 + 6399 ≤ q * (24466 * k) + (24466 * (k + 2) + 6399) := by
      rw [hdiv]
      have hsub : 24466 * (k * q + r + 2) - 16000 ≤ 24466 * (k * q + r + 2) := Nat.sub_le _ _
      nlinarith
    have hmul : 24466 * (n + 2) - 16000 + 6399 ≤
        6400 * (q * ((24466 * k + 6399) / 6400)) + (24466 * (k + 2) + 6399) :=
      hn1.trans (Nat.add_le_add_right hq1 _)
    have hdiv_le : (24466 * (n + 2) - 16000 + 6399) / 6400 ≤
        (6400 * (q * ((24466 * k + 6399) / 6400)) + (24466 * (k + 2) + 6399)) / 6400 :=
      Nat.div_le_div_right hmul
    rw [Nat.mul_add_div (by decide : 0 < 6400)] at hdiv_le
    exact hdiv_le
  have hlin : GibbsBreakthroughAbc.depth n + 23 ≤ (q + 1) * (4 * k + 30) := by
    have hd4 : GibbsBreakthroughAbc.depth n ≤ 4 * n + 7 := by
      unfold GibbsBreakthroughAbc.depth; omega
    have hnk : n ≤ (q + 1) * k := by rw [hdiv]; nlinarith
    nlinarith
  have hpow : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have hprod_lt : (GibbsBreakthroughAbc.depth n + 23) * (GibbsBreakthroughAbc.depth n + 3) <
      2 ^ (2 * q + 2 * (4 * k + 30).log2 + 2) := by
    have hlt1 : GibbsBreakthroughAbc.depth n + 23 < 2 ^ (q + (4 * k + 30).log2 + 1) := by
      calc GibbsBreakthroughAbc.depth n + 23
          ≤ (q + 1) * (4 * k + 30) := hlin
        _ ≤ 2 ^ q * (4 * k + 30) := Nat.mul_le_mul_right _ hpow
        _ < 2 ^ q * 2 ^ ((4 * k + 30).log2 + 1) :=
            Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)
        _ = 2 ^ (q + (4 * k + 30).log2 + 1) := by rw [← pow_add, add_assoc]
    have hlt2 : GibbsBreakthroughAbc.depth n + 3 < 2 ^ (q + (4 * k + 30).log2 + 1) :=
      lt_of_le_of_lt (by omega) hlt1
    calc (GibbsBreakthroughAbc.depth n + 23) * (GibbsBreakthroughAbc.depth n + 3)
        < 2 ^ (q + (4 * k + 30).log2 + 1) * 2 ^ (q + (4 * k + 30).log2 + 1) :=
          Nat.mul_lt_mul'' hlt1 hlt2
      _ = 2 ^ (2 * q + 2 * (4 * k + 30).log2 + 2) := by rw [← pow_add]; congr 1; omega
  have hlog : ((GibbsBreakthroughAbc.depth n + 23) * (GibbsBreakthroughAbc.depth n + 3)).log2 ≤
      2 * q + 2 * (4 * k + 30).log2 + 2 := by
    by_contra! h
    have hge : 2 ^ (2 * q + 2 * (4 * k + 30).log2 + 2) ≤
        (GibbsBreakthroughAbc.depth n + 23) * (GibbsBreakthroughAbc.depth n + 3) := by
      have hne : (GibbsBreakthroughAbc.depth n + 23) * (GibbsBreakthroughAbc.depth n + 3) ≠ 0 := by
        positivity
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.log2_self_le hne)
    omega
  have hqmul : stepSlopeNum k * q ≤ stepSlopeNum k * n / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [hdiv]; nlinarith)
  unfold GibbsBreakthroughAbc.exponent stepExponent stepSlopeNum stepOffset at *
  nlinarith

/-- Universal parametric arbitrary-step rational abc theorem for EVERY step k ≥ 1. -/
theorem parametric_step_abc_explicit (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ stepExponent k n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  refine (abc_explicit_sub_7_65 n ha hb coprime add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : 2 ^ 2 ^ GibbsBreakthroughAbc.exponent n ≤ 2 ^ 2 ^ stepExponent k n :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (exponent_le_stepExponent hk n))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact asymptotic limit of the k-step slope sequence:
lim_{k → ∞} stepSlopeNum k / k = 12233 / 1600 = 7.645625. -/
theorem tendsto_stepSlope :
    Tendsto (fun k : ℕ ↦ (stepSlopeNum k : ℝ) / k) atTop (nhds (12233 / 1600 : ℝ)) := by
  have hlo : ∀ᶠ k : ℕ in atTop, (12233 / 1600 : ℝ) ≤ (stepSlopeNum k : ℝ) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk']
    have hnat : 12233 * k ≤ 1600 * stepSlopeNum k := by unfold stepSlopeNum; omega
    have hreal : (12233 : ℝ) * k ≤ 1600 * (stepSlopeNum k : ℝ) := by exact_mod_cast hnat
    linarith
  have hhi : ∀ᶠ k : ℕ in atTop, (stepSlopeNum k : ℝ) / k ≤ 12233 / 1600 + 4 / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hnat : 1600 * stepSlopeNum k ≤ 12233 * k + 6400 := by unfold stepSlopeNum; omega
    have hreal : (1600 : ℝ) * (stepSlopeNum k : ℝ) ≤ 12233 * k + 6400 := by exact_mod_cast hnat
    rw [div_le_iff₀ hk']
    have hdiv : (12233 / 1600 + 4 / (k : ℝ)) * k = (12233 / 1600) * k + 4 := by field_simp
    rw [hdiv]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hlo hhi
  have h0 : Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add h0

/-- For every ε > 0, the rational abc inequality holds with slope 12233/1600 + ε. -/
theorem abc_slope_12233_1600_add_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (n : ℕ) {a b c : ℕ}, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ exp (2 ^ 2 ^ (Nat.floor ((12233 / 1600 + ε) * n) + C)) *
        (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  obtain ⟨k, hk1, hk_lt⟩ : ∃ k : ℕ, 1 ≤ k ∧ (stepSlopeNum k : ℝ) / k < 12233 / 1600 + ε := by
    have hev := (tendsto_stepSlope.eventually (gt_mem_nhds
      (by linarith : (12233 / 1600 : ℝ) < 12233 / 1600 + ε))).and (eventually_ge_atTop 1)
    obtain ⟨k, hlt, hk1⟩ := hev.exists
    exact ⟨k, hk1, hlt⟩
  refine ⟨stepOffset k, fun n a b c ha hb cop add_eq ↦ ?_⟩
  refine (parametric_step_abc_explicit k hk1 n ha hb cop add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hdiv_le : stepSlopeNum k * n / k ≤ Nat.floor ((12233 / 1600 + ε) * n) := by
    apply Nat.le_floor
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : ((stepSlopeNum k * n / k : ℕ) : ℝ) ≤ (stepSlopeNum k : ℝ) * n / k := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast Nat.div_mul_le_self (stepSlopeNum k * n) k
    have h2 : (stepSlopeNum k : ℝ) * n / k ≤ (12233 / 1600 + ε) * n := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hk_lt.le (Nat.cast_nonneg n)
    linarith
  have hle : 2 ^ 2 ^ stepExponent k n ≤ 2 ^ 2 ^ (Nat.floor ((12233 / 1600 + ε) * n) + stepOffset k) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by unfold stepExponent; omega))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Negative control (sharpness of finite-step gap): for every k ≥ 1, stepSlopeNum k / k is
strictly greater than 12233/1600 (no finite induction step attains the infimum 12233/1600). -/
theorem finite_step_strictly_above_infimum (k : ℕ) (hk : 1 ≤ k) :
    (12233 / 1600 : ℚ) < (stepSlopeNum k : ℚ) / k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ hk']
  have hnat : 12233 * k < 1600 * stepSlopeNum k := by unfold stepSlopeNum; omega
  have hq : (12233 : ℚ) * k < 1600 * (stepSlopeNum k : ℚ) := by exact_mod_cast hnat
  linarith

/-! ### Exact Algebraic Unification of the Classical 1437/128 Rational-Step Family -/

/-- Numerator of the classical 512-unit k-step rational slope:
91/8 at k = 16, 181/16 at k = 32, 361/32 at k = 64, 45/4 at k = 128. -/
def classicalStepSlopeNum (k : ℕ) : ℕ := 2 * ((2874 * k + 511) / 512) + 2

theorem classicalStepSlopeNum_16 : (classicalStepSlopeNum 16 : ℚ) / 16 = 91 / 8 := by
  norm_num [classicalStepSlopeNum]

theorem classicalStepSlopeNum_32 : (classicalStepSlopeNum 32 : ℚ) / 32 = 181 / 16 := by
  norm_num [classicalStepSlopeNum]

theorem classicalStepSlopeNum_64 : (classicalStepSlopeNum 64 : ℚ) / 64 = 361 / 32 := by
  norm_num [classicalStepSlopeNum]

theorem classicalStepSlopeNum_128 : (classicalStepSlopeNum 128 : ℚ) / 128 = 45 / 4 := by
  norm_num [classicalStepSlopeNum]

/-- The classical 512-unit step slopes converge to 1437/128 while staying strictly above it. -/
theorem classical_finite_step_strictly_above_1437_128 (k : ℕ) (hk : 1 ≤ k) :
    (1437 / 128 : ℚ) < (classicalStepSlopeNum k : ℚ) / k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ hk']
  have hnat : 1437 * k < 128 * classicalStepSlopeNum k := by unfold classicalStepSlopeNum; omega
  have hq : (1437 : ℚ) * k < 128 * (classicalStepSlopeNum k : ℚ) := by exact_mod_cast hnat
  linarith

theorem tendsto_classicalStepSlope :
    Tendsto (fun k : ℕ ↦ (classicalStepSlopeNum k : ℝ) / k) atTop (nhds (1437 / 128 : ℝ)) := by
  have hlo : ∀ᶠ k : ℕ in atTop, (1437 / 128 : ℝ) ≤ (classicalStepSlopeNum k : ℝ) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk']
    have hnat : 1437 * k ≤ 128 * classicalStepSlopeNum k := by unfold classicalStepSlopeNum; omega
    have hreal : (1437 : ℝ) * k ≤ 128 * (classicalStepSlopeNum k : ℝ) := by exact_mod_cast hnat
    linarith
  have hhi : ∀ᶠ k : ℕ in atTop, (classicalStepSlopeNum k : ℝ) / k ≤ 1437 / 128 + 4 / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hnat : 128 * classicalStepSlopeNum k ≤ 1437 * k + 512 := by
      unfold classicalStepSlopeNum; omega
    have hreal : (128 : ℝ) * (classicalStepSlopeNum k : ℝ) ≤ 1437 * k + 512 := by exact_mod_cast hnat
    rw [div_le_iff₀ hk']
    have hdiv : (1437 / 128 + 4 / (k : ℝ)) * k = (1437 / 128) * k + 4 := by field_simp
    rw [hdiv]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hlo hhi
  have h0 : Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add h0

/-- Our sub-7.65 exponent strictly beats EVERY finite-step slope of the 1437/128 family
(with zero additive offset!) for every k ≥ 1 and every n ≥ 27. -/
theorem sub_7_65_beats_every_classical_step (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 27 ≤ n) :
    (GibbsBreakthroughAbc.exponent n : ℝ) < (classicalStepSlopeNum k : ℝ) / k * n := by
  have h1 := exponent_strictly_below_1437_128 n hn
  have h2 : (1437 / 128 : ℝ) < (classicalStepSlopeNum k : ℝ) / k := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [lt_div_iff₀ hk']
    have hnat : 1437 * k < 128 * classicalStepSlopeNum k := by unfold classicalStepSlopeNum; omega
    have hreal : (1437 : ℝ) * k < 128 * (classicalStepSlopeNum k : ℝ) := by exact_mod_cast hnat
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith

#print axioms stepSlopeNum_16
#print axioms stepSlopeNum_32
#print axioms stepSlopeNum_64
#print axioms stepSlopeNum_128
#print axioms exponent_le_stepExponent
#print axioms parametric_step_abc_explicit
#print axioms tendsto_stepSlope
#print axioms abc_slope_12233_1600_add_eps
#print axioms finite_step_strictly_above_infimum
#print axioms classicalStepSlopeNum_16
#print axioms classicalStepSlopeNum_32
#print axioms classicalStepSlopeNum_64
#print axioms classicalStepSlopeNum_128
#print axioms classical_finite_step_strictly_above_1437_128
#print axioms tendsto_classicalStepSlope
#print axioms sub_7_65_beats_every_classical_step

end ParametricRationalAbc
