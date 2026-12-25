import Mathlib

/-!
# A damped complex recurrence driven by binary impulses

`z₀ = 0`, `z_{t+1} = λ z_t + α p_t` with `λ = e^{-γ} e^{iω}` and `p_t ∈ {0, 1}`.
-/

namespace HouseholderEscapement

open Filter Topology

/-- `λ = e^{-γ} e^{iω}`. -/
noncomputable def multiplier (γ ω : ℝ) : ℂ :=
  (Real.exp (-γ) : ℂ) * Complex.exp (ω * Complex.I)

/-- The recurrence `z₀ = 0`, `z_{t+1} = λ z_t + α p_t`. -/
noncomputable def oscillator (γ ω : ℝ) (α : ℂ) (p : ℕ → Fin 2) : ℕ → ℂ
  | 0 => 0
  | t + 1 => multiplier γ ω * oscillator γ ω α p t + α * ((p t : ℕ) : ℂ)

/-- Impulses at the multiples of `P`. -/
def impulseTrain (P : ℕ) : ℕ → Fin 2 := fun t => if P ∣ t then 1 else 0

theorem norm_multiplier (γ ω : ℝ) : ‖multiplier γ ω‖ = Real.exp (-γ) := by
  rw [multiplier, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem multiplier_pow (γ ω : ℝ) (P : ℕ) :
    multiplier γ ω ^ P = (Real.exp (-γ * P) : ℂ) * Complex.exp ((ω * P : ℝ) * Complex.I) := by
  rw [multiplier, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 2
  · congr 1; ring
  · push_cast; ring

theorem exp_neg_lt_one {γ : ℝ} (hγ : 0 < γ) : Real.exp (-γ) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

theorem exp_neg_mul_lt_one {γ : ℝ} (hγ : 0 < γ) {P : ℕ} (hP : 1 ≤ P) :
    Real.exp (-γ * P) < 1 := by
  have : (1 : ℝ) ≤ P := by exact_mod_cast hP
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- Discrete convolution: `z_T = α ∑_{t < T} λ^{T-1-t} p_t`. -/
theorem oscillator_closed_form (γ ω : ℝ) (α : ℂ) (p : ℕ → Fin 2) (T : ℕ) :
    oscillator γ ω α p T
      = α * ∑ t ∈ Finset.range T, multiplier γ ω ^ (T - 1 - t) * ((p t : ℕ) : ℂ) := by
  induction T with
  | zero => simp [oscillator]
  | succ T ih =>
    have h : ∑ t ∈ Finset.range T, multiplier γ ω ^ (T + 1 - 1 - t) * ((p t : ℕ) : ℂ)
        = multiplier γ ω
          * ∑ t ∈ Finset.range T, multiplier γ ω ^ (T - 1 - t) * ((p t : ℕ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [show T + 1 - 1 - t = (T - 1 - t) + 1 by have := Finset.mem_range.mp ht; omega]
      ring
    rw [oscillator, ih, Finset.sum_range_succ, h]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    ring

/-- **Bounded input, bounded output**: `‖z_T‖ ≤ ‖α‖ / (1 - e^{-γ})` for all `T` and all binary
inputs. -/
theorem oscillator_bibo_bound {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) (α : ℂ) (p : ℕ → Fin 2) (T : ℕ) :
    ‖oscillator γ ω α p T‖ ≤ ‖α‖ / (1 - Real.exp (-γ)) := by
  have h1 : 0 < 1 - Real.exp (-γ) := sub_pos.mpr (exp_neg_lt_one hγ)
  induction T with
  | zero => simpa [oscillator] using div_nonneg (norm_nonneg α) h1.le
  | succ T ih =>
    have hp : ‖((p T : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (p T).isLt
    calc ‖oscillator γ ω α p (T + 1)‖
        ≤ ‖multiplier γ ω‖ * ‖oscillator γ ω α p T‖ + ‖α‖ * ‖((p T : ℕ) : ℂ)‖ := by
          rw [oscillator, ← norm_mul, ← norm_mul]
          exact norm_add_le _ _
      _ ≤ Real.exp (-γ) * (‖α‖ / (1 - Real.exp (-γ))) + ‖α‖ * 1 := by
          rw [norm_multiplier]
          gcongr
      _ = ‖α‖ / (1 - Real.exp (-γ)) := by field_simp; ring

/-- Between impulses the state only decays and rotates. -/
theorem oscillator_between (γ ω : ℝ) (α : ℂ) (P m s : ℕ) (hs : s < P) :
    oscillator γ ω α (impulseTrain P) (m * P + 1 + s)
      = multiplier γ ω ^ s * oscillator γ ω α (impulseTrain P) (m * P + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hd : ¬ P ∣ m * P + 1 + s := by
      rw [add_assoc, Nat.dvd_add_right (Dvd.intro_left m rfl)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [← add_assoc, oscillator, ih (by omega), impulseTrain, ite_eq_right hd]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    ring

/-- State right after impulse number `m` (counted from `0`): a finite geometric sum. -/
theorem oscillator_after_impulse (γ ω : ℝ) (α : ℂ) {P : ℕ} (hP : 1 ≤ P) (m : ℕ) :
    oscillator γ ω α (impulseTrain P) (m * P + 1)
      = α * ∑ k ∈ Finset.range (m + 1), (multiplier γ ω ^ P) ^ k := by
  induction m with
  | zero => simp [oscillator, impulseTrain]
  | succ m ih =>
    have e : (m + 1) * P = m * P + 1 + (P - 1) := by rw [Nat.succ_mul]; omega
    have hd : P ∣ (m + 1) * P := Dvd.intro_left _ rfl
    rw [oscillator, show (impulseTrain P ((m + 1) * P) : ℕ) = 1 by simp [impulseTrain, hd], e,
      oscillator_between _ _ _ _ _ _ (by omega), ih, Finset.sum_range_succ' _ (m + 1)]
    have hpow : multiplier γ ω * multiplier γ ω ^ (P - 1) = multiplier γ ω ^ P := by
      rw [← pow_succ', Nat.sub_add_cancel hP]
    simp only [pow_succ _ (_ : ℕ), ← Finset.sum_mul, pow_zero, Nat.cast_one]
    linear_combination (α * ∑ k ∈ Finset.range (m + 1), (multiplier γ ω ^ P) ^ k) * hpow

/-- Steady-state amplitude for period `P`: `‖α‖ / |1 - e^{-γP} e^{iωP}|`. -/
noncomputable def steadyAmp (γ ω : ℝ) (α : ℂ) (P : ℕ) : ℝ :=
  ‖α‖ / ‖1 - (Real.exp (-γ * P) : ℂ) * Complex.exp ((ω * P : ℝ) * Complex.I)‖

theorem norm_one_sub_phase (r θ : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp (θ * Complex.I)‖
      = √(1 - 2 * r * Real.cos θ + r ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

theorem steadyAmp_eq_sqrt (γ ω : ℝ) (α : ℂ) (P : ℕ) :
    steadyAmp γ ω α P = ‖α‖ /
      √(1 - 2 * Real.exp (-γ * P) * Real.cos (ω * P) + Real.exp (-2 * γ * P)) := by
  rw [steadyAmp, norm_one_sub_phase, ← Real.exp_nat_mul]
  congr 4
  push_cast
  ring

/-- **Periodic steady state.** Sampled right after each impulse, the amplitude converges to
`‖α‖ / |1 - e^{-γP} e^{iωP}|`. -/
theorem periodic_impulse_amplitude {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) (α : ℂ) {P : ℕ} (hP : 1 ≤ P) :
    Tendsto (fun m : ℕ => ‖oscillator γ ω α (impulseTrain P) (m * P + 1)‖) atTop
        (𝓝 (‖α‖ / ‖1 - (Real.exp (-γ * P) : ℂ) * Complex.exp ((ω * P : ℝ) * Complex.I)‖)) ∧
      ‖α‖ / ‖1 - (Real.exp (-γ * P) : ℂ) * Complex.exp ((ω * P : ℝ) * Complex.I)‖
        = ‖α‖ / √(1 - 2 * Real.exp (-γ * P) * Real.cos (ω * P) + Real.exp (-2 * γ * P)) := by
  refine ⟨?_, steadyAmp_eq_sqrt γ ω α P⟩
  have hq : ‖multiplier γ ω ^ P‖ < 1 := by
    rw [norm_pow, norm_multiplier]
    exact pow_lt_one₀ (Real.exp_pos _).le (exp_neg_lt_one hγ) (by omega)
  have hs := ((hasSum_geometric_of_norm_lt_one hq).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).const_mul α
  have := hs.norm
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, multiplier_pow] at this
  refine this.congr fun m => ?_
  rw [oscillator_after_impulse _ _ _ hP, multiplier_pow]
  rfl

/-- `steadyAmp` is the limit of the simulated amplitude. -/
theorem tendsto_steadyAmp {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) (α : ℂ) {P : ℕ} (hP : 1 ≤ P) :
    Tendsto (fun m : ℕ => ‖oscillator γ ω α (impulseTrain P) (m * P + 1)‖) atTop
      (𝓝 (steadyAmp γ ω α P)) :=
  (periodic_impulse_amplitude hγ ω α hP).1

/-- Within a cycle the amplitude right after the impulse is the largest one. -/
theorem amplitude_le_after_impulse {γ : ℝ} (hγ : 0 < γ) (ω : ℝ) (α : ℂ) (P m s : ℕ)
    (hs : s < P) :
    ‖oscillator γ ω α (impulseTrain P) (m * P + 1 + s)‖
      ≤ ‖oscillator γ ω α (impulseTrain P) (m * P + 1)‖ := by
  rw [oscillator_between _ _ _ _ _ _ hs, norm_mul, norm_pow, norm_multiplier]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (Real.exp_pos _).le (exp_neg_lt_one hγ).le)

/-- At `ω = 0` with an impulse at every step the bound is approached, so no smaller constant works
for all `ω`. -/
theorem bibo_bound_sharp {γ : ℝ} (hγ : 0 < γ) (α : ℂ) :
    Tendsto (fun T : ℕ => ‖oscillator γ 0 α (impulseTrain 1) (T + 1)‖) atTop
      (𝓝 (‖α‖ / (1 - Real.exp (-γ)))) := by
  have h := (periodic_impulse_amplitude hγ 0 α le_rfl).1
  have e : ‖1 - (Real.exp (-γ * (1 : ℕ)) : ℂ) * Complex.exp ((0 * (1 : ℕ) : ℝ) * Complex.I)‖
      = 1 - Real.exp (-γ) := by
    simp only [Nat.cast_one, mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr (exp_neg_lt_one hγ)).le]
  rw [e] at h
  simpa using h

end HouseholderEscapement
