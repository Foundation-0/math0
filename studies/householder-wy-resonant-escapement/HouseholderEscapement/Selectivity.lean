import HouseholderEscapement.Oscillator

/-!
# Period selectivity of the steady-state amplitude

`steadyAmp γ ω α P = ‖α‖ / |1 - λ^P|`. For `ω = 0` it decreases in `P`. For `ω = 2π/(2h)` the
period `2h` beats the period `h` by the factor `1 / (1 - e^{-γh})`. That is a comparison of two
periods; `resonant_global_max` gives a condition under which `2h` beats every other period, and
`resonance_not_global_max` shows that some condition is needed.
-/

namespace HouseholderEscapement

open Filter Topology

theorem steadyAmp_eq_pow (γ ω : ℝ) (α : ℂ) (P : ℕ) :
    steadyAmp γ ω α P = ‖α‖ / ‖1 - multiplier γ ω ^ P‖ := by
  rw [steadyAmp, multiplier_pow]

theorem norm_one_sub_ofReal {r : ℝ} (hr : r ≤ 1) : ‖1 - (r : ℂ)‖ = 1 - r := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hr)]

/-- In phase: `e^{iωP} = 1`. -/
theorem steadyAmp_in_phase {γ ω : ℝ} (hγ : 0 < γ) (α : ℂ) {P : ℕ} (hP : 1 ≤ P)
    (h : Complex.exp ((ω * P : ℝ) * Complex.I) = 1) :
    steadyAmp γ ω α P = ‖α‖ / (1 - Real.exp (-γ * P)) := by
  rw [steadyAmp, h, mul_one, norm_one_sub_ofReal (exp_neg_mul_lt_one hγ hP).le]

/-- Anti-phase: `e^{iωP} = -1`. -/
theorem steadyAmp_anti_phase {γ ω : ℝ} (α : ℂ) {P : ℕ}
    (h : Complex.exp ((ω * P : ℝ) * Complex.I) = -1) :
    steadyAmp γ ω α P = ‖α‖ / (1 + Real.exp (-γ * P)) := by
  rw [steadyAmp, h, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem steadyAmp_zero_freq {γ : ℝ} (hγ : 0 < γ) (α : ℂ) {P : ℕ} (hP : 1 ≤ P) :
    steadyAmp γ 0 α P = ‖α‖ / (1 - Real.exp (-γ * P)) :=
  steadyAmp_in_phase hγ α hP (by simp)

/-! ### No resonance for a real multiplier -/

/-- **Flat limit.** For `ω = 0` and `α ≠ 0` the amplitude `‖α‖ / (1 - e^{-γP})` is strictly
decreasing on `P ≥ 1`. In particular `P = 1` is best and every `P* ≥ 2` loses to `P* - 1`. -/
theorem real_limit_monotone_obstruction {γ : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : α ≠ 0) :
    (∀ P : ℕ, 1 ≤ P → steadyAmp γ 0 α P = ‖α‖ / (1 - Real.exp (-γ * P))) ∧
      StrictAntiOn (steadyAmp γ 0 α) (Set.Ici 1) ∧
      (∀ Pstar : ℕ, 2 ≤ Pstar → steadyAmp γ 0 α Pstar < steadyAmp γ 0 α (Pstar - 1)) ∧
      ∀ Pstar : ℕ, 2 ≤ Pstar → ¬ IsMaxOn (steadyAmp γ 0 α) (Set.Ici 1) Pstar := by
  have anti : StrictAntiOn (steadyAmp γ 0 α) (Set.Ici 1) := by
    intro P hP Q hQ hPQ
    rw [steadyAmp_zero_freq hγ α hP, steadyAmp_zero_freq hγ α hQ]
    have h1 := exp_neg_mul_lt_one hγ hP
    have h2 : Real.exp (-γ * Q) < Real.exp (-γ * P) := by
      have : (P : ℝ) < Q := by exact_mod_cast hPQ
      exact Real.exp_lt_exp.mpr (by nlinarith)
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr hα) (by linarith) (by linarith)
  have step : ∀ Pstar : ℕ, 2 ≤ Pstar → steadyAmp γ 0 α Pstar < steadyAmp γ 0 α (Pstar - 1) :=
    fun Pstar h => anti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  refine ⟨fun P hP => steadyAmp_zero_freq hγ α hP, anti, step, fun Pstar h hmax => ?_⟩
  exact absurd (hmax (Set.mem_Ici.mpr (by omega : 1 ≤ Pstar - 1))) (not_le.mpr (step Pstar h))

/-- A real multiplier of **either sign** never prefers a period `P ≥ 3`: period `2` is strictly
better. (A negative multiplier, `ω = π`, does prefer `2` to `1`; that is the case `h = 1` of
`resonant_period_selectivity`.) -/
theorem real_multiplier_obstruction {γ ω : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : α ≠ 0)
    (him : (multiplier γ ω).im = 0) {P : ℕ} (hP : 3 ≤ P) :
    steadyAmp γ ω α P < steadyAmp γ ω α 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, multiplier γ ω = x := ⟨_, Complex.ext rfl (by simpa using him)⟩
  have hr : |x| = Real.exp (-γ) := by
    rw [← norm_multiplier γ ω, hx, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 < |x| := hr ▸ Real.exp_pos _
  have h1 : |x| < 1 := hr ▸ exp_neg_lt_one hγ
  have h2 : x ^ P < x ^ 2 := by
    calc x ^ P ≤ |x| ^ P := by rw [← abs_pow]; exact le_abs_self _
      _ < |x| ^ 2 := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
      _ = x ^ 2 := sq_abs x
  have h3 : x ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ h0.le h1 two_ne_zero
  rw [steadyAmp_eq_pow, steadyAmp_eq_pow, hx, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    norm_one_sub_ofReal (h2.trans h3).le, norm_one_sub_ofReal h3.le]
  exact div_lt_div_of_pos_left (norm_pos_iff.mpr hα) (by linarith) (by linarith)

/-! ### Resonance -/

/-- The angular frequency `2π / P*`. -/
noncomputable def resonantFreq (Pstar : ℕ) : ℝ := 2 * Real.pi / Pstar

theorem resonant_phase {Pstar : ℕ} (hP : 1 ≤ Pstar) (c : ℕ) :
    Complex.exp ((resonantFreq Pstar * (Pstar * c : ℕ) : ℝ) * Complex.I) = 1 := by
  have h : (Pstar : ℝ) ≠ 0 := by positivity
  have e : resonantFreq Pstar * (Pstar * c : ℕ) = c * (2 * Real.pi) := by
    rw [resonantFreq]; push_cast; field_simp
  rw [e]
  push_cast
  rw [mul_assoc]
  exact Complex.exp_nat_mul_two_pi_mul_I c

theorem half_period_phase {h : ℕ} (hh : 1 ≤ h) :
    Complex.exp ((resonantFreq (2 * h) * h : ℝ) * Complex.I) = -1 := by
  have h0 : (h : ℝ) ≠ 0 := by positivity
  have e : resonantFreq (2 * h) * h = Real.pi := by
    rw [resonantFreq]; push_cast; field_simp
  rw [e, Complex.exp_pi_mul_I]

/-- **Selectivity between a period and its half.** Let `P* = 2h`, `ω = 2π/P*`, `α ≠ 0` and
`r = e^{-γh}`. For every `γ > 0` and `h ≥ 1`:
`A_ω(P*) = ‖α‖/(1 - e^{-γP*})`, `A_ω(h) = ‖α‖/(1 + r)`, `A_ω(P*)/A_ω(h) = 1/(1 - r) > 1`, whereas
`A₀(P*)/A₀(h) = 1/(1 + r) < 1`; the quotient of the two ratios is
`(1 + r)/(1 - r) = cosh(γh/2)/sinh(γh/2)`. There is no threshold on `r`. -/
theorem resonant_period_selectivity {γ : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : α ≠ 0) {h : ℕ}
    (hh : 1 ≤ h) :
    let A := steadyAmp γ (resonantFreq (2 * h)) α
    let A₀ := steadyAmp γ 0 α
    let r := Real.exp (-γ * h)
    A (2 * h) = ‖α‖ / (1 - Real.exp (-γ * (2 * h : ℕ))) ∧
      A h = ‖α‖ / (1 + r) ∧
      A h < A (2 * h) ∧
      A (2 * h) / A h = 1 / (1 - r) ∧ 1 < A (2 * h) / A h ∧
      A₀ (2 * h) / A₀ h = 1 / (1 + r) ∧ A₀ (2 * h) / A₀ h < 1 ∧
      A (2 * h) / A h / (A₀ (2 * h) / A₀ h) = (1 + r) / (1 - r) ∧
      (1 + r) / (1 - r) = Real.cosh (γ * h / 2) / Real.sinh (γ * h / 2) := by
  intro A A₀ r
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := exp_neg_mul_lt_one hγ hh
  have hsub : 1 - r ≠ 0 := by linarith
  have hadd : 1 + r ≠ 0 := by linarith
  have ha : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
  have hsq : Real.exp (-γ * (2 * h : ℕ)) = r ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : 1 ≤ 2 * h := by omega
  have e1 : A (2 * h) = ‖α‖ / (1 - Real.exp (-γ * (2 * h : ℕ))) :=
    steadyAmp_in_phase hγ α h2 (by simpa using resonant_phase h2 1)
  have e2 : A h = ‖α‖ / (1 + r) := steadyAmp_anti_phase α (half_period_phase hh)
  have e3 : A₀ (2 * h) = ‖α‖ / (1 - Real.exp (-γ * (2 * h : ℕ))) := steadyAmp_zero_freq hγ α h2
  have e4 : A₀ h = ‖α‖ / (1 - r) := steadyAmp_zero_freq hγ α hh
  have hf : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have q1 : A (2 * h) / A h = 1 / (1 - r) := by
    rw [e1, e2, hsq, hf]; field_simp
  have q2 : A₀ (2 * h) / A₀ h = 1 / (1 + r) := by
    rw [e3, e4, hsq, hf]; field_simp
  have g1 : 1 < A (2 * h) / A h := by
    rw [q1, lt_div_iff₀ (by linarith)]; linarith
  have hAh : 0 < A h := by rw [e2]; positivity
  refine ⟨e1, e2, (one_lt_div hAh).mp g1, q1, g1, q2, ?_, ?_, ?_⟩
  · rw [q2, div_lt_one (by linarith)]; linarith
  · rw [q1, q2]; field_simp
  · have hx : r = Real.exp (-(γ * h / 2)) * Real.exp (-(γ * h / 2)) := by
      change Real.exp (-γ * h) = _
      rw [← Real.exp_add]; congr 1; ring
    have hx1 : Real.exp (γ * h / 2) * Real.exp (-(γ * h / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hs : Real.sinh (γ * h / 2) ≠ 0 := by
      have : (0 : ℝ) < h := by exact_mod_cast hh
      exact (Real.sinh_pos_iff.mpr (by positivity)).ne'
    rw [div_eq_div_iff hsub hs, Real.cosh_eq, Real.sinh_eq, hx]
    linear_combination Real.exp (-(γ * h / 2)) * hx1

/-- The selectivity ratio `1 / (1 - e^{-γh})` is unbounded and asymptotic to `1 / (γh)` as
`γ → 0⁺`. -/
theorem selectivity_ratio_asymptotics {h : ℕ} (hh : 1 ≤ h) :
    Tendsto (fun γ : ℝ => 1 / (1 - Real.exp (-γ * h))) (𝓝[>] 0) atTop ∧
      Tendsto (fun γ : ℝ => 1 / (1 - Real.exp (-γ * h)) / (1 / (γ * h))) (𝓝[>] 0) (𝓝 1) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hd : HasDerivAt (fun γ : ℝ => 1 - Real.exp (-γ * h)) h 0 := by
    have h1 : HasDerivAt (fun γ : ℝ => -γ * h) (-1 * h) 0 := (hasDerivAt_neg 0).mul_const _
    simpa using h1.exp.const_sub 1
  constructor
  · have h0 : Tendsto (fun γ : ℝ => 1 - Real.exp (-γ * h)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := hd.continuousAt.tendsto
        simp only [neg_zero, zero_mul, Real.exp_zero, sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact sub_pos.mpr (exp_neg_mul_lt_one hγ hh)
    exact h0.inv_tendsto_nhdsGT_zero.congr fun γ => (one_div _).symm
  · have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => (Set.mem_Ioi.mp hx).ne'))
    have := (hs.inv₀ hh'.ne').const_mul (h : ℝ)
    rw [mul_inv_cancel₀ hh'.ne'] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ' : (0 : ℝ) < γ := hγ
    have : 1 - Real.exp (-γ * h) ≠ 0 := (sub_pos.mpr (exp_neg_mul_lt_one hγ' hh)).ne'
    rw [slope_def_field]
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, sub_zero]
    field_simp

/-! ### Resonance against all periods -/

/-- Off the multiples of `P*` the phase stays at least `2π/P*` away from `0`. -/
theorem cos_off_resonance_le {Pstar : ℕ} (hP : 1 ≤ Pstar) {P : ℕ} (h : ¬ Pstar ∣ P) :
    Real.cos (resonantFreq Pstar * P) ≤ Real.cos (resonantFreq Pstar) := by
  have hP' : (0 : ℝ) < Pstar := by exact_mod_cast hP
  obtain ⟨q, s, hs0, hs1, rfl⟩ : ∃ q s, 0 < s ∧ s < Pstar ∧ P = s + Pstar * q :=
    ⟨P / Pstar, P % Pstar, Nat.pos_of_ne_zero fun h0 => h (Nat.dvd_of_mod_eq_zero h0),
      Nat.mod_lt _ hP, (Nat.mod_add_div P Pstar).symm⟩
  have e : resonantFreq Pstar * (s + Pstar * q : ℕ)
      = resonantFreq Pstar * s + q * (2 * Real.pi) := by
    rw [resonantFreq]; push_cast; field_simp
  rw [e, Real.cos_add_nat_mul_two_pi]
  have hw : 0 < resonantFreq Pstar := by rw [resonantFreq]; positivity
  have hwP : resonantFreq Pstar * Pstar = 2 * Real.pi := by rw [resonantFreq]; field_simp
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
  have s2 : (s : ℝ) + 1 ≤ Pstar := by exact_mod_cast hs1
  rcases le_total (resonantFreq Pstar * s) Real.pi with hle | hge
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hw.le hle (by nlinarith)
  · rw [← Real.cos_two_pi_sub (resonantFreq Pstar * s)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hw.le (by linarith) (by nlinarith)

/-- **When resonance wins overall.** At `ω = 2π/P*` the period `P*` is the unique maximizer over
all periods `P ≥ 1`, provided `cos(2π/P*) ≤ 0` (that is, `P* ∈ {2, 3, 4}`) or the damping is weak
enough that `1 - e^{-γP*} < sin(2π/P*)`. -/
theorem resonant_global_max {γ : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : α ≠ 0) {Pstar : ℕ}
    (hP : 1 ≤ Pstar)
    (hc : Real.cos (resonantFreq Pstar) ≤ 0 ∨
      1 - Real.exp (-γ * Pstar) < Real.sin (resonantFreq Pstar))
    {P : ℕ} (hP1 : 1 ≤ P) (hne : P ≠ Pstar) :
    steadyAmp γ (resonantFreq Pstar) α P < steadyAmp γ (resonantFreq Pstar) α Pstar := by
  have hrs : Real.exp (-γ * Pstar) < 1 := exp_neg_mul_lt_one hγ hP
  have hrs0 : 0 < Real.exp (-γ * Pstar) := Real.exp_pos _
  rw [steadyAmp_in_phase hγ α hP (by simpa using resonant_phase hP 1)]
  by_cases hd : Pstar ∣ P
  · obtain ⟨c, rfl⟩ := hd
    rw [steadyAmp_in_phase hγ α hP1 (resonant_phase hP c)]
    have hlt : Pstar < Pstar * c := lt_of_le_of_ne (Nat.le_of_dvd hP1 ⟨c, rfl⟩) (Ne.symm hne)
    have : Real.exp (-γ * (Pstar * c : ℕ)) < Real.exp (-γ * Pstar) := by
      have : (Pstar : ℝ) < (Pstar * c : ℕ) := by exact_mod_cast hlt
      exact Real.exp_lt_exp.mpr (by nlinarith)
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr hα) (by linarith) (by linarith)
  · rw [steadyAmp, norm_one_sub_phase]
    refine div_lt_div_of_pos_left (norm_pos_iff.mpr hα) (by linarith) ?_
    refine Real.lt_sqrt_of_sq_lt ?_
    have hcos := cos_off_resonance_le hP hd
    have hρ0 : 0 < Real.exp (-γ * P) := Real.exp_pos _
    set ρ := Real.exp (-γ * P)
    set c := Real.cos (resonantFreq Pstar * P)
    set R := Real.exp (-γ * Pstar)
    have hR : (1 - R) ^ 2 < 1 := by nlinarith
    rcases le_or_gt c 0 with h0 | h0
    · nlinarith [mul_nonneg hρ0.le (neg_nonneg.mpr h0), sq_nonneg ρ]
    · have hs := hc.resolve_left (not_le.mpr (h0.trans_le hcos))
      have h1 := Real.sin_sq_add_cos_sq (resonantFreq Pstar)
      have h2 : (1 - R) ^ 2 < Real.sin (resonantFreq Pstar) ^ 2 :=
        pow_lt_pow_left₀ hs (by linarith) two_ne_zero
      have h3 : c ^ 2 ≤ Real.cos (resonantFreq Pstar) ^ 2 := pow_le_pow_left₀ h0.le hcos 2
      nlinarith [sq_nonneg (ρ - c)]

/-- For `P* ∈ {2, 3, 4}` resonance wins over every period, for every `γ > 0`. -/
theorem resonant_global_max_small {γ : ℝ} (hγ : 0 < γ) {α : ℂ} (hα : α ≠ 0) {Pstar : ℕ}
    (h2 : 2 ≤ Pstar) (h4 : Pstar ≤ 4) {P : ℕ} (hP1 : 1 ≤ P) (hne : P ≠ Pstar) :
    steadyAmp γ (resonantFreq Pstar) α P < steadyAmp γ (resonantFreq Pstar) α Pstar := by
  refine resonant_global_max hγ hα (by omega) (Or.inl ?_) hP1 hne
  have hp := Real.pi_pos
  have a : (2 : ℝ) ≤ Pstar := by exact_mod_cast h2
  have b : (Pstar : ℝ) ≤ 4 := by exact_mod_cast h4
  refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
  · rw [resonantFreq, div_le_div_iff₀ two_pos (by linarith)]; nlinarith
  · rw [resonantFreq, div_le_iff₀ (by linarith)]; nlinarith

/-- **A condition is needed.** With `P* = 6` and `e^{-γ} = 1/2`, an impulse at every step gives a
larger amplitude than the resonant period, although `6` still beats its half-period `3`. -/
theorem resonance_not_global_max {α : ℂ} (hα : α ≠ 0) :
    steadyAmp (Real.log 2) (resonantFreq 6) α 6 < steadyAmp (Real.log 2) (resonantFreq 6) α 1 ∧
      steadyAmp (Real.log 2) (resonantFreq 6) α 3
        < steadyAmp (Real.log 2) (resonantFreq 6) α 6 := by
  have hγ : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, (resonant_period_selectivity hγ hα (h := 3) (by norm_num)).2.2.1⟩
  have hexp : ∀ P : ℕ, Real.exp (-Real.log 2 * P) = (1 / 2) ^ P := fun P => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [steadyAmp_in_phase hγ α (by norm_num)
    (by simpa using resonant_phase (Pstar := 6) (by norm_num) 1), steadyAmp, norm_one_sub_phase,
    hexp, hexp]
  have hcos : Real.cos (resonantFreq 6 * (1 : ℕ)) = 1 / 2 := by
    rw [← Real.cos_pi_div_three, resonantFreq]; congr 1; push_cast; ring
  rw [hcos]
  refine div_lt_div_of_pos_left (norm_pos_iff.mpr hα) (Real.sqrt_pos.mpr (by norm_num)) ?_
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end HouseholderEscapement
