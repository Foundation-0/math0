/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import HasseWeilFE
import HasseWeilZeros

/-! # The real axis of the Hasse–Weil L-function over ℚ

We use the continuation, removable completion and root number chosen in
`HasseWeilZeros`. Conjugation respects the Dirichlet series and hence both
entire functions. The first coefficient fixes the sign on the right, and
the functional equation determines the signs at the trivial zeros.
-/
noncomputable section
namespace Math0.HasseWeilRealAxis

open Filter Topology Math0.HasseWeilFE Math0.HasseWeilZeros
open scoped Real ComplexConjugate

/-- Apply the identity theorem to two holomorphic functions near 2. -/
private theorem reflect_of_right {f : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ f z)
    (hr : ∀ z : ℂ, 3 / 2 < z.re → f (conj z) = conj (f z)) (s : ℂ) :
    f (conj s) = conj (f s) := by
  have hd : Differentiable ℂ (conj ∘ f ∘ conj) :=
    fun z => differentiableAt_conj_conj_iff.mpr (ha (conj z)).differentiableAt
  have he : conj ∘ f ∘ conj =ᶠ[𝓝 (2 : ℂ)] f := by
    filter_upwards [(isOpen_lt (continuous_const (y := (3 : ℝ) / 2))
      Complex.continuous_re).mem_nhds (x := (2 : ℂ)) (by norm_num)] with z hz
    simp only [Function.comp_apply, hr z hz, starRingEnd_self_apply]
  have eq := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z) (fun z _ => ha z) he
  simpa using (congrFun eq (conj s)).symm

/-- Conjugation fixes the integral coefficients and conjugates the exponent. -/
private theorem series_conj (E : WeierstrassCurve ℚ) (s : ℂ) :
    E.LSeries (conj s) = conj (E.LSeries s) := by
  unfold WeierstrassCurve.LSeries LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  simp only [LSeries.term, ite_eq_right hn, Function.comp_apply, map_div₀, map_intCast,
    Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; positivity), map_natCast]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem L_conj (s : ℂ) : L E (conj s) = conj (L E s) := by
  obtain ⟨_, _, _, ha, _, he, _⟩ := continuation E
  refine reflect_of_right ha (fun z hz => ?_) s
  rw [he _ (by rwa [Complex.conj_re]), he _ hz, series_conj]

theorem lambda_conj (s : ℂ) :
    Lambda (level E) (L E) (conj s) = conj (Lambda (level E) (L E) s) := by
  obtain ⟨_, _, hr, _, ha, _⟩ := continuation E
  refine reflect_of_right ha (fun z hz => ?_) s
  rw [hr.right (s := conj z) (by rwa [Complex.conj_re]), hr.right hz,
    Complex.Gamma_conj, series_conj, arch, arch,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg (by positivity)]; positivity),
    Complex.conj_ofReal, map_mul, map_mul]

theorem L_real_im (t : ℝ) : (L E t).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← L_conj, Complex.conj_ofReal]

theorem lambda_real_im (t : ℝ) : (Lambda (level E) (L E) t).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← lambda_conj, Complex.conj_ofReal]

open OAI.NumberTheory.RankCircuits.XL.Classic in
/-- The normalized Fourier coefficient at 1 fixes the sign at infinity. -/
private theorem L_tendsto_one : Tendsto (fun t : ℝ => L E t) atTop (𝓝 1) := by
  obtain ⟨_, _, ⟨A, f, hn, _, hs, _, _, hL, _⟩, _⟩ := continuation E
  let : NeZero (level E) := ⟨hn.pos.ne'⟩
  have h2 : LSeriesSummable A.tune 2 := A.tune_summable (by norm_num)
  have h := LSeries.tendsto_atTop (h2.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  rw [show A.tune 1 = 1 by simp [Atlas.tune]] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop ((3 : ℝ) / 2)] with t ht
  exact ((congrFun hL t).trans (Cadence.plain_eq hs ht)).symm

theorem L_pos_of_three_halves_lt {t : ℝ} (ht : 3 / 2 < t) : 0 < (L E t).re := by
  obtain ⟨_, _, _, ha, _⟩ := continuation E
  have hc : Continuous (fun x : ℝ => (L E x).re) :=
    Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr
      (fun z => (ha z).continuousAt)).comp Complex.continuous_ofReal)
  have hp := (Complex.continuous_re.continuousAt.tendsto.comp (L_tendsto_one E)).eventually
    (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))
  obtain ⟨u, hu, hpos⟩ := ((eventually_gt_atTop ((3 : ℝ) / 2)).and hp).exists
  by_contra! h
  obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioi.intermediate_value ht hu hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (L E t).re (L E u).re from ⟨h, hpos.le⟩)
  exact (LSeries_ne_zero_of_three_halves_lt E (s := x) hx).2.1
    (Complex.ext hx0 (L_real_im E x))

/-- On the real axis the archimedean power is a positive real number,
including at the nonpositive integers. -/
private theorem arch_real_pos (t : ℝ) :
    ∃ a : ℝ, 0 < a ∧ arch (level E) t = a := by
  have hn : 0 < level E := lt_trans Nat.zero_lt_one (continuation E).1
  have hb : 0 < √(level E) / (2 * π) := by positivity
  exact ⟨_, Real.rpow_pos_of_pos hb t, (Complex.ofReal_cpow hb.le t).symm⟩

/-- The removable completion agrees with the product throughout the open right half-plane. -/
private theorem lambda_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Lambda (level E) (L E) s = arch (level E) s * Complex.Gamma s * L E s := by
  obtain ⟨_, _, _, _, _, _, hprod, _⟩ := (certified E).choose_spec.choose_spec.choose_spec
  exact hprod s (Complex.Gamma_ne_zero_of_re_pos hs)

theorem lambda_pos_of_three_halves_lt {t : ℝ} (ht : 3 / 2 < t) :
    0 < (Lambda (level E) (L E) t).re := by
  have hp : 0 < t := by linarith
  obtain ⟨a, ha, harch⟩ := arch_real_pos E t
  rw [lambda_eq_of_re_pos E (s := t) hp, harch, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos ha (Real.Gamma_pos_of_pos hp)) (L_pos_of_three_halves_lt E ht)

theorem lambda_real_sign_of_lt_half {t : ℝ} (ht : t < 1 / 2) :
    0 < (sign E * Lambda (level E) (L E) t).re := by
  obtain ⟨_, _, _, _, _, _, hfe⟩ := continuation E
  rw [← hfe]
  simpa only [Complex.ofReal_sub, Complex.ofReal_ofNat] using
    lambda_pos_of_three_halves_lt E (t := 2 - t) (by linarith)

private theorem deriv_L_zero : deriv (L E) 0 = Lambda (level E) (L E) 0 := by
  simpa [arch] using trivial_zero_deriv E 0

/-- The archimedean factor at 2 is exactly N/(4π²). -/
private theorem arch_two (N : ℕ) : arch N 2 = (N : ℂ) / (4 * Real.pi ^ 2) := by
  rw [arch, Complex.cpow_two, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by positivity),
    mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  push_cast
  rfl

theorem deriv_L_zero_eq_LSeries_two :
    deriv (L E) 0 = sign E * ((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2 := by
  obtain ⟨_, _, hr, _, _, _, hfe⟩ := continuation E
  have hg : Complex.Gamma 2 = 1 := by simp
  rw [deriv_L_zero, ← sub_self (2 : ℂ), hfe, hr.right (s := 2) (by norm_num), arch_two,
    hg, mul_one, mul_assoc]

theorem deriv_L_zero_real_im : (deriv (L E) 0).im = 0 := by
  rw [deriv_L_zero]
  simpa using lambda_real_im E 0

private theorem signed_deriv_L_zero_pos : 0 < (sign E * deriv (L E) 0).re := by
  rw [deriv_L_zero]
  simpa using lambda_real_sign_of_lt_half E (t := 0) (by norm_num)

theorem sign_eq_one_iff_deriv_L_zero_pos :
    sign E = 1 ↔ 0 < (deriv (L E) 0).re := by
  have h := signed_deriv_L_zero_pos E
  rcases (continuation E).2.1 with hw | hw <;> norm_num [hw] at h ⊢ <;> linarith

theorem sign_eq_neg_one_iff_deriv_L_zero_neg :
    sign E = -1 ↔ (deriv (L E) 0).re < 0 := by
  have h := signed_deriv_L_zero_pos E
  rcases (continuation E).2.1 with hw | hw <;> norm_num [hw] at h ⊢ <;> linarith

/-- The conjugation identity is preserved by every complex derivative. -/
private theorem iteratedDeriv_conj {f : ℂ → ℂ} (hf : ∀ z, f (conj z) = conj (f z))
    (n : ℕ) (s : ℂ) : iteratedDeriv n f (conj s) = conj (iteratedDeriv n f s) := by
  have he : conj ∘ iteratedDeriv n f ∘ conj = iteratedDeriv n f := by
    induction n with
    | zero => funext z; simp [hf]
    | succ n ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  simpa using (congrFun he (conj s)).symm

/-- At -k, removing the two signs leaves the positive factor k! / arch(-k)
times the positive reflected completion. -/
theorem trivial_zero_deriv_sign (k : ℕ) :
    (deriv (L E) (-k)).im = 0 ∧ 0 < (sign E * (-1 : ℂ) ^ k * deriv (L E) (-k)).re := by
  constructor
  · rw [← Complex.conj_eq_iff_im]
    simpa using (iteratedDeriv_conj (L_conj E) 1 (-k)).symm
  have ht : -(k : ℝ) < 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp := lambda_real_sign_of_lt_half E ht
  obtain ⟨a, ha, harch⟩ := arch_real_pos E (-k)
  rw [Complex.ofReal_neg, Complex.ofReal_natCast] at hp harch
  have he : sign E * (-1 : ℂ) ^ k * deriv (L E) (-k) =
      ((k.factorial * a⁻¹ : ℝ) : ℂ) * (sign E * Lambda (level E) (L E) (-k)) := by
    rw [trivial_zero_deriv, harch, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    conv_rhs => rw [← one_mul (_ * _), ← hsq]
    ac_rfl
  rw [he, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (by exact_mod_cast k.factorial_pos) (inv_pos.mpr ha)) hp

/-- Multiplicity is detected by the vanishing of successive derivatives. -/
theorem analyticOrderAt_lambda_conj (s : ℂ) :
    analyticOrderAt (Lambda (level E) (L E)) (conj s) =
      analyticOrderAt (Lambda (level E) (L E)) s := by
  obtain ⟨_, _, _, _, ha, _⟩ := continuation E
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha _),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha _)]
  simp [iteratedDeriv_conj (lambda_conj E)]

theorem analyticOrderAt_lambda_reflect_conj (s : ℂ) :
    analyticOrderAt (Lambda (level E) (L E)) (2 - conj s) =
      analyticOrderAt (Lambda (level E) (L E)) s := by
  rw [analyticOrderAt_lambda_reflect, analyticOrderAt_lambda_conj]

/-- The strip and the height bound confine these isolated zeros to a compact rectangle. -/
theorem finite_zeros_of_abs_im_le (T : ℝ) :
    Set.Finite {s : ℂ | Lambda (level E) (L E) s = 0 ∧ |s.im| ≤ T} := by
  obtain ⟨_, _, _, _, ha, _⟩ := continuation E
  have han : AnalyticOnNhd ℂ (Lambda (level E) (L E)) Set.univ := fun z _ => ha z
  have hn := han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  have h2 := (LSeries_ne_zero_of_three_halves_lt E (s := 2) (by norm_num)).2.2
  have hd := hn.resolve_left (fun h => h2 (h (Set.mem_univ 2)))
  let K := Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Set.Icc (1 / 2) (3 / 2) ×ˢ Set.Icc (-T) T)
  have hc : IsCompact K :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  refine (hc.finite_sdiff_of_mem_codiscreteWithin
    (hd.filter_mono (codiscreteWithin_mono (Set.subset_univ K)))).subset ?_
  rintro s ⟨hs, ht⟩
  exact ⟨⟨lambda_zero_mem_critical_strip E hs, abs_le.mp ht⟩, fun h => h hs⟩

theorem finite_L_zeros_in_strip_of_abs_im_le (T : ℝ) :
    Set.Finite {s : ℂ | L E s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im| ≤ T} := by
  refine (finite_zeros_of_abs_im_le E T).subset ?_
  rintro s ⟨hs, hre, ht⟩
  refine ⟨?_, ht⟩
  rw [lambda_eq_of_re_pos E (s := s) (by linarith), hs, mul_zero]

end Math0.HasseWeilRealAxis
