import SpinorWY.PolarMap

/-!
# The Landau–Lifshitz–Gilbert equation as a linear flow on spinors

`llg γ α H s = -γ (s × H) - α (s × (s × H))`. If `ẇ = ½ (α - iγ) (H · σ) w` then `s = hopf w` satisfies
`ṡ = llg γ α H s`; the field may depend on time. For the constant field `H = (0, 0, B)` the spinor flow
is diagonal, and one step of length `h` is the factor `H(e₂; e^{-αBh}, γBh)` up to a scalar.
-/

namespace SpinorWY

open Matrix Filter Topology
open scoped ComplexConjugate

/-- Right-hand side of the Landau–Lifshitz–Gilbert equation. -/
noncomputable def llg (γ α : ℝ) (H s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -γ • crossProduct s H - α • crossProduct s (crossProduct s H)

/-- `s` solves the equation with constant field `H` on all of `ℝ`. -/
def IsLLG (γ α : ℝ) (H : Fin 3 → ℝ) (s : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, HasDerivAt s (llg γ α H (s t)) t

theorem cross_zero (a b : Fin 3 → ℝ) : crossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross_apply]

theorem cross_one (a b : Fin 3 → ℝ) : crossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross_apply]

theorem cross_two (a b : Fin 3 → ℝ) : crossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross_apply]

theorem llg_zero (γ α : ℝ) (H s : Fin 3 → ℝ) : llg γ α H s 0 =
    -γ * (s 1 * H 2 - s 2 * H 1)
      + α * (H 0 * (s 0 * s 0 + s 1 * s 1 + s 2 * s 2)
        - (s 0 * H 0 + s 1 * H 1 + s 2 * H 2) * s 0) := by
  simp [llg, cross_apply]; ring

theorem llg_one (γ α : ℝ) (H s : Fin 3 → ℝ) : llg γ α H s 1 =
    -γ * (s 2 * H 0 - s 0 * H 2)
      + α * (H 1 * (s 0 * s 0 + s 1 * s 1 + s 2 * s 2)
        - (s 0 * H 0 + s 1 * H 1 + s 2 * H 2) * s 1) := by
  simp [llg, cross_apply]; ring

theorem llg_two (γ α : ℝ) (H s : Fin 3 → ℝ) : llg γ α H s 2 =
    -γ * (s 0 * H 1 - s 1 * H 0)
      + α * (H 2 * (s 0 * s 0 + s 1 * s 1 + s 2 * s 2)
        - (s 0 * H 0 + s 1 * H 1 + s 2 * H 2) * s 2) := by
  simp [llg, cross_apply]; ring

/-- The field is tangent to spheres. -/
theorem dot_llg (γ α : ℝ) (H s : Fin 3 → ℝ) : s ⬝ᵥ llg γ α H s = 0 := by
  rw [dot_three, llg_zero, llg_one, llg_two]; ring

/-! ### The spinor equation -/

/-- `½ (α - iγ) (H · σ)`, a traceless matrix. -/
noncomputable def gen (γ α : ℝ) (H : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((α - γ * Complex.I) / 2) • pauliVec H

theorem trace_gen (γ α : ℝ) (H : Fin 3 → ℝ) : (gen γ α H).trace = 0 := by
  rw [gen, pauliVec_eq, trace_smul, trace_fin_two]; simp

theorem gen_mulVec_zero (γ α : ℝ) (H : Fin 3 → ℝ) (w : Fin 2 → ℂ) :
    (gen γ α H *ᵥ w) 0
      = (α - γ * Complex.I) / 2 * (H 2 * w 0 + (H 0 - H 1 * Complex.I) * w 1) := by
  rw [gen, pauliVec_eq, smul_mulVec]
  simp [dotProduct, Fin.sum_univ_two]

theorem gen_mulVec_one (γ α : ℝ) (H : Fin 3 → ℝ) (w : Fin 2 → ℂ) :
    (gen γ α H *ᵥ w) 1
      = (α - γ * Complex.I) / 2 * ((H 0 + H 1 * Complex.I) * w 0 - H 2 * w 1) := by
  rw [gen, pauliVec_eq, smul_mulVec]
  simp [dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ => (f τ).re) f'.re t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ => (f τ).im) f'.im t := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_three {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (h₀ : HasDerivAt (fun τ => f τ 0) (f' 0) t) (h₁ : HasDerivAt (fun τ => f τ 1) (f' 1) t)
    (h₂ : HasDerivAt (fun τ => f τ 2) (f' 2) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> assumption

theorem conj_mul_re (z z' : ℂ) : (conj z * z').re = z.re * z'.re + z.im * z'.im := by simp

theorem conj_mul_im (z z' : ℂ) : (conj z * z').im = z.re * z'.im - z.im * z'.re := by
  simp; ring

/-- **Lift.** If `ẇ = ½ (α - iγ) (H · σ) w` at time `t` and `w t ≠ 0`, then `s = hopf w` satisfies the
Landau–Lifshitz–Gilbert equation at time `t`, with the stated signs. The field is arbitrary, and only
its value at time `t` enters. -/
theorem hopf_hasDerivAt {γ α : ℝ} {H : Fin 3 → ℝ} {w : ℝ → Fin 2 → ℂ} {t : ℝ} (hw : w t ≠ 0)
    (h : HasDerivAt w (gen γ α H *ᵥ w t) t) :
    HasDerivAt (fun τ => hopf (w τ)) (llg γ α H (hopf (w t))) t := by
  have h0 := hasDerivAt_pi.1 h 0
  have h1 := hasDerivAt_pi.1 h 1
  rw [gen_mulVec_zero] at h0
  rw [gen_mulVec_one] at h1
  have ha := hasDerivAt_re h0
  have hb := hasDerivAt_im h0
  have hc := hasDerivAt_re h1
  have hd := hasDerivAt_im h1
  have hs := hopf_dot_self hw
  rw [dot_three] at hs
  have hNe := (spinNormSq_pos hw).ne'
  have dN : HasDerivAt (fun τ => spinNormSq (w τ))
      (α * (2 * (conj (w t 0) * w t 1).re * H 0 + 2 * (conj (w t 0) * w t 1).im * H 1
        + (Complex.normSq (w t 0) - Complex.normSq (w t 1)) * H 2)) t := by
    have e := ((ha.fun_mul ha).fun_add (hb.fun_mul hb)).fun_add
      ((hc.fun_mul hc).fun_add (hd.fun_mul hd))
    simp only [spinNormSq, Complex.normSq_apply]
    refine e.congr_deriv ?_
    simp
    ring
  have dX : HasDerivAt (fun τ => 2 * (conj (w τ 0) * w τ 1).re)
      (α * H 0 * spinNormSq (w t) - γ * (2 * (conj (w t 0) * w t 1).im * H 2
        - (Complex.normSq (w t 0) - Complex.normSq (w t 1)) * H 1)) t := by
    have e := ((ha.fun_mul hc).fun_add (hb.fun_mul hd)).const_mul 2
    simp only [conj_mul_re, spinNormSq, Complex.normSq_apply]
    refine e.congr_deriv ?_
    simp
    ring
  have dY : HasDerivAt (fun τ => 2 * (conj (w τ 0) * w τ 1).im)
      (α * H 1 * spinNormSq (w t) - γ * ((Complex.normSq (w t 0) - Complex.normSq (w t 1)) * H 0
        - 2 * (conj (w t 0) * w t 1).re * H 2)) t := by
    have e := ((ha.fun_mul hd).fun_sub (hb.fun_mul hc)).const_mul 2
    simp only [conj_mul_im, spinNormSq, Complex.normSq_apply]
    refine e.congr_deriv ?_
    simp
    ring
  have dZ : HasDerivAt (fun τ => Complex.normSq (w τ 0) - Complex.normSq (w τ 1))
      (α * H 2 * spinNormSq (w t) - γ * (2 * (conj (w t 0) * w t 1).re * H 1
        - 2 * (conj (w t 0) * w t 1).im * H 0)) t := by
    have e := ((ha.fun_mul ha).fun_add (hb.fun_mul hb)).fun_sub
      ((hc.fun_mul hc).fun_add (hd.fun_mul hd))
    simp only [spinNormSq, Complex.normSq_apply]
    refine e.congr_deriv ?_
    simp
    ring
  apply hasDerivAt_three
  · simp only [hopf_zero_apply]
    refine (dX.fun_div dN hNe).congr_deriv ?_
    rw [llg_zero, hs, hopf_zero_apply, hopf_one_apply, hopf_two_apply]
    field_simp
    ring
  · simp only [hopf_one_apply]
    refine (dY.fun_div dN hNe).congr_deriv ?_
    rw [llg_one, hs, hopf_zero_apply, hopf_one_apply, hopf_two_apply]
    field_simp
    ring
  · simp only [hopf_two_apply]
    refine (dZ.fun_div dN hNe).congr_deriv ?_
    rw [llg_two, hs, hopf_zero_apply, hopf_one_apply, hopf_two_apply]
    field_simp
    ring

/-! ### Constant field along the third axis -/

/-- The matrix `diag(e^{½(α-iγ)Bt}, e^{-½(α-iγ)Bt}) ∈ SL(2, ℂ)`. -/
noncomputable def flowSL (γ α B t : ℝ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp (1 / 2 * (α - γ * Complex.I) * B * t), 0;
      0, Complex.exp (-(1 / 2 * (α - γ * Complex.I) * B * t))], by
    rw [det_fin_two_of, ← Complex.exp_add]; simp⟩

/-- The matrix is the exponential of `t` times the traceless generator `½ (α - iγ) B σ₃`. -/
theorem flowSL_eq_exp (γ α B t : ℝ) :
    (flowSL γ α B t : Matrix (Fin 2) (Fin 2) ℂ)
      = NormedSpace.exp ((t : ℂ) • gen γ α ![0, 0, B]) := by
  have h : (t : ℂ) • gen γ α ![0, 0, B] = diagonal ![1 / 2 * (α - γ * Complex.I) * B * t,
      -(1 / 2 * (α - γ * Complex.I) * B * t)] := by
    rw [gen, pauliVec_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flowSL, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- `w(t) = (e^{½(α-iγ)Bt} w₁, e^{-½(α-iγ)Bt} w₂)`. -/
noncomputable def flow (γ α B t : ℝ) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (1 / 2 * (α - γ * Complex.I) * B * t) * w 0,
    Complex.exp (-(1 / 2 * (α - γ * Complex.I) * B * t)) * w 1]

theorem flowSL_mulVec (γ α B t : ℝ) (w : Fin 2 → ℂ) :
    (flowSL γ α B t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = flow γ α B t w := by
  ext i
  fin_cases i <;> simp [flowSL, flow, mulVec, dotProduct, Fin.sum_univ_two]

/-- One-parameter subgroup of `SL(2, ℂ)`. -/
theorem flowSL_add (γ α B s t : ℝ) :
    flowSL γ α B (s + t) = flowSL γ α B s * flowSL γ α B t := by
  apply Subtype.ext
  change _ = (flowSL γ α B s).1 * (flowSL γ α B t).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flowSL, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

theorem flow_zero (γ α B : ℝ) (w : Fin 2 → ℂ) : flow γ α B 0 w = w := by
  ext i; fin_cases i <;> simp [flow]

theorem flow_ne_zero (γ α B t : ℝ) {w : Fin 2 → ℂ} (hw : w ≠ 0) : flow γ α B t w ≠ 0 := by
  intro h
  apply hw
  ext i
  fin_cases i
  · simpa [flow] using congrFun h 0
  · simpa [flow] using congrFun h 1

/-- The flow solves `ẇ = ½ (α - iγ) B σ₃ w`. -/
theorem flow_hasDerivAt (γ α B t : ℝ) (w : Fin 2 → ℂ) :
    HasDerivAt (fun τ => flow γ α B τ w) (gen γ α ![0, 0, B] *ᵥ flow γ α B t w) t := by
  set c : ℂ := 1 / 2 * (α - γ * Complex.I) * B with hc
  have hl : HasDerivAt (fun τ : ℝ => c * (τ : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun τ : ℝ => Complex.exp (c * τ) * w 0)
      ((gen γ α ![0, 0, B] *ᵥ flow γ α B t w) 0) t
    convert hl.cexp.mul_const (w 0) using 1
    rw [gen_mulVec_zero]
    simp [flow]
    rw [hc]; ring_nf
  · change HasDerivAt (fun τ : ℝ => Complex.exp (-(c * τ)) * w 1)
      ((gen γ α ![0, 0, B] *ᵥ flow γ α B t w) 1) t
    convert hl.neg.cexp.mul_const (w 1) using 1
    rw [gen_mulVec_one]
    simp [flow]
    rw [hc]; ring_nf

/-- **Exact LLG flow, field `(0, 0, B)`.** For every `w ≠ 0` the curve `s(t) = hopf (w(t))` satisfies
`ṡ = -γ (s × H₀) - α (s × (s × H₀))` at every `t ∈ ℝ`, for all real `α, γ, B`. -/
theorem llg_flow (γ α B : ℝ) {w : Fin 2 → ℂ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ => hopf (flow γ α B τ w))
      (-γ • crossProduct (hopf (flow γ α B t w)) ![0, 0, B]
        - α • crossProduct (hopf (flow γ α B t w))
          (crossProduct (hopf (flow γ α B t w)) ![0, 0, B])) t :=
  hopf_hasDerivAt (flow_ne_zero γ α B t hw) (flow_hasDerivAt γ α B t w)

/-! ### One step is a rank-one factor -/

/-- `w(t + h) = e^{½(α-iγ)Bh} H(e₂; e^{-αBh}, γBh) w(t)`, for all real parameters. -/
theorem flow_step (γ α B t h : ℝ) (w : Fin 2 → ℂ) :
    flow γ α B (t + h) w = Complex.exp (1 / 2 * (α - γ * Complex.I) * B * h) •
      (factor e₂ (Real.exp (-(α * B * h))) (γ * B * h) *ᵥ flow γ α B t w) := by
  rw [factor_e₂_mulVec]
  ext i
  fin_cases i
  · simp only [flow, Fin.zero_eta, cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · simp only [flow, Fin.mk_one, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul, polar]
    rw [Complex.ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    ring_nf

/-- The scalar cancels under the Hopf map. -/
theorem hopf_flow_step (γ α B t h : ℝ) (w : Fin 2 → ℂ) :
    hopf (flow γ α B (t + h) w)
      = hopf (factor e₂ (Real.exp (-(α * B * h))) (γ * B * h) *ᵥ flow γ α B t w) := by
  rw [flow_step, hopf_smul (Complex.exp_ne_zero _)]

/-! ### Conservation of the norm and uniqueness -/

theorem hasDerivAt_dot {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ => f τ ⬝ᵥ g τ) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  convert (((hf' 0).mul (hg' 0)).add ((hf' 1).mul (hg' 1))).add ((hf' 2).mul (hg' 2)) using 1
  · funext τ; rw [dot_three]; rfl
  · rw [dot_three, dot_three]; ring

/-- `‖s(t)‖²` is constant along every solution. -/
theorem IsLLG.normSq_eq {γ α : ℝ} {H : Fin 3 → ℝ} {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α H s)
    (t₀ t : ℝ) : s t ⬝ᵥ s t = s t₀ ⬝ᵥ s t₀ := by
  have hd : ∀ τ, HasDerivAt (fun τ => s τ ⬝ᵥ s τ) 0 τ := by
    intro τ
    have e := hasDerivAt_dot (h τ) (h τ)
    rwa [dotProduct_comm (llg γ α H (s τ)), dot_llg, add_zero] at e
  exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t t₀

theorem contDiff_llg (γ α : ℝ) (H : Fin 3 → ℝ) : ContDiff ℝ 1 (llg γ α H) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 fun s => llg γ α H s 0
    simp only [llg_zero]; fun_prop
  · change ContDiff ℝ 1 fun s => llg γ α H s 1
    simp only [llg_one]; fun_prop
  · change ContDiff ℝ 1 fun s => llg γ α H s 2
    simp only [llg_two]; fun_prop

/-- **Uniqueness.** Two solutions that agree at one time agree at all times. -/
theorem IsLLG.unique {γ α : ℝ} {H : Fin 3 → ℝ} {s u : ℝ → Fin 3 → ℝ} (hs : IsLLG γ α H s)
    (hu : IsLLG γ α H u) {t₀ : ℝ} (h : s t₀ = u t₀) : s = u := by
  set M := s t₀ ⬝ᵥ s t₀ + 1 with hM
  have hbound : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = s t₀ ⬝ᵥ s t₀ → x ∈ Metric.closedBall 0 M := by
    intro x hx
    have h3 := dot_three x x
    rw [hx] at h3
    have hM0 : 0 ≤ M := by
      rw [hM, h3]; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM0]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2),
        mul_self_nonneg (x 0 - 1), mul_self_nonneg (x 1 - 1), mul_self_nonneg (x 2 - 1),
        mul_self_nonneg (x 0 + 1), mul_self_nonneg (x 1 + 1), mul_self_nonneg (x 2 + 1)]
  obtain ⟨K, hK⟩ := (contDiff_llg γ α H).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Fin 3 → ℝ) M) (isCompact_closedBall 0 M)
  exact ODE_solution_unique_univ (v := fun _ => llg γ α H) (s := fun _ => Metric.closedBall 0 M)
    (t₀ := t₀) (fun _ => hK) (fun t => ⟨hs t, hbound _ (hs.normSq_eq t₀ t)⟩)
    (fun t => ⟨hu t, hbound _ (by rw [hu.normSq_eq t₀ t, h])⟩) h

theorem IsLLG.shift {γ α : ℝ} {H : Fin 3 → ℝ} {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α H s) (t : ℝ) :
    IsLLG γ α H fun τ => s (t + τ) := by
  intro τ
  exact (h (t + τ)).comp_const_add t τ

/-- **The step is the exact flow.** Let `s` be any solution with field `(0, 0, B)` on the unit sphere,
and let `w` lie over `s(t)`. Then `s(t + h) = hopf (H(e₂; e^{-αBh}, γBh) w)` for every real `h`: there is
no discretisation error and no restriction on the step. -/
theorem IsLLG.step_exact {γ α B : ℝ} {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α ![0, 0, B] s) (t τ : ℝ)
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwt : hopf w = s t) :
    s (t + τ) = hopf (factor e₂ (Real.exp (-(α * B * τ))) (γ * B * τ) *ᵥ w) := by
  have hv : IsLLG γ α ![0, 0, B] fun τ => hopf (flow γ α B τ w) := fun τ => llg_flow γ α B hw τ
  have e := (h.shift t).unique hv (t₀ := 0) (by simp only [add_zero, flow_zero, hwt])
  rw [congrFun e τ]
  have := hopf_flow_step γ α B 0 τ w
  rwa [zero_add, flow_zero] at this

/-- The same statement on the sphere. -/
theorem IsLLG.step_exact_sphere {γ α B : ℝ} {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α ![0, 0, B] s)
    (t τ : ℝ) (hs : s t ⬝ᵥ s t = 1) :
    s (t + τ) = sphereMap (Real.exp (-(α * B * τ))) (γ * B * τ) (s t) := by
  obtain ⟨w, hw, hwt⟩ := hopf_surjective hs
  rw [h.step_exact t τ hw hwt, hopf_factor hw (Real.exp_pos _), hwt]

/-- `m` steps of length `τ` land exactly on `s(t + mτ)`: no accumulation of error. -/
theorem IsLLG.iterate_exact {γ α B : ℝ} {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α ![0, 0, B] s)
    (t τ : ℝ) (hs : s t ⬝ᵥ s t = 1) (m : ℕ) :
    (sphereMap (Real.exp (-(α * B * τ))) (γ * B * τ))^[m] (s t) = s (t + m * τ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
      ← h.step_exact_sphere (t + m * τ) τ (by rw [h.normSq_eq t, hs])]
    congr 1
    push_cast
    ring

end SpinorWY
