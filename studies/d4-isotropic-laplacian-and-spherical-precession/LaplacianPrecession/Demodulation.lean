import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic

/-!
# Discrete carrier demodulation

`demod ω ψ t = e^{i ω t} ψ t` for `ψ : ℤ → ℂ`. The map is a bijection that preserves the pointwise
modulus. Forward differences of `ψ` become the shifted operator `Δ + (1 - e^{iω})` on the envelope;
the central second difference becomes a second difference with weight `cos ω`, a first-order drift with
weight `-i sin ω`, and the constant shift `-4 sin²(ω/2)`.
-/

namespace LaplacianPrecession

open Complex (I)

/-- The phase factor `e^{i ω t}`. -/
noncomputable def phase (ω : ℝ) (t : ℤ) : ℂ := Complex.exp (((ω * t : ℝ) : ℂ) * I)

/-- The demodulated envelope `Ψ t = e^{i ω t} ψ t`. -/
noncomputable def demod (ω : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun t => phase ω t * ψ t

theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

theorem phase_add (ω : ℝ) (s t : ℤ) : phase ω (s + t) = phase ω s * phase ω t := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg_mul (ω : ℝ) (t : ℤ) : phase (-ω) t * phase ω t = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

theorem phase_one (ω : ℝ) : phase ω 1 = Complex.exp ((ω : ℂ) * I) := by simp [phase]

theorem norm_phase (ω : ℝ) (t : ℤ) : ‖phase ω t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (ω : ℝ) (t : ℤ) : phase ω t ≠ 0 := Complex.exp_ne_zero _

/-- **Bijection.** Demodulation at `ω` is a bijection of `ℤ → ℂ`, and its inverse is multiplication by
`e^{-i ω t}`. -/
theorem carrier_demod_bijection (ω : ℝ) :
    Function.Bijective (demod ω) ∧
      ∀ ψ Ψ : ℤ → ℂ, demod ω ψ = Ψ ↔ ψ = fun t : ℤ => Complex.exp (-(((ω * t : ℝ) : ℂ) * I)) * Ψ t := by
  have hinv : ∀ ψ Ψ : ℤ → ℂ, demod ω ψ = Ψ ↔ ψ = demod (-ω) Ψ := by
    intro ψ Ψ
    constructor
    · rintro rfl
      funext t
      rw [demod, demod, ← mul_assoc, phase_neg_mul, one_mul]
    · rintro rfl
      funext t
      rw [demod, demod, ← mul_assoc, mul_comm (phase ω t), phase_neg_mul, one_mul]
  refine ⟨Function.bijective_iff_existsUnique _ |>.2 fun Ψ =>
    ⟨demod (-ω) Ψ, (hinv _ _).2 rfl, fun ψ h => (hinv _ _).1 h⟩, fun ψ Ψ => ?_⟩
  rw [hinv]
  have : demod (-ω) Ψ = fun t : ℤ => Complex.exp (-(((ω * t : ℝ) : ℂ) * I)) * Ψ t := by
    funext t
    rw [demod, phase]
    congr 2
    push_cast
    ring
  rw [this]

/-- **Modulus.** `|Ψ t| = |ψ t|` for every `t`. -/
theorem carrier_demod_norm (ω : ℝ) (ψ : ℤ → ℂ) (t : ℤ) : ‖demod ω ψ t‖ = ‖ψ t‖ := by
  rw [demod, norm_mul, norm_phase, one_mul]

/-- On `ℤ` the carrier frequency is only defined modulo `2π`. -/
theorem demod_add_two_pi (ω : ℝ) : demod (ω + 2 * Real.pi) = demod ω := by
  funext ψ t
  have : phase (ω + 2 * Real.pi) t = phase ω t := by
    rw [phase, phase, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨t, by push_cast; ring⟩
  rw [demod, demod, this]

/-! ### Differences -/

/-- Forward difference. -/
def delta (ψ : ℤ → ℂ) : ℤ → ℂ := fun t => ψ (t + 1) - ψ t

/-- Central second difference. -/
def delta2 (ψ : ℤ → ℂ) : ℤ → ℂ := fun t => ψ (t + 1) - 2 * ψ t + ψ (t - 1)

theorem delta2_eq (ψ : ℤ → ℂ) (t : ℤ) : delta2 ψ t = delta (delta ψ) (t - 1) := by
  simp only [delta, delta2, sub_add_cancel]
  ring

/-- **Gauge law for the forward difference.** -/
theorem carrier_demod_diff (ω : ℝ) (ψ : ℤ → ℂ) (t : ℤ) :
    Complex.exp (((ω * (t + 1) : ℝ) : ℂ) * I) * delta ψ t =
      delta (demod ω ψ) t + (1 - Complex.exp ((ω : ℂ) * I)) * demod ω ψ t := by
  have h : Complex.exp (((ω * (t + 1) : ℝ) : ℂ) * I) = phase ω t * phase ω 1 := by
    rw [← phase_add, phase]; push_cast; rfl
  rw [h, ← phase_one]
  simp only [delta, demod, phase_add]
  ring

/-- The operator that the forward difference induces on envelopes. -/
noncomputable def gaugeDelta (ω : ℝ) (Ψ : ℤ → ℂ) : ℤ → ℂ := fun t => delta Ψ t + (1 - phase ω 1) * Ψ t

/-- **All orders.** `e^{iω(t+m)} (Δᵐ ψ)(t) = ((Δ + (1 - e^{iω}))ᵐ Ψ)(t)`. -/
theorem carrier_demod_diff_iterate (ω : ℝ) (m : ℕ) (ψ : ℤ → ℂ) (t : ℤ) :
    phase ω (t + m) * (delta^[m] ψ) t = ((gaugeDelta ω)^[m] (demod ω ψ)) t := by
  have hsmul : ∀ (m : ℕ) (a : ℂ) (Ψ : ℤ → ℂ),
      (gaugeDelta ω)^[m] (fun t => a * Ψ t) = fun t => a * ((gaugeDelta ω)^[m] Ψ) t := by
    intro m
    induction m with
    | zero => intro a Ψ; rfl
    | succ m ih =>
      intro a Ψ
      have h1 : gaugeDelta ω (fun t => a * Ψ t) = fun t => a * gaugeDelta ω Ψ t := by
        funext t; simp only [gaugeDelta, delta]; ring
      rw [Function.iterate_succ_apply, h1, ih, Function.iterate_succ_apply]
  induction m generalizing ψ with
  | zero => simp [demod]
  | succ m ih =>
    have h1 : gaugeDelta ω (demod ω ψ) = fun t => phase ω 1 * demod ω (delta ψ) t := by
      funext t
      simp only [gaugeDelta, delta, demod, phase_add]
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, hsmul]
    simp only
    rw [← ih]
    push_cast
    rw [show t + ((m : ℤ) + 1) = 1 + (t + m) by ring, phase_add]
    ring

/-- **Second difference and dispersion shift.** On envelopes the central second difference acts as
`cos ω · δ²` plus the drift `-i sin ω (Ψ(t+1) - Ψ(t-1))` plus the constant `-4 sin²(ω/2)`. -/
theorem carrier_demod_second_diff (ω : ℝ) (ψ : ℤ → ℂ) (t : ℤ) :
    phase ω t * delta2 ψ t =
      (Real.cos ω : ℂ) * delta2 (demod ω ψ) t -
        I * (Real.sin ω : ℂ) * (demod ω ψ (t + 1) - demod ω ψ (t - 1)) -
        4 * (Real.sin (ω / 2) : ℂ) ^ 2 * demod ω ψ t := by
  have hp : phase ω 1 = (Real.cos ω : ℂ) + (Real.sin ω : ℂ) * I := by
    rw [phase_one, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hm : phase ω (-1) = (Real.cos ω : ℂ) - (Real.sin ω : ℂ) * I := by
    have : phase ω (-1) = Complex.exp (((-ω : ℝ) : ℂ) * I) := by simp [phase]
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have hs : (Real.sin ω : ℂ) ^ 2 + (Real.cos ω : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ω
  have hh : 4 * (Real.sin (ω / 2) : ℂ) ^ 2 = 2 - 2 * (Real.cos ω : ℂ) := by
    have : 4 * Real.sin (ω / 2) ^ 2 = 2 - 2 * Real.cos ω := by
      have h1 : Real.cos ω = 2 * Real.cos (ω / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      have h2 := Real.sin_sq_add_cos_sq (ω / 2)
      linarith
    exact_mod_cast this
  rw [hh]
  simp only [delta2, demod, sub_eq_add_neg t 1, phase_add, hp, hm]
  linear_combination (-(phase ω t * ψ (t + 1)) - phase ω t * ψ (t + -1)) * hs +
    (phase ω t * (Real.sin ω : ℂ) ^ 2 * (ψ (t + 1) + ψ (t + -1))) * Complex.I_sq

/-- **Pure carriers.** The envelope is constant iff `ψ` is a pure carrier, and then the second
difference multiplies `ψ` by `-4 sin²(ω/2)`. -/
theorem pure_carrier (ω : ℝ) (ψ : ℤ → ℂ) :
    ((∀ t, demod ω ψ t = demod ω ψ 0) ↔ ∀ t, ψ t = phase (-ω) t * ψ 0) ∧
      ((∀ t, demod ω ψ t = demod ω ψ 0) →
        ∀ t, delta2 ψ t = -(4 * (Real.sin (ω / 2) : ℂ) ^ 2) * ψ t) := by
  constructor
  · constructor
    · intro h t
      have := h t
      simp only [demod, phase_zero, one_mul] at this
      rw [← this, ← mul_assoc, phase_neg_mul, one_mul]
    · intro h t
      simp only [demod, phase_zero, one_mul]
      rw [h t, ← mul_assoc, mul_comm (phase ω t), phase_neg_mul, one_mul]
  · intro h t
    have e := carrier_demod_second_diff ω ψ t
    have h2 : delta2 (demod ω ψ) t = 0 := by
      simp only [delta2, h (t + 1), h t, h (t - 1)]; ring
    rw [h2, h (t + 1), h (t - 1)] at e
    refine mul_left_cancel₀ (phase_ne_zero ω t) ?_
    rw [e]
    simp only [demod]
    ring

/-- **Envelope recurrence.** `ψ` satisfies a first-order recurrence with coefficients `a` and source
`f` iff its envelope satisfies the recurrence with coefficients `e^{iω} a` and source
`e^{iω} demod ω f`. -/
theorem envelope_recurrence (ω : ℝ) (a f ψ : ℤ → ℂ) :
    (∀ t, ψ (t + 1) = a t * ψ t + f t) ↔
      ∀ t, demod ω ψ (t + 1) = phase ω 1 * (a t * demod ω ψ t + demod ω f t) := by
  refine forall_congr' fun t => ?_
  have hne := mul_ne_zero (phase_ne_zero ω t) (phase_ne_zero ω 1)
  rw [← mul_right_inj' hne]
  simp only [demod, phase_add]
  constructor <;> intro h <;> rw [h] <;> ring

end LaplacianPrecession
