import LaplacianPrecession.Trajectory
import LaplacianPrecession.Demodulation

/-!
# Precession as a complex carrier

The component of a trajectory transverse to a fixed field, written as the complex number
`s · e₁ + i s · e₂` and sampled at integer times, is a carrier of frequency `γ |H|`. Demodulating at
that frequency leaves a real positive amplitude times a constant phase.
-/

namespace LaplacianPrecession

open Matrix
open Complex (I)

/-- The transverse component `s · e₁ + i s · e₂`, sampled at integer times. -/
noncomputable def transverse (e₁ e₂ : Vec) (s : ℝ → Vec) : ℤ → ℂ :=
  fun t => ((e₁ ⬝ᵥ s t : ℝ) : ℂ) + ((e₂ ⬝ᵥ s t : ℝ) : ℂ) * I

/-- For a trajectory on the unit sphere in the fixed field `η k`, demodulation at `-γ η` leaves the
envelope `(cosh (α η t + c))⁻¹ e^{i φ₀}`. Its phase is constant for every damping `α`; it is constant
altogether when `α = 0`. -/
theorem precession_envelope {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) {γ α η : ℝ} {s : ℝ → Vec}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (η • k)) t) (h1 : s 0 ⬝ᵥ s 0 = 1)
    (hoff : s 0 ⨯₃ k ≠ 0) :
    ∃ c φ₀ : ℝ, ∀ t : ℤ, demod (-(γ * η)) (transverse e₁ e₂ s) t =
      (((Real.cosh (α * η * t + c))⁻¹ : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
  obtain ⟨c, φ₀, h⟩ := llg_azimuth_law F hs h1 hoff
  refine ⟨c, φ₀, fun t => ?_⟩
  have a1 : e₁ ⬝ᵥ s t = (Real.cosh (α * η * t + c))⁻¹ * Real.cos (γ * η * t + φ₀) := by
    rw [h]
    simp only [polar, dotProduct_smul, dotProduct_add, dotProduct_comm e₁ k, F.ke, F.ee, F.ee₂,
      smul_eq_mul]
    ring
  have a2 : e₂ ⬝ᵥ s t = (Real.cosh (α * η * t + c))⁻¹ * Real.sin (γ * η * t + φ₀) := by
    rw [h]
    simp only [polar, dotProduct_smul, dotProduct_add, dotProduct_comm e₂ k, dotProduct_comm e₂ e₁,
      F.ke₂, F.e₂e₂, F.ee₂, smul_eq_mul]
    ring
  have e : transverse e₁ e₂ s t = (((Real.cosh (α * η * t + c))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((γ * η * t + φ₀ : ℝ) : ℂ) * I) := by
    rw [transverse, a1, a2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [demod, e, phase, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end LaplacianPrecession
