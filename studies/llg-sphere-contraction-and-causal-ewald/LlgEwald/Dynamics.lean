import LlgEwald.Sphere

/-!
# Family 1b: continuous-time LLG trajectories and the linearisation at the aligned pole

The field is written `H = η n` with `n · n = 1`, so `η = ‖H‖` and `n = H/‖H‖` when `H ≠ 0`.
-/

namespace LlgEwald

open Matrix

theorem hasDerivAt_dot {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hasDerivAt_pi.1 hf i).mul (hasDerivAt_pi.1 hg i)
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  exact h

/-- **Theorem 1.1**: `‖s(t)‖²` is constant along every LLG trajectory, for an arbitrary (possibly
time- or state-dependent) field `H(t)`; no projection is needed. -/
theorem llg_trajectory_normSq {γ α : ℝ} {s H : ℝ → Fin 3 → ℝ}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (H t)) t) (t : ℝ) : s t ⬝ᵥ s t = s 0 ⬝ᵥ s 0 := by
  have hd : ∀ t, HasDerivAt (fun t => s t ⬝ᵥ s t) 0 t := fun t => by
    have h := hasDerivAt_dot (hs t) (hs t)
    rwa [dotProduct_comm (llg _ _ _ _), llg_orthogonal, add_zero] at h
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- A trajectory that starts on the unit sphere stays on it. -/
theorem llg_trajectory_mem_sphere {γ α : ℝ} {s H : ℝ → Fin 3 → ℝ}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (H t)) t)
    (h0 : ‖(WithLp.toLp 2 (s 0) : EuclideanSpace ℝ (Fin 3))‖ = 1) (t : ℝ) :
    ‖(WithLp.toLp 2 (s t) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [← h0]
  exact (norm_toLp_eq_iff _ _).2 (llg_trajectory_normSq hs t)

/-- The Zeeman energy `-H · s` has derivative exactly `-α ‖s × H‖²` for a constant field. -/
theorem llg_energy_hasDerivAt {γ α : ℝ} {s : ℝ → Fin 3 → ℝ} {H : Fin 3 → ℝ} {t : ℝ}
    (hs : HasDerivAt s (llg γ α (s t) H) t) :
    HasDerivAt (fun t => (-H) ⬝ᵥ s t) (-α * ((s t ⨯₃ H) ⬝ᵥ (s t ⨯₃ H))) t := by
  have h := hasDerivAt_dot (hasDerivAt_const t (-H)) hs
  rwa [zero_dotProduct, zero_add, llg_energy_identity] at h

/-- The Zeeman energy is non-increasing along trajectories when `α ≥ 0`. -/
theorem llg_energy_antitone {γ α : ℝ} (hα : 0 ≤ α) {s : ℝ → Fin 3 → ℝ} {H : Fin 3 → ℝ}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) H) t) : Antitone fun t => (-H) ⬝ᵥ s t := by
  refine antitone_of_hasDerivAt_nonpos (fun t => llg_energy_hasDerivAt (hs t)) fun t => ?_
  have := mul_nonneg hα (dot_self_nonneg (s t ⨯₃ H))
  simp only [Pi.zero_apply]
  linarith

/-! ### Linearisation at the pole `n` -/

section Lin

variable {R : Type*} [CommRing R]

/-- The linearised field at `s⋆ = n` for `H = η n`: `L δ = -γη (δ × n) - αη n × (δ × n)`. -/
def llgLin (γ α η : R) (n δ : Fin 3 → R) : Fin 3 → R :=
  -((γ * η) • (δ ⨯₃ n)) - (α * η) • (n ⨯₃ (δ ⨯₃ n))

/-- Exact expansion at the pole: linear part `L δ` plus an explicit quadratic remainder. -/
theorem llg_expansion (γ α η : R) (n δ : Fin 3 → R) :
    llg γ α (n + δ) (η • n) = llgLin γ α η n δ - (α * η) • (δ ⨯₃ (δ ⨯₃ n)) := by
  apply ext3 <;> simp only [llg, llgLin, cross_zero_apply, cross_one_apply, cross_two_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- On tangent vectors, `L δ = -αη δ + γη (n × δ)`: contraction at rate `αη` plus precession. -/
theorem llgLin_tangent (γ α η : R) {n δ : Fin 3 → R} (hn : n ⬝ᵥ n = 1) (hδ : n ⬝ᵥ δ = 0) :
    llgLin γ α η n δ = -((α * η) • δ) + (γ * η) • (n ⨯₃ δ) := by
  rw [vec3_dotProduct] at hn hδ
  apply ext3 <;> simp only [llgLin, cross_zero_apply, cross_one_apply, cross_two_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (-(α * η * δ 0)) * hn + (α * η * n 0) * hδ
  · linear_combination (-(α * η * δ 1)) * hn + (α * η * n 1) * hδ
  · linear_combination (-(α * η * δ 2)) * hn + (α * η * n 2) * hδ

/-- `L` maps into the tangent plane. -/
theorem llgLin_dot_pole (γ α η : R) (n δ : Fin 3 → R) : n ⬝ᵥ llgLin γ α η n δ = 0 := by
  simp only [llgLin, vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact rate**: `δ · L δ = -αη ‖δ‖²` for tangent `δ`. -/
theorem llgLin_rate (γ α η : R) {n δ : Fin 3 → R} (hn : n ⬝ᵥ n = 1) (hδ : n ⬝ᵥ δ = 0) :
    δ ⬝ᵥ llgLin γ α η n δ = -(α * η) * (δ ⬝ᵥ δ) := by
  rw [llgLin_tangent γ α η hn hδ]
  simp only [vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For tangent `v`, `‖x v + y (n × v)‖² = (x² + y²) ‖v‖²`: the tangent plane is `ℂ`. -/
theorem tangent_complex_normSq (x y : R) {n v : Fin 3 → R} (hn : n ⬝ᵥ n = 1)
    (hv : n ⬝ᵥ v = 0) :
    (x • v + y • (n ⨯₃ v)) ⬝ᵥ (x • v + y • (n ⨯₃ v)) = (x ^ 2 + y ^ 2) * (v ⬝ᵥ v) := by
  have h1 : (x • v + y • (n ⨯₃ v)) ⬝ᵥ (x • v + y • (n ⨯₃ v)) =
      x ^ 2 * (v ⬝ᵥ v) + y ^ 2 * ((n ⬝ᵥ n) * (v ⬝ᵥ v) - (n ⬝ᵥ v) ^ 2) := by
    simp only [vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, hn, hv]
  ring

end Lin

/-- The directional derivative of the LLG field at the pole is `L δ`. -/
theorem llg_hasDerivAt_pole (γ α η : ℝ) (n δ : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ => llg γ α (n + ε • δ) (η • n)) (llgLin γ α η n δ) 0 := by
  have h1 : (fun ε : ℝ => llg γ α (n + ε • δ) (η • n)) =
      fun ε => ε • llgLin γ α η n δ - ε ^ 2 • ((α * η) • (δ ⨯₃ (δ ⨯₃ n))) := by
    funext ε
    rw [llg_expansion]
    apply ext3 <;> simp only [llgLin, cross_zero_apply, cross_one_apply, cross_two_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [h1]
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (llgLin γ α η n δ)).sub
    (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const ((α * η) • (δ ⨯₃ (δ ⨯₃ n))))
  exact h2.congr_deriv (by simp)

/-- **Theorem 1.4 (continuous)**: every solution of the linearised flow that starts tangent stays
tangent and satisfies `‖δ(t)‖² = e^{-2αηt} ‖δ(0)‖²` with equality. -/
theorem llgLin_flow_normSq {γ α η : ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {δ : ℝ → Fin 3 → ℝ}
    (hδ : ∀ t, HasDerivAt δ (llgLin γ α η n (δ t)) t) (h0 : n ⬝ᵥ δ 0 = 0) (t : ℝ) :
    n ⬝ᵥ δ t = 0 ∧ δ t ⬝ᵥ δ t = Real.exp (-(2 * (α * η) * t)) * (δ 0 ⬝ᵥ δ 0) := by
  have htan : ∀ t, n ⬝ᵥ δ t = 0 := fun t => by
    have hd : ∀ t, HasDerivAt (fun t => n ⬝ᵥ δ t) 0 t := fun t => by
      have h := hasDerivAt_dot (hasDerivAt_const t n) (hδ t)
      rwa [zero_dotProduct, zero_add, llgLin_dot_pole] at h
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0,
      h0]
  refine ⟨htan t, ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (2 * (α * η) * t) * (δ t ⬝ᵥ δ t)) 0 t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * (α * η) * t))
        (Real.exp (2 * (α * η) * t) * (2 * (α * η))) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * (α * η))).exp
    have h2 := h1.mul (hasDerivAt_dot (hδ t) (hδ t))
    rw [dotProduct_comm (llgLin _ _ _ _ _), llgLin_rate γ α η hn (htan t)] at h2
    exact h2.congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Real.exp_add]
  simp

/-- Norm form of the exact rate: `‖δ(t)‖ = e^{-αηt} ‖δ(0)‖`. -/
theorem llgLin_flow_norm {γ α η : ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {δ : ℝ → Fin 3 → ℝ}
    (hδ : ∀ t, HasDerivAt δ (llgLin γ α η n (δ t)) t) (h0 : n ⬝ᵥ δ 0 = 0) (t : ℝ) :
    ‖(WithLp.toLp 2 (δ t) : EuclideanSpace ℝ (Fin 3))‖ =
      Real.exp (-(α * η * t)) * ‖(WithLp.toLp 2 (δ 0) : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_toLp_sq, norm_toLp_sq,
    (llgLin_flow_normSq hn hδ h0 t).2, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The linearised flow exists: `e^{-αηt} (cos(γηt) δ₀ + sin(γηt) n × δ₀)` solves it. -/
theorem llgLin_flow_exists (γ α η : ℝ) {n δ₀ : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hδ : n ⬝ᵥ δ₀ = 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(α * η * t)) •
        (Real.cos (γ * η * t) • δ₀ + Real.sin (γ * η * t) • (n ⨯₃ δ₀)))
      (llgLin γ α η n (Real.exp (-(α * η * t)) •
        (Real.cos (γ * η * t) • δ₀ + Real.sin (γ * η * t) • (n ⨯₃ δ₀)))) t := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(α * η * t)))
      (Real.exp (-(α * η * t)) * (-(α * η))) t := by
    simpa using ((hasDerivAt_id t).const_mul (α * η)).neg.exp
  have hc : HasDerivAt (fun t : ℝ => Real.cos (γ * η * t))
      (-Real.sin (γ * η * t) * (γ * η)) t := by
    simpa using ((hasDerivAt_id t).const_mul (γ * η)).cos
  have hs : HasDerivAt (fun t : ℝ => Real.sin (γ * η * t))
      (Real.cos (γ * η * t) * (γ * η)) t := by
    simpa using ((hasDerivAt_id t).const_mul (γ * η)).sin
  have h := he.smul ((hc.smul_const δ₀).add (hs.smul_const (n ⨯₃ δ₀)))
  refine h.congr_deriv ?_
  have htan : n ⬝ᵥ (Real.exp (-(α * η * t)) •
      (Real.cos (γ * η * t) • δ₀ + Real.sin (γ * η * t) • (n ⨯₃ δ₀))) = 0 := by
    rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, hδ, dot_self_cross]
    simp
  rw [llgLin_tangent γ α η hn htan]
  rw [vec3_dotProduct] at hn hδ
  simp only [Pi.add_apply]
  generalize Real.exp (-(α * η * t)) = e
  generalize Real.cos (γ * η * t) = c
  generalize Real.sin (γ * η * t) = σ
  apply ext3 <;> simp only [cross_zero_apply, cross_one_apply, cross_two_apply, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (γ * η * e * σ * δ₀ 0) * hn - (γ * η * e * σ * n 0) * hδ
  · linear_combination (γ * η * e * σ * δ₀ 1) * hn - (γ * η * e * σ * n 1) * hδ
  · linear_combination (γ * η * e * σ * δ₀ 2) * hn - (γ * η * e * σ * n 2) * hδ

/-! ### Two reference discretisations of the linearised flow -/

section Discrete

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Explicit Euler on tangent perturbations: `‖δ + hLδ‖² = ((1-hαη)² + (hγη)²) ‖δ‖²`. -/
theorem euler_lin_normSq (γ α η h : K) {n δ : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hδ : n ⬝ᵥ δ = 0) :
    (δ + h • llgLin γ α η n δ) ⬝ᵥ (δ + h • llgLin γ α η n δ) =
      ((1 - h * α * η) ^ 2 + (h * γ * η) ^ 2) * (δ ⬝ᵥ δ) := by
  rw [← tangent_complex_normSq (1 - h * α * η) (h * γ * η) hn hδ, llgLin_tangent γ α η hn hδ]
  congr 1 <;>
  · apply ext3 <;> simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Explicit Euler contracts iff `h η (α² + γ²) < 2 α`: the window shrinks with `γ`. -/
theorem euler_lin_lt_one_iff {γ α η h : K} (hη : 0 < η) (hh : 0 < h) :
    (1 - h * α * η) ^ 2 + (h * γ * η) ^ 2 < 1 ↔ h * η * (α ^ 2 + γ ^ 2) < 2 * α := by
  have h1 : (1 - h * α * η) ^ 2 + (h * γ * η) ^ 2 - 1 =
      (h * η) * (h * η * (α ^ 2 + γ ^ 2) - 2 * α) := by ring
  rw [← sub_neg, h1, ← sub_neg (b := 2 * α)]
  have hp := mul_pos hh hη
  refine ⟨fun H => ?_, fun H => mul_neg_of_pos_of_neg hp H⟩
  by_contra hc
  exact absurd (mul_nonneg hp.le (not_lt.1 hc)) (not_le.2 H)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Implicit midpoint on tangent perturbations, cross-multiplied exact factor. -/
theorem midpoint_lin_normSq (γ α η h : K) {n δ δ' : Fin 3 → K} (hn : n ⬝ᵥ n = 1)
    (hδ : n ⬝ᵥ δ = 0) (hstep : δ' = δ + (h / 2) • llgLin γ α η n (δ + δ')) :
    ((1 + h * α * η / 2) ^ 2 + (h * γ * η / 2) ^ 2) * (δ' ⬝ᵥ δ') =
      ((1 - h * α * η / 2) ^ 2 + (h * γ * η / 2) ^ 2) * (δ ⬝ᵥ δ) := by
  have hδ' : n ⬝ᵥ δ' = 0 := by
    rw [hstep, dotProduct_add, dotProduct_smul, llgLin_dot_pole, hδ, smul_zero, add_zero]
  have hsum : n ⬝ᵥ (δ + δ') = 0 := by rw [dotProduct_add, hδ, hδ', add_zero]
  rw [llgLin_tangent γ α η hn hsum] at hstep
  have key : (1 + h * α * η / 2) • δ' + (-(h * γ * η / 2)) • (n ⨯₃ δ') =
      (1 - h * α * η / 2) • δ + (h * γ * η / 2) • (n ⨯₃ δ) := by
    have e0 := congrFun hstep 0
    have e1 := congrFun hstep 1
    have e2 := congrFun hstep 2
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cross_zero_apply,
      cross_one_apply, cross_two_apply] at e0 e1 e2
    apply ext3 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_zero_apply,
      cross_one_apply, cross_two_apply]
    · linear_combination e0
    · linear_combination e1
    · linear_combination e2
  rw [← tangent_complex_normSq (1 - h * α * η / 2) (h * γ * η / 2) hn hδ, ← key,
    tangent_complex_normSq _ _ hn hδ', neg_sq]

/-- Implicit midpoint contracts for *every* `h > 0`. -/
theorem midpoint_lin_factor_lt_one {γ α η h : K} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h) :
    ((1 - h * α * η / 2) ^ 2 + (h * γ * η / 2) ^ 2) /
      ((1 + h * α * η / 2) ^ 2 + (h * γ * η / 2) ^ 2) < 1 := by
  have hp : 0 < h * α * η := mul_pos (mul_pos hh hα) hη
  have hd : 0 < (1 + h * α * η / 2) ^ 2 + (h * γ * η / 2) ^ 2 := by positivity
  rw [div_lt_one hd]
  nlinarith

end Discrete

end LlgEwald
