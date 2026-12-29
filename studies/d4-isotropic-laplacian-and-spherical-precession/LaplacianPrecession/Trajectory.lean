import LaplacianPrecession.Precession
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Trajectories of the Landau–Lifshitz–Gilbert field

A trajectory in a fixed field `H` is `s : ℝ → ℝ³` with `HasDerivAt s (llg γ α (s t) H) t` for all `t`.

* `|s|` is constant, and `s · H` evolves independently of `γ`.
* For `γ = 0` the trajectory never leaves `span (s 0, H)`; the discrete analogue holds for every scheme
  that combines `s`, `H` and the field, with a proviso for the implicit midpoint rule.
* For `α = 0` the flow is the rotation about `H` with angular velocity `γ |H|`; it preserves the area
  form.
* In a fixed field every trajectory on the unit sphere that starts off the axis is given by an explicit
  formula in which the azimuth is `γ |H| t + φ₀` for every value of `α`.
-/

namespace LaplacianPrecession

open Matrix

/-! ### Calculus helpers -/

theorem hasDerivAt_dot {a b : ℝ → Vec} {a' b' : Vec} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => a t ⬝ᵥ b t) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  have ha := hasDerivAt_pi.1 ha
  have hb := hasDerivAt_pi.1 hb
  simp only [dot3]
  convert (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2)) using 1
  ring

theorem hasDerivAt_const_dot (n : Vec) {b : ℝ → Vec} {b' : Vec} {t : ℝ} (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => n ⬝ᵥ b t) (n ⬝ᵥ b') t := by
  simpa using hasDerivAt_dot (hasDerivAt_const t n) hb

theorem hasDerivAt_cross {a b : ℝ → Vec} {a' b' : Vec} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => a t ⨯₃ b t) (a' ⨯₃ b t + a t ⨯₃ b') t := by
  have ha := hasDerivAt_pi.1 ha
  have hb := hasDerivAt_pi.1 hb
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · change HasDerivAt (fun t => (a t ⨯₃ b t) 0) ((a' ⨯₃ b t + a t ⨯₃ b') 0) t
    simp only [cross0, Pi.add_apply]
    convert ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1)) using 1
    ring
  · change HasDerivAt (fun t => (a t ⨯₃ b t) 1) ((a' ⨯₃ b t + a t ⨯₃ b') 1) t
    simp only [cross1, Pi.add_apply]
    convert ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2)) using 1
    ring
  · change HasDerivAt (fun t => (a t ⨯₃ b t) 2) ((a' ⨯₃ b t + a t ⨯₃ b') 2) t
    simp only [cross2, Pi.add_apply]
    convert ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0)) using 1
    ring

theorem eq_initial_of_deriv_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- The scalar linear equation `f' = a(t) f` has only the solutions `f 0 · exp ∫ a`. -/
theorem linear_ode {f a : ℝ → ℝ} (ha : Continuous a) (hf : ∀ t, HasDerivAt f (a t * f t) t)
    (t : ℝ) : f t = Real.exp (∫ x in (0 : ℝ)..t, a x) * f 0 := by
  have hA : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, a x) (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hg : ∀ t, HasDerivAt (fun t => f t * Real.exp (-∫ x in (0 : ℝ)..t, a x)) 0 t := by
    intro t
    convert (hf t).mul (hA t).neg.exp using 1
    ring
  have h := eq_initial_of_deriv_zero hg t
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h, mul_comm, mul_assoc, ← Real.exp_add]
  simp

theorem linear_ode_zero {f a : ℝ → ℝ} (ha : Continuous a) (hf : ∀ t, HasDerivAt f (a t * f t) t)
    (h0 : f 0 = 0) (t : ℝ) : f t = 0 := by
  rw [linear_ode ha hf t, h0, mul_zero]

/-! ### Conserved length, alignment -/

/-- **Length is conserved** along every trajectory, for any time-dependent field. -/
theorem trajectory_normSq {γ α : ℝ} {s H : ℝ → Vec}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (H t)) t) (t : ℝ) : s t ⬝ᵥ s t = s 0 ⬝ᵥ s 0 := by
  refine eq_initial_of_deriv_zero (f := fun t => s t ⬝ᵥ s t) (fun t => ?_) t
  convert hasDerivAt_dot (hs t) (hs t) using 1
  rw [dotProduct_comm (llg _ _ _ _), llg_field_orthogonal_to_s, add_zero]

theorem norm_toLp_sq (v : Vec) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq, dot3, Fin.sum_univ_three]
  simp only [pow_two]

/-- Conservation of the Euclidean norm. -/
theorem trajectory_norm {γ α : ℝ} {s H : ℝ → Vec}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (H t)) t) (t : ℝ) :
    ‖WithLp.toLp 2 (s t)‖ = ‖WithLp.toLp 2 (s 0)‖ := by
  have h : ‖WithLp.toLp 2 (s t)‖ ^ 2 = ‖WithLp.toLp 2 (s 0)‖ ^ 2 := by
    rw [norm_toLp_sq, norm_toLp_sq, trajectory_normSq hs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- Along a trajectory in a fixed field, `d/dt (H · s) = α |s × H|²`. -/
theorem trajectory_energy {γ α : ℝ} {s : ℝ → Vec} {H : Vec}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) H) t) (t : ℝ) :
    HasDerivAt (fun t => H ⬝ᵥ s t) (α * ((s t ⨯₃ H) ⬝ᵥ (s t ⨯₃ H))) t := by
  rw [← llg_energy_derivative γ α]
  exact hasDerivAt_const_dot H (hs t)

theorem trajectory_continuous {s : ℝ → Vec} {v : ℝ → Vec} (hs : ∀ t, HasDerivAt s (v t) t)
    (H : Vec) : Continuous fun t => s t ⬝ᵥ H := by
  have : Continuous s := continuous_iff_continuousAt.2 fun t => (hs t).continuousAt
  exact this.dotProduct continuous_const

/-- **Precession does not change the alignment history.** Two trajectories in the same fixed field
with the same damping but different `γ`, and with the same initial length and alignment, have the
same `s · H` at every time. -/
theorem alignment_independent_of_precession {γ₁ γ₂ α : ℝ} {s₁ s₂ : ℝ → Vec} {H : Vec}
    (h₁ : ∀ t, HasDerivAt s₁ (llg γ₁ α (s₁ t) H) t)
    (h₂ : ∀ t, HasDerivAt s₂ (llg γ₂ α (s₂ t) H) t)
    (hN : s₁ 0 ⬝ᵥ s₁ 0 = s₂ 0 ⬝ᵥ s₂ 0) (hz : s₁ 0 ⬝ᵥ H = s₂ 0 ⬝ᵥ H) (t : ℝ) :
    s₁ t ⬝ᵥ H = s₂ t ⬝ᵥ H := by
  have hc : Continuous fun t => -(α * (s₁ t ⬝ᵥ H + s₂ t ⬝ᵥ H)) :=
    (continuous_const.mul ((trajectory_continuous h₁ H).add (trajectory_continuous h₂ H))).neg
  have hd : ∀ t, HasDerivAt (fun t => H ⬝ᵥ s₁ t - H ⬝ᵥ s₂ t)
      (-(α * (s₁ t ⬝ᵥ H + s₂ t ⬝ᵥ H)) * (H ⬝ᵥ s₁ t - H ⬝ᵥ s₂ t)) t := by
    intro t
    convert (trajectory_energy h₁ t).sub (trajectory_energy h₂ t) using 1
    rw [cross_normSq, cross_normSq, trajectory_normSq h₁, trajectory_normSq h₂, hN,
      dotProduct_comm H, dotProduct_comm H]
    ring
  have h0 : H ⬝ᵥ s₁ 0 - H ⬝ᵥ s₂ 0 = 0 := by
    rw [dotProduct_comm H, dotProduct_comm H, hz, sub_self]
  have := linear_ode_zero hc hd h0 t
  rw [dotProduct_comm _ H, dotProduct_comm _ H]
  linarith

/-- **Uniqueness.** A trajectory in a fixed field is determined by its initial value. -/
theorem llg_trajectory_unique {γ α : ℝ} {s₁ s₂ : ℝ → Vec} {H : Vec}
    (h₁ : ∀ t, HasDerivAt s₁ (llg γ α (s₁ t) H) t)
    (h₂ : ∀ t, HasDerivAt s₂ (llg γ α (s₂ t) H) t) (h0 : s₁ 0 = s₂ 0) (t : ℝ) :
    s₁ t = s₂ t := by
  have hz : ∀ t, s₁ t ⬝ᵥ H = s₂ t ⬝ᵥ H :=
    alignment_independent_of_precession h₁ h₂ (by rw [h0]) (by rw [h0])
  have hN : ∀ t, s₁ t ⬝ᵥ s₁ t = s₂ t ⬝ᵥ s₂ t := fun t => by
    rw [trajectory_normSq h₁, trajectory_normSq h₂, h0]
  have hc : Continuous fun t => -(2 * α) * (s₂ t ⬝ᵥ H) :=
    continuous_const.mul (trajectory_continuous h₂ H)
  have hd : ∀ t, HasDerivAt (fun t => (s₁ t - s₂ t) ⬝ᵥ (s₁ t - s₂ t))
      (-(2 * α) * (s₂ t ⬝ᵥ H) * ((s₁ t - s₂ t) ⬝ᵥ (s₁ t - s₂ t))) t := by
    intro t
    have hv : llg γ α (s₁ t) H - llg γ α (s₂ t) H =
        -(γ • ((s₁ t - s₂ t) ⨯₃ H)) - (α * (s₂ t ⬝ᵥ H)) • (s₁ t - s₂ t) := by
      rw [llg_eq, llg_eq, hz t, hN t]
      refine vec_ext ?_ ?_ ?_ <;>
        simp only [cross0, cross1, cross2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul] <;> ring
    have hsub := (h₁ t).sub (h₂ t)
    rw [hv] at hsub
    convert hasDerivAt_dot hsub hsub using 1
    simp only [Pi.sub_apply]
    generalize s₂ t ⬝ᵥ H = z
    generalize s₁ t = a
    generalize s₂ t = b
    coords
    ring
  have h := linear_ode_zero hc hd (by rw [h0]; simp) t
  exact sub_eq_zero.1 (dot_self_eq_zero.1 h)

/-! ### No precession: trapping in the meridian plane -/

/-- Trapping for a time-dependent field that stays in the plane `n^⊥`. -/
theorem meridian_trap_of_field_in_plane {α : ℝ} {s H : ℝ → Vec} (hH : Continuous H)
    (hs : ∀ t, HasDerivAt s (llg 0 α (s t) (H t)) t) {n : Vec} (hn : ∀ t, n ⬝ᵥ H t = 0)
    (h0 : n ⬝ᵥ s 0 = 0) (t : ℝ) : n ⬝ᵥ s t = 0 := by
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun t => (hs t).continuousAt
  refine linear_ode_zero (f := fun t => n ⬝ᵥ s t) (a := fun t => -(α * (s t ⬝ᵥ H t)))
    (continuous_const.mul (hsc.dotProduct hH)).neg (fun t => ?_) h0 t
  rw [← zero_precession_normal_rate α (s t) (hn t)]
  exact hasDerivAt_const_dot n (hs t)

/-- A vector annihilated by every `n` orthogonal to `a` and `b` lies in `span {a, b}`. -/
theorem mem_span_pair_of_orthogonal {a b v : Vec}
    (h : ∀ n : Vec, n ⬝ᵥ a = 0 → n ⬝ᵥ b = 0 → n ⬝ᵥ v = 0) : v ∈ Submodule.span ℝ {a, b} := by
  by_contra hv
  obtain ⟨f, hf, hP⟩ := Submodule.exists_le_ker_of_notMem hv
  have hrep : ∀ x : Vec, (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ x = f x := by
    intro x
    rw [f.pi_apply_eq_sum_univ x, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine hf ?_
  rw [← hrep]
  refine h _ ?_ ?_ <;> rw [hrep]
  · exact LinearMap.mem_ker.1 (hP (Submodule.subset_span (by simp)))
  · exact LinearMap.mem_ker.1 (hP (Submodule.subset_span (by simp)))

/-- **Meridian trapping.** Let `s` solve `s' = V_{0,α}(s, H)` in a fixed field. Then for all `t`:

* `(s 0 × H) · s t = 0`;
* `s t ∈ span {s 0, H}` (this is also informative when `s 0 × H = 0`);
* `s t × H` is a positive multiple of `s 0 × H`, so the azimuth about `H` never changes. -/
theorem zero_precession_meridian_trap {α : ℝ} {s : ℝ → Vec} {H : Vec}
    (hs : ∀ t, HasDerivAt s (llg 0 α (s t) H) t) (t : ℝ) :
    (s 0 ⨯₃ H) ⬝ᵥ s t = 0 ∧ s t ∈ Submodule.span ℝ {s 0, H} ∧
      s t ⨯₃ H = Real.exp (∫ x in (0 : ℝ)..t, -(α * (s x ⬝ᵥ H))) • (s 0 ⨯₃ H) := by
  have key : ∀ n : Vec, n ⬝ᵥ s 0 = 0 → n ⬝ᵥ H = 0 → n ⬝ᵥ s t = 0 := fun n h0 hn =>
    meridian_trap_of_field_in_plane continuous_const hs (fun _ => hn) h0 t
  refine ⟨key _ ?_ ?_, mem_span_pair_of_orthogonal key, ?_⟩
  · rw [dotProduct_comm]; exact dot_self_cross _ _
  · rw [dotProduct_comm]; exact dot_cross_self _ _
  · have hc : Continuous fun t => -(α * (s t ⬝ᵥ H)) :=
      (continuous_const.mul (trajectory_continuous hs H)).neg
    have hd : ∀ t, HasDerivAt (fun t => s t ⨯₃ H) (-(α * (s t ⬝ᵥ H)) • (s t ⨯₃ H)) t := by
      intro t
      convert hasDerivAt_cross (hs t) (hasDerivAt_const t H) using 1
      rw [zero_precession_field]
      refine vec_ext ?_ ?_ ?_ <;> coords <;> ring
    funext i
    exact linear_ode (f := fun t => (s t ⨯₃ H) i) hc (fun t => hasDerivAt_pi.1 (hd t) i) t

/-- **Discrete trapping.** Every iteration `s_{k+1} = c_k s_k + d_k V_{0,α_k}(s_k, H_k)`, with
arbitrary coefficients, keeps `n · s_k = 0` as long as the fields satisfy `n · H_k = 0`. This covers
explicit Euler and renormalised Euler steps. -/
theorem zero_precession_meridian_trap_discrete {s H : ℕ → Vec} {c d α : ℕ → ℝ} {n : Vec}
    (hs : ∀ k, s (k + 1) = c k • s k + d k • llg 0 (α k) (s k) (H k))
    (hn : ∀ k, n ⬝ᵥ H k = 0) (h0 : n ⬝ᵥ s 0 = 0) (k : ℕ) : n ⬝ᵥ s k = 0 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hs, dotProduct_add, dotProduct_smul, dotProduct_smul,
      zero_precession_normal_rate _ _ (hn k), ih]
    simp

/-- The same in terms of subspaces: a scheme whose update stays in every subspace containing the
current state, the field and the values of `V` is trapped. Stated for one explicit two-stage
(midpoint) step; more stages work the same way by `zero_precession_field_mem`. -/
theorem zero_precession_explicit_midpoint_mem (α h : ℝ) {s H : Vec} (P : Submodule ℝ Vec)
    (hs : s ∈ P) (hH : H ∈ P) :
    s + h • llg 0 α (s + (h / 2) • llg 0 α s H) H ∈ P :=
  P.add_mem hs (P.smul_mem _ (zero_precession_field_mem α P
    (P.add_mem hs (P.smul_mem _ (zero_precession_field_mem α P hs hH))) hH))

/-- **Implicit midpoint rule.** A step `s' = s + h V_{0,α}(m, H)`, `m = (s + s')/2`, stays in the plane
provided `1 + (h α / 2) (m · H) ≠ 0`. -/
theorem zero_precession_implicit_midpoint {α h : ℝ} {s s' H n : Vec}
    (hs : s' = s + h • llg 0 α ((1 / 2 : ℝ) • (s + s')) H) (hn : n ⬝ᵥ H = 0) (h0 : n ⬝ᵥ s = 0)
    (hreg : 1 + h * α / 2 * (((1 / 2 : ℝ) • (s + s')) ⬝ᵥ H) ≠ 0) : n ⬝ᵥ s' = 0 := by
  have e := congrArg (fun v => n ⬝ᵥ v) hs
  simp only [dotProduct_add, dotProduct_smul, zero_precession_normal_rate α _ hn, h0,
    smul_eq_mul] at e
  have : (1 + h * α / 2 * (((1 / 2 : ℝ) • (s + s')) ⬝ᵥ H)) * (n ⬝ᵥ s') = 0 := by
    linear_combination e
  exact (mul_eq_zero.1 this).resolve_left hreg

/-- **The proviso is needed.** With `α = 1`, `h = 4`, `H = e₃`, the implicit midpoint equation has the
solution `-e₃ ↦ e₁`: it leaves the axis `span (s, H)`, although both points are on the unit sphere. -/
theorem implicit_midpoint_can_escape :
    ∃ s s' H n : Vec, s ⬝ᵥ s = 1 ∧ s' ⬝ᵥ s' = 1 ∧
      s' = s + (4 : ℝ) • llg 0 1 ((1 / 2 : ℝ) • (s + s')) H ∧
      n ⬝ᵥ H = 0 ∧ n ⬝ᵥ s = 0 ∧ n ⬝ᵥ s' ≠ 0 := by
  refine ⟨![0, 0, -1], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · refine vec_ext ?_ ?_ ?_ <;> coords <;> simp <;> norm_num
  · simp
  · simp
  · simp

/-- **The field must be fixed.** With a time-dependent field `γ = 0` traps nothing: every
differentiable curve on the unit sphere is a trajectory of `V_{0,1}` for the field `H(t) = s'(t)`. -/
theorem zero_precession_moving_field {s s' : ℝ → Vec} (hs : ∀ t, HasDerivAt s (s' t) t)
    (h1 : ∀ t, s t ⬝ᵥ s t = 1) (t : ℝ) : HasDerivAt s (llg 0 1 (s t) (s' t)) t := by
  have hz : s t ⬝ᵥ s' t = 0 := by
    have a := hasDerivAt_dot (hs t) (hs t)
    have b : HasDerivAt (fun t => s t ⬝ᵥ s t) 0 t := by
      simp only [h1]; exact hasDerivAt_const t 1
    have := a.unique b
    rw [dotProduct_comm (s' t)] at this
    linarith
  rw [zero_precession_field, h1, hz]
  simpa using hs t

/-! ### Pure precession -/

/-- **Area form.** If `s`, `u`, `v` are all transported by the precession `w' = -γ (w × H(t))`, then
`s · (u × v)` is constant. The field may depend on time, and `u`, `v` need not be tangent. -/
theorem precession_preserves_symplectic_area {γ : ℝ} {s u v H : ℝ → Vec}
    (hs : ∀ t, HasDerivAt s (-(γ • (s t ⨯₃ H t))) t)
    (hu : ∀ t, HasDerivAt u (-(γ • (u t ⨯₃ H t))) t)
    (hv : ∀ t, HasDerivAt v (-(γ • (v t ⨯₃ H t))) t) :
    (∀ t, HasDerivAt (fun t => s t ⬝ᵥ (u t ⨯₃ v t)) 0 t) ∧
      ∀ t, s t ⬝ᵥ (u t ⨯₃ v t) = s 0 ⬝ᵥ (u 0 ⨯₃ v 0) := by
  have h : ∀ t, HasDerivAt (fun t => s t ⬝ᵥ (u t ⨯₃ v t)) 0 t := by
    intro t
    convert hasDerivAt_dot (hs t) (hasDerivAt_cross (hu t) (hv t)) using 1
    have := precession_triple_product γ (s t) (H t) (u t) (v t)
    rw [llg_zero_damping, llg_zero_damping, llg_zero_damping] at this
    rw [dotProduct_add, ← add_assoc, this]
  exact ⟨h, eq_initial_of_deriv_zero h⟩

/-- The angular speed `|H|`. -/
noncomputable def speed (H : Vec) : ℝ := Real.sqrt (H ⬝ᵥ H)

theorem speed_sq (H : Vec) : speed H ^ 2 = H ⬝ᵥ H := Real.sq_sqrt (dot_self_nonneg H)

/-- Rodrigues' formula: rotation of `s₀` about the unit vector `k` by the angle `θ`. -/
noncomputable def rodrigues (k : Vec) (θ : ℝ) (s₀ : Vec) : Vec :=
  Real.cos θ • s₀ + Real.sin θ • (k ⨯₃ s₀) + ((1 - Real.cos θ) * (k ⬝ᵥ s₀)) • k

/-- The candidate solution of `s' = -γ (s × H)`: rotation about `H/|H|` by the angle `γ |H| t`. -/
noncomputable def precess (γ : ℝ) (H s₀ : Vec) (t : ℝ) : Vec :=
  rodrigues ((speed H)⁻¹ • H) (γ * speed H * t) s₀

theorem precess_zero (γ : ℝ) (H s₀ : Vec) : precess γ H s₀ 0 = s₀ := by
  simp [precess, rodrigues]

theorem rodrigues_hasDerivAt {k : Vec} (hk : k ⬝ᵥ k = 1) (ω : ℝ) (s₀ : Vec) (t : ℝ) :
    HasDerivAt (fun t => rodrigues k (ω * t) s₀) (-(ω • (rodrigues k (ω * t) s₀ ⨯₃ k))) t := by
  have hθ : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have hc := hθ.cos
  have hs := hθ.sin
  have h : HasDerivAt (fun t => rodrigues k (ω * t) s₀) _ t :=
    HasDerivAt.add (HasDerivAt.add (hc.smul_const s₀) (hs.smul_const (k ⨯₃ s₀)))
      (((hc.const_sub 1).mul_const (k ⬝ᵥ s₀)).smul_const k)
  refine h.congr_deriv ?_
  have hkk : k ⨯₃ (k ⨯₃ s₀) = (k ⬝ᵥ s₀) • k - s₀ := by
    have : k ⨯₃ (k ⨯₃ s₀) = (k ⬝ᵥ s₀) • k - (k ⬝ᵥ k) • s₀ := by
      refine vec_ext ?_ ?_ ?_ <;> coords <;> ring
    rw [this, hk, one_smul]
  have e1 : rodrigues k (ω * t) s₀ ⨯₃ k =
      -(Real.cos (ω * t) • (k ⨯₃ s₀) + Real.sin (ω * t) • (k ⨯₃ (k ⨯₃ s₀))) := by
    simp only [rodrigues]
    generalize k ⬝ᵥ s₀ = z
    refine vec_ext ?_ ?_ ?_ <;> coords <;> ring
  rw [e1, hkk]
  generalize k ⨯₃ s₀ = w
  generalize k ⬝ᵥ s₀ = z
  refine vec_ext ?_ ?_ ?_ <;> coords <;> ring

theorem unit_field {H : Vec} (hH : H ≠ 0) :
    speed H ≠ 0 ∧ ((speed H)⁻¹ • H) ⬝ᵥ ((speed H)⁻¹ • H) = 1 := by
  have hne : speed H ≠ 0 := fun h => hH (dot_self_eq_zero.1 (by rw [← speed_sq, h]; norm_num))
  refine ⟨hne, ?_⟩
  rw [smul_dotProduct, dotProduct_smul, ← speed_sq]
  simp only [smul_eq_mul]
  field_simp

/-- **Closed form of pure precession.** For every field `H` (including `0`) and start `s₀`:
`precess` solves `s' = -γ (s × H)`, it is the only solution, and it preserves `|s|²` and `s · H`. -/
theorem precession_closed_form (γ : ℝ) (H s₀ : Vec) :
    precess γ H s₀ 0 = s₀ ∧
    (∀ t, HasDerivAt (precess γ H s₀) (-(γ • (precess γ H s₀ t ⨯₃ H))) t) ∧
    (∀ s : ℝ → Vec, (∀ t, HasDerivAt s (-(γ • (s t ⨯₃ H))) t) → s 0 = s₀ →
      ∀ t, s t = precess γ H s₀ t) ∧
    (∀ t, precess γ H s₀ t ⬝ᵥ precess γ H s₀ t = s₀ ⬝ᵥ s₀) ∧
    (∀ t, precess γ H s₀ t ⬝ᵥ H = s₀ ⬝ᵥ H) := by
  have hd : ∀ t, HasDerivAt (precess γ H s₀) (-(γ • (precess γ H s₀ t ⨯₃ H))) t := by
    intro t
    by_cases hH : H = 0
    · subst hH
      have : precess γ 0 s₀ = fun _ => s₀ := by
        funext t; simp [precess, rodrigues, speed]
      rw [this]
      simpa using hasDerivAt_const t s₀
    · obtain ⟨hne, hk⟩ := unit_field hH
      have h := rodrigues_hasDerivAt hk (γ * speed H) s₀ t
      have e : -(γ • (precess γ H s₀ t ⨯₃ H)) = -((γ * speed H) •
          (rodrigues ((speed H)⁻¹ • H) (γ * speed H * t) s₀ ⨯₃ ((speed H)⁻¹ • H))) := by
        rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one, precess]
      rw [e]
      exact h
  have hd' : ∀ t, HasDerivAt (precess γ H s₀) (llg γ 0 (precess γ H s₀ t) H) t := by
    simpa only [llg_zero_damping] using hd
  refine ⟨precess_zero γ H s₀, hd, fun s hs h0 => ?_, fun t => ?_, fun t => ?_⟩
  · have hs' : ∀ t, HasDerivAt s (llg γ 0 (s t) H) t := by simpa only [llg_zero_damping] using hs
    exact llg_trajectory_unique hs' hd' (h0.trans (precess_zero γ H s₀).symm)
  · rw [trajectory_normSq hd' t, precess_zero]
  · have h := eq_initial_of_deriv_zero (f := fun t => H ⬝ᵥ precess γ H s₀ t)
      (fun t => by simpa using trajectory_energy hd' t) t
    simp only [precess_zero] at h
    rw [dotProduct_comm, h, dotProduct_comm]

/-! ### Azimuth -/

/-- `(k, e₁, e₂)` is a right-handed orthonormal frame. -/
structure Frame (k e₁ e₂ : Vec) : Prop where
  kk : k ⬝ᵥ k = 1
  ee : e₁ ⬝ᵥ e₁ = 1
  ke : k ⬝ᵥ e₁ = 0
  e₂_eq : e₂ = k ⨯₃ e₁

namespace Frame

variable {k e₁ e₂ : Vec} (F : Frame k e₁ e₂)
include F

theorem e₁_cross : e₁ ⨯₃ k = -e₂ := by rw [F.e₂_eq, cross_anticomm]

theorem k_cross_e₂ : k ⨯₃ e₂ = -e₁ := by
  have : k ⨯₃ (k ⨯₃ e₁) = (k ⬝ᵥ e₁) • k - (k ⬝ᵥ k) • e₁ := by
    refine vec_ext ?_ ?_ ?_ <;> coords <;> ring
  rw [F.e₂_eq, this, F.ke, F.kk]; simp

theorem e₂_cross : e₂ ⨯₃ k = e₁ := by rw [← cross_anticomm, F.k_cross_e₂, neg_neg]

theorem e₂e₂ : e₂ ⬝ᵥ e₂ = 1 := by
  rw [F.e₂_eq, cross_normSq, F.kk, F.ee, F.ke]; norm_num

theorem ke₂ : k ⬝ᵥ e₂ = 0 := by rw [F.e₂_eq]; exact dot_self_cross _ _

theorem ee₂ : e₁ ⬝ᵥ e₂ = 0 := by rw [F.e₂_eq]; exact dot_cross_self _ _

/-- Expansion of a vector in the frame. -/
theorem expand (v : Vec) : v = (k ⬝ᵥ v) • k + (e₁ ⬝ᵥ v) • e₁ + (e₂ ⬝ᵥ v) • e₂ := by
  have hM : (Matrix.of ![k, e₁, e₂]) * (Matrix.of ![k, e₁, e₂])ᵀ = 1 := by
    ext i j
    have h1 := F.kk; have h2 := F.ee; have h3 := F.ke
    have h4 := F.e₂e₂; have h5 := F.ke₂; have h6 := F.ee₂
    have c1 := (dotProduct_comm e₁ k).trans h3
    have c2 := (dotProduct_comm e₂ k).trans h5
    have c3 := (dotProduct_comm e₂ e₁).trans h6
    rw [dot3] at h1 h2 h3 h4 h5 h6 c1 c2 c3
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simpa
  have hM' := mul_eq_one_comm.1 hM
  have hv : v = ((Matrix.of ![k, e₁, e₂])ᵀ * Matrix.of ![k, e₁, e₂]) *ᵥ v := by
    rw [hM', one_mulVec]
  conv_lhs => rw [hv, ← mulVec_mulVec]
  refine vec_ext ?_ ?_ ?_ <;>
    simp [mulVec, dot3] <;> ring

end Frame

/-- Every unit vector is the axis of a frame. -/
theorem exists_frame {k : Vec} (hk : k ⬝ᵥ k = 1) : ∃ e₁ e₂, Frame k e₁ e₂ := by
  have aux : ∀ w : Vec, w ≠ 0 → k ⬝ᵥ w = 0 → ∃ e₁ e₂, Frame k e₁ e₂ := by
    intro w hw hkw
    refine ⟨(speed w)⁻¹ • w, _, hk, (unit_field hw).2, ?_, rfl⟩
    rw [dotProduct_smul, hkw, smul_zero]
  by_cases h : k 0 = 0 ∧ k 1 = 0
  · refine aux ![1, 0, 0] (fun h' => by simpa using congrFun h' 0) ?_
    rw [dot3]; simp [h.1]
  · refine aux ![-k 1, k 0, 0] (fun h' => h ⟨?_, ?_⟩) ?_
    · simpa using congrFun h' 1
    · simpa using congrFun h' 0
    · rw [dot3]; simp; ring

/-- **Constant azimuthal rate.** In a frame whose axis is the direction of `H`, precession keeps the
axial component `z` and the radius `ρ`, and turns the azimuth `φ` into `φ + γ |H| t`. -/
theorem precession_azimuth (γ : ℝ) {H k e₁ e₂ : Vec} (F : Frame k e₁ e₂)
    (hH : H = speed H • k) (z ρ φ t : ℝ) :
    precess γ H (z • k + ρ • (Real.cos φ • e₁ + Real.sin φ • e₂)) t =
      z • k + ρ • (Real.cos (φ + γ * speed H * t) • e₁ + Real.sin (φ + γ * speed H * t) • e₂) := by
  by_cases h0 : H = 0
  · subst h0
    simp [precess, rodrigues, speed]
  · have hk : (speed H)⁻¹ • H = k := by
      conv_lhs => rw [hH, smul_smul]
      have : speed (speed H • k) = speed H := by rw [← hH]
      rw [this, inv_mul_cancel₀ (unit_field h0).1, one_smul]
    rw [precess, hk]
    generalize γ * speed H * t = θ
    have hc : k ⨯₃ (z • k + ρ • (Real.cos φ • e₁ + Real.sin φ • e₂)) =
        ρ • (Real.cos φ • e₂ - Real.sin φ • e₁) := by
      simp only [map_add, map_smul, cross_self, ← F.e₂_eq, F.k_cross_e₂]
      module
    have hdot : k ⬝ᵥ (z • k + ρ • (Real.cos φ • e₁ + Real.sin φ • e₂)) = z := by
      simp only [dotProduct_add, dotProduct_smul, F.kk, F.ke, F.ke₂, smul_eq_mul]
      ring
    rw [rodrigues, hc, hdot, Real.cos_add, Real.sin_add]
    module

/-! ### The full solution in a fixed field -/

/-- The point of the unit sphere with axial component `tanh τ` and azimuth `φ`. -/
noncomputable def polar (k e₁ e₂ : Vec) (τ φ : ℝ) : Vec :=
  (Real.cosh τ)⁻¹ • (Real.sinh τ • k + (Real.cos φ • e₁ + Real.sin φ • e₂))

theorem polar_normSq {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) (τ φ : ℝ) :
    polar k e₁ e₂ τ φ ⬝ᵥ polar k e₁ e₂ τ φ = 1 := by
  have hc := (Real.cosh_pos τ).ne'
  simp only [polar, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, F.kk, F.ee,
    F.ke, F.e₂e₂, F.ke₂, F.ee₂, dotProduct_comm e₁ k, dotProduct_comm e₂ k, dotProduct_comm e₂ e₁,
    smul_eq_mul]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq φ - Real.cosh_sq τ

theorem polar_dot_axis {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) (τ φ : ℝ) :
    polar k e₁ e₂ τ φ ⬝ᵥ k = Real.sinh τ / Real.cosh τ := by
  simp only [polar, smul_dotProduct, add_dotProduct, F.kk, F.ke, F.ke₂, dotProduct_comm e₁ k,
    dotProduct_comm e₂ k, smul_eq_mul]
  ring

/-- **Closed form with damping.** With `H = η k`, the curve with axial component `tanh (α η t + c)` and
azimuth `γ η t + φ₀` solves the full equation. Damping moves only the latitude, precession only the
azimuth. -/
theorem polar_hasDerivAt {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) (γ α η c φ₀ t : ℝ) :
    HasDerivAt (fun t => polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀))
      (llg γ α (polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀)) (η • k)) t := by
  have hτ : HasDerivAt (fun t => α * η * t + c) (α * η) t := by
    simpa using ((hasDerivAt_id' t).const_mul (α * η)).add_const c
  have hφ : HasDerivAt (fun t => γ * η * t + φ₀) (γ * η) t := by
    simpa using ((hasDerivAt_id' t).const_mul (γ * η)).add_const φ₀
  have hne := (Real.cosh_pos (α * η * t + c)).ne'
  have h : HasDerivAt (fun t => polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀))
      ((Real.cosh (α * η * t + c))⁻¹ • ((Real.cosh (α * η * t + c) * (α * η)) • k +
          ((-Real.sin (γ * η * t + φ₀) * (γ * η)) • e₁ +
            (Real.cos (γ * η * t + φ₀) * (γ * η)) • e₂)) +
        (-(Real.sinh (α * η * t + c) * (α * η)) / Real.cosh (α * η * t + c) ^ 2) •
          (Real.sinh (α * η * t + c) • k +
            (Real.cos (γ * η * t + φ₀) • e₁ + Real.sin (γ * η * t + φ₀) • e₂))) t :=
    HasDerivAt.smul (HasDerivAt.inv hτ.cosh hne) (HasDerivAt.add (hτ.sinh.smul_const k)
      (HasDerivAt.add (hφ.cos.smul_const e₁) (hφ.sin.smul_const e₂)))
  refine h.congr_deriv ?_
  have hz : polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀) ⬝ᵥ (η • k) =
      η * (Real.sinh (α * η * t + c) / Real.cosh (α * η * t + c)) := by
    rw [dotProduct_smul, polar_dot_axis F, smul_eq_mul]
  have hx : polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀) ⨯₃ (η • k) =
      (η * (Real.cosh (α * η * t + c))⁻¹) •
        (Real.sin (γ * η * t + φ₀) • e₁ - Real.cos (γ * η * t + φ₀) • e₂) := by
    simp only [polar, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, cross_self,
      F.e₁_cross, F.e₂_cross]
    module
  rw [llg_eq, hz, polar_normSq F, hx]
  simp only [polar]
  clear h hz hx hτ hφ
  generalize α * η * t + c = τ at *
  generalize γ * η * t + φ₀ = φ
  refine vec_ext ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Every point of the unit sphere off the axis has polar coordinates. -/
theorem exists_polar {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) {v : Vec} (hv : v ⬝ᵥ v = 1)
    (hoff : v ⨯₃ k ≠ 0) : ∃ τ φ : ℝ, v = polar k e₁ e₂ τ φ := by
  have hexp := F.expand v
  set z := k ⬝ᵥ v with hz
  set a := e₁ ⬝ᵥ v with ha
  set b := e₂ ⬝ᵥ v with hb
  have hsum : z ^ 2 + a ^ 2 + b ^ 2 = 1 := by
    have h : v ⬝ᵥ v = v ⬝ᵥ (z • k + a • e₁ + b • e₂) := by rw [← hexp]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_comm v k, dotProduct_comm v e₁, dotProduct_comm v e₂, ← hz, ← ha, ← hb, hv] at h
    simp only [smul_eq_mul] at h
    linarith
  set ζ : ℂ := ⟨a, b⟩ with hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0
    have h1 : a = 0 := congrArg Complex.re h0
    have h2 : b = 0 := congrArg Complex.im h0
    apply hoff
    rw [hexp, h1, h2]
    simp
  have hρ : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hρ2 : ‖ζ‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcosh : Real.cosh (Real.arsinh (z / ‖ζ‖)) = ‖ζ‖⁻¹ := by
    rw [Real.cosh_arsinh]
    have : 1 + (z / ‖ζ‖) ^ 2 = (‖ζ‖⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (inv_nonneg.2 hρ.le)]
  refine ⟨Real.arsinh (z / ‖ζ‖), Complex.arg ζ, ?_⟩
  have h1 : ‖ζ‖ * Real.cos (Complex.arg ζ) = a := Complex.norm_mul_cos_arg ζ
  have h2 : ‖ζ‖ * Real.sin (Complex.arg ζ) = b := Complex.norm_mul_sin_arg ζ
  rw [polar, hcosh, Real.sinh_arsinh, inv_inv, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    h1, h2, mul_div_cancel₀ _ hρ.ne', ← add_assoc]
  exact hexp

/-- **Azimuth law.** Let `H = η k` be fixed and let `s` be any trajectory that starts on the unit sphere
off the axis. Then `s` has the closed form: its azimuth is `γ η t + φ₀` whatever the damping, and its
axial component is `tanh (α η t + c)` whatever the precession. For `γ = 0` the azimuth is constant. -/
theorem llg_azimuth_law {k e₁ e₂ : Vec} (F : Frame k e₁ e₂) {γ α η : ℝ} {s : ℝ → Vec}
    (hs : ∀ t, HasDerivAt s (llg γ α (s t) (η • k)) t) (h1 : s 0 ⬝ᵥ s 0 = 1)
    (hoff : s 0 ⨯₃ k ≠ 0) :
    ∃ c φ₀ : ℝ, ∀ t, s t = polar k e₁ e₂ (α * η * t + c) (γ * η * t + φ₀) := by
  obtain ⟨c, φ₀, h0⟩ := exists_polar F h1 hoff
  refine ⟨c, φ₀, llg_trajectory_unique hs (fun t => polar_hasDerivAt F γ α η c φ₀ t) ?_⟩
  simpa using h0

end LaplacianPrecession
