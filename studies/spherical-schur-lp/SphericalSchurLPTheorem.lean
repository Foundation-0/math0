/-
# Spherical Schur–LP theorem: machine-checked core

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Companion to `SPHERICAL_SCHUR_LP_THEOREM.md`; section numbers below are local to this file.

Main statements
* `woodbury_det`, `gram_frame_det`        determinant duality `det(I_N + l G) = det(I_d + l S)`
* `block_chain`, `block_fischer`, `resolvent_trace`   multi-block Schur calculus
* `frame_deficit`                         Welch gap as an explicit sum of squares
* `det_upper`, `det_upper_eq_iff`         sharp upper bound on `I + l S ≻ 0`, equality iff tight frame
* `window_lower`, `det_lower_window`, `coherence_det_lower`   sharp two-level lower bound
* `lp_master_identity`, `lp_bound`, `lp_slack_frame`, `lp_det_pinch`   quotient-LP bridge
* `orthoplex_identity`, `crosspolytope_rigid`, `crosspolytope_stable`  `s = 0` rigidity and stability
* `obtuse_certificate`, `turan_det_upper` balanced-simplices bound for `N = d + k` obtuse vectors
* `blocks_det_lower`, `blocks_card_le`, `nested_blocks_lower`   unions of obtuse blocks
* `crossPoly_det`, `five_obtuse_in_R3`    attainment, and the first rank obstruction `(d,N) = (3,5)`

The positivity of zonal terms of degree `≥ 3` (Schoenberg) is not in Mathlib; it enters the LP
theorems as the explicit hypothesis `hr : 0 ≤ ∑ i, ∑ j, r (gramM u i j)`. Degrees 0, 1, 2 are proved.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option linter.unusedSectionVars false

open Matrix Finset

namespace SphericalSchurLP


/-! ### 1. Woodbury–Schur duality and spectral bookkeeping -/

/-- **Woodbury–Schur (Sylvester) determinant duality**, arbitrary dimensions, any commutative ring. -/
theorem woodbury_det {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n R) (l : R) :
    (1 + l • (Uᵀ * U)).det = (1 + l • (U * Uᵀ)).det := by
  rw [← Matrix.mul_smul, Matrix.det_one_add_mul_comm, Matrix.smul_mul]

/-- `det (1 + l S) = ∏ (1 + l μ_i)`. -/
theorem det_one_add_smul_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (l : ℝ) : (1 + l • S).det = ∏ i, (1 + l * hS.eigenvalues i) := by
  have h := hS.spectral_theorem
  set V := hS.eigenvectorUnitary
  have h1 : diagonal (fun i => 1 + l * hS.eigenvalues i)
      = 1 + l • diagonal (RCLike.ofReal ∘ hS.eigenvalues : ι → ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have e : (1 + l • S) = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) V
      (diagonal (fun i => 1 + l * hS.eigenvalues i)) := by
    rw [h1, map_add, map_one, map_smul, ← h]
  rw [e, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    Unitary.mul_star_self_of_mem V.2]
  simp

theorem trace_sq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) : (S * S).trace = ∑ i, hS.eigenvalues i ^ 2 := by
  have h := hS.spectral_theorem
  set V := hS.eigenvectorUnitary
  have e : S * S = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) V
      (diagonal (fun i => hS.eigenvalues i ^ 2)) := by
    conv_lhs => rw [h, ← map_mul, diagonal_mul_diagonal]
    simp [pow_two]
  rw [e, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc,
    Unitary.star_mul_self_of_mem V.2, one_mul, trace_diagonal]

theorem trace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) : S.trace = ∑ i, hS.eigenvalues i := by
  simpa using hS.trace_eq_sum_eigenvalues

/-! ### 2. Tangent-line (AM–GM) certificate -/

theorem log_le_tangent {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    Real.log y ≤ Real.log t + (y - t) / t := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy ht)
  rw [Real.log_div hy.ne' ht.ne'] at h
  have : (y - t) / t = y / t - 1 := by field_simp
  linarith

theorem log_lt_tangent {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hne : y ≠ t) :
    Real.log y < Real.log t + (y - t) / t := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hy ht) (by
    intro h; exact hne ((div_eq_one_iff_eq ht.ne').1 h))
  rw [Real.log_div hy.ne' ht.ne'] at h
  have : (y - t) / t = y / t - 1 := by field_simp
  linarith

section AMGM
variable {ι : Type*} (s : Finset ι) (μ : ι → ℝ) {l T : ℝ}

theorem mean_pos (hpos : ∀ i ∈ s, 0 < 1 + l * μ i) (hs : s.Nonempty) (hT : ∑ i ∈ s, μ i = T) :
    0 < 1 + l * (T / #s) := by
  have hc : (0:ℝ) < #s := by exact_mod_cast hs.card_pos
  have h : 0 < ∑ i ∈ s, (1 + l * μ i) := Finset.sum_pos hpos hs
  rw [sum_add_distrib, ← mul_sum, hT] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have : 1 + l * (T / #s) = (#s + l * T) / #s := by field_simp
  rw [this]; positivity

theorem sum_tangent (hs : s.Nonempty) (hT : ∑ i ∈ s, μ i = T) (t : ℝ)
    (ht : t = 1 + l * (T / #s)) (c : ℝ) :
    ∑ i ∈ s, (c + (1 + l * μ i - t) / t) = #s * c := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have : ∑ i ∈ s, (1 + l * μ i - t) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hT, ht]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    field_simp; ring
  rw [sum_add_distrib, ← sum_div, this]
  simp

/-- AM–GM with a trace constraint. -/
theorem prod_le_pow_of_sum (hpos : ∀ i ∈ s, 0 < 1 + l * μ i) (hs : s.Nonempty)
    (hT : ∑ i ∈ s, μ i = T) :
    ∏ i ∈ s, (1 + l * μ i) ≤ (1 + l * (T / #s)) ^ #s := by
  have ht := mean_pos s μ hpos hs hT
  set t := 1 + l * (T / #s) with htdef
  have h1 : ∑ i ∈ s, Real.log (1 + l * μ i) ≤ #s * Real.log t := by
    rw [← sum_tangent s μ hs hT t htdef (Real.log t)]
    exact sum_le_sum fun i hi => log_le_tangent (hpos i hi) ht
  rw [← Real.log_prod (fun i hi => (hpos i hi).ne'), ← Real.log_pow] at h1
  exact (Real.log_le_log_iff (prod_pos hpos) (pow_pos ht _)).1 h1

/-- Equality in AM–GM forces a constant spectrum. -/
theorem eq_mean_of_prod_eq (hl : l ≠ 0) (hpos : ∀ i ∈ s, 0 < 1 + l * μ i) (hs : s.Nonempty)
    (hT : ∑ i ∈ s, μ i = T)
    (heq : ∏ i ∈ s, (1 + l * μ i) = (1 + l * (T / #s)) ^ #s) :
    ∀ i ∈ s, μ i = T / #s := by
  have ht := mean_pos s μ hpos hs hT
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hne⟩ := hcon
  set t := 1 + l * (T / #s) with htdef
  have h1 : ∑ i ∈ s, Real.log (1 + l * μ i) < #s * Real.log t := by
    rw [← sum_tangent s μ hs hT t htdef (Real.log t)]
    refine sum_lt_sum (fun i hi => log_le_tangent (hpos i hi) ht) ⟨j, hj, ?_⟩
    refine log_lt_tangent (hpos j hj) ht ?_
    intro h
    apply hne
    have : l * μ j = l * (T / #s) := by rw [htdef] at h; linarith
    exact mul_left_cancel₀ hl this
  rw [← Real.log_prod (fun i hi => (hpos i hi).ne'), heq, Real.log_pow] at h1
  exact lt_irrefl _ h1
end AMGM


/-! ### 3. The sharp two-level window -/

theorem cubic_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y - (y - 1) + (y - 1) ^ 2 / 2) ((x - 1) ^ 2 / x) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have h3 : HasDerivAt (fun y : ℝ => (y - 1) ^ 2 / 2) (x - 1) x := by
    have := (h2.fun_pow 2).div_const 2
    convert this using 1
    norm_num
  have h := (h1.fun_sub h2).fun_add h3
  convert h using 1
  field_simp; ring

theorem cubic_log_mono : MonotoneOn (fun y : ℝ => Real.log y - (y - 1) + (y - 1) ^ 2 / 2)
    (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx; exact (cubic_hasDeriv hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    exact (cubic_hasDeriv hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    rw [(cubic_hasDeriv hx).deriv]
    exact div_nonneg (sq_nonneg _) (le_of_lt hx)

theorem aux_mono : MonotoneOn (fun y : ℝ => y - y⁻¹ - 2 * Real.log y) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    exact ((continuousAt_id.sub (continuousAt_inv₀ hx')).sub
      (continuousAt_const.mul (Real.continuousAt_log hx'))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : x ≠ 0 := ne_of_gt hx
    exact ((differentiableAt_id.sub (differentiableAt_inv hx')).sub
      ((differentiableAt_const _).mul (Real.differentiableAt_log hx'))).differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0:ℝ) < x := hx
    have h : HasDerivAt (fun y : ℝ => y - y⁻¹ - 2 * Real.log y)
        (1 - (-(x ^ 2)⁻¹) - 2 * x⁻¹) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_inv hx0.ne')).sub
        ((Real.hasDerivAt_log hx0.ne').const_mul 2)
    rw [h.deriv]
    have : 1 - (-(x ^ 2)⁻¹) - 2 * x⁻¹ = (1 - x⁻¹) ^ 2 := by field_simp; ring
    rw [this]; positivity

/-- the divided difference `k(y) = (log y - (y-1)) / (y-1)^2` -/
noncomputable def kq (y : ℝ) : ℝ := (Real.log y - (y - 1)) / (y - 1) ^ 2

theorem kq_hasDeriv {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    HasDerivAt kq ((x - x⁻¹ - 2 * Real.log x) / (x - 1) ^ 3) x := by
  have h1' : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have a := Real.hasDerivAt_log hx.ne'
  have b : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have c := (a.fun_sub b).fun_div (b.fun_pow 2) (pow_ne_zero 2 h1')
  have e : kq = fun y => (Real.log y - (y - 1)) / (y - 1) ^ 2 := rfl
  rw [e]
  convert c using 1
  norm_num
  field_simp
  ring

theorem kq_mono_lt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) : kq a ≤ kq b := by
  have hm : MonotoneOn kq (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro x hx; exact (kq_hasDeriv hx.1 hx.2.ne).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      exact (kq_hasDeriv hx.1 hx.2.ne).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioo] at hx
      rw [(kq_hasDeriv hx.1 hx.2.ne).deriv]
      have h := aux_mono (Set.mem_Ioi.2 hx.1) (Set.mem_Ioi.2 one_pos) hx.2.le
      norm_num at h
      have h3 : (x - 1) ^ 3 < 0 := by
        have := hx.2; have h5 : x - 1 < 0 := by linarith
        exact Odd.pow_neg (by decide) h5
      exact div_nonneg_of_nonpos (by linarith) h3.le
  exact hm ⟨ha, lt_of_le_of_lt hab hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab

theorem kq_mono_gt {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : kq a ≤ kq b := by
  have hm : MonotoneOn kq (Set.Ioi 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
    · intro x hx; exact (kq_hasDeriv (lt_trans one_pos hx) (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      exact (kq_hasDeriv (lt_trans one_pos hx) (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ioi] at hx
      have hx1 : (1:ℝ) < x := hx
      rw [(kq_hasDeriv (lt_trans one_pos hx) (ne_of_gt hx)).deriv]
      have h := aux_mono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (lt_trans one_pos hx1)) hx1.le
      norm_num at h
      exact div_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  exact hm ha (lt_of_lt_of_le ha hab) hab

/-- Monotonicity of the divided difference, in denominator-free form. -/
theorem log_divided_difference {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.log a - (a - 1)) * (b - 1) ^ 2 ≤ (Real.log b - (b - 1)) * (a - 1) ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases eq_or_ne a 1 with rfl | ha1
  · simp
  rcases eq_or_ne b 1 with rfl | hb1
  · simp
  have hA : 0 < (a - 1) ^ 2 := by have := sub_ne_zero.2 ha1; positivity
  have hB : 0 < (b - 1) ^ 2 := by have := sub_ne_zero.2 hb1; positivity
  suffices h : kq a ≤ kq b by
    unfold kq at h
    rwa [div_le_div_iff₀ hA hB] at h
  rcases lt_or_gt_of_ne ha1 with ha' | ha'
  · rcases lt_or_gt_of_ne hb1 with hb' | hb'
    · exact kq_mono_lt ha hab hb'
    · have h1 := cubic_log_mono (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 one_pos) ha'.le
      have h2 := cubic_log_mono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hb) hb'.le
      norm_num at h1 h2
      have e1 : kq a ≤ -(1/2) := by unfold kq; rw [div_le_iff₀ hA]; linarith
      have e2 : -(1/2) ≤ kq b := by unfold kq; rw [le_div_iff₀ hB]; linarith
      linarith
  · exact kq_mono_gt ha' hab

section window
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) {m δ : ℝ}

/-- Each deviation is controlled by the total squared deviation. -/
theorem dev_sq_le (hsum : ∑ i, (μ i - m) = 0) (i : ι) :
    (Fintype.card ι : ℝ) * (μ i - m) ^ 2 ≤ (Fintype.card ι - 1) * ∑ j, (μ j - m) ^ 2 := by
  have h1 : ∑ j ∈ univ.erase i, (μ j - m) = -(μ i - m) := by
    have := Finset.add_sum_erase univ (fun j => μ j - m) (mem_univ i)
    linarith
  have h2 : ∑ j ∈ univ.erase i, (μ j - m) ^ 2 = ∑ j, (μ j - m) ^ 2 - (μ i - m) ^ 2 := by
    have := Finset.add_sum_erase univ (fun j => (μ j - m) ^ 2) (mem_univ i)
    linarith
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := fun j => μ j - m)
  have hc : ((#(univ.erase i) : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i), Nat.cast_sub, card_univ]; · simp
    · rw [card_univ]; exact Fintype.card_pos_iff.2 ⟨i⟩
  rw [h1, h2, hc] at h3
  nlinarith

variable {l : ℝ}

/-- **Two-level lower window.** Mean `m`, variance budget `d(d-1)δ²`; the product
`∏(1+lμ_i)` is at least its value on the two-level spectrum `(m+δ)^{d-1}, m-(d-1)δ`. -/
theorem window_lower (hl : 0 < l) (hδ : 0 ≤ δ) (hcard : 1 ≤ Fintype.card ι)
    (hsum : ∑ i, (μ i - m) = 0)
    (hvar : ∑ i, (μ i - m) ^ 2 ≤ Fintype.card ι * (Fintype.card ι - 1) * δ ^ 2)
    (hB : 0 < 1 + l * (m - (Fintype.card ι - 1) * δ)) :
    (1 + l * (m + δ)) ^ (Fintype.card ι - 1 : ℕ) * (1 + l * (m - ((Fintype.card ι : ℝ) - 1) * δ))
      ≤ ∏ i, (1 + l * μ i) := by
  set c : ℝ := (Fintype.card ι : ℝ) with hcdef
  have hc1 : (1:ℝ) ≤ c := by rw [hcdef]; exact_mod_cast hcard
  have hlow : ∀ i, m - (c - 1) * δ ≤ μ i := by
    intro i
    have h := dev_sq_le μ hsum i
    have h2 : c * (μ i - m) ^ 2 ≤ c * ((c - 1) * δ) ^ 2 := by
      calc _ ≤ (c - 1) * ∑ j, (μ j - m) ^ 2 := h
        _ ≤ (c - 1) * (c * (c - 1) * δ ^ 2) := by gcongr
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 (by linarith)
    have h4 := abs_le_of_sq_le_sq h3 (mul_nonneg (by linarith) hδ)
    linarith [(abs_le.1 h4).1]
  have hA : 0 < 1 + l * (m + δ) := by
    have : m - (c - 1) * δ ≤ m + δ := by nlinarith
    nlinarith
  set A := 1 + l * (m + δ) with hAdef
  set B := 1 + l * (m - (c - 1) * δ) with hBdef
  have hy : ∀ i, B ≤ 1 + l * μ i := fun i => by
    have := hlow i; rw [hBdef]; gcongr
  have hy0 : ∀ i, 0 < 1 + l * μ i := fun i => lt_of_lt_of_le hB (hy i)
  -- normalised variables
  have hβ : B / A - 1 = -(l * c * δ / A) := by rw [hBdef, div_sub_one hA.ne', hAdef]; ring
  have hS1 : ∑ i, ((1 + l * μ i) / A - 1) = B / A - 1 := by
    have : ∀ i, (1 + l * μ i) / A - 1 = l / A * (μ i - m) - l * δ / A := fun i => by
      rw [div_sub_one hA.ne', hAdef]; ring
    simp_rw [this]
    rw [sum_sub_distrib, ← mul_sum, hsum, hβ]; simp [← hcdef]; ring
  have hS2 : ∑ i, ((1 + l * μ i) / A - 1) ^ 2 ≤ (B / A - 1) ^ 2 := by
    have : ∀ i, ((1 + l * μ i) / A - 1) ^ 2
        = (l / A) ^ 2 * (μ i - m) ^ 2 - 2 * (l / A) ^ 2 * δ * (μ i - m) + (l / A) ^ 2 * δ ^ 2 :=
      fun i => by rw [div_sub_one hA.ne', hAdef]; ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, hβ]
    simp only [mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul, ← hcdef]
    have := mul_le_mul_of_nonneg_left hvar (sq_nonneg (l / A))
    calc _ ≤ (l / A) ^ 2 * (c * (c - 1) * δ ^ 2) + c * ((l / A) ^ 2 * δ ^ 2) := by linarith
      _ = _ := by ring
  have hlog : Real.log (B / A) ≤ ∑ i, Real.log ((1 + l * μ i) / A) := by
    rcases eq_or_ne (B / A) 1 with h1 | h1
    · have h0 : ∑ i, ((1 + l * μ i) / A - 1) ^ 2 ≤ 0 := by simpa [h1] using hS2
      have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((1 + l * μ i) / A - 1))).1
        (le_antisymm h0 (sum_nonneg fun i _ => sq_nonneg _))
      have : ∀ i, (1 + l * μ i) / A = 1 := fun i => by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (hz i (mem_univ i)); linarith
      simp [this, h1]
    · have hD : 0 < (B / A - 1) ^ 2 := by have := sub_ne_zero.2 h1; positivity
      have hBA : 0 < B / A := div_pos hB hA
      set K := (Real.log (B / A) - (B / A - 1)) / (B / A - 1) ^ 2 with hK
      have hKneg : K ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith [Real.log_le_sub_one_of_pos hBA]) hD.le
      have hKD : K * (B / A - 1) ^ 2 = Real.log (B / A) - (B / A - 1) := by
        rw [hK, div_mul_cancel₀ _ hD.ne']
      have hpt : ∀ i, ((1 + l * μ i) / A - 1) + K * ((1 + l * μ i) / A - 1) ^ 2
          ≤ Real.log ((1 + l * μ i) / A) := fun i => by
        have h := log_divided_difference hBA (div_le_div_of_nonneg_right (hy i) hA.le)
        have : K * ((1 + l * μ i) / A - 1) ^ 2 ≤
            Real.log ((1 + l * μ i) / A) - ((1 + l * μ i) / A - 1) := by
          rw [hK, div_mul_eq_mul_div, div_le_iff₀ hD]; exact h
        linarith
      have h1 := sum_le_sum fun i (_ : i ∈ univ) => hpt i
      rw [sum_add_distrib, ← mul_sum, hS1] at h1
      have h2 := mul_le_mul_of_nonpos_left hS2 hKneg
      linarith
  rw [← Real.log_prod (fun i _ => (div_pos (hy0 i) hA).ne')] at hlog
  have h5 := (Real.log_le_log_iff (div_pos hB hA)
    (prod_pos fun i _ => div_pos (hy0 i) hA)).1 hlog
  rw [prod_div_distrib, prod_const, card_univ, div_le_div_iff₀ hA (pow_pos hA _)] at h5
  have h6 : A ^ Fintype.card ι = A ^ (Fintype.card ι - 1) * A := by
    rw [← pow_succ, Nat.sub_add_cancel hcard]
  rw [h6] at h5
  nlinarith [h5, hA]
end window


/-! ### 4. Configurations, Gram matrix, frame operator -/

section Config
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `d × N` synthesis matrix with columns `u_i`. -/
def synth (u : ι → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) ι ℝ := Matrix.of fun a i => u i a

/-- Gram matrix `G = Uᵀ U`. -/
def gramM (u : ι → EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℝ := (synth u)ᵀ * synth u

/-- Frame (moment) operator `S = U Uᵀ`. -/
def frameOp (u : ι → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := synth u * (synth u)ᵀ

variable (u : ι → EuclideanSpace ℝ (Fin d))

theorem gramM_apply (i j : ι) : gramM u i j = inner ℝ (u i) (u j) := by
  simp [gramM, synth, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem gramM_symm (i j : ι) : gramM u i j = gramM u j i := by
  rw [gramM_apply, gramM_apply, real_inner_comm]

theorem gramM_self (hu : ∀ i, ‖u i‖ = 1) (i : ι) : gramM u i i = 1 := by
  rw [gramM_apply, real_inner_self_eq_norm_sq, hu i]; norm_num

theorem frameOp_apply (a b : Fin d) : frameOp u a b = ∑ i, u i a * u i b := by
  simp [frameOp, synth, Matrix.mul_apply]

theorem frameOp_psd : (frameOp u).PosSemidef := by
  have := Matrix.posSemidef_self_mul_conjTranspose (synth u)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem gramM_psd : (gramM u).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self (synth u)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- Duality for configurations: `det(I_N + l G) = det(I_d + l S)`. -/
theorem gram_frame_det (l : ℝ) : (1 + l • gramM u).det = (1 + l • frameOp u).det :=
  woodbury_det (synth u) l

theorem trace_gramM (hu : ∀ i, ‖u i‖ = 1) : (gramM u).trace = Fintype.card ι := by
  simp [Matrix.trace, gramM_self u hu]

theorem trace_frameOp (hu : ∀ i, ‖u i‖ = 1) : (frameOp u).trace = Fintype.card ι := by
  rw [frameOp, trace_mul_comm]; exact trace_gramM u hu

theorem sum_gram_sq : ∑ i, ∑ j, gramM u i j ^ 2 = (frameOp u * frameOp u).trace := by
  have h : (frameOp u * frameOp u).trace = (gramM u * gramM u).trace := by
    rw [frameOp, gramM, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [gramM_symm u j i, pow_two]

/-- `∑_{ij} ⟨u_i,u_j⟩ = ‖∑ u_i‖²` -/
theorem sum_gram : ∑ i, ∑ j, gramM u i j = ‖∑ i, u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun j _ => gramM_apply u i j

/-- **Exact frame deficit identity**: the Welch gap is a sum of squares in the frame operator. -/
theorem frame_deficit (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) :
    ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2
      = ∑ i, ∑ j, gramM u i j ^ 2 - (Fintype.card ι : ℝ) ^ 2 / d := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := trace_frameOp u hu
  rw [sum_gram_sq u]
  set m : ℝ := (Fintype.card ι : ℝ) / d with hm
  have e : ∀ a b, (frameOp u a b - if a = b then m else 0) ^ 2
      = frameOp u a b * frameOp u b a - 2 * m * (if a = b then frameOp u a b else 0)
        + (if a = b then m ^ 2 else 0) := by
    intro a b
    have hs : frameOp u b a = frameOp u a b := by simp [frameOp_apply, mul_comm]
    rw [hs]; split_ifs <;> ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ a, frameOp u a a = Fintype.card ι := ht
  have h2 : (frameOp u * frameOp u).trace = ∑ a, ∑ b, frameOp u a b * frameOp u b a := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h1, h2, hm]; field_simp; ring

/-- Eigenvalues of the frame operator. -/
noncomputable def ev : Fin d → ℝ := (frameOp_psd u).isHermitian.eigenvalues

theorem ev_nonneg (a : Fin d) : 0 ≤ ev u a := (frameOp_psd u).eigenvalues_nonneg a

theorem sum_ev (hu : ∀ i, ‖u i‖ = 1) : ∑ a, ev u a = Fintype.card ι := by
  rw [← trace_frameOp u hu]; exact (trace_eq_sum _).symm

theorem sum_ev_sq : ∑ a, ev u a ^ 2 = ∑ i, ∑ j, gramM u i j ^ 2 := by
  rw [sum_gram_sq]; exact (trace_sq_eq_sum _).symm

theorem det_eq_prod_ev (l : ℝ) : (1 + l • gramM u).det = ∏ a, (1 + l * ev u a) := by
  rw [gram_frame_det]; exact det_one_add_smul_eq_prod _ l

theorem sum_ev_dev (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) :
    ∑ a, (ev u a - (Fintype.card ι : ℝ) / d) = 0 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sum_sub_distrib, sum_ev u hu]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

theorem sum_ev_dev_sq (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) :
    ∑ a, (ev u a - (Fintype.card ι : ℝ) / d) ^ 2
      = ∑ i, ∑ j, gramM u i j ^ 2 - (Fintype.card ι : ℝ) ^ 2 / d := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ∀ a, (ev u a - (Fintype.card ι : ℝ) / d) ^ 2
      = ev u a ^ 2 - 2 * ((Fintype.card ι : ℝ) / d) * ev u a + ((Fintype.card ι : ℝ) / d) ^ 2 :=
    fun a => by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_ev u hu, sum_ev_sq]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

theorem one_add_ev_pos {l : ℝ} (hpd : (1 + l • frameOp u).PosDef) (a : Fin d) :
    0 < 1 + l * ev u a := by
  set hS := (frameOp_psd u).isHermitian
  set v : Fin d → ℝ := ⇑(hS.eigenvectorBasis a) with hv
  have hSv : frameOp u *ᵥ v = ev u a • v := by
    have := hS.mulVec_eigenvectorBasis a; simpa [hv, ev] using this
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 := hS.eigenvectorBasis.orthonormal.1 a
    have h2 : inner ℝ (hS.eigenvectorBasis a) (hS.eigenvectorBasis a) = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, h1]; norm_num
    rw [PiLp.inner_apply] at h2
    simp only [RCLike.inner_apply, conj_trivial] at h2
    exact h2
  have hv0 : v ≠ 0 := by rintro h; rw [h] at hvv; simp at hvv
  have h := hpd.dotProduct_mulVec_pos hv0
  have e : star v ⬝ᵥ ((1 + l • frameOp u) *ᵥ v) = 1 + l * ev u a := by
    rw [star_trivial, add_mulVec, one_mulVec, smul_mulVec, hSv, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hvv]; simp
  rwa [e] at h

theorem posDef_of_nonneg {l : ℝ} (hl : 0 ≤ l) : (1 + l • frameOp u).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((frameOp_psd u).smul hl)

/-- **Sharp upper bound** (Hadamard/AM–GM on the `d`-dimensional side), on the whole domain
`I + l S ≻ 0`, i.e. `l > -1/λ_max`. -/
theorem det_upper {l : ℝ} (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) (hpd : (1 + l • frameOp u).PosDef) :
    (1 + l • gramM u).det ≤ (1 + l * ((Fintype.card ι : ℝ) / d)) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [det_eq_prod_ev]
  simpa using prod_le_pow_of_sum univ (ev u) (fun a _ => one_add_ev_pos u hpd a) univ_nonempty
    (sum_ev u hu)

/-- **Rigidity**: equality iff the configuration is a tight frame. -/
theorem det_upper_eq_iff {l : ℝ} (hl : l ≠ 0) (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1)
    (hpd : (1 + l • frameOp u).PosDef) :
    (1 + l • gramM u).det = (1 + l * ((Fintype.card ι : ℝ) / d)) ^ d
      ↔ frameOp u = ((Fintype.card ι : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  constructor
  · intro h
    rw [det_eq_prod_ev] at h
    have h1 := eq_mean_of_prod_eq univ (ev u) hl (fun a _ => one_add_ev_pos u hpd a) univ_nonempty
      (sum_ev u hu) (by simpa using h)
    have h2 : ∑ a, (ev u a - (Fintype.card ι : ℝ) / d) ^ 2 = 0 := by
      refine sum_eq_zero fun a _ => ?_
      rw [h1 a (mem_univ a)]; simp
    rw [sum_ev_dev_sq u hd hu, ← frame_deficit u hd hu] at h2
    have h3 := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ => sq_nonneg _)).1 h2
    ext a b
    have h4 := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).1 (h3 a (mem_univ a)) b
      (mem_univ b)
    have h5 := pow_eq_zero_iff (two_ne_zero) |>.1 h4
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    linarith
  · intro h
    rw [gram_frame_det, h]
    have : (1 : Matrix (Fin d) (Fin d) ℝ) + l • ((Fintype.card ι : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ)
        = (1 + l * ((Fintype.card ι : ℝ) / d)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [add_smul, one_smul, smul_smul]
    rw [this, det_smul, det_one]; simp

/-- **Sharp lower bound from the frame potential** (two-level window). -/
theorem det_lower_window {l δ : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1)
    (hvar : ∑ i, ∑ j, gramM u i j ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 / d + d * (d - 1) * δ ^ 2)
    (hB : 0 < 1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ)) :
    (1 + l * ((Fintype.card ι : ℝ) / d + δ)) ^ (d - 1)
        * (1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ))
      ≤ (1 + l • gramM u).det := by
  rw [det_eq_prod_ev]
  have h := window_lower (ev u) (m := (Fintype.card ι : ℝ) / d) (δ := δ) hl hδ
    (by rw [Fintype.card_fin]; exact hd) (sum_ev_dev u hd hu)
    (by rw [sum_ev_dev_sq u hd hu]; simp only [Fintype.card_fin]; linarith)
    (by simpa using hB)
  simpa using h

/-! ### 5. The Quotient-LP certificate and the determinant pinch -/

/-- Normalised degree-2 zonal polynomial `P₂^{(d)}(t) = (d t² - 1)/(d - 1)`. -/
noncomputable def P2 (d : ℕ) (t : ℝ) : ℝ := (d * t ^ 2 - 1) / (d - 1)

theorem sum_P2 (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) :
    ((d:ℝ) - 1) / d * ∑ i, ∑ j, P2 d (gramM u i j)
      = ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d:ℝ) ≠ 0 := by linarith
  have h1 : (d:ℝ) - 1 ≠ 0 := by linarith
  rw [frame_deficit u (by omega) hu]
  have : ∀ i j, P2 d (gramM u i j) = (d:ℝ) / (d - 1) * gramM u i j ^ 2 - 1 / (d - 1) := by
    intro i j; unfold P2; field_simp
  simp_rw [this, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- **Master identity** (exact slack of the Quotient-LP bound).
`f = c₀ + c₁ t + c₂ P₂ + r`; `r` collects the zonal terms of degree `≥ 3`. -/
theorem lp_master_identity (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) {f r : ℝ → ℝ} {c0 c1 c2 : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t + c2 * P2 d t + r t) :
    (Fintype.card ι : ℝ) * f 1 - c0 * (Fintype.card ι : ℝ) ^ 2
      = c1 * ‖∑ i, u i‖ ^ 2
        + c2 * (d / (d - 1)) *
          ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2
        + ∑ i, ∑ j, r (gramM u i j) + ∑ i, ∑ j ∈ univ.erase i, -f (gramM u i j) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d:ℝ) ≠ 0 := by linarith
  have h1 : (d:ℝ) - 1 ≠ 0 := by linarith
  rw [← sum_P2 u hd hu, ← sum_gram u]
  have hdiag : ∑ i, ∑ j ∈ univ.erase i, -f (gramM u i j)
      = (Fintype.card ι : ℝ) * f 1 - ∑ i, ∑ j, f (gramM u i j) := by
    have : ∀ i, ∑ j ∈ univ.erase i, -f (gramM u i j) = f 1 - ∑ j, f (gramM u i j) := by
      intro i
      rw [sum_neg_distrib, ← Finset.add_sum_erase univ (fun j => f (gramM u i j)) (mem_univ i),
        gramM_self u hu]; ring
    simp_rw [this, sum_sub_distrib]; simp
  rw [hdiag]
  simp_rw [hf, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

variable {u}

/-- **LP slack controls tightness**: any certificate with `c₂ > 0` bounds the distance of the frame
operator from the scalar operator `(N/d) I`. -/
theorem lp_slack_frame (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) {f r : ℝ → ℝ} {c0 c1 c2 : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t + c2 * P2 d t + r t) (hc1 : 0 ≤ c1) (hc2 : 0 < c2)
    (hr : 0 ≤ ∑ i, ∑ j, r (gramM u i j)) (hneg : ∀ i j, i ≠ j → f (gramM u i j) ≤ 0) :
    ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2
      ≤ ((d:ℝ) - 1) / d * (Fintype.card ι * (f 1 - c0 * Fintype.card ι) / c2) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  have hd0 : (0:ℝ) < d := by linarith
  have hid := lp_master_identity u hd hu hf
  set D := ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2
  have h2 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, -f (gramM u i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j hj =>
      neg_nonneg.2 (hneg i j (ne_of_mem_erase hj).symm)
  have h3 : 0 ≤ c1 * ‖∑ i, u i‖ ^ 2 := by positivity
  have h4 : c2 * (d / (d - 1)) * D ≤ Fintype.card ι * f 1 - c0 * (Fintype.card ι : ℝ) ^ 2 := by
    linarith
  have h5 : D = ((d:ℝ) - 1) / d * (c2 * (d / (d - 1)) * D / c2) := by field_simp
  rw [h5]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hc2.le) (by positivity)
  linarith

/-- **Quotient-LP (Delsarte) bound**, recovered from the master identity. -/
theorem lp_bound (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) {f r : ℝ → ℝ} {c0 c1 c2 : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t + c2 * P2 d t + r t) (hc0 : 0 < c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hr : 0 ≤ ∑ i, ∑ j, r (gramM u i j)) (hneg : ∀ i j, i ≠ j → f (gramM u i j) ≤ 0)
    [Nonempty ι] : (Fintype.card ι : ℝ) ≤ f 1 / c0 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hid := lp_master_identity u hd hu hf
  have h2 : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, -f (gramM u i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j hj =>
      neg_nonneg.2 (hneg i j (ne_of_mem_erase hj).symm)
  have h3 : 0 ≤ c1 * ‖∑ i, u i‖ ^ 2 := by positivity
  have h4 : 0 ≤ c2 * (d / (d - 1)) *
      ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _)
  rw [le_div_iff₀ hc0]
  have h5 : 0 ≤ (Fintype.card ι : ℝ) * (f 1 - c0 * Fintype.card ι) := by nlinarith
  have := nonneg_of_mul_nonneg_right h5 hN
  linarith

/-- **LP–determinant pinch** (bridge theorem). If `δ² = N (f(1) - c₀ N)/(d² c₂)` then the many-body
potential `det(I + l G)` is squeezed between the two-level value and the tight-frame value. -/
theorem lp_det_pinch {l δ : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1)
    {f r : ℝ → ℝ} {c0 c1 c2 : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t + c2 * P2 d t + r t) (hc1 : 0 ≤ c1) (hc2 : 0 < c2)
    (hr : 0 ≤ ∑ i, ∑ j, r (gramM u i j)) (hneg : ∀ i j, i ≠ j → f (gramM u i j) ≤ 0)
    (hδ2 : (d:ℝ) ^ 2 * c2 * δ ^ 2 = Fintype.card ι * (f 1 - c0 * Fintype.card ι))
    (hB : 0 < 1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ)) :
    (1 + l * ((Fintype.card ι : ℝ) / d + δ)) ^ (d - 1)
        * (1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ)) ≤ (1 + l • gramM u).det
      ∧ (1 + l • gramM u).det ≤ (1 + l * ((Fintype.card ι : ℝ) / d)) ^ d := by
  have hd0 : 0 < d := by omega
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  refine ⟨det_lower_window u hl hδ hd0 hu ?_ hB, det_upper u hd0 hu (posDef_of_nonneg u hl.le)⟩
  have h := lp_slack_frame hd hu hf hc1 hc2 hr hneg
  rw [frame_deficit u hd0 hu, ← hδ2] at h
  have : ((d:ℝ) - 1) / d * ((d:ℝ) ^ 2 * c2 * δ ^ 2 / c2) = d * (d - 1) * δ ^ 2 := by field_simp
  linarith

/-- **Coherence sandwich.** Pairwise `|⟨u_i,u_j⟩| ≤ s`, any `N`, any `d ≥ 1`. -/
theorem coherence_det_lower {l δ s : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hu : ∀ i, ‖u i‖ = 1) (hs : ∀ i j, i ≠ j → |gramM u i j| ≤ s)
    (hδ2 : (d:ℝ) * (d - 1) * δ ^ 2
      = Fintype.card ι * (1 + (Fintype.card ι - 1) * s ^ 2) - (Fintype.card ι : ℝ) ^ 2 / d)
    (hB : 0 < 1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ)) :
    (1 + l * ((Fintype.card ι : ℝ) / d + δ)) ^ (d - 1)
        * (1 + l * ((Fintype.card ι : ℝ) / d - (d - 1) * δ)) ≤ (1 + l • gramM u).det := by
  refine det_lower_window u hl hδ hd hu ?_ hB
  have hrow : ∀ i, ∑ j, gramM u i j ^ 2 ≤ 1 + (Fintype.card ι - 1) * s ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase univ (fun j => gramM u i j ^ 2) (mem_univ i), gramM_self u hu]
    have h1 : ∑ j ∈ univ.erase i, gramM u i j ^ 2 ≤ ∑ j ∈ univ.erase i, s ^ 2 :=
      sum_le_sum fun j hj => sq_le_sq' (by linarith [(abs_le.1 (hs i j (ne_of_mem_erase hj).symm)).1])
        (abs_le.1 (hs i j (ne_of_mem_erase hj).symm)).2
    have hc : ((#(univ.erase i) : ℕ) : ℝ) = Fintype.card ι - 1 := by
      rw [card_erase_of_mem (mem_univ i), Nat.cast_sub, card_univ]
      · simp
      · rw [card_univ]; exact Fintype.card_pos_iff.2 ⟨i⟩
    rw [sum_const, nsmul_eq_mul, hc] at h1
    linarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => hrow i
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  linarith
end Config


/-! ### 6. Obtuse blocks: Bessel constant `2k` and the lower determinant bound -/

section Obtuse
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (u : ι → EuclideanSpace ℝ (Fin d))

theorem norm_sq_comb (s : Finset ι) (x : ι → ℝ) :
    ‖∑ i ∈ s, x i • u i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, x i * x j * gramM u i j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, gramM_apply]; ring

/-- An obtuse family has Bessel constant `2`. -/
theorem obtuse_bessel (hu : ∀ i, ‖u i‖ = 1) (s : Finset ι)
    (hob : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → gramM u i j ≤ 0) (x : ι → ℝ) :
    ‖∑ i ∈ s, x i • u i‖ ^ 2 ≤ 2 * ∑ i ∈ s, x i ^ 2 := by
  have h1 := norm_sq_comb u s x
  have h2 := norm_sq_comb u s (fun i => |x i|)
  have h3 : 0 ≤ ‖∑ i ∈ s, |x i| • u i‖ ^ 2 := by positivity
  have h4 : ∑ i ∈ s, ∑ j ∈ s, x i * x j * gramM u i j
      + ∑ i ∈ s, ∑ j ∈ s, |x i| * |x j| * gramM u i j ≤ 2 * ∑ i ∈ s, x i ^ 2 := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← Finset.add_sum_erase s _ hi]
    have h5 : ∑ j ∈ s.erase i, (x i * x j * gramM u i j + |x i| * |x j| * gramM u i j) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      have hg := hob i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      have hx : 0 ≤ x i * x j + |x i| * |x j| := by
        rw [← abs_mul]; linarith [neg_abs_le (x i * x j)]
      rw [← add_mul]; exact mul_nonpos_of_nonneg_of_nonpos hx hg
    have h6 : |x i| * |x i| = x i ^ 2 := by rw [abs_mul_abs_self]; ring
    rw [gramM_self u hu, h6]; linarith
  linarith

/-- `k` obtuse blocks: Bessel constant `2k`. -/
theorem blocks_bessel {k : ℕ} (hu : ∀ i, ‖u i‖ = 1) (c : ι → Fin k)
    (hob : ∀ i j, i ≠ j → c i = c j → gramM u i j ≤ 0) (x : ι → ℝ) :
    ‖∑ i, x i • u i‖ ^ 2 ≤ 2 * k * ∑ i, x i ^ 2 := by
  have e1 : ∑ i, x i • u i = ∑ q : Fin k, ∑ i ∈ univ.filter (fun i => c i = q), x i • u i :=
    (sum_fiberwise univ c _).symm
  have e2 : ∑ i, x i ^ 2 = ∑ q : Fin k, ∑ i ∈ univ.filter (fun i => c i = q), x i ^ 2 :=
    (sum_fiberwise univ c _).symm
  rw [e1, e2]
  calc ‖∑ q : Fin k, ∑ i ∈ univ.filter (fun i => c i = q), x i • u i‖ ^ 2
      ≤ (∑ q : Fin k, ‖∑ i ∈ univ.filter (fun i => c i = q), x i • u i‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ #(univ : Finset (Fin k)) *
          ∑ q : Fin k, ‖∑ i ∈ univ.filter (fun i => c i = q), x i • u i‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ k * ∑ q : Fin k, (2 * ∑ i ∈ univ.filter (fun i => c i = q), x i ^ 2) := by
        rw [card_univ, Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (Nat.cast_nonneg k)
        refine obtuse_bessel u hu _ (fun i hi j hj hij => hob i j hij ?_) x
        rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
    _ = _ := by rw [← mul_sum]; ring

/-- A Bessel constant bounds the spectrum of the frame operator. -/
theorem ev_le_of_bessel {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : ι → ℝ, ‖∑ i, x i • u i‖ ^ 2 ≤ B * ∑ i, x i ^ 2) (a : Fin d) : ev u a ≤ B := by
  set hS := (frameOp_psd u).isHermitian
  set v := hS.eigenvectorBasis a with hv
  have hSv : frameOp u *ᵥ ⇑v = ev u a • ⇑v := by
    have := hS.mulVec_eigenvectorBasis a; simpa [hv, ev] using this
  have hv1 : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 a
  set x : ι → ℝ := fun i => inner ℝ (u i) v with hx
  have e1 : ∑ i, x i • u i = ev u a • v := by
    ext b
    have h1 := congrFun hSv b
    simp only [Matrix.mulVec, dotProduct, frameOp_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h1]
    simp only [hx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, x i ^ 2 = ev u a := by
    have h1 : inner ℝ (∑ i, x i • u i) v = ev u a := by
      rw [e1, real_inner_smul_left, real_inner_self_eq_norm_sq, hv1]; norm_num
    rw [sum_inner] at h1
    rw [← h1]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  have h := hB x
  rw [e1, e2, norm_smul, hv1, mul_one, Real.norm_eq_abs, sq_abs] at h
  rcases (ev_nonneg u a).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB0
  · rw [pow_two] at h; exact le_of_mul_le_mul_right h h0

/-- Concavity (chord) bound turning a Bessel constant into a determinant lower bound, on the
whole domain `1 + l B > 0`. -/
theorem det_lower_of_bessel {l B : ℝ} (hB0 : 0 < B) (hl : 0 < 1 + l * B) (hu : ∀ i, ‖u i‖ = 1)
    (hB : ∀ x : ι → ℝ, ‖∑ i, x i • u i‖ ^ 2 ≤ B * ∑ i, x i ^ 2) :
    (Fintype.card ι : ℝ) / B * Real.log (1 + l * B) ≤ Real.log (1 + l • gramM u).det := by
  have hle := ev_le_of_bessel u hB0.le hB
  have hpt : ∀ a, 0 < 1 + l * ev u a ∧
      ev u a / B * Real.log (1 + l * B) ≤ Real.log (1 + l * ev u a) := by
    intro a
    have h0 := ev_nonneg u a
    have hw1 : ev u a / B ≤ 1 := (div_le_one hB0).2 (hle a)
    have hw0 : 0 ≤ ev u a / B := div_nonneg h0 hB0.le
    have e : (1 - ev u a / B) * 1 + ev u a / B * (1 + l * B) = 1 + l * ev u a := by
      field_simp; ring
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (one_pos (α := ℝ)))
      (Set.mem_Ioi.2 hl) (sub_nonneg.2 hw1) hw0 (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
    rw [e] at hc
    refine ⟨?_, hc⟩
    rw [← e]
    rcases hw0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : 0 ≤ (1 - ev u a / B) * 1 := by linarith
      have := mul_pos h hl
      linarith
  rw [det_eq_prod_ev, Real.log_prod (fun a _ => (hpt a).1.ne'), ← sum_ev u hu, sum_div, sum_mul]
  exact sum_le_sum fun a _ => (hpt a).2

/-- **Multi-block obtuse determinant bound**:
`(1 + 2k l)^N ≤ det(I + l G)^{2k}` for a union of `k ≥ 1` obtuse blocks, for all `l > -1/(2k)`. -/
theorem blocks_det_lower {k : ℕ} {l : ℝ} (hk : 0 < k) (hl : 0 < 1 + l * (2 * k))
    (hu : ∀ i, ‖u i‖ = 1) (c : ι → Fin k)
    (hob : ∀ i j, i ≠ j → c i = c j → gramM u i j ≤ 0) :
    (Fintype.card ι : ℝ) / (2 * k) * Real.log (1 + l * (2 * k))
      ≤ Real.log (1 + l • gramM u).det :=
  det_lower_of_bessel u (by positivity) hl hu (blocks_bessel u hu c hob)

/-- Multi-block orthoplex bound `N ≤ 2 k d`. -/
theorem blocks_card_le {k : ℕ} (hu : ∀ i, ‖u i‖ = 1) (c : ι → Fin k)
    (hob : ∀ i j, i ≠ j → c i = c j → gramM u i j ≤ 0) :
    (Fintype.card ι : ℝ) ≤ 2 * k * d := by
  have h := sum_le_sum fun a (_ : a ∈ univ) =>
    ev_le_of_bessel u (by positivity) (blocks_bessel u hu c hob) a
  rw [sum_ev u hu] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-! ### 7. One obtuse block: exact LP identity and cross-polytope rigidity -/

/-- Exact slack identity for the certificate `f(t) = t(1+t)`. No sign hypothesis is used. -/
theorem orthoplex_identity (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1) :
    ∑ a, ∑ b, (frameOp u a b - if a = b then (Fintype.card ι : ℝ) / d else 0) ^ 2
        + ‖∑ i, u i‖ ^ 2 + ∑ i, ∑ j ∈ univ.erase i, -(gramM u i j * (1 + gramM u i j))
      = (Fintype.card ι : ℝ) * (2 * d - Fintype.card ι) / d := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [frame_deficit u hd hu, ← sum_gram u]
  have : ∀ i, ∑ j ∈ univ.erase i, -(gramM u i j * (1 + gramM u i j))
      = 2 - (∑ j, gramM u i j + ∑ j, gramM u i j ^ 2) := by
    intro i
    rw [← sum_add_distrib, ← Finset.add_sum_erase univ _ (mem_univ i), gramM_self u hu,
      sum_neg_distrib]
    have : ∑ j ∈ univ.erase i, gramM u i j * (1 + gramM u i j)
        = ∑ j ∈ univ.erase i, (gramM u i j + gramM u i j ^ 2) :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring
  simp_rw [this, sum_sub_distrib, sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

theorem neg_one_le_gram (hu : ∀ i, ‖u i‖ = 1) (i j : ι) : -1 ≤ gramM u i j := by
  have := abs_real_inner_le_norm (u i) (u j)
  rw [hu i, hu j, ← gramM_apply] at this
  linarith [(abs_le.1 (by simpa using this : |gramM u i j| ≤ 1)).1]

/-- **Cross-polytope rigidity**: `2d` obtuse unit vectors have `S = 2 I`, zero centroid, and all
off-diagonal inner products in `{0, -1}`. -/
theorem crosspolytope_rigid (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1)
    (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) (hN : Fintype.card ι = 2 * d) :
    frameOp u = (2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ ∑ i, u i = 0
      ∧ ∀ i j, i ≠ j → gramM u i j = 0 ∨ gramM u i j = -1 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hid := orthoplex_identity u hd hu
  have hN' : (Fintype.card ι : ℝ) = 2 * d := by exact_mod_cast hN
  rw [hN', sub_self, mul_zero, zero_div, mul_div_cancel_right₀ _ hd'] at hid
  have h1 : ∀ a ∈ univ, 0 ≤ ∑ b, (frameOp u a b - if a = b then (2:ℝ) else 0) ^ 2 :=
    fun a _ => sum_nonneg fun b _ => sq_nonneg _
  have h2 : 0 ≤ ‖∑ i, u i‖ ^ 2 := by positivity
  have h3' : ∀ i, ∀ j ∈ univ.erase i, 0 ≤ -(gramM u i j * (1 + gramM u i j)) := by
    intro i j hj
    have a1 := hob i j (ne_of_mem_erase hj).symm
    have a2 := neg_one_le_gram u hu i j
    nlinarith
  have h3 : ∀ i ∈ univ, 0 ≤ ∑ j ∈ univ.erase i, -(gramM u i j * (1 + gramM u i j)) :=
    fun i _ => sum_nonneg (h3' i)
  have s1 := sum_nonneg h1
  have s3 := sum_nonneg h3
  refine ⟨?_, ?_, ?_⟩
  · have z := (sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
    ext a b
    have h4 := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).1 (z a (mem_univ a)) b
      (mem_univ b)
    have h5 := pow_eq_zero_iff (two_ne_zero) |>.1 h4
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    linarith
  · have : ‖∑ i, u i‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  · intro i j hij
    have z := (sum_eq_zero_iff_of_nonneg h3).1 (by linarith)
    have h4 := (sum_eq_zero_iff_of_nonneg (h3' i)).1 (z i (mem_univ i)) j
      (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
    rcases mul_eq_zero.1 (neg_eq_zero.1 h4) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- **Quantitative stability**: `2d` unit vectors with pairwise inner products `≤ s` are within
`2d(2d-1)s(1+s)` (squared Frobenius plus squared centroid) of the cross-polytope moments. -/
theorem crosspolytope_stable {s : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hu : ∀ i, ‖u i‖ = 1)
    (hob : ∀ i j, i ≠ j → gramM u i j ≤ s) (hN : Fintype.card ι = 2 * d) :
    ∑ a, ∑ b, (frameOp u a b - if a = b then (2:ℝ) else 0) ^ 2 + ‖∑ i, u i‖ ^ 2
      ≤ 2 * d * (2 * d - 1) * (s * (1 + s)) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hid := orthoplex_identity u hd hu
  have hN' : (Fintype.card ι : ℝ) = 2 * d := by exact_mod_cast hN
  rw [hN', sub_self, mul_zero, zero_div, mul_div_cancel_right₀ _ hd'] at hid
  have h1 : ∀ i, -((2 * d - 1) * (s * (1 + s)))
      ≤ ∑ j ∈ univ.erase i, -(gramM u i j * (1 + gramM u i j)) := by
    intro i
    have h2 : ∑ _j ∈ univ.erase i, -(s * (1 + s))
        ≤ ∑ j ∈ univ.erase i, -(gramM u i j * (1 + gramM u i j)) := by
      refine sum_le_sum fun j hj => ?_
      have a1 := hob i j (ne_of_mem_erase hj).symm
      have a2 := neg_one_le_gram u hu i j
      nlinarith
    have hc : ((#(univ.erase i) : ℕ) : ℝ) = 2 * d - 1 := by
      rw [card_erase_of_mem (mem_univ i), Nat.cast_sub, card_univ]
      · rw [hN']; simp
      · rw [card_univ]; exact Fintype.card_pos_iff.2 ⟨i⟩
    rw [sum_const, nsmul_eq_mul, hc] at h2
    linarith
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_const, card_univ, nsmul_eq_mul, hN'] at h3
  linarith
end Obtuse


/-! ### 8. The concave profile `φ(r) = r log(1 + l (1 + 1/r))` and its LP-dual tangent line -/

/-- log-determinant of a regular simplex block of dimension `r`. -/
noncomputable def phi (l r : ℝ) : ℝ := r * Real.log (1 + l * (1 + 1 / r))

theorem phi_arg_pos {l x : ℝ} (hl : 0 < l) (hx : 0 < x) : 0 < 1 + l * (1 + 1 / x) := by positivity

theorem phi_concave {l : ℝ} (hl : 0 < l) : ConcaveOn ℝ (Set.Ioi 0) (phi l) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx : (0:ℝ) < x := hx
  have hy : (0:ℝ) < y := hy
  simp only [smul_eq_mul]
  have hz : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h hx; have := mul_nonneg hb hy.le; linarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (phi_arg_pos hl hx))
    (Set.mem_Ioi.2 (phi_arg_pos hl hy))
    (div_nonneg (mul_nonneg ha hx.le) hz.le) (div_nonneg (mul_nonneg hb hy.le) hz.le)
    (by field_simp)
  simp only [smul_eq_mul] at hc
  have e : a * x / (a * x + b * y) * (1 + l * (1 + 1 / x)) + b * y / (a * x + b * y) * (1 + l * (1 + 1 / y))
      = 1 + l * (1 + 1 / (a * x + b * y)) := by
    field_simp
    have : a = 1 - b := by linarith
    rw [this]; ring
  rw [e] at hc
  have h2 := mul_le_mul_of_nonneg_left hc hz.le
  unfold phi
  calc _ = (a * x + b * y) * (a * x / (a * x + b * y) * Real.log (1 + l * (1 + 1 / x))
        + b * y / (a * x + b * y) * Real.log (1 + l * (1 + 1 / y))) := by field_simp
    _ ≤ _ := h2

/-- Slope of the certificate line through `q`, `q+1`. -/
noncomputable def beta (l q : ℝ) : ℝ := phi l (q + 1) - phi l q
/-- Intercept of the certificate line through `q`, `q+1`. -/
noncomputable def alpha (l q : ℝ) : ℝ := phi l q - q * beta l q

/-- The line lies above `φ` at every positive integer. -/
theorem phi_le_line {l : ℝ} (hl : 0 < l) {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    phi l r ≤ alpha l q + beta l q * r := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hq1 : (0:ℝ) < (q:ℝ) + 1 := by linarith
  unfold alpha
  rcases lt_trichotomy r q with h | h | h
  · have h' : (r:ℝ) < q := by exact_mod_cast h
    have := (phi_concave hl).slope_anti_adjacent (Set.mem_Ioi.2 hr') (Set.mem_Ioi.2 hq1) h'
      (by linarith : (q:ℝ) < q + 1)
    rw [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at this
    unfold beta; linarith
  · subst h; linarith
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · have : (r:ℝ) = q + 1 := by rw [← h1]; push_cast; ring
      rw [this]; unfold beta; linarith
    · have h' : (q:ℝ) + 1 < r := by exact_mod_cast h1
      have := (phi_concave hl).slope_anti_adjacent (Set.mem_Ioi.2 hq') (Set.mem_Ioi.2 hr')
        (by linarith : (q:ℝ) < q + 1) h'
      rw [add_sub_cancel_left, div_one, div_le_iff₀ (by linarith)] at this
      unfold beta; linarith

/-- Orthonormal directions are dominated by the line. -/
theorem log_le_beta {l q : ℝ} (hl : 0 < l) (hq : 0 < q) : Real.log (1 + l) ≤ beta l q := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (phi_arg_pos hl hq))
    (Set.mem_Ioi.2 (by linarith : 0 < 1 + l)) (by positivity : 0 ≤ q / (q + 1))
    (by positivity : 0 ≤ 1 / (q + 1)) (by field_simp)
  simp only [smul_eq_mul] at hc
  have e : q / (q + 1) * (1 + l * (1 + 1 / q)) + 1 / (q + 1) * (1 + l)
      = 1 + l * (1 + 1 / (q + 1)) := by field_simp; ring
  rw [e] at hc
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ q + 1)
  have e2 : (q + 1) * (q / (q + 1) * Real.log (1 + l * (1 + 1 / q)) + 1 / (q + 1) * Real.log (1 + l))
      = q * Real.log (1 + l * (1 + 1 / q)) + Real.log (1 + l) := by field_simp
  rw [e2] at h2
  unfold beta phi; linarith

/-- An extra dependent component never helps. -/
theorem alpha_le_beta {l q : ℝ} (hl : 0 < l) (hq : 0 < q) : alpha l q ≤ beta l q := by
  have hw : q * (q + 2) / (q + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (phi_arg_pos hl hq))
    (Set.mem_Ioi.2 (one_pos (α := ℝ))) (by positivity : 0 ≤ q * (q + 2) / (q + 1) ^ 2)
    (sub_nonneg.2 hw) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hc
  have e : q * (q + 2) / (q + 1) ^ 2 * (1 + l * (1 + 1 / q)) + (1 - q * (q + 2) / (q + 1) ^ 2) * 1
      = 1 + l * (1 + 1 / (q + 1)) := by field_simp; ring
  rw [e] at hc
  have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (q + 1) ^ 2)
  have e2 : (q + 1) ^ 2 * (q * (q + 2) / (q + 1) ^ 2 * Real.log (1 + l * (1 + 1 / q)))
      = (q + 2) * phi l q := by unfold phi; field_simp
  have e3 : (q + 1) ^ 2 * Real.log (1 + l * (1 + 1 / (q + 1))) = (q + 1) * phi l (q + 1) := by
    unfold phi; ring
  rw [e2, e3] at h2
  unfold alpha beta; linarith


/-! ### 9. Obtuse configurations: decomposition and the Turán-balanced determinant bound -/

section Turan
universe v
variable {d : ℕ}

/-- The orthogonality graph complement is connected: no proper splitting into orthogonal parts. -/
def Indecomposable {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ A : Finset ι, A.Nonempty → A ≠ univ → ∃ i ∈ A, ∃ j ∉ A, gramM u i j ≠ 0

section one
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → EuclideanSpace ℝ (Fin d)}

/-- In an indecomposable obtuse family every linear dependency has full support. -/
theorem dependency_full_support (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) (hind : Indecomposable u)
    {x : ι → ℝ} (hx : ∑ i, x i • u i = 0) (hx0 : x ≠ 0) : ∀ i, x i ≠ 0 := by
  have hy : ∑ i, |x i| • u i = 0 := by
    have h1 := norm_sq_comb u univ x
    have h2 := norm_sq_comb u univ (fun i => |x i|)
    rw [hx, norm_zero] at h1
    have h3 : ∑ i, ∑ j, |x i| * |x j| * gramM u i j ≤ ∑ i, ∑ j, x i * x j * gramM u i j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [abs_mul_abs_self]
      · have := hob i j hij
        have h4 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
        exact mul_le_mul_of_nonpos_right h4 this
    have h5 : ‖∑ i, |x i| • u i‖ ^ 2 ≤ 0 := by rw [h2]; linarith
    have h6 := le_antisymm h5 (by positivity)
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h6)
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0⟩ := hcon
  obtain ⟨i, hi, j, hj, hne⟩ := hind (univ.filter fun i => x i ≠ 0)
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
      exact ⟨i, by simpa using hi⟩)
    (by intro h; have := h ▸ mem_univ j0; simp [hj0] at this)
  simp only [mem_filter, mem_univ, true_and, not_not] at hi hj
  have h1 : ∑ m, |x m| * gramM u m j = 0 := by
    have : inner ℝ (∑ i, |x i| • u i) (u j) = (0:ℝ) := by rw [hy, inner_zero_left]
    rw [sum_inner] at this
    rw [← this]
    exact sum_congr rfl fun m _ => by rw [real_inner_smul_left, gramM_apply]
  have h2 : ∀ m ∈ univ, |x m| * gramM u m j ≤ 0 := by
    intro m _
    rcases eq_or_ne m j with rfl | hmj
    · simp [hj]
    · exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hob m j hmj)
  have h3 := (sum_eq_zero_iff_of_nonpos h2).1 h1 i (mem_univ i)
  rcases mul_eq_zero.1 h3 with h | h
  · exact hi (abs_eq_zero.1 h)
  · exact hne h

/-- Hence the span has codimension at most one in `ℝ^ι`. -/
theorem card_le_finrank_add_one (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) (hind : Indecomposable u) :
    Fintype.card ι ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ u)
  rw [Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card] at h
  have hker : Module.finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ u)) ≤ 1 := by
    by_cases hz : ∀ v : LinearMap.ker (Fintype.linearCombination ℝ u), v = 0
    · exact finrank_le_one 0 fun w => ⟨0, by rw [hz w]; simp⟩
    · push Not at hz
      obtain ⟨v, hv⟩ := hz
      have hv1 : ∑ i, (v : ι → ℝ) i • u i = 0 := by
        have := v.2; rwa [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
      have hv0 : (v : ι → ℝ) ≠ 0 := fun h => hv (Subtype.ext h)
      have hsupp := dependency_full_support hob hind hv1 hv0
      obtain ⟨i0, _⟩ := Function.ne_iff.1 hv0
      refine finrank_le_one v fun w => ⟨(w : ι → ℝ) i0 / (v : ι → ℝ) i0, ?_⟩
      by_contra hne
      set y := w - ((w : ι → ℝ) i0 / (v : ι → ℝ) i0) • v with hy
      have hy0 : (y : ι → ℝ) ≠ 0 := fun h => hne (sub_eq_zero.1 (Subtype.ext h)).symm
      have hy1 : ∑ i, (y : ι → ℝ) i • u i = 0 := by
        have := y.2; rwa [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
      apply dependency_full_support hob hind hy1 hy0 i0
      have := hsupp i0
      simp [hy, div_mul_cancel₀ _ this]
  omega

theorem gram_one_add_posDef {l : ℝ} (hl : 0 ≤ l) (u : ι → EuclideanSpace ℝ (Fin d)) :
    (1 + l • gramM u).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((gramM_psd u).smul hl)

/-- Component bound: an indecomposable obtuse family satisfies the certificate inequality. -/
theorem component_bound {l : ℝ} (hl : 0 < l) {al be : ℝ} (hbe : Real.log (1 + l) ≤ be)
    (hab : al ≤ be) (hline : ∀ r : ℕ, 1 ≤ r → phi l r ≤ al + be * r)
    (hu : ∀ i, ‖u i‖ = 1) (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) (hind : Indecomposable u) :
    Real.log (1 + l • gramM u).det ≤ be * Fintype.card ι
      - (be - al) * (Fintype.card ι - Module.finrank ℝ (Submodule.span ℝ (Set.range u))) := by
  have hG := gramM_psd u
  have hdet := det_one_add_smul_eq_prod hG.isHermitian l
  have hnn := hG.eigenvalues_nonneg
  have hpos : ∀ i, 0 < 1 + l * hG.isHermitian.eigenvalues i := fun i => by
    have := mul_nonneg hl.le (hnn i); linarith
  have hsum : ∑ i, hG.isHermitian.eigenvalues i = Fintype.card ι := by
    rw [← trace_eq_sum, trace_gramM u hu]
  rcases isEmpty_or_nonempty ι with he | hne
  · have := mul_nonneg (sub_nonneg.2 hab)
      (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (Submodule.span ℝ (Set.range u))))
    simp only [Matrix.det_isEmpty, Real.log_one, Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    linarith
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  have hNr : (0:ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hlogl : 0 < Real.log (1 + l) := Real.log_pos (by linarith)
  by_cases hli : LinearIndependent ℝ u
  · -- independent: Hadamard
    have hr : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = Fintype.card ι :=
      finrank_span_eq_card hli
    rw [hr, sub_self, mul_zero, sub_zero]
    have h := prod_le_pow_of_sum univ hG.isHermitian.eigenvalues (fun i _ => hpos i) univ_nonempty hsum
    rw [← hdet, card_univ, div_self hNr.ne', mul_one] at h
    calc Real.log (1 + l • gramM u).det ≤ Real.log ((1 + l) ^ Fintype.card ι) :=
          Real.log_le_log (gram_one_add_posDef hl.le u).det_pos h
      _ = Fintype.card ι * Real.log (1 + l) := Real.log_pow _ _
      _ ≤ _ := by rw [mul_comm]; gcongr
  · -- dependent: one zero eigenvalue
    have hrank := card_le_finrank_add_one hob hind
    have hrank' : (Fintype.card ι : ℝ) - Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 1 := by
      have : (Fintype.card ι : ℝ) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) + 1 := by
        exact_mod_cast hrank
      linarith
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨x, hx, i1, hi1⟩ := hli
    have hx0 : x ≠ 0 := fun h => hi1 (by simp [h])
    have hdet0 : (gramM u).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨x, hx0, ?_⟩
      ext i
      have : inner ℝ (u i) (∑ j, x j • u j) = (0:ℝ) := by rw [hx, inner_zero_right]
      rw [inner_sum] at this
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      exact sum_congr rfl fun j _ => by rw [real_inner_smul_right, gramM_apply]; ring
    have hprod0 : ∏ i, hG.isHermitian.eigenvalues i = 0 := by
      have := hG.isHermitian.det_eq_prod_eigenvalues
      rw [hdet0] at this; simpa using this.symm
    obtain ⟨i0, _, hi0⟩ := prod_eq_zero_iff.1 hprod0
    -- at least two vectors
    have hN2 : 2 ≤ Fintype.card ι := by
      by_contra hlt
      have h1 : Fintype.card ι = 1 := by omega
      obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 h1
      have hs : ∑ i, x i • u i = x i1 • u i1 := by
        refine Fintype.sum_eq_single i1 fun j hj => absurd ?_ hj
        rw [ha j, ha i1]
      rw [hs] at hx
      rcases smul_eq_zero.1 hx with h | h
      · exact hi1 h
      · have := hu i1; rw [h, norm_zero] at this; exact zero_ne_one this
    have hcard : #(univ.erase i0) = Fintype.card ι - 1 := by
      rw [card_erase_of_mem (mem_univ i0), card_univ]
    have hse : (univ.erase i0).Nonempty := by rw [← card_pos, hcard]; omega
    have hsum' : ∑ i ∈ univ.erase i0, hG.isHermitian.eigenvalues i = Fintype.card ι := by
      rw [← hsum, ← Finset.add_sum_erase univ _ (mem_univ i0), hi0, zero_add]
    have h := prod_le_pow_of_sum (univ.erase i0) hG.isHermitian.eigenvalues
      (fun i _ => hpos i) hse hsum'
    have hdet' : (1 + l • gramM u).det
        = ∏ i ∈ univ.erase i0, (1 + l * hG.isHermitian.eigenvalues i) := by
      rw [hdet, ← Finset.mul_prod_erase univ _ (mem_univ i0), hi0, mul_zero, add_zero, one_mul]
    rw [← hdet', hcard] at h
    have hrr : ((Fintype.card ι - 1 : ℕ) : ℝ) = Fintype.card ι - 1 := by
      rw [Nat.cast_sub hN]; simp
    have hr0 : (0:ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      have : 0 < Fintype.card ι - 1 := by omega
      exact_mod_cast this
    have earg : (Fintype.card ι : ℝ) / ((Fintype.card ι - 1 : ℕ) : ℝ)
        = 1 + 1 / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [eq_comm, ← sub_eq_zero]; field_simp; rw [hrr]; ring
    have hlin := hline (Fintype.card ι - 1) (by omega)
    calc Real.log (1 + l • gramM u).det
        ≤ Real.log ((1 + l * ((Fintype.card ι : ℝ) / ((Fintype.card ι - 1 : ℕ) : ℝ)))
            ^ (Fintype.card ι - 1)) :=
          Real.log_le_log (gram_one_add_posDef hl.le u).det_pos h
      _ = phi l ((Fintype.card ι - 1 : ℕ) : ℝ) := by rw [Real.log_pow, earg]; rfl
      _ ≤ al + be * ((Fintype.card ι - 1 : ℕ) : ℝ) := hlin
      _ ≤ _ := by
          rw [hrr]
          have := mul_le_mul_of_nonneg_left hrank' (sub_nonneg.2 hab)
          linarith
end one

/-- The determinant splits over orthogonal parts. -/
theorem gram_det_split {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → EuclideanSpace ℝ (Fin d))
    (l : ℝ) (A : Finset ι) (hz : ∀ i ∈ A, ∀ j ∉ A, gramM u i j = 0) :
    (1 + l • gramM u).det = (1 + l • gramM (fun i : {i // i ∈ A} => u i)).det
      * (1 + l • gramM (fun i : {i // i ∉ A} => u i)).det := by
  have eA : Matrix.toSquareBlockProp (1 + l • gramM u) (fun i => i ∈ A)
      = 1 + l • gramM (fun i : {i // i ∈ A} => u i) := by
    ext i j
    simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Subtype.ext_iff, gramM_apply]
  have eB : Matrix.toSquareBlockProp (1 + l • gramM u) (fun i => i ∉ A)
      = 1 + l • gramM (fun i : {i // i ∉ A} => u i) := by
    ext i j
    simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Subtype.ext_iff, gramM_apply]
  rw [Matrix.twoBlockTriangular_det' (1 + l • gramM u) (fun i => i ∈ A), eA, eB]
  · congr!
  · intro i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hij, hz i hi j hj]

/-- Dimensions of orthogonal parts add. -/
theorem finrank_split {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → EuclideanSpace ℝ (Fin d))
    (A : Finset ι) (hz : ∀ i ∈ A, ∀ j ∉ A, gramM u i j = 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∈ A} => u i))
        + Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∉ A} => u i))
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
  have hort : Submodule.span ℝ (Set.range fun i : {i // i ∈ A} => u i)
      ⟂ Submodule.span ℝ (Set.range fun i : {i // i ∉ A} => u i) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [← gramM_apply u i j]; exact hz i i.2 j j.2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range fun i : {i // i ∈ A} => u i))
    (Submodule.span ℝ (Set.range fun i : {i // i ∉ A} => u i))
  rw [hort.disjoint.eq_bot, finrank_bot, add_zero] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩

/-- **Certificate theorem** for all obtuse families, by orthogonal splitting: if a line
`al + be * r` dominates `phi l` at the positive integers, then
`log det (I + l G) ≤ be N - (be - al) (N - dim span u)`. -/
theorem obtuse_certificate {l : ℝ} (hl : 0 < l) {al be : ℝ} (hbe : Real.log (1 + l) ≤ be)
    (hab : al ≤ be) (hline : ∀ r : ℕ, 1 ≤ r → phi l r ≤ al + be * r) (n : ℕ) :
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (u : ι → EuclideanSpace ℝ (Fin d)),
      Fintype.card ι = n → (∀ i, ‖u i‖ = 1) → (∀ i j, i ≠ j → gramM u i j ≤ 0) →
      Real.log (1 + l • gramM u).det ≤ be * Fintype.card ι
        - (be - al) * (Fintype.card ι - Module.finrank ℝ (Submodule.span ℝ (Set.range u))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι _ _ u hn hu hob
    by_cases hind : Indecomposable u
    · exact component_bound hl hbe hab hline hu hob hind
    unfold Indecomposable at hind
    push Not at hind
    obtain ⟨A, hA, hAu, hz⟩ := hind
    have hcardsum : Fintype.card {i // i ∈ A} + Fintype.card {i // i ∉ A} = Fintype.card ι := by
      rw [Fintype.card_subtype_compl]
      exact Nat.add_sub_cancel' (Fintype.card_subtype_le _)
    obtain ⟨a0, ha0⟩ := hA
    have hBne : ∃ b, b ∉ A := by
      by_contra h; push Not at h; exact hAu (eq_univ_iff_forall.2 h)
    obtain ⟨b0, hb0⟩ := hBne
    have hcA : 0 < Fintype.card {i // i ∈ A} := Fintype.card_pos_iff.2 ⟨⟨a0, ha0⟩⟩
    have hcB : 0 < Fintype.card {i // i ∉ A} := Fintype.card_pos_iff.2 ⟨⟨b0, hb0⟩⟩
    have ihA := ih _ (by omega) {i // i ∈ A} (fun i => u i) rfl (fun i => hu i)
      (fun i j hij => by
        rw [gramM_apply, ← gramM_apply u]; exact hob _ _ fun h => hij (Subtype.ext h))
    have ihB := ih _ (by omega) {i // i ∉ A} (fun i => u i) rfl (fun i => hu i)
      (fun i j hij => by
        rw [gramM_apply, ← gramM_apply u]; exact hob _ _ fun h => hij (Subtype.ext h))
    rw [gram_det_split u l A hz, Real.log_mul (gram_one_add_posDef hl.le _).det_pos.ne'
      (gram_one_add_posDef hl.le _).det_pos.ne']
    have hc : (Fintype.card {i // i ∈ A} : ℝ) + Fintype.card {i // i ∉ A} = Fintype.card ι := by
      exact_mod_cast hcardsum
    have hr : (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∈ A} => u i)) : ℝ)
        + Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // i ∉ A} => u i))
        ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
      exact_mod_cast finrank_split u A hz
    have := mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hab)
    rw [← hc]
    linarith

/-- **Turán-balanced determinant bound.** `N = d + k` obtuse unit vectors in `ℝ^d`, `d = k q + ρ`,
`q ≥ 1`, `ρ ≤ k`. The right side is the value at `k` mutually orthogonal regular simplices,
`k - ρ` of dimension `q` and `ρ` of dimension `q + 1`. -/
theorem turan_det_upper {l : ℝ} (hl : 0 < l) {k q ρ : ℕ} (hq : 1 ≤ q) (hρ : ρ ≤ k)
    (hd : d = k * q + ρ) {ι : Type v} [Fintype ι] [DecidableEq ι]
    (u : ι → EuclideanSpace ℝ (Fin d)) (hN : Fintype.card ι = d + k) (hu : ∀ i, ‖u i‖ = 1)
    (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) :
    (1 + l • gramM u).det
      ≤ (1 + l * (1 + 1 / (q:ℝ))) ^ (q * (k - ρ)) * (1 + l * (1 + 1 / ((q:ℝ) + 1))) ^ ((q + 1) * ρ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := obtuse_certificate hl (log_le_beta hl hq') (alpha_le_beta hl hq')
    (fun r hr => phi_le_line hl hq hr) _ ι u rfl hu hob
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ d := by
    have := Submodule.finrank_le (Submodule.span ℝ (Set.range u))
    simpa using this
  have hfr' : (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ) ≤ d := by exact_mod_cast hfr
  have h1 := mul_le_mul_of_nonneg_left hfr' (sub_nonneg.2 (alpha_le_beta hl hq'))
  have hN' : (Fintype.card ι : ℝ) = d + k := by exact_mod_cast hN
  have hd' : (d:ℝ) = k * q + ρ := by exact_mod_cast hd
  have h2 : Real.log (1 + l • gramM u).det ≤ (k - ρ) * phi l q + ρ * phi l (q + 1) := by
    refine h.trans ?_
    rw [hN']
    have e : beta l q * (d + k) - (beta l q - alpha l q) * (d + k - d)
        = (k - ρ) * phi l q + ρ * phi l (q + 1) := by
      rw [hd']; unfold alpha beta; ring
    linarith
  have p1 := phi_arg_pos hl hq'
  have p2 := phi_arg_pos hl (by linarith : (0:ℝ) < (q:ℝ) + 1)
  rw [← Real.log_le_log_iff (gram_one_add_posDef hl.le u).det_pos (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  refine h2.trans (le_of_eq ?_)
  unfold phi
  push_cast [Nat.cast_sub hρ]
  ring
end Turan


/-! ### 10. Multi-block Schur complements -/

section Block
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial moment operator `A_j = I + l ∑_{i<j} U_i U_iᵀ`. -/
def partialOp {n : ℕ → ℕ} (l : ℝ) (U : (j : ℕ) → Matrix ι (Fin (n j)) ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  1 + l • ∑ i ∈ range j, U i * (U i)ᵀ

theorem mul_transpose_psd {κ : Type*} [Fintype κ] (V : Matrix ι κ ℝ) : (V * Vᵀ).PosSemidef := by
  have := Matrix.posSemidef_self_mul_conjTranspose V
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem partialOp_posDef {n : ℕ → ℕ} {l : ℝ} (hl : 0 ≤ l) (U : (j : ℕ) → Matrix ι (Fin (n j)) ℝ)
    (j : ℕ) : (partialOp l U j).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_sum _ fun i _ => mul_transpose_psd (U i)).smul hl)

/-- One Schur-complement step. -/
theorem schur_step {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (V : Matrix ι κ ℝ) (l : ℝ) :
    (A + l • (V * Vᵀ)).det = A.det * (1 + l • (Vᵀ * A⁻¹ * V)).det := by
  have h := Matrix.det_add_mul (A := A) (l • V) Vᵀ hA
  rw [Matrix.smul_mul, Matrix.mul_smul] at h
  exact h

/-- **Multi-block Woodbury–Schur chain rule**: `det(I + l ∑_{j<k} U_j U_jᵀ)` is the product of the
determinants of the conditional (Schur-complement) blocks. -/
theorem block_chain {n : ℕ → ℕ} {l : ℝ} (hl : 0 ≤ l) (U : (j : ℕ) → Matrix ι (Fin (n j)) ℝ) (k : ℕ) :
    (partialOp l U k).det
      = ∏ j ∈ range k, (1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j)).det := by
  induction k with
  | zero => simp [partialOp]
  | succ k ih =>
    have e : partialOp l U (k + 1) = partialOp l U k + l • (U k * (U k)ᵀ) := by
      simp [partialOp, sum_range_succ, smul_add, add_assoc]
    rw [e, schur_step (partialOp_posDef hl U k).det_pos.ne'.isUnit, ih, prod_range_succ]

theorem one_le_det_one_add {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ}
    (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  have h := det_one_add_smul_eq_prod hP.isHermitian 1
  rw [one_smul] at h
  rw [h]
  have := Finset.prod_le_prod₀ (s := (univ : Finset κ)) (f := fun _ => (1:ℝ))
    (g := fun i => 1 + 1 * hP.isHermitian.eigenvalues i) (fun _ _ => zero_le_one)
    (fun i _ => by have := hP.eigenvalues_nonneg i; linarith)
  simpa using this

/-- A real positive semidefinite matrix is `Bᴴ * B`. -/
theorem psd_factor {κ : Type*} [Fintype κ] [DecidableEq κ] {C : Matrix κ κ ℝ}
    (hC : C.PosSemidef) : ∃ B : Matrix κ κ ℝ, C = Bᴴ * B := by
  have h := hC.isHermitian.spectral_theorem
  set V := hC.isHermitian.eigenvectorUnitary
  refine ⟨diagonal (fun i => Real.sqrt (hC.isHermitian.eigenvalues i)) * star (V : Matrix κ κ ℝ), ?_⟩
  have e : diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues : κ → ℝ)
      = diagonal (fun i => Real.sqrt (hC.isHermitian.eigenvalues i))
        * diagonal (fun i => Real.sqrt (hC.isHermitian.eigenvalues i)) := by
    rw [diagonal_mul_diagonal]
    congr 1; ext i
    simp [Real.mul_self_sqrt (hC.eigenvalues_nonneg i)]
  conv_lhs => rw [h, Unitary.conjStarAlgAut_apply, e]
  rw [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, diagonal_conjTranspose]
  simp only [star_trivial, Matrix.mul_assoc]

/-- Determinant is monotone in the Loewner order on positive definite matrices. -/
theorem det_le_det_add {κ : Type*} [Fintype κ] [DecidableEq κ] {A C : Matrix κ κ ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) : A.det ≤ (A + C).det := by
  obtain ⟨B, rfl⟩ := psd_factor hC
  have h := Matrix.det_add_mul (A := A) Bᴴ B hA.det_pos.ne'.isUnit
  rw [h]
  have h1 : (B * A⁻¹ * Bᴴ).PosSemidef := hA.inv.posSemidef.mul_mul_conjTranspose_same B
  have := one_le_det_one_add h1
  nlinarith [hA.det_pos]

/-- `I - (I + P)⁻¹ ⪰ 0`. -/
theorem one_sub_inv_psd {P : Matrix ι ι ℝ} (hP : P.PosSemidef) : (1 - (1 + P)⁻¹).PosSemidef := by
  have hA : (1 + P).PosDef := Matrix.PosDef.one.add_posSemidef hP
  have hu : IsUnit (1 + P).det := hA.det_pos.ne'.isUnit
  have h1 : (P + P * P).PosSemidef := by
    refine hP.add ?_
    have := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP.isHermitian.eq] at this
  have h2 := h1.conjTranspose_mul_mul_same (1 + P)⁻¹
  rw [hA.inv.isHermitian.eq] at h2
  have e : (1 + P)⁻¹ * (P + P * P) * (1 + P)⁻¹ = 1 - (1 + P)⁻¹ := by
    have e1 : P + P * P = (1 + P) * ((1 + P) - 1) := by noncomm_ring
    rw [e1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rwa [e] at h2

/-- Conditioning on earlier blocks can only decrease the block determinant. -/
theorem conditional_le {n : ℕ → ℕ} {l : ℝ} (hl : 0 ≤ l) (U : (j : ℕ) → Matrix ι (Fin (n j)) ℝ)
    (j : ℕ) : (1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j)).det
      ≤ (1 + l • ((U j)ᵀ * U j)).det := by
  have hR := (partialOp_posDef hl U j).inv.posSemidef
  have hP : (l • ∑ i ∈ range j, U i * (U i)ᵀ).PosSemidef :=
    (Matrix.posSemidef_sum _ fun i _ => mul_transpose_psd (U i)).smul hl
  have h1 := one_sub_inv_psd hP
  have h2 := (h1.conjTranspose_mul_mul_same (U j)).smul hl
  have h3 := (hR.conjTranspose_mul_mul_same (U j)).smul hl
  rw [conjTranspose_eq_transpose_of_trivial] at h2 h3
  have h4 := det_le_det_add (Matrix.PosDef.one.add_posSemidef h3) h2
  have e : (1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j))
      + l • ((U j)ᵀ * (1 - (1 + l • ∑ i ∈ range j, U i * (U i)ᵀ)⁻¹) * U j)
      = 1 + l • ((U j)ᵀ * U j) := by
    unfold partialOp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub]; abel
  rwa [e] at h4

/-- **Multi-block Fischer inequality** for frames. -/
theorem block_fischer {n : ℕ → ℕ} {l : ℝ} (hl : 0 ≤ l) (U : (j : ℕ) → Matrix ι (Fin (n j)) ℝ)
    (k : ℕ) : (partialOp l U k).det ≤ ∏ j ∈ range k, (1 + l • ((U j)ᵀ * U j)).det := by
  rw [block_chain hl U k]
  refine prod_le_prod₀ (fun j _ => ?_) (fun j _ => conditional_le hl U j)
  have hR := (partialOp_posDef hl U j).inv.posSemidef
  have h3 := (hR.conjTranspose_mul_mul_same (U j)).smul hl
  rw [conjTranspose_eq_transpose_of_trivial] at h3
  exact (Matrix.PosDef.one.add_posSemidef h3).det_pos.le

/-- **Resolvent trace duality**: `tr (I_N + l UᵀU)⁻¹ = N - d + tr (I_d + l UUᵀ)⁻¹`. -/
theorem resolvent_trace {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix ι κ ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    ((1 + l • (Vᵀ * V))⁻¹).trace
      = (Fintype.card κ : ℝ) - Fintype.card ι + ((1 + l • (V * Vᵀ))⁻¹).trace := by
  set A := 1 + l • (V * Vᵀ) with hA
  have hu : IsUnit A.det :=
    (Matrix.PosDef.one.add_posSemidef ((mul_transpose_psd V).smul hl)).det_pos.ne'.isUnit
  have e : (1 + l • (Vᵀ * V))⁻¹ = 1 - l • (Vᵀ * A⁻¹ * V) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : l • (V * Vᵀ) = A - 1 := by rw [hA]; abel
    have h2 : (l • (Vᵀ * V)) * (l • (Vᵀ * A⁻¹ * V)) = l • (Vᵀ * ((A - 1) * A⁻¹) * V) := by
      rw [← h1]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, h2, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      smul_sub]
    abel
  have h3 : (l • (Vᵀ * A⁻¹ * V)).trace = (Fintype.card ι : ℝ) - (A⁻¹).trace := by
    have h1 : l • (V * Vᵀ) = A - 1 := by rw [hA]; abel
    rw [trace_smul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← trace_smul,
      ← Matrix.mul_smul, h1, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, trace_sub,
      trace_one]
  rw [e, trace_sub, trace_one, h3]; ring
end Block


/-! ### 11. Sharp multi-block Schur-complement bound for obtuse blocks -/

section Nested
variable {d : ℕ}

theorem frameOp_le_of_bessel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : ι → ℝ, ‖∑ i, x i • u i‖ ^ 2 ≤ B * ∑ i, x i ^ 2) :
    (B • (1 : Matrix (Fin d) (Fin d) ℝ) - frameOp u).PosSemidef := by
  have hle := ev_le_of_bessel u hB0 hB
  have h := (frameOp_psd u).isHermitian.spectral_theorem
  set V := (frameOp_psd u).isHermitian.eigenvectorUnitary
  have e1 : diagonal (fun a => B - ev u a) = B • (1 : Matrix (Fin d) (Fin d) ℝ)
      - diagonal (RCLike.ofReal ∘ (frameOp_psd u).isHermitian.eigenvalues : Fin d → ℝ) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [ev]
    · simp [hab]
  have e : B • (1 : Matrix (Fin d) (Fin d) ℝ) - frameOp u
      = (V : Matrix (Fin d) (Fin d) ℝ) * diagonal (fun a => B - ev u a)
        * (V : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h2 : Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) V
        (diagonal (fun a => B - ev u a)) = B • (1 : Matrix (Fin d) (Fin d) ℝ) - frameOp u := by
      rw [e1, map_sub, map_smul, map_one, ← h]
    rw [← h2, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rw [e]
  exact (Matrix.PosSemidef.diagonal fun a => sub_nonneg.2 (hle a)).mul_mul_conjTranspose_same _

/-- If `A ≻ 0` and `A ⪯ c⁻¹ I` then `A⁻¹ ⪰ c I`. -/
theorem inv_sub_smul_psd {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hM : (1 - c • A).PosSemidef) : (A⁻¹ - c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hu : IsUnit A.det := hA.det_pos.ne'.isUnit
  have h1 := hA.inv.posSemidef.mul_mul_conjTranspose_same (1 - c • A)
  rw [hM.isHermitian.eq] at h1
  have h2 := h1.add (hM.smul hc)
  have e : (1 - c • A) * A⁻¹ * (1 - c • A) + c • (1 - c • A) = A⁻¹ - c • 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hu,
      Matrix.smul_mul, Matrix.one_mul]
    abel
  rwa [e] at h2

/-- **Sharp multi-block Schur bound.** For obtuse blocks `U_0, U_1, …` of sizes `n_j`,
`log det (I + l ∑_{j<k} U_j U_jᵀ) ≥ ∑_{j<k} (n_j/2) log ((1+2(j+1)l)/(1+2jl))`;
each summand is the bound for the conditional Schur-complement block. -/
theorem nested_blocks_lower {n : ℕ → ℕ} {l : ℝ} (hl : 0 ≤ l)
    (u : (j : ℕ) → Fin (n j) → EuclideanSpace ℝ (Fin d)) (hu : ∀ j i, ‖u j i‖ = 1)
    (hob : ∀ j, ∀ a b, a ≠ b → gramM (u j) a b ≤ 0) (k : ℕ) :
    ∑ j ∈ range k, (n j : ℝ) / 2 * Real.log ((1 + 2 * (j + 1) * l) / (1 + 2 * j * l))
      ≤ Real.log (partialOp l (fun j => synth (u j)) k).det := by
  set U : (j : ℕ) → Matrix (Fin d) (Fin (n j)) ℝ := fun j => synth (u j) with hU
  have hB : ∀ j, ∀ x : Fin (n j) → ℝ, ‖∑ i, x i • u j i‖ ^ 2 ≤ 2 * ∑ i, x i ^ 2 := fun j x =>
    obtuse_bessel (u j) (hu j) univ (fun a _ b _ hab => hob j a b hab) x
  -- conditional blocks
  have key : ∀ j, 0 < (1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j)).det ∧
      (n j : ℝ) / 2 * Real.log ((1 + 2 * (j + 1) * l) / (1 + 2 * j * l))
        ≤ Real.log (1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j)).det := by
    intro j
    have hA := partialOp_posDef hl U j
    have hpos : 0 < 1 + 2 * (j:ℝ) * l := by positivity
    set c : ℝ := (1 + 2 * (j:ℝ) * l)⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 hpos
    have hM : (1 - c • partialOp l U j).PosSemidef := by
      have h1 : (∑ i ∈ range j, ((2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - U i * (U i)ᵀ)).PosSemidef :=
        Matrix.posSemidef_sum _ fun i _ => frameOp_le_of_bessel (u i) (by norm_num) (hB i)
      have h2 := h1.smul (mul_nonneg hc0.le hl)
      have e : (c * l) • ∑ i ∈ range j, ((2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - U i * (U i)ᵀ)
          = 1 - c • partialOp l U j := by
        rw [sum_sub_distrib, sum_const, card_range, partialOp, smul_sub, smul_add]
        have e2 : (c * l) • j • (2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) = (1 - c) • 1 := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
          congr 1; rw [hc]; field_simp; ring
        rw [e2, sub_smul, one_smul, smul_smul]; abel
      rwa [e] at h2
    have hD := inv_sub_smul_psd hA hc0.le hM
    have h3 := (hD.conjTranspose_mul_mul_same (U j)).smul hl
    rw [conjTranspose_eq_transpose_of_trivial] at h3
    have hpd := gram_one_add_posDef (mul_nonneg hl hc0.le) (u j)
    have h4 := det_le_det_add hpd h3
    have e : (1 + (l * c) • gramM (u j)) + l • ((U j)ᵀ * ((partialOp l U j)⁻¹ - c • 1) * U j)
        = 1 + l • ((U j)ᵀ * (partialOp l U j)⁻¹ * U j) := by
      have : gramM (u j) = (U j)ᵀ * U j := rfl
      rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        smul_sub, smul_smul]; abel
    rw [e] at h4
    refine ⟨hpd.det_pos.trans_le h4, ?_⟩
    have h5 := det_lower_of_bessel (u j) (l := l * c) (B := 2) (by norm_num) (by positivity) (hu j) (hB j)
    rw [Fintype.card_fin] at h5
    have e3 : 1 + l * c * 2 = (1 + 2 * ((j:ℝ) + 1) * l) / (1 + 2 * j * l) := by
      rw [hc]; field_simp; ring
    rw [e3] at h5
    exact h5.trans (Real.log_le_log hpd.det_pos h4)
  rw [block_chain hl U k, Real.log_prod (fun j _ => (key j).1.ne')]
  exact sum_le_sum fun j _ => (key j).2
end Nested

/-! ### 12. Attainment and the minimal gap -/

section Attain
variable {d : ℕ}

/-- The cross-polytope. -/
noncomputable def crossPoly (d : ℕ) : Fin d ⊕ Fin d → EuclideanSpace ℝ (Fin d) :=
  Sum.elim (fun i => EuclideanSpace.single i 1) (fun i => -EuclideanSpace.single i 1)

theorem crossPoly_norm (i : Fin d ⊕ Fin d) : ‖crossPoly d i‖ = 1 := by
  rcases i with i | i <;> simp [crossPoly]

theorem crossPoly_obtuse (i j : Fin d ⊕ Fin d) (h : i ≠ j) : gramM (crossPoly d) i j ≤ 0 := by
  rw [gramM_apply]
  rcases i with i | i <;> rcases j with j | j
  · have : i ≠ j := fun e => h (by rw [e])
    simp [crossPoly, EuclideanSpace.inner_single_left, this]
  · by_cases e : i = j <;> simp [crossPoly, EuclideanSpace.inner_single_left, e]
  · by_cases e : i = j <;> simp [crossPoly, EuclideanSpace.inner_single_left, e]
  · have : i ≠ j := fun e => h (by rw [e])
    simp [crossPoly, EuclideanSpace.inner_single_left, this]

/-- The upper bound, the Turán bound (`k = d`, `q = 1`, `ρ = 0`) and the lower bound
`(1+2l)^{N/2}` are all attained by the cross-polytope. -/
theorem crossPoly_det (hd : 0 < d) {l : ℝ} (hl : 0 < l) :
    (1 + l • gramM (crossPoly d)).det = (1 + 2 * l) ^ d := by
  have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp; ring
  have hS := (crosspolytope_rigid (crossPoly d) hd crossPoly_norm crossPoly_obtuse hcard).1
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm : ((Fintype.card (Fin d ⊕ Fin d) : ℕ) : ℝ) / d = 2 := by
    rw [hcard]; push_cast; field_simp
  have h := (det_upper_eq_iff (crossPoly d) hl.ne' hd crossPoly_norm
    (posDef_of_nonneg _ hl.le)).2 (by rw [hm]; exact hS)
  rw [h, hm]; ring

/-- **Minimal rank obstruction** `(d, N) = (3, 5)`: five obtuse unit vectors in `ℝ³` stay strictly
below the Welch/LP value `(1 + 5l/3)³`. -/
theorem five_obtuse_in_R3 {l : ℝ} (hl : 0 < l) (u : Fin 5 → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i, ‖u i‖ = 1) (hob : ∀ i j, i ≠ j → gramM u i j ≤ 0) :
    (1 + l • gramM u).det ≤ (1 + 2 * l) * (1 + 3 / 2 * l) ^ 2
      ∧ (1 + 2 * l) * (1 + 3 / 2 * l) ^ 2 < (1 + 5 / 3 * l) ^ 3 := by
  constructor
  · have h := turan_det_upper hl (k := 2) (q := 1) (ρ := 1) (d := 3) le_rfl (by norm_num) (by norm_num)
      u (by simp) hu hob
    norm_num at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · have h2 : 0 < l ^ 2 := by positivity
    have h3 : 0 < l ^ 3 := by positivity
    nlinarith
end Attain

end SphericalSchurLP
