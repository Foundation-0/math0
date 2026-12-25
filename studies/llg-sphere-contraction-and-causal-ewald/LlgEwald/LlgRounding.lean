import LlgEwald.CayleyStep
import LlgEwald.Rounding

/-!
# Families 1 + 2 combined: what rounding stability does and does not say about LLG

* `llgMap` is the LLG–Cayley step on `EuclideanSpace ℝ (Fin 3)`.
* Obstructions: it is not a contraction of the whole sphere (both poles are fixed), nor of any
  ambient neighbourhood of the pole (the radial direction is neutral); a radially biased rounding
  therefore drifts linearly without bound.
* Positive result: on a cap of the sphere it contracts towards the pole, and any perturbed step
  that maps the sphere to itself (e.g. `Q1.15` rounding followed by renormalisation) has a
  depth-independent error bound.
-/

namespace LlgEwald

open Matrix Filter Topology

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The LLG–Cayley step for the field `H = η n`, as a self-map of Euclidean space. -/
noncomputable def llgMap (h γ α η : ℝ) (n : E3) (s : E3) : E3 :=
  WithLp.toLp 2 (llgStep h γ α (η • n.ofLp) s.ofLp)

theorem norm_sq_ofLp (v : E3) : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := norm_toLp_sq v.ofLp

theorem ofLp_unit {n : E3} (hn : ‖n‖ = 1) : n.ofLp ⬝ᵥ n.ofLp = 1 := by
  rw [← norm_sq_ofLp, hn, one_pow]

theorem dist_sq_ofLp (x y : E3) :
    dist x y ^ 2 = (x.ofLp - y.ofLp) ⬝ᵥ (x.ofLp - y.ofLp) := by
  rw [dist_eq_norm, norm_sq_ofLp]; rfl

/-- Every nonzero field has the form `H = η n` used below, with `η = ‖H‖` and `‖n‖ = 1`. -/
theorem field_polar {H : E3} (hH : H ≠ 0) :
    0 < ‖H‖ ∧ ‖(‖H‖⁻¹ • H : E3)‖ = 1 ∧ H = ‖H‖ • (‖H‖⁻¹ • H) := by
  have h := norm_pos_iff.2 hH
  exact ⟨h, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne'],
    by rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]⟩

/-- The step preserves the Euclidean norm exactly. -/
theorem llgMap_norm (h γ α η : ℝ) (n s : E3) : ‖llgMap h γ α η n s‖ = ‖s‖ :=
  (norm_toLp_eq_iff _ s.ofLp).2 (llgStep_normSq _ _ _ _ _)

/-- Every point of the field axis is fixed, whatever its length: the radial direction is
neutral. -/
theorem llgMap_axis_fixed (h γ α η : ℝ) (n : E3) (c : ℝ) :
    llgMap h γ α η n (c • n) = c • n := by
  have h1 : llgStep h γ α (η • n.ofLp) (c • n.ofLp) = c • n.ofLp := by
    rw [llgStep_eq_poleStep, poleStep, rodrigues]
    simp [cross_self]
  rw [llgMap, WithLp.ofLp_smul, h1]
  rfl

/-- **Obstruction 1**: no `q < 1` makes the step a `q`-contraction of the unit sphere, since both
poles `±n` are fixed. Theorem 2.2 can only be applied on a cap. -/
theorem llgMap_not_contraction_sphere (h γ α η : ℝ) {n : E3} (hn : ‖n‖ = 1) :
    ¬ ∃ q < 1, ∀ x ∈ Metric.sphere (0 : E3) 1, ∀ y ∈ Metric.sphere (0 : E3) 1,
      dist (llgMap h γ α η n x) (llgMap h γ α η n y) ≤ q * dist x y := by
  rintro ⟨q, hq, H⟩
  have h1 := H n (by simp [hn]) (-n) (by simp [hn])
  have e1 : llgMap h γ α η n n = n := by simpa using llgMap_axis_fixed h γ α η n 1
  have e2 : llgMap h γ α η n (-n) = -n := by simpa using llgMap_axis_fixed h γ α η n (-1)
  rw [e1, e2] at h1
  have hpos : 0 < dist n (-n) := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ n, norm_smul, hn]; norm_num
  nlinarith

/-- **Obstruction 2**: no `q < 1` makes the step a `q`-contraction of any ambient ball around the
pole, because the radial direction is neutral. -/
theorem llgMap_not_contraction_ambient (h γ α η : ℝ) {n : E3} (hn : ‖n‖ = 1) {r : ℝ}
    (hr : 0 < r) :
    ¬ ∃ q < 1, ∀ x ∈ Metric.closedBall n r, ∀ y ∈ Metric.closedBall n r,
      dist (llgMap h γ α η n x) (llgMap h γ α η n y) ≤ q * dist x y := by
  rintro ⟨q, hq, H⟩
  have hd : dist ((1 + r) • n) n = r := by
    rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, hn,
      Real.norm_of_nonneg hr.le, mul_one]
  have h1 := H ((1 + r) • n) (by rw [Metric.mem_closedBall, hd]) n (by simp [hr.le])
  have e1 : llgMap h γ α η n n = n := by simpa using llgMap_axis_fixed h γ α η n 1
  rw [llgMap_axis_fixed, e1, hd] at h1
  nlinarith

/-- **Obstruction 3**: a rounding error of size `δ` with a constant outward bias drifts off the
sphere by exactly `K δ` after `K` steps. Without renormalisation there is no depth-independent
bound, even though the exact step preserves the sphere. -/
theorem llgMap_radial_drift (h γ α η : ℝ) {n : E3} (hn : ‖n‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ s, dist (llgMap h γ α η n s + δ • n) (llgMap h γ α η n s) = δ) ∧
    ∀ K : ℕ, dist ((fun s => llgMap h γ α η n s + δ • n)^[K] n) ((llgMap h γ α η n)^[K] n)
      = K * δ := by
  have e1 : llgMap h γ α η n n = n := by simpa using llgMap_axis_fixed h γ α η n 1
  constructor
  · intro s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_of_nonneg hδ, mul_one]
  · intro K
    have hK : (fun s => llgMap h γ α η n s + δ • n)^[K] n = (1 + K * δ) • n := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [llgMap_axis_fixed]
        rw [← add_smul]
        congr 1
        push_cast
        ring
    rw [hK, Function.iterate_fixed e1, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left,
      norm_smul, hn, Real.norm_of_nonneg (by positivity), mul_one]

/-- The contraction factor (not squared) on the cap of chordal radius `r` about the pole. -/
noncomputable def qCap (h γ α η r : ℝ) : ℝ :=
  Real.sqrt (rhoCap (h * γ * η / 2) (h * α * η / 2) (1 - r ^ 2 / 2))

theorem qCap_nonneg (h γ α η r : ℝ) : 0 ≤ qCap h γ α η r := Real.sqrt_nonneg _

theorem qCap_lt_one {h γ α η r : ℝ} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h)
    (hh2 : h < 2 / (α * η)) (hr0 : 0 ≤ r) (hr : r < 2) : qCap h γ α η r < 1 := by
  have hb1 : h * α * η / 2 < 1 := by
    have := (lt_div_iff₀ (mul_pos hα hη)).1 hh2
    linarith
  rw [qCap, Real.sqrt_lt' one_pos, one_pow]
  exact rhoCap_lt_one (by positivity) hb1 (by nlinarith)

/-- **Theorem 1.4 (discrete, nonlinear)**: on the cap of chordal radius `r < 2` the step contracts
the distance to the pole by at least `qCap < 1`. -/
theorem llgMap_cap_contraction {h γ α η r : ℝ} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h)
    (hh2 : h < 2 / (α * η)) (hr0 : 0 ≤ r) (hr : r < 2) {n s : E3} (hn : ‖n‖ = 1)
    (hs : ‖s‖ = 1) (hsr : dist s n ≤ r) :
    dist (llgMap h γ α η n s) n ≤ qCap h γ α η r * dist s n := by
  have hb1 : h * α * η / 2 < 1 := by
    have := (lt_div_iff₀ (mul_pos hα hη)).1 hh2
    linarith
  have hb : 0 < h * α * η / 2 := by positivity
  have hn' := ofLp_unit hn
  have hs' := ofLp_unit hs
  have hz1 := (sphere_dot_bounds hn' hs').2
  have hd := dist_sq_ofLp s n
  have hz : 1 - r ^ 2 / 2 ≤ s.ofLp ⬝ᵥ n.ofLp := by
    rw [sphere_dist_sq hn' hs'] at hd
    have := pow_le_pow_left₀ dist_nonneg hsr 2
    linarith
  have h0 : -1 ≤ 1 - r ^ 2 / 2 := by nlinarith
  have hrho := rho_le_rhoCap (a := h * γ * η / 2) hb hb1 h0 hz hz1
  have hcap := rhoCap_nonneg (a := h * γ * η / 2) hb (hz.trans hz1) h0
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (qCap_nonneg _ _ _ _ _) dist_nonneg), mul_pow, qCap,
    Real.sq_sqrt hcap, dist_sq_ofLp, dist_sq_ofLp, llgMap, llgStep_eq_poleStep,
    poleStep_dist_sq _ _ hn' hs']
  exact mul_le_mul_of_nonneg_right hrho (dot_self_nonneg _)

/-- **Depth-independent rounding bound for LLG.** Let `G` be any perturbed step that maps the unit
sphere to itself and is `δ`-close to the exact step on the cap of radius `r < 2`, with
`δ ≤ (1 - q) r`, `q = qCap`. Then every orbit starting in the cap stays in it and is within
`qᴷ d(s, n) + δ/(1-q)` of the pole for every depth `K`. -/
theorem llg_rounded_orbit_uniform {h γ α η r δ : ℝ} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h)
    (hh2 : h < 2 / (α * η)) (hr0 : 0 ≤ r) (hr : r < 2) {n s : E3} (hn : ‖n‖ = 1) {G : E3 → E3}
    (hGs : ∀ x : E3, ‖x‖ = 1 → ‖G x‖ = 1)
    (hG : ∀ x : E3, ‖x‖ = 1 → dist x n ≤ r → dist (G x) (llgMap h γ α η n x) ≤ δ)
    (hδ : δ ≤ (1 - qCap h γ α η r) * r) (hs : ‖s‖ = 1) (hsr : dist s n ≤ r) (K : ℕ) :
    dist (G^[K] s) n ≤ r ∧
      dist (G^[K] s) n ≤ qCap h γ α η r ^ K * dist s n + δ / (1 - qCap h γ α η r) :=
  star_contraction_perturbed (S := {x : E3 | ‖x‖ = 1}) (F := llgMap h γ α η n)
    (qCap_nonneg _ _ _ _ _) (qCap_lt_one hα hη hh hh2 hr0 hr) hGs
    (fun _ hx hxr => llgMap_cap_contraction hα hη hh hh2 hr0 hr hn hx hxr) hG hδ hs hsr K

/-! ### `Q1.15` rounding followed by renormalisation -/

/-- Renormalising at most doubles the distance to a unit vector. -/
theorem normalize_dist_le {x y : E3} (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    ‖(‖y‖⁻¹ • y : E3)‖ = 1 ∧ dist (‖y‖⁻¹ • y) x ≤ 2 * dist y x := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne'], ?_⟩
  have h1 : dist (‖y‖⁻¹ • y) y = |‖x‖ - ‖y‖| := by
    have : (‖y‖⁻¹ • y - y : E3) = (‖y‖⁻¹ - 1) • y := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← abs_of_pos hy', ← abs_mul,
      abs_of_pos hy', sub_mul, inv_mul_cancel₀ hy'.ne', one_mul, hx]
  have h2 : |‖x‖ - ‖y‖| ≤ dist y x := by
    rw [dist_comm, dist_eq_norm]; exact abs_norm_sub_norm_le x y
  calc _ ≤ dist (‖y‖⁻¹ • y) y + dist y x := dist_triangle _ _ _
    _ ≤ 2 * dist y x := by rw [h1]; linarith

/-- Coordinatewise `Q1.15` rounding of a vector. -/
noncomputable def roundVec (x : E3) : E3 := WithLp.toLp 2 fun i => roundQ115 (x.ofLp i)

/-- On the unit sphere, `Q1.15` rounding moves a point by at most `√3 · 2⁻¹⁵`. -/
theorem roundVec_dist_le {x : E3} (hx : ‖x‖ = 1) :
    dist (roundVec x) x ≤ Real.sqrt 3 * (2 : ℝ)⁻¹ ^ 15 := by
  have hx' := ofLp_unit hx
  have hc : ∀ i, x.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one, pow_two, ← hx']
    exact Finset.single_le_sum (f := fun j => x.ofLp j * x.ofLp j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hi : ∀ i, (roundQ115 (x.ofLp i) - x.ofLp i) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ 15) ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_roundQ115_sub_le (hc i)) 2
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by norm_num), dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _i : Fin 3, ((2 : ℝ)⁻¹ ^ 15) ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp

/-- The renormalised `Q1.15` LLG step. -/
noncomputable def llgMapQ115 (h γ α η : ℝ) (n s : E3) : E3 :=
  ‖roundVec (llgMap h γ α η n s)‖⁻¹ • roundVec (llgMap h γ α η n s)

theorem roundVec_ne_zero {x : E3} (hx : ‖x‖ = 1) : roundVec x ≠ 0 := by
  intro h0
  have h1 := roundVec_dist_le hx
  rw [h0, dist_comm, dist_zero_right, hx] at h1
  have h2 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 * (2 : ℝ)⁻¹ ^ 15 ≤ 2 * (2 : ℝ)⁻¹ ^ 15 := by gcongr
  norm_num at h3 h1
  linarith

/-- **`Q1.15` LLG with renormalisation is stable at every depth**, with
`δ = 2√3 · 2⁻¹⁵`. -/
theorem q115_llg_uniform {h γ α η r : ℝ} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h)
    (hh2 : h < 2 / (α * η)) (hr0 : 0 ≤ r) (hr : r < 2) {n s : E3} (hn : ‖n‖ = 1)
    (hδ : 2 * (Real.sqrt 3 * (2 : ℝ)⁻¹ ^ 15) ≤ (1 - qCap h γ α η r) * r)
    (hs : ‖s‖ = 1) (hsr : dist s n ≤ r) (K : ℕ) :
    dist ((llgMapQ115 h γ α η n)^[K] s) n ≤ r ∧
      dist ((llgMapQ115 h γ α η n)^[K] s) n ≤ qCap h γ α η r ^ K * dist s n +
        2 * (Real.sqrt 3 * (2 : ℝ)⁻¹ ^ 15) / (1 - qCap h γ α η r) := by
  have hu : ∀ x : E3, ‖x‖ = 1 → ‖llgMap h γ α η n x‖ = 1 := fun x hx => by rw [llgMap_norm, hx]
  refine llg_rounded_orbit_uniform hα hη hh hh2 hr0 hr hn
    (fun x hx => (normalize_dist_le (hu x hx) (roundVec_ne_zero (hu x hx))).1)
    (fun x hx _ => ?_) hδ hs hsr K
  refine (normalize_dist_le (hu x hx) (roundVec_ne_zero (hu x hx))).2.trans ?_
  have := roundVec_dist_le (hu x hx)
  linarith

end LlgEwald
