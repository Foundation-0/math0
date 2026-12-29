import Mathlib

/-!
# Contractive rank-one factors

`rankOne u τ = 1 - τ u uᴴ` for arbitrary `u` and `τ`, and `factor u r φ = rankOne u (1 - r e^{iφ})`.
For a unit vector `u` the factor multiplies `u` by `r e^{iφ}` and fixes the orthogonal complement.

The Hermitian inner product `⟨u, v⟩` is `star u ⬝ᵥ v`, conjugate-linear in the first argument.
-/

namespace SpinorWY

open Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `1 - τ u uᴴ`. No condition on `u` or `τ`. -/
def rankOne (u : ι → ℂ) (τ : ℂ) : Matrix ι ι ℂ := 1 - τ • vecMulVec u (star u)

/-- `r e^{iφ}`. -/
noncomputable def polar (r φ : ℝ) : ℂ := r * Complex.exp (φ * Complex.I)

/-- `H(u; r, φ) = 1 - (1 - r e^{iφ}) u uᴴ`. -/
noncomputable def factor (u : ι → ℂ) (r φ : ℝ) : Matrix ι ι ℂ := rankOne u (1 - polar r φ)

omit [Fintype ι] in
theorem rankOne_apply (u : ι → ℂ) (τ : ℂ) (i j : ι) :
    rankOne u τ i j = (if i = j then 1 else 0) - τ * (u i * conj (u j)) := by
  simp [rankOne, vecMulVec_apply, Matrix.one_apply]

/-! ### The scalar `r e^{iφ}` -/

theorem polar_mul (r r' φ φ' : ℝ) : polar r φ * polar r' φ' = polar (r * r') (φ + φ') := by
  simp only [polar, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

@[simp] theorem polar_one_zero : polar 1 0 = 1 := by simp [polar]

@[simp] theorem polar_zero_right (r : ℝ) : polar r 0 = r := by simp [polar]

@[simp] theorem polar_zero_left (φ : ℝ) : polar 0 φ = 0 := by simp [polar]

theorem norm_polar (r φ : ℝ) : ‖polar r φ‖ = |r| := by
  simp [polar, Complex.norm_exp_ofReal_mul_I]

theorem conj_polar_mul_self (r φ : ℝ) : conj (polar r φ) * polar r φ = ((r ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', norm_polar, ← Complex.ofReal_pow, sq_abs]

theorem polar_eq_zero {r φ : ℝ} : polar r φ = 0 ↔ r = 0 := by
  rw [← norm_eq_zero, norm_polar, abs_eq_zero]

theorem polar_prod (r φ : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ Finset.range m, polar (r k) (φ k)
      = polar (∏ k ∈ Finset.range m, r k) (∑ k ∈ Finset.range m, φ k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, polar_mul, ← Finset.prod_range_succ,
      ← Finset.sum_range_succ]

/-! ### Eigenstructure -/

theorem rankOne_mulVec (u v : ι → ℂ) (τ : ℂ) :
    rankOne u τ *ᵥ v = v - (τ * (star u ⬝ᵥ v)) • u := by
  ext i
  simp [rankOne, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  ring

/-- `H u = r e^{iφ} u` for a unit vector `u`. -/
theorem factor_mulVec_self {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) :
    factor u r φ *ᵥ u = polar r φ • u := by
  rw [factor, rankOne_mulVec, hu]
  module

/-- `H v = v` for `v` orthogonal to `u`. -/
theorem factor_mulVec_orthogonal {u v : ι → ℂ} (h : star u ⬝ᵥ v = 0) (r φ : ℝ) :
    factor u r φ *ᵥ v = v := by
  rw [factor, rankOne_mulVec, h]
  simp

/-! ### Products along one vector -/

omit [Fintype ι] in
theorem rankOne_conjTranspose (u : ι → ℂ) (τ : ℂ) :
    (rankOne u τ)ᴴ = rankOne u (conj τ) := by
  ext i j
  simp [rankOne, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

theorem rankOne_mul_self (u : ι → ℂ) (σ τ : ℂ) :
    rankOne u σ * rankOne u τ = rankOne u (σ + τ - σ * τ * (star u ⬝ᵥ u)) := by
  have h : vecMulVec u (star u) * vecMulVec u (star u)
      = (star u ⬝ᵥ u) • vecMulVec u (star u) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [rankOne, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h]
  module

/-- Semigroup law: radii multiply and phases add. -/
theorem factor_mul_factor {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r r' φ φ' : ℝ) :
    factor u r φ * factor u r' φ' = factor u (r * r') (φ + φ') := by
  rw [factor, factor, rankOne_mul_self, hu, factor, ← polar_mul]
  congr 1
  ring

omit [Fintype ι] in
@[simp] theorem factor_one_zero (u : ι → ℂ) : factor u 1 0 = 1 := by simp [factor, rankOne]

theorem factor_pow {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) (m : ℕ) :
    factor u r φ ^ m = factor u (r ^ m) (m * φ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, factor_mul_factor hu]; congr 1; push_cast; ring

/-! ### Defect matrix and norm identity -/

/-- `Hᴴ H = 1 - (1 - r²) u uᴴ`. -/
theorem factor_conjTranspose_mul_self {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) :
    (factor u r φ)ᴴ * factor u r φ = rankOne u ((1 - r ^ 2 : ℝ) : ℂ) := by
  rw [factor, rankOne_conjTranspose, rankOne_mul_self, hu]
  congr 1
  have h := conj_polar_mul_self r φ
  rw [map_sub, map_one]
  push_cast at h ⊢
  linear_combination -h

/-- `H Hᴴ = Hᴴ H`: the factors are normal. -/
theorem factor_mul_conjTranspose_self {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) :
    factor u r φ * (factor u r φ)ᴴ = rankOne u ((1 - r ^ 2 : ℝ) : ℂ) := by
  rw [← factor_conjTranspose_mul_self hu r φ, factor, rankOne_conjTranspose, rankOne_mul_self,
    rankOne_mul_self]
  congr 1
  ring

omit [DecidableEq ι] in
theorem norm_sq_eq_dotProduct (v : ι → ℂ) :
    ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  simp [dotProduct, Complex.conj_mul']

/-- `‖H v‖² = ‖v‖² - (1 - r²) |⟨u, v⟩|²` in the Euclidean norm. -/
theorem norm_sq_factor_mulVec {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (factor u r φ *ᵥ v)‖ ^ 2
      = ‖WithLp.toLp 2 v‖ ^ 2 - (1 - r ^ 2) * ‖star u ⬝ᵥ v‖ ^ 2 := by
  have key : star (factor u r φ *ᵥ v) ⬝ᵥ (factor u r φ *ᵥ v)
      = star v ⬝ᵥ (rankOne u ((1 - r ^ 2 : ℝ) : ℂ) *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, factor_conjTranspose_mul_self hu]
  have hc : star v ⬝ᵥ u = conj (star u ⬝ᵥ v) := by
    rw [starRingEnd_apply, ← star_dotProduct_star, star_star, dotProduct_comm]
  have h : ((‖WithLp.toLp 2 (factor u r φ *ᵥ v)‖ ^ 2 : ℝ) : ℂ)
      = ((‖WithLp.toLp 2 v‖ ^ 2 - (1 - r ^ 2) * ‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, key, rankOne_mulVec,
      dotProduct_sub, dotProduct_smul, hc, smul_eq_mul, mul_assoc, Complex.mul_conj']
    push_cast
    ring
  exact_mod_cast h

/-- For `0 ≤ r ≤ 1` the factor is a contraction. -/
theorem norm_factor_mulVec_le {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) (φ : ℝ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (factor u r φ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_factor_mulVec hu]
  have : 0 ≤ (1 - r ^ 2) * ‖star u ⬝ᵥ v‖ ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith

/-! ### Unitarity -/

omit [DecidableEq ι] in
theorem outer_ne_zero {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) : vecMulVec u (star u) ≠ 0 := by
  intro h
  have h' := congrArg (· *ᵥ u) h
  simp only [vecMulVec_mulVec, hu, zero_mulVec] at h'
  have : u = 0 := by simpa using h'
  simp [this] at hu

theorem rankOne_eq_one_iff {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) {τ : ℂ} :
    rankOne u τ = 1 ↔ τ = 0 := by
  simp [rankOne, outer_ne_zero hu]

/-- Without a sign condition on `r`: `H` is an isometry iff `r² = 1`. -/
theorem factor_unitary_iff_sq {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) :
    (factor u r φ)ᴴ * factor u r φ = 1 ↔ r ^ 2 = 1 := by
  rw [factor_conjTranspose_mul_self hu, rankOne_eq_one_iff hu, Complex.ofReal_eq_zero, sub_eq_zero,
    eq_comm]

/-- For `r ≥ 0`: `Hᴴ H = 1` iff `r = 1`. -/
theorem factor_unitary_iff {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    (factor u r φ)ᴴ * factor u r φ = 1 ↔ r = 1 := by
  rw [factor_unitary_iff_sq hu, pow_eq_one_iff_of_nonneg hr two_ne_zero]

/-! ### Real boundary cases -/

omit [Fintype ι] in
/-- `φ = 0`: the factor is `1 - (1 - r) u uᴴ`. -/
theorem factor_zero_phase (u : ι → ℂ) (r : ℝ) :
    factor u r 0 = 1 - ((1 - r : ℝ) : ℂ) • vecMulVec u (star u) := by
  simp [factor, rankOne]

omit [Fintype ι] in
/-- `φ = 0`: Hermitian. -/
theorem factor_zero_phase_isHermitian (u : ι → ℂ) (r : ℝ) : (factor u r 0).IsHermitian := by
  rw [Matrix.IsHermitian, factor, rankOne_conjTranspose]
  simp

/-- `φ = 0`, `r ≥ 0`: positive semidefinite. -/
theorem factor_zero_phase_posSemidef {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) {r : ℝ} (hr : 0 ≤ r) :
    (factor u r 0).PosSemidef := by
  have h : factor u r 0 = (factor u (√r) 0)ᴴ * factor u (√r) 0 := by
    rw [factor_conjTranspose_mul_self hu, Real.sq_sqrt hr, factor]
    simp
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype ι] in
/-- `φ = 0`, `r ≤ 1`: `H ≤ 1` in the Loewner order. -/
theorem one_sub_factor_zero_phase_posSemidef (u : ι → ℂ) {r : ℝ} (hr : r ≤ 1) :
    (1 - factor u r 0).PosSemidef := by
  rw [factor_zero_phase, sub_sub_cancel]
  exact (posSemidef_vecMulVec_self_star u).smul (by exact_mod_cast sub_nonneg.2 hr)

omit [Fintype ι] in
/-- `φ = π`, `r = 1`: the classical Householder reflection `1 - 2 u uᴴ`. -/
theorem factor_one_pi (u : ι → ℂ) :
    factor u 1 Real.pi = 1 - (2 : ℂ) • vecMulVec u (star u) := by
  have h : (1 : ℂ) - polar 1 Real.pi = 2 := by simp [polar]; norm_num
  rw [factor, h, rankOne]

/-! ### Determinant -/

/-- `det (1 - τ u uᴴ) = 1 - τ ⟨u, u⟩` in every finite dimension. -/
theorem det_rankOne (u : ι → ℂ) (τ : ℂ) : (rankOne u τ).det = 1 - τ * (star u ⬝ᵥ u) := by
  have h : rankOne u τ = 1 - replicateCol Unit (τ • u) * replicateRow Unit (star u) := by
    ext i j
    simp [rankOne, vecMulVec_apply, Matrix.mul_apply]
  rw [h, det_one_sub_mul_comm, det_unique]
  simp [Matrix.mul_apply, dotProduct, Finset.mul_sum]

/-- `det H(u; r, φ) = r e^{iφ}` for a unit vector. -/
theorem det_factor {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (r φ : ℝ) :
    (factor u r φ).det = polar r φ := by
  rw [factor, det_rankOne, hu]
  ring

/-! ### Ordered products -/

/-- Chronological product `H_{m-1} ⋯ H_1 H_0`: new factors multiply on the left. -/
def chronProd (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => rankOne (u m) (τ m) * chronProd u τ m

/-- Standard product `H_0 H_1 ⋯ H_{m-1}`: new factors multiply on the right. -/
def stdProd (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => stdProd u τ m * rankOne (u m) (τ m)

/-- The coefficients `τ_k = 1 - r_k e^{iφ_k}`. -/
noncomputable def tauSeq (r φ : ℕ → ℝ) (k : ℕ) : ℂ := 1 - polar (r k) (φ k)

theorem det_chronProd (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    (chronProd u τ m).det = ∏ k ∈ Finset.range m, (1 - τ k * (star (u k) ⬝ᵥ u k)) := by
  induction m with
  | zero => simp [chronProd]
  | succ m ih => rw [chronProd, det_mul, ih, det_rankOne, Finset.prod_range_succ, mul_comm]

theorem det_stdProd (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    (stdProd u τ m).det = (chronProd u τ m).det := by
  induction m with
  | zero => simp [stdProd, chronProd]
  | succ m ih => rw [stdProd, chronProd, det_mul, det_mul, ih, mul_comm]

/-- Exact phase accumulation: `det (H_m ⋯ H_1) = ∏ r_k e^{iφ_k} = (∏ r_k) e^{i ∑ φ_k}`. -/
theorem det_chronProd_factor {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) (r φ : ℕ → ℝ)
    (m : ℕ) :
    (chronProd u (tauSeq r φ) m).det = ∏ k ∈ Finset.range m, polar (r k) (φ k) ∧
      (chronProd u (tauSeq r φ) m).det
        = polar (∏ k ∈ Finset.range m, r k) (∑ k ∈ Finset.range m, φ k) := by
  have h : (chronProd u (tauSeq r φ) m).det = ∏ k ∈ Finset.range m, polar (r k) (φ k) := by
    rw [det_chronProd]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hu, tauSeq]
    ring
  exact ⟨h, h.trans (polar_prod r φ m)⟩

/-- Exact volume law: `|det| = ∏ |r_k|`. -/
theorem norm_det_chronProd {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) (r φ : ℕ → ℝ)
    (m : ℕ) : ‖(chronProd u (tauSeq r φ) m).det‖ = ∏ k ∈ Finset.range m, |r k| := by
  rw [(det_chronProd_factor hu r φ m).2, norm_polar, Finset.abs_prod]

/-- A finite product is singular iff some `r_k = 0`. In particular `∏ r_k` being small does not
make a finite product singular. -/
theorem isUnit_chronProd_iff {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) (r φ : ℕ → ℝ)
    (m : ℕ) : IsUnit (chronProd u (tauSeq r φ) m) ↔ ∀ k < m, r k ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, (det_chronProd_factor hu r φ m).1,
    Finset.prod_ne_zero_iff]
  simp [polar_eq_zero]

/-- If `∏ r_k → 0`, every limit of the products (along any filter) is singular. -/
theorem det_limit_eq_zero {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) (r φ : ℕ → ℝ)
    (h₀ : Tendsto (fun m => ∏ k ∈ Finset.range m, r k) atTop (𝓝 0)) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {P : Matrix ι ι ℂ}
    (hP : Tendsto (chronProd u (tauSeq r φ)) l (𝓝 P)) : P.det = 0 := by
  have h₁ : Tendsto (fun m => (chronProd u (tauSeq r φ) m).det) l (𝓝 P.det) :=
    ((continuous_id.matrix_det).tendsto P).comp hP
  have h₂ : Tendsto (fun m => (chronProd u (tauSeq r φ) m).det) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr (fun m => ?_) ((abs_zero (α := ℝ) ▸ h₀.abs).mono_left hl)
    rw [norm_det_chronProd hu, Finset.abs_prod]
  exact tendsto_nhds_unique h₁ h₂

theorem norm_chronProd_mulVec_le {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) {r : ℕ → ℝ}
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (φ : ℕ → ℝ) (m : ℕ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (chronProd u (tauSeq r φ) m *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  induction m with
  | zero => simp [chronProd]
  | succ m ih =>
    rw [chronProd, ← mulVec_mulVec]
    exact (norm_factor_mulVec_le (hu m) (hr m).1 (hr m).2 (φ m) _).trans ih

/-- **Collapse in the limit.** If `0 ≤ r_k ≤ 1` and `∏ r_k → 0`, some subsequence of the products
converges, and its limit is singular. -/
theorem exists_singular_limit {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) {r : ℕ → ℝ}
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (φ : ℕ → ℝ)
    (h₀ : Tendsto (fun m => ∏ k ∈ Finset.range m, r k) atTop (𝓝 0)) :
    ∃ (g : ℕ → ℕ) (P : Matrix ι ι ℂ), StrictMono g ∧
      Tendsto (fun m => chronProd u (tauSeq r φ) (g m)) atTop (𝓝 P) ∧ P.det = 0 := by
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hmem : ∀ m, (chronProd u (tauSeq r φ) m : ι → ι → ℂ) ∈
      (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) 1) := by
    intro m i _ j _
    have h := norm_chronProd_mulVec_le hu hr φ m (Pi.single j 1)
    have h' := PiLp.norm_apply_le (WithLp.toLp 2 (chronProd u (tauSeq r φ) m *ᵥ Pi.single j 1)) i
    have h'' : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : ι → ℂ)‖ = 1 := by
      simp
    rw [h''] at h
    simpa using h'.trans h
  obtain ⟨P, -, g, hg, hP⟩ := hK.tendsto_subseq hmem
  exact ⟨g, P, hg, hP, det_limit_eq_zero hu r φ h₀ (l := map g atTop) hg.tendsto_atTop hP⟩

/-- Powers of one strictly contractive factor converge to the projection `1 - u uᴴ`, which kills
only the line of `u`: collapse of the determinant is not collapse to zero. -/
theorem factor_pow_tendsto {u : ι → ℂ} (hu : star u ⬝ᵥ u = 1) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (φ : ℝ) :
    Tendsto (fun m => factor u r φ ^ m) atTop (𝓝 (1 - vecMulVec u (star u))) := by
  have h : Tendsto (fun m : ℕ => polar (r ^ m) (m * φ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    rw [norm_polar, abs_of_nonneg (pow_nonneg hr₀ m)]
  have h' := (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ))).sub
    (((tendsto_const_nhds (x := (1 : ℂ))).sub h).smul_const (vecMulVec u (star u)))
  simp only [sub_zero, one_smul] at h'
  exact h'.congr fun m => (factor_pow hu r φ m).symm

end SpinorWY
