import Mathlib

/-!
# Rank-one perturbations of the identity: unitarity, determinant and spectrum

`householder u β = 1 - β • u uᴴ` over `𝕜 = ℝ` or `ℂ`. Everything follows from the product rule
`H(u, β) H(u, β') = H(u, β + β' - β β' ‖u‖²)`. For a unit vector the map `β ↦ 1 - β` turns this
into multiplication of scalars, so the unitary reflectors along `u` form a full circle over `ℂ`
and just `{1, H(u, 2)}` over `ℝ`.
-/

namespace HouseholderEscapement

open Matrix
open scoped ComplexConjugate InnerProductSpace

section General

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- `H(u, β) = 1 - β • u uᴴ`. -/
def householder (u : EuclideanSpace 𝕜 d) (β : 𝕜) : Matrix d d 𝕜 :=
  1 - β • vecMulVec u.ofLp (star u.ofLp)

omit [DecidableEq d] in
theorem star_dotProduct_self_eq (u : EuclideanSpace 𝕜 d) :
    star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  rw [h]
  push_cast
  rfl

omit [Fintype d] [DecidableEq d] in
theorem outer_ne_zero {u : EuclideanSpace 𝕜 d} (hu : u ≠ 0) :
    vecMulVec u.ofLp (star u.ofLp) ≠ 0 := by
  have h : u.ofLp ≠ 0 := by simpa using hu
  simpa [vecMulVec_eq_zero] using h

omit [Fintype d] in
@[simp] theorem householder_zero (u : EuclideanSpace 𝕜 d) : householder u (0 : 𝕜) = 1 := by
  simp [householder]

theorem householder_eq_one_iff {u : EuclideanSpace 𝕜 d} (hu : u ≠ 0) {β : 𝕜} :
    householder u β = 1 ↔ β = 0 := by
  simp [householder, outer_ne_zero hu]

omit [Fintype d] in
theorem householder_conjTranspose (u : EuclideanSpace 𝕜 d) (β : 𝕜) :
    (householder u β)ᴴ = householder u (conj β) := by
  ext i j
  simp [householder, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Product rule for two reflectors along the same vector. -/
theorem householder_mul (u : EuclideanSpace 𝕜 d) (β β' : 𝕜) :
    householder u β * householder u β'
      = householder u (β + β' - β * β' * ((‖u‖ ^ 2 : ℝ) : 𝕜)) := by
  have h : vecMulVec u.ofLp (star u.ofLp) * vecMulVec u.ofLp (star u.ofLp)
      = ((‖u‖ ^ 2 : ℝ) : 𝕜) • vecMulVec u.ofLp (star u.ofLp) := by
    rw [vecMulVec_mul_vecMulVec, star_dotProduct_self_eq, vecMulVec_smul]
  simp only [householder, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h]
  module

/-- **Unitary characterization.** For `u ≠ 0`, `H(u, β)` is unitary iff
`β + β̄ = |β|² ‖u‖²`. (For `u = 0` it is `1` for every `β`.) -/
theorem householder_unitary_iff {u : EuclideanSpace 𝕜 d} (hu : u ≠ 0) (β : 𝕜) :
    ((householder u β)ᴴ * householder u β = 1 ∧ householder u β * (householder u β)ᴴ = 1)
      ↔ β + conj β = ((‖β‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : conj β * β = ((‖β‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.conj_mul]; push_cast; rfl
  have h2 : β * conj β = ((‖β‖ ^ 2 : ℝ) : 𝕜) := by rw [mul_comm, h1]
  rw [householder_conjTranspose, householder_mul, householder_mul, householder_eq_one_iff hu,
    householder_eq_one_iff hu, h1, h2, RCLike.ofReal_mul, sub_eq_zero, sub_eq_zero,
    add_comm (conj β) β, and_self_iff]

theorem householder_mem_unitaryGroup_iff {u : EuclideanSpace 𝕜 d} (hu : u ≠ 0) (β : 𝕜) :
    householder u β ∈ unitaryGroup d 𝕜 ↔ β + conj β = ((‖β‖ ^ 2 * ‖u‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← householder_unitary_iff hu, Unitary.mem_iff, star_eq_conjTranspose]

omit [Fintype d] in
/-- The hypothesis `u ≠ 0` is needed: `H(0, β) = 1` is unitary for every `β`. -/
theorem householder_zero_vector (β : 𝕜) :
    householder (0 : EuclideanSpace 𝕜 d) β = 1 := by
  simp [householder]

omit [DecidableEq d] in
theorem ne_zero_of_unit {u : EuclideanSpace 𝕜 d} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

/-- For a unit vector the condition reads `|1 - β| = 1`. -/
theorem householder_unitary_iff_norm {u : EuclideanSpace 𝕜 d} (hu : ‖u‖ = 1) (β : 𝕜) :
    householder u β ∈ unitaryGroup d 𝕜 ↔ ‖1 - β‖ = 1 := by
  rw [householder_mem_unitaryGroup_iff (ne_zero_of_unit hu), hu]
  have h : ((‖1 - β‖ ^ 2 : ℝ) : 𝕜) = 1 - (β + conj β) + ((‖β‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    rw [← RCLike.mul_conj, ← RCLike.mul_conj, map_sub, map_one]
    ring
  have hsq : ‖1 - β‖ = 1 ↔ ((‖1 - β‖ ^ 2 : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_one, RCLike.ofReal_inj, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  rw [hsq, h, one_pow, mul_one]
  constructor
  · intro e; rw [e]; ring
  · intro e; linear_combination -e

/-- **Determinant**, for every `u` and `β`. -/
theorem det_householder (u : EuclideanSpace 𝕜 d) (β : 𝕜) :
    (householder u β).det = 1 - β * ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
  have h : householder u β
      = 1 - replicateCol Unit (β • u.ofLp) * replicateRow Unit (star u.ofLp) := by
    ext i j
    simp [householder, vecMulVec_apply, Matrix.mul_apply]
  rw [h, det_one_sub_mul_comm, ← star_dotProduct_self_eq, det_unique]
  simp [Matrix.mul_apply, dotProduct, Finset.mul_sum]

/-- **Spectral action**: `H(u, β) u = (1 - β) u` and `H(u, β) w = w` for `w ⊥ u`. -/
theorem householder_eigen_action {u : EuclideanSpace 𝕜 d} (hu : ‖u‖ = 1) (β : 𝕜) :
    householder u β *ᵥ u.ofLp = (1 - β) • u.ofLp ∧
      ∀ w : EuclideanSpace 𝕜 d, ⟪u, w⟫_𝕜 = 0 → householder u β *ᵥ w.ofLp = w.ofLp := by
  constructor
  · rw [householder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      star_dotProduct_self_eq, hu]
    ext i
    simp [sub_mul]
  · intro w hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hw
    rw [householder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hw]
    simp

/-- In dimension at least two the spectrum is `{1 - β, 1}`. -/
theorem spectrum_householder [Nontrivial d] {u : EuclideanSpace 𝕜 d} (hu : ‖u‖ = 1) (β : 𝕜) :
    spectrum 𝕜 (householder u β) = {1 - β, 1} := by
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_insert_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one]
  by_cases h : μ = 1
  · subst h
    simp [householder, det_vecMulVec]
  · have h' : μ - 1 ≠ 0 := sub_ne_zero.mpr h
    have e : μ • (1 : Matrix d d 𝕜) - householder u β
        = (μ - 1) • householder u (-(β / (μ - 1))) := by
      rw [householder, householder, smul_sub, smul_smul, mul_neg, mul_div_cancel₀ _ h']
      module
    rw [e, det_smul, det_householder, hu]
    simp only [mul_eq_zero, pow_eq_zero_iff', h', false_and, false_or, h, or_false]
    constructor
    · intro k
      simp only [one_pow, RCLike.ofReal_one, mul_one] at k
      have : β / (μ - 1) = -1 := by linear_combination k
      rw [div_eq_iff h'] at this
      linear_combination this
    · rintro rfl
      have hb : β ≠ 0 := by rintro rfl; simp at h
      have : (1 - β - 1) = -β := by ring
      rw [this, div_neg, div_self hb]
      simp

/-- In dimension one the reflector is the scalar `1 - β`; `1` is then not an eigenvalue. -/
theorem spectrum_householder_of_subsingleton [Subsingleton d] {u : EuclideanSpace 𝕜 d}
    (hu : ‖u‖ = 1) (β : 𝕜) : spectrum 𝕜 (householder u β) = {1 - β} := by
  have : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ne_zero_of_unit hu (Subsingleton.elim _ _)
  have e : householder u β = algebraMap 𝕜 (Matrix d d 𝕜) (1 - β) := by
    have hdet := det_householder u β
    obtain ⟨i⟩ := this
    have : Unique d := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
    rw [det_unique, hu] at hdet
    ext a b
    rw [Subsingleton.elim a default, Subsingleton.elim b default, hdet]
    simp [algebraMap_matrix_apply]
  rw [e, spectrum.scalar_eq]

end General

/-! ### The real case: only `β = 2` -/

section Real

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem householder_real_unitary_iff {u : EuclideanSpace ℝ d} (hu : ‖u‖ = 1) (β : ℝ) :
    householder u β ∈ orthogonalGroup d ℝ ↔ β = 0 ∨ β = 2 := by
  have h := householder_unitary_iff_norm hu β
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at h
  refine h.trans ⟨?_, ?_⟩ <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- **Order-two obstruction.** Over `ℝ` a nontrivial orthogonal `H(u, β)` has `β = 2`, squares to
`1` and has determinant `-1`; in dimension at least two its spectrum is `{-1, 1}`. -/
theorem householder_real_obstruction {u : EuclideanSpace ℝ d} (hu : ‖u‖ = 1) {β : ℝ}
    (hβ : β ≠ 0) (hU : householder u β ∈ orthogonalGroup d ℝ) :
    β = 2 ∧ householder u β * householder u β = 1 ∧ householder u β ≠ 1 ∧
      (householder u β).det = -1 ∧ (Nontrivial d → spectrum ℝ (householder u β) = {-1, 1}) := by
  obtain rfl : β = 2 := ((householder_real_unitary_iff hu β).mp hU).resolve_left hβ
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [householder_mul, hu]
    norm_num
  · rw [Ne, householder_eq_one_iff (ne_zero_of_unit hu)]
    norm_num
  · rw [det_householder, hu]
    norm_num
  · intro _
    rw [spectrum_householder hu]
    norm_num

end Real

/-! ### The complex case: a full circle -/

section Complex

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The unitary scalars are exactly `β = 1 - e^{iθ}`. -/
theorem householder_unitary_iff_phase {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) (β : ℂ) :
    householder u β ∈ unitaryGroup d ℂ ↔ ∃ θ : ℝ, β = 1 - Complex.exp (θ * Complex.I) := by
  rw [householder_unitary_iff_norm hu, Complex.norm_eq_one_iff]
  exact exists_congr fun θ => ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩

/-- `det H(u, 1 - e^{iθ}) = e^{iθ}`. -/
theorem det_householder_phase {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) (θ : ℝ) :
    (householder u (1 - Complex.exp (θ * Complex.I))).det = Complex.exp (θ * Complex.I) := by
  rw [det_householder, hu]
  simp

/-- `H(u, 1 - e^{iθ})` rotates `u` by the phase `e^{iθ}` and fixes the orthogonal complement. -/
theorem householder_phase_action {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) (θ : ℝ) :
    householder u (1 - Complex.exp (θ * Complex.I)) ∈ unitaryGroup d ℂ ∧
    householder u (1 - Complex.exp (θ * Complex.I)) *ᵥ u.ofLp
        = Complex.exp (θ * Complex.I) • u.ofLp ∧
      ∀ w : EuclideanSpace ℂ d, ⟪u, w⟫_ℂ = 0 →
        householder u (1 - Complex.exp (θ * Complex.I)) *ᵥ w.ofLp = w.ofLp := by
  obtain ⟨h1, h2⟩ := householder_eigen_action hu (1 - Complex.exp (θ * Complex.I))
  exact ⟨(householder_unitary_iff_phase hu _).mpr ⟨θ, rfl⟩, by simpa using h1, h2⟩

/-- **Group law**: the phases add. -/
theorem householder_phase_mul {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) (θ₁ θ₂ : ℝ) :
    householder u (1 - Complex.exp (θ₁ * Complex.I))
        * householder u (1 - Complex.exp (θ₂ * Complex.I))
      = householder u (1 - Complex.exp ((θ₁ + θ₂ : ℝ) * Complex.I)) := by
  rw [householder_mul, hu]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The unitary reflectors along `u` as a homomorphism from the circle group. -/
noncomputable def phaseHom {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) :
    Circle →* unitaryGroup d ℂ where
  toFun z := ⟨householder u (1 - (z : ℂ)), by
    rw [householder_unitary_iff_norm hu, sub_sub_cancel, Circle.norm_coe]⟩
  map_one' := by ext1; simp
  map_mul' z w := by
    ext1
    simp only [Submonoid.coe_mul, householder_mul, hu, Circle.coe_mul]
    congr 1
    push_cast
    ring

/-- The circle embeds faithfully and continuously, and its image is every unitary `H(u, β)`. -/
theorem phaseHom_embedding {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) :
    Function.Injective (phaseHom hu) ∧ Continuous (phaseHom hu) ∧
      ∀ β : ℂ, householder u β ∈ unitaryGroup d ℂ →
        ∃ z, (phaseHom hu z : Matrix d d ℂ) = householder u β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro z hz
    have h : householder u (1 - (z : ℂ)) = 1 := congrArg Subtype.val hz
    rw [householder_eq_one_iff (ne_zero_of_unit hu), sub_eq_zero] at h
    exact Circle.ext h.symm
  · refine Continuous.subtype_mk ?_ _
    unfold householder
    fun_prop
  · intro β hβ
    rw [householder_unitary_iff_norm hu] at hβ
    refine ⟨⟨1 - β, by simpa [Submonoid.unitSphere] using hβ⟩, ?_⟩
    change householder u (1 - (1 - β)) = _
    rw [sub_sub_cancel]

end Complex

end HouseholderEscapement
