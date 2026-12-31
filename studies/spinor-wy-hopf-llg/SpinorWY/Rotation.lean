import SpinorWY.Hopf

/-!
# `SU(2)` acts on the sphere by rotations

`rot U` has entries `½ Re tr(σ_i U σ_j Uᴴ)`. The Hopf map intertwines `U` with `rot U`, and
`U ↦ rot U` is a surjective homomorphism `SU(2) → SO(3)` with kernel `{1, -1}`.
-/

namespace SpinorWY

open Matrix
open scoped ComplexConjugate

/-- `R(U)_{ij} = ½ Re tr(σ_i U σ_j Uᴴ)`. -/
noncomputable def rot (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j => (trace (pauli i * U * pauli j * Uᴴ)).re / 2

/-- The matrix `[[a, -b̄], [b, ā]]` with `a = a₁ + i a₂`, `b = b₁ + i b₂`. -/
def su2 (a₁ a₂ b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨a₁, a₂⟩, ⟨-b₁, b₂⟩; ⟨b₁, b₂⟩, ⟨a₁, -a₂⟩]

theorem rot_su2 (a₁ a₂ b₁ b₂ : ℝ) :
    rot (su2 a₁ a₂ b₁ b₂) =
      !![a₁ ^ 2 - a₂ ^ 2 - b₁ ^ 2 + b₂ ^ 2, 2 * a₁ * a₂ - 2 * b₁ * b₂, 2 * a₁ * b₁ + 2 * a₂ * b₂;
        -2 * a₁ * a₂ - 2 * b₁ * b₂, a₁ ^ 2 - a₂ ^ 2 + b₁ ^ 2 - b₂ ^ 2, 2 * a₁ * b₂ - 2 * a₂ * b₁;
        2 * a₂ * b₂ - 2 * a₁ * b₁, -2 * a₁ * b₂ - 2 * a₂ * b₁,
          a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 - b₂ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, su2, pauli, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem su2_mem {a₁ a₂ b₁ b₂ : ℝ} (h : a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 1) :
    su2 a₁ a₂ b₁ b₂ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · apply Complex.ext <;> simp [su2, det_fin_two] <;> linarith

/-- Every element of `SU(2)` has this form. -/
theorem exists_su2 {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ a₁ a₂ b₁ b₂ : ℝ, a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 1 ∧ U = su2 a₁ a₂ b₁ b₂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hU
  have h : star U = adjugate U := by
    calc star U = (adjugate U * U) * star U := by rw [adjugate_mul, hU.2]; simp
      _ = adjugate U := by rw [Matrix.mul_assoc, hU.1, Matrix.mul_one]
  rw [adjugate_fin_two] at h
  have h1 : conj (U 0 0) = U 1 1 := by simpa using congrFun (congrFun h 0) 0
  have h2 : conj (U 1 0) = -U 0 1 := by simpa using congrFun (congrFun h 0) 1
  have hd := congrArg Complex.re hU.2
  rw [det_fin_two, ← h1, ← neg_eq_iff_eq_neg.2 h2] at hd
  refine ⟨(U 0 0).re, (U 0 0).im, (U 1 0).re, (U 1 0).im, ?_, ?_⟩
  · simp at hd; linarith
  · ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · have : U 0 1 = -conj (U 1 0) := by rw [h2, neg_neg]
      simp [su2, this, Complex.ext_iff]
    · rfl
    · simp [su2, ← h1, Complex.ext_iff]

/-! ### Equivariance -/

theorem spinNormSq_su2 {a₁ a₂ b₁ b₂ : ℝ} (h : a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 1)
    (w : Fin 2 → ℂ) : spinNormSq (su2 a₁ a₂ b₁ b₂ *ᵥ w) = spinNormSq w := by
  simp only [spinNormSq, su2, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im]
  linear_combination ((w 0).re ^ 2 + (w 0).im ^ 2 + (w 1).re ^ 2 + (w 1).im ^ 2) * h

/-- **Equivariance.** `hopf (U w) = R(U) hopf w` for `U ∈ SU(2)` and every `w`. -/
theorem hopf_equivariant {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    (w : Fin 2 → ℂ) : hopf (U *ᵥ w) = rot U *ᵥ hopf w := by
  obtain ⟨a₁, a₂, b₁, b₂, h, rfl⟩ := exists_su2 hU
  rw [rot_su2]
  apply ext_three
  · rw [hopf_zero_apply, spinNormSq_su2 h, mulVec_three, hopf_zero_apply, hopf_one_apply,
      hopf_two_apply]
    simp [su2, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  · rw [hopf_one_apply, spinNormSq_su2 h, mulVec_three, hopf_zero_apply, hopf_one_apply,
      hopf_two_apply]
    simp [su2, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  · rw [hopf_two_apply, spinNormSq_su2 h, mulVec_three, hopf_zero_apply, hopf_one_apply,
      hopf_two_apply]
    simp [su2, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    ring

/-- `U (a · σ) Uᴴ = (R(U) a) · σ`. -/
theorem pauliVec_rot {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    (a : Fin 3 → ℝ) : pauliVec (rot U *ᵥ a) = U * pauliVec a * Uᴴ := by
  obtain ⟨a₁, a₂, b₁, b₂, h, rfl⟩ := exists_su2 hU
  rw [rot_su2, pauliVec_eq, pauliVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2, Matrix.mul_apply, Fin.sum_univ_two, mulVec_three, pow_two] <;> ring

/-! ### The homomorphism `SU(2) → SO(3)` -/

theorem rot_mem {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    rot U ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨a₁, a₂, b₁, b₂, h, rfl⟩ := exists_su2 hU
  rw [rot_su2, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  set N := a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 with hN
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | (rw [hN] at h; linear_combination (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + 1) * h)
        | ring
  · rw [hN] at h
    simp [det_fin_three]
    linear_combination ((a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) ^ 2
      + (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) + 1) * h

/-- A real `3 × 3` matrix is determined by its action on the sphere. -/
theorem eq_of_mulVec_hopf {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ w : Fin 2 → ℂ, w ≠ 0 → A *ᵥ hopf w = B *ᵥ hopf w) : A = B := by
  ext i j
  obtain ⟨w, hw, hs⟩ := hopf_surjective (s := Pi.single j 1) (by simp)
  have := congrFun (h w hw) i
  rw [hs] at this
  simpa using this

theorem mulVec_ne_zero_of_su2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) {w : Fin 2 → ℂ} (hw : w ≠ 0) : U *ᵥ w ≠ 0 := by
  intro h
  have h1 := (mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hU).1)
  apply hw
  rw [← one_mulVec w, ← h1, ← mulVec_mulVec, h, mulVec_zero]

/-- The homomorphism `SU(2) → SO(3)`. -/
noncomputable def rotHom : specialUnitaryGroup (Fin 2) ℂ →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun U := ⟨rot U, rot_mem U.2⟩
  map_one' := by
    apply Subtype.ext
    apply eq_of_mulVec_hopf
    intro w _
    change rot 1 *ᵥ hopf w = 1 *ᵥ hopf w
    rw [← hopf_equivariant (one_mem _), one_mulVec, one_mulVec]
  map_mul' U V := by
    apply Subtype.ext
    apply eq_of_mulVec_hopf
    intro w _
    change rot (U.1 * V.1) *ᵥ hopf w = (rot U.1 * rot V.1) *ᵥ hopf w
    rw [← hopf_equivariant (mul_mem U.2 V.2), ← mulVec_mulVec, hopf_equivariant U.2,
      hopf_equivariant V.2, mulVec_mulVec]

@[simp] theorem rotHom_coe (U : specialUnitaryGroup (Fin 2) ℂ) :
    (rotHom U : Matrix (Fin 3) (Fin 3) ℝ) = rot U := rfl

/-- The kernel is `{1, -1}`. -/
theorem rotHom_eq_one_iff (U : specialUnitaryGroup (Fin 2) ℂ) :
    rotHom U = 1 ↔ (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  obtain ⟨U, hU⟩ := U
  rw [Subtype.ext_iff, rotHom_coe]
  change rot U = 1 ↔ U = 1 ∨ U = -1
  obtain ⟨a₁, a₂, b₁, b₂, h, rfl⟩ := exists_su2 hU
  rw [rot_su2]
  constructor
  · intro e
    have e22 := congrFun (congrFun e 2) 2
    have e00 := congrFun (congrFun e 0) 0
    simp at e22 e00
    have hb1 : b₁ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    have hb2 : b₂ = 0 := by nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    subst hb1 hb2
    have ha2 : a₂ = 0 := by nlinarith [sq_nonneg a₂]
    subst ha2
    have ha : a₁ = 1 ∨ a₁ = -1 := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg]; linarith
    rcases ha with rfl | rfl
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [su2, Complex.ext_iff]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [su2, Complex.ext_iff]
  · rintro (e | e)
    all_goals
      have e00 := congrFun (congrFun e 0) 0
      have e10 := congrFun (congrFun e 1) 0
      simp [su2, Complex.ext_iff] at e00 e10
      obtain ⟨rfl, rfl⟩ := e00
      obtain ⟨rfl, rfl⟩ := e10
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Diagonal phases and surjectivity -/

/-- `diag(e^{-iφ/2}, e^{iφ/2})`. -/
noncomputable def phaseSU2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(φ / 2) * Complex.I), 0; 0, Complex.exp (φ / 2 * Complex.I)]

theorem phaseSU2_eq (φ : ℝ) :
    phaseSU2 φ = su2 (Real.cos (φ / 2)) (-Real.sin (φ / 2)) 0 0 := by
  have h1 : Complex.exp (φ / 2 * Complex.I) = ⟨Real.cos (φ / 2), Real.sin (φ / 2)⟩ := by
    have : (φ / 2 : ℂ) = ((φ / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  have h2 : Complex.exp (-(φ / 2) * Complex.I) = ⟨Real.cos (φ / 2), -Real.sin (φ / 2)⟩ := by
    have : (-(φ / 2) : ℂ) = ((-(φ / 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [phaseSU2, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2, Complex.ext_iff]

theorem phaseSU2_mem (φ : ℝ) : phaseSU2 φ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [phaseSU2_eq]
  exact su2_mem (by have := Real.sin_sq_add_cos_sq (φ / 2); nlinarith)

/-- Rotation by `φ` about the `z` axis. -/
noncomputable def rotZ (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1]

/-- `diag(e^{-iφ/2}, e^{iφ/2})` acts on the sphere as the rotation by `+φ` about the `z` axis. -/
theorem rot_phaseSU2 (φ : ℝ) : rot (phaseSU2 φ) = rotZ φ := by
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h1 := Real.sin_sq_add_cos_sq (φ / 2)
  rw [phaseSU2_eq, rot_su2, rotZ, hc, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Every unit vector is `R(U) e₃` for some `U ∈ SU(2)`. -/
theorem exists_rot_north {h : Fin 3 → ℝ} (hh : h ⬝ᵥ h = 1) :
    ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, rot U *ᵥ north = h := by
  rw [dot_three] at hh
  by_cases hz : 1 + h 2 = 0
  · have h2 : h 2 = -1 := by linarith
    have h0 : h 0 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
    have h1 : h 1 = 0 := by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
    refine ⟨su2 0 0 1 0, su2_mem (by norm_num), ?_⟩
    rw [rot_su2]
    apply ext_three <;> simp [north, mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  · have hpos : 0 < 2 * (1 + h 2) := by
      rcases lt_or_gt_of_ne hz with h' | h'
      · nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
      · linarith
    set d := √(2 * (1 + h 2)) with hd
    have hd2 : d ^ 2 = 2 * (1 + h 2) := Real.sq_sqrt hpos.le
    have hd0 : d ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨su2 ((1 + h 2) / d) 0 (h 0 / d) (h 1 / d), su2_mem ?_, ?_⟩
    · field_simp
      nlinarith
    · rw [rot_su2]
      apply ext_three
      · simp [north, mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        rw [hd2]
      · simp [north, mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        rw [hd2]
      · simp [north, mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        rw [hd2]; linarith

/-- A rotation fixing the north pole is a rotation about the `z` axis. -/
theorem exists_rotZ {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (h : S *ᵥ north = north) : ∃ φ : ℝ, S = rotZ φ := by
  obtain ⟨hO, hdet⟩ := mem_specialOrthogonalGroup_iff.1 hS
  have h1 : Sᵀ * S = 1 := (mem_orthogonalGroup_iff' _ _).1 hO
  have hT : Sᵀ *ᵥ north = north := by
    conv_lhs => rw [← h]
    rw [mulVec_mulVec, h1, one_mulVec]
  have h02 : S 0 2 = 0 := by simpa [north, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 0
  have h12 : S 1 2 = 0 := by simpa [north, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 1
  have h22 : S 2 2 = 1 := by simpa [north, mulVec, dotProduct, Fin.sum_univ_three] using congrFun h 2
  have h20 : S 2 0 = 0 := by simpa [north, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hT 0
  have h21 : S 2 1 = 0 := by simpa [north, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hT 1
  have g00 : S 0 0 * S 0 0 + S 1 0 * S 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h20] using congrFun (congrFun h1 0) 0
  have g01 : S 0 0 * S 0 1 + S 1 0 * S 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h20] using congrFun (congrFun h1 0) 1
  have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    simpa [det_fin_three, h02, h12, h22, h20, h21] using hdet
  have h11 : S 1 1 = S 0 0 := by linear_combination (-S 1 1) * g00 + S 1 0 * g01 + S 0 0 * hd
  have h01 : S 0 1 = -S 1 0 := by linear_combination (-S 0 1) * g00 + S 0 0 * g01 - S 1 0 * hd
  have hn : ‖(⟨S 0 0, S 1 0⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk, g00]
  refine ⟨Complex.arg ⟨S 0 0, S 1 0⟩, ?_⟩
  have hne : (⟨S 0 0, S 1 0⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero
  have hc : Real.cos (Complex.arg ⟨S 0 0, S 1 0⟩) = S 0 0 := by
    rw [Complex.cos_arg hne, hn, div_one]
  have hs : Real.sin (Complex.arg ⟨S 0 0, S 1 0⟩) = S 1 0 := by
    rw [Complex.sin_arg, hn, div_one]
  rw [rotZ, hc, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h02, h12, h22, h20, h21, h11, h01]

/-- `SU(2) → SO(3)` is surjective; with `rotHom_eq_one_iff` it is a double cover. -/
theorem rotHom_surjective : Function.Surjective rotHom := by
  intro R
  have hR := (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 R.2).1
  have hp : (R.1 *ᵥ north) ⬝ᵥ (R.1 *ᵥ north) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    rw [hR, one_mulVec]
    simp [north]
  obtain ⟨U, hU, hUe⟩ := exists_rot_north hp
  obtain ⟨φ, hφ⟩ := exists_rotZ (S := ((rotHom ⟨U, hU⟩)⁻¹ * R : specialOrthogonalGroup (Fin 3) ℝ))
    ((rotHom ⟨U, hU⟩)⁻¹ * R).2 (by
      have h1 : ((rotHom ⟨U, hU⟩)⁻¹ * rotHom ⟨U, hU⟩ : specialOrthogonalGroup (Fin 3) ℝ) = 1 :=
        inv_mul_cancel _
      have h2 := congrArg Subtype.val h1
      change ((rotHom ⟨U, hU⟩)⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1 * rot U = 1 at h2
      change (((rotHom ⟨U, hU⟩)⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1 * R.1) *ᵥ north = north
      rw [← mulVec_mulVec, ← hUe, mulVec_mulVec, h2, one_mulVec])
  refine ⟨⟨U, hU⟩ * ⟨phaseSU2 φ, phaseSU2_mem φ⟩, ?_⟩
  have h3 : rotHom ⟨phaseSU2 φ, phaseSU2_mem φ⟩ = (rotHom ⟨U, hU⟩)⁻¹ * R := by
    apply Subtype.ext
    rw [hφ, rotHom_coe, rot_phaseSU2]
  rw [map_mul, h3, mul_inv_cancel_left]

/-! ### Rotations preserve the dot and cross products -/

theorem mulVec_dot_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = a ⬝ᵥ b := by
  have h' := (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h', one_mulVec]

theorem mulVec_cross_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    crossProduct (R *ᵥ a) (R *ᵥ b) = R *ᵥ crossProduct a b := by
  obtain ⟨hO, hd⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have h2 : R * Rᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hO
  have key : Rᵀ *ᵥ crossProduct (R *ᵥ a) (R *ᵥ b) = crossProduct a b := by
    refine dotProduct_eq _ _ fun c => ?_
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm _ c,
      triple_product_eq_det, triple_product_eq_det]
    have : (![R *ᵥ c, R *ᵥ a, R *ᵥ b] : Matrix (Fin 3) (Fin 3) ℝ)
        = (of ![c, a, b] : Matrix (Fin 3) (Fin 3) ℝ) * Rᵀ := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [this, det_mul, det_transpose, hd, mul_one]
    rfl
  rw [← key, mulVec_mulVec, h2, one_mulVec]

end SpinorWY
