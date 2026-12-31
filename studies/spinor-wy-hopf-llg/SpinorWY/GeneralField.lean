import SpinorWY.Rotation
import SpinorWY.Flow

/-!
# Constant field in an arbitrary direction

For a unit vector `n` and field `H₀ = B n`, the exact step is the factor along the spinor `u` with
`(n · σ) u = -u`. In `ℝ³` the step is `dirMap n r φ`: a rotation about `n` by `φ`, a scaling of the
transverse part, and a Möbius map of the height `s · n`.
-/

namespace SpinorWY

open Matrix Filter Topology
open scoped ComplexConjugate

/-! ### Conjugation -/

section Conj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U H(u; r, φ) Uᴴ = H(U u; r, φ)` for unitary `U`, in every dimension. -/
theorem rankOne_conj {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (u : ι → ℂ) (τ : ℂ) :
    U * rankOne u τ * Uᴴ = rankOne (U *ᵥ u) τ := by
  rw [rankOne, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, rankOne]

theorem factor_conj {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (u : ι → ℂ) (r φ : ℝ) :
    U * factor u r φ * Uᴴ = factor (U *ᵥ u) r φ := rankOne_conj hU u _

end Conj

theorem su2_mul_conjTranspose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : U * Uᴴ = 1 :=
  mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hU).1

theorem su2_conjTranspose_mul {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hU).1

theorem su2_conjTranspose_mem {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : Uᴴ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_conjTranspose, su2_conjTranspose_mul hU]
  · rw [det_conjTranspose, (mem_specialUnitaryGroup_iff.1 hU).2, star_one]

/-- `u` is a unit spinor with `(n · σ) u = -u`. -/
def IsDown (n : Fin 3 → ℝ) (u : Fin 2 → ℂ) : Prop :=
  star u ⬝ᵥ u = 1 ∧ pauliVec n *ᵥ u = -u

/-- `U e₂` is the `-1` eigenspinor of `n · σ` when `R(U) e₃ = n`. -/
theorem isDown_of_rot {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    {n : Fin 3 → ℝ} (hn : rot U *ᵥ north = n) : IsDown n (U *ᵥ e₂) := by
  constructor
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, su2_conjTranspose_mul hU, one_mulVec,
      e₂_unit]
  · have h : pauliVec north *ᵥ e₂ = -e₂ := by
      rw [pauliVec_eq]
      ext i
      fin_cases i <;> simp [north, e₂]
    rw [← hn, pauliVec_rot hU, mulVec_mulVec, Matrix.mul_assoc, su2_conjTranspose_mul hU,
      Matrix.mul_one, ← mulVec_mulVec, h, mulVec_neg]

theorem exists_isDown {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, rot U *ᵥ north = n ∧ IsDown n (U *ᵥ e₂) := by
  obtain ⟨U, hU, h⟩ := exists_rot_north hn
  exact ⟨U, hU, h, isDown_of_rot hU h⟩

/-- The projector on the `-1` eigenspinor is `½ (1 - n · σ)`; it does not depend on the phase of
`u`. -/
theorem IsDown.outer {n : Fin 3 → ℝ} {u : Fin 2 → ℂ} (h : IsDown n u) :
    vecMulVec u (star u) = (1 / 2 : ℂ) • (1 - pauliVec n) := by
  obtain ⟨h1, h2⟩ := h
  have hN : conj (u 0) * u 0 + conj (u 1) * u 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using h1
  rw [pauliVec_eq] at h2
  have e0 : (n 2 : ℂ) * u 0 + (n 0 - n 1 * Complex.I) * u 1 = -u 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0
  have e1 : ((n 0 : ℂ) + n 1 * Complex.I) * u 0 + -n 2 * u 1 = -u 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 1
  have c0 := congrArg conj e0
  have c1 := congrArg conj e1
  simp only [map_add, map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I] at c0 c1
  rw [pauliVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  · linear_combination (1 / 2 : ℂ) * conj (u 0) * e0 - (1 / 2 : ℂ) * u 1 * c1
      + (1 / 2 : ℂ) * (1 - n 2) * hN
  · linear_combination (1 / 2 : ℂ) * conj (u 1) * e0 + (1 / 2 : ℂ) * u 0 * c1
      - (1 / 2 : ℂ) * (n 0 - n 1 * Complex.I) * hN
  · linear_combination (1 / 2 : ℂ) * u 1 * c0 + (1 / 2 : ℂ) * conj (u 0) * e1
      - (1 / 2 : ℂ) * (n 0 + n 1 * Complex.I) * hN
  · linear_combination (1 / 2 : ℂ) * conj (u 1) * e1 - (1 / 2 : ℂ) * u 0 * c0
      + (1 / 2 : ℂ) * (1 + n 2) * hN

/-- The factor along the `-1` eigenspinor, written with Pauli matrices. -/
theorem IsDown.factor_eq {n : Fin 3 → ℝ} {u : Fin 2 → ℂ} (h : IsDown n u) (r φ : ℝ) :
    factor u r φ = 1 - ((1 - polar r φ) / 2) • (1 - pauliVec n) := by
  rw [factor, rankOne, h.outer, smul_smul]
  congr 2
  ring

theorem IsDown.factor_unique {n : Fin 3 → ℝ} {u v : Fin 2 → ℂ} (hu : IsDown n u)
    (hv : IsDown n v) (r φ : ℝ) : factor u r φ = factor v r φ := by
  rw [hu.factor_eq, hv.factor_eq]

/-! ### The step as a map of `ℝ³` -/

/-- With `z = s · n`: rotate the transverse part by `φ` about `n`, scale it by `2r / D(r, z)`, and move
the height to `((1 + r²) z + (1 - r²)) / D(r, z)`. -/
noncomputable def dirMap (n : Fin 3 → ℝ) (r φ : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 * r / den r (s ⬝ᵥ n)) • (Real.cos φ • (s - (s ⬝ᵥ n) • n) + Real.sin φ • crossProduct n s)
    + (((1 + r ^ 2) * (s ⬝ᵥ n) + (1 - r ^ 2)) / den r (s ⬝ᵥ n)) • n

theorem dirMap_north (r φ : ℝ) (s : Fin 3 → ℝ) : dirMap north r φ s = sphereMap r φ s := by
  have h : s ⬝ᵥ north = s 2 := by rw [dot_three]; simp [north]
  have h0 : north 0 = 0 := rfl
  have h1 : north 1 = 0 := rfl
  have h2 : north 2 = 1 := rfl
  apply ext_three <;>
    simp [dirMap, h, sphereMap_zero, sphereMap_one, sphereMap_two, cross_zero, cross_one, cross_two,
      h0, h1, h2] <;> ring_nf

theorem dirMap_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (r φ : ℝ) (s : Fin 3 → ℝ) :
    dirMap (R *ᵥ n) r φ (R *ᵥ s) = R *ᵥ dirMap n r φ s := by
  simp only [dirMap, mulVec_dot_mulVec hR, mulVec_cross_mulVec hR, mulVec_add, mulVec_smul,
    mulVec_sub]

/-- Exact action of a factor along any direction. -/
theorem hopf_factor_dir {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {u : Fin 2 → ℂ} (hu : IsDown n u)
    {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    hopf (factor u r φ *ᵥ w) = dirMap n r φ (hopf w) := by
  obtain ⟨U, hU, hUn, hUd⟩ := exists_isDown hn
  have hUs : Uᴴ ∈ specialUnitaryGroup (Fin 2) ℂ := su2_conjTranspose_mem hU
  have hw' : Uᴴ *ᵥ w ≠ 0 := mulVec_ne_zero_of_su2 hUs hw
  have hback : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [mulVec_mulVec, su2_mul_conjTranspose hU, one_mulVec]
  rw [hu.factor_unique hUd, ← factor_conj (su2_mul_conjTranspose hU), ← mulVec_mulVec,
    ← mulVec_mulVec, hopf_equivariant hU, hopf_factor hw' hr, ← dirMap_north,
    ← dirMap_rot (rot_mem hU), hUn, ← hopf_equivariant hU, hback]

/-! ### Exact flow for `H₀ = B n` -/

theorem hasDerivAt_mulVec {f : ℝ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {t : ℝ} (h : HasDerivAt f f' t)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : HasDerivAt (fun τ => U *ᵥ f τ) (U *ᵥ f') t := by
  have h' := hasDerivAt_pi.1 h
  rw [hasDerivAt_pi]
  intro i
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  exact ((h' 0).const_mul _).fun_add ((h' 1).const_mul _)

/-- The conjugated spinor flow gives a solution for the field `B n`. -/
theorem isLLG_conj_flow (γ α B : ℝ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) {n : Fin 3 → ℝ} (hn : rot U *ᵥ north = n)
    {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    IsLLG γ α (B • n) fun τ => hopf (U *ᵥ flow γ α B τ (Uᴴ *ᵥ w)) := by
  intro t
  have hw' : Uᴴ *ᵥ w ≠ 0 := mulVec_ne_zero_of_su2 (su2_conjTranspose_mem hU) hw
  refine hopf_hasDerivAt (mulVec_ne_zero_of_su2 hU (flow_ne_zero γ α B t hw')) ?_
  refine (hasDerivAt_mulVec (flow_hasDerivAt γ α B t (Uᴴ *ᵥ w)) U).congr_deriv ?_
  have hB : B • n = rot U *ᵥ ![0, 0, B] := by
    rw [← hn, ← mulVec_smul]
    congr 1
    apply ext_three <;> simp [north]
  rw [mulVec_mulVec, mulVec_mulVec, gen, gen, hB, pauliVec_rot hU, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc (U * _), su2_conjTranspose_mul hU, Matrix.mul_one]

/-- **Exact step, any direction.** Let `s` solve the equation with field `B n`, `|n| = 1`, let `w` lie
over `s(t)`, and let `u` be a `-1` eigenspinor of `n · σ`. Then
`s(t + τ) = hopf (H(u; e^{-αBτ}, γBτ) w)` for every real `τ`. -/
theorem IsLLG.step_exact_general {γ α B : ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {u : Fin 2 → ℂ}
    (hu : IsDown n u) {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α (B • n) s) (t τ : ℝ) {w : Fin 2 → ℂ}
    (hw : w ≠ 0) (hwt : hopf w = s t) :
    s (t + τ) = hopf (factor u (Real.exp (-(α * B * τ))) (γ * B * τ) *ᵥ w) := by
  obtain ⟨U, hU, hUn, hUd⟩ := exists_isDown hn
  have hback : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [mulVec_mulVec, su2_mul_conjTranspose hU, one_mulVec]
  have e := (h.shift t).unique (isLLG_conj_flow γ α B hU hUn hw) (t₀ := 0)
    (by simp only [add_zero, flow_zero, hback, hwt])
  rw [congrFun e τ, hu.factor_unique hUd, ← factor_conj (su2_mul_conjTranspose hU)]
  have h1 := flow_step γ α B 0 τ (Uᴴ *ᵥ w)
  rw [zero_add, flow_zero] at h1
  rw [h1, mulVec_smul, hopf_smul (Complex.exp_ne_zero _), ← mulVec_mulVec, ← mulVec_mulVec]

/-- The same step written in `ℝ³`. -/
theorem IsLLG.step_exact_dir {γ α B : ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {s : ℝ → Fin 3 → ℝ} (h : IsLLG γ α (B • n) s) (t τ : ℝ) (hs : s t ⬝ᵥ s t = 1) :
    s (t + τ) = dirMap n (Real.exp (-(α * B * τ))) (γ * B * τ) (s t) := by
  obtain ⟨U, hU, hUn, hUd⟩ := exists_isDown hn
  obtain ⟨w, hw, hwt⟩ := hopf_surjective hs
  rw [h.step_exact_general hn hUd t τ hw hwt, hopf_factor_dir hn hUd hw (Real.exp_pos _), hwt]

/-- Every field is `B n` with `B ≥ 0` and `n` a unit vector. -/
theorem exists_unit_direction (H₀ : Fin 3 → ℝ) :
    ∃ (B : ℝ) (n : Fin 3 → ℝ), 0 ≤ B ∧ n ⬝ᵥ n = 1 ∧ H₀ = B • n := by
  by_cases h : H₀ ⬝ᵥ H₀ = 0
  · exact ⟨0, north, le_rfl, north_mem, by rw [dotProduct_self_eq_zero.1 h, zero_smul]⟩
  · have hpos : 0 < H₀ ⬝ᵥ H₀ := lt_of_le_of_ne (by
      rw [dot_three]
      nlinarith [mul_self_nonneg (H₀ 0), mul_self_nonneg (H₀ 1), mul_self_nonneg (H₀ 2)]) (Ne.symm h)
    have hs := Real.mul_self_sqrt hpos.le
    have hne : √(H₀ ⬝ᵥ H₀) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨√(H₀ ⬝ᵥ H₀), (√(H₀ ⬝ᵥ H₀))⁻¹ • H₀, Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nth_rewrite 3 [← hs]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- **Global existence and uniqueness** on the sphere, for every constant field. -/
theorem llg_existsUnique (γ α : ℝ) (H₀ : Fin 3 → ℝ) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ⬝ᵥ s₀ = 1) :
    ∃! s : ℝ → Fin 3 → ℝ, s 0 = s₀ ∧ IsLLG γ α H₀ s := by
  obtain ⟨B, n, -, hn, rfl⟩ := exists_unit_direction H₀
  obtain ⟨U, hU, hUn, -⟩ := exists_isDown hn
  obtain ⟨w, hw, rfl⟩ := hopf_surjective hs₀
  refine ⟨_, ⟨?_, isLLG_conj_flow γ α B hU hUn hw⟩, ?_⟩
  · simp only [flow_zero]
    rw [mulVec_mulVec, su2_mul_conjTranspose hU, one_mulVec]
  · rintro v ⟨hv0, hv⟩
    refine hv.unique (isLLG_conj_flow γ α B hU hUn hw) (t₀ := 0) ?_
    simp only [flow_zero]
    rw [hv0, mulVec_mulVec, su2_mul_conjTranspose hU, one_mulVec]

/-! ### Conserved and dissipated quantities -/

section Quantities

variable {γ α B : ℝ} {n : Fin 3 → ℝ} {s : ℝ → Fin 3 → ℝ}

/-- `d/dt (s · n) = αB (1 - (s · n)²)`: no `γ`. -/
theorem IsLLG.height_hasDerivAt (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) {t : ℝ}
    (hs : s t ⬝ᵥ s t = 1) :
    HasDerivAt (fun τ => s τ ⬝ᵥ n) (α * B * (1 - (s t ⬝ᵥ n) ^ 2)) t := by
  refine (hasDerivAt_dot (h t) (hasDerivAt_const t n)).congr_deriv ?_
  rw [dotProduct_zero, add_zero]
  rw [dot_three] at hn hs ⊢
  rw [dot_three, llg_zero, llg_one, llg_two, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (α * B) * hn

theorem abs_dot_le_one {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    a ⬝ᵥ b ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [dot_three] at *
  constructor <;>
    nlinarith [mul_self_nonneg (a 0 - b 0), mul_self_nonneg (a 1 - b 1), mul_self_nonneg (a 2 - b 2),
      mul_self_nonneg (a 0 + b 0), mul_self_nonneg (a 1 + b 1), mul_self_nonneg (a 2 + b 2)]

/-- The rate is nonnegative when `αB ≥ 0`. (For `αB < 0` it is nonpositive.) -/
theorem height_rate_nonneg (hn : n ⬝ᵥ n = 1) {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (hαB : 0 ≤ α * B) : 0 ≤ α * B * (1 - (a ⬝ᵥ n) ^ 2) := by
  have h := abs_dot_le_one ha hn
  exact mul_nonneg hαB (by nlinarith [h.1, h.2])

theorem IsLLG.height_monotone (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1)
    (hαB : 0 ≤ α * B) : Monotone fun t => s t ⬝ᵥ n := by
  have hs' : ∀ t, s t ⬝ᵥ s t = 1 := fun t => by rw [h.normSq_eq 0, hs]
  refine monotone_of_deriv_nonneg (fun t => (h.height_hasDerivAt hn (hs' t)).differentiableAt)
    fun t => ?_
  rw [(h.height_hasDerivAt hn (hs' t)).deriv]
  exact height_rate_nonneg hn (hs' t) hαB

theorem dirMap_height (hn : n ⬝ᵥ n = 1) (r φ : ℝ) (a : Fin 3 → ℝ) :
    dirMap n r φ a ⬝ᵥ n = ((1 + r ^ 2) * (a ⬝ᵥ n) + (1 - r ^ 2)) / den r (a ⬝ᵥ n) := by
  rw [dirMap, add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_dotProduct, hn, dotProduct_comm (crossProduct n a),
    dot_self_cross]
  simp

/-- Transverse part relative to the axis `n`. -/
def perp (n a : Fin 3 → ℝ) : Fin 3 → ℝ := a - (a ⬝ᵥ n) • n

theorem dirMap_perp (hn : n ⬝ᵥ n = 1) (r φ : ℝ) (a : Fin 3 → ℝ) :
    perp n (dirMap n r φ a) = (2 * r / den r (a ⬝ᵥ n)) •
      (Real.cos φ • perp n a + Real.sin φ • crossProduct n (perp n a)) := by
  have hc : crossProduct n (perp n a) = crossProduct n a := by
    rw [perp, map_sub, map_smul, cross_self, smul_zero, sub_zero]
  rw [perp, dirMap_height hn, hc, dirMap, perp, add_sub_cancel_right]

/-- Closed form of the height: `(z₀ cosh a + sinh a) / (cosh a + z₀ sinh a)` with `a = αBt`. -/
theorem IsLLG.height_eq (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1) (t : ℝ) :
    s t ⬝ᵥ n = ((s 0 ⬝ᵥ n) * Real.cosh (α * B * t) + Real.sinh (α * B * t))
      / (Real.cosh (α * B * t) + (s 0 ⬝ᵥ n) * Real.sinh (α * B * t)) := by
  have e := h.step_exact_dir hn 0 t hs
  rw [zero_add] at e
  rw [e, dirMap_height hn, Real.cosh_eq, Real.sinh_eq, den, Real.exp_neg]
  have hE := Real.exp_pos (α * B * t)
  set E := Real.exp (α * B * t)
  set z := s 0 ⬝ᵥ n
  have e1 : (1 + E⁻¹ ^ 2) * z + (1 - E⁻¹ ^ 2)
      = (2 * E⁻¹) * (z * ((E + E⁻¹) / 2) + (E - E⁻¹) / 2) := by field_simp
  have e2 : (1 + E⁻¹ ^ 2) + (1 - E⁻¹ ^ 2) * z
      = (2 * E⁻¹) * ((E + E⁻¹) / 2 + z * ((E - E⁻¹) / 2)) := by field_simp
  rw [e1, e2, mul_div_mul_left _ _ (by positivity)]

/-- The height does not depend on `γ`: solutions with different precession and the same initial height
have the same height at all times. -/
theorem IsLLG.height_precession_indep (hn : n ⬝ᵥ n = 1) {γ' : ℝ} {s' : ℝ → Fin 3 → ℝ}
    (h : IsLLG γ α (B • n) s) (h' : IsLLG γ' α (B • n) s') (hs : s 0 ⬝ᵥ s 0 = 1)
    (hs' : s' 0 ⬝ᵥ s' 0 = 1) (h0 : s 0 ⬝ᵥ n = s' 0 ⬝ᵥ n) (t : ℝ) : s t ⬝ᵥ n = s' t ⬝ᵥ n := by
  rw [h.height_eq hn hs, h'.height_eq hn hs', h0]

/-- **Precession.** The transverse part at time `t` is the initial one, rotated about `n` by exactly
`γBt` and multiplied by a positive scalar that does not depend on `γ`. -/
theorem IsLLG.perp_eq (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1) (t : ℝ) :
    let r := Real.exp (-(α * B * t))
    0 < 2 * r / den r (s 0 ⬝ᵥ n) ∧ perp n (s t) = (2 * r / den r (s 0 ⬝ᵥ n)) •
      (Real.cos (γ * B * t) • perp n (s 0)
        + Real.sin (γ * B * t) • crossProduct n (perp n (s 0))) := by
  intro r
  refine ⟨div_pos (mul_pos two_pos (Real.exp_pos _))
    (den_pos (Real.exp_pos _) (abs_dot_le_one hs hn)), ?_⟩
  have e := h.step_exact_dir hn 0 t hs
  rw [zero_add] at e
  rw [e, dirMap_perp hn]

/-- **Meridian trapping.** For `γ = 0` the transverse part only changes by a positive factor, so the
solution stays on its half great circle, and every plane through `n` containing `s 0` is invariant. -/
theorem IsLLG.meridian (hn : n ⬝ᵥ n = 1) (h : IsLLG 0 α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1) (t : ℝ) :
    (∃ c : ℝ, 0 < c ∧ perp n (s t) = c • perp n (s 0)) ∧
      ∀ m : Fin 3 → ℝ, m ⬝ᵥ n = 0 → m ⬝ᵥ s 0 = 0 → m ⬝ᵥ s t = 0 := by
  obtain ⟨hc, e⟩ := h.perp_eq hn hs t
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at e
  refine ⟨⟨_, hc, e⟩, fun m hm hm0 => ?_⟩
  have h1 : ∀ a, m ⬝ᵥ perp n a = m ⬝ᵥ a := fun a => by
    rw [perp, dotProduct_sub, dotProduct_smul, hm, smul_zero, sub_zero]
  rw [← h1, e, dotProduct_smul, h1, hm0, smul_zero]

/-- `(a · (b × c))² = |a|² |b|² |c|²` for pairwise orthogonal vectors. -/
theorem triple_sq {a b c : Fin 3 → ℝ} (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    (a ⬝ᵥ crossProduct b c) ^ 2 = (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) := by
  have key : (a ⬝ᵥ crossProduct b c) ^ 2 = (a ⬝ᵥ a) * ((b ⬝ᵥ b) * (c ⬝ᵥ c) - (b ⬝ᵥ c) ^ 2)
      - (a ⬝ᵥ b) * ((a ⬝ᵥ b) * (c ⬝ᵥ c) - (b ⬝ᵥ c) * (a ⬝ᵥ c))
      + (a ⬝ᵥ c) * ((a ⬝ᵥ b) * (b ⬝ᵥ c) - (b ⬝ᵥ b) * (a ⬝ᵥ c)) := by
    simp only [dot_three, cross_zero, cross_one, cross_two]
    ring
  rw [key, hab, hac, hbc]
  ring

/-- **Escape from the meridian.** If `γB ≠ 0` and `s 0 ≠ ±n`, no plane through `n` containing `s 0` is
invariant: a quarter turn `t = π / (2γB)` leaves it. -/
theorem IsLLG.leaves_meridian (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1)
    (hγB : γ * B ≠ 0) (hp : perp n (s 0) ≠ 0) {m : Fin 3 → ℝ} (hm : m ≠ 0) (hmn : m ⬝ᵥ n = 0)
    (hm0 : m ⬝ᵥ s 0 = 0) : m ⬝ᵥ s (Real.pi / (2 * (γ * B))) ≠ 0 := by
  obtain ⟨hc, e⟩ := h.perp_eq hn hs (Real.pi / (2 * (γ * B)))
  have ha : γ * B * (Real.pi / (2 * (γ * B))) = Real.pi / 2 := by
    obtain ⟨hγ, hB⟩ := mul_ne_zero_iff.1 hγB
    field_simp
  rw [ha, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at e
  have h1 : ∀ a, m ⬝ᵥ perp n a = m ⬝ᵥ a := fun a => by
    rw [perp, dotProduct_sub, dotProduct_smul, hmn, smul_zero, sub_zero]
  rw [← h1, e, dotProduct_smul, smul_eq_mul]
  refine mul_ne_zero hc.ne' fun h0 => ?_
  have hnp : n ⬝ᵥ perp n (s 0) = 0 := by
    rw [perp, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, dotProduct_comm, sub_self]
  have h2 := triple_sq hmn (by rw [h1, hm0]) hnp
  rw [h0, hn, mul_one] at h2
  have h3 : m ⬝ᵥ m ≠ 0 := fun h => hm (dotProduct_self_eq_zero.1 h)
  have h4 : perp n (s 0) ⬝ᵥ perp n (s 0) ≠ 0 := fun h => hp (dotProduct_self_eq_zero.1 h)
  exact mul_ne_zero h3 h4 (by rw [← h2]; ring)

theorem perp_eq_zero_iff (hn : n ⬝ᵥ n = 1) {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    perp n a = 0 ↔ a = n ∨ a = -n := by
  constructor
  · intro h
    have h1 : a = (a ⬝ᵥ n) • n := sub_eq_zero.1 h
    have h2 : (a ⬝ᵥ n) ^ 2 = 1 := by
      have := ha
      rw [h1, smul_dotProduct, dotProduct_smul, hn] at this
      simpa [sq] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm) with h3 | h3
    · left; rw [h1, h3, one_smul]
    · right; rw [h1, h3, neg_one_smul]
  · rintro (rfl | rfl)
    · rw [perp, hn, one_smul, sub_self]
    · rw [perp, neg_dotProduct, hn, neg_one_smul, sub_self]

/-- **Alignment.** If `αB > 0` and `s 0 ≠ -n`, then `s(t) · n → 1`. -/
theorem IsLLG.height_tendsto (hn : n ⬝ᵥ n = 1) (h : IsLLG γ α (B • n) s) (hs : s 0 ⬝ᵥ s 0 = 1)
    (hαB : 0 < α * B) (h0 : s 0 ⬝ᵥ n ≠ -1) : Tendsto (fun t => s t ⬝ᵥ n) atTop (𝓝 1) := by
  have hr : Tendsto (fun t : ℝ => Real.exp (-(α * B * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hαB)
  have hne : (1 + (0 : ℝ) ^ 2) + (1 - (0 : ℝ) ^ 2) * (s 0 ⬝ᵥ n) ≠ 0 := by
    intro h'; apply h0; linarith
  have h1 := (((hr.pow 2).const_add 1).mul_const (s 0 ⬝ᵥ n)).add ((hr.pow 2).const_sub 1)
  have h2 := ((hr.pow 2).const_add 1).add (((hr.pow 2).const_sub 1).mul_const (s 0 ⬝ᵥ n))
  have h3 := h1.div h2 hne
  have h4 : ((1 + (0 : ℝ) ^ 2) * (s 0 ⬝ᵥ n) + (1 - (0 : ℝ) ^ 2))
      / ((1 + (0 : ℝ) ^ 2) + (1 - (0 : ℝ) ^ 2) * (s 0 ⬝ᵥ n)) = 1 := by
    rw [div_eq_one_iff_eq hne]; ring
  rw [h4] at h3
  refine h3.congr fun t => ?_
  have e := h.step_exact_dir hn 0 t hs
  rw [zero_add] at e
  rw [e, dirMap_height hn]
  rfl

end Quantities

end SpinorWY
