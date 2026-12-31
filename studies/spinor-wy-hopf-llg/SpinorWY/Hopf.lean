import Mathlib

/-!
# The Hopf map

`hopf w = (2 Re (w̄₁w₂), 2 Im (w̄₁w₂), |w₁|² - |w₂|²) / (|w₁|² + |w₂|²)`. In Lean the coordinates are
`w 0` and `w 1`, and `hopf 0 = 0` because division by zero is zero; every statement about the
sphere assumes `w ≠ 0`.
-/

namespace SpinorWY

open Matrix
open scoped ComplexConjugate

/-- `|w₁|² + |w₂|²`. -/
noncomputable def spinNormSq (w : Fin 2 → ℂ) : ℝ := Complex.normSq (w 0) + Complex.normSq (w 1)

/-- The Hopf map `ℂ² → ℝ³`. -/
noncomputable def hopf (w : Fin 2 → ℂ) : Fin 3 → ℝ :=
  (1 / spinNormSq w) • ![2 * (conj (w 0) * w 1).re, 2 * (conj (w 0) * w 1).im,
    Complex.normSq (w 0) - Complex.normSq (w 1)]

theorem spinNormSq_pos {w : Fin 2 → ℂ} (hw : w ≠ 0) : 0 < spinNormSq w := by
  unfold spinNormSq
  by_contra h
  have h₀ := Complex.normSq_nonneg (w 0)
  have h₁ := Complex.normSq_nonneg (w 1)
  apply hw
  ext i
  fin_cases i
  · exact Complex.normSq_eq_zero.1 (by change Complex.normSq (w 0) = 0; linarith)
  · exact Complex.normSq_eq_zero.1 (by change Complex.normSq (w 1) = 0; linarith)

theorem spinNormSq_smul (c : ℂ) (w : Fin 2 → ℂ) :
    spinNormSq (c • w) = Complex.normSq c * spinNormSq w := by
  simp [spinNormSq, mul_add]

theorem hopf_zero_apply (w : Fin 2 → ℂ) :
    hopf w 0 = 2 * (conj (w 0) * w 1).re / spinNormSq w := by
  simp [hopf]; ring

theorem hopf_one_apply (w : Fin 2 → ℂ) :
    hopf w 1 = 2 * (conj (w 0) * w 1).im / spinNormSq w := by
  simp [hopf]; ring

theorem hopf_two_apply (w : Fin 2 → ℂ) :
    hopf w 2 = (Complex.normSq (w 0) - Complex.normSq (w 1)) / spinNormSq w := by
  simp [hopf]; ring

theorem dot_three (a b : Fin 3 → ℝ) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem mulVec_three (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

theorem ext_three {α : Type*} {a b : Fin 3 → α} (h₀ : a 0 = b 0) (h₁ : a 1 = b 1)
    (h₂ : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption

/-- The complex transverse coordinate `x + iy` of `hopf w` is `2 w̄₁ w₂ / (|w₁|² + |w₂|²)`. -/
theorem hopf_transverse (w : Fin 2 → ℂ) :
    (⟨hopf w 0, hopf w 1⟩ : ℂ) = 2 * (conj (w 0) * w 1) / (spinNormSq w : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re, hopf_zero_apply]; simp
  · rw [Complex.div_ofReal_im, hopf_one_apply]; simp

/-! ### The sphere and projective invariance -/

/-- `‖hopf w‖² = 1` for `w ≠ 0`. -/
theorem hopf_dot_self {w : Fin 2 → ℂ} (hw : w ≠ 0) : hopf w ⬝ᵥ hopf w = 1 := by
  have h := (spinNormSq_pos hw).ne'
  rw [dot_three, hopf_zero_apply, hopf_one_apply, hopf_two_apply]
  field_simp
  simp only [spinNormSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The same statement for the Euclidean norm. -/
theorem norm_hopf {w : Fin 2 → ℂ} (hw : w ≠ 0) : ‖WithLp.toLp 2 (hopf w)‖ = 1 := by
  have h := hopf_dot_self hw
  rw [dot_three] at h
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- `hopf (λ w) = hopf w` for `λ ≠ 0`. -/
theorem hopf_smul {c : ℂ} (hc : c ≠ 0) (w : Fin 2 → ℂ) : hopf (c • w) = hopf w := by
  have hc' : Complex.normSq c ≠ 0 := (Complex.normSq_pos.2 hc).ne'
  have e : conj ((c • w) 0) * (c • w) 1 = (Complex.normSq c : ℂ) * (conj (w 0) * w 1) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  apply ext_three
  · rw [hopf_zero_apply, hopf_zero_apply, spinNormSq_smul, e, Complex.re_ofReal_mul]
    rw [mul_left_comm, mul_div_mul_left _ _ hc']
  · rw [hopf_one_apply, hopf_one_apply, spinNormSq_smul, e, Complex.im_ofReal_mul]
    rw [mul_left_comm, mul_div_mul_left _ _ hc']
  · rw [hopf_two_apply, hopf_two_apply, spinNormSq_smul]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← mul_sub, mul_div_mul_left _ _ hc']

/-- The fibres are exactly the punctured complex lines. -/
theorem hopf_eq_iff {w w' : Fin 2 → ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    hopf w = hopf w' ↔ ∃ c : ℂ, c ≠ 0 ∧ w' = c • w := by
  constructor
  · intro h
    have hN := (spinNormSq_pos hw).ne'
    have hN' := (spinNormSq_pos hw').ne'
    have hNc : (spinNormSq w : ℂ) ≠ 0 := by exact_mod_cast hN
    have hNc' : (spinNormSq w' : ℂ) ≠ 0 := by exact_mod_cast hN'
    have ht : 2 * (conj (w 0) * w 1) / (spinNormSq w : ℂ)
        = 2 * (conj (w' 0) * w' 1) / (spinNormSq w' : ℂ) := by
      rw [← hopf_transverse, ← hopf_transverse, h]
    have hz : (Complex.normSq (w 0) - Complex.normSq (w 1)) / spinNormSq w
        = (Complex.normSq (w' 0) - Complex.normSq (w' 1)) / spinNormSq w' := by
      rw [← hopf_two_apply, ← hopf_two_apply, h]
    rw [div_eq_div_iff hNc hNc'] at ht
    rw [div_eq_div_iff hN hN'] at hz
    -- `|w₁|²/N` and `|w₂|²/N` agree
    have h0 : Complex.normSq (w 0) * spinNormSq w' = Complex.normSq (w' 0) * spinNormSq w := by
      unfold spinNormSq at hz ⊢; linarith
    have h1 : Complex.normSq (w 1) * spinNormSq w' = Complex.normSq (w' 1) * spinNormSq w := by
      unfold spinNormSq at hz ⊢; linarith
    have h0c : conj (w 0) * w 0 * (spinNormSq w' : ℂ) = conj (w' 0) * w' 0 * spinNormSq w := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]; exact_mod_cast h0
    have h1c : conj (w 1) * w 1 * (spinNormSq w' : ℂ) = conj (w' 1) * w' 1 * spinNormSq w := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]; exact_mod_cast h1
    have ht' : conj (w 1) * w 0 * (spinNormSq w' : ℂ) = conj (w' 1) * w' 0 * spinNormSq w := by
      have := congrArg conj ht
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat] at this
      linear_combination this / 2
    -- `w` and `w'` are proportional through `⟨w, w'⟩`
    set c : ℂ := (conj (w 0) * w' 0 + conj (w 1) * w' 1) / spinNormSq w with hc
    have hcw : w' = c • w := by
      have hNw : (spinNormSq w : ℂ) = conj (w 0) * w 0 + conj (w 1) * w 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, spinNormSq]
        push_cast; rfl
      have hNw' : (spinNormSq w' : ℂ) = conj (w' 0) * w' 0 + conj (w' 1) * w' 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, spinNormSq]
        push_cast; rfl
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, hc]
      rw [div_mul_eq_mul_div, eq_div_iff hNc]
      apply mul_right_cancel₀ hNc'
      fin_cases i
      · simp only [Fin.zero_eta]
        linear_combination (-(w' 0)) * h0c - (w' 1) * ht' + (w' 0 * spinNormSq w) * hNw'
      · simp only [Fin.mk_one]
        linear_combination (-(w' 1)) * h1c - (w' 0) * (ht / 2) + (w' 1 * spinNormSq w) * hNw'
    refine ⟨c, ?_, hcw⟩
    rintro h0
    rw [h0, zero_smul] at hcw
    exact hw' hcw
  · rintro ⟨c, hc, rfl⟩
    exact (hopf_smul hc w).symm

/-- Every point of the unit sphere is attained. -/
theorem hopf_surjective {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ hopf w = s := by
  rw [dot_three] at hs
  by_cases h : 1 + s 2 = 0
  · have h2 : s 2 = -1 := by linarith
    have h0 : s 0 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
    have h1 : s 1 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
    refine ⟨![0, 1], fun e => by simpa using congrFun e 1, ?_⟩
    apply ext_three
    · rw [hopf_zero_apply, h0]; simp
    · rw [hopf_one_apply, h1]; simp
    · rw [hopf_two_apply, h2]; simp [spinNormSq]
  · refine ⟨![((1 + s 2 : ℝ) : ℂ), ⟨s 0, s 1⟩], fun e => h ?_, ?_⟩
    · simpa [Complex.ext_iff] using congrFun e 0
    · have hN : spinNormSq ![((1 + s 2 : ℝ) : ℂ), ⟨s 0, s 1⟩] = 2 * (1 + s 2) := by
        simp only [spinNormSq, cons_val_zero, cons_val_one, Complex.normSq_apply,
          Complex.ofReal_re, Complex.ofReal_im]
        linarith
      apply ext_three
      · rw [hopf_zero_apply, hN]
        simp only [cons_val_zero, cons_val_one, Complex.conj_ofReal, Complex.re_ofReal_mul]
        field_simp
      · rw [hopf_one_apply, hN]
        simp only [cons_val_zero, cons_val_one, Complex.conj_ofReal, Complex.im_ofReal_mul]
        field_simp
      · rw [hopf_two_apply, hN]
        simp only [cons_val_zero, cons_val_one, Complex.normSq_apply, Complex.ofReal_re,
          Complex.ofReal_im]
        rw [div_eq_iff (by simpa using h)]
        linarith

/-- North pole. -/
def north : Fin 3 → ℝ := ![0, 0, 1]

/-- South pole. -/
def south : Fin 3 → ℝ := ![0, 0, -1]

theorem north_mem : north ⬝ᵥ north = 1 := by simp [north]

theorem south_mem : south ⬝ᵥ south = 1 := by simp [south]

/-- The unit sphere in `ℝ³`. -/
abbrev Sphere : Type := {s : Fin 3 → ℝ // s ⬝ᵥ s = 1}

/-- The Hopf map on `ℂP¹`. -/
noncomputable def hopfProj : Projectivization ℂ (Fin 2 → ℂ) → Sphere :=
  Projectivization.lift (fun w => ⟨hopf w.1, hopf_dot_self w.2⟩) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (h : a = t • b)
    apply Subtype.ext
    have ht : t ≠ 0 := by rintro rfl; exact ha (by simpa using h)
    simp only [h]
    exact hopf_smul ht b)

/-- `ℂP¹ → S²` is a bijection. -/
theorem hopfProj_bijective : Function.Bijective hopfProj := by
  constructor
  · intro p q
    induction p using Projectivization.ind with | _ a ha
    induction q using Projectivization.ind with | _ b hb
    intro h
    have h' : hopf a = hopf b := congrArg Subtype.val h
    obtain ⟨c, -, hc⟩ := (hopf_eq_iff ha hb).1 h'
    exact ((Projectivization.mk_eq_mk_iff' ℂ b a hb ha).2 ⟨c, hc.symm⟩).symm
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw, h⟩ := hopf_surjective hs
    exact ⟨Projectivization.mk ℂ w hw, Subtype.ext h⟩

/-! ### Pauli matrices -/

/-- `σ₁, σ₂, σ₃`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- `a · σ` for `a ∈ ℝ³`. -/
noncomputable def pauliVec (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ i, (a i : ℂ) • pauli i

theorem pauliVec_eq (a : Fin 3 → ℝ) :
    pauliVec a = !![(a 2 : ℂ), a 0 - a 1 * Complex.I; a 0 + a 1 * Complex.I, -(a 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliVec, pauli, Fin.sum_univ_three, sub_eq_add_neg]

theorem star_dot_self_eq (w : Fin 2 → ℂ) : star w ⬝ᵥ w = (spinNormSq w : ℂ) := by
  simp [dotProduct, Fin.sum_univ_two, spinNormSq, Complex.normSq_eq_conj_mul_self]

/-- The Hopf coordinates are the Rayleigh quotients of the Pauli matrices. -/
theorem hopf_eq_pauli (w : Fin 2 → ℂ) (i : Fin 3) :
    (hopf w i : ℂ) = (star w ⬝ᵥ (pauli i *ᵥ w)) / (star w ⬝ᵥ w) := by
  rw [star_dot_self_eq]
  fin_cases i
  · rw [Fin.zero_eta, hopf_zero_apply, Complex.ofReal_div]
    congr 1
    apply Complex.ext <;>
      simp [pauli, dotProduct, Fin.sum_univ_two, mulVec] <;> ring
  · rw [Fin.mk_one, hopf_one_apply, Complex.ofReal_div]
    congr 1
    apply Complex.ext <;>
      simp [pauli, dotProduct, Fin.sum_univ_two, mulVec] <;> ring
  · change ((hopf w 2 : ℝ) : ℂ) = _
    rw [hopf_two_apply, Complex.ofReal_div]
    congr 1
    simp [pauli, dotProduct, Fin.sum_univ_two, mulVec, Complex.normSq_eq_conj_mul_self]
    ring

end SpinorWY
