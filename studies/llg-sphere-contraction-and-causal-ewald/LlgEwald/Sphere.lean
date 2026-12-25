import Mathlib

/-!
# Family 1a: exact algebra of the LLG field and of the Cayley / Rodrigues step

Vectors are `Fin 3 → K` (or `n → K` for the general Cayley transform), with squared Euclidean
norm written `s ⬝ᵥ s`, so every identity holds over any commutative ring or (ordered) field and
specialises verbatim to both `ℝ` and `ℚ`.
-/

namespace LlgEwald

open Matrix

section Ring

variable {R : Type*} [CommRing R]

theorem ext3 {A : Type*} {a b : Fin 3 → A} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem cross_zero_apply (a b : Fin 3 → R) : (a ⨯₃ b) 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross_apply]

theorem cross_one_apply (a b : Fin 3 → R) : (a ⨯₃ b) 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross_apply]

theorem cross_two_apply (a b : Fin 3 → R) : (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross_apply]

/-- The Landau–Lifshitz–Gilbert field `F(s,H) = -γ (s × H) - α (s × (s × H))`. -/
def llg (γ α : R) (s H : Fin 3 → R) : Fin 3 → R :=
  -(γ • (s ⨯₃ H)) - α • (s ⨯₃ (s ⨯₃ H))

/-- `s · F(s,H) = 0` identically. -/
theorem llg_orthogonal (γ α : R) (s H : Fin 3 → R) : s ⬝ᵥ llg γ α s H = 0 := by
  simp only [llg, cross_apply, vec3_dotProduct, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
  ring

/-- `(-H) · F(s,H) = -α ‖s × H‖²` identically. -/
theorem llg_energy_identity (γ α : R) (s H : Fin 3 → R) :
    (-H) ⬝ᵥ llg γ α s H = -α * ((s ⨯₃ H) ⬝ᵥ (s ⨯₃ H)) := by
  simp only [llg, cross_apply, vec3_dotProduct, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
  ring

/-- The LLG field is an instantaneous rotation: `F(s,H) = ω × s` with `ω = γ H + α (s × H)`. -/
theorem llg_eq_rotation (γ α : R) (s H : Fin 3 → R) :
    llg γ α s H = (γ • H + α • (s ⨯₃ H)) ⨯₃ s := by
  apply ext3 <;> simp only [llg, cross_zero_apply, cross_one_apply, cross_two_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

end Ring

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem dot_self_nonneg {n : Type*} [Fintype n] (v : n → K) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_self_eq_zero {n : Type*} [Fintype n] {v : n → K} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).1 h
    ext i
    exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))
  · rintro rfl
    simp

/-- Energy is non-increasing for `α ≥ 0`. -/
theorem llg_energy_nonpos (γ : K) {α : K} (hα : 0 ≤ α) (s H : Fin 3 → K) :
    (-H) ⬝ᵥ llg γ α s H ≤ 0 := by
  rw [llg_energy_identity]
  have := mul_nonneg hα (dot_self_nonneg (s ⨯₃ H))
  linarith

/-- For `α > 0` the dissipation vanishes exactly when `s × H = 0`. (For `α = 0` it vanishes
identically, so strict positivity is needed.) -/
theorem llg_energy_eq_zero_iff_cross (γ : K) {α : K} (hα : 0 < α) (s H : Fin 3 → K) :
    (-H) ⬝ᵥ llg γ α s H = 0 ↔ s ⨯₃ H = 0 := by
  rw [llg_energy_identity, neg_mul, neg_eq_zero, mul_eq_zero, dot_self_eq_zero]
  simp [hα.ne']

/-- For `α > 0` and `H ≠ 0` the dissipation vanishes exactly when `s ∥ H`. -/
theorem llg_energy_eq_zero_iff_parallel (γ : K) {α : K} (hα : 0 < α) (s : Fin 3 → K)
    {H : Fin 3 → K} (hH : H ≠ 0) :
    (-H) ⬝ᵥ llg γ α s H = 0 ↔ ∃ c : K, s = c • H := by
  rw [llg_energy_eq_zero_iff_cross γ hα]
  constructor
  · intro h
    refine ⟨(s ⬝ᵥ H) / (H ⬝ᵥ H), ?_⟩
    have hHH : H ⬝ᵥ H ≠ 0 := fun h0 => hH (dot_self_eq_zero.1 h0)
    have key := cross_cross_eq_smul_sub_smul s H H
    rw [h] at key
    have key' : (s ⬝ᵥ H) • H = (H ⬝ᵥ H) • s := by
      have : (0 : Fin 3 → K) = (s ⬝ᵥ H) • H - (H ⬝ᵥ H) • s := by simpa using key
      exact sub_eq_zero.1 this.symm
    rw [div_eq_inv_mul, mul_smul, key', smul_smul, inv_mul_cancel₀ hHH, one_smul]
  · rintro ⟨c, rfl⟩
    simp

/-- On the unit sphere the only zeros of the dissipation are the two poles `±n` of the field axis,
where `H = η n`, `n · n = 1`, `η ≠ 0`. -/
theorem llg_energy_eq_zero_iff_poles (γ : K) {α η : K} (hα : 0 < α) (hη : η ≠ 0)
    {s n : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) :
    (-(η • n)) ⬝ᵥ llg γ α s (η • n) = 0 ↔ s = n ∨ s = -n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hH : η • n ≠ 0 := smul_ne_zero hη hn0
  rw [llg_energy_eq_zero_iff_parallel γ hα s hH]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_smul] at hs ⊢
    have h1 : (c * η) * (c * η) = 1 := by
      simpa [smul_dotProduct, dotProduct_smul, hn] using hs
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨η⁻¹, by rw [smul_smul, inv_mul_cancel₀ hη, one_smul]⟩
    · exact ⟨-η⁻¹, by rw [smul_smul, neg_mul, inv_mul_cancel₀ hη, neg_one_smul]⟩

/-! ### Rodrigues / Cayley rational rotation in dimension three -/

/-- The rational rotation `s' = s + 2/(1+‖Ω‖²) (Ω × s + Ω × (Ω × s))`. -/
def rodrigues (Ω s : Fin 3 → K) : Fin 3 → K :=
  s + (2 / (1 + Ω ⬝ᵥ Ω)) • (Ω ⨯₃ s + Ω ⨯₃ (Ω ⨯₃ s))

theorem one_add_dot_self_pos {n : Type*} [Fintype n] (v : n → K) : 0 < 1 + v ⬝ᵥ v := by
  have := dot_self_nonneg v
  linarith

/-- `‖rodrigues Ω s‖² = ‖s‖²` for all `Ω, s`, over any ordered field. -/
theorem rodrigues_normSq (Ω s : Fin 3 → K) :
    rodrigues Ω s ⬝ᵥ rodrigues Ω s = s ⬝ᵥ s := by
  have h1 : s ⬝ᵥ (Ω ⨯₃ s + Ω ⨯₃ (Ω ⨯₃ s)) = -((Ω ⨯₃ s) ⬝ᵥ (Ω ⨯₃ s)) := by
    simp only [cross_apply, vec3_dotProduct, Pi.add_apply, cons_val_zero, cons_val_one, cons_val]
    ring
  have h2 : (Ω ⨯₃ s + Ω ⨯₃ (Ω ⨯₃ s)) ⬝ᵥ (Ω ⨯₃ s + Ω ⨯₃ (Ω ⨯₃ s))
      = (1 + Ω ⬝ᵥ Ω) * ((Ω ⨯₃ s) ⬝ᵥ (Ω ⨯₃ s)) := by
    simp only [cross_apply, vec3_dotProduct, Pi.add_apply, cons_val_zero, cons_val_one, cons_val]
    ring
  have hd := (one_add_dot_self_pos Ω).ne'
  rw [rodrigues, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_comm (Ω ⨯₃ s + Ω ⨯₃ (Ω ⨯₃ s)) s, h1, h2]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The real instance of `rodrigues_normSq`. -/
theorem rodrigues_normSq_real (Ω s : Fin 3 → ℝ) :
    rodrigues Ω s ⬝ᵥ rodrigues Ω s = s ⬝ᵥ s := rodrigues_normSq Ω s

/-- The exact rational instance of `rodrigues_normSq`. -/
theorem rodrigues_normSq_rat (Ω s : Fin 3 → ℚ) :
    rodrigues Ω s ⬝ᵥ rodrigues Ω s = s ⬝ᵥ s := rodrigues_normSq Ω s

/-! ### The Cayley transform of a skew-symmetric matrix in any dimension -/

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem skew_quadratic_form_zero {A : Matrix n n K} (hA : Aᵀ = -A) (v : n → K) :
    v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  linarith

/-- `I - c A` is invertible for skew-symmetric `A` and every scalar `c`. -/
theorem isUnit_one_sub_smul_skew {A : Matrix n n K} (hA : Aᵀ = -A) (c : K) :
    IsUnit (1 - c • A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : (1 - c • A) *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
  have h1 : (x - y) ⬝ᵥ ((1 - c • A) *ᵥ (x - y)) = (x - y) ⬝ᵥ (x - y) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      skew_quadratic_form_zero hA, smul_zero, sub_zero]
  rw [h0, dotProduct_zero] at h1
  exact sub_eq_zero.1 (dot_self_eq_zero.1 h1.symm)

/-- The Cayley transform `C(A) = (I - h/2 A)⁻¹ (I + h/2 A)`. -/
noncomputable def cayley (A : Matrix n n K) (h : K) : Matrix n n K :=
  (1 - (h / 2) • A)⁻¹ * (1 + (h / 2) • A)

/-- `C(A) s` solves the implicit midpoint equation `(I - h/2 A) s' = (I + h/2 A) s`. -/
theorem cayley_mulVec_spec {A : Matrix n n K} (hA : Aᵀ = -A) (h : K) (s : n → K) :
    (1 - (h / 2) • A) *ᵥ (cayley A h *ᵥ s) = (1 + (h / 2) • A) *ᵥ s := by
  have hu := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_smul_skew hA (h / 2))
  rw [cayley, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

/-- Any solution of `(I - c A) y = (I + c A) s` with `A` skew has the norm of `s`. -/
theorem skew_midpoint_normSq {A : Matrix n n K} (hA : Aᵀ = -A) (c : K) {s y : n → K}
    (hy : (1 - c • A) *ᵥ y = (1 + c • A) *ᵥ s) : y ⬝ᵥ y = s ⬝ᵥ s := by
  have h1 : y - s = c • (A *ᵥ (y + s)) := by
    simp only [sub_mulVec, add_mulVec, one_mulVec, smul_mulVec] at hy
    rw [mulVec_add, smul_add]
    linear_combination (exp := 1) hy
  have h2 : (y + s) ⬝ᵥ (y - s) = 0 := by
    rw [h1, dotProduct_smul, skew_quadratic_form_zero hA, smul_zero]
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm s y] at h2
  linarith

/-- **Exact sphere preservation**: `‖C(A) s‖² = ‖s‖²` for every skew-symmetric `A`. -/
theorem cayley_normSq {A : Matrix n n K} (hA : Aᵀ = -A) (h : K) (s : n → K) :
    (cayley A h *ᵥ s) ⬝ᵥ (cayley A h *ᵥ s) = s ⬝ᵥ s :=
  skew_midpoint_normSq hA (h / 2) (cayley_mulVec_spec hA h s)

/-- The matrix of `v ↦ ω × v`. -/
def skew3 (ω : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem skew3_mulVec (ω v : Fin 3 → K) : skew3 ω *ᵥ v = ω ⨯₃ v := by
  apply ext3 <;> simp only [skew3, cross_zero_apply, cross_one_apply, cross_two_apply,
    mulVec, vec3_dotProduct, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val] <;> ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem skew3_transpose (ω : Fin 3 → K) : (skew3 ω)ᵀ = -skew3 ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew3]

/-- The Rodrigues formula *is* the Cayley transform of the cross-product operator:
`C([ω]×) s = rodrigues ((h/2) ω) s`. -/
theorem cayley_skew3_eq_rodrigues (ω : Fin 3 → K) (h : K) (s : Fin 3 → K) :
    cayley (skew3 ω) h *ᵥ s = rodrigues ((h / 2) • ω) s := by
  have hinj := mulVec_injective_iff_isUnit.2
    (isUnit_one_sub_smul_skew (skew3_transpose ω) (h / 2))
  apply hinj
  change (1 - (h / 2) • skew3 ω) *ᵥ (cayley (skew3 ω) h *ᵥ s) =
    (1 - (h / 2) • skew3 ω) *ᵥ rodrigues ((h / 2) • ω) s
  rw [cayley_mulVec_spec (skew3_transpose ω)]
  simp only [sub_mulVec, add_mulVec, one_mulVec, smul_mulVec, skew3_mulVec]
  have hs : ∀ v : Fin 3 → K, (h / 2) • (ω ⨯₃ v) = ((h / 2) • ω) ⨯₃ v := fun v => by simp
  rw [hs, hs]
  generalize (h / 2) • ω = Ω
  have hd := (one_add_dot_self_pos Ω).ne'
  have hc : Ω ⨯₃ (Ω ⨯₃ (Ω ⨯₃ s)) = -((Ω ⬝ᵥ Ω) • (Ω ⨯₃ s)) := by
    apply ext3 <;> simp only [cross_zero_apply, cross_one_apply, cross_two_apply,
      vec3_dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have h2 : (2 / (1 + Ω ⬝ᵥ Ω)) * (1 + Ω ⬝ᵥ Ω) = 2 := by field_simp
  rw [rodrigues, map_add, map_smul, map_add, hc]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (-(Ω ⨯₃ s) i) * h2

/-- The nonlinear implicit midpoint step for LLG preserves the sphere exactly: *any* solution
`s'` of `s' = s + h F((s+s')/2, H)` satisfies `‖s'‖² = ‖s‖²`. -/
theorem midpoint_step_normSq (γ α h : K) (H : Fin 3 → K) {s s' : Fin 3 → K}
    (hstep : s' = s + h • llg γ α ((1 / 2 : K) • (s + s')) H) : s' ⬝ᵥ s' = s ⬝ᵥ s := by
  have h0 := llg_orthogonal γ α ((1 / 2 : K) • (s + s')) H
  have h1 : s' - s = h • llg γ α ((1 / 2 : K) • (s + s')) H := by
    rw [sub_eq_iff_eq_add']; exact hstep
  have h2 : ((1 / 2 : K) • (s + s')) ⬝ᵥ (s' - s) = 0 := by
    rw [h1, dotProduct_smul, h0, smul_zero]
  rw [smul_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm s' s,
    smul_eq_mul] at h2
  linarith

end Ordered

/-! ### Euclidean-norm forms over `ℝ` -/

theorem norm_toLp_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

theorem norm_toLp_eq_iff {n : Type*} [Fintype n] (v w : n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ ↔
      v ⬝ᵥ v = w ⬝ᵥ w := by
  rw [← norm_toLp_sq, ← norm_toLp_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- `‖C(A) s‖₂ = ‖s‖₂` in `EuclideanSpace ℝ n`, for any finite index type `n`. -/
theorem cayley_norm {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : Aᵀ = -A)
    (h : ℝ) (s : n → ℝ) :
    ‖(WithLp.toLp 2 (cayley A h *ᵥ s) : EuclideanSpace ℝ n)‖ =
      ‖(WithLp.toLp 2 s : EuclideanSpace ℝ n)‖ :=
  (norm_toLp_eq_iff _ _).2 (cayley_normSq hA h s)

/-- `‖rodrigues Ω s‖₂ = ‖s‖₂` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem rodrigues_norm (Ω s : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (rodrigues Ω s) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin 3))‖ :=
  (norm_toLp_eq_iff _ _).2 (rodrigues_normSq Ω s)

end LlgEwald
