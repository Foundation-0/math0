import PolarSubspace.Polar

/-!
# The Cayley transform of a partial complex structure without an inverse

`J` is a partial complex structure if `Jᵀ = -J` and `J² = -P` for an orthogonal projection `P`.
For such `J` the matrix `R(τ) = I - 2τ/(1+τ²) J + 2τ²/(1+τ²) J²` equals the Cayley transform
`(I + τ J)⁻¹ (I - τ J)`. It is orthogonal and fixes the null space of `J`.
If the singular value is `σ` instead of one, the exact error is computed.
-/

namespace PolarSubspace

open Mat

variable {n k : Nat}

/-- `Jᵀ = -J`, `J² = -P`, and `P` is an orthogonal projection. -/
structure PartialComplex (J P : Mat n n) : Prop where
  skew : Jᵀ = -J
  sq : J * J = -P
  symm : Pᵀ = P
  idem : P * P = P

/-- The matrix `I - 2τ/(1+τ²) J + 2τ²/(1+τ²) J²`. -/
def rodrigues (τ : Rat) (J : Mat n n) : Mat n n :=
  1 - (2 * τ / (1 + τ ^ 2)) • J + (2 * τ ^ 2 / (1 + τ ^ 2)) • (J * J)

theorem one_add_sq_pos (τ : Rat) : 0 < 1 + τ ^ 2 := by have := sq_nonneg τ; grind

/-- `J P = J` follows from the definition. -/
theorem PartialComplex.mul_right {J P : Mat n n} (h : PartialComplex J P) : J * P = J := by
  have e : Jᵀ * J = P := by
    rw [h.skew, Mat.neg_mul, h.sq]; apply ext; intro i j; simp
  apply Eq.symm; apply eq_of_sub_eq_zero; apply eq_zero_of_tr_mul_self
  have a1 : Jᵀ * (J * P) = P := by rw [← Mat.mul_assoc, e, h.idem]
  have a2 : P * Jᵀ * J = P := by rw [Mat.mul_assoc, e, h.idem]
  have a3 : P * Jᵀ * (J * P) = P := by rw [Mat.mul_assoc, a1, h.idem]
  rw [tr_sub, tr_mul, h.symm, Mat.sub_mul, Mat.mul_sub, Mat.mul_sub, e, a1, a2, a3]
  apply ext; intro i j; simp only [sub_apply, zero_apply]; grind

/-- `P J = J` follows from the definition. -/
theorem PartialComplex.mul_left {J P : Mat n n} (h : PartialComplex J P) : P * J = J := by
  have := congrArg tr h.mul_right
  rw [tr_mul, h.symm, h.skew, Mat.mul_neg] at this
  apply ext; intro i j
  have := congrFun (congrFun this i) j
  simp only [neg_apply] at this; grind

/-- `J³ = -J`. -/
theorem PartialComplex.cube {J P : Mat n n} (h : PartialComplex J P) : J * (J * J) = -J := by
  rw [h.sq, Mat.mul_neg, h.mul_right]

/-- `(I + τ J) R(τ) = I - τ J`. -/
theorem cayley_left {J P : Mat n n} (h : PartialComplex J P) (τ : Rat) :
    (1 + τ • J) * rodrigues τ J = 1 - τ • J := by
  have hp := one_add_sq_pos τ
  have h3 := h.cube
  unfold rodrigues
  simp only [Mat.mul_add, Mat.mul_sub, Mat.add_mul, Mat.smul_mul, Mat.mul_smul, Mat.one_mul,
    Mat.mul_one, h3]
  apply ext; intro i j
  simp only [add_apply, sub_apply, smul_apply, neg_apply]; grind

/-- `R(τ) (I + τ J) = I - τ J`. -/
theorem cayley_right {J P : Mat n n} (h : PartialComplex J P) (τ : Rat) :
    rodrigues τ J * (1 + τ • J) = 1 - τ • J := by
  have hp := one_add_sq_pos τ
  have h3 : J * J * J = -J := by rw [Mat.mul_assoc, h.cube]
  unfold rodrigues
  simp only [Mat.mul_add, Mat.sub_mul, Mat.add_mul, Mat.smul_mul, Mat.mul_smul, Mat.one_mul,
    Mat.mul_one, h3]
  apply ext; intro i j
  simp only [add_apply, sub_apply, smul_apply, neg_apply]; grind

/-- For every skew `J`, `|(I + τ J) V|² = |V|² + τ² |J V|²`, so `I + τ J` has no kernel. -/
theorem one_add_skew_norm {J : Mat n n} (h : Jᵀ = -J) (τ : Rat) (V : Mat n k) :
    frob ((1 + τ • J) * V) ((1 + τ • J) * V) = frob V V + τ * τ * frob (J * V) (J * V) := by
  have h0 : frob V (J * V) = 0 := by
    have h1 := frob_mul_left J V V
    rw [h, Mat.neg_mul, frob_neg_right, frob_comm] at h1; grind
  rw [Mat.add_mul, Mat.one_mul, Mat.smul_mul, frob_add_left, frob_add_right, frob_add_right,
    frob_smul_left, frob_smul_left, frob_smul_right, frob_smul_right, frob_comm (J * V) V, h0]
  grind

/-- `R(τ)` is the only matrix `C` with `(I + τ J) C = I - τ J`, so it is the Cayley transform. -/
theorem cayley_unique {J P : Mat n n} (h : PartialComplex J P) (τ : Rat) {C : Mat n n}
    (hC : (1 + τ • J) * C = 1 - τ • J) : C = rodrigues τ J := by
  apply eq_of_sub_eq_zero; apply eq_zero_of_frob_self
  have h1 := one_add_skew_norm h.skew τ (C - rodrigues τ J)
  have h2 : (1 + τ • J) * (C - rodrigues τ J) = 0 := by
    rw [Mat.mul_sub, hC, cayley_left h τ]
    apply ext; intro i j; simp only [sub_apply, zero_apply]; grind
  rw [h2, frob_zero_right] at h1
  have h3 := frob_self_nonneg (C - rodrigues τ J)
  have h4 := Rat.mul_nonneg (sq_nonneg τ) (frob_self_nonneg (J * (C - rodrigues τ J)))
  grind

/-- The transpose reverses the angle. -/
theorem tr_rodrigues {J : Mat n n} (h : Jᵀ = -J) (τ : Rat) :
    (rodrigues τ J)ᵀ = rodrigues (-τ) J := by
  unfold rodrigues
  rw [tr_add, tr_sub, tr_smul, tr_smul, tr_mul, tr_one, h, Mat.neg_mul, Mat.mul_neg]
  apply ext; intro i j; simp only [add_apply, sub_apply, smul_apply, neg_apply]; grind

/-- For every skew `J`, without any other condition,
`R(τ)ᵀ R(τ) = I + 4τ⁴/(1+τ²)² (J² + J⁴)`. -/
theorem gram_general {J : Mat n n} (h : Jᵀ = -J) (τ : Rat) :
    (rodrigues τ J)ᵀ * rodrigues τ J =
      1 + (4 * τ ^ 4 / (1 + τ ^ 2) ^ 2) • (J * J + J * J * (J * J)) := by
  have hp := one_add_sq_pos τ
  rw [tr_rodrigues h]
  unfold rodrigues
  have hs : (-τ) ^ 2 = τ ^ 2 := by grind
  rw [hs]
  have h1 : 2 * -τ / (1 + τ ^ 2) = -(2 * τ / (1 + τ ^ 2)) := by grind
  have h2 : 4 * τ ^ 4 / (1 + τ ^ 2) ^ 2 =
      (2 * τ ^ 2 / (1 + τ ^ 2)) * (2 * τ ^ 2 / (1 + τ ^ 2)) := by grind
  have h3 : 2 * (2 * τ ^ 2 / (1 + τ ^ 2)) - (2 * τ / (1 + τ ^ 2)) * (2 * τ / (1 + τ ^ 2)) =
      (2 * τ ^ 2 / (1 + τ ^ 2)) * (2 * τ ^ 2 / (1 + τ ^ 2)) := by grind
  rw [h1, h2]
  generalize 2 * τ / (1 + τ ^ 2) = a at *
  generalize 2 * τ ^ 2 / (1 + τ ^ 2) = b at *
  simp only [Mat.mul_add, Mat.mul_sub, Mat.add_mul, Mat.sub_mul, Mat.smul_mul, Mat.mul_smul,
    Mat.one_mul, Mat.mul_one, Mat.mul_assoc]
  apply ext; intro i j
  simp only [add_apply, sub_apply, smul_apply]
  generalize (J * (J * J)) i j = x3
  generalize (J * (J * (J * J))) i j = x4
  generalize (J * J) i j = x2
  generalize J i j = x1
  generalize (1 : Mat n n) i j = x0
  have h4 : (2 * b - a * a) * x2 = b * b * x2 := by rw [h3]
  grind

/-- `R(τ)ᵀ R(τ) = I`. -/
theorem rodrigues_orthogonal {J P : Mat n n} (h : PartialComplex J P) (τ : Rat) :
    (rodrigues τ J)ᵀ * rodrigues τ J = 1 := by
  rw [gram_general h.skew, Mat.mul_assoc, h.cube, Mat.mul_neg]
  apply ext; intro i j; simp only [add_apply, smul_apply, neg_apply]; grind

/-- `R(τ) R(τ)ᵀ = I`. -/
theorem rodrigues_orthogonal' {J P : Mat n n} (h : PartialComplex J P) (τ : Rat) :
    rodrigues τ J * (rodrigues τ J)ᵀ = 1 := by
  have h1 := rodrigues_orthogonal h (-τ)
  rw [tr_rodrigues h.skew] at h1 ⊢
  have : - -τ = τ := by grind
  rw [this] at h1; exact h1

/-- If `J V = 0` then `R(τ) V = V`. No condition on `J` is needed. -/
theorem rodrigues_fixes {J : Mat n n} (τ : Rat) {V : Mat n k} (hV : J * V = 0) :
    rodrigues τ J * V = V := by
  unfold rodrigues
  rw [Mat.add_mul, Mat.sub_mul, Mat.one_mul, Mat.smul_mul, Mat.smul_mul, Mat.mul_assoc, hV,
    Mat.mul_zero]
  apply ext; intro i j; simp; grind

/-- If `J² = -σ² P`, the Gram matrix is `I - 4τ⁴σ²(1-σ²)/(1+τ²)² P`. The error lives on the range of
`P` only. -/
theorem rodrigues_defect {J P : Mat n n} (hs : Jᵀ = -J) (hP : P * P = P) {σ : Rat}
    (hJ : J * J = -(σ ^ 2 • P)) (τ : Rat) :
    (rodrigues τ J)ᵀ * rodrigues τ J =
      1 - (4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2) • P := by
  have hp := one_add_sq_pos τ
  rw [gram_general hs, hJ, Mat.neg_mul, Mat.mul_neg, Mat.smul_mul, Mat.mul_smul, hP]
  have e : 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2 =
      4 * τ ^ 4 / (1 + τ ^ 2) ^ 2 * (σ ^ 2 * (1 - σ ^ 2)) := by grind
  rw [e]
  apply ext; intro i j; simp only [add_apply, sub_apply, smul_apply, neg_apply]; grind

/-- On a vector block in the range of `P` the Gram matrix acts as the scalar
`1 - 4τ⁴σ²(1-σ²)/(1+τ²)²`. -/
theorem rodrigues_defect_on_range {J P : Mat n n} (hs : Jᵀ = -J) (hP : P * P = P) {σ : Rat}
    (hJ : J * J = -(σ ^ 2 • P)) (τ : Rat) {V : Mat n k} (hV : P * V = V) :
    (rodrigues τ J)ᵀ * rodrigues τ J * V =
      (1 - 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2) • V := by
  rw [rodrigues_defect hs hP hJ, Mat.sub_mul, Mat.one_mul, Mat.smul_mul, hV]
  apply ext; intro i j; simp only [sub_apply, smul_apply]; grind

/-- For `τ ≠ 0`, `P ≠ 0` and `σ > 0`, orthogonality holds only at `σ = 1`. -/
theorem rodrigues_orthogonal_iff {J P : Mat n n} (hs : Jᵀ = -J) (hP : P * P = P) {σ : Rat}
    (hJ : J * J = -(σ ^ 2 • P)) {τ : Rat} (hτ : τ ≠ 0) (hP0 : P ≠ 0) (hσ : 0 < σ) :
    (rodrigues τ J)ᵀ * rodrigues τ J = 1 ↔ σ = 1 := by
  have hp := one_add_sq_pos τ
  rw [rodrigues_defect hs hP hJ]
  constructor
  · intro h
    have hc : 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2 = 0 := by
      apply Classical.byContradiction; intro hc
      apply hP0; apply ext; intro i j
      have := congrFun (congrFun h i) j
      simp only [sub_apply, smul_apply] at this
      have h2 : 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2 * P i j = 0 := by grind
      rcases Rat.mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hc
      · exact h3
    have sq_ne : ∀ z : Rat, 0 < z → z ^ 2 ≠ 0 := fun z hz => by
      have := Rat.mul_pos hz hz; grind
    have hd := sq_ne _ hp
    have h5 : 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) = 0 := by
      have e : 4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) =
        4 * τ ^ 4 * σ ^ 2 * (1 - σ ^ 2) / (1 + τ ^ 2) ^ 2 * (1 + τ ^ 2) ^ 2 := by
        generalize (1 + τ ^ 2) ^ 2 = D at *; grind
      rw [e, hc]; grind
    have h6 : (1 - σ) * (1 + σ) = 0 := by
      have h7 : (2 * (τ * τ) * σ) * ((2 * (τ * τ) * σ) * (1 - σ ^ 2)) = 0 := by grind
      have h8 : 2 * (τ * τ) * σ ≠ 0 := by
        intro h9
        rcases Rat.mul_eq_zero.mp h9 with h | h
        · exact hτ (eq_zero_of_sq (by grind))
        · grind
      rcases Rat.mul_eq_zero.mp h7 with h | h
      · exact absurd h h8
      · rcases Rat.mul_eq_zero.mp h with h | h
        · exact absurd h h8
        · grind
    rcases Rat.mul_eq_zero.mp h6 with h7 | h7 <;> grind
  · intro h; subst h
    apply ext; intro i j; simp only [sub_apply, smul_apply]; grind

/-- The polar factor of a skew matrix is a partial complex structure, so all of the above applies
to it. -/
theorem polar_partialComplex {G J : Mat n n} (h : IsPolar G J) (hG : Gᵀ = -G) :
    ∃ P, PartialComplex J P := by
  obtain ⟨P, h1, h2, h3, h4⟩ := h.partial_complex_structure hG
  exact ⟨P, h3, h4, h1, h2⟩

/-- For skew `G` with polar factor `J`: `R(τ)` is orthogonal and fixes everything `G` kills. -/
theorem polar_rodrigues {G J : Mat n n} (h : IsPolar G J) (hG : Gᵀ = -G) (τ : Rat) :
    (rodrigues τ J)ᵀ * rodrigues τ J = 1 ∧
      ∀ (V : Mat n k), G * V = 0 → rodrigues τ J * V = V := by
  obtain ⟨P, hP⟩ := polar_partialComplex h hG
  exact ⟨rodrigues_orthogonal hP τ, fun V hV => rodrigues_fixes τ (h.right_null hV)⟩

end PolarSubspace
