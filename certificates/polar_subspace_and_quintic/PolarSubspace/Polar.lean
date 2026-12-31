import PolarSubspace.Matrix

/-!
# The polar factor of a rational matrix

`IsPolar G Q` says that `Q` is the polar factor of `G`: there is a symmetric positive semidefinite
`H` with `G = Q H`, and `Qᵀ Q` is the orthogonal projection onto the range of `H`.
Such a `Q` need not exist over the rationals. When it exists it is unique (`IsPolar.unique`),
so every later statement about "the" polar factor is a statement about all matrices with this
property. The proof does not use eigenvalues.
-/

namespace PolarSubspace

open Mat

variable {m n k l r : Nat}

/-- Quadratic form `vᵀ H v`. -/
def quad (H : Mat n n) (v : Fin n → Rat) : Rat := sum fun i => sum fun j => v i * H i j * v j

/-- Positive semidefinite. Symmetry is stated separately. -/
def PSD (H : Mat n n) : Prop := ∀ v, 0 ≤ quad H v

theorem frob_mul_eq_sum_quad (H : Mat n n) (V : Mat n k) :
    frob V (H * V) = sum fun j => quad H fun i => V i j := by
  unfold frob quad
  rw [sum_comm]
  exact sum_congr fun j => sum_congr fun i => by
    rw [mul_apply, ← sum_mul_left]; exact sum_congr fun p => by grind

theorem PSD.frob_nonneg {H : Mat n n} (h : PSD H) (V : Mat n k) : 0 ≤ frob V (H * V) := by
  rw [frob_mul_eq_sum_quad]; exact sum_nonneg _ fun _ => h _

theorem psd_of_frob {H : Mat n n} (h : ∀ V : Mat n 1, 0 ≤ frob V (H * V)) : PSD H := by
  intro v
  let V : Mat n 1 := fun i _ => v i
  have h1 : 0 ≤ sum fun j : Fin 1 => quad H fun i => V i j := by
    rw [← frob_mul_eq_sum_quad]; exact h V
  have h2 : (sum fun j : Fin 1 => quad H fun i => V i j) = quad H v + 0 := rfl
  rw [h2] at h1; grind

/-- If a positive semidefinite form vanishes on `V`, the matrix kills `V`. -/
theorem PSD.mul_eq_zero {H : Mat n n} (h : PSD H) (hs : Hᵀ = H) {V : Mat n k}
    (h0 : frob V (H * V) = 0) : H * V = 0 := by
  apply eq_zero_of_frob_self
  have hN := frob_self_nonneg (H * V)
  have hQ := h.frob_nonneg (H * V)
  have key : ∀ t : Rat, 0 ≤ 2 * t * frob (H * V) (H * V) + t * t * frob (H * V) (H * (H * V)) := by
    intro t
    have h1 := h.frob_nonneg (V + t • (H * V))
    rw [Mat.mul_add, Mat.mul_smul, frob_add_left, frob_add_right, frob_add_right, frob_smul_left,
      frob_smul_left, frob_smul_right, frob_smul_right, h0] at h1
    have h2 : frob V (H * (H * V)) = frob (H * V) (H * V) := by
      rw [frob_mul_left H V, hs]
    rw [h2] at h1; grind
  generalize frob (H * V) (H * V) = a at *
  generalize frob (H * V) (H * (H * V)) = q at *
  have h1 := key (-a / (q + 1))
  have hq : q + 1 ≠ 0 := by grind
  have e : 2 * (-a / (q + 1)) * a + -a / (q + 1) * (-a / (q + 1)) * q
      = -((a / (q + 1)) * (a / (q + 1)) * (q + 2)) := by grind
  rw [e] at h1
  have h2 := Rat.mul_nonneg (sq_nonneg (a / (q + 1))) (show (0 : Rat) ≤ q + 2 by grind)
  have h3 : (a / (q + 1)) * (a / (q + 1)) * (q + 2) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with h4 | h4
  · have h5 := eq_zero_of_sq h4
    have : a = a / (q + 1) * (q + 1) := by grind
    rw [this, h5]; grind
  · grind

/-- A positive semidefinite symmetric square root is unique. -/
theorem psd_sqrt_unique {H H' : Mat n n} (hs : Hᵀ = H) (hs' : H'ᵀ = H') (hp : PSD H)
    (hp' : PSD H') (h : H * H = H' * H') : H = H' := by
  have hD : (H - H')ᵀ = H - H' := by rw [tr_sub, hs, hs']
  have e : H * (H - H') + (H - H') * H' = 0 := by
    rw [Mat.mul_sub, Mat.sub_mul, h]
    apply ext; intro i j; simp only [add_apply, sub_apply, zero_apply]; grind
  have e1 : frob (H - H') (H * (H - H')) + frob (H - H') ((H - H') * H') = 0 := by
    rw [← frob_add_right, e, frob_zero_right]
  have e2 : frob (H - H') ((H - H') * H') = frob (H - H') (H' * (H - H')) := by
    rw [← frob_tr, tr_mul, hD, hs']
  have p1 := hp.frob_nonneg (H - H')
  have p2 := hp'.frob_nonneg (H - H')
  have z1 := hp.mul_eq_zero hs (V := H - H') (by grind)
  have z2 := hp'.mul_eq_zero hs' (V := H - H') (by grind)
  apply eq_of_sub_eq_zero
  apply eq_zero_of_tr_mul_self
  rw [hD]
  have : (H - H') * (H - H') = H * (H - H') - H' * (H - H') := Mat.sub_mul _ _ _
  rw [this, z1, z2]
  apply ext; intro i j; simp only [sub_apply, zero_apply]; grind

/-- `Q` is the polar factor of `G`. -/
def IsPolar (G Q : Mat m n) : Prop :=
  ∃ H X : Mat n n, Hᵀ = H ∧ PSD H ∧ G = Q * H ∧ Qᵀ * Q * H = H ∧ Qᵀ * Q = H * X

/-- `Q (Qᵀ Q) = Q` as soon as `Qᵀ Q` fixes a matrix whose range contains the range of `Qᵀ Q`. -/
theorem partial_isometry {Q : Mat m n} {H X : Mat n n} (h1 : Qᵀ * Q * H = H)
    (h2 : Qᵀ * Q = H * X) : Q * (Qᵀ * Q) = Q := by
  have hE : Qᵀ * Q * (Qᵀ * Q) = Qᵀ * Q := by
    have : Qᵀ * Q * (H * X) = H * X := by rw [← Mat.mul_assoc, h1]
    rw [← h2] at this; exact this
  have hT : (Qᵀ * Q)ᵀ = Qᵀ * Q := by rw [tr_mul, tr_tr]
  apply eq_of_sub_eq_zero
  apply eq_zero_of_tr_mul_self
  rw [tr_sub, tr_mul, hT, Mat.sub_mul, Mat.mul_sub, Mat.mul_sub]
  have a1 : Qᵀ * Q * Qᵀ * (Q * (Qᵀ * Q)) = Qᵀ * Q := by
    rw [Mat.mul_assoc (Qᵀ * Q), ← Mat.mul_assoc Qᵀ, hE, hE]
  have a2 : Qᵀ * Q * Qᵀ * Q = Qᵀ * Q := by rw [Mat.mul_assoc (Qᵀ * Q), hE]
  have a3 : Qᵀ * (Q * (Qᵀ * Q)) = Qᵀ * Q := by rw [← Mat.mul_assoc, hE]
  rw [a1, a2, a3]
  apply ext; intro i j; simp only [sub_apply, zero_apply]; grind

/-- The polar factor is unique. -/
theorem IsPolar.unique {G Q Q' : Mat m n} (h : IsPolar G Q) (h' : IsPolar G Q') : Q = Q' := by
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  obtain ⟨H', X', hs', hp', hG', hE', hX'⟩ := h'
  have g : Gᵀ * G = H * H := by
    rw [hG, tr_mul, hs, Mat.mul_assoc, ← Mat.mul_assoc Qᵀ, hE]
  have g' : Gᵀ * G = H' * H' := by
    rw [hG', tr_mul, hs', Mat.mul_assoc, ← Mat.mul_assoc Q'ᵀ, hE']
  have hH : H = H' := psd_sqrt_unique hs hs' hp hp' (g.symm.trans g')
  subst hH
  have t : (Qᵀ * Q)ᵀ = Qᵀ * Q := by rw [tr_mul, tr_tr]
  have t' : (Q'ᵀ * Q')ᵀ = Q'ᵀ * Q' := by rw [tr_mul, tr_tr]
  have e1 : Qᵀ * Q * (Q'ᵀ * Q') = Q'ᵀ * Q' := by rw [hX', ← Mat.mul_assoc, hE]
  have e2 : Q'ᵀ * Q' * (Qᵀ * Q) = Qᵀ * Q := by rw [hX, ← Mat.mul_assoc, hE']
  have e3 : Qᵀ * Q = Q'ᵀ * Q' := by
    have := congrArg tr e2
    rw [tr_mul, t, t', e1] at this; exact this.symm
  calc Q = Q * (Qᵀ * Q) := (partial_isometry hE hX).symm
    _ = G * X := by rw [hX, ← Mat.mul_assoc, ← hG]
    _ = Q' * (Q'ᵀ * Q') := by rw [← e3, hX, ← Mat.mul_assoc, ← hG']
    _ = Q' := partial_isometry hE' hX'

/-- The polar factor of the transpose is the transpose of the polar factor. -/
theorem IsPolar.transpose {G Q : Mat m n} (h : IsPolar G Q) : IsPolar Gᵀ Qᵀ := by
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  have hQ := partial_isometry hE hX
  have hHE : H * (Qᵀ * Q) = H := by
    have := congrArg tr hE
    rw [tr_mul, tr_mul Qᵀ, tr_tr, hs] at this; exact this
  refine ⟨Q * H * Qᵀ, Q * X * Qᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tr_mul, tr_mul, tr_tr, hs, Mat.mul_assoc]
  · apply psd_of_frob; intro V
    have : frob V (Q * H * Qᵀ * V) = frob (Qᵀ * V) (H * (Qᵀ * V)) := by
      rw [frob_mul_left Qᵀ V, tr_tr, Mat.mul_assoc, Mat.mul_assoc]
    rw [this]; exact hp.frob_nonneg _
  · rw [hG, tr_mul, hs, ← Mat.mul_assoc, ← Mat.mul_assoc, hE]
  · rw [tr_tr, ← Mat.mul_assoc, ← Mat.mul_assoc, Mat.mul_assoc Q Qᵀ Q, hQ]
  · rw [tr_tr]
    calc Q * Qᵀ = Q * (Qᵀ * Q) * Qᵀ := by rw [hQ]
      _ = Q * (H * X) * Qᵀ := by rw [hX]
      _ = Q * (H * (Qᵀ * Q) * X) * Qᵀ := by rw [hHE]
      _ = Q * H * Qᵀ * (Q * X * Qᵀ) := by simp only [Mat.mul_assoc]

theorem IsPolar.neg {G Q : Mat m n} (h : IsPolar G Q) : IsPolar (-G) (-Q) := by
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  have e : (-Q)ᵀ * -Q = Qᵀ * Q := by
    rw [tr_neg, Mat.neg_mul, Mat.mul_neg]; apply ext; intro i j; simp only [neg_apply]; grind
  exact ⟨H, X, hs, hp, by rw [hG, Mat.neg_mul], by rw [e, hE], by rw [e, hX]⟩

/-- The polar factor of a symmetric matrix is symmetric. -/
theorem IsPolar.symmetric {G Q : Mat n n} (h : IsPolar G Q) (hG : Gᵀ = G) : Qᵀ = Q := by
  have h1 := h.transpose
  rw [hG] at h1; exact h1.unique h

/-- The polar factor of a skew matrix is skew. -/
theorem IsPolar.skew {G Q : Mat n n} (h : IsPolar G Q) (hG : Gᵀ = -G) : Qᵀ = -Q := by
  have h1 := h.transpose
  rw [hG] at h1; exact h1.unique h.neg

/-- The polar factor of a skew matrix is a partial complex structure: `Q² = -P` for the orthogonal
projection `P = Qᵀ Q`. -/
theorem IsPolar.partial_complex_structure {G Q : Mat n n} (h : IsPolar G Q) (hG : Gᵀ = -G) :
    ∃ P : Mat n n, Pᵀ = P ∧ P * P = P ∧ Qᵀ = -Q ∧ Q * Q = -P := by
  have hK := h.skew hG
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  refine ⟨Qᵀ * Q, by rw [tr_mul, tr_tr], ?_, hK, ?_⟩
  · rw [Mat.mul_assoc, partial_isometry hE hX]
  · rw [hK, Mat.neg_mul]; apply ext; intro i j; simp only [neg_apply]; grind

/-- The polar factor kills everything that `G` kills on the right. -/
theorem IsPolar.right_null {G Q : Mat m n} (h : IsPolar G Q) {V : Mat n k} (hV : G * V = 0) :
    Q * V = 0 := by
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  have hH : H * V = 0 := by
    rw [← hE, Mat.mul_assoc, Mat.mul_assoc, ← Mat.mul_assoc Q, ← hG, hV, Mat.mul_zero]
  have hE2 : Qᵀ * Q = Xᵀ * H := by
    have := congrArg tr hX
    rw [tr_mul, tr_mul, tr_tr, hs] at this; exact this
  rw [← partial_isometry hE hX, hE2, Mat.mul_assoc, Mat.mul_assoc, hH, Mat.mul_zero, Mat.mul_zero]

/-- The polar factor kills everything that `G` kills on the left. -/
theorem IsPolar.left_null {G Q : Mat m n} (h : IsPolar G Q) {U : Mat m k} (hU : Uᵀ * G = 0) :
    Uᵀ * Q = 0 := by
  obtain ⟨H, X, hs, hp, hG, hE, hX⟩ := h
  rw [← partial_isometry hE hX, hX, ← Mat.mul_assoc Q, ← hG, ← Mat.mul_assoc, hU, Mat.zero_mul]

/-- The invertible case: an orthogonal `Q` and an invertible symmetric positive semidefinite `H`. -/
theorem isPolar_of_orthogonal {G Q : Mat m n} {H X : Mat n n} (hQ : Qᵀ * Q = 1) (hs : Hᵀ = H)
    (hp : PSD H) (hX : H * X = 1) (hG : G = Q * H) : IsPolar G Q :=
  ⟨H, X, hs, hp, hG, by rw [hQ, Mat.one_mul], by rw [hQ, hX]⟩

/-- The polar factor of `U diag(σ) Vᵀ` with orthonormal columns in `U`, `V` and `σ > 0` is `U Vᵀ`. -/
theorem isPolar_svd {U : Mat m r} {V : Mat n r} {σ : Fin r → Rat} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i) : IsPolar (U * diag σ * Vᵀ) (U * Vᵀ) := by
  have hE : (U * Vᵀ)ᵀ * (U * Vᵀ) = V * Vᵀ := by
    rw [tr_mul, tr_tr, Mat.mul_assoc, ← Mat.mul_assoc Uᵀ, hU, Mat.one_mul]
  have pull : ∀ {a : Nat} (A : Mat a r) (B : Mat r n), A * Vᵀ * (V * B) = A * B := by
    intro a A B
    rw [Mat.mul_assoc, ← Mat.mul_assoc Vᵀ, hV, Mat.one_mul]
  refine ⟨V * diag σ * Vᵀ, V * diag (fun i => 1 / σ i) * Vᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tr_mul, tr_mul, tr_tr, tr_diag, Mat.mul_assoc]
  · apply psd_of_frob; intro W
    have : frob W (V * diag σ * Vᵀ * W) = frob (Vᵀ * W) (diag σ * (Vᵀ * W)) := by
      rw [frob_mul_left Vᵀ W, tr_tr, Mat.mul_assoc, Mat.mul_assoc]
    rw [this]
    refine sum_nonneg _ fun i => sum_nonneg _ fun j => ?_
    rw [diag_mul]
    have := Rat.mul_nonneg (Rat.le_of_lt (hσ i)) (sq_nonneg ((Vᵀ * W) i j))
    grind
  · rw [Mat.mul_assoc V, pull, Mat.mul_assoc]
  · rw [hE, Mat.mul_assoc V (diag σ), pull]
  · rw [hE, Mat.mul_assoc V (diag σ), Mat.mul_assoc V (diag _), Mat.mul_assoc V, Mat.mul_assoc (diag σ),
      ← Mat.mul_assoc Vᵀ, hV, Mat.one_mul, ← Mat.mul_assoc (diag σ), diag_mul_diag]
    have : (diag fun i => σ i * (1 / σ i)) = (1 : Mat r r) := by
      rw [← diag_one]; congr 1; funext i; have := hσ i; grind
    rw [this, Mat.one_mul]

end PolarSubspace
