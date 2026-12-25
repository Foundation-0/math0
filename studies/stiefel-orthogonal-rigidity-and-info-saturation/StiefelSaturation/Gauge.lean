import StiefelSaturation.Stiefel

/-!
# Bilinear gauge invariance against norm rigidity

`(U, W) ↦ (U G, W G⁻ᵀ)` leaves `U Wᵀ` unchanged for every invertible `G`. Inside `SL(k)` with
`k ≥ 2` this freedom is unbounded in Frobenius norm; inside `O(k)` the norm cannot change at all.
-/

namespace StiefelSaturation

open Matrix Filter

variable {n k : ℕ}

/-- `diag(s, s⁻¹, 1, …, 1)` as a `k × k` matrix, for any `k`. -/
noncomputable def gauge (k : ℕ) (s : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal fun i => if i.val = 0 then s else if i.val = 1 then s⁻¹ else 1

/-- The transformed pair has the same bilinear pairing. -/
theorem gl_pairing_invariant (G : GL (Fin k) ℝ) (U W : Matrix (Fin n) (Fin k) ℝ) :
    (U * G.val) * (W * (G⁻¹).valᵀ)ᵀ = U * Wᵀ := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc G.val,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

/-- The same for determinant-one matrices. -/
theorem sl_pairing_invariant (G : SpecialLinearGroup (Fin k) ℝ) (U W : Matrix (Fin n) (Fin k) ℝ) :
    (U * G.val) * (W * (G⁻¹).valᵀ)ᵀ = U * Wᵀ := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc G.val,
    ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem gauge_det (hk : 2 ≤ k) {s : ℝ} (hs : s ≠ 0) : (gauge k s).det = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [gauge, det_diagonal, Fin.prod_univ_succ, hs]

/-- Exact squared norm of the witness: `s² + s⁻² + (k - 2)`. -/
theorem frobSq_gauge (hk : 2 ≤ k) (s : ℝ) :
    frobSq (gauge k s) = s ^ 2 + (s⁻¹) ^ 2 + (k - 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [frobSq_eq_trace, gauge, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  simp [Fin.sum_univ_succ, sq, add_assoc]

/-- Right multiplication by an orthogonal matrix preserves the squared Frobenius norm. -/
theorem frobSq_mul_orthogonal (U : Matrix (Fin n) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : frobSq (U * Q) = frobSq U := by
  rw [frobSq_eq_trace, frobSq_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.mul_one]

/-- If `U` has orthonormal columns then `‖U G‖_F = ‖G‖_F`. -/
theorem frobSq_stiefel_mul {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (G : Matrix (Fin k) (Fin k) ℝ) : frobSq (U * G) = frobSq G := by
  rw [frobSq_eq_trace, frobSq_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hU, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
theorem norm_eq_sqrt_frobSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ = √(frobSq M) := by
  rw [frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

open scoped Matrix.Norms.Frobenius in
theorem tendsto_norm_gauge (hk : 2 ≤ k) : Tendsto (fun s : ℝ => ‖gauge k s‖) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [norm_eq_sqrt_frobSq, id, frobSq_gauge hk]
  refine Real.le_sqrt_of_sq_le ?_
  have : (0 : ℝ) ≤ (k - 2 : ℕ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg s⁻¹]

open scoped Matrix.Norms.Frobenius in
/-- **`GL(k)` invariance against `O(k)` rigidity.** In Frobenius norm:
1. every invertible `G` preserves the pairing `U Wᵀ`;
2. for `k ≥ 2`, `G_s = diag(s, s⁻¹, 1, …, 1)` has determinant one and `‖G_s‖ → ∞`;
3. hence for every `C` some `G ∈ SL(k)` has `‖G‖ > C`, and it stretches every `U` with orthonormal
   columns to norm `> C` while preserving all pairings;
4. every orthogonal `Q` satisfies `‖U Q‖ = ‖U‖`. -/
theorem gl_gauge_unbounded_distortion (n k : ℕ) :
    (∀ (G : GL (Fin k) ℝ) (U W : Matrix (Fin n) (Fin k) ℝ),
      (U * G.val) * (W * (G⁻¹).valᵀ)ᵀ = U * Wᵀ) ∧
    (2 ≤ k → (∀ s : ℝ, s ≠ 0 → (gauge k s).det = 1) ∧
      Tendsto (fun s : ℝ => ‖gauge k s‖) atTop atTop ∧
      ∀ C : ℝ, ∃ G : SpecialLinearGroup (Fin k) ℝ, C < ‖G.val‖ ∧
        ∀ U W : Matrix (Fin n) (Fin k) ℝ, (U * G.val) * (W * (G⁻¹).valᵀ)ᵀ = U * Wᵀ ∧
          (Uᵀ * U = 1 → C < ‖U * G.val‖)) ∧
    (∀ (Q : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin n) (Fin k) ℝ), Qᵀ * Q = 1 →
      ‖U * Q‖ = ‖U‖) := by
  refine ⟨gl_pairing_invariant, fun hk => ⟨fun s hs => gauge_det hk hs, tendsto_norm_gauge hk,
    fun C => ?_⟩, fun Q U hQ => ?_⟩
  · obtain ⟨s, hs, hC⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_norm_gauge hk).eventually_gt_atTop C)).exists
    refine ⟨⟨gauge k s, gauge_det hk hs.ne'⟩, hC,
      fun U W => ⟨sl_pairing_invariant _ U W, fun hU => ?_⟩⟩
    rw [norm_eq_sqrt_frobSq, frobSq_stiefel_mul hU, ← norm_eq_sqrt_frobSq]
    exact hC
  · rw [norm_eq_sqrt_frobSq, frobSq_mul_orthogonal U hQ, ← norm_eq_sqrt_frobSq]

/-- For every nonzero `U` and `k ≥ 2` some determinant-one matrix makes `U G` arbitrarily large, so
the distortion is not special to orthonormal columns. -/
theorem gauge_distorts_every_nonzero (hk : 2 ≤ k) {U : Matrix (Fin n) (Fin k) ℝ} (hU : U ≠ 0)
    (C : ℝ) : ∃ G : SpecialLinearGroup (Fin k) ℝ, C < frobSq (U * G.val) := by
  obtain ⟨a, i, hai⟩ : ∃ a i, U a i ≠ 0 := by
    by_contra h
    push Not at h
    exact hU (ext h)
  obtain ⟨j, hij⟩ : ∃ j : Fin k, j ≠ i := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    exact exists_ne i
  let t : ℝ := (|C| + 1) / U a i ^ 2 + 1
  have hpos : 0 < U a i ^ 2 := by positivity
  have ht1 : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have ht : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
  refine ⟨⟨diagonal (Function.update (Function.update 1 j t⁻¹) i t), ?_⟩, ?_⟩
  · rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _),
      Finset.prod_update_of_mem (by simp [hij])]
    simp [ht]
  · have h1 : (U a i * t) ^ 2 ≤
        frobSq (U * diagonal (Function.update (Function.update 1 j t⁻¹) i t)) := by
      have h2 := Finset.single_le_sum (f := fun a' => ∑ j', (U * diagonal
        (Function.update (Function.update 1 j t⁻¹) i t)) a' j' ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h3 := Finset.single_le_sum (f := fun j' => (U * diagonal
        (Function.update (Function.update 1 j t⁻¹) i t)) a j' ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      refine le_trans (le_of_eq ?_) (h3.trans h2)
      simp [mul_diagonal]
    refine lt_of_lt_of_le ?_ h1
    have h4 : U a i ^ 2 * t = |C| + 1 + U a i ^ 2 := by
      simp only [t]
      field_simp
    calc C ≤ |C| := le_abs_self C
      _ < U a i ^ 2 * t := by rw [h4]; linarith
      _ ≤ (U a i * t) ^ 2 := by rw [mul_pow]; nlinarith

end StiefelSaturation
