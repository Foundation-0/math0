import SpinorWY.Factor

/-!
# Compact WY form of products of rank-one factors, without unitarity

The factors are `rankOne (u k) (τ k)` with arbitrary vectors and arbitrary complex coefficients.

* `chronProd u τ m = H_{m-1} ⋯ H_0 = 1 - U T_low Uᴴ` with `T_low` lower triangular;
* `stdProd u τ m = H_0 ⋯ H_{m-1} = 1 - U T_up Uᴴ` with `T_up` upper triangular.

The identity `T + Tᴴ = Tᴴ (Uᴴ U) T` of the unitary theory is replaced by one with an explicit defect,
which also decides exactly when the unitary identity holds.
-/

namespace SpinorWY

open Matrix
open scoped ComplexConjugate

variable {ι : Type*}

/-- `U_m`: the matrix with columns `u 0, …, u (m-1)`. -/
def colMat (u : ℕ → ι → ℂ) (m : ℕ) : Matrix ι (Fin m) ℂ := of fun i j => u j i

/-- Extend an `m × m` matrix by a last row, a last column and a corner. -/
def border {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) (col row : Fin m → ℂ) (d : ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  of fun i j => Fin.lastCases (motive := fun _ => ℂ)
    (Fin.lastCases (motive := fun _ => ℂ) d row j)
    (fun i' => Fin.lastCases (motive := fun _ => ℂ) (col i') (T i') j) i

section border

variable {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) (col row : Fin m → ℂ) (d : ℂ)

@[simp] theorem border_last_last : border T col row d (Fin.last m) (Fin.last m) = d := by
  simp [border]

@[simp] theorem border_last_castSucc (j : Fin m) :
    border T col row d (Fin.last m) j.castSucc = row j := by simp [border]

@[simp] theorem border_castSucc_last (i : Fin m) :
    border T col row d i.castSucc (Fin.last m) = col i := by simp [border]

@[simp] theorem border_castSucc_castSucc (i j : Fin m) :
    border T col row d i.castSucc j.castSucc = T i j := by simp [border]

end border

section Fintype

variable [Fintype ι]

/-- Lower-triangular factor. Row `k` is `-τ_k (u_kᴴ U_k) T_k`, followed by `τ_k` on the diagonal. -/
def tLow (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) : (m : ℕ) → Matrix (Fin m) (Fin m) ℂ
  | 0 => 0
  | m + 1 => border (tLow u τ m) 0 (-τ m • ((star (u m) ᵥ* colMat u m) ᵥ* tLow u τ m)) (τ m)

/-- Upper-triangular factor. Column `k` is `-τ_k T_k (U_kᴴ u_k)`, above `τ_k` on the diagonal. -/
def tUp (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) : (m : ℕ) → Matrix (Fin m) (Fin m) ℂ
  | 0 => 0
  | m + 1 => border (tUp u τ m) (-τ m • (tUp u τ m *ᵥ ((colMat u m)ᴴ *ᵥ u m))) 0 (τ m)

/-! ### Explicit recursion and triangularity -/

/-- Off-diagonal entries of the new row, written as a sum. -/
theorem tLow_last_castSucc (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) (j : Fin m) :
    tLow u τ (m + 1) (Fin.last m) j.castSucc
      = -τ m * ∑ k : Fin m, (star (u m) ⬝ᵥ u k) * tLow u τ m k j := by
  simp only [tLow, border_last_castSucc, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, colMat,
    of_apply]

/-- Off-diagonal entries of the new column, written as a sum. -/
theorem tUp_castSucc_last (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) (i : Fin m) :
    tUp u τ (m + 1) i.castSucc (Fin.last m)
      = -τ m * ∑ k : Fin m, tUp u τ m i k * (star (u k) ⬝ᵥ u m) := by
  simp only [tUp, border_castSucc_last, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, colMat,
    of_apply, conjTranspose_apply, Pi.star_apply]

theorem tLow_diag (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) (i : Fin m) : tLow u τ m i i = τ i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih => induction i using Fin.lastCases with
    | last => simp [tLow]
    | cast i => simpa [tLow] using ih i

theorem tLow_lowerTriangular (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) {i j : Fin m} (h : i < j) :
    tLow u τ m i j = 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd h (lt_irrefl _)
      | cast i => simp [tLow]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (Fin.castSucc_lt_last j).not_gt
      | cast i => simpa [tLow] using ih (Fin.castSucc_lt_castSucc_iff.1 h)

/-- The two orders are exchanged by the adjoint: `T_up(u, τ) = T_low(u, τ̄)ᴴ`. -/
theorem tUp_eq_tLow_conjTranspose (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tUp u τ m = (tLow u (fun k => conj (τ k)) m)ᴴ := by
  induction m with
  | zero => ext i; exact i.elim0
  | succ m ih =>
    ext i j
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => simp [tUp, tLow]
      | cast j => simp [tUp, tLow]
    | cast i => induction j using Fin.lastCases with
      | last =>
        rw [conjTranspose_apply, tUp_castSucc_last, tLow_last_castSucc, ih]
        simp only [star_mul', star_neg, star_sum, conjTranspose_apply, RCLike.star_def,
          Complex.conj_conj]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, ← RCLike.star_def, ← star_dotProduct_star, star_star, dotProduct_comm]
      | cast j => simp [tUp, tLow, ih]

theorem tUp_diag (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) (i : Fin m) : tUp u τ m i i = τ i := by
  simp [tUp_eq_tLow_conjTranspose, tLow_diag]

theorem tUp_upperTriangular (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) {i j : Fin m} (h : j < i) :
    tUp u τ m i j = 0 := by
  simp [tUp_eq_tLow_conjTranspose, tLow_lowerTriangular _ _ _ h]

/-! ### The factorizations -/

omit [Fintype ι] in
theorem colMat_border (u : ℕ → ι → ℂ) {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) (row : Fin m → ℂ)
    (d : ℂ) :
    colMat u (m + 1) * border T 0 row d * (colMat u (m + 1))ᴴ
      = colMat u m * T * (colMat u m)ᴴ + vecMulVec (u m) (row ᵥ* (colMat u m)ᴴ)
        + d • vecMulVec (u m) (star (u m)) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, border_castSucc_castSucc,
    border_last_castSucc, border_castSucc_last, border_last_last, colMat, of_apply,
    conjTranspose_apply, Fin.val_castSucc, Fin.val_last, Matrix.add_apply, vecMulVec_apply, vecMul,
    dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [show ∑ k : Fin m, u m i * (row k * star (u k j)) = ∑ k : Fin m, u m i * row k * star (u k j)
    from Finset.sum_congr rfl fun k _ => by ring]
  ring

variable [DecidableEq ι]

/-- **Chronological order.** `H_{m-1} ⋯ H_0 = 1 - U T_low Uᴴ`, for all vectors and coefficients. -/
theorem chronProd_eq (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    chronProd u τ m = 1 - colMat u m * tLow u τ m * (colMat u m)ᴴ := by
  induction m with
  | zero =>
    ext i j
    simp [chronProd]
  | succ m ih =>
    have h : vecMulVec (u m) (star (u m)) * (colMat u m * tLow u τ m * (colMat u m)ᴴ)
        = vecMulVec (u m) (((star (u m) ᵥ* colMat u m) ᵥ* tLow u τ m) ᵥ* (colMat u m)ᴴ) := by
      rw [vecMulVec_mul, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc]
    rw [tLow, colMat_border, chronProd, ih, rankOne, sub_mul, one_mul, mul_sub, mul_one,
      smul_mul_assoc, h, smul_vecMul, vecMulVec_smul]
    module

theorem stdProd_eq_chronProd_conjTranspose (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    stdProd u τ m = (chronProd u (fun k => conj (τ k)) m)ᴴ := by
  induction m with
  | zero => simp [stdProd, chronProd]
  | succ m ih =>
    rw [stdProd, chronProd, conjTranspose_mul, ← ih, rankOne_conjTranspose, Complex.conj_conj]

/-- **Standard order.** `H_0 ⋯ H_{m-1} = 1 - U T_up Uᴴ`, for all vectors and coefficients. -/
theorem stdProd_eq (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    stdProd u τ m = 1 - colMat u m * tUp u τ m * (colMat u m)ᴴ := by
  rw [stdProd_eq_chronProd_conjTranspose, chronProd_eq, tUp_eq_tLow_conjTranspose]
  simp [conjTranspose_mul, Matrix.mul_assoc]

end Fintype

/-! ### The identity for `T` -/

section Gram

variable [Fintype ι]

/-- Gram matrix `Uᴴ U`. -/
def gram (u : ℕ → ι → ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := (colMat u m)ᴴ * colMat u m

theorem gram_apply (u : ℕ → ι → ℂ) (m : ℕ) (i j : Fin m) :
    gram u m i j = star (u i) ⬝ᵥ u j := by
  simp [gram, colMat, Matrix.mul_apply, dotProduct]

/-- Strictly lower part of the Gram matrix. -/
def gramLow (u : ℕ → ι → ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  of fun i j => if j < i then star (u i) ⬝ᵥ u j else 0

/-- Defect of the `k`-th factor: `τ + τ̄ - |τ|² ⟨u, u⟩`. -/
def defect (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (k : ℕ) : ℂ :=
  τ k + conj (τ k) - conj (τ k) * τ k * (star (u k) ⬝ᵥ u k)

theorem gram_eq (u : ℕ → ι → ℂ) (m : ℕ) :
    gram u m = gramLow u m + (gramLow u m)ᴴ + diagonal fun k : Fin m => star (u k) ⬝ᵥ u k := by
  ext i j
  have hs : star (star (u j) ⬝ᵥ u i) = star (u i) ⬝ᵥ u j := by
    rw [← star_dotProduct_star, star_star, dotProduct_comm]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [gram_apply, gramLow, h, h.not_gt, h.ne, hs]
  · simp [gram_apply, gramLow]
  · simp [gram_apply, gramLow, h, h.not_gt, h.ne']

/-- `T_low = D (1 - L T_low)`, `D = diag τ` and `L` the strictly lower part of `Uᴴ U`. -/
theorem tLow_eq_diag_mul (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tLow u τ m = diagonal (fun k : Fin m => τ k) * (1 - gramLow u m * tLow u τ m) := by
  induction m with
  | zero => ext i; exact i.elim0
  | succ m ih =>
    ext i j
    rw [diagonal_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [tLow, gramLow]
      | cast j =>
        rw [tLow_last_castSucc]
        simp [tLow, gramLow, Fin.castSucc_lt_last, (Fin.castSucc_lt_last j).ne']
    | cast i =>
      have hl : ¬ Fin.last m < i.castSucc := (Fin.castSucc_lt_last i).not_gt
      induction j using Fin.lastCases with
      | last => simp [tLow, gramLow, (Fin.castSucc_lt_last i).ne, hl]
      | cast j =>
        have h := congrFun (congrFun ih i) j
        rw [diagonal_mul, Matrix.sub_apply, Matrix.mul_apply] at h
        simpa [tLow, gramLow, hl, Matrix.one_apply, Fin.castSucc_inj] using h

section Algebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Algebraic core: if `T = D K` with `K = 1 - S T`, then
`T + Tᴴ = Tᴴ (S + Sᴴ + E) T + Kᴴ (D + Dᴴ - Dᴴ E D) K`. -/
theorem gram_defect_core {D S T E : Matrix κ κ ℂ} (h : T = D * (1 - S * T)) :
    T + Tᴴ = Tᴴ * (S + Sᴴ + E) * T
      + (1 - S * T)ᴴ * (D + Dᴴ - Dᴴ * E * D) * (1 - S * T) := by
  set K := 1 - S * T with hK
  have h1 : (1 : Matrix κ κ ℂ) = K + S * (D * K) := by rw [← h, hK]; abel
  have h1' : (1 : Matrix κ κ ℂ) = Kᴴ + Kᴴ * Dᴴ * Sᴴ := by
    have := congrArg conjTranspose h1
    simpa [conjTranspose_mul, Matrix.mul_assoc] using this
  have ha : T = (Kᴴ + Kᴴ * Dᴴ * Sᴴ) * (D * K) := by rw [← h1', one_mul, ← h]
  have hT : Tᴴ = Kᴴ * Dᴴ := by rw [h, conjTranspose_mul]
  have hb : Tᴴ = Kᴴ * Dᴴ * (K + S * (D * K)) := by rw [← h1, mul_one, hT]
  calc T + Tᴴ = (Kᴴ + Kᴴ * Dᴴ * Sᴴ) * (D * K) + Kᴴ * Dᴴ * (K + S * (D * K)) := by
        rw [← ha, ← hb]
    _ = Kᴴ * Dᴴ * (S + Sᴴ + E) * (D * K) + Kᴴ * (D + Dᴴ - Dᴴ * E * D) * K := by noncomm_ring
    _ = _ := by rw [hT, ← h]

/-- `K = 1 - S T` is invertible, with inverse `1 + S D`. -/
theorem mul_one_sub_eq_one {D S T : Matrix κ κ ℂ} (h : T = D * (1 - S * T)) :
    (1 + S * D) * (1 - S * T) = 1 := by
  rw [add_mul, one_mul, Matrix.mul_assoc, ← h]
  abel

/-- The defect term vanishes only if its middle factor does. -/
theorem defect_eq_zero_iff {D S T M : Matrix κ κ ℂ} (h : T = D * (1 - S * T)) :
    (1 - S * T)ᴴ * M * (1 - S * T) = 0 ↔ M = 0 := by
  constructor
  · intro h0
    have h1 := mul_eq_one_comm.1 (mul_one_sub_eq_one h)
    have h2 : (1 + S * D)ᴴ * (1 - S * T)ᴴ = 1 := by
      rw [← conjTranspose_mul, h1, conjTranspose_one]
    calc M = ((1 + S * D)ᴴ * (1 - S * T)ᴴ) * M * ((1 - S * T) * (1 + S * D)) := by
          rw [h1, h2, one_mul, mul_one]
      _ = (1 + S * D)ᴴ * ((1 - S * T)ᴴ * M * (1 - S * T)) * (1 + S * D) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  · rintro rfl; simp

/-- From the row form `T = (1 - T S) D` to the column form `T = D (1 - S T)`. -/
theorem swap_resolvent {D S T : Matrix κ κ ℂ} (h : T = (1 - T * S) * D) :
    T = D * (1 - S * T) := by
  have h1 : T * (1 + S * D) = D := by
    calc T * (1 + S * D) = T + T * S * D := by noncomm_ring
      _ = (1 - T * S) * D + T * S * D := by rw [← h]
      _ = D := by noncomm_ring
  have h2 : (1 - S * T) * (1 + S * D) = 1 := by
    rw [sub_mul, one_mul, Matrix.mul_assoc, h1]
    abel
  have h3 := mul_eq_one_comm.1 h2
  calc T = T * ((1 + S * D) * (1 - S * T)) := by rw [h3, mul_one]
    _ = D * (1 - S * T) := by rw [← Matrix.mul_assoc, h1]

end Algebra

theorem diag_defect (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    diagonal (fun k : Fin m => τ k) + (diagonal fun k : Fin m => τ k)ᴴ
      - (diagonal fun k : Fin m => τ k)ᴴ * (diagonal fun k : Fin m => star (u k) ⬝ᵥ u k)
        * diagonal (fun k : Fin m => τ k) = diagonal fun k : Fin m => defect u τ k := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add,
    diagonal_sub]
  congr 1
  ext k
  simp only [Pi.star_apply, RCLike.star_def, defect]
  ring

/-- `T_up = D (1 - Lᴴ T_up)`. -/
theorem tUp_eq_diag_mul (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tUp u τ m = diagonal (fun k : Fin m => τ k) * (1 - (gramLow u m)ᴴ * tUp u τ m) := by
  apply swap_resolvent
  have h := congrArg conjTranspose (tLow_eq_diag_mul u (fun k => conj (τ k)) m)
  rw [← tUp_eq_tLow_conjTranspose, conjTranspose_mul, diagonal_conjTranspose, conjTranspose_sub,
    conjTranspose_one, conjTranspose_mul, ← tUp_eq_tLow_conjTranspose] at h
  have e : (star fun k : Fin m => conj (τ k)) = fun k : Fin m => τ k := by ext k; simp
  rwa [e] at h

/-- **Non-unitary identity, chronological order.** With `K = 1 - L T`,
`T + Tᴴ = Tᴴ (Uᴴ U) T + Kᴴ diag(τ_k + τ̄_k - |τ_k|² ‖u_k‖²) K`, for all `u`, `τ`. -/
theorem tLow_add_conjTranspose (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tLow u τ m + (tLow u τ m)ᴴ = (tLow u τ m)ᴴ * gram u m * tLow u τ m
      + (1 - gramLow u m * tLow u τ m)ᴴ * (diagonal fun k : Fin m => defect u τ k)
        * (1 - gramLow u m * tLow u τ m) := by
  rw [gram_eq, ← diag_defect]
  exact gram_defect_core (tLow_eq_diag_mul u τ m)

/-- **Non-unitary identity, standard order.** With `K = 1 - Lᴴ T`. -/
theorem tUp_add_conjTranspose (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tUp u τ m + (tUp u τ m)ᴴ = (tUp u τ m)ᴴ * gram u m * tUp u τ m
      + (1 - (gramLow u m)ᴴ * tUp u τ m)ᴴ * (diagonal fun k : Fin m => defect u τ k)
        * (1 - (gramLow u m)ᴴ * tUp u τ m) := by
  have h := gram_defect_core (E := diagonal fun k : Fin m => star (u k) ⬝ᵥ u k)
    (tUp_eq_diag_mul u τ m)
  rw [conjTranspose_conjTranspose, add_comm (gramLow u m)ᴴ] at h
  rw [gram_eq, ← diag_defect]
  exact h

/-- The unitary identity holds iff every defect vanishes. No hypothesis on `u` or `τ`. -/
theorem tLow_unitary_identity_iff (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tLow u τ m + (tLow u τ m)ᴴ = (tLow u τ m)ᴴ * gram u m * tLow u τ m
      ↔ ∀ k < m, defect u τ k = 0 := by
  rw [tLow_add_conjTranspose, add_eq_left, defect_eq_zero_iff (tLow_eq_diag_mul u τ m),
    ← diagonal_zero, diagonal_injective.eq_iff, funext_iff]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

theorem tUp_unitary_identity_iff (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    tUp u τ m + (tUp u τ m)ᴴ = (tUp u τ m)ᴴ * gram u m * tUp u τ m
      ↔ ∀ k < m, defect u τ k = 0 := by
  rw [tUp_add_conjTranspose, add_eq_left, defect_eq_zero_iff (tUp_eq_diag_mul u τ m),
    ← diagonal_zero, diagonal_injective.eq_iff, funext_iff]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

/-- For a unit vector and `τ = 1 - r e^{iφ}` the defect is `1 - r²`. -/
theorem defect_tauSeq {u : ℕ → ι → ℂ} {k : ℕ} (hu : star (u k) ⬝ᵥ u k = 1) (r φ : ℕ → ℝ) :
    defect u (tauSeq r φ) k = ((1 - r k ^ 2 : ℝ) : ℂ) := by
  have h := conj_polar_mul_self (r k) (φ k)
  rw [defect, hu, tauSeq, map_sub, map_one]
  push_cast at h ⊢
  linear_combination -h

/-- For unit vectors and `r_k ≥ 0`, the unitary identity holds iff every `r_k = 1`; both orders. -/
theorem unitary_identity_iff_radii {u : ℕ → ι → ℂ} (hu : ∀ k, star (u k) ⬝ᵥ u k = 1) {r : ℕ → ℝ}
    (hr : ∀ k, 0 ≤ r k) (φ : ℕ → ℝ) (m : ℕ) :
    let τ := tauSeq r φ
    (tLow u τ m + (tLow u τ m)ᴴ = (tLow u τ m)ᴴ * gram u m * tLow u τ m ↔ ∀ k < m, r k = 1) ∧
      (tUp u τ m + (tUp u τ m)ᴴ = (tUp u τ m)ᴴ * gram u m * tUp u τ m ↔ ∀ k < m, r k = 1) := by
  intro τ
  have h : (∀ k < m, defect u τ k = 0) ↔ ∀ k < m, r k = 1 := by
    refine forall₂_congr fun k _ => ?_
    rw [defect_tauSeq (hu k), Complex.ofReal_eq_zero, sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (hr k) two_ne_zero]
  exact ⟨(tLow_unitary_identity_iff u τ m).trans h, (tUp_unitary_identity_iff u τ m).trans h⟩

/-! ### Defect of the product -/

/-- `1 - Pᴴ P = V diag(defect) Vᴴ` with `V = U Kᴴ`, for the chronological product `P`. -/
theorem one_sub_chronProd_gram [DecidableEq ι] (u : ℕ → ι → ℂ) (τ : ℕ → ℂ) (m : ℕ) :
    let V := colMat u m * (1 - gramLow u m * tLow u τ m)ᴴ
    1 - (chronProd u τ m)ᴴ * chronProd u τ m
      = V * (diagonal fun k : Fin m => defect u τ k) * Vᴴ := by
  intro V
  have h : 1 - (chronProd u τ m)ᴴ * chronProd u τ m = colMat u m
      * (tLow u τ m + (tLow u τ m)ᴴ - (tLow u τ m)ᴴ * gram u m * tLow u τ m)
        * (colMat u m)ᴴ := by
    rw [chronProd_eq, gram]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [h, tLow_add_conjTranspose, add_sub_cancel_left]
  simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ### Boundary cases -/

/-- **Zero vector.** For `u₀ = 0`, `τ₀ = 1` the factor is the identity, hence unitary, but
`T + Tᴴ = 2` and `Tᴴ (Uᴴ U) T = 0`. -/
theorem unitary_identity_fails_zero_vector [DecidableEq ι] :
    let u : ℕ → ι → ℂ := fun _ => 0
    let τ : ℕ → ℂ := fun _ => 1
    chronProd u τ 1 = 1 ∧ (chronProd u τ 1)ᴴ * chronProd u τ 1 = 1 ∧
      tLow u τ 1 + (tLow u τ 1)ᴴ ≠ (tLow u τ 1)ᴴ * gram u 1 * tLow u τ 1 ∧
      tUp u τ 1 + (tUp u τ 1)ᴴ ≠ (tUp u τ 1)ᴴ * gram u 1 * tUp u τ 1 := by
  intro u τ
  have hP : chronProd u τ 1 = 1 := by simp [chronProd, rankOne, u]
  have hd : ¬ ∀ k < 1, defect u τ k = 0 := by
    intro h
    have := h 0 one_pos
    norm_num [defect, u, τ] at this
  exact ⟨hP, by simp [hP], fun h => hd ((tLow_unitary_identity_iff u τ 1).1 h),
    fun h => hd ((tUp_unitary_identity_iff u τ 1).1 h)⟩

/-- **Contractive factor.** One unit vector with `r = 1/2`, `φ = 0`: `T = 1/2`, so `T + Tᴴ = 1`
while `Tᴴ (Uᴴ U) T = 1/4`. -/
theorem unitary_identity_fails_contractive :
    let u : ℕ → Fin 2 → ℂ := fun _ => ![1, 0]
    let τ : ℕ → ℂ := tauSeq (fun _ => 1 / 2) (fun _ => 0)
    (tLow u τ 1 + (tLow u τ 1)ᴴ) 0 0 = 1 ∧
      ((tLow u τ 1)ᴴ * gram u 1 * tLow u τ 1) 0 0 = 1 / 4 := by
  intro u τ
  have h0 : tLow u τ 1 0 0 = 1 / 2 := by
    rw [tLow_diag]; simp [τ, tauSeq]; norm_num
  constructor
  · rw [Matrix.add_apply, conjTranspose_apply, h0]
    norm_num [Complex.ext_iff]
  · simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      conjTranspose_apply, h0, gram_apply]
    norm_num [u, dotProduct, Fin.sum_univ_two, Complex.ext_iff]

end Gram

/-! ### The order of the factors matters -/

section Order

variable [Fintype ι] [DecidableEq ι]

/-- The commutator of two rank-one factors. -/
theorem rankOne_commutator (u v : ι → ℂ) (σ τ : ℂ) :
    rankOne v τ * rankOne u σ - rankOne u σ * rankOne v τ
      = (σ * τ) • ((star v ⬝ᵥ u) • vecMulVec v (star u) - (star u ⬝ᵥ v) • vecMulVec u (star v)) := by
  have h1 : vecMulVec v (star v) * vecMulVec u (star u) = (star v ⬝ᵥ u) • vecMulVec v (star u) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h2 : vecMulVec u (star u) * vecMulVec v (star v) = (star u ⬝ᵥ v) • vecMulVec u (star v) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [rankOne, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, h2]
  module

/-- Two factors do not commute if `τ₁, τ₂ ≠ 0`, `⟨u₁, u₂⟩ ≠ 0` and `u₁, u₂` are independent. -/
theorem rankOne_not_commute {u v : ι → ℂ} {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (huv : star u ⬝ᵥ v ≠ 0) (hli : LinearIndependent ℂ ![u, v]) :
    rankOne v τ * rankOne u σ ≠ rankOne u σ * rankOne v τ := by
  intro h
  rw [← sub_eq_zero, rankOne_commutator, smul_eq_zero, or_iff_right (mul_ne_zero hσ hτ)] at h
  have h' := congrArg (· *ᵥ u) h
  simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, zero_mulVec] at h'
  have hvu : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
    rw [← star_dotProduct_star, star_star, dotProduct_comm]
  have h2 := LinearIndependent.pair_iff.1 hli (-((star u ⬝ᵥ v) * (star v ⬝ᵥ u)))
    ((star v ⬝ᵥ u) * (star u ⬝ᵥ u)) (by
      rw [← h']
      ext i
      simp
      ring)
  have h3 := h2.1
  rw [neg_eq_zero, mul_eq_zero, or_iff_right huv, hvu, star_eq_zero] at h3
  exact huv h3

/-- Exact criterion for two factors to commute. -/
theorem rankOne_commute_iff (u v : ι → ℂ) (σ τ : ℂ) :
    rankOne v τ * rankOne u σ = rankOne u σ * rankOne v τ ↔
      σ = 0 ∨ τ = 0 ∨ star u ⬝ᵥ v = 0 ∨ ¬ LinearIndependent ℂ ![u, v] := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact rankOne_not_commute hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h
  · rintro (rfl | rfl | h | h)
    · simp [rankOne]
    · simp [rankOne]
    · have hvu : star v ⬝ᵥ u = 0 := by
        rw [← star_eq_zero, ← star_dotProduct_star, star_star, h]
      rw [← sub_eq_zero, rankOne_commutator, h, hvu]
      simp
    · have hdep : (∃ c : ℂ, v = c • u) ∨ ∃ c : ℂ, u = c • v := by
        rw [LinearIndependent.pair_iff] at h
        push Not at h
        obtain ⟨a, b, hab, hne⟩ := h
        by_cases ha : a = 0
        · left
          refine ⟨-(b⁻¹ * a), ?_⟩
          have hb := hne ha
          have : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
          rw [neg_smul, mul_smul, ← smul_neg, ← this, inv_smul_smul₀ hb]
        · right
          refine ⟨-(a⁻¹ * b), ?_⟩
          have : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
          rw [neg_smul, mul_smul, ← smul_neg, ← this, inv_smul_smul₀ ha]
      rw [← sub_eq_zero, rankOne_commutator]
      rcases hdep with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      · ext i j
        simp [vecMulVec_apply]
        ring_nf
        simp

/-- **Concrete witness** with contractive factors: `u₁ = (1, 0)`, `u₂ = (3/5, 4/5)` are unit
vectors, `r₁ = r₂ = 1/2`, and the `(0, 1)` entries of the two products are `-6/25` and `-3/25`. -/
theorem order_matters_witness :
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![3 / 5, 4 / 5]
    star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧
      (factor v (1 / 2) 0 * factor u (1 / 2) 0) 0 1 = -6 / 25 ∧
      (factor u (1 / 2) 0 * factor v (1 / 2) 0) 0 1 = -3 / 25 := by
  intro u v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_two]
  · simp [v, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  · simp [factor, rankOne_apply, Matrix.mul_apply, u, v, map_ofNat]; norm_num
  · simp [factor, rankOne_apply, Matrix.mul_apply, Fin.sum_univ_two, u, v, map_ofNat]; norm_num

end Order

end SpinorWY
