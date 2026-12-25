import CauchyBinetFaddeev.Basic

/-!
# The Faddeev–LeVerrier matrices

`faddeevB S 0 = 1` and `faddeevB S (m + 1) = e_{m+1}(S) • 1 - S * faddeevB S m`, where
`e_k(S) = detCoeff S k`. They are the coefficients of `adj (1 + λ S)`, they vanish from `m = d` on,
and `m * e_m = tr (S * faddeevB S (m - 1))`. Everything holds over a commutative ring; dividing by
`m` to turn the trace identity into an algorithm needs a `ℚ`-algebra.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

variable {κ R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

/-- The Faddeev–LeVerrier matrices `B_m(S)`. -/
noncomputable def faddeevB (S : Matrix κ κ R) : ℕ → Matrix κ κ R
  | 0 => 1
  | m + 1 => detCoeff S (m + 1) • 1 - S * faddeevB S m

@[simp] theorem faddeevB_zero (S : Matrix κ κ R) : faddeevB S 0 = 1 := rfl

theorem faddeevB_succ (S : Matrix κ κ R) (m : ℕ) :
    faddeevB S (m + 1) = detCoeff S (m + 1) • 1 - S * faddeevB S m := rfl

/-- `B_m(S)` is the coefficient of `λ ^ m` in `adj (1 + λ S)`, for every `m`. -/
theorem coeff_adjugate (S : Matrix κ κ R) (m : ℕ) (i j : κ) :
    (adjugate (1 + (X : R[X]) • S.map C) i j).coeff m = faddeevB S m i j := by
  have key : ∀ i j, adjugate (1 + (X : R[X]) • S.map C) i j +
      X * ∑ k, C (S i k) * adjugate (1 + (X : R[X]) • S.map C) k j =
        C ((1 : Matrix κ κ R) i j) * det (1 + (X : R[X]) • S.map C) := by
    intro i j
    have h := congrFun (congrFun (mul_adjugate (1 + (X : R[X]) • S.map C)) i) j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (det _)] at h
    rw [Matrix.one_apply, apply_ite C, C_1, C_0, ← Matrix.one_apply]
    exact h
  induction m generalizing i j with
  | zero =>
    have h := congrArg (fun q : R[X] => q.coeff 0) (key i j)
    simp only [coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero, coeff_C_zero] at h
    rw [h, ← detCoeff, detCoeff_zero, mul_one, faddeevB_zero]
  | succ m ih =>
    have h := congrArg (fun q : R[X] => q.coeff (m + 1)) (key i j)
    simp only [coeff_add, coeff_X_mul, finsetSum_coeff, coeff_C_mul, ih] at h
    rw [eq_sub_of_add_eq h, faddeevB_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      detCoeff, smul_eq_mul, mul_comm]

/-- Closed form `B_m = ∑_{k ≤ m} (-1)^k e_{m-k} S^k`. -/
theorem faddeevB_eq_sum (S : Matrix κ κ R) (m : ℕ) :
    faddeevB S m = ∑ k ∈ range (m + 1), ((-1) ^ k * detCoeff S (m - k)) • S ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', faddeevB_succ, ih, Finset.mul_sum, sub_eq_add_neg, add_comm,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, ← pow_succ', Nat.add_sub_add_right, ← neg_smul]
      congr 1
      ring
    · simp

theorem charpoly_coeff_eq (S : Matrix κ κ R) {k : ℕ} (hk : k ≤ Fintype.card κ) :
    S.charpoly.coeff (Fintype.card κ - k) = (-1) ^ k * detCoeff S k := by
  rw [charpoly_coeff_eq_sum_minors S k hk, detCoeff, coeff_det_one_add_X_smul_eq_sum_minors]

/-- **Cayley–Hamilton termination**: `B_d(S) = 0`. -/
theorem cayley_hamilton_termination (S : Matrix κ κ R) : faddeevB S (Fintype.card κ) = 0 := by
  have hdeg : S.charpoly.natDegree < Fintype.card κ + 1 := by
    rcases subsingleton_or_nontrivial R with _ | _
    · rw [natDegree_of_subsingleton]
      exact Nat.succ_pos _
    · rw [charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_self _
  have h : (-1 : R) ^ Fintype.card κ • faddeevB S (Fintype.card κ) = aeval S S.charpoly := by
    rw [aeval_eq_sum_range' hdeg, faddeevB_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ Fintype.card κ := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hc := charpoly_coeff_eq S (Nat.sub_le (Fintype.card κ) k)
    rw [Nat.sub_sub_self hk'] at hc
    rw [hc, smul_smul, ← mul_assoc]
    congr 2
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk'
    rw [hc, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [aeval_self_charpoly] at h
  simpa [smul_smul, ← mul_pow] using congrArg (((-1 : R) ^ Fintype.card κ) • ·) h

theorem faddeevB_eq_zero (S : Matrix κ κ R) {m : ℕ} (hm : Fintype.card κ ≤ m) :
    faddeevB S m = 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact cayley_hamilton_termination S
  | succ m hm ih =>
    rw [faddeevB_succ, ih, detCoeff_eq_zero S (Nat.lt_succ_of_le hm)]
    simp

/-- Termination written out: `S * B_{d-1}(S) = det S • 1`, that is `e_d • 1 - S * B_{d-1} = 0`. -/
theorem mul_faddeevB_pred (S : Matrix κ κ R) (h : 1 ≤ Fintype.card κ) :
    detCoeff S (Fintype.card κ) • 1 - S * faddeevB S (Fintype.card κ - 1) = 0 ∧
      S * faddeevB S (Fintype.card κ - 1) = det S • 1 := by
  have h0 : detCoeff S (Fintype.card κ) • 1 - S * faddeevB S (Fintype.card κ - 1) = 0 := by
    have h1 := cayley_hamilton_termination S
    rwa [← Nat.sub_add_cancel h, faddeevB_succ, Nat.sub_add_cancel h] at h1
  exact ⟨h0, by rw [← sub_eq_zero.1 h0, detCoeff_card]⟩

/-- **Exact adjugate expansion**: `adj (1 + λ S) = ∑_{m < d} λ ^ m B_m(S)` in `M_d(R[λ])`. -/
theorem adjugate_one_add_X_smul (S : Matrix κ κ R) :
    adjugate (1 + (X : R[X]) • S.map C) =
      ∑ m ∈ range (Fintype.card κ), (X : R[X]) ^ m • (faddeevB S m).map C := by
  ext i j m
  rw [coeff_adjugate, Matrix.sum_apply, finsetSum_coeff]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, X_pow_mul_C, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [faddeevB_eq_zero S (not_lt.1 h), Matrix.zero_apply]

/-- **Polynomial factorization** `(1 + λ S) (∑_{m < d} λ ^ m B_m(S)) = det (1 + λ S) • 1`. -/
theorem one_add_X_smul_mul_sum (S : Matrix κ κ R) :
    (1 + (X : R[X]) • S.map C) *
        ∑ m ∈ range (Fintype.card κ), (X : R[X]) ^ m • (faddeevB S m).map C =
      det (1 + (X : R[X]) • S.map C) • 1 := by
  rw [← adjugate_one_add_X_smul, mul_adjugate]

/-- The adjugate expansion evaluated at a scalar. -/
theorem adjugate_one_add_smul (S : Matrix κ κ R) (t : R) :
    adjugate (1 + t • S) = ∑ m ∈ range (Fintype.card κ), t ^ m • faddeevB S m := by
  rw [← mapMatrix_eval_one_add, ← RingHom.map_adjugate, adjugate_one_add_X_smul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ext i j
  simpa using mul_comm _ _

/-- **Jacobi's formula** for polynomial matrices: `(det A)' = tr (adj A * A')`. -/
theorem derivative_det (A : Matrix κ κ R[X]) :
    derivative (det A) = trace (adjugate A * A.map derivative) := by
  have h : ∀ i, (adjugate A * A.map derivative) i i =
      ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℤ) •
        ((∏ j ∈ univ.erase i, A (σ j) j) * derivative (A (σ i) i)) := by
    intro i
    have h1 : (adjugate A * A.map derivative) i i =
        cramer A (fun k => derivative (A k i)) i := by
      rw [cramer_eq_adjugate_mulVec]
      rfl
    rw [h1, cramer_apply, det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_erase_mul _ _ (mem_univ i), updateCol_self, Units.smul_def]
    congr 2
    exact Finset.prod_congr rfl fun j hj => updateCol_ne (ne_of_mem_erase hj)
  rw [trace]
  simp only [diag_apply, h]
  rw [Finset.sum_comm, det_apply, derivative_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, derivative_smul, derivative_prod_finset, Finset.smul_sum]

/-- **Newton–Faddeev trace recurrence**: `m * e_m(S) = tr (S * B_{m-1}(S))` for all `m ≥ 1`, over
any commutative ring. (For `m > d` both sides are zero.) -/
theorem faddeev_leverrier_trace_recurrence (S : Matrix κ κ R) {m : ℕ} (hm : 1 ≤ m) :
    (m : R) * detCoeff S m = trace (S * faddeevB S (m - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := congrArg (fun q : R[X] => q.coeff m) (derivative_det (1 + (X : R[X]) • S.map C))
  have hA : (1 + (X : R[X]) • S.map C).map derivative = S.map C := by
    ext1 i j
    by_cases h : i = j <;> simp [h]
  simp only [hA, coeff_derivative, trace, diag_apply, Matrix.mul_apply, finsetSum_coeff,
    Matrix.map_apply, coeff_mul_C, coeff_adjugate] at h
  rw [Nat.add_sub_cancel, trace_mul_comm, trace]
  simp only [diag_apply, Matrix.mul_apply]
  rw [← h, detCoeff, mul_comm]
  push_cast
  ring

section Algorithm

variable [Algebra ℚ R]

/-- The Faddeev–LeVerrier recursion as an algorithm. It uses matrix products, traces and division
by `m`, and no determinant: `c₀ = 1`, `M₀ = 1`, `c_{m+1} = tr (S M_m) / (m+1)`,
`M_{m+1} = c_{m+1} • 1 - S M_m`. -/
def faddeevLeVerrier (S : Matrix κ κ R) : ℕ → R × Matrix κ κ R
  | 0 => (1, 1)
  | m + 1 =>
    let M := S * (faddeevLeVerrier S m).2
    let c := ((m + 1 : ℚ)⁻¹) • trace M
    (c, c • 1 - M)

/-- The recursion computes the coefficients of `det (1 + λ S)` and of `adj (1 + λ S)`. -/
theorem faddeevLeVerrier_eq (S : Matrix κ κ R) (m : ℕ) :
    faddeevLeVerrier S m = (detCoeff S m, faddeevB S m) := by
  induction m with
  | zero => simp [faddeevLeVerrier]
  | succ m ih =>
    have h : ((m + 1 : ℚ)⁻¹) • trace (S * faddeevB S m) = detCoeff S (m + 1) := by
      have hm : (m + 1 : ℚ) ≠ 0 := by positivity
      rw [inv_smul_eq_iff₀ hm, ← Nat.add_sub_cancel (n := m) (m := 1),
        ← faddeev_leverrier_trace_recurrence S (Nat.le_add_left 1 m), Algebra.smul_def]
      simp
    simp only [faddeevLeVerrier, ih, h, faddeevB_succ]

end Algorithm

end CauchyBinetFaddeev
