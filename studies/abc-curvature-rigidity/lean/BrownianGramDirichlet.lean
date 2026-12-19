import Mathlib
import New.Vojta.AuxiliaryPolynomial.Gibbs

/-!
# Brownian-Gram Determinant / Inverse / Dirichlet Energy

For a monotone clock `0 = t₀ ≤ t₁ ≤ … ≤ t_W` with positive increments `δᵢ = tᵢ - tᵢ₋₁ > 0`,
the Brownian covariance Gram matrix `G_{ij} = t_{min(i,j)}` satisfies:

1. `det G = ∏ᵢ δᵢ`
2. `G⁻¹ = Δᵀ · diag(1/δ) · Δ` where `Δ` is the first-difference matrix
3. `vᵀ G⁻¹ v = ∑ᵢ (vᵢ - vᵢ₋₁)² / δᵢ` (with `v₀ = 0`)

Via the LDLᵀ factorization `G = L · diag(δ) · Lᵀ` with `L_{ij} = 1` iff `j ≤ i`.
-/

open Matrix
open scoped BigOperators

namespace BrownianGram

variable {W : ℕ}

structure Clock (W : ℕ) where
  t : Fin (W + 1) → ℝ
  t0 : t ⟨0, Nat.zero_lt_succ _⟩ = 0
  mono : Monotone t

namespace Clock

variable (c : Clock W)

/-- Increment `δᵢ = tᵢ₊₁ - tᵢ` for `i : Fin W` (0-indexed). -/
noncomputable def δ (i : Fin W) : ℝ :=
  have hi : i.1 < W := i.2
  c.t ⟨i.1 + 1, by omega⟩ - c.t ⟨i.1, by omega⟩

theorem δ_nonneg (i : Fin W) : 0 ≤ c.δ i := by
  exact sub_nonneg.mpr (c.mono (Fin.le_def.mpr (Nat.le_succ i.val)))

def PosIncrements : Prop := ∀ i : Fin W, 0 < c.δ i

/-- Brownian Gram matrix: `G_{ij} = t_{min(i+1, j+1)}` for `i,j : Fin W`. -/
noncomputable def gram : Matrix (Fin W) (Fin W) ℝ :=
  fun i j =>
    have hi : i.1 < W := i.2
    have hj : j.1 < W := j.2
    c.t ⟨min (i.1 + 1) (j.1 + 1), by omega⟩

/-- Lower-triangular all-ones matrix: `L_{ij} = 1` iff `(j:ℕ) ≤ (i:ℕ)`. -/
noncomputable def L : Matrix (Fin W) (Fin W) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) then (1 : ℝ) else (0 : ℝ)

/-- Diagonal matrix of increments. -/
noncomputable def D : Matrix (Fin W) (Fin W) ℝ :=
  Matrix.diagonal c.δ

/-- First-difference matrix `Δ`: 1 on diagonal, -1 on subdiagonal, 0 elsewhere. -/
noncomputable def Δ : Matrix (Fin W) (Fin W) ℝ :=
  fun i j => (if i = j then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)

theorem t_eq_sum_δ (m : ℕ) (hm : m ≤ W) :
    c.t ⟨m, by omega⟩ = ∑ k : Fin W, if k.val < m then c.δ k else 0 := by
  induction m with
  | zero => simp; exact c.t0
  | succ m ih =>
    let i : Fin W := ⟨m, hm⟩
    have split (k : Fin W) :
        (if k.val < m + 1 then c.δ k else 0) =
        (if k.val < m then c.δ k else 0) + (if k = i then c.δ k else 0) := by
      simp only [Fin.ext_iff, i]
      split_ifs <;> first | omega | simp
    simp_rw [split, Finset.sum_add_distrib, ← ih (by omega)]
    simp [i, δ]

theorem gram_eq_L_D_Lt : c.gram = L * c.D * Lᵀ := by
  ext i j
  unfold gram D
  rw [c.t_eq_sum_δ _ (by omega), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [L, lt_min_iff, Nat.lt_succ_iff]
  by_cases hi : k.val ≤ i.val <;> by_cases hj : k.val ≤ j.val <;> simp [hi, hj]

theorem L_isLowerTriangular : (L (W := W)).IsLowerTriangular := by
  intro i j hlt
  dsimp [L]
  have hval : (i : ℕ) < (j : ℕ) := (Fin.lt_def.mp hlt)
  have : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [this]

theorem det_L : (L (W := W)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ L_isLowerTriangular]
  simp [L]

/-! ### Δ * L = I and L * Δ = I -/

noncomputable def prev (v : Fin W → ℝ) (i : Fin W) : ℝ :=
  if i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩

theorem Δ_mulVec_apply (v : Fin W → ℝ) (i : Fin W) :
    (Δ *ᵥ v) i = v i - prev v i := by
  simp only [mulVec, dotProduct, Δ, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, prev]
  by_cases h : i.val = 0
  · simp [h]
  · have he (j : Fin W) : i.val = j.val + 1 ↔ j = ⟨i.val - 1, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp [he, h]

theorem Δ_mul_L : Δ (W := W) * L = 1 := by
  ext i j
  change (Δ *ᵥ (fun k => L k j)) i = _
  rw [Δ_mulVec_apply, Matrix.one_apply]
  simp only [prev, L, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem L_mul_Δ : L (W := W) * Δ = 1 := mul_eq_one_comm.mp Δ_mul_L

theorem det_gram : c.gram.det = ∏ i, c.δ i := by
  simp [gram_eq_L_D_Lt, det_L, D]

theorem det_gram_pos (h : c.PosIncrements) : 0 < c.gram.det := by
  rw [det_gram]
  exact Finset.prod_pos fun i _ => h i

noncomputable def gramInv : Matrix (Fin W) (Fin W) ℝ :=
  Δᵀ * diagonal (fun i => (c.δ i)⁻¹) * Δ

/-- Only the diagonal and the two adjacent diagonals can contribute.
The final row has no forward increment. -/
theorem gramInv_apply (i j : Fin W) :
    c.gramInv i j = (c.δ i)⁻¹ * Δ i j -
      if h : i.val + 1 < W then
        (c.δ ⟨i.val + 1, h⟩)⁻¹ * Δ ⟨i.val + 1, h⟩ j
      else 0 := by
  rw [gramInv, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [transpose_apply, diagonal_mul]
  let f := fun k : Fin W => (c.δ k)⁻¹ * Δ k j
  change (∑ k : Fin W, Δ k i * f k) = f i - _
  simp only [Δ, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i.val + 1 < W
  · have e (k : Fin W) : k.val = i.val + 1 ↔ k = ⟨i.val + 1, h⟩ := by
      rw [Fin.ext_iff]
    simp [e, h, f, Δ]
  · have e (k : Fin W) : k.val ≠ i.val + 1 := by omega
    simp [e, h]

theorem gramInv_tridiagonal (i j : Fin W)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : c.gramInv i j = 0 := by
  rw [gramInv_apply]
  simp only [Δ, Fin.ext_iff]
  split_ifs <;> first | omega | simp


theorem gram_mul_gramInv (h : c.PosIncrements) : c.gram * c.gramInv = 1 := by
  have hd : c.D * diagonal (fun i => (c.δ i)⁻¹) = 1 := by
    rw [D, diagonal_mul_diagonal]
    simp [fun i => mul_inv_cancel₀ (h i).ne']
  rw [gram_eq_L_D_Lt, gramInv, ← mul_assoc, ← mul_assoc, mul_assoc (L * c.D),
    ← transpose_mul, Δ_mul_L, transpose_one, mul_one, mul_assoc L, hd, mul_one, L_mul_Δ]

theorem gramInv_mul_gram (h : c.PosIncrements) : c.gramInv * c.gram = 1 :=
  mul_eq_one_comm.mp (c.gram_mul_gramInv h)

theorem inv_gram (h : c.PosIncrements) : c.gram⁻¹ = c.gramInv :=
  Matrix.inv_eq_right_inv (c.gram_mul_gramInv h)

theorem dirichlet_energy (h : c.PosIncrements) (v : Fin W → ℝ) :
    dotProduct v (c.gram⁻¹ *ᵥ v) = ∑ i, (v i - prev v i)^2 / c.δ i := by
  rw [inv_gram c h, gramInv, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Δ_mulVec_apply]
  ring


/-! ### Equation (A) for the Gibbs weight U -/

open JetCount
open scoped ENNReal

variable (p m : ℕ) (β : ℝ)

/-- Probability of the event `U ≤ k`. -/
noncomputable def cdf (k : ℕ) : ℝ≥0∞ :=
  gibbsMean p m β fun n => if n ≤ k then 1 else 0

theorem meanDeficit_step (k : ℕ) :
    meanDeficit p m β (k + 1) = meanDeficit p m β k + cdf p m β k := by
  unfold meanDeficit cdf
  rw [← gibbsMean_add]
  congr 1
  funext n
  split_ifs
  · exact_mod_cast (show k + 1 - n = k - n + 1 by omega)
  · simp [Nat.sub_eq_zero_of_le (show k + 1 ≤ n by omega),
      Nat.sub_eq_zero_of_le (show k ≤ n by omega)]

variable {p β} [NeZero p] (hβ : 0 < β) {q : ℝ} (hq : 1 < q)

include hβ in
theorem cdf_pos (k : ℕ) : 0 < (cdf p m β k).toReal := by
  have bound : cdf p m β k ≤ 1 := by
    unfold cdf
    refine le_trans ?_ (gibbsMean_const (p := p) (m := m) hβ 1).le
    exact gibbsMean_mono fun n => by split <;> simp
  apply ENNReal.toReal_pos _ (ne_of_lt (lt_of_le_of_lt bound ENNReal.one_lt_top))
  apply ne_of_gt
  unfold cdf gibbsMean
  apply lt_of_lt_of_le _ (le_tsum _ (0 : Fin m → ℕ))
  simp only [higherWeight, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Nat.zero_le,
    ite_true, mul_one, gibbsProb]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hn := (Finset.mem_filter.mp hj).2
  simp only [geometricProb, pow_zero, mul_one]
  apply ne_of_gt
  apply tsub_pos_of_lt
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hβ)

variable (p β) in
noncomputable def eqAClock (W : ℕ) (hβ : 0 < β) (hq : 1 < q) : Clock W where
  t i := Real.log q * (meanDeficit p m β i.val).toReal
  t0 := by simp [meanDeficit, gibbsMean]
  mono := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (Real.log_pos hq).le
    apply ENNReal.toReal_mono ((meanDeficit_le_self (p := p) (m := m) hβ j.val).trans_lt
      (ENNReal.natCast_lt_top _)).ne
    exact gibbsMean_mono fun n => Nat.cast_le.mpr (Nat.sub_le_sub_right hij n)

theorem eqAClock_δ (i : Fin W) :
    (eqAClock p m β W hβ hq).δ i = Real.log q * (cdf p m β i.val).toReal := by
  have fin := ((meanDeficit_le_self (p := p) (m := m) hβ (i.val + 1)).trans_lt
    (ENNReal.natCast_lt_top _)).ne
  rw [meanDeficit_step, ENNReal.add_ne_top] at fin
  simp only [δ, eqAClock, meanDeficit_step, ENNReal.toReal_add fin.1 fin.2]
  ring

theorem eqAClock_pos : (eqAClock p m β W hβ hq).PosIncrements := by
  intro i
  rw [eqAClock_δ]
  exact mul_pos (Real.log_pos hq) (cdf_pos m hβ _)

end Clock
end BrownianGram
#print axioms BrownianGram.Clock.gram_eq_L_D_Lt
#print axioms BrownianGram.Clock.det_gram
#print axioms BrownianGram.Clock.det_gram_pos
#print axioms BrownianGram.Clock.gramInv_apply
#print axioms BrownianGram.Clock.gramInv_tridiagonal
#print axioms BrownianGram.Clock.gram_mul_gramInv
#print axioms BrownianGram.Clock.gramInv_mul_gram
#print axioms BrownianGram.Clock.inv_gram
#print axioms BrownianGram.Clock.dirichlet_energy
#print axioms BrownianGram.Clock.meanDeficit_step
#print axioms BrownianGram.Clock.eqAClock_δ
#print axioms BrownianGram.Clock.eqAClock_pos
