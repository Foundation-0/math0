import BookMaster

open scoped RealInnerProductSpace CatZeroCone
noncomputable section
namespace HilbertBook.BookStar
open Barrier

/-- The two-dimensional optimization class permits signed correlations.
The tests form an isometric orthant on which the arm pairings are linear.
Strict negativity is tested on the entire real span. -/
def feasible (n : ℕ) := 2 < n ∧
  ∃ (X : Type) (_ : CatZeroCone X) (u : Fin n → X) (Y : (Fin 2 → ℝ) → X)
    (c : Fin 2 → Fin n → ℝ),
    (∀ i, ‖u i‖ = 1) ∧
    (∀ i j, i ≠ j → u i ∔ u j = 0) ∧
    (∀ x y, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
      dist (Y x) (Y y)^2 = ∑ j, (x j-y j)^2) ∧
    (∀ i x, (∀ j, 0 ≤ x j) → ⟪u i,Y x⟫ = ∑ j, x j*c j i) ∧
    ∀ x : Fin 2 → ℝ, x ≠ 0 →
      residual (∑ j, x j^2) (fun i => ∑ j, x j*c j i) < 0

theorem sharp_fourteen : IsLeast {n | feasible n} 14 := by
  constructor
  · refine ⟨by norm_num, Space (Fin 2) (Fin 14), inferInstance, arm pyRows, test (Fin 14),
      (fun j i => pyRows i j), unit pyRows pyBox, opposite pyRows pyNonpos pyBox,
      (fun x y _ _ => iso _ x y), ?_, ?_⟩
    · intro i x hx
      rw [linear _ _ _ hx]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · intro x hx
      have hc : (fun i => ∑ j, x j * pyRows i j) = pyCorr x := by
        funext i
        rw [← pyLinear]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hc]
      have he : residual (∑ j, x j^2) (pyCorr x) = -(∑ j, x j^2)/25 := by
        simpa only [Barrier.residual,schur,sq] using fourteen x x
      rw [he]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have hp : 0 < ∑ j, x j^2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (by norm_num)
  · rintro n ⟨hn, X, inst, u,Y,c, hu,ho,hs,hl,hq⟩
    have hdiag (j) : residual 1 (c j) < 0 := by
      let e : Fin 2 → ℝ := fun k => if k = j then 1 else 0
      have he : e ≠ 0 := fun h => by simpa [e] using congrFun h j
      simpa [e,ite_mul,ite_pow] using hq e he
    have hall : residual (Fintype.card (Fin 2)) (fun i => ∑ j, c j i) < 0 := by
      simpa using hq (fun _ => 1) (fun h => by simpa using congrFun h 0)
    have h := cone_barrier (by simpa using hn) u hu ho c Y hs hl hdiag hall
    simp only [Fintype.card_fin,Nat.cast_ofNat] at h
    have he : 13 < (n:ℝ) := by
      have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg (2:ℝ)]
    exact_mod_cast (show 13 < n from by exact_mod_cast he)

#print axioms sharp_fourteen
end HilbertBook.BookStar
