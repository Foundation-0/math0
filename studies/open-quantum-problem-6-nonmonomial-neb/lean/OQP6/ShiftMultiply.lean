import OQP6.Abstract

/-!
# A nice error basis of shift-and-multiply type is monomial

UEB equivalence allows *independent* left and right unitaries, phases and a relabeling.
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing
attribute [local instance] Semiring.natCast

universe u
variable {F : Type u} [PDStarRing F] {d : Nat}

/-- Monomial matrices with unimodular nonzero entries. -/
def UMono (M : Mat (Fin d) F) : Prop :=
  ∃ (σ : Bij (Fin d) (Fin d)) (c : Fin d → F),
    (∀ i, c i * conj (c i) = 1) ∧ ∀ i j, M i j = if j = σ.toFun i then c i else 0

theorem UMono.isMonomialMatrix {M : Mat (Fin d) F} (h : UMono M) : IsMonomialMatrix M := by
  obtain ⟨σ, c, hc, e⟩ := h
  exact ⟨σ, c, fun i => unit_ne_zero (hc i), e⟩

theorem UMono.smul {M : Mat (Fin d) F} (h : UMono M) {a : F} (ha : a * conj a = 1) :
    UMono (Mat.smul a M) := by
  obtain ⟨σ, c, hc, e⟩ := h
  refine ⟨σ, fun i => a * c i, fun i => ?_, fun i j => ?_⟩
  · have := hc i
    rw [conj_mul]; grind
  · simp only [Mat.smul, e]
    by_cases k : j = σ.toFun i
    · simp only [k, ite_true]
    · simp only [k, ite_false]; exact Semiring.mul_zero _

theorem UMono.ct {M : Mat (Fin d) F} (h : UMono M) : UMono (Mat.ct M) := by
  obtain ⟨σ, c, hc, e⟩ := h
  refine ⟨⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩, fun i => conj (c (σ.invFun i)),
    fun i => ?_, fun i j => ?_⟩
  · have := hc (σ.invFun i)
    rw [conj_conj]; grind
  · simp only [Mat.ct, e, conj_ite]
    by_cases k : i = σ.toFun j
    · have k' : j = σ.invFun i := by rw [k, σ.left_inv]
      rw [ite_eq_left k, ite_eq_left k', k']
    · have k' : ¬ j = σ.invFun i := fun q => k (by rw [q, σ.right_inv])
      rw [ite_eq_right k, ite_eq_right k']

theorem UMono.mul {M N : Mat (Fin d) F} (hM : UMono M) (hN : UMono N) : UMono (Mat.mul M N) := by
  obtain ⟨σ, c, hc, e⟩ := hM
  obtain ⟨τ, b, hb, f⟩ := hN
  refine ⟨⟨fun i => τ.toFun (σ.toFun i), fun i => σ.invFun (τ.invFun i),
    fun i => by rw [τ.left_inv, σ.left_inv], fun i => by rw [σ.right_inv, τ.right_inv]⟩,
    fun i => c i * b (σ.toFun i), fun i => ?_, fun i k => ?_⟩
  · have h1 := hc i
    have h2 := hb (σ.toFun i)
    rw [conj_mul]; grind
  · simp only [Mat.mul]
    refine ((esum_congr ?_).trans (esum_ite (σ.toFun i) (fun j => c i * N j k))).trans ?_
    · intro j
      rw [e]
      by_cases q : j = σ.toFun i
      · simp only [q, ite_true]
      · simp only [q, ite_false]; exact Semiring.zero_mul _
    · show c i * N (σ.toFun i) k = _
      rw [f]
      by_cases q : k = τ.toFun (σ.toFun i)
      · simp only [q, ite_true]
      · simp only [q, ite_false]; exact Semiring.mul_zero _

/-- An injective self-map of `Fin d` is a bijection. -/
theorem exists_bij_of_injective (f : Fin d → Fin d) (hf : ∀ a b, f a = f b → a = b) :
    ∃ σ : Bij (Fin d) (Fin d), σ.toFun = f := by
  have hle : ∀ j, count (fun i => f i = j) ≤ 1 := by
    intro j
    rw [count_eq_esum]
    by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      have : esum (fun a => if f a = f i then 1 else 0) = 1 := by
        refine (esum_congr fun a => ?_).trans (esum_ite i (fun _ => 1))
        by_cases k : a = i
        · simp [k]
        · have : ¬ f a = f i := fun q => k (hf _ _ q)
          simp [k, this]
      omega
    · have : esum (fun a => if f a = j then 1 else 0) = 0 := by
        refine (esum_congr fun a => ?_).trans esum_zero
        have : ¬ f a = j := fun q => h ⟨a, q⟩
        simp [this]
      omega
  have hs : esum (fun j => count (fun i => f i = j)) = card (Fin d) * 1 := by
    rw [esum_count_fiber, Nat.mul_one]
  have hsurj : ∀ j, ∃ i, f i = j := by
    intro j
    refine Classical.byContradiction fun h => ?_
    have h1 := esum_saturated _ 1 hle hs j
    simp only [count_eq_esum] at h1
    have : esum (fun a => if f a = j then 1 else 0) = 0 := by
      refine (esum_congr fun a => ?_).trans esum_zero
      have : ¬ f a = j := fun q => h ⟨a, q⟩
      simp [this]
    omega
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hsurj
  exact ⟨⟨f, g, fun a => hf _ _ (hg (f a)), hg⟩, rfl⟩

theorem shiftAndMultiplyMatrix_apply (L : LatinSquare d) (H : Fin d → Mat (Fin d) F)
    (i j r k : Fin d) :
    shiftAndMultiplyMatrix L H i j r k = if r = L.mat j k then H j i k else 0 := by
  simp only [shiftAndMultiplyMatrix, Mat.mul, latinSquarePermMatrix, Mat.diag]
  refine (esum_congr ?_).trans
    (esum_ite k (fun l => (if r = L.mat j l then (1 : F) else 0) * H j i l))
      |>.trans ?_
  · intro l
    by_cases q : l = k
    · simp only [q, ite_true]
    · simp only [q, ite_false]; exact Semiring.mul_zero _
  · by_cases q : r = L.mat j k
    · simp only [q, ite_true]; exact Semiring.one_mul _
    · simp only [q, ite_false]; exact Semiring.zero_mul _

/-- Every matrix of a shift-and-multiply basis is monomial. -/
theorem uMono_shiftAndMultiplyBasis (L : LatinSquare d) (H : Fin d → Mat (Fin d) F)
    (hH : ∀ j, IsComplexHadamard (H j)) (p : Fin d × Fin d) :
    UMono (shiftAndMultiplyBasis L H p) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨σ, hσ⟩ := exists_bij_of_injective (L.mat j) (L.row_injective j)
  refine ⟨⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩, fun r => H j i (σ.invFun r),
    fun r => (hH j).1 _ _, fun r k => ?_⟩
  show shiftAndMultiplyMatrix L H i j r k = _
  rw [shiftAndMultiplyMatrix_apply, ← hσ]
  by_cases q : r = σ.toFun k
  · have q' : k = σ.invFun r := by rw [q, σ.left_inv]
    rw [ite_eq_left q, ite_eq_left q', q']
  · have q' : ¬ k = σ.invFun r := fun e => q (by rw [e, σ.right_inv])
    rw [ite_eq_right q, ite_eq_right q']

/-- A nice error basis UEB-equivalent to a shift-and-multiply basis is a monomial basis. -/
theorem isMonomialBasis_of_isShiftAndMultiplyBasis {G : Type} [FinGroup G] [DecidableEq G]
    {U : G → Mat (Fin d) F} (hU : IsNiceErrorBasis U) (hS : IsShiftAndMultiplyBasis U) :
    IsMonomialBasis U := by
  obtain ⟨L, H, hH, A, B, e, c, hA, hB, hc, hE⟩ := hS
  refine ⟨A, hA, fun g => UMono.isMonomialMatrix ?_⟩
  have h1 := hE 1
  rw [hU.2.1, Mat.mul_one] at h1
  have key : Mat.mul (Mat.mul A (U g)) (Mat.ct A) =
      Mat.smul (conj (c g) * c 1) (Mat.mul (shiftAndMultiplyBasis L H (e.toFun g))
        (Mat.ct (shiftAndMultiplyBasis L H (e.toFun 1)))) := by
    rw [h1, hE g, Mat.ct_smul, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, Mat.smul_smul,
      Mat.ct_mul, Mat.mul_assoc (Mat.mul A (U g)) B, ← Mat.mul_assoc B, hB.2, Mat.one_mul]
    have k1 := hc g
    have k2 := hc 1
    have k : conj (c g) * c 1 * c g * conj (c 1) = 1 := by grind
    rw [k, Mat.one_smul]
  rw [key]
  refine ((uMono_shiftAndMultiplyBasis L H hH _).mul
    (uMono_shiftAndMultiplyBasis L H hH _).ct).smul ?_
  have k1 := hc g
  have k2 := hc 1
  rw [conj_mul, conj_conj]; grind

end OQP6
