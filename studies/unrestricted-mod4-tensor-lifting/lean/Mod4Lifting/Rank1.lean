/-
  Rank-one tensors over F2, represented as integer vectors modulo 2.

  * `rank1_unique_f2`: a nonzero rank-one tensor over F2 determines its factors.
  * `rank1_even_factor`: a rank-one tensor that vanishes mod 2 has an even factor.
  * `delta2_paired_odd_form`, `delta2_cases`: structure of two extra terms.
-/
import Mod4Lifting.Core

namespace Mod4Lifting

theorem rank1_unique_f2 {α β γ : Type} (a a' : α → Int) (b b' : β → Int) (c c' : γ → Int)
    (h : ∀ i j k, 2 ∣ a i * b j * c k - a' i * b' j * c' k)
    (hw : ∃ i j k, ¬ 2 ∣ a i * b j * c k) :
    (∀ i, 2 ∣ a i - a' i) ∧ (∀ j, 2 ∣ b j - b' j) ∧ (∀ k, 2 ∣ c k - c' k) := by
  obtain ⟨i0, j0, k0, hw0⟩ := hw
  have hw1 : ¬ 2 ∣ a' i0 * b' j0 * c' k0 := by have := h i0 j0 k0; omega
  obtain ⟨ha, hb, hc⟩ := odd3 hw0
  obtain ⟨ha', hb', hc'⟩ := odd3 hw1
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · have h1 := h i j0 k0
    have h2 := odd_mul_congr (b j0 * c k0) (a i) (odd_mul hb hc)
    have h3 := odd_mul_congr (b' j0 * c' k0) (a' i) (odd_mul hb' hc')
    have e1 : a i * b j0 * c k0 = b j0 * c k0 * a i := by
      rw [Int.mul_comm (b j0 * c k0) (a i), Int.mul_assoc]
    have e2 : a' i * b' j0 * c' k0 = b' j0 * c' k0 * a' i := by
      rw [Int.mul_comm (b' j0 * c' k0) (a' i), Int.mul_assoc]
    omega
  · have h1 := h i0 j k0
    have h2 := odd_mul_congr (a i0 * c k0) (b j) (odd_mul ha hc)
    have h3 := odd_mul_congr (a' i0 * c' k0) (b' j) (odd_mul ha' hc')
    have e1 : a i0 * b j * c k0 = a i0 * c k0 * b j := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b j) (c k0)]
    have e2 : a' i0 * b' j * c' k0 = a' i0 * c' k0 * b' j := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b' j) (c' k0)]
    omega
  · have h1 := h i0 j0 k
    have h2 := odd_mul_congr (a i0 * b j0) (c k) (odd_mul ha hb)
    have h3 := odd_mul_congr (a' i0 * b' j0) (c' k) (odd_mul ha' hb')
    omega

theorem rank1_even_factor {α β γ : Type} (a : α → Int) (b : β → Int) (c : γ → Int)
    (h : ∀ i j k, 2 ∣ a i * b j * c k) :
    (∀ i, 2 ∣ a i) ∨ (∀ j, 2 ∣ b j) ∨ (∀ k, 2 ∣ c k) := by
  by_cases ha : ∀ i, 2 ∣ a i
  · exact Or.inl ha
  by_cases hb : ∀ j, 2 ∣ b j
  · exact Or.inr (Or.inl hb)
  obtain ⟨i0, hi0⟩ := exists_not_of_not_forall ha
  obtain ⟨j0, hj0⟩ := exists_not_of_not_forall hb
  refine Or.inr (Or.inr fun k => ?_)
  rcases (two_dvd_mul_iff _ _).1 (h i0 j0 k) with h1 | h1
  · exact absurd h1 (odd_mul hi0 hj0)
  · exact h1

/-- Two extra terms whose factors agree mod 2: x₁ + x₂ is twice an explicit tensor mod 4. -/
theorem delta2_paired_odd_form (a b c da db dc : Nat → Int) (i j k : Nat) :
    4 ∣ (a i * b j * c k + (a i + 2 * da i) * (b j + 2 * db j) * (c k + 2 * dc k))
        - 2 * (a i * b j * c k + da i * b j * c k + a i * db j * c k + a i * b j * dc k) := by
  rw [triple_expand]; omega

def SomeEvenFactor (t : Term) : Prop :=
  (∀ i, 2 ∣ t.u i) ∨ (∀ j, 2 ∣ t.v j) ∨ (∀ k, 2 ∣ t.w k)

/-- Two integer rank-one terms with even sum: either both have an even factor, or their
factor vectors agree mod 2. -/
theorem delta2_cases (t1 t2 : Term) (h : ∀ i j k, 2 ∣ t1.ten i j k + t2.ten i j k) :
    (SomeEvenFactor t1 ∧ SomeEvenFactor t2) ∨
    ((∀ i, 2 ∣ t1.u i - t2.u i) ∧ (∀ j, 2 ∣ t1.v j - t2.v j) ∧ (∀ k, 2 ∣ t1.w k - t2.w k)) := by
  by_cases hw : ∃ i j k, ¬ 2 ∣ t1.u i * t1.v j * t1.w k
  · right
    refine rank1_unique_f2 t1.u t2.u t1.v t2.v t1.w t2.w (fun i j k => ?_) hw
    have h1 := h i j k
    simp only [Term.ten] at h1
    omega
  · left
    have e1 : ∀ i j k, 2 ∣ t1.u i * t1.v j * t1.w k :=
      fun i j k => Classical.byContradiction fun hn => hw ⟨i, j, k, hn⟩
    refine ⟨rank1_even_factor _ _ _ e1, rank1_even_factor _ _ _ (fun i j k => ?_)⟩
    have h1 := h i j k
    have h2 := e1 i j k
    simp only [Term.ten] at h1
    omega

end Mod4Lifting
