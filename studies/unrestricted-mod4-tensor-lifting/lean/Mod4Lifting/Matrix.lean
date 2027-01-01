/-
  Halving an even sum of rank-one matrices does not increase F2-rank.

  `even_sum_halves_rank_le`: if Σ_{p ∈ L} p.1 ⊗ p.2 = 2·N over Z (entrywise), then N has
  F2-rank at most |L|, i.e. N ≡ Σ_{q ∈ L'} q.1 ⊗ q.2 (mod 2) for some L' with |L'| ≤ |L|.
  Index types are arbitrary.
-/
import Mod4Lifting.Core

namespace Mod4Lifting

def msum {α β : Type} (L : List ((α → Int) × (β → Int))) (i : α) (j : β) : Int :=
  (L.map fun p => p.1 i * p.2 j).sum

def F2RankLe {α β : Type} (N : α → β → Int) (k : Nat) : Prop :=
  ∃ L' : List ((α → Int) × (β → Int)), L'.length ≤ k ∧ ∀ i j, 2 ∣ (N i j - msum L' i j)

theorem msum_nil {α β : Type} (i : α) (j : β) :
    msum ([] : List ((α → Int) × (β → Int))) i j = 0 := rfl

theorem msum_cons {α β : Type} (p : (α → Int) × (β → Int)) (L : List ((α → Int) × (β → Int)))
    (i : α) (j : β) : msum (p :: L) i j = p.1 i * p.2 j + msum L i j := by
  simp only [msum, List.map_cons, List.sum_cons]

theorem F2RankLe_mono {α β : Type} {N : α → β → Int} {k m : Nat} (h : F2RankLe N k)
    (hkm : k ≤ m) : F2RankLe N m := by
  obtain ⟨L', hl, hL'⟩ := h
  exact ⟨L', by omega, hL'⟩

/-- shearing the first factors by a fixed row -/
theorem msum_shear {α β : Type} (L : List ((α → Int) × (β → Int))) (A : α → Int) (i0 i : α)
    (j : β) :
    msum (L.map fun p => ((fun i => p.1 i - p.1 i0 * A i), p.2)) i j =
      msum L i j - A i * msum L i0 j := by
  induction L with
  | nil => simp [msum]
  | cons p L ih =>
    rw [List.map_cons, msum_cons, msum_cons, msum_cons, ih]
    dsimp only
    rw [Int.sub_mul, Int.mul_add]
    have e : p.1 i0 * A i * p.2 j = A i * (p.1 i0 * p.2 j) := by
      rw [Int.mul_comm (p.1 i0) (A i), Int.mul_assoc]
    omega

theorem even_sum_halves_rank_le_aux {α β : Type} (n : Nat) :
    ∀ (L : List ((α → Int) × (β → Int))), L.length = n →
      ∀ N : α → β → Int, (∀ i j, msum L i j = 2 * N i j) → F2RankLe N n := by
  induction n with
  | zero =>
    intro L hL N h
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
    subst hL0
    refine ⟨[], Nat.le_refl _, fun i j => ?_⟩
    have := h i j
    rw [msum_nil] at this ⊢
    omega
  | succ n ih =>
    intro L hL N h
    rcases L with _ | ⟨⟨A, W⟩, L⟩
    · simp at hL
    have hLn : L.length = n := by simp only [List.length_cons] at hL; omega
    have hrow : ∀ i j, A i * W j + msum L i j = 2 * N i j := by
      intro i j; have := h i j; rw [msum_cons] at this; exact this
    by_cases hA : ∀ i, 2 ∣ A i
    · -- the first factor is even: A = 2A'
      have hA' : ∀ i, A i = 2 * (A i / 2) := fun i => (Int.mul_ediv_cancel' (hA i)).symm
      obtain ⟨L'', hlen, hL''⟩ := ih L hLn (fun i j => N i j - (A i / 2) * W j) (by
        intro i j
        have h1 := hrow i j
        have h2 : A i * W j = 2 * ((A i / 2) * W j) := by
          rw [← Int.mul_assoc, ← hA' i]
        omega)
      refine ⟨((fun i => A i / 2), W) :: L'', by simp only [List.length_cons]; omega,
        fun i j => ?_⟩
      have := hL'' i j
      rw [msum_cons]
      dsimp only at this ⊢
      omega
    · -- some entry A i0 is odd: shear the remaining terms by row i0
      obtain ⟨i0, hi0⟩ := exists_not_of_not_forall hA
      have hev : ∀ j, 2 ∣ W j + msum L i0 j := by
        intro j
        have h1 := hrow i0 j
        have h2 := odd_mul_congr (A i0) (W j) hi0
        omega
      obtain ⟨W', hW'⟩ : ∃ W' : β → Int, ∀ j, W j + msum L i0 j = 2 * W' j :=
        ⟨fun j => (W j + msum L i0 j) / 2, fun j => (Int.mul_ediv_cancel' (hev j)).symm⟩
      obtain ⟨L₁, hL₁len, hL₁sum⟩ : ∃ L₁ : List ((α → Int) × (β → Int)), L₁.length = n ∧
          ∀ i j, msum L₁ i j = msum L i j - A i * msum L i0 j :=
        ⟨L.map fun p => ((fun i => p.1 i - p.1 i0 * A i), p.2),
          by rw [List.length_map]; exact hLn, fun i j => msum_shear L A i0 i j⟩
      obtain ⟨L'', hlen, hL''⟩ := ih L₁ hL₁len (fun i j => N i j - A i * W' j) (by
        intro i j
        have h1 := hL₁sum i j
        have h2 := hrow i j
        have h3 : A i * W j + A i * msum L i0 j = 2 * (A i * W' j) := by
          rw [← Int.mul_add, hW' j, Int.mul_left_comm]
        omega)
      refine ⟨(A, W') :: L'', by simp only [List.length_cons]; omega, fun i j => ?_⟩
      have := hL'' i j
      rw [msum_cons]
      dsimp only at this ⊢
      omega

/-- **Halving lemma.** If a sum of |L| integer rank-one matrices is 2·N entrywise, then N has
F2-rank at most |L|. -/
theorem even_sum_halves_rank_le {α β : Type} (L : List ((α → Int) × (β → Int)))
    (N : α → β → Int) (h : ∀ i j, msum L i j = 2 * N i j) : F2RankLe N L.length :=
  even_sum_halves_rank_le_aux L.length L rfl N h

end Mod4Lifting
