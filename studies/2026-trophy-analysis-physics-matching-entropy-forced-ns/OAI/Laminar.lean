import Mathlib

namespace OAI.MatchingEntropy

/-- A nonempty ground set of size n supports at most 2n - 1 nonempty
members of a laminar family. Split off a maximal proper member. -/
theorem laminar_card_on {V : Type*} [DecidableEq V] (L : Finset (Finset V))
    (hne : ∀ A ∈ L, A.Nonempty)
    (hlam : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (s : Finset V) (hs : s.Nonempty) :
    (L.filter (· ⊆ s)).card + 1 ≤ 2 * s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let P := L.filter (· ⊂ s)
    by_cases hP : P.Nonempty
    · obtain ⟨A, hA, hmax⟩ := P.exists_max_image Finset.card hP
      obtain ⟨hAL, hAs⟩ := Finset.mem_filter.mp hA
      have hAN := hne A hAL
      have left := ih A hAs hAN
      have right := ih (s \ A) (Finset.sdiff_ssubset hAs.1 hAN)
        (Finset.sdiff_nonempty.mpr hAs.2)
      let X := L.filter (· ⊆ A)
      let Y := L.filter (· ⊆ s \ A)
      have hcov : L.filter (· ⊆ s) ⊆ insert s (X ∪ Y) := by
        intro B hB
        obtain ⟨hBL, hBs⟩ := Finset.mem_filter.mp hB
        rw [Finset.mem_insert, Finset.mem_union]
        by_cases heq : B = s
        · exact Or.inl heq
        right
        have hBP : B ∈ P :=
          Finset.mem_filter.mpr ⟨hBL, Finset.ssubset_iff_subset_ne.mpr ⟨hBs, heq⟩⟩
        rcases hlam B hBL A hAL with h | h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hBL, h⟩)
        · have hab := Finset.eq_of_subset_of_card_le h (hmax B hBP)
          exact Or.inl (Finset.mem_filter.mpr ⟨hBL, hab.symm.subset⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hBL, Finset.subset_sdiff.mpr ⟨hBs, h⟩⟩)
      have hsum := (Finset.card_le_card hcov).trans (Finset.card_insert_le _ _)
      have hunion := Finset.card_union_le X Y
      have hlt := Finset.card_lt_card hAs
      change X.card + 1 ≤ _ at left
      change Y.card + 1 ≤ _ at right
      rw [Finset.card_sdiff_of_subset hAs.1] at right
      omega
    · have hsub : L.filter (· ⊆ s) ⊆ {s} := by
        intro B hB
        obtain ⟨hBL, hBs⟩ := Finset.mem_filter.mp hB
        rw [Finset.mem_singleton]
        by_contra h
        exact hP ⟨B, Finset.mem_filter.mpr
          ⟨hBL, Finset.ssubset_iff_subset_ne.mpr ⟨hBs, h⟩⟩⟩
      have hone := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hone
      have hpos := Finset.card_pos.mpr hs
      omega

/-- This version includes an empty ground set. -/
theorem laminar_card {V : Type*} [Fintype V] [DecidableEq V] (L : Finset (Finset V))
    (hne : ∀ A ∈ L, A.Nonempty)
    (hlam : ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    L.card ≤ 2 * Fintype.card V := by
  by_cases h : L.Nonempty
  · obtain ⟨A, hA⟩ := h
    obtain ⟨x, _⟩ := hne A hA
    have hbound := laminar_card_on L hne hlam Finset.univ ⟨x, Finset.mem_univ x⟩
    simp only [Finset.subset_univ, Finset.filter_true, Finset.card_univ] at hbound
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end OAI.MatchingEntropy
