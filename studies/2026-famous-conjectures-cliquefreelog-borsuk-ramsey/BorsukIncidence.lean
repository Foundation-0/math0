import Mathlib

/-! Local incidence obstruction for triangles on six labels. -/

namespace BorsukIncidence

open Finset

abbrev Label := Fin 6
abbrev Triangle := Finset Label

/-- A twofold triple system, with no assumption on its total size. -/
structure Twofold (T : Finset Triangle) : Prop where
  triple : ∀ t ∈ T, t.card = 3
  pair : ∀ i j : Label, i ≠ j → (T.filter fun t => i ∈ t ∧ j ∈ t).card = 2

def through (T : Finset Triangle) (i : Label) : Finset Triangle :=
  T.filter fun t => i ∈ t

variable {T : Finset Triangle}

theorem Twofold.column (h : Twofold T) {i j : Label} (hne : i ≠ j) :
    (∑ t ∈ through T i, if j ∈ t then 1 else 0 : ℕ) = 2 := by
  rw [← card_filter, through, filter_filter]
  exact h.pair i j hne

/-- At a fixed label there are five other labels, each used twice,
and each triangle through the fixed label uses two of them. -/
theorem Twofold.degree (h : Twofold T) (i : Label) : (through T i).card = 5 := by
  let R := (univ : Finset Label).erase i
  have hr : R.card = 5 := by
    simp [R, card_erase_of_mem, Label]
  have count : (through T i).card * 2 = R.card * 2 := by
    calc
      _ = ∑ t ∈ through T i, ∑ j ∈ R, if j ∈ t then 1 else 0 := by
        symm
        rw [← smul_eq_mul]
        apply sum_eq_card_nsmul
        intro t ht
        obtain ⟨htT, hit⟩ := mem_filter.mp ht
        have hinter : R ∩ t = t.erase i := by
          ext j
          simp [R]
        rw [← card_filter, filter_mem_eq_inter, hinter, card_erase_of_mem hit, h.triple t htT]
      _ = _ := by
        rw [sum_comm, ← smul_eq_mul]
        apply sum_eq_card_nsmul
        intro j hj
        exact h.column (mem_erase.mp hj).1.symm
  omega

/-- Counting all label occurrences determines the size of the system. -/
theorem Twofold.size (h : Twofold T) : T.card = 10 := by
  have count : T.card * 3 = 30 := by
    calc
      _ = ∑ t ∈ T, ∑ j : Label, if j ∈ t then 1 else 0 := by
        symm
        rw [← smul_eq_mul]
        apply sum_eq_card_nsmul
        intro t ht
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
        exact h.triple t ht
      _ = ∑ _j : Label, (5 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← card_filter]
        exact h.degree j
      _ = 30 := by simp [Label]
  omega

/-- Repeated partner labels contribute once per occurrence. -/
def hits (p : Fin 4 → Label) (t : Triangle) : ℕ :=
  (univ.filter fun k => p k ∈ t).card

theorem Twofold.total_hits (h : Twofold T) (p : Fin 4 → Label) :
    (∑ t ∈ T, hits p t) = 20 := by
  simp only [hits, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _k : Fin 4, (5 : ℕ) := by
      apply sum_congr rfl
      intro k _
      rw [← card_filter]
      exact h.degree (p k)
    _ = 20 := by simp

/-- There is an unused label. The five triangles through that label
need ten partner occurrences, while each of the four positions
supplies exactly two. -/
theorem Twofold.obstruction (h : Twofold T) (p : Fin 4 → Label) :
    ¬ (∀ t ∈ T, 2 ≤ hits p t) := by
  intro lower
  have nonsurj : ¬ Function.Surjective p := by
    intro hs
    have hc := Fintype.card_le_of_surjective p hs
    simp [Label] at hc
  unfold Function.Surjective at nonsurj
  push Not at nonsurj
  obtain ⟨i, hi⟩ := nonsurj
  have bound : (∑ _t ∈ through T i, (2 : ℕ)) ≤ ∑ t ∈ through T i, hits p t :=
    sum_le_sum fun t ht => lower t (mem_filter.mp ht).1
  have total : (∑ t ∈ through T i, hits p t) = 8 := by
    simp only [hits, card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _k : Fin 4, (2 : ℕ) := by
        apply sum_congr rfl
        intro k _
        exact h.column (hi k).symm
      _ = 8 := by simp
  simp [h.degree i, total] at bound

end BorsukIncidence
