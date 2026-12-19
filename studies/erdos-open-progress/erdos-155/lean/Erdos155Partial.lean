import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #155: partial results (k ≤ 2, and the window-deletion lemma)

`IsSidon`, `maxSidonSubsetCard` and `F` are copied verbatim from google-deepmind/formal-conjectures
(`FormalConjecturesForMathlib/Combinatorics/Basic.lean` and `FormalConjectures/ErdosProblems/155.lean`,
commit 9097e2f). Only the decidability instance of the `filter` is made explicit with `open Classical`.
The value of `F` does not depend on that instance.
-/

open Filter

namespace Erdos155Partial

/-- Verbatim copy of formal-conjectures `Set.IsSidon`. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

open Classical in
/-- Verbatim copy of formal-conjectures `Finset.maxSidonSubsetCard`. -/
noncomputable def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

/-- `F N` = size of the largest Sidon subset of `{1, …, N}` (as in `Erdos155.F`). -/
noncomputable abbrev F (N : ℕ) : ℕ := maxSidonSubsetCard (Finset.Icc 1 N)

lemma IsSidon.mono {A B : Set ℕ} (hA : IsSidon A) (h : B ⊆ A) : IsSidon B :=
  fun _ h₁ _ h₂ _ h₃ _ h₄ he => hA _ (h h₁) _ (h h₂) _ (h h₃) _ (h h₄) he

lemma card_le_F {N : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 N) (hS : IsSidon (B : Set ℕ)) :
    B.card ≤ F N := by
  classical
  unfold F maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB, hS⟩)

lemma exists_F (N : ℕ) : ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ IsSidon (B : Set ℕ) ∧ B.card = F N := by
  classical
  unfold F maxSidonSubsetCard
  have hne : (((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ))).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro i₁ h₁
    simp at h₁
  obtain ⟨B, hB, hEq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.1 hB
  exact ⟨B, Finset.mem_powerset.1 hB1, hB2, hEq.symm⟩

/-- Translation invariance: a Sidon subset of `{a+1, …, a+N}` has at most `F N` elements. -/
lemma card_le_F_of_subset_shift {a N : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc (a + 1) (a + N)) (hS : IsSidon (B : Set ℕ)) : B.card ≤ F N := by
  classical
  have hge : ∀ x ∈ B, a + 1 ≤ x ∧ x ≤ a + N := fun x hx => Finset.mem_Icc.1 (hB hx)
  have hinj : Set.InjOn (fun x => x - a) (B : Set ℕ) := by
    intro x hx y hy hxy
    have := hge x hx; have := hge y hy
    simp only at hxy; omega
  have hcard : (B.image (fun x => x - a)).card = B.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply card_le_F
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := hge x hx
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ he
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₂)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₃)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₄)
    have := hge x₁ hx₁; have := hge y₁ hy₁; have := hge x₂ hx₂; have := hge y₂ hy₂
    have hsum : x₁ + x₂ = y₁ + y₂ := by omega
    rcases hS x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum with h | h
    · exact Or.inl ⟨by rw [h.1], by rw [h.2]⟩
    · exact Or.inr ⟨by rw [h.1], by rw [h.2]⟩

/-- **Window-deletion lemma.** For any Sidon `A` (in applications `A ⊆ {1, …, N+k}` with `i ≤ k`):
deleting the positions `≤ i` and `> N + i` leaves at most `F N` elements, so only the elements
counted below are lost. -/
theorem card_le_F_add_window {N i : ℕ} {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    A.card ≤ F N + (A.filter fun x => x ≤ i ∨ N + i < x).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ i ∨ N + i < x)
  have hmid : (A.filter fun x => ¬(x ≤ i ∨ N + i < x)) ⊆ Finset.Icc (i + 1) (i + N) := by
    intro x hx
    obtain ⟨_, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hmS : IsSidon ((A.filter fun x => ¬(x ≤ i ∨ N + i < x) : Finset ℕ) : Set ℕ) :=
    hS.mono (by intro x hx; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
  have := card_le_F_of_subset_shift hmid hmS
  omega

/-- General transfer: if every Sidon subset of `{1,…,N+k}` has a split window with at most `m`
elements, then `F (N+k) ≤ F N + m`. -/
theorem F_add_le_of_windows {N k m : ℕ}
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + k) → IsSidon (A : Set ℕ) →
      ∃ i ≤ k, (A.filter fun x => x ≤ i ∨ N + i < x).card ≤ m) :
    F (N + k) ≤ F N + m := by
  obtain ⟨A, hA, hS, hc⟩ := exists_F (N + k)
  obtain ⟨i, hi, hw⟩ := h A hA hS
  have := card_le_F_add_window (N := N) (i := i) hS
  omega

/-- `F (N+1) ≤ F N + 1` for every `N`. -/
theorem F_succ_le (N : ℕ) : F (N + 1) ≤ F N + 1 := by
  classical
  apply F_add_le_of_windows
  intro A hA _
  refine ⟨0, Nat.zero_le _, ?_⟩
  have : (A.filter fun x => x ≤ 0 ∨ N + 0 < x) ⊆ {N + 1} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    have := Finset.mem_Icc.1 (hA hx1)
    exact Finset.mem_singleton.2 (by omega)
  simpa using Finset.card_le_card this

/-- **k = 2.** `F (N+2) ≤ F N + 1` for every `N ≥ 1` (it fails at `N = 0`). -/
theorem F_add_two_le {N : ℕ} (hN : 1 ≤ N) : F (N + 2) ≤ F N + 1 := by
  classical
  apply F_add_le_of_windows
  intro A hA hS
  by_cases hL : (A.filter fun x => x ≤ 2 ∨ N + 2 < x).card ≤ 1
  · exact ⟨2, le_refl _, hL⟩
  by_cases hR : (A.filter fun x => x ≤ 0 ∨ N + 0 < x).card ≤ 1
  · exact ⟨0, by omega, hR⟩
  exfalso
  simp only [not_le] at hL hR
  have hLsub : (A.filter fun x => x ≤ 2 ∨ N + 2 < x) ⊆ {1, 2} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    have := Finset.mem_Icc.1 (hA hx1)
    rcases hx2 with h | h
    · rcases (show x = 1 ∨ x = 2 by omega) with rfl | rfl <;> simp
    · omega
  have hRsub : (A.filter fun x => x ≤ 0 ∨ N + 0 < x) ⊆ {N + 1, N + 2} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    have := Finset.mem_Icc.1 (hA hx1)
    rcases (show x = N + 1 ∨ x = N + 2 by omega) with rfl | rfl <;> simp
  have hc12 : ({1, 2} : Finset ℕ).card = 2 := by decide
  have hcN : ({N + 1, N + 2} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hLeq := Finset.eq_of_subset_of_card_le hLsub (by omega)
  have hReq := Finset.eq_of_subset_of_card_le hRsub (by omega)
  have h1 : (1 : ℕ) ∈ A := by
    have : (1 : ℕ) ∈ (A.filter fun x => x ≤ 2 ∨ N + 2 < x) := by rw [hLeq]; simp
    exact (Finset.mem_filter.1 this).1
  have h2 : (2 : ℕ) ∈ A := by
    have : (2 : ℕ) ∈ (A.filter fun x => x ≤ 2 ∨ N + 2 < x) := by rw [hLeq]; simp
    exact (Finset.mem_filter.1 this).1
  have h3 : N + 1 ∈ A := by
    have : N + 1 ∈ (A.filter fun x => x ≤ 0 ∨ N + 0 < x) := by rw [hReq]; simp
    exact (Finset.mem_filter.1 this).1
  have h4 : N + 2 ∈ A := by
    have : N + 2 ∈ (A.filter fun x => x ≤ 0 ∨ N + 0 < x) := by rw [hReq]; simp
    exact (Finset.mem_filter.1 this).1
  rcases hS 1 h1 2 h2 (N + 2) h4 (N + 1) h3 (by omega) with h | h <;> omega

/-- Erdős #155 holds for `k = 1` and `k = 2` (the statement shape of `Erdos155.erdos_155`,
restricted to `k ≤ 2`). -/
theorem erdos_155_k_le_two : ∀ k ≥ 1, k ≤ 2 → ∀ᶠ N in atTop, F (N + k) ≤ F N + 1 := by
  intro k hk hk2
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact Eventually.of_forall F_succ_le
  · exact eventually_atTop.2 ⟨1, fun N hN => F_add_two_le hN⟩

/-- `k = 2` genuinely needs `N ≥ 1`: `F 2 = 2 > F 0 + 1 = 1`. -/
theorem F_two_gt : F 0 + 1 < F (0 + 2) := by
  have h0 : F 0 = 0 := by
    obtain ⟨B, hB, -, hc⟩ := exists_F 0
    have : B = ∅ := Finset.subset_empty.1 (by simpa using hB)
    rw [← hc, this, Finset.card_empty]
  have h2 : 2 ≤ F 2 := by
    have := card_le_F (N := 2) (B := {1, 2}) (by decide) (by
      intro i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h₁ h₂ h₃ h₄
      omega)
    simpa using this
  simp only [zero_add] at *
  omega

end Erdos155Partial

#print axioms Erdos155Partial.erdos_155_k_le_two
#print axioms Erdos155Partial.F_add_two_le
#print axioms Erdos155Partial.card_le_F_add_window
#print axioms Erdos155Partial.F_add_le_of_windows
#print axioms Erdos155Partial.F_two_gt
