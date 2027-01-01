import OAI.Entropy

/-! Tight odd cuts and their two parity cases on the support of a fractional matching. -/

namespace OAI.MatchingEntropy
noncomputable section
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : LooplessGraph V E)

def cutRow (A : Finset V) (e : E) : ℝ :=
  if G.left e ∈ A ↔ G.right e ∈ A then 0 else 1

def Fractional (y : E → ℝ) : Prop :=
  (∀ e, 0 ≤ y e) ∧ (∀ i : V, cutRow G {i} ⬝ᵥ y = 1) ∧
    ∀ A : Finset V, A.card % 2 = 1 → 1 ≤ cutRow G A ⬝ᵥ y

def Tight (y : E → ℝ) (A : Finset V) : Prop :=
  A.card % 2 = 1 ∧ cutRow G A ⬝ᵥ y = 1

def Compatible (A B : Finset V) : Prop := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

omit [DecidableEq V] in
lemma Compatible.symm {A B : Finset V} (h : Compatible A B) : Compatible B A :=
  h.elim (fun ha => Or.inr (Or.inl ha)) fun h' =>
    h'.elim Or.inl (fun hd => Or.inr (Or.inr hd.symm))

lemma compatible_uncross {A B D : Finset V} (hab : ¬ Compatible A B)
    (ha : Compatible A D) (hb : Compatible B D) :
    Compatible (A ∩ B) D ∧ Compatible (A ∪ B) D ∧
    Compatible (A \ B) D ∧ Compatible (B \ A) D := by
  simp only [Compatible, Finset.subset_iff, Finset.disjoint_left,
    Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at *
  grind

omit [Fintype E] in
lemma uncross_cut_le (A B : Finset V) (e : E) :
    cutRow G (A ∩ B) e + cutRow G (A ∪ B) e ≤ cutRow G A e + cutRow G B e ∧
    cutRow G (A \ B) e + cutRow G (B \ A) e ≤ cutRow G A e + cutRow G B e := by
  by_cases h₁ : G.left e ∈ A <;> by_cases h₂ : G.right e ∈ A <;>
    by_cases h₃ : G.left e ∈ B <;> by_cases h₄ : G.right e ∈ B <;>
    norm_num [cutRow, h₁, h₂, h₃, h₄]

lemma uncross_equality {y : E → ℝ} (hy : Fractional G y) {A B C D : Finset V}
    (ha : Tight G y A) (hb : Tight G y B) (hc : C.card % 2 = 1) (hd : D.card % 2 = 1)
    (hle : ∀ e, cutRow G C e + cutRow G D e ≤ cutRow G A e + cutRow G B e) :
    Tight G y C ∧ Tight G y D ∧
    ∀ v : E → ℝ, (∀ e, y e = 0 → v e = 0) →
      cutRow G C ⬝ᵥ v + cutRow G D ⬝ᵥ v = cutRow G A ⬝ᵥ v + cutRow G B ⬝ᵥ v := by
  let r := cutRow G A + cutRow G B - (cutRow G C + cutRow G D)
  have hr (e : E) : 0 ≤ r e := sub_nonneg.mpr (hle e)
  have hnn : 0 ≤ r ⬝ᵥ y := sum_nonneg fun e _ => mul_nonneg (hr e) (hy.1 e)
  have hc' := hy.2.2 C hc
  have hd' := hy.2.2 D hd
  have hle' := hnn
  simp only [r, sub_dotProduct, add_dotProduct, ha.2, hb.2] at hle'
  have hz : r ⬝ᵥ y = 0 := by
    simp only [r, sub_dotProduct, add_dotProduct, ha.2, hb.2]
    linarith
  refine ⟨⟨hc, by linarith⟩, ⟨hd, by linarith⟩, ?_⟩
  intro v hv
  have hrv : r ⬝ᵥ v = 0 := by
    refine sum_eq_zero fun e he => ?_
    have heq : r e * y e = 0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hr i) (hy.1 i))).mp hz e he
    exact mul_eq_zero.mpr ((mul_eq_zero.mp heq).imp_right (hv e))
  simp only [r, sub_dotProduct, add_dotProduct] at hrv
  exact (sub_eq_zero.mp hrv).symm

lemma uncross_tight {y : E → ℝ} (hy : Fractional G y) {A B : Finset V}
    (ha : Tight G y A) (hb : Tight G y B) (hab : ¬ Compatible A B) :
    ∃ C D : Finset V, Tight G y C ∧ Tight G y D ∧
      (∀ v : E → ℝ, (∀ e, y e = 0 → v e = 0) →
        cutRow G C ⬝ᵥ v + cutRow G D ⬝ᵥ v = cutRow G A ⬝ᵥ v + cutRow G B ⬝ᵥ v) ∧
      Compatible C B ∧ Compatible D B ∧
      (∀ T, Compatible A T → Compatible B T → Compatible C T ∧ Compatible D T) := by
  have hA := ha.1
  have hB := hb.1
  by_cases hi : (A ∩ B).card % 2 = 1
  · have hu : (A ∪ B).card % 2 = 1 := by
      have := card_union_add_card_inter A B
      omega
    obtain ⟨hc, hd, he⟩ := uncross_equality G hy ha hb hi hu
      (fun e => (uncross_cut_le G A B e).1)
    refine ⟨_, _, hc, hd, he, Or.inl inter_subset_right,
      Or.inr (Or.inl subset_union_right), ?_⟩
    intro T h1 h2
    have h := compatible_uncross hab h1 h2
    exact ⟨h.1, h.2.1⟩
  · have hl : (A \ B).card % 2 = 1 := by
      have := card_sdiff_add_card_inter A B
      omega
    have hr : (B \ A).card % 2 = 1 := by
      have h := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at h
      omega
    obtain ⟨hc, hd, he⟩ := uncross_equality G hy ha hb hl hr
      (fun e => (uncross_cut_le G A B e).2)
    refine ⟨_, _, hc, hd, he, Or.inr (Or.inr ?_), Or.inl sdiff_subset, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
    · intro T h1 h2
      exact (compatible_uncross hab h1 h2).2.2

end
end OAI.MatchingEntropy
