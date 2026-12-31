import StiefelSaturation.InfoBasic

/-!
# Conditional mutual information and the saturation identity
-/

namespace StiefelSaturation

open Finset Real

variable {Ω α β γ δ : Type*} [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

theorem pair_swap_injective {α β : Type*} : Function.Injective fun t : α × β => (t.2, t.1) :=
  fun _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1

namespace FinDist

variable (P : FinDist Ω)

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- Conditional independence without division: `p(a, b, c) p(c) = p(a, c) p(b, c)`. -/
theorem condIndep_iff_mul (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    P.CondIndep A B C ↔ ∀ a b c,
      P.law (fun ω => (A ω, B ω, C ω)) (a, b, c) * P.law C c =
        P.law (fun ω => (A ω, C ω)) (a, c) * P.law (fun ω => (B ω, C ω)) (b, c) := by
  refine forall₃_congr fun a b c => ?_
  by_cases h : P.law C c = 0
  · have h1 : P.law (fun ω => (A ω, C ω)) (a, c) = 0 :=
      le_antisymm ((P.law_pair_le A C (a, c)).trans h.le) (P.law_nonneg _ _)
    simp [h, h1]
  · simp only [ne_eq, h, not_false_eq_true, true_imp_iff]
    field_simp

/-- The product weight `p(a, c) p(b, c) / p(c)` that Gibbs' inequality compares with
`p(a, b, c)`. -/
noncomputable def condProd (A : Ω → α) (B : Ω → β) (C : Ω → γ) (t : α × β × γ) : ℝ :=
  P.law (fun ω => (A ω, C ω)) (t.1, t.2.2) * P.law (fun ω => (B ω, C ω)) (t.2.1, t.2.2) /
    P.law C t.2.2

theorem sum_condProd (A : Ω → α) (B : Ω → β) (C : Ω → γ) : ∑ t, P.condProd A B C t = 1 := by
  rw [← P.sum_law C, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun c _ => ?_
  simp only [condProd, ← sum_div, ← sum_mul, ← mul_sum]
  rw [P.sum_law_pair_left, P.sum_law_pair_left]
  exact mul_self_div_self _

/-- `I(A; B | C)` is the relative entropy of `p(a, b, c)` with respect to
`p(a, c) p(b, c) / p(c)`. -/
theorem condMutualInfo_eq_relEntropy (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    P.condMutualInfo A B C = ∑ t, P.law (fun ω => (A ω, B ω, C ω)) t *
      log (P.law (fun ω => (A ω, B ω, C ω)) t / P.condProd A B C t) := by
  rw [P.sum_law_mul (fun ω => (A ω, B ω, C ω))
    fun t => log (P.law (fun ω => (A ω, B ω, C ω)) t / P.condProd A B C t),
    condMutualInfo, condEntropy_eq_sum, condEntropy_eq_sum, sub_neg_eq_add, neg_add_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (P.nonneg ω).eq_or_lt with h | h
  · simp [← h]
  have e1 : P.law (fun ω => (A ω, C ω, B ω)) (A ω, C ω, B ω) =
      P.law (fun ω => (A ω, B ω, C ω)) (A ω, B ω, C ω) :=
    P.law_comp (fun ω => (A ω, B ω, C ω)) (f := fun t => (t.1, t.2.2, t.2.1))
      (fun x y hxy => by simp_all [Prod.ext_iff]) (A ω, B ω, C ω)
  have e2 : P.law (fun ω => (C ω, B ω)) (C ω, B ω) = P.law (fun ω => (B ω, C ω)) (B ω, C ω) :=
    P.law_comp (fun ω => (B ω, C ω)) (f := fun t => (t.2, t.1)) pair_swap_injective (B ω, C ω)
  have p1 := h.trans_le (P.prob_le_law (fun ω => (A ω, B ω, C ω)) ω)
  have p2 := h.trans_le (P.prob_le_law (fun ω => (B ω, C ω)) ω)
  have p3 := h.trans_le (P.prob_le_law (fun ω => (A ω, C ω)) ω)
  have p4 := h.trans_le (P.prob_le_law C ω)
  rw [e1, e2, ← mul_sub, ← log_div (by positivity) (by positivity)]
  congr 2
  simp only [condProd]
  field_simp

/-- **Conditional mutual information is nonnegative**, and vanishes exactly for conditional
independence on the support of the conditioning variable. -/
theorem condMutualInfo_nonneg_iff (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    0 ≤ P.condMutualInfo A B C ∧ (P.condMutualInfo A B C = 0 ↔ P.CondIndep A B C) := by
  have hq : ∀ t, 0 ≤ P.condProd A B C t := fun t =>
    div_nonneg (mul_nonneg (P.law_nonneg _ _) (P.law_nonneg _ _)) (P.law_nonneg _ _)
  have hac : ∀ t : α × β × γ, (P.law (fun ω => (A ω, C ω)) (t.1, t.2.2) = 0 ∨
      P.law (fun ω => (B ω, C ω)) t.2 = 0 ∨ P.law C t.2.2 = 0) →
      P.law (fun ω => (A ω, B ω, C ω)) t = 0 := by
    rintro t (h | h | h) <;> refine le_antisymm (le_trans ?_ h.le) (P.law_nonneg _ _)
    · exact P.law_le_comp (fun ω => (A ω, B ω, C ω)) (fun t => (t.1, t.2.2)) t
    · exact P.law_le_comp (fun ω => (A ω, B ω, C ω)) Prod.snd t
    · exact P.law_le_comp (fun ω => (A ω, B ω, C ω)) (fun t => t.2.2) t
  obtain ⟨h1, h2⟩ := gibbs (P.law_nonneg fun ω => (A ω, B ω, C ω)) hq
    (fun t ht => hac t (by simpa [condProd, or_assoc] using ht))
    (by rw [P.sum_law, P.sum_condProd])
  rw [P.condMutualInfo_eq_relEntropy]
  refine ⟨h1, h2.trans ?_⟩
  rw [P.condIndep_iff_mul, funext_iff]
  constructor
  · intro h a b c
    rw [h (a, b, c)]
    by_cases hc : P.law C c = 0
    · have := le_antisymm ((P.law_pair_le A C (a, c)).trans hc.le) (P.law_nonneg _ _)
      simp [hc, this]
    · simp only [condProd]
      field_simp
  · rintro h ⟨a, b, c⟩
    by_cases hc : P.law C c = 0
    · rw [hac (a, b, c) (Or.inr (Or.inr hc))]
      simp [condProd, hc]
    · rw [condProd, eq_div_iff hc]
      exact h a b c

theorem condMutualInfo_nonneg (A : Ω → α) (B : Ω → β) (C : Ω → γ) : 0 ≤ P.condMutualInfo A B C :=
  (P.condMutualInfo_nonneg_iff A B C).1

/-- Conditional mutual information is symmetric. -/
theorem condMutualInfo_symm (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    P.condMutualInfo A B C = P.condMutualInfo B A C := by
  have e1 : P.entropy (fun ω => (B ω, C ω, A ω)) = P.entropy (fun ω => (A ω, C ω, B ω)) :=
    P.entropy_comp (fun ω => (A ω, C ω, B ω)) (f := fun t => (t.2.2, t.2.1, t.1))
      (fun x y hxy => by simp_all [Prod.ext_iff])
  have e2 : P.entropy (fun ω => (C ω, B ω)) = P.entropy (fun ω => (B ω, C ω)) :=
    P.entropy_comp (fun ω => (B ω, C ω)) (f := fun t => (t.2, t.1)) pair_swap_injective
  have e3 : P.entropy (fun ω => (C ω, A ω)) = P.entropy (fun ω => (A ω, C ω)) :=
    P.entropy_comp (fun ω => (A ω, C ω)) (f := fun t => (t.2, t.1)) pair_swap_injective
  simp only [condMutualInfo, condEntropy_eq, e1, e2, e3]
  ring

/-- `H(X | Y) ≤ log |𝓧|`. The alphabet is automatically nonempty. -/
theorem condEntropy_le_log_card (X : Ω → α) (Y : Ω → β) :
    P.condEntropy X Y ≤ log (Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := P.sum_law X
    simp at h1
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ p : α × β, P.law Y p.2 / Fintype.card α = 1 := by
    rw [Fintype.sum_prod_type_right]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← P.sum_law Y]
    exact sum_congr rfl fun b _ => by field_simp
  have h := (gibbs (P.law_nonneg fun ω => (X ω, Y ω))
    (fun p : α × β => div_nonneg (P.law_nonneg Y p.2) hc.le)
    (fun p hp => le_antisymm ((P.law_pair_le X Y p).trans
      ((div_eq_zero_iff.mp hp).resolve_right hc.ne').le) (P.law_nonneg _ _))
    (by rw [hsum, P.sum_law])).1
  have h2 : ∑ p : α × β, P.law (fun ω => (X ω, Y ω)) p *
      log (P.law (fun ω => (X ω, Y ω)) p / (P.law Y p.2 / Fintype.card α)) =
      log (Fintype.card α) - P.condEntropy X Y := by
    rw [condEntropy, sub_neg_eq_add, ← one_mul (log _), ← P.sum_law fun ω => (X ω, Y ω), sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases (P.law_nonneg (fun ω => (X ω, Y ω)) p).eq_or_lt with h | h
    · simp [← h]
    · have h3 := h.trans_le (P.law_pair_le X Y p)
      rw [← mul_add, ← log_mul hc.ne' (by positivity)]
      congr 2
      field_simp
  rw [h2] at h
  linarith

/-- **Cardinality budget**: `I(X; E | Y) ≤ log |𝓔|`. -/
theorem condMutualInfo_le_log_card (X : Ω → α) (E : Ω → γ) (Y : Ω → β) :
    P.condMutualInfo X E Y ≤ log (Fintype.card γ) := by
  rw [P.condMutualInfo_symm, condMutualInfo]
  linarith [P.condEntropy_le_log_card E Y, P.condEntropy_nonneg E fun ω => (Y ω, X ω)]

/-- **The four-variable identity**
`I(X; E | Y) - (I(X; Z) - I(X; Y)) = I(X; (Y, E) | Z) - I(X; Z | (Y, E))`. -/
theorem info_chain_identity (X : Ω → α) (Y : Ω → β) (E : Ω → γ) (Z : Ω → δ) :
    P.condMutualInfo X E Y - (P.mutualInfo X Z - P.mutualInfo X Y) =
      P.condMutualInfo X (fun ω => (Y ω, E ω)) Z -
        P.condMutualInfo X Z (fun ω => (Y ω, E ω)) := by
  have h : P.condEntropy X (fun ω => (Z ω, Y ω, E ω)) =
      P.condEntropy X (fun ω => ((Y ω, E ω), Z ω)) :=
    P.condEntropy_comp X (fun ω => ((Y ω, E ω), Z ω)) (f := fun t => (t.2, t.1)) pair_swap_injective
  simp only [condMutualInfo, mutualInfo, h]
  ring

/-- **Saturation theorem.** For every finite joint distribution of `(X, Y, E, Z)`:
1. the chain identity holds;
2. if `X → (Y, E) → Z` is Markov, then `I(X; Z) - I(X; Y) ≤ I(X; E | Y)`, the gap is exactly
   `I(X; (Y, E) | Z) ≥ 0`, and equality holds iff `X → Z → (Y, E)` is Markov;
3. `I(X; E | Y) ≤ log |𝓔|`.
Markov chains are stated as conditional independence on the support of the middle variable. -/
theorem info_side_budget_saturation (X : Ω → α) (Y : Ω → β) (E : Ω → γ) (Z : Ω → δ) :
    (P.condMutualInfo X E Y - (P.mutualInfo X Z - P.mutualInfo X Y) =
      P.condMutualInfo X (fun ω => (Y ω, E ω)) Z -
        P.condMutualInfo X Z (fun ω => (Y ω, E ω))) ∧
    (P.condMutualInfo X Z (fun ω => (Y ω, E ω)) = 0 ↔
      P.CondIndep X Z fun ω => (Y ω, E ω)) ∧
    (P.CondIndep X Z (fun ω => (Y ω, E ω)) →
      P.mutualInfo X Z - P.mutualInfo X Y ≤ P.condMutualInfo X E Y ∧
      P.condMutualInfo X E Y - (P.mutualInfo X Z - P.mutualInfo X Y) =
        P.condMutualInfo X (fun ω => (Y ω, E ω)) Z ∧
      0 ≤ P.condMutualInfo X (fun ω => (Y ω, E ω)) Z ∧
      (P.mutualInfo X Z - P.mutualInfo X Y = P.condMutualInfo X E Y ↔
        P.CondIndep X (fun ω => (Y ω, E ω)) Z)) ∧
    P.condMutualInfo X E Y ≤ log (Fintype.card γ) := by
  have hid := P.info_chain_identity X Y E Z
  have hM := (P.condMutualInfo_nonneg_iff X Z fun ω => (Y ω, E ω)).2
  obtain ⟨h0, hS⟩ := P.condMutualInfo_nonneg_iff X (fun ω => (Y ω, E ω)) Z
  refine ⟨hid, hM, fun hmarkov => ?_, P.condMutualInfo_le_log_card X E Y⟩
  rw [hM.mpr hmarkov, sub_zero] at hid
  refine ⟨by linarith, hid, h0, ?_⟩
  rw [← hS]
  constructor <;> intro h <;> linarith

/-- Observing a function of what is already known gives no information. -/
theorem condMutualInfo_eq_zero_of_comp (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    P.condMutualInfo X (fun ω => g (Y ω)) Y = 0 := by
  have hinj : Function.Injective fun b => (b, g b) := fun _ _ hb => (Prod.mk.inj hb).1
  rw [condMutualInfo, P.condEntropy_comp X Y hinj, sub_self]

/-- Mutual information is unchanged by an injective relabelling of the observation. -/
theorem mutualInfo_comp (X : Ω → α) (Y : Ω → β) {f : β → γ} (hf : Function.Injective f) :
    P.mutualInfo X (fun ω => f (Y ω)) = P.mutualInfo X Y := by
  rw [mutualInfo, mutualInfo, P.condEntropy_comp X Y hf]

end FinDist

end StiefelSaturation
