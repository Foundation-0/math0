import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Finite Shannon information

A distribution is a nonnegative weight on a finite sample space summing to one, and random variables
are functions on it. A joint distribution on `X × Y × E × Z` is the special case in which the random
variables are the coordinate projections. Logarithms are natural, and `Real.log 0 = 0` gives the
convention `0 * log 0 = 0`.
-/

namespace StiefelSaturation

open Finset Real

/-- A probability distribution on a finite type. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_eq_one : ∑ ω, prob ω = 1

variable {Ω α β γ δ : Type*} [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

namespace FinDist

variable (P : FinDist Ω)

/-- `P(X = a)`. -/
def law (X : Ω → α) (a : α) : ℝ := ∑ ω, if X ω = a then P.prob ω else 0

/-- Shannon entropy `H(X) = -∑ p(a) log p(a)`. -/
noncomputable def entropy (X : Ω → α) : ℝ := -∑ a, P.law X a * log (P.law X a)

/-- Conditional entropy `H(X | Y) = -∑ p(a, b) log (p(a, b) / p(b))`. -/
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ :=
  -∑ p : α × β, P.law (fun ω => (X ω, Y ω)) p * log (P.law (fun ω => (X ω, Y ω)) p / P.law Y p.2)

/-- Mutual information `I(X; Y) = H(X) - H(X | Y)`. -/
noncomputable def mutualInfo (X : Ω → α) (Y : Ω → β) : ℝ := P.entropy X - P.condEntropy X Y

/-- Conditional mutual information `I(X; Z | Y) = H(X | Y) - H(X | Y, Z)`. -/
noncomputable def condMutualInfo (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) : ℝ :=
  P.condEntropy X Y - P.condEntropy X fun ω => (Y ω, Z ω)

/-- Conditional independence of `A` and `B` given `C`, required on the support of `C`:
`p(a, b | c) = p(a | c) p(b | c)`. -/
def CondIndep (A : Ω → α) (B : Ω → β) (C : Ω → γ) : Prop :=
  ∀ a b c, P.law C c ≠ 0 →
    P.law (fun ω => (A ω, B ω, C ω)) (a, b, c) / P.law C c =
      P.law (fun ω => (A ω, C ω)) (a, c) / P.law C c *
        (P.law (fun ω => (B ω, C ω)) (b, c) / P.law C c)

omit [Fintype α] in
theorem law_nonneg (X : Ω → α) (a : α) : 0 ≤ P.law X a :=
  sum_nonneg fun ω _ => by split_ifs; exacts [P.nonneg ω, le_rfl]

omit [Fintype α] in
theorem prob_le_law (X : Ω → α) (ω : Ω) : P.prob ω ≤ P.law X (X ω) := by
  have h := single_le_sum (f := fun ω' => if X ω' = X ω then P.prob ω' else 0)
    (fun ω' _ => by split_ifs; exacts [P.nonneg ω', le_rfl]) (mem_univ ω)
  rwa [ite_eq_left rfl] at h

omit [Fintype α] [Fintype β] in
/-- Coarsening a random variable can only increase the probability of a value. -/
theorem law_le_comp (X : Ω → α) (g : α → β) (a : α) :
    P.law X a ≤ P.law (fun ω => g (X ω)) (g a) := by
  refine sum_le_sum fun ω _ => ?_
  by_cases h : X ω = a
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs
    exacts [P.nonneg ω, le_rfl]

/-- Expectations can be computed on the sample space or under the law. -/
theorem sum_law_mul (X : Ω → α) (f : α → ℝ) :
    ∑ a, P.law X a * f a = ∑ ω, P.prob ω * f (X ω) := by
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_law (X : Ω → α) : ∑ a, P.law X a = 1 := by
  have h := P.sum_law_mul X fun _ => 1
  simpa [P.sum_eq_one] using h

theorem law_le_one (X : Ω → α) (a : α) : P.law X a ≤ 1 := by
  rw [← P.sum_law X]
  exact single_le_sum (fun a _ => P.law_nonneg X a) (mem_univ a)

omit [Fintype β] in
/-- Marginalisation. -/
theorem sum_law_pair_left (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a, P.law (fun ω => (X ω, Y ω)) (a, b) = P.law Y b := by
  simp only [law, Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : Y ω = b <;> simp [h]

omit [Fintype α] in
theorem sum_law_pair_right (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b, P.law (fun ω => (X ω, Y ω)) (a, b) = P.law X a := by
  simp only [law, Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : X ω = a <;> simp [h]

omit [Fintype α] [Fintype β] in
theorem law_pair_le (X : Ω → α) (Y : Ω → β) (p : α × β) :
    P.law (fun ω => (X ω, Y ω)) p ≤ P.law Y p.2 :=
  P.law_le_comp (fun ω => (X ω, Y ω)) Prod.snd p

omit [Fintype β] [Fintype γ] in
/-- An injective relabelling does not change probabilities. -/
theorem law_comp (Y : Ω → β) {f : β → γ} (hf : Function.Injective f) (b : β) :
    P.law (fun ω => f (Y ω)) (f b) = P.law Y b := by
  simp only [law, hf.eq_iff]

theorem entropy_eq_sum (X : Ω → α) :
    P.entropy X = -∑ ω, P.prob ω * log (P.law X (X ω)) := by
  rw [entropy, P.sum_law_mul X fun a => log (P.law X a)]

theorem condEntropy_eq_sum (X : Ω → α) (Y : Ω → β) :
    P.condEntropy X Y =
      -∑ ω, P.prob ω * log (P.law (fun ω => (X ω, Y ω)) (X ω, Y ω) / P.law Y (Y ω)) := by
  rw [condEntropy, P.sum_law_mul (fun ω => (X ω, Y ω))
    fun p => log (P.law (fun ω => (X ω, Y ω)) p / P.law Y p.2)]

/-- The chain rule `H(X | Y) = H(X, Y) - H(Y)`. -/
theorem condEntropy_eq (X : Ω → α) (Y : Ω → β) :
    P.condEntropy X Y = P.entropy (fun ω => (X ω, Y ω)) - P.entropy Y := by
  rw [condEntropy_eq_sum, entropy_eq_sum, entropy_eq_sum, ← sub_eq_zero]
  have : ∀ ω, P.prob ω * log (P.law (fun ω => (X ω, Y ω)) (X ω, Y ω) / P.law Y (Y ω)) =
      P.prob ω * log (P.law (fun ω => (X ω, Y ω)) (X ω, Y ω)) -
        P.prob ω * log (P.law Y (Y ω)) := fun ω => by
    rcases (P.nonneg ω).eq_or_lt with h | h
    · simp [← h]
    · rw [log_div (h.trans_le (P.prob_le_law (fun ω => (X ω, Y ω)) ω)).ne'
        (h.trans_le (P.prob_le_law Y ω)).ne', mul_sub]
  rw [sum_congr rfl fun ω _ => this ω, sum_sub_distrib]
  ring

/-- `H(X | Y) = ∑ p(b) H(X | Y = b)`: the definition agrees with averaging the entropies of the
conditional distributions. -/
theorem condEntropy_eq_avg (X : Ω → α) (Y : Ω → β) :
    P.condEntropy X Y = ∑ b, P.law Y b *
      -∑ a, P.law (fun ω => (X ω, Y ω)) (a, b) / P.law Y b *
        log (P.law (fun ω => (X ω, Y ω)) (a, b) / P.law Y b) := by
  rw [condEntropy, Fintype.sum_prod_type_right, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_neg, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P.law Y b = 0
  · have h0 : P.law (fun ω => (X ω, Y ω)) (a, b) = 0 :=
      le_antisymm ((P.law_pair_le X Y (a, b)).trans h.le) (P.law_nonneg _ _)
    simp [h, h0]
  · field_simp

theorem entropy_comp (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    P.entropy (fun ω => f (X ω)) = P.entropy X := by
  simp only [entropy_eq_sum, P.law_comp X hf]

/-- Conditioning on an injective relabelling of `Y` is conditioning on `Y`. -/
theorem condEntropy_comp (X : Ω → α) (Y : Ω → β) {f : β → γ} (hf : Function.Injective f) :
    P.condEntropy X (fun ω => f (Y ω)) = P.condEntropy X Y := by
  rw [condEntropy_eq, condEntropy_eq, P.entropy_comp Y hf]
  congr 1
  exact P.entropy_comp (fun ω => (X ω, Y ω)) (f := Prod.map id f) (Function.injective_id.prodMap hf)

theorem condEntropy_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ P.condEntropy X Y := by
  rw [condEntropy, neg_nonneg]
  refine sum_nonpos fun p _ => mul_nonpos_of_nonneg_of_nonpos (P.law_nonneg _ _) ?_
  exact log_nonpos (div_nonneg (P.law_nonneg _ _) (P.law_nonneg _ _))
    (div_le_one_of_le₀ (P.law_pair_le X Y p) (P.law_nonneg _ _))

/-- If `X` is a function of `Y` then `H(X | Y) = 0`. -/
theorem condEntropy_eq_zero_of_comp (X : Ω → α) (Y : Ω → β) (g : β → α)
    (h : ∀ ω, X ω = g (Y ω)) : P.condEntropy X Y = 0 := by
  rw [condEntropy_eq, sub_eq_zero]
  have hinj : Function.Injective fun b => (g b, b) := fun _ _ hb => (Prod.mk.inj hb).2
  simpa only [h] using P.entropy_comp Y hinj

end FinDist

/-! ### Gibbs' inequality -/

theorem mul_log_div_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → p = 0) :
    p - q ≤ p * log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq
  · have hq : 0 < q := lt_of_le_of_ne hq fun h0 => hp.ne' (h h0.symm)
    have h1 := log_le_sub_one_of_pos (div_pos hq hp)
    rw [← inv_div, log_inv]
    have h2 : p * (q / p) = q := by field_simp
    nlinarith

theorem eq_of_mul_log_div_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → p = 0)
    (heq : p * log (p / q) = p - q) : p = q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa [eq_comm] using heq
  · have hq : 0 < q := lt_of_le_of_ne hq fun h0 => hp.ne' (h h0.symm)
    by_contra hne
    have h1 := log_lt_sub_one_of_pos (div_pos hq hp) fun h1 =>
      hne ((div_eq_one_iff_eq hp.ne').mp h1).symm
    rw [← inv_div, log_inv] at heq
    have h2 : p * (q / p) = q := by field_simp
    nlinarith

/-- **Gibbs' inequality** with its equality case, for weights of equal total mass. -/
theorem gibbs {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (hsum : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, p i * log (p i / q i) ∧ (∑ i, p i * log (p i / q i) = 0 ↔ p = q) := by
  have h0 : ∑ i, (p i - q i) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  have hterm : ∀ i ∈ univ, p i - q i ≤ p i * log (p i / q i) := fun i _ =>
    mul_log_div_ge (hp i) (hq i) (hac i)
  refine ⟨h0 ▸ sum_le_sum hterm, fun h => ?_, ?_⟩
  · funext i
    exact eq_of_mul_log_div_eq (hp i) (hq i) (hac i)
      (((sum_eq_sum_iff_of_le hterm).mp (h0.trans h.symm)) i (mem_univ i)).symm
  · rintro rfl
    refine sum_eq_zero fun i _ => ?_
    by_cases h : p i = 0 <;> simp [h]

end StiefelSaturation
