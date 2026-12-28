import LubellRigidity.Ramsey
/-!
# Consequences, neighbouring statements, and false variants
-/

namespace LubellRigidity

open Frac

variable {n : Nat}

/-- Avoiding the forbidden triple means that incomparability is transitive, so the family is a weak
order: a stack of antichains. -/
theorem noTriple_iff_weak_order {F : List (Sub n)} : NoTriple F ↔
    ∀ A, A ∈ F → ∀ B, B ∈ F → ∀ C, C ∈ F → ¬ Comp A B → ¬ Comp B C → A = C ∨ ¬ Comp A C := by
  constructor
  · intro h A hA B hB C hC h₁ h₂
    by_cases e : A = C
    · exact Or.inl e
    · refine Or.inr ?_
      rintro (k | k)
      · exact (h A hA C hC B hB (k.lt_of_ne e)).elim h₁ fun k => h₂ k.symm
      · exact (h C hC A hA B hB (k.lt_of_ne (Ne.symm e))).elim (fun k => h₂ k.symm) h₁
  · intro h A hA B hB C hC hAB
    by_cases h₁ : Comp A C
    · exact Or.inl h₁
    · by_cases h₂ : Comp B C
      · exact Or.inr h₂
      · exact ((h A hA C hC B hB h₁ fun k => h₂ k.symm).elim hAB.ne fun k => k (Or.inl hAB.1)).elim

/-! ## The weaker bound of the source paper -/

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    show choose n 0 + choose n 1 = n + 1
    rw [choose_one n, Nat.add_comm]
    cases n <;> rfl

theorem add_two_le_choose_two : ∀ m, m + 4 + 2 ≤ choose (m + 4) 2
  | 0 => by decide
  | m + 1 => by
    show m + 1 + 4 + 2 ≤ choose (m + 4) 1 + choose (m + 4) 2
    rw [choose_one]
    lin [add_two_le_choose_two m]

/-- Theorem 1.7 of arXiv:2612.37543 follows: `λ(F) ≤ 1 + 1/(n+2)` for `n ≥ 4`. -/
theorem weak_lubell (hn : 4 ≤ n) {F : List (Sub n)} (hF : F.Nodup) (hL : Legal F) :
    lubell F ≤ 1 + inv (n + 2) := by
  have h := (strong_lubell n hn).2 F hF hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, (Nat.sub_add_cancel hn).symm⟩
  have hc := add_two_le_choose_two m
  have hpos : 0 < choose (m + 4) 2 := Nat.lt_of_lt_of_le (Nat.succ_pos _) hc
  have hx : (1 : Frac) + inv (choose (m + 4) 2) ≤ 1 + inv (m + 4 + 2) := by
    show (1 * choose (m + 4) 2 + 1 * 1) * (1 * (m + 4 + 2)) ≤
      (1 * (m + 4 + 2) + 1 * 1) * (1 * choose (m + 4) 2)
    rw [Nat.one_mul, Nat.one_mul, Nat.one_mul, Nat.succ_mul, Nat.succ_mul (m + 4 + 2),
      Nat.mul_comm (choose (m + 4) 2)]
    exact Nat.add_le_add_left hc _
  have hL' := rep_max hn
  have hy : Rep ((m + 4 + 2) * fact (m + 4)) (1 + inv (m + 4 + 2))
      ((m + 4 + 2) * fact (m + 4) + fact (m + 4)) :=
    (rep_one _).add (rep_inv (Nat.mul_pos (Nat.succ_pos _) (fact_pos _)) rfl)
  -- transitivity of the order on fractions with positive denominators
  have t : ∀ {x y z : Frac}, 0 < x.den → 0 < y.den → 0 < z.den → x ≤ y → y ≤ z → x ≤ z := by
    intro x y z hx hy hz h1 h2
    refine Nat.le_of_mul_le_mul_right ?_ hy
    calc x.num * z.den * y.den = x.num * y.den * z.den := Nat.mul_right_comm _ _ _
      _ ≤ y.num * x.den * z.den := Nat.mul_le_mul_right _ h1
      _ = y.num * z.den * x.den := Nat.mul_right_comm _ _ _
      _ ≤ z.num * y.den * x.den := Nat.mul_le_mul_right _ h2
      _ = z.num * x.den * y.den := Nat.mul_right_comm _ _ _
  exact t (lubell_rep F).1 hL'.1 hy.1 h hx

/-! ## Allowing the empty set and the full set -/

theorem cons_noTriple {F : List (Sub n)} {Z : Sub n} (h : NoTriple F) (hZ : ∀ X : Sub n, Comp Z X) :
    NoTriple (Z :: F) := by
  intro A hA B hB C hC hAB
  rcases List.mem_cons.1 hA with rfl | hA
  · exact Or.inl (hZ C)
  rcases List.mem_cons.1 hB with rfl | hB
  · exact Or.inr (hZ C)
  rcases List.mem_cons.1 hC with rfl | hC
  · exact Or.inl (hZ A).symm
  · exact h A hA B hB C hC hAB

/-- Without the condition on the empty and full sets the sharp value is `3 + 1/C(n,2)`. -/
theorem whole_lattice (hn : 4 ≤ n) :
    (∃ F : List (Sub n), F.Nodup ∧ NoTriple F ∧ lubell F ≈ 3 + inv (choose n 2)) ∧
    ∀ F : List (Sub n), F.Nodup → NoTriple F → lubell F ≤ 3 + inv (choose n 2) := by
  have hrep : Rep (fact n) (3 + inv (choose n 2)) (3 * fact n + excess n) :=
    (rep_nat _ 3).add (rep_choose (Nat.le_trans (by decide) hn))
  have h3 : 3 * fact n = fact n + (fact n + fact n) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.succ_mul, Nat.two_mul, Nat.add_assoc]
  constructor
  · have hc := card_initial (n := n) 2 (Nat.le_trans (by decide) hn)
    have h1 : 2 ≤ card (initial n 2) := Nat.le_of_eq hc.symm
    have h2 : card (initial n 2) + 2 ≤ n := by rw [hc]; exact hn
    have hg := famM_good h1 h2
    have hf : full n ∉ famM (initial n 2) := hg.legal.2.1
    have he : empty n ∉ full n :: famM (initial n 2) := fun h =>
      (List.mem_cons.1 h).elim (fun e => full_ne_empty (Nat.le_trans (by decide) hn) e.symm)
        hg.legal.1
    refine ⟨empty n :: full n :: famM (initial n 2),
      List.nodup_cons.2 ⟨he, List.nodup_cons.2 ⟨hf, hg.nodup⟩⟩,
      cons_noTriple (cons_noTriple hg.tri fun X => Or.inr (le_full X)) fun X => Or.inl (empty_le X), ?_⟩
    rw [rep_equiv (fact_pos n) (lubell_rep _) hrep]
    show wt (empty n) + (wt (full n) + tot wt (famM (initial n 2))) = _
    rw [wt_empty, wt_full, tot_famM (Nat.le_of_succ_le h1), wt_of_pair (Or.inl hc), h3]
    lin []
  · intro F hF hT
    rw [rep_le (fact_pos n) (lubell_rep F) hrep, h3]
    have hone : ∀ (G : List (Sub n)) (Z : Sub n), G.Nodup →
        tot wt G ≤ wt Z + tot wt (G.filter fun X => !decide (X = Z)) := by
      intro G Z hG
      by_cases h : Z ∈ G
      · exact Nat.le_of_eq (tot_remove wt hG h)
      · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_left _ _)
        rw [tot_filter]
        refine tot_congr fun X hX => ?_
        rw [decide_eq_false fun e : X = Z => h (e ▸ hX)]; exact (Nat.one_mul _).symm
    have h1 := hone F (empty n) hF
    have h2 := hone _ (full n) (List.Pairwise.filter (fun X => !decide (X = empty n)) hF)
    rw [wt_empty] at h1
    rw [wt_full] at h2
    have hsub : ∀ {X}, X ∈ (F.filter fun X => !decide (X = empty n)).filter
        (fun X => !decide (X = full n)) → X ∈ F ∧ X ≠ empty n ∧ X ≠ full n := fun hX =>
      ⟨(mem_remove.1 (mem_remove.1 hX).1).1, (mem_remove.1 (mem_remove.1 hX).1).2, (mem_remove.1 hX).2⟩
    have h4 := tot_le_max (F := (F.filter fun X => !decide (X = empty n)).filter
        (fun X => !decide (X = full n)))
      ⟨List.Pairwise.filter _ (List.Pairwise.filter _ hF),
        fun X hX => ne_empty_iff.1 (hsub hX).2.1, fun X hX => ne_full_iff.1 (hsub hX).2.2,
        fun A hA B hB C hC => hT A (hsub hA).1 B (hsub hB).1 C (hsub hC).1⟩
    lin [h1, h2, h4]

/-! ## False variants -/

/-- The constant cannot be lowered: `1 + 1/(C(n,2)+1)` is not an upper bound. -/
theorem not_tighter (hn : 4 ≤ n) :
    ¬ ∀ F : List (Sub n), F.Nodup → Legal F → lubell F ≤ 1 + inv (choose n 2 + 1) := by
  intro h
  obtain ⟨F, hF, hL, he⟩ := (strong_lubell n hn).1
  have h1 := h F hF hL
  have hr := lubell_rep F
  have e : tot wt F = fact n + excess n := (rep_equiv (fact_pos n) hr (rep_max hn)).1 he
  have hC : choose n 2 * excess n = fact n := by
    have := choose_mul_fact _ 2 (n - 2) rfl
    rwa [Nat.add_sub_of_le (Nat.le_trans (by decide) hn)] at this
  -- scale by `C + 1`
  have hr' : Rep ((choose n 2 + 1) * fact n) (lubell F) ((choose n 2 + 1) * tot wt F) :=
    ⟨hr.1, by rw [Nat.mul_left_comm, hr.2, Nat.mul_assoc]⟩
  have hy : Rep ((choose n 2 + 1) * fact n) (1 + inv (choose n 2 + 1))
      ((choose n 2 + 1) * fact n + fact n) :=
    (rep_one _).add (rep_inv (Nat.mul_pos (Nat.succ_pos _) (fact_pos _)) rfl)
  have h2 := (rep_le (Nat.mul_pos (Nat.succ_pos _) (fact_pos n)) hr' hy).1 h1
  rw [e, Nat.mul_add] at h2
  have h3 := Nat.le_of_add_le_add_left h2
  rw [Nat.succ_mul, hC] at h3
  exact absurd h3 (Nat.not_le.2 (Nat.lt_add_of_pos_right (excess_pos n)))

/-- The formula fails at `n = 3`: no legal family there has weight `1 + 1/C(3,2)`. -/
theorem not_attained_at_three :
    ¬ ∃ F : List (Sub 3), F.Nodup ∧ Legal F ∧ lubell F ≈ 1 + inv (choose 3 2) := by
  rintro ⟨F, hF, hL, he⟩
  have h := lubell_le_one_of_le_three (Nat.le_refl 3) hF hL
  have hr := lubell_rep F
  have h1 := (rep_le (fact_pos 3) hr (rep_one _)).1 h
  have h2 := (rep_equiv (fact_pos 3) hr ((rep_one _).add (rep_choose (n := 3) (k := 2) (by decide)))).1 he
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- Without the condition on triples the bound fails: all nonempty proper sets have weight `n - 1`. -/
theorem triple_condition_needed (hn : 4 ≤ n) :
    ∃ F : List (Sub n), F.Nodup ∧ empty n ∉ F ∧ full n ∉ F ∧ 1 + inv (choose n 2) < lubell F := by
  refine ⟨properSubs n, nodup_properSubs, fun h => (mem_properSubs.1 h).1 rfl,
    fun h => (mem_properSubs.1 h).2 rfl, ?_⟩
  rw [rep_lt (fact_pos n) (rep_max hn) (lubell_rep _)]
  have h := tot_properSubs (n := n) (Nat.le_trans (by decide) hn)
  have h1 : 5 * fact n ≤ fact (n + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
  have h2 : excess n ≤ unit n := excess_le_unit (Nat.le_of_succ_le hn)
  have h3 : unit n ≤ fact n := by
    rw [fact_eq_unit (Nat.le_trans (by decide) hn)]
    exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) hn)
  rw [show 5 * fact n = fact n + (fact n + (fact n + (fact n + fact n))) by
    rw [show (5 : Nat) = 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]] at h1
  lin [Nat.le_of_eq h.symm, h1, h2, h3, fact_pos n]

/-- The threshold in the rigidity theorem is exact: for `n ≥ 2` the layer of singletons is legal, has
weight one, and is not a family `F_M`. -/
theorem threshold_exact (hn : 2 ≤ n) :
    ∃ F : List (Sub n), F.Nodup ∧ Legal F ∧ lubell F ≈ 1 ∧
      ¬ ∃ M : Sub n, 2 ≤ card M ∧ card M + 2 ≤ n ∧ Same F (famM M) := by
  have hmem : ∀ {X : Sub n}, X ∈ (List.finRange n).map single → ∃ x, X = single x := fun h => by
    obtain ⟨x, _, e⟩ := List.mem_map.1 h; exact ⟨x, e.symm⟩
  have hg : Good ((List.finRange n).map (single (n := n))) := by
    refine ⟨List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (single_inj e)) (List.nodup_finRange n)),
      fun X hX => ?_, fun X hX => ?_, fun A hA B hB C _ hAB => ?_⟩
    · obtain ⟨x, rfl⟩ := hmem hX; exact Nat.le_of_eq (card_single x).symm
    · obtain ⟨x, rfl⟩ := hmem hX
      exact Nat.le_of_succ_le_succ (Nat.le_trans hn (Nat.le_of_eq (card_cosingle x).symm))
    · obtain ⟨a, rfl⟩ := hmem hA
      obtain ⟨b, rfl⟩ := hmem hB
      have := hAB.card_lt
      rw [card_single, card_single] at this
      exact absurd this (Nat.lt_irrefl 1)
  refine ⟨(List.finRange n).map single, hg.nodup, hg.legal, ?_, ?_⟩
  · rw [rep_equiv (fact_pos n) (lubell_rep _) (rep_one _), tot_map,
      tot_congr fun x _ => wt_single x, tot_const, List.length_finRange]
    exact (fact_eq_unit (Nat.le_of_succ_le hn)).symm
  · rintro ⟨M, h1, _, h⟩
    obtain ⟨x, rfl⟩ := hmem ((h M).2 (mem_famM.2 (Or.inl rfl)))
    rw [card_single] at h1; exact absurd h1 (by decide)

/-! ## Concrete checks -/

/-- A set given by the list of its elements. -/
def ofList (n : Nat) (l : List Nat) : Sub n := fun i => l.contains i.1

/-- The family `{0}, {0,1}, {2}` on four points is not legal. -/
theorem example_not_legal : ¬ Legal [ofList 4 [0], ofList 4 [0, 1], ofList 4 [2]] := fun h =>
  h.2.2 ⟨ofList 4 [0], by decide, ofList 4 [0, 1], by decide, ofList 4 [2], by decide, by decide⟩

/-- The extremal family on four points, listed. Its weight is `7/6`. -/
theorem example_extremal :
    Same (famM (ofList 4 [0, 1]))
      [ofList 4 [0], ofList 4 [1], ofList 4 [0, 1], ofList 4 [0, 1, 2], ofList 4 [0, 1, 3]] ∧
    lubell (famM (ofList 4 [0, 1])) ≈ ⟨7, 6⟩ := by
  refine ⟨fun X => ?_, by decide⟩
  rw [show famM (ofList 4 [0, 1]) = [ofList 4 [0], ofList 4 [1], ofList 4 [0, 1], ofList 4 [0, 1, 3],
    ofList 4 [0, 1, 2]] by decide]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

end LubellRigidity
