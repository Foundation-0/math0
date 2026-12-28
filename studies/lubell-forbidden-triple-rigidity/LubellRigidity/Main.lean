import LubellRigidity.Rigidity
/-!
# The sharp Lubell bound, its equality cases, and all values above one

Lubell weights are exact fractions of natural numbers, compared by cross-multiplication. (The
rational numbers of the Lean core library depend on `Classical.choice`.)
-/

namespace LubellRigidity

/-! ## Exact fractions -/

/-- The fraction `num / den`. -/
structure Frac where
  num : Nat
  den : Nat

namespace Frac

instance : Add Frac := ⟨fun x y => ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩⟩
instance : LE Frac := ⟨fun x y => x.num * y.den ≤ y.num * x.den⟩
instance : LT Frac := ⟨fun x y => x.num * y.den < y.num * x.den⟩
/-- Equality of values. -/
instance : HasEquiv Frac := ⟨fun x y => x.num * y.den = y.num * x.den⟩
instance (k : Nat) : OfNat Frac k := ⟨⟨k, 1⟩⟩

/-- The unit fraction `1 / c`. -/
def inv (c : Nat) : Frac := ⟨1, c⟩

/-- `x = W / L` with positive denominator. -/
def Rep (L : Nat) (x : Frac) (W : Nat) : Prop := 0 < x.den ∧ x.num * L = W * x.den

theorem Rep.add {L : Nat} {x y : Frac} {V W : Nat} (hx : Rep L x V) (hy : Rep L y W) :
    Rep L (x + y) (V + W) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  show (x.num * y.den + y.num * x.den) * L = (V + W) * (x.den * y.den)
  have h1 : x.num * y.den * L = V * (x.den * y.den) := by
    rw [Nat.mul_right_comm, hx.2, Nat.mul_assoc]
  have h2 : y.num * x.den * L = W * (x.den * y.den) := by
    rw [Nat.mul_right_comm, hy.2, Nat.mul_assoc, Nat.mul_comm y.den]
  rw [Nat.add_mul, Nat.add_mul, h1, h2]

theorem rep_nat (L k : Nat) : Rep L (OfNat.ofNat k) (k * L) :=
  ⟨Nat.one_pos, (Nat.mul_one _).symm⟩

theorem rep_one (L : Nat) : Rep L 1 L := ⟨Nat.one_pos, Nat.mul_comm 1 L⟩

theorem rep_inv {L c w : Nat} (hL : 0 < L) (h : c * w = L) : Rep L (inv c) w := by
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, ?_⟩
  · have e' : c = 0 := e
    rw [e', Nat.zero_mul] at h
    rw [← h] at hL; exact absurd hL (Nat.lt_irrefl 0)
  · show 1 * L = w * c
    rw [Nat.one_mul, ← h, Nat.mul_comm]

section Cmp
variable {L : Nat} {x y : Frac} {V W : Nat}

theorem rep_cross (hx : Rep L x V) (hy : Rep L y W) :
    x.num * y.den * L = V * (x.den * y.den) ∧ y.num * x.den * L = W * (x.den * y.den) := by
  constructor
  · rw [Nat.mul_right_comm, hx.2, Nat.mul_assoc]
  · rw [Nat.mul_right_comm, hy.2, Nat.mul_assoc, Nat.mul_comm y.den]

theorem rep_le (hL : 0 < L) (hx : Rep L x V) (hy : Rep L y W) : x ≤ y ↔ V ≤ W := by
  obtain ⟨h1, h2⟩ := rep_cross hx hy
  have hd := Nat.mul_pos hx.1 hy.1
  constructor
  · intro h
    refine Nat.le_of_mul_le_mul_right ?_ hd
    rw [← h1, ← h2]; exact Nat.mul_le_mul_right L h
  · intro h
    refine Nat.le_of_mul_le_mul_right ?_ hL
    rw [h1, h2]; exact Nat.mul_le_mul_right _ h

theorem rep_lt (hL : 0 < L) (hx : Rep L x V) (hy : Rep L y W) : x < y ↔ V < W := by
  have := rep_le hL hy hx
  constructor
  · intro h; exact Nat.lt_of_not_le fun k => Nat.not_le.2 h (this.2 k)
  · intro h; exact Nat.lt_of_not_le fun k => Nat.not_le.2 h (this.1 k)

theorem rep_equiv (hL : 0 < L) (hx : Rep L x V) (hy : Rep L y W) : x ≈ y ↔ V = W := by
  have h1 := rep_le hL hx hy
  have h2 := rep_le hL hy hx
  constructor
  · intro h; exact Nat.le_antisymm (h1.1 (Nat.le_of_eq h)) (h2.1 (Nat.le_of_eq h.symm))
  · intro h; exact Nat.le_antisymm (h1.2 (Nat.le_of_eq h)) (h2.2 (Nat.le_of_eq h.symm))

end Cmp

end Frac

open Frac

variable {n : Nat}

/-- The Lubell weight `∑_{X ∈ F} 1 / C(n, |X|)`. -/
def lubell : List (Sub n) → Frac
  | [] => 0
  | X :: F => inv (choose n (card X)) + lubell F

theorem lubell_rep : ∀ F : List (Sub n), Rep (fact n) (lubell F) (tot wt F)
  | [] => ⟨Nat.one_pos, by show 0 * fact n = 0 * 1; rw [Nat.zero_mul]⟩
  | X :: F => (rep_inv (fact_pos n) (wt_mul_choose X)).add (lubell_rep F)

/-- `F` and `G` have the same members. -/
def Same (F G : List (Sub n)) : Prop := ∀ X, X ∈ F ↔ X ∈ G

/-! ## The families `F_M` -/

/-- The first `k` points. -/
def initial (n k : Nat) : Sub n := fun i => decide (i.1 < k)

theorem card_initial : ∀ k, k ≤ n → card (initial n k) = k
  | 0, _ => card_empty
  | k + 1, h => by
    have hk : initial n (k + 1) ⟨k, h⟩ = true := decide_eq_true (Nat.lt_succ_self k)
    rw [card_erase hk]
    have : diff (initial n (k + 1)) (single ⟨k, h⟩) = initial n k := funext fun i => by
      refine Bool.eq_iff_iff.2 (mem_diff.trans ⟨fun h1 => ?_, fun h1 => ?_⟩)
      · have h2 : i.1 < k + 1 := of_decide_eq_true h1.1
        have h3 : i ≠ ⟨k, h⟩ := of_decide_eq_false h1.2
        exact decide_eq_true (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) fun e => h3 (Fin.ext e))
      · have h2 : i.1 < k := of_decide_eq_true h1
        exact ⟨decide_eq_true (Nat.lt_succ_of_lt h2),
          decide_eq_false fun e => Nat.lt_irrefl k (by rw [e] at h2; exact h2)⟩
    rw [this, card_initial k (Nat.le_of_succ_le h)]

theorem card_cosingle (x : Fin n) : card (cosingle x) + 1 = n := by
  have := card_compl (single x)
  rwa [card_single, Nat.add_comm] at this

theorem wt_single (x : Fin n) : wt (single x) = unit n := by
  have : card (compl (single x)) = n - 1 := eq_sub (card_cosingle x)
  unfold wt unit
  rw [card_single, this]; exact Nat.one_mul _

theorem wt_cosingle (x : Fin n) : wt (cosingle x) = unit n := (wt_compl _).trans (wt_single x)

theorem card_filter (M : Sub n) : ((List.finRange n).filter M).length = card M :=
  (List.countP_eq_length_filter).symm

theorem tot_famM {M : Sub n} (h : 1 ≤ card M) : tot wt (famM M) = fact n + wt M := by
  have hn : 1 ≤ n := Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (card_compl M)))
  have h1 : tot wt (((List.finRange n).filter M).map single) = card M * unit n := by
    rw [tot_map, tot_congr fun x _ => wt_single x, tot_const, card_filter]
  have h2 : tot wt (((List.finRange n).filter (compl M)).map cosingle) = card (compl M) * unit n := by
    rw [tot_map, tot_congr fun x _ => wt_cosingle x, tot_const, card_filter]
  unfold famM
  rw [tot_append]
  show tot wt _ + (wt M + tot wt _) = _
  rw [h1, h2, fact_eq_unit hn, show n * unit n = (card M + card (compl M)) * unit n from
    congrArg (· * unit n) (card_compl M).symm, Nat.add_mul]
  lin []

theorem single_inj {x y : Fin n} (h : single x = single y) : x = y :=
  eq_of_single (by rw [← h]; exact single_self x)

theorem famM_good {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) : Good (famM M) := by
  have hpos : ∀ X, X ∈ famM M → 1 ≤ card X ∧ 1 ≤ card (compl X) := by
    intro X hX
    have hc := card_compl M
    rcases mem_famM.1 hX with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
    · exact ⟨Nat.le_of_succ_le h1, Nat.le_of_add_le_add_left (a := card X)
        (Nat.le_trans (Nat.le_of_succ_le h2) (Nat.le_of_eq hc.symm))⟩
    · refine ⟨Nat.le_of_eq (card_single x).symm, ?_⟩
      have := card_cosingle x
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_trans h1 (Nat.le_of_succ_le (Nat.le_of_succ_le h2)))
        (Nat.le_of_eq this.symm))
    · refine ⟨?_, Nat.le_of_eq ?_⟩
      · have := card_cosingle x
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_trans h1 (Nat.le_of_succ_le (Nat.le_of_succ_le h2)))
          (Nat.le_of_eq this.symm))
      · unfold cosingle; rw [compl_compl, card_single]
  refine ⟨?_, fun X hX => (hpos X hX).1, fun X hX => (hpos X hX).2, ?_⟩
  · have hnd := List.nodup_finRange n
    refine List.nodup_append.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩, ?_⟩
    · exact List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (single_inj e)) (List.Pairwise.filter _ hnd))
    · intro h
      obtain ⟨x, _, e⟩ := List.mem_map.1 h
      have := card_cosingle x
      rw [e] at this
      exact absurd h2 (Nat.not_le.2 (Nat.lt_of_le_of_lt (Nat.le_of_eq this.symm) (Nat.lt_succ_self _)))
    · refine List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (single_inj ?_)) (List.Pairwise.filter _ hnd))
      have := congrArg compl e
      unfold cosingle at this
      rwa [compl_compl, compl_compl] at this
    · intro X hX Y hY e
      obtain ⟨x, _, hx⟩ := List.mem_map.1 hX
      have hX1 : card X = 1 := by rw [← hx, card_single]
      rcases List.mem_cons.1 hY with hY | hY
      · rw [e, hY] at hX1; rw [hX1] at h1; exact absurd h1 (by decide)
      · obtain ⟨y, _, hy⟩ := List.mem_map.1 hY
        have := card_cosingle y
        rw [hy, ← e, hX1] at this
        exact absurd (Nat.le_trans (Nat.add_le_add_right h1 2) h2) (by rw [← this]; decide)
  · intro A hA B hB C hC hAB
    have side : ∀ X, X ∈ famM M → Le X M ∨ Le M X := by
      intro X hX
      rcases mem_famM.1 hX with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl (Le.refl _)
      · exact Or.inl (single_le hx)
      · refine Or.inr fun i hi => ?_
        show (!single x i) = true
        cases hs : single x i with
        | false => rfl
        | true => rw [eq_of_single hs, hx] at hi; exact absurd hi (by decide)
    have hBM : Le M B := by
      rcases mem_famM.1 hB with rfl | ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Le.refl _
      · have := hAB.card_lt
        rw [card_single] at this
        exact absurd (hpos A hA).1 (Nat.not_le.2 this)
      · rcases side _ hB with h | h
        · have := card_le h
          have h3 := card_cosingle x
          exact absurd (Nat.le_trans h2 (Nat.le_of_eq h3.symm)) (Nat.not_le.2
            (Nat.lt_succ_of_le (Nat.succ_le_succ this)))
        · exact h
    have hAM : Le A M := by
      rcases mem_famM.1 hA with rfl | ⟨x, hx, rfl⟩ | ⟨x, _, rfl⟩
      · exact Le.refl _
      · exact single_le hx
      · have h3 := hAB.card_lt
        have h4 := card_cosingle x
        have h5 := card_compl B
        have h6 := (hpos B hB).2
        exact absurd (Nat.le_trans (Nat.add_le_add h3 h6) (Nat.le_of_eq h5))
          (Nat.not_le.2 (Nat.lt_of_le_of_lt (Nat.le_of_eq h4.symm) (Nat.lt_succ_self _)))
    rcases side C hC with h | h
    · exact Or.inr (Or.inr (h.trans hBM))
    · exact Or.inl (Or.inl (hAM.trans h))

theorem tot_same {F G : List (Sub n)} (hF : F.Nodup) (hG : G.Nodup) (h : Same F G) :
    tot wt F = tot wt G := tot_eq_of_mem wt hF hG h

/-- `n!` times the weight of a `k`-subset. -/
theorem rep_choose {k : Nat} (hk : k ≤ n) :
    Rep (fact n) (inv (choose n k)) (fact k * fact (n - k)) := by
  refine rep_inv (fact_pos n) ?_
  have := choose_mul_fact _ k (n - k) rfl
  rwa [Nat.add_sub_of_le hk] at this

theorem wt_eq {X : Sub n} : wt X = fact (card X) * fact (n - card X) := by
  unfold wt
  rw [show card (compl X) = n - card X from
    eq_sub ((Nat.add_comm _ _).trans (card_compl X))]

theorem card_le_n (X : Sub n) : card X ≤ n :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (card_compl X))

/-! ## Main results -/

/-- **Rigidity theorem.** A legal family has Lubell weight above one exactly when it is one of the
families `F_M` with `2 ≤ |M| ≤ n - 2`. This holds for every `n`. -/
theorem lubell_gt_one_iff {F : List (Sub n)} (hF : F.Nodup) (hL : Legal F) :
    1 < lubell F ↔ ∃ M : Sub n, 2 ≤ card M ∧ card M + 2 ≤ n ∧ Same F (famM M) := by
  rw [rep_lt (fact_pos n) (rep_one _) (lubell_rep F)]
  constructor
  · exact rigidity (hL.good hF)
  · rintro ⟨M, h1, h2, h⟩
    rw [tot_same hF (famM_good h1 h2).nodup h, tot_famM (Nat.le_of_succ_le h1)]
    exact Nat.lt_add_of_pos_right (wt_pos M)

/-- The weight of `F_M` is `1 + 1 / C(n, |M|)`. -/
theorem lubell_famM {F : List (Sub n)} (hF : F.Nodup) {M : Sub n} (h1 : 2 ≤ card M)
    (h2 : card M + 2 ≤ n) (h : Same F (famM M)) : lubell F ≈ 1 + inv (choose n (card M)) := by
  rw [rep_equiv (fact_pos n) (lubell_rep F) ((rep_one _).add (rep_choose (card_le_n M))),
    tot_same hF (famM_good h1 h2).nodup h, tot_famM (Nat.le_of_succ_le h1), wt_eq]

/-- The set `M` is determined by the family. -/
theorem famM_injective {M N : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n)
    (h : Same (famM M) (famM N)) : M = N := by
  rcases mem_famM.1 ((h M).1 (mem_famM.2 (Or.inl rfl))) with e | ⟨x, _, e⟩ | ⟨x, _, e⟩
  · exact e
  · rw [e, card_single] at h1; exact absurd h1 (by decide)
  · have := card_cosingle x
    rw [← e] at this
    exact absurd h2 (Nat.not_le.2 (Nat.lt_of_le_of_lt (Nat.le_of_eq this.symm) (Nat.lt_succ_self _)))

theorem tot_le_max {F : List (Sub n)} (hF : Good F) : tot wt F ≤ fact n + excess n := by
  by_cases h : fact n < tot wt F
  · obtain ⟨M, h1, h2, h3⟩ := rigidity hF h
    rw [tot_same hF.nodup (famM_good h1 h2).nodup h3, tot_famM (Nat.le_of_succ_le h1)]
    refine Nat.add_le_add_left (wt_le_excess h1 ?_) _
    exact Nat.le_of_add_le_add_left (a := card M) (Nat.le_trans h2 (Nat.le_of_eq (card_compl M).symm))
  · exact Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_add_right _ _)

theorem rep_max (hn : 4 ≤ n) : Rep (fact n) (1 + inv (choose n 2)) (fact n + excess n) :=
  (rep_one _).add (rep_choose (Nat.le_trans (by decide) hn))

/-- The statement of Conjecture 1.5 of arXiv:2612.37543: for `n ≥ 4` the largest Lubell weight of a
legal family is `1 + 1 / C(n, 2)`, and it is attained. -/
def StrongLubell : Prop := ∀ n : Nat, 4 ≤ n →
  (∃ F : List (Sub n), F.Nodup ∧ Legal F ∧ lubell F ≈ 1 + inv (choose n 2)) ∧
  ∀ F : List (Sub n), F.Nodup → Legal F → lubell F ≤ 1 + inv (choose n 2)

theorem strong_lubell : StrongLubell := by
  intro n hn
  constructor
  · have hc := card_initial (n := n) 2 (Nat.le_trans (by decide) hn)
    have h1 : 2 ≤ card (initial n 2) := Nat.le_of_eq hc.symm
    have h2 : card (initial n 2) + 2 ≤ n := by rw [hc]; exact hn
    have hg := famM_good h1 h2
    refine ⟨famM (initial n 2), hg.nodup, hg.legal, ?_⟩
    have := lubell_famM hg.nodup h1 h2 fun _ => Iff.rfl
    rwa [hc] at this
  · intro F hF hL
    exact (rep_le (fact_pos n) (lubell_rep F) (rep_max hn)).2 (tot_le_max (hL.good hF))

/-- Sets of size between three and `n - 3` weigh at most as much as a triple. -/
theorem wt_le_triple {X : Sub n} (h₁ : 3 ≤ card X) (h₂ : card X + 3 ≤ n) :
    wt X ≤ fact 3 * fact (n - 3) := by
  have e := card_compl X
  have h₃ : 3 ≤ card (compl X) :=
    Nat.le_of_add_le_add_left (a := card X) (Nat.le_trans h₂ (Nat.le_of_eq e.symm))
  obtain ⟨p, hp⟩ : ∃ k, card X = 3 + k := ⟨card X - 3, by rw [Nat.add_comm, Nat.sub_add_cancel h₁]⟩
  obtain ⟨q, hq⟩ : ∃ k, card (compl X) = 3 + k :=
    ⟨card (compl X) - 3, by rw [Nat.add_comm, Nat.sub_add_cancel h₃]⟩
  have e1 : n - 3 = 3 + p + q := by
    rw [← e, hp, hq, show 3 + p + (3 + q) = 3 + p + q + 3 by lin [], Nat.add_sub_cancel]
  unfold wt
  rw [e1, hp, hq]
  exact fact_split 3 p q

theorem triple_lt_excess (hn : 6 ≤ n) : fact 3 * fact (n - 3) < excess n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, (Nat.sub_add_cancel hn).symm⟩
  show 6 * fact (k + 3) < 2 * ((k + 4) * fact (k + 3))
  rw [← Nat.mul_assoc]
  refine Nat.mul_lt_mul_of_pos_right ?_ (fact_pos _)
  rw [Nat.mul_add]
  exact Nat.lt_of_lt_of_le (by decide : 6 < 2 * 4) (Nat.le_add_left _ _)

theorem wt_pair_or {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) :
    (card M = 2 ∨ card M + 2 = n) ∨ (3 ≤ card M ∧ card M + 3 ≤ n) := by
  by_cases e1 : card M = 2
  · exact Or.inl (Or.inl e1)
  · by_cases e2 : card M + 2 = n
    · exact Or.inl (Or.inr e2)
    · exact Or.inr ⟨Nat.lt_of_le_of_ne h1 (Ne.symm e1), Nat.lt_of_le_of_ne h2 e2⟩

theorem wt_of_pair {M : Sub n} (h : card M = 2 ∨ card M + 2 = n) : wt M = excess n := by
  rcases h with h | h
  · rw [wt_eq, h]; rfl
  · have e1 : n - 2 = card M := (eq_sub h).symm
    have e2 : n - card M = 2 := (eq_sub ((Nat.add_comm _ _).trans h)).symm
    unfold excess
    rw [wt_eq, e2, e1, Nat.mul_comm]; rfl

/-- **Equality cases.** For `n ≥ 4` the maximum is attained exactly by `F_M` with `|M| = 2` or
`|M| = n - 2`. -/
theorem lubell_eq_max_iff (hn : 4 ≤ n) {F : List (Sub n)} (hF : F.Nodup) (hL : Legal F) :
    lubell F ≈ 1 + inv (choose n 2) ↔
      ∃ M : Sub n, (card M = 2 ∨ card M + 2 = n) ∧ Same F (famM M) := by
  rw [rep_equiv (fact_pos n) (lubell_rep F) (rep_max hn)]
  constructor
  · intro h
    obtain ⟨M, h1, h2, h3⟩ := rigidity (hL.good hF)
      (by rw [h]; exact Nat.lt_add_of_pos_right (excess_pos n))
    refine ⟨M, ?_, h3⟩
    rcases wt_pair_or h1 h2 with k | ⟨k1, k2⟩
    · exact k
    · rw [tot_same hF (famM_good h1 h2).nodup h3, tot_famM (Nat.le_of_succ_le h1)] at h
      have h6 : 6 ≤ n := Nat.le_trans (Nat.add_le_add_right k1 3) k2
      have := Nat.lt_of_le_of_lt (wt_le_triple k1 k2) (triple_lt_excess h6)
      exact absurd (Nat.add_left_cancel h) (Nat.ne_of_lt this)
  · rintro ⟨M, h, h3⟩
    have h1 : 2 ≤ card M := by
      rcases h with h | h
      · exact Nat.le_of_eq h.symm
      · exact Nat.le_of_add_le_add_right (b := 2) (Nat.le_trans hn (Nat.le_of_eq h.symm))
    have h2 : card M + 2 ≤ n := by
      rcases h with h | h
      · rw [h]; exact hn
      · exact Nat.le_of_eq h
    rw [tot_same hF (famM_good h1 h2).nodup h3, tot_famM (Nat.le_of_succ_le h1), wt_of_pair h]

/-- **The second value.** For `n ≥ 6` a legal family that misses the maximum has weight at most
`1 + 1 / C(n, 3)`, and this is attained. -/
theorem second_value (hn : 6 ≤ n) :
    (∃ F : List (Sub n), F.Nodup ∧ Legal F ∧ lubell F ≈ 1 + inv (choose n 3)) ∧
    ∀ F : List (Sub n), F.Nodup → Legal F → lubell F < 1 + inv (choose n 2) →
      lubell F ≤ 1 + inv (choose n 3) := by
  have h3n : 3 ≤ n := Nat.le_trans (by decide) hn
  have hrep : Rep (fact n) (1 + inv (choose n 3)) (fact n + fact 3 * fact (n - 3)) :=
    (rep_one _).add (rep_choose h3n)
  constructor
  · have hc := card_initial (n := n) 3 h3n
    have h1 : 2 ≤ card (initial n 3) := by rw [hc]; decide
    have h2 : card (initial n 3) + 2 ≤ n := by rw [hc]; exact Nat.le_of_succ_le hn
    have hg := famM_good h1 h2
    refine ⟨famM (initial n 3), hg.nodup, hg.legal, ?_⟩
    have := lubell_famM hg.nodup h1 h2 fun _ => Iff.rfl
    rwa [hc] at this
  · intro F hF hL hlt
    rw [rep_lt (fact_pos n) (lubell_rep F) (rep_max (Nat.le_trans (by decide) hn))] at hlt
    rw [rep_le (fact_pos n) (lubell_rep F) hrep]
    by_cases h : fact n < tot wt F
    · obtain ⟨M, h1, h2, h3⟩ := rigidity (hL.good hF) h
      rw [tot_same hF (famM_good h1 h2).nodup h3, tot_famM (Nat.le_of_succ_le h1)] at hlt ⊢
      rcases wt_pair_or h1 h2 with k | ⟨k1, k2⟩
      · rw [wt_of_pair k] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · exact Nat.add_le_add_left (wt_le_triple k1 k2) _
    · exact Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_add_right _ _)

/-- For `n ≤ 3` the bound is one, so the hypothesis `n ≥ 4` in the conjecture is needed. -/
theorem lubell_le_one_of_le_three (hn : n ≤ 3) {F : List (Sub n)} (hF : F.Nodup) (hL : Legal F) :
    lubell F ≤ 1 := by
  rw [rep_le (fact_pos n) (lubell_rep F) (rep_one _)]
  refine Nat.le_of_not_lt fun h => ?_
  obtain ⟨M, h1, h2, _⟩ := rigidity (hL.good hF) h
  exact absurd (Nat.le_trans (Nat.add_le_add_right h1 2) h2) (Nat.not_le.2 (Nat.lt_succ_of_le hn))

end LubellRigidity
