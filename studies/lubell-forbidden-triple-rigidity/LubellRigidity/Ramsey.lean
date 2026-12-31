import LubellRigidity.Main
/-!
# The multicolour poset Ramsey number of the forbidden triple

For every `k ≥ 1` the least `n` such that each `k`-colouring of the subsets of an `n`-set contains a
one-coloured forbidden triple is `k + 2`. The value is a theorem of arXiv:2612.37543; here it is
derived from the sharp bound.
-/

namespace LubellRigidity

variable {n : Nat}

/-- A list of all subsets of the points in `l`. -/
def subsOf : List (Fin n) → List (Sub n)
  | [] => [empty n]
  | x :: l => subsOf l ++ (subsOf l).map fun X i => X i || single x i

theorem mem_subsOf : ∀ {l : List (Fin n)} {X : Sub n}, (∀ i, X i = true → i ∈ l) → X ∈ subsOf l
  | [], X, h => by
    have : X = empty n := funext fun i => by
      cases hi : X i with
      | false => rfl
      | true => exact absurd (h i hi) List.not_mem_nil
    rw [this]; exact List.mem_cons_self
  | x :: l, X, h => by
    cases hx : X x with
    | false =>
      refine List.mem_append.2 (Or.inl (mem_subsOf fun i hi => ?_))
      exact (List.mem_cons.1 (h i hi)).resolve_left fun e => by
        rw [e, hx] at hi; exact absurd hi (by decide)
    | true =>
      refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨diff X (single x), mem_subsOf fun i hi => ?_, ?_⟩))
      · have hi := mem_diff.1 hi
        refine (List.mem_cons.1 (h i hi.1)).resolve_left fun e => ?_
        rw [e, single_self] at hi; exact absurd hi.2 (by decide)
      · refine funext fun i => ?_
        show ((X i && !single x i) || single x i) = X i
        cases hs : single x i with
        | false => cases X i <;> rfl
        | true => rw [eq_of_single hs, hx]; rfl

theorem supp_subsOf : ∀ {l : List (Fin n)} {X : Sub n}, X ∈ subsOf l → ∀ i, X i = true → i ∈ l
  | [], X, h, i, hi => by rw [List.mem_singleton.1 h] at hi; exact absurd hi Bool.false_ne_true
  | x :: l, X, h, i, hi => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem x (supp_subsOf h i hi)
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h
      cases hYi : Y i with
      | true => exact List.mem_cons_of_mem x (supp_subsOf hY i hYi)
      | false =>
        have : (Y i || single x i) = true := hi
        rw [hYi, Bool.false_or] at this
        rw [eq_of_single this]; exact List.mem_cons_self

theorem card_insert {X : Sub n} {x : Fin n} (h : X x = false) :
    card (fun i => X i || single x i) = card X + 1 := by
  rw [← card_single x]
  refine card_add fun i => ?_
  show (X i || single x i).toNat = _
  cases hs : single x i with
  | false => cases X i <;> rfl
  | true => rw [eq_of_single hs, h]; rfl

theorem nodup_subsOf : ∀ {l : List (Fin n)}, l.Nodup → (subsOf l).Nodup
  | [], _ => List.nodup_cons.2 ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | x :: l, h => by
    have hn := List.nodup_cons.1 h
    have hx : ∀ {X : Sub n}, X ∈ subsOf l → X x = false := fun {X} hX => by
      cases hXx : X x with
      | false => rfl
      | true => exact absurd (supp_subsOf hX x hXx) hn.1
    refine List.nodup_append.2 ⟨nodup_subsOf hn.2, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {X Y} hX hY hne e => hne (funext fun i => ?_)) (nodup_subsOf hn.2)
      have h1 : (X i || single x i) = (Y i || single x i) := congrFun e i
      cases hs : single x i with
      | false => rw [hs, Bool.or_false, Bool.or_false] at h1; exact h1
      | true => rw [eq_of_single hs, hx hX, hx hY]
    · intro X hX Y hY e
      obtain ⟨Z, _, hZ⟩ := List.mem_map.1 hY
      have h1 := hx hX
      rw [e, ← hZ] at h1
      have h2 : (Z x || single x x) = false := h1
      rw [single_self, Bool.or_true] at h2
      exact absurd h2 (by decide)

/-- `∑_{X ⊆ l} (|X|+p)! (|l|-|X|+q)! · (p+q+1)! = p! q! (|l|+p+q+1)!`. -/
theorem tot_subsOf : ∀ {l : List (Fin n)}, l.Nodup → ∀ p q,
    tot (fun X => fact (card X + p) * fact (l.length - card X + q)) (subsOf l) * fact (p + q + 1) =
      fact p * fact q * fact (l.length + p + q + 1)
  | [], _, p, q => by
    show (fact (card (empty n) + p) * fact (0 - card (empty n) + q) + 0) * fact (p + q + 1) =
      fact p * fact q * fact (0 + p + q + 1)
    rw [card_empty, Nat.add_zero, Nat.sub_self, Nat.zero_add, Nat.zero_add]
  | x :: l, h, p, q => by
    have hn := List.nodup_cons.1 h
    have hcard : ∀ {X : Sub n}, X ∈ subsOf l → card X ≤ l.length := by
      intro X hX
      rw [← card_filter X]
      have : ∀ {l₁ l₂ : List (Fin n)}, l₁.Nodup → (∀ i, i ∈ l₁ → i ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁
        induction l₁ with
        | nil => exact fun _ _ => Nat.zero_le _
        | cons y t ih =>
          intro l₂ h₁ hs
          have hy := hs y List.mem_cons_self
          have hn₁ := List.nodup_cons.1 h₁
          have h3 := ih (l₂ := l₂.filter fun z => !decide (z = y)) hn₁.2 fun i hi =>
            mem_remove.2 ⟨hs i (List.mem_cons_of_mem y hi), fun e => hn₁.1 (e ▸ hi)⟩
          refine Nat.lt_of_le_of_lt h3 ?_
          refine List.length_filter_lt_length_iff_exists.2 ⟨y, hy, ?_⟩
          rw [decide_eq_true rfl]; decide
      exact this (List.Pairwise.filter _ (List.nodup_finRange n)) fun i hi =>
        supp_subsOf hX i (List.mem_filter.1 hi).2
    have hx : ∀ {X : Sub n}, X ∈ subsOf l → X x = false := fun {X} hX => by
      cases hXx : X x with
      | false => rfl
      | true => exact absurd (supp_subsOf hX x hXx) hn.1
    have a1 : tot (fun X => fact (card X + p) * fact ((x :: l).length - card X + q)) (subsOf l) =
        tot (fun X => fact (card X + p) * fact (l.length - card X + (q + 1))) (subsOf l) :=
      tot_congr fun X hX => by
        show _ * fact (l.length + 1 - card X + q) = _
        rw [Nat.succ_sub (hcard hX), Nat.succ_add]; rfl
    have a2 : tot (fun X => fact (card X + p) * fact ((x :: l).length - card X + q))
        ((subsOf l).map fun X i => X i || single x i) =
        tot (fun X => fact (card X + (p + 1)) * fact (l.length - card X + q)) (subsOf l) := by
      rw [tot_map]
      refine tot_congr fun X hX => ?_
      show fact (card (fun i => X i || single x i) + p) *
        fact (l.length + 1 - card (fun i => X i || single x i) + q) = _
      rw [card_insert (hx hX), Nat.add_sub_add_right, Nat.succ_add_eq_add_succ]
    have i1 := tot_subsOf hn.2 p (q + 1)
    have i2 := tot_subsOf hn.2 (p + 1) q
    show tot _ (subsOf l ++ _) * _ = fact p * fact q * fact (l.length + 1 + p + q + 1)
    rw [tot_append, a1, a2]
    refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (p + q + 1)) ?_
    have e0 : ∀ s, (p + q + 1).succ * (s * fact (p + q + 1)) = s * fact (p + q + 1 + 1) := fun s => by
      rw [fact_succ (p + q + 1), Nat.mul_left_comm]
    rw [e0, Nat.add_mul]
    rw [show p + (q + 1) + 1 = p + q + 1 + 1 from rfl,
      show l.length + p + (q + 1) + 1 = l.length + p + q + 1 + 1 from rfl] at i1
    rw [show p + 1 + q + 1 = p + q + 1 + 1 by lin [],
      show l.length + (p + 1) + q + 1 = l.length + p + q + 1 + 1 by lin []] at i2
    rw [i1, i2, show l.length + 1 + p + q + 1 = l.length + p + q + 1 + 1 by lin [], fact_succ p,
      fact_succ q, ← Nat.add_mul]
    have e1 : fact p * ((q + 1) * fact q) + (p + 1) * fact p * fact q =
        (p + q + 1).succ * (fact p * fact q) := by
      rw [show (p + q + 1).succ = (q + 1) + (p + 1) by lin [], Nat.mul_left_comm,
        Nat.mul_assoc (p + 1), ← Nat.add_mul (q + 1) (p + 1)]
    rw [e1, Nat.mul_assoc]

/-- All subsets of the ground set. -/
def allSubs (n : Nat) : List (Sub n) := subsOf (List.finRange n)

theorem mem_allSubs (X : Sub n) : X ∈ allSubs n := mem_subsOf fun i _ => List.mem_finRange i

theorem tot_allSubs : tot wt (allSubs n) = fact (n + 1) := by
  have h := tot_subsOf (List.nodup_finRange n) 0 0
  rw [List.length_finRange] at h
  have h1 : fact (0 + 0 + 1) = 1 := rfl
  have h2 : fact 0 = 1 := rfl
  rw [h1, h2, Nat.mul_one, Nat.mul_one, Nat.one_mul] at h
  exact (tot_congr fun X _ => wt_eq).trans h

/-- A colouring has a one-coloured forbidden triple. -/
def HasMono {k : Nat} (c : Sub n → Fin k) : Prop :=
  ∃ A B C : Sub n, c A = c B ∧ c C = c B ∧ Lt A B ∧
    ¬ Le A C ∧ ¬ Le C A ∧ ¬ Le B C ∧ ¬ Le C B

theorem tot_colour {k : Nat} (c : Sub n → Fin k) (f : Sub n → Nat) (F : List (Sub n)) :
    tot (fun i => tot f (F.filter fun X => decide (i = c X))) (List.finRange k) = tot f F := by
  rw [tot_congr fun i _ => tot_filter f (fun X => decide (i = c X)) F, tot_comm]
  exact tot_congr fun X _ =>
    tot_point (fun _ => f X) (c X) (List.nodup_finRange k) (List.mem_finRange _)

/-- All nonempty proper subsets. -/
def properSubs (n : Nat) : List (Sub n) :=
  ((allSubs n).filter fun X => !decide (X = empty n)).filter fun X => !decide (X = full n)

theorem nodup_properSubs : (properSubs n).Nodup :=
  List.Pairwise.filter _ (List.Pairwise.filter _ (nodup_subsOf (List.nodup_finRange n)))

theorem mem_properSubs {X : Sub n} : X ∈ properSubs n ↔ X ≠ empty n ∧ X ≠ full n := by
  unfold properSubs
  rw [mem_remove, mem_remove]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨mem_allSubs X, h.1⟩, h.2⟩⟩

theorem wt_empty : wt (empty n) = fact n := by rw [wt_eq, card_empty]; exact Nat.one_mul _

theorem wt_full : wt (full n) = fact n := by
  rw [wt_eq, card_full, Nat.sub_self]; exact Nat.mul_one _

theorem full_ne_empty (hn : 1 ≤ n) : full n ≠ empty n := fun e => by
  have h1 := card_full (n := n)
  rw [e, card_empty] at h1
  rw [← h1] at hn; exact absurd hn (by decide)

/-- The nonempty proper subsets have total weight `(n-1) n!`. -/
theorem tot_properSubs (hn : 1 ≤ n) :
    fact n + (fact n + tot wt (properSubs n)) = fact (n + 1) := by
  have hall : (allSubs n).Nodup := nodup_subsOf (List.nodup_finRange n)
  have h1 := tot_remove wt hall (mem_allSubs (empty n))
  have h2 := tot_remove wt (List.Pairwise.filter (fun X => !decide (X = empty n)) hall)
    (mem_remove.2 ⟨mem_allSubs (full n), full_ne_empty hn⟩)
  rw [tot_allSubs, wt_empty] at h1
  rw [wt_full] at h2
  rw [h1]; exact (congrArg (fact n + ·) h2).symm

/-- Upper bound: `n ≥ k + 2` points force a one-coloured forbidden triple. -/
theorem ramsey_upper {k : Nat} (hk : 1 ≤ k) (hn : k + 2 ≤ n) (c : Sub n → Fin k) : HasMono c := by
  let F := properSubs n
  have hn2 : 2 ≤ n := Nat.le_trans (Nat.le_add_left 2 k) hn
  have htot : fact n + (fact n + tot wt F) = fact (n + 1) := tot_properSubs (Nat.le_of_succ_le hn2)
  by_cases hbad : ∃ i : Fin k, ∃ A, A ∈ F.filter (fun X => decide (i = c X)) ∧
      ∃ B, B ∈ F.filter (fun X => decide (i = c X)) ∧ ∃ C, C ∈ F.filter (fun X => decide (i = c X)) ∧
        Lt A B ∧ ¬ Le A C ∧ ¬ Le C A ∧ ¬ Le B C ∧ ¬ Le C B
  · obtain ⟨i, A, hA, B, hB, C, hC, h⟩ := hbad
    have e : ∀ {X}, X ∈ F.filter (fun X => decide (i = c X)) → i = c X := fun hX =>
      of_decide_eq_true (List.mem_filter.1 hX).2
    exact ⟨A, B, C, (e hA).symm.trans (e hB), (e hC).symm.trans (e hB), h⟩
  · have hcol : ∀ i, i ∈ List.finRange k →
        tot wt (F.filter fun X => decide (i = c X)) ≤ fact n + excess n := fun i _ =>
      tot_le_max ⟨List.Pairwise.filter _ nodup_properSubs,
        fun X hX => ne_empty_iff.1 (mem_properSubs.1 (List.mem_filter.1 hX).1).1,
        fun X hX => ne_full_iff.1 (mem_properSubs.1 (List.mem_filter.1 hX).1).2,
        noTriple_of fun h => hbad ⟨i, h⟩⟩
    have h1 := tot_le hcol
    rw [tot_colour c wt F, tot_const, List.length_finRange] at h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn2).symm⟩
    have hkm : k ≤ m := Nat.le_of_add_le_add_right hn
    replace h1 := Nat.le_trans h1 (Nat.mul_le_mul_right (fact (m + 2) + excess (m + 2)) hkm)
    have h3 : fact (m + 2 + 1) = m * fact (m + 2) + (fact (m + 2) + (fact (m + 2) + fact (m + 2))) := by
      rw [fact_succ (m + 2), Nat.succ_mul, Nat.add_mul, Nat.two_mul, Nat.add_assoc, Nat.add_assoc]
    rw [h3] at htot
    -- `m` excess units would have to cover a full layer
    have h4 : m * excess (m + 2) < fact (m + 2) := by
      show m * (2 * fact m) < (m + 2) * ((m + 1) * fact m)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      refine Nat.mul_lt_mul_of_pos_right ?_ (fact_pos m)
      have hm : 1 ≤ m := Nat.le_trans hk hkm
      have h5 : m * 2 ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.succ_le_succ hm)
      rw [Nat.add_mul]
      exact Nat.lt_of_le_of_lt h5 (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Nat.succ_pos m)))
    have h5 : tot wt F = m * fact (m + 2) + fact (m + 2) := by
      refine Nat.add_left_cancel (n := fact (m + 2)) (Nat.add_left_cancel (n := fact (m + 2)) ?_)
      rw [htot]; lin []
    rw [h5, Nat.mul_add] at h1
    exact absurd h4 (Nat.not_lt.2 (Nat.le_of_add_le_add_left h1))

/-- Lower bound: colouring by size avoids a one-coloured forbidden triple on `n ≤ k + 1` points. -/
theorem ramsey_lower {k : Nat} (hk : 1 ≤ k) (hn : n ≤ k + 1) :
    ∃ c : Sub n → Fin k, ¬ HasMono c := by
  refine ⟨fun X => if h : card X - 1 < k then ⟨card X - 1, h⟩ else ⟨0, hk⟩, ?_⟩
  rintro ⟨A, B, C, hAB, _, hlt, h₁, _, _, h₄⟩
  have hA : 1 ≤ card A := ne_empty_iff.1 fun e => h₁ (e ▸ empty_le C)
  have hB : 1 ≤ card (compl B) := ne_full_iff.1 fun e => h₄ (e ▸ le_full C)
  have hBn : card B + 1 ≤ k + 1 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hB _) (Nat.le_of_eq (card_compl B))) hn
  have hcard := hlt.card_lt
  have key : ∀ X : Sub n, 1 ≤ card X → card X ≤ card B → card X - 1 < k := fun X h1 h2 => by
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_succ_le_succ hBn)
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ?_
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel h1]; exact h2
  have kA := key A hA (Nat.le_of_lt hcard)
  have hB1 : 1 ≤ card B := Nat.le_trans hA (Nat.le_of_lt hcard)
  have kB := key B hB1 (Nat.le_refl _)
  have h2 : (if h : card A - 1 < k then (⟨card A - 1, h⟩ : Fin k) else ⟨0, hk⟩) =
      if h : card B - 1 < k then ⟨card B - 1, h⟩ else ⟨0, hk⟩ := hAB
  rw [dite_eq_left kA, dite_eq_left kB] at h2
  have h3 : card A - 1 = card B - 1 := congrArg Fin.val h2
  have h4 : card A = card B := by
    rw [← Nat.sub_add_cancel hA, h3, Nat.sub_add_cancel hB1]
  exact Nat.ne_of_lt hcard h4

/-- **The Ramsey number is `k + 2`**: a one-coloured forbidden triple is forced on `n` points
exactly when `n ≥ k + 2`. -/
theorem ramsey_number {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    (∀ c : Sub n → Fin k, HasMono c) ↔ k + 2 ≤ n := by
  constructor
  · intro h
    refine Nat.lt_of_not_le fun hn => ?_
    obtain ⟨c, hc⟩ := ramsey_lower hk hn
    exact hc (h c)
  · exact fun hn c => ramsey_upper hk hn c

end LubellRigidity
