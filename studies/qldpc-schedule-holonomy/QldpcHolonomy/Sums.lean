/-!
# Finite sums over lists, without the axiom of choice

`omega` and `ac_rfl` bring in the axiom of choice in Lean 4.37.1, so this file supplies a small
linear-arithmetic tactic `lin` and the few facts about finite sums used later.
-/

namespace QldpcHolonomy

/-! ## A choice-free linear arithmetic tactic -/

theorem lin_add {a b c d : Nat} (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h g

theorem lin_slack {a b w : Nat} (hw : w = 0) (h : a ≤ b) : a ≤ b + w := by rw [hw]; exact h

/-- `lin_false h` closes the goal when the linear inequality `h` is contradictory. The slack
variable keeps the normaliser from closing the goal itself, which would use choice. -/
syntax "lin_false" term : tactic

macro_rules
  | `(tactic| lin_false $h) => `(tactic|
      (obtain ⟨w, hw⟩ : ∃ w : Nat, w = 0 := ⟨0, rfl⟩
       have hsum := QldpcHolonomy.lin_slack hw $h
       simp +arith only at hsum
       rw [hw] at hsum
       exact absurd hsum (by simp)))

/-- `lin [h₁, h₂, ...]` proves a linear goal over `Nat` by adding the listed inequalities to the
negated goal and normalising. Repeat a hypothesis to give it a coefficient. -/
syntax "lin" "[" term,* "]" : tactic

macro_rules
  | `(tactic| lin [$hs,*]) => do
    let mut t ← `(Nat.le_refl 0)
    for h in hs.getElems do
      t ← `(QldpcHolonomy.lin_add $h $t)
    `(tactic|
      first
      | (refine Nat.le_antisymm (Nat.le_of_not_lt fun hneg => ?_)
          (Nat.le_of_not_lt fun hneg => ?_) <;> lin_false (QldpcHolonomy.lin_add hneg $t); done)
      | (refine Nat.le_of_not_lt fun hneg => ?_; lin_false (QldpcHolonomy.lin_add hneg $t); done)
      | (refine Nat.lt_of_not_le fun hneg => ?_; lin_false (QldpcHolonomy.lin_add hneg $t); done))

/-! ## Indicators -/

/-- `ind b` is `1` if `b` is true and `0` otherwise. -/
def ind : Bool → Nat
  | true => 1
  | false => 0

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide

theorem ind_false {b : Bool} (h : ¬ b = true) : ind b = 0 := by
  cases b with
  | true => exact absurd rfl h
  | false => rfl

theorem ind_true {b : Bool} (h : b = true) : ind b = 1 := by rw [h]; rfl

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl

theorem ind_congr {a b : Bool} (h : a = true ↔ b = true) : ind a = ind b := by
  cases a with
  | true => rw [h.mp rfl]
  | false => exact (ind_false fun hb => by have := h.mpr hb; exact absurd this (by decide)).symm

theorem ind_decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    ind (decide p) = ind (decide q) :=
  ind_congr (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact h)

/-! ## Sums -/

section
variable {α β : Type}

/-- The sum of `f a` over the list `l`. -/
def sum : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + sum l f

theorem sum_congr {l : List α} {f g : α → Nat} (h : ∀ a, a ∈ l → f a = g a) : sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + sum l f = g a + sum l g
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sum_ext {l : List α} {f g : α → Nat} (h : ∀ a, f a = g a) : sum l f = sum l g :=
  sum_congr fun a _ => h a

theorem sum_zero (l : List α) : sum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => show 0 + sum l _ = 0; rw [ih]

theorem sum_eq_zero {l : List α} {f : α → Nat} (h : ∀ a, a ∈ l → f a = 0) : sum l f = 0 :=
  (sum_congr h).trans (sum_zero l)

theorem sum_const (l : List α) (c : Nat) : sum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => show 0 = 0 * c; rw [Nat.zero_mul]
  | cons a l ih => show c + sum l _ = (l.length + 1) * c; rw [ih, Nat.succ_mul, Nat.add_comm]

theorem sum_add (l : List α) (f g : α → Nat) : sum l (fun a => f a + g a) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + g a + sum l _ = f a + sum l f + (g a + sum l g)
    rw [ih, Nat.add_add_add_comm]

theorem sum_mul (l : List α) (f : α → Nat) (c : Nat) : sum l (fun a => f a * c) = sum l f * c := by
  induction l with
  | nil => show 0 = 0 * c; rw [Nat.zero_mul]
  | cons a l ih => show f a * c + sum l _ = (f a + sum l f) * c; rw [ih, Nat.add_mul]

theorem mul_sum (l : List α) (f : α → Nat) (c : Nat) : sum l (fun a => c * f a) = c * sum l f := by
  rw [Nat.mul_comm, ← sum_mul]; exact sum_ext fun a => Nat.mul_comm _ _

theorem sum_le {l : List α} {f g : α → Nat} (h : ∀ a, a ∈ l → f a ≤ g a) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_append (l r : List α) (f : α → Nat) : sum (l ++ r) f = sum l f + sum r f := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => show f a + sum (l ++ r) f = f a + sum l f + sum r f; rw [ih, Nat.add_assoc]

theorem sum_map (l : List α) (h : α → β) (f : β → Nat) : sum (l.map h) f = sum l (fun a => f (h a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => show f (h a) + sum (l.map h) f = _; rw [ih]; rfl

theorem sum_comm (l : List α) (r : List β) (f : α → β → Nat) :
    sum l (fun a => sum r (f a)) = sum r (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil => exact (sum_zero r).symm
  | cons a l ih =>
    show sum r (f a) + sum l _ = sum r (fun b => f a b + sum l (fun a => f a b))
    rw [ih, sum_add]

/-- Only one entry of a duplicate-free list contributes. -/
theorem sum_single {l : List α} (hn : l.Nodup) {a : α} (ha : a ∈ l) {f : α → Nat}
    (h : ∀ b, b ∈ l → b ≠ a → f b = 0) : sum l f = f a := by
  induction l with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons c l ih =>
    rw [List.nodup_cons] at hn
    show f c + sum l f = f a
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [sum_eq_zero fun b hb => h b (List.mem_cons_of_mem _ hb) fun e => hn.1 (e ▸ hb), Nat.add_zero]
    · rw [h c (List.mem_cons_self ..) fun e => hn.1 (e ▸ ha'), Nat.zero_add]
      exact ih hn.2 ha' fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem le_sum_of_mem {l : List α} {a : α} (ha : a ∈ l) (f : α → Nat) : f a ≤ sum l f := by
  induction l with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons c l ih =>
    show f a ≤ f c + sum l f
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ha') (Nat.le_add_left _ _)

/-- Two different entries of a list contribute separately. -/
theorem two_le_sum {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (f : α → Nat) :
    f a + f b ≤ sum l f := by
  induction l with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons c l ih =>
    show f a + f b ≤ f c + sum l f
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Nat.add_le_add_left (le_sum_of_mem hb' f) _
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rw [Nat.add_comm]; exact Nat.add_le_add_left (le_sum_of_mem ha' f) _
      · exact Nat.le_trans (ih ha' hb') (Nat.le_add_left _ _)

theorem exists_of_sum_pos {l : List α} {f : α → Nat} (h : 0 < sum l f) : ∃ a, a ∈ l ∧ 0 < f a := by
  induction l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons c l ih =>
    rcases Nat.eq_zero_or_pos (f c) with h0 | h0
    · have h' : 0 < f c + sum l f := h
      rw [h0, Nat.zero_add] at h'
      obtain ⟨a, ha, hf⟩ := ih h'
      exact ⟨a, List.mem_cons_of_mem _ ha, hf⟩
    · exact ⟨c, List.mem_cons_self .., h0⟩

/-! ## Parity -/

theorem mod_two_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have h : n % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize n % 2 = r at h
  match r, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem add_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a + b) % 2 = 0 := by
  rw [Nat.add_mod, ha, hb]

theorem even_of_add {a b : Nat} (h : (a + b) % 2 = 0) (hb : b % 2 = 0) : a % 2 = 0 := by
  rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod] at h; exact h

theorem sum_even {l : List α} {f : α → Nat} (h : ∀ a, a ∈ l → f a % 2 = 0) : sum l f % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact add_even (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- If a sum is even and one term is odd, then another term is odd. -/
theorem exists_other_odd [DecidableEq α] {l : List α} (hn : l.Nodup) {f : α → Nat} {a : α} (ha : a ∈ l)
    (hodd : f a % 2 = 1) (heven : sum l f % 2 = 0) : ∃ b, b ∈ l ∧ b ≠ a ∧ f b % 2 = 1 := by
  have key : ∀ r : List α, (∀ b, b ∈ r → b ≠ a → f b % 2 = 0) ∨ ∃ b, b ∈ r ∧ b ≠ a ∧ f b % 2 = 1 := by
    intro r
    induction r with
    | nil => exact Or.inl fun b hb => absurd hb (List.not_mem_nil)
    | cons c r ih =>
      rcases ih with ih | ⟨b, hb, h⟩
      · by_cases hc : c = a
        · refine Or.inl fun b hb hne => ?_
          rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hc hne
          · exact ih b hb hne
        · rcases mod_two_cases (f c) with h0 | h1
          · refine Or.inl fun b hb hne => ?_
            rcases List.mem_cons.mp hb with rfl | hb
            · exact h0
            · exact ih b hb hne
          · exact Or.inr ⟨c, List.mem_cons_self .., hc, h1⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩
  rcases key l with h | h
  · have e : sum l f % 2 = sum l (fun b => if b = a then f a else 0) % 2 := by
      clear heven hn ha key
      induction l with
      | nil => rfl
      | cons c l ih =>
        show (f c + sum l f) % 2 = ((if c = a then f a else 0) + sum l _) % 2
        rw [Nat.add_mod, ih fun b hb => h b (List.mem_cons_of_mem _ hb), ← Nat.add_mod]
        by_cases hc : c = a
        · subst hc; simp only [↓reduceIte]
        · simp only [hc, ↓reduceIte]
          rw [Nat.add_mod, h c (List.mem_cons_self ..) hc, Nat.zero_add, Nat.zero_add, Nat.mod_mod]
    rw [e, sum_single hn ha (fun b _ hb => by simp only [hb, ↓reduceIte])] at heven
    simp only [↓reduceIte] at heven
    rw [heven] at hodd
    exact absurd hodd (by decide)
  · exact h

/-! ## Products of lists -/

/-- All pairs from two lists. -/
def pairs (l : List α) (r : List β) : List (α × β) := l.flatMap fun a => r.map fun b => (a, b)

theorem mem_pairs {l : List α} {r : List β} {p : α × β} : p ∈ pairs l r ↔ p.1 ∈ l ∧ p.2 ∈ r := by
  unfold pairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [List.mem_map] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    exact ⟨ha, hb⟩
  · intro h
    exact ⟨p.1, h.1, List.mem_map.mpr ⟨p.2, h.2, rfl⟩⟩

theorem nodup_map {l : List α} (hn : l.Nodup) {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih hn.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    exact hn.1 (hf _ _ e ▸ hb)

theorem nodup_append {l r : List α} (hl : l.Nodup) (hr : r.Nodup) (h : ∀ a, a ∈ l → a ∈ r → False) :
    (l ++ r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hl.2 fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hl.1 hm
    · exact h a (List.mem_cons_self ..) hm

theorem nodup_pairs {l : List α} {r : List β} (hl : l.Nodup) (hr : r.Nodup) : (pairs l r).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    show (r.map (fun b => (a, b)) ++ pairs l r).Nodup
    refine nodup_append (nodup_map hr fun b c e => (Prod.mk.inj e).2) (ih hl.2) ?_
    intro p hp hq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact hl.1 (mem_pairs.mp hq).1

theorem sum_pairs (l : List α) (r : List β) (f : α × β → Nat) :
    sum (pairs l r) f = sum l (fun a => sum r (fun b => f (a, b))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show sum (r.map (fun b => (a, b)) ++ pairs l r) f = _
    rw [sum_append, sum_map, ih]; rfl

/-! ## Pigeonhole -/

theorem nodup_range : ∀ n, (List.range n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ]
    refine nodup_append (nodup_range n) (List.pairwise_singleton _ _) fun a ha hb => ?_
    rw [List.mem_singleton] at hb
    rw [hb] at ha
    exact Nat.lt_irrefl n (List.mem_range.mp ha)

theorem sum_ind_le_one [DecidableEq α] {l : List α} (hn : l.Nodup) (P : α → Bool)
    (h : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → a = b) : sum l (fun a => ind (P a)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (sum l (fun a => ind (P a))) with h0 | h0
  · rw [h0]; exact Nat.zero_le 1
  · obtain ⟨a, ha, hp⟩ := exists_of_sum_pos h0
    have hPa : P a = true := by
      cases hc : P a with
      | true => rfl
      | false => rw [hc] at hp; exact absurd hp (Nat.lt_irrefl 0)
    rw [sum_single hn ha fun b hb hne => ind_false fun hPb => hne (h b a hb ha hPb hPa)]
    exact ind_le_one _

/-- The number of `a ∈ l` with `P a`, split by the value of `t a < D`. -/
theorem sum_by_value (l : List α) (P : α → Bool) (t : α → Nat) (D : Nat)
    (hD : ∀ a, a ∈ l → P a = true → t a < D) :
    sum l (fun a => ind (P a)) =
      sum (List.range D) (fun i => sum l (fun a => ind (P a && decide (t a = i)))) := by
  rw [← sum_comm l (List.range D) (fun a i => ind (P a && decide (t a = i)))]
  refine sum_congr fun a ha => ?_
  by_cases hP : P a = true
  · rw [sum_single (nodup_range D) (List.mem_range.mpr (hD a ha hP))]
    · rw [hP, decide_eq_true rfl]; rfl
    · intro b _ hb
      exact ind_false fun h => hb (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).symm
  · rw [ind_false hP]
    exact (sum_eq_zero fun b _ => ind_false fun h => hP (Bool.and_eq_true_iff.mp h).1).symm

/-- If the items of `l` with property `P` have distinct times below `D`, there are at most `D`. -/
theorem count_le [DecidableEq α] {l : List α} (hn : l.Nodup) (P : α → Bool) (t : α → Nat) (D : Nat)
    (hD : ∀ a, a ∈ l → P a = true → t a < D)
    (hinj : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → t a = t b → a = b) :
    sum l (fun a => ind (P a)) ≤ D := by
  rw [sum_by_value l P t D hD]
  refine Nat.le_trans (sum_le fun i _ => sum_ind_le_one hn _ fun a b ha hb h1 h2 => ?_)
    (Nat.le_of_eq ((sum_const _ 1).trans (by rw [Nat.mul_one, List.length_range])))
  rw [Bool.and_eq_true_iff, decide_eq_true_iff] at h1 h2
  exact hinj a b ha hb h1.1 h2.1 (h1.2.trans h2.2.symm)

theorem eq_one_of_sum_full {f : Nat → Nat} : ∀ D, (∀ i, i < D → f i ≤ 1) → sum (List.range D) f = D →
    ∀ i, i < D → f i = 1
  | 0, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | D + 1, h1, hs => by
    rw [List.range_succ, sum_append] at hs
    have hs : sum (List.range D) f + (f D + 0) = D + 1 := hs
    rw [Nat.add_zero] at hs
    have hle : sum (List.range D) f ≤ D := by
      refine Nat.le_trans (sum_le (g := fun _ => 1) fun i hi =>
        h1 i (Nat.lt_succ_of_lt (List.mem_range.mp hi))) (Nat.le_of_eq ?_)
      rw [sum_const, Nat.mul_one, List.length_range]
    have hD := h1 D (Nat.lt_succ_self D)
    have e1 : sum (List.range D) f = D := Nat.le_antisymm hle (by lin [hD, Nat.le_of_eq hs.symm])
    have e2 : f D = 1 := by rw [e1] at hs; exact Nat.add_left_cancel hs
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact eq_one_of_sum_full D (fun j hj => h1 j (Nat.lt_succ_of_lt hj)) e1 i hi
    · exact e2

/-- If exactly `D` items have distinct times below `D`, every time below `D` is used once. -/
theorem full_rounds [DecidableEq α] {l : List α} (hn : l.Nodup) (P : α → Bool) (t : α → Nat) (D : Nat)
    (hD : ∀ a, a ∈ l → P a = true → t a < D)
    (hinj : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → t a = t b → a = b)
    (hc : sum l (fun a => ind (P a)) = D) {i : Nat} (hi : i < D) :
    sum l (fun a => ind (P a && decide (t a = i))) = 1 := by
  rw [sum_by_value l P t D hD] at hc
  refine eq_one_of_sum_full D (fun i _ => sum_ind_le_one hn _ fun a b ha hb h1 h2 => ?_) hc i hi
  rw [Bool.and_eq_true_iff, decide_eq_true_iff] at h1 h2
  exact hinj a b ha hb h1.1 h2.1 (h1.2.trans h2.2.symm)

theorem exists_round [DecidableEq α] {l : List α} (hn : l.Nodup) (P : α → Bool) (t : α → Nat) (D : Nat)
    (hD : ∀ a, a ∈ l → P a = true → t a < D)
    (hinj : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → t a = t b → a = b)
    (hc : sum l (fun a => ind (P a)) = D) {i : Nat} (hi : i < D) :
    ∃ a, a ∈ l ∧ P a = true ∧ t a = i := by
  have h := full_rounds hn P t D hD hinj hc hi
  obtain ⟨a, ha, hp⟩ := exists_of_sum_pos (f := fun a => ind (P a && decide (t a = i)))
    (l := l) (by rw [h]; exact Nat.one_pos)
  have hb : (P a && decide (t a = i)) = true := by
    cases hc : (P a && decide (t a = i)) with
    | true => rfl
    | false => rw [hc] at hp; exact absurd hp (Nat.lt_irrefl 0)
  rw [Bool.and_eq_true_iff, decide_eq_true_iff] at hb
  exact ⟨a, ha, hb⟩

end

/-! ## `Fin n` as a list -/

/-- The list `0, 1, …, n-1` in `Fin n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem mem_fins : ∀ {n : Nat} (i : Fin n), i ∈ fins n
  | 0, i => absurd i.isLt (Nat.not_lt_zero _)
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self ..
  | _ + 1, ⟨i + 1, h⟩ =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, mem_fins _, rfl⟩)

theorem nodup_fins : ∀ n, (fins n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    show (0 :: (fins n).map Fin.succ).Nodup
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map (nodup_fins n) fun a b e => ?_⟩
    · obtain ⟨b, _, e⟩ := List.mem_map.mp h
      exact absurd (congrArg Fin.val e) (Nat.succ_ne_zero _)
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val e))

theorem length_fins : ∀ n, (fins n).length = n
  | 0 => rfl
  | n + 1 => by show ((fins n).map Fin.succ).length + 1 = n + 1; rw [List.length_map, length_fins n]

end QldpcHolonomy
