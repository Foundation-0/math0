import LubellRigidity.Arith
/-!
# Subsets of `Fin n`, finite sums, cardinalities
-/

namespace LubellRigidity

/-! ## Sums over lists -/

/-- The sum of `f` over a list. -/
def tot {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + tot f l

section Tot
variable {α β : Type}

theorem tot_le {f g : α → Nat} : ∀ {l : List α}, (∀ x, x ∈ l → f x ≤ g x) → tot f l ≤ tot g l
  | [], _ => Nat.le_refl 0
  | x :: _, h => Nat.add_le_add (h x List.mem_cons_self)
      (tot_le fun y hy => h y (List.mem_cons_of_mem x hy))

theorem tot_congr {f g : α → Nat} : ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → tot f l = tot g l
  | [], _ => rfl
  | x :: l, h => by
    show f x + tot f l = g x + tot g l
    rw [h x List.mem_cons_self, tot_congr fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem tot_mul (c : Nat) (f : α → Nat) : ∀ l, tot (fun x => c * f x) l = c * tot f l
  | [] => rfl
  | x :: l => by
    show c * f x + tot (fun x => c * f x) l = c * (f x + tot f l)
    rw [tot_mul c f l, Nat.mul_add]

theorem tot_add (f g : α → Nat) : ∀ l, tot (fun x => f x + g x) l = tot f l + tot g l
  | [] => rfl
  | x :: l => by
    show f x + g x + tot (fun x => f x + g x) l = f x + tot f l + (g x + tot g l)
    rw [tot_add f g l]; lin []

theorem tot_zero : ∀ l : List α, tot (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + tot (fun _ => 0) l = 0; rw [tot_zero l]

theorem tot_const (c : Nat) : ∀ l : List α, tot (fun _ => c) l = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => by
    show c + tot (fun _ => c) l = (l.length + 1) * c
    rw [tot_const c l, Nat.succ_mul, Nat.add_comm]

theorem tot_append (f : α → Nat) : ∀ l₁ l₂ : List α, tot f (l₁ ++ l₂) = tot f l₁ + tot f l₂
  | [], l₂ => (Nat.zero_add (tot f l₂)).symm
  | x :: l₁, l₂ => by
    show f x + tot f (l₁ ++ l₂) = f x + tot f l₁ + tot f l₂
    rw [tot_append f l₁ l₂, Nat.add_assoc]

theorem tot_map (f : β → Nat) (g : α → β) : ∀ l, tot f (l.map g) = tot (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by
    show f (g x) + tot f (l.map g) = f (g x) + tot (fun x => f (g x)) l
    rw [tot_map f g l]

theorem tot_filter (f : α → Nat) (p : α → Bool) :
    ∀ l, tot f (l.filter p) = tot (fun x => (p x).toNat * f x) l
  | [] => rfl
  | x :: l => by
    show _ = (p x).toNat * f x + tot (fun x => (p x).toNat * f x) l
    rw [← tot_filter f p l, List.filter_cons]
    cases p x
    · show tot f (l.filter p) = 0 * f x + tot f (l.filter p)
      rw [Nat.zero_mul, Nat.zero_add]
    · show f x + tot f (l.filter p) = 1 * f x + tot f (l.filter p)
      rw [Nat.one_mul]

theorem tot_split (f : α → Nat) (p : α → Bool) (l : List α) :
    tot f l = tot f (l.filter p) + tot f (l.filter fun x => !p x) := by
  rw [tot_filter, tot_filter, ← tot_add]
  refine tot_congr fun x _ => ?_
  cases p x
  · show f x = 0 * f x + 1 * f x; rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  · show f x = 1 * f x + 0 * f x; rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul]

theorem tot_comm (h : α → β → Nat) (l₂ : List β) :
    ∀ l₁ : List α, tot (fun x => tot (h x) l₂) l₁ = tot (fun y => tot (fun x => h x y) l₁) l₂
  | [] => (tot_zero l₂).symm
  | x :: l₁ => by
    show tot (h x) l₂ + tot (fun x => tot (h x) l₂) l₁ = tot (fun y => h x y + tot (fun x => h x y) l₁) l₂
    rw [tot_comm h l₂ l₁, tot_add]

theorem tot_eq_zero {f : α → Nat} {l : List α} (h : ∀ x, x ∈ l → f x = 0) : tot f l = 0 := by
  rw [tot_congr h, tot_zero]

theorem le_tot (f : α → Nat) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ tot f l
  | y :: l, x, h => by
    show f x ≤ f y + tot f l
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_tot f h) (Nat.le_add_left _ _)

/-- A duplicate-free list picks out one member exactly once. -/
theorem tot_point [DecidableEq α] (f : α → Nat) (x : α) : ∀ {l : List α}, l.Nodup → x ∈ l →
    tot (fun y => (decide (y = x)).toNat * f y) l = f x
  | y :: l, h, hx => by
    show (decide (y = x)).toNat * f y + tot _ l = f x
    have hn := List.nodup_cons.1 h
    by_cases hy : y = x
    · rw [tot_eq_zero fun i hi => ?_, decide_eq_true hy, hy]
      · exact Nat.one_mul _
      · rw [decide_eq_false fun e => hn.1 (by rw [hy, ← e]; exact hi)]; exact Nat.zero_mul _
    · rw [decide_eq_false hy, tot_point f x hn.2 ((List.mem_cons.1 hx).elim (fun e => absurd e.symm hy) id)]
      show 0 * f y + f x = f x
      rw [Nat.zero_mul, Nat.zero_add]

/-- Taking one member out of a duplicate-free list. -/
theorem tot_remove [DecidableEq α] (f : α → Nat) {x : α} {l : List α} (h : l.Nodup) (hx : x ∈ l) :
    tot f l = f x + tot f (l.filter fun y => !decide (y = x)) := by
  rw [tot_split f (fun y => decide (y = x)), tot_filter, tot_point f x h hx]

theorem mem_remove [DecidableEq α] {x y : α} {l : List α} :
    y ∈ l.filter (fun y => !decide (y = x)) ↔ y ∈ l ∧ y ≠ x := by
  rw [List.mem_filter]
  refine and_congr_right fun _ => ⟨fun h e => ?_, fun h => ?_⟩
  · rw [decide_eq_true e] at h; exact absurd h (by decide)
  · rw [decide_eq_false h]; rfl

/-- Two duplicate-free lists with the same members have the same sum. -/
theorem tot_eq_of_mem [DecidableEq α] (f : α → Nat) : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → tot f l₁ = tot f l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 List.mem_cons_self) List.not_mem_nil
  | x :: l₁, l₂, h₁, h₂, h => by
    have hn := List.nodup_cons.1 h₁
    rw [tot_remove f h₂ ((h x).1 List.mem_cons_self)]
    show f x + tot f l₁ = _
    rw [tot_eq_of_mem f hn.2 (List.Pairwise.filter _ h₂) fun y => ?_]
    rw [mem_remove, ← h y, List.mem_cons]
    constructor
    · intro hy; exact ⟨Or.inr hy, fun e => hn.1 (e ▸ hy)⟩
    · rintro ⟨rfl | hy, hne⟩
      · exact absurd rfl hne
      · exact hy

end Tot

/-! ## Subsets -/

/-- A subset of `{0, ..., n-1}`, given by its membership test. -/
abbrev Sub (n : Nat) := Fin n → Bool

variable {n : Nat}

instance : DecidableEq (Sub n) := fun X Y =>
  if h : ∀ i, X i = Y i then isTrue (funext h) else isFalse fun e => h fun i => congrFun e i

/-- Inclusion. -/
def Le (X Y : Sub n) : Prop := ∀ i, X i = true → Y i = true

/-- Strict inclusion. -/
def Lt (X Y : Sub n) : Prop := Le X Y ∧ ¬ Le Y X

instance (X Y : Sub n) : Decidable (Le X Y) := inferInstanceAs (Decidable (∀ i, X i = true → Y i = true))
instance (X Y : Sub n) : Decidable (Lt X Y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The empty set. -/
def empty (n : Nat) : Sub n := fun _ => false
/-- The full ground set. -/
def full (n : Nat) : Sub n := fun _ => true
/-- Complement. -/
def compl (X : Sub n) : Sub n := fun i => !X i
/-- `diff Y X` is the set difference `Y \ X`. -/
def diff (Y X : Sub n) : Sub n := fun i => Y i && !X i
/-- The number of elements. -/
def card (X : Sub n) : Nat := (List.finRange n).countP X

theorem Le.refl (X : Sub n) : Le X X := fun _ h => h
theorem Le.trans {X Y Z : Sub n} (h : Le X Y) (g : Le Y Z) : Le X Z := fun i hi => g i (h i hi)
theorem Le.antisymm {X Y : Sub n} (h : Le X Y) (g : Le Y X) : X = Y :=
  funext fun i => Bool.eq_iff_iff.2 ⟨h i, g i⟩
theorem Le.lt_of_ne {X Y : Sub n} (h : Le X Y) (g : X ≠ Y) : Lt X Y := ⟨h, fun k => g (h.antisymm k)⟩
theorem Lt.ne {X Y : Sub n} (h : Lt X Y) : X ≠ Y := fun e => h.2 (e ▸ Le.refl X)
theorem Lt.trans_le {X Y Z : Sub n} (h : Lt X Y) (g : Le Y Z) : Lt X Z :=
  ⟨h.1.trans g, fun k => h.2 (g.trans k)⟩
theorem Le.trans_lt {X Y Z : Sub n} (h : Le X Y) (g : Lt Y Z) : Lt X Z :=
  ⟨h.trans g.1, fun k => g.2 (k.trans h)⟩
theorem empty_le (X : Sub n) : Le (empty n) X := fun _ h => absurd h Bool.false_ne_true
theorem le_full (X : Sub n) : Le X (full n) := fun _ _ => rfl

theorem diff_le (Y X : Sub n) : Le (diff Y X) Y := fun _ h => (Bool.and_eq_true_iff.1 h).1

theorem mem_diff {Y X : Sub n} {i : Fin n} : diff Y X i = true ↔ Y i = true ∧ X i = false := by
  show (Y i && !X i) = true ↔ _
  cases Y i <;> cases X i <;> decide

/-! ## Cardinalities -/

theorem countP_eq_tot {α : Type} (p : α → Bool) : ∀ l, List.countP p l = tot (fun x => (p x).toNat) l
  | [] => rfl
  | x :: l => by
    show _ = (p x).toNat + tot _ l
    rw [List.countP_cons, countP_eq_tot p l, Nat.add_comm]
    cases p x <;> rfl

theorem card_eq_tot (X : Sub n) : card X = tot (fun i => (X i).toNat) (List.finRange n) :=
  countP_eq_tot X _

/-- Pointwise additivity gives additivity of cardinalities. -/
theorem card_add {X Y Z : Sub n} (h : ∀ i, (Z i).toNat = (X i).toNat + (Y i).toNat) :
    card Z = card X + card Y := by
  rw [card_eq_tot, card_eq_tot, card_eq_tot, ← tot_add]
  exact tot_congr fun i _ => h i

theorem card_diff {X Y : Sub n} (h : Le X Y) : card X + card (diff Y X) = card Y := by
  refine (card_add fun i => ?_).symm
  have := h i
  show (Y i).toNat = (X i).toNat + (Y i && !X i).toNat
  revert this
  cases Y i <;> cases X i <;> decide

theorem card_compl (X : Sub n) : card X + card (compl X) = n := by
  have h : card (full n) = card X + card (compl X) := card_add fun i => by
    show true.toNat = (X i).toNat + (!X i).toNat
    cases X i <;> rfl
  rw [← h, card_eq_tot]
  show tot (fun _ => 1) (List.finRange n) = n
  rw [tot_const, List.length_finRange, Nat.mul_one]

theorem card_le {X Y : Sub n} (h : Le X Y) : card X ≤ card Y := by
  rw [← card_diff h]; exact Nat.le_add_right _ _

theorem card_pos {X : Sub n} {i : Fin n} (h : X i = true) : 1 ≤ card X := by
  rw [card_eq_tot]
  have := le_tot (fun i => (X i).toNat) (List.mem_finRange i)
  simp only [h] at this
  exact this

theorem eq_empty_of_card {X : Sub n} (h : card X = 0) : X = empty n := funext fun i => by
  cases hi : X i
  · rfl
  · have := card_pos hi; rw [h] at this; exact absurd this (Nat.not_succ_le_zero 0)

theorem card_empty : card (empty n) = 0 := by
  rw [card_eq_tot]; exact tot_zero _

theorem card_full : card (full n) = n := by
  have := card_compl (full n)
  rwa [show compl (full n) = empty n from rfl, card_empty] at this

theorem Lt.card_lt {X Y : Sub n} (h : Lt X Y) : card X < card Y := by
  have e := card_diff h.1
  have : card (diff Y X) ≠ 0 := fun h0 => h.2 fun i hi => by
    have := congrFun (eq_empty_of_card h0) i
    have h2 : (Y i && !X i) = false := this
    rw [hi] at h2
    cases hx : X i
    · rw [hx] at h2; exact absurd h2 (by decide)
    · rfl
  lin [Nat.le_of_eq e, Nat.pos_of_ne_zero this]

theorem exists_mem_of_card {X : Sub n} (h : 1 ≤ card X) : ∃ i, X i = true := by
  cases hl : (List.finRange n).filter X with
  | nil =>
    have : card X = 0 := by
      show List.countP X _ = 0
      rw [List.countP_eq_length_filter, hl]; rfl
    rw [this] at h; exact absurd h (Nat.not_succ_le_zero 0)
  | cons i l =>
    have : i ∈ (List.finRange n).filter X := by rw [hl]; exact List.mem_cons_self
    exact ⟨i, (List.mem_filter.1 this).2⟩

theorem ne_empty_iff {X : Sub n} : X ≠ empty n ↔ 1 ≤ card X :=
  ⟨fun h => Nat.pos_of_ne_zero fun e => h (eq_empty_of_card e),
   fun h e => by rw [e, card_empty] at h; exact absurd h (Nat.not_succ_le_zero 0)⟩

theorem ne_full_iff {X : Sub n} : X ≠ full n ↔ 1 ≤ card (compl X) := by
  rw [← ne_empty_iff]
  refine not_congr ⟨fun h => h ▸ rfl, fun h => funext fun i => ?_⟩
  have : (!X i) = false := congrFun h i
  show X i = true
  revert this
  cases X i <;> decide

/-! ## Singletons -/

/-- The set `{x}`. -/
def single (x : Fin n) : Sub n := fun i => decide (i = x)

theorem single_self (x : Fin n) : single x x = true := decide_eq_true rfl

theorem eq_of_single {x i : Fin n} (h : single x i = true) : i = x := of_decide_eq_true h

theorem single_le {x : Fin n} {X : Sub n} (h : X x = true) : Le (single x) X :=
  fun i hi => by rw [eq_of_single hi]; exact h

theorem tot_single {α : Type} [DecidableEq α] (x : α) :
    ∀ {l : List α}, l.Nodup → tot (fun i => (decide (i = x)).toNat) l ≤ 1
  | [], _ => Nat.zero_le 1
  | y :: l, h => by
    show (decide (y = x)).toNat + tot _ l ≤ 1
    have hn := List.nodup_cons.1 h
    by_cases hy : y = x
    · rw [tot_eq_zero fun i hi => ?_, decide_eq_true hy]
      · exact Nat.le_refl 1
      · rw [decide_eq_false fun e => hn.1 (by rw [hy, ← e]; exact hi)]; rfl
    · rw [decide_eq_false hy]
      show 0 + _ ≤ 1
      rw [Nat.zero_add]; exact tot_single x hn.2

theorem card_single (x : Fin n) : card (single x) = 1 := by
  refine Nat.le_antisymm ?_ (card_pos (single_self x))
  rw [card_eq_tot]
  exact tot_single x (List.nodup_finRange n)

theorem eq_single_of_card {X : Sub n} (h : card X = 1) : ∃ x, X x = true ∧ X = single x := by
  obtain ⟨x, hx⟩ := exists_mem_of_card (Nat.le_of_eq h.symm)
  refine ⟨x, hx, ?_⟩
  by_cases e : single x = X
  · exact e.symm
  · have := ((single_le hx).lt_of_ne e).card_lt
    rw [h, card_single] at this
    exact absurd this (Nat.lt_irrefl 1)

/-- Removing one element lowers the cardinality by one. -/
theorem card_erase {Y : Sub n} {x : Fin n} (h : Y x = true) :
    card Y = card (diff Y (single x)) + 1 := by
  rw [← card_diff (single_le h), card_single, Nat.add_comm]

end LubellRigidity
