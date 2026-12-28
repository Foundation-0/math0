/-!
# Finite types, cardinality of subsets, finite sums, extreme values

A subset of a type is a predicate `α → Prop`. A finite type is a type with a duplicate-free list of
all its elements. This file contains the counting tools used everywhere else.
-/

namespace FiniteGroupsSylow

universe u v w

/-- A finite type: a list without repetition that contains every element. -/
class Fintype (α : Type u) where
  /-- All elements. -/
  elems : List α
  /-- No element is listed twice. -/
  nodup : elems.Nodup
  /-- Every element is listed. -/
  complete : ∀ x, x ∈ elems

open Classical in
/-- The number of elements of a subset of a finite type. -/
noncomputable def card {α : Type u} [Fintype α] (s : α → Prop) : Nat :=
  ((Fintype.elems (α := α)).filter fun x => decide (s x)).length

/-- The number of elements of a finite type. -/
def size (α : Type u) [Fintype α] : Nat := (Fintype.elems (α := α)).length

/-- The image of a list without repetition under a map that is injective on it. -/
theorem nodup_map_of_inj {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : l.Nodup)
    (hf : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 fun x y hx hy => hf x y (.tail _ hx) (.tail _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (hf b a (.tail _ hb) (.head _) e ▸ hb)

/-- An injective image without repetition comes from a list without repetition. -/
theorem nodup_of_map {α : Type u} {β : Type v} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    l.Nodup :=
  (List.pairwise_map.1 h).imp fun hne e => hne (congrArg f e)

section Card

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- Every subset of a finite type can be listed without repetition. -/
theorem exists_list (s : α → Prop) : ∃ l : List α, l.Nodup ∧ l.length = card s ∧ ∀ x, x ∈ l ↔ s x := by
  classical
  refine ⟨(Fintype.elems (α := α)).filter fun x => decide (s x),
    List.Pairwise.filter _ Fintype.nodup, rfl, fun x => ?_⟩
  simp [List.mem_filter, Fintype.complete x]

/-- A list of distinct members of `s` is not longer than `card s`. -/
theorem length_le_card {s : α → Prop} {l : List α} (h : l.Nodup) (hs : ∀ x, x ∈ l → s x) :
    l.length ≤ card s := by
  obtain ⟨m, _, hl, hm⟩ := exists_list s
  exact hl ▸ h.length_le_of_subset fun x hx => (hm x).2 (hs x hx)

/-- A list that contains every member of `s` has at least `card s` entries. -/
theorem card_le_length {s : α → Prop} {l : List α} (hs : ∀ x, s x → x ∈ l) :
    card s ≤ l.length := by
  obtain ⟨m, hn, hl, hm⟩ := exists_list s
  exact hl ▸ hn.length_le_of_subset fun x hx => hs x ((hm x).1 hx)

/-- Counting a subset through a duplicate-free list of its members. -/
theorem card_eq_length {s : α → Prop} {l : List α} (h : l.Nodup) (hs : ∀ x, x ∈ l ↔ s x) :
    card s = l.length :=
  Nat.le_antisymm (card_le_length fun x => (hs x).2) (length_le_card h fun x => (hs x).1)

theorem card_mono {s t : α → Prop} (h : ∀ x, s x → t x) : card s ≤ card t := by
  obtain ⟨m, hn, hl, hm⟩ := exists_list s
  exact hl ▸ length_le_card hn fun x hx => h x ((hm x).1 hx)

theorem card_congr {s t : α → Prop} (h : ∀ x, s x ↔ t x) : card s = card t :=
  Nat.le_antisymm (card_mono fun x => (h x).1) (card_mono fun x => (h x).2)

/-- A map that is injective on `s` and sends `s` into `t` gives `card s ≤ card t`. -/
theorem card_le_of_inj {s : α → Prop} {t : β → Prop} (f : α → β) (hm : ∀ x, s x → t (f x))
    (hf : ∀ x y, s x → s y → f x = f y → x = y) : card s ≤ card t := by
  obtain ⟨l, hn, hl, hs⟩ := exists_list s
  rw [← hl, ← List.length_map (f := f)]
  refine length_le_card (nodup_map_of_inj hn fun x y hx hy => hf x y ((hs x).1 hx) ((hs y).1 hy)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hm x ((hs x).1 hx)

/-- An injective relation out of `s` into `t` gives `card s ≤ card t`. -/
theorem card_le_of_rel {s : α → Prop} {t : β → Prop} (R : α → β → Prop)
    (hm : ∀ x, s x → ∃ y, t y ∧ R x y)
    (hf : ∀ x x' y, s x → s x' → R x y → R x' y → x = x') : card s ≤ card t := by
  classical
  by_cases hs : ∃ x, s x
  · obtain ⟨x₀, h₀⟩ := hs
    obtain ⟨y₀, -⟩ := hm x₀ h₀
    let f : α → β := fun x => if h : ∃ y, t y ∧ R x y then h.choose else y₀
    have hfs : ∀ x, s x → t (f x) ∧ R x (f x) := by
      intro x hx
      have h := hm x hx
      simp only [f, h, ↓reduceDIte]
      exact h.choose_spec
    refine card_le_of_inj f (fun x hx => (hfs x hx).1) fun x x' hx hx' e => ?_
    exact hf x x' (f x) hx hx' (hfs x hx).2 (e ▸ (hfs x' hx').2)
  · have := card_le_length (s := s) (l := []) fun x hx => absurd ⟨x, hx⟩ hs
    exact Nat.le_trans this (Nat.zero_le _)

theorem card_empty {s : α → Prop} (h : ∀ x, ¬ s x) : card s = 0 :=
  Nat.le_zero.1 (card_le_length (l := []) fun x hx => absurd hx (h x))

theorem card_pos {s : α → Prop} : 0 < card s ↔ ∃ x, s x := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact absurd (card_empty fun x hx => hn ⟨x, hx⟩) (Nat.pos_iff_ne_zero.1 h)
  · rintro ⟨x, hx⟩
    exact length_le_card (l := [x]) (by simp) (by simpa using hx)

theorem card_univ : card (fun _ : α => True) = size α :=
  card_eq_length Fintype.nodup fun x => ⟨fun _ => trivial, fun _ => Fintype.complete x⟩

theorem card_le_size (s : α → Prop) : card s ≤ size α :=
  card_univ (α := α) ▸ card_mono fun _ _ => trivial

/-- Splitting a subset along a predicate. -/
theorem card_split (s p : α → Prop) :
    card s = card (fun x => s x ∧ p x) + card (fun x => s x ∧ ¬ p x) := by
  obtain ⟨l, hn, hl, hs⟩ := exists_list fun x => s x ∧ p x
  obtain ⟨m, hn', hl', hs'⟩ := exists_list fun x => s x ∧ ¬ p x
  rw [← hl, ← hl', ← List.length_append]
  refine card_eq_length (List.nodup_append.2 ⟨hn, hn', ?_⟩) fun x => ?_
  · rintro a ha b hb rfl
    exact ((hs' a).1 hb).2 ((hs a).1 ha).2
  · rw [List.mem_append, hs, hs']
    exact ⟨fun h => h.elim And.left And.left, fun h => (Classical.em (p x)).elim
      (fun hp => .inl ⟨h, hp⟩) fun hp => .inr ⟨h, hp⟩⟩

/-- The size of a disjoint union. -/
theorem card_or_disjoint {s t : α → Prop} (h : ∀ x, s x → ¬ t x) :
    card (fun x => s x ∨ t x) = card s + card t := by
  rw [card_split (fun x => s x ∨ t x) s]
  congr 1
  · exact card_congr fun x => ⟨And.right, fun hx => ⟨.inl hx, hx⟩⟩
  · exact card_congr fun x => ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨.inr hx, fun hs => h x hs hx⟩⟩

/-- A subset and its complement. -/
theorem card_compl (s : α → Prop) : card s + card (fun x => ¬ s x) = size α := by
  rw [← card_univ, card_split (fun _ => True) s]
  congr 1 <;> exact card_congr fun x => by simp

theorem card_eq_one (a : α) : card (fun x => x = a) = 1 :=
  card_eq_length (l := [a]) (by simp) (by simp)

theorem card_insert {s : α → Prop} {a : α} (h : ¬ s a) :
    card (fun x => s x ∨ x = a) = card s + 1 := by
  rw [card_or_disjoint (t := fun x => x = a) fun x hx (e : x = a) => h (e ▸ hx), card_eq_one]

theorem card_erase {s : α → Prop} {a : α} (h : s a) :
    card (fun x => s x ∧ x ≠ a) + 1 = card s := by
  rw [← card_insert (s := fun x => s x ∧ x ≠ a) (a := a) fun hx => hx.2 rfl]
  exact card_congr fun x => ⟨fun hx => hx.elim And.left (· ▸ h), fun hx =>
    (Classical.em (x = a)).elim .inr fun e => .inl ⟨hx, e⟩⟩

/-- A proper subset is smaller. -/
theorem card_lt {s t : α → Prop} (h : ∀ x, s x → t x) {a : α} (ha : t a) (hs : ¬ s a) :
    card s < card t := by
  rw [← card_erase ha]
  exact Nat.lt_succ_of_le (card_mono fun x hx => ⟨h x hx, fun e => hs (e ▸ hx)⟩)

/-- A subset of full size is everything. -/
theorem eq_of_card_le {s t : α → Prop} (h : ∀ x, s x → t x) (hc : card t ≤ card s) :
    ∀ x, t x → s x := by
  intro x hx
  apply Classical.byContradiction
  intro hs
  exact absurd (card_lt h hx hs) (Nat.not_lt.2 hc)

/-- At most one member. -/
theorem card_le_one {s : α → Prop} (h : ∀ x y, s x → s y → x = y) : card s ≤ 1 := by
  by_cases hs : ∃ a, s a
  · obtain ⟨a, ha⟩ := hs
    exact card_eq_one a ▸ card_mono fun x hx => h x a hx ha
  · rw [card_empty fun x hx => hs ⟨x, hx⟩]; exact Nat.zero_le _

end Card

/-! ## Instances -/

instance (n : Nat) : Fintype (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem size_fin (n : Nat) : size (Fin n) = n := List.length_finRange

instance : Fintype Bool := ⟨[false, true], by decide, by decide⟩

/-- Pairs over two finite types. -/
instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α × β) where
  elems := (Fintype.elems (α := α)).flatMap fun a => (Fintype.elems (α := β)).map fun b => (a, b)
  nodup := by
    refine List.pairwise_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · exact nodup_map_of_inj Fintype.nodup fun x y _ _ e => (Prod.mk.inj e).2
    · refine (Fintype.nodup (α := α)).imp fun {a b} hab x hx y hy e => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hab (Prod.mk.inj e).1
  complete := fun ⟨a, b⟩ => List.mem_flatMap.2
    ⟨a, Fintype.complete a, List.mem_map.2 ⟨b, Fintype.complete b, rfl⟩⟩

/-- Disjoint unions of two finite types. -/
instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α ⊕ β) where
  elems := (Fintype.elems (α := α)).map .inl ++ (Fintype.elems (α := β)).map .inr
  nodup := by
    refine List.nodup_append.2 ⟨nodup_map_of_inj Fintype.nodup fun x y _ _ e => Sum.inl.inj e,
      nodup_map_of_inj Fintype.nodup fun x y _ _ e => Sum.inr.inj e, ?_⟩
    intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    cases e
  complete := fun
    | .inl a => List.mem_append.2 (.inl (List.mem_map_of_mem (Fintype.complete a)))
    | .inr b => List.mem_append.2 (.inr (List.mem_map_of_mem (Fintype.complete b)))

/-- A subtype of a finite type is finite. -/
noncomputable instance {α : Type u} [Fintype α] (p : α → Prop) : Fintype {x // p x} where
  elems := by
    classical
    exact (Fintype.elems (α := α)).filterMap fun x => if h : p x then some ⟨x, h⟩ else none
  nodup := by
    classical
    refine List.Pairwise.filterMap _ ?_ Fintype.nodup
    intro a b hab x hx y hy e
    split at hx <;> simp at hx
    split at hy <;> simp at hy
    subst hx; subst hy
    exact hab (congrArg Subtype.val e)
  complete := by
    classical
    intro x
    exact List.mem_filterMap.2 ⟨x.1, Fintype.complete _, by simp [x.2]⟩

/-! ## Pigeonhole for colourings -/

/-- The members of a finite subset can be numbered from `0` to `card s - 1`. -/
theorem exists_numbering {α : Type u} [Fintype α] (s : α → Prop) :
    ∃ f : α → Nat, (∀ x, s x → f x < card s) ∧ ∀ x y, s x → s y → f x = f y → x = y := by
  classical
  obtain ⟨l, _, hl, hs⟩ := exists_list s
  refine ⟨fun x => l.idxOf x, fun x hx => hl ▸ List.idxOf_lt_length_of_mem ((hs x).2 hx), ?_⟩
  intro x y hx hy e
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hs x).2 hx))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hs y).2 hy))
  simp only at e
  rw [← h1, ← h2]
  simp only [e]

/-! ## Finite sums -/

/-- The sum of a natural-number function over a finite type. -/
def sum {α : Type u} [Fintype α] (f : α → Nat) : Nat := ((Fintype.elems (α := α)).map f).sum

theorem list_sum_add {α : Type u} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_mono {α : Type u} {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem list_sum_const {α : Type u} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem list_sum_mul {α : Type u} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_congr {α : Type u} {l : List α} {f g : α → Nat} (h : ∀ x, x ∈ l → f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-- Exchanging two finite sums over lists. -/
theorem list_sum_comm {α : Type u} {β : Type v} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => exact ((list_sum_const m 0).trans (Nat.mul_zero _)).symm
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, list_sum_add]

/-- Counting as a sum of zeros and ones. -/
theorem list_length_filter {α : Type u} (l : List α) (s : α → Prop) [DecidablePred s] :
    (l.filter fun x => decide (s x)).length = (l.map fun x => if s x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : s a <;> simp [h, ih] <;> omega

section Sum

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

theorem sum_add (f g : α → Nat) : sum (fun x => f x + g x) = sum f + sum g := list_sum_add _ f g

theorem sum_mono {f g : α → Nat} (h : ∀ x, f x ≤ g x) : sum f ≤ sum g :=
  list_sum_mono fun x _ => h x

theorem sum_congr {f g : α → Nat} (h : ∀ x, f x = g x) : sum f = sum g := by rw [funext h]

theorem sum_const (c : Nat) : sum (fun _ : α => c) = size α * c := list_sum_const _ c

theorem sum_mul (c : Nat) (f : α → Nat) : sum (fun x => c * f x) = c * sum f := list_sum_mul _ f c

theorem sum_comm (f : α → β → Nat) : sum (fun a => sum fun b => f a b) = sum fun b => sum fun a => f a b :=
  list_sum_comm _ _ f

open Classical in
theorem card_eq_sum (s : α → Prop) : card s = sum fun x => if s x then 1 else 0 :=
  list_length_filter _ s

/-- Double counting of a relation between two finite types. -/
theorem double_count (R : α → β → Prop) :
    sum (fun a => card fun b => R a b) = sum fun b => card fun a => R a b := by
  classical
  simp only [card_eq_sum]
  exact sum_comm _

open Classical in
/-- Summing a constant over a subset. -/
theorem sum_ite_const (s : α → Prop) (c : Nat) : sum (fun x => if s x then c else 0) = c * card s := by
  rw [card_eq_sum, ← sum_mul]
  exact sum_congr fun x => by split <;> simp

/-- A sum with a single nonzero term. -/
theorem sum_single (a : α) (f : α → Nat) (h : ∀ x, x ≠ a → f x = 0) : sum f = f a := by
  classical
  have : sum f = sum fun x => if x = a then f a else 0 := sum_congr fun x => by
    by_cases e : x = a
    · simp [e]
    · simp [e, h x e]
  rw [this, sum_ite_const, card_eq_one, Nat.mul_one]

end Sum

/-! ## Fibres of a map -/

section Fibre

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

open Classical in
/-- Summing over the fibres of a map. -/
theorem sum_fibres (f : α → β) (g : α → Nat) :
    sum g = sum fun b => sum fun a => if f a = b then g a else 0 := by
  rw [sum_comm]
  refine sum_congr fun a => ?_
  rw [sum_single (f a) (fun b => if f a = b then g a else 0) fun b h => by simp [Ne.symm h]]
  simp

/-- Counting a subset along the fibres of a map. -/
theorem card_fibres (f : α → β) (s : α → Prop) :
    card s = sum fun b => card fun a => s a ∧ f a = b := by
  classical
  rw [card_eq_sum, sum_fibres f]
  refine sum_congr fun b => ?_
  rw [card_eq_sum]
  exact sum_congr fun a => by by_cases h : f a = b <;> by_cases h' : s a <;> simp [h, h']

theorem sum_one_eq_card (s : α → Prop) (f : α → Nat) (c : Nat) (h1 : ∀ x, s x → f x = c)
    (h0 : ∀ x, ¬ s x → f x = 0) : sum f = c * card s := by
  classical
  rw [← sum_ite_const]
  exact sum_congr fun x => by by_cases h : s x <;> simp [h, h1, h0]

/-- When all fibres over `t` have `k` elements, the preimage of `t` has `k * card t` elements. -/
theorem card_preimage (f : α → β) (t : β → Prop) (k : Nat)
    (h : ∀ b, t b → card (fun a => f a = b) = k) : card (fun a => t (f a)) = k * card t := by
  rw [card_fibres f]
  refine sum_one_eq_card t _ k (fun b hb => ?_) fun b hb => ?_
  · rw [← h b hb]
    exact card_congr fun a => ⟨And.right, fun e => ⟨e ▸ hb, e⟩⟩
  · exact card_empty fun a ha => hb (ha.2 ▸ ha.1)

/-- Counting through a map that is injective and has image `t`. -/
theorem card_eq_of_bij {s : α → Prop} {t : β → Prop} (f : α → β) (hm : ∀ x, s x → t (f x))
    (hi : ∀ x y, s x → s y → f x = f y → x = y) (hs : ∀ y, t y → ∃ x, s x ∧ f x = y) :
    card s = card t :=
  Nat.le_antisymm (card_le_of_inj f hm hi)
    (card_le_of_rel (fun y x => s x ∧ f x = y)
      (fun y hy => (hs y hy).elim fun x hx => ⟨x, hx.1, hx⟩)
      fun _ _ _ _ _ h h' => h.2.symm.trans h'.2)

theorem size_eq_of_bij (f : α → β) (hi : ∀ x y, f x = f y → x = y) (hs : ∀ y, ∃ x, f x = y) :
    size α = size β := by
  rw [← card_univ, ← card_univ]
  exact card_eq_of_bij f (fun _ _ => trivial) (fun x y _ _ => hi x y)
    fun y _ => (hs y).elim fun x hx => ⟨x, trivial, hx⟩

/-- The image of an injective map has as many elements as the source. -/
theorem card_image_eq_size {t : β → Prop} (f : α → β) (hi : ∀ x y, f x = f y → x = y)
    (hs : ∀ y, t y ↔ ∃ x, f x = y) : card t = size α := by
  rw [← card_univ]
  exact (card_eq_of_bij f (fun x _ => (hs _).2 ⟨x, rfl⟩) (fun x y _ _ => hi x y)
    fun y hy => ((hs y).1 hy).elim fun x hx => ⟨x, trivial, hx⟩).symm

theorem size_le_of_inj (f : α → β) (hi : ∀ x y, f x = f y → x = y) : size α ≤ size β := by
  rw [← card_univ, ← card_univ]
  exact card_le_of_inj f (fun _ _ => trivial) fun x y _ _ => hi x y

/-- An injective map between finite types of equal size is onto. -/
theorem surj_of_inj (f : α → β) (hi : ∀ x y, f x = f y → x = y) (h : size β ≤ size α) (y : β) :
    ∃ x, f x = y := by
  have h1 : card (fun y => ∃ x, f x = y) = size α := card_image_eq_size f hi fun _ => Iff.rfl
  exact eq_of_card_le (s := fun y => ∃ x, f x = y) (t := fun _ => True) (fun _ _ => trivial)
    (by rw [h1, card_univ]; exact h) y trivial

/-- The size of a subtype. -/
theorem size_subtype (p : α → Prop) : size {x // p x} = card p :=
  (card_image_eq_size Subtype.val (fun _ _ => Subtype.ext)
    fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨x, h⟩ => h ▸ x.2⟩).symm

/-- Two sums whose terms agree modulo `p` agree modulo `p`. -/
theorem sum_mod_congr {p : Nat} {f g : α → Nat} (h : ∀ x, f x % p = g x % p) :
    sum f % p = sum g % p := by
  unfold sum
  induction Fintype.elems (α := α) with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.add_mod, h a, ih, ← Nat.add_mod]

end Fibre

theorem size_pos {α : Type u} [Fintype α] (a : α) : 0 < size α := by
  rw [← card_univ]; exact card_pos.2 ⟨a, trivial⟩

/-- A type with one element has size one. -/
theorem size_eq_one_iff {α : Type u} [Fintype α] (a : α) : size α = 1 ↔ ∀ x, x = a := by
  constructor
  · intro h x
    refine eq_of_card_le (s := fun x => x = a) (t := fun _ => True) (fun _ _ => trivial) ?_ x trivial
    rw [card_univ, card_eq_one, h]; exact Nat.le_refl _
  · intro h
    rw [← card_univ, ← card_eq_one a]
    exact card_congr fun x => ⟨fun _ => h x, fun _ => trivial⟩

/-! ## Counting with a computable filter -/

/-- The number of elements with a decidable property, as a program. -/
def count {α : Type u} [Fintype α] (s : α → Prop) [DecidablePred s] : Nat :=
  ((Fintype.elems (α := α)).filter fun x => decide (s x)).length

theorem card_eq_count {α : Type u} [Fintype α] (s : α → Prop) [DecidablePred s] :
    card s = count s := by
  refine card_eq_length (List.Pairwise.filter _ Fintype.nodup) fun x => ?_
  simp [List.mem_filter, Fintype.complete x]

/-! ## Images and subsets of finite types -/

/-- The image of a finite type under an onto map is finite. -/
@[instance_reducible] noncomputable def Fintype.ofSurjective {α : Type u} {β : Type v} [Fintype α] (f : α → β)
    (hf : ∀ y, ∃ x, f x = y) : Fintype β := by
  have h : ∀ l : List α, ∃ m : List β, m.Nodup ∧ ∀ y, y ∈ m ↔ ∃ x, x ∈ l ∧ f x = y := by
    intro l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, by simp⟩
    | cons a l ih =>
      obtain ⟨m, hn, hm⟩ := ih
      by_cases h : f a ∈ m
      · refine ⟨m, hn, fun y => ⟨fun hy => ?_, ?_⟩⟩
        · obtain ⟨x, hx, e⟩ := (hm y).1 hy
          exact ⟨x, .tail _ hx, e⟩
        · rintro ⟨x, hx, rfl⟩
          cases hx with
          | head => exact h
          | tail _ hx => exact (hm _).2 ⟨x, hx, rfl⟩
      · refine ⟨f a :: m, List.nodup_cons.2 ⟨h, hn⟩, fun y => ?_⟩
        simp only [List.mem_cons, hm]
        constructor
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨a, .inl rfl, rfl⟩
          · exact ⟨x, .inr hx, rfl⟩
        · rintro ⟨x, rfl | hx, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨x, hx, rfl⟩
  exact ⟨(h Fintype.elems).choose, (h Fintype.elems).choose_spec.1, fun y =>
    ((h Fintype.elems).choose_spec.2 y).2 ((hf y).elim fun x hx => ⟨x, Fintype.complete x, hx⟩)⟩

noncomputable instance {α : Type u} [Fintype α] (r : Setoid α) : Fintype (Quotient r) :=
  .ofSurjective (Quotient.mk r) fun y => Quotient.exists_rep y

/-- A type that injects into a finite type is finite. -/
@[instance_reducible] noncomputable def Fintype.ofInjective {α : Type u} {β : Type v} [Fintype β] (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) : Fintype α :=
  .ofSurjective (α := {y : β // ∃ x, f x = y}) (fun y => y.2.choose)
    fun x => ⟨⟨f x, x, rfl⟩, hf _ _ (Exists.choose_spec (⟨x, rfl⟩ : ∃ x', f x' = f x))⟩

/-! ## Tuples and functions -/

/-- Lists of a fixed length. -/
abbrev Tuple (α : Type u) (n : Nat) : Type u := {l : List α // l.length = n}

/-- All lists of length `n`. -/
def allLists (α : Type u) [Fintype α] : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (Fintype.elems (α := α)).flatMap fun a => (allLists α n).map (a :: ·)

theorem allLists_nodup (α : Type u) [Fintype α] (n : Nat) : (allLists α n).Nodup := by
  induction n with
  | zero => simp [allLists]
  | succ n ih =>
    refine List.pairwise_flatMap.2 ⟨fun a _ => nodup_map_of_inj ih fun x y _ _ e => (List.cons.inj e).2, ?_⟩
    refine (Fintype.nodup (α := α)).imp fun {a b} hab x hx y hy e => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact hab (List.cons.inj e).1

theorem mem_allLists {α : Type u} [Fintype α] {n : Nat} {l : List α} :
    l ∈ allLists α n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [allLists]
  | succ n ih =>
    cases l with
    | nil => simp [allLists]
    | cons a l => simp [allLists, Fintype.complete a, ih]

theorem allLists_length (α : Type u) [Fintype α] (n : Nat) : (allLists α n).length = size α ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allLists, List.length_flatMap, List.length_map, ih]
    rw [list_sum_const, Nat.pow_succ, Nat.mul_comm]; rfl

instance {α : Type u} [Fintype α] (n : Nat) : Fintype (Tuple α n) where
  elems := (allLists α n).pmap Subtype.mk fun _ h => mem_allLists.1 h
  nodup := List.Pairwise.pmap (allLists_nodup α n) _ fun _ _ _ _ h e => h (congrArg Subtype.val e)
  complete x := List.mem_pmap.2 ⟨x.1, mem_allLists.2 x.2, rfl⟩

theorem size_tuple (α : Type u) [Fintype α] (n : Nat) : size (Tuple α n) = size α ^ n := by
  rw [← allLists_length]; exact List.length_pmap (H := fun _ h => mem_allLists.1 h)

theorem map_elems_injective {α : Type u} {β : Type v} [Fintype α] (f g : α → β)
    (h : (Fintype.elems (α := α)).map f = (Fintype.elems (α := α)).map g) : f = g :=
  funext fun x => List.map_inj_left.1 h x (Fintype.complete x)

/-- Functions between finite types. -/
noncomputable instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α → β) :=
  .ofInjective (β := Tuple β (size α)) (fun f => ⟨(Fintype.elems (α := α)).map f, List.length_map ..⟩)
    fun f g h => map_elems_injective f g (congrArg Subtype.val h)

theorem size_fun (n : Nat) (β : Type v) [Fintype β] : size (Fin n → β) = size β ^ n := by
  rw [← size_tuple]
  refine size_eq_of_bij (fun f => ⟨List.ofFn f, List.length_ofFn⟩) (fun f g h => ?_) fun ⟨l, hl⟩ => ?_
  · funext i
    have h := congrArg (fun l : List β => l[i.1]?) (congrArg Subtype.val h)
    simpa using h
  · subst hl
    exact ⟨fun i => l.get i, Subtype.ext (List.ofFn_getElem (xs := l))⟩

/-- Predicates on a finite type. -/
noncomputable instance {α : Type u} [Fintype α] : Fintype (α → Prop) := by
  classical
  exact .ofInjective (β := α → Bool) (fun s x => decide (s x)) fun s t h =>
    funext fun x => propext (decide_eq_decide.1 (congrFun h x))

/-- A finite type is in bijection with `Fin` of its size. -/
theorem exists_fin_bij (α : Type u) [Fintype α] : ∃ f : α → Fin (size α),
    (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y := by
  obtain ⟨f, h1, h2⟩ := exists_numbering (fun _ : α => True)
  rw [card_univ] at h1
  have hi : ∀ x y, (⟨f x, h1 x trivial⟩ : Fin (size α)) = ⟨f y, h1 y trivial⟩ → x = y :=
    fun x y h => h2 x y trivial trivial (congrArg Fin.val h)
  exact ⟨_, hi, surj_of_inj _ hi (by rw [size_fin]; exact Nat.le_refl _)⟩

/-! ## Least numbers -/

/-- `n` satisfies `p`, and nothing smaller does. -/
def IsLeast (p : Nat → Prop) (n : Nat) : Prop := p n ∧ ∀ m, p m → n ≤ m

open Classical in
/-- The least number with property `p`, or `0` when there is none. -/
noncomputable def least (p : Nat → Prop) : Nat := if h : ∃ n, IsLeast p n then h.choose else 0

theorem least_eq {p : Nat → Prop} {n : Nat} (h : IsLeast p n) : least p = n := by
  have he : ∃ n, IsLeast p n := ⟨n, h⟩
  simp only [least, he, ↓reduceDIte]
  exact Nat.le_antisymm (he.choose_spec.2 _ h.1) (h.2 _ he.choose_spec.1)

/-- A property that holds somewhere has a least instance. -/
theorem isLeast_least {p : Nat → Prop} {n₀ : Nat} (h₀ : p n₀) : IsLeast p (least p) := by
  have key : ∀ n, p n → ∃ m, IsLeast p m := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      by_cases h : ∃ m, p m ∧ m < n
      · obtain ⟨m, hm, hlt⟩ := h
        exact ih m hlt hm
      · exact ⟨n, hn, fun m hm => Nat.not_lt.1 fun hlt => h ⟨m, hm, hlt⟩⟩
  obtain ⟨m, hm⟩ := key n₀ h₀
  rw [least_eq hm]; exact hm

/-! ## Primes -/

/-- Prime numbers. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem isPrime_iff_bounded (p : Nat) :
    IsPrime p ↔ 2 ≤ p ∧ ∀ d, d < p → d ∣ p → d = 1 := by
  refine ⟨fun h => ⟨h.1, fun d hd hp => (h.2 d hp).resolve_right (Nat.ne_of_lt hd)⟩, fun h => ⟨h.1, ?_⟩⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega) hd
  exact (Nat.lt_or_eq_of_le hle).elim (fun hlt => .inl (h.2 d hlt hd)) .inr

instance (p : Nat) : Decidable (IsPrime p) := decidable_of_iff _ (isPrime_iff_bounded p).symm

namespace IsPrime

variable {p : Nat} (hp : IsPrime p)
include hp

theorem pos : 0 < p := by have := hp.1; omega

theorem one_lt : 1 < p := hp.1

theorem coprime {a : Nat} (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

theorem dvd_mul {a b : Nat} (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · exact .inr ((hp.coprime ha).dvd_of_dvd_mul_left h)

theorem dvd_of_dvd_pow {a k : Nat} (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero => exact absurd (Nat.le_of_dvd Nat.one_pos h) (Nat.not_le.2 hp.1)
  | succ k ih => exact (hp.dvd_mul (Nat.pow_succ .. ▸ h)).elim ih id

/-- The divisors of a prime power. -/
theorem dvd_pow {d k : Nat} (h : d ∣ p ^ k) : ∃ j, j ≤ k ∧ d = p ^ j := by
  induction k generalizing d with
  | zero => exact ⟨0, Nat.le_refl _, Nat.dvd_one.1 h⟩
  | succ k ih =>
    by_cases hd : p ∣ d
    · obtain ⟨e, rfl⟩ := hd
      rw [Nat.pow_succ, Nat.mul_comm] at h
      obtain ⟨j, hj, rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_right hp.pos h)
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · rw [Nat.pow_succ] at h
      obtain ⟨j, hj, e⟩ := ih ((hp.coprime hd).symm.dvd_of_dvd_mul_right h)
      exact ⟨j, by omega, e⟩

/-- A divisor of a prime power is `1` or a multiple of the prime. -/
theorem eq_one_or_dvd {d k : Nat} (h : d ∣ p ^ k) : d = 1 ∨ p ∣ d := by
  obtain ⟨j, _, rfl⟩ := hp.dvd_pow h
  cases j with
  | zero => exact .inl rfl
  | succ j => exact .inr ⟨p ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem pow_coprime {k m : Nat} (h : ¬ p ∣ m) : Nat.Coprime (p ^ k) m := (hp.coprime h).pow_left k

/-- Splitting off the full power of a prime. -/
theorem exists_split {n : Nat} (hn : 0 < n) : ∃ v m, n = p ^ v * m ∧ ¬ p ∣ m := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k, rfl⟩ := h
      have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      obtain ⟨v, m, e, hm⟩ := ih k ((Nat.lt_mul_iff_one_lt_left hk).2 hp.1) hk
      exact ⟨v + 1, m, by rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc, ← e], hm⟩
    · exact ⟨0, n, by simp, h⟩

/-- The exponent and the cofactor are unique. -/
theorem split_unique {v w m k : Nat} (h : p ^ v * m = p ^ w * k) (hm : ¬ p ∣ m) (hk : ¬ p ∣ k) :
    v = w ∧ m = k := by
  have hle : ∀ {v w m k : Nat}, p ^ v * m = p ^ w * k → ¬ p ∣ k → v ≤ w := by
    intro v w m k h hk
    obtain ⟨j, hj, e⟩ := hp.dvd_pow ((hp.pow_coprime (k := v) hk).dvd_of_dvd_mul_right ⟨m, h.symm⟩)
    exact ((Nat.pow_right_inj hp.1).1 e : v = j) ▸ hj
  have e := Nat.le_antisymm (hle h hk) (hle h.symm hm)
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h⟩

end IsPrime

/-- Every number above one has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ d, d < n ∧ d ∣ n ∧ d ≠ 1
    · obtain ⟨d, h1, h2, h3⟩ := h
      have : d ≠ 0 := fun h0 => by subst h0; have := Nat.zero_dvd.1 h2; omega
      obtain ⟨p, hp, hd⟩ := ih d h1 (by omega)
      exact ⟨p, hp, Nat.dvd_trans hd h2⟩
    · refine ⟨n, (isPrime_iff_bounded n).2 ⟨hn, fun d h1 h2 => ?_⟩, Nat.dvd_refl n⟩
      exact Classical.byContradiction fun h3 => h ⟨d, h1, h2, h3⟩

end FiniteGroupsSylow
