/-!
# Finite types and counting

A finite type is given by an explicit list with no repetition that contains every element. The
size of the type is the length of that list, and it does not depend on the list chosen.
-/

namespace A380592

/-- A type with an explicit duplicate-free list of all its elements. -/
class Finite (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems

/-- The number of elements of a finite type. -/
def card (α : Type) [Finite α] : Nat := (Finite.elems : List α).length

/-! ## Lists without repetition -/

theorem mem_split {α : Type} {x : α} {l : List α} (h : x ∈ l) : ∃ s u, l = s ++ x :: u :=
  List.append_of_mem h

theorem length_le_of_subset {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: t, m, hl, hs => by
    obtain ⟨s, u, rfl⟩ := mem_split (hs x (List.mem_cons_self))
    have ht := (List.nodup_cons.mp hl)
    have : t.length ≤ (s ++ u).length := length_le_of_subset ht.2 fun y hy => by
      have := hs y (List.mem_cons_of_mem _ hy)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hy) ht.1
      · exact Or.inr h
    simp only [List.length_append, List.length_cons] at this ⊢
    exact Nat.succ_le_succ this

theorem perm_of_mem {α : Type} : ∀ {l m : List α}, l.Nodup → m.Nodup → (∀ x, x ∈ l ↔ x ∈ m) →
    l.Perm m
  | [], m, _, _, h => by
    cases m with
    | nil => exact List.Perm.nil
    | cons y u => exact absurd ((h y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: t, m, hl, hm, h => by
    obtain ⟨s, u, rfl⟩ := mem_split ((h x).mp List.mem_cons_self)
    have hm' := List.perm_middle.nodup_iff.mp hm
    have ht := List.nodup_cons.mp hl
    have hu := List.nodup_cons.mp hm'
    refine List.Perm.trans (List.Perm.cons x (perm_of_mem ht.2 hu.2 fun y => ?_))
      List.perm_middle.symm
    have := h y
    simp only [List.mem_append, List.mem_cons] at this ⊢
    constructor
    · intro hy
      rcases this.mp (Or.inr hy) with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hy) ht.1
      · exact Or.inr h
    · intro hy
      have hne : y ≠ x := fun e => hu.1 (by rw [← e]; exact List.mem_append.mpr hy)
      rcases this.mpr (hy.elim Or.inl fun h => Or.inr (Or.inr h)) with h | h
      · exact absurd h hne
      · exact h

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y hne e => hne (hf x y e)) h

/-! ## Sizes -/

theorem card_le {α β : Type} [Finite α] [Finite β] (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    card α ≤ card β := by
  have := length_le_of_subset (nodup_map hf (Finite.nodup (α := α)))
    (fun x _ => Finite.complete x)
  rwa [List.length_map] at this

/-- Two finite types in bijection have the same size. -/
theorem card_congr {α β : Type} [Finite α] [Finite β] (f : α → β) (g : β → α)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : card α = card β :=
  Nat.le_antisymm
    (card_le f fun x y h => by rw [← hgf x, ← hgf y, h])
    (card_le g fun x y h => by rw [← hfg x, ← hfg y, h])

/-- The size of a type does not depend on the list used to enumerate it. -/
theorem card_unique {α : Type} (F G : Finite α) : @card α F = @card α G :=
  @card_congr α α F G id id (fun _ => rfl) (fun _ => rfl)

/-! ## Constructions -/

/-- All elements of `Fin n` in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)

theorem nodup_finList : ∀ n, (finList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map (fun _ _ => Fin.succ_inj.mp) (nodup_finList n)⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero j hj

theorem length_finList : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finList, List.length_cons, List.length_map, length_finList n]

instance instFin (n : Nat) : Finite (Fin n) := ⟨finList n, nodup_finList n, mem_finList⟩

@[simp] theorem card_fin (n : Nat) : card (Fin n) = n := length_finList n

/-- The pairs with first entry in `l` and second entry in `m`. -/
def pairs {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: l, m => m.map (fun y => (x, y)) ++ pairs l m

theorem mem_pairs {α β : Type} {m : List β} {a : α} {b : β} : ∀ {l : List α},
    (a, b) ∈ pairs l m ↔ a ∈ l ∧ b ∈ m
  | [] => by simp only [pairs, List.not_mem_nil, false_and]
  | x :: l => by
    simp only [pairs, List.mem_append, List.mem_map, List.mem_cons, mem_pairs (l := l)]
    constructor
    · rintro (⟨y, hy, e⟩ | ⟨h1, h2⟩)
      · cases e; exact ⟨Or.inl rfl, hy⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact Or.inl ⟨b, h2, rfl⟩
      · exact Or.inr ⟨h1, h2⟩

theorem nodup_pairs {α β : Type} {m : List β} (hm : m.Nodup) : ∀ {l : List α}, l.Nodup →
    (pairs l m).Nodup
  | [], _ => List.Pairwise.nil
  | x :: l, h => by
    have h := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨nodup_map (fun _ _ e => congrArg Prod.snd e) hm,
      nodup_pairs hm h.2, ?_⟩
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    obtain ⟨y, _, e'⟩ := List.mem_map.mp hab
    cases e; cases e'
    exact h.1 (mem_pairs.mp hcd).1

theorem length_pairs {α β : Type} {m : List β} : ∀ l : List α,
    (pairs l m).length = l.length * m.length
  | [] => by simp only [pairs, List.length_nil, Nat.zero_mul]
  | x :: l => by
    simp only [pairs, List.length_append, List.length_map, length_pairs l, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

instance instProd (α β : Type) [Finite α] [Finite β] : Finite (α × β) :=
  ⟨pairs Finite.elems Finite.elems, nodup_pairs Finite.nodup Finite.nodup,
    fun ⟨a, b⟩ => mem_pairs.mpr ⟨Finite.complete a, Finite.complete b⟩⟩

@[simp] theorem card_prod (α β : Type) [Finite α] [Finite β] : card (α × β) = card α * card β :=
  length_pairs _

/-- The members of a list that satisfy a decidable condition, together with the proof. -/
def subs {α : Type} (P : α → Prop) [DecidablePred P] : List α → List {x // P x}
  | [] => []
  | x :: l => if h : P x then ⟨x, h⟩ :: subs P l else subs P l

theorem mem_subs {α : Type} {P : α → Prop} [DecidablePred P] {y : {x // P x}} : ∀ {l : List α},
    y ∈ subs P l ↔ y.1 ∈ l
  | [] => by simp only [subs, List.not_mem_nil]
  | x :: l => by
    by_cases h : P x
    · simp only [subs, h, ↓reduceDIte, List.mem_cons, mem_subs (l := l), Subtype.ext_iff]
    · simp only [subs, h, ↓reduceDIte, List.mem_cons, mem_subs (l := l)]
      exact ⟨Or.inr, fun e => e.elim (fun e => absurd (e ▸ y.2) h) id⟩

theorem nodup_subs {α : Type} {P : α → Prop} [DecidablePred P] : ∀ {l : List α}, l.Nodup →
    (subs P l).Nodup
  | [], _ => List.Pairwise.nil
  | x :: l, hl => by
    have hl := List.nodup_cons.mp hl
    by_cases h : P x
    · simp only [subs, h, ↓reduceDIte]
      exact List.nodup_cons.mpr ⟨fun hm => hl.1 (mem_subs.mp hm), nodup_subs hl.2⟩
    · simp only [subs, h, ↓reduceDIte]
      exact nodup_subs hl.2

theorem length_subs {α : Type} {P : α → Prop} [DecidablePred P] : ∀ l : List α,
    (subs P l).length = (l.filter fun x => decide (P x)).length
  | [] => rfl
  | x :: l => by
    by_cases h : P x
    · simp only [subs, h, ↓reduceDIte, List.length_cons, length_subs l, List.filter_cons,
        decide_true, ↓reduceIte]
    · simp only [subs, h, ↓reduceDIte, length_subs l, List.filter_cons, decide_false,
        Bool.false_eq_true, ↓reduceIte]

instance instSubtype {α : Type} (P : α → Prop) [DecidablePred P] [Finite α] : Finite {x // P x} :=
  ⟨subs P Finite.elems, nodup_subs Finite.nodup, fun x => mem_subs.mpr (Finite.complete x.1)⟩

theorem card_subtype {α : Type} (P : α → Prop) [DecidablePred P] [Finite α] :
    card {x // P x} = ((Finite.elems : List α).filter fun x => decide (P x)).length :=
  length_subs _

/-- Extend a function on the members of `l` by a value at `x`. -/
def extend {α β : Type} [DecidableEq α] (x : α) (l : List α) (b : β) (f : (a : α) → a ∈ l → β) :
    (a : α) → a ∈ x :: l → β :=
  fun a h => if e : a = x then b else f a ((List.mem_cons.mp h).resolve_left e)

/-- All functions from the members of `l` to `β`. -/
def funs {α β : Type} [DecidableEq α] (bs : List β) : (l : List α) → List ((a : α) → a ∈ l → β)
  | [] => [fun _ h => absurd h List.not_mem_nil]
  | x :: l => (pairs bs (funs bs l)).map fun q => extend x l q.1 q.2

theorem mem_funs {α β : Type} [DecidableEq α] {bs : List β} (hb : ∀ b, b ∈ bs) :
    ∀ (l : List α) (f : (a : α) → a ∈ l → β), f ∈ funs bs l
  | [], f => List.mem_singleton.mpr (funext fun _ => funext fun h => absurd h List.not_mem_nil)
  | x :: l, f => by
    refine List.mem_map.mpr ⟨(f x List.mem_cons_self, fun a h => f a (List.mem_cons_of_mem _ h)),
      mem_pairs.mpr ⟨hb _, mem_funs hb l _⟩, ?_⟩
    funext a h
    by_cases e : a = x
    · subst e; simp only [extend, ↓reduceDIte]
    · simp only [extend, e, ↓reduceDIte]

theorem nodup_funs {α β : Type} [DecidableEq α] {bs : List β} (hb : bs.Nodup) :
    ∀ {l : List α}, l.Nodup → (funs bs l).Nodup
  | [], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | x :: l, hl => by
    have hl := List.nodup_cons.mp hl
    refine nodup_map ?_ (nodup_pairs (nodup_funs hb hl.2) hb)
    rintro ⟨b, f⟩ ⟨c, g⟩ e
    have h1 : b = c := by
      have := congrFun (congrFun e x) List.mem_cons_self
      simpa only [extend, ↓reduceDIte] using this
    have h2 : f = g := by
      funext a h
      have hne : a ≠ x := fun e => hl.1 (e ▸ h)
      have := congrFun (congrFun e a) (List.mem_cons_of_mem _ h)
      simpa only [extend, hne, ↓reduceDIte] using this
    rw [h1, h2]

theorem length_funs {α β : Type} [DecidableEq α] {bs : List β} : ∀ l : List α,
    (funs bs l).length = bs.length ^ l.length
  | [] => rfl
  | x :: l => by
    simp only [funs, List.length_map, length_pairs, length_funs l, List.length_cons,
      Nat.pow_succ, Nat.mul_comm]

instance instFun (α β : Type) [DecidableEq α] [Finite α] [Finite β] : Finite (α → β) :=
  ⟨(funs Finite.elems Finite.elems).map fun f a => f a (Finite.complete a),
    nodup_map (fun _ _ e => funext fun a => funext fun _ => congrFun e a)
      (nodup_funs Finite.nodup Finite.nodup),
    fun f => List.mem_map.mpr ⟨fun a _ => f a, mem_funs Finite.complete _ _, rfl⟩⟩

@[simp] theorem card_fun (α β : Type) [DecidableEq α] [Finite α] [Finite β] :
    card (α → β) = card β ^ card α := by
  show (List.map _ _).length = _
  rw [List.length_map, length_funs]; rfl

/-! ## Decidability of bounded statements -/

instance decForall {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ x, x ∈ (Finite.elems : List α) → P x)
    ⟨fun h x => h x (Finite.complete x), fun h x _ => h x⟩

instance decEqFun {α β : Type} [Finite α] [DecidableEq β] : DecidableEq (α → β) := fun f g =>
  decidable_of_iff (∀ x, f x = g x) ⟨funext, fun h x => congrFun h x⟩

/-! ## Sums over a finite type -/

/-- The sum of a list of naturals given by `f`. -/
def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + lsum f l

/-- The sum of `f` over a finite type. -/
def sum {α : Type} [Finite α] (f : α → Nat) : Nat := lsum f Finite.elems

theorem lsum_perm {α : Type} (f : α → Nat) {l m : List α} (h : l.Perm m) : lsum f l = lsum f m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum, Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem lsum_map {α β : Type} (f : β → Nat) (g : α → β) : ∀ l : List α,
    lsum f (l.map g) = lsum (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by simp only [List.map_cons, lsum, lsum_map f g l]

theorem lsum_append {α : Type} (f : α → Nat) (m : List α) : ∀ l : List α,
    lsum f (l ++ m) = lsum f l + lsum f m
  | [] => by simp only [List.nil_append, lsum, Nat.zero_add]
  | x :: l => by simp only [List.cons_append, lsum, lsum_append f m l, Nat.add_assoc]

theorem lsum_add {α : Type} (f g : α → Nat) : ∀ l : List α,
    lsum (fun x => f x + g x) l = lsum f l + lsum g l
  | [] => rfl
  | x :: l => by
    simp only [lsum, lsum_add f g l, Nat.add_assoc, Nat.add_left_comm]

theorem lsum_mul {α : Type} (c : Nat) (f : α → Nat) : ∀ l : List α,
    lsum (fun x => c * f x) l = c * lsum f l
  | [] => rfl
  | x :: l => by simp only [lsum, lsum_mul c f l, Nat.mul_add]

theorem lsum_const {α : Type} (c : Nat) : ∀ l : List α, lsum (fun _ => c) l = l.length * c
  | [] => by simp only [lsum, List.length_nil, Nat.zero_mul]
  | x :: l => by simp only [lsum, lsum_const c l, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem lsum_le {α : Type} {f g : α → Nat} (h : ∀ x, f x ≤ g x) : ∀ l : List α, lsum f l ≤ lsum g l
  | [] => Nat.le_refl _
  | x :: l => Nat.add_le_add (h x) (lsum_le h l)

theorem lsum_pairs {α β : Type} (f : α × β → Nat) (m : List β) : ∀ l : List α,
    lsum f (pairs l m) = lsum (fun a => lsum (fun b => f (a, b)) m) l
  | [] => rfl
  | x :: l => by simp only [pairs, lsum_append, lsum_map, lsum, lsum_pairs f m l]

theorem lsum_comm {α β : Type} (f : α → β → Nat) (m : List β) : ∀ l : List α,
    lsum (fun a => lsum (f a) m) l = lsum (fun b => lsum (fun a => f a b) l) m
  | [] => by simp only [lsum, lsum_const, Nat.mul_zero]
  | x :: l => by simp only [lsum, lsum_comm f m l, lsum_add]

theorem lsum_single {α : Type} [DecidableEq α] (a : α) (c : Nat) : ∀ {l : List α}, l.Nodup →
    lsum (fun x => if a = x then c else 0) l = if a ∈ l then c else 0
  | [], _ => by simp only [lsum, List.not_mem_nil, ↓reduceIte]
  | x :: l, h => by
    have h := List.nodup_cons.mp h
    by_cases e : a = x
    · subst e
      simp only [lsum, lsum_single a c h.2, h.1, ↓reduceIte, List.mem_cons_self, Nat.add_zero]
    · simp only [lsum, lsum_single a c h.2, e, ↓reduceIte, List.mem_cons, false_or, Nat.zero_add]

variable {α β : Type} [Finite α] [Finite β]

theorem sum_congr {f g : α → Nat} (h : ∀ x, f x = g x) : sum f = sum g := by rw [funext h]

theorem sum_add (f g : α → Nat) : sum (fun x => f x + g x) = sum f + sum g := lsum_add f g _

theorem sum_mul (c : Nat) (f : α → Nat) : sum (fun x => c * f x) = c * sum f := lsum_mul c f _

theorem sum_const (c : Nat) : sum (fun _ : α => c) = card α * c := lsum_const c _

theorem sum_le {f g : α → Nat} (h : ∀ x, f x ≤ g x) : sum f ≤ sum g := lsum_le h _

theorem sum_prod (f : α × β → Nat) : sum f = sum fun a => sum fun b => f (a, b) := lsum_pairs f _ _

theorem sum_comm (f : α → β → Nat) : (sum fun a => sum (f a)) = sum fun b => sum fun a => f a b :=
  lsum_comm f _ _

theorem sum_single [DecidableEq α] (a : α) (c : Nat) : (sum fun x => if a = x then c else 0) = c := by
  simp only [sum, lsum_single a c Finite.nodup, Finite.complete a, ↓reduceIte]

/-- Changing the summation variable by a bijection does not change a sum. -/
theorem sum_reindex (f : α → β) (g : β → α) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (F : β → Nat) : (sum fun x => F (f x)) = sum F := by
  rw [sum, ← lsum_map F f]
  exact lsum_perm F (perm_of_mem
    (nodup_map (fun x y h => by rw [← hgf x, ← hgf y, h]) Finite.nodup) Finite.nodup
    fun y => ⟨fun _ => Finite.complete y, fun _ => List.mem_map.mpr ⟨g y, Finite.complete _, hfg y⟩⟩)

theorem sum_fin_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    sum f = f 0 + sum fun i : Fin n => f i.succ := by
  show f 0 + lsum f ((finList n).map Fin.succ) = _
  rw [lsum_map]; rfl

omit [Finite α] in
theorem length_eq_sum_fibres [DecidableEq β] (φ : α → β) : ∀ l : List α,
    l.length = sum fun b => (l.filter fun x => decide (φ x = b)).length
  | [] => by simp only [List.filter_nil, List.length_nil, sum_const, Nat.mul_zero]
  | x :: l => by
    have : ∀ b, ((x :: l).filter fun x => decide (φ x = b)).length =
        (if φ x = b then 1 else 0) + (l.filter fun x => decide (φ x = b)).length := fun b => by
      by_cases h : φ x = b
      · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.length_cons, Nat.add_comm]
      · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [sum_congr this, sum_add, sum_single, ← length_eq_sum_fibres φ l, List.length_cons,
      Nat.add_comm]

/-- The size of a type is the sum of the sizes of the fibres of a map. -/
theorem card_fibres [DecidableEq β] (φ : α → β) : card α = sum fun b => card {x : α // φ x = b} := by
  rw [sum_congr fun b => card_subtype fun x => φ x = b]
  exact length_eq_sum_fibres φ _

theorem card_empty (h : α → False) : card α = 0 := by
  cases e : (Finite.elems : List α) with
  | nil => rw [card, e]; rfl
  | cons x _ => exact (h x).elim

end A380592
