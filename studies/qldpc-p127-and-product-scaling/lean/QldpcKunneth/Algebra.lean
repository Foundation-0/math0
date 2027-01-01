/-!
# Algebra used by the library

Commutative rings with an involution, finite index types, finite sums and matrices. Everything is
stated for core Lean only. Proofs avoid `omega`, `ac_rfl` and `grind`, which use the axiom of choice.
-/

namespace QldpcKunneth

/-! ## Structures -/

/-- A commutative monoid written additively. -/
class AddMon (V : Type) extends Add V, Zero V where
  add_assoc : ∀ a b c : V, a + b + c = a + (b + c)
  add_comm : ∀ a b : V, a + b = b + a
  zero_add : ∀ a : V, 0 + a = a

/-- Every element is its own negative. An additive monoid with this property is a vector space over
the field with two elements. -/
class Char2 (V : Type) [AddMon V] : Prop where
  add_self : ∀ a : V, a + a = 0

/-- A commutative ring with an involution. -/
class StarCommRing (R : Type) extends AddMon R, Mul R, One R, Neg R where
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  star : R → R
  star_star : ∀ a : R, star (star a) = a
  star_add : ∀ a b : R, star (a + b) = star a + star b
  star_mul : ∀ a b : R, star (a * b) = star a * star b

export AddMon (add_assoc add_comm zero_add)
export Char2 (add_self)
export StarCommRing (star star_star star_add star_mul)

section AddMon
variable {V : Type} [AddMon V]

theorem add_zero (a : V) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_left_comm (a b c : V) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_swap (a b c d : V) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_assoc, add_left_comm b c d]

theorem add_right_cancel_neg {a b c n : V} (hn : c + n = 0) (h : a + c = b + c) : a = b := by
  have h2 : a + c + n = b + c + n := by rw [h]
  rwa [add_assoc, add_assoc, hn, add_zero, add_zero] at h2

variable [Char2 V]

theorem add_self_left (a b : V) : a + (a + b) = b := by rw [← add_assoc, add_self, zero_add]

theorem add_self_right (a b : V) : a + b + b = a := by rw [add_assoc, add_self, add_zero]

theorem eq_of_add_eq_zero {a b : V} (h : a + b = 0) : a = b := by
  rw [← add_self_right a b, h, zero_add]

theorem add_eq_zero_iff {a b : V} : a + b = 0 ↔ a = b :=
  ⟨eq_of_add_eq_zero, fun h => by rw [h, add_self]⟩

theorem add_eq_iff {a b c : V} : a + b = c ↔ a = c + b :=
  ⟨fun h => by rw [← h, add_self_right], fun h => by rw [h, add_self_right]⟩

end AddMon

/-- Prove an identity between sums in characteristic two. -/
macro "xor_ring" : tactic =>
  `(tactic| simp only [add_assoc, add_left_comm, add_comm, add_self, add_self_left, add_zero,
      zero_add])

section Ring
variable {R : Type} [StarCommRing R]

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := StarCommRing.mul_assoc a b c
theorem mul_comm (a b : R) : a * b = b * a := StarCommRing.mul_comm a b
theorem one_mul (a : R) : 1 * a = a := StarCommRing.one_mul a
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c := StarCommRing.mul_add a b c
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem add_neg (a : R) : a + -a = 0 := StarCommRing.add_neg a

theorem mul_zero (a : R) : a * 0 = 0 := by
  refine add_right_cancel_neg (add_neg (a * 0)) ?_
  rw [← mul_add, zero_add, zero_add]

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  refine add_right_cancel_neg (add_neg (a * b)) ?_
  rw [← mul_add, add_comm (-b), add_neg, mul_zero, add_comm, add_neg]

theorem star_zero : star (0 : R) = 0 := by
  refine add_right_cancel_neg (add_neg (star (0 : R))) ?_
  rw [← star_add, zero_add, zero_add]

theorem star_one : star (1 : R) = 1 := by
  have h : star (star (1 : R) * 1) = star (star (1 : R)) := by rw [mul_one]
  rw [star_mul, star_star, one_mul] at h
  exact h

theorem star_neg (a : R) : star (-a) = -star a := by
  refine add_right_cancel_neg (add_neg (star a)) ?_
  rw [← star_add, add_comm (-a), add_neg, star_zero, add_comm, add_neg]

theorem neg_eq [Char2 R] (a : R) : -a = a := by
  refine add_right_cancel_neg (add_neg a) ?_
  rw [add_comm, add_neg, add_self]

end Ring

theorem sub_of_add {a b c : Nat} (h : a + b = c) : c - b = a := by
  rw [← h, Nat.add_sub_cancel]

theorem sub_of_add_left {a b c : Nat} (h : a + b = c) : c - a = b := by
  rw [← h, Nat.add_sub_cancel_left]

/-! ## The field with two elements -/

instance : StarCommRing Bool where
  add := Bool.xor
  zero := false
  mul := Bool.and
  one := true
  neg := id
  star := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  star_star := fun _ => rfl
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => rfl

instance : Char2 Bool := ⟨by decide⟩

/-! ## Function and product spaces -/

instance piAddMon {ι V : Type} [AddMon V] : AddMon (ι → V) where
  add f g := fun i => f i + g i
  zero := fun _ => 0
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  add_comm _ _ := funext fun _ => add_comm _ _
  zero_add _ := funext fun _ => zero_add _

instance {ι V : Type} [AddMon V] [Char2 V] : Char2 (ι → V) := ⟨fun _ => funext fun _ => add_self _⟩

theorem pi_add {ι V : Type} [AddMon V] (f g : ι → V) (i : ι) : (f + g) i = f i + g i := rfl
theorem pi_zero {ι V : Type} [AddMon V] (i : ι) : (0 : ι → V) i = 0 := rfl

instance prodAddMon {U V : Type} [AddMon U] [AddMon V] : AddMon (U × V) where
  add x y := (x.1 + y.1, x.2 + y.2)
  zero := (0, 0)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)

instance {U V : Type} [AddMon U] [AddMon V] [Char2 U] [Char2 V] : Char2 (U × V) :=
  ⟨fun _ => Prod.ext (add_self _) (add_self _)⟩

/-- A map that preserves sums. Over the field with two elements this is the same as linear. -/
structure IsAdd {U V : Type} [AddMon U] [AddMon V] (f : U → V) : Prop where
  map_add : ∀ x y, f (x + y) = f x + f y
  map_zero : f 0 = 0

theorem IsAdd.of_add {U V : Type} [AddMon U] [AddMon V] [Char2 V] {f : U → V}
    (h : ∀ x y, f (x + y) = f x + f y) : IsAdd f :=
  ⟨h, by have := h 0 0; rw [zero_add] at this; rw [this, add_self]⟩

/-! ## Finite index types -/

/-- A type with an explicit duplicate-free list of all its elements. -/
class FinType (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems
  eqDec : DecidableEq α

instance (priority := low) {α : Type} [h : FinType α] : DecidableEq α := h.eqDec

/-- The number of elements of a finite index type. -/
def card (α : Type) [FinType α] : Nat := (FinType.elems : List α).length

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map hf h.2⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact h.1 (hf _ _ hba ▸ hb)

theorem nodup_append {α : Type} : ∀ {l m : List α}, l.Nodup → m.Nodup → (∀ x, x ∈ l → x ∉ m) →
    (l ++ m).Nodup
  | [], _, _, hm, _ => hm
  | a :: l, m, hl, hm, h => by
    have hl := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_append hl.2 hm fun x hx =>
      h x (List.mem_cons_of_mem _ hx)⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hl.1 ha
    · exact h a List.mem_cons_self ha

/-- All elements of `Fin n` in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem finList_nodup : ∀ n, (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map (fun _ _ => Fin.succ_inj.mp) (finList_nodup n)⟩
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero b hb

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, ⟨i + 1, h⟩ =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, mem_finList _, rfl⟩)

theorem length_finList : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by rw [finList, List.length_cons, List.length_map, length_finList n]

instance (n : Nat) : FinType (Fin n) := ⟨finList n, finList_nodup n, mem_finList, inferInstance⟩

instance : FinType Unit := ⟨[()], by decide, fun _ => List.mem_cons_self, inferInstance⟩

/-- All pairs, listed with the first coordinate varying slowest. -/
def pairs {α β : Type} (m : List β) : List α → List (α × β)
  | [] => []
  | a :: l => m.map (fun b => (a, b)) ++ pairs m l

theorem mem_pairs {α β : Type} {m : List β} {a : α} {b : β} : ∀ {l : List α},
    (a, b) ∈ pairs m l ↔ a ∈ l ∧ b ∈ m
  | [] => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 List.not_mem_nil⟩
  | c :: l => by
    rw [pairs, List.mem_append, List.mem_map, List.mem_cons, mem_pairs (l := l)]
    constructor
    · rintro (⟨d, hd, he⟩ | h)
      · cases he; exact ⟨Or.inl rfl, hd⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨rfl | h, hb⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨h, hb⟩

theorem pairs_nodup {α β : Type} {m : List β} (hm : m.Nodup) : ∀ {l : List α}, l.Nodup →
    (pairs m l).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h := List.nodup_cons.mp h
    refine nodup_append (nodup_map (fun _ _ e => (Prod.mk.inj e).2) hm) (pairs_nodup hm h.2) ?_
    rintro ⟨x, y⟩ hx hy
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
    cases hb
    exact h.1 (mem_pairs.mp hy).1

theorem length_pairs {α β : Type} (m : List β) : ∀ l : List α,
    (pairs m l).length = l.length * m.length
  | [] => (Nat.zero_mul _).symm
  | a :: l => by
    rw [pairs, List.length_append, List.length_map, length_pairs m l, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

instance {α β : Type} [ha : FinType α] [hb : FinType β] : FinType (α × β) where
  elems := pairs hb.elems ha.elems
  nodup := pairs_nodup hb.nodup ha.nodup
  complete := fun ⟨a, b⟩ => mem_pairs.mpr ⟨ha.complete a, hb.complete b⟩
  eqDec := inferInstance

instance {α β : Type} [ha : FinType α] [hb : FinType β] : FinType (α ⊕ β) where
  elems := ha.elems.map Sum.inl ++ hb.elems.map Sum.inr
  nodup := nodup_append (nodup_map (fun _ _ => Sum.inl.inj) ha.nodup)
    (nodup_map (fun _ _ => Sum.inr.inj) hb.nodup) (by
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
      exact nomatch hb)
  complete := fun x => List.mem_append.mpr (match x with
    | .inl a => Or.inl (List.mem_map.mpr ⟨a, ha.complete a, rfl⟩)
    | .inr b => Or.inr (List.mem_map.mpr ⟨b, hb.complete b, rfl⟩))
  eqDec := inferInstance

theorem card_fin (n : Nat) : card (Fin n) = n := length_finList n
theorem card_unit : card Unit = 1 := rfl
theorem card_prod {α β : Type} [FinType α] [FinType β] : card (α × β) = card α * card β :=
  length_pairs _ _
theorem card_sum {α β : Type} [FinType α] [FinType β] : card (α ⊕ β) = card α + card β := by
  show (_ ++ _ : List _).length = _
  rw [List.length_append, List.length_map, List.length_map]; rfl

/-! ## Finite sums -/

/-- The sum of `f` over a list. -/
def listSum {α V : Type} [AddMon V] (f : α → V) : List α → V
  | [] => 0
  | a :: l => f a + listSum f l

/-- The sum of `f` over a finite index type. -/
def sum {α V : Type} [FinType α] [AddMon V] (f : α → V) : V := listSum f FinType.elems

section Sum
variable {α β V W : Type} [AddMon V] [AddMon W]

theorem listSum_congr {f g : α → V} : ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) →
    listSum f l = listSum g l
  | [], _ => rfl
  | a :: l, h => by
    rw [listSum, listSum, h a List.mem_cons_self,
      listSum_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem listSum_zero : ∀ l : List α, listSum (fun _ => (0 : V)) l = 0
  | [] => rfl
  | _ :: l => by rw [listSum, listSum_zero l, zero_add]

theorem listSum_add (f g : α → V) : ∀ l : List α,
    listSum (fun x => f x + g x) l = listSum f l + listSum g l
  | [] => (zero_add _).symm
  | _ :: l => by rw [listSum, listSum, listSum, listSum_add f g l, add_swap]

theorem listSum_map {h : V → W} (hh : IsAdd h) (f : α → V) : ∀ l : List α,
    h (listSum f l) = listSum (fun x => h (f x)) l
  | [] => hh.map_zero
  | _ :: l => by rw [listSum, listSum, hh.map_add, listSum_map hh f l]

theorem listSum_append (f : α → V) : ∀ l m : List α,
    listSum f (l ++ m) = listSum f l + listSum f m
  | [], _ => (zero_add _).symm
  | a :: l, m => by rw [List.cons_append, listSum, listSum, listSum_append f l m, add_assoc]

theorem listSum_list_map (g : β → α) (f : α → V) : ∀ l : List β,
    listSum f (l.map g) = listSum (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, listSum, listSum, listSum_list_map g f l]

theorem listSum_comm (f : α → β → V) (m : List β) : ∀ l : List α,
    listSum (fun a => listSum (f a) m) l = listSum (fun b => listSum (fun a => f a b) l) m
  | [] => (listSum_zero m).symm
  | a :: l => by simp only [listSum, listSum_comm f m l, listSum_add]

theorem listSum_single {f : α → V} {a : α} (h : ∀ x, x ≠ a → f x = 0) : ∀ {l : List α},
    l.Nodup → a ∈ l → listSum f l = f a
  | [], _, ha => absurd ha List.not_mem_nil
  | b :: l, hn, ha => by
    have hn := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [listSum, listSum_congr (g := fun _ => 0), listSum_zero, add_zero]
      exact fun x hx => h x fun e => hn.1 (e ▸ hx)
    · rw [listSum, listSum_single h hn.2 ha, h b fun e => hn.1 (e ▸ ha), zero_add]

variable [FinType α] [FinType β]

theorem sum_congr {f g : α → V} (h : ∀ x, f x = g x) : sum f = sum g :=
  listSum_congr fun x _ => h x
theorem sum_zero : sum (fun _ : α => (0 : V)) = 0 := listSum_zero _
theorem sum_add (f g : α → V) : sum (fun x => f x + g x) = sum f + sum g := listSum_add f g _
theorem map_sum {h : V → W} (hh : IsAdd h) (f : α → V) : h (sum f) = sum fun x => h (f x) :=
  listSum_map hh f _
theorem sum_comm (f : α → β → V) : sum (fun a => sum (f a)) = sum fun b => sum fun a => f a b :=
  listSum_comm f _ _
theorem sum_single (f : α → V) (a : α) (h : ∀ x, x ≠ a → f x = 0) : sum f = f a :=
  listSum_single h FinType.nodup (FinType.complete a)

theorem sum_sumType (f : α ⊕ β → V) :
    sum f = sum (fun a => f (.inl a)) + sum fun b => f (.inr b) := by
  show listSum f (_ ++ _) = _
  rw [listSum_append, listSum_list_map, listSum_list_map]; rfl

omit [FinType α] [FinType β] in
theorem listSum_pairs (f : α × β → V) (m : List β) : ∀ l : List α,
    listSum f (pairs m l) = listSum (fun a => listSum (fun b => f (a, b)) m) l
  | [] => rfl
  | a :: l => by rw [pairs, listSum_append, listSum_list_map, listSum_pairs f m l, listSum]

theorem sum_prod (f : α × β → V) : sum f = sum fun a => sum fun b => f (a, b) :=
  listSum_pairs f _ _

theorem sum_apply {ι : Type} (f : α → ι → V) (i : ι) : sum f i = sum fun a => f a i :=
  map_sum (h := fun g : ι → V => g i) ⟨fun _ _ => rfl, rfl⟩ f

end Sum

section RingSum
variable {R α : Type} [StarCommRing R] [FinType α]

theorem mul_sum (c : R) (f : α → R) : c * sum f = sum fun x => c * f x :=
  map_sum (h := fun y => c * y) ⟨fun _ _ => mul_add _ _ _, mul_zero _⟩ f
theorem sum_mul (c : R) (f : α → R) : sum f * c = sum fun x => f x * c :=
  map_sum (h := fun y => y * c) ⟨fun _ _ => add_mul _ _ _, zero_mul _⟩ f
theorem star_sum (f : α → R) : star (sum f) = sum fun x => star (f x) :=
  map_sum (h := star) ⟨star_add, star_zero⟩ f

/-- The Kronecker delta. -/
def delta (i j : α) : R := if i = j then 1 else 0

theorem delta_self (i : α) : (delta i i : R) = 1 := by simp only [delta, ↓reduceIte]
theorem delta_ne {i j : α} (h : i ≠ j) : (delta i j : R) = 0 := by
  simp only [delta, eq_false h, ↓reduceIte]
theorem delta_comm (i j : α) : (delta i j : R) = delta j i := by
  by_cases h : i = j
  · rw [h]
  · rw [delta_ne h, delta_ne (Ne.symm h)]
theorem star_delta (i j : α) : star (delta i j : R) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, star_one]
  · rw [delta_ne h, star_zero]

theorem sum_delta_mul (i : α) (f : α → R) : sum (fun x => delta i x * f x) = f i := by
  rw [sum_single _ i fun x hx => by rw [delta_ne (Ne.symm hx), zero_mul], delta_self, one_mul]
theorem sum_mul_delta (i : α) (f : α → R) : sum (fun x => f x * delta x i) = f i := by
  rw [sum_single _ i fun x hx => by rw [delta_ne hx, mul_zero], delta_self, mul_one]

end RingSum

/-! ## Matrices -/

/-- A matrix with rows indexed by `ι` and columns indexed by `κ`. -/
abbrev Matrix (ι κ R : Type) := ι → κ → R

section Matrix
variable {R ι κ μ : Type} [StarCommRing R] [FinType κ]

/-- The transpose. -/
def transpose (M : Matrix ι κ R) : Matrix κ ι R := fun j i => M i j

/-- The conjugate transpose: transpose and apply the involution to every entry. -/
def adjoint (M : Matrix ι κ R) : Matrix κ ι R := fun j i => star (M i j)

/-- The matrix product. -/
def mulMat (M : Matrix ι κ R) (N : Matrix κ μ R) : Matrix ι μ R :=
  fun i k => sum fun j => M i j * N j k

/-- The product of a matrix and a column vector. -/
def mulVec (M : Matrix ι κ R) (v : κ → R) : ι → R := fun i => sum fun j => M i j * v j

theorem mulVec_isAdd (M : Matrix ι κ R) : IsAdd (mulVec M) where
  map_add x y := funext fun i => by
    show sum (fun j => M i j * (x j + y j)) = _
    simp only [mul_add, sum_add]; rfl
  map_zero := funext fun i => by
    show sum (fun j => M i j * 0) = _
    simp only [mul_zero, sum_zero]; rfl

theorem mulVec_mulVec [FinType μ] (M : Matrix ι κ R) (N : Matrix κ μ R) (v : μ → R) :
    mulVec M (mulVec N v) = mulVec (mulMat M N) v := funext fun i => by
  simp only [mulVec, mulMat, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr fun _ => sum_congr fun _ => (mul_assoc _ _ _).symm

omit [FinType κ] in
theorem adjoint_adjoint (M : Matrix ι κ R) : adjoint (adjoint M) = M :=
  funext fun _ => funext fun _ => star_star _

end Matrix

end QldpcKunneth
