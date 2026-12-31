/-
Binary vectors `V k = F_2^k` as nested pairs of Booleans, their addition, decidable bounded
quantifiers, counting, linear functionals and linear automorphisms.
-/

namespace AbelianWalsh

/-- `F_2^k`. -/
def V : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × V k

/-- Coordinatewise addition modulo two. -/
def vadd : (k : Nat) → V k → V k → V k
  | 0, _, _ => ()
  | k + 1, x, y => (x.1 ^^ y.1, vadd k x.2 y.2)

/-- The zero vector. -/
def vzero : (k : Nat) → V k
  | 0 => ()
  | k + 1 => (false, vzero k)

instance (k : Nat) : Add (V k) := ⟨vadd k⟩
instance (k : Nat) : Zero (V k) := ⟨vzero k⟩

/-- Put a coordinate in front. -/
def cons {k : Nat} (b : Bool) (x : V k) : V (k + 1) := (b, x)

/-- First coordinate. -/
def head {k : Nat} (x : V (k + 1)) : Bool := x.1

/-- Remaining coordinates. -/
def tail {k : Nat} (x : V (k + 1)) : V k := x.2

theorem cons_head_tail {k : Nat} (x : V (k + 1)) : cons (head x) (tail x) = x := rfl
theorem head_cons {k : Nat} (b : Bool) (x : V k) : head (cons b x) = b := rfl
theorem tail_cons {k : Nat} (b : Bool) (x : V k) : tail (cons b x) = x := rfl

theorem forall_cons {k : Nat} {p : V (k + 1) → Prop} :
    (∀ x, p x) ↔ (∀ x, p (cons false x)) ∧ ∀ x, p (cons true x) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨h0, h1⟩ x => by
    rw [← cons_head_tail x]
    cases head x
    · exact h0 _
    · exact h1 _⟩

/-- A subset of `F_2^k`, given by its indicator. -/
abbrev Subset (k : Nat) := V k → Bool

theorem add_mk {k : Nat} (a b : Bool) (x y : V k) :
    cons a x + cons b y = cons (a ^^ b) (x + y) := rfl

theorem zero_mk {k : Nat} : (0 : V (k + 1)) = cons false 0 := rfl

protected theorem add_comm {k : Nat} (x y : V k) : x + y = y + x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head y) (tail x + tail y) = cons (head y ^^ head x) (tail y + tail x)
    rw [ih, Bool.xor_comm]

protected theorem add_assoc {k : Nat} (x y z : V k) : x + y + z = x + (y + z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head y ^^ head z) (tail x + tail y + tail z) =
      cons (head x ^^ (head y ^^ head z)) (tail x + (tail y + tail z))
    rw [ih, Bool.xor_assoc]

protected theorem add_self {k : Nat} (x : V k) : x + x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head x) (tail x + tail x) = cons false 0
    rw [ih, Bool.xor_self]

protected theorem zero_add {k : Nat} (x : V k) : 0 + x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (false ^^ head x) (0 + tail x) = x
    rw [ih, Bool.false_xor, cons_head_tail]

protected theorem add_zero {k : Nat} (x : V k) : x + 0 = x := by
  rw [AbelianWalsh.add_comm, AbelianWalsh.zero_add]

theorem add_left_comm {k : Nat} (x y z : V k) : x + (y + z) = y + (x + z) := by
  rw [← AbelianWalsh.add_assoc, AbelianWalsh.add_comm x y, AbelianWalsh.add_assoc]

theorem add_cancel {k : Nat} (x y : V k) : x + (x + y) = y := by
  rw [← AbelianWalsh.add_assoc, AbelianWalsh.add_self, AbelianWalsh.zero_add]

theorem add_right_cancel' {k : Nat} (x y : V k) : x + y + y = x := by
  rw [AbelianWalsh.add_assoc, AbelianWalsh.add_self, AbelianWalsh.add_zero]

theorem add_eq_zero {k : Nat} {x y : V k} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := add_right_cancel' x y
    rw [h, AbelianWalsh.zero_add] at this
    exact this.symm
  · rintro rfl; exact AbelianWalsh.add_self x

theorem add_ne_zero {k : Nat} {x y : V k} (h : x ≠ y) : x + y ≠ 0 := fun e => h (add_eq_zero.1 e)

theorem add_left_eq_self {k : Nat} {x y : V k} : x + y = x ↔ y = 0 := by
  constructor
  · intro h; have := add_cancel x y; rw [h, AbelianWalsh.add_self] at this; exact this.symm
  · rintro rfl; exact AbelianWalsh.add_zero x

/-! ## Decidability of bounded statements -/

instance decEqV : (k : Nat) → DecidableEq (V k)
  | 0 => fun _ _ => isTrue rfl
  | k + 1 => fun x y =>
    have := decEqV k
    if h : x.1 = y.1 ∧ x.2 = y.2 then isTrue (Prod.ext h.1 h.2)
    else isFalse (fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

/-- Test every vector. -/
def allV : (k : Nat) → (V k → Bool) → Bool
  | 0, p => p ()
  | k + 1, p => allV k (fun x => p (cons false x)) && allV k (fun x => p (cons true x))

theorem allV_iff {k : Nat} (p : V k → Bool) : allV k p = true ↔ ∀ x, p x = true := by
  induction k with
  | zero => exact ⟨fun h _ => h, fun h => h ()⟩
  | succ k ih =>
    unfold allV
    rw [Bool.and_eq_true, ih, ih, forall_cons (p := fun x => p x = true)]

instance decForall {k : Nat} (p : V k → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  if h : allV k (fun x => decide (p x)) = true then
    isTrue (fun x => of_decide_eq_true ((allV_iff _).1 h x))
  else isFalse (fun h' => h ((allV_iff _).2 (fun x => decide_eq_true (h' x))))

theorem exists_of_not_forall {k : Nat} {p : V k → Prop} [DecidablePred p] (h : ¬ ∀ x, ¬ p x) :
    ∃ x, p x := by
  induction k with
  | zero =>
    exact match (inferInstance : DecidablePred p) (0 : V 0) with
    | isTrue h0 => ⟨0, h0⟩
    | isFalse h0 => absurd (fun _ => h0) h
  | succ k ih =>
    by_cases h0 : ∀ x : V k, ¬ p (cons false x)
    · by_cases h1 : ∀ x : V k, ¬ p (cons true x)
      · exact absurd (forall_cons.2 ⟨h0, h1⟩) h
      · obtain ⟨x, hx⟩ := ih h1; exact ⟨_, hx⟩
    · obtain ⟨x, hx⟩ := ih h0; exact ⟨_, hx⟩

instance decExists {k : Nat} (p : V k → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  if h : ∀ x, ¬ p x then isFalse (fun ⟨x, hx⟩ => h x hx) else isTrue (exists_of_not_forall h)

/-- Search with a default. -/
def find {k : Nat} (p : V k → Bool) : V k :=
  match k, p with
  | 0, _ => ()
  | _ + 1, p =>
    if p (cons false (find (fun x => p (cons false x)))) then (cons false (find (fun x => p (cons false x))))
    else (cons true (find (fun x => p (cons true x))))

theorem find_spec {k : Nat} {p : V k → Bool} (h : ∃ x, p x = true) : p (find p) = true := by
  induction k with
  | zero => obtain ⟨x, hx⟩ := h; exact hx
  | succ k ih =>
    obtain ⟨x, hx⟩ := h
    rw [← cons_head_tail x] at hx
    generalize head x = b at hx
    generalize tail x = x at hx
    unfold find
    by_cases h0 : p (cons false (find (fun x => p (cons false x)))) = true
    · rw [ite_eq_left h0]; exact h0
    · rw [ite_eq_right h0]
      cases b
      · exact absurd (ih (p := fun x => p (cons false x)) ⟨x, hx⟩) h0
      · exact ih (p := fun x => p (cons true x)) ⟨x, hx⟩

/-! ## Counting -/

/-- Number of points of a subset. -/
def card : {k : Nat} → Subset k → Nat
  | 0, S => (S ()).toNat
  | _ + 1, S => card (fun x => S (cons false x)) + card (fun x => S (cons true x))

theorem card_succ {k : Nat} (S : Subset (k + 1)) :
    card S = card (fun x => S (cons false x)) + card (fun x => S (cons true x)) := rfl

theorem card_mono {k : Nat} {S T : Subset k} (h : ∀ x, S x = true → T x = true) :
    card S ≤ card T := by
  induction k with
  | zero =>
    have := h ()
    show (S ()).toNat ≤ (T ()).toNat
    revert this; cases S () <;> cases T () <;> simp
  | succ k ih =>
    exact Nat.add_le_add (ih (fun x => h _)) (ih (fun x => h _))

theorem card_congr {k : Nat} {S T : Subset k} (h : ∀ x, S x = T x) : card S = card T := by
  rw [show S = T from funext h]

theorem card_union_inter {k : Nat} (S T : Subset k) :
    card (fun x => S x || T x) + card (fun x => S x && T x) = card S + card T := by
  induction k with
  | zero =>
    show (S () || T ()).toNat + (S () && T ()).toNat = (S ()).toNat + (T ()).toNat
    cases S () <;> cases T () <;> rfl
  | succ k ih =>
    have h0 := ih (fun x => S (cons false x)) (fun x => T (cons false x))
    have h1 := ih (fun x => S (cons true x)) (fun x => T (cons true x))
    simp only [card_succ]
    omega

theorem card_empty (k : Nat) : card (fun _ : V k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [card_succ, ih]

theorem card_univ (k : Nat) : card (fun _ : V k => true) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [card_succ, ih, Nat.pow_succ]; omega

theorem card_translate {k : Nat} (S : Subset k) (a : V k) : card (fun x => S (x + a)) = card S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← cons_head_tail a]
    generalize head a = b
    generalize tail a = a
    simp only [card_succ, add_mk]
    cases b
    · simp only [Bool.xor_false]
      rw [ih (fun x => S (cons false x)), ih (fun x => S (cons true x))]
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
      rw [ih (fun x => S (cons false x)), ih (fun x => S (cons true x)), Nat.add_comm]

theorem card_union_disj {k : Nat} {S T : Subset k} (h : ∀ x, S x = true → T x = true → False) :
    card (fun x => S x || T x) = card S + card T := by
  have := card_union_inter S T
  rw [card_congr (S := fun x => S x && T x) (T := fun _ => false), card_empty] at this
  · omega
  · intro x
    cases hS : S x
    · rfl
    · cases hT : T x
      · rfl
      · exact (h x hS hT).elim

theorem card_compl {k : Nat} (S : Subset k) : card S + card (fun x => !S x) = 2 ^ k := by
  rw [← card_union_disj, ← card_univ k]
  · exact card_congr (fun x => by cases S x <;> rfl)
  · intro x h1 h2; rw [h1] at h2; exact Bool.noConfusion h2

theorem card_le {k : Nat} (S : Subset k) : card S ≤ 2 ^ k := by
  have := card_compl S; omega

theorem card_pos {k : Nat} {S : Subset k} {x : V k} (h : S x = true) : 0 < card S := by
  induction k with
  | zero => show 0 < (S ()).toNat; rw [show S () = true from h]; decide
  | succ k ih =>
    rw [← cons_head_tail x] at h
    generalize head x = b at h
    generalize tail x = x at h
    rw [card_succ]
    cases b
    · exact Nat.lt_of_lt_of_le (ih (S := fun x => S (cons false x)) h) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (ih (S := fun x => S (cons true x)) h) (Nat.le_add_left _ _)

theorem card_split {k : Nat} (S T : Subset k) :
    card (fun x => S x && T x) + card (fun x => S x && !T x) = card S := by
  rw [← card_union_disj]
  · exact card_congr (fun x => by cases S x <;> cases T x <;> rfl)
  · intro x h1 h2
    rw [Bool.and_eq_true] at h1 h2
    rw [h1.2] at h2; exact Bool.noConfusion h2.2

/-- A proper subset is strictly smaller. -/
theorem card_lt {k : Nat} {S T : Subset k} (h : ∀ x, S x = true → T x = true) {y : V k}
    (hT : T y = true) (hS : S y = false) : card S < card T := by
  have h1 := card_split T S
  have h2 : card (fun x => T x && S x) = card S := card_congr (fun x => by
    cases hx : S x
    · simp
    · simp [h x hx])
  have h3 : 0 < card (fun x => T x && !S x) := card_pos (x := y) (by simp [hT, hS])
  omega

/-- A set with more points than another has a point outside it. -/
theorem exists_mem_not {k : Nat} {S T : Subset k} (h : card T < card S) :
    ∃ x, S x = true ∧ T x = false := by
  by_cases h0 : ∃ x, S x = true ∧ T x = false
  · exact h0
  · exfalso
    have : card S ≤ card T := card_mono (fun x hx => by
      cases hT : T x
      · exact (h0 ⟨x, hx, hT⟩).elim
      · rfl)
    omega

theorem exists_not_mem {k : Nat} {T : Subset k} (h : card T < 2 ^ k) : ∃ x, T x = false := by
  rw [← card_univ k] at h
  obtain ⟨x, _, hx⟩ := exists_mem_not h
  exact ⟨x, hx⟩

/-! ## Double counting -/

/-- Sum of a natural-valued function. -/
def nsum : {k : Nat} → (V k → Nat) → Nat
  | 0, f => f ()
  | _ + 1, f => nsum (fun x => f (cons false x)) + nsum (fun x => f (cons true x))

theorem nsum_add {k : Nat} (f g : V k → Nat) : nsum (fun x => f x + g x) = nsum f + nsum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsum, ih]; omega

theorem nsum_congr {k : Nat} {f g : V k → Nat} (h : ∀ x, f x = g x) : nsum f = nsum g := by
  rw [show f = g from funext h]

theorem nsum_le {k : Nat} {f g : V k → Nat} (h : ∀ x, f x ≤ g x) : nsum f ≤ nsum g := by
  induction k with
  | zero => exact h ()
  | succ k ih => exact Nat.add_le_add (ih (fun x => h _)) (ih (fun x => h _))

theorem nsum_mul {k : Nat} (c : Nat) (f : V k → Nat) : nsum (fun x => c * f x) = c * nsum f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsum, ih, Nat.mul_add]

theorem nsum_const (k c : Nat) : nsum (fun _ : V k => c) = 2 ^ k * c := by
  induction k with
  | zero => simp [nsum]
  | succ k ih => simp only [nsum, ih, Nat.pow_succ]; rw [Nat.mul_right_comm]; omega

theorem nsum_swap {k m : Nat} (f : V k → V m → Nat) :
    nsum (fun x => nsum (fun y => f x y)) = nsum (fun y => nsum (fun x => f x y)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsum, ih, nsum_add]

theorem card_eq_nsum {k : Nat} (S : Subset k) : card S = nsum (fun x => (S x).toNat) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsum, card, ih]

/-- Sizes of the sections of a relation, summed either way. -/
theorem nsum_card_swap {k m : Nat} (R : V k → V m → Bool) :
    nsum (fun x => card (fun y => R x y)) = nsum (fun y => card (fun x => R x y)) := by
  simp only [card_eq_nsum]
  exact nsum_swap _

theorem nsum_ite {k : Nat} (S : Subset k) (c : Nat) :
    nsum (fun x => if S x = true then c else 0) = card S * c := by
  rw [card_eq_nsum, Nat.mul_comm, ← nsum_mul]
  exact nsum_congr (fun x => by cases S x <;> simp)

end AbelianWalsh
