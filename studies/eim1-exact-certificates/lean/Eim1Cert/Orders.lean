import Eim1Cert.Basic
/-!
# How many orders the beats leave open

Each meeting with a beat has two possible orders, one bit. Meetings that share an arrival are tied
by parity equations, and a known time fixes a bit. `rep v` names the component of `v`.
-/
namespace Eim1.Orders
open Eim1

/-- `x v` and `x w` differ by `c`. -/
abbrev Tie := Nat × Nat × Bool
def Meets (ties : List Tie) (pins : List (Nat × Bool)) (x : Nat → Bool) : Prop :=
  (∀ t, t ∈ ties → (x t.1 ^^ x t.2.1) = t.2.2) ∧ ∀ p, p ∈ pins → x p.1 = p.2

/-- `v` and `w` are joined by a chain of ties. -/
inductive Joined (ties : List Tie) : Nat → Nat → Prop
  | refl (v) : Joined ties v v
  | ahead {u v w c} : Joined ties u v → (v, w, c) ∈ ties → Joined ties u w
  | back {u v w c} : Joined ties u v → (w, v, c) ∈ ties → Joined ties u w

/-- The value listed for `u`. -/
def value : List Nat → List Bool → Nat → Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | a :: as, b :: bs, u => if a = u then b else value as bs u
/-- Start from one solution and flip the chosen components. -/
def flip (x0 : Nat → Bool) (rep : Nat → Nat) (free : List Nat) (bits : List Bool) (v : Nat) : Bool :=
  x0 v ^^ value free bits (rep v)

theorem value_out : ∀ (as : List Nat) (bs : List Bool) (u), ¬ u ∈ as → value as bs u = false
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, u, h => by
    have : ¬ a = u := fun e => h (e ▸ .head _)
    unfold value; simp only [this, ↓reduceIte]; exact value_out as bs u fun q => h (.tail _ q)

theorem mem_or (u : Nat) : ∀ l : List Nat, u ∈ l ∨ ¬ u ∈ l
  | [] => Or.inr fun h => (nomatch h)
  | a :: l => by
    by_cases e : u = a
    · exact Or.inl (e ▸ .head _)
    · cases mem_or u l with
      | inl h => exact Or.inl (.tail _ h)
      | inr h =>
        refine Or.inr fun q => ?_
        cases q with
        | head => exact e rfl
        | tail _ q => exact h q

inductive Distinct : List Nat → Prop
  | nil : Distinct []
  | cons {a l} : ¬ a ∈ l → Distinct l → Distinct (a :: l)

/-- Every choice of values on a list without repeats comes from exactly one list of bits. -/
theorem value_exists (f : Nat → Bool) : ∀ {as}, Distinct as →
    ∃ bs, bs.length = as.length ∧ (∀ u, u ∈ as → value as bs u = f u) ∧
      ∀ cs, cs.length = as.length → (∀ u, u ∈ as → value as cs u = f u) → cs = bs
  | [], _ => ⟨[], rfl, fun _ h => (nomatch h), fun cs h _ => match cs, h with | [], _ => rfl⟩
  | a :: as, .cons ha hd => by
    obtain ⟨bs, h1, h2, h3⟩ := value_exists f hd
    refine ⟨f a :: bs, congrArg Nat.succ h1, fun u hu => ?_, fun cs hc h => ?_⟩
    · unfold value
      by_cases e : a = u
      · simp only [e, ↓reduceIte]
      · simp only [e, ↓reduceIte]
        cases hu with
        | head => exact absurd rfl e
        | tail _ q => exact h2 u q
    · match cs, hc with
      | c :: cs, hc =>
        have e1 : c = f a := by
          have := h a (.head _); unfold value at this; simp only [↓reduceIte] at this; exact this
        have e2 : cs = bs := h3 cs (Nat.succ.inj hc) fun u hu => by
          have := h u (.tail _ hu)
          have ne : ¬ a = u := fun e => ha (e ▸ hu)
          unfold value at this; simp only [ne, ↓reduceIte] at this; exact this
        rw [e1, e2]

theorem xor_same (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by cases a <;> cases b <;> cases c <;> rfl
theorem xor_cancel {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two solutions differ by the same bit all along a component. -/
theorem same_difference {ties pins} {x y : Nat → Bool} (hx : Meets ties pins x) (hy : Meets ties pins y)
    {u v} (j : Joined ties u v) : (x u ^^ y u) = (x v ^^ y v) := by
  induction j with
  | refl => rfl
  | ahead _ m ih => rw [ih]; exact xor_cancel ((hx.1 _ m).trans (hy.1 _ m).symm)
  | back _ m ih => rw [ih]; exact (xor_cancel ((hx.1 _ m).trans (hy.1 _ m).symm)).symm

/-- **The orders form a cube.** Suppose one order `x0` fits, `rep` names the components, and
`free` lists the components without a pin. Then every list of `free.length` bits gives a fitting
order, and every fitting order comes from exactly one such list. So there are `2^f` of them. -/
theorem order_cube {ties pins x0} (h0 : Meets ties pins x0) (rep : Nat → Nat) (free : List Nat) (hd : Distinct free)
    (hr : ∀ v, Joined ties (rep v) v) (hc : ∀ t, t ∈ ties → rep t.1 = rep t.2.1)
    (hp : ∀ p, p ∈ pins → ¬ rep p.1 ∈ free) (hu' : ∀ u, u ∈ free → rep u = u)
    (hf : ∀ v, ¬ rep v ∈ free → ∃ p, p ∈ pins ∧ rep p.1 = rep v) :
    (∀ bits, Meets ties pins (flip x0 rep free bits)) ∧
    ∀ x, Meets ties pins x → ∃ bits, bits.length = free.length ∧ (∀ v, x v = flip x0 rep free bits v) ∧
      ∀ cs, cs.length = free.length → (∀ v, x v = flip x0 rep free cs v) → cs = bits := by
  constructor
  · intro bits
    refine ⟨fun t ht => ?_, fun p m => ?_⟩
    · unfold flip; rw [hc t ht, xor_same]; exact h0.1 t ht
    · unfold flip; rw [value_out free bits _ (hp p m), h0.2 p m, Bool.xor_false]
  · intro x hx
    obtain ⟨bs, h1, h2, h3⟩ := value_exists (fun u => x u ^^ x0 u) hd
    have undo (a b : Bool) : a = (b ^^ (a ^^ b)) := by cases a <;> cases b <;> rfl
    have undo2 (a b c : Bool) (h : a = (b ^^ c)) : c = (a ^^ b) := by
      revert h; cases a <;> cases b <;> cases c <;> decide
    refine ⟨bs, h1, fun v => ?_, fun cs hl h => h3 cs hl fun u hu => ?_⟩
    · unfold flip
      have s := same_difference hx h0 (hr v)
      cases mem_or (rep v) free with
      | inl m => rw [h2 _ m, s]; exact undo _ _
      | inr m =>
        obtain ⟨p, pm, pe⟩ := hf v m
        have s2 := same_difference hx h0 (hr p.1)
        rw [pe, s, hx.2 p pm, h0.2 p pm, Bool.xor_self] at s2
        rw [value_out free bs _ m]
        have := undo (x v) (x0 v)
        rw [s2] at this; exact this
    · have := h u
      unfold flip at this; rw [hu' u hu] at this
      exact undo2 _ _ _ this

/-- All lists of `f` bits. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | f + 1 => (cube f).map (false :: ·) ++ (cube f).map (true :: ·)
theorem cube_length : ∀ f, (cube f).length = 2 ^ f
  | 0 => rfl
  | f + 1 => by
    show ((cube f).map _ ++ (cube f).map _).length = _
    rw [List.length_append, List.length_map, List.length_map, cube_length f, Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
theorem mem_cube : ∀ f (bs : List Bool), bs ∈ cube f ↔ bs.length = f
  | 0, [] => ⟨fun _ => rfl, fun _ => .head _⟩
  | 0, b :: bs => ⟨fun h => (by cases h with | tail _ h => cases h), fun h => (nomatch h)⟩
  | f + 1, bs => by
    show bs ∈ (cube f).map _ ++ (cube f).map _ ↔ _
    rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · intro h
      cases h with
      | inl h => obtain ⟨c, h1, h2⟩ := h; rw [← h2]; exact congrArg Nat.succ ((mem_cube f c).mp h1)
      | inr h => obtain ⟨c, h1, h2⟩ := h; rw [← h2]; exact congrArg Nat.succ ((mem_cube f c).mp h1)
    · intro h
      match bs, h with
      | false :: c, h => exact Or.inl ⟨c, (mem_cube f c).mpr (Nat.succ.inj h), rfl⟩
      | true :: c, h => exact Or.inr ⟨c, (mem_cube f c).mpr (Nat.succ.inj h), rfl⟩

/-! Undelayed pairs that all meet at time 1 with a beat of 1. One arrival of each pair is at 0. -/

def differ (ties : List (Nat × Nat)) (bs : List Bool) : Bool :=
  ties.all fun t => value (List.range bs.length) bs t.1 ^^ value (List.range bs.length) bs t.2
def orders (n : Nat) (ties : List (Nat × Nat)) : Nat := ((cube n).filter (differ ties)).length

/-- A triangle is impossible, a four-cycle has two orders, and two separate pairs have four. -/
theorem small_cases : orders 3 [(0, 1), (1, 2), (2, 0)] = 0 ∧ orders 4 [(0, 1), (1, 2), (2, 3), (3, 0)] = 2 ∧
    orders 4 [(0, 1), (2, 3)] = 4 := by decide +kernel

end Eim1.Orders
