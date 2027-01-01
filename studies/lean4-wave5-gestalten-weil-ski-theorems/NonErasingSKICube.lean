-- uncompiled_source
-- NO_FORCED_LINK. Finite terms and logical recovery, with no physical cost claim.
import Mathlib

namespace NonErasingSKICube

-- Data leaves carry natural numbers. Primitive leaves are distinct from data.
inductive Term where
  | atom (id : Nat)
  | I
  | B
  | C
  | W
  | S
  | K
  | app (f x : Term)

-- The rule and path are public. No operand or original subtree is stored here.
inductive Cmd where
  | fireI
  | fireB
  | fireC
  | fireW
  | fireS
  | left (p : Cmd)
  | right (p : Cmd)

-- The last index is an accounting witness, never supplied to the inverse.
inductive Step : Cmd → Term → Term → Option Term → Prop where
  | ident (x : Term) : Step .fireI (.app .I x) x none
  | compose (f g x : Term) :
      Step .fireB (.app (.app (.app .B f) g) x) (.app f (.app g x)) none
  | exchange (f g x : Term) :
      Step .fireC (.app (.app (.app .C f) g) x) (.app (.app f x) g) none
  | copy (f x : Term) :
      Step .fireW (.app (.app .W f) x) (.app (.app f x) x) (some x)
  | substRule (f g x : Term) :
      Step .fireS (.app (.app (.app .S f) g) x)
        (.app (.app f x) (.app g x)) (some x)
  | left {p : Cmd} {x y : Term} {z : Option Term} (v : Term) (h : Step p x y z) :
      Step (.left p) (.app x v) (.app y v) z
  | right {p : Cmd} {x y : Term} {z : Option Term} (v : Term) (h : Step p x y z) :
      Step (.right p) (.app v x) (.app v y) z

def V_atom (a : Nat) : Term → Nat
  | .atom b => if a = b then 1 else 0
  | .app f x => V_atom a f + V_atom a x
  | _ => 0

-- Tree weight in leaves. Firing consumes one primitive leaf.
def W_step : Term → Nat
  | .app f x => W_step f + W_step x
  | _ => 1

def copiedAtoms (a : Nat) : Option Term → Nat
  | none => 0
  | some x => V_atom a x

def copiedLeaves : Option Term → Nat
  | none => 0
  | some x => W_step x

-- Values off the reachable image are immaterial.
def undo : Cmd → Term → Term
  | .fireI, x => .app .I x
  | .fireB, .app f (.app g x) => .app (.app (.app .B f) g) x
  | .fireC, .app (.app f x) g => .app (.app (.app .C f) g) x
  | .fireW, .app (.app f x) _ => .app (.app .W f) x
  | .fireS, .app (.app f x) (.app g _) => .app (.app (.app .S f) g) x
  | .left p, .app x v => .app (undo p x) v
  | .right p, .app v x => .app v (undo p x)
  | _, t => t

theorem step_atoms (a : Nat) {p : Cmd} {x y : Term} {z : Option Term}
    (h : Step p x y z) : V_atom a y = V_atom a x + copiedAtoms a z := by
  induction h <;> simp only [V_atom, copiedAtoms] <;> omega

theorem step_weight {p : Cmd} {x y : Term} {z : Option Term}
    (h : Step p x y z) : W_step y + 1 = W_step x + copiedLeaves z := by
  induction h <;> simp only [W_step, copiedLeaves] <;> omega

theorem step_undo {p : Cmd} {x y : Term} {z : Option Term}
    (h : Step p x y z) : undo p y = x := by
  induction h <;> simp_all [undo]

-- Commands are in forward order. The tail must be undone first.
def I_undo : List Cmd → Term → Term
  | [], y => y
  | p :: ps, y => undo p (I_undo ps y)

inductive Trace : List Cmd → Term → Term → (Nat → Nat) → Nat → Prop where
  | nil (x : Term) : Trace [] x x (fun _ => 0) 0
  | cons {p : Cmd} {ps : List Cmd} {x y t : Term} {z : Option Term}
      {extra : Nat → Nat} {added : Nat} (hs : Step p x y z)
      (ht : Trace ps y t extra added) :
      Trace (p :: ps) x t (fun a => copiedAtoms a z + extra a) (copiedLeaves z + added)

theorem conservation_cube {ps : List Cmd} {x t : Term} {extra : Nat → Nat}
    {added : Nat} (h : Trace ps x t extra added) :
    (∀ a, V_atom a t = V_atom a x + extra a) ∧
    W_step t + ps.length = W_step x + added ∧
    I_undo ps t = x := by
  induction h with
  | nil x => simp [I_undo]
  | cons hs ht ih =>
    obtain ⟨ha, hw, hu⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [ha a, step_atoms a hs, Nat.add_assoc]
    · simp only [List.length_cons]
      have hw' := step_weight hs
      omega
    · rw [I_undo, hu, step_undo hs]

theorem non_erasing {ps : List Cmd} {x t : Term} {extra : Nat → Nat}
    {added : Nat} (h : Trace ps x t extra added) (a : Nat) :
    V_atom a x ≤ V_atom a t := by
  rw [(conservation_cube h).1 a]
  exact Nat.le_add_right _ _

-- On a single observation fibre, X indexes distinguishable original states.
-- This applies to graphs with any fixed public information, including schedules.
def Recoverable {X Y Z : Type} (source : X → Z) (observe : X → Y) (b : Nat) : Prop :=
  ∃ (tag : X → Fin (2 ^ b)) (decode : Y → Fin (2 ^ b) → Z),
    ∀ i, decode (observe i) (tag i) = source i

theorem undo_bits_lower_bound {X Y Z : Type} [Fintype X]
    {source : X → Z} {observe : X → Y} {b : Nat} (distinct : Function.Injective source)
    (fixed : ∀ i j, observe i = observe j) (h : Recoverable source observe b) :
    Fintype.card X ≤ 2 ^ b := by
  obtain ⟨tag, decode, recover⟩ := h
  have inj : Function.Injective tag := by
    intro i j hij
    apply distinct
    rw [← recover i, ← recover j, fixed i j, hij]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tag inj

theorem exact_undo_width {X Y Z : Type} [Fintype X] [Nonempty X]
    {source : X → Z} {observe : X → Y} (distinct : Function.Injective source)
    (fixed : ∀ i j, observe i = observe j) (b : Nat) :
    Recoverable source observe b ↔ Fintype.card X ≤ 2 ^ b := by
  constructor
  · exact undo_bits_lower_bound distinct fixed
  · intro h
    let rank := Fintype.equivFin X
    let tag : X → Fin (2 ^ b) := fun i => ⟨(rank i).val, lt_of_lt_of_le (rank i).isLt h⟩
    have inj : Function.Injective tag := by
      intro i j hij
      apply rank.injective
      apply Fin.ext
      have hval := congrArg (fun k : Fin (2 ^ b) => k.val) hij
      exact hval
    refine ⟨tag, fun _ k => source (Function.invFun tag k), ?_⟩
    intro i
    exact congrArg source (Function.leftInverse_invFun inj i)

-- K f x exposes f alone. Its discarded argument now indexes an entire fibre.
def beforeK (f x : Term) : Term := .app (.app .K f) x

def eraseK (t : Term) : Term :=
  match t with
  | .app (.app .K f) _ => f
  | u => u

theorem erased_atom :
    V_atom 0 (eraseK (beforeK (.atom 1) (.atom 0))) = 0 ∧
    V_atom 0 (beforeK (.atom 1) (.atom 0)) = 1 := by
  decide

def kSource (f : Term) (m : Nat) (i : Fin m) : Term := beforeK f (.atom i.val)

theorem erasure_width (f : Term) (m b : Nat) :
    Recoverable (kSource f m) (fun i => eraseK (kSource f m i)) b ↔ m ≤ 2 ^ b := by
  constructor
  · intro h
    have inj : Function.Injective (kSource f m) := by
      intro i j hij
      apply Fin.ext
      simpa [kSource, beforeK] using hij
    have fixed : ∀ i j, eraseK (kSource f m i) = eraseK (kSource f m j) := fun _ _ => rfl
    simpa only [Fintype.card_fin] using undo_bits_lower_bound inj fixed h
  · intro h
    refine ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩, fun y k => beforeK y (.atom k.val), ?_⟩
    intro i
    rfl

theorem ternary_widths (f : Term) :
    (¬ Recoverable (kSource f 3) (fun i => eraseK (kSource f 3 i)) 1) ∧
    Recoverable (kSource f 3) (fun i => eraseK (kSource f 3 i)) 2 ∧
    (¬ Recoverable (kSource f 27) (fun i => eraseK (kSource f 27 i)) 4) ∧
    Recoverable (kSource f 27) (fun i => eraseK (kSource f 27 i)) 5 := by
  simp only [erasure_width]
  decide

end NonErasingSKICube
