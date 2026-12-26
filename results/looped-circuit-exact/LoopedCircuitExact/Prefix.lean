/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace LoopedCircuitExact
namespace Prefix

/-- Exact numerator and denominator. The identity (0,0) is internal
and never emitted as an average. -/
abbrev Pair := Int × Nat
def join (a b : Pair) : Pair := (a.1 + b.1, a.2 + b.2)
def summary (xs : List Int) : Pair := (xs.sum, xs.length)

theorem monoid (a b c : Pair) :
    join (join a b) c = join a (join b c) ∧ join (0,0) a = a ∧ join a (0,0) = a := by
  simp [join, Int.add_assoc, Nat.add_assoc]

theorem append (xs ys : List Int) :
    summary (xs ++ ys) = join (summary xs) (summary ys) := by
  simp [summary, join, List.sum_append]

/-- The weight rule only needs exp(0) = 1. All other scores are
unreachable for the projections in the theorem. -/
structure Head where
  query : Int → Int
  key : Int → Int
  weight : Int → Nat
  unit : weight 0 = 1

def weighted (h : Head) (x : Int) (xs : List Int) : Pair :=
  let w := fun y => h.weight (h.query x * h.key y)
  ((xs.map fun y => (w y : Int) * y).sum, (xs.map w).sum)

/-- Recompute the full masked attention at each position. -/
def causal (h : Head) (pre : List Int) : List Int → List Pair
  | [] => []
  | x :: xs => weighted h x (pre ++ [x]) :: causal h (pre ++ [x]) xs

inductive Tree where
  | empty
  | leaf (x : Int)
  | node (total : Pair) (left right : Tree)

def total : Tree → Pair
  | .empty => (0,0)
  | .leaf x => (x,1)
  | .node a _ _ => a

def height : Tree → Nat
  | .empty | .leaf _ => 0
  | .node _ l r => max (height l) (height r) + 1

def branch (l r : Tree) := Tree.node (join (total l) (total r)) l r

/-- Split by position. The fuel is an upper bound on tree height. -/
def up : Nat → List Int → Tree
  | _, [] => .empty
  | _, [x] => .leaf x
  | 0, _ => .empty
  | n+1, xs =>
    let m := xs.length / 2
    branch (up n (xs.take m)) (up n (xs.drop m))

/-- Inclusive Blelloch scan. Both children can start once the right
child has its offset, computed from the cached left total. -/
def down (a : Pair) : Tree → List Pair
  | .empty => []
  | .leaf x => [join a (x,1)]
  | .node _ l r => down a l ++ down (join a (total l)) r

def linear (a : Pair) : List Int → List Pair
  | [] => []
  | x :: xs => join a (x,1) :: linear (join a (x,1)) xs

theorem linear_append (xs ys : List Int) (a : Pair) :
    linear a (xs ++ ys) = linear a xs ++ linear (join a (summary xs)) ys := by
  induction xs generalizing a with
  | nil => simp [linear, summary, (monoid a a a).2.2]
  | cons x xs ih =>
    simp only [List.cons_append, linear, ih]
    have h : summary (x::xs) = join (x,1) (summary xs) := by
      simpa [summary, join] using append [x] xs
    rw [h, (monoid a (x,1) (summary xs)).1]

theorem tree_spec (n : Nat) (xs : List Int) (bound : xs.length ≤ 2^n) :
    total (up n xs) = summary xs ∧ height (up n xs) ≤ n ∧
      ∀ a, down a (up n xs) = linear a xs := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simp [up, summary, total, height, down, linear]
    | [x] => simp [up, summary, total, height, down, linear]
    | _::_::_ => simp at bound
  | succ n ih =>
    match xs with
    | [] => simp [up, summary, total, height, down, linear]
    | [x] => simp [up, summary, total, height, down, linear]
    | x::y::zs =>
      let vs := x::y::zs
      let m := vs.length / 2
      rw [Nat.pow_succ] at bound
      have hv : vs.length ≤ 2^n * 2 := bound
      obtain ⟨tl, hl, dl⟩ := ih (vs.take m) (by rw [List.length_take]; unfold m; omega)
      obtain ⟨tr, hr, dr⟩ := ih (vs.drop m) (by rw [List.length_drop]; unfold m; omega)
      have build : up (n+1) vs = branch (up n (vs.take m)) (up n (vs.drop m)) := by
        rw [show vs = x::y::zs from rfl, up] <;> simp
      change total (up _ vs) = summary vs ∧ height (up _ vs) ≤ _ ∧
        ∀ a, down a (up _ vs) = linear a vs
      rw [build]
      refine ⟨?_, Nat.succ_le_succ (Nat.max_le.mpr ⟨hl,hr⟩), ?_⟩
      · rw [branch, total, tl, tr, ← append, List.take_append_drop]
      · intro a
        simp only [branch, down, tl, dl, dr, ← linear_append, List.take_append_drop]

theorem uniform (h : Head) (hq : ∀ x, h.query x = 0) (hk : ∀ x, h.key x = 0)
    (pre xs : List Int) : causal h pre xs = linear (summary pre) xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have value (ys : List Int) : weighted h x ys = summary ys := by
      simp [weighted, hq, hk, h.unit, List.map_const', List.sum_replicate_nat, summary]
    have one : summary [x] = (x,1) := by simp [summary]
    rw [causal, linear, ih, value, append, one]

def scan (xs : List Int) := up (xs.length.log2 + 1) xs

theorem at_index (xs : List Int) (a : Pair) (i : Nat) (hi : i < xs.length) :
    (linear a xs)[i]? = some (join a (summary (xs.take (i+1)))) := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [linear, summary]
    | succ i =>
      have h : i < xs.length := by simpa using hi
      rw [linear, List.getElem?_cons_succ, ih _ _ h, List.take_succ_cons]
      have e (ys : List Int) : summary (x::ys) = join (x,1) (summary ys) := by
        simpa [summary, join] using append [x] ys
      rw [e, (monoid _ _ _).1]

end Prefix
open Prefix

theorem prefix_avg_blelloch_equiv (h : Head) (hq : ∀ x, h.query x = 0)
    (hk : ∀ x, h.key x = 0) (xs : List Int) :
    causal h [] xs = down (0,0) (scan xs) ∧
    down (0,0) (scan xs) = linear (0,0) xs ∧
    (∀ i, i < xs.length → (down (0,0) (scan xs))[i]? =
      some ((xs.take (i+1)).sum, i+1)) ∧
    2 * height (scan xs) + 1 ≤ 2 * (xs.length.log2 + 1) + 1 := by
  obtain ⟨_, ht, eq⟩ := tree_spec _ xs (Nat.le_of_lt Nat.lt_log2_self)
  unfold scan
  rw [uniform h hq hk, eq, show summary [] = (0,0) by rfl]
  refine ⟨rfl, rfl, ?_, by omega⟩
  intro i hi
  rw [at_index _ _ _ hi, (monoid (summary _) (0,0) (0,0)).2.1]
  simp [summary, List.length_take_of_le hi]

theorem signed_example :
    down (0,0) (scan [3,-2,5]) = [(3,1),(1,2),(6,3)] := by decide

end LoopedCircuitExact
