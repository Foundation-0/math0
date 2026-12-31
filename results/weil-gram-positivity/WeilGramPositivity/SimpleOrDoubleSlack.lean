/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace WeilGramPositivity.Multiplicity

/-- One entry per distinct location. Zero entries, if present, carry no mass. -/
def mass (xs : List Nat) := xs.sum
def low (xs : List Nat) := (xs.map fun m => if m ≤ 2 then m else 0).sum
def second (xs : List Nat) := (xs.map fun m => m*m).sum
def doubles (xs : List Nat) := xs.count 2
def tailLoss (xs : List Nat) := (xs.map fun m => m*(m-3)).sum

private theorem contribution (m : Nat) :
    2*(if m ≤ 2 then m else 0)+m*m =
    3*m + 2*(if m == 2 then 1 else 0) + m*(m-3) := by
  match m with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have gt : 2 < n+3 := Nat.le_add_left 3 n
    rw [ite_eq_right (Nat.not_le_of_gt gt),show (n+3 == 2) = false by rfl,
      Nat.add_sub_cancel]
    simp only [Bool.false_eq_true,ite_false,Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.add_comm 3]

/-- Move the negative term to the right so that all arithmetic stays exact in Nat. -/
theorem slack (xs : List Nat) :
    2*low xs + second xs = 3*mass xs + 2*doubles xs + tailLoss xs := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    simp only [low,second,mass,doubles,tailLoss,List.map_cons,List.sum_cons,
      List.count_cons] at *
    simp only [Nat.mul_add]
    have pair (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by ac_rfl
    rw [pair, contribution, ih]
    ac_rfl

theorem integer_slack (xs : List Nat) :
    2*(low xs : Int) - 3*mass xs + second xs = 2*(doubles xs : Int) + tailLoss xs := by
  have := slack xs
  omega

theorem lone_double :
    low [2] = 2 ∧ second [2] = 4 ∧ 2*(low [2] : Int) - 3*mass [2] + second [2] = 2 := by
  decide +kernel

/-- If c = a/b bounds the second moment per unit mass, L/N ≥ (3-c)/2.
The cleared inequality also holds at zero mass and at b = 0. -/
theorem moment_bound (xs : List Nat) (a b : Nat) (h : b*second xs ≤ a*mass xs) :
    3*b*mass xs ≤ 2*b*low xs + a*mass xs := by
  have e := congrArg (b * ·) (slack xs)
  rw [Nat.mul_add,Nat.mul_add b (_ + _) _,Nat.mul_add b (3*_) _] at e
  rw [Nat.mul_left_comm b 2, Nat.mul_left_comm b 3] at e
  rw [Nat.mul_assoc, Nat.mul_assoc 2]
  omega

theorem sharp_bound (xs : List Nat) (h : 1250*second xs ≤ 1651*mass xs) :
    2099*mass xs ≤ 2500*low xs := by
  have := moment_bound xs 1651 1250 h
  omega

def witness := List.replicate 6297 1 ++ List.replicate 401 3

theorem sharp_witness :
    (∀ m ∈ witness, 0 < m) ∧ mass witness = 7500 ∧ low witness = 6297 ∧
    second witness = 9906 ∧ 1250*second witness = 1651*mass witness ∧
    2500*low witness = 2099*mass witness := by
  have totals (a b : Nat) :
      let xs := List.replicate a 1 ++ List.replicate b 3
      mass xs = a + b*3 ∧ low xs = a ∧ second xs = a+b*9 := by
    simp [mass,low,second,List.map_replicate,List.sum_replicate_nat]
  have e : mass witness = 7500 ∧ low witness = 6297 ∧ second witness = 9906 :=
    totals 6297 401
  refine ⟨?_,e.1,e.2.1,e.2.2,?_,?_⟩
  · intro m hm
    simp only [witness,List.mem_append,List.mem_replicate] at hm
    omega
  · rw [e.1,e.2.2]
  · rw [e.1,e.2.1]

end WeilGramPositivity.Multiplicity
