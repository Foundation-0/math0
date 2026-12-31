import LaverInverseLimit.Definable

/-!
# Kernel evaluation of small tables
-/
namespace LaverInverseLimit

/-- The table as a list of rows. -/
def table (m : Nat) : List (List Nat) :=
  (List.range (2 ^ m)).map fun a => (List.range (2 ^ m)).map fun b => laverMul m a b

theorem table_one : table 1 = [[0, 1], [0, 0]] := by decide +kernel

theorem table_two : table 2 = [[0, 1, 2, 3], [0, 2, 0, 2], [0, 3, 0, 3], [0, 0, 0, 0]] := by
  decide +kernel

theorem table_three : table 3 =
    [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 4, 6, 0, 2, 4, 6], [0, 3, 4, 7, 0, 3, 4, 7],
     [0, 4, 0, 4, 0, 4, 0, 4], [0, 5, 6, 7, 0, 5, 6, 7], [0, 6, 0, 6, 0, 6, 0, 6],
     [0, 7, 0, 7, 0, 7, 0, 7], [0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel

/-- Direct evaluation of the distributive law in `A_1, A_2, A_3`. -/
theorem leftDistrib_small : ∀ m, m < 4 → ∀ a, a < 2 ^ m → ∀ b, b < 2 ^ m → ∀ c, c < 2 ^ m →
    laverMul m a (laverMul m b c) = laverMul m (laverMul m a b) (laverMul m a c) := by
  decide +kernel

/-- Stored rows of the forward composition, from the top element down to element `a`.
The list is indexed by the complement mask. -/
def stored (N : Nat) : Nat → List (List Nat)
  | 0 => []
  | z + 1 =>
    let prev := stored N z
    prev ++ [(List.range N).foldl (fun acc _ =>
      match acc.getLast? with
      | none => [z]
      | some 0 => acc ++ [z]
      | some (s + 1) => acc ++ [(prev.getD s []).getD (N - 1 - z) 0]) []]

/-- The recursion evaluated with stored rows, for `A_4`: the complement row of `1` is
`14, 4, 2, 0` repeated, so `1` has period four although its mask has three zeros.
The `stored` function is an illustrative re-implementation of the row recursion; it is
not proved equal to the `laverMul` rows and supports no headline theorem. -/
theorem stored_row_one_four : (stored 16 15).getD 14 [] =
    [14, 4, 2, 0, 14, 4, 2, 0, 14, 4, 2, 0, 14, 4, 2, 0] := by decide +kernel

/-- Same stored-row check for `A_5`, with the same caveat: `stored` is illustrative and
not proved equal to `laverMul`. -/
theorem stored_row_one_five : ((stored 32 31).getD 30 []).take 4 = [30, 20, 18, 16] := by
  decide +kernel

end LaverInverseLimit
