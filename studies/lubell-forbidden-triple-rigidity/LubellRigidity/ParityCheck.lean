import LubellRigidity.Variants
/-!
# The row checker used for agreement with the independent Python program
-/

namespace LubellRigidity

instance {n : Nat} (F : List (Sub n)) : Decidable (Legal F) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬ _))

/-- The set encoded by a bit mask. -/
def ofMask (n m : Nat) : Sub n := fun i => m / 2 ^ i.1 % 2 == 1

/-- One row agrees with the Lean definitions. -/
def rowOk (r : Nat × List Nat × Bool × Nat × Nat) : Bool :=
  let F := r.2.1.map (ofMask r.1)
  decide F.Nodup && (decide (Legal F) == r.2.2.1) && decide (lubell F ≈ ⟨r.2.2.2.1, r.2.2.2.2⟩)

instance (x y : Frac) : Decidable (x ≈ y) := inferInstanceAs (Decidable (_ = _))

/-- Wrong rows are rejected: a wrong flag, a wrong weight, a repeated set. -/
theorem parity_rejects :
    [(4, [1, 2, 3, 7, 11], false, 7, 6), (4, [1, 2, 3, 7, 11], true, 8, 7),
     (4, [1, 3, 4], true, 2, 3), (4, [1, 1], true, 1, 2)].any rowOk = false := by decide +kernel

end LubellRigidity
