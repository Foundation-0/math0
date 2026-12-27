-- Cross-multiplied BSD test with an explicit subgroup index.
-- Natural numbers represent scaled rational numerators and denominators.
import Init

theorem oddSquareGate (m D U I T : Nat)
    (upper : (2*m+1)^2 * D ≤ U * I^2 * T^2)
    (strict : U * I^2 * T^2 < 9 * D) :
    (2*m+1)^2 = 1 := by
  cases m with
  | zero => rfl
  | succ n =>
    have a : 3 ≤ 2 * (n + 1) + 1 := by omega
    have b : 9 ≤ (2 * (n + 1) + 1)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul a a
    exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_right D b))
      (Nat.lt_of_le_of_lt upper strict))

theorem sharpGate (D : Nat) : (2*1+1)^2 * D = 9 * D := by rfl

#print axioms oddSquareGate
#print axioms sharpGate
