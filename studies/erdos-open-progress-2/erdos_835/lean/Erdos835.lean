import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Arithmetic certificates and one field lemma used in the notes on Erdős #835.
Nothing here asserts or refutes the existence of a colouring.
-/

namespace Erdos835

/-- The number of 16-subsets of a 32-set, and the size of each of the 17
colour classes, which is the Catalan number `C 16`. -/
theorem middle_layer : Nat.choose 32 16 = 601080390 ∧ 601080390 = 17 * 35357670 := by
  decide

/-- Single-system divisibility: `λ_r = C(k+r, r)/(k+1)` is an integer for all
`1 ≤ r ≤ k` exactly when `k+1` is prime, checked for `3 ≤ k+1 ≤ 31`. -/
theorem lambda_integral_iff_prime :
    ∀ p < 32, 3 ≤ p →
      (Nat.Prime p ↔ ∀ r < p - 1, p ∣ Nat.choose (p + r) (r + 1)) := by
  decide

/-- The two exchanged-point count `C(30,15)/(16·17)`. -/
theorem exchange_count : Nat.choose 30 15 = 16 * 17 * 570285 := by
  decide

/-- Sizes of the two partial domains (joined derived system and cyclic partial
colouring), counting complements. -/
theorem domain_sizes :
    2 * (17 + 15 * Nat.choose 17 2 + Nat.choose 17 3) = 5474 ∧
    2 * (17 + 15 * Nat.choose 17 2 + 11 * 17 * Nat.choose 15 2) = 43384 ∧
    Nat.choose 32 16 - 43384 = 601037006 := by
  decide

/-- Orbit-count bounds for a point group of order at most 21. -/
theorem orbit_bounds :
    21 * 28622875 < Nat.choose 32 16 ∧ Nat.choose 32 16 ≤ 21 * 28622876 ∧
    42 * 14311437 < Nat.choose 32 16 ∧ Nat.choose 32 16 ≤ 42 * 14311438 := by
  decide

/-- Arithmetic in the involution cases `f = 2` and `f = 0`. -/
theorem involution_counts :
    2 ^ 15 + 16 * Nat.choose 15 7 = 17 * 7984 ∧
    2 ^ 16 - Nat.choose 16 8 = 17 * 3098 := by
  decide

/-- The cycle-type sieve: for a prime `p`, a point permutation with `a` cycles
of length `p` and a colour permutation with `b` cycles of length `p` must
satisfy `b = a - j` whenever `j` whole cycles fit in an invariant 15-set. -/
def survives (p a b : ℕ) : Bool :=
  (List.range (a + 1)).all fun j =>
    if p * j ≤ 15 ∧ 15 - p * j ≤ 32 - p * a then b == a - j else true

/-- All surviving `(p, a, b)` with `p` an odd prime below 32,
`1 ≤ a ≤ 32/p`, `0 ≤ b ≤ 17/p`. -/
def sieveTable : List (ℕ × ℕ × ℕ) :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31].flatMap fun p =>
    ((List.range (32 / p)).map (· + 1)).flatMap fun a =>
      ((List.range (17 / p + 1)).filter fun b => survives p a b).map fun b => (p, a, b)

theorem sieve_table :
    sieveTable = [(3, 10, 5), (5, 6, 3), (7, 4, 2), (11, 2, 1), (13, 2, 1),
      (17, 1, 1), (19, 1, 0), (23, 1, 0), (29, 1, 0), (31, 1, 0)] := by
  decide

/-- The additive bound at `k = 16`: inequality (3) of the binary-measurement
note fails for `d = 1, 2, 3`, written with cleared denominators, and
`C(32,3) > 17^3`. -/
theorem additive_k16 :
    Nat.choose 2 1 * (Nat.choose 16 1) < 34 * Nat.choose 16 1 + Nat.choose 2 1 * 16 ∧
    Nat.choose 4 2 * (Nat.choose 16 2 + 16) < 34 * Nat.choose 16 2 ∧
    Nat.choose 6 3 * Nat.choose 16 3 < 34 * Nat.choose 16 3 + Nat.choose 6 3 * 16 ∧
    17 ^ 3 < Nat.choose 32 3 ∧ Nat.choose 32 3 = 4960 := by
  decide

/-- The middle-difference inequality at `k = 8`: `C(C-1) > (k-1)(2^k + C)`. -/
theorem binary_k8 : Nat.choose 8 4 * (Nat.choose 8 4 - 1) > 7 * (2 ^ 8 + Nat.choose 8 4) := by
  decide

/-- Width-two window at `k = 16`: `λ_2 = C(18,2)/17 = 9` is odd. -/
theorem window_k16 : Nat.choose 18 2 = 17 * 9 ∧ 9 % 2 = 1 := by
  decide

/-- Over any field, three pairwise distinct elements cannot have equal squares.
This is the final step of the determinant obstruction. -/
theorem three_equal_squares {F : Type*} [Field F] {x y z : F}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : x ^ 2 = y ^ 2) (h2 : x ^ 2 = z ^ 2) : False := by
  have ey : (x - y) * (x + y) = 0 := by ring_nf; rw [h1]; ring
  have ez : (x - z) * (x + z) = 0 := by ring_nf; rw [h2]; ring
  rcases mul_eq_zero.mp ey with h | hy
  · exact hxy (sub_eq_zero.mp h)
  rcases mul_eq_zero.mp ez with h | hz
  · exact hxz (sub_eq_zero.mp h)
  apply hyz
  have : y = -x := by linear_combination hy
  have : z = -x := by linear_combination hz
  simp_all

end Erdos835

#print axioms Erdos835.middle_layer
#print axioms Erdos835.lambda_integral_iff_prime
#print axioms Erdos835.exchange_count
#print axioms Erdos835.domain_sizes
#print axioms Erdos835.orbit_bounds
#print axioms Erdos835.involution_counts
#print axioms Erdos835.sieve_table
#print axioms Erdos835.additive_k16
#print axioms Erdos835.binary_k8
#print axioms Erdos835.window_k16
#print axioms Erdos835.three_equal_squares
