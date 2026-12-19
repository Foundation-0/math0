prelude
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Impl
import Init.Data.List.Lemmas
import Init.Data.Fin.Lemmas
import Init.RCases

/-! Exact finite calculations for the third backward congruence in BACKWARD.md.
No primality or character distribution theorem is assumed here. -/

namespace Backward

abbrev Triple := Nat × Nat × Nat

def digits : List Nat := [1,2,3,4,5,6,7,8]

def square (n : Nat) : Bool := n.sqrt * n.sqrt == n

def allowed (a b c : Nat) : Bool :=
  let m := b*b*b*b
  let e := 4*b*c*(a*a+b*b)
  square (m+e) || (decide (e ≤ m) && square (m-e))

def triples : List Triple :=
  digits.flatMap fun a => digits.flatMap fun b =>
    (digits.filter fun c => allowed a b c).map fun c => (a,b,c)

def trim (ts : List Triple) : List Triple :=
  ts.filter fun (a,b,c) =>
    (ts.any fun (_,d,e) => d == a && e == b) &&
    (ts.any fun (d,e,_) => d == b && e == c)

def row0 : List Triple := [
 (1,1,1),(1,1,3),(1,1,6),(1,2,6),(1,3,3),(1,8,8),(2,1,4),(2,1,6),
 (2,2,2),(2,2,6),(2,4,1),(2,6,6),(3,1,2),(3,1,3),(3,3,3),(4,2,8),
 (4,4,4),(4,8,2),(5,1,6),(5,1,7),(5,5,5),(6,2,4),(6,2,6),(6,6,6),
 (7,4,1),(7,7,7),(8,4,3),(8,4,7),(8,8,1),(8,8,3),(8,8,8)]

def row1 : List Triple := [
 (1,1,1),(1,1,3),(1,2,6),(1,3,3),(2,2,2),(2,2,6),(2,6,6),
 (3,3,3),(4,4,4),(5,5,5),(6,6,6),(7,7,7),(8,8,8)]

def row2 : List Triple := [
 (1,1,1),(1,1,3),(1,3,3),(2,2,2),(2,2,6),(2,6,6),
 (3,3,3),(4,4,4),(5,5,5),(6,6,6),(7,7,7),(8,8,8)]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem table_initial : triples = row0 := by decide +kernel
theorem table_once : trim row0 = row1 := by decide +kernel
theorem table_twice : trim row1 = row2 := by decide +kernel

theorem finite_table : trim (trim triples) = row2 := by
  rw [table_initial,table_once,table_twice]

theorem prime_test_157 : ∀ i : Fin 157, 2 ≤ i.val → 157 % i.val ≠ 0 := by
  decide +kernel

theorem first_roots : ∀ r : Fin 157, r*r = 9 → r = 3 ∨ r = 154 := by
  decide +kernel

theorem second_roots : ∀ t : Fin 157,
    t*t + 2*3 ≠ t ∧ (t*t + 2*154 = t → t = 3 ∨ t = 155) := by
  decide +kernel

theorem last_roots : ∀ z : Fin 157,
    z*z + 3*3 ≠ 2*z ∧ z*z + 3*155 ≠ 2*z := by
  decide +kernel

/-- The three scaled equations for jumps d,d,d,9d have no solution mod 157. -/
theorem no_switch_mod_157 (r t z : Fin 157)
    (hr : r*r = 9) (ht : t*t + 2*r = t) (hz : z*z + 3*t = 2*z) : False := by
  rcases first_roots r hr with h | h
  · rw [h] at ht
    exact (second_roots t).1 ht
  · rw [h] at ht
    rcases (second_roots t).2 ht with e | e
    · rw [e] at hz
      exact (last_roots z).1 hz
    · rw [e] at hz
      exact (last_roots z).2 hz

#print axioms finite_table
#print axioms prime_test_157
#print axioms no_switch_mod_157

end Backward

namespace Backward

theorem test_square (n : Nat) : square n = true ↔ ∃ r : Nat, n = r*r := by
  unfold square
  rw [beq_iff_eq]
  constructor
  · exact fun h => ⟨n.sqrt,h.symm⟩
  · rintro ⟨r,rfl⟩
    have h₁ : (r*r).sqrt ≤ r := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (r*r))
    have h₂ : r < (r*r).sqrt.succ :=
      Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (r*r))
    rw [Nat.le_antisymm h₁ (Nat.le_of_lt_succ h₂)]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem switch_pattern : ∀ x ∈ row2, ∀ y ∈ row2,
  x.2.1 = y.1 → x.2.2 = y.2.1 → y.2.1 ≠ y.2.2 →
  x.1 = x.2.1 ∧ x.2.1 = x.2.2 ∧ y.2.2 = 3*x.2.2 := by
  decide +kernel

#print axioms test_square
#print axioms switch_pattern
end Backward
