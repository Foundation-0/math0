import Init

namespace CofactorEscape

/-! Part A: exact constant chain of the all-even lower bound `n > d^(7/6)/128`. -/

/-- Exceptional-pair sampling step: `28672 t^3 < (64 t)^3`. -/
theorem exceptional_constant (t : Nat) (ht : 1 ≤ t) : 28672 * t ^ 3 < (64 * t) ^ 3 := by
  rw [Nat.mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (n := 3) ht)

/-- Triple sampling step: `262144 t^4 ≤ (64 t)^6`. -/
theorem triple_constant (t : Nat) (ht : 1 ≤ t) : 262144 * t ^ 4 ≤ (64 * t) ^ 6 := by
  rw [Nat.mul_pow]
  have h1 : t ^ 4 ≤ t ^ 6 := Nat.pow_le_pow_right ht (by decide)
  have h2 : 262144 ≤ 64 ^ 6 := by decide
  exact Nat.mul_le_mul h2 h1

/-- Final step: `d < (64 t)^6` and `t d ≤ 2 n` give `d^7 < (128 n)^6`,
that is `n > d^(7/6)/128`. -/
theorem final_exponent (d t n : Nat) (hd : 0 < d) (h : d < (64 * t) ^ 6)
    (ht : t * d ≤ 2 * n) : d ^ 7 < (128 * n) ^ 6 := by
  have e1 : d ^ 7 = d ^ 6 * d := by rw [Nat.pow_succ]
  have e2 : d ^ 6 * d < d ^ 6 * (64 * t) ^ 6 :=
    Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n := 6) hd)
  have e3 : d ^ 6 * (64 * t) ^ 6 = (64 * (t * d)) ^ 6 := by
    rw [← Nat.mul_pow]; congr 1
    rw [Nat.mul_comm d (64 * t), Nat.mul_assoc]
  have e4 : 64 * (t * d) ≤ 128 * n := by omega
  have e5 : (64 * (t * d)) ^ 6 ≤ (128 * n) ^ 6 := Nat.pow_le_pow_left e4 6
  omega

/-! Part B: the Cramer (cofactor) syzygy identity behind the wall. -/

/-- Laplace / Cramer identity for a 3 x 4 matrix over any commutative ring:
a row of the matrix is orthogonal to its signed maximal-minor vector. -/
theorem cramer_3x4 {R : Type} [Lean.Grind.CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 r0 r1 r2 r3 : R)
    (hr : (r0 = a0 ∧ r1 = a1 ∧ r2 = a2 ∧ r3 = a3) ∨
          (r0 = b0 ∧ r1 = b1 ∧ r2 = b2 ∧ r3 = b3) ∨
          (r0 = c0 ∧ r1 = c1 ∧ r2 = c2 ∧ r3 = c3)) :
    r0 * (a1*(b2*c3 - b3*c2) - a2*(b1*c3 - b3*c1) + a3*(b1*c2 - b2*c1))
      - r1 * (a0*(b2*c3 - b3*c2) - a2*(b0*c3 - b3*c0) + a3*(b0*c2 - b2*c0))
      + r2 * (a0*(b1*c3 - b3*c1) - a1*(b0*c3 - b3*c0) + a3*(b0*c1 - b1*c0))
      - r3 * (a0*(b1*c2 - b2*c1) - a1*(b0*c2 - b2*c0) + a2*(b0*c1 - b1*c0)) = 0 := by
  rcases hr with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    subst h0 h1 h2 h3 <;> grind

/-! Support permanent ceilings (exact, by kernel evaluation). -/

/-- All `k`-element sublists of a list, in order. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def permAux : List (List Bool) → List Nat → Nat
  | [], _ => 1
  | row :: rest, cols =>
    cols.foldl (fun acc c =>
      if row.getD c false then acc + permAux rest (cols.erase c) else acc) 0

/-- `Gamma(S) = min over (m+1)-column sets J with nonzero value of sum_{j in J} perm(S[:, J - j])`. -/
def gammaVals (S : List (List Bool)) (N : Nat) : List Nat :=
  let m := S.length
  (choose (m + 1) (List.range N)).map
    (fun J => J.foldl (fun acc j => acc + permAux S (J.erase j)) 0)

def minPos (l : List Nat) : Nat :=
  l.foldl (fun acc v => if v == 0 then acc else if acc == 0 then v else Nat.min acc v) 0

/-- All-ones `3 x 8` support of the two-block weight-8 lift. -/
def allOnes38 : List (List Bool) := List.replicate 3 (List.replicate 8 true)

/-- Pair-deleted `4 x 10` support: row `i` vanishes on columns `2i, 2i+1`. -/
def pairDeleted410 : List (List Bool) :=
  (List.range 4).map (fun i => (List.range 10).map (fun c => c / 2 != i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The two-block wall: every cofactor of `J_{3x8}` has support weight `(m+1) m! = 24`. -/
theorem wall_3x8 : minPos (gammaVals allOnes38 8) = 24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The pair-deleted row-weight-8 support has support ceiling 40 > 24. -/
theorem ceiling_4x10 : minPos (gammaVals pairDeleted410 10) = 40 := by decide +kernel

end CofactorEscape
