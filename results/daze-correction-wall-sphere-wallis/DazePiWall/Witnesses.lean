/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import DazePiWall.Correction

namespace DazePiWall

/-- Numerators of rotate(flight(v)), on a denominator thirty times that
of v. The flight is diag(1/2,1/3) and the rotation has rows (3,-4)/5,
(4,3)/5. -/
def stepNumerators (v : Int × Int) : Int × Int :=
  (9*v.1 - 8*v.2, 12*v.1 + 6*v.2)

/-- The original two-prime orbit, represented at step n with denominator 30^n. -/
def orbitNumerators : Nat → Int × Int
  | 0 => (1, 2)
  | n + 1 => stepNumerators (orbitNumerators n)

def normSq (v : Int × Int) : Int := v.1^2 + v.2^2

/-- Accumulated loss numerator, on denominator 900^n.
The individual losses are 3x²/4 and 8y²/9. -/
def lossNumerator : Nat → Int
  | 0 => 0
  | n + 1 =>
    900 * lossNumerator n + 675 * (orbitNumerators n).1^2 + 800 * (orbitNumerators n).2^2

def dot (v w : Int × Int) : Int := v.1*w.1 + v.2*w.2

def wedge (v w : Int × Int) : Int := v.1*w.2 - v.2*w.1

def residualSq (v w : Int × Int) : Int := (v.1-w.1)^2 + (v.2-w.2)^2

/-- Ordered loss, contraction, Plücker identity and squared residual
bound, all with their exact positive denominators cleared. -/
def orbitCertificate (n : Nat) : Prop :=
  let v := orbitNumerators n
  let w := orbitNumerators (n+1)
  normSq (orbitNumerators 0) * 900^(n+1) - normSq w = lossNumerator (n+1) ∧
  normSq w * 4^(n+1) ≤ normSq (orbitNumerators 0) * 900^(n+1) ∧
  normSq v * normSq w - (dot v w)^2 = (wedge v w)^2 ∧
  225 * normSq v ≤ residualSq (30*v.1, 30*v.2) w

private instance (n : Nat) : Decidable (orbitCertificate n) := by
  unfold orbitCertificate
  infer_instance

/-- The six concrete iterations of the exact rational probe.
The Euclidean contraction constant is 1/2, hence the squared bound 1/4. -/
theorem twoPrimeWitnesses : ∀ n : Fin 6, orbitCertificate n.val := by
  decide +kernel

/-- Flight after rotation has the other pair of numerators (9x-12y,8x+6y)
on the same denominator 30. -/
theorem flight_rotation_noncommuting :
    stepNumerators (1, 2) ≠ (9*1 - 12*2, 8*1 + 6*2) := by
  decide +kernel

/-- Rational scalar norm with denominator 4.
At a = 1 and returned = 1/2, a terminal of 1/4 attains the strict lower
bound, and a terminal of 1/2 attains the zero bound. -/
theorem sharpCorrectionWitnesses :
    (4 : Int) * 2 ≤ 2 * 4 ∧
    (1 : Int) < 4 - 2 ∧
    (Int.natAbs (4 - 2 - 1) : Int) = 4 - 2 - 1 ∧
    (Int.natAbs (4 - 2 - 2) : Int) = 0 := by
  decide +kernel

end DazePiWall
