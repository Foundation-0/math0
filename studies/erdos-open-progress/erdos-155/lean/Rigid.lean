/-! Finite certificate for the 13-mark search. Only Init is used. -/
namespace Rigid

-- Interleave extreme marks to reject branches as early as possible.
def example13 : List Nat := [1,115,2,113,13,108,19,100,22,84,45,59,49]
def shorter : List Nat := [1,3,6,26,38,44,60,71,86,90,99,100,107]

-- F and R are bit sets for the placed positions x and their reflections 350-x.
-- D is the bit set of used positive differences. At y, shifting F by y gives
-- the distances to points on the right, and shifting R by 350-y gives those
-- on the left. Intersecting these masks detects a duplicate mark or midpoint.
-- Here y ≤ 115 + 226 < 350 for every candidate.
def put (n y F R D : Nat) (next : Nat → Nat → Nat → Bool) : Bool :=
  let a := F >>> y
  let b := R >>> (350-y)
  let c := a ||| b
  Nat.ble c ((1 <<< n) - 1) &&
    Nat.beq (a &&& b) 0 && Nat.beq (c &&& D) 0 &&
    next (F ||| (1 <<< y)) (R ||| (1 <<< (350-y))) (D ||| c)

def walk (n h : Nat) : List Nat → Bool → Nat → Nat → Nat → Bool
  | [], erased, _, _, _ => erased
  | x :: xs, erased, F, R, D =>
    (!erased && walk n h xs true F R D) ||
    put n x F R D (walk n h xs erased) ||
    put n (x+h) F R D (walk n h xs erased)

def solves (h : Nat) : Bool := walk 112 h example13 false 0 0 0

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem initial : walk 115 0 example13 true 0 0 0 = true := by decide +kernel
theorem competitor : walk 107 0 shorter true 0 0 0 = true := by decide +kernel
theorem blocked : (List.range 227).any solves = false := by decide +kernel

end Rigid

#print axioms Rigid.initial
#print axioms Rigid.competitor
#print axioms Rigid.blocked

