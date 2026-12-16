import Init

/- Finite arithmetic for the equal-weight exponent problem.
   a ≥ m, 2a > (2m-1)b, k^a divides b m²(m²-1). -/

def denominators (a : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (a+1)).flatMap fun m =>
    if m < 2 then [] else
    (List.range a).flatMap fun b =>
      if b == 0 || 2*a ≤ (2*m-1)*b || Nat.gcd a b != 1 then [] else
      let z := b*m*m*(m*m-1)
      ((List.range 7).filter fun k => 2 ≤ k && z % k^a == 0).map fun k => (m,a,b,k)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- z < 2a^4 < 7^a on the finite range.
theorem cutoff :
    ((List.range 18).all fun a => a < 2 || 2*a^4 < 7^a) = true := by decide

theorem sieve : (List.range 18).flatMap denominators =
    [(2,2,1,2), (3,3,1,2), (4,4,1,2)] := by decide

-- F = k B - j A = f L² + g L + h after clearing y = N/D.
-- A linear polynomial is stored as (constant, slope).
-- Reduce modulo 101. The ordinary subtractions in B and V have
-- nonnegative results since m >= 2 and j > k on all eight rows.
abbrev Lin := Nat × Nat

def sub101 (x y : Nat) := (x+101-y%101)%101

def difference (p q : Lin) : Lin := (sub101 p.1 q.1, sub101 p.2 q.2)
def times (a : Nat) (p : Lin) : Lin := (a*p.1, a*p.2)

def obstruction (m : Nat) (a : Nat) (j k : Nat) : Bool :=
  let N := j^a
  let D := k^a
  let A : Lin := (m*(m-1)*N^2, D^2+2*(m-1)*N*D)
  let B : Lin := (m*(m+1)*N^2-2*m*N*D, 2*m*N*D-D^2)
  let f := (sub101 k j)*D^2
  let (h,g) := difference (times k B) (times j A)
  let red := fun p => difference (times f p) (times (D^2) (h,g))
  let X := red A
  let Y := red B
  let U := times f (2*m*(m-1)*N^2,2*(m-1)*N*D)
  let V := times f (2*m*(m+1)*N^2-2*m*N*D,2*m*N*D)
  let mul := fun (p q : Lin) =>
    difference (times f (p.1*q.1,p.1*q.2+p.2*q.1)) (times (p.2*q.2) (h,g))
  let (r,t) := difference (times a (difference (mul X V) (mul Y U))) (mul X Y)
  f%101 != 0 && (sub101 (f*r*r+h*t*t) (g*r*t)) != 0

theorem exclusions :
    ([(2,2,2,1),(2,3,2,1),(2,4,2,1),(2,5,2,1),
      (2,2,3,2),(2,2,5,2),(3,3,3,2),(4,4,3,2)].all
      fun (m,a,j,k) => obstruction m a j k) = true := by decide

#print axioms cutoff
#print axioms sieve
#print axioms exclusions
