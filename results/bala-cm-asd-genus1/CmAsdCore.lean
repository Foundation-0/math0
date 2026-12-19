import Init

namespace CmAsdCore

def quad (p a x y z : Int) := x - p*a*y + p^3*z

theorem scaled (p a w x y z : Int) :
    quad p a (p^2*w*x) (p*w*y) (w*z) = p^2*w*(x-a*y+p*z) := by
  unfold quad
  rw [Int.mul_add, Int.mul_sub, Int.pow_succ p 2, Int.pow_succ p 1, Int.pow_one]
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem split (p a b u v w x y : Int) :
    quad p b (quad p a u v w) (quad p a v w x) (quad p a w x y) =
    u - p*(a+b)*v + (p^2*a*b+2*p^3)*w - p^4*(a+b)*x + p^6*y := by
  unfold quad
  rw [Int.two_mul]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_eq_add_neg,
    Int.mul_add, Int.add_mul, Int.neg_add, Int.mul_neg, Int.neg_neg,
    Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  ac_rfl

-- Reduction of t^i/y^(l+2) by logarithmic differentiation.
theorem reduceStep (s i l a b : Int) :
    (s*l)*b = (2*i*a + s*l*(b-a)) + (s*l-2*i)*a := by
  rw [Int.mul_sub, Int.sub_mul, Int.add_comm (2*i*a), Int.add_assoc,
    ← Int.add_sub_assoc, Int.add_comm (2*i*a), Int.add_sub_cancel, Int.sub_add_cancel]

-- Hensel test at m=0, written in Horner form.
def detector (x : Int) := ((((x+10)*x+60)*x+200)*x+349)*x+250
theorem rootCheck :
    (detector 0 % 125, detector 49 % 125, detector 72 % 125,
     detector 121 % 125, detector 123 % 125) = (0,0,0,0,0) := by rfl

-- Positive forms of the depth comparisons. r+1 is the first failing depth.
theorem failureDigit (r : Nat) :
    2*r + (r+2) + 1 = 3*(r+1) := by
  rw [← Nat.add_assoc (2*r) r 2, ← Nat.succ_mul]
  rfl

theorem radiusDigit (r : Nat) :
    2*r + ((r+1)+2) = 3*(r+1) := by
  rw [← Nat.add_assoc (2*r) r.succ 2]
  rw [← Nat.add_assoc (2*r) r 1, ← Nat.succ_mul]
  rfl

-- Reordering factors after clearing factorial denominators.
private theorem assocN (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c h => rw [Nat.mul_succ, h, Nat.mul_succ b, Nat.mul_add]

theorem shiftFactor (n j k d : Nat) :
    (n*j)*(k*d) = (n*k)*(j*d) := by
  rw [assocN, assocN, ← assocN j, Nat.mul_comm j k, assocN]

-- Exhaust all first-filter residues by a closed Boolean computation.
def collect (a : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun n xs =>
    bif Nat.beq ((((((n+10)*n+60)*n+200)*n+349)*n+250) % 125) 0
         then n :: xs else xs) a
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem allRoots : collect 125 = [123,121,72,49,0] := by rfl

-- Positive rearrangement of the Poisson identity.
-- A = (1+y)^2, a = 1-y^2, so A^2-a^2 = 4y A.
theorem poisson (y : Nat) :
    ((1+y)*(1+y))*((1+y)*(1+y)) + (y*y + y*y) =
    ((y+y)+(y+y))*((1+y)*(1+y)) + 1 + y*(y*(y*y)) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, assocN]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- Clearing the common denominator in the Tate twist, with the negative
-- monomial placed on the other side. No use of integer normalization.
theorem twistTerms (p a w x y z : Nat) :
    p*p*w*x + p*p*p*(w*z) + p*p*w*(a*y) =
    p*p*w*(x+p*z) + p*a*(p*w*y) := by
  rw [Nat.mul_add]
  have reorder (i j k : Nat) : i*(j*k) = j*(i*k) := by
    rw [← assocN, Nat.mul_comm i j, assocN]
  rw [assocN (p*p) p, reorder p w z, ← assocN (p*p) w,
      assocN p a, assocN p w y, reorder a p (w*y), reorder a w y,
      ← assocN p p, ← assocN (p*p) w]

-- Five m=-1 polynomials evaluated by exact integer reduction.
def signedRow (a b c d : Int) : Int × Int × Int × Int × Int :=
  let f := fun x => (((((x+a)*x+b)*x+c)*x+d)*x) % 125
  (f 0, f 49, f 72, f 121, f 123)

theorem signedFilters :
    (signedRow (-40) 360 (-800) 349, signedRow 60 60 0 (-1),
     signedRow (-40) 0 0 (-1), signedRow 10 0 0 (-1), signedRow 0 0 0 (-1)) =
    ((0,25,100,0,50), (0,75,50,0,75), (0,35,70,115,80),
     (0,85,120,40,5), (0,75,60,105,95)) := by rfl

-- Equality C(n,k) C(n-k,j) = C(n,j) C(n-j,k) after replacing
-- n by k+j+l and expanding the two ratios in factorials.
def fac (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun k v => (k+1)*v) n

theorem chooseShift (j k l : Nat) :
    (fac (k+j+l)*fac (j+l)) * ((fac j*fac (k+l))*(fac k*fac l)) =
    (fac (j+k+l)*fac (k+l)) * ((fac k*fac (j+l))*(fac j*fac l)) := by
  rw [Nat.add_comm j k]
  have move (i a b : Nat) : i*(a*b) = a*(i*b) := by
    rw [← assocN, Nat.mul_comm i a, assocN]
  simp only [assocN, move]

#print axioms signedFilters
#print axioms chooseShift
#print axioms scaled
#print axioms split
#print axioms reduceStep
#print axioms rootCheck
#print axioms failureDigit
#print axioms radiusDigit
#print axioms shiftFactor
#print axioms allRoots
#print axioms poisson
#print axioms twistTerms
end CmAsdCore
