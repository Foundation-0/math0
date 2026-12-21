import Init

/-!
Fixed point bounds for the two-vector projective count, in natural logarithm units.
The operations enclose nonnegative quantities. Subtraction is the positive part.
The analytic interpretation of the finite moments is given in the accompanying note.
-/

namespace WittWall.Budget

def unit : Nat := 1000000000

structure Box where
  lo : Nat
  hi : Nat
deriving Repr

def point (a : Nat) : Box := ⟨a,a⟩
def bracket (a : Nat) : Box := ⟨a,a+1⟩
def one : Box := point unit

instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
instance : Mul Box := ⟨fun a b =>
  ⟨a.lo*b.lo/unit,(a.hi*b.hi+unit-1)/unit⟩⟩

def divBy (a : Box) (k : Nat) : Box := ⟨a.lo/k,(a.hi+k-1)/k⟩
def times (n : Nat) (a : Box) : Box := ⟨n*a.lo,n*a.hi⟩

def pow (a : Box) : Nat → Box
  | 0 => one
  | k+1 => pow a k * a

def logTwo : Box := bracket 693147180
def gamma : Box := ⟨577190000,578000000⟩

def harmonic : Box :=
  ((List.range 64).map fun i => divBy one (i+1)).foldl (·+·) (point 0)

/-- The atanh sum is checked before rounding, over a common denominator. -/
def oddProd : Nat := ((List.range 10).map fun i => 2*i+1).foldl (·*·) 1
def den : Nat := oddProd * 3^21 * 8 * 21
def num : Nat := ((List.range 10).map fun i =>
  2 * (den / ((2*i+1)*3^(2*i+1)))).sum

theorem log_and_harmonic :
    logTwo.lo * den < unit * num ∧ unit * (num + 18 * oddProd) < logTwo.hi * den ∧
    gamma.lo + 6 * logTwo.hi + (unit+127)/128 < harmonic.lo ∧
    harmonic.hi < gamma.hi + 6 * logTwo.lo + unit/130 := by decide +kernel

def q := bracket 185565446
def z := bracket 823591017
def v := bracket 21544112
def b := bracket 116099808
def t := divBy (times 9941 logTwo) 3200

def confines (x : Box) (a d : Nat) : Prop :=
  x.lo^d * 2^a ≤ unit^d ∧ unit^d ≤ x.hi^d * 2^a

theorem exponential_inputs :
    confines q 243 100 ∧ confines z 7 25 ∧
    confines v 17717 3200 ∧ confines b 9941 3200 := by
  unfold confines
  decide +kernel

/-- Integral of exp(-n s) from zero to the trim width. -/
def moment (n : Nat) : Box :=
  if n = 0 then t else
    divBy (one - (if n > 12 then ⟨0,1⟩ else pow b n)) n

theorem moment_tail : b.hi^12 * unit < unit^12 := by decide +kernel

/-- Moments of (q exp(-s) + v exp(s))^j paired by reflection. -/
def trim : Box :=
  let u := q*v
  let m1 := times 2 (q*moment 1)
  let m2 := times 2 (pow q 2*moment 2 + u*t)
  let m3 := times 2 (pow q 3*moment 3 + times 3 (q*u*moment 1))
  let m4 := times 2 (pow q 4*moment 4 + times 4 (pow q 2*u*moment 2)) + times 6 (pow u 2*t)
  let m5 := times 2 (pow q 5*moment 5 + times 5 (pow q 3*u*moment 3) +
                       times 10 (q*pow u 2*moment 1))
  t + divBy m2 2 + divBy m4 24 - (m1 + divBy m3 6 + divBy m5 120)

/-- Upper truncation of the entire low region, including the negative tail. -/
def low : Box :=
  let ein := q + divBy (pow q 3) 18 + divBy (pow q 5) 600 -
              (divBy (pow q 2) 4 + divBy (pow q 4) 96)
  let e := one + divBy (pow q 2) 2 + divBy (pow q 4) 24 -
           (q + divBy (pow q 3) 6 + ⟨0,(divBy (pow q 5) 120).hi⟩)
  let h := divBy (times 243 logTwo) 100 + ein - gamma
  let h1 := e - q*h
  let h2 := divBy (e - q*h1) 2
  h + divBy (pow v 2*h2) 2 - v*h1

/-- Keep the second-coordinate cutoff inside the first-coordinate sum. -/
def retained (n : Nat) : Box :=
  moment n + divBy (pow v 2 * moment (n-2)) 2 - v * moment (n-1)

def slice (k : Nat) (a : Box) : Box :=
  a * retained k + divBy (pow a 3 * retained (3*k)) 6 -
    divBy (pow a 2 * retained (2*k)) 2

def charge (k : Nat) (a : Box) : Nat → Box
  | 0 => ⟨0, (a.hi*unit + k*(unit-z.hi)-1)/(k*(unit-z.hi))⟩
  | n+1 => slice k a + charge (k+1) (a*z) n

def pole := charge 2 (q*z) 39

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem moment_bounds :
    1849545 * 1000 ≤ trim.lo ∧ low.hi ≤ 1271782 * 1000 ∧
    pole.hi ≤ 192371 * 1000 := by decide +kernel

/-- Even a loss of five natural units divided by m fits the strict gap. -/
theorem projective_budget {m : Nat} (hm : 8192 ≤ m) :
    (low.hi + 3*pole.hi)*m + 5*unit < trim.lo*m := by
  obtain ⟨ht,hl,hp⟩ := moment_bounds
  have a := Nat.mul_le_mul_right m hl
  have c := Nat.mul_le_mul_right m hp
  have d := Nat.mul_le_mul_right m ht
  rw [Nat.add_mul, Nat.mul_assoc]
  unfold unit
  rw [Nat.mul_assoc] at a c d
  omega

end WittWall.Budget
