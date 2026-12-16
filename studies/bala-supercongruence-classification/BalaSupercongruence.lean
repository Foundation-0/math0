import Init

/-!
The algebra of the bivariate generating function and the half-block lift.
The power series interpretation and the arithmetic estimates are in the study README (README.md).
Only distributivity and elementary monoid laws are needed for the polynomial part.
-/
namespace Bala

structure Laws (R : Type) [Add R] [Mul R] [OfNat R 1] : Prop where
  aa (x y z : R) : (x+y)+z = x+(y+z)
  ac (x y : R) : x+y = y+x
  ma (x y z : R) : (x*y)*z = x*(y*z)
  mc (x y : R) : x*y = y*x
  mo (x : R) : x*1 = x
  dist (x y z : R) : x*(y+z) = x*y+x*z

section Algebra
variable {R : Type} [Add R] [Mul R] [OfNat R 1] (l : Laws R)
include l

private theorem om (x : R) : 1*x = x := (l.mc _ _).trans (l.mo _)
private theorem rd (x y z : R) : (x+y)*z = x*z+y*z := by
  rw [l.mc, l.dist, l.mc z x, l.mc z y]
private theorem exch (a b c d : R) : a + b + (c+d) = a + c + (b+d) := by
  rw [l.aa, ← l.aa b, l.ac b c, l.aa c, ← l.aa]
private theorem sq (x : R) : (1+x)*(1+x) = (1+x)+(x+x*x) := by
  rw [rd l, om l, l.dist, l.mo]

/-- Equality of the two radicands, with subtractions moved across the equality.
Here t = 4z and x is minus the second generating variable. -/
theorem gauge (t x : R) :
    (1+t)*((1+x)*(1+x)) + t*((1+t)*(x*x)) =
    (1+((1+t)*x))*(1+((1+t)*x)) + t := by
  let s := 1+t
  have h : (s*x)*(s*x) = s*(x*x) + t*(s*(x*x)) := by
    calc
      _ = s*(s*(x*x)) := by rw [l.ma, ← l.ma x s, l.mc x s, l.ma]
      _ = _ := by rw [show s = 1+t from rfl, rd l, om l]
  change s*((1+x)*(1+x)) + t*(s*(x*x)) = (1+s*x)*(1+s*x) + t
  rw [sq l x, l.dist, l.dist s 1, l.mo, l.dist s x, sq l (s*x), h]
  rw [l.aa (s+s*x), l.aa (s*x), l.ac _ t, ← l.aa t, ← l.aa t, l.ac t 1]

/-- The two inverse square roots agree on the same branch.
The extra variable X denotes the common radicand after removing the outer factor. -/
theorem generatingFunction (t x X Y F G : R)
    (d : X+t = (1+t)*((1+x)*(1+x)))
    (e : Y+t*((1+t)*(x*x)) = (1+((1+t)*x))*(1+((1+t)*x)))
    (a : (F*F)*((1+t)*X) = 1) (b : (G*G)*((1+t)*Y) = 1)
    (cancel : ∀ u v w : R, u+w = v+w → u = v)
    (branch : ∀ u v : R, u*(F+G) = v*(F+G) → u = v) : F = G := by
  have h := gauge l t x
  rw [← d, ← e, l.aa X, l.aa Y, l.ac t (t*((1+t)*(x*x)))] at h
  have xy := cancel _ _ _ h
  rw [xy] at a
  apply branch
  rw [l.dist, l.dist G, l.mc G F, l.ac (F*G)]
  apply congrArg (fun q => q + F*G)
  calc
    _ = (F*F)*((G*G)*((1+t)*Y)) := by rw [b, l.mo]
    _ = (G*G)*((F*F)*((1+t)*Y)) := by rw [← l.ma, l.mc (F*F), l.ma]
    _ = _ := by rw [a, l.mo]

/-- A block correction at scale a. D is the final modulus, h the block
modulus, k the weight precision. The last equation supplies a quotient. -/
theorem blockCorrection (u v w z h k D : R)
    (hu : u = h*v) (hw : w = k*z) (hk : h*k = D) : u*w = D*(v*z) := by
  rw [hu, hw, l.ma, ← l.ma v, l.mc v k, l.ma k, ← l.ma h, hk]

/-- Combine any two congruence witnesses, for signed values as well. -/
theorem merge (a b a' b' d q r : R) (ha : a = a'+d*q) (hb : b = b'+d*r) :
    a+b = (a'+b')+d*(q+r) := by rw [ha, hb, l.dist, exch l]

end Algebra

private theorem assocNat (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem naturals : Laws Nat :=
  ⟨Nat.add_assoc, Nat.add_comm, assocNat, Nat.mul_comm, Nat.mul_one, Nat.mul_add⟩

theorem naturalGauge (t x : Nat) :
    (1+t)*((1+x)*(1+x)) + t*((1+t)*(x*x)) =
    (1+((1+t)*x))*(1+((1+t)*x)) + t := gauge naturals t x

/-- A finite expansion of a sum into complete half blocks.
The base weight and each subsequent increment may have different precision. -/
inductive Expansion (D : Nat) : Nat → Prop
  | nil : Expansion D 0
  | step {a u w h k v z : Nat} (prev : Expansion D a)
      (units : u = h*v) (weight : w = k*z) (scale : h*k = D) :
      Expansion D (a + u*w)

theorem expansionDivisible {D a : Nat} (h : Expansion D a) : ∃ q, a = D*q := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | @step a u w h k v z _ hu hw hk ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q+v*z, by rw [Nat.mul_add, ← hq, blockCorrection naturals u v w z h k D hu hw hk]⟩

/-- Falling product and binomial with signed upper index. -/
def fall (x : Int) : Nat → Int
  | 0 => 1
  | k+1 => (x-k)*fall x k

def C (x : Int) (k : Nat) : Int := fall x k / fall k k

def terms (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => terms f n + f (n+1)

def original (M : Int) (N s : Nat) (c : Int) : Int :=
  terms (fun k => c^(N-k)*C N k*C (M+↑(s*k)) (s*k)*C (2*k) k) N

def oddCoeff (x : Int) (n : Nat) : Int :=
  terms (fun i => (-1)^i*C (2*i) i*4^(n-i)*C x (n-i)) n

def reflected (M : Int) (N : Nat) : Int :=
  terms (fun j => C M (2*j)*C (2*j) j*oddCoeff (M-j) (N-j)) N

def delta (m : Int) (p s : Nat) (c : Int) : Int :=
  original (m*p) p s c - original m 1 s c

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
theorem signedExample : original (-10) 5 2 (-4) = reflected (-10) 5 := by rfl
theorem positiveExample : original 10 5 2 (-4) = reflected 10 5 := by rfl
theorem firstTower : delta 2 5 2 (-4) % 125 = 0 := by rfl
theorem sharpExponent : delta 1 5 2 (-4) = 125 * 18 := by rfl
theorem wall : delta 1 5 3 (-4) % 125 = 85 := by rfl
theorem deformation : (delta 1 5 3 1 - delta 0 5 3 1) % 25 = 10 := by rfl

theorem secondTower : (original 50 25 2 (-4) - original 10 5 2 (-4)) % 15625 = 0 := by rfl

#print axioms naturals
#print axioms secondTower
#print axioms gauge
#print axioms generatingFunction
#print axioms blockCorrection
#print axioms merge
#print axioms naturalGauge
#print axioms expansionDivisible
#print axioms signedExample
#print axioms positiveExample
#print axioms firstTower
#print axioms sharpExponent
#print axioms wall
#print axioms deformation
end Bala
