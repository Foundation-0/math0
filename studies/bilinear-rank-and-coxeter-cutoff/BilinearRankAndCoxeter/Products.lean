import Init

/-! # Multiplication tables and five exact decompositions -/

/-! ## Targets -/

/-!
# Tensor multiplication laws

The coordinates and orientations here come from the definitions of the
products, independently of every decomposition. Coordinates start at zero.
A vector is read only at the coordinates of its specified dimension.
-/

namespace BilinearRankAndCoxeter.Tensor

abbrev Vec := Nat → Int

def unit (i : Nat) : Vec := fun j => if i = j then 1 else 0

def bar (x : Vec) : Vec := fun i => if i = 0 then x i else -x i

def hamilton (x y : Vec) : Vec
  | 0 => x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3
  | 1 => x 0*y 1 + x 1*y 0 + x 2*y 3 - x 3*y 2
  | 2 => x 0*y 2 - x 1*y 3 + x 2*y 0 + x 3*y 1
  | 3 => x 0*y 3 + x 1*y 2 - x 2*y 1 + x 3*y 0
  | _ => 0

/-- The last basis element is −kl. -/
def second4 (x : Vec) : Vec := fun i => if i = 3 then -x 7 else x (i+4)

/-- Cayley–Dickson product (ac + t·conj(d)b, da + b·conj(c)).
Hamilton products read only the first four coordinates of their inputs. -/
def doubled (x y : Vec) (t : Int) : Vec := fun i =>
  let b := second4 x
  let d := second4 y
  if i < 4 then hamilton x y i + t * hamilton (bar d) b i
  else
    let z := hamilton d x (i-4) + hamilton b (bar y) (i-4)
    if i = 7 then -z else z

def compact (x y : Vec) : Vec := doubled x y (-1)
def split (x y : Vec) : Vec := doubled x y 1

/-- Contribution of one oriented line. Its three labels are one-based. -/
def line (x y : Vec) (a b c : Nat) : Vec := fun k =>
  let area := fun i j : Nat => x (i-1)*y (j-1) - x (j-1)*y (i-1)
  if k+1 = c then area a b else if k+1 = a then area b c
  else if k+1 = b then area c a else 0

def fano (x y : Vec) : Vec := fun k =>
  line x y 1 2 3 k + line x y 1 4 5 k + line x y 1 6 7 k +
  line x y 2 4 6 k + line x y 2 7 5 k + line x y 3 7 4 k + line x y 3 6 5 k

def dot3 (u v : Vec) : Int := u 0*v 0 + u 1*v 1 + u 2*v 2

def cross3 (u v : Vec) : Vec
  | 0 => u 1*v 2 - u 2*v 1
  | 1 => u 2*v 0 - u 0*v 2
  | 2 => u 0*v 1 - u 1*v 0
  | _ => 0

/-- Zorn order (a,b,u₁,v₁,u₂,v₂,u₃,v₃), with crossed diagonal pairings. -/
def zorn (l r : Vec) : Vec := fun i =>
  let u := fun j : Nat => l (2*j+2)
  let v := fun j : Nat => l (2*j+3)
  let x := fun j : Nat => r (2*j+2)
  let y := fun j : Nat => r (2*j+3)
  match i with
  | 0 => l 0*r 0 + dot3 u y
  | 1 => l 1*r 1 + dot3 v x
  | k+2 =>
    let j := k / 2
    if k % 2 = 0 then l 0*x j + r 1*u j - cross3 v y j
    else r 0*v j + l 1*y j + cross3 u x j

/-- From split Cayley–Dickson to Zorn coordinates. -/
def toZorn (x : Vec) : Vec
  | 0 => x 0 + x 4
  | 1 => x 0 - x 4
  | 2 => x 1 - x 5
  | 3 => -x 1 - x 5
  | 4 => x 2 - x 6
  | 5 => -x 2 - x 6
  | 6 => -x 3 - x 7
  | 7 => x 3 - x 7
  | _ => 0

end BilinearRankAndCoxeter.Tensor

/- End Targets -/

/-! ## Columns -/

/-!
The columns of U, V, W and the divisors in the scheme certificate.
Input SHA-256 30a83c0805c450c73cd021c774f50593a3a8f6e6c422bf38318d027f566acf3b
-/

namespace BilinearRankAndCoxeter.Tensor

structure Term where
  d : Int
  u : List Int
  v : List Int
  w : List Int

def Z21 : List Term :=
  [⟨1, [1, 0, 1, 0, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, -1, 0, -1, 0, 0]⟩,
   ⟨1, [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, -1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 1]⟩,
   ⟨1, [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [-1, -1, -1, 0, 1, 0, -1, 0]⟩,
   ⟨1, [0, -1, 0, -1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, -1, 0, -1]⟩,
   ⟨1, [0, 1, 1, -1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, 0, 0, 0]⟩,
   ⟨1, [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 0, 0], [0, -1, -1, -1, 1, 0, 0, 0]⟩,
   ⟨1, [0, 0, 1, 0, 1, 1, 1, 0], [0, -1, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]⟩,
   ⟨1, [-1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [-1, 0, -1, 1, -1, 1, 1, 1]⟩,
   ⟨1, [0, -1, 0, -1, 0, 1, 1, 0], [0, 0, -1, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0, -1, 0, 0]⟩,
   ⟨1, [0, 0, 1, 0, 0, 0, 0, 1], [1, 0, -1, -1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [0, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 1, 0], [0, 1, 0, 1, 0, 0, 0, 0]⟩,
   ⟨1, [0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, -1, 1, 0, 1, 0], [0, 1, 0, 0, 0, 0, -1, 0]⟩,
   ⟨1, [0, 0, 0, -1, 0, 1, 0, 0], [1, 0, 0, 0, -1, 0, 0, 1], [-1, 0, -1, 0, 0, 1, 0, 1]⟩,
   ⟨1, [0, 0, 0, -1, 0, 1, 1, 0], [0, 0, 0, 0, -1, -1, -1, 1], [0, 0, 0, 0, 0, -1, -1, 0]⟩,
   ⟨1, [1, -1, 1, -1, -1, 1, 0, 1], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1]⟩,
   ⟨1, [0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0, 0]⟩,
   ⟨1, [1, 0, 1, -1, 0, 1, 0, 0], [-1, 0, 0, 0, 1, 0, 0, 0], [-1, 0, -1, 1, 0, 1, 0, 1]⟩,
   ⟨1, [0, 0, 1, 0, 0, 0, 0, 0], [1, -1, 0, -1, -1, 1, 0, 0], [-1, 0, -1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [0, 0, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, -1, 0, 1], [1, 0, 0, 0, 0, 0, 1, 0]⟩,
   ⟨1, [-1, 0, 0, -1, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, -1, 0, -1, -1, 0]⟩,
   ⟨1, [0, -1, 0, 0, 0, 1, 0, 0], [0, 1, -1, -1, 0, 0, 1, -1], [0, -1, 0, 0, 0, 0, 0, 0]⟩]

def F20 : List Term :=
  [⟨24, [2, -1, -2, 1, 0, -1, 0], [0, 1, 0, 1, 2, -1, -2], [4, 0, -1, -3, 4, 3, -1]⟩,
   ⟨12, [0, 2, 1, 0, 0, 0, 1], [0, 0, 1, 2, 0, 0, -1], [2, 0, 1, -3, -4, 3, 1]⟩,
   ⟨1, [1, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, -1], [-1, 0, 1, 0, -1, 0, 1]⟩,
   ⟨6, [1, 0, 0, -1, 0, 0, 0], [0, 1, 0, 0, -1, -1, 0], [-1, 3, 4, 3, -1, 0, -2]⟩,
   ⟨12, [1, -1, 1, 0, -1, 0, 1], [1, 0, -1, 1, 1, 1, 1], [1, 3, 2, 3, 1, 0, 2]⟩,
   ⟨12, [1, 0, 1, 1, 1, 1, -1], [1, -1, -1, 0, -1, 0, -1], [-1, 3, -2, -3, -1, 0, -2]⟩,
   ⟨1, [0, 0, 0, 1, -1, 0, -1], [1, 0, 1, -1, 0, 0, 0], [-1, 0, 1, 0, -1, 0, 1]⟩,
   ⟨12, [0, 0, 1, -2, 0, 0, -1], [0, 2, -1, 0, 0, 0, -1], [-4, 0, 1, -3, 2, 3, 1]⟩,
   ⟨24, [0, 1, 0, 1, -2, -1, -2], [2, 1, 2, -1, 0, 1, 0], [4, 0, -1, -3, 4, -3, -1]⟩,
   ⟨12, [1, 0, -1, -1, 1, -1, 1], [1, 1, 1, 0, -1, 0, 1], [-1, -3, 4, -3, -1, 0, 4]⟩,
   ⟨24, [0, 1, 0, 1, -2, -1, 2], [2, 1, -2, -1, 0, 1, 0], [-2, 0, -1, -3, -2, 3, -1]⟩,
   ⟨1, [1, 2, 1, -1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, -1]⟩,
   ⟨1, [0, 0, 0, 1, 0, 0, 0], [1, -2, 1, -1, 1, 0, 1], [1, 0, -1, 0, 0, 0, 0]⟩,
   ⟨24, [2, -1, 2, 1, 0, -1, 0], [0, 1, 0, 1, 2, -1, 2], [-2, 0, -1, -3, -2, -3, -1]⟩,
   ⟨6, [1, 1, 0, 0, 0, 1, 0], [0, 0, 0, 1, -1, 0, 0], [-1, -3, -2, 3, -1, 0, 4]⟩,
   ⟨6, [0, 1, 0, 0, 1, -1, 0], [1, 0, 0, 1, 0, 0, 0], [-1, 3, -2, 3, -1, 0, 4]⟩,
   ⟨12, [0, 0, 1, 0, 0, -2, -1], [0, 0, 1, 0, 0, 0, 1], [-2, 0, -1, 3, 4, 3, -1]⟩,
   ⟨12, [1, 1, -1, 0, -1, 0, -1], [1, 0, 1, -1, 1, -1, -1], [1, -3, -4, 3, 1, 0, -4]⟩,
   ⟨6, [0, 0, 0, 1, 1, 0, 0], [1, -1, 0, 0, 0, -1, 0], [-1, -3, 4, 3, -1, 0, -2]⟩,
   ⟨12, [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 2, -1], [-4, 0, 1, -3, 2, -3, 1]⟩]

def F21T : List Term :=
  [⟨1, [0, 0, 1, -1, 1, 0, 0], [-1, 1, 0, 0, 1, 1, 0], [0, -1, 0, 0, 0, 0, 1]⟩,
   ⟨1, [0, 0, 0, 1, 0, 0, 0], [-1, 1, 1, 0, 0, 0, 0], [0, -1, -1, 0, 1, -1, 1]⟩,
   ⟨1, [-1, 1, 0, 0, 0, 0, 0], [1, 0, -1, 0, 1, 0, 1], [0, 0, -1, 0, 0, 1, 0]⟩,
   ⟨1, [0, 1, 0, 0, 0, 1, 0], [0, 0, 0, -1, -1, -1, 1], [1, 0, 0, 1, 0, 0, 0]⟩,
   ⟨1, [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0], [-1, 1, 0, 1, 1, 0, -1]⟩,
   ⟨1, [0, 0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0]⟩,
   ⟨1, [1, -1, 0, -1, 0, 0, 1], [1, 0, 0, 0, 1, 0, 0], [0, 0, 0, -1, 0, 1, -1]⟩,
   ⟨1, [1, -1, -1, 1, -1, -1, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1]⟩,
   ⟨1, [-1, 1, 1, 1, 1, -1, 1], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0]⟩,
   ⟨1, [-1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, -1, 1, 0]⟩,
   ⟨1, [0, 0, 1, 0, -1, 1, 0], [0, 0, 0, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [1, -1, -1, 1, -1, 1, 1], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1]⟩,
   ⟨1, [0, -1, -1, 0, 0, -1, 1], [0, 0, 0, 0, 0, 1, 0], [-1, 0, -1, 0, 0, 0, -1]⟩,
   ⟨1, [0, 0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 0, -1, 1]⟩,
   ⟨1, [1, 0, 0, 1, 0, 0, 0], [1, -1, -1, 1, 1, 1, 1], [0, 0, -1, 0, 0, 0, 0]⟩,
   ⟨1, [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 0], [1, 0, 1, 0, 0, 0, -1]⟩,
   ⟨1, [0, 0, 0, 0, 1, 0, 0], [1, -1, 1, 1, -1, -1, 1], [0, -1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [1, -1, 1, -1, 1, -1, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1]⟩,
   ⟨1, [1, 1, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0]⟩,
   ⟨1, [0, 1, 0, 0, 0, 0, 0], [0, 0, -1, -1, 0, 0, 1], [-1, 0, 1, -1, 1, -1, 0]⟩,
   ⟨1, [0, 0, -1, 0, 0, 1, 0], [-1, -1, 1, -1, -1, -1, 1], [0, 0, 0, -1, 0, 0, 0]⟩]

def O24 : List Term :=
  [⟨12, [1, 1, 1, -1, 0, 0, 1, 1], [1, -1, 1, -1, 1, -1, 0, 0], [0, 5, 3, 1, 3, 0, 0, 3]⟩,
   ⟨6, [1, 0, 0, 0, 0, -1, 0, 1], [0, 0, 1, 0, 0, -1, 0, -1], [-3, 2, -3, -2, 0, -3, 0, -3]⟩,
   ⟨4, [1, 0, 0, 0, 0, 1, 0, 0], [2, 0, -2, -1, 0, -2, 1, -2], [2, 2, 0, -1, 0, 0, 0, 0]⟩,
   ⟨8, [0, 1, -1, -1, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, 0, -1], [0, 8, 0, 1, 0, 0, 0, 0]⟩,
   ⟨8, [1, -2, 3, 1, 2, 1, -1, 3], [1, 3, 2, 1, -3, -1, -1, 2], [0, 0, 0, -1, 0, 0, 0, 0]⟩,
   ⟨12, [1, 1, -1, 1, 1, 1, 0, 0], [1, -1, -1, 1, 0, 0, 1, -1], [-3, -2, -3, 2, 0, 3, 3, 0]⟩,
   ⟨6, [0, 0, 0, 1, 0, 1, 0, 1], [0, 1, 0, 0, 0, -1, 0, 1], [0, -1, -3, 4, 3, 0, 3, 0]⟩,
   ⟨6, [0, 0, 1, 0, 1, 0, -1, 0], [1, 0, 0, 0, -1, 0, -1, 0], [0, -1, -3, 4, 3, 0, -3, 0]⟩,
   ⟨8, [1, 0, 1, -1, 0, 1, 1, 1], [1, -1, 0, -1, 1, -1, 1, 0], [0, -8, 0, -1, 0, 0, 0, 0]⟩,
   ⟨6, [0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 0, 1, -1, 0, 1, 0], [-3, -2, 3, 2, 0, -3, 0, 3]⟩,
   ⟨12, [1, -1, 1, 1, 0, 0, 1, -1], [1, 1, 1, 1, 1, 1, 0, 0], [0, 5, 3, 1, 3, 0, 0, -3]⟩,
   ⟨6, [0, 0, 1, 0, -1, 0, 1, 0], [1, 0, 0, 0, 1, 0, 1, 0], [0, 5, -3, 1, -3, 0, 3, 0]⟩,
   ⟨8, [2, 1, 1, -3, 1, -2, -3, -1], [3, -1, 1, -2, -1, 3, -2, -1], [0, 0, 0, -1, 0, 0, 0, 0]⟩,
   ⟨12, [1, -1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, -1, -1, 0, 0], [0, -1, 3, 4, -3, 0, 0, 3]⟩,
   ⟨4, [2, 1, -2, 0, 1, -2, 0, 2], [0, 0, 1, 0, 0, 0, 0, -1], [2, -2, 0, 1, 0, 0, 0, 0]⟩,
   ⟨4, [0, 1, 0, 0, 1, 0, 0, 0], [0, 2, 1, -2, 2, 0, -2, -1], [-2, -2, 0, 1, 0, 0, 0, 0]⟩,
   ⟨12, [1, 1, 1, -1, 0, 0, -1, -1], [1, -1, 1, -1, -1, 1, 0, 0], [0, -1, 3, 4, -3, 0, 0, -3]⟩,
   ⟨12, [1, 1, -1, 1, -1, -1, 0, 0], [1, -1, -1, 1, 0, 0, -1, 1], [3, -2, -3, 2, 0, -3, -3, 0]⟩,
   ⟨12, [1, -1, -1, -1, 1, -1, 0, 0], [1, 1, -1, -1, 0, 0, 1, 1], [3, -2, -3, 2, 0, -3, 3, 0]⟩,
   ⟨6, [0, 1, 0, 0, -1, 0, -1, 0], [0, 0, 0, 1, 1, 0, -1, 0], [3, -2, 3, 2, 0, 3, 0, -3]⟩,
   ⟨6, [0, 0, 0, 1, 0, -1, 0, -1], [0, 1, 0, 0, 0, 1, 0, -1], [0, 5, -3, 1, -3, 0, -3, 0]⟩,
   ⟨4, [1, -2, 0, -2, 2, 1, 2, 0], [0, 0, 0, 1, 0, 0, -1, 0], [2, -2, 0, 1, 0, 0, 0, 0]⟩,
   ⟨12, [1, -1, -1, -1, -1, 1, 0, 0], [1, 1, -1, -1, 0, 0, -1, -1], [-3, -2, -3, 2, 0, 3, -3, 0]⟩,
   ⟨6, [1, 0, 0, 0, 0, 1, 0, -1], [0, 0, 1, 0, 0, 1, 0, 1], [3, 2, -3, -2, 0, 3, 0, 3]⟩]

def O28T : List Term :=
  [⟨1, [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, -1, 1, -1, 1, 1, -1, -1]⟩,
   ⟨1, [0, 1, 0, 1, 0, 0, 0, 0], [1, -1, 1, 1, -1, -1, 1, 1], [0, 0, -1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [0, 1, 1, 0, 0, 1, 1, 0], [0, 0, -1, 0, 0, 0, 1, 0], [0, 0, 0, 0, -1, 0, 0, -1]⟩,
   ⟨1, [1, 0, 0, 0, 1, 0, 0, 0], [-1, 0, 0, -1, -1, 0, 0, 1], [0, 0, 0, 0, -1, -1, 0, 0]⟩,
   ⟨1, [1, 0, 1, 0, 0, 1, 0, 1], [0, 0, 0, 0, -1, 0, 0, 1], [0, 0, -1, -1, 0, 1, 0, 1]⟩,
   ⟨1, [1, 1, 0, 0, 0, 0, 1, 1], [0, -1, -1, 0, 1, 0, 0, 1], [0, -1, 0, 0, 0, 0, -1, 0]⟩,
   ⟨1, [0, 0, 0, 0, -1, 1, 0, 0], [-1, -1, 1, -1, -1, 1, -1, 1], [0, 0, 0, 0, 0, -1, 0, 0]⟩,
   ⟨1, [0, 1, 1, 0, 0, 0, 0, 0], [1, 1, -1, 1, -1, 1, -1, 1], [0, 0, 0, -1, 0, 0, 0, 0]⟩,
   ⟨1, [1, 1, 1, 1, 0, 0, 0, 0], [1, 0, 0, 1, -1, 0, 0, 1], [0, 0, 1, 1, 0, 0, 0, 0]⟩,
   ⟨1, [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [-1, -1, -1, 1, -1, 1, -1, 1]⟩,
   ⟨1, [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [-1, 1, -1, -1, -1, 1, 1, -1]⟩,
   ⟨1, [0, 1, 0, 0, 0, 0, 1, 0], [1, 1, 1, -1, 1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, -1]⟩,
   ⟨1, [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [-1, 1, 1, -1, -1, -1, -1, 1]⟩,
   ⟨1, [1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, -1]⟩,
   ⟨1, [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0], [-1, 1, -1, 1, 1, -1, -1, -1]⟩,
   ⟨1, [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [-1, -1, 1, 1, -1, -1, 1, -1]⟩,
   ⟨1, [1, 1, 1, 1, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [0, 1, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, -1, 1, 0], [0, 0, 1, -1, 0, 1, 0, 1]⟩,
   ⟨1, [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [-1, -1, -1, -1, 1, -1, 1, 1]⟩,
   ⟨1, [1, 1, 0, 0, 0, 0, 1, 1], [1, 0, 0, -1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1]⟩,
   ⟨1, [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [1, -1, -1, -1, -1, -1, -1, -1]⟩,
   ⟨1, [1, 0, 0, 0, 0, 0, 1, 0], [1, -1, -1, -1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0]⟩,
   ⟨1, [0, 1, 0, 0, 0, 1, 0, 0], [0, 1, -1, 0, 0, -1, 1, 0], [0, 0, 0, 0, 1, -1, 0, 0]⟩,
   ⟨1, [0, 0, 1, -1, -1, 1, 0, 0], [0, 0, 0, 0, -1, 1, -1, 1], [0, 0, 0, 1, 0, 0, 0, -1]⟩,
   ⟨1, [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, -1, 1, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0]⟩,
   ⟨1, [0, 0, 0, 0, 0, 0, 1, 1], [-1, -1, -1, 1, 1, -1, -1, 1], [0, 1, 0, 0, 0, 0, 0, 0]⟩,
   ⟨1, [1, 0, 0, 1, 0, 1, 1, 0], [0, 0, 0, -1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, -1, 0]⟩,
   ⟨1, [0, 1, 1, 0, 1, 0, 0, 1], [0, 0, -1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0]⟩]

end BilinearRankAndCoxeter.Tensor

/- End Columns -/

/-! ## Tensors -/

/-!
# Five tensor decompositions

Each theorem quantifies over all three indices. A length certifies the
number of products in a particular scheme, without asserting minimality.
The positive common denominator multiplies the *target*. Each column's
multiplier is checked to be an exact quotient.
-/

namespace BilinearRankAndCoxeter.Tensor

/-- Zero extension of a finite vector. `Valid` checks every length. -/
def coord : List Int → Vec
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, i+1 => coord as i

def entry (l : List Term) (D : Int) (i j k : Nat) : Int :=
  (l.map fun t => D / t.d * coord t.u i * coord t.v j * coord t.w k).sum

abbrev Valid (l : List Term) (D : Int) (n r : Nat) : Prop :=
  l.length = r ∧ 0 < D ∧ ∀ t ∈ l, (0 < t.d ∧ t.d * (D / t.d) = D ∧
    ∀ v ∈ [t.u, t.v, t.w], (v.length = n ∧ ∃ a ∈ v, a ≠ 0))

abbrev Ternary (l : List Term) : Prop :=
  ∀ t ∈ l, (t.d = 1 ∧ ∀ v ∈ [t.u, t.v, t.w], ∀ a ∈ v, (a = -1 ∨ a = 0 ∨ a = 1))

abbrev Entrywise (l : List Term) (D : Int) (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ i j k : Fin n, entry l D i j k = D * op (unit i) (unit j) k

theorem divisor_dvd {l : List Term} {D : Int} {n r : Nat}
    (h : Valid l D n r) {t : Term} (ht : t ∈ l) : t.d ∣ D :=
  ⟨D / t.d, (h.2.2 t ht).2.1.symm⟩

section Certificates
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

theorem z21_valid : Valid Z21 1 8 21 ∧ Ternary Z21 := by decide +kernel
theorem f20_valid : Valid F20 24 7 20 := by decide +kernel
theorem f21_valid : Valid F21T 1 7 21 ∧ Ternary F21T := by decide +kernel
theorem o24_valid : Valid O24 24 8 24 := by decide +kernel
theorem o28_valid : Valid O28T 1 8 28 ∧ Ternary O28T := by decide +kernel

theorem z21_exact : Entrywise Z21 1 8 zorn := by decide +kernel
theorem f20_exact : Entrywise F20 24 7 fano := by decide +kernel
theorem f21_exact : Entrywise F21T 1 7 fano := by decide +kernel
theorem o24_exact : Entrywise O24 24 8 compact := by decide +kernel
theorem o28_exact : Entrywise O28T 1 8 compact := by decide +kernel

/-- The columns of P have Gram matrix 2I. -/
theorem zorn_gram : ∀ i j : Fin 8,
    ((List.range 8).map fun k => toZorn (unit i) k * toZorn (unit j) k).sum =
    2 * unit i j := by decide +kernel

/-- P transports the entire split tensor into Zorn coordinates. -/
theorem split_to_zorn : ∀ i j k : Fin 8,
    toZorn (split (unit i) (unit j)) k =
    zorn (toZorn (unit i)) (toZorn (unit j)) k := by decide +kernel

theorem imaginary_compact : ∀ i j k : Fin 7,
    compact (unit (i.val+1)) (unit (j.val+1)) (k.val+1) =
    fano (unit i) (unit j) k := by decide +kernel

end Certificates

end BilinearRankAndCoxeter.Tensor

/- End Tensors -/

/-! ## Bilinear -/

/-!
# From tensor entries to identities on arbitrary integral inputs

The sum over the product list uses one multiplication of independent input
forms per term. First commute the two input sums past the product list.
Then expand the three multiplication laws in the standard basis.
-/

namespace BilinearRankAndCoxeter.Tensor

def pairing : Nat → Vec → Vec → Int
  | 0, _, _ => 0
  | n+1, a, x => pairing n a x + a n * x n

def contract (n : Nat) (M : Nat → Vec) (x y : Vec) : Int :=
  pairing n (fun i => pairing n (M i) y) x

/-- The algorithm uses one product of input-dependent linear forms per term. -/
def evaluate (l : List Term) (D : Int) (n : Nat) (x y : Vec) (k : Nat) : Int :=
  (l.map fun t =>
    D / t.d * pairing n (coord t.u) x * pairing n (coord t.v) y * coord t.w k).sum

theorem pairing_add (n : Nat) (a b x : Vec) :
    pairing n (fun i => a i + b i) x = pairing n a x + pairing n b x := by
  induction n with
  | zero => simp [pairing]
  | succ n ih => simp only [pairing, ih, Int.add_mul]; omega

theorem pairing_scale (n : Nat) (s : Int) (a x : Vec) :
    pairing n (fun i => s * a i) x = s * pairing n a x := by
  induction n with
  | zero => simp [pairing]
  | succ n ih => simp only [pairing, ih, Int.mul_add, Int.mul_assoc]

theorem pairing_congr (n : Nat) {a b : Vec} (h : ∀ i : Fin n, a i = b i) (x : Vec) :
    pairing n a x = pairing n b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlast : a n = b n := h ⟨n, Nat.lt_succ_self n⟩
    rw [pairing, pairing, hlast, ih (fun i => h (Fin.castSucc i))]

theorem pairing_zero (n : Nat) (x : Vec) : pairing n (fun _ => 0) x = 0 := by
  induction n <;> simp_all [pairing]

theorem contract_term (n : Nat) (t : Term) (D : Int) (x y : Vec) (k : Nat) :
    contract n (fun i j => D / t.d * coord t.u i * coord t.v j * coord t.w k) x y =
    D / t.d * pairing n (coord t.u) x * pairing n (coord t.v) y * coord t.w k := by
  unfold contract
  simp only [Int.mul_right_comm (_ * _) (coord t.v _) (coord t.w _), pairing_scale]
  simp only [Int.mul_right_comm (_ * _) (coord t.u _) _, Int.mul_right_comm (D / t.d)
    (coord t.u _) _, pairing_scale]
  simp only [Int.mul_comm, Int.mul_left_comm]
  ac_rfl

theorem contract_entry (l : List Term) (D : Int) (n : Nat) (x y : Vec) (k : Nat) :
    contract n (fun i j => entry l D i j k) x y = evaluate l D n x y k := by
  induction l with
  | nil => simp [contract, entry, evaluate, pairing_zero]
  | cons t l ih =>
    have h := contract_term n t D x y k
    simp only [contract, entry, evaluate, List.map_cons, List.sum_cons, pairing_add] at *
    rw [h, ih]

abbrev Expands (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ (x y : Vec) (k : Fin n), contract n (fun i j => op (unit i) (unit j) k) x y = op x y k

abbrev BilinearIdentity (l : List Term) (D : Int) (n : Nat) (op : Vec → Vec → Vec) : Prop :=
  ∀ (x y : Vec) (k : Fin n), evaluate l D n x y k = D * op x y k

theorem derive_identity {l : List Term} {D : Int} {n : Nat} {op : Vec → Vec → Vec}
    (he : Entrywise l D n op) (hm : Expands n op) : BilinearIdentity l D n op := by
  intro x y k
  rw [← contract_entry, ← hm]
  simp only [contract, ← pairing_scale]
  exact pairing_congr n (fun i => pairing_congr n (fun j => he i j k) y) x

section Expansions
set_option maxHeartbeats 5000000

theorem zorn_expands : Expands 8 zorn := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, zorn, unit, dot3, cross3, Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

theorem compact_expands : Expands 8 compact := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, compact, doubled, second4, hamilton, bar, unit,
      Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

theorem fano_expands : Expands 7 fano := by
  rintro x y ⟨k,hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [contract, pairing, fano, line, unit, Int.neg_mul, Int.mul_neg, Int.mul_comm] <;> omega

end Expansions

theorem z21_identity : BilinearIdentity Z21 1 8 zorn := derive_identity z21_exact zorn_expands
theorem f20_identity : BilinearIdentity F20 24 7 fano := derive_identity f20_exact fano_expands
theorem f21_identity : BilinearIdentity F21T 1 7 fano := derive_identity f21_exact fano_expands
theorem o24_identity : BilinearIdentity O24 24 8 compact := derive_identity o24_exact compact_expands
theorem o28_identity : BilinearIdentity O28T 1 8 compact := derive_identity o28_exact compact_expands

end BilinearRankAndCoxeter.Tensor

/- End Bilinear -/

/-! ## Polarization -/

/-!
# Polarization certificates

An upper triangular index (i,j) selects eᵢ if i=j and eᵢ+eⱼ otherwise.
These are the 36 or 28 substitutions in the tensor verifier. The last two
indices select the right basis input and output entry.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower

def probe (i j : Nat) : Vec :=
  if i = j then unit i else fun k => unit i k + unit j k

def dot (n : Nat) (x y : Vec) : Int :=
  ((List.range n).map fun i => x i * y i).sum

def splitNorm (x : Vec) : Int :=
  dot 4 x x - dot 4 (fun i => x (i+4)) (fun i => x (i+4))

def inverseTest (op : Vec → Vec → Vec) (q : Vec → Int)
    (x : Vec) (j k : Nat) : Bool :=
  let y := unit j
  let z := q x * y k
  op (bar x) (op x y) k == z && op x (op (bar x) y) k == z

def compactTest (x : Vec) (j k : Nat) : Bool :=
  inverseTest compact (fun z => dot 8 z z) x j k &&
  compact (bar x) (unit j) k == compact x (unit k) j

def fanoTest (x : Vec) (j k : Nat) : Bool :=
  let y := unit j
  fano x (fano x y) k == x k * dot 7 x y - dot 7 x x * y k &&
  fano x y k == -fano x (unit k) j

def checkProbes (n : Nat) (test : Vec → Nat → Nat → Bool) : Bool :=
  (List.range n).all fun i => (List.range n).all fun l =>
    decide (l < i) || (List.range n).all fun j => (List.range n).all fun k =>
      test (probe i l) j k

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

theorem split_probes : checkProbes 8 (inverseTest split splitNorm) = true := by
  decide +kernel

theorem compact_probes : checkProbes 8 compactTest = true := by
  decide +kernel

theorem fano_probes : checkProbes 7 fanoTest = true := by
  decide +kernel


theorem probe_entry {n : Nat} {test : Vec → Nat → Nat → Bool}
    (h : checkProbes n test = true) (i l j k : Fin n) (hil : i ≤ l) :
    test (probe i l) j k = true := by
  simp only [checkProbes, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have t := h i i.isLt l l.isLt
  exact t.resolve_left (Nat.not_lt_of_ge hil) j j.isLt k k.isLt

theorem split_polarization (i l j k : Fin 8) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    split (bar x) (split x y) k = splitNorm x * y k ∧
    split x (split (bar x) y) k = splitNorm x * y k := by
  simpa only [inverseTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry split_probes i l j k hil

theorem compact_polarization (i l j k : Fin 8) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    (compact (bar x) (compact x y) k = dot 8 x x * y k ∧
     compact x (compact (bar x) y) k = dot 8 x x * y k) ∧
    compact (bar x) y k = compact x (unit k) j := by
  simpa only [compactTest, inverseTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry compact_probes i l j k hil

theorem fano_polarization (i l j k : Fin 7) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    fano x (fano x y) k = x k * dot 7 x y - dot 7 x x * y k ∧
    fano x y k = -fano x (unit k) j := by
  simpa only [fanoTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry fano_probes i l j k hil

end BilinearRankAndCoxeter.Tensor.Lower

/- End Polarization -/
