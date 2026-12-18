module

public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Definitions for Erdős problem 311

Every definition used by the statements in `Challenge.lean`. The first part of
`Challenge.lean` is this file verbatim; the proof modules import it, so the
challenge and the solution elaborate the same constants.

* `Gap311`: the cleared error `M N A` of a set of denominators `A ⊆ [1, N]`,
  its rational value `err A = ∑ 1/n - 1`, and the blocks seen by a prime power.
* `Peel`: polynomials in the record ratio `q`, the six weighted forms, legal
  label traces, the endpoint constants and the limiting `Counts` of prime paths.
* `Dual311`: the seven-word dual witness at `q = A/B`, `c = C/D`, and the
  label stream used for the infinite continuation.
* `Frequent`: cutoff-indexed signed and unsigned errors, the two prime number
  theorem limits taken as a hypothesis, and upper density.
-/

namespace Gap311
open Finset

def D (N : ℕ) : ℕ := (Icc 1 N).lcm id

def M (N : ℕ) (A : Finset ℕ) : ℤ :=
  (∑ n ∈ A, ((D N / n : ℕ) : ℤ)) - D N

def err (A : Finset ℕ) : ℚ := (∑ n ∈ A, 1 / (n : ℚ)) - 1

def block (N q : ℕ) (A : Finset ℕ) : ℤ :=
  ∑ n ∈ A with q ∣ n, ((D N / n : ℕ) : ℤ)

end Gap311

namespace Peel

abbrev Poly := List ℤ

def ev (q : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + q * ev q p

def plus : Poly → Poly → Poly
  | [], v => v
  | a::p, [] => a::p
  | a::p,b::r => (a+b)::plus p r

def low : Poly → ℤ
  | [] => 0
  | a::p => let b := low p
            a * 1000^(p.length + 1) + (if b < 0 then 1077 else 1075) * b

def below (p r : Poly) := decide (0 ≤ low (plus r (p.map Neg.neg)))

def A : Poly := [4,3,6,6,6,3]

def B : Poly := [0,4,3,3,7,3]

def C : Poly := [0,0,4,-2,4,2]

def D : Poly := [0,0,2,0,2,2]

def E : Poly := [0,0,2,-2,2]

def score (x y z : ℕ) : Poly :=
  plus (if x == 0 then A else []) <|
  plus (if x == y then B else []) <|
  plus (if x == z then C else []) <|
  plus (if x == y+z then D else []) <|
  plus (if x+z == y then E else []) (if x+y == z then D else [])

abbrev Row := ℕ × ℕ × Poly

abbrev Table := List Row

def step (t : Table) (xs : List ℕ) (v : Table) : Bool :=
  t.all fun (y,z,p) => xs.all fun x => v.any fun (a,b,s) =>
    (a == x && b == y) && below s (plus (0::p) (score x y z))

def nextCost (q : ℝ) (x y z : ℕ) (v : ℝ) := q*v + ev q (score x y z)

/-- Fold from the prime's first occurrence, recording the last two labels. -/
inductive Trace (q : ℝ) : List (List ℕ) → ℕ → ℕ → ℝ → ℝ → Prop
  | done {y z w} : Trace q [] y z w w
  | more {x y z w s xs rest} (hx : x ∈ xs)
      (tail : Trace q rest x y (nextCost q x y z w) s) :
      Trace q (xs::rest) y z w s

def valid (goal : Poly) : List (List ℕ) → Table → List Table → Bool
  | [],t,[] => t.all fun r => below goal r.2.2
  | xs::rest,t,v::vs => step t xs v && valid goal rest v vs
  | _,_,_ => false

def phases (b d : ℕ) := List.replicate b [0,2] ++ List.replicate d [0,1,2,3]

def init : Table := [(0,0,[])]

noncomputable def bound : ℝ := 81272134509199892/100000000000000000

noncomputable def edge : ℝ := 10760850752812496849/10000000000000000000

def numerator : Poly := [-6, 6, -6, 6, 139, -45, 145, 91]

def denominator : Poly := [0, 0, 0, 108, 12, 114, 114, 54, 18]

def quotient : Poly := [5575767323444957901977377891263787649359676044971301904059215988181298729492295948151044358785783995878784117314181489349122272144432587112963541592856, -394237115912199631052806104978934289516284170156748805075045229841974417089095553387157926707687781589333352389669082707259587564560000000000000000000, 5209404918679554102218227661692721451039709031476774503572059820047248433474151773349535839202099374971648158005600000000000000000000000000000000000000, 80833116439126477926690782988105409264133490772515072149165472067897320866027510765563868936344000000000000000000000000000000000000000000000000000000000, -44991077872830648225712297819343199138898267262662144858811292550827217927440000000000000000000000000000000000000000000000000000000000000000000000000000, 86107648545761569672650944888994326460094071040385598914400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 31371015788344019404958538560299474456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, -14628984211655980560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

open Finset

def H : Poly := [0,4,7,1,11,5]

def G : Poly := [2,-2,2,-2,-9,3,-11,-5]

def F : Poly := [0,0,0,-2,0,-2,-2]

def mass (q : ℝ) := ev q A + ev q B + ev q C + 2*ev q D + ev q E

def arch (q : ℝ) := q^2*ev q A + q*ev q B + ev q C + 2*ev q D + ev q E

/-- A limiting distribution of prime paths. The mass w at a path of
length j is its probability divided by q^j. -/
structure Profile (q c : ℝ) where
  n : ℕ
  b : Fin n → ℕ
  d : Fin n → ℕ
  w : Fin n → ℝ
  s : Fin n → ℝ
  lengths : ∀ i, (b i = 9 ∨ b i = 10) ∧ (d i = 5 ∨ d i = 6)
  paths : ∀ i, Trace q (phases (b i) (d i)) 0 0 0 (s i)
  positive : ∀ i, 0 ≤ w i
  first : ∑ i, w i * q^(b i + d i) = 1
  second : ∑ i, w i * q^(d i) = 1/2
  third : ∑ i, w i = 1/3
  cost : c*arch q + q*(q-1)*(∑ i, w i * s i) ≤ q*mass q

open Filter
open scoped Topology

/-- A sequence of weighted prime counts. No distributional limit on individual
paths is assumed. The input is the three asymptotic crossing counts, the
averaged gaps in the two spacing inequalities, and the legal prime paths. -/
structure Counts (q c : ℝ) where
  n : ℕ
  b : Fin n → ℕ
  d : Fin n → ℕ
  w : ℕ → Fin n → ℝ
  s : Fin n → ℝ
  lengths : ∀ i, (b i = 9 ∨ b i = 10) ∧ (d i = 5 ∨ d i = 6)
  paths : ∀ i, Trace q (phases (b i) (d i)) 0 0 0 (s i)
  positive : ∀ k i, 0 ≤ w k i
  first : Tendsto (fun k => ∑ i, w k i * q^(b i + d i)) atTop (𝓝 1)
  second : Tendsto (fun k => ∑ i, w k i * q^(d i)) atTop (𝓝 (1/2))
  third : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 (1/3))
  rate : ℕ → ℝ
  rates : Tendsto rate atTop (𝓝 c)
  slack : ℕ → ℝ
  negligible : Tendsto slack atTop (𝓝 0)
  pair : ∀ᶠ k in atTop, 2 * rate k * (q+2) ≤ 5 + slack k
  cost : ∀ᶠ k in atTop, rate k * arch q + q*(q-1)*(∑ i, w k i * s i) ≤ q*mass q + slack k

end Peel

namespace Dual311

def A : Nat := 215217015056249937

def B : Nat := 200000000000000000

def C : Nat := 8127213450919989

def D : Nat := 10000000000000000

def unitMass := 6 * (A - B) * B ^ 14

def M := unitMass * 10 ^ 21

def early := (A ^ 15 - 3 * B ^ 15) * 2 * 10 ^ 21

def short := (A ^ 10 - 2 * B ^ 10) * 3 * B ^ 5 * 10 ^ 21

def m3 := 11271420296107884895 * unitMass

def m4 := 287834507584034725068 * unitMass

def m5 := 114792792275615204585 * unitMass

def m6 := 53000371892085060623 * unitMass

structure Word where
  i : Nat
  xs : List Nat
  mass : Nat

def words : List Word := [
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,2,3,1],   early⟩,
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,2,3,1,2], short - early - m3 - m4 - m5⟩,
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,3,2,3,1], m3⟩,
  ⟨9,  [2,2,2,2,2,2,2,0,2,3,1,2,3,1,2], m4⟩,
  ⟨9,  [2,2,0,2,2,2,2,0,2,3,1,2,3,1,2], m5⟩,
  ⟨10, [2,0,2,0,2,0,2,0,2,2,3,1,2,3,1], m6⟩,
  ⟨10, [2,2,0,2,2,0,2,2,0,2,3,1,2,3,1], M - short - m6⟩ ]

def legal (w : Word) : Bool :=
  (w.i == 9 || w.i == 10) && (w.xs.length == w.i+5 || w.xs.length == w.i+6)
  && w.xs.length ≤ 15 && w.mass > 0
  && (w.xs.take w.i).all (fun x => x == 0 || x == 2)
  && (w.xs.drop w.i).all (fun x => x ≤ 3)

def total (f : Word → Nat) : Nat := (words.map (fun w => w.mass * f w)).sum

def momentTerm (k : Nat) := B ^ k * A ^ (15-k)

inductive Form where
  | x | xy | xz | x_yz | x_y_z | xy_z

open Form

def sides (f : Form) (x y z : Nat) : Nat × Nat :=
  match f with
  | .x => (x,0)
  | .xy => (x,y)
  | .xz => (x,z)
  | .x_yz => (x,y+z)
  | .x_y_z => (x+z,y)
  | .xy_z => (x+y,z)

def vanishes (f : Form) (x y z : Nat) : Bool :=
  (sides f x y z).1 == (sides f x y z).2

def hits (f : Form) (k y z : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts =>
    (if vanishes f t y z then A ^ (14-k) * B ^ k else 0) + hits f (k+1) t y ts

def saving (f : Form) := (A-B) * total (fun w => hits f 0 0 0 w.xs)

def age (f : Form) : Nat :=
  match f with
  | .x => A*A
  | .xy => A*B
  | _ => B*B

/-- In units of M A^15 D A B, the left side includes both the expected
discounted savings and the required contribution from the error heights. -/
def demand (f : Form) := saving f * D * A * B + (M * A ^ 15) * C * age f

def budget := M * A ^ 15 * D * A * B

/-- Uniform prime position in the birth interval (1/q,1]. Coordinates are
multiplied by 6 A B^14. The interior cuts are q^14/3 and q^9/2. -/
def left := 6 * B ^ 15

def cut14 := 2 * A ^ 15

def cut9 := 3 * A ^ 10 * B ^ 5

def right := 6 * A * B ^ 14

def groupMass (i j : Nat) :=
  total fun w => if w.i = i ∧ w.xs.length = j then 1 else 0

/-- Six times the reciprocal subset sums of {1,2,3}. -/
def sixths : List Nat :=
  [0,6].flatMap fun a => [0,3].flatMap fun b => [0,2].map fun c => a+b+c

def forms : List Form := [.x, .xy, .xz, .x_yz, .x_y_z, .xy_z]

def safe (t y z : Nat) : Bool :=
  forms.all fun f =>
    let r := sides f t y z
    decide (r.1 ≤ 22 ∧ r.2 ≤ 22 ∧ r.1 ≠ r.2)

def next (y z : Nat) : Nat :=
  (sixths.find? (fun t => safe t y z)).getD 0

def stream (y z : Nat) : Nat → Nat
  | 0 => z
  | 1 => y
  | n+2 => next (stream y z (n+1)) (stream y z n)

end Dual311

namespace Frequent
open Finset Gap311 Real Filter

def U (n : ℕ) := (Icc 1 n).filter (fun p => Nat.Prime p ∧ n < 2*p)

def P (n : ℕ) : ℝ := ∏ p ∈ U n, (p : ℝ)

def L (n : ℕ) : ℝ := D n

def Signed (n : ℕ) (x : ℝ) : Prop :=
  ∃ A ⊆ Icc 1 n, ∃ B ⊆ Icc 1 n, x = (err A : ℝ) - (err B : ℝ) ∧ 0 < x

def Unsigned (n : ℕ) (x : ℝ) : Prop :=
  ∃ A ⊆ Icc 1 n, x = |(err A : ℝ)| ∧ 0 < x

/-- Standard prime number theorem inputs at integral cutoffs. -/
def PrimeLimits : Prop :=
  Tendsto (fun n : ℕ => log (L n) / n) atTop (nhds 1) ∧
  Tendsto (fun n : ℕ => log (P n) / n) atTop (nhds (1/2))

structure Model (V : ℕ → ℝ → Prop) (d : ℕ) (C : ℝ) : Prop where
  degree : 1 ≤ d
  pos : 0 < C
  mono : ∀ {n m x}, n ≤ m → V n x → V m x
  grid : ∀ {n x}, V n x → 0 < x ∧ 1 ≤ x * L n
  prod : ∀ {n x y}, V n x → V n y → y < x → P n ≤ C * L n ^ (d+1) * x ^ d * y

/-- Upper natural density in eventual epsilon form. -/
def UpperDensity (E : ℕ → Prop) (r : ℝ) : Prop :=
  ∀ t > r, ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, n ≤ X ∧ E n) → (S.card:ℝ) ≤ t*X

end Frequent
