/-
Pure-Init Lean 4.36.0 Formalization for Coxeter H4 600-Cell, Hopf RoPE, & EpiJEPA:
600-Cell / V720 / 64B Cache Line / 2-Reg LUT / Two-Sided Quaternion RoPE /
Hopf 2*beta Doubling / 0-bpw k_bias + `ANNA` Rank-1 Antipodal Collapse vs `EpiJEPA` Gram-Det
+ Girih / Al-Kashi / Al-Tusi Heritage Bridge.

Zero external imports (`0` Mathlib, `0` Std; local pure-Init `Coxeter600CellHopfEpiJEPA.Poly` only),
zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `omega`, zero `simp`, zero `ac_rfl`, zero `private`, zero `open`,
zero `Classical.choice` / `propext` / `Quot.sound`.
-/

import Coxeter600CellHopfEpiJEPA.Poly

namespace Coxeter600CellHopfEpiJEPA

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def v120AxisCount : Nat := 8
def v120HypercubeCount : Nat := 16
def v120GoldenCount : Nat := 96
def v120TotalCount : Nat := 120
def v120AntipodalAxes : Nat := 60
def v120NearestNeighbors : Nat := 12
def v120CellCount : Nat := 600
def v720UnionCount : Nat := 720

def c4Table1Bits : Nat := 528
def c4Table1Bytes : Nat := 66
def cacheLineBytes : Nat := 64
def v720PacketBits : Nat := 512
def v720PacketBytes : Nat := 64
def v720IndexBits : Nat := 10
def v720RadiusBits : Nat := 6
def warpLanes : Nat := 32
def silikernelsRegCap : Nat := 48
def lutAxisMajorRegs : Nat := 60
def lutTransposedRegs : Nat := 2
def lutPressureFactor : Nat := 30

def covV120Cos2LoNum : Nat := 8567
def covV120Cos2HiNum : Nat := 8568
def pack18Cos2LoNum : Nat := 9045
def pack18Cos2HiNum : Nat := 9046
def covV720Cos2LoNum : Nat := 9423
def covV720Cos2HiNum : Nat := 9424
def angle136Cos2LoNum : Nat := 9447
def cos2BracketDen : Nat := 10000
def chordUnderestimateMinPct : Nat := 123

def kashiSexagesimalR : Nat := 60
def kashiBoundB : Nat := 2
def kashiContractionDen : Nat := 225

-- ===========================================================================
-- Exact Algebraic Structures: Z[phi], Q4ZPhi, Q4Int, Vec3Int
-- ===========================================================================

structure ZPhi where
  a : Int
  b : Int

def ZPhi.zero : ZPhi := { a := 0, b := 0 }
def ZPhi.one : ZPhi := { a := 1, b := 0 }
def ZPhi.two : ZPhi := { a := 2, b := 0 }
def ZPhi.phi : ZPhi := { a := 0, b := 1 }
def ZPhi.phiInv : ZPhi := { a := -1, b := 1 }

def ZPhi.add (u v : ZPhi) : ZPhi :=
  { a := u.a + v.a, b := u.b + v.b }

def ZPhi.neg (u : ZPhi) : ZPhi :=
  { a := -u.a, b := -u.b }

def ZPhi.sub (u v : ZPhi) : ZPhi :=
  { a := u.a - v.a, b := u.b - v.b }

def ZPhi.mul (u v : ZPhi) : ZPhi :=
  { a := u.a * v.a + u.b * v.b
    b := u.a * v.b + u.b * v.a + u.b * v.b }

def ZPhi.scale (k : Int) (u : ZPhi) : ZPhi :=
  { a := k * u.a, b := k * u.b }

def ZPhi.beq (u v : ZPhi) : Bool :=
  Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a v.a && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b v.b

def intNonnegBool : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intPosBool : Int → Bool
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

def intNonposBool : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => true

def natIsEven : Nat → Bool := Coxeter600CellHopfEpiJEPA.Poly.natEvenB

def intIsEven : Int → Bool
  | Int.ofNat n => natIsEven n
  | Int.negSucc n => !(natIsEven n)

def ZPhi.nonnegXY (x y : Int) : Bool :=
  if intNonnegBool x && intNonnegBool y then true
  else if intNonposBool x && intNonposBool y then Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 && Coxeter600CellHopfEpiJEPA.Poly.intCmp y 0
  else if intPosBool x then intNonnegBool (x * x - 5 * (y * y))
  else intNonnegBool (5 * (y * y) - x * x)

def ZPhi.nonneg (z : ZPhi) : Bool :=
  ZPhi.nonnegXY (2 * z.a + z.b) z.b

def ZPhi.leBool (u v : ZPhi) : Bool :=
  ZPhi.nonneg (ZPhi.sub v u)

def ZPhiNonneg (z : ZPhi) : Prop :=
  Coxeter600CellHopfEpiJEPA.Poly.NonnegSqrt5 (2 * z.a + z.b) z.b

def ZPhiLe (u v : ZPhi) : Prop :=
  ZPhiNonneg (ZPhi.sub v u)

def ZPhiPos (z : ZPhi) : Prop :=
  let x := 2 * z.a + z.b
  let y := z.b
  (0 < x ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 < y) ∨ (0 < x ∧ 5 * (y * y) < x * x) ∨ (0 < y ∧ x * x < 5 * (y * y))

structure Q4ZPhi where
  w : ZPhi
  x : ZPhi
  y : ZPhi
  z : ZPhi

def Q4ZPhi.beq (p q : Q4ZPhi) : Bool :=
  ZPhi.beq p.w q.w && ZPhi.beq p.x q.x && ZPhi.beq p.y q.y && ZPhi.beq p.z q.z

def Q4ZPhi.neg (p : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.neg p.w, x := ZPhi.neg p.x, y := ZPhi.neg p.y, z := ZPhi.neg p.z }

def Q4ZPhi.conj (p : Q4ZPhi) : Q4ZPhi :=
  { w := p.w, x := ZPhi.neg p.x, y := ZPhi.neg p.y, z := ZPhi.neg p.z }

def Q4ZPhi.add (p q : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.add p.w q.w, x := ZPhi.add p.x q.x, y := ZPhi.add p.y q.y, z := ZPhi.add p.z q.z }

def Q4ZPhi.sub (p q : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.sub p.w q.w, x := ZPhi.sub p.x q.x, y := ZPhi.sub p.y q.y, z := ZPhi.sub p.z q.z }

def Q4ZPhi.scaleInt (k : Int) (p : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.scale k p.w, x := ZPhi.scale k p.x, y := ZPhi.scale k p.y, z := ZPhi.scale k p.z }

def Q4ZPhi.scaleZPhi (s : ZPhi) (p : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.mul s p.w, x := ZPhi.mul s p.x, y := ZPhi.mul s p.y, z := ZPhi.mul s p.z }

def Q4ZPhi.dot (p q : Q4ZPhi) : ZPhi :=
  ZPhi.add (ZPhi.add (ZPhi.mul p.w q.w) (ZPhi.mul p.x q.x))
           (ZPhi.add (ZPhi.mul p.y q.y) (ZPhi.mul p.z q.z))

def Q4ZPhi.normSq (p : Q4ZPhi) : ZPhi :=
  Q4ZPhi.dot p p

def Q4ZPhi.qmul (p q : Q4ZPhi) : Q4ZPhi :=
  { w := ZPhi.sub (ZPhi.sub (ZPhi.sub (ZPhi.mul p.w q.w) (ZPhi.mul p.x q.x)) (ZPhi.mul p.y q.y)) (ZPhi.mul p.z q.z)
    x := ZPhi.sub (ZPhi.add (ZPhi.add (ZPhi.mul p.w q.x) (ZPhi.mul p.x q.w)) (ZPhi.mul p.y q.z)) (ZPhi.mul p.z q.y)
    y := ZPhi.add (ZPhi.add (ZPhi.sub (ZPhi.mul p.w q.y) (ZPhi.mul p.x q.z)) (ZPhi.mul p.y q.w)) (ZPhi.mul p.z q.x)
    z := ZPhi.add (ZPhi.sub (ZPhi.add (ZPhi.mul p.w q.z) (ZPhi.mul p.x q.y)) (ZPhi.mul p.y q.x)) (ZPhi.mul p.z q.w) }

def ZPhi.isEven (z : ZPhi) : Bool :=
  intIsEven z.a && intIsEven z.b

def ZPhi.div2 (z : ZPhi) : ZPhi :=
  { a := Coxeter600CellHopfEpiJEPA.Poly.intHalf z.a, b := Coxeter600CellHopfEpiJEPA.Poly.intHalf z.b }

def Q4ZPhi.qmulHalf (p q : Q4ZPhi) : Q4ZPhi :=
  let r := Q4ZPhi.qmul p q
  { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z }

def Q4ZPhi.isEven (p : Q4ZPhi) : Bool :=
  ZPhi.isEven p.w && ZPhi.isEven p.x && ZPhi.isEven p.y && ZPhi.isEven p.z

-- Exact 3-Strata Construction of V120 (scaled by 2, so ||2v||^2 = 4 in Z[phi])
def signs2 : List Int := [-1, 1]

def v120StratumAxis : List Q4ZPhi :=
  let s2 := fun (s : Int) => ({ a := 2 * s, b := 0 } : ZPhi)
  let z := ZPhi.zero
  [ { w := s2 1, x := z, y := z, z := z }
  , { w := s2 (-1), x := z, y := z, z := z }
  , { w := z, x := s2 1, y := z, z := z }
  , { w := z, x := s2 (-1), y := z, z := z }
  , { w := z, x := z, y := s2 1, z := z }
  , { w := z, x := z, y := s2 (-1), z := z }
  , { w := z, x := z, y := z, z := s2 1 }
  , { w := z, x := z, y := z, z := s2 (-1) } ]

def v120StratumHypercube : List Q4ZPhi :=
  signs2.flatMap fun sw =>
    signs2.flatMap fun sx =>
      signs2.flatMap fun sy =>
        signs2.map fun sz =>
          { w := { a := sw, b := 0 }
            x := { a := sx, b := 0 }
            y := { a := sy, b := 0 }
            z := { a := sz, b := 0 } }

def evenPermApply (idx : Nat) (a b c d : ZPhi) : Q4ZPhi :=
  match idx with
  | 0  => { w := a, x := b, y := c, z := d }
  | 1  => { w := a, x := c, y := d, z := b }
  | 2  => { w := a, x := d, y := b, z := c }
  | 3  => { w := b, x := a, y := d, z := c }
  | 4  => { w := b, x := c, y := a, z := d }
  | 5  => { w := b, x := d, y := c, z := a }
  | 6  => { w := c, x := a, y := b, z := d }
  | 7  => { w := c, x := b, y := d, z := a }
  | 8  => { w := c, x := d, y := a, z := b }
  | 9  => { w := d, x := a, y := c, z := b }
  | 10 => { w := d, x := b, y := a, z := c }
  | _  => { w := d, x := c, y := b, z := a }

def v120GoldenPerm (pid : Nat) : List Q4ZPhi :=
  signs2.flatMap fun s0 =>
    signs2.flatMap fun s1 =>
      signs2.map fun s2 =>
        evenPermApply pid
          { a := 0, b := s0 }
          { a := s1, b := 0 }
          { a := -s2, b := s2 }
          ZPhi.zero

def v120GoldenA : List Q4ZPhi := [0, 1, 2].flatMap v120GoldenPerm
def v120GoldenB : List Q4ZPhi := [3, 4, 5].flatMap v120GoldenPerm
def v120GoldenC : List Q4ZPhi := [6, 7, 8].flatMap v120GoldenPerm
def v120GoldenD : List Q4ZPhi := [9, 10, 11].flatMap v120GoldenPerm

def v120StratumGolden : List Q4ZPhi :=
  v120GoldenA ++ v120GoldenB ++ v120GoldenC ++ v120GoldenD

def v120Verts : List Q4ZPhi :=
  v120StratumAxis ++ v120StratumHypercube ++ v120StratumGolden

-- O(1) structural predicate for V120 (scaled by 2, pure intCmp, zero axioms)
def isPm2 (u : ZPhi) : Bool := (Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 2 || Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-2)) && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0
def isPm1 (u : ZPhi) : Bool := (Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 1 || Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-1)) && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0
def isPmPhi (u : ZPhi) : Bool := Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 0 && (Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 1 || Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b (-1))
def isPmPhiInv (u : ZPhi) : Bool := (Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-1) && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 1) || (Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 1 && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b (-1))
def isZeroZ (u : ZPhi) : Bool := Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 0 && Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0

def isGoldenEvenTuple (a b c d : ZPhi) : Bool :=
  (isPmPhi a && isPm1 b && isPmPhiInv c && isZeroZ d) ||
  (isPmPhi a && isPmPhiInv b && isZeroZ c && isPm1 d) ||
  (isPmPhi a && isZeroZ b && isPm1 c && isPmPhiInv d) ||
  (isPm1 a && isPmPhi b && isZeroZ c && isPmPhiInv d) ||
  (isPmPhiInv a && isPmPhi b && isPm1 c && isZeroZ d) ||
  (isZeroZ a && isPmPhi b && isPmPhiInv c && isPm1 d) ||
  (isPm1 a && isPmPhiInv b && isPmPhi c && isZeroZ d) ||
  (isZeroZ a && isPm1 b && isPmPhi c && isPmPhiInv d) ||
  (isPmPhiInv a && isZeroZ b && isPmPhi c && isPm1 d) ||
  (isPmPhiInv a && isPm1 b && isZeroZ c && isPmPhi d) ||
  (isPm1 a && isZeroZ b && isPmPhiInv c && isPmPhi d) ||
  (isZeroZ a && isPmPhiInv b && isPm1 c && isPmPhi d)

def isV120Vert (q : Q4ZPhi) : Bool :=
  let axis :=
    (isPm2 q.w && isZeroZ q.x && isZeroZ q.y && isZeroZ q.z) ||
    (isZeroZ q.w && isPm2 q.x && isZeroZ q.y && isZeroZ q.z) ||
    (isZeroZ q.w && isZeroZ q.x && isPm2 q.y && isZeroZ q.z) ||
    (isZeroZ q.w && isZeroZ q.x && isZeroZ q.y && isPm2 q.z)
  let cube := isPm1 q.w && isPm1 q.x && isPm1 q.y && isPm1 q.z
  axis || cube || isGoldenEvenTuple q.w q.x q.y q.z

def listContainsQ4 (xs : List Q4ZPhi) (target : Q4ZPhi) : Bool :=
  xs.any (fun v => Q4ZPhi.beq v target)

def listAllDistinctQ4 : List Q4ZPhi → Bool
  | [] => true
  | x :: xs => !(listContainsQ4 xs x) && listAllDistinctQ4 xs

-- Canonical regular tetrahedral cell {v0, v1, v2, v3} of the 600-cell (scaled by 2)
def v0Cell : Q4ZPhi := { w := ZPhi.two, x := ZPhi.zero, y := ZPhi.zero, z := ZPhi.zero }
def v1Cell : Q4ZPhi := { w := ZPhi.phi, x := ZPhi.one, y := ZPhi.phiInv, z := ZPhi.zero }
def v2Cell : Q4ZPhi := { w := ZPhi.phi, x := ZPhi.zero, y := ZPhi.one, z := ZPhi.phiInv }
def v3Cell : Q4ZPhi := { w := ZPhi.phi, x := ZPhi.phiInv, y := ZPhi.zero, z := ZPhi.one }

-- Explicit dual 120-cell circumcenter witness w* = (2*phi + 1, 1, 1, 1)
def wStar : Q4ZPhi :=
  { w := { a := 1, b := 2 }, x := ZPhi.one, y := ZPhi.one, z := ZPhi.one }

-- Binary icosahedral 2I generators (generate all 120 elements of V120)
def gen2IList : List Q4ZPhi :=
  [ { w := ZPhi.zero, x := ZPhi.two, y := ZPhi.zero, z := ZPhi.zero }
  , { w := ZPhi.zero, x := ZPhi.zero, y := ZPhi.two, z := ZPhi.zero }
  , { w := ZPhi.one, x := ZPhi.one, y := ZPhi.one, z := ZPhi.one }
  , v1Cell ]

def gen2IAt : Nat → Q4ZPhi
  | 0 => { w := ZPhi.zero, x := ZPhi.two, y := ZPhi.zero, z := ZPhi.zero }
  | 1 => { w := ZPhi.zero, x := ZPhi.zero, y := ZPhi.two, z := ZPhi.zero }
  | 2 => { w := ZPhi.one, x := ZPhi.one, y := ZPhi.one, z := ZPhi.one }
  | _ => v1Cell

def evalWordFrom (acc : Q4ZPhi) : List Nat → Q4ZPhi
  | [] => acc
  | g :: rest => evalWordFrom (Q4ZPhi.qmulHalf acc (gen2IAt g)) rest

def evalWord (w : List Nat) : Q4ZPhi :=
  evalWordFrom v0Cell w

-- Exact BFS shortest generator words (length <= 5) for all 120 elements of V120 in exact v120Verts order
def v120WordsAxis : List (List Nat) :=
  [[], [0, 0], [0], [0, 0, 0], [1], [0, 0, 1], [0, 1], [1, 0]]

def v120WordsCube : List (List Nat) :=
  [[0, 0, 2], [0, 2, 2], [2, 1, 2], [2, 1], [1, 2, 2], [0, 2], [1, 2], [2, 2],
   [0, 0, 2, 2], [0, 2, 1], [2, 1, 0], [0, 2, 1, 2], [1, 0, 2], [1, 0, 2, 2], [2, 1, 0, 2], [2]]

def v120WordsGoldenA : List (List Nat) :=
  [[0, 0, 3], [0, 3, 0], [1, 3, 1], [2, 3, 2], [0, 0, 2, 3, 2], [0, 0, 1, 3, 1], [0, 0, 0, 3, 0], [3],
   [2, 2, 3, 2], [1, 2, 3], [2, 3, 1], [0, 3, 3], [2, 1, 3, 0], [0, 0, 2, 3, 1], [0, 2, 1, 3], [0, 2, 3, 1, 0],
   [1, 2, 3, 3], [0, 3, 2], [3, 1, 2], [2, 2, 3], [1, 3, 0, 2], [3, 0, 2, 1], [0, 0, 0, 3, 2], [0, 2, 1, 3, 3]]

def v120WordsGoldenB : List (List Nat) :=
  [[0, 1, 3, 1], [0, 2, 3, 2], [0, 0, 0, 3], [0, 0, 3, 0], [3, 0], [0, 3], [1, 3, 0, 1], [1, 0, 3, 1],
   [1, 3, 1, 2], [3, 0, 2], [0, 3, 2, 1], [1, 0, 3, 2], [3, 1, 3], [2, 3, 3], [3, 2, 1, 0], [0, 3, 1, 3, 0],
   [1, 3, 3, 3], [1, 3, 3], [0, 0, 3, 3, 1], [2, 1, 0, 3], [0, 2, 3], [3, 3, 1], [0, 0, 1, 3, 3], [0, 3, 3, 1, 0]]

def v120WordsGoldenC : List (List Nat) :=
  [[0, 0, 3, 3], [0, 2, 3, 1], [2, 1, 3], [2, 3, 1, 0], [1, 3, 3, 1], [1, 0, 2, 3], [3, 3, 3], [3, 3],
   [0, 3, 0, 2], [3, 1, 3, 0], [1, 3, 2], [3, 1, 0, 2], [3, 2, 1], [0, 3, 1, 3], [1, 0, 3, 1, 2], [0, 3, 2, 1, 0],
   [0, 3, 0, 1], [0, 0, 3, 1], [1, 0, 3, 0], [0, 0, 1, 3], [1, 3], [0, 1, 3, 0], [3, 1], [0, 3, 1, 0]]

def v120WordsGoldenD : List (List Nat) :=
  [[0, 0, 3, 2], [2, 1, 3, 3], [0, 2, 2, 3], [0, 3, 1, 2], [0, 3, 0, 2, 1], [0, 1, 3, 0, 2], [1, 3, 2, 1], [3, 2],
   [0, 0, 2, 3], [0, 3, 3, 1], [1, 0, 3, 3], [1, 2, 3, 1], [3, 3, 1, 0], [0, 1, 3, 3], [2, 1, 3, 0, 1], [2, 3],
   [1, 3, 0], [1, 0, 3], [3, 1, 0], [0, 0, 0, 3, 1], [0, 3, 1], [3, 0, 1], [0, 1, 3], [0, 0, 1, 3, 0]]

def v120Words : List (List Nat) :=
  v120WordsAxis ++ v120WordsCube ++
    (v120WordsGoldenA ++ v120WordsGoldenB ++ v120WordsGoldenC ++ v120WordsGoldenD)

-- ===========================================================================
-- Explicit Construction of All 600 Regular Tetrahedral Cells & Dual V600,
-- V720 = V120 U V600, Exact Z[phi, sqrt(2)], & Constructive Voronoi Corner q*
-- ===========================================================================

structure Cell4 where
  a : Q4ZPhi
  b : Q4ZPhi
  c : Q4ZPhi
  d : Q4ZPhi

def cellLeftMul (g : Q4ZPhi) (cell : Cell4) : Cell4 :=
  { a := Q4ZPhi.qmulHalf g cell.a
    b := Q4ZPhi.qmulHalf g cell.b
    c := Q4ZPhi.qmulHalf g cell.c
    d := Q4ZPhi.qmulHalf g cell.d }

def cellSum (cell : Cell4) : Q4ZPhi :=
  Q4ZPhi.add (Q4ZPhi.add cell.a cell.b) (Q4ZPhi.add cell.c cell.d)

-- Scaled by phi^{-2} = 2 - phi so ||cellDualCenter cell||^2 = 8 in Z[phi] (exact unit vector = u / (2*sqrt(2)))
def cellDualCenter (cell : Cell4) : Q4ZPhi :=
  Q4ZPhi.scaleZPhi { a := 2, b := -1 } (cellSum cell)

def isValidV120Cell (cell : Cell4) : Bool :=
  let twoPhi : ZPhi := { a := 0, b := 2 }
  isV120Vert cell.a && isV120Vert cell.b && isV120Vert cell.c && isV120Vert cell.d &&
  ZPhi.beq (Q4ZPhi.dot cell.a cell.b) twoPhi &&
  ZPhi.beq (Q4ZPhi.dot cell.a cell.c) twoPhi &&
  ZPhi.beq (Q4ZPhi.dot cell.a cell.d) twoPhi &&
  ZPhi.beq (Q4ZPhi.dot cell.b cell.c) twoPhi &&
  ZPhi.beq (Q4ZPhi.dot cell.b cell.d) twoPhi &&
  ZPhi.beq (Q4ZPhi.dot cell.c cell.d) twoPhi &&
  ZPhi.beq (Q4ZPhi.normSq (cellSum cell)) { a := 16, b := 24 } &&
  ZPhi.beq (Q4ZPhi.normSq (cellDualCenter cell)) { a := 8, b := 0 }

-- The 5 canonical regular tetrahedral cells incident to edge (v0Cell, v1Cell)
-- whose disjoint left-2I orbits partition all 600 cells of the 600-cell (and all 600 dual vertices of V600)
def seedCell0 : Cell4 :=
  { a := v0Cell, b := v1Cell, c := v2Cell, d := v3Cell }

def seedCell1 : Cell4 :=
  { a := v0Cell
    b := v1Cell
    c := { w := ZPhi.phi, x := ZPhi.one, y := { a := 1, b := -1 }, z := ZPhi.zero }
    d := { w := ZPhi.phi, x := ZPhi.phiInv, y := ZPhi.zero, z := { a := -1, b := 0 } } }

def seedCell2 : Cell4 :=
  { a := v0Cell
    b := v1Cell
    c := { w := ZPhi.phi, x := ZPhi.one, y := { a := 1, b := -1 }, z := ZPhi.zero }
    d := v3Cell }

def seedCell3 : Cell4 :=
  { a := v0Cell
    b := v1Cell
    c := { w := ZPhi.phi, x := ZPhi.phiInv, y := ZPhi.zero, z := { a := -1, b := 0 } }
    d := { w := ZPhi.phi, x := ZPhi.zero, y := ZPhi.one, z := { a := 1, b := -1 } } }

def seedCell4 : Cell4 :=
  { a := v0Cell
    b := v1Cell
    c := { w := ZPhi.phi, x := ZPhi.zero, y := ZPhi.one, z := { a := 1, b := -1 } }
    d := v2Cell }

def seedCellAt : Nat → Cell4
  | 0 => seedCell0
  | 1 => seedCell1
  | 2 => seedCell2
  | 3 => seedCell3
  | _ => seedCell4

def seedCenterAt : Nat → Q4ZPhi
  | 0 => { w := { a := 1, b := 1 }, x := { a := -1, b := 1 }, y := { a := -1, b := 1 }, z := { a := -1, b := 1 } }
  | 1 => { w := { a := 1, b := 1 }, x := { a := 1, b := 0 }, y := { a := 0, b := 0 }, z := { a := -2, b := 1 } }
  | 2 => { w := { a := 1, b := 1 }, x := { a := 1, b := 0 }, y := { a := 0, b := 0 }, z := { a := 2, b := -1 } }
  | 3 => { w := { a := 1, b := 1 }, x := { a := -1, b := 1 }, y := { a := -1, b := 1 }, z := { a := 1, b := -1 } }
  | _ => { w := { a := 1, b := 1 }, x := { a := 2, b := -1 }, y := { a := 1, b := 0 }, z := { a := 0, b := 0 } }

def seedCenters5 : List Q4ZPhi :=
  [seedCenterAt 0, seedCenterAt 1, seedCenterAt 2, seedCenterAt 3, seedCenterAt 4]

-- Exact face-adjacent neighbor table (seed r, face opposite vertex k) -> (h in V120, target seed r')
-- satisfying cellDualCenter (cellLeftMul h (seedCellAt r')) = dual center of face-adjacent cell!
def seedNbrShift (r k : Nat) : Q4ZPhi × Nat :=
  match r, k with
  | 0, 0 => ({ w := ZPhi.phi, x := ZPhi.phiInv, y := ZPhi.zero, z := ZPhi.one }, 3)
  | 0, 1 => ({ w := ZPhi.phi, x := { a := 1, b := -1 }, y := ZPhi.zero, z := ZPhi.one }, 1)
  | 0, 2 => (v0Cell, 2)
  | 0, _ => (v0Cell, 4)
  | 1, 0 => ({ w := ZPhi.phi, x := ZPhi.phiInv, y := ZPhi.zero, z := { a := -1, b := 0 } }, 0)
  | 1, 1 => ({ w := ZPhi.phi, x := ZPhi.zero, y := { a := -1, b := 0 }, z := { a := 1, b := -1 } }, 4)
  | 1, 2 => (v0Cell, 3)
  | 1, _ => (v0Cell, 2)
  | 2, 0 => ({ w := ZPhi.phi, x := ZPhi.one, y := { a := 1, b := -1 }, z := ZPhi.zero }, 4)
  | 2, 1 => ({ w := ZPhi.phi, x := ZPhi.zero, y := { a := -1, b := 0 }, z := ZPhi.phiInv }, 3)
  | 2, 2 => (v0Cell, 0)
  | 2, _ => (v0Cell, 1)
  | 3, 0 => ({ w := ZPhi.phi, x := ZPhi.zero, y := ZPhi.one, z := { a := 1, b := -1 } }, 2)
  | 3, 1 => ({ w := ZPhi.phi, x := { a := 1, b := -1 }, y := ZPhi.zero, z := { a := -1, b := 0 } }, 0)
  | 3, 2 => (v0Cell, 4)
  | 3, _ => (v0Cell, 1)
  | _, 0 => ({ w := ZPhi.phi, x := ZPhi.zero, y := ZPhi.one, z := ZPhi.phiInv }, 1)
  | _, 1 => ({ w := ZPhi.phi, x := { a := -1, b := 0 }, y := ZPhi.phiInv, z := ZPhi.zero }, 2)
  | _, 2 => (v0Cell, 0)
  | _, _ => (v0Cell, 3)

def seedFaceDiff (r k : Nat) : Q4ZPhi :=
  match r, k with
  | 0, 0 => { w := { a := 2, b := -1 }, x := { a := -2, b := 1 }, y := { a := -2, b := 1 }, z := { a := -2, b := 1 } }
  | 0, 1 => { w := { a := 0, b := 0 }, x := { a := -1, b := 1 }, y := { a := -3, b := 2 }, z := { a := -2, b := 1 } }
  | 0, 2 => { w := { a := 0, b := 0 }, x := { a := -2, b := 1 }, y := { a := -1, b := 1 }, z := { a := -3, b := 2 } }
  | 0, _ => { w := { a := 0, b := 0 }, x := { a := -3, b := 2 }, y := { a := -2, b := 1 }, z := { a := -1, b := 1 } }
  | 1, 0 => { w := { a := 2, b := -1 }, x := { a := 1, b := -1 }, y := { a := 0, b := 0 }, z := { a := -3, b := 2 } }
  | 1, 1 => { w := { a := 0, b := 0 }, x := { a := 2, b := -1 }, y := { a := -1, b := 1 }, z := { a := -3, b := 2 } }
  | 1, 2 => { w := { a := 0, b := 0 }, x := { a := 2, b := -1 }, y := { a := 1, b := -1 }, z := { a := -3, b := 2 } }
  | 1, _ => { w := { a := 0, b := 0 }, x := { a := 0, b := 0 }, y := { a := 0, b := 0 }, z := { a := -4, b := 2 } }
  | 2, 0 => { w := { a := 2, b := -1 }, x := { a := 1, b := -1 }, y := { a := 0, b := 0 }, z := { a := 3, b := -2 } }
  | 2, 1 => { w := { a := 0, b := 0 }, x := { a := 2, b := -1 }, y := { a := -1, b := 1 }, z := { a := 3, b := -2 } }
  | 2, 2 => { w := { a := 0, b := 0 }, x := { a := 2, b := -1 }, y := { a := 1, b := -1 }, z := { a := 3, b := -2 } }
  | 2, _ => { w := { a := 0, b := 0 }, x := { a := 0, b := 0 }, y := { a := 0, b := 0 }, z := { a := 4, b := -2 } }
  | 3, 0 => { w := { a := 2, b := -1 }, x := { a := -2, b := 1 }, y := { a := -2, b := 1 }, z := { a := 2, b := -1 } }
  | 3, 1 => { w := { a := 0, b := 0 }, x := { a := -1, b := 1 }, y := { a := -3, b := 2 }, z := { a := 2, b := -1 } }
  | 3, 2 => { w := { a := 0, b := 0 }, x := { a := -3, b := 2 }, y := { a := -2, b := 1 }, z := { a := 1, b := -1 } }
  | 3, _ => { w := { a := 0, b := 0 }, x := { a := -2, b := 1 }, y := { a := -1, b := 1 }, z := { a := 3, b := -2 } }
  | _, 0 => { w := { a := 2, b := -1 }, x := { a := 3, b := -2 }, y := { a := 1, b := -1 }, z := { a := 0, b := 0 } }
  | _, 1 => { w := { a := 0, b := 0 }, x := { a := 4, b := -2 }, y := { a := 0, b := 0 }, z := { a := 0, b := 0 } }
  | _, 2 => { w := { a := 0, b := 0 }, x := { a := 3, b := -2 }, y := { a := 2, b := -1 }, z := { a := 1, b := -1 } }
  | _, _ => { w := { a := 0, b := 0 }, x := { a := 3, b := -2 }, y := { a := 2, b := -1 }, z := { a := -1, b := 1 } }

def seedDualBasisEval (r : Nat) (y : Q4ZPhi) : Q4ZPhi :=
  Q4ZPhi.add
    (Q4ZPhi.add
      (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (Q4ZPhi.dot y (seedFaceDiff r 0))) (seedCellAt r).a)
      (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (Q4ZPhi.dot y (seedFaceDiff r 1))) (seedCellAt r).b))
    (Q4ZPhi.add
      (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (Q4ZPhi.dot y (seedFaceDiff r 2))) (seedCellAt r).c)
      (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (Q4ZPhi.dot y (seedFaceDiff r 3))) (seedCellAt r).d))

-- Explicit 5 disjoint 120-element orbits forming all 600 tetrahedral cells and all 600 V600 dual vertices
def v600Cells0 : List Cell4 := v120Verts.map (fun g => cellLeftMul g seedCell0)
def v600Cells1 : List Cell4 := v120Verts.map (fun g => cellLeftMul g seedCell1)
def v600Cells2 : List Cell4 := v120Verts.map (fun g => cellLeftMul g seedCell2)
def v600Cells3 : List Cell4 := v120Verts.map (fun g => cellLeftMul g seedCell3)
def v600Cells4 : List Cell4 := v120Verts.map (fun g => cellLeftMul g seedCell4)

def v600Cells : List Cell4 :=
  v600Cells0 ++ v600Cells1 ++ v600Cells2 ++ v600Cells3 ++ v600Cells4

def v600Verts0 : List Q4ZPhi := v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt 0))
def v600Verts1 : List Q4ZPhi := v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt 1))
def v600Verts2 : List Q4ZPhi := v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt 2))
def v600Verts3 : List Q4ZPhi := v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt 3))
def v600Verts4 : List Q4ZPhi := v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt 4))

def v600Verts : List Q4ZPhi :=
  v600Verts0 ++ v600Verts1 ++ v600Verts2 ++ v600Verts3 ++ v600Verts4

-- Explicit V720 = V120 U V600 tagged union (ofV120 scaled by 2, ||v||^2=4; ofV600 scaled by 2*sqrt(2), ||u||^2=8)
inductive V720Point : Type where
  | ofV120 (v : Q4ZPhi) : V720Point
  | ofV600 (u : Q4ZPhi) : V720Point

def v720Verts : List V720Point :=
  v120Verts.map V720Point.ofV120 ++ v600Verts.map V720Point.ofV600

-- Exact Z[phi, sqrt(2)] Ring & Ordering (Zero Floats, Zero Axioms!)
structure ZPhiSqrt2 where
  p : ZPhi
  q : ZPhi

def ZPhiSqrt2.ofZPhi (z : ZPhi) : ZPhiSqrt2 :=
  { p := z, q := ZPhi.zero }

def ZPhiSqrt2.zero : ZPhiSqrt2 :=
  { p := ZPhi.zero, q := ZPhi.zero }

def ZPhiSqrt2.add (u v : ZPhiSqrt2) : ZPhiSqrt2 :=
  { p := ZPhi.add u.p v.p, q := ZPhi.add u.q v.q }

def ZPhiSqrt2.neg (u : ZPhiSqrt2) : ZPhiSqrt2 :=
  { p := ZPhi.neg u.p, q := ZPhi.neg u.q }

def ZPhiSqrt2.sub (u v : ZPhiSqrt2) : ZPhiSqrt2 :=
  { p := ZPhi.sub u.p v.p, q := ZPhi.sub u.q v.q }

def ZPhiSqrt2.mul (u v : ZPhiSqrt2) : ZPhiSqrt2 :=
  { p := ZPhi.add (ZPhi.mul u.p v.p) (ZPhi.scale 2 (ZPhi.mul u.q v.q))
    q := ZPhi.add (ZPhi.mul u.p v.q) (ZPhi.mul u.q v.p) }

def ZPhiSqrt2.scaleInt (k : Int) (u : ZPhiSqrt2) : ZPhiSqrt2 :=
  { p := ZPhi.scale k u.p, q := ZPhi.scale k u.q }

def ZPhiSqrt2.beq (u v : ZPhiSqrt2) : Bool :=
  ZPhi.beq u.p v.p && ZPhi.beq u.q v.q

def ZPhiSqrt2.nonneg (z : ZPhiSqrt2) : Bool :=
  if ZPhi.nonneg z.p && ZPhi.nonneg z.q then true
  else if ZPhi.nonneg z.p then
    ZPhi.nonneg (ZPhi.sub (ZPhi.mul z.p z.p) (ZPhi.scale 2 (ZPhi.mul z.q z.q)))
  else if ZPhi.nonneg z.q then
    ZPhi.nonneg (ZPhi.sub (ZPhi.scale 2 (ZPhi.mul z.q z.q)) (ZPhi.mul z.p z.p))
  else false

def ZPhiSqrt2.leBool (u v : ZPhiSqrt2) : Bool :=
  ZPhiSqrt2.nonneg (ZPhiSqrt2.sub v u)

def ZPhiSqrt2Nonneg (z : ZPhiSqrt2) : Prop :=
  (ZPhiNonneg z.p ∧ ZPhiNonneg z.q) ∨
  (ZPhiNonneg z.p ∧ ZPhiNonneg (ZPhi.neg z.q) ∧
    ZPhiNonneg (ZPhi.sub (ZPhi.mul z.p z.p) (ZPhi.scale 2 (ZPhi.mul z.q z.q)))) ∨
  (ZPhiNonneg (ZPhi.neg z.p) ∧ ZPhiNonneg z.q ∧
    ZPhiNonneg (ZPhi.sub (ZPhi.scale 2 (ZPhi.mul z.q z.q)) (ZPhi.mul z.p z.p)))

def ZPhiSqrt2Pos (z : ZPhiSqrt2) : Prop :=
  (ZPhiPos z.p ∧ ZPhiNonneg z.q) ∨
  (ZPhiNonneg z.p ∧ ZPhiPos z.q) ∨
  (ZPhiPos z.p ∧ ZPhiPos (ZPhi.sub (ZPhi.mul z.p z.p) (ZPhi.scale 2 (ZPhi.mul z.q z.q)))) ∨
  (ZPhiPos z.q ∧ ZPhiPos (ZPhi.sub (ZPhi.scale 2 (ZPhi.mul z.q z.q)) (ZPhi.mul z.p z.p)))

structure Q4ZPhiSqrt2 where
  w : ZPhiSqrt2
  x : ZPhiSqrt2
  y : ZPhiSqrt2
  z : ZPhiSqrt2

def Q4ZPhiSqrt2.ofQ4ZPhi (v : Q4ZPhi) : Q4ZPhiSqrt2 :=
  { w := ZPhiSqrt2.ofZPhi v.w
    x := ZPhiSqrt2.ofZPhi v.x
    y := ZPhiSqrt2.ofZPhi v.y
    z := ZPhiSqrt2.ofZPhi v.z }

def Q4ZPhiSqrt2.add (a b : Q4ZPhiSqrt2) : Q4ZPhiSqrt2 :=
  { w := ZPhiSqrt2.add a.w b.w
    x := ZPhiSqrt2.add a.x b.x
    y := ZPhiSqrt2.add a.y b.y
    z := ZPhiSqrt2.add a.z b.z }

def Q4ZPhiSqrt2.scale (s : ZPhiSqrt2) (a : Q4ZPhiSqrt2) : Q4ZPhiSqrt2 :=
  { w := ZPhiSqrt2.mul s a.w
    x := ZPhiSqrt2.mul s a.x
    y := ZPhiSqrt2.mul s a.y
    z := ZPhiSqrt2.mul s a.z }

def Q4ZPhiSqrt2.dot (a b : Q4ZPhiSqrt2) : ZPhiSqrt2 :=
  ZPhiSqrt2.add (ZPhiSqrt2.add (ZPhiSqrt2.mul a.w b.w) (ZPhiSqrt2.mul a.x b.x))
                (ZPhiSqrt2.add (ZPhiSqrt2.mul a.y b.y) (ZPhiSqrt2.mul a.z b.z))

def Q4ZPhiSqrt2.normSq (a : Q4ZPhiSqrt2) : ZPhiSqrt2 :=
  Q4ZPhiSqrt2.dot a a

def Q4ZPhiSqrt2.dotZPhi (a : Q4ZPhiSqrt2) (b : Q4ZPhi) : ZPhiSqrt2 :=
  Q4ZPhiSqrt2.dot a (Q4ZPhiSqrt2.ofQ4ZPhi b)

-- Constructive V720 Voronoi corner witness q* = (phi^2 - phi*sqrt(2))*v0 + (2*sqrt(2) - phi^2)*v1
-- Equidistant at exact unit inner product = 1/||q*|| from v0 in V120 and all 5 incident dual centers in V600!
def qStarCoeffA : ZPhiSqrt2 := { p := { a := 1, b := 1 }, q := { a := 0, b := -1 } }
def qStarCoeffB : ZPhiSqrt2 := { p := { a := -1, b := -1 }, q := { a := 2, b := 0 } }

def qStarV720 : Q4ZPhiSqrt2 :=
  Q4ZPhiSqrt2.add (Q4ZPhiSqrt2.scale qStarCoeffA (Q4ZPhiSqrt2.ofQ4ZPhi v0Cell))
                  (Q4ZPhiSqrt2.scale qStarCoeffB (Q4ZPhiSqrt2.ofQ4ZPhi v1Cell))

-- Check |<q, unit(pt)>| <= 1 across V720 (unit(ofV120 v) = v/2; unit(ofV600 u) = u/(2*sqrt(2)))
def v720UnitDotLeOne (q : Q4ZPhiSqrt2) : V720Point → Bool
  | V720Point.ofV120 v =>
    let d := Q4ZPhiSqrt2.dotZPhi q v
    ZPhiSqrt2.leBool d { p := ZPhi.two, q := ZPhi.zero } &&
    ZPhiSqrt2.leBool { p := { a := -2, b := 0 }, q := ZPhi.zero } d
  | V720Point.ofV600 u =>
    let d := Q4ZPhiSqrt2.dotZPhi q u
    ZPhiSqrt2.leBool d { p := ZPhi.zero, q := ZPhi.two } &&
    ZPhiSqrt2.leBool { p := ZPhi.zero, q := { a := -2, b := 0 } } d

def v720UnitDotEqOne (q : Q4ZPhiSqrt2) : V720Point → Bool
  | V720Point.ofV120 v =>
    ZPhiSqrt2.beq (Q4ZPhiSqrt2.dotZPhi q v) { p := ZPhi.two, q := ZPhi.zero }
  | V720Point.ofV600 u =>
    ZPhiSqrt2.beq (Q4ZPhiSqrt2.dotZPhi q u) { p := ZPhi.zero, q := ZPhi.two }

-- Universal Integer Quaternion & Hopf Structures
structure Q4Int where
  w : Int
  x : Int
  y : Int
  z : Int

structure Vec3Int where
  x : Int
  y : Int
  z : Int

def Q4Int.add (p q : Q4Int) : Q4Int :=
  { w := p.w + q.w, x := p.x + q.x, y := p.y + q.y, z := p.z + q.z }

def Q4Int.sub (p q : Q4Int) : Q4Int :=
  { w := p.w - q.w, x := p.x - q.x, y := p.y - q.y, z := p.z - q.z }

def Q4Int.dot (p q : Q4Int) : Int :=
  p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def Q4Int.normSq (p : Q4Int) : Int :=
  p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z

def Q4Int.qmul (p q : Q4Int) : Q4Int :=
  { w := p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
    x := p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
    y := p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
    z := p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w }

def rope4 (cA sA cB sB : Int) (q : Q4Int) : Q4Int :=
  { w := cA * q.w - sA * q.x
    x := sA * q.w + cA * q.x
    y := cB * q.y - sB * q.z
    z := sB * q.y + cB * q.z }

def hopfMap (q : Q4Int) : Vec3Int :=
  { x := 2 * (q.w * q.y + q.x * q.z)
    y := 2 * (q.x * q.y - q.w * q.z)
    z := q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z }

def Vec3Int.normSq (v : Vec3Int) : Int :=
  v.x * v.x + v.y * v.y + v.z * v.z

def Vec3Int.scale (k : Int) (v : Vec3Int) : Vec3Int :=
  { x := k * v.x, y := k * v.y, z := k * v.z }

def rotZ (c s : Int) (v : Vec3Int) : Vec3Int :=
  { x := c * v.x - s * v.y
    y := s * v.x + c * v.y
    z := v.z }

-- Quantization residual operator for Theorem 16: quantErr Q v = Q(v) - v
def quantErr (Q : Q4Int → Q4Int) (v : Q4Int) : Q4Int :=
  Q4Int.sub (Q v) v

-- Explicit ANNA Multi-Row Dirichlet Energy (j != i minimum neighbor) & Formal offset_share
def intMin2 (a b : Int) : Int :=
  if intNonnegBool (b - a) then a else b

def minOtherDistSqAux (target : Q4Int) (skipIdx curIdx : Nat) (acc : Option Int) : List Q4Int → Int
  | [] => match acc with | some v => v | none => 0
  | r :: rest =>
    if Nat.beq curIdx skipIdx then
      minOtherDistSqAux target skipIdx (curIdx + 1) acc rest
    else
      let d := Q4Int.normSq (Q4Int.sub target r)
      let nxt := match acc with | none => some d | some prev => some (intMin2 prev d)
      minOtherDistSqAux target skipIdx (curIdx + 1) nxt rest

def annaDirichletAux (allRows : List Q4Int) (idx : Nat) : List Q4Int → Int
  | [] => 0
  | r :: rest =>
    minOtherDistSqAux r idx 0 none allRows + annaDirichletAux allRows (idx + 1) rest

def annaDirichletEnergy (rows : List Q4Int) : Int :=
  annaDirichletAux rows 0 rows

def rowSumQ4 : List Q4Int → Q4Int
  | [] => { w := 0, x := 0, y := 0, z := 0 }
  | r :: rest => Q4Int.add r (rowSumQ4 rest)

def totalNormSqQ4 : List Q4Int → Int
  | [] => 0
  | r :: rest => Q4Int.normSq r + totalNormSqQ4 rest

-- Formal offset_share = ||mean(rows)||^2 / mean(||row||^2) = ||sum(rows)||^2 / (n * sum(||row||^2))
def offsetShareNum (rows : List Q4Int) : Int :=
  Q4Int.normSq (rowSumQ4 rows)

def offsetShareDen (rows : List Q4Int) : Int :=
  Int.ofNat rows.length * totalNormSqQ4 rows

def annaVPlus : Q4Int := { w := 1, x := 1, y := 1, z := 1 }
def annaVMinus : Q4Int := { w := -1, x := -1, y := -1, z := -1 }
def annaRows4 : List Q4Int := [annaVPlus, annaVPlus, annaVMinus, annaVMinus]
def annaRowsShifted : List Q4Int := [annaVPlus, annaVPlus, annaVPlus, annaVMinus]
def annaRowsPair : List Q4Int := [annaVPlus, annaVMinus]

-- Matrix Determinant Helpers (2x2, 3x3, 4x4 over Int)
def det2 (a b c d : Int) : Int :=
  a * d - b * c

def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * det2 a22 a23 a32 a33 - a12 * det2 a21 a23 a31 a33 + a13 * det2 a21 a22 a31 a32

def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

-- Closed Top-Level PExpr Builders (zero local-let kernel expansion overhead)
def pv (i : Nat) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.var i
def pl (c : Int) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.lit c
def pa (x y : Coxeter600CellHopfEpiJEPA.Poly.PExpr) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.add x y
def ps (x y : Coxeter600CellHopfEpiJEPA.Poly.PExpr) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.sub x y
def pm (x y : Coxeter600CellHopfEpiJEPA.Poly.PExpr) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.mul x y
def pn (x : Coxeter600CellHopfEpiJEPA.Poly.PExpr) : Coxeter600CellHopfEpiJEPA.Poly.PExpr := Coxeter600CellHopfEpiJEPA.Poly.PExpr.neg x

-- Top-level PExpr definitions for Euler 4-square (Thm 3)
def e3Rw := ps (ps (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5))) (pm (pv 2) (pv 6))) (pm (pv 3) (pv 7))
def e3Rx := ps (pa (pa (pm (pv 0) (pv 5)) (pm (pv 1) (pv 4))) (pm (pv 2) (pv 7))) (pm (pv 3) (pv 6))
def e3Ry := pa (pa (ps (pm (pv 0) (pv 6)) (pm (pv 1) (pv 7))) (pm (pv 2) (pv 4))) (pm (pv 3) (pv 5))
def e3Rz := pa (ps (pa (pm (pv 0) (pv 7)) (pm (pv 1) (pv 6))) (pm (pv 2) (pv 5))) (pm (pv 3) (pv 4))
def e3Lhs := pa (pa (pa (pm e3Rw e3Rw) (pm e3Rx e3Rx)) (pm e3Ry e3Ry)) (pm e3Rz e3Rz)
def e3Np := pa (pa (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pm (pv 2) (pv 2))) (pm (pv 3) (pv 3))
def e3Nq := pa (pa (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))) (pm (pv 6) (pv 6))) (pm (pv 7) (pv 7))
def e3Rhs := pm e3Np e3Nq

-- Top-level PExpr definitions for Two-Sided Quaternion RoPE (Thm 12)
def e12CA := ps (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))
def e12SA := pa (pm (pv 1) (pv 2)) (pm (pv 0) (pv 3))
def e12CB := pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))
def e12SB := ps (pm (pv 1) (pv 2)) (pm (pv 0) (pv 3))
def e12Lw := ps (ps (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5))) (pm (pl 0) (pv 6))) (pm (pl 0) (pv 7))
def e12Lx := ps (pa (pa (pm (pv 0) (pv 5)) (pm (pv 1) (pv 4))) (pm (pl 0) (pv 7))) (pm (pl 0) (pv 6))
def e12Ly := pa (pa (ps (pm (pv 0) (pv 6)) (pm (pv 1) (pv 7))) (pm (pl 0) (pv 4))) (pm (pl 0) (pv 5))
def e12Lz := pa (ps (pa (pm (pv 0) (pv 7)) (pm (pv 1) (pv 6))) (pm (pl 0) (pv 5))) (pm (pl 0) (pv 4))
def e12Pw := ps (ps (ps (pm e12Lw (pv 2)) (pm e12Lx (pv 3))) (pm e12Ly (pl 0))) (pm e12Lz (pl 0))
def e12Px := ps (pa (pa (pm e12Lw (pv 3)) (pm e12Lx (pv 2))) (pm e12Ly (pl 0))) (pm e12Lz (pl 0))
def e12Py := pa (pa (ps (pm e12Lw (pl 0)) (pm e12Lx (pl 0))) (pm e12Ly (pv 2))) (pm e12Lz (pv 3))
def e12Pz := pa (ps (pa (pm e12Lw (pl 0)) (pm e12Lx (pl 0))) (pm e12Ly (pv 3))) (pm e12Lz (pv 2))
def e12Rw := ps (pm e12CA (pv 4)) (pm e12SA (pv 5))
def e12Rx := pa (pm e12SA (pv 4)) (pm e12CA (pv 5))
def e12Ry := ps (pm e12CB (pv 6)) (pm e12SB (pv 7))
def e12Rz := pa (pm e12SB (pv 6)) (pm e12CB (pv 7))
def e12Iw := ps (ps (ps (pm e12Lw (pv 2)) (pm e12Lx (pn (pv 3)))) (pm e12Ly (pl 0))) (pm e12Lz (pl 0))
def e12Ix := ps (pa (pa (pm e12Lw (pn (pv 3))) (pm e12Lx (pv 2))) (pm e12Ly (pl 0))) (pm e12Lz (pl 0))
def e12Iy := pa (pa (ps (pm e12Lw (pl 0)) (pm e12Lx (pl 0))) (pm e12Ly (pv 2))) (pm e12Lz (pn (pv 3)))
def e12Iz := pa (ps (pa (pm e12Lw (pl 0)) (pm e12Lx (pl 0))) (pm e12Ly (pn (pv 3)))) (pm e12Lz (pv 2))
def e12Sw := ps (pm e12CB (pv 4)) (pm e12SB (pv 5))
def e12Sx := pa (pm e12SB (pv 4)) (pm e12CB (pv 5))
def e12Sy := ps (pm e12CA (pv 6)) (pm e12SA (pv 7))
def e12Sz := pa (pm e12SA (pv 6)) (pm e12CA (pv 7))
def e12U0 := ps (ps (ps (pm (pv 0) (pl 1)) (pm (pv 1) (pl 0))) (pm (pl 0) (pl 0))) (pm (pl 0) (pl 0))
def e12U1 := ps (pa (pa (pm (pv 0) (pl 0)) (pm (pv 1) (pl 1))) (pm (pl 0) (pl 0))) (pm (pl 0) (pl 0))
def e12U2 := pa (pa (ps (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pm (pl 0) (pl 1))) (pm (pl 0) (pl 0))
def e12U3 := pa (ps (pa (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pm (pl 0) (pl 0))) (pm (pl 0) (pl 1))
def e12Wp := ps (ps (ps (pm e12U0 (pv 2)) (pm e12U1 (pv 3))) (pm e12U2 (pl 0))) (pm e12U3 (pl 0))
def e12Wi := ps (ps (ps (pm e12U0 (pv 2)) (pm e12U1 (pn (pv 3)))) (pm e12U2 (pl 0))) (pm e12U3 (pl 0))
def e12DiffL := ps e12Wp e12Wi
def e12DiffR := pm (pl (-2)) (pm (pv 1) (pv 3))

-- Top-level PExpr definitions for RoPE Isometry (Thm 13)
def e13R0 := ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5))
def e13R1 := pa (pm (pv 1) (pv 4)) (pm (pv 0) (pv 5))
def e13R2 := ps (pm (pv 2) (pv 6)) (pm (pv 3) (pv 7))
def e13R3 := pa (pm (pv 3) (pv 6)) (pm (pv 2) (pv 7))
def e13Lhs := pa (pa (pa (pm e13R0 e13R0) (pm e13R1 e13R1)) (pm e13R2 e13R2)) (pm e13R3 e13R3)
def e13Rhs := pa (pm (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))))
                 (pm (pa (pm (pv 2) (pv 2)) (pm (pv 3) (pv 3))) (pa (pm (pv 6) (pv 6)) (pm (pv 7) (pv 7))))

-- Top-level PExpr definitions for Hopf Sphere Identity (Thm 14)
def e14Hx := pm (pl 2) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))
def e14Hy := pm (pl 2) (ps (pm (pv 1) (pv 2)) (pm (pv 0) (pv 3)))
def e14Hz := ps (ps (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pm (pv 2) (pv 2))) (pm (pv 3) (pv 3))
def e14Lhs := pa (pa (pm e14Hx e14Hx) (pm e14Hy e14Hy)) (pm e14Hz e14Hz)
def e14Nq := pa (pa (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pm (pv 2) (pv 2))) (pm (pv 3) (pv 3))
def e14Rhs := pm e14Nq e14Nq

-- Top-level PExpr definitions for Hopf Left-Fiber / Right-2beta (Thm 15)
def e15Rw := ps (ps (ps (pm (pv 4) (pv 2)) (pm (pv 5) (pv 3))) (pm (pv 6) (pl 0))) (pm (pv 7) (pl 0))
def e15Rx := ps (pa (pa (pm (pv 4) (pv 3)) (pm (pv 5) (pv 2))) (pm (pv 6) (pl 0))) (pm (pv 7) (pl 0))
def e15Ry := pa (pa (ps (pm (pv 4) (pl 0)) (pm (pv 5) (pl 0))) (pm (pv 6) (pv 2))) (pm (pv 7) (pv 3))
def e15Rz := pa (ps (pa (pm (pv 4) (pl 0)) (pm (pv 5) (pl 0))) (pm (pv 6) (pv 3))) (pm (pv 7) (pv 2))
def e15Hx := pm (pl 2) (pa (pm (pv 4) (pv 6)) (pm (pv 5) (pv 7)))
def e15Hy := pm (pl 2) (ps (pm (pv 5) (pv 6)) (pm (pv 4) (pv 7)))
def e15Hz := ps (ps (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))) (pm (pv 6) (pv 6))) (pm (pv 7) (pv 7))
def e15NL := pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))
def e15NR := pa (pm (pv 2) (pv 2)) (pm (pv 3) (pv 3))
def e15C2B := ps (pm (pv 2) (pv 2)) (pm (pv 3) (pv 3))
def e15S2B := pm (pm (pl 2) (pv 2)) (pv 3)
def e15Lx := pm (pl 2) (pa (pm e12Lw e12Ly) (pm e12Lx e12Lz))
def e15Ly := pm (pl 2) (ps (pm e12Lx e12Ly) (pm e12Lw e12Lz))
def e15Lz := ps (ps (pa (pm e12Lw e12Lw) (pm e12Lx e12Lx)) (pm e12Ly e12Ly)) (pm e12Lz e12Lz)
def e15RxH := pm (pl 2) (pa (pm e15Rw e15Ry) (pm e15Rx e15Rz))
def e15RyH := pm (pl 2) (ps (pm e15Rx e15Ry) (pm e15Rw e15Rz))
def e15RzH := ps (ps (pa (pm e15Rw e15Rw) (pm e15Rx e15Rx)) (pm e15Ry e15Ry)) (pm e15Rz e15Rz)
def e15RxT := ps (pm e15C2B e15Hx) (pm e15S2B e15Hy)
def e15RyT := pa (pm e15S2B e15Hx) (pm e15C2B e15Hy)

-- Top-level PExpr definitions for Adjoint Inner Product (Thm 17)
def e17Lhs :=
  pa (pa (pa (pm (pv 4) (ps (pm (pv 0) (pv 8)) (pm (pv 1) (pv 9))))
             (pm (pv 5) (pa (pm (pv 1) (pv 8)) (pm (pv 0) (pv 9)))))
         (pm (pv 6) (ps (pm (pv 2) (pv 10)) (pm (pv 3) (pv 11)))))
     (pm (pv 7) (pa (pm (pv 3) (pv 10)) (pm (pv 2) (pv 11))))
def e17Rhs :=
  pa (pa (pa (pm (ps (pm (pv 0) (pv 4)) (pm (pn (pv 1)) (pv 5))) (pv 8))
             (pm (pa (pm (pn (pv 1)) (pv 4)) (pm (pv 0) (pv 5))) (pv 9)))
         (pm (ps (pm (pv 2) (pv 6)) (pm (pn (pv 3)) (pv 7))) (pv 10)))
     (pm (pa (pm (pn (pv 3)) (pv 6)) (pm (pv 2) (pv 7))) (pv 11))

-- Top-level PExpr definitions for ANNA Chordal Dirichlet (Thm 18)
def e18D0 := ps (pv 0) (pv 4)
def e18D1 := ps (pv 1) (pv 5)
def e18D2 := ps (pv 2) (pv 6)
def e18D3 := ps (pv 3) (pv 7)
def e18Lhs := pa (pa (pa (pm e18D0 e18D0) (pm e18D1 e18D1)) (pm e18D2 e18D2)) (pm e18D3 e18D3)
def e18Na := pa (pa (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pm (pv 2) (pv 2))) (pm (pv 3) (pv 3))
def e18Nb := pa (pa (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))) (pm (pv 6) (pv 6))) (pm (pv 7) (pv 7))
def e18Dp := pa (pa (pa (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5))) (pm (pv 2) (pv 6))) (pm (pv 3) (pv 7))
def e18Rhs := ps (pa e18Na e18Nb) (pm (pl 2) e18Dp)

-- Top-level PExpr definitions for EpiJEPA 3x3 & 4x4 Gram Determinants (Thms 20 & 21)
def e20A11 := pa (pl 1) (pm (pv 0) (pm (pv 1) (pv 1)))
def e20A12 := pm (pv 0) (pm (pv 1) (pv 2))
def e20A13 := pm (pv 0) (pm (pv 1) (pv 3))
def e20A21 := pm (pv 0) (pm (pv 2) (pv 1))
def e20A22 := pa (pl 1) (pm (pv 0) (pm (pv 2) (pv 2)))
def e20A23 := pm (pv 0) (pm (pv 2) (pv 3))
def e20A31 := pm (pv 0) (pm (pv 3) (pv 1))
def e20A32 := pm (pv 0) (pm (pv 3) (pv 2))
def e20A33 := pa (pl 1) (pm (pv 0) (pm (pv 3) (pv 3)))
def e20Det3 := pa (ps (pm e20A11 (ps (pm e20A22 e20A33) (pm e20A23 e20A32)))
                      (pm e20A12 (ps (pm e20A21 e20A33) (pm e20A23 e20A31))))
                  (pm e20A13 (ps (pm e20A21 e20A32) (pm e20A22 e20A31)))
def e20Det3Rhs := pa (pa (pa (pl 1) (pm (pv 0) (pm (pv 1) (pv 1))))
                         (pm (pv 0) (pm (pv 2) (pv 2))))
                     (pm (pv 0) (pm (pv 3) (pv 3)))

def e21D := pa (pl 1) (pv 0)
def e21E := pv 0
def e21Z := pl 0
def e21R1M1 := pa (ps (pm e21D (ps (pm e21D e21D) (pm e21E e21E))) (pm e21E (ps (pm e21E e21D) (pm e21E e21E))))
                  (pm e21E (ps (pm e21E e21E) (pm e21D e21E)))
def e21R1M2 := pa (ps (pm e21E (ps (pm e21D e21D) (pm e21E e21E))) (pm e21E (ps (pm e21E e21D) (pm e21E e21E))))
                  (pm e21E (ps (pm e21E e21E) (pm e21D e21E)))
def e21R1M3 := pa (ps (pm e21E (ps (pm e21E e21D) (pm e21E e21E))) (pm e21D (ps (pm e21E e21D) (pm e21E e21E))))
                  (pm e21E (ps (pm e21E e21E) (pm e21E e21E)))
def e21R1M4 := pa (ps (pm e21E (ps (pm e21E e21E) (pm e21D e21E))) (pm e21D (ps (pm e21E e21E) (pm e21D e21E))))
                  (pm e21E (ps (pm e21E e21E) (pm e21E e21E)))
def e21Rank1Det := ps (pa (ps (pm e21D e21R1M1) (pm e21E e21R1M2)) (pm e21E e21R1M3)) (pm e21E e21R1M4)
def e21O1 := pa (ps (pm e21D (ps (pm e21D e21D) (pm e21Z e21Z))) (pm e21Z (ps (pm e21Z e21D) (pm e21Z e21Z))))
                (pm e21Z (ps (pm e21Z e21Z) (pm e21D e21Z)))
def e21O2 := pa (ps (pm e21Z (ps (pm e21D e21D) (pm e21Z e21Z))) (pm e21Z (ps (pm e21Z e21D) (pm e21Z e21Z))))
                (pm e21Z (ps (pm e21Z e21Z) (pm e21D e21Z)))
def e21O3 := pa (ps (pm e21Z (ps (pm e21Z e21D) (pm e21Z e21Z))) (pm e21D (ps (pm e21Z e21D) (pm e21Z e21Z))))
                (pm e21Z (ps (pm e21Z e21Z) (pm e21Z e21Z)))
def e21O4 := pa (ps (pm e21Z (ps (pm e21Z e21Z) (pm e21D e21Z))) (pm e21D (ps (pm e21Z e21Z) (pm e21D e21Z))))
                (pm e21Z (ps (pm e21Z e21Z) (pm e21Z e21Z)))
def e21OrthoDet := ps (pa (ps (pm e21D e21O1) (pm e21Z e21O2)) (pm e21Z e21O3)) (pm e21Z e21O4)
def e21OrthoRhs := pa (pa (pl 1) (pm (pl 4) (pv 0)))
                      (pm (pm (pv 0) (pv 0)) (pa (pa (pl 6) (pm (pl 4) (pv 0))) (pm (pv 0) (pv 0))))

-- Top-level PExpr definitions for Al-Tusi (Thm 24)
def e24CA := ps (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4))
def e24SA := pa (pm (pv 2) (pv 3)) (pm (pv 1) (pv 4))
def e24CB := pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4))
def e24SB := ps (pm (pv 2) (pv 3)) (pm (pv 1) (pv 4))
def e24NLR := pm (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2)))
                 (pa (pm (pv 3) (pv 3)) (pm (pv 4) (pv 4)))
def e24LhsA := pa (pm e24CA e24CA) (pm e24SA e24SA)
def e24LhsB := pa (pm e24CB e24CB) (pm e24SB e24SB)

-- ===========================================================================
-- FAMILY 1: 600-Cell V120 Covering vs Packing Obstruction & V720 Refinement
-- (7 Pure-Init Zero-Axiom Theorems)
-- ===========================================================================

-- Theorem 1: Z[phi] commutative ordered-ring laws, golden identities (phi^2 = phi + 1, phi*(phi-1) = 1), & decidable order soundness
theorem zphi_ring_laws_and_golden_identity (u v w : ZPhi) :
    ZPhi.mul ZPhi.phi ZPhi.phi = ZPhi.add ZPhi.phi ZPhi.one ∧
    ZPhi.mul ZPhi.phi ZPhi.phiInv = ZPhi.one ∧
    ZPhi.mul u v = ZPhi.mul v u ∧
    ZPhi.mul (ZPhi.mul u v) w = ZPhi.mul u (ZPhi.mul v w) ∧
    ZPhi.mul u (ZPhi.add v w) = ZPhi.add (ZPhi.mul u v) (ZPhi.mul u w) ∧
    (ZPhiNonneg u ∨ ZPhiNonneg (ZPhi.neg u)) ∧
    (ZPhiNonneg u → ZPhiNonneg v → ZPhiNonneg (ZPhi.add u v)) ∧
    (ZPhiNonneg u → ZPhiNonneg v → ZPhiNonneg (ZPhi.mul u v)) ∧
    (ZPhi.nonneg u = true → ZPhiNonneg u) ∧
    (ZPhi.nonneg u = false → ZPhiNonneg (ZPhi.neg u)) ∧
    (ZPhi.beq u v = true ↔ u = v) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases u with | mk ua ub =>
    cases v with | mk va vb =>
    let env : Nat → Int := fun | 0 => ua | 1 => ub | 2 => va | _ => vb
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))
        (pa (pm (pv 2) (pv 0)) (pm (pv 3) (pv 1))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))
        (pa (pa (pm (pv 2) (pv 1)) (pm (pv 3) (pv 0))) (pm (pv 3) (pv 1))) rfl)
  · cases u with | mk ua ub =>
    cases v with | mk va vb =>
    cases w with | mk wa wb =>
    let env : Nat → Int := fun | 0 => ua | 1 => ub | 2 => va | 3 => vb | 4 => wa | _ => wb
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pm (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))) (pv 4))
            (pm (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3))) (pv 5)))
        (pa (pm (pv 0) (pa (pm (pv 2) (pv 4)) (pm (pv 3) (pv 5))))
            (pm (pv 1) (pa (pa (pm (pv 2) (pv 5)) (pm (pv 3) (pv 4))) (pm (pv 3) (pv 5))))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pa (pm (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))) (pv 5))
                (pm (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3))) (pv 4)))
            (pm (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3))) (pv 5)))
        (pa (pa (pm (pv 0) (pa (pa (pm (pv 2) (pv 5)) (pm (pv 3) (pv 4))) (pm (pv 3) (pv 5))))
                (pm (pv 1) (pa (pm (pv 2) (pv 4)) (pm (pv 3) (pv 5)))))
            (pm (pv 1) (pa (pa (pm (pv 2) (pv 5)) (pm (pv 3) (pv 4))) (pm (pv 3) (pv 5))))) rfl)
  · cases u with | mk ua ub =>
    cases v with | mk va vb =>
    cases w with | mk wa wb =>
    let env : Nat → Int := fun | 0 => ua | 1 => ub | 2 => va | 3 => vb | 4 => wa | _ => wb
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pm (pv 0) (pa (pv 2) (pv 4))) (pm (pv 1) (pa (pv 3) (pv 5))))
        (pa (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))) (pa (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pa (pm (pv 0) (pa (pv 3) (pv 5))) (pm (pv 1) (pa (pv 2) (pv 4))))
            (pm (pv 1) (pa (pv 3) (pv 5))))
        (pa (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))
            (pa (pa (pm (pv 0) (pv 5)) (pm (pv 1) (pv 4))) (pm (pv 1) (pv 5)))) rfl)
  · have htot := Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_total (2 * u.a + u.b) u.b
    have hnegx : -(2 * u.a + u.b) = 2 * (-u.a) + (-u.b) := by
      let env : Nat → Int := fun | 0 => u.a | _ => u.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pn (pa (pm (pl 2) (pv 0)) (pv 1)))
                                  (pa (pm (pl 2) (pn (pv 0))) (pn (pv 1))) rfl
    rcases htot with h1 | h2
    · exact Or.inl h1
    · rw [hnegx] at h2; exact Or.inr h2
  · intro hu hv
    have hadd := Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_add hu hv
    have hx : (2 * u.a + u.b) + (2 * v.a + v.b) = 2 * (u.a + v.a) + (u.b + v.b) := by
      let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | _ => v.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pa (pm (pl 2) (pv 0)) (pv 1)) (pa (pm (pl 2) (pv 2)) (pv 3)))
        (pa (pm (pl 2) (pa (pv 0) (pv 2))) (pa (pv 1) (pv 3))) rfl
    rw [hx] at hadd; exact hadd
  · intro hu hv
    have hmul := Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_mul hu hv
    have hx : (2 * u.a + u.b) * (2 * v.a + v.b) + 5 * u.b * v.b =
        2 * (2 * (ZPhi.mul u v).a + (ZPhi.mul u v).b) := by
      let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | _ => v.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pm (pa (pm (pl 2) (pv 0)) (pv 1)) (pa (pm (pl 2) (pv 2)) (pv 3)))
            (pm (pm (pl 5) (pv 1)) (pv 3)))
        (pm (pl 2) (pa (pm (pl 2) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))))
                       (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3))))) rfl
    have hy : (2 * u.a + u.b) * v.b + u.b * (2 * v.a + v.b) = 2 * (ZPhi.mul u v).b := by
      let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | _ => v.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pa (pm (pa (pm (pl 2) (pv 0)) (pv 1)) (pv 3)) (pm (pv 1) (pa (pm (pl 2) (pv 2)) (pv 3))))
        (pm (pl 2) (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl
    rw [hx, hy] at hmul
    exact Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_of_scale_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl) hmul
  · intro hnn
    have hnn_t : ∀ k : Int, intNonnegBool k = true → 0 ≤ k := by
      intro k hk; cases k with
      | ofNat m => exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := m) (Coxeter600CellHopfEpiJEPA.Poly.int_sub_zero _)
      | negSucc _ => cases hk
    have hnn_f : ∀ k : Int, intNonnegBool k = false → k ≤ 0 := by
      intro k hk; cases k with
      | ofNat _ => cases hk
      | negSucc m =>
        apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := m + 1)
        rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_zero_add]; rfl
    have hxy : ∀ x y : Int, ZPhi.nonnegXY x y = true → Coxeter600CellHopfEpiJEPA.Poly.NonnegSqrt5 x y := by
      intro x y h
      unfold ZPhi.nonnegXY at h
      cases hx : intNonnegBool x <;> cases hy : intNonnegBool y
      · rw [hx, hy] at h
        have hnpx : intNonposBool x = true := by
          cases x with | ofNat _ => cases hx | negSucc _ => rfl
        have hnpy : intNonposBool y = true := by
          cases y with | ofNat _ => cases hy | negSucc _ => rfl
        rw [hnpx, hnpy] at h
        change (Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 && Coxeter600CellHopfEpiJEPA.Poly.intCmp y 0) = true at h
        cases hc1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 with
        | false => rw [hc1] at h; cases h
        | true =>
          rw [hc1] at h
          rw [Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp hc1, Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h]
          exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0, Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0⟩
      · rw [hx, hy] at h
        have hnpx : intNonposBool x = true := by
          cases x with | ofNat _ => cases hx | negSucc _ => rfl
        have hpx : intPosBool x = false := by
          cases x with | ofNat _ => cases hx | negSucc _ => rfl
        rw [hnpx] at h
        cases hnpy : intNonposBool y with
        | true =>
          rw [hnpy] at h
          change (Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 && Coxeter600CellHopfEpiJEPA.Poly.intCmp y 0) = true at h
          cases hc1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 with
          | false => rw [hc1] at h; cases h
          | true =>
            rw [hc1] at h
            rw [Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp hc1, Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h]
            exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0, Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0⟩
        | false =>
          rw [hnpy, hpx] at h
          exact Or.inr (Or.inr ⟨hnn_f x hx, hnn_t y hy, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg (hnn_t _ h)⟩)
      · rw [hx, hy] at h
        have hnpy : intNonposBool y = true := by
          cases y with | ofNat _ => cases hy | negSucc _ => rfl
        rw [hnpy] at h
        cases hnpx : intNonposBool x with
        | true =>
          rw [hnpx] at h
          change (Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 && Coxeter600CellHopfEpiJEPA.Poly.intCmp y 0) = true at h
          cases hc1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp x 0 with
          | false => rw [hc1] at h; cases h
          | true =>
            rw [hc1] at h
            rw [Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp hc1, Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h]
            exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0, Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0⟩
        | false =>
          have hpx : intPosBool x = true := by
            cases x with
            | ofNat m => cases m with | zero => cases hnpx | succ _ => rfl
            | negSucc _ => cases hx
          rw [hnpx, hpx] at h
          exact Or.inr (Or.inl ⟨hnn_t x hx, hnn_f y hy, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg (hnn_t _ h)⟩)
      · exact Or.inl ⟨hnn_t x hx, hnn_t y hy⟩
    exact hxy (2 * u.a + u.b) u.b hnn
  · intro hff
    have hnn_f : ∀ k : Int, intNonnegBool k = false → k ≤ 0 := by
      intro k hk; cases k with
      | ofNat _ => cases hk
      | negSucc m =>
        apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := m + 1)
        rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_zero_add]; rfl
    have hnn_t : ∀ k : Int, intNonnegBool k = true → 0 ≤ k := by
      intro k hk; cases k with
      | ofNat m => exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := m) (Coxeter600CellHopfEpiJEPA.Poly.int_sub_zero _)
      | negSucc _ => cases hk
    have hneg_ge : ∀ k : Int, k ≤ 0 → 0 ≤ -k := by
      intro k hk; have t := Coxeter600CellHopfEpiJEPA.Poly.int_neg_le_neg hk; rw [Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero] at t; exact t
    have hneg_le : ∀ k : Int, 0 ≤ k → -k ≤ 0 := by
      intro k hk; have t := Coxeter600CellHopfEpiJEPA.Poly.int_neg_le_neg hk; rw [Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero] at t; exact t
    have hxy : ∀ x y : Int, ZPhi.nonnegXY x y = false → Coxeter600CellHopfEpiJEPA.Poly.NonnegSqrt5 (-x) (-y) := by
      intro x y h
      unfold ZPhi.nonnegXY at h
      cases hx : intNonnegBool x <;> cases hy : intNonnegBool y
      · exact Or.inl ⟨hneg_ge x (hnn_f x hx), hneg_ge y (hnn_f y hy)⟩
      · rw [hx, hy] at h
        have hnpx : intNonposBool x = true := by
          cases x with | ofNat _ => cases hx | negSucc _ => rfl
        have hpx : intPosBool x = false := by
          cases x with | ofNat _ => cases hx | negSucc _ => rfl
        rw [hnpx] at h
        cases hnpy : intNonposBool y with
        | true =>
          have hy0 : y = 0 := by
            cases y with
            | ofNat m => cases m with | zero => rfl | succ _ => cases hnpy
            | negSucc _ => cases hy
          rw [hy0, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero]
          exact Or.inl ⟨hneg_ge x (hnn_f x hx), Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0⟩
        | false =>
          rw [hnpy, hpx] at h
          have hlt := hnn_f _ h
          have hsq : 5 * (y * y) ≤ x * x := by
            apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg
            have h1 := hneg_ge _ hlt
            have h2 : -(5 * (y * y) - x * x) = x * x - 5 * (y * y) := by
              let env : Nat → Int := fun | 0 => x | _ => y
              exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
                (pn (ps (pm (pl 5) (pm (pv 1) (pv 1))) (pm (pv 0) (pv 0))))
                (ps (pm (pv 0) (pv 0)) (pm (pl 5) (pm (pv 1) (pv 1)))) rfl
            rw [h2] at h1; exact h1
          refine Or.inr (Or.inl ⟨hneg_ge x (hnn_f x hx), hneg_le y (hnn_t y hy), ?_⟩)
          rw [Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq, Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq]; exact hsq
      · rw [hx, hy] at h
        have hnpy : intNonposBool y = true := by
          cases y with | ofNat _ => cases hy | negSucc _ => rfl
        rw [hnpy] at h
        cases hnpx : intNonposBool x with
        | true =>
          have hx0 : x = 0 := by
            cases x with
            | ofNat m => cases m with | zero => rfl | succ _ => cases hnpx
            | negSucc _ => cases hx
          rw [hx0, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero]
          exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0, hneg_ge y (hnn_f y hy)⟩
        | false =>
          have hpx : intPosBool x = true := by
            cases x with
            | ofNat m => cases m with | zero => cases hnpx | succ _ => rfl
            | negSucc _ => cases hx
          rw [hnpx, hpx] at h
          have hlt := hnn_f _ h
          have hsq : x * x ≤ 5 * (y * y) := by
            apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg
            have h1 := hneg_ge _ hlt
            have h2 : -(x * x - 5 * (y * y)) = 5 * (y * y) - x * x := by
              let env : Nat → Int := fun | 0 => x | _ => y
              exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
                (pn (ps (pm (pv 0) (pv 0)) (pm (pl 5) (pm (pv 1) (pv 1)))))
                (ps (pm (pl 5) (pm (pv 1) (pv 1))) (pm (pv 0) (pv 0))) rfl
            rw [h2] at h1; exact h1
          refine Or.inr (Or.inr ⟨hneg_le x (hnn_t x hx), hneg_ge y (hnn_f y hy), ?_⟩)
          rw [Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq, Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq]; exact hsq
      · rw [hx, hy] at h; cases h
    have hnegx : -(2 * u.a + u.b) = 2 * (-u.a) + (-u.b) := by
      let env : Nat → Int := fun | 0 => u.a | _ => u.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pn (pa (pm (pl 2) (pv 0)) (pv 1)))
                                  (pa (pm (pl 2) (pn (pv 0))) (pn (pv 1))) rfl
    unfold ZPhiNonneg
    change Coxeter600CellHopfEpiJEPA.Poly.NonnegSqrt5 (2 * (-u.a) + (-u.b)) (-u.b)
    rw [← hnegx]
    exact hxy (2 * u.a + u.b) u.b hff
  · constructor
    · intro hb
      unfold ZPhi.beq at hb
      cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a v.a with
      | false => rw [h1] at hb; cases hb
      | true =>
        rw [h1] at hb
        cases u with | mk ua ub =>
        cases v with | mk va vb =>
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp hb)
    · intro heq
      rw [heq]; unfold ZPhi.beq
      have hrefl : ∀ k : Int, Coxeter600CellHopfEpiJEPA.Poly.intCmp k k = true := by
        intro k
        have hnr : ∀ n : Nat, Coxeter600CellHopfEpiJEPA.Poly.natCmp n n = Ordering.eq := by
          intro n; induction n with | zero => rfl | succ j ih => exact ih
        cases k with
        | ofNat m =>
          change (match Coxeter600CellHopfEpiJEPA.Poly.natCmp m m with | .eq => true | .lt => false | .gt => false) = true
          rw [hnr m]
        | negSucc m =>
          change (match Coxeter600CellHopfEpiJEPA.Poly.natCmp m m with | .eq => true | .lt => false | .gt => false) = true
          rw [hnr m]
      rw [hrefl v.a, hrefl v.b]; rfl

-- Commutative Ring Instance Record for ZPhi (instantiated from Theorem 1; zero axioms!)
def zphiCRing : Coxeter600CellHopfEpiJEPA.Poly.CRing ZPhi :=
  { zero := ZPhi.zero
    one := ZPhi.one
    add := ZPhi.add
    neg := ZPhi.neg
    sub := ZPhi.sub
    mul := ZPhi.mul
    add_comm := fun x y => by
      cases x; cases y
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_add_comm _ _) (Coxeter600CellHopfEpiJEPA.Poly.int_add_comm _ _)
    add_assoc := fun x y z => by
      cases x; cases y; cases z
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_add_assoc _ _ _) (Coxeter600CellHopfEpiJEPA.Poly.int_add_assoc _ _ _)
    zero_add := fun x => by
      cases x
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_zero_add _) (Coxeter600CellHopfEpiJEPA.Poly.int_zero_add _)
    add_left_neg := fun x => by
      cases x
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_add_left_neg _) (Coxeter600CellHopfEpiJEPA.Poly.int_add_left_neg _)
    sub_eq := fun x y => by
      cases x; cases y
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg _ _) (Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg _ _)
    mul_comm := fun x y => (zphi_ring_laws_and_golden_identity x y ZPhi.zero).2.2.1
    mul_assoc := fun x y z => (zphi_ring_laws_and_golden_identity x y z).2.2.2.1
    one_mul := fun x => by
      cases x with | mk xa xb =>
      let env : Nat → Int := fun | 0 => xa | _ => xb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pl 1) (pv 0)) (pm (pl 0) (pv 1))) (pv 0) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pa (pm (pl 1) (pv 1)) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 1))) (pv 1) rfl)
    mul_add := fun x y z => (zphi_ring_laws_and_golden_identity x y z).2.2.2.2.1 }

-- Theorem 2: Exact 3-strata cardinality (8 + 16 + 96 = 120), NoDup distinctness, antipodal 60 axes, unit norm ||2v||^2 = 4, & exact isV120Vert <-> mem equivalence
theorem v120_cardinality_strata_and_unit_norm :
    v120StratumAxis.length = v120AxisCount ∧
    v120StratumHypercube.length = v120HypercubeCount ∧
    v120StratumGolden.length = v120GoldenCount ∧
    v120AxisCount + v120HypercubeCount + v120GoldenCount = v120TotalCount ∧
    v120Verts.length = v120TotalCount ∧
    v120TotalCount = 2 * v120AntipodalAxes ∧
    listAllDistinctQ4 v120Verts = true ∧
    v120Verts.all (fun v => ZPhi.beq (Q4ZPhi.normSq v) { a := 4, b := 0 }) = true ∧
    v120Verts.all (fun v => isV120Vert v && isV120Vert (Q4ZPhi.neg v)) = true ∧
    (∀ p q : Q4ZPhi, Q4ZPhi.beq p q = true ↔ p = q) ∧
    Coxeter600CellHopfEpiJEPA.Poly.NoDup v120Verts ∧
    (∀ q : Q4ZPhi, isV120Vert q = true ↔ q ∈ v120Verts) ∧
    v120Words.map evalWord = v120Verts := by
  have hbeq : ∀ p q : Q4ZPhi, Q4ZPhi.beq p q = true ↔ p = q := by
    intro p q
    have hzb := fun u v => (zphi_ring_laws_and_golden_identity u v ZPhi.zero).2.2.2.2.2.2.2.2.2.2
    constructor
    · intro h
      unfold Q4ZPhi.beq at h
      cases hw : ZPhi.beq p.w q.w <;> cases hx : ZPhi.beq p.x q.x <;>
        cases hy : ZPhi.beq p.y q.y <;> cases hz : ZPhi.beq p.z q.z
      all_goals (rw [hw, hx, hy, hz] at h; try cases h)
      cases p; cases q
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
        ((hzb _ _).mp hw) ((hzb _ _).mp hx) ((hzb _ _).mp hy) ((hzb _ _).mp hz)
    · intro heq
      rw [heq]; unfold Q4ZPhi.beq
      rw [(hzb q.w q.w).mpr rfl, (hzb q.x q.x).mpr rfl, (hzb q.y q.y).mpr rfl, (hzb q.z q.z).mpr rfl]
      rfl
  have hnd : Coxeter600CellHopfEpiJEPA.Poly.NoDup v120Verts := by
    have haux : ∀ xs : List Q4ZPhi, listAllDistinctQ4 xs = true → Coxeter600CellHopfEpiJEPA.Poly.NoDup xs := by
      intro xs
      induction xs with
      | nil => intro _; exact Coxeter600CellHopfEpiJEPA.Poly.NoDup.nil
      | cons a rest ih =>
        intro h
        unfold listAllDistinctQ4 at h
        cases hc : listContainsQ4 rest a with
        | true => rw [hc] at h; cases h
        | false =>
          rw [hc] at h
          apply Coxeter600CellHopfEpiJEPA.Poly.NoDup.cons _ (ih h)
          intro hm
          have hmem_any : ∀ ys : List Q4ZPhi, a ∈ ys → listContainsQ4 ys a = true := by
            intro ys
            induction ys with
            | nil => intro h0; cases h0
            | cons b bs ihb =>
              intro h0
              change (Q4ZPhi.beq b a || listContainsQ4 bs a) = true
              cases h0 with
              | head => rw [(hbeq a a).mpr rfl]; rfl
              | tail _ hr => rw [ihb hr]; cases Q4ZPhi.beq b a <;> rfl
          rw [hmem_any rest hm] at hc; cases hc
    exact haux v120Verts rfl
  have hall_v : v120Verts.all (fun v => isV120Vert v && isV120Vert (Q4ZPhi.neg v)) = true := rfl
  have hiff : ∀ q : Q4ZPhi, isV120Vert q = true ↔ q ∈ v120Verts := by
    intro q
    constructor
    · intro hq
      have h_zero : ∀ u : ZPhi, isZeroZ u = true → u = ZPhi.zero := by
        intro u h; unfold isZeroZ at h
        cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 0 <;> cases h2 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0
        all_goals (rw [h1, h2] at h; try cases h)
        cases u; exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2)
      have h_pm2 : ∀ u : ZPhi, isPm2 u = true → u = { a := 2, b := 0 } ∨ u = { a := -2, b := 0 } := by
        intro u h; unfold isPm2 at h
        cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 2 <;> cases h2 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-2) <;> cases h3 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0
        all_goals (rw [h1, h2, h3] at h; try cases h)
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
      have h_pm1 : ∀ u : ZPhi, isPm1 u = true → u = { a := -1, b := 0 } ∨ u = { a := 1, b := 0 } := by
        intro u h; unfold isPm1 at h
        cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 1 <;> cases h2 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-1) <;> cases h3 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 0
        all_goals (rw [h1, h2, h3] at h; try cases h)
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
      have h_pmPhi : ∀ u : ZPhi, isPmPhi u = true → u = { a := 0, b := -1 } ∨ u = { a := 0, b := 1 } := by
        intro u h; unfold isPmPhi at h
        cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 0 <;> cases h2 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 1 <;> cases h3 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b (-1)
        all_goals (rw [h1, h2, h3] at h; try cases h)
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
      have h_pmPhiInv : ∀ u : ZPhi, isPmPhiInv u = true → u = { a := 1, b := -1 } ∨ u = { a := -1, b := 1 } := by
        intro u h; unfold isPmPhiInv at h
        cases h1 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a (-1) <;> cases h2 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b 1 <;>
          cases h3 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.a 1 <;> cases h4 : Coxeter600CellHopfEpiJEPA.Poly.intCmp u.b (-1)
        all_goals (rw [h1, h2, h3, h4] at h; try cases h)
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h4))
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h4))
        · cases u; exact Or.inl (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h3) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h4))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
        · cases u; exact Or.inr (Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h1) (Coxeter600CellHopfEpiJEPA.Poly.int_eq_of_intCmp h2))
      have h_or : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by
        intro a b h; cases a with | true => exact Or.inl rfl | false => exact Or.inr h
      have h_and : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by
        intro a b h; cases a with | true => exact ⟨rfl, h⟩ | false => cases h
      cases q with | mk qw qx qy qz =>
      change (((isPm2 qw && isZeroZ qx && isZeroZ qy && isZeroZ qz ||
                isZeroZ qw && isPm2 qx && isZeroZ qy && isZeroZ qz ||
                isZeroZ qw && isZeroZ qx && isPm2 qy && isZeroZ qz ||
                isZeroZ qw && isZeroZ qx && isZeroZ qy && isPm2 qz) ||
               (isPm1 qw && isPm1 qx && isPm1 qy && isPm1 qz)) ||
              isGoldenEvenTuple qw qx qy qz) = true at hq
      rcases h_or _ _ hq with hax_cube | hgold
      · rcases h_or _ _ hax_cube with hax | hcube
        · apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left; apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left
          rcases h_or _ _ hax with h012 | h3
          · rcases h_or _ _ h012 with h01 | h2
            · rcases h_or _ _ h01 with h0 | h1
              · rcases h_and _ _ h0 with ⟨h0a, hz⟩; rcases h_and _ _ h0a with ⟨h0b, hy⟩; rcases h_and _ _ h0b with ⟨hw, hx⟩
                rw [h_zero _ hx, h_zero _ hy, h_zero _ hz]
                rcases h_pm2 _ hw with rfl | rfl <;> (unfold v120StratumAxis; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
              · rcases h_and _ _ h1 with ⟨h1a, hz⟩; rcases h_and _ _ h1a with ⟨h1b, hy⟩; rcases h_and _ _ h1b with ⟨hw, hx⟩
                rw [h_zero _ hw, h_zero _ hy, h_zero _ hz]
                rcases h_pm2 _ hx with rfl | rfl <;> (unfold v120StratumAxis; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
            · rcases h_and _ _ h2 with ⟨h2a, hz⟩; rcases h_and _ _ h2a with ⟨h2b, hy⟩; rcases h_and _ _ h2b with ⟨hw, hx⟩
              rw [h_zero _ hw, h_zero _ hx, h_zero _ hz]
              rcases h_pm2 _ hy with rfl | rfl <;> (unfold v120StratumAxis; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
          · rcases h_and _ _ h3 with ⟨h3a, hz⟩; rcases h_and _ _ h3a with ⟨h3b, hy⟩; rcases h_and _ _ h3b with ⟨hw, hx⟩
            rw [h_zero _ hw, h_zero _ hx, h_zero _ hy]
            rcases h_pm2 _ hz with rfl | rfl <;> (unfold v120StratumAxis; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
        · apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left; apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right
          rcases h_and _ _ hcube with ⟨h1, hz⟩; rcases h_and _ _ h1 with ⟨h2, hy⟩; rcases h_and _ _ h2 with ⟨hw, hx⟩
          rcases h_pm1 _ hw with rfl | rfl <;> rcases h_pm1 _ hx with rfl | rfl <;>
            rcases h_pm1 _ hy with rfl | rfl <;> rcases h_pm1 _ hz with rfl | rfl <;>
            (unfold v120StratumHypercube signs2; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
      · apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right
        unfold isGoldenEvenTuple at hgold
        have hgold_case : ∀ (pid : Nat) (a b c d : ZPhi), pid < 12 →
            isPmPhi a = true → isPm1 b = true → isPmPhiInv c = true → isZeroZ d = true →
            evenPermApply pid a b c d ∈ v120StratumGolden := by
          intro pid a b c d hp ha hb hc hd
          rw [h_zero _ hd]
          have hsub : ∀ p : Nat, p < 12 → ∀ x : Q4ZPhi, x ∈ v120GoldenPerm p → x ∈ v120StratumGolden := by
            intro p hp' x hx'
            unfold v120StratumGolden
            match p with
            | 0 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))
            | 1 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx'))))
            | 2 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))))
            | 3 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))
            | 4 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx'))))
            | 5 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))))
            | 6 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx'))
            | 7 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))
            | 8 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx'))))
            | 9 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')
            | 10 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx'))
            | 11 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ hx')))
            | _ + 12 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 12 _) hp')
          apply hsub pid hp
          rcases h_pmPhi _ ha with rfl | rfl <;> rcases h_pm1 _ hb with rfl | rfl <;> rcases h_pmPhiInv _ hc with rfl | rfl <;>
            (unfold v120GoldenPerm signs2; repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
        rcases h_or _ _ hgold with h0_10 | h11
        · rcases h_or _ _ h0_10 with h0_9 | h10
          · rcases h_or _ _ h0_9 with h0_8 | h9
            · rcases h_or _ _ h0_8 with h0_7 | h8
              · rcases h_or _ _ h0_7 with h0_6 | h7
                · rcases h_or _ _ h0_6 with h0_5 | h6
                  · rcases h_or _ _ h0_5 with h0_4 | h5
                    · rcases h_or _ _ h0_4 with h0_3 | h4
                      · rcases h_or _ _ h0_3 with h0_2 | h3
                        · rcases h_or _ _ h0_2 with h0_1 | h2
                          · rcases h_or _ _ h0_1 with h0 | h1
                            · rcases h_and _ _ h0 with ⟨t1, hd⟩; rcases h_and _ _ t1 with ⟨t2, hc⟩; rcases h_and _ _ t2 with ⟨ha, hb⟩
                              exact hgold_case 0 qw qx qy qz (Nat.le_add_right 1 11) ha hb hc hd
                            · rcases h_and _ _ h1 with ⟨t1, hb⟩; rcases h_and _ _ t1 with ⟨t2, hd⟩; rcases h_and _ _ t2 with ⟨ha, hc⟩
                              exact hgold_case 1 qw qz qx qy (Nat.le_add_right 2 10) ha hb hc hd
                          · rcases h_and _ _ h2 with ⟨t1, hc⟩; rcases h_and _ _ t1 with ⟨t2, hb⟩; rcases h_and _ _ t2 with ⟨ha, hd⟩
                            exact hgold_case 2 qw qy qz qx (Nat.le_add_right 3 9) ha hb hc hd
                        · rcases h_and _ _ h3 with ⟨t1, hc⟩; rcases h_and _ _ t1 with ⟨t2, hd⟩; rcases h_and _ _ t2 with ⟨hb, ha⟩
                          exact hgold_case 3 qx qw qz qy (Nat.le_add_right 4 8) ha hb hc hd
                      · rcases h_and _ _ h4 with ⟨t1, hd⟩; rcases h_and _ _ t1 with ⟨t2, hb⟩; rcases h_and _ _ t2 with ⟨hc, ha⟩
                        exact hgold_case 6 qx qy qw qz (Nat.le_add_right 7 5) ha hb hc hd
                    · rcases h_and _ _ h5 with ⟨t1, hb⟩; rcases h_and _ _ t1 with ⟨t2, hc⟩; rcases h_and _ _ t2 with ⟨hd, ha⟩
                      exact hgold_case 9 qx qz qy qw (Nat.le_add_right 10 2) ha hb hc hd
                  · rcases h_and _ _ h6 with ⟨t1, hd⟩; rcases h_and _ _ t1 with ⟨t2, ha⟩; rcases h_and _ _ t2 with ⟨hb, hc⟩
                    exact hgold_case 4 qy qw qx qz (Nat.le_add_right 5 7) ha hb hc hd
                · rcases h_and _ _ h7 with ⟨t1, hc⟩; rcases h_and _ _ t1 with ⟨t2, ha⟩; rcases h_and _ _ t2 with ⟨hd, hb⟩
                  exact hgold_case 10 qy qx qz qw (Nat.le_add_right 11 1) ha hb hc hd
              · rcases h_and _ _ h8 with ⟨t1, hb⟩; rcases h_and _ _ t1 with ⟨t2, ha⟩; rcases h_and _ _ t2 with ⟨hc, hd⟩
                exact hgold_case 8 qy qz qw qx (Nat.le_add_right 9 3) ha hb hc hd
            · rcases h_and _ _ h9 with ⟨t1, ha⟩; rcases h_and _ _ t1 with ⟨t2, hd⟩; rcases h_and _ _ t2 with ⟨hc, hb⟩
              exact hgold_case 7 qz qx qw qy (Nat.le_add_right 8 4) ha hb hc hd
          · rcases h_and _ _ h10 with ⟨t1, ha⟩; rcases h_and _ _ t1 with ⟨t2, hc⟩; rcases h_and _ _ t2 with ⟨hb, hd⟩
            exact hgold_case 5 qz qw qy qx (Nat.le_add_right 6 6) ha hb hc hd
        · rcases h_and _ _ h11 with ⟨t1, ha⟩; rcases h_and _ _ t1 with ⟨t2, hb⟩; rcases h_and _ _ t2 with ⟨hd, hc⟩
          exact hgold_case 11 qz qy qx qw (Nat.le_refl 12) ha hb hc hd
    · intro hm
      have hv := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hall_v q hm
      cases h1 : isV120Vert q with
      | true => rfl
      | false => rw [h1] at hv; cases hv
  have hwords_eq : v120Words.map evalWord = v120Verts := by
    have h1 : v120WordsAxis.map evalWord = v120StratumAxis := rfl
    have h2 : v120WordsCube.map evalWord = v120StratumHypercube := rfl
    have h3 : v120WordsGoldenA.map evalWord = v120GoldenA := rfl
    have h4 : v120WordsGoldenB.map evalWord = v120GoldenB := rfl
    have h5 : v120WordsGoldenC.map evalWord = v120GoldenC := rfl
    have h6 : v120WordsGoldenD.map evalWord = v120GoldenD := rfl
    unfold v120Words v120Verts v120StratumGolden
    rw [Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append,
        Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append,
        h1, h2, h3, h4, h5, h6]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hall_v, hbeq, hnd, hiff, hwords_eq⟩

-- Theorem 3: Binary icosahedral group 2I norm multiplicativity (Euler 4-square), generator closure, FULL 14,400-pair closure, conjugation/inverse, & left-2I dot isometry
theorem v120_binary_icosahedral_2I_closure_and_generators (p q : Q4Int) :
    Q4Int.normSq (Q4Int.qmul p q) = Q4Int.normSq p * Q4Int.normSq q ∧
    gen2IList.all isV120Vert = true ∧
    v120Verts.all (fun v =>
      gen2IList.all (fun g =>
        Q4ZPhi.isEven (Q4ZPhi.qmul g v) && isV120Vert (Q4ZPhi.qmulHalf g v) &&
        Q4ZPhi.isEven (Q4ZPhi.qmul v g) && isV120Vert (Q4ZPhi.qmulHalf v g))) = true ∧
    (∀ u v : Q4ZPhi, u ∈ v120Verts → v ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul u v) = true ∧ Q4ZPhi.qmulHalf u v ∈ v120Verts) ∧
    (∀ u : Q4ZPhi, u ∈ v120Verts →
      Q4ZPhi.conj u ∈ v120Verts ∧
      Q4ZPhi.qmulHalf (Q4ZPhi.conj u) u = v0Cell ∧
      Q4ZPhi.qmulHalf u (Q4ZPhi.conj u) = v0Cell) ∧
    (∀ g a b : Q4ZPhi, Q4ZPhi.normSq g = { a := 4, b := 0 } →
      Q4ZPhi.isEven (Q4ZPhi.qmul g a) = true → Q4ZPhi.isEven (Q4ZPhi.qmul g b) = true →
      Q4ZPhi.dot (Q4ZPhi.qmulHalf g a) (Q4ZPhi.qmulHalf g b) = Q4ZPhi.dot a b) := by
  have hgen_all : v120Verts.all (fun v =>
      gen2IList.all (fun g =>
        Q4ZPhi.isEven (Q4ZPhi.qmul g v) && isV120Vert (Q4ZPhi.qmulHalf g v) &&
        Q4ZPhi.isEven (Q4ZPhi.qmul v g) && isV120Vert (Q4ZPhi.qmulHalf v g))) = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube
      v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl
  rcases v120_cardinality_strata_and_unit_norm with ⟨_, _, _, _, _, _, _, hnorm_all, _, _, _, hiff, hwords_eq⟩
  have hzb := fun a b => (zphi_ring_laws_and_golden_identity a b ZPhi.zero).2.2.2.2.2.2.2.2.2.2
  have hscale2_div2 : ∀ r : Q4ZPhi, Q4ZPhi.isEven r = true →
      Q4ZPhi.scaleInt 2 { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z } = r := by
    intro r hr
    have hze : ∀ z : ZPhi, ZPhi.isEven z = true → ZPhi.scale 2 (ZPhi.div2 z) = z := by
      intro z hz
      unfold ZPhi.isEven at hz
      cases ha : intIsEven z.a with
      | false => rw [ha] at hz; cases hz
      | true =>
        rw [ha] at hz
        cases z with | mk za zb =>
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even za ha)
          (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even zb hz)
    unfold Q4ZPhi.isEven at hr
    cases hw : ZPhi.isEven r.w <;> cases hx : ZPhi.isEven r.x <;>
      cases hy : ZPhi.isEven r.y <;> cases hz : ZPhi.isEven r.z
    all_goals (rw [hw, hx, hy, hz] at hr; try cases hr)
    cases r with | mk rw0 rx0 ry0 rz0 =>
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hze rw0 hw) (hze rx0 hx) (hze ry0 hy) (hze rz0 hz)
  have hcancel2_z : ∀ u v : ZPhi, ZPhi.scale 2 u = ZPhi.scale 2 v → u = v := by
    intro u v h
    cases u; cases v
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl) (congrArg ZPhi.a h))
      (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl) (congrArg ZPhi.b h))
  have hcancel2_q : ∀ u v : Q4ZPhi, Q4ZPhi.scaleInt 2 u = Q4ZPhi.scaleInt 2 v → u = v := by
    intro u v h
    cases u; cases v
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (hcancel2_z _ _ (congrArg Q4ZPhi.w h)) (hcancel2_z _ _ (congrArg Q4ZPhi.x h))
      (hcancel2_z _ _ (congrArg Q4ZPhi.y h)) (hcancel2_z _ _ (congrArg Q4ZPhi.z h))
  have hqmul_scale_left : ∀ (k : Int) (a b : Q4ZPhi),
      Q4ZPhi.qmul (Q4ZPhi.scaleInt k a) b = Q4ZPhi.scaleInt k (Q4ZPhi.qmul a b) := by
    intro k a b
    have hsm : ∀ (u v : ZPhi), ZPhi.mul (ZPhi.scale k u) v = ZPhi.scale k (ZPhi.mul u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pm (pv 0) (pv 1)) (pv 3)) (pm (pm (pv 0) (pv 2)) (pv 4)))
                               (pm (pv 0) (pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4)))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pa (pm (pm (pv 0) (pv 1)) (pv 4)) (pm (pm (pv 0) (pv 2)) (pv 3))) (pm (pm (pv 0) (pv 2)) (pv 4)))
                               (pm (pv 0) (pa (pa (pm (pv 1) (pv 4)) (pm (pv 2) (pv 3))) (pm (pv 2) (pv 4)))) rfl)
    have hsa : ∀ (u v : ZPhi), ZPhi.add (ZPhi.scale k u) (ZPhi.scale k v) = ZPhi.scale k (ZPhi.add u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 3))) (pm (pv 0) (pa (pv 1) (pv 3))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pv 4))) (pm (pv 0) (pa (pv 2) (pv 4))) rfl)
    have hss : ∀ (u v : ZPhi), ZPhi.sub (ZPhi.scale k u) (ZPhi.scale k v) = ZPhi.scale k (ZPhi.sub u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pv 1)) (pm (pv 0) (pv 3))) (pm (pv 0) (ps (pv 1) (pv 3))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pv 2)) (pm (pv 0) (pv 4))) (pm (pv 0) (ps (pv 2) (pv 4))) rfl)
    unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (by rw [hsm, hsm, hsm, hsm, hss, hss, hss])
      (by rw [hsm, hsm, hsm, hsm, hsa, hsa, hss])
      (by rw [hsm, hsm, hsm, hsm, hss, hsa, hsa])
      (by rw [hsm, hsm, hsm, hsm, hsa, hss, hsa])
  have hqmul_scale_right : ∀ (k : Int) (a b : Q4ZPhi),
      Q4ZPhi.qmul a (Q4ZPhi.scaleInt k b) = Q4ZPhi.scaleInt k (Q4ZPhi.qmul a b) := by
    intro k a b
    have hsm : ∀ (u v : ZPhi), ZPhi.mul u (ZPhi.scale k v) = ZPhi.scale k (ZPhi.mul u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 1) (pm (pv 0) (pv 3))) (pm (pv 2) (pm (pv 0) (pv 4))))
                               (pm (pv 0) (pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4)))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pa (pm (pv 1) (pm (pv 0) (pv 4))) (pm (pv 2) (pm (pv 0) (pv 3)))) (pm (pv 2) (pm (pv 0) (pv 4))))
                               (pm (pv 0) (pa (pa (pm (pv 1) (pv 4)) (pm (pv 2) (pv 3))) (pm (pv 2) (pv 4)))) rfl)
    have hsa : ∀ (u v : ZPhi), ZPhi.add (ZPhi.scale k u) (ZPhi.scale k v) = ZPhi.scale k (ZPhi.add u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 3))) (pm (pv 0) (pa (pv 1) (pv 3))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pv 4))) (pm (pv 0) (pa (pv 2) (pv 4))) rfl)
    have hss : ∀ (u v : ZPhi), ZPhi.sub (ZPhi.scale k u) (ZPhi.scale k v) = ZPhi.scale k (ZPhi.sub u v) := by
      intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
      let env : Nat → Int := fun | 0 => k | 1 => ua | 2 => ub | 3 => va | _ => vb
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pv 1)) (pm (pv 0) (pv 3))) (pm (pv 0) (ps (pv 1) (pv 3))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pv 2)) (pm (pv 0) (pv 4))) (pm (pv 0) (ps (pv 2) (pv 4))) rfl)
    unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (by rw [hsm, hsm, hsm, hsm, hss, hss, hss])
      (by rw [hsm, hsm, hsm, hsm, hsa, hsa, hss])
      (by rw [hsm, hsm, hsm, hsm, hss, hsa, hsa])
      (by rw [hsm, hsm, hsm, hsm, hsa, hss, hsa])
  have hqmul_assoc : ∀ a b c : Q4ZPhi, Q4ZPhi.qmul (Q4ZPhi.qmul a b) c = Q4ZPhi.qmul a (Q4ZPhi.qmul b c) := by
    intro a b c
    let env : Nat → ZPhi := fun
      | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
      | 4 => b.w | 5 => b.x | 6 => b.y | 7 => b.z
      | 8 => c.w | 9 => c.x | 10 => c.y | _ => c.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_assoc zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hstep : ∀ u : Q4ZPhi, u ∈ v120Verts → ∀ k : Nat,
      Q4ZPhi.isEven (Q4ZPhi.qmul u (gen2IAt k)) = true ∧ Q4ZPhi.qmulHalf u (gen2IAt k) ∈ v120Verts := by
    intro u hu k
    have hgu := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hgen_all u hu
    have hk_in : gen2IAt k ∈ gen2IList := by
      cases k with
      | zero => exact List.Mem.head _
      | succ k1 => cases k1 with
        | zero => exact List.Mem.tail _ (List.Mem.head _)
        | succ k2 => cases k2 with
          | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          | succ _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h1 := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hgu (gen2IAt k) hk_in
    cases h_e1 : Q4ZPhi.isEven (Q4ZPhi.qmul (gen2IAt k) u) <;>
      cases h_v1 : isV120Vert (Q4ZPhi.qmulHalf (gen2IAt k) u) <;>
      cases h_e2 : Q4ZPhi.isEven (Q4ZPhi.qmul u (gen2IAt k)) <;>
      cases h_v2 : isV120Vert (Q4ZPhi.qmulHalf u (gen2IAt k))
    all_goals (rw [h_e1, h_v1, h_e2, h_v2] at h1; try cases h1)
    exact ⟨rfl, (hiff _).mp h_v2⟩
  have hword : ∀ (w : List Nat) (u acc : Q4ZPhi),
      u ∈ v120Verts → acc ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul u acc) = true → Q4ZPhi.qmulHalf u acc ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul u (evalWordFrom acc w)) = true ∧
      Q4ZPhi.qmulHalf u (evalWordFrom acc w) ∈ v120Verts := by
    intro w
    induction w with
    | nil => intro u acc _ _ he hm; exact ⟨he, hm⟩
    | cons k rest ih =>
      intro u acc hu hacc he_ua hm_ua
      have hacc_g := hstep acc hacc k
      have hua_g := hstep (Q4ZPhi.qmulHalf u acc) hm_ua k
      have heq_mul : Q4ZPhi.qmul u (Q4ZPhi.qmulHalf acc (gen2IAt k)) =
          Q4ZPhi.qmul (Q4ZPhi.qmulHalf u acc) (gen2IAt k) := by
        apply hcancel2_q
        rw [← hqmul_scale_right 2 u _, ← hqmul_scale_left 2 _ (gen2IAt k)]
        change Q4ZPhi.qmul u (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul acc (gen2IAt k)).w, x := ZPhi.div2 (Q4ZPhi.qmul acc (gen2IAt k)).x, y := ZPhi.div2 (Q4ZPhi.qmul acc (gen2IAt k)).y, z := ZPhi.div2 (Q4ZPhi.qmul acc (gen2IAt k)).z }) =
               Q4ZPhi.qmul (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul u acc).w, x := ZPhi.div2 (Q4ZPhi.qmul u acc).x, y := ZPhi.div2 (Q4ZPhi.qmul u acc).y, z := ZPhi.div2 (Q4ZPhi.qmul u acc).z }) (gen2IAt k)
        rw [hscale2_div2 _ hacc_g.1, hscale2_div2 _ he_ua]
        exact (hqmul_assoc u acc (gen2IAt k)).symm
      have he_nxt : Q4ZPhi.isEven (Q4ZPhi.qmul u (Q4ZPhi.qmulHalf acc (gen2IAt k))) = true := by
        rw [heq_mul]; exact hua_g.1
      have hm_nxt : Q4ZPhi.qmulHalf u (Q4ZPhi.qmulHalf acc (gen2IAt k)) ∈ v120Verts := by
        change (let r := Q4ZPhi.qmul u (Q4ZPhi.qmulHalf acc (gen2IAt k))
                { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z }) ∈ v120Verts
        rw [heq_mul]; exact hua_g.2
      exact ih u (Q4ZPhi.qmulHalf acc (gen2IAt k)) hu hacc_g.2 he_nxt hm_nxt
  have hfull_closure : ∀ u v : Q4ZPhi, u ∈ v120Verts → v ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul u v) = true ∧ Q4ZPhi.qmulHalf u v ∈ v120Verts := by
    intro u v hu hv
    rw [← hwords_eq] at hv
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hv with ⟨w, _, hweq⟩
    rw [← hweq]
    have hv0_mem : v0Cell ∈ v120Verts := (hiff v0Cell).mp rfl
    have hmul_v0 : Q4ZPhi.qmul u v0Cell = Q4ZPhi.scaleInt 2 u := by
      have hsc2 : ∀ z : ZPhi, ZPhi.add z z = ZPhi.scale 2 z := by
        intro z; cases z with | mk za zb =>
        let e : Nat → Int := fun | 0 => za | _ => zb
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pv 0) (pv 0)) (pm (pl 2) (pv 0)) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pv 1) (pv 1)) (pm (pl 2) (pv 1)) rfl)
      let env : Nat → ZPhi := fun | 0 => u.w | 1 => u.x | 2 => u.y | _ => u.z
      have hw0 : (Q4ZPhi.qmul u v0Cell).w = ZPhi.add u.w u.w :=
        Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
          (Coxeter600CellHopfEpiJEPA.Poly.cqW Coxeter600CellHopfEpiJEPA.Poly.cqP (.lit 2, .lit 0, .lit 0, .lit 0)) (.add (.var 0) (.var 0)) rfl
      have hx0 : (Q4ZPhi.qmul u v0Cell).x = ZPhi.add u.x u.x :=
        Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
          (Coxeter600CellHopfEpiJEPA.Poly.cqX Coxeter600CellHopfEpiJEPA.Poly.cqP (.lit 2, .lit 0, .lit 0, .lit 0)) (.add (.var 1) (.var 1)) rfl
      have hy0 : (Q4ZPhi.qmul u v0Cell).y = ZPhi.add u.y u.y :=
        Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
          (Coxeter600CellHopfEpiJEPA.Poly.cqY Coxeter600CellHopfEpiJEPA.Poly.cqP (.lit 2, .lit 0, .lit 0, .lit 0)) (.add (.var 2) (.var 2)) rfl
      have hz0 : (Q4ZPhi.qmul u v0Cell).z = ZPhi.add u.z u.z :=
        Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
          (Coxeter600CellHopfEpiJEPA.Poly.cqZ Coxeter600CellHopfEpiJEPA.Poly.cqP (.lit 2, .lit 0, .lit 0, .lit 0)) (.add (.var 3) (.var 3)) rfl
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
        (hw0.trans (hsc2 u.w)) (hx0.trans (hsc2 u.x)) (hy0.trans (hsc2 u.y)) (hz0.trans (hsc2 u.z))
    have h2even : ∀ k : Int, intIsEven (2 * k) = true := by
      have hstep2 : ∀ m : Nat, Coxeter600CellHopfEpiJEPA.Poly.natEvenB (m + 2) = Coxeter600CellHopfEpiJEPA.Poly.natEvenB m := by
        intro m; unfold Coxeter600CellHopfEpiJEPA.Poly.natEvenB
        cases h : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair m with
        | mk q b =>
          cases b with
          | true =>
            have h1 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 1) = (q, false) := by unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h]
            have h2 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 2) = (q + 1, true) := by
              change Coxeter600CellHopfEpiJEPA.Poly.natHalfPair ((m + 1) + 1) = (q + 1, true)
              unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h1]
            rw [h2]
          | false =>
            have h1 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 1) = (q + 1, true) := by unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h]
            have h2 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 2) = (q + 1, false) := by
              change Coxeter600CellHopfEpiJEPA.Poly.natHalfPair ((m + 1) + 1) = (q + 1, false)
              unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h1]
            rw [h2]
      intro k
      cases k with
      | ofNat n =>
        change Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * n) = true
        induction n with
        | zero => rfl
        | succ m ih =>
          have h1 : 2 * (m + 1) = 2 * m + 2 := Nat.mul_add 2 m 1
          rw [h1, hstep2]; exact ih
      | negSucc n =>
        change !(Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * (n + 1) - 1)) = true
        have hodd : ∀ m : Nat, Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * m + 1) = false := by
          intro m; induction m with
          | zero => rfl
          | succ j ih =>
            have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by
              rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc]
            rw [h1, hstep2]; exact ih
        have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by
          rw [Nat.mul_add]; rfl
        rw [hsub, hodd n]; rfl
    have he_uv0 : Q4ZPhi.isEven (Q4ZPhi.qmul u v0Cell) = true := by
      rw [hmul_v0]; unfold Q4ZPhi.isEven Q4ZPhi.scaleInt ZPhi.isEven ZPhi.scale
      rw [h2even, h2even, h2even, h2even, h2even, h2even, h2even, h2even]; rfl
    have hm_uv0 : Q4ZPhi.qmulHalf u v0Cell = u := by
      apply hcancel2_q
      change Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul u v0Cell).w, x := ZPhi.div2 (Q4ZPhi.qmul u v0Cell).x, y := ZPhi.div2 (Q4ZPhi.qmul u v0Cell).y, z := ZPhi.div2 (Q4ZPhi.qmul u v0Cell).z } = Q4ZPhi.scaleInt 2 u
      rw [hscale2_div2 _ he_uv0, hmul_v0]
    exact hword w u v0Cell hu hv0_mem he_uv0 (hm_uv0.symm ▸ hu)
  have hconj_v120 : v120Verts.all (fun u => isV120Vert (Q4ZPhi.conj u)) = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube
      v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl
  have hconj : ∀ u : Q4ZPhi, u ∈ v120Verts →
      Q4ZPhi.conj u ∈ v120Verts ∧
      Q4ZPhi.qmulHalf (Q4ZPhi.conj u) u = v0Cell ∧
      Q4ZPhi.qmulHalf u (Q4ZPhi.conj u) = v0Cell := by
    intro u hu
    have hcu : Q4ZPhi.conj u ∈ v120Verts := (hiff _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hconj_v120 u hu)
    have hnu : Q4ZPhi.normSq u = { a := 4, b := 0 } :=
      (hzb _ _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hnorm_all u hu)
    let env : Nat → ZPhi := fun | 0 => u.w | 1 => u.x | 2 => u.y | _ => u.z
    have hcu_u : Q4ZPhi.qmul (Q4ZPhi.conj u) u = { w := Q4ZPhi.normSq u, x := ZPhi.zero, y := ZPhi.zero, z := ZPhi.zero } := by
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqW (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP) Coxeter600CellHopfEpiJEPA.Poly.cqP) (Coxeter600CellHopfEpiJEPA.Poly.cqDot Coxeter600CellHopfEpiJEPA.Poly.cqP Coxeter600CellHopfEpiJEPA.Poly.cqP) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqX (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP) Coxeter600CellHopfEpiJEPA.Poly.cqP) (.lit 0) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqY (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP) Coxeter600CellHopfEpiJEPA.Poly.cqP) (.lit 0) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqZ (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP) Coxeter600CellHopfEpiJEPA.Poly.cqP) (.lit 0) rfl)
    have hu_cu : Q4ZPhi.qmul u (Q4ZPhi.conj u) = { w := Q4ZPhi.normSq u, x := ZPhi.zero, y := ZPhi.zero, z := ZPhi.zero } := by
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqW Coxeter600CellHopfEpiJEPA.Poly.cqP (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP)) (Coxeter600CellHopfEpiJEPA.Poly.cqDot Coxeter600CellHopfEpiJEPA.Poly.cqP Coxeter600CellHopfEpiJEPA.Poly.cqP) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqX Coxeter600CellHopfEpiJEPA.Poly.cqP (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP)) (.lit 0) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqY Coxeter600CellHopfEpiJEPA.Poly.cqP (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP)) (.lit 0) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (Coxeter600CellHopfEpiJEPA.Poly.cqZ Coxeter600CellHopfEpiJEPA.Poly.cqP (Coxeter600CellHopfEpiJEPA.Poly.cqConj Coxeter600CellHopfEpiJEPA.Poly.cqP)) (.lit 0) rfl)
    refine ⟨hcu, ?_, ?_⟩
    · unfold Q4ZPhi.qmulHalf; rw [hcu_u, hnu]; rfl
    · unfold Q4ZPhi.qmulHalf; rw [hu_cu, hnu]; rfl
  have hdot_iso : ∀ g a b : Q4ZPhi, Q4ZPhi.normSq g = { a := 4, b := 0 } →
      Q4ZPhi.isEven (Q4ZPhi.qmul g a) = true → Q4ZPhi.isEven (Q4ZPhi.qmul g b) = true →
      Q4ZPhi.dot (Q4ZPhi.qmulHalf g a) (Q4ZPhi.qmulHalf g b) = Q4ZPhi.dot a b := by
    intro g a b hng hea heb
    have hdot_scale : ∀ u v : Q4ZPhi, Q4ZPhi.dot (Q4ZPhi.scaleInt 2 u) (Q4ZPhi.scaleInt 2 v) =
        ZPhi.scale 4 (Q4ZPhi.dot u v) := by
      intro u v
      have hsm4 : ∀ p1 q1 : ZPhi, ZPhi.mul (ZPhi.scale 2 p1) (ZPhi.scale 2 q1) = ZPhi.scale 4 (ZPhi.mul p1 q1) := by
        intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
        let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pm (pl 2) (pv 0)) (pm (pl 2) (pv 2))) (pm (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))))
                               (pm (pl 4) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pm (pl 2) (pv 0)) (pm (pl 2) (pv 3))) (pm (pm (pl 2) (pv 1)) (pm (pl 2) (pv 2))))
                                   (pm (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))))
                               (pm (pl 4) (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl)
      have hsa4 : ∀ p1 q1 : ZPhi, ZPhi.add (ZPhi.scale 4 p1) (ZPhi.scale 4 q1) = ZPhi.scale 4 (ZPhi.add p1 q1) := by
        intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
        let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 0)) (pm (pl 4) (pv 2))) (pm (pl 4) (pa (pv 0) (pv 2))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 1)) (pm (pl 4) (pv 3))) (pm (pl 4) (pa (pv 1) (pv 3))) rfl)
      unfold Q4ZPhi.dot Q4ZPhi.scaleInt
      rw [hsm4, hsm4, hsm4, hsm4, hsa4, hsa4, hsa4]
    have hadj_gen : ∀ r : Q4ZPhi, Q4ZPhi.dot (Q4ZPhi.qmul g a) r =
        Q4ZPhi.dot a (Q4ZPhi.qmul (Q4ZPhi.conj g) r) := by
      intro r
      let env : Nat → ZPhi := fun
        | 0 => g.w | 1 => g.x | 2 => g.y | 3 => g.z
        | 4 => a.w | 5 => a.x | 6 => a.y | 7 => a.z
        | 8 => r.w | 9 => r.x | 10 => r.y | _ => r.z
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_qmul_adj zphiCRing env
    have hadj : Q4ZPhi.dot (Q4ZPhi.qmul g a) (Q4ZPhi.qmul g b) =
        Q4ZPhi.dot a (Q4ZPhi.qmul (Q4ZPhi.conj g) (Q4ZPhi.qmul g b)) :=
      hadj_gen (Q4ZPhi.qmul g b)
    have hinv : Q4ZPhi.qmul (Q4ZPhi.conj g) (Q4ZPhi.qmul g b) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq g) b := by
      let env : Nat → ZPhi := fun
        | 0 => g.w | 1 => g.x | 2 => g.y | 3 => g.z
        | 4 => b.w | 5 => b.x | 6 => b.y | _ => b.z
      have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_inv_left zphiCRing env
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
    have h4 : ZPhi.scale 4 (Q4ZPhi.dot (Q4ZPhi.qmulHalf g a) (Q4ZPhi.qmulHalf g b)) =
        ZPhi.scale 4 (Q4ZPhi.dot a b) := by
      rw [← hdot_scale]
      change Q4ZPhi.dot (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul g a).w, x := ZPhi.div2 (Q4ZPhi.qmul g a).x, y := ZPhi.div2 (Q4ZPhi.qmul g a).y, z := ZPhi.div2 (Q4ZPhi.qmul g a).z })
                        (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul g b).w, x := ZPhi.div2 (Q4ZPhi.qmul g b).x, y := ZPhi.div2 (Q4ZPhi.qmul g b).y, z := ZPhi.div2 (Q4ZPhi.qmul g b).z }) = _
      rw [hscale2_div2 _ hea, hscale2_div2 _ heb, hadj, hinv, hng]
      have h4m : ∀ u : ZPhi, ZPhi.mul { a := 4, b := 0 } u = ZPhi.scale 4 u := by
        intro u; cases u with | mk ua ub =>
        let e : Nat → Int := fun | 0 => ua | _ => ub
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 0)) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 0)) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pl 4) (pv 1)) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 1)) rfl)
      have hds : ∀ u v : ZPhi, ZPhi.mul u (ZPhi.scale 4 v) = ZPhi.scale 4 (ZPhi.mul u v) := by
        intro u v; cases u with | mk a1 b1 => cases v with | mk a2 b2 =>
        let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pv 0) (pm (pl 4) (pv 2))) (pm (pv 1) (pm (pl 4) (pv 3))))
                               (pm (pl 4) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pv 0) (pm (pl 4) (pv 3))) (pm (pv 1) (pm (pl 4) (pv 2)))) (pm (pv 1) (pm (pl 4) (pv 3))))
                               (pm (pl 4) (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl)
      have hsa4 : ∀ p1 q1 : ZPhi, ZPhi.add (ZPhi.scale 4 p1) (ZPhi.scale 4 q1) = ZPhi.scale 4 (ZPhi.add p1 q1) := by
        intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
        let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 0)) (pm (pl 4) (pv 2))) (pm (pl 4) (pa (pv 0) (pv 2))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 1)) (pm (pl 4) (pv 3))) (pm (pl 4) (pa (pv 1) (pv 3))) rfl)
      unfold Q4ZPhi.dot Q4ZPhi.scaleZPhi
      rw [h4m, h4m, h4m, h4m, hds, hds, hds, hds, hsa4, hsa4, hsa4]
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.a h4))
      (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.b h4))
  refine ⟨?_, rfl, hgen_all, hfull_closure, hconj, hdot_iso⟩
  cases p with | mk pw px py pz =>
  cases q with | mk qw qx qy qz =>
  let env : Nat → Int := fun
    | 0 => pw | 1 => px | 2 => py | 3 => pz
    | 4 => qw | 5 => qx | 6 => qy | _ => qz
  exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e3Lhs e3Rhs rfl

-- Theorem 4: Nearest-neighbor packing inner product = phi/2 (cos 36 deg), exact 12 neighbors for ALL 120 vertices of V120, & cos^2(18 deg) = (2+phi)/4 = (4+2*phi)/8
theorem v120_nearest_neighbor_packing_cos36_and_half_angle_18 :
    isV120Vert v0Cell = true ∧
    v120Verts.all (fun v => Q4ZPhi.beq v v0Cell || ZPhi.leBool (Q4ZPhi.dot v0Cell v) { a := 0, b := 2 }) = true ∧
    Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot v0Cell v) { a := 0, b := 2 }) v120Verts = v120NearestNeighbors ∧
    ZPhi.mul { a := 2, b := 0 } { a := 2, b := 1 } = { a := 4, b := 2 } ∧
    ZPhi.add { a := 2, b := 0 } ZPhi.phi = { a := 2, b := 1 } ∧
    (∀ u : Q4ZPhi, u ∈ v120Verts →
      (∀ v : Q4ZPhi, v ∈ v120Verts → Q4ZPhi.beq v u = true ∨ ZPhi.leBool (Q4ZPhi.dot u v) { a := 0, b := 2 } = true) ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 0, b := 2 }) v120Verts = v120NearestNeighbors) := by
  have hv0_all : v120Verts.all (fun v => Q4ZPhi.beq v v0Cell || ZPhi.leBool (Q4ZPhi.dot v0Cell v) { a := 0, b := 2 }) = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube
      v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl
  have hv0_cnt : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot v0Cell v) { a := 0, b := 2 }) v120Verts = v120NearestNeighbors :=
    Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube
      v120GoldenA v120GoldenB v120GoldenC v120GoldenD _
      (n1 := 0) (n2 := 0) (n3 := 12) (n4 := 0) (n5 := 0) (n6 := 0)
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨rfl, hv0_all, hv0_cnt, rfl, rfl, ?_⟩
  rcases v120_cardinality_strata_and_unit_norm with ⟨_, _, _, _, _, _, _, hnorm_all, _, hqbeq, hnd, _, _⟩
  rcases v120_binary_icosahedral_2I_closure_and_generators { w := 0, x := 0, y := 0, z := 0 } { w := 0, x := 0, y := 0, z := 0 } with
    ⟨_, _, _, hclos, hconj, hiso⟩
  have hzb := fun a b => (zphi_ring_laws_and_golden_identity a b ZPhi.zero).2.2.2.2.2.2.2.2.2.2
  intro u hu
  rcases hconj u hu with ⟨hcu, hcu_l, _⟩
  have hncu : Q4ZPhi.normSq (Q4ZPhi.conj u) = { a := 4, b := 0 } :=
    (hzb _ _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hnorm_all (Q4ZPhi.conj u) hcu)
  have hnu : Q4ZPhi.normSq u = { a := 4, b := 0 } :=
    (hzb _ _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hnorm_all u hu)
  have hdot_shift : ∀ v : Q4ZPhi, v ∈ v120Verts →
      Q4ZPhi.dot u v = Q4ZPhi.dot v0Cell (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v) := by
    intro v hv
    have he1 := (hclos (Q4ZPhi.conj u) u hcu hu).1
    have he2 := (hclos (Q4ZPhi.conj u) v hcu hv).1
    rw [← hiso (Q4ZPhi.conj u) u v hncu he1 he2, hcu_l]
  have hleft_inv : ∀ v : Q4ZPhi, v ∈ v120Verts →
      Q4ZPhi.qmulHalf u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v) = v := by
    intro v hv
    have he1 := (hclos (Q4ZPhi.conj u) v hcu hv).1
    have hm1 := (hclos (Q4ZPhi.conj u) v hcu hv).2
    have he2 := (hclos u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v) hu hm1).1
    have hscale2 : ∀ r : Q4ZPhi, Q4ZPhi.isEven r = true →
        Q4ZPhi.scaleInt 2 { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z } = r := by
      intro r hr
      have hze : ∀ z : ZPhi, ZPhi.isEven z = true → ZPhi.scale 2 (ZPhi.div2 z) = z := by
        intro z hz; unfold ZPhi.isEven at hz
        cases ha : intIsEven z.a with | false => rw [ha] at hz; cases hz | true =>
          rw [ha] at hz; cases z with | mk za zb =>
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even za ha) (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even zb hz)
      unfold Q4ZPhi.isEven at hr
      cases hw : ZPhi.isEven r.w <;> cases hx : ZPhi.isEven r.x <;>
        cases hy : ZPhi.isEven r.y <;> cases hz : ZPhi.isEven r.z
      all_goals (rw [hw, hx, hy, hz] at hr; try cases hr)
      cases r; exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hze _ hw) (hze _ hx) (hze _ hy) (hze _ hz)
    have h4eq : Q4ZPhi.scaleInt 4 (Q4ZPhi.qmulHalf u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v)) = Q4ZPhi.scaleInt 4 v := by
      have hmul_sc : ∀ a b : Q4ZPhi, Q4ZPhi.scaleInt 2 (Q4ZPhi.scaleInt 2 a) = Q4ZPhi.scaleInt 4 a := by
        intro a _; cases a with | mk aw ax ay az =>
        have h22 : ∀ z : ZPhi, ZPhi.scale 2 (ZPhi.scale 2 z) = ZPhi.scale 4 z := by
          intro z; cases z with | mk za zb =>
          let e : Nat → Int := fun | 0 => za | _ => zb
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pl 2) (pm (pl 2) (pv 0))) (pm (pl 4) (pv 0)) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pl 2) (pm (pl 2) (pv 1))) (pm (pl 4) (pv 1)) rfl)
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (h22 aw) (h22 ax) (h22 ay) (h22 az)
      have hqsr : ∀ a b : Q4ZPhi, Q4ZPhi.qmul a (Q4ZPhi.scaleInt 2 b) = Q4ZPhi.scaleInt 2 (Q4ZPhi.qmul a b) := by
        intro a b
        have hsm : ∀ p1 q1 : ZPhi, ZPhi.mul p1 (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.mul p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pv 0) (pm (pl 2) (pv 2))) (pm (pv 1) (pm (pl 2) (pv 3))))
                                 (pm (pl 2) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pv 0) (pm (pl 2) (pv 3))) (pm (pv 1) (pm (pl 2) (pv 2)))) (pm (pv 1) (pm (pl 2) (pv 3))))
                                 (pm (pl 2) (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl)
        have hsa : ∀ p1 q1 : ZPhi, ZPhi.add (ZPhi.scale 2 p1) (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.add p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 2) (pv 0)) (pm (pl 2) (pv 2))) (pm (pl 2) (pa (pv 0) (pv 2))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))) (pm (pl 2) (pa (pv 1) (pv 3))) rfl)
        have hss : ∀ p1 q1 : ZPhi, ZPhi.sub (ZPhi.scale 2 p1) (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.sub p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pm (pl 2) (pv 0)) (pm (pl 2) (pv 2))) (pm (pl 2) (ps (pv 0) (pv 2))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))) (pm (pl 2) (ps (pv 1) (pv 3))) rfl)
        unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
          (by rw [hsm, hsm, hsm, hsm, hss, hss, hss]) (by rw [hsm, hsm, hsm, hsm, hsa, hsa, hss])
          (by rw [hsm, hsm, hsm, hsm, hss, hsa, hsa]) (by rw [hsm, hsm, hsm, hsm, hsa, hss, hsa])
      rw [← hmul_sc _ v]
      change Q4ZPhi.scaleInt 2 (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v)).w, x := ZPhi.div2 (Q4ZPhi.qmul u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v)).x, y := ZPhi.div2 (Q4ZPhi.qmul u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v)).y, z := ZPhi.div2 (Q4ZPhi.qmul u (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v)).z }) = _
      rw [hscale2 _ he2, ← hqsr]
      change Q4ZPhi.qmul u (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) v).w, x := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) v).x, y := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) v).y, z := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) v).z }) = _
      rw [hscale2 _ he1]
      have hcl : Q4ZPhi.qmul u (Q4ZPhi.qmul (Q4ZPhi.conj u) v) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq u) v := by
        let env : Nat → ZPhi := fun
          | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
          | 4 => v.w | 5 => v.x | 6 => v.y | _ => v.z
        have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_left zphiCRing env
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hcl, hnu]
      have h4m : ∀ z : ZPhi, ZPhi.mul { a := 4, b := 0 } z = ZPhi.scale 4 z := by
        intro z; cases z with | mk za zb =>
        let e : Nat → Int := fun | 0 => za | _ => zb
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 0)) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 0)) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pl 4) (pv 1)) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 1)) rfl)
      unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (h4m _) (h4m _) (h4m _) (h4m _)
    have hc4 : ∀ p1 q1 : ZPhi, ZPhi.scale 4 p1 = ZPhi.scale 4 q1 → p1 = q1 := by
      intro p1 q1 h; cases p1; cases q1
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.a h))
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.b h))
    cases v; exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (hc4 _ _ (congrArg Q4ZPhi.w h4eq)) (hc4 _ _ (congrArg Q4ZPhi.x h4eq))
      (hc4 _ _ (congrArg Q4ZPhi.y h4eq)) (hc4 _ _ (congrArg Q4ZPhi.z h4eq))
  have hright_inv : ∀ w : Q4ZPhi, w ∈ v120Verts →
      Q4ZPhi.qmulHalf (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w) = w := by
    intro w hw
    have he1 := (hclos u w hu hw).1
    have hm1 := (hclos u w hu hw).2
    have he2 := (hclos (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w) hcu hm1).1
    have hscale2 : ∀ r : Q4ZPhi, Q4ZPhi.isEven r = true →
        Q4ZPhi.scaleInt 2 { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z } = r := by
      intro r hr
      have hze : ∀ z : ZPhi, ZPhi.isEven z = true → ZPhi.scale 2 (ZPhi.div2 z) = z := by
        intro z hz; unfold ZPhi.isEven at hz
        cases ha : intIsEven z.a with | false => rw [ha] at hz; cases hz | true =>
          rw [ha] at hz; cases z with | mk za zb =>
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even za ha) (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even zb hz)
      unfold Q4ZPhi.isEven at hr
      cases hw0 : ZPhi.isEven r.w <;> cases hx : ZPhi.isEven r.x <;>
        cases hy : ZPhi.isEven r.y <;> cases hz : ZPhi.isEven r.z
      all_goals (rw [hw0, hx, hy, hz] at hr; try cases hr)
      cases r; exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hze _ hw0) (hze _ hx) (hze _ hy) (hze _ hz)
    have h4eq : Q4ZPhi.scaleInt 4 (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w)) = Q4ZPhi.scaleInt 4 w := by
      have hmul_sc : ∀ a : Q4ZPhi, Q4ZPhi.scaleInt 2 (Q4ZPhi.scaleInt 2 a) = Q4ZPhi.scaleInt 4 a := by
        intro a; cases a with | mk aw ax ay az =>
        have h22 : ∀ z : ZPhi, ZPhi.scale 2 (ZPhi.scale 2 z) = ZPhi.scale 4 z := by
          intro z; cases z with | mk za zb =>
          let e : Nat → Int := fun | 0 => za | _ => zb
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pl 2) (pm (pl 2) (pv 0))) (pm (pl 4) (pv 0)) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pl 2) (pm (pl 2) (pv 1))) (pm (pl 4) (pv 1)) rfl)
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (h22 aw) (h22 ax) (h22 ay) (h22 az)
      have hqsr : ∀ a b : Q4ZPhi, Q4ZPhi.qmul a (Q4ZPhi.scaleInt 2 b) = Q4ZPhi.scaleInt 2 (Q4ZPhi.qmul a b) := by
        intro a b
        have hsm : ∀ p1 q1 : ZPhi, ZPhi.mul p1 (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.mul p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pv 0) (pm (pl 2) (pv 2))) (pm (pv 1) (pm (pl 2) (pv 3))))
                                 (pm (pl 2) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pv 0) (pm (pl 2) (pv 3))) (pm (pv 1) (pm (pl 2) (pv 2)))) (pm (pv 1) (pm (pl 2) (pv 3))))
                                 (pm (pl 2) (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl)
        have hsa : ∀ p1 q1 : ZPhi, ZPhi.add (ZPhi.scale 2 p1) (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.add p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 2) (pv 0)) (pm (pl 2) (pv 2))) (pm (pl 2) (pa (pv 0) (pv 2))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))) (pm (pl 2) (pa (pv 1) (pv 3))) rfl)
        have hss : ∀ p1 q1 : ZPhi, ZPhi.sub (ZPhi.scale 2 p1) (ZPhi.scale 2 q1) = ZPhi.scale 2 (ZPhi.sub p1 q1) := by
          intro p1 q1; cases p1 with | mk a1 b1 => cases q1 with | mk a2 b2 =>
          let e : Nat → Int := fun | 0 => a1 | 1 => b1 | 2 => a2 | _ => b2
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pm (pl 2) (pv 0)) (pm (pl 2) (pv 2))) (pm (pl 2) (ps (pv 0) (pv 2))) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pm (pl 2) (pv 1)) (pm (pl 2) (pv 3))) (pm (pl 2) (ps (pv 1) (pv 3))) rfl)
        unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
          (by rw [hsm, hsm, hsm, hsm, hss, hss, hss]) (by rw [hsm, hsm, hsm, hsm, hsa, hsa, hss])
          (by rw [hsm, hsm, hsm, hsm, hss, hsa, hsa]) (by rw [hsm, hsm, hsm, hsm, hsa, hss, hsa])
      rw [← hmul_sc]
      change Q4ZPhi.scaleInt 2 (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w)).w, x := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w)).x, y := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w)).y, z := ZPhi.div2 (Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.qmulHalf u w)).z }) = _
      rw [hscale2 _ he2, ← hqsr]
      change Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.scaleInt 2 { w := ZPhi.div2 (Q4ZPhi.qmul u w).w, x := ZPhi.div2 (Q4ZPhi.qmul u w).x, y := ZPhi.div2 (Q4ZPhi.qmul u w).y, z := ZPhi.div2 (Q4ZPhi.qmul u w).z }) = _
      rw [hscale2 _ he1]
      have hinv : Q4ZPhi.qmul (Q4ZPhi.conj u) (Q4ZPhi.qmul u w) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq u) w := by
        let env : Nat → ZPhi := fun
          | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
          | 4 => w.w | 5 => w.x | 6 => w.y | _ => w.z
        have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_inv_left zphiCRing env
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [hinv, hnu]
      have h4m : ∀ z : ZPhi, ZPhi.mul { a := 4, b := 0 } z = ZPhi.scale 4 z := by
        intro z; cases z with | mk za zb =>
        let e : Nat → Int := fun | 0 => za | _ => zb
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pl 4) (pv 0)) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 0)) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pl 4) (pv 1)) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 1))) (pm (pl 4) (pv 1)) rfl)
      unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (h4m _) (h4m _) (h4m _) (h4m _)
    have hc4 : ∀ p1 q1 : ZPhi, ZPhi.scale 4 p1 = ZPhi.scale 4 q1 → p1 = q1 := by
      intro p1 q1 h; cases p1; cases q1
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.a h))
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) (congrArg ZPhi.b h))
    cases w; exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (hc4 _ _ (congrArg Q4ZPhi.w h4eq)) (hc4 _ _ (congrArg Q4ZPhi.x h4eq))
      (hc4 _ _ (congrArg Q4ZPhi.y h4eq)) (hc4 _ _ (congrArg Q4ZPhi.z h4eq))
  constructor
  · intro v hv
    have hm' := (hclos (Q4ZPhi.conj u) v hcu hv).2
    have h1 := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hv0_all (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v) hm'
    cases h_eq : Q4ZPhi.beq (Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v) v0Cell with
    | true =>
      have hv0eq : Q4ZPhi.qmulHalf (Q4ZPhi.conj u) v = v0Cell := (hqbeq _ _).mp h_eq
      have hvu : v = u := by
        rw [← hleft_inv v hv, hv0eq]
        have hmul_v0 : Q4ZPhi.qmulHalf u v0Cell = u := by
          rw [← hcu_l]
          exact hleft_inv u hu
        exact hmul_v0
      exact Or.inl ((hqbeq _ _).mpr hvu)
    | false =>
      rw [h_eq] at h1
      rw [hdot_shift v hv]
      exact Or.inr h1
  · have hmap_nd : Coxeter600CellHopfEpiJEPA.Poly.NoDup (v120Verts.map (fun w => Q4ZPhi.qmulHalf u w)) := by
      apply Coxeter600CellHopfEpiJEPA.Poly.noDup_map_inj_on (fun w => Q4ZPhi.qmulHalf u w) _ hnd
      intro x y hx hy hxy
      rw [← hright_inv x hx, ← hright_inv y hy, hxy]
    have hmap_iff : ∀ a : Q4ZPhi, a ∈ v120Verts.map (fun w => Q4ZPhi.qmulHalf u w) ↔ a ∈ v120Verts := by
      intro a
      constructor
      · intro hm
        rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hm with ⟨w, hw, hweq⟩
        rw [← hweq]; exact (hclos u w hu hw).2
      · intro ha
        rw [← hleft_inv a ha]
        exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem (fun w => Q4ZPhi.qmulHalf u w) (hclos (Q4ZPhi.conj u) a hcu ha).2
    have hcnt_eq := Coxeter600CellHopfEpiJEPA.Poly.countWhere_eq_of_noDup_mem_iff Q4ZPhi.beq hqbeq
      (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 0, b := 2 }) hmap_nd hnd hmap_iff
    rw [← hcnt_eq, Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]
    have hcongr : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot u (Q4ZPhi.qmulHalf u w)) { a := 0, b := 2 }) v120Verts =
        Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot v0Cell w) { a := 0, b := 2 }) v120Verts := by
      apply Coxeter600CellHopfEpiJEPA.Poly.countWhere_congr
      intro w hw
      have hmw := (hclos u w hu hw).2
      rw [hdot_shift (Q4ZPhi.qmulHalf u w) hmw, hright_inv w hw]
    rw [hcongr, hv0_cnt]

-- Theorem 5: Explicit 600 regular tetrahedral cells, 600 distinct dual V600 vertices, universal circumcenter tightness,
-- & EXACT global covering radius equality for V120: cos^2(theta_cov(V120)) = (2+3*phi)/8 = phi^4/8
theorem v120_tetrahedral_cell_and_circumcenter_covering_radius :
    isV120Vert v0Cell = true ∧ isV120Vert v1Cell = true ∧
    isV120Vert v2Cell = true ∧ isV120Vert v3Cell = true ∧
    Q4ZPhi.dot v0Cell v1Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.dot v0Cell v2Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.dot v0Cell v3Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.dot v1Cell v2Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.dot v1Cell v3Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.dot v2Cell v3Cell = { a := 0, b := 2 } ∧
    Q4ZPhi.normSq wStar = { a := 8, b := 8 } ∧
    Q4ZPhi.dot wStar v0Cell = { a := 2, b := 4 } ∧
    Q4ZPhi.dot wStar v1Cell = { a := 2, b := 4 } ∧
    Q4ZPhi.dot wStar v2Cell = { a := 2, b := 4 } ∧
    Q4ZPhi.dot wStar v3Cell = { a := 2, b := 4 } ∧
    v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) = true ∧
    Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) v120Verts = 4 ∧
    ZPhi.mul { a := 8, b := 0 } (ZPhi.mul (Q4ZPhi.dot wStar v0Cell) (Q4ZPhi.dot wStar v0Cell)) =
      ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq wStar) (Q4ZPhi.normSq v0Cell)) ∧
    v600Cells.length = v120CellCount ∧
    v600Verts.length = v120CellCount ∧
    v600Cells.all isValidV120Cell = true ∧
    v600Cells.map cellDualCenter = v600Verts ∧
    Coxeter600CellHopfEpiJEPA.Poly.NoDup v600Verts ∧
    (∀ u : Q4ZPhi, u ∈ v600Verts →
      Q4ZPhi.normSq u = { a := 8, b := 0 } ∧
      (∀ v : Q4ZPhi, v ∈ v120Verts → ZPhi.leBool (Q4ZPhi.dot u v) { a := 2, b := 2 } = true) ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 2, b := 2 }) v120Verts = 4) ∧
    (∀ x : Q4ZPhi, ∃ v : Q4ZPhi, v ∈ v120Verts ∧
      ZPhiNonneg (ZPhi.sub
        (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x v) (Q4ZPhi.dot x v)))
        (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq v))))) := by
  have hzb := fun u v => (zphi_ring_laws_and_golden_identity u v ZPhi.zero).2.2.2.2.2.2.2.2.2.2
  have hznn_add := fun u v => (zphi_ring_laws_and_golden_identity u v ZPhi.zero).2.2.2.2.2.2.1
  have hznn_mul := fun u v => (zphi_ring_laws_and_golden_identity u v ZPhi.zero).2.2.2.2.2.2.2.1
  have hznn_true := fun u => (zphi_ring_laws_and_golden_identity u ZPhi.zero ZPhi.zero).2.2.2.2.2.2.2.2.1
  have hznn_false := fun u => (zphi_ring_laws_and_golden_identity u ZPhi.zero ZPhi.zero).2.2.2.2.2.2.2.2.2.1
  rcases v120_cardinality_strata_and_unit_norm with
    ⟨_, _, _, _, hv120_len, _, _, hnorm_all, _, hqbeq, hnd_v120, hiff_v120, _⟩
  rcases v120_binary_icosahedral_2I_closure_and_generators
      { w := 0, x := 0, y := 0, z := 0 } { w := 0, x := 0, y := 0, z := 0 } with
    ⟨_, _, _, hclos, hconj, hdot_iso⟩
  have hnorm_mem : ∀ u : Q4ZPhi, u ∈ v120Verts → Q4ZPhi.normSq u = { a := 4, b := 0 } :=
    fun u hu => (hzb _ _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hnorm_all u hu)
  have hnatEven2 : ∀ n : Nat, Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * n) = true ∧ Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * n + 1) = false := by
    have hstep2 : ∀ m : Nat, Coxeter600CellHopfEpiJEPA.Poly.natEvenB (m + 2) = Coxeter600CellHopfEpiJEPA.Poly.natEvenB m := by
      intro m; unfold Coxeter600CellHopfEpiJEPA.Poly.natEvenB
      cases h : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair m with
      | mk q b =>
        cases b with
        | true =>
          have h1 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 1) = (q, false) := by unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h]
          have h2 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 2) = (q + 1, true) := by
            change Coxeter600CellHopfEpiJEPA.Poly.natHalfPair ((m + 1) + 1) = (q + 1, true)
            unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h1]
          rw [h2]
        | false =>
          have h1 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 1) = (q + 1, true) := by unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h]
          have h2 : Coxeter600CellHopfEpiJEPA.Poly.natHalfPair (m + 2) = (q + 1, false) := by
            change Coxeter600CellHopfEpiJEPA.Poly.natHalfPair ((m + 1) + 1) = (q + 1, false)
            unfold Coxeter600CellHopfEpiJEPA.Poly.natHalfPair; rw [h1]
          rw [h2]
    intro n; induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [Nat.mul_succ, hstep2]
      refine ⟨ih.1, ?_⟩
      change Coxeter600CellHopfEpiJEPA.Poly.natEvenB ((2 * k + 1) + 2) = false
      rw [hstep2]; exact ih.2
  have h2_even_div2 : ∀ a : Int, intIsEven (2 * a) = true ∧ Coxeter600CellHopfEpiJEPA.Poly.intHalf (2 * a) = a := by
    intro a
    have hev : intIsEven (2 * a) = true := by
      cases a with
      | ofNat n => exact (hnatEven2 n).1
      | negSucc n =>
        have hns : 2 * Int.negSucc n = Int.negSucc (2 * n + 1) := by
          change Int.negOfNat (2 * (n + 1)) = Int.negSucc (2 * n + 1)
          rw [Nat.mul_succ]; rfl
        rw [hns]
        change !(Coxeter600CellHopfEpiJEPA.Poly.natEvenB (2 * n + 1)) = true
        rw [(hnatEven2 n).2]; rfl
    refine ⟨hev, ?_⟩
    have h2m := Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even (2 * a) hev
    exact Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl) h2m
  have hq_even_of_scale2 : ∀ p q : Q4ZPhi, Q4ZPhi.scaleInt 2 p = q →
      Q4ZPhi.isEven q = true ∧
      { w := ZPhi.div2 q.w, x := ZPhi.div2 q.x, y := ZPhi.div2 q.y, z := ZPhi.div2 q.z : Q4ZPhi } = p := by
    intro p q h
    rw [← h]
    unfold Q4ZPhi.isEven ZPhi.isEven Q4ZPhi.scaleInt ZPhi.scale ZPhi.div2
    rw [(h2_even_div2 p.w.a).1, (h2_even_div2 p.w.b).1, (h2_even_div2 p.x.a).1, (h2_even_div2 p.x.b).1,
        (h2_even_div2 p.y.a).1, (h2_even_div2 p.y.b).1, (h2_even_div2 p.z.a).1, (h2_even_div2 p.z.b).1]
    refine ⟨rfl, ?_⟩
    cases p with | mk pw px py pz =>
    cases pw; cases px; cases py; cases pz
    rw [(h2_even_div2 _).2, (h2_even_div2 _).2, (h2_even_div2 _).2, (h2_even_div2 _).2,
        (h2_even_div2 _).2, (h2_even_div2 _).2, (h2_even_div2 _).2, (h2_even_div2 _).2]
  have hscale2_div2 : ∀ r : Q4ZPhi, Q4ZPhi.isEven r = true →
      Q4ZPhi.scaleInt 2 { w := ZPhi.div2 r.w, x := ZPhi.div2 r.x, y := ZPhi.div2 r.y, z := ZPhi.div2 r.z } = r := by
    intro r hr
    have hze : ∀ z : ZPhi, ZPhi.isEven z = true → ZPhi.scale 2 (ZPhi.div2 z) = z := by
      intro z hz; unfold ZPhi.isEven at hz
      cases ha : intIsEven z.a with
      | false => rw [ha] at hz; cases hz
      | true =>
        rw [ha] at hz; cases z with | mk za zb =>
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even za ha)
          (Coxeter600CellHopfEpiJEPA.Poly.int_two_mul_div2_of_even zb hz)
    unfold Q4ZPhi.isEven at hr
    cases hw : ZPhi.isEven r.w <;> cases hx : ZPhi.isEven r.x <;>
      cases hy : ZPhi.isEven r.y <;> cases hz : ZPhi.isEven r.z
    all_goals (rw [hw, hx, hy, hz] at hr; try cases hr)
    cases r
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hze _ hw) (hze _ hx) (hze _ hy) (hze _ hz)
  have hscale2_qmulHalf : ∀ a b : Q4ZPhi, Q4ZPhi.isEven (Q4ZPhi.qmul a b) = true →
      Q4ZPhi.scaleInt 2 (Q4ZPhi.qmulHalf a b) = Q4ZPhi.qmul a b :=
    fun a b h => hscale2_div2 (Q4ZPhi.qmul a b) h
  have hscale_add : ∀ k : Int, ∀ a b : ZPhi, ZPhi.scale k (ZPhi.add a b) = ZPhi.add (ZPhi.scale k a) (ZPhi.scale k b) := by
    intro k a b; cases a; cases b
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_mul_add _ _ _) (Coxeter600CellHopfEpiJEPA.Poly.int_mul_add _ _ _)
  have hscale_sub : ∀ k : Int, ∀ a b : ZPhi, ZPhi.scale k (ZPhi.sub a b) = ZPhi.sub (ZPhi.scale k a) (ZPhi.scale k b) := by
    intro k a b; cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    let e1 : Nat → Int := fun | 0 => k | 1 => a1 | _ => b1
    let e2 : Nat → Int := fun | 0 => k | 1 => a2 | _ => b2
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (pm (pv 0) (ps (pv 1) (pv 2))) (ps (pm (pv 0) (pv 1)) (pm (pv 0) (pv 2))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (pm (pv 0) (ps (pv 1) (pv 2))) (ps (pm (pv 0) (pv 1)) (pm (pv 0) (pv 2))) rfl)
  have hscale_mul_r : ∀ k : Int, ∀ a b : ZPhi, ZPhi.mul a (ZPhi.scale k b) = ZPhi.scale k (ZPhi.mul a b) := by
    intro k a b; cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    let e : Nat → Int := fun | 0 => k | 1 => a1 | 2 => a2 | 3 => b1 | _ => b2
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pa (pm (pv 1) (pm (pv 0) (pv 3))) (pm (pv 2) (pm (pv 0) (pv 4))))
        (pm (pv 0) (pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pa (pa (pm (pv 1) (pm (pv 0) (pv 4))) (pm (pv 2) (pm (pv 0) (pv 3)))) (pm (pv 2) (pm (pv 0) (pv 4))))
        (pm (pv 0) (pa (pa (pm (pv 1) (pv 4)) (pm (pv 2) (pv 3))) (pm (pv 2) (pv 4)))) rfl)
  have hscale_mul_l : ∀ k : Int, ∀ a b : ZPhi, ZPhi.mul (ZPhi.scale k a) b = ZPhi.scale k (ZPhi.mul a b) := by
    intro k a b
    rw [(zphi_ring_laws_and_golden_identity _ _ ZPhi.zero).2.2.1, hscale_mul_r,
        (zphi_ring_laws_and_golden_identity _ _ ZPhi.zero).2.2.1]
  have hscale_mul_k : ∀ k1 k2 : Int, ∀ a : ZPhi, ZPhi.scale k1 (ZPhi.scale k2 a) = ZPhi.scale (k1 * k2) a := by
    intro k1 k2 a; cases a
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (Coxeter600CellHopfEpiJEPA.Poly.int_mul_assoc _ _ _).symm (Coxeter600CellHopfEpiJEPA.Poly.int_mul_assoc _ _ _).symm
  have hsc_int_zphi : ∀ k : Int, ∀ z : ZPhi, ZPhi.mul { a := k, b := 0 } z = ZPhi.scale k z := by
    intro k z; cases z with | mk za zb =>
    let e : Nat → Int := fun | 0 => k | 1 => za | _ => zb
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pv 0) (pv 1)) (pm (pl 0) (pv 2))) (pm (pv 0) (pv 1)) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pa (pm (pv 0) (pv 2)) (pm (pl 0) (pv 1))) (pm (pl 0) (pv 2))) (pm (pv 0) (pv 2)) rfl)
  have hscaleInt_add : ∀ k : Int, ∀ p q : Q4ZPhi,
      Q4ZPhi.scaleInt k (Q4ZPhi.add p q) = Q4ZPhi.add (Q4ZPhi.scaleInt k p) (Q4ZPhi.scaleInt k q) := by
    intro k p q; unfold Q4ZPhi.scaleInt Q4ZPhi.add
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hscale_add _ _ _) (hscale_add _ _ _) (hscale_add _ _ _) (hscale_add _ _ _)
  have hscaleInt_sub : ∀ k : Int, ∀ p q : Q4ZPhi,
      Q4ZPhi.scaleInt k (Q4ZPhi.sub p q) = Q4ZPhi.sub (Q4ZPhi.scaleInt k p) (Q4ZPhi.scaleInt k q) := by
    intro k p q; unfold Q4ZPhi.scaleInt Q4ZPhi.sub
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hscale_sub _ _ _) (hscale_sub _ _ _) (hscale_sub _ _ _) (hscale_sub _ _ _)
  have hscaleInt_scaleZPhi : ∀ k : Int, ∀ s : ZPhi, ∀ p : Q4ZPhi,
      Q4ZPhi.scaleInt k (Q4ZPhi.scaleZPhi s p) = Q4ZPhi.scaleZPhi s (Q4ZPhi.scaleInt k p) := by
    intro k s p; unfold Q4ZPhi.scaleInt Q4ZPhi.scaleZPhi
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (hscale_mul_r _ _ _).symm (hscale_mul_r _ _ _).symm (hscale_mul_r _ _ _).symm (hscale_mul_r _ _ _).symm
  have hscaleInt_mul : ∀ k1 k2 : Int, ∀ p : Q4ZPhi,
      Q4ZPhi.scaleInt k1 (Q4ZPhi.scaleInt k2 p) = Q4ZPhi.scaleInt (k1 * k2) p := by
    intro k1 k2 p; unfold Q4ZPhi.scaleInt
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hscale_mul_k _ _ _) (hscale_mul_k _ _ _) (hscale_mul_k _ _ _) (hscale_mul_k _ _ _)
  have hqmul_scaleInt_r : ∀ k : Int, ∀ g p : Q4ZPhi,
      Q4ZPhi.qmul g (Q4ZPhi.scaleInt k p) = Q4ZPhi.scaleInt k (Q4ZPhi.qmul g p) := by
    intro k g p; unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (by rw [hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_sub, hscale_sub, hscale_sub])
      (by rw [hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_sub, hscale_add, hscale_add])
      (by rw [hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_add, hscale_add, hscale_sub])
      (by rw [hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_mul_r, hscale_add, hscale_sub, hscale_add])
  have hqmul_scaleInt_l : ∀ k : Int, ∀ g p : Q4ZPhi,
      Q4ZPhi.qmul (Q4ZPhi.scaleInt k g) p = Q4ZPhi.scaleInt k (Q4ZPhi.qmul g p) := by
    intro k g p; unfold Q4ZPhi.qmul Q4ZPhi.scaleInt
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (by rw [hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_sub, hscale_sub, hscale_sub])
      (by rw [hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_sub, hscale_add, hscale_add])
      (by rw [hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_add, hscale_add, hscale_sub])
      (by rw [hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_add, hscale_sub, hscale_add])
  have hqmul_add_r : ∀ g p q : Q4ZPhi,
      Q4ZPhi.qmul g (Q4ZPhi.add p q) = Q4ZPhi.add (Q4ZPhi.qmul g p) (Q4ZPhi.qmul g q) := by
    intro g p q
    let env : Nat → ZPhi := fun
      | 0 => g.w | 1 => g.x | 2 => g.y | 3 => g.z
      | 4 => p.w | 5 => p.x | 6 => p.y | 7 => p.z
      | 8 => q.w | 9 => q.x | 10 => q.y | _ => q.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_add_r zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hqmul_scaleZPhi_r : ∀ g : Q4ZPhi, ∀ s : ZPhi, ∀ p : Q4ZPhi,
      Q4ZPhi.qmul g (Q4ZPhi.scaleZPhi s p) = Q4ZPhi.scaleZPhi s (Q4ZPhi.qmul g p) := by
    intro g s p
    let env : Nat → ZPhi := fun
      | 0 => g.w | 1 => g.x | 2 => g.y | 3 => g.z
      | 4 => p.w | 5 => p.x | 6 => p.y | 7 => p.z | _ => s
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_scale_r zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hcancel_pos : ∀ k : Int, 0 < k → ∀ p1 q1 : Q4ZPhi,
      Q4ZPhi.scaleInt k p1 = Q4ZPhi.scaleInt k q1 → p1 = q1 := by
    intro k hk p1 q1 h
    have hcz : ∀ z1 z2 : ZPhi, ZPhi.scale k z1 = ZPhi.scale k z2 → z1 = z2 := by
      intro z1 z2 hz; cases z1; cases z2
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos hk (congrArg ZPhi.a hz))
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_left_cancel_pos hk (congrArg ZPhi.b hz))
    cases p1; cases q1
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
      (hcz _ _ (congrArg Q4ZPhi.w h)) (hcz _ _ (congrArg Q4ZPhi.x h))
      (hcz _ _ (congrArg Q4ZPhi.y h)) (hcz _ _ (congrArg Q4ZPhi.z h))
  have hcell_left_sum : ∀ g : Q4ZPhi, g ∈ v120Verts → ∀ c : Cell4,
      c.a ∈ v120Verts → c.b ∈ v120Verts → c.c ∈ v120Verts → c.d ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul g (cellSum c)) = true ∧
      cellSum (cellLeftMul g c) = Q4ZPhi.qmulHalf g (cellSum c) := by
    intro g hg c ha hb hc hd
    have h2eq : Q4ZPhi.scaleInt 2 (cellSum (cellLeftMul g c)) = Q4ZPhi.qmul g (cellSum c) := by
      change Q4ZPhi.scaleInt 2 (Q4ZPhi.add (Q4ZPhi.add (Q4ZPhi.qmulHalf g c.a) (Q4ZPhi.qmulHalf g c.b))
               (Q4ZPhi.add (Q4ZPhi.qmulHalf g c.c) (Q4ZPhi.qmulHalf g c.d))) =
             Q4ZPhi.qmul g (Q4ZPhi.add (Q4ZPhi.add c.a c.b) (Q4ZPhi.add c.c c.d))
      rw [hscaleInt_add, hscaleInt_add, hscaleInt_add,
          hscale2_qmulHalf g c.a (hclos g c.a hg ha).1, hscale2_qmulHalf g c.b (hclos g c.b hg hb).1,
          hscale2_qmulHalf g c.c (hclos g c.c hg hc).1, hscale2_qmulHalf g c.d (hclos g c.d hg hd).1,
          hqmul_add_r, hqmul_add_r, hqmul_add_r]
    have hres := hq_even_of_scale2 _ _ h2eq
    exact ⟨hres.1, hres.2.symm⟩
  have hcell_left_dual : ∀ g : Q4ZPhi, g ∈ v120Verts → ∀ c : Cell4,
      c.a ∈ v120Verts → c.b ∈ v120Verts → c.c ∈ v120Verts → c.d ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul g (cellDualCenter c)) = true ∧
      cellDualCenter (cellLeftMul g c) = Q4ZPhi.qmulHalf g (cellDualCenter c) := by
    intro g hg c ha hb hc hd
    have hs := hcell_left_sum g hg c ha hb hc hd
    have h2eq : Q4ZPhi.scaleInt 2 (cellDualCenter (cellLeftMul g c)) = Q4ZPhi.qmul g (cellDualCenter c) := by
      unfold cellDualCenter
      rw [hscaleInt_scaleZPhi, hs.2, hscale2_qmulHalf g (cellSum c) hs.1, hqmul_scaleZPhi_r]
    have hres := hq_even_of_scale2 _ _ h2eq
    exact ⟨hres.1, hres.2.symm⟩
  have hseed_mem : ∀ r : Nat,
      (seedCellAt r).a ∈ v120Verts ∧ (seedCellAt r).b ∈ v120Verts ∧
      (seedCellAt r).c ∈ v120Verts ∧ (seedCellAt r).d ∈ v120Verts := by
    intro r
    match r with
    | 0 => exact ⟨(hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl⟩
    | 1 => exact ⟨(hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl⟩
    | 2 => exact ⟨(hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl⟩
    | 3 => exact ⟨(hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl⟩
    | _ + 4 => exact ⟨(hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl, (hiff_v120 _).mp rfl⟩
  have hseed_valid_props : ∀ r : Nat,
      Q4ZPhi.dot (seedCellAt r).a (seedCellAt r).b = { a := 0, b := 2 } ∧
      Q4ZPhi.dot (seedCellAt r).a (seedCellAt r).c = { a := 0, b := 2 } ∧
      Q4ZPhi.dot (seedCellAt r).a (seedCellAt r).d = { a := 0, b := 2 } ∧
      Q4ZPhi.dot (seedCellAt r).b (seedCellAt r).c = { a := 0, b := 2 } ∧
      Q4ZPhi.dot (seedCellAt r).b (seedCellAt r).d = { a := 0, b := 2 } ∧
      Q4ZPhi.dot (seedCellAt r).c (seedCellAt r).d = { a := 0, b := 2 } ∧
      Q4ZPhi.normSq (cellSum (seedCellAt r)) = { a := 16, b := 24 } ∧
      Q4ZPhi.normSq (seedCenterAt r) = { a := 8, b := 0 } := by
    intro r; match r with
    | 0 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | _ + 4 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hseed_center_eq : ∀ r : Nat, cellDualCenter (seedCellAt r) = seedCenterAt r := by
    intro r; match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  have hseed_left_dual : ∀ r : Nat, ∀ g : Q4ZPhi, g ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul g (seedCenterAt r)) = true ∧
      cellDualCenter (cellLeftMul g (seedCellAt r)) = Q4ZPhi.qmulHalf g (seedCenterAt r) := by
    intro r g hg
    rcases hseed_mem r with ⟨ha, hb, hc, hd⟩
    rw [← hseed_center_eq r]
    exact hcell_left_dual g hg (seedCellAt r) ha hb hc hd
  have hcell_orbit_valid : ∀ r : Nat,
      (v120Verts.map (fun g => cellLeftMul g (seedCellAt r))).all isValidV120Cell = true := by
    intro r
    apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_all
    intro cell hcm
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hcm with ⟨g, hg, hceq⟩
    rw [← hceq]
    rcases hseed_mem r with ⟨ha, hb, hc, hd⟩
    rcases hseed_valid_props r with ⟨hab, hac, had, hbc, hbd, hcd, hnsum, hncen⟩
    have hng := hnorm_mem g hg
    have hsum := hcell_left_sum g hg (seedCellAt r) ha hb hc hd
    have hcen := hcell_left_dual g hg (seedCellAt r) ha hb hc hd
    have hns1 : Q4ZPhi.normSq (cellSum (cellLeftMul g (seedCellAt r))) = { a := 16, b := 24 } := by
      rw [hsum.2]; unfold Q4ZPhi.normSq
      rw [hdot_iso g _ _ hng hsum.1 hsum.1]; exact hnsum
    have hns2 : Q4ZPhi.normSq (cellDualCenter (cellLeftMul g (seedCellAt r))) = { a := 8, b := 0 } := by
      rw [hcen.2, hseed_center_eq r]; unfold Q4ZPhi.normSq
      rw [hdot_iso g _ _ hng (hseed_left_dual r g hg).1 (hseed_left_dual r g hg).1]; exact hncen
    let c0 := seedCellAt r
    change isV120Vert (Q4ZPhi.qmulHalf g c0.a) && isV120Vert (Q4ZPhi.qmulHalf g c0.b) &&
      isV120Vert (Q4ZPhi.qmulHalf g c0.c) && isV120Vert (Q4ZPhi.qmulHalf g c0.d) &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.a) (Q4ZPhi.qmulHalf g c0.b)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.a) (Q4ZPhi.qmulHalf g c0.c)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.a) (Q4ZPhi.qmulHalf g c0.d)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.b) (Q4ZPhi.qmulHalf g c0.c)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.b) (Q4ZPhi.qmulHalf g c0.d)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g c0.c) (Q4ZPhi.qmulHalf g c0.d)) { a := 0, b := 2 } &&
      ZPhi.beq (Q4ZPhi.normSq (cellSum (cellLeftMul g c0))) { a := 16, b := 24 } &&
      ZPhi.beq (Q4ZPhi.normSq (cellDualCenter (cellLeftMul g c0))) { a := 8, b := 0 } = true
    rw [(hiff_v120 _).mpr (hclos g _ hg ha).2, (hiff_v120 _).mpr (hclos g _ hg hb).2,
        (hiff_v120 _).mpr (hclos g _ hg hc).2, (hiff_v120 _).mpr (hclos g _ hg hd).2,
        hdot_iso g _ _ hng (hclos g _ hg ha).1 (hclos g _ hg hb).1, hab,
        hdot_iso g _ _ hng (hclos g _ hg ha).1 (hclos g _ hg hc).1, hac,
        hdot_iso g _ _ hng (hclos g _ hg ha).1 (hclos g _ hg hd).1, had,
        hdot_iso g _ _ hng (hclos g _ hg hb).1 (hclos g _ hg hc).1, hbc,
        hdot_iso g _ _ hng (hclos g _ hg hb).1 (hclos g _ hg hd).1, hbd,
        hdot_iso g _ _ hng (hclos g _ hg hc).1 (hclos g _ hg hd).1, hcd,
        hns1, hns2]; rfl
  have hcells_all_valid : v600Cells.all isValidV120Cell = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks5 v600Cells0 v600Cells1 v600Cells2 v600Cells3 v600Cells4 isValidV120Cell
      (hcell_orbit_valid 0) (hcell_orbit_valid 1) (hcell_orbit_valid 2) (hcell_orbit_valid 3) (hcell_orbit_valid 4)
  have hmap_orbit : ∀ r : Nat,
      (v120Verts.map (fun g => cellLeftMul g (seedCellAt r))).map cellDualCenter =
        v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r)) := by
    intro r
    have haux : ∀ xs : List Q4ZPhi, (∀ g, g ∈ xs → g ∈ v120Verts) →
        (xs.map (fun g => cellLeftMul g (seedCellAt r))).map cellDualCenter =
          xs.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r)) := by
      intro xs hsub
      induction xs with
      | nil => rfl
      | cons g rest ih =>
        have h1 := (hseed_left_dual r g (hsub g (List.Mem.head _))).2
        have h2 := ih (fun y hy => hsub y (List.Mem.tail _ hy))
        change cellDualCenter (cellLeftMul g (seedCellAt r)) :: (rest.map (fun g => cellLeftMul g (seedCellAt r))).map cellDualCenter =
               Q4ZPhi.qmulHalf g (seedCenterAt r) :: rest.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r))
        rw [h1, h2]
    exact haux v120Verts (fun _ h => h)
  have hcells_map_verts : v600Cells.map cellDualCenter = v600Verts := by
    unfold v600Cells v600Verts v600Cells0 v600Cells1 v600Cells2 v600Cells3 v600Cells4
      v600Verts0 v600Verts1 v600Verts2 v600Verts3 v600Verts4
    rw [Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append, Coxeter600CellHopfEpiJEPA.Poly.list_map_append]
    change (v120Verts.map (fun g => cellLeftMul g (seedCellAt 0))).map cellDualCenter ++
           (v120Verts.map (fun g => cellLeftMul g (seedCellAt 1))).map cellDualCenter ++
           (v120Verts.map (fun g => cellLeftMul g (seedCellAt 2))).map cellDualCenter ++
           (v120Verts.map (fun g => cellLeftMul g (seedCellAt 3))).map cellDualCenter ++
           (v120Verts.map (fun g => cellLeftMul g (seedCellAt 4))).map cellDualCenter = _
    rw [hmap_orbit 0, hmap_orbit 1, hmap_orbit 2, hmap_orbit 3, hmap_orbit 4]
  have hv600Cells_len : v600Cells.length = v120CellCount := by
    unfold v600Cells v600Cells0 v600Cells1 v600Cells2 v600Cells3 v600Cells4
    rw [Coxeter600CellHopfEpiJEPA.Poly.list_length_append, Coxeter600CellHopfEpiJEPA.Poly.list_length_append, Coxeter600CellHopfEpiJEPA.Poly.list_length_append, Coxeter600CellHopfEpiJEPA.Poly.list_length_append,
        Coxeter600CellHopfEpiJEPA.Poly.list_length_map, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, hv120_len]
    rfl
  have hv600Verts_len : v600Verts.length = v120CellCount := by
    rw [← hcells_map_verts, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, hv600Cells_len]
  have hqmul_conj_right : ∀ p q : Q4ZPhi,
      Q4ZPhi.qmul (Q4ZPhi.qmul p q) (Q4ZPhi.conj q) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq q) p := by
    intro p q
    let env : Nat → ZPhi := fun
      | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
      | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_right zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hqmul_conj_inv_left : ∀ p q : Q4ZPhi,
      Q4ZPhi.qmul (Q4ZPhi.conj p) (Q4ZPhi.qmul p q) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq p) q := by
    intro p q
    let env : Nat → ZPhi := fun
      | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
      | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_inv_left zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hqmul_conj_left : ∀ p q : Q4ZPhi,
      Q4ZPhi.qmul p (Q4ZPhi.qmul (Q4ZPhi.conj p) q) = Q4ZPhi.scaleZPhi (Q4ZPhi.normSq p) q := by
    intro p q
    let env : Nat → ZPhi := fun
      | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
      | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_conj_left zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hqmul_assoc : ∀ a b u : Q4ZPhi,
      Q4ZPhi.qmul (Q4ZPhi.qmul a b) u = Q4ZPhi.qmul a (Q4ZPhi.qmul b u) := by
    intro a b u
    let env : Nat → ZPhi := fun
      | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
      | 4 => b.w | 5 => b.x | 6 => b.y | 7 => b.z
      | 8 => u.w | 9 => u.x | 10 => u.y | _ => u.z
    have hass := Coxeter600CellHopfEpiJEPA.Poly.cring_qmul_assoc zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk hass.1 hass.2.1 hass.2.2.1 hass.2.2.2
  have hqmulHalf_assoc : ∀ a b u : Q4ZPhi, a ∈ v120Verts → b ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul b u) = true →
      Q4ZPhi.isEven (Q4ZPhi.qmul a (Q4ZPhi.qmulHalf b u)) = true →
      Q4ZPhi.isEven (Q4ZPhi.qmul (Q4ZPhi.qmulHalf a b) u) = true →
      Q4ZPhi.qmulHalf a (Q4ZPhi.qmulHalf b u) = Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf a b) u := by
    intro a b u ha hb hbu habu h_ab_u
    apply hcancel_pos 4 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl)
    change Q4ZPhi.scaleInt (2 * 2) (Q4ZPhi.qmulHalf a (Q4ZPhi.qmulHalf b u)) =
           Q4ZPhi.scaleInt (2 * 2) (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf a b) u)
    rw [← hscaleInt_mul 2 2, ← hscaleInt_mul 2 2,
        hscale2_qmulHalf a (Q4ZPhi.qmulHalf b u) habu,
        hscale2_qmulHalf (Q4ZPhi.qmulHalf a b) u h_ab_u,
        ← hqmul_scaleInt_r, ← hqmul_scaleInt_l,
        hscale2_qmulHalf b u hbu, hscale2_qmulHalf a b (hclos a b ha hb).1]
    exact (hqmul_assoc a b u).symm
  have hqmulHalf_v0 : ∀ u : Q4ZPhi, Q4ZPhi.qmulHalf v0Cell u = u := by
    intro u
    have h2u : Q4ZPhi.scaleInt 2 u = Q4ZPhi.qmul v0Cell u := by
      unfold Q4ZPhi.scaleInt Q4ZPhi.qmul v0Cell ZPhi.two ZPhi.zero
      have hz2 : ∀ z : ZPhi, ZPhi.scale 2 z = ZPhi.sub (ZPhi.sub (ZPhi.sub (ZPhi.mul { a := 2, b := 0 } z) (ZPhi.mul { a := 0, b := 0 } u.x)) (ZPhi.mul { a := 0, b := 0 } u.y)) (ZPhi.mul { a := 0, b := 0 } u.z) := by
        intro z; let env : Nat → ZPhi := fun | 0 => z | 1 => u.x | 2 => u.y | _ => u.z
        rw [← hsc_int_zphi 2 z]
        have h2 : ({ a := 2, b := 0 } : ZPhi) = ZPhi.add zphiCRing.one zphiCRing.one := rfl
        rw [h2]
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pa (pl 1) (pl 1)) (pv 0))
          (ps (ps (ps (pm (pa (pl 1) (pl 1)) (pv 0)) (pm (pl 0) (pv 1))) (pm (pl 0) (pv 2))) (pm (pl 0) (pv 3))) rfl
      let env : Nat → ZPhi := fun | 0 => u.w | 1 => u.x | 2 => u.y | _ => u.z
      have h2eq : ({ a := 2, b := 0 } : ZPhi) = ZPhi.add zphiCRing.one zphiCRing.one := rfl
      refine Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hz2 u.w) ?_ ?_ ?_
      · rw [← hsc_int_zphi 2 u.x, h2eq]
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pa (pl 1) (pl 1)) (pv 1))
          (ps (pa (pa (pm (pa (pl 1) (pl 1)) (pv 1)) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 3))) (pm (pl 0) (pv 2))) rfl
      · rw [← hsc_int_zphi 2 u.y, h2eq]
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pa (pl 1) (pl 1)) (pv 2))
          (pa (pa (ps (pm (pa (pl 1) (pl 1)) (pv 2)) (pm (pl 0) (pv 3))) (pm (pl 0) (pv 0))) (pm (pl 0) (pv 1))) rfl
      · rw [← hsc_int_zphi 2 u.z, h2eq]
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pa (pl 1) (pl 1)) (pv 3))
          (pa (ps (pa (pm (pa (pl 1) (pl 1)) (pv 3)) (pm (pl 0) (pv 2))) (pm (pl 0) (pv 1))) (pm (pl 0) (pv 0))) rfl
    exact (hq_even_of_scale2 u _ h2u).2
  have horbit_nodup : ∀ r : Nat, Coxeter600CellHopfEpiJEPA.Poly.NoDup (v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r))) := by
    intro r
    apply Coxeter600CellHopfEpiJEPA.Poly.noDup_map_inj_on (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r)) _ hnd_v120
    intro g1 g2 hg1 hg2 hEq
    have h2eq : Q4ZPhi.qmul g1 (seedCenterAt r) = Q4ZPhi.qmul g2 (seedCenterAt r) := by
      have he1 := (hseed_left_dual r g1 hg1).1
      have he2 := (hseed_left_dual r g2 hg2).1
      rw [← hscale2_qmulHalf g1 (seedCenterAt r) he1, ← hscale2_qmulHalf g2 (seedCenterAt r) he2]
      exact congrArg (Q4ZPhi.scaleInt 2) hEq
    have hmul_c := congrArg (fun p => Q4ZPhi.qmul p (Q4ZPhi.conj (seedCenterAt r))) h2eq
    have hcr : ∀ g : Q4ZPhi,
        Q4ZPhi.qmul (Q4ZPhi.qmul g (seedCenterAt r)) (Q4ZPhi.conj (seedCenterAt r)) =
          Q4ZPhi.scaleInt 8 g := by
      intro g
      rw [hqmul_conj_right, (hseed_valid_props r).2.2.2.2.2.2.2]
      unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hsc_int_zphi 8 _) (hsc_int_zphi 8 _) (hsc_int_zphi 8 _) (hsc_int_zphi 8 _)
    rw [hcr g1, hcr g2] at hmul_c
    exact hcancel_pos 8 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 7) rfl) g1 g2 hmul_c
  have horbit_disj : ∀ r1 r2 : Nat,
      intIsEven (Coxeter600CellHopfEpiJEPA.Poly.intHalf (Q4ZPhi.qmul (seedCenterAt r1) (Q4ZPhi.conj (seedCenterAt r2))).w.b) = false →
      ∀ x : Q4ZPhi,
        x ∈ v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r1)) →
        x ∉ v120Verts.map (fun g => Q4ZPhi.qmulHalf g (seedCenterAt r2)) := by
    intro r1 r2 hodd x hx1 hx2
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hx1 with ⟨g1, hg1, h1⟩
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hx2 with ⟨g2, hg2, h2⟩
    have hcg1 := (hconj g1 hg1).1
    have heq : Q4ZPhi.qmulHalf g1 (seedCenterAt r1) = Q4ZPhi.qmulHalf g2 (seedCenterAt r2) := by
      rw [h1, h2]
    have h2_u1 : Q4ZPhi.scaleInt 2 (seedCenterAt r1) =
        Q4ZPhi.qmul (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2) (seedCenterAt r2) := by
      have h4_eq : Q4ZPhi.scaleInt 4 (seedCenterAt r1) =
          Q4ZPhi.scaleInt 2 (Q4ZPhi.qmul (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2) (seedCenterAt r2)) := by
        have h_l : Q4ZPhi.qmul (Q4ZPhi.conj g1) (Q4ZPhi.qmul g1 (seedCenterAt r1)) =
            Q4ZPhi.scaleInt 4 (seedCenterAt r1) := by
          rw [hqmul_conj_inv_left, hnorm_mem g1 hg1]
          unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hsc_int_zphi 4 _) (hsc_int_zphi 4 _) (hsc_int_zphi 4 _) (hsc_int_zphi 4 _)
        have h_mid : Q4ZPhi.qmul g1 (seedCenterAt r1) = Q4ZPhi.qmul g2 (seedCenterAt r2) := by
          rw [← hscale2_qmulHalf g1 _ (hseed_left_dual r1 g1 hg1).1,
              ← hscale2_qmulHalf g2 _ (hseed_left_dual r2 g2 hg2).1, heq]
        rw [← h_l, h_mid, ← hqmul_scaleInt_l, hscale2_qmulHalf _ _ (hclos (Q4ZPhi.conj g1) g2 hcg1 hg2).1]
        exact (hqmul_assoc (Q4ZPhi.conj g1) g2 (seedCenterAt r2)).symm
      apply hcancel_pos 2 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl)
      rw [hscaleInt_mul]; exact h4_eq
    have h4h : Q4ZPhi.qmul (seedCenterAt r1) (Q4ZPhi.conj (seedCenterAt r2)) =
        Q4ZPhi.scaleInt 4 (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2) := by
      apply hcancel_pos 2 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl)
      rw [← hqmul_scaleInt_l, h2_u1, hqmul_conj_right, (hseed_valid_props r2).2.2.2.2.2.2.2, hscaleInt_mul]
      unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hsc_int_zphi 8 _) (hsc_int_zphi 8 _) (hsc_int_zphi 8 _) (hsc_int_zphi 8 _)
    have hwb : (Q4ZPhi.qmul (seedCenterAt r1) (Q4ZPhi.conj (seedCenterAt r2))).w.b =
        2 * (2 * (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2).w.b) := by
      have h1 := congrArg (fun q => q.w.b) h4h
      change _ = 4 * (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2).w.b at h1
      rw [h1]
      let e : Nat → Int := fun _ => (Q4ZPhi.qmulHalf (Q4ZPhi.conj g1) g2).w.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pl 4) (pv 0)) (pm (pl 2) (pm (pl 2) (pv 0))) rfl
    rw [hwb, (h2_even_div2 _).2, (h2_even_div2 _).1] at hodd
    cases hodd
  have hd01 : ∀ x, x ∈ v600Verts0 → x ∉ v600Verts1 := horbit_disj 0 1 rfl
  have hd02 : ∀ x, x ∈ v600Verts0 → x ∉ v600Verts2 := horbit_disj 0 2 rfl
  have hd03 : ∀ x, x ∈ v600Verts0 → x ∉ v600Verts3 := horbit_disj 0 3 rfl
  have hd04 : ∀ x, x ∈ v600Verts0 → x ∉ v600Verts4 := horbit_disj 0 4 rfl
  have hd12 : ∀ x, x ∈ v600Verts1 → x ∉ v600Verts2 := horbit_disj 1 2 rfl
  have hd13 : ∀ x, x ∈ v600Verts1 → x ∉ v600Verts3 := horbit_disj 1 3 rfl
  have hd14 : ∀ x, x ∈ v600Verts1 → x ∉ v600Verts4 := horbit_disj 1 4 rfl
  have hd23 : ∀ x, x ∈ v600Verts2 → x ∉ v600Verts3 := horbit_disj 2 3 rfl
  have hd24 : ∀ x, x ∈ v600Verts2 → x ∉ v600Verts4 := horbit_disj 2 4 rfl
  have hd34 : ∀ x, x ∈ v600Verts3 → x ∉ v600Verts4 := horbit_disj 3 4 rfl
  have hv600Verts_nodup : Coxeter600CellHopfEpiJEPA.Poly.NoDup v600Verts := by
    unfold v600Verts
    have hnd01 := Coxeter600CellHopfEpiJEPA.Poly.noDup_append (horbit_nodup 0) (horbit_nodup 1) hd01
    have hnd012 := Coxeter600CellHopfEpiJEPA.Poly.noDup_append hnd01 (horbit_nodup 2) (fun x hx => by
      rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim hx with h0 | h1
      · exact hd02 x h0
      · exact hd12 x h1)
    have hnd0123 := Coxeter600CellHopfEpiJEPA.Poly.noDup_append hnd012 (horbit_nodup 3) (fun x hx => by
      rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim hx with h01 | h2
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h01 with h0 | h1
        · exact hd03 x h0
        · exact hd13 x h1
      · exact hd23 x h2)
    exact Coxeter600CellHopfEpiJEPA.Poly.noDup_append hnd0123 (horbit_nodup 4) (fun x hx => by
      rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim hx with h012 | h3
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h012 with h01 | h2
        · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h01 with h0 | h1
          · exact hd04 x h0
          · exact hd14 x h1
        · exact hd24 x h2
      · exact hd34 x h3)
  have hseed0_wstar_all :
      v120Verts.all (fun v =>
        ZPhi.leBool (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 } &&
        ZPhi.leBool (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _
      rfl rfl rfl rfl rfl rfl
  have hseed0_tight :
      v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 }) = true ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 }) v120Verts = 4 :=
    ⟨Coxeter600CellHopfEpiJEPA.Poly.list_mem_all (fun v hv => by
      have h := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hseed0_wstar_all v hv
      cases h1 : ZPhi.leBool (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 } with
      | true => rfl
      | false => rw [h1] at h; cases h),
     Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _
       (n1 := 1) (n2 := 0) (n3 := 3) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl⟩
  have hwstar_all : v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) = true :=
    Coxeter600CellHopfEpiJEPA.Poly.list_mem_all (fun v hv => by
      have h := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hseed0_wstar_all v hv
      cases h1 : ZPhi.leBool (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 } with
      | false => rw [h1] at h; cases h
      | true => rw [h1] at h; exact h)
  have hwstar_cnt : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) v120Verts = 4 := by
    have hw_eq : wStar = Q4ZPhi.scaleZPhi ZPhi.phi (seedCenterAt 0) := rfl
    have hphi_inj : ∀ a b : ZPhi, ZPhi.mul ZPhi.phi a = ZPhi.mul ZPhi.phi b → a = b := by
      intro a b hab
      have h1 := congrArg (ZPhi.mul ZPhi.phiInv) hab
      rw [← (zphi_ring_laws_and_golden_identity ZPhi.phiInv ZPhi.phi a).2.2.2.1,
          ← (zphi_ring_laws_and_golden_identity ZPhi.phiInv ZPhi.phi b).2.2.2.1] at h1
      have hpi : ZPhi.mul ZPhi.phiInv ZPhi.phi = ZPhi.one := rfl
      have h1m : ∀ z : ZPhi, ZPhi.mul ZPhi.one z = z := fun z => zphiCRing.one_mul z
      rw [hpi, h1m, h1m] at h1
      exact h1
    have hdot_phi : ∀ v : Q4ZPhi, Q4ZPhi.dot wStar v = ZPhi.mul ZPhi.phi (Q4ZPhi.dot (seedCenterAt 0) v) := by
      intro v; rw [hw_eq]
      let p := seedCenterAt 0
      let env : Nat → ZPhi := fun
        | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
        | 4 => v.w | 5 => v.x | 6 => v.y | 7 => v.z | _ => ZPhi.phi
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_scale_l zphiCRing env
    have hcongr : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot wStar v) { a := 2, b := 4 }) v120Verts =
        Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 }) v120Verts := by
      apply Coxeter600CellHopfEpiJEPA.Poly.countWhere_congr
      intro v _
      rw [hdot_phi v]
      have h24 : ({ a := 2, b := 4 } : ZPhi) = ZPhi.mul ZPhi.phi { a := 2, b := 2 } := rfl
      rw [h24]
      cases h1 : ZPhi.beq (ZPhi.mul ZPhi.phi (Q4ZPhi.dot (seedCenterAt 0) v)) (ZPhi.mul ZPhi.phi { a := 2, b := 2 }) <;>
        cases h2 : ZPhi.beq (Q4ZPhi.dot (seedCenterAt 0) v) { a := 2, b := 2 }
      · rfl
      · have heq := (hzb _ _).mp h2; rw [heq, (hzb _ _).mpr rfl] at h1; cases h1
      · have heq := hphi_inj _ _ ((hzb _ _).mp h1); rw [(hzb _ _).mpr heq] at h2; cases h2
      · rfl
    rw [hcongr, hseed0_tight.2]
  have hleft_inv_v120 : ∀ g w : Q4ZPhi, g ∈ v120Verts → w ∈ v120Verts →
      Q4ZPhi.qmulHalf g (Q4ZPhi.qmulHalf (Q4ZPhi.conj g) w) = w ∧
      Q4ZPhi.qmulHalf (Q4ZPhi.conj g) (Q4ZPhi.qmulHalf g w) = w := by
    intro g w hg hw
    have hcg := (hconj g hg).1
    have hcgr := (hconj g hg).2.2
    have hcgl := (hconj g hg).2.1
    refine ⟨?_, ?_⟩
    · rw [hqmulHalf_assoc g (Q4ZPhi.conj g) w hg hcg (hclos _ _ hcg hw).1
            (hclos _ _ hg (hclos _ _ hcg hw).2).1 (by rw [hcgr]; exact (hclos _ _ (List.Mem.head _) hw).1),
          hcgr, hqmulHalf_v0]
    · rw [hqmulHalf_assoc (Q4ZPhi.conj g) g w hcg hg (hclos _ _ hg hw).1
            (hclos _ _ hcg (hclos _ _ hg hw).2).1 (by rw [hcgl]; exact (hclos _ _ (List.Mem.head _) hw).1),
          hcgl, hqmulHalf_v0]
  have hconj_invol : ∀ p : Q4ZPhi, Q4ZPhi.conj (Q4ZPhi.conj p) = p := by
    intro p; cases p with | mk pw px py pz =>
    have hnn : ∀ z : ZPhi, ZPhi.neg (ZPhi.neg z) = z := by
      intro z; exact Coxeter600CellHopfEpiJEPA.Poly.rNeg_neg zphiCRing z
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk rfl (hnn px) (hnn py) (hnn pz)
  have hdot_conj : ∀ a b : Q4ZPhi, Q4ZPhi.dot (Q4ZPhi.conj a) (Q4ZPhi.conj b) = Q4ZPhi.dot a b := by
    intro a b
    let env : Nat → ZPhi := fun
      | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
      | 4 => b.w | 5 => b.x | 6 => b.y | _ => b.z
    exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_conj zphiCRing env
  have hconj_qmul : ∀ a b : Q4ZPhi, Q4ZPhi.conj (Q4ZPhi.qmul a b) = Q4ZPhi.qmul (Q4ZPhi.conj b) (Q4ZPhi.conj a) := by
    intro a b
    let env : Nat → ZPhi := fun
      | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
      | 4 => b.w | 5 => b.x | 6 => b.y | _ => b.z
    have h := Coxeter600CellHopfEpiJEPA.Poly.cring_conj_qmul zphiCRing env
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk h.1 h.2.1 h.2.2.1 h.2.2.2
  have hconj_qmulHalf : ∀ a b : Q4ZPhi, Q4ZPhi.isEven (Q4ZPhi.qmul a b) = true →
      Q4ZPhi.isEven (Q4ZPhi.qmul (Q4ZPhi.conj b) (Q4ZPhi.conj a)) = true ∧
      Q4ZPhi.conj (Q4ZPhi.qmulHalf a b) = Q4ZPhi.qmulHalf (Q4ZPhi.conj b) (Q4ZPhi.conj a) := by
    intro a b hab
    have hsc_conj : ∀ p : Q4ZPhi, Q4ZPhi.scaleInt 2 (Q4ZPhi.conj p) = Q4ZPhi.conj (Q4ZPhi.scaleInt 2 p) := by
      intro p
      have hnz : ∀ z : ZPhi, ZPhi.scale 2 (ZPhi.neg z) = ZPhi.neg (ZPhi.scale 2 z) := by
        intro z; cases z with | mk za zb =>
        let e1 : Nat → Int := fun _ => za
        let e2 : Nat → Int := fun _ => zb
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (pm (pl 2) (pn (pv 0))) (pn (pm (pl 2) (pv 0))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (pm (pl 2) (pn (pv 0))) (pn (pm (pl 2) (pv 0))) rfl)
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk rfl (hnz p.x) (hnz p.y) (hnz p.z)
    have h2eq : Q4ZPhi.scaleInt 2 (Q4ZPhi.conj (Q4ZPhi.qmulHalf a b)) =
        Q4ZPhi.qmul (Q4ZPhi.conj b) (Q4ZPhi.conj a) := by
      rw [hsc_conj, hscale2_qmulHalf a b hab, hconj_qmul]
    have hres := hq_even_of_scale2 _ _ h2eq
    exact ⟨hres.1, hres.2.symm⟩
  have hdot_iso_right : ∀ h a b : Q4ZPhi, h ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul a h) = true → Q4ZPhi.isEven (Q4ZPhi.qmul b h) = true →
      Q4ZPhi.dot (Q4ZPhi.qmulHalf a h) (Q4ZPhi.qmulHalf b h) = Q4ZPhi.dot a b := by
    intro h a b hh ha hb
    have hca := hconj_qmulHalf a h ha
    have hcb := hconj_qmulHalf b h hb
    rw [← hdot_conj (Q4ZPhi.qmulHalf a h), hca.2, hcb.2,
        hdot_iso (Q4ZPhi.conj h) _ _ (hnorm_mem _ (hconj h hh).1) hca.1 hcb.1, hdot_conj]
  have hright_inv_v120 : ∀ h w : Q4ZPhi, h ∈ v120Verts → w ∈ v120Verts →
      Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w (Q4ZPhi.conj h)) h = w ∧
      Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w h) (Q4ZPhi.conj h) = w := by
    intro h w hh hw
    have hch := (hconj h hh).1
    have hcw := (hconj w hw).1
    refine ⟨?_, ?_⟩
    · have h1 := hconj_qmulHalf (Q4ZPhi.qmulHalf w (Q4ZPhi.conj h)) h (hclos _ _ (hclos _ _ hw hch).2 hh).1
      have h2 := hconj_qmulHalf w (Q4ZPhi.conj h) (hclos _ _ hw hch).1
      have h3 : Q4ZPhi.conj (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w (Q4ZPhi.conj h)) h) = Q4ZPhi.conj w := by
        rw [h1.2, h2.2, hconj_invol, (hleft_inv_v120 h (Q4ZPhi.conj w) hh hcw).2]
      rw [← hconj_invol (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w (Q4ZPhi.conj h)) h), h3, hconj_invol]
    · have h1 := hconj_qmulHalf (Q4ZPhi.qmulHalf w h) (Q4ZPhi.conj h) (hclos _ _ (hclos _ _ hw hh).2 hch).1
      have h2 := hconj_qmulHalf w h (hclos _ _ hw hh).1
      have h3 : Q4ZPhi.conj (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w h) (Q4ZPhi.conj h)) = Q4ZPhi.conj w := by
        rw [h1.2, h2.2, hconj_invol, (hleft_inv_v120 h (Q4ZPhi.conj w) hh hcw).1]
      rw [← hconj_invol (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf w h) (Q4ZPhi.conj h)), h3, hconj_invol]
  have hlift_lr : ∀ u0 g h : Q4ZPhi, g ∈ v120Verts → h ∈ v120Verts →
      Q4ZPhi.isEven (Q4ZPhi.qmul g u0) = true →
      Q4ZPhi.isEven (Q4ZPhi.qmul (Q4ZPhi.qmulHalf g u0) h) = true →
      v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot u0 v) { a := 2, b := 2 }) = true →
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u0 v) { a := 2, b := 2 }) v120Verts = 4 →
      let u := Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g u0) h
      v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot u v) { a := 2, b := 2 }) = true ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 2, b := 2 }) v120Verts = 4 := by
    intro u0 g h hg hh hgu hguh hall0 hcnt0
    have hng := hnorm_mem g hg
    have hcg := (hconj g hg).1
    have hch := (hconj h hh).1
    let fwd : Q4ZPhi → Q4ZPhi := fun w => Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g w) h
    let bwd : Q4ZPhi → Q4ZPhi := fun v => Q4ZPhi.qmulHalf (Q4ZPhi.conj g) (Q4ZPhi.qmulHalf v (Q4ZPhi.conj h))
    have hfwd_mem : ∀ w, w ∈ v120Verts → fwd w ∈ v120Verts :=
      fun w hw => (hclos _ _ (hclos g w hg hw).2 hh).2
    have hbwd_mem : ∀ v, v ∈ v120Verts → bwd v ∈ v120Verts :=
      fun v hv => (hclos _ _ hcg (hclos v _ hv hch).2).2
    have hfwd_bwd : ∀ v, v ∈ v120Verts → fwd (bwd v) = v := by
      intro v hv
      change Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g (Q4ZPhi.qmulHalf (Q4ZPhi.conj g) (Q4ZPhi.qmulHalf v (Q4ZPhi.conj h)))) h = v
      rw [(hleft_inv_v120 g _ hg (hclos v _ hv hch).2).1, (hright_inv_v120 h v hh hv).1]
    have hbwd_fwd : ∀ w, w ∈ v120Verts → bwd (fwd w) = w := by
      intro w hw
      change Q4ZPhi.qmulHalf (Q4ZPhi.conj g) (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g w) h) (Q4ZPhi.conj h)) = w
      rw [(hright_inv_v120 h _ hh (hclos g w hg hw).2).2, (hleft_inv_v120 g w hg hw).2]
    have hdot_fwd : ∀ w, w ∈ v120Verts →
        Q4ZPhi.dot (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g u0) h) (fwd w) = Q4ZPhi.dot u0 w := by
      intro w hw
      rw [hdot_iso_right h _ _ hh hguh (hclos _ h (hclos g w hg hw).2 hh).1,
          hdot_iso g u0 w hng hgu (hclos g w hg hw).1]
    constructor
    · apply Coxeter600CellHopfEpiJEPA.Poly.list_mem_all
      intro v hv
      rw [← hfwd_bwd v hv, hdot_fwd (bwd v) (hbwd_mem v hv)]
      exact Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hall0 _ (hbwd_mem v hv)
    · have hmap_nd : Coxeter600CellHopfEpiJEPA.Poly.NoDup (v120Verts.map fwd) := by
        apply Coxeter600CellHopfEpiJEPA.Poly.noDup_map_inj_on fwd _ hnd_v120
        intro x y hx hy hxy
        rw [← hbwd_fwd x hx, ← hbwd_fwd y hy, hxy]
      have hmap_iff : ∀ a : Q4ZPhi, a ∈ v120Verts.map fwd ↔ a ∈ v120Verts := by
        intro a; constructor
        · intro hm; rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hm with ⟨w, hw, hweq⟩
          rw [← hweq]; exact hfwd_mem w hw
        · intro ha; rw [← hfwd_bwd a ha]
          exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem fwd (hbwd_mem a ha)
      have hcnt_eq := Coxeter600CellHopfEpiJEPA.Poly.countWhere_eq_of_noDup_mem_iff Q4ZPhi.beq hqbeq
        (fun v => ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g u0) h) v) { a := 2, b := 2 })
        hmap_nd hnd_v120 hmap_iff
      rw [← hcnt_eq, Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]
      have hcongr : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g u0) h) (fwd w)) { a := 2, b := 2 }) v120Verts =
          Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot u0 w) { a := 2, b := 2 }) v120Verts := by
        apply Coxeter600CellHopfEpiJEPA.Poly.countWhere_congr
        intro w hw; rw [hdot_fwd w hw]
      rw [hcongr, hcnt0]
  have hseed_tight : ∀ r : Nat,
      v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot (seedCenterAt r) v) { a := 2, b := 2 }) = true ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot (seedCenterAt r) v) { a := 2, b := 2 }) v120Verts = 4 := by
    have hstep_lr : ∀ g h m target : Q4ZPhi,
        isV120Vert g = true → isV120Vert h = true →
        Q4ZPhi.scaleInt 2 m = Q4ZPhi.qmul g (seedCenterAt 0) →
        Q4ZPhi.scaleInt 2 target = Q4ZPhi.qmul m h →
        v120Verts.all (fun v => ZPhi.leBool (Q4ZPhi.dot target v) { a := 2, b := 2 }) = true ∧
        Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot target v) { a := 2, b := 2 }) v120Verts = 4 := by
      intro g h m target hg hh hm ht
      have h1 := hq_even_of_scale2 m _ hm
      have h2 := hq_even_of_scale2 target _ ht
      have hm_eq : Q4ZPhi.qmulHalf g (seedCenterAt 0) = m := h1.2
      have ht_eq : Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g (seedCenterAt 0)) h = target := by
        rw [hm_eq]; exact h2.2
      have he2 : Q4ZPhi.isEven (Q4ZPhi.qmul (Q4ZPhi.qmulHalf g (seedCenterAt 0)) h) = true := by
        rw [hm_eq]; exact h2.1
      rw [← ht_eq]
      exact hlift_lr (seedCenterAt 0) g h ((hiff_v120 g).mp hg) ((hiff_v120 h).mp hh) h1.1 he2 hseed0_tight.1 hseed0_tight.2
    intro r
    match r with
    | 0 => exact hseed0_tight
    | 1 =>
      exact hstep_lr
        { w := { a := 0, b := -1 }, x := { a := -1, b := 0 }, y := { a := -1, b := 1 }, z := ZPhi.zero }
        { w := { a := 0, b := -1 }, x := { a := -1, b := 1 }, y := ZPhi.zero, z := { a := 1, b := 0 } }
        { w := { a := -2, b := 0 }, x := { a := 0, b := -1 }, y := { a := -1, b := 1 }, z := { a := -1, b := 0 } }
        (seedCenterAt 1) rfl rfl rfl rfl
    | 2 =>
      exact hstep_lr
        { w := { a := 0, b := -1 }, x := { a := -1, b := 0 }, y := { a := 1, b := -1 }, z := ZPhi.zero }
        { w := { a := 0, b := -1 }, x := { a := 1, b := 0 }, y := { a := -1, b := 1 }, z := ZPhi.zero }
        { w := { a := 0, b := -1 }, x := { a := -2, b := 0 }, y := { a := -1, b := 0 }, z := { a := 1, b := -1 } }
        (seedCenterAt 2) rfl rfl rfl rfl
    | 3 =>
      exact hstep_lr
        { w := { a := 0, b := -1 }, x := { a := 1, b := 0 }, y := { a := 1, b := -1 }, z := ZPhi.zero }
        { w := { a := 0, b := -1 }, x := { a := -1, b := 0 }, y := { a := -1, b := 1 }, z := ZPhi.zero }
        { w := { a := 1, b := -2 }, x := { a := -1, b := 1 }, y := { a := 0, b := -1 }, z := { a := 0, b := 0 } }
        (seedCenterAt 3) rfl rfl rfl rfl
    | _ + 4 =>
      exact hstep_lr
        { w := { a := 0, b := -1 }, x := { a := 1, b := 0 }, y := { a := -1, b := 1 }, z := ZPhi.zero }
        { w := { a := 0, b := -1 }, x := { a := -1, b := 0 }, y := { a := 1, b := -1 }, z := ZPhi.zero }
        { w := { a := -1, b := -1 }, x := { a := 1, b := 0 }, y := { a := 0, b := 0 }, z := { a := -2, b := 1 } }
        (seedCenterAt 4) rfl rfl rfl rfl
  have hv600Verts_tight : ∀ u : Q4ZPhi, u ∈ v600Verts →
      Q4ZPhi.normSq u = { a := 8, b := 0 } ∧
      (∀ v : Q4ZPhi, v ∈ v120Verts → ZPhi.leBool (Q4ZPhi.dot u v) { a := 2, b := 2 } = true) ∧
      Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 2, b := 2 }) v120Verts = 4 := by
    have hlift : ∀ r : Nat, ∀ g : Q4ZPhi, g ∈ v120Verts →
        let u := Q4ZPhi.qmulHalf g (seedCenterAt r)
        Q4ZPhi.normSq u = { a := 8, b := 0 } ∧
        (∀ v : Q4ZPhi, v ∈ v120Verts → ZPhi.leBool (Q4ZPhi.dot u v) { a := 2, b := 2 } = true) ∧
        Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun v => ZPhi.beq (Q4ZPhi.dot u v) { a := 2, b := 2 }) v120Verts = 4 := by
      intro r g hg
      have hng := hnorm_mem g hg
      have hcg := (hconj g hg).1
      have hge := (hseed_left_dual r g hg).1
      rcases hseed_tight r with ⟨hsall, hscnt⟩
      refine ⟨?_, ?_, ?_⟩
      · unfold Q4ZPhi.normSq
        rw [hdot_iso g _ _ hng hge hge]
        exact (hseed_valid_props r).2.2.2.2.2.2.2
      · intro v hv
        have hw := (hclos (Q4ZPhi.conj g) v hcg hv).2
        have hv_eq := (hleft_inv_v120 g v hg hv).1
        rw [← hv_eq, hdot_iso g _ _ hng hge (hclos g _ hg hw).1]
        exact Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hsall _ hw
      · have hmap_nd : Coxeter600CellHopfEpiJEPA.Poly.NoDup (v120Verts.map (fun w => Q4ZPhi.qmulHalf g w)) := by
          apply Coxeter600CellHopfEpiJEPA.Poly.noDup_map_inj_on (fun w => Q4ZPhi.qmulHalf g w) _ hnd_v120
          intro x y hx hy hxy
          rw [← (hleft_inv_v120 g x hg hx).2, ← (hleft_inv_v120 g y hg hy).2, hxy]
        have hmap_iff : ∀ a : Q4ZPhi, a ∈ v120Verts.map (fun w => Q4ZPhi.qmulHalf g w) ↔ a ∈ v120Verts := by
          intro a; constructor
          · intro hm; rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map hm with ⟨w, hw, hweq⟩
            rw [← hweq]; exact (hclos g w hg hw).2
          · intro ha; rw [← (hleft_inv_v120 g a hg ha).1]
            exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem (fun w => Q4ZPhi.qmulHalf g w) (hclos (Q4ZPhi.conj g) a hcg ha).2
        have hcnt_eq := Coxeter600CellHopfEpiJEPA.Poly.countWhere_eq_of_noDup_mem_iff Q4ZPhi.beq hqbeq
          (fun v => ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g (seedCenterAt r)) v) { a := 2, b := 2 })
          hmap_nd hnd_v120 hmap_iff
        rw [← hcnt_eq, Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]
        have hcongr : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot (Q4ZPhi.qmulHalf g (seedCenterAt r)) (Q4ZPhi.qmulHalf g w)) { a := 2, b := 2 }) v120Verts =
            Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun w => ZPhi.beq (Q4ZPhi.dot (seedCenterAt r) w) { a := 2, b := 2 }) v120Verts := by
          apply Coxeter600CellHopfEpiJEPA.Poly.countWhere_congr
          intro w hw
          rw [hdot_iso g _ _ hng hge (hclos g w hg hw).1]
        rw [hcongr, hscnt]
    intro u hu
    unfold v600Verts at hu
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim hu with h0123 | h4
    · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h0123 with h012 | h3
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h012 with h01 | h2
        · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h01 with h0 | h1
          · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h0 with ⟨g, hg, heq⟩; rw [← heq]; exact hlift 0 g hg
          · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h1 with ⟨g, hg, heq⟩; rw [← heq]; exact hlift 1 g hg
        · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h2 with ⟨g, hg, heq⟩; rw [← heq]; exact hlift 2 g hg
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h3 with ⟨g, hg, heq⟩; rw [← heq]; exact hlift 3 g hg
    · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h4 with ⟨g, hg, heq⟩; rw [← heq]; exact hlift 4 g hg
  -- Exact Global Covering Equality via 600-cell Voronoi Partition + Dual-Basis Cone Identity
  have hglobal_cov : ∀ x : Q4ZPhi, ∃ v : Q4ZPhi, v ∈ v120Verts ∧
      ZPhiNonneg (ZPhi.sub
        (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x v) (Q4ZPhi.dot x v)))
        (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq v)))) := by
    have hzle_refl : ∀ b : ZPhi, ZPhiLe b b := by
      intro b; unfold ZPhiLe ZPhiNonneg
      have hsub0 : ZPhi.sub b b = ZPhi.zero := by
        cases b with | mk ba bb =>
        let e1 : Nat → Int := fun _ => ba
        let e2 : Nat → Int := fun _ => bb
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (ps (pv 0) (pv 0)) (pl 0) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pv 0) (pv 0)) (pl 0) rfl)
      rw [hsub0]; exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0, Coxeter600CellHopfEpiJEPA.Poly.int_le_refl 0⟩
    have hzle_trans : ∀ a b c : ZPhi, ZPhiLe a b → ZPhiLe b c → ZPhiLe a c := by
      intro a b c hab hbc
      have heq : ZPhi.sub c a = ZPhi.add (ZPhi.sub c b) (ZPhi.sub b a) := by
        let env : Nat → ZPhi := fun | 0 => a | 1 => b | _ => c
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (ps (pv 2) (pv 0)) (pa (ps (pv 2) (pv 1)) (ps (pv 1) (pv 0))) rfl
      unfold ZPhiLe; rw [heq]; exact hznn_add _ _ hbc hab
    have hzle_true : ∀ a b : ZPhi, ZPhi.leBool a b = true → ZPhiLe a b :=
      fun a b h => hznn_true (ZPhi.sub b a) h
    have hzle_false : ∀ a b : ZPhi, ZPhi.leBool a b = false → ZPhiLe b a := by
      intro a b h
      have hneg : ZPhi.neg (ZPhi.sub b a) = ZPhi.sub a b := by
        let env : Nat → ZPhi := fun | 0 => a | _ => b
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pn (ps (pv 1) (pv 0))) (ps (pv 0) (pv 1)) rfl
      have h1 := hznn_false (ZPhi.sub b a) h
      rw [hneg] at h1; exact h1
    have hdot_comm : ∀ p q : Q4ZPhi, Q4ZPhi.dot p q = Q4ZPhi.dot q p := by
      intro p q
      let env : Nat → ZPhi := fun
        | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
        | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_comm zphiCRing env
    have hdot_add_l : ∀ p q r : Q4ZPhi,
        Q4ZPhi.dot (Q4ZPhi.add p q) r = ZPhi.add (Q4ZPhi.dot p r) (Q4ZPhi.dot q r) := by
      intro p q r
      let env : Nat → ZPhi := fun
        | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
        | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z
        | 8 => r.w | 9 => r.x | 10 => r.y | _ => r.z
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_add_l zphiCRing env
    have hdot_sub_r : ∀ p q r : Q4ZPhi,
        Q4ZPhi.dot p (Q4ZPhi.sub q r) = ZPhi.sub (Q4ZPhi.dot p q) (Q4ZPhi.dot p r) := by
      intro p q r
      let env : Nat → ZPhi := fun
        | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
        | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z
        | 8 => r.w | 9 => r.x | 10 => r.y | _ => r.z
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_sub_r zphiCRing env
    have hdot_scaleZPhi_l : ∀ s : ZPhi, ∀ p q : Q4ZPhi,
        Q4ZPhi.dot (Q4ZPhi.scaleZPhi s p) q = ZPhi.mul s (Q4ZPhi.dot p q) := by
      intro s p q
      let env : Nat → ZPhi := fun
        | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
        | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z | _ => s
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_dot_scale_l zphiCRing env
    have hdot_scaleInt_l : ∀ k : Int, ∀ p q : Q4ZPhi,
        Q4ZPhi.dot (Q4ZPhi.scaleInt k p) q = ZPhi.scale k (Q4ZPhi.dot p q) := by
      intro k p q; unfold Q4ZPhi.dot Q4ZPhi.scaleInt
      rw [hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_mul_l, hscale_add, hscale_add, hscale_add]
    have hdot_scaleInt_r : ∀ k : Int, ∀ p q : Q4ZPhi,
        Q4ZPhi.dot p (Q4ZPhi.scaleInt k q) = ZPhi.scale k (Q4ZPhi.dot p q) := by
      intro k p q; rw [hdot_comm, hdot_scaleInt_l, hdot_comm]
    have hscaleZPhi_add_l : ∀ s t : ZPhi, ∀ p : Q4ZPhi,
        Q4ZPhi.scaleZPhi (ZPhi.add s t) p = Q4ZPhi.add (Q4ZPhi.scaleZPhi s p) (Q4ZPhi.scaleZPhi t p) := by
      intro s t p
      have hm : ∀ z : ZPhi, ZPhi.mul (ZPhi.add s t) z = ZPhi.add (ZPhi.mul s z) (ZPhi.mul t z) := by
        intro z; let env : Nat → ZPhi := fun | 0 => s | 1 => t | _ => z
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pa (pv 0) (pv 1)) (pv 2)) (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 2))) rfl
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hm _) (hm _) (hm _) (hm _)
    have hscaleZPhi_add_r : ∀ s : ZPhi, ∀ p q : Q4ZPhi,
        Q4ZPhi.scaleZPhi s (Q4ZPhi.add p q) = Q4ZPhi.add (Q4ZPhi.scaleZPhi s p) (Q4ZPhi.scaleZPhi s q) := by
      intro s p q
      have hm : ∀ a b : ZPhi, ZPhi.mul s (ZPhi.add a b) = ZPhi.add (ZPhi.mul s a) (ZPhi.mul s b) :=
        fun a b => (zphi_ring_laws_and_golden_identity s a b).2.2.2.2.1
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hm _ _) (hm _ _) (hm _ _) (hm _ _)
    have hscaleZPhi_mul : ∀ s t : ZPhi, ∀ p : Q4ZPhi,
        Q4ZPhi.scaleZPhi (ZPhi.mul s t) p = Q4ZPhi.scaleZPhi s (Q4ZPhi.scaleZPhi t p) := by
      intro s t p
      have hm : ∀ z : ZPhi, ZPhi.mul (ZPhi.mul s t) z = ZPhi.mul s (ZPhi.mul t z) :=
        fun z => (zphi_ring_laws_and_golden_identity s t z).2.2.2.1
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hm _) (hm _) (hm _) (hm _)
    have hq4_add_comm : ∀ p q : Q4ZPhi, Q4ZPhi.add p q = Q4ZPhi.add q p := by
      intro p q
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
        (zphiCRing.add_comm _ _) (zphiCRing.add_comm _ _) (zphiCRing.add_comm _ _) (zphiCRing.add_comm _ _)
    have hq4_add4_swap : ∀ a b c d : Q4ZPhi,
        Q4ZPhi.add (Q4ZPhi.add a b) (Q4ZPhi.add c d) = Q4ZPhi.add (Q4ZPhi.add a c) (Q4ZPhi.add b d) := by
      intro a b c d
      have hs : ∀ x1 x2 x3 x4 : ZPhi,
          ZPhi.add (ZPhi.add x1 x2) (ZPhi.add x3 x4) = ZPhi.add (ZPhi.add x1 x3) (ZPhi.add x2 x4) := by
        intro x1 x2 x3 x4; let env : Nat → ZPhi := fun | 0 => x1 | 1 => x2 | 2 => x3 | _ => x4
        exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
          (pa (pa (pv 0) (pv 1)) (pa (pv 2) (pv 3))) (pa (pa (pv 0) (pv 2)) (pa (pv 1) (pv 3))) rfl
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hs _ _ _ _) (hs _ _ _ _) (hs _ _ _ _) (hs _ _ _ _)
    -- Dual-basis identity on all 5 seed cells for ALL y : Q4ZPhi (fast zero-dot-overhead basis rfls + linearity)
    have hseed_dual_basis : ∀ r : Nat, ∀ y : Q4ZPhi, seedDualBasisEval r y = Q4ZPhi.scaleInt 2 y := by
      let e0 : Q4ZPhi := { w := ZPhi.one, x := ZPhi.zero, y := ZPhi.zero, z := ZPhi.zero }
      let e1 : Q4ZPhi := { w := ZPhi.zero, x := ZPhi.one, y := ZPhi.zero, z := ZPhi.zero }
      let e2 : Q4ZPhi := { w := ZPhi.zero, x := ZPhi.zero, y := ZPhi.one, z := ZPhi.zero }
      let e3 : Q4ZPhi := { w := ZPhi.zero, x := ZPhi.zero, y := ZPhi.zero, z := ZPhi.one }
      have hdot_e : ∀ s : Q4ZPhi,
          Q4ZPhi.dot e0 s = s.w ∧ Q4ZPhi.dot e1 s = s.x ∧ Q4ZPhi.dot e2 s = s.y ∧ Q4ZPhi.dot e3 s = s.z := by
        intro s
        let env : Nat → ZPhi := fun | 0 => s.w | 1 => s.x | 2 => s.y | _ => s.z
        exact ⟨Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pa (pa (pm (pl 1) (pv 0)) (pm (pl 0) (pv 1))) (pa (pm (pl 0) (pv 2)) (pm (pl 0) (pv 3)))) (pv 0) rfl,
               Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pa (pa (pm (pl 0) (pv 0)) (pm (pl 1) (pv 1))) (pa (pm (pl 0) (pv 2)) (pm (pl 0) (pv 3)))) (pv 1) rfl,
               Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pa (pa (pm (pl 0) (pv 0)) (pm (pl 0) (pv 1))) (pa (pm (pl 1) (pv 2)) (pm (pl 0) (pv 3)))) (pv 2) rfl,
               Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pa (pa (pm (pl 0) (pv 0)) (pm (pl 0) (pv 1))) (pa (pm (pl 0) (pv 2)) (pm (pl 1) (pv 3)))) (pv 3) rfl⟩
      have hbasis_step : ∀ r0 : Nat,
          Q4ZPhi.add (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 0).w) (seedCellAt r0).a)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 1).w) (seedCellAt r0).b))
                     (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 2).w) (seedCellAt r0).c)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 3).w) (seedCellAt r0).d)) =
            Q4ZPhi.scaleInt 2 e0 →
          Q4ZPhi.add (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 0).x) (seedCellAt r0).a)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 1).x) (seedCellAt r0).b))
                     (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 2).x) (seedCellAt r0).c)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 3).x) (seedCellAt r0).d)) =
            Q4ZPhi.scaleInt 2 e1 →
          Q4ZPhi.add (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 0).y) (seedCellAt r0).a)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 1).y) (seedCellAt r0).b))
                     (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 2).y) (seedCellAt r0).c)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 3).y) (seedCellAt r0).d)) =
            Q4ZPhi.scaleInt 2 e2 →
          Q4ZPhi.add (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 0).z) (seedCellAt r0).a)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 1).z) (seedCellAt r0).b))
                     (Q4ZPhi.add (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 2).z) (seedCellAt r0).c)
                                 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (seedFaceDiff r0 3).z) (seedCellAt r0).d)) =
            Q4ZPhi.scaleInt 2 e3 →
          seedDualBasisEval r0 e0 = Q4ZPhi.scaleInt 2 e0 ∧
          seedDualBasisEval r0 e1 = Q4ZPhi.scaleInt 2 e1 ∧
          seedDualBasisEval r0 e2 = Q4ZPhi.scaleInt 2 e2 ∧
          seedDualBasisEval r0 e3 = Q4ZPhi.scaleInt 2 e3 := by
        intro r0 h0 h1 h2 h3
        unfold seedDualBasisEval
        rw [(hdot_e _).1, (hdot_e _).1, (hdot_e _).1, (hdot_e _).1,
            (hdot_e _).2.1, (hdot_e _).2.1, (hdot_e _).2.1, (hdot_e _).2.1,
            (hdot_e _).2.2.1, (hdot_e _).2.2.1, (hdot_e _).2.2.1, (hdot_e _).2.2.1,
            (hdot_e _).2.2.2, (hdot_e _).2.2.2, (hdot_e _).2.2.2, (hdot_e _).2.2.2]
        exact ⟨h0, h1, h2, h3⟩
      have hbasis_r : ∀ r : Nat,
          seedDualBasisEval r e0 = Q4ZPhi.scaleInt 2 e0 ∧
          seedDualBasisEval r e1 = Q4ZPhi.scaleInt 2 e1 ∧
          seedDualBasisEval r e2 = Q4ZPhi.scaleInt 2 e2 ∧
          seedDualBasisEval r e3 = Q4ZPhi.scaleInt 2 e3 := by
        intro r; match r with
        | 0 => exact hbasis_step 0 rfl rfl rfl rfl
        | 1 => exact hbasis_step 1 rfl rfl rfl rfl
        | 2 => exact hbasis_step 2 rfl rfl rfl rfl
        | 3 => exact hbasis_step 3 rfl rfl rfl rfl
        | _ + 4 =>
          change seedDualBasisEval 4 e0 = Q4ZPhi.scaleInt 2 e0 ∧
                 seedDualBasisEval 4 e1 = Q4ZPhi.scaleInt 2 e1 ∧
                 seedDualBasisEval 4 e2 = Q4ZPhi.scaleInt 2 e2 ∧
                 seedDualBasisEval 4 e3 = Q4ZPhi.scaleInt 2 e3
          exact hbasis_step 4 rfl rfl rfl rfl
      have hlin_add : ∀ r : Nat, ∀ p q : Q4ZPhi,
          seedDualBasisEval r (Q4ZPhi.add p q) = Q4ZPhi.add (seedDualBasisEval r p) (seedDualBasisEval r q) := by
        intro r p q
        unfold seedDualBasisEval
        rw [hdot_add_l, hdot_add_l, hdot_add_l, hdot_add_l,
            (zphi_ring_laws_and_golden_identity _ _ _).2.2.2.2.1,
            (zphi_ring_laws_and_golden_identity _ _ _).2.2.2.2.1,
            (zphi_ring_laws_and_golden_identity _ _ _).2.2.2.2.1,
            (zphi_ring_laws_and_golden_identity _ _ _).2.2.2.2.1,
            hscaleZPhi_add_l, hscaleZPhi_add_l, hscaleZPhi_add_l, hscaleZPhi_add_l,
            hq4_add4_swap (Q4ZPhi.scaleZPhi _ (seedCellAt r).a),
            hq4_add4_swap (Q4ZPhi.scaleZPhi _ (seedCellAt r).c),
            hq4_add4_swap]
      have hlin_sc : ∀ r : Nat, ∀ t : ZPhi, ∀ p : Q4ZPhi,
          seedDualBasisEval r (Q4ZPhi.scaleZPhi t p) = Q4ZPhi.scaleZPhi t (seedDualBasisEval r p) := by
        intro r t p
        have hma : ∀ a b : ZPhi, ZPhi.mul a (ZPhi.mul t b) = ZPhi.mul t (ZPhi.mul a b) := by
          intro a b; let env : Nat → ZPhi := fun | 0 => a | 1 => t | _ => b
          exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pm (pv 0) (pm (pv 1) (pv 2))) (pm (pv 1) (pm (pv 0) (pv 2))) rfl
        unfold seedDualBasisEval
        rw [hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l,
            hma, hma, hma, hma,
            hscaleZPhi_mul t, hscaleZPhi_mul t, hscaleZPhi_mul t, hscaleZPhi_mul t,
            hscaleZPhi_add_r t, hscaleZPhi_add_r t, hscaleZPhi_add_r t]
      intro r y
      have hy_decomp : y = Q4ZPhi.add
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi y.w e0) (Q4ZPhi.scaleZPhi y.x e1))
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi y.y e2) (Q4ZPhi.scaleZPhi y.z e3)) := by
        let env : Nat → ZPhi := fun | 0 => y.w | 1 => y.x | 2 => y.y | _ => y.z
        cases y
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pv 0)
            (pa (pa (pm (pv 0) (pl 1)) (pm (pv 1) (pl 0))) (pa (pm (pv 2) (pl 0)) (pm (pv 3) (pl 0)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pv 1)
            (pa (pa (pm (pv 0) (pl 0)) (pm (pv 1) (pl 1))) (pa (pm (pv 2) (pl 0)) (pm (pv 3) (pl 0)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pv 2)
            (pa (pa (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pa (pm (pv 2) (pl 1)) (pm (pv 3) (pl 0)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env (pv 3)
            (pa (pa (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pa (pm (pv 2) (pl 0)) (pm (pv 3) (pl 1)))) rfl)
      rcases hbasis_r r with ⟨he0, he1, he2, he3⟩
      conv => lhs; rw [hy_decomp]
      rw [hlin_add, hlin_add, hlin_add, hlin_sc, hlin_sc, hlin_sc, hlin_sc,
          he0, he1, he2, he3,
          ← hscaleInt_scaleZPhi, ← hscaleInt_scaleZPhi, ← hscaleInt_scaleZPhi, ← hscaleInt_scaleZPhi,
          ← hscaleInt_add, ← hscaleInt_add, ← hscaleInt_add, ← hy_decomp]
    -- Cone covering lemma: if 2*x = c0*w0 + c1*w1 + c2*w2 + c3*w3 on a regular tetrahedron with c0 >= c1,c2,c3 >= 0,
    -- then 8 * <x, w0>^2 >= (2 + 3*phi) * ||x||^2 * ||w0||^2!
    have hcone_max : ∀ x w0 w1 w2 w3 : Q4ZPhi, ∀ c0 c1 c2 c3 : ZPhi,
        Q4ZPhi.scaleInt 2 x = Q4ZPhi.add
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi c0 w0) (Q4ZPhi.scaleZPhi c1 w1))
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi c2 w2) (Q4ZPhi.scaleZPhi c3 w3)) →
        Q4ZPhi.normSq w0 = { a := 4, b := 0 } → Q4ZPhi.normSq w1 = { a := 4, b := 0 } →
        Q4ZPhi.normSq w2 = { a := 4, b := 0 } → Q4ZPhi.normSq w3 = { a := 4, b := 0 } →
        Q4ZPhi.dot w0 w1 = { a := 0, b := 2 } → Q4ZPhi.dot w0 w2 = { a := 0, b := 2 } →
        Q4ZPhi.dot w0 w3 = { a := 0, b := 2 } → Q4ZPhi.dot w1 w2 = { a := 0, b := 2 } →
        Q4ZPhi.dot w1 w3 = { a := 0, b := 2 } → Q4ZPhi.dot w2 w3 = { a := 0, b := 2 } →
        ZPhiNonneg c0 → ZPhiNonneg c1 → ZPhiNonneg c2 → ZPhiNonneg c3 →
        ZPhiLe c1 c0 → ZPhiLe c2 c0 → ZPhiLe c3 c0 →
        ZPhiNonneg (ZPhi.sub
          (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
          (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0)))) := by
      intro x w0 w1 w2 w3 c0 c1 c2 c3 h2x hn0 hn1 hn2 hn3 hd01 hd02 hd03 hd12 hd13 hd23
        hc0 hc1 hc2 hc3 hle1 hle2 hle3
      let S := ZPhi.add (ZPhi.add c0 c1) (ZPhi.add c2 c3)
      let Q := ZPhi.add (ZPhi.add (ZPhi.mul c0 c0) (ZPhi.mul c1 c1))
                        (ZPhi.add (ZPhi.mul c2 c2) (ZPhi.mul c3 c3))
      let D := ZPhi.scale 2 (ZPhi.add (ZPhi.mul { a := 2, b := -1 } c0) (ZPhi.mul { a := 0, b := 1 } S))
      let N := ZPhi.scale 2 (ZPhi.add (ZPhi.mul { a := 2, b := -1 } Q) (ZPhi.mul { a := 0, b := 1 } (ZPhi.mul S S)))
      have hD_eq : ZPhi.scale 2 (Q4ZPhi.dot x w0) = D := by
        rw [← hdot_scaleInt_l, h2x, hdot_add_l, hdot_add_l, hdot_add_l,
            hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l]
        have hw00 : Q4ZPhi.dot w0 w0 = { a := 4, b := 0 } := hn0
        rw [hw00, hdot_comm w1 w0, hd01, hdot_comm w2 w0, hd02, hdot_comm w3 w0, hd03]
        have hcd : ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 4, b := 0 }) (ZPhi.mul c1 { a := 0, b := 2 }))
                            (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 })) =
                   ZPhi.add (ZPhi.mul (ZPhi.sub { a := 4, b := 0 } { a := 0, b := 2 }) c0) (ZPhi.mul { a := 0, b := 2 } S) :=
          Coxeter600CellHopfEpiJEPA.Poly.cring_cone_D zphiCRing c0 c1 c2 c3 { a := 4, b := 0 } { a := 0, b := 2 }
        change ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 4, b := 0 }) (ZPhi.mul c1 { a := 0, b := 2 }))
                        (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 })) =
               ZPhi.scale 2 (ZPhi.add (ZPhi.mul { a := 2, b := -1 } c0) (ZPhi.mul { a := 0, b := 1 } S))
        have h1 : ZPhi.sub { a := 4, b := 0 } { a := 0, b := 2 } = ZPhi.scale 2 { a := 2, b := -1 } := rfl
        have h2 : ({ a := 0, b := 2 } : ZPhi) = ZPhi.scale 2 { a := 0, b := 1 } := rfl
        rw [hcd, h1, h2, hscale_mul_l, hscale_mul_l, ← hscale_add]
      have hN_eq : ZPhi.scale 4 (Q4ZPhi.normSq x) = N := by
        have h4n : ZPhi.scale 4 (Q4ZPhi.normSq x) = Q4ZPhi.normSq (Q4ZPhi.scaleInt 2 x) := by
          unfold Q4ZPhi.normSq; rw [hdot_scaleInt_l, hdot_scaleInt_r, hscale_mul_k]; rfl
        rw [h4n, h2x]; unfold Q4ZPhi.normSq
        have hdot_add_r : ∀ p q r : Q4ZPhi,
            Q4ZPhi.dot p (Q4ZPhi.add q r) = ZPhi.add (Q4ZPhi.dot p q) (Q4ZPhi.dot p r) := by
          intro p q r; rw [hdot_comm, hdot_add_l, hdot_comm q p, hdot_comm r p]
        have hdot_sc_r : ∀ s : ZPhi, ∀ p q : Q4ZPhi,
            Q4ZPhi.dot p (Q4ZPhi.scaleZPhi s q) = ZPhi.mul s (Q4ZPhi.dot p q) := by
          intro s p q; rw [hdot_comm, hdot_scaleZPhi_l, hdot_comm]
        rw [hdot_add_l, hdot_add_l, hdot_add_l,
            hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l, hdot_scaleZPhi_l,
            hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r,
            hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r, hdot_add_r,
            hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r,
            hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r, hdot_sc_r]
        have hw00 : Q4ZPhi.dot w0 w0 = { a := 4, b := 0 } := hn0
        have hw11 : Q4ZPhi.dot w1 w1 = { a := 4, b := 0 } := hn1
        have hw22 : Q4ZPhi.dot w2 w2 = { a := 4, b := 0 } := hn2
        have hw33 : Q4ZPhi.dot w3 w3 = { a := 4, b := 0 } := hn3
        rw [hw00, hw11, hw22, hw33, hd01, hd02, hd03, hd12, hd13, hd23,
            hdot_comm w1 w0, hd01, hdot_comm w2 w0, hd02, hdot_comm w3 w0, hd03,
            hdot_comm w2 w1, hd12, hdot_comm w3 w1, hd13, hdot_comm w3 w2, hd23]
        have hcn : ZPhi.add (ZPhi.add (ZPhi.mul c0 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 4, b := 0 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 }))))
                                      (ZPhi.mul c1 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 4, b := 0 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 })))))
                            (ZPhi.add (ZPhi.mul c2 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 4, b := 0 }) (ZPhi.mul c3 { a := 0, b := 2 }))))
                                      (ZPhi.mul c3 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 4, b := 0 }))))) =
                   ZPhi.add (ZPhi.mul (ZPhi.sub { a := 4, b := 0 } { a := 0, b := 2 }) Q) (ZPhi.mul { a := 0, b := 2 } (ZPhi.mul S S)) :=
          Coxeter600CellHopfEpiJEPA.Poly.cring_cone_N zphiCRing c0 c1 c2 c3 { a := 4, b := 0 } { a := 0, b := 2 }
        change ZPhi.add (ZPhi.add (ZPhi.mul c0 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 4, b := 0 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 }))))
                                  (ZPhi.mul c1 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 4, b := 0 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 0, b := 2 })))))
                        (ZPhi.add (ZPhi.mul c2 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 4, b := 0 }) (ZPhi.mul c3 { a := 0, b := 2 }))))
                                  (ZPhi.mul c3 (ZPhi.add (ZPhi.add (ZPhi.mul c0 { a := 0, b := 2 }) (ZPhi.mul c1 { a := 0, b := 2 })) (ZPhi.add (ZPhi.mul c2 { a := 0, b := 2 }) (ZPhi.mul c3 { a := 4, b := 0 }))))) =
               ZPhi.scale 2 (ZPhi.add (ZPhi.mul { a := 2, b := -1 } Q) (ZPhi.mul { a := 0, b := 1 } (ZPhi.mul S S)))
        have h1 : ZPhi.sub { a := 4, b := 0 } { a := 0, b := 2 } = ZPhi.scale 2 { a := 2, b := -1 } := rfl
        have h2 : ({ a := 0, b := 2 } : ZPhi) = ZPhi.scale 2 { a := 0, b := 1 } := rfl
        rw [hcn, h1, h2, hscale_mul_l, hscale_mul_l, ← hscale_add]
      have hcone_id :
          ZPhi.sub (ZPhi.scale 8 (ZPhi.mul D D)) (ZPhi.scale 4 (ZPhi.mul { a := 2, b := 3 } N)) =
          ZPhi.add
            (ZPhi.scale 8 (ZPhi.mul { a := 1, b := 1 } (ZPhi.sub (ZPhi.mul c0 S) Q)))
            (ZPhi.scale 4 (ZPhi.mul (ZPhi.mul { a := 2, b := -1 } D) (ZPhi.sub (ZPhi.scale 4 c0) S))) := by
        let ienv : Nat → Int := fun
          | 0 => c0.a | 1 => c0.b | 2 => S.a | 3 => S.b | 4 => Q.a | _ => Q.b
        have hid := Coxeter600CellHopfEpiJEPA.Poly.zp_cone_covering_identity ienv
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk hid.1 hid.2
      have hnn_S : ZPhiNonneg S := hznn_add _ _ (hznn_add _ _ hc0 hc1) (hznn_add _ _ hc2 hc3)
      have hnn_2mp : ZPhiNonneg { a := 2, b := -1 } :=
        Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 3) rfl,
                        Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 1) rfl,
                        Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 4) rfl⟩)
      have hnn_phi : ZPhiNonneg { a := 0, b := 1 } :=
        Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 1) rfl, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 1) rfl⟩
      have hnn_phi2 : ZPhiNonneg { a := 1, b := 1 } :=
        Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 3) rfl, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 1) rfl⟩
      have hnn_scale : ∀ k : Int, 0 ≤ k → ∀ z : ZPhi, ZPhiNonneg z → ZPhiNonneg (ZPhi.scale k z) := by
        intro k hk z hz
        have hx : k * (2 * z.a + z.b) = 2 * (k * z.a) + k * z.b := by
          let e : Nat → Int := fun | 0 => k | 1 => z.a | _ => z.b
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pm (pv 0) (pa (pm (pl 2) (pv 1)) (pv 2)))
            (pa (pm (pl 2) (pm (pv 0) (pv 1))) (pm (pv 0) (pv 2))) rfl
        have hsc := Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_scale_nonneg hk hz
        rw [hx] at hsc; exact hsc
      have hnn_D : ZPhiNonneg D :=
        hnn_scale 2 (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 2) rfl) _
          (hznn_add _ _ (hznn_mul _ _ hnn_2mp hc0) (hznn_mul _ _ hnn_phi hnn_S))
      have hnn_mSQ : ZPhiNonneg (ZPhi.sub (ZPhi.mul c0 S) Q) := by
        have heq : ZPhi.sub (ZPhi.mul c0 S) Q =
            ZPhi.add (ZPhi.mul c1 (ZPhi.sub c0 c1))
              (ZPhi.add (ZPhi.mul c2 (ZPhi.sub c0 c2)) (ZPhi.mul c3 (ZPhi.sub c0 c3))) := by
          let env : Nat → ZPhi := fun | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
          exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
            (ps (pm (pv 0) (pa (pa (pv 0) (pv 1)) (pa (pv 2) (pv 3))))
                (pa (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) (pa (pm (pv 2) (pv 2)) (pm (pv 3) (pv 3)))))
            (pa (pm (pv 1) (ps (pv 0) (pv 1))) (pa (pm (pv 2) (ps (pv 0) (pv 2))) (pm (pv 3) (ps (pv 0) (pv 3))))) rfl
        rw [heq]
        exact hznn_add _ _ (hznn_mul _ _ hc1 hle1) (hznn_add _ _ (hznn_mul _ _ hc2 hle2) (hznn_mul _ _ hc3 hle3))
      have hnn_4mS : ZPhiNonneg (ZPhi.sub (ZPhi.scale 4 c0) S) := by
        have heq : ZPhi.sub (ZPhi.scale 4 c0) S =
            ZPhi.add (ZPhi.sub c0 c1) (ZPhi.add (ZPhi.sub c0 c2) (ZPhi.sub c0 c3)) := by
          let env : Nat → ZPhi := fun | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
          rw [← hsc_int_zphi 4 c0]
          have h4 : ({ a := 4, b := 0 } : ZPhi) = ZPhi.add (ZPhi.add zphiCRing.one zphiCRing.one) (ZPhi.add zphiCRing.one zphiCRing.one) := rfl
          rw [h4]
          exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
            (ps (pm (pa (pa (pl 1) (pl 1)) (pa (pl 1) (pl 1))) (pv 0)) (pa (pa (pv 0) (pv 1)) (pa (pv 2) (pv 3))))
            (pa (ps (pv 0) (pv 1)) (pa (ps (pv 0) (pv 2)) (ps (pv 0) (pv 3)))) rfl
        rw [heq]
        exact hznn_add _ _ hle1 (hznn_add _ _ hle2 hle3)
      have hnn_lhs : ZPhiNonneg (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul D D)) (ZPhi.scale 4 (ZPhi.mul { a := 2, b := 3 } N))) := by
        rw [hcone_id]
        exact hznn_add _ _
          (hnn_scale 8 (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 8) rfl) _ (hznn_mul _ _ hnn_phi2 hnn_mSQ))
          (hnn_scale 4 (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 4) rfl) _ (hznn_mul _ _ (hznn_mul _ _ hnn_2mp hnn_D) hnn_4mS))
      have hscale4_target :
          ZPhi.scale 4 (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
            (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0)))) =
          ZPhi.sub (ZPhi.scale 8 (ZPhi.mul D D)) (ZPhi.scale 4 (ZPhi.mul { a := 2, b := 3 } N)) := by
        rw [← hD_eq, ← hN_eq, hn0,
            hscale_mul_l, hscale_mul_r, hscale_mul_k, hscale_mul_k,
            hscale_sub, hscale_mul_k, hscale_mul_r,
            (zphi_ring_laws_and_golden_identity (Q4ZPhi.normSq x) { a := 4, b := 0 } ZPhi.zero).2.2.1,
            hsc_int_zphi 4 (Q4ZPhi.normSq x), hscale_mul_r]
        rfl
      rw [← hscale4_target] at hnn_lhs
      have hx4 : 2 * (ZPhi.scale 4 (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
                    (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0))))).a +
                 (ZPhi.scale 4 (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
                    (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0))))).b =
          4 * (2 * (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
                    (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0)))).a +
               (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
                    (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0)))).b) := by
        let t := ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x w0) (Q4ZPhi.dot x w0)))
                          (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq w0)))
        let e : Nat → Int := fun | 0 => t.a | _ => t.b
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pm (pl 2) (pm (pl 4) (pv 0))) (pm (pl 4) (pv 1)))
          (pm (pl 4) (pa (pm (pl 2) (pv 0)) (pv 1))) rfl
      unfold ZPhiNonneg at hnn_lhs ⊢
      rw [hx4] at hnn_lhs
      exact Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_of_scale_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) hnn_lhs
    -- Helper: pick max among 4 vertices of a regular tetrahedron
    have hcone_pick4 : ∀ x v0 v1 v2 v3 : Q4ZPhi, ∀ b0 b1 b2 b3 : ZPhi,
        v0 ∈ v120Verts → v1 ∈ v120Verts → v2 ∈ v120Verts → v3 ∈ v120Verts →
        Q4ZPhi.scaleInt 2 x = Q4ZPhi.add
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi b0 v0) (Q4ZPhi.scaleZPhi b1 v1))
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi b2 v2) (Q4ZPhi.scaleZPhi b3 v3)) →
        Q4ZPhi.dot v0 v1 = { a := 0, b := 2 } → Q4ZPhi.dot v0 v2 = { a := 0, b := 2 } →
        Q4ZPhi.dot v0 v3 = { a := 0, b := 2 } → Q4ZPhi.dot v1 v2 = { a := 0, b := 2 } →
        Q4ZPhi.dot v1 v3 = { a := 0, b := 2 } → Q4ZPhi.dot v2 v3 = { a := 0, b := 2 } →
        ZPhiNonneg b0 → ZPhiNonneg b1 → ZPhiNonneg b2 → ZPhiNonneg b3 →
        ∃ v : Q4ZPhi, v ∈ v120Verts ∧
          ZPhiNonneg (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x v) (Q4ZPhi.dot x v)))
            (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq v)))) := by
      intro x v0 v1 v2 v3 b0 b1 b2 b3 hv0 hv1 hv2 hv3 h2x d01 d02 d03 d12 d13 d23 hb0 hb1 hb2 hb3
      have hn0 := hnorm_mem v0 hv0; have hn1 := hnorm_mem v1 hv1
      have hn2 := hnorm_mem v2 hv2; have hn3 := hnorm_mem v3 hv3
      have hcmp : ∀ a b : ZPhi, ZPhiLe a b ∨ ZPhiLe b a := fun a b =>
        match h : ZPhi.leBool a b with
        | true => Or.inl (hzle_true a b h)
        | false => Or.inr (hzle_false a b h)
      have hmax4 : (ZPhiLe b1 b0 ∧ ZPhiLe b2 b0 ∧ ZPhiLe b3 b0) ∨
                   (ZPhiLe b0 b1 ∧ ZPhiLe b2 b1 ∧ ZPhiLe b3 b1) ∨
                   (ZPhiLe b0 b2 ∧ ZPhiLe b1 b2 ∧ ZPhiLe b3 b2) ∨
                   (ZPhiLe b0 b3 ∧ ZPhiLe b1 b3 ∧ ZPhiLe b2 b3) := by
        rcases hcmp b0 b1 with h01 | h10
        · rcases hcmp b2 b3 with h23 | h32
          · rcases hcmp b1 b3 with h13 | h31
            · exact Or.inr (Or.inr (Or.inr ⟨hzle_trans _ _ _ h01 h13, h13, h23⟩))
            · exact Or.inr (Or.inl ⟨h01, hzle_trans _ _ _ h23 h31, h31⟩)
          · rcases hcmp b1 b2 with h12 | h21
            · exact Or.inr (Or.inr (Or.inl ⟨hzle_trans _ _ _ h01 h12, h12, h32⟩))
            · exact Or.inr (Or.inl ⟨h01, h21, hzle_trans _ _ _ h32 h21⟩)
        · rcases hcmp b2 b3 with h23 | h32
          · rcases hcmp b0 b3 with h03 | h30
            · exact Or.inr (Or.inr (Or.inr ⟨h03, hzle_trans _ _ _ h10 h03, h23⟩))
            · exact Or.inl ⟨h10, hzle_trans _ _ _ h23 h30, h30⟩
          · rcases hcmp b0 b2 with h02 | h20
            · exact Or.inr (Or.inr (Or.inl ⟨h02, hzle_trans _ _ _ h10 h02, h32⟩))
            · exact Or.inl ⟨h10, h20, hzle_trans _ _ _ h32 h20⟩
      rcases hmax4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨v0, hv0, hcone_max x v0 v1 v2 v3 b0 b1 b2 b3 h2x hn0 hn1 hn2 hn3 d01 d02 d03 d12 d13 d23 hb0 hb1 hb2 hb3 h1 h2 h3⟩
      · refine ⟨v1, hv1, hcone_max x v1 v0 v2 v3 b1 b0 b2 b3 ?_ hn1 hn0 hn2 hn3
          (by rw [hdot_comm]; exact d01) d12 d13 d02 d03 d23 hb1 hb0 hb2 hb3 h1 h2 h3⟩
        rw [h2x, hq4_add_comm (Q4ZPhi.scaleZPhi b0 v0)]
      · refine ⟨v2, hv2, hcone_max x v2 v3 v0 v1 b2 b3 b0 b1 ?_ hn2 hn3 hn0 hn1
          d23 (by rw [hdot_comm]; exact d02) (by rw [hdot_comm]; exact d12) (by rw [hdot_comm]; exact d03) (by rw [hdot_comm]; exact d13) d01
          hb2 hb3 hb0 hb1 h3 h1 h2⟩
        rw [h2x, hq4_add_comm (Q4ZPhi.add (Q4ZPhi.scaleZPhi b0 v0) _)]
      · refine ⟨v3, hv3, hcone_max x v3 v2 v1 v0 b3 b2 b1 b0 ?_ hn3 hn2 hn1 hn0
          (by rw [hdot_comm]; exact d23) (by rw [hdot_comm]; exact d13) (by rw [hdot_comm]; exact d03)
          (by rw [hdot_comm]; exact d12) (by rw [hdot_comm]; exact d02) (by rw [hdot_comm]; exact d01)
          hb3 hb2 hb1 hb0 h3 h2 h1⟩
        rw [h2x, hq4_add_comm (Q4ZPhi.add (Q4ZPhi.scaleZPhi b0 v0) _), hq4_add_comm (Q4ZPhi.scaleZPhi b2 v2), hq4_add_comm (Q4ZPhi.scaleZPhi b0 v0)]
    -- Neighbor membership helper: cellLeftMul (qmulHalf g h) (seedCellAt r') ∈ v600Cells
    have hcell_mem_v600 : ∀ r' : Nat, ∀ g' : Q4ZPhi, g' ∈ v120Verts →
        cellLeftMul g' (seedCellAt r') ∈ v600Cells := by
      intro r' g' hg'
      unfold v600Cells v600Cells0 v600Cells1 v600Cells2 v600Cells3 v600Cells4
      match r' with
      | 0 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem _ hg'))))
      | 1 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem _ hg'))))
      | 2 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem _ hg')))
      | 3 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_left _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem _ hg'))
      | _ + 4 => exact Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_right _ (Coxeter600CellHopfEpiJEPA.Poly.list_mem_map_of_mem _ hg')
    have hnbr_shift_mem : ∀ r k : Nat, (seedNbrShift r k).1 ∈ v120Verts := by
      intro r k
      match r, k with
      | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
      | 1, 0 | 1, 1 | 1, 2 | 1, _ + 3
      | 2, 0 | 2, 1 | 2, 2 | 2, _ + 3
      | 3, 0 | 3, 1 | 3, 2 | 3, _ + 3
      | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, _ + 3 => exact (hiff_v120 _).mp rfl
    have hseed0_in_v600 : seedCell0 ∈ v600Cells := by
      have h0eq : cellLeftMul v0Cell seedCell0 = seedCell0 := rfl
      rw [← h0eq]
      exact hcell_mem_v600 0 v0Cell (List.Mem.head _)
    have hface_diff_eq : ∀ r k : Nat,
        seedFaceDiff r k =
        Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf (seedNbrShift r k).1 (seedCenterAt (seedNbrShift r k).2)) := by
      have hsub_v0 : ∀ r k : Nat,
          (seedNbrShift r k).1 = v0Cell →
          seedFaceDiff r k = Q4ZPhi.sub (seedCenterAt r) (seedCenterAt (seedNbrShift r k).2) →
          seedFaceDiff r k =
            Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf (seedNbrShift r k).1 (seedCenterAt (seedNbrShift r k).2)) := by
        intro r k hv0 hs; rw [hv0, hqmulHalf_v0]; exact hs
      have hsub_2 : ∀ r k : Nat,
          Q4ZPhi.scaleInt 2 (seedFaceDiff r k) =
            Q4ZPhi.sub (Q4ZPhi.scaleInt 2 (seedCenterAt r))
                       (Q4ZPhi.qmul (seedNbrShift r k).1 (seedCenterAt (seedNbrShift r k).2)) →
          seedFaceDiff r k =
            Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf (seedNbrShift r k).1 (seedCenterAt (seedNbrShift r k).2)) := by
        intro r k h2eq
        apply hcancel_pos 2 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl)
        rw [h2eq, hscaleInt_sub,
            hscale2_qmulHalf (seedNbrShift r k).1 (seedCenterAt (seedNbrShift r k).2)
              (hseed_left_dual (seedNbrShift r k).2 (seedNbrShift r k).1 (hnbr_shift_mem r k)).1]
      intro r k
      match r, k with
      | 0, 0 => exact hsub_2 0 0 rfl
      | 0, 1 => exact hsub_2 0 1 rfl
      | 0, 2 => exact hsub_v0 0 2 rfl rfl
      | 0, _ + 3 => exact hsub_v0 0 3 rfl rfl
      | 1, 0 => exact hsub_2 1 0 rfl
      | 1, 1 => exact hsub_2 1 1 rfl
      | 1, 2 => exact hsub_v0 1 2 rfl rfl
      | 1, _ + 3 => exact hsub_v0 1 3 rfl rfl
      | 2, 0 => exact hsub_2 2 0 rfl
      | 2, 1 => exact hsub_2 2 1 rfl
      | 2, 2 => exact hsub_v0 2 2 rfl rfl
      | 2, _ + 3 => exact hsub_v0 2 3 rfl rfl
      | 3, 0 => exact hsub_2 3 0 rfl
      | 3, 1 => exact hsub_2 3 1 rfl
      | 3, 2 => exact hsub_v0 3 2 rfl rfl
      | 3, _ + 3 => exact hsub_v0 3 3 rfl rfl
      | _ + 4, 0 => exact hsub_2 4 0 rfl
      | _ + 4, 1 => exact hsub_2 4 1 rfl
      | _ + 4, 2 => exact hsub_v0 4 2 rfl rfl
      | _ + 4, _ + 3 => exact hsub_v0 4 3 rfl rfl
    -- Lift seed dual-basis identity to any cellLeftMul g (seedCellAt r) maximizing <x, cellDualCenter c>
    have hsolve_cell : ∀ x : Q4ZPhi, ∀ r : Nat, ∀ g : Q4ZPhi, g ∈ v120Verts →
        (∀ c : Cell4, c ∈ v600Cells → ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g (seedCellAt r))))) →
        ∃ v : Q4ZPhi, v ∈ v120Verts ∧
          ZPhiNonneg (ZPhi.sub (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot x v) (Q4ZPhi.dot x v)))
            (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq x) (Q4ZPhi.normSq v)))) := by
      intro x r g hg hmax
      have hng := hnorm_mem g hg
      have hphi2_nn : ZPhiNonneg { a := 1, b := 1 } :=
        Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 3) rfl, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 1) rfl⟩
      have hnbr_beta : ∀ k : Nat,
          let nb := seedNbrShift r k
          let α := ZPhi.sub (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g (seedCellAt r))))
                            (Q4ZPhi.dot x (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g nb.1) (seedCellAt nb.2))))
          ZPhiNonneg α ∧ Q4ZPhi.dot (Q4ZPhi.qmul (Q4ZPhi.conj g) x) (seedFaceDiff r k) = ZPhi.scale 2 α := by
        intro k
        let nb := seedNbrShift r k
        have hnb1 : nb.1 ∈ v120Verts := hnbr_shift_mem r k
        have hgh : Q4ZPhi.qmulHalf g nb.1 ∈ v120Verts := (hclos g nb.1 hg hnb1).2
        have hle := hmax _ (hcell_mem_v600 nb.2 _ hgh)
        refine ⟨hle, ?_⟩
        rw [hface_diff_eq r k]
        have hadj : Q4ZPhi.dot (Q4ZPhi.qmul (Q4ZPhi.conj g) x)
            (Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf nb.1 (seedCenterAt nb.2))) =
            Q4ZPhi.dot x (Q4ZPhi.qmul g (Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf nb.1 (seedCenterAt nb.2)))) := by
          let s := Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf nb.1 (seedCenterAt nb.2))
          rw [hdot_comm (Q4ZPhi.qmul (Q4ZPhi.conj g) x) s, hdot_comm x (Q4ZPhi.qmul g s)]
          let env : Nat → ZPhi := fun
            | 0 => g.w | 1 => g.x | 2 => g.y | 3 => g.z
            | 4 => s.w | 5 => s.x | 6 => s.y | 7 => s.z
            | 8 => x.w | 9 => x.x | 10 => x.y | _ => x.z
          exact (Coxeter600CellHopfEpiJEPA.Poly.cring_dot_qmul_adj zphiCRing env).symm
        have hqsub : Q4ZPhi.qmul g (Q4ZPhi.sub (seedCenterAt r) (Q4ZPhi.qmulHalf nb.1 (seedCenterAt nb.2))) =
            Q4ZPhi.scaleInt 2 (Q4ZPhi.sub (cellDualCenter (cellLeftMul g (seedCellAt r)))
              (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g nb.1) (seedCellAt nb.2)))) := by
          have hqmul_sub : ∀ p q : Q4ZPhi, Q4ZPhi.qmul g (Q4ZPhi.sub p q) = Q4ZPhi.sub (Q4ZPhi.qmul g p) (Q4ZPhi.qmul g q) := by
            intro p q
            have hsub_add : ∀ a b : Q4ZPhi, Q4ZPhi.sub a b = Q4ZPhi.add a (Q4ZPhi.scaleInt (-1) b) := by
              intro a b
              have hz : ∀ u v : ZPhi, ZPhi.sub u v = ZPhi.add u (ZPhi.scale (-1) v) := by
                intro u v; cases u with | mk ua ub => cases v with | mk va vb =>
                let e1 : Nat → Int := fun | 0 => ua | _ => va
                let e2 : Nat → Int := fun | 0 => ub | _ => vb
                exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
                  (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (ps (pv 0) (pv 1)) (pa (pv 0) (pm (pl (-1)) (pv 1))) rfl)
                  (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pv 0) (pv 1)) (pa (pv 0) (pm (pl (-1)) (pv 1))) rfl)
              exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hz _ _) (hz _ _) (hz _ _) (hz _ _)
            rw [hsub_add p q, hqmul_add_r, hqmul_scaleInt_r, ← hsub_add]
          rw [hqmul_sub, hscaleInt_sub, (hseed_left_dual r g hg).2, (hseed_left_dual nb.2 _ hgh).2]
          have h1eq : Q4ZPhi.scaleInt 2 (Q4ZPhi.qmulHalf g (seedCenterAt r)) = Q4ZPhi.qmul g (seedCenterAt r) :=
            hscale2_qmulHalf g (seedCenterAt r) (hseed_left_dual r g hg).1
          have h2eq : Q4ZPhi.scaleInt 2 (Q4ZPhi.qmulHalf (Q4ZPhi.qmulHalf g nb.1) (seedCenterAt nb.2)) =
              Q4ZPhi.qmul g (Q4ZPhi.qmulHalf nb.1 (seedCenterAt nb.2)) := by
            rw [hscale2_qmulHalf _ (seedCenterAt nb.2) (hseed_left_dual nb.2 _ hgh).1]
            apply hcancel_pos 2 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl)
            rw [← hqmul_scaleInt_l, ← hqmul_scaleInt_r,
                hscale2_qmulHalf g nb.1 (hclos g nb.1 hg hnb1).1,
                hscale2_qmulHalf nb.1 (seedCenterAt nb.2) (hseed_left_dual nb.2 nb.1 hnb1).1]
            exact hqmul_assoc g nb.1 (seedCenterAt nb.2)
          rw [h1eq, h2eq]
        rw [hadj, hqsub, hdot_scaleInt_r, hdot_sub_r]
      rcases hnbr_beta 0 with ⟨ha0, hda0⟩
      rcases hnbr_beta 1 with ⟨ha1, hda1⟩
      rcases hnbr_beta 2 with ⟨ha2, hda2⟩
      rcases hnbr_beta 3 with ⟨ha3, hda3⟩
      let y := Q4ZPhi.qmul (Q4ZPhi.conj g) x
      have hdb := congrArg (Q4ZPhi.qmul g) (hseed_dual_basis r y)
      have hlhs_8x : Q4ZPhi.qmul g (Q4ZPhi.scaleInt 2 y) = Q4ZPhi.scaleInt 8 x := by
        rw [hqmul_scaleInt_r]
        have hgcg : Q4ZPhi.qmul g (Q4ZPhi.qmul (Q4ZPhi.conj g) x) = Q4ZPhi.scaleInt 4 x := by
          rw [hqmul_conj_left, hng]
          unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hsc_int_zphi 4 _) (hsc_int_zphi 4 _) (hsc_int_zphi 4 _) (hsc_int_zphi 4 _)
        rw [hgcg, hscaleInt_mul]; rfl
      rw [hlhs_8x] at hdb
      rcases hseed_mem r with ⟨hsa, hsb, hsc, hsd⟩
      rcases hseed_valid_props r with ⟨hab, hac, had, hbc, hbd, hcd, _, _⟩
      let c := seedCellAt r
      let b0 := ZPhi.mul { a := 1, b := 1 } (ZPhi.sub (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g c)))
                  (Q4ZPhi.dot x (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g (seedNbrShift r 0).1) (seedCellAt (seedNbrShift r 0).2)))))
      let b1 := ZPhi.mul { a := 1, b := 1 } (ZPhi.sub (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g c)))
                  (Q4ZPhi.dot x (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g (seedNbrShift r 1).1) (seedCellAt (seedNbrShift r 1).2)))))
      let b2 := ZPhi.mul { a := 1, b := 1 } (ZPhi.sub (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g c)))
                  (Q4ZPhi.dot x (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g (seedNbrShift r 2).1) (seedCellAt (seedNbrShift r 2).2)))))
      let b3 := ZPhi.mul { a := 1, b := 1 } (ZPhi.sub (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g c)))
                  (Q4ZPhi.dot x (cellDualCenter (cellLeftMul (Q4ZPhi.qmulHalf g (seedNbrShift r 3).1) (seedCellAt (seedNbrShift r 3).2)))))
      have hterm : ∀ a0 : ZPhi, ∀ v : Q4ZPhi, v ∈ v120Verts →
          Q4ZPhi.qmul g (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } (ZPhi.scale 2 a0)) v) =
          Q4ZPhi.scaleInt 4 (Q4ZPhi.scaleZPhi (ZPhi.mul { a := 1, b := 1 } a0) (Q4ZPhi.qmulHalf g v)) := by
        intro a0 v hv
        have hscz : ∀ s : ZPhi, ∀ p : Q4ZPhi,
            Q4ZPhi.scaleZPhi (ZPhi.scale 2 s) p = Q4ZPhi.scaleInt 2 (Q4ZPhi.scaleZPhi s p) := by
          intro s p; unfold Q4ZPhi.scaleZPhi Q4ZPhi.scaleInt
          exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4ZPhi.mk (hscale_mul_l _ _ _) (hscale_mul_l _ _ _) (hscale_mul_l _ _ _) (hscale_mul_l _ _ _)
        rw [hqmul_scaleZPhi_r, hscale_mul_r, ← hscale2_qmulHalf g v (hclos g v hg hv).1,
            hscz, ← hscaleInt_scaleZPhi 2 _ (Q4ZPhi.qmulHalf g v), hscaleInt_mul]; rfl
      have h2x_eq : Q4ZPhi.scaleInt 2 x = Q4ZPhi.add
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi b0 (Q4ZPhi.qmulHalf g c.a)) (Q4ZPhi.scaleZPhi b1 (Q4ZPhi.qmulHalf g c.b)))
          (Q4ZPhi.add (Q4ZPhi.scaleZPhi b2 (Q4ZPhi.qmulHalf g c.c)) (Q4ZPhi.scaleZPhi b3 (Q4ZPhi.qmulHalf g c.d))) := by
        apply hcancel_pos 4 (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl)
        rw [hscaleInt_mul]
        change Q4ZPhi.scaleInt 8 x = _
        rw [← hdb]; unfold seedDualBasisEval
        rw [hqmul_add_r, hqmul_add_r, hqmul_add_r, hda0, hda1, hda2, hda3,
            hterm _ c.a hsa, hterm _ c.b hsb, hterm _ c.c hsc, hterm _ c.d hsd,
            ← hscaleInt_add, ← hscaleInt_add, ← hscaleInt_add]
      exact hcone_pick4 x (Q4ZPhi.qmulHalf g c.a) (Q4ZPhi.qmulHalf g c.b) (Q4ZPhi.qmulHalf g c.c) (Q4ZPhi.qmulHalf g c.d)
        b0 b1 b2 b3 (hclos g _ hg hsa).2 (hclos g _ hg hsb).2 (hclos g _ hg hsc).2 (hclos g _ hg hsd).2
        h2x_eq
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsa).1 (hclos g _ hg hsb).1]; exact hab)
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsa).1 (hclos g _ hg hsc).1]; exact hac)
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsa).1 (hclos g _ hg hsd).1]; exact had)
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsb).1 (hclos g _ hg hsc).1]; exact hbc)
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsb).1 (hclos g _ hg hsd).1]; exact hbd)
        (by rw [hdot_iso g _ _ hng (hclos g _ hg hsc).1 (hclos g _ hg hsd).1]; exact hcd)
        (hznn_mul _ _ hphi2_nn ha0) (hznn_mul _ _ hphi2_nn ha1)
        (hznn_mul _ _ hphi2_nn ha2) (hznn_mul _ _ hphi2_nn ha3)
    intro x
    rcases Coxeter600CellHopfEpiJEPA.Poly.listArgmaxAux_spec (fun c => Q4ZPhi.dot x (cellDualCenter c))
        ZPhi.leBool ZPhiLe hzle_refl hzle_trans hzle_true hzle_false seedCell0 v600Cells with
      ⟨hc_mem, _, hmax_all⟩
    have hc_in : Coxeter600CellHopfEpiJEPA.Poly.listArgmaxAux (fun c => Q4ZPhi.dot x (cellDualCenter c)) ZPhi.leBool seedCell0 v600Cells ∈ v600Cells := by
      rcases hc_mem with heq | hm
      · rw [heq]; exact hseed0_in_v600
      · exact hm
    unfold v600Cells at hc_in
    rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim hc_in with h0123 | h4
    · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h0123 with h012 | h3
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h012 with h01 | h2
        · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_append_elim h01 with h0 | h1
          · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h0 with ⟨g, hg, heq⟩
            exact hsolve_cell x 0 g hg (fun c hc => by
              change ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g seedCell0)))
              rw [heq]; exact hmax_all c hc)
          · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h1 with ⟨g, hg, heq⟩
            exact hsolve_cell x 1 g hg (fun c hc => by
              change ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g seedCell1)))
              rw [heq]; exact hmax_all c hc)
        · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h2 with ⟨g, hg, heq⟩
          exact hsolve_cell x 2 g hg (fun c hc => by
            change ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g seedCell2)))
            rw [heq]; exact hmax_all c hc)
      · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h3 with ⟨g, hg, heq⟩
        exact hsolve_cell x 3 g hg (fun c hc => by
          change ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g seedCell3)))
          rw [heq]; exact hmax_all c hc)
    · rcases Coxeter600CellHopfEpiJEPA.Poly.list_mem_of_mem_map h4 with ⟨g, hg, heq⟩
      exact hsolve_cell x 4 g hg (fun c hc => by
        change ZPhiLe (Q4ZPhi.dot x (cellDualCenter c)) (Q4ZPhi.dot x (cellDualCenter (cellLeftMul g seedCell4)))
        rw [heq]; exact hmax_all c hc)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwstar_all, hwstar_cnt, rfl,
    hv600Cells_len, hv600Verts_len, hcells_all_valid, hcells_map_verts, hv600Verts_nodup, hv600Verts_tight, hglobal_cov⟩

-- Theorem 6: Universal V120 covering-vs-packing obstruction in Z[phi] over all 600 dual centers V600, all 120 vertices V120,
-- arbitrary nonzero integer scalings k, and all rational thresholds p/q >= covV120Cos2HiNum / cos2BracketDen (8568/10000)
theorem v120_covering_strictly_exceeds_packing_obstruction
    (u v : Q4ZPhi) (hu : u ∈ v600Verts) (hv : v ∈ v120Verts) :
    ZPhiLe (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))
           (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v))) ∧
    ZPhiLe (ZPhi.mul { a := 2, b := -1 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
           (ZPhi.sub (ZPhi.mul { a := 4, b := 2 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                     (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))) ∧
    (∀ k : Int, k ≠ 0 →
      let uk := Q4ZPhi.scaleInt k u
      ZPhiPos (ZPhi.sub (ZPhi.mul { a := 4, b := 2 } (ZPhi.mul (Q4ZPhi.normSq uk) (Q4ZPhi.normSq v)))
                        (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot uk v) (Q4ZPhi.dot uk v))))) ∧
    (∀ p q : Nat, 0 < q → covV120Cos2HiNum * q ≤ cos2BracketDen * p →
      ZPhiPos (ZPhi.sub (ZPhi.scale (Int.ofNat p) (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                        (ZPhi.scale (Int.ofNat q) (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))) := by
  have hzb := fun a b => (zphi_ring_laws_and_golden_identity a b ZPhi.zero).2.2.2.2.2.2.2.2.2.2
  have hznn_add := fun a b => (zphi_ring_laws_and_golden_identity a b ZPhi.zero).2.2.2.2.2.2.1
  have hznn_mul := fun a b => (zphi_ring_laws_and_golden_identity a b ZPhi.zero).2.2.2.2.2.2.2.1
  have hznn_true := fun a => (zphi_ring_laws_and_golden_identity a ZPhi.zero ZPhi.zero).2.2.2.2.2.2.2.2.1
  rcases v120_cardinality_strata_and_unit_norm with
    ⟨_, _, _, _, _, _, _, hnorm_all, hanti_all, _, _, hiff_v120, _⟩
  rcases v120_tetrahedral_cell_and_circumcenter_covering_radius with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv600_tight, _⟩
  have hnorm_v : Q4ZPhi.normSq v = { a := 4, b := 0 } :=
    (hzb _ _).mp (Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hnorm_all v hv)
  have hneg_v : Q4ZPhi.neg v ∈ v120Verts := by
    have ha := Coxeter600CellHopfEpiJEPA.Poly.list_all_mem hanti_all v hv
    cases h1 : isV120Vert v with
    | false => rw [h1] at ha; cases ha
    | true =>
      rw [h1] at ha
      exact (hiff_v120 (Q4ZPhi.neg v)).mp ha
  rcases hv600_tight u hu with ⟨hnorm_u, hdot_all, _⟩
  have hdot_le_b : ZPhi.leBool (Q4ZPhi.dot u v) { a := 2, b := 2 } = true := hdot_all v hv
  have hdot_neg_le_b : ZPhi.leBool (Q4ZPhi.dot u (Q4ZPhi.neg v)) { a := 2, b := 2 } = true := hdot_all (Q4ZPhi.neg v) hneg_v
  have hsub_nn : ZPhiNonneg (ZPhi.sub { a := 2, b := 2 } (Q4ZPhi.dot u v)) := hznn_true _ hdot_le_b
  have hadd_nn : ZPhiNonneg (ZPhi.add { a := 2, b := 2 } (Q4ZPhi.dot u v)) := by
    have hneg_nn : ZPhiNonneg (ZPhi.sub { a := 2, b := 2 } (Q4ZPhi.dot u (Q4ZPhi.neg v))) := hznn_true _ hdot_neg_le_b
    have hdot_neg_eq : Q4ZPhi.dot u (Q4ZPhi.neg v) = ZPhi.neg (Q4ZPhi.dot u v) := by
      let env : Nat → Int := fun
        | 0 => u.w.a | 1 => u.w.b | 2 => u.x.a | 3 => u.x.b
        | 4 => u.y.a | 5 => u.y.b | 6 => u.z.a | 7 => u.z.b
        | 8 => v.w.a | 9 => v.w.b | 10 => v.x.a | 11 => v.x.b
        | 12 => v.y.a | 13 => v.y.b | 14 => v.z.a | _ => v.z.b
      have hma : ∀ a0 b0 c0 d0 : Int, a0 * (-c0) + b0 * (-d0) = -(a0 * c0 + b0 * d0) := by
        intro a0 b0 c0 d0
        let e : Nat → Int := fun | 0 => a0 | 1 => b0 | 2 => c0 | _ => d0
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pm (pv 0) (pn (pv 2))) (pm (pv 1) (pn (pv 3))))
          (pn (pa (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3)))) rfl
      have hmb : ∀ a0 b0 c0 d0 : Int, a0 * (-d0) + b0 * (-c0) + b0 * (-d0) = -(a0 * d0 + b0 * c0 + b0 * d0) := by
        intro a0 b0 c0 d0
        let e : Nat → Int := fun | 0 => a0 | 1 => b0 | 2 => c0 | _ => d0
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pa (pm (pv 0) (pn (pv 3))) (pm (pv 1) (pn (pv 2)))) (pm (pv 1) (pn (pv 3))))
          (pn (pa (pa (pm (pv 0) (pv 3)) (pm (pv 1) (pv 2))) (pm (pv 1) (pv 3)))) rfl
      have hm : ∀ p q : ZPhi, ZPhi.mul p (ZPhi.neg q) = ZPhi.neg (ZPhi.mul p q) := by
        intro p q
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk (hma p.a p.b q.a q.b) (hmb p.a p.b q.a q.b)
      have ha_neg : ∀ p q : ZPhi, ZPhi.add (ZPhi.neg p) (ZPhi.neg q) = ZPhi.neg (ZPhi.add p q) := by
        intro p q
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.int_neg_add p.a q.a).symm
          (Coxeter600CellHopfEpiJEPA.Poly.int_neg_add p.b q.b).symm
      unfold Q4ZPhi.dot Q4ZPhi.neg
      rw [hm u.w v.w, hm u.x v.x, hm u.y v.y, hm u.z v.z, ha_neg, ha_neg, ha_neg]
    have hsub_neg : ∀ c d : ZPhi, ZPhi.sub c (ZPhi.neg d) = ZPhi.add c d := by
      intro c d
      let e1 : Nat → Int := fun | 0 => c.a | _ => d.a
      let e2 : Nat → Int := fun | 0 => c.b | _ => d.b
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (ps (pv 0) (pn (pv 1))) (pa (pv 0) (pv 1)) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pv 0) (pn (pv 1))) (pa (pv 0) (pv 1)) rfl)
    rw [hdot_neg_eq, hsub_neg] at hneg_nn
    exact hneg_nn
  have hsq_bound_nn : ZPhiNonneg (ZPhi.sub { a := 8, b := 12 } (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))) := by
    have hprod := hznn_mul _ _ hsub_nn hadd_nn
    have hdiff_sq : ZPhi.mul (ZPhi.sub { a := 2, b := 2 } (Q4ZPhi.dot u v)) (ZPhi.add { a := 2, b := 2 } (Q4ZPhi.dot u v)) =
        ZPhi.sub { a := 8, b := 12 } (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)) := by
      let da := (Q4ZPhi.dot u v).a
      let db := (Q4ZPhi.dot u v).b
      let e : Nat → Int := fun | 0 => da | _ => db
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pm (ps (pl 2) (pv 0)) (pa (pl 2) (pv 0))) (pm (ps (pl 2) (pv 1)) (pa (pl 2) (pv 1))))
          (ps (pl 8) (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1)))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pa (pm (ps (pl 2) (pv 0)) (pa (pl 2) (pv 1))) (pm (ps (pl 2) (pv 1)) (pa (pl 2) (pv 0))))
              (pm (ps (pl 2) (pv 1)) (pa (pl 2) (pv 1))))
          (ps (pl 12) (pa (pa (pm (pv 0) (pv 1)) (pm (pv 1) (pv 0))) (pm (pv 1) (pv 1)))) rfl)
    rw [hdiff_sq] at hprod
    exact hprod
  have hscale_nn : ∀ (c : Int) (z : ZPhi), 0 ≤ c → ZPhiNonneg z → ZPhiNonneg (ZPhi.scale c z) := by
    intro c z hc hz
    have hs := Coxeter600CellHopfEpiJEPA.Poly.nonnegSqrt5_scale_nonneg hc hz
    have hx : c * (2 * z.a + z.b) = 2 * (c * z.a) + c * z.b := by
      let e : Nat → Int := fun | 0 => c | 1 => z.a | _ => z.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pm (pv 0) (pa (pm (pl 2) (pv 1)) (pv 2)))
        (pa (pm (pl 2) (pm (pv 0) (pv 1))) (pm (pv 0) (pv 2))) rfl
    rw [hx] at hs
    exact hs
  have hcov_nn : ZPhiNonneg (ZPhi.sub
      (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
      (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))) := by
    have h8 := hscale_nn 8 _ (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 8) rfl) hsq_bound_nn
    have h8eq : ZPhi.scale 8 (ZPhi.sub { a := 8, b := 12 } (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))) =
        ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                 (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))) := by
      rw [hnorm_u, hnorm_v]
      let p := ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)
      let e1 : Nat → Int := fun _ => p.a
      let e2 : Nat → Int := fun _ => p.b
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (pm (pl 8) (ps (pl 8) (pv 0))) (ps (pl 64) (pm (pl 8) (pv 0))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (pm (pl 8) (ps (pl 12) (pv 0))) (ps (pl 96) (pm (pl 8) (pv 0))) rfl)
    rw [h8eq] at h8
    exact h8
  have hpos_of_add_int : ∀ (c : Int) (z : ZPhi), 0 < c → ZPhiNonneg z →
      ZPhiPos (ZPhi.add { a := c, b := 0 } z) := by
    intro c z hc hz
    have hc2 : 0 < 2 * c := Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos
      (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 1) rfl) hc
    have hxeq : 2 * (c + z.a) + (0 + z.b) = 2 * c + (2 * z.a + z.b) := by
      let e : Nat → Int := fun | 0 => c | 1 => z.a | _ => z.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pa (pm (pl 2) (pa (pv 0) (pv 1))) (pa (pl 0) (pv 2)))
        (pa (pm (pl 2) (pv 0)) (pa (pm (pl 2) (pv 1)) (pv 2))) rfl
    have hyeq : (0 : Int) + z.b = z.b := Coxeter600CellHopfEpiJEPA.Poly.int_zero_add z.b
    unfold ZPhiPos
    change (0 < 2 * (c + z.a) + (0 + z.b) ∧ 0 ≤ 0 + z.b) ∨
           (0 ≤ 2 * (c + z.a) + (0 + z.b) ∧ 0 < 0 + z.b) ∨
           (0 < 2 * (c + z.a) + (0 + z.b) ∧ 5 * ((0 + z.b) * (0 + z.b)) < (2 * (c + z.a) + (0 + z.b)) * (2 * (c + z.a) + (0 + z.b))) ∨
           (0 < 0 + z.b ∧ (2 * (c + z.a) + (0 + z.b)) * (2 * (c + z.a) + (0 + z.b)) < 5 * ((0 + z.b) * (0 + z.b)))
    rw [hxeq, hyeq]
    rcases hz with ⟨hx, hy⟩ | ⟨hx, hy, hsq⟩ | ⟨hx, hy, hsq⟩
    · exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg hc2 hx, hy⟩
    · refine Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg hc2 hx, ?_⟩))
      have hsq_lt : (2 * z.a + z.b) * (2 * z.a + z.b) < (2 * c + (2 * z.a + z.b)) * (2 * c + (2 * z.a + z.b)) := by
        apply Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_pos
        have hdiff : (2 * c + (2 * z.a + z.b)) * (2 * c + (2 * z.a + z.b)) - (2 * z.a + z.b) * (2 * z.a + z.b) =
            (2 * c) * (2 * c) + 2 * (2 * c) * (2 * z.a + z.b) := by
          let e : Nat → Int := fun | 0 => c | _ => 2 * z.a + z.b
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (ps (pm (pa (pm (pl 2) (pv 0)) (pv 1)) (pa (pm (pl 2) (pv 0)) (pv 1))) (pm (pv 1) (pv 1)))
            (pa (pm (pm (pl 2) (pv 0)) (pm (pl 2) (pv 0))) (pm (pm (pl 2) (pm (pl 2) (pv 0))) (pv 1))) rfl
        rw [hdiff]
        exact Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg
          (Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos hc2 hc2)
          (Coxeter600CellHopfEpiJEPA.Poly.int_mul_nonneg
            (Coxeter600CellHopfEpiJEPA.Poly.int_mul_nonneg
              (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 2) rfl)
              (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_lt hc2)) hx)
      exact Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_le_of_lt hsq hsq_lt
    · rcases Coxeter600CellHopfEpiJEPA.Poly.int_lt_or_le 0 (2 * c + (2 * z.a + z.b)) with hpos | hnonpos
      · exact Or.inl ⟨hpos, hy⟩
      · have hxneg : 2 * z.a + z.b < 0 := by
          apply Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_pos
          have h1 : 0 - (2 * z.a + z.b) = 2 * c + (0 - (2 * c + (2 * z.a + z.b))) := by
            let e : Nat → Int := fun | 0 => c | _ => 2 * z.a + z.b
            exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pl 0) (pv 1)) (pa (pm (pl 2) (pv 0)) (ps (pl 0) (pa (pm (pl 2) (pv 0)) (pv 1)))) rfl
          rw [h1]
          exact Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg hc2
            (Coxeter600CellHopfEpiJEPA.Poly.int_nonneg_of_sub_le hnonpos)
        have hsq_lt : (2 * c + (2 * z.a + z.b)) * (2 * c + (2 * z.a + z.b)) < (2 * z.a + z.b) * (2 * z.a + z.b) := by
          apply Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_pos
          have hdiff : (2 * z.a + z.b) * (2 * z.a + z.b) - (2 * c + (2 * z.a + z.b)) * (2 * c + (2 * z.a + z.b)) =
              (2 * c) * (-(2 * c + (2 * z.a + z.b)) + -(2 * z.a + z.b)) := by
            let e : Nat → Int := fun | 0 => c | _ => 2 * z.a + z.b
            exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
              (ps (pm (pv 1) (pv 1)) (pm (pa (pm (pl 2) (pv 0)) (pv 1)) (pa (pm (pl 2) (pv 0)) (pv 1))))
              (pm (pm (pl 2) (pv 0)) (pa (pn (pa (pm (pl 2) (pv 0)) (pv 1))) (pn (pv 1)))) rfl
          rw [hdiff]
          have hn1 : 0 ≤ -(2 * c + (2 * z.a + z.b)) := by
            have h1 := Coxeter600CellHopfEpiJEPA.Poly.int_nonneg_of_sub_le hnonpos
            have h2 : (0 : Int) - (2 * c + (2 * z.a + z.b)) = -(2 * c + (2 * z.a + z.b)) := by
              let e : Nat → Int := fun | 0 => c | _ => 2 * z.a + z.b
              exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pl 0) (pa (pm (pl 2) (pv 0)) (pv 1))) (pn (pa (pm (pl 2) (pv 0)) (pv 1))) rfl
            rw [h2] at h1; exact h1
          have hn2 : 0 < -(2 * z.a + z.b) := by
            have h1 := Coxeter600CellHopfEpiJEPA.Poly.int_pos_of_sub_lt hxneg
            have h2 : (0 : Int) - (2 * z.a + z.b) = -(2 * z.a + z.b) := by
              let e : Nat → Int := fun _ => 2 * z.a + z.b
              exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pl 0) (pv 0)) (pn (pv 0)) rfl
            rw [h2] at h1; exact h1
          have hn12 : 0 < -(2 * c + (2 * z.a + z.b)) + -(2 * z.a + z.b) := by
            rw [Coxeter600CellHopfEpiJEPA.Poly.int_add_comm]
            exact Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg hn2 hn1
          exact Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos hc2 hn12
        have hy_pos : 0 < z.b := by
          rcases Coxeter600CellHopfEpiJEPA.Poly.int_lt_or_le 0 z.b with hlt | hle
          · exact hlt
          · exfalso
            have hy0 : z.b = 0 := Coxeter600CellHopfEpiJEPA.Poly.int_le_antisymm hle hy
            rw [hy0] at hsq
            have hx2pos : 0 < (2 * z.a + 0) * (2 * z.a + 0) := by
              have hnx : 0 < -(2 * z.a + 0) := by
                rw [hy0] at hxneg
                have h1 := Coxeter600CellHopfEpiJEPA.Poly.int_pos_of_sub_lt hxneg
                have h2 : (0 : Int) - (2 * z.a + 0) = -(2 * z.a + 0) := by
                  let e : Nat → Int := fun _ => 2 * z.a + 0
                  exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (ps (pl 0) (pv 0)) (pn (pv 0)) rfl
                rw [h2] at h1; exact h1
              rw [← Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq (2 * z.a + 0)]
              exact Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos hnx hnx
            exact Coxeter600CellHopfEpiJEPA.Poly.int_not_lt_of_le hsq hx2pos
        exact Or.inr (Or.inr (Or.inr ⟨hy_pos, Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_lt_of_le hsq_lt hsq⟩))
  have hpos_of_scale_pos : ∀ (c : Int) (z : ZPhi), 0 < c → ZPhiPos (ZPhi.scale c z) → ZPhiPos z := by
    intro c z hc hz
    have hlt_cancel : ∀ (k a b : Int), 0 < k → k * a < k * b → a < b := by
      intro k a b hkp hab
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_lt_or_le a b with hlt | hge
      · exact hlt
      · exfalso
        have hm := Coxeter600CellHopfEpiJEPA.Poly.int_mul_le_mul_of_nonneg_left (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_lt hkp) hge
        exact Coxeter600CellHopfEpiJEPA.Poly.int_not_lt_of_le hm hab
    have hxeq : 2 * (c * z.a) + c * z.b = c * (2 * z.a + z.b) := by
      let e : Nat → Int := fun | 0 => c | 1 => z.a | _ => z.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pa (pm (pl 2) (pm (pv 0) (pv 1))) (pm (pv 0) (pv 2)))
        (pm (pv 0) (pa (pm (pl 2) (pv 1)) (pv 2))) rfl
    have hc2 : 0 < c * c := Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos hc hc
    unfold ZPhiPos at hz
    change (0 < 2 * (c * z.a) + c * z.b ∧ 0 ≤ c * z.b) ∨
           (0 ≤ 2 * (c * z.a) + c * z.b ∧ 0 < c * z.b) ∨
           (0 < 2 * (c * z.a) + c * z.b ∧ 5 * (c * z.b * (c * z.b)) < (2 * (c * z.a) + c * z.b) * (2 * (c * z.a) + c * z.b)) ∨
           (0 < c * z.b ∧ (2 * (c * z.a) + c * z.b) * (2 * (c * z.a) + c * z.b) < 5 * (c * z.b * (c * z.b))) at hz
    rw [hxeq] at hz
    have hcz0 : c * (0 : Int) = 0 := Coxeter600CellHopfEpiJEPA.Poly.int_mul_zero c
    have h5eq : 5 * (c * z.b * (c * z.b)) = (c * c) * (5 * (z.b * z.b)) := by
      let e : Nat → Int := fun | 0 => c | _ => z.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pm (pl 5) (pm (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))))
        (pm (pm (pv 0) (pv 0)) (pm (pl 5) (pm (pv 1) (pv 1)))) rfl
    have hx2eq : (c * (2 * z.a + z.b)) * (c * (2 * z.a + z.b)) = (c * c) * ((2 * z.a + z.b) * (2 * z.a + z.b)) := by
      let e : Nat → Int := fun | 0 => c | _ => 2 * z.a + z.b
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pm (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1)))
        (pm (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1))) rfl
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hcz0] at h1 h2
      exact Or.inl ⟨hlt_cancel c 0 (2 * z.a + z.b) hc h1, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_mul_le_mul_left_pos hc h2⟩
    · rw [← hcz0] at h1 h2
      exact Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_mul_le_mul_left_pos hc h1, hlt_cancel c 0 z.b hc h2⟩)
    · rw [← hcz0] at h1; rw [h5eq, hx2eq] at h2
      exact Or.inr (Or.inr (Or.inl ⟨hlt_cancel c 0 (2 * z.a + z.b) hc h1, hlt_cancel (c * c) _ _ hc2 h2⟩))
    · rw [← hcz0] at h1; rw [h5eq, hx2eq] at h2
      exact Or.inr (Or.inr (Or.inr ⟨hlt_cancel c 0 z.b hc h1, hlt_cancel (c * c) _ _ hc2 h2⟩))
  refine ⟨hcov_nn, ?_, ?_, ?_⟩
  · have hgap_eq : ZPhi.sub
        (ZPhi.sub (ZPhi.mul { a := 4, b := 2 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                  (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))
        (ZPhi.mul { a := 2, b := -1 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v))) =
        ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                 (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))) := by
      rw [hnorm_u, hnorm_v]
      have h1 : ZPhi.mul { a := 4, b := 2 } (ZPhi.mul { a := 8, b := 0 } { a := 4, b := 0 }) = { a := 128, b := 64 } := rfl
      have h2 : ZPhi.mul { a := 2, b := -1 } (ZPhi.mul { a := 8, b := 0 } { a := 4, b := 0 }) = { a := 64, b := -32 } := rfl
      have h3 : ZPhi.mul { a := 2, b := 3 } (ZPhi.mul { a := 8, b := 0 } { a := 4, b := 0 }) = { a := 64, b := 96 } := rfl
      rw [h1, h2, h3]
      let p := ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)
      let e1 : Nat → Int := fun _ => p.a
      let e2 : Nat → Int := fun _ => p.b
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1 (ps (ps (pl 128) (pm (pl 8) (pv 0))) (pl 64)) (ps (pl 64) (pm (pl 8) (pv 0))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (ps (pl 64) (pm (pl 8) (pv 0))) (pl (-32))) (ps (pl 96) (pm (pl 8) (pv 0))) rfl)
    unfold ZPhiLe
    rw [hgap_eq]
    exact hcov_nn
  · intro k hk
    have hk2pos : 0 < k * k := by
      cases k with
      | ofNat n =>
        cases n with
        | zero => exfalso; exact hk rfl
        | succ m =>
          exact Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos
            (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := m) rfl)
            (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := m) rfl)
      | negSucc m =>
        rw [← Coxeter600CellHopfEpiJEPA.Poly.int_neg_sq]
        have hpos : 0 < -(Int.negSucc m) := Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := m) rfl
        exact Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos hpos hpos
    have hrem_nn : ZPhiNonneg { a := 52, b := -32 } :=
      Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 72) rfl,
                      Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 32) rfl,
                      Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 64) rfl⟩)
    have htot_nn : ZPhiNonneg (ZPhi.add { a := 52, b := -32 }
        (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                  (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))) :=
      hznn_add _ _ hrem_nn hcov_nn
    have hscale_k2 : ZPhiPos (ZPhi.add { a := 12 * (k * k), b := 0 }
        (ZPhi.scale (k * k) (ZPhi.add { a := 52, b := -32 }
          (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                    (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))))) :=
      hpos_of_add_int (12 * (k * k)) _
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos
          (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 11) rfl) hk2pos)
        (hscale_nn (k * k) _ (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_lt hk2pos) htot_nn)
    have hsc_dot : ∀ (c : Int) (p q : Q4ZPhi), Q4ZPhi.dot (Q4ZPhi.scaleInt c p) q = ZPhi.scale c (Q4ZPhi.dot p q) := by
      intro c p q
      have hsm : ∀ s t : ZPhi, ZPhi.mul (ZPhi.scale c s) t = ZPhi.scale c (ZPhi.mul s t) := by
        intro s t
        let e1 : Nat → Int := fun | 0 => c | 1 => s.a | 2 => s.b | 3 => t.a | _ => t.b
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1
            (pa (pm (pm (pv 0) (pv 1)) (pv 3)) (pm (pm (pv 0) (pv 2)) (pv 4)))
            (pm (pv 0) (pa (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4)))) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1
            (pa (pa (pm (pm (pv 0) (pv 1)) (pv 4)) (pm (pm (pv 0) (pv 2)) (pv 3))) (pm (pm (pv 0) (pv 2)) (pv 4)))
            (pm (pv 0) (pa (pa (pm (pv 1) (pv 4)) (pm (pv 2) (pv 3))) (pm (pv 2) (pv 4)))) rfl)
      have hsa : ∀ s t : ZPhi, ZPhi.add (ZPhi.scale c s) (ZPhi.scale c t) = ZPhi.scale c (ZPhi.add s t) := by
        intro s t
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
          (Coxeter600CellHopfEpiJEPA.Poly.int_mul_add c s.a t.a).symm
          (Coxeter600CellHopfEpiJEPA.Poly.int_mul_add c s.b t.b).symm
      unfold Q4ZPhi.dot Q4ZPhi.scaleInt
      rw [hsm p.w q.w, hsm p.x q.x, hsm p.y q.y, hsm p.z q.z, hsa, hsa, hsa]
    have hsc_dot_r : ∀ (c : Int) (p q : Q4ZPhi), Q4ZPhi.dot p (Q4ZPhi.scaleInt c q) = ZPhi.scale c (Q4ZPhi.dot p q) := by
      intro c p q
      have hcomm : ∀ a b : Q4ZPhi, Q4ZPhi.dot a b = Q4ZPhi.dot b a := by
        intro a b
        have hm := fun s t => (zphi_ring_laws_and_golden_identity s t ZPhi.zero).2.2.1
        unfold Q4ZPhi.dot
        rw [hm a.w b.w, hm a.x b.x, hm a.y b.y, hm a.z b.z]
      rw [hcomm, hsc_dot, hcomm]
    have hnorm_uk : Q4ZPhi.normSq (Q4ZPhi.scaleInt k u) = ZPhi.scale (k * k) (Q4ZPhi.normSq u) := by
      unfold Q4ZPhi.normSq
      rw [hsc_dot, hsc_dot_r]
      let r := Q4ZPhi.dot u u
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_assoc k k r.a).symm
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_assoc k k r.b).symm
    have hdot_uk_sq : ZPhi.mul (Q4ZPhi.dot (Q4ZPhi.scaleInt k u) v) (Q4ZPhi.dot (Q4ZPhi.scaleInt k u) v) =
        ZPhi.scale (k * k) (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)) := by
      rw [hsc_dot]
      let d := Q4ZPhi.dot u v
      let e : Nat → Int := fun | 0 => k | 1 => d.a | _ => d.b
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pm (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))) (pm (pm (pv 0) (pv 2)) (pm (pv 0) (pv 2))))
          (pm (pm (pv 0) (pv 0)) (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2)))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pa (pm (pm (pv 0) (pv 1)) (pm (pv 0) (pv 2))) (pm (pm (pv 0) (pv 2)) (pm (pv 0) (pv 1))))
              (pm (pm (pv 0) (pv 2)) (pm (pv 0) (pv 2))))
          (pm (pm (pv 0) (pv 0)) (pa (pa (pm (pv 1) (pv 2)) (pm (pv 2) (pv 1))) (pm (pv 2) (pv 2)))) rfl)
    have hEq_k : ZPhi.add { a := 12 * (k * k), b := 0 }
        (ZPhi.scale (k * k) (ZPhi.add { a := 52, b := -32 }
          (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                    (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))))) =
        ZPhi.sub (ZPhi.mul { a := 4, b := 2 } (ZPhi.mul (Q4ZPhi.normSq (Q4ZPhi.scaleInt k u)) (Q4ZPhi.normSq v)))
                 (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot (Q4ZPhi.scaleInt k u) v) (Q4ZPhi.dot (Q4ZPhi.scaleInt k u) v))) := by
      rw [hnorm_uk, hdot_uk_sq, hnorm_u, hnorm_v]
      let p := ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)
      let e1 : Nat → Int := fun | 0 => k | _ => p.a
      let e2 : Nat → Int := fun | 0 => k | _ => p.b
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e1
          (pa (pm (pl 12) (pm (pv 0) (pv 0)))
              (pm (pm (pv 0) (pv 0)) (pa (pl 52) (ps (pl 64) (pm (pl 8) (pv 1))))))
          (ps (pa (pm (pl 4) (pa (pm (pm (pm (pv 0) (pv 0)) (pl 8)) (pl 4)) (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 0))))
                  (pm (pl 2) (pa (pa (pm (pm (pm (pv 0) (pv 0)) (pl 8)) (pl 0)) (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 4)))
                                 (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 0)))))
              (pm (pl 8) (pm (pm (pv 0) (pv 0)) (pv 1)))) rfl)
        (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2
          (pa (pl 0)
              (pm (pm (pv 0) (pv 0)) (pa (pl (-32)) (ps (pl 96) (pm (pl 8) (pv 1))))))
          (ps (pa (pa (pm (pl 4) (pa (pa (pm (pm (pm (pv 0) (pv 0)) (pl 8)) (pl 0)) (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 4)))
                                     (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 0))))
                      (pm (pl 2) (pa (pm (pm (pm (pv 0) (pv 0)) (pl 8)) (pl 4)) (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 0)))))
                  (pm (pl 2) (pa (pa (pm (pm (pm (pv 0) (pv 0)) (pl 8)) (pl 0)) (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 4)))
                                 (pm (pm (pm (pv 0) (pv 0)) (pl 0)) (pl 0)))))
              (pm (pl 8) (pm (pm (pv 0) (pv 0)) (pv 1)))) rfl)
    rw [hEq_k] at hscale_k2
    exact hscale_k2
  · intro p q hq hpq
    rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le hpq with ⟨gap, hgap⟩
    have hq_pos : (0 : Int) < Int.ofNat q := by
      cases q with
      | zero => cases hq
      | succ m => exact Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := m) rfl
    have hq_nn : (0 : Int) ≤ Int.ofNat q := Coxeter600CellHopfEpiJEPA.Poly.int_le_of_lt hq_pos
    have hgap_nn : ZPhiNonneg { a := 256 * Int.ofNat gap, b := 0 } := by
      have h1 : (0 : Int) ≤ 512 * Int.ofNat gap :=
        Coxeter600CellHopfEpiJEPA.Poly.int_mul_nonneg
          (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 512) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := gap) rfl)
      have h2 : 2 * (256 * Int.ofNat gap) + 0 = 512 * Int.ofNat gap := by
        let e : Nat → Int := fun _ => Int.ofNat gap
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (pa (pm (pl 2) (pm (pl 256) (pv 0))) (pl 0)) (pm (pl 512) (pv 0)) rfl
      refine Or.inl ⟨?_, Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 0) rfl⟩
      change 0 ≤ 2 * (256 * Int.ofNat gap) + 0
      rw [h2]
      exact h1
    have hhi_nn : ZPhiNonneg { a := 48543, b := -30000 } :=
      Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 67086) rfl,
                      Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 30000) rfl,
                      Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 531396) rfl⟩)
    have hq_hi_nn : ZPhiNonneg (ZPhi.scale (32 * Int.ofNat q) { a := 48543, b := -30000 }) :=
      hscale_nn (32 * Int.ofNat q) _
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_nonneg (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 32) rfl) hq_nn)
        hhi_nn
    have hq_cov_nn : ZPhiNonneg (ZPhi.scale (10000 * Int.ofNat q)
        (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                  (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))) :=
      hscale_nn (10000 * Int.ofNat q) _
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_nonneg (Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 10000) rfl) hq_nn)
        hcov_nn
    have hsum_nn := hznn_add _ _ hgap_nn (hznn_add _ _ hq_hi_nn hq_cov_nn)
    have hscaled_pos : ZPhiPos (ZPhi.add { a := 32 * Int.ofNat q, b := 0 }
        (ZPhi.add { a := 256 * Int.ofNat gap, b := 0 }
          (ZPhi.add (ZPhi.scale (32 * Int.ofNat q) { a := 48543, b := -30000 })
                    (ZPhi.scale (10000 * Int.ofNat q)
                      (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                                (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))))))) :=
      hpos_of_add_int (32 * Int.ofNat q) _
        (Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 31) rfl) hq_pos)
        hsum_nn
    have hgap_int : (10000 : Int) * Int.ofNat p = 8568 * Int.ofNat q + Int.ofNat gap := by
      have h1 : Int.ofNat (10000 * p) = Int.ofNat (8568 * q + gap) := congrArg Int.ofNat hgap
      exact h1
    have hscaled_eq : ZPhi.add { a := 32 * Int.ofNat q, b := 0 }
        (ZPhi.add { a := 256 * Int.ofNat gap, b := 0 }
          (ZPhi.add (ZPhi.scale (32 * Int.ofNat q) { a := 48543, b := -30000 })
                    (ZPhi.scale (10000 * Int.ofNat q)
                      (ZPhi.sub (ZPhi.mul { a := 2, b := 3 } (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                                (ZPhi.scale 8 (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v))))))) =
        ZPhi.scale 80000 (ZPhi.sub (ZPhi.scale (Int.ofNat p) (ZPhi.mul (Q4ZPhi.normSq u) (Q4ZPhi.normSq v)))
                                   (ZPhi.scale (Int.ofNat q) (ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)))) := by
      rw [hnorm_u, hnorm_v]
      let dp := ZPhi.mul (Q4ZPhi.dot u v) (Q4ZPhi.dot u v)
      have ha_eq : 32 * Int.ofNat q + (256 * Int.ofNat gap + (32 * Int.ofNat q * 48543 + 10000 * Int.ofNat q * (64 - 8 * dp.a))) =
          80000 * (Int.ofNat p * 32 - Int.ofNat q * dp.a) := by
        have hc1 : (80000 : Int) * 32 = 256 * 10000 := rfl
        have hc2 : (32 : Int) + 32 * 48543 + 10000 * 64 = 256 * 8568 := rfl
        have hc3 : (10000 : Int) * 8 = 80000 := rfl
        have hrhs : 80000 * (Int.ofNat p * 32 - Int.ofNat q * dp.a) =
            ((80000 : Int) * 32) * Int.ofNat p - 80000 * (Int.ofNat q * dp.a) := by
          let e : Nat → Int := fun | 0 => 80000 | 1 => 32 | 2 => Int.ofNat p | 3 => Int.ofNat q | _ => dp.a
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (pm (pv 0) (ps (pm (pv 2) (pv 1)) (pm (pv 3) (pv 4))))
            (ps (pm (pm (pv 0) (pv 1)) (pv 2)) (pm (pv 0) (pm (pv 3) (pv 4)))) rfl
        have hrhs2 : (256 * 10000) * Int.ofNat p - 80000 * (Int.ofNat q * dp.a) =
            256 * (10000 * Int.ofNat p) - 80000 * (Int.ofNat q * dp.a) := by
          let e : Nat → Int := fun | 0 => 256 | 1 => 10000 | 2 => Int.ofNat p | 3 => 80000 | 4 => Int.ofNat q | _ => dp.a
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (ps (pm (pm (pv 0) (pv 1)) (pv 2)) (pm (pv 3) (pm (pv 4) (pv 5))))
            (ps (pm (pv 0) (pm (pv 1) (pv 2))) (pm (pv 3) (pm (pv 4) (pv 5)))) rfl
        have hlhs : 32 * Int.ofNat q + (256 * Int.ofNat gap + (32 * Int.ofNat q * 48543 + 10000 * Int.ofNat q * (64 - 8 * dp.a))) =
            ((32 : Int) + 32 * 48543 + 10000 * 64) * Int.ofNat q + 256 * Int.ofNat gap - ((10000 : Int) * 8) * (Int.ofNat q * dp.a) := by
          let e : Nat → Int := fun
            | 0 => 32 | 1 => Int.ofNat q | 2 => 256 | 3 => Int.ofNat gap
            | 4 => 48543 | 5 => 10000 | 6 => 64 | 7 => 8 | _ => dp.a
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (pa (pm (pv 0) (pv 1))
                (pa (pm (pv 2) (pv 3))
                    (pa (pm (pm (pv 0) (pv 1)) (pv 4))
                        (pm (pm (pv 5) (pv 1)) (ps (pv 6) (pm (pv 7) (pv 8)))))))
            (ps (pa (pm (pa (pa (pv 0) (pm (pv 0) (pv 4))) (pm (pv 5) (pv 6))) (pv 1)) (pm (pv 2) (pv 3)))
                (pm (pm (pv 5) (pv 7)) (pm (pv 1) (pv 8)))) rfl
        rw [hlhs, hc2, hc3, hrhs, hc1, hrhs2, hgap_int]
        let e : Nat → Int := fun | 0 => 256 | 1 => 8568 | 2 => Int.ofNat q | 3 => Int.ofNat gap | 4 => 80000 | _ => dp.a
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (ps (pa (pm (pm (pv 0) (pv 1)) (pv 2)) (pm (pv 0) (pv 3))) (pm (pv 4) (pm (pv 2) (pv 5))))
          (ps (pm (pv 0) (pa (pm (pv 1) (pv 2)) (pv 3))) (pm (pv 4) (pm (pv 2) (pv 5)))) rfl
      have hb_eq : (0 : Int) + (0 + (32 * Int.ofNat q * (-30000) + 10000 * Int.ofNat q * (96 - 8 * dp.b))) =
          80000 * (Int.ofNat p * 0 - Int.ofNat q * dp.b) := by
        have hcb1 : (32 : Int) * (-30000) + 10000 * 96 = 0 := rfl
        have hcb2 : (10000 : Int) * 8 = 80000 := rfl
        have hlhs : (0 : Int) + (0 + (32 * Int.ofNat q * (-30000) + 10000 * Int.ofNat q * (96 - 8 * dp.b))) =
            ((32 : Int) * (-30000) + 10000 * 96) * Int.ofNat q - ((10000 : Int) * 8) * (Int.ofNat q * dp.b) := by
          let e : Nat → Int := fun | 0 => 32 | 1 => Int.ofNat q | 2 => -30000 | 3 => 10000 | 4 => 96 | 5 => 8 | _ => dp.b
          exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (pa (pl 0) (pa (pl 0) (pa (pm (pm (pv 0) (pv 1)) (pv 2))
                                      (pm (pm (pv 3) (pv 1)) (ps (pv 4) (pm (pv 5) (pv 6)))))))
            (ps (pm (pa (pm (pv 0) (pv 2)) (pm (pv 3) (pv 4))) (pv 1))
                (pm (pm (pv 3) (pv 5)) (pm (pv 1) (pv 6)))) rfl
        rw [hlhs, hcb1, hcb2]
        let e : Nat → Int := fun | 0 => Int.ofNat q | 1 => 80000 | 2 => Int.ofNat p | _ => dp.b
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
          (ps (pm (pl 0) (pv 0)) (pm (pv 1) (pm (pv 0) (pv 3))))
          (pm (pv 1) (ps (pm (pv 2) (pl 0)) (pm (pv 0) (pv 3)))) rfl
      exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk ha_eq hb_eq
    rw [hscaled_eq] at hscaled_pos
    exact hpos_of_scale_pos 80000 _ (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 79999) rfl) hscaled_pos

-- Theorem 7: Explicit V720 = V120 U V600 disjointness, constructive Voronoi corner qStarV720 verified across all 720 points,
-- direct normSq bracket 9423/10000 < cos^2(theta_cov(q*)) < 9424/10000 (13.8923 deg), & Machin+Taylor certification of 9447/10000 < cos^2(13.6 deg)
theorem v720_dual_union_covering_refinement_and_1389_corner_witness :
    let mEdge := Q4ZPhi.add v0Cell v1Cell
    let zX : ZPhi := { a := 6, b := 5 }
    let zY : ZPhi := { a := 3, b := 4 }
    let zPhi2 : ZPhi := { a := 1, b := 1 }
    let rhsLo := ZPhi.sub (ZPhi.scale (4 * covV720Cos2LoNum) zX) (ZPhi.scale cos2BracketDen zPhi2)
    let lhsLoSq := ZPhi.scale 2 (ZPhi.mul (ZPhi.scale (4 * covV720Cos2LoNum) zY) (ZPhi.scale (4 * covV720Cos2LoNum) zY))
    let rhsHi := ZPhi.sub (ZPhi.scale (4 * covV720Cos2HiNum) zX) (ZPhi.scale cos2BracketDen zPhi2)
    let lhsHiSq := ZPhi.scale 2 (ZPhi.mul (ZPhi.scale (4 * covV720Cos2HiNum) zY) (ZPhi.scale (4 * covV720Cos2HiNum) zY))
    let qNorm2 := Q4ZPhiSqrt2.normSq qStarV720
    let atan5Num : Nat := 63 * 5^8 - 21 * 5^6 + 63 * 5^3 - 9 * 5^2 + 7
    let atan5Den : Nat := 63 * 5^9
    let atan239Num : Nat := 3 * 239^2 - 1
    let atan239Den : Nat := 3 * 239^3
    v120TotalCount + v120CellCount = v720UnionCount ∧
    v720Verts.length = v720UnionCount ∧
    (∀ z : ZPhi, ZPhi.mul z z ≠ { a := 32, b := 0 }) ∧
    (∀ v : Q4ZPhi, v ∈ v120Verts → ∀ u : Q4ZPhi, u ∈ v600Verts →
      ZPhi.leBool (Q4ZPhi.dot v u) { a := 2, b := 2 } = true) ∧
    ZPhiPos (ZPhi.sub { a := 32, b := 0 } (ZPhi.mul { a := 2, b := 2 } { a := 2, b := 2 })) ∧
    ZPhi.mul { a := 10, b := 0 } (ZPhi.mul (Q4ZPhi.dot wStar mEdge) (Q4ZPhi.dot wStar mEdge)) =
      ZPhi.mul { a := 3, b := 4 } (ZPhi.mul (Q4ZPhi.normSq wStar) (Q4ZPhi.normSq mEdge)) ∧
    Q4ZPhiSqrt2.dotZPhi qStarV720 v0Cell = { p := ZPhi.two, q := ZPhi.zero } ∧
    seedCenters5.all (fun u => ZPhiSqrt2.beq (Q4ZPhiSqrt2.dotZPhi qStarV720 u) { p := ZPhi.zero, q := ZPhi.two }) = true ∧
    v720Verts.all (v720UnitDotLeOne qStarV720) = true ∧
    Coxeter600CellHopfEpiJEPA.Poly.countWhere (v720UnitDotEqOne qStarV720) v720Verts = 6 ∧
    (∀ a b : ZPhiSqrt2, ZPhiSqrt2.leBool a b = true → ZPhiSqrt2Nonneg (ZPhiSqrt2.sub b a)) ∧
    ZPhiSqrt2.mul (ZPhiSqrt2.ofZPhi zPhi2) qNorm2 =
      { p := ZPhi.scale 4 zX, q := ZPhi.neg (ZPhi.scale 4 zY) } ∧
    ZPhiSqrt2Pos qNorm2 ∧
    ZPhiSqrt2Pos (ZPhiSqrt2.sub (ZPhiSqrt2.ofZPhi { a := cos2BracketDen, b := 0 })
                                (ZPhiSqrt2.scaleInt covV720Cos2LoNum qNorm2)) ∧
    ZPhiSqrt2Pos (ZPhiSqrt2.sub (ZPhiSqrt2.scaleInt covV720Cos2HiNum qNorm2)
                                (ZPhiSqrt2.ofZPhi { a := cos2BracketDen, b := 0 })) ∧
    ZPhi.sub (ZPhi.mul zX zX) (ZPhi.scale 2 (ZPhi.mul zY zY)) = { a := 11, b := 5 } ∧
    ZPhiPos rhsLo ∧
    ZPhiPos (ZPhi.sub lhsLoSq (ZPhi.mul rhsLo rhsLo)) ∧
    ZPhiPos rhsHi ∧
    ZPhiPos (ZPhi.sub (ZPhi.mul rhsHi rhsHi) lhsHiSq) ∧
    (4 * (4 * atan5Num * atan239Den - atan239Num * atan5Den) * 113 < 355 * (atan5Den * atan239Den)) ∧
    (34 * 355 * 5085 = 2414 * 225 * 113) ∧
    (angle136Cos2LoNum * (1440 * 5085^6) + cos2BracketDen * (360 * 2414^2 * 5085^4 + 2414^6) <
      cos2BracketDen * (1440 * 5085^6 + 30 * 2414^4 * 5085^2)) ∧
    (pack18Cos2HiNum < covV720Cos2LoNum) ∧
    (covV720Cos2HiNum < angle136Cos2LoNum) := by
  have hznn_true := fun u => (zphi_ring_laws_and_golden_identity u ZPhi.zero ZPhi.zero).2.2.2.2.2.2.2.2.1
  have hznn_false := fun u => (zphi_ring_laws_and_golden_identity u ZPhi.zero ZPhi.zero).2.2.2.2.2.2.2.2.2.1
  rcases v120_cardinality_strata_and_unit_norm with ⟨_, _, _, _, hv120_len, _, _, _, _, _, _, _, _⟩
  rcases v120_tetrahedral_cell_and_circumcenter_covering_radius with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv600_len, _, _, _, hv600_tight, _⟩
  have hv720_len : v720Verts.length = v720UnionCount := by
    unfold v720Verts
    rw [Coxeter600CellHopfEpiJEPA.Poly.list_length_append, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, Coxeter600CellHopfEpiJEPA.Poly.list_length_map, hv120_len, hv600_len]
    rfl
  have hno_sq32 : ∀ z : ZPhi, ZPhi.mul z z ≠ { a := 32, b := 0 } := by
    have hint_mul_zero : ∀ x y : Int, x * y = 0 → x = 0 ∨ y = 0 := by
      intro x y h
      cases x with
      | ofNat m =>
        cases m with
        | zero => exact Or.inl rfl
        | succ m =>
          cases y with
          | ofNat n =>
            cases n with
            | zero => exact Or.inr rfl
            | succ n =>
              change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
              rw [Nat.mul_succ, Nat.add_succ] at h; cases h
          | negSucc n =>
            change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
            rw [Nat.mul_succ, Nat.add_succ] at h; cases h
      | negSucc m =>
        cases y with
        | ofNat n =>
          cases n with
          | zero => exact Or.inr rfl
          | succ n =>
            change Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
            rw [Nat.mul_succ, Nat.add_succ] at h; cases h
        | negSucc n =>
          change Int.ofNat ((m + 1) * (n + 1)) = Int.ofNat 0 at h
          rw [Nat.mul_succ, Nat.add_succ] at h; cases h
    have hne_lt : ∀ a b : Nat, a < b → a ≠ b := by
      intro a b hlt heq
      rw [heq] at hlt
      exact Nat.not_succ_le_self b hlt
    have hnat_sq_ne32 : ∀ n : Nat, n * n ≠ 32 := by
      intro n h
      cases n with
      | zero => exact hne_lt 0 32 (Nat.le_add_right 1 31) h
      | succ n => cases n with
        | zero => exact hne_lt 1 32 (Nat.le_add_right 2 30) h
        | succ n => cases n with
          | zero => exact hne_lt 4 32 (Nat.le_add_right 5 27) h
          | succ n => cases n with
            | zero => exact hne_lt 9 32 (Nat.le_add_right 10 22) h
            | succ n => cases n with
              | zero => exact hne_lt 16 32 (Nat.le_add_right 17 15) h
              | succ n => cases n with
                | zero => exact hne_lt 25 32 (Nat.le_add_right 26 6) h
                | succ k =>
                  have hge : 36 ≤ (k + 6) * (k + 6) := by
                    have h1 : 6 ≤ k + 6 := Nat.le_add_left 6 k
                    exact Nat.mul_le_mul h1 h1
                  rw [h] at hge
                  exact Nat.not_succ_le_self 32 (Nat.le_trans (Nat.le_add_right 33 3) hge)
    have hnat_5sq_ne32 : ∀ n : Nat, 5 * (n * n) ≠ 32 := by
      intro n h
      cases n with
      | zero => exact hne_lt 0 32 (Nat.le_add_right 1 31) h
      | succ n => cases n with
        | zero => exact hne_lt 5 32 (Nat.le_add_right 6 26) h
        | succ n => cases n with
          | zero => exact hne_lt 20 32 (Nat.le_add_right 21 11) h
          | succ k =>
            have hge : 45 ≤ 5 * ((k + 3) * (k + 3)) := by
              have h1 : 3 ≤ k + 3 := Nat.le_add_left 3 k
              exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul h1 h1)
            rw [h] at hge
            exact Nat.not_succ_le_self 32 (Nat.le_trans (Nat.le_add_right 33 12) hge)
    intro z hz
    cases z with | mk za zb =>
    have ha : za * za + zb * zb = 32 := congrArg ZPhi.a hz
    have hb0 : za * zb + zb * za + zb * zb = 0 := congrArg ZPhi.b hz
    have hfac : zb * (2 * za + zb) = 0 := by
      let e : Nat → Int := fun | 0 => za | _ => zb
      have heq : zb * (2 * za + zb) = za * zb + zb * za + zb * zb := Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
        (pm (pv 1) (pa (pm (pl 2) (pv 0)) (pv 1)))
        (pa (pa (pm (pv 0) (pv 1)) (pm (pv 1) (pv 0))) (pm (pv 1) (pv 1))) rfl
      rw [heq]; exact hb0
    rcases hint_mul_zero zb (2 * za + zb) hfac with hzb0 | hlin0
    · rw [hzb0] at ha
      have hsq : za * za = 32 := by
        let e : Nat → Int := fun _ => za
        have h1 : za * za + 0 * 0 = za * za :=
          Coxeter600CellHopfEpiJEPA.Poly.poly_eq e (pa (pm (pv 0) (pv 0)) (pm (pl 0) (pl 0))) (pm (pv 0) (pv 0)) rfl
        rw [← h1]; exact ha
      cases za with
      | ofNat n => exact hnat_sq_ne32 n (Int.ofNat.inj hsq)
      | negSucc n => exact hnat_sq_ne32 (n + 1) (Int.ofNat.inj hsq)
    · have h5sq : 5 * (za * za) = 32 := by
        let e : Nat → Int := fun | 0 => za | _ => zb
        have hid : 5 * (za * za) = (za * za + zb * zb) - (zb - 2 * za) * (2 * za + zb) :=
          Coxeter600CellHopfEpiJEPA.Poly.poly_eq e
            (pm (pl 5) (pm (pv 0) (pv 0)))
            (ps (pa (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1)))
                (pm (ps (pv 1) (pm (pl 2) (pv 0))) (pa (pm (pl 2) (pv 0)) (pv 1)))) rfl
        rw [hid, ha, hlin0]
        let e2 : Nat → Int := fun _ => zb - 2 * za
        exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pl 32) (pm (pv 0) (pl 0))) (pl 32) rfl
      cases za with
      | ofNat n => exact hnat_5sq_ne32 n (Int.ofNat.inj h5sq)
      | negSucc n => exact hnat_5sq_ne32 (n + 1) (Int.ofNat.inj h5sq)
  have hdisj_dot : ∀ v : Q4ZPhi, v ∈ v120Verts → ∀ u : Q4ZPhi, u ∈ v600Verts →
      ZPhi.leBool (Q4ZPhi.dot v u) { a := 2, b := 2 } = true := by
    intro v hv u hu
    have hcomm : Q4ZPhi.dot v u = Q4ZPhi.dot u v := by
      let env : Nat → ZPhi := fun
        | 0 => v.w | 1 => v.x | 2 => v.y | 3 => v.z
        | 4 => u.w | 5 => u.x | 6 => u.y | _ => u.z
      exact Coxeter600CellHopfEpiJEPA.Poly.cring_poly_eq zphiCRing env
        (pa (pa (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5))) (pa (pm (pv 2) (pv 6)) (pm (pv 3) (pv 7))))
        (pa (pa (pm (pv 4) (pv 0)) (pm (pv 5) (pv 1))) (pa (pm (pv 6) (pv 2)) (pm (pv 7) (pv 3)))) rfl
    rw [hcomm]
    exact (hv600_tight u hu).2.1 v hv
  have hall_v720 : v720Verts.all (v720UnitDotLeOne qStarV720) = true := by
    unfold v720Verts
    have h1 : (v120Verts.map V720Point.ofV120).all (v720UnitDotLeOne qStarV720) = true := by
      rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]
      exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube
        v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl
    have h2 : (v600Verts.map V720Point.ofV600).all (v720UnitDotLeOne qStarV720) = true := by
      rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]
      unfold v600Verts v600Verts0 v600Verts1 v600Verts2 v600Verts3 v600Verts4
      exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks5 _ _ _ _ _ _
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]; exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]; exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]; exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]; exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.list_all_map]; exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl)
    exact Coxeter600CellHopfEpiJEPA.Poly.list_all_append _ _ _ h1 h2
  have hcnt_v720 : Coxeter600CellHopfEpiJEPA.Poly.countWhere (v720UnitDotEqOne qStarV720) v720Verts = 6 := by
    unfold v720Verts
    rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_append, Coxeter600CellHopfEpiJEPA.Poly.countWhere_map, Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]
    have hc1 : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun x => v720UnitDotEqOne qStarV720 (V720Point.ofV120 x)) v120Verts = 1 :=
      Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube
        v120GoldenA v120GoldenB v120GoldenC v120GoldenD _
        (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0)
        rfl rfl rfl rfl rfl rfl rfl
    have hc2 : Coxeter600CellHopfEpiJEPA.Poly.countWhere (fun x => v720UnitDotEqOne qStarV720 (V720Point.ofV600 x)) v600Verts = 5 := by
      unfold v600Verts v600Verts0 v600Verts1 v600Verts2 v600Verts3 v600Verts4
      exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks5 _ _ _ _ _ _
        (n1 := 1) (n2 := 1) (n3 := 1) (n4 := 1) (n5 := 1)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]; exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]; exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]; exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]; exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.countWhere_map]; exact Coxeter600CellHopfEpiJEPA.Poly.countWhere_chunks6 v120StratumAxis v120StratumHypercube v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ (n1 := 1) (n2 := 0) (n3 := 0) (n4 := 0) (n5 := 0) (n6 := 0) rfl rfl rfl rfl rfl rfl rfl)
        rfl
    rw [hc1, hc2]
  have hzps2_sound : ∀ a b : ZPhiSqrt2, ZPhiSqrt2.leBool a b = true → ZPhiSqrt2Nonneg (ZPhiSqrt2.sub b a) := by
    intro a b h
    unfold ZPhiSqrt2.leBool ZPhiSqrt2.nonneg at h
    unfold ZPhiSqrt2Nonneg
    cases hp : ZPhi.nonneg (ZPhiSqrt2.sub b a).p <;> cases hq : ZPhi.nonneg (ZPhiSqrt2.sub b a).q
    · rw [hp, hq] at h; cases h
    · rw [hp, hq] at h
      exact Or.inr (Or.inr ⟨hznn_false _ hp, hznn_true _ hq, hznn_true _ h⟩)
    · rw [hp, hq] at h
      exact Or.inr (Or.inl ⟨hznn_true _ hp, hznn_false _ hq, hznn_true _ h⟩)
    · exact Or.inl ⟨hznn_true _ hp, hznn_true _ hq⟩
  refine ⟨rfl, hv720_len, hno_sq32, hdisj_dot, ?_, rfl, rfl, rfl, hall_v720, hcnt_v720, hzps2_sound, rfl,
    ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 35) rfl,
                                  Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 575) rfl⟩))
  · exact Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 51) rfl,
                               Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 2623) rfl⟩)),
       Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 911) rfl,
                               Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 154623) rfl⟩))⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 188459) rfl,
               Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 37692) rfl⟩,
       Or.inr (Or.inr (Or.inr ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 31921957871) rfl,
                               Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 62318353254204415) rfl⟩))⟩))
  · exact Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 470047) rfl,
                               Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 213840180223) rfl⟩)),
       Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 71395379711) rfl,
                               Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 54564920156749823) rfl⟩))⟩))
  · exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 610763) rfl,
                  Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 178460) rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 4658005679) rfl,
                                  Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 62318353254204415) rfl⟩))
  · exact Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 610831) rfl,
                  Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 178480) rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 10417727231) rfl,
                                  Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 54564920156749823) rfl⟩))
  · exact Nat.le_add_right 1789014523296403993 135502424132
  · exact Nat.le_add_right 249209161611015729594668860001 2027809553626729011139999
  · exact Nat.le_add_right 9047 376
  · exact Nat.le_add_right 9425 22

-- ===========================================================================
-- FAMILY 2: Exact Hardware Layout & Register Bounds (64B Cache-Line & Register-Budget Bounds)
-- (4 Pure-Init Zero-Axiom Theorems)
-- ===========================================================================

-- Theorem 8: Universal C4 Table 1 66-byte packet cache-line misalignment obstruction (over all strides k, offsets, and oversized payloads)
theorem c4_table1_66b_cacheline_misalignment_obstruction (k offset : Nat) :
    ((∃ m : Nat, c4Table1Bytes * k = cacheLineBytes * m) ↔ (∃ t : Nat, k = 32 * t)) ∧
    ((∀ t : Nat, k ≠ 32 * t) → ∀ m : Nat, c4Table1Bytes * k ≠ cacheLineBytes * m) ∧
    (∀ (q1 r1 q2 r2 : Nat),
      offset = cacheLineBytes * q1 + r1 → r1 < cacheLineBytes →
      offset + c4Table1Bytes - 1 = cacheLineBytes * q2 + r2 → r2 < cacheLineBytes →
      q1 < q2) ∧
    (∀ (payloadBytes q1 r1 q2 r2 : Nat), cacheLineBytes < payloadBytes →
      offset = cacheLineBytes * q1 + r1 → r1 < cacheLineBytes →
      offset + payloadBytes - 1 = cacheLineBytes * q2 + r2 → r2 < cacheLineBytes →
      q1 < q2) := by
  have hmul_cancel : ∀ (c a b : Nat), 0 < c → c * a = c * b → a = b := by
    intro c a b hc hab
    rcases Nat.le_total a b with hle | hge
    · rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exfalso
        have hltm : a * c < b * c := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right hlt hc
        rw [Nat.mul_comm a c, Nat.mul_comm b c, hab] at hltm
        exact Nat.not_lt_of_ge (Nat.le_refl _) hltm
    · rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · exact heq.symm
      · exfalso
        have hltm : b * c < a * c := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right hlt hc
        rw [Nat.mul_comm b c, Nat.mul_comm a c, hab] at hltm
        exact Nat.not_lt_of_ge (Nat.le_refl _) hltm
  have hiff : (∃ m : Nat, c4Table1Bytes * k = cacheLineBytes * m) ↔ (∃ t : Nat, k = 32 * t) := by
    constructor
    · rintro ⟨m, hm⟩
      have h2eq : 2 * (33 * k) = 2 * (32 * m) := by
        rw [← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, ← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc]
        exact hm
      have h33 : 33 * k = 32 * m := hmul_cancel 2 (33 * k) (32 * m) (Nat.zero_lt_succ 1) h2eq
      have h32k : 32 * k + k = 32 * m := by
        have hsplit : (32 + 1) * k = 32 * k + 1 * k := Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul 32 1 k
        rw [Nat.one_mul] at hsplit
        rw [← hsplit]
        exact h33
      have hkm : k ≤ m := by
        rcases Nat.le_total k m with hle | hge
        · exact hle
        · rcases Nat.eq_or_lt_of_le hge with heq | hlt
          · rw [heq]; exact Nat.le_refl _
          · exfalso
            have h1 : 32 * m < 32 * k := by
              rw [Nat.mul_comm 32 m, Nat.mul_comm 32 k]
              exact Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right hlt (Nat.zero_lt_succ 31)
            have h2 : 32 * k ≤ 32 * k + k := Nat.le_add_right (32 * k) k
            rw [h32k] at h2
            exact Nat.not_lt_of_ge h2 h1
      rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le hkm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [ht, Nat.mul_add] at h32k
      rw [Nat.add_comm (32 * k) k, Nat.add_comm (32 * k) (32 * t)] at h32k
      exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_right_cancel h32k
    · rintro ⟨t, ht⟩
      refine ⟨33 * t, ?_⟩
      rw [ht, ← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, ← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc]
      rfl
  have hspan : ∀ (payloadBytes q1 r1 q2 r2 : Nat), cacheLineBytes < payloadBytes →
      offset = cacheLineBytes * q1 + r1 → r1 < cacheLineBytes →
      offset + payloadBytes - 1 = cacheLineBytes * q2 + r2 → r2 < cacheLineBytes →
      q1 < q2 := by
    intro payloadBytes q1 r1 q2 r2 hgt ho _ hend hr2
    rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le hgt with ⟨t, ht⟩
    have hsub : offset + payloadBytes - 1 = offset + (cacheLineBytes + t) := by
      rw [ht]
      have h1 : offset + (cacheLineBytes + 1 + t) = (offset + (cacheLineBytes + t)) + 1 := by
        rw [Nat.add_assoc cacheLineBytes 1 t, Nat.add_comm 1 t, ← Nat.add_assoc cacheLineBytes t 1,
            ← Nat.add_assoc offset (cacheLineBytes + t) 1]
      change offset + (cacheLineBytes + 1 + t) - 1 = offset + (cacheLineBytes + t)
      rw [h1]
      rfl
    have hlow : cacheLineBytes * (q1 + 1) ≤ cacheLineBytes * q2 + r2 := by
      rw [← hend, hsub, ho, Nat.mul_add, Nat.mul_one]
      have h1 : cacheLineBytes * q1 + cacheLineBytes ≤ cacheLineBytes * q1 + r1 + cacheLineBytes := by
        rw [Nat.add_assoc (cacheLineBytes * q1) r1 cacheLineBytes, Nat.add_comm r1 cacheLineBytes,
            ← Nat.add_assoc (cacheLineBytes * q1) cacheLineBytes r1]
        exact Nat.le_add_right (cacheLineBytes * q1 + cacheLineBytes) r1
      have h2 : cacheLineBytes * q1 + r1 + cacheLineBytes ≤ cacheLineBytes * q1 + r1 + (cacheLineBytes + t) := by
        rw [← Nat.add_assoc (cacheLineBytes * q1 + r1) cacheLineBytes t]
        exact Nat.le_add_right (cacheLineBytes * q1 + r1 + cacheLineBytes) t
      exact Nat.le_trans h1 h2
    have hhigh : cacheLineBytes * q2 + r2 < cacheLineBytes * (q2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_left hr2 (cacheLineBytes * q2)
    have hprod : cacheLineBytes * (q1 + 1) < cacheLineBytes * (q2 + 1) := Nat.lt_of_le_of_lt hlow hhigh
    rcases Nat.le_total q2 q1 with hle | hge
    · exfalso
      have hm : cacheLineBytes * (q2 + 1) ≤ cacheLineBytes * (q1 + 1) :=
        Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left (Nat.add_le_add_right hle 1) cacheLineBytes
      exact Nat.not_lt_of_ge hm hprod
    · rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · exfalso
        rw [heq] at hprod
        exact Nat.not_lt_of_ge (Nat.le_refl _) hprod
      · exact hlt
  refine ⟨hiff, ?_, fun q1 r1 q2 r2 => hspan c4Table1Bytes q1 r1 q2 r2 (Nat.le_add_right 65 1), hspan⟩
  intro hno m hm
  rcases hiff.mp ⟨m, hm⟩ with ⟨t, ht⟩
  exact hno t ht

-- Theorem 9: Universal V720 uint16_t 64-byte single-cache-line alignment, codebook bit-packing capacity, & exact 4x KV-cache VRAM scaling
theorem v720_uint16_64b_exact_cacheline_alignment_and_vram_4x
    (k base layers kvHeads seqLen : Nat) :
    v720PacketBytes * k = cacheLineBytes * k ∧
    (∀ (q q2 r2 : Nat), base = cacheLineBytes * q →
      base + v720PacketBytes - 1 = cacheLineBytes * q2 + r2 → r2 < cacheLineBytes →
      q2 = q ∧ r2 = cacheLineBytes - 1) ∧
    (∀ (codebookSize idxBits radBits idx rad : Nat),
      codebookSize ≤ 2 ^ idxBits → idx < codebookSize → rad < 2 ^ radBits →
      idx + (2 ^ idxBits) * rad < 2 ^ (idxBits + radBits)) ∧
    (∀ (idx rad : Nat), idx < v720UnionCount → rad < 2 ^ v720RadiusBits →
      idx + (2 ^ v720IndexBits) * rad < 2 ^ (v720IndexBits + v720RadiusBits)) ∧
    layers * 2 * kvHeads * seqLen * 256 = 4 * (layers * 2 * kvHeads * seqLen * v720PacketBytes) ∧
    (0 < layers → 0 < kvHeads → 0 < seqLen →
      layers * 2 * kvHeads * seqLen * v720PacketBytes < layers * 2 * kvHeads * seqLen * 256) := by
  have hpow_add : ∀ (a b : Nat), 2 ^ a * 2 ^ b = 2 ^ (a + b) := by
    intro a b
    induction b with
    | zero =>
      rw [Nat.add_zero]
      change 2 ^ a * 1 = 2 ^ a
      exact Nat.mul_one (2 ^ a)
    | succ m ih =>
      have hstep : a + (m + 1) = (a + m) + 1 := (Nat.add_assoc a m 1).symm
      rw [hstep]
      change 2 ^ a * (2 ^ m * 2) = 2 ^ (a + m) * 2
      rw [← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, ih]
  have hpack_gen : ∀ (codebookSize idxBits radBits idx rad : Nat),
      codebookSize ≤ 2 ^ idxBits → idx < codebookSize → rad < 2 ^ radBits →
      idx + (2 ^ idxBits) * rad < 2 ^ (idxBits + radBits) := by
    intro codebookSize idxBits radBits idx rad hcb hidx hrad
    have hidx_lt : idx < 2 ^ idxBits := Nat.lt_of_lt_of_le hidx hcb
    have h1 : idx + (2 ^ idxBits) * rad < (2 ^ idxBits) + (2 ^ idxBits) * rad :=
      Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_right hidx_lt ((2 ^ idxBits) * rad)
    have h2 : (2 ^ idxBits) + (2 ^ idxBits) * rad = (2 ^ idxBits) * (rad + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : (2 ^ idxBits) * (rad + 1) ≤ (2 ^ idxBits) * (2 ^ radBits) :=
      Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left hrad (2 ^ idxBits)
    rw [h2] at h1
    rw [hpow_add idxBits radBits] at h3
    exact Nat.lt_of_lt_of_le h1 h3
  refine ⟨rfl, ?_, hpack_gen, ?_, ?_, ?_⟩
  · intro q q2 r2 hbase hend hr2
    have hsub : base + v720PacketBytes - 1 = cacheLineBytes * q + 63 := by
      rw [hbase]
      change cacheLineBytes * q + (63 + 1) - 1 = cacheLineBytes * q + 63
      rw [← Nat.add_assoc]
      rfl
    have heq_both : cacheLineBytes * q + 63 = cacheLineBytes * q2 + r2 := by
      rw [← hsub, hend]
    have hq_eq : q2 = q := by
      rcases Nat.le_total q2 q with hle | hge
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact heq
        · exfalso
          have h1 : cacheLineBytes * q2 + r2 < cacheLineBytes * (q2 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_left hr2 (cacheLineBytes * q2)
          have h2 : cacheLineBytes * (q2 + 1) ≤ cacheLineBytes * q :=
            Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left hlt cacheLineBytes
          have h3 : cacheLineBytes * q ≤ cacheLineBytes * q + 63 := Nat.le_add_right _ 63
          rw [heq_both] at h3
          exact Nat.not_lt_of_ge (Nat.le_trans h2 h3) h1
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt
        · exact heq.symm
        · exfalso
          have h1 : cacheLineBytes * q + 63 < cacheLineBytes * (q + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_left (Nat.le_refl 64) (cacheLineBytes * q)
          have h2 : cacheLineBytes * (q + 1) ≤ cacheLineBytes * q2 :=
            Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left hlt cacheLineBytes
          have h3 : cacheLineBytes * q2 ≤ cacheLineBytes * q2 + r2 := Nat.le_add_right _ r2
          rw [← heq_both] at h3
          exact Nat.not_lt_of_ge (Nat.le_trans h2 h3) h1
    refine ⟨hq_eq, ?_⟩
    rw [hq_eq, Nat.add_comm (cacheLineBytes * q) 63, Nat.add_comm (cacheLineBytes * q) r2] at heq_both
    exact (Coxeter600CellHopfEpiJEPA.Poly.nat_add_right_cancel heq_both).symm
  · intro idx rad hidx hrad
    exact hpack_gen v720UnionCount v720IndexBits v720RadiusBits idx rad (Nat.le_add_right 720 304) hidx hrad
  · have h256 : (256 : Nat) = 4 * v720PacketBytes := rfl
    rw [h256, ← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, Nat.mul_comm (layers * 2 * kvHeads * seqLen) 4,
        Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc]
  · intro hl hh hs
    have h1 : 0 < layers * 2 := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_pos hl (Nat.zero_lt_succ 1)
    have h2 : 0 < layers * 2 * kvHeads := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_pos h1 hh
    have h3 : 0 < layers * 2 * kvHeads * seqLen := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_pos h2 hs
    rw [Nat.mul_comm (layers * 2 * kvHeads * seqLen) v720PacketBytes,
        Nat.mul_comm (layers * 2 * kvHeads * seqLen) 256]
    exact Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right (Nat.le_add_right 65 191) h3

-- Theorem 10: Universal warp-tiling LUT register upper/lower bounds, spill-vs-fit separation, & register-pressure reduction
theorem lut60_axis_major_spill_vs_token_transposed_30x_register_bound :
    (∀ (axes width k q r : Nat), 0 < width → axes ≤ k * width →
      axes + width - 1 = q * width + r → q ≤ k) ∧
    (∀ (axes width k q r : Nat), 0 < width → k * width < axes →
      axes + width - 1 = q * width + r → r < width → k < q) ∧
    (∀ (axes width cap k q r : Nat), 0 < width → cap < axes → k ≤ cap → axes ≤ k * width →
      axes + width - 1 = q * width + r → q ≤ cap ∧ cap < axes) ∧
    (∀ (axes factor q : Nat), axes = factor * q → 1 < factor → 0 < q → q < axes) := by
  have hub : ∀ (axes width k q r : Nat), 0 < width → axes ≤ k * width →
      axes + width - 1 = q * width + r → q ≤ k := by
    intro axes width k q r hw hle hdiv
    cases width with
    | zero => cases hw
    | succ w =>
      have hnum : axes + (w + 1) - 1 = axes + w := by
        rw [← Nat.add_assoc]
        rfl
      rw [hnum] at hdiv
      have hbound : axes + w < (k + 1) * (w + 1) := by
        have h1 : axes + w ≤ k * (w + 1) + w := Nat.add_le_add_right hle w
        have h2 : (k * (w + 1) + w) + 1 = (k + 1) * (w + 1) := by
          rw [Nat.add_assoc, Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.one_mul]
        have hlt : k * (w + 1) + w < (k + 1) * (w + 1) := by
          change (k * (w + 1) + w) + 1 ≤ (k + 1) * (w + 1)
          rw [h2]
          exact Nat.le_refl _
        exact Nat.lt_of_le_of_lt h1 hlt
      rcases Nat.le_total (k + 1) q with hge | hle_k1
      · exfalso
        have hm : (k + 1) * (w + 1) ≤ q * (w + 1) := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_right hge (w + 1)
        have hd : q * (w + 1) ≤ axes + w := by
          rw [hdiv]
          exact Nat.le_add_right (q * (w + 1)) r
        exact Nat.not_lt_of_ge (Nat.le_trans hm hd) hbound
      · rcases Nat.eq_or_lt_of_le hle_k1 with heq | hstrict
        · exfalso
          have hm : (k + 1) * (w + 1) ≤ q * (w + 1) := by rw [← heq]; exact Nat.le_refl _
          have hd : q * (w + 1) ≤ axes + w := by
            rw [hdiv]
            exact Nat.le_add_right (q * (w + 1)) r
          exact Nat.not_lt_of_ge (Nat.le_trans hm hd) hbound
        · exact Nat.le_of_lt_succ hstrict
  refine ⟨hub, ?_, ?_, ?_⟩
  · intro axes width k q r hw hgt hdiv hr
    cases width with
    | zero => cases hw
    | succ w =>
      have hnum : axes + (w + 1) - 1 = axes + w := by
        rw [← Nat.add_assoc]
        rfl
      rw [hnum] at hdiv
      have hlow : (k + 1) * (w + 1) ≤ axes + w := by
        have h1 : k * (w + 1) + 1 + w ≤ axes + w := Nat.add_le_add_right hgt w
        have h2 : k * (w + 1) + 1 + w = (k + 1) * (w + 1) := by
          rw [Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm 1 w]
        rw [h2] at h1
        exact h1
      have hhigh : axes + w < (q + 1) * (w + 1) := by
        rw [hdiv, Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.one_mul]
        exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_left hr (q * (w + 1))
      have hprod : (k + 1) * (w + 1) < (q + 1) * (w + 1) := Nat.lt_of_le_of_lt hlow hhigh
      rcases Nat.le_total q k with hle_q | hge_q
      · exfalso
        have hm : (q + 1) * (w + 1) ≤ (k + 1) * (w + 1) :=
          Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_right (Nat.add_le_add_right hle_q 1) (w + 1)
        exact Nat.not_lt_of_ge hm hprod
      · rcases Nat.eq_or_lt_of_le hge_q with heq | hlt_q
        · exfalso
          rw [heq] at hprod
          exact Nat.not_lt_of_ge (Nat.le_refl _) hprod
        · exact hlt_q
  · intro axes width cap k q r hw hcap hk hle hdiv
    exact ⟨Nat.le_trans (hub axes width k q r hw hle hdiv) hk, hcap⟩
  · intro axes factor q hax hf hq
    rw [hax]
    have h1 : 1 * q < factor * q := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right hf hq
    rw [Nat.one_mul] at h1
    exact h1

-- Pure-Init Structural 16-Bit Bitwise OR (Zero Axioms)
def natBitOrAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    let ba := a % 2
    let bb := b % 2
    (ba + bb - ba * bb) + 2 * natBitOrAux fuel (a / 2) (b / 2)

def natBitOr16 (a b : Nat) : Nat :=
  natBitOrAux 16 a b

-- Theorem 11: Exact V720 uint16_t bit-packing (rad << 10) | idx injectivity, symmetric bounds, & boundary round-trip (universal over idx < 1024, rad < 64)
theorem c4_v720_codebook_bit_packing_injective_and_bounds
    (idx1 rad1 idx2 rad2 : Nat)
    (hidx1 : idx1 < 1024) (hrad1 : rad1 < 64)
    (hidx2 : idx2 < 1024) (hrad2 : rad2 < 64) :
    idx1 + 1024 * rad1 < 65536 ∧
    idx2 + 1024 * rad2 < 65536 ∧
    (idx1 + 1024 * rad1 = idx2 + 1024 * rad2 → idx1 = idx2 ∧ rad1 = rad2) ∧
    (719 + 1024 * 63) % 1024 = 719 ∧
    (719 + 1024 * 63) / 1024 = 63 ∧
    natBitOr16 (63 <<< 10) 719 = 719 + 1024 * 63 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · have hrad_le : rad1 ≤ 63 := Nat.le_of_lt_succ hrad1
    have hm : 1024 * rad1 ≤ 1024 * 63 := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left hrad_le 1024
    exact Nat.lt_of_lt_of_le (Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_right hidx1 (1024 * rad1))
                             (Nat.add_le_add_left hm 1024)
  · have hrad_le : rad2 ≤ 63 := Nat.le_of_lt_succ hrad2
    have hm : 1024 * rad2 ≤ 1024 * 63 := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left hrad_le 1024
    exact Nat.lt_of_lt_of_le (Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_right hidx2 (1024 * rad2))
                             (Nat.add_le_add_left hm 1024)
  · intro heq
    have hrad : rad1 = rad2 := by
      rcases Nat.le_total rad1 rad2 with h12 | h21
      · rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le h12 with ⟨k, hk⟩
        cases k with
        | zero => rw [hk, Nat.add_zero]
        | succ m =>
          exfalso
          rw [hk, Nat.mul_add] at heq
          have h1 : idx1 + 1024 * rad1 = (idx2 + 1024 * (m + 1)) + 1024 * rad1 := by
            rw [heq, Nat.add_assoc, Nat.add_comm (1024 * rad1) (1024 * (m + 1)), ← Nat.add_assoc]
          have hidx_eq : idx1 = idx2 + 1024 * (m + 1) := Coxeter600CellHopfEpiJEPA.Poly.nat_add_right_cancel h1
          have hge1024 : 1024 ≤ idx1 := by
            rw [hidx_eq]
            have hm1 : 1024 ≤ 1024 * (m + 1) := by
              change 1024 ≤ 1024 * m + 1024
              exact Nat.le_add_left 1024 (1024 * m)
            exact Nat.le_trans hm1 (Nat.le_add_left (1024 * (m + 1)) idx2)
          exact Nat.not_lt_of_ge hge1024 hidx1
      · rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le h21 with ⟨k, hk⟩
        cases k with
        | zero => rw [hk, Nat.add_zero]
        | succ m =>
          exfalso
          rw [hk, Nat.mul_add] at heq
          have h1 : (idx1 + 1024 * (m + 1)) + 1024 * rad2 = idx2 + 1024 * rad2 := by
            rw [← heq, Nat.add_assoc, Nat.add_comm (1024 * rad2) (1024 * (m + 1)), ← Nat.add_assoc]
          have hidx_eq : idx1 + 1024 * (m + 1) = idx2 := Coxeter600CellHopfEpiJEPA.Poly.nat_add_right_cancel h1
          have hge1024 : 1024 ≤ idx2 := by
            rw [← hidx_eq]
            have hm1 : 1024 ≤ 1024 * (m + 1) := by
              change 1024 ≤ 1024 * m + 1024
              exact Nat.le_add_left 1024 (1024 * m)
            exact Nat.le_trans hm1 (Nat.le_add_left (1024 * (m + 1)) idx1)
          exact Nat.not_lt_of_ge hge1024 hidx2
    rw [hrad] at heq
    exact ⟨Coxeter600CellHopfEpiJEPA.Poly.nat_add_right_cancel heq, hrad⟩

-- ===========================================================================
-- FAMILY 3: Exact Two-Sided Quaternion RoPE, Hopf 2*beta Doubling, & 0-bpw k_bias
-- (6 Pure-Init Zero-Axiom Theorems, Universally Quantified Over Int)
-- ===========================================================================

-- Theorem 12: Exact two-sided quaternion RoPE identity pL * q * pR = RoPE(a+b, a-b) AND sign-swap bug pL * q * pR^-1 swaps angles!
theorem quaternion_rope_two_sided_exact_identity (cL sL cR sR : Int) (q : Q4Int) :
    let pL : Q4Int := { w := cL, x := sL, y := 0, z := 0 }
    let pR : Q4Int := { w := cR, x := sR, y := 0, z := 0 }
    let pRInv : Q4Int := { w := cR, x := -sR, y := 0, z := 0 }
    let cA := cL * cR - sL * sR
    let sA := sL * cR + cL * sR
    let cB := cL * cR + sL * sR
    let sB := sL * cR - cL * sR
    Q4Int.qmul (Q4Int.qmul pL q) pR = rope4 cA sA cB sB q ∧
    Q4Int.qmul (Q4Int.qmul pL q) pRInv = rope4 cB sB cA sA q ∧
    (Q4Int.qmul (Q4Int.qmul pL { w := 1, x := 0, y := 0, z := 0 }) pR).w -
    (Q4Int.qmul (Q4Int.qmul pL { w := 1, x := 0, y := 0, z := 0 }) pRInv).w = -2 * (sL * sR) := by
  cases q with | mk qw qx qy qz =>
  let env : Nat → Int := fun
    | 0 => cL | 1 => sL | 2 => cR | 3 => sR
    | 4 => qw | 5 => qx | 6 => qy | _ => qz
  refine ⟨?_, ?_, ?_⟩
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Pw e12Rw rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Px e12Rx rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Py e12Ry rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Pz e12Rz rfl)
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Iw e12Sw rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Ix e12Sx rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Iy e12Sy rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12Iz e12Sz rfl)
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e12DiffL e12DiffR rfl

-- Theorem 13: Exact RoPE action on all 4 quaternion basis elements {1, i, j, k}, general scaled norm identity, & exact unit-rotor SO(4) isometry corollary
theorem quaternion_rope_basis_action_and_isometry (cA sA cB sB : Int) (q : Q4Int) :
    rope4 cA sA cB sB { w := 1, x := 0, y := 0, z := 0 } = { w := cA, x := sA, y := 0, z := 0 } ∧
    rope4 cA sA cB sB { w := 0, x := 1, y := 0, z := 0 } = { w := -sA, x := cA, y := 0, z := 0 } ∧
    rope4 cA sA cB sB { w := 0, x := 0, y := 1, z := 0 } = { w := 0, x := 0, y := cB, z := sB } ∧
    rope4 cA sA cB sB { w := 0, x := 0, y := 0, z := 1 } = { w := 0, x := 0, y := -sB, z := cB } ∧
    Q4Int.normSq (rope4 cA sA cB sB q) =
      (cA * cA + sA * sA) * (q.w * q.w + q.x * q.x) +
      (cB * cB + sB * sB) * (q.y * q.y + q.z * q.z) ∧
    (cA * cA + sA * sA = 1 → cB * cB + sB * sB = 1 →
      Q4Int.normSq (rope4 cA sA cB sB q) = Q4Int.normSq q) := by
  let env : Nat → Int := fun
    | 0 => cA | 1 => sA | 2 => cB | 3 => sB
    | 4 => q.w | 5 => q.x | 6 => q.y | _ => q.z
  have hscaled : Q4Int.normSq (rope4 cA sA cB sB q) =
      (cA * cA + sA * sA) * (q.w * q.w + q.x * q.x) +
      (cB * cB + sB * sB) * (q.y * q.y + q.z * q.z) :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e13Lhs e13Rhs rfl
  refine ⟨?_, ?_, ?_, ?_, hscaled, ?_⟩
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pl 1)) (pm (pv 1) (pl 0))) (pv 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 1) (pl 1)) (pm (pv 0) (pl 0))) (pv 1) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 2) (pl 0)) (pm (pv 3) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 3) (pl 0)) (pm (pv 2) (pl 0))) (pl 0) rfl)
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pl 0)) (pm (pv 1) (pl 1))) (pn (pv 1)) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 1) (pl 0)) (pm (pv 0) (pl 1))) (pv 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 2) (pl 0)) (pm (pv 3) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 3) (pl 0)) (pm (pv 2) (pl 0))) (pl 0) rfl)
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 1) (pl 0)) (pm (pv 0) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 2) (pl 1)) (pm (pv 3) (pl 0))) (pv 2) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 3) (pl 1)) (pm (pv 2) (pl 0))) (pv 3) rfl)
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 0) (pl 0)) (pm (pv 1) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 1) (pl 0)) (pm (pv 0) (pl 0))) (pl 0) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps (pm (pv 2) (pl 0)) (pm (pv 3) (pl 1))) (pn (pv 3)) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 3) (pl 0)) (pm (pv 2) (pl 1))) (pv 2) rfl)
  · intro hA hB
    rw [hscaled, hA, hB, Coxeter600CellHopfEpiJEPA.Poly.int_one_mul, Coxeter600CellHopfEpiJEPA.Poly.int_one_mul]
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pa (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))) (pa (pm (pv 6) (pv 6)) (pm (pv 7) (pv 7))))
      (pa (pa (pa (pm (pv 4) (pv 4)) (pm (pv 5) (pv 5))) (pm (pv 6) (pv 6))) (pm (pv 7) (pv 7))) rfl

-- Theorem 14: Exact Hopf fibration S^3 -> S^2 polynomial sphere identity ||pi(q)||^2 = ||q||^4
theorem hopf_fibration_s3_to_s2_sphere_identity (q : Q4Int) :
    Vec3Int.normSq (hopfMap q) = Q4Int.normSq q * Q4Int.normSq q := by
  cases q with | mk a b c d =>
  let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
  exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e14Lhs e14Rhs rfl

-- Theorem 15: Exact Hopf left S^1-fiber invariance & right 2*beta base-azimuth doubling (general scaled polynomial & exact unit-rotor corollaries)
theorem hopf_left_fiber_invariance_and_right_2beta_doubling (cL sL cR sR : Int) (q : Q4Int) :
    let pL : Q4Int := { w := cL, x := sL, y := 0, z := 0 }
    let pR : Q4Int := { w := cR, x := sR, y := 0, z := 0 }
    let nL := cL * cL + sL * sL
    let nR := cR * cR + sR * sR
    let c2B := cR * cR - sR * sR
    let s2B := 2 * cR * sR
    hopfMap (Q4Int.qmul pL q) = Vec3Int.scale nL (hopfMap q) ∧
    (hopfMap (Q4Int.qmul q pR)).x = (rotZ c2B s2B (hopfMap q)).x ∧
    (hopfMap (Q4Int.qmul q pR)).y = (rotZ c2B s2B (hopfMap q)).y ∧
    (hopfMap (Q4Int.qmul q pR)).z = nR * (hopfMap q).z ∧
    (nL = 1 → hopfMap (Q4Int.qmul pL q) = hopfMap q) ∧
    (nR = 1 → hopfMap (Q4Int.qmul q pR) = rotZ c2B s2B (hopfMap q)) := by
  cases q with | mk qw qx qy qz =>
  let env : Nat → Int := fun
    | 0 => cL | 1 => sL | 2 => cR | 3 => sR
    | 4 => qw | 5 => qx | 6 => qy | _ => qz
  have hL : hopfMap (Q4Int.qmul { w := cL, x := sL, y := 0, z := 0 } { w := qw, x := qx, y := qy, z := qz }) =
      Vec3Int.scale (cL * cL + sL * sL) (hopfMap { w := qw, x := qx, y := qy, z := qz }) :=
    Coxeter600CellHopfEpiJEPA.Poly.mk_eq3 Vec3Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15Lx (pm e15NL e15Hx) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15Ly (pm e15NL e15Hy) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15Lz (pm e15NL e15Hz) rfl)
  have hRx : (hopfMap (Q4Int.qmul { w := qw, x := qx, y := qy, z := qz } { w := cR, x := sR, y := 0, z := 0 })).x =
      (rotZ (cR * cR - sR * sR) (2 * cR * sR) (hopfMap { w := qw, x := qx, y := qy, z := qz })).x :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15RxH e15RxT rfl
  have hRy : (hopfMap (Q4Int.qmul { w := qw, x := qx, y := qy, z := qz } { w := cR, x := sR, y := 0, z := 0 })).y =
      (rotZ (cR * cR - sR * sR) (2 * cR * sR) (hopfMap { w := qw, x := qx, y := qy, z := qz })).y :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15RyH e15RyT rfl
  have hRz : (hopfMap (Q4Int.qmul { w := qw, x := qx, y := qy, z := qz } { w := cR, x := sR, y := 0, z := 0 })).z =
      (cR * cR + sR * sR) * (hopfMap { w := qw, x := qx, y := qy, z := qz }).z :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e15RzH (pm e15NR e15Hz) rfl
  refine ⟨hL, hRx, hRy, hRz, ?_, ?_⟩
  · intro h1
    rw [hL, h1]
    unfold Vec3Int.scale
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq3 Vec3Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.int_one_mul _) (Coxeter600CellHopfEpiJEPA.Poly.int_one_mul _) (Coxeter600CellHopfEpiJEPA.Poly.int_one_mul _)
  · intro h1
    have hRz1 : (hopfMap (Q4Int.qmul { w := qw, x := qx, y := qy, z := qz } { w := cR, x := sR, y := 0, z := 0 })).z =
        (rotZ (cR * cR - sR * sR) (2 * cR * sR) (hopfMap { w := qw, x := qx, y := qy, z := qz })).z := by
      rw [hRz, h1, Coxeter600CellHopfEpiJEPA.Poly.int_one_mul]; rfl
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq3 Vec3Int.mk hRx hRy hRz1

-- Theorem 16: Exact 0-bpw Linear-RoPE k_bias separation, universal quantizer residual independence quantErr(RoPE(x+b)-RoPE(b)) = quantErr(RoPE(x)), & explicit non-zero b witness
theorem rope_linear_kbias_separation_and_zero_bpw_residual
    (cA sA cB sB : Int) (x b qx : Q4Int) (Q : Q4Int → Q4Int) :
    let bWitness : Q4Int := { w := 1000000000, x := -1000000000, y := 333333333, z := -142857142 }
    let xWitness : Q4Int := { w := 3, x := -5, y := 11, z := 2 }
    rope4 cA sA cB sB (Q4Int.add x b) = Q4Int.add (rope4 cA sA cB sB x) (rope4 cA sA cB sB b) ∧
    Q4Int.sub (rope4 cA sA cB sB (Q4Int.add x b))
              (Q4Int.add (rope4 cA sA cB sB qx) (rope4 cA sA cB sB b)) =
      rope4 cA sA cB sB (Q4Int.sub x qx) ∧
    quantErr Q (Q4Int.sub (rope4 cA sA cB sB (Q4Int.add x b)) (rope4 cA sA cB sB b)) =
      quantErr Q (rope4 cA sA cB sB x) ∧
    0 < Q4Int.normSq bWitness ∧
    rope4 3 4 5 12 (Q4Int.add xWitness bWitness) ≠ rope4 3 4 5 12 xWitness ∧
    Q4Int.sub (rope4 3 4 5 12 (Q4Int.add xWitness bWitness)) (rope4 3 4 5 12 bWitness) =
      rope4 3 4 5 12 xWitness := by
  cases x with | mk xw xx xy xz =>
  cases b with | mk bw bx by0 bz =>
  cases qx with | mk qxw qxx qxy qxz =>
  let envA : Nat → Int := fun
    | 0 => cA | 1 => sA | 2 => xw | 3 => xx
    | 4 => bw | 5 => bx | 6 => qxw | _ => qxx
  let envB : Nat → Int := fun
    | 0 => cB | 1 => sB | 2 => xy | 3 => xz
    | 4 => by0 | 5 => bz | 6 => qxy | _ => qxz
  have hlin : rope4 cA sA cB sB (Q4Int.add { w := xw, x := xx, y := xy, z := xz } { w := bw, x := bx, y := by0, z := bz }) =
      Q4Int.add (rope4 cA sA cB sB { w := xw, x := xx, y := xy, z := xz })
                (rope4 cA sA cB sB { w := bw, x := bx, y := by0, z := bz }) :=
    Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envA
          (ps (pm (pv 0) (pa (pv 2) (pv 4))) (pm (pv 1) (pa (pv 3) (pv 5))))
          (pa (ps (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))) (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envA
          (pa (pm (pv 1) (pa (pv 2) (pv 4))) (pm (pv 0) (pa (pv 3) (pv 5))))
          (pa (pa (pm (pv 1) (pv 2)) (pm (pv 0) (pv 3))) (pa (pm (pv 1) (pv 4)) (pm (pv 0) (pv 5)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envB
          (ps (pm (pv 0) (pa (pv 2) (pv 4))) (pm (pv 1) (pa (pv 3) (pv 5))))
          (pa (ps (pm (pv 0) (pv 2)) (pm (pv 1) (pv 3))) (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envB
          (pa (pm (pv 1) (pa (pv 2) (pv 4))) (pm (pv 0) (pa (pv 3) (pv 5))))
          (pa (pa (pm (pv 1) (pv 2)) (pm (pv 0) (pv 3))) (pa (pm (pv 1) (pv 4)) (pm (pv 0) (pv 5)))) rfl)
  refine ⟨hlin, ?_, ?_, ?_, ?_, rfl⟩
  · exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envA
          (ps (ps (pm (pv 0) (pa (pv 2) (pv 4))) (pm (pv 1) (pa (pv 3) (pv 5))))
              (pa (ps (pm (pv 0) (pv 6)) (pm (pv 1) (pv 7))) (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5)))))
          (ps (pm (pv 0) (ps (pv 2) (pv 6))) (pm (pv 1) (ps (pv 3) (pv 7)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envA
          (ps (pa (pm (pv 1) (pa (pv 2) (pv 4))) (pm (pv 0) (pa (pv 3) (pv 5))))
              (pa (pa (pm (pv 1) (pv 6)) (pm (pv 0) (pv 7))) (pa (pm (pv 1) (pv 4)) (pm (pv 0) (pv 5)))))
          (pa (pm (pv 1) (ps (pv 2) (pv 6))) (pm (pv 0) (ps (pv 3) (pv 7)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envB
          (ps (ps (pm (pv 0) (pa (pv 2) (pv 4))) (pm (pv 1) (pa (pv 3) (pv 5))))
              (pa (ps (pm (pv 0) (pv 6)) (pm (pv 1) (pv 7))) (ps (pm (pv 0) (pv 4)) (pm (pv 1) (pv 5)))))
          (ps (pm (pv 0) (ps (pv 2) (pv 6))) (pm (pv 1) (ps (pv 3) (pv 7)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq envB
          (ps (pa (pm (pv 1) (pa (pv 2) (pv 4))) (pm (pv 0) (pa (pv 3) (pv 5))))
              (pa (pa (pm (pv 1) (pv 6)) (pm (pv 0) (pv 7))) (pa (pm (pv 1) (pv 4)) (pm (pv 0) (pv 5)))))
          (pa (pm (pv 1) (ps (pv 2) (pv 6))) (pm (pv 0) (ps (pv 3) (pv 7)))) rfl)
  · have hcancel : Q4Int.sub
        (rope4 cA sA cB sB (Q4Int.add { w := xw, x := xx, y := xy, z := xz } { w := bw, x := bx, y := by0, z := bz }))
        (rope4 cA sA cB sB { w := bw, x := bx, y := by0, z := bz }) =
        rope4 cA sA cB sB { w := xw, x := xx, y := xy, z := xz } := by
      rw [hlin]
      have hsub_add : ∀ u v : Q4Int, Q4Int.sub (Q4Int.add u v) v = u := by
        intro u v
        cases u with | mk uw ux uy uz =>
        cases v with | mk vw vx vy vz =>
        let e2 : Nat → Int := fun | 0 => uw | 1 => ux | 2 => uy | 3 => uz | 4 => vw | 5 => vx | 6 => vy | _ => vz
        exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq4 Q4Int.mk
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pa (pv 0) (pv 4)) (pv 4)) (pv 0) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pa (pv 1) (pv 5)) (pv 5)) (pv 1) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pa (pv 2) (pv 6)) (pv 6)) (pv 2) rfl)
          (Coxeter600CellHopfEpiJEPA.Poly.poly_eq e2 (ps (pa (pv 3) (pv 7)) (pv 7)) (pv 3) rfl)
      exact hsub_add _ _
    rw [hcancel]
  · exact Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 2131519273909297052) rfl
  · intro heq
    have hw : (rope4 3 4 5 12 (Q4Int.add { w := 3, x := -5, y := 11, z := 2 }
                { w := 1000000000, x := -1000000000, y := 333333333, z := -142857142 })).w =
              (rope4 3 4 5 12 { w := 3, x := -5, y := 11, z := 2 }).w := congrArg Q4Int.w heq
    have hnat : (7000000029 : Nat) = 29 := Int.ofNat.inj hw
    have hle : 30 ≤ 29 := by rw [← hnat]; exact Nat.le_add_right 30 6999999999
    exact Nat.not_succ_le_self 29 hle

-- Theorem 17: Exact Query-Key RoPE adjoint inner-product invariance & C6 zero-multiply Z[phi] query decomposition
theorem rope_adjoint_query_key_inner_product_invariance
    (cA sA cB sB : Int) (q k : Q4Int) (qa qb : Int) :
    Q4Int.dot q (rope4 cA sA cB sB k) = Q4Int.dot (rope4 cA (-sA) cB (-sB) q) k ∧
    ZPhi.mul { a := qa, b := 0 } { a := qb, b := 1 } =
      ZPhi.add (ZPhi.scale qb { a := qa, b := 0 }) (ZPhi.mul { a := qa, b := 0 } ZPhi.phi) := by
  refine ⟨?_, ?_⟩
  · cases q with | mk qw qx qy qz =>
    cases k with | mk kw kx ky kz =>
    let env : Nat → Int := fun
      | 0 => cA | 1 => sA | 2 => cB | 3 => sB
      | 4 => qw | 5 => qx | 6 => qy | 7 => qz
      | 8 => kw | 9 => kx | 10 => ky | _ => kz
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e17Lhs e17Rhs rfl
  · let env : Nat → Int := fun | 0 => qa | _ => qb
    exact Coxeter600CellHopfEpiJEPA.Poly.mk_eq2 ZPhi.mk
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 1)) (pm (pl 0) (pl 1)))
                             (pa (pm (pv 1) (pv 0)) (pa (pm (pv 0) (pl 0)) (pm (pl 0) (pl 1)))) rfl)
      (Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pa (pm (pv 0) (pl 1)) (pm (pl 0) (pv 1))) (pm (pl 0) (pl 1)))
                             (pa (pm (pv 1) (pl 0)) (pa (pa (pm (pv 0) (pl 1)) (pm (pl 0) (pl 0))) (pm (pl 0) (pl 1)))) rfl)

-- ===========================================================================
-- FAMILY 4: Exact ANNA S^(C-1) Rank-1 Antipodal Collapse vs EpiJEPA Gram-Det
--           + Girih / Al-Kashi / Al-Tusi Heritage Bridge
-- (7 Pure-Init Zero-Axiom Theorems)
-- ===========================================================================

-- Theorem 18: Exact ANNA spherical chordal-to-Dirichlet identity ||z_a - z_b||^2 = 2*(R^2 - <z_a, z_b>)
theorem anna_spherical_chordal_dirichlet_identity (za zb : Q4Int) (R2 : Int)
    (ha : Q4Int.normSq za = R2) (hb : Q4Int.normSq zb = R2) :
    Q4Int.normSq (Q4Int.sub za zb) = 2 * (R2 - Q4Int.dot za zb) := by
  have hgen : Q4Int.normSq (Q4Int.sub za zb) =
      Q4Int.normSq za + Q4Int.normSq zb - 2 * Q4Int.dot za zb := by
    cases za with | mk aw ax ay az =>
    cases zb with | mk bw bx by0 bz =>
    let env : Nat → Int := fun
      | 0 => aw | 1 => ax | 2 => ay | 3 => az
      | 4 => bw | 5 => bx | 6 => by0 | _ => bz
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e18Lhs e18Rhs rfl
  rw [hgen, ha, hb]
  let env2 : Nat → Int := fun | 0 => R2 | _ => Q4Int.dot za zb
  exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env2
    (ps (pa (pv 0) (pv 0)) (pm (pl 2) (pv 1)))
    (pm (pl 2) (ps (pv 0) (pv 1))) rfl

-- Theorem 19: Explicit ANNA Rank-1 Antipodal Collapse Witness (4-row matrix, zero mean, unit variance, unit sphere, formal offset_share = 0 vs shifted > 0, genuine j != i Dirichlet energy L_ANNA = 0 vs pair > 0, ALL 2x2 minors vanish!)
theorem anna_rank1_antipodal_collapse_zero_dirichlet_witness (m : Int) (si sr vj vs : Int) :
    annaRows4.length = 4 ∧
    rowSumQ4 annaRows4 = { w := 0, x := 0, y := 0, z := 0 } ∧
    m * annaVPlus.w + m * annaVMinus.w = 0 ∧
    m * (annaVPlus.w * annaVPlus.w) + m * (annaVMinus.w * annaVMinus.w) = 2 * m ∧
    annaRows4.all (fun r => Coxeter600CellHopfEpiJEPA.Poly.intCmp (Q4Int.normSq r) 4) = true ∧
    offsetShareNum annaRows4 = 0 ∧
    offsetShareDen annaRows4 = 64 ∧
    0 < offsetShareNum annaRowsShifted ∧
    annaDirichletEnergy annaRows4 = 0 ∧
    annaDirichletEnergy annaRowsPair = 32 ∧
    det2 (si * vj) (si * vs) (sr * vj) (sr * vs) = 0 := by
  let env : Nat → Int := fun | 0 => m | 1 => si | 2 => sr | 3 => vj | _ => vs
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pl 1)) (pm (pv 0) (pl (-1)))) (pl 0) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pa (pm (pv 0) (pm (pl 1) (pl 1))) (pm (pv 0) (pm (pl (-1)) (pl (-1)))))
      (pm (pl 2) (pv 0)) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 15) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (ps (pm (pm (pv 1) (pv 3)) (pm (pv 2) (pv 4))) (pm (pm (pv 1) (pv 4)) (pm (pv 2) (pv 3))))
      (pl 0) rfl

-- Theorem 20: Exact EpiJEPA Gram-determinant barrier: det(I_n + eta*u*u^T) = 1 + n*eta (n=2,3)
-- AND universal rational strict inequality q^(n-1)*(q + n*p) < (q + p)^n for ALL n >= 2, eta = p/q > 0!
theorem epijepa_gram_det_rank1_vs_orthogonal_exact_inequality
    (eta : Int) (s1 s2 s3 : Int)
    (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) (hs3 : s3 * s3 = 1) :
    det2 (1 + eta * (s1 * s1)) (eta * (s1 * s2))
         (eta * (s2 * s1))     (1 + eta * (s2 * s2)) = 1 + 2 * eta ∧
    det3 (1 + eta * (s1 * s1)) (eta * (s1 * s2))     (eta * (s1 * s3))
         (eta * (s2 * s1))     (1 + eta * (s2 * s2)) (eta * (s2 * s3))
         (eta * (s3 * s1))     (eta * (s3 * s2))     (1 + eta * (s3 * s3)) = 1 + 3 * eta ∧
    (∀ (n p q : Nat), 2 ≤ n → 1 ≤ p → 1 ≤ q → q ^ (n - 1) * (q + n * p) < (q + p) ^ n) := by
  refine ⟨?_, ?_, ?_⟩
  · let env : Nat → Int := fun | 0 => eta | 1 => s1 | _ => s2
    have h1 : det2 (1 + eta * (s1 * s1)) (eta * (s1 * s2))
                   (eta * (s2 * s1))     (1 + eta * (s2 * s2)) =
              1 + eta * (s1 * s1) + eta * (s2 * s2) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (ps (pm (pa (pl 1) (pm (pv 0) (pm (pv 1) (pv 1))))
                (pa (pl 1) (pm (pv 0) (pm (pv 2) (pv 2)))))
            (pm (pm (pv 0) (pm (pv 1) (pv 2)))
                (pm (pv 0) (pm (pv 2) (pv 1)))))
        (pa (pa (pl 1) (pm (pv 0) (pm (pv 1) (pv 1)))) (pm (pv 0) (pm (pv 2) (pv 2)))) rfl
    rw [h1, hs1, hs2]
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pa (pa (pl 1) (pm (pv 0) (pl 1))) (pm (pv 0) (pl 1)))
      (pa (pl 1) (pm (pl 2) (pv 0))) rfl
  · let env : Nat → Int := fun | 0 => eta | 1 => s1 | 2 => s2 | _ => s3
    have h3 : det3 (1 + eta * (s1 * s1)) (eta * (s1 * s2))     (eta * (s1 * s3))
                   (eta * (s2 * s1))     (1 + eta * (s2 * s2)) (eta * (s2 * s3))
                   (eta * (s3 * s1))     (eta * (s3 * s2))     (1 + eta * (s3 * s3)) =
              1 + eta * (s1 * s1) + eta * (s2 * s2) + eta * (s3 * s3) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e20Det3 e20Det3Rhs rfl
    rw [h3, hs1, hs2, hs3]
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pa (pa (pa (pl 1) (pm (pv 0) (pl 1))) (pm (pv 0) (pl 1))) (pm (pv 0) (pl 1)))
      (pa (pl 1) (pm (pl 3) (pv 0))) rfl
  · intro n p q hn hp hq
    rcases Coxeter600CellHopfEpiJEPA.Poly.nat_exists_add_of_le hn with ⟨k, hk⟩
    rw [hk]
    have hsub : 2 + k - 1 = k + 1 := by
      rw [Nat.add_comm 2 k]
      rfl
    rw [hsub, Nat.add_comm 2 k]
    clear hn hk hsub n
    induction k with
    | zero =>
      have hpos_p2 : 0 < p * p := Coxeter600CellHopfEpiJEPA.Poly.nat_mul_pos hp hp
      have h2p : 2 * p = p + p := by
        rw [Nat.mul_comm]
        change p * 1 + p = p + p
        rw [Nat.mul_one]
      have h_lhs : q ^ 1 * (q + 2 * p) = q * q + (q * p + q * p) := by
        have hq1 : q ^ 1 = q := by change 1 * q = q; rw [Nat.one_mul]
        rw [hq1, h2p, Nat.mul_add, Nat.mul_add]
      have h_rhs : (q + p) ^ 2 = (q * q + (q * p + q * p)) + p * p := by
        change (1 * (q + p)) * (q + p) = (q * q + (q * p + q * p)) + p * p
        rw [Nat.one_mul, Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm p q]
        rw [← Nat.add_assoc, Nat.add_assoc (q * q) (q * p) (q * p)]
      change q ^ 1 * (q + 2 * p) < (q + p) ^ 2
      rw [h_lhs, h_rhs]
      exact Coxeter600CellHopfEpiJEPA.Poly.nat_add_lt_add_left hpos_p2 (q * q + (q * p + q * p))
    | succ m ih =>
      have hqp_pos : 0 < q + p := Nat.lt_of_lt_of_le hq (Nat.le_add_right q p)
      have hstep : q ^ (m + 1) * (q + (m + 2) * p) * (q + p) < (q + p) ^ (m + 3) := by
        change q ^ (m + 1) * (q + (m + 2) * p) * (q + p) < (q + p) ^ (m + 2) * (q + p)
        exact Coxeter600CellHopfEpiJEPA.Poly.nat_mul_lt_mul_of_pos_right ih hqp_pos
      have hle_mid : q ^ (m + 2) * (q + (m + 3) * p) ≤ q ^ (m + 1) * (q + (m + 2) * p) * (q + p) := by
        have hpow : q ^ (m + 2) = q ^ (m + 1) * q := rfl
        rw [hpow, Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc]
        apply Coxeter600CellHopfEpiJEPA.Poly.nat_mul_le_mul_left
        have hl : q * (q + (m + 3) * p) = q * q + ((m + 2) * (q * p) + q * p) := by
          rw [Nat.mul_add]
          apply congrArg (q * q + ·)
          have hm3 : (m + 3) * p = (m + 2) * p + p := by
            change ((m + 2) + 1) * p = (m + 2) * p + p
            rw [Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.one_mul]
          rw [hm3, Nat.mul_add, ← Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc, Nat.mul_comm q (m + 2), Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc]
        have hr : (q + (m + 2) * p) * (q + p) =
            (q * q + ((m + 2) * (q * p) + q * p)) + (m + 2) * (p * p) := by
          rw [Coxeter600CellHopfEpiJEPA.Poly.nat_add_mul, Nat.mul_add, Nat.mul_add]
          rw [Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc (m + 2) p q, Nat.mul_comm p q, Coxeter600CellHopfEpiJEPA.Poly.nat_mul_assoc (m + 2) p p]
          rw [← Nat.add_assoc, Nat.add_assoc (q * q) (q * p) ((m + 2) * (q * p)),
              Nat.add_comm (q * p) ((m + 2) * (q * p))]
        rw [hl, hr]
        exact Nat.le_add_right _ _
      exact Nat.lt_of_le_of_lt hle_mid hstep

-- Theorem 21: Explicit 4x4 Gram-determinant separation on concrete ANNA antipodal witness vs Hadamard-4 orthogonal frame
theorem epijepa_gram_det_4x4_antipodal_witness_separation (eta : Int) :
    det4 (1 + eta) eta       eta       eta
         eta       (1 + eta) eta       eta
         eta       eta       (1 + eta) eta
         eta       eta       eta       (1 + eta) = 1 + 4 * eta ∧
    det4 (1 + eta) 0         0         0
         0         (1 + eta) 0         0
         0         0         (1 + eta) 0
         0         0         0         (1 + eta) =
      (1 + 4 * eta) + eta * eta * (6 + 4 * eta + eta * eta) ∧
    (0 < eta → 1 + 4 * eta < (1 + 4 * eta) + eta * eta * (6 + 4 * eta + eta * eta)) := by
  let env : Nat → Int := fun _ => eta
  refine ⟨?_, ?_, ?_⟩
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e21Rank1Det (pa (pl 1) (pm (pl 4) (pv 0))) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e21OrthoDet e21OrthoRhs rfl
  · intro heta
    have he2 : 0 < eta * eta := Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos heta heta
    have h4e : 0 < 4 * eta := Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos (Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 3) rfl) heta
    have h6 : (0 : Int) < 6 := Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_succ (k := 5) rfl
    have h4e_nn : 0 ≤ 4 * eta := by
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_lt_elim h4e with ⟨k, hk⟩
      rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero] at hk
      exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero]; exact hk)
    have h64 : 0 < 6 + 4 * eta := Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg h6 h4e_nn
    have hfac : 0 < 6 + 4 * eta + eta * eta :=
      Coxeter600CellHopfEpiJEPA.Poly.int_add_pos_of_pos_of_nonneg h64 (Coxeter600CellHopfEpiJEPA.Poly.int_sq_nonneg eta)
    have hgap : 0 < eta * eta * (6 + 4 * eta + eta * eta) := Coxeter600CellHopfEpiJEPA.Poly.int_mul_pos he2 hfac
    apply Coxeter600CellHopfEpiJEPA.Poly.int_lt_of_sub_pos
    have hsub : ((1 + 4 * eta) + eta * eta * (6 + 4 * eta + eta * eta)) - (1 + 4 * eta) =
                eta * eta * (6 + 4 * eta + eta * eta) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (ps e21OrthoRhs (pa (pl 1) (pm (pl 4) (pv 0))))
        (pm (pm (pv 0) (pv 0)) (pa (pa (pl 6) (pm (pl 4) (pv 0))) (pm (pv 0) (pv 0)))) rfl
    rw [hsub]
    exact hgap

-- Theorem 22: Heritage Girih decagonal strapwork ring (1/2)Z[phi] Chebyshev closure & V120 coordinate bridge
theorem heritage_girih_half_zphi_closure_and_v120_bridge :
    let c0 : ZPhi := { a := 2, b := 0 }
    let c1 : ZPhi := { a := 0, b := 1 }
    let c2 : ZPhi := { a := -1, b := 1 }
    let c3 : ZPhi := { a := 1, b := -1 }
    let c4 : ZPhi := { a := 0, b := -1 }
    let c5 : ZPhi := { a := -2, b := 0 }
    ZPhi.mul c1 c1 = ZPhi.add c2 c0 ∧
    ZPhi.mul c1 c2 = ZPhi.add c3 c1 ∧
    ZPhi.mul c1 c3 = ZPhi.add c4 c2 ∧
    ZPhi.mul c1 c4 = ZPhi.add c5 c3 ∧
    v120Verts.all (fun v =>
      let ok := fun (z : ZPhi) =>
        (Coxeter600CellHopfEpiJEPA.Poly.intCmp z.a (-2) || Coxeter600CellHopfEpiJEPA.Poly.intCmp z.a (-1) || Coxeter600CellHopfEpiJEPA.Poly.intCmp z.a 0 ||
         Coxeter600CellHopfEpiJEPA.Poly.intCmp z.a 1 || Coxeter600CellHopfEpiJEPA.Poly.intCmp z.a 2) &&
        (Coxeter600CellHopfEpiJEPA.Poly.intCmp z.b (-1) || Coxeter600CellHopfEpiJEPA.Poly.intCmp z.b 0 || Coxeter600CellHopfEpiJEPA.Poly.intCmp z.b 1)
      ok v.w && ok v.x && ok v.y && ok v.z) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact Coxeter600CellHopfEpiJEPA.Poly.list_all_chunks6 v120StratumAxis v120StratumHypercube
    v120GoldenA v120GoldenB v120GoldenC v120GoldenD _ rfl rfl rfl rfl rfl rfl

-- Theorem 23: Heritage Jamshid al-Kashi (1427 CE) rationalized chord-doubling & cubic fixed-point contraction (1/225 sexagesimal & 1/625)
theorem heritage_kashi_rational_chord_and_cubic_contraction (R c s x y B : Int)
    (hcirc : c * c + s * s = R * R)
    (hx : x * x ≤ B * B) (hy : y * y ≤ B * B) :
    (2 * R * R - 2 * R * c) * (2 * R * R + 2 * R * c) = (2 * R * s) * (2 * R * s) ∧
    (4 * x * x * x - 4 * y * y * y) = 4 * (x - y) * (x * x + x * y + y * y) ∧
    2 * (x * x + x * y + y * y) ≤ 6 * (B * B) ∧
    kashiContractionDen * (4 * 3 * kashiBoundB * kashiBoundB) = 3 * kashiSexagesimalR * kashiSexagesimalR ∧
    625 * (4 * 3 * 1 * 1) = 3 * 50 * 50 := by
  let env : Nat → Int := fun | 0 => R | 1 => c | 2 => s | 3 => x | 4 => y | _ => B
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · have h1 : (2 * R * R - 2 * R * c) * (2 * R * R + 2 * R * c) =
              4 * R * R * (R * R - c * c) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (pm (ps (pm (pm (pl 2) (pv 0)) (pv 0)) (pm (pm (pl 2) (pv 0)) (pv 1)))
            (pa (pm (pm (pl 2) (pv 0)) (pv 0)) (pm (pm (pl 2) (pv 0)) (pv 1))))
        (pm (pm (pm (pl 4) (pv 0)) (pv 0)) (ps (pm (pv 0) (pv 0)) (pm (pv 1) (pv 1)))) rfl
    have h2 : R * R - c * c = s * s := by
      rw [← hcirc]
      exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (ps (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2))) (pm (pv 1) (pv 1)))
        (pm (pv 2) (pv 2)) rfl
    rw [h1, h2]
    exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pm (pm (pm (pl 4) (pv 0)) (pv 0)) (pm (pv 2) (pv 2)))
      (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (ps (pm (pm (pm (pl 4) (pv 3)) (pv 3)) (pv 3))
          (pm (pm (pm (pl 4) (pv 4)) (pv 4)) (pv 4)))
      (pm (pm (pl 4) (ps (pv 3) (pv 4)))
          (pa (pa (pm (pv 3) (pv 3)) (pm (pv 3) (pv 4))) (pm (pv 4) (pv 4)))) rfl
  · apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg
    have hdecomp : 6 * (B * B) - 2 * (x * x + x * y + y * y) =
        3 * (B * B - x * x) + 3 * (B * B - y * y) + (x - y) * (x - y) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (ps (pm (pl 6) (pm (pv 5) (pv 5)))
            (pm (pl 2) (pa (pa (pm (pv 3) (pv 3)) (pm (pv 3) (pv 4))) (pm (pv 4) (pv 4)))))
        (pa (pa (pm (pl 3) (ps (pm (pv 5) (pv 5)) (pm (pv 3) (pv 3))))
                (pm (pl 3) (ps (pm (pv 5) (pv 5)) (pm (pv 4) (pv 4)))))
            (pm (ps (pv 3) (pv 4)) (ps (pv 3) (pv 4)))) rfl
    rw [hdecomp]
    have hx_nn : 0 ≤ B * B - x * x := by
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_le_elim hx with ⟨k, hk⟩
      exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := k)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero]; exact hk)
    have hy_nn : 0 ≤ B * B - y * y := by
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_le_elim hy with ⟨k, hk⟩
      exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := k)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero]; exact hk)
    have h3x : 0 ≤ 3 * (B * B - x * x) := by
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_le_elim hx_nn with ⟨k, hk⟩
      rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero] at hk
      rw [hk]
      exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 3 * k)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero]; rfl)
    have h3y : 0 ≤ 3 * (B * B - y * y) := by
      rcases Coxeter600CellHopfEpiJEPA.Poly.int_le_elim hy_nn with ⟨k, hk⟩
      rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero] at hk
      rw [hk]
      exact Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_ofNat (k := 3 * k)
        (by rw [Coxeter600CellHopfEpiJEPA.Poly.int_sub_eq_add_neg, Coxeter600CellHopfEpiJEPA.Poly.int_neg_zero, Coxeter600CellHopfEpiJEPA.Poly.int_add_zero]; rfl)
    exact Coxeter600CellHopfEpiJEPA.Poly.int_add_nonneg (Coxeter600CellHopfEpiJEPA.Poly.int_add_nonneg h3x h3y) (Coxeter600CellHopfEpiJEPA.Poly.int_sq_nonneg (x - y))

-- Theorem 24: Heritage Nasir al-Din al-Tusi (1261 CE) counter-rotating rolling-circle rectilinear trajectory & SO(2)xSO(2) -> SU(2)_L x SU(2)_R isoclinic split
theorem heritage_tusi_couple_sum_difference_and_isoclinic_bridge (R cL sL cR sR : Int) :
    let xTusi := R * cL + R * cL
    let yTusi := R * sL + R * (-sL)
    let cA := cL * cR - sL * sR
    let sA := sL * cR + cL * sR
    let cB := cL * cR + sL * sR
    let sB := sL * cR - cL * sR
    (yTusi = 0) ∧
    (xTusi * xTusi + yTusi * yTusi + (2 * R * sL) * (2 * R * sL) =
      4 * (R * R) * (cL * cL + sL * sL)) ∧
    (xTusi * xTusi ≤ 4 * (R * R) * (cL * cL + sL * sL)) ∧
    cA * cA + sA * sA = (cL * cL + sL * sL) * (cR * cR + sR * sR) ∧
    cB * cB + sB * sB = (cL * cL + sL * sL) * (cR * cR + sR * sR) ∧
    cA + cB = 2 * cL * cR ∧
    cB - cA = 2 * sL * sR ∧
    sA + sB = 2 * sL * cR ∧
    sA - sB = 2 * cL * sR := by
  let env : Nat → Int := fun | 0 => R | 1 => cL | 2 => sL | 3 => cR | _ => sR
  have hy0 : R * sL + R * (-sL) = 0 :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2)))) (pl 0) rfl
  have hrect : (R * cL + R * cL) * (R * cL + R * cL) +
      (R * sL + R * (-sL)) * (R * sL + R * (-sL)) + (2 * R * sL) * (2 * R * sL) =
      4 * (R * R) * (cL * cL + sL * sL) :=
    Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
      (pa (pa (pm (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))) (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))))
              (pm (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2)))) (pa (pm (pv 0) (pv 2)) (pm (pv 0) (pn (pv 2))))))
          (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))))
      (pm (pm (pl 4) (pm (pv 0) (pv 0))) (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2)))) rfl
  refine ⟨hy0, hrect, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Coxeter600CellHopfEpiJEPA.Poly.int_le_of_sub_nonneg
    have hdiff : 4 * (R * R) * (cL * cL + sL * sL) - (R * cL + R * cL) * (R * cL + R * cL) =
        (2 * R * sL) * (2 * R * sL) :=
      Coxeter600CellHopfEpiJEPA.Poly.poly_eq env
        (ps (pm (pm (pl 4) (pm (pv 0) (pv 0))) (pa (pm (pv 1) (pv 1)) (pm (pv 2) (pv 2))))
            (pm (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1))) (pa (pm (pv 0) (pv 1)) (pm (pv 0) (pv 1)))))
        (pm (pm (pm (pl 2) (pv 0)) (pv 2)) (pm (pm (pl 2) (pv 0)) (pv 2))) rfl
    rw [hdiff]
    exact Coxeter600CellHopfEpiJEPA.Poly.int_sq_nonneg (2 * R * sL)
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e24LhsA e24NLR rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env e24LhsB e24NLR rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa e24CA e24CB) (pm (pm (pl 2) (pv 1)) (pv 3)) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps e24CB e24CA) (pm (pm (pl 2) (pv 2)) (pv 4)) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (pa e24SA e24SB) (pm (pm (pl 2) (pv 2)) (pv 3)) rfl
  · exact Coxeter600CellHopfEpiJEPA.Poly.poly_eq env (ps e24SA e24SB) (pm (pm (pl 2) (pv 1)) (pv 4)) rfl

end Coxeter600CellHopfEpiJEPA
