import Init

namespace Symmetric

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Stage where
  gates : List (Int × Int)
  outputs : List Int

-- BEGIN CIRCUIT
def u : Stage := ⟨[(3, 2), (5, -3), (2, -1), (6, 5), (7, 1),
  (10, 8), (8, -6), (9, 7), (14, -12), (6, -4),
  (16, -7), (17, -12), (18, -14)],
  [-13, 7, 18, 8, 17, 2, -14, -9, -15, 5, -10, 11, 12, 19]⟩
def v : Stage := ⟨[(5, -3), (3, 2), (8, 1), (2, -1), (6, 5),
  (9, 3), (7, -6), (11, 7), (6, -4), (15, -8),
  (16, -14), (17, 12)],
  [14, 7, 17, 8, 5, 18, -9, 10, 3, 16, 11, -12, 13, 2]⟩
def w : Stage := ⟨[(-1, -11), (13, 15), (-11, 16), (-12, 8), (-7, 18),
  (8, 19), (17, -2), (20, 4), (-10, 17), (23, -4),
  (6, -20), (25, -2), (18, 22), (27, 9), (21, -5),
  (3, 14), (30, 24), (31, 26), (32, -5), (22, -14),
  (-15, -21), (35, 9)],
  [19, -26, 36, 34, 33, 29, 28, 24, -16]⟩
-- END CIRCUIT

-- Integer representatives of F₃. Reduction can be delayed until the output.
def bal (x : Int) : Int := (x + 1) % 3 - 1

def wire (width : Nat) (xs : List Int) (i : Int) : Int :=
  let x := xs.getD (width - i.natAbs) 0
  if i < 0 then -x else x

def run (s : Stage) (xs : List Int) : List Int :=
  let ys := s.gates.zipIdx.foldl (fun a g =>
    let read := wire (xs.length + g.2) a
    (read g.1.1 + read g.1.2) :: a) xs.reverse
  s.outputs.map (wire (xs.length + s.gates.length) ys)

def good (n : Nat) (i : Int) : Bool := i != 0 && i.natAbs ≤ n

def valid (s : Stage) (n : Nat) : Bool :=
  s.gates.zipIdx.all (fun (g, i) => good (n+i) g.1 && good (n+i) g.2) &&
  s.outputs.all (good (n+s.gates.length))

theorem wellFormed : valid u 6 ∧ valid v 6 ∧ valid w 14 := by decide +kernel

def products (x y : List Int) : List Int :=
  (run u x).zipWith (· * ·) (run v y)

def execute (x y : List Int) := (run w (products x y)).map (· % 3)

theorem productCount (x y : List Int) : (products x y).length = 14 := by
  simp only [products, List.length_zipWith, run, List.length_map]
  rfl

theorem additionCount :
    (u.gates.length, v.gates.length, w.gates.length) = (13,12,22) ∧
    u.gates.length + v.gates.length + w.gates.length = 47 ∧
    (u.outputs.length, v.outputs.length, w.outputs.length) = (14,14,9) := by
  decide +kernel

def unit (n i : Nat) : List Int := (List.range n).map fun j => if j = i then 1 else 0
def column (s : Stage) (n i : Nat) := (run s (unit n i)).map bal
def coeffs (s : Stage) (n : Nat) := ((List.range n).map (column s n)).flatten

theorem height :
    let cs := coeffs u 6 ++ coeffs v 6 ++ coeffs w 14
    cs.length = 294 ∧ cs.all (fun z => z.natAbs ≤ 1) ∧ cs.contains 1 ∧ cs.contains (-1) := by
  decide +kernel

def nz (s : Stage) (n : Nat) := ((coeffs s n).filter (· != 0)).length

theorem support :
    (nz u 6, nz v 6, nz w 14) = (38,34,47) ∧
    nz u 6 + nz v 6 + nz w 14 = 119 ∧
    nz u 6 + nz v 6 + nz w 14 - (14 + 14 + 9) = 82 := by decide +kernel

abbrev Input := Fin 6 → Int

-- Upper triangle by rows: 00, 01, 02, 11, 12, 22.
def entry (x : Input) (i j : Nat) : Int :=
  let a := min i j
  let b := max i j
  (List.ofFn x).getD (a * (5-a) / 2 + b) 0

def standard (x y : Input) (o : Nat) : Int :=
  let i := o / 3
  let j := o % 3
  (entry x i 0 * entry y 0 j + entry x i 1 * entry y 1 j + entry x i 2 * entry y 2 j) % 3

def basis (i : Fin 6) : Input := fun j => if j = i then 1 else 0

def contract (a b : Fin 6) (o : Fin 9) : Int :=
  let us := column u 6 a.val
  let vs := column v 6 b.val
  ((List.range 14).map fun t =>
    us.getD t 0 * vs.getD t 0 * (column w 14 t).getD o.val 0).sum % 3

theorem tensorIdentity : ∀ (a b : Fin 6) (o : Fin 9),
    contract a b o = standard (basis a) (basis b) o.val := by decide +kernel

theorem rankAtMost14 :
    ∃ (a b : Nat → Fin 6 → Int) (c : Nat → Fin 9 → Int),
      ∀ i j o, ((List.range 14).map fun t => a t i * b t j * c t o).sum % 3 =
        standard (basis i) (basis j) o.val := by
  refine ⟨(fun t i => (column u 6 i.val).getD t 0),
          (fun t j => (column v 6 j.val).getD t 0),
          (fun t o => (column w 14 t).getD o.val 0), ?_⟩
  exact tensorIdentity

private theorem consEq {a b : Int} {xs ys : List Int}
    (l : a = b) (r : xs = ys) : a :: xs = b :: ys := by rw [l,r]

private theorem modEq {a b : Int} (c : Int) (h : a = b + 3 * c) :
    a % 3 = b % 3 := by rw [h, Int.add_mul_emod_self_left]

-- Each subgoal expands the actual wires by definitional equality.
-- The supplied correction polynomial times three is the integer discrepancy.
theorem multiply (x y : Input) :
    execute (List.ofFn x) (List.ofFn y) = (List.range 9).map (standard x y) := by
  refine consEq ?_ ?_
  · change (-(-(((x 1) + -(x 0)) + ((x 2) + (x 1))) * -(((y 2) + (y 1)) + (y 0))) + (-((((x 2) + (x
      1)) + (x 0)) * -((((y 2) + (y 1)) + (y 0)) + (y 2))) + (-((x 1) + -(x 0)) * ((y 1) + -(y
      0))))) % 3 = ((x 0) * (y 0) + (x 1) * (y 1) + (x 2) * (y 2)) % 3
    refine modEq ((1 : Int) * (x 0) * (y 1) + (1 : Int) * (x 0) * (y 2) + (-1 : Int) * (x 1) * (y
      1)) ?_
    grind
  refine consEq ?_ ?_
  · change -((((x 1) * (((((y 5) + -(y 3)) + -((y 2) + (y 1))) + -(((y 5) + (y 4)) + ((y 4) + -(y
      2)))) + ((((y 2) + (y 1)) + (y 0)) + (y 2)))) + -((-((x 1) + -(x 0)) * ((y 1) + -(y 0))) +
      (-(-(((x 1) + -(x 0)) + ((x 2) + (x 1))) * -(((y 2) + (y 1)) + (y 0))) + (-((((x 2) + (x 1)) +
      (x 0)) * -((((y 2) + (y 1)) + (y 0)) + (y 2))) + (-((x 1) + -(x 0)) * ((y 1) + -(y 0))))))) +
      -(((x 2) + (x 1)) * ((y 4) + -(y 2)))) % 3 = ((x 0) * (y 1) + (x 1) * (y 3) + (x 2) * (y 4)) %
      3
    refine modEq ((1 : Int) * (x 0) * (y 1) + (1 : Int) * (x 0) * (y 2) + (-1 : Int) * (x 1) * (y 1)
      + (-1 : Int) * (x 1) * (y 2) + (1 : Int) * (x 1) * (y 4)) ?_
    grind
  refine consEq ?_ ?_
  · change ((-(-(-(((x 4) + -(x 2)) + -(x 5)) * (((y 5) + (y 4)) + ((y 4) + -(y 2)))) + -(-((x 5) +
      (x 4)) * ((y 5) + (y 4)))) + -((-(-((x 5) + (x 4)) * ((y 5) + (y 4))) + (((((x 5) + (x 4)) +
      ((x 4) + -(x 2))) * (((y 4) + -(y 2)) + -(y 5))) + (-(-(((x 4) + -(x 2)) + -(x 5)) * (((y 5) +
      (y 4)) + ((y 4) + -(y 2)))) + -(-((x 5) + (x 4)) * ((y 5) + (y 4)))))) + -(((x 2) + (x 1)) *
      ((y 4) + -(y 2))))) + (-((((x 1) + -(x 0)) + ((x 2) + (x 1))) + -(((x 5) + (x 4)) + ((x 4) +
      -(x 2)))) * (y 2))) % 3 = ((x 0) * (y 2) + (x 1) * (y 4) + (x 2) * (y 5)) % 3
    refine modEq ((-1 : Int) * (x 1) * (y 2) + (-2 : Int) * (x 2) * (y 2) + (2 : Int) * (x 2) * (y
      4) + (2 : Int) * (x 4) * (y 2) + (-3 : Int) * (x 4) * (y 4) + (-1 : Int) * (x 4) * (y 5)) ?_
    grind
  refine consEq ?_ ?_
  · change ((((-((x 1) + -(x 0)) * ((y 1) + -(y 0))) + (-(-(((x 1) + -(x 0)) + ((x 2) + (x 1))) *
      -(((y 2) + (y 1)) + (y 0))) + (-((((x 2) + (x 1)) + (x 0)) * -((((y 2) + (y 1)) + (y 0)) + (y
      2))) + (-((x 1) + -(x 0)) * ((y 1) + -(y 0)))))) + (((x 4) + -(x 2)) * ((y 2) + (y 1)))) +
      -((((((x 5) + -(x 3)) + -((x 2) + (x 1))) + -(((x 5) + (x 4)) + ((x 4) + -(x 2)))) + -(((x 1)
      + -(x 0)) + ((x 2) + (x 1)))) * (y 1))) % 3 = ((x 1) * (y 0) + (x 3) * (y 1) + (x 4) * (y 2))
      % 3
    refine modEq ((1 : Int) * (x 0) * (y 1) + (1 : Int) * (x 0) * (y 2) + (1 : Int) * (x 4) * (y 1))
      ?_
    grind
  refine consEq ?_ ?_
  · change (((((((((x 5) + -(x 3)) + -((x 2) + (x 1))) + -(((x 5) + (x 4)) + ((x 4) + -(x 2)))) *
      ((((y 5) + -(y 3)) + -((y 2) + (y 1))) + -(((y 5) + (y 4)) + ((y 4) + -(y 2))))) + ((((((x 5)
      + -(x 3)) + -((x 2) + (x 1))) + -(((x 5) + (x 4)) + ((x 4) + -(x 2)))) + -(((x 1) + -(x 0)) +
      ((x 2) + (x 1)))) * (y 1))) + ((-((x 4) * (((y 5) + -(y 3)) + -((y 2) + (y 1)))) + (-(-((x 5)
      + (x 4)) * ((y 5) + (y 4))) + (((((x 5) + (x 4)) + ((x 4) + -(x 2))) * (((y 4) + -(y 2)) + -(y
      5))) + (-(-(((x 4) + -(x 2)) + -(x 5)) * (((y 5) + (y 4)) + ((y 4) + -(y 2)))) + -(-((x 5) +
      (x 4)) * ((y 5) + (y 4))))))) + -(((x 4) + -(x 2)) * ((y 2) + (y 1))))) + ((((x 1) * (((((y 5)
      + -(y 3)) + -((y 2) + (y 1))) + -(((y 5) + (y 4)) + ((y 4) + -(y 2)))) + ((((y 2) + (y 1)) +
      (y 0)) + (y 2)))) + -((-((x 1) + -(x 0)) * ((y 1) + -(y 0))) + (-(-(((x 1) + -(x 0)) + ((x 2)
      + (x 1))) * -(((y 2) + (y 1)) + (y 0))) + (-((((x 2) + (x 1)) + (x 0)) * -((((y 2) + (y 1)) +
      (y 0)) + (y 2))) + (-((x 1) + -(x 0)) * ((y 1) + -(y 0))))))) + -(((x 2) + (x 1)) * ((y 4) +
      -(y 2))))) + -((((x 5) + -(x 3)) + -((x 2) + (x 1))) * (y 4))) % 3 = ((x 1) * (y 1) + (x 3) *
      (y 3) + (x 4) * (y 4)) % 3
    refine modEq ((-1 : Int) * (x 0) * (y 1) + (-1 : Int) * (x 0) * (y 2) + (1 : Int) * (x 1) * (y
      2) + (1 : Int) * (x 2) * (y 2) + (-1 : Int) * (x 2) * (y 4) + (1 : Int) * (x 3) * (y 4) + (-1
      : Int) * (x 4) * (y 2) + (1 : Int) * (x 4) * (y 3) + (3 : Int) * (x 4) * (y 4)) ?_
    grind
  refine consEq ?_ ?_
  · change (((-(-((x 5) + (x 4)) * ((y 5) + (y 4))) + (((((x 5) + (x 4)) + ((x 4) + -(x 2))) * (((y
      4) + -(y 2)) + -(y 5))) + (-(-(((x 4) + -(x 2)) + -(x 5)) * (((y 5) + (y 4)) + ((y 4) + -(y
      2)))) + -(-((x 5) + (x 4)) * ((y 5) + (y 4)))))) + -(((x 2) + (x 1)) * ((y 4) + -(y 2)))) +
      -((((x 5) + -(x 3)) + -((x 2) + (x 1))) * (y 4))) % 3 = ((x 1) * (y 2) + (x 3) * (y 4) + (x 4)
      * (y 5)) % 3
    refine modEq ((1 : Int) * (x 2) * (y 2) + (-1 : Int) * (x 2) * (y 4) + (-1 : Int) * (x 4) * (y
      2) + (2 : Int) * (x 4) * (y 4)) ?_
    grind
  refine consEq ?_ ?_
  · change (((-((((x 2) + (x 1)) + (x 0)) * -((((y 2) + (y 1)) + (y 0)) + (y 2))) + (-((x 1) + -(x
      0)) * ((y 1) + -(y 0)))) + (((-((x 1) + -(x 0)) * ((y 1) + -(y 0))) + (-(-(((x 1) + -(x 0)) +
      ((x 2) + (x 1))) * -(((y 2) + (y 1)) + (y 0))) + (-((((x 2) + (x 1)) + (x 0)) * -((((y 2) + (y
      1)) + (y 0)) + (y 2))) + (-((x 1) + -(x 0)) * ((y 1) + -(y 0)))))) + (((x 4) + -(x 2)) * ((y
      2) + (y 1))))) + (-((((x 1) + -(x 0)) + ((x 2) + (x 1))) + -(((x 5) + (x 4)) + ((x 4) + -(x
      2)))) * (y 2))) % 3 = ((x 2) * (y 0) + (x 4) * (y 1) + (x 5) * (y 2)) % 3
    refine modEq ((2 : Int) * (x 0) * (y 1) + (2 : Int) * (x 0) * (y 2) + (1 : Int) * (x 1) * (y 0)
      + (-1 : Int) * (x 1) * (y 1) + (1 : Int) * (x 4) * (y 2)) ?_
    grind
  refine consEq ?_ ?_
  · change ((-((x 4) * (((y 5) + -(y 3)) + -((y 2) + (y 1)))) + (-(-((x 5) + (x 4)) * ((y 5) + (y
      4))) + (((((x 5) + (x 4)) + ((x 4) + -(x 2))) * (((y 4) + -(y 2)) + -(y 5))) + (-(-(((x 4) +
      -(x 2)) + -(x 5)) * (((y 5) + (y 4)) + ((y 4) + -(y 2)))) + -(-((x 5) + (x 4)) * ((y 5) + (y
      4))))))) + -(((x 4) + -(x 2)) * ((y 2) + (y 1)))) % 3 = ((x 2) * (y 1) + (x 4) * (y 3) + (x 5)
      * (y 4)) % 3
    refine modEq ((1 : Int) * (x 2) * (y 2) + (-1 : Int) * (x 2) * (y 4) + (-1 : Int) * (x 4) * (y
      2) + (2 : Int) * (x 4) * (y 4)) ?_
    grind
  refine consEq ?_ ?_
  · change -(((((x 5) + (x 4)) + ((x 4) + -(x 2))) * (((y 4) + -(y 2)) + -(y 5))) + (-(-(((x 4) +
      -(x 2)) + -(x 5)) * (((y 5) + (y 4)) + ((y 4) + -(y 2)))) + -(-((x 5) + (x 4)) * ((y 5) + (y
      4))))) % 3 = ((x 2) * (y 2) + (x 4) * (y 4) + (x 5) * (y 5)) % 3
    refine modEq ((-1 : Int) * (x 2) * (y 2) + (1 : Int) * (x 2) * (y 4) + (1 : Int) * (x 4) * (y 2)
      + (-2 : Int) * (x 4) * (y 4)) ?_
    grind
  rfl

#print axioms wellFormed
#print axioms productCount
#print axioms additionCount
#print axioms height
#print axioms support
#print axioms tensorIdentity
#print axioms rankAtMost14
#print axioms consEq
#print axioms modEq
#print axioms multiply
end Symmetric
