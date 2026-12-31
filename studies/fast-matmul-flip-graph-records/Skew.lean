import Init

namespace Skew
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Stage where
  gates : List (Int × Int)
  outputs : List Int

-- BEGIN CIRCUIT
def u : Stage := ⟨[(-6, 3), (-5, 1), (-6, 2), (-9, 1), (-5, 3), (-7, 1)
  , (8, 6), (11, -4), (6, 4), (15, 1), (-3, 2), (17, 4)],
  [3, 4, 10, 7, -8, -3, -4, -2, -2, -6, 9, -11, 12, 13, 14, -16, -15, -5, 1, -18, 17, -5]⟩
def v : Stage := ⟨[(-6, 4), (-7, 1), (8, 3), (2, 1), (6, 5), (11, 1)
  , (8, 2), (9, 2), (6, 3), (9, 5), (8, 5), (10, 6)],
  [8, 9, 5, -7, 10, 3, 4, 12, 2, 6, 11, 13, 4, 2, 14, 3, 15, 5, 1, 16, 17, 18]⟩
def w : Stage := ⟨[(6, 2), (-10, -7), (11, -10), (5, 19), (-4, 10), (10, 6)
  , (28, 18), (1, 22), (30, 12), (-1, -27), (14, 26), (20, 23)
  , (34, 21), (-24, 9), (25, 8), (2, 24), (38, 17), (16, 10)
  , (40, -17), (22, 26), (-19, 7), (43, 18), (15, 23), (45, 12)
  , (3, 25), (13, 27), (1, 21), (49, 8), (-19, 6), (51, 9)],
  [52, 50, 48, 47, 46, 44, 42, 41, 39, 37, 36, 35, 33, 32, 31, 29]⟩
-- END CIRCUIT

-- New wires are pushed at the head of a reversed tape.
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

theorem wellFormed : valid u 6 ∧ valid v 6 ∧ valid w 22 := by decide +kernel

def products (x y : List Int) : List Int :=
  (run u x).zipWith (· * ·) (run v y)

def execute (x y : List Int) := run w (products x y)

theorem productCount (x y : List Int) : (products x y).length = 22 := by
  simp only [products, List.length_zipWith, run, List.length_map]
  rfl

theorem additionCount :
    (u.gates.length, v.gates.length, w.gates.length) = (12,12,30) ∧
    u.gates.length + v.gates.length + w.gates.length = 54 ∧
    (u.outputs.length, v.outputs.length, w.outputs.length) = (22,22,16) := by
  decide +kernel

def unit (n i : Nat) : List Int := (List.range n).map fun j => if j = i then 1 else 0
def columns (s : Stage) (n : Nat) := (List.range n).map fun i => run s (unit n i)
def coeffs (s : Stage) (n : Nat) := (columns s n).flatten

theorem height :
    let cs := coeffs u 6 ++ coeffs v 6 ++ coeffs w 22
    cs.length = 616 ∧ cs.all (fun z => z.natAbs ≤ 1) ∧ cs.contains 1 ∧ cs.contains (-1) := by
  decide +kernel

def nz (s : Stage) (n : Nat) := ((coeffs s n).filter (· != 0)).length

theorem support :
    (nz u 6, nz v 6, nz w 22) = (40,49,51) ∧
    nz u 6 + nz v 6 + nz w 22 - (22+22+16) = 80 := by decide +kernel

abbrev Input := Fin 6 → Int

def above (x : Input) (i j : Nat) : Int :=
  (List.ofFn x).getD (i * (7-i) / 2 + j - i - 1) 0

def entry (x : Input) (i j : Nat) : Int :=
  if i < j then above x i j else if j < i then -above x j i else 0

def standard (x y : Input) (o : Nat) : Int :=
  let i := o / 4
  let j := o % 4
  entry x i 0 * entry y 0 j + entry x i 1 * entry y 1 j +
    entry x i 2 * entry y 2 j + entry x i 3 * entry y 3 j

def basis (i : Fin 6) : Input := fun j => if j = i then 1 else 0

def contract (a b : Fin 6) (o : Fin 16) : Int :=
  let us := run u (List.ofFn (basis a))
  let vs := run v (List.ofFn (basis b))
  let ws := columns w 22
  ((List.range 22).map fun t =>
    us.getD t 0 * vs.getD t 0 * (ws.getD t []).getD o.val 0).sum

theorem tensorIdentity : ∀ (a b : Fin 6) (o : Fin 16),
    contract a b o = standard (basis a) (basis b) o.val := by decide +kernel

-- An explicit rank upper bound for the tensor. The contracted index
-- ranges over the 22 elements of List.range 22.
theorem rankAtMost22 :
    ∃ (a b : Nat → Fin 6 → Int) (c : Nat → Fin 16 → Int),
      ∀ i j o, ((List.range 22).map fun t => a t i * b t j * c t o).sum =
        standard (basis i) (basis j) o.val := by
  refine ⟨(fun t i => (run u (List.ofFn (basis i))).getD t 0),
          (fun t j => (run v (List.ofFn (basis j))).getD t 0),
          (fun t o => ((columns w 22).getD t []).getD o.val 0), ?_⟩
  exact tensorIdentity

private theorem consEq {a b : Int} {xs ys : List Int} (l : a = b) (r : xs = ys) : a :: xs = b :: ys := by rw [l,r]

-- A direct expansion of the executable circuit for arbitrary entries.
-- Each change of goal uses definitional equality.
theorem multiply (x y : Input) :
    execute (List.ofFn x) (List.ofFn y) = (List.range 16).map (standard x y) := by
  refine consEq ?_ ?_
  · change ((-((x 0) * (y 0)) + (-(x 2) * (y 2))) + (-(x 1) * (y 1))) =
      (0 : Int) * (0 : Int) + (x 0) * -(y 0) + (x 1) * -(y 1) + (x 2) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + ((-(x 2) + (x 1)) * ((-(-(y 5) + (y 3)) + (y
      0)) + (y 4)))) + (-(x 1) * (((y 5) + (y 4)) + (y 0)))) =
      (0 : Int) * (y 0) + (x 0) * (0 : Int) + (x 1) * -(y 3) + (x 2) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change (((-(-(x 5) + (x 2)) + (x 0)) * (y 3)) + (-((-(x 5) + (x 2)) * -(-(y 5) + (y 3))) + (-(x
      5) * (y 5)))) =
      (0 : Int) * (y 1) + (x 0) * (y 3) + (x 1) * (0 : Int) + (x 2) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(-(x 5) + (x 1)) + (x 0)) * (y 4)) + (((-(x 5) + (x 1)) * ((y 5) + (y 4))) + -(-(x 5)
      * (y 5)))) =
      (0 : Int) * (y 2) + (x 0) * (y 4) + (x 1) * (y 5) + (x 2) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change (((((-(x 4) + (x 2)) + -(x 3)) * (((-(-(y 5) + (y 3)) + (y 0)) + (y 2)) + (y 1))) + ((-(x
      2) * (y 2)) + ((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))))) + (-(-(x 4) + (x 2)) * ((-(-(y
      5) + (y 3)) + (y 0)) + (y 1)))) =
      -(x 0) * (0 : Int) + (0 : Int) * -(y 0) + (x 3) * -(y 1) + (x 4) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((-((x 0) * (y 0)) + (-(x 3) * (y 3))) + (-(x 4) * (y 4))) =
      -(x 0) * (y 0) + (0 : Int) * (0 : Int) + (x 3) * -(y 3) + (x 4) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change ((-(x 4) * (((y 1) + (y 0)) + (y 5))) + ((-(-(x 4) + (x 0)) * ((y 1) + (y 0))) + ((x 0) *
      (y 0)))) =
      -(x 0) * (y 1) + (0 : Int) * (y 3) + (x 3) * (0 : Int) + (x 4) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(((x 5) + (x 3)) + (x 0)) * (y 2)) + (-(x 5) * (y 5))) + -(-((x 5) + (x 3)) * ((y 5)
      + (y 2)))) =
      -(x 0) * (y 2) + (0 : Int) * (y 4) + (x 3) * (y 5) + (x 4) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change ((((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))) + (-(-(x 5) * (y 5)) + -(-(x 3) * (y
      3)))) + (-((x 5) + (x 3)) * ((y 5) + (y 2)))) =
      -(x 1) * (0 : Int) + -(x 3) * -(y 0) + (0 : Int) * -(y 1) + (x 5) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change ((((-(x 5) + (x 1)) * ((y 5) + (y 4))) + -(-(x 5) * (y 5))) + (-(x 1) * (((y 5) + (y 4))
      + (y 0)))) =
      -(x 1) * (y 0) + -(x 3) * (0 : Int) + (0 : Int) * -(y 3) + (x 5) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change (-(-(-(x 5) * (y 5)) + -(-(x 3) * (y 3))) + (-(x 1) * (y 1))) =
      -(x 1) * (y 1) + -(x 3) * (y 3) + (0 : Int) * (0 : Int) + (x 5) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-((-(x 2) + (x 1)) + (x 3)) * (((-(-(y 5) + (y 3)) + (y 0)) + (y 2)) + (y 4))) + ((-(x
      2) * (y 2)) + ((x 3) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 2))))) + ((-(x 2) + (x 1)) * ((-(-(y
      5) + (y 3)) + (y 0)) + (y 4)))) =
      -(x 1) * (y 2) + -(x 3) * (y 4) + (0 : Int) * (y 5) + (x 5) * (0 : Int)
    grind
  refine consEq ?_ ?_
  · change ((((-(x 4) + (x 0)) + (x 5)) * (y 1)) + ((-(-(x 4) + (x 0)) * ((y 1) + (y 0))) + ((x 0) *
      (y 0)))) =
      -(x 2) * (0 : Int) + -(x 4) * -(y 0) + -(x 5) * -(y 1) + (0 : Int) * -(y 2)
    grind
  refine consEq ?_ ?_
  · change (-((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + -(-((-(x 5) + (x 2)) * -(-(y 5) + (y 3))) +
      (-(x 5) * (y 5)))) =
      -(x 2) * (y 0) + -(x 4) * (0 : Int) + -(x 5) * -(y 3) + (0 : Int) * -(y 4)
    grind
  refine consEq ?_ ?_
  · change ((((x 2) * (-(-(y 5) + (y 3)) + (y 0))) + (-(x 4) * (((y 1) + (y 0)) + (y 5)))) + (-(-(x
      4) + (x 2)) * ((-(-(y 5) + (y 3)) + (y 0)) + (y 1)))) =
      -(x 2) * (y 1) + -(x 4) * (y 3) + -(x 5) * (0 : Int) + (0 : Int) * -(y 5)
    grind
  refine consEq ?_ ?_
  · change (((-(x 5) * (y 5)) + (-(x 2) * (y 2))) + (-(x 4) * (y 4))) =
      -(x 2) * (y 2) + -(x 4) * (y 4) + -(x 5) * (y 5) + (0 : Int) * (0 : Int)
    grind
  rfl

#print axioms wellFormed
#print axioms productCount
#print axioms additionCount
#print axioms height
#print axioms support
#print axioms tensorIdentity
#print axioms rankAtMost22
#print axioms consEq
#print axioms multiply
end Skew
