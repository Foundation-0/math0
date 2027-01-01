import Init

namespace Hunt

abbrev V (G : Type) := G → Bool

variable {G : Type}

def L (op : G → G → G) : List G → V G → V G
  | [], _, _ => false
  | g :: gs, v, i => v (op g i) ^^ L op gs v i

def R (op : G → G → G) : List G → V G → V G
  | [], _, _ => false
  | h :: hs, v, i => v (op i h) ^^ R op hs v i

theorem commute (op : G → G → G)
    (assoc : ∀ g i h, op (op g i) h = op g (op i h))
    (a b : List G) (v : V G) (i : G) :
    L op a (R op b v) i = R op b (L op a v) i := by
  induction a generalizing i with
  | nil =>
    induction b with
    | nil => rfl
    | cons h hs ih =>
      simp [L, R] at ih ⊢
      exact ih
  | cons g gs ih =>
    rw [L, ih]
    clear ih
    induction b with
    | nil => rfl
    | cons h hs hb =>
      rw [R, R, R, ← hb, L, assoc]
      simp only [Bool.xor_assoc, Bool.xor_left_comm]

def product (A B : V G → V G) (v : V G) (i : G) :=
  A (B v) i ^^ B (A v) i

theorem css (A B : V G → V G)
    (h : ∀ v i, A (B v) i = B (A v) i)
    (v : V G) (i : G) :
    product A B v i = false := by
  unfold product
  rw [h, Bool.xor_self]

theorem groupCSS (op : G → G → G)
    (h : ∀ g i j, op (op g i) j = op g (op i j))
    (a b : List G) (v : V G) (i : G) :
    product (L op a) (R op b) v i = false :=
  css _ _ (commute op h a b) v i

-- The discovered cyclic lift.
-- Pairs are block-column indices and shifts.

def seed : List (List (Nat × Nat)) :=
  [[(0,17),(0,19),(1,7),(2,5),(3,20),(3,7),(4,10),(5,3)],
   [(0,9),(1,3),(1,6),(2,8),(3,15),(4,16),(4,1),(5,18)]]

def mask (s : List Nat) : Nat :=
  s.foldl (fun u j => u ^^^ (1 <<< j)) 0

def rows (z : Bool) : List Nat :=
  seed.flatMap fun r => (List.range 21).map fun t =>
    mask (r.map fun (j,s) =>
      21 * (if z then (j+3)%6 else j) +
      (t + (if z then 21-s else s))%21)

def hx := rows false
def hz := rows true

def lx := mask [0,1,33,39,60,85,97,122]
def lz := mask [0,2,4,57,62,64,116,118]

-- Bounded binary population count.

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, u =>
    if u == 0 then 0
    else 1 + bits f (u &&& (u-1))

def wt := bits 126

def shape (rs : List Nat) : Bool :=
  let ds := (List.range 126).map fun j =>
    (rs.filter (fun x => x.testBit j)).length
  rs.length == 42 &&
    rs.all (fun x => x < 2^126 && wt x == 8) &&
    ds.foldl max 0 == 3

def orth (a b : List Nat) : Bool :=
  a.all fun x => b.all fun y =>
    wt (x &&& y) % 2 == 0

-- Gaussian elimination over F_2.
-- Each successful pivot clears its column in every row.
-- The pivot row itself becomes zero.

def elim : Nat → List Nat → Nat
  | 0, _ => 0
  | j+1, rs =>
    match rs.find? (fun x => x.testBit j) with
    | none => elim j rs
    | some p => 1 + elim j (rs.map fun x =>
        if x.testBit j then x ^^^ p else x)

def rank := elim 126

set_option maxHeartbeats 20000000 in
theorem certificate :
    shape hx = true ∧ shape hz = true ∧
    orth hx hz = true ∧
    rank hx = 42 ∧ rank hz = 42 ∧
    126 - rank hx - rank hz = 42 ∧
    wt lx = 8 ∧ wt lz = 8 ∧
    orth [lx] hz = true ∧ orth [lz] hx = true ∧
    rank (lx :: hx) = 43 ∧ rank (lz :: hz) = 43 ∧
    wt (lx &&& lz) = 1 := by
  decide +kernel

end Hunt

#print axioms Hunt.groupCSS
#print axioms Hunt.certificate
