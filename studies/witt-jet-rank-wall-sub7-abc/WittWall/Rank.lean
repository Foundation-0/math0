import Init

/-! Exact rank certificates for the square three-centre Witt jet matrix.
Rows are ordered by integer centre 0,1,2 and then by local degree below p.
Columns are x^j for j < 2p followed by x^j y for j < p.
-/

namespace WittWall.Jets

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def choose (n j : Nat) := fact n / (fact j * fact (n-j))

def shift (a n j : Nat) :=
  if j ≤ n then choose n j * a^(n-j) else 0

/-- Negative of the second Witt digit modulo the high displacement.
Every ghost coordinate of an integer centre equals that integer. -/
def carry (p a h : Nat) :=
  if h = 0 then (a^p-a)/p else shift a p h / p

def entry (p i j : Nat) :=
  let a := i/p
  let k := i%p
  if j < 2*p then shift a j k % p
  else
    let s := ((List.range (k+1)).map fun h => shift a (j-2*p) (k-h) * carry p a h).sum
    (p - s%p)%p

def dot : List Nat → List Nat → Nat
  | x::xs, y::ys => x*y + dot xs ys
  | _,_ => 0

def dualTest (p rank : Nat) (dual : List (List Nat)) : Bool :=
  let rows := List.range (3*p)
  let idx := List.range rank
  dual.length == rank && dual.all (fun r => r.length == 3*p) &&
    idx.all fun j =>
      let col := rows.map (fun i => entry p i j)
      idx.all fun k => dot (dual[k]?.getD []) col % p == (if j == k then 1 else 0)

def spanTest (p rank : Nat) (rel : List Nat) : Bool :=
  rank+1 == 3*p && rel.length == rank &&
    (List.range (3*p)).all fun i =>
      dot rel ((List.range rank).map (entry p i)) % p == entry p i rank

/-- A dual family certifies independence of the initial columns.
The remaining column is explicitly in their span. -/
def SplitRank (p rank : Nat) : Prop :=
  ∃ dual rel, dualTest p rank dual = true ∧ spanTest p rank rel = true

def dual3 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 2, 0, 0, 2, 2, 2, 1, 0],
   [0, 0, 1, 0, 2, 0, 0, 1, 0],
   [1, 0, 1, 1, 2, 1, 1, 1, 0],
   [0, 2, 2, 0, 2, 1, 0, 2, 0],
   [2, 2, 0, 2, 0, 1, 2, 1, 0]]
def relation3 : List Nat := [0, 0, 0, 0, 1, 2, 1, 2]

def dual5 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 3, 0, 2, 2, 1, 3, 3, 2, 2, 0, 3, 3, 3, 0],
   [1, 4, 2, 1, 4, 3, 3, 2, 0, 0, 1, 3, 1, 1, 0],
   [2, 1, 2, 4, 0, 1, 2, 0, 0, 1, 2, 2, 2, 2, 0],
   [0, 2, 1, 2, 4, 0, 1, 1, 4, 1, 0, 2, 3, 1, 0],
   [2, 4, 4, 0, 4, 1, 1, 4, 4, 1, 2, 0, 1, 3, 0],
   [0, 4, 4, 2, 3, 0, 2, 3, 1, 4, 0, 4, 3, 1, 0],
   [4, 3, 3, 2, 1, 2, 2, 3, 4, 4, 4, 0, 2, 3, 0],
   [3, 1, 2, 2, 2, 4, 4, 4, 3, 0, 3, 0, 0, 3, 0],
   [1, 1, 3, 2, 0, 3, 0, 1, 0, 1, 1, 4, 3, 3, 0]]
def relation5 : List Nat := [0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 4, 2, 0, 4]

def dual7 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 6, 5, 0, 4, 2, 3, 3, 6, 3, 5, 4, 3, 5, 6, 1, 5, 1, 0, 4, 0],
   [2, 5, 3, 4, 3, 5, 5, 3, 0, 5, 2, 2, 5, 1, 2, 2, 1, 0, 2, 3, 0],
   [1, 6, 4, 0, 4, 5, 2, 5, 4, 6, 0, 5, 6, 4, 1, 4, 6, 6, 4, 6, 0],
   [6, 3, 6, 5, 3, 6, 3, 2, 6, 2, 5, 6, 3, 5, 6, 5, 4, 0, 1, 1, 0],
   [2, 1, 2, 2, 2, 3, 5, 3, 2, 3, 6, 5, 6, 0, 2, 4, 6, 0, 0, 0, 0],
   [1, 2, 3, 5, 0, 6, 1, 5, 5, 0, 5, 4, 6, 5, 1, 0, 6, 3, 5, 4, 0],
   [3, 4, 4, 4, 4, 0, 1, 1, 5, 2, 5, 2, 6, 1, 3, 5, 0, 4, 2, 3, 0],
   [0, 5, 5, 3, 6, 1, 4, 0, 4, 3, 1, 6, 6, 1, 0, 5, 6, 5, 5, 5, 0],
   [5, 1, 2, 1, 4, 1, 3, 4, 1, 4, 0, 2, 2, 1, 5, 5, 4, 3, 1, 6, 0],
   [2, 5, 5, 1, 4, 5, 4, 3, 1, 6, 2, 4, 1, 4, 2, 1, 0, 1, 2, 4, 0],
   [5, 4, 3, 3, 6, 2, 5, 4, 2, 0, 5, 5, 5, 0, 5, 1, 0, 0, 6, 3, 0],
   [1, 3, 4, 2, 0, 4, 4, 5, 3, 2, 4, 4, 4, 6, 1, 1, 3, 6, 0, 0, 0],
   [5, 5, 3, 6, 1, 4, 0, 4, 0, 4, 0, 5, 0, 1, 5, 2, 3, 1, 1, 3, 0]]
def relation7 : List Nat := [0, 0, 0, 0, 0, 0, 0, 6, 6, 1, 3, 5, 3, 4, 1, 4, 6, 0, 4, 6]


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem rank_three : SplitRank 3 8 :=
  ⟨dual3,relation3,by decide +kernel,by decide +kernel⟩

theorem rank_five : SplitRank 5 14 :=
  ⟨dual5,relation5,by decide +kernel,by decide +kernel⟩

theorem rank_seven : SplitRank 7 20 :=
  ⟨dual7,relation7,by decide +kernel,by decide +kernel⟩

theorem square_defect {p : Nat} (hp : p = 3 ∨ p = 5 ∨ p = 7) :
    SplitRank p (3*p-1) := by
  rcases hp with h|h|h
  · rw [h]; exact rank_three
  · rw [h]; exact rank_five
  · rw [h]; exact rank_seven

/-- Region for the independent binary support cap. -/
def Region (g T d : Nat) := 4*g ≤ 3*T ∧ 2*g ≤ d ∧ 8*g ≤ 4*T+d

theorem ceilings (g T : Nat) :
    ((∃ d, Region g T d) ↔ (4*g+2)/3 ≤ T) ∧
    (Region g T (T+g) ↔ (7*g+4)/5 ≤ T) := by
  unfold Region
  refine ⟨⟨?_,?_⟩, by omega⟩
  · rintro ⟨d,h⟩; omega
  · intro h; exact ⟨8*g,by omega⟩

theorem generators (g T d : Nat) :
    Region g T d ↔ ∃ a b c : Nat,
      g ≤ 3*a+2*b+c ∧ 4*a+3*b+2*c ≤ T ∧ 8*a+4*b+2*c ≤ d := by
  unfold Region
  constructor
  · intro h
    by_cases e : 2*T < 3*g
    · exact ⟨3*g-2*T,3*T-4*g,0,by omega⟩
    · exact ⟨0,g/2,g%2,by omega⟩
  · rintro ⟨a,b,c,h⟩; omega

end WittWall.Jets
