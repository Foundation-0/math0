import Init
namespace Pulse
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def seed (i : Nat) := [0,54,23,45,9,53,3,59][i]?.getD 0

def perm (i : Nat) : Nat :=
  let x := seed (i % 8)
  let u := i / 16
  let a := x / 16
  let b := (x / 4) % 4
  let k := (x + 3 * (i / 8)) % 4
  if i % 16 < 8 then 16 * ((a+u)%4) + 4 * ((b+u)%4) + k
  else 16 * ((b+u)%4) + 4 * ((a+u+1)%4) + k

def column (i : Nat) : Nat :=
  let x := perm i
  let a := x / 16
  let b := (x / 4) % 4
  let c := x % 4
  2^(4*a+b) + 2^(16+4*a+c) + 2^(32+4*b+c)

def scatter (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => scatter k f ||| f k

def aug (i : Nat) : Nat :=
  column i + if i == 6 || i == 15 || i == 30 then 2^48 else 0

def pack (f : Nat → Nat) := scatter 64 (fun i => f i <<< (i * 64))
def slots := scatter 64 (fun i => 2^(64*i))

-- Rows are the selected columns stored in lanes of 64 bits.
def erase (n rows pick : Nat) : Nat :=
  match n with
  | 0 => pick
  | k+1 =>
    let used := pick &&& ((rows >>> k) &&& slots)
    let piv := used ^^^ (used &&& (used - 1))
    let val := ((rows &&& (piv * (2^64-1))) % (2^64-1))
    erase k (rows ^^^ (used * val)) (pick ^^^ piv)

def window (i w : Nat) : Nat :=
  let m := (2^(64*w)-1) <<< (64*i)
  (m ||| (m >>> 4096)) &&& slots

def independent (i j w : Nat) :=
  erase 48 (pack column) (window i w ||| window (j%64) w) == 0

def pairOK (i d : Nat) :=
  independent i (i+d) 17 ||
  (List.range 8).all (fun r =>
    erase 49 (pack aug)
      (window (i + 8*r) 17 ||| window ((i + 8*r + d)%64) 17) == 0)

def checkRow (i : Nat) :=
  independent i i 37 &&
  (List.range 17).all (fun d => independent i (i+d+16) 16) &&
  (List.range 16).all (fun d => pairOK i (d+17))

theorem cyclicWindows :
    (List.range 8).all checkRow = true := by decide +kernel
#print axioms cyclicWindows

def syndrome (f : Nat → Nat) (xs : List Nat) :=
  xs.foldl (fun s i => s ^^^ f i) 0

def box := [0, 9, 13, 22, 35, 43, 50, 58]
def near := [3, 7, 15, 18, 19, 38, 41, 42, 46, 48, 53, 54]
def far := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20,
  21, 26, 27, 28, 29, 30, 31, 34, 36, 37]

theorem witnesses :
    scatter 64 (fun i => 2^(perm i)) = 2^64-1 ∧
    syndrome aug box = 0 ∧ box.length = 8 ∧
    syndrome column near = 0 ∧ syndrome aug near = 2^48 ∧
    syndrome aug far = 0 ∧
    near.all (fun i => (3 ≤ i && i < 20) || (38 ≤ i && i < 55)) = true ∧
    far.all (fun i => i < 18 || (20 ≤ i && i < 38)) = true := by decide +kernel
#print axioms witnesses

-- A branch is a split into consecutive intervals of ranks.
inductive Tree where
  | empty
  | leaf
  | fork (l r : Tree)
  deriving Inhabited

def size : Tree → Nat
  | .empty => 0
  | .leaf => 1
  | .fork l r => size l + size r

def send : Tree → Nat → List Bool
  | .empty, _ => []
  | .leaf, _ => []
  | .fork l r, k =>
    if k < size l then false :: send l k else true :: send r (k - size l)

def read : Tree → List Bool → Option Nat
  | .leaf, [] => some 0
  | .fork l _, false :: t => read l t
  | .fork l r, true :: t => (read r t).map (size l + ·)
  | _, _ => none

theorem rankInverse (t : Tree) (k : Nat) (h : k < size t) :
    read t (send t k) = some k := by
  induction t generalizing k with
  | empty => simp [size] at h
  | leaf =>
    have eq : k = 0 := by simp [size] at h; omega
    subst k
    rfl
  | fork l r a b =>
    simp only [size] at h
    by_cases left : k < size l
    · simp [send, left, read, a k left]
    · have right : k - size l < size r := by omega
      simp [send, left, read, b _ right, Nat.add_sub_of_le (Nat.le_of_not_gt left)]
#print axioms rankInverse

def B := 2^128
def coeff (m n : Nat) :=
  ((B + B^2 + B^3 + B^4 + B^5)^m >>> (128*n)) % B

def layer (w : Nat) :=
  ((List.range (min w (80-w))).map
    (fun j => coeff (j+1) w * coeff (j+1) (80-w))).sum

theorem layerOptimum :
    layer 29 = 72132939227850469070 ∧
    2^65 ≤ layer 29 ∧ layer 29 < 2^66 ∧
    (List.range 29).all (fun w => layer w < 2^65) = true ∧
    coeff 16 48 = 10651488789 ∧
    2^33 ≤ coeff 16 48 ∧ coeff 16 48 < 2^34 := by decide +kernel
#print axioms layerOptimum

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def motz (k t : Nat) := fact (k+t) / (fact (k-t) * fact t * fact (t+1))

theorem queueBudget :
    motz 14 10 = 178474296 ∧ 2^27 ≤ motz 14 10 ∧ motz 14 10 < 2^28 ∧
    motz 14 8 = 106696590 ∧ 2^26 ≤ motz 14 8 ∧ motz 14 8 < 2^27 ∧
    (List.range 14).all (fun k =>
      (List.range (k+1)).all (fun t => motz k t < 2^26)) = true := by decide +kernel
#print axioms queueBudget

-- Coefficients of 1 and sqrt(2), with x = a + b sqrt(2).
theorem pellSquare (a b : Int) :
    a + (a*a + 2*b*b) - (3*(a-1) + 4*b) = (a-1)*(a-1) + 2*(b-1)*(b-1) ∧
    b + 2*a*b - (3*b + 2*(a-1)) = 2*(a-1)*(b-1) := by
  constructor <;> grind
#print axioms pellSquare

def pellMul (x y : Int × Int) : Int × Int :=
  (x.1*y.1+2*x.2*y.2, x.1*y.2+x.2*y.1)

theorem pellUnit :
    pellMul (1,1) (1,1) = (3,2) ∧ pellMul (3,2) (3,-2) = (1,0) ∧
    pellMul (3,2) (3,2) = (6*3-1,6*2) := by decide
#print axioms pellUnit

theorem pellMatrix :
    (1:Nat)*1+2*2+1 = 6*1 ∧ (1:Nat)*2+2*5 = 6*2 ∧
    (2:Nat)*2+5*5+1 = 6*5 := by decide
#print axioms pellMatrix

-- For adjacent gap lists with a common remainder, binning cannot enlarge
-- the permitted coarse step. Equal bins cannot separate timing balls.
theorem binStep (x y u v h q : Nat)
    (lx : h*u ≤ x) (ux : x < h*(u+1))
    (ly : h*v ≤ y) (uy : y < h*(v+1))
    (lo : x ≤ y) (hi : y ≤ x + h*q) :
    u ≤ v ∧ v ≤ u+q := by
  constructor
  · apply Nat.le_of_not_lt
    intro bad
    have z := Nat.mul_le_mul_left h (Nat.succ_le_of_lt bad)
    change h * (v+1) ≤ h*u at z
    omega
  · apply Nat.le_of_not_lt
    intro bad
    have z := Nat.mul_le_mul_left h (Nat.succ_le_of_lt bad)
    change h * (u + q + 1) ≤ h * v at z
    rw [Nat.add_assoc, Nat.add_comm q 1, ← Nat.add_assoc, Nat.mul_add] at z
    omega
#print axioms binStep

theorem binCollision (x y u j : Nat)
    (lx : (2*j+1)*u ≤ x) (ux : x < (2*j+1)*(u+1))
    (ly : (2*j+1)*u ≤ y) (uy : y < (2*j+1)*(u+1)) :
    ∃ z : Nat, x ≤ z+j ∧ z ≤ x+j ∧ y ≤ z+j ∧ z ≤ y+j := by
  rw [Nat.mul_add, Nat.mul_one] at ux uy
  exact ⟨(2*j+1)*u+j, by omega⟩
#print axioms binCollision

theorem costCross (slot pulse : Nat) :
    (2*(80*slot + 29*pulse) < 65*(2*slot+pulse) ↔ 30*slot < 7*pulse) ∧
    (8*(80*slot + 29*pulse) < 65*(10*slot+5*pulse) ↔ 0 < slot+pulse) ∧
    (80*slot + 29*pulse < 65*(2*slot+pulse) ↔ 0 < slot+pulse) := by omega
#print axioms costCross

-- The inequalities are local. A cyclic carry reaches a largest absolute value.
def good (a b c d : Int) : Prop :=
  -1 ≤ a+b-c ∧ a+b-c ≤ 1 ∧ -1 ≤ a+2*b-d ∧ a+2*b-d ≤ 1

theorem carryBound (a b c d e f g h i : Int)
    (a1 : good a b c d) (a2 : good b c d e) (a3 : good c d e f)
    (a4 : good d e f g) (a5 : good e f g h) (a6 : good f g h i)
    (a7 : -1 ≤ g+h-i) (a8 : g+h-i ≤ 1)
    (lo : -e ≤ a ∧ -e ≤ b ∧ -e ≤ c ∧ -e ≤ d ∧ -e ≤ f ∧ -e ≤ g ∧ -e ≤ h ∧ -e ≤ i)
    (hi : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e ∧ f ≤ e ∧ g ≤ e ∧ h ≤ e ∧ i ≤ e) :
    e ≤ 1 := by
  unfold good at *
  omega
#print axioms carryBound

theorem carryStep (a b c d e : Int) (u : good a b c d) (v : good b c d e)
    (he : -1 ≤ e ∧ e ≤ 1)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) :
    (b ≠ 0 ∧ c ≠ 0 → a = c ∧ b = -c) ∧
    (a = 0 ∧ b ≠ 0 → d = b) := by
  unfold good at u v
  omega
#print axioms carryStep

-- Two binary masks per logical symbol, numbered from the low end.
def cell : Bool → Nat
  | false => 1 + 2^10
  | true => 2^5 + 2^15

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 + weight n (x / 2)

def dist : List Bool → List Bool → Nat
  | x::xs, y::ys => (if x == y then 0 else 1) + dist xs ys
  | _, _ => 0

def physical : List Bool → List Bool → Nat
  | x::xs, y::ys => weight 20 (cell x ^^^ cell y) + physical xs ys
  | _, _ => 0

theorem wireDistance (xs ys : List Bool) : physical xs ys = 4 * dist xs ys := by
  induction xs generalizing ys with
  | nil => simp [physical, dist]
  | cons x xs ih =>
    cases ys with
    | nil => simp [physical, dist]
    | cons y ys =>
      have e : weight 20 (cell x ^^^ cell y) = 4 * (if x == y then 0 else 1) := by
        cases x <;> cases y <;> decide
      simp only [physical, dist, e, ih, Nat.mul_add]
#print axioms wireDistance

def train (xs : List Bool) := xs.map cell
theorem wireInverse (xs : List Bool) :
    (train xs).map (fun m => m == cell true) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((cell x == cell true) :: (train xs).map _) = _
    rw [ih]
    cases x <;> rfl
#print axioms wireInverse

theorem energy (xs : List Bool) :
    1 + ((train xs).map (weight 20)).sum = 1 + 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hw : weight 20 (cell x) = 2 := by cases x <;> decide
    simp only [train, List.map_cons, List.sum_cons, hw, List.length_cons] at *
    omega
#print axioms energy

theorem locked (p u v : Int) (h : p + 5 ≤ v) (h1 : u ≤ p+2) (h2 : v-2 ≤ u) :
    False := by omega
#print axioms locked

theorem relativeClock (a b : Int) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -2 ≤ a-b ∧ a-b ≤ 2 ∧ 15+a-b < 25+b-a := by omega
#print axioms relativeClock

theorem burstLift (i j t l r u : Nat)
    (gap : i+t ≤ j) (early : l ≤ 20*i + 7 + u) (late : 20*j + 22 ≤ r + u) :
    20*t + 16 ≤ r + 1 + 2*u - l := by omega
#print axioms burstLift

theorem jointBudget (u : Nat) (hu : u ≤ 2) :
    (20*37+16-2*u = 756-2*u) ∧
    (20*16+16-2*u = 336-2*u) ∧ (20*17+16-2*u = 356-2*u) ∧
    2*(355-2*u)+15+2*u < 756-2*u ∧
    5+20*64+20 = 1305 ∧ 1+2*64 = 129 := by omega
#print axioms jointBudget

-- At least two occupied slices at each level give the product bound.
def mass (a b c d : Nat) := a+b+c+d
def sliceOK (m a b c d : Nat) : Prop :=
  (a = 0 ∨ m ≤ a) ∧ (b = 0 ∨ m ≤ b) ∧ (c = 0 ∨ m ≤ c) ∧ (d = 0 ∨ m ≤ d) ∧
  a ≤ b+c+d ∧ b ≤ a+c+d ∧ c ≤ a+b+d ∧ d ≤ a+b+c
theorem productBound (m a b c d : Nat) (h : sliceOK m a b c d) :
    mass a b c d = 0 ∨ 2*m ≤ mass a b c d := by
  unfold sliceOK at h
  unfold mass
  omega
#print axioms productBound

-- A matching pairs each allowed message with a confusable neighbour.
theorem matchingBound (taken : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → taken (2*i) = true → taken (2*i+1) = false) :
    (((List.range n).map (fun i =>
      (taken (2*i)).toNat + (taken (2*i+1)).toNat)).sum) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have hn := ih (fun i hi => h i (by omega))
    have ht := h n (by omega)
    have z : (taken (2*n)).toNat + (taken (2*n+1)).toNat ≤ 1 := by
      cases p : taken (2*n) <;> cases q : taken (2*n+1) <;> simp_all
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
#print axioms matchingBound

theorem peak (f : Nat → Nat) (n : Nat) :
    ∃ i, ∀ j, j ≤ n → f j ≤ f i := by
  induction n with
  | zero => exact ⟨0, fun j h => by rw [show j = 0 by omega]; exact Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    by_cases b : f (n+1) ≤ f i
    · refine ⟨i, fun j hj => ?_⟩
      by_cases m : j = n+1
      · subst j; exact b
      · exact hi j (by omega)
    · refine ⟨n+1, fun j hj => ?_⟩
      by_cases m : j = n+1
      · subst j; exact Nat.le_refl _
      · exact Nat.le_trans (hi j (by omega)) (by omega)
#print axioms peak

def localRule (c : Nat → Int) :=
  ∀ i, good (c i) (c (i+1)) (c (i+2)) (c (i+3))

theorem centred (c : Nat → Int) (g : localRule c) (m : Nat)
    (h : ∀ j, -c (m+4) ≤ c j ∧ c j ≤ c (m+4)) : c (m+4) ≤ 1 := by
  have tail := g (m+6)
  exact carryBound _ _ _ _ _ _ _ _ _ (g m) (g (m+1)) (g (m+2))
    (g (m+3)) (g (m+4)) (g (m+5)) tail.1 tail.2.1
    ⟨(h m).1, (h _).1, (h _).1, (h _).1, (h _).1, (h _).1, (h _).1, (h _).1⟩
    ⟨(h m).2, (h _).2, (h _).2, (h _).2, (h _).2, (h _).2, (h _).2, (h _).2⟩
#print axioms centred

theorem unitCarry (c : Nat → Int) (n : Nat) (hn : 0 < n)
    (per : ∀ i, c (i+n) = c i) (g : localRule c) (j : Nat) :
    -1 ≤ c j ∧ c j ≤ 1 := by
  obtain ⟨i, hi⟩ := peak (fun k => (c k).natAbs) n
  have allMax (k : Nat) : (c k).natAbs ≤ (c i).natAbs := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases b : k ≤ n
      · exact hi k b
      · have e := per (k-n)
        rw [Nat.sub_add_cancel (by omega : n ≤ k)] at e
        rw [e]
        exact ih (k-n) (by omega)
  let m := i+n+n+n+n-4
  have eq : c (m+4) = c i := by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 4 ≤ i+n+n+n+n), per, per, per, per]
  have hj := allMax j
  by_cases pos : 0 ≤ c i
  · have x := centred c g m (fun k => by have := allMax k; omega)
    omega
  · have ng : localRule (fun k => -c k) := by
      intro k
      have := g k
      unfold good at *
      dsimp only
      omega
    have x := centred _ ng m (fun k => by have := allMax k; omega)
    omega
#print axioms unitCarry

theorem cyclicCarry (c : Nat → Int) (n : Nat) (hn : 0 < n)
    (per : ∀ i, c (i+n) = c i) (g : localRule c) (i : Nat) :
    c (i+2) = c i := by
  have h := unitCarry c n hn per g
  have step (k : Nat) := carryStep _ _ _ _ _ (g k) (g (k+1))
    (h (k+4)) (h k) (h (k+1)) (h (k+2)) (h (k+3))
  let pair := fun t => c t ≠ 0 ∧ c (t+1) ≠ 0
  have back (k : Nat) (p : pair (k+1)) : pair k :=
    ⟨by rw [((step k).1 p).1]; exact p.2, p.1⟩
  have forward (k : Nat) (p : pair k) : pair (k+1) := by
    have prev (r : Nat) : pair (k+r) → pair (k+1) ∨ r = 0 := by
      induction r with
      | zero => exact fun _ => Or.inr rfl
      | succ r ih =>
        intro t
        by_cases e : r = 0
        · subst r; exact Or.inl t
        · exact Or.inl ((ih (back _ t)).resolve_right e)
    apply (prev n _).resolve_right (by omega)
    unfold pair
    rw [per, Nat.add_right_comm k n 1, per]
    exact p
  have nonzero (k : Nat) (nz : c (k+1) ≠ 0) : c (k+3) = c (k+1) := by
    by_cases e : c k = 0
    · exact (step k).2 ⟨e, nz⟩
    · exact ((step (k+1)).1 (forward _ (forward _ ⟨e, nz⟩))).1.symm
  have jump (k : Nat) (nz : c k ≠ 0) : c (k+2) = c k := by
    have a := nonzero (k+n-1)
    rw [show k+n-1+1 = k+n by omega, show k+n-1+3 = k+2+n by omega, per, per] at a
    exact a nz
  by_cases e : c i = 0
  · by_cases v : c (i+2) = 0
    · exact v.trans e.symm
    · have iter (r : Nat) : c (i+2+r+r) = c (i+2) := by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [show i+2+r.succ+r.succ = i+2+r+r+2 by omega, jump _ (by omega), ih]
      have z := iter (n-1)
      rw [show i+2+(n-1)+(n-1) = i+n+n by omega, per, per] at z
      exact z.symm
  · exact jump _ e
#print axioms cyclicCarry

def edge (state digit : Nat) : Nat × Nat :=
  if state == 0 && digit ≥ 2 then (1+4*(digit-2), 2)
  else ((if state == 1 then 2 else 0) + 2*(digit/2), digit%2)

def pair (state d e : Nat) :=
  let p := edge state d
  p.1*8 + (edge p.2 e).1

def lookahead (state observed : Nat) :=
  (List.range 4).find? (fun d =>
    (List.range 4).any (fun e => pair state d e == observed))

theorem splitInverse :
    (List.range 3).all (fun s => (List.range 4).all (fun d =>
      (List.range 4).all (fun e =>
        let word := pair s d e
        (word &&& (word <<< 1)) == 0 && lookahead s word == some d))) = true := by
  decide +kernel
#print axioms splitInverse

theorem splitBoundary (s p : Nat) :
    (2*(80*s+29*p)*5 < 65*(15*s+4*p) ↔ 6*p < 35*s) ∧
    (15*s+4*p < 10*s+5*p ↔ 5*s < p) := by omega
#print axioms splitBoundary

theorem cellJitter (t x y j : Int)
    (hj : 0 ≤ j ∧ j ≤ 2)
    (u : t-j ≤ x ∧ x ≤ t+j) (v : t+5-j ≤ y ∧ y ≤ t+5+j) :
    x < y ∧ 5-2*j ≤ y-x := by omega
#print axioms cellJitter

-- A changed cell met by both candidate intervals joins their spans.
theorem splitCell (l r a b t j : Nat)
    (nearLeft : t ≤ r+j) (nearRight : a ≤ t+15+j)
    (small : r+1 ≤ l+355-2*j ∧ b+1 ≤ a+355-2*j) :
    b+1+2*j < l+756 := by omega
#print axioms splitCell

-- Each term is the absolute indicator of a nonzero digit difference.
def hit (x : Int) : Nat := if x = 0 then 0 else 1

def differences (c : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 => differences c n + hit (c n + c (n+1) - c (n+2))

theorem periodPairs (c : Nat → Int) (period : ∀ i, c (i+2) = c i) (k : Nat) :
    c (2*k) = c 0 ∧ c (2*k+1) = c 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, period, Nat.add_right_comm (2*k) 2 1, period]
    exact ih
#print axioms periodPairs

theorem evenWeight (c : Nat → Int) (period : ∀ i, c (i+2) = c i) (k : Nat) :
    differences c (2*k) = k*(hit (c 0) + hit (c 1)) := by
  induction k with
  | zero => simp [differences]
  | succ k ih =>
    have p := periodPairs c period k
    rw [Nat.mul_succ, differences, differences, ih, period (2*k), period (2*k+1),
        p.1, p.2, Nat.succ_mul]
    rw [show c 0+c 1-c 0 = c 1 by omega, show c 1+c 0-c 1 = c 0 by omega]
    omega
#print axioms evenWeight

theorem goldenDistance (c : Nat → Int) (k : Nat) (hk : 0 < k)
    (per : ∀ i, c (i+2*k) = c i) (g : localRule c)
    (distinct : differences c (2*k) ≠ 0) :
    differences c (2*k) = k ∨ differences c (2*k) = 2*k := by
  rw [evenWeight c (cyclicCarry c _ (by omega) per g)] at *
  unfold hit at *
  split <;> split <;> simp_all <;> omega
#print axioms goldenDistance

def alt (i : Nat) : Int := if i % 2 == 0 then 0 else 1

theorem goldenSharp (k : Nat) :
    localRule alt ∧ (∀ i, alt (i+2*k) = alt i) ∧ differences alt (2*k) = k := by
  have h (i : Nat) : alt (i+2) = alt i := by simp [alt]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [h i, h (i+1)]
    have sum : alt i + alt (i+1) = 1 := by
      simp only [alt, beq_iff_eq]
      split <;> split <;> first | decide | omega
    have lo (t : Nat) : 0 ≤ alt t := by unfold alt; split <;> decide
    have l1 := lo i
    have l2 := lo (i+1)
    unfold good
    omega
  · intro i
    simp [alt, Nat.add_mod]
  · rw [evenWeight alt h k]
    simp [hit, alt]
#print axioms goldenSharp
end Pulse
