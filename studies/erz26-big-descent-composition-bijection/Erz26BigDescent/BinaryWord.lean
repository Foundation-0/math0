import Init

namespace Erz26

-- Positive parts stored one below their value. The final part is implicit.
inductive Parts where
  | last (size : Nat)
  | more (size : Nat) (tail : Parts)

def extend : Parts → Parts
  | .last r => .last (r+1)
  | .more r p => .more (r+1) p

def parts : List Bool → Parts
  | [] => .last 0
  | true :: w => .more 0 (parts w)
  | false :: w => extend (parts w)

def zeros : Nat → List Bool → List Bool
  | 0, w => w
  | r+1, w => false :: zeros r w

def cuts : Parts → List Bool
  | .last r => zeros r []
  | .more r p => zeros r (true :: cuts p)

theorem cuts_parts (w : List Bool) : cuts (parts w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h (p : Parts) : cuts (extend p) = false :: cuts p := by cases p <;> rfl
      exact (h (parts w)).trans (congrArg (false :: ·) ih)
    · exact congrArg (true :: ·) ih

theorem parts_cuts (p : Parts) : parts (cuts p) = p := by
  induction p with
  | last r =>
    induction r with
    | zero => rfl
    | succ r ih => exact congrArg extend ih
  | more r p h =>
    induction r with
    | zero => exact congrArg (Parts.more 0) h
    | succ r ih => exact congrArg extend ih

-- Descending Lehmer code. A digit counts larger entries to its right.
-- Two such entries in either order give precisely the forbidden triples.
def ranks : List Bool → List Nat
  | [] => [0]
  | b :: w => (if b then 0 else 1) :: ranks w

inductive Avoid : List Nat → Prop where
  | last : Avoid [0]
  | step {w} (r : Nat) : r ≤ 1 → Avoid w → Avoid (r :: w)

def bits : List Nat → List Bool
  | [] => []
  | a :: w => match w with
    | [] => []
    | _ :: _ => (a == 0) :: bits w

theorem bits_ranks (w : List Bool) : bits (ranks w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases w <;> cases b <;> exact congrArg (_ :: ·) ih

theorem ranks_avoid (w : List Bool) : Avoid (ranks w) := by
  induction w with
  | nil => exact .last
  | cons b w ih => cases b <;> exact .step _ (by decide) ih

theorem ranks_bits {w} (h : Avoid w) : ranks (bits w) = w := by
  induction h with
  | last => rfl
  | @step w r hr hw ih =>
    have ne : ∃ a t, w = a :: t := by cases hw <;> exact ⟨_, _, rfl⟩
    obtain ⟨a,t,rfl⟩ := ne
    cases r with
    | zero => exact congrArg (0 :: ·) ih
    | succ r =>
      have e : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hr)
      cases e
      exact congrArg (1 :: ·) ih

inductive State where
  | start | ones | a | c | f
open State

def step : State → Bool → State
  | _, false => a
  | start, true => ones
  | ones, true => ones
  | a, true => c
  | c, true | f, true => f

def charge : State → Bool → Nat
  | ones, false | c, false => 1
  | f, false => 2
  | a, false | start, false | _, true => 0

def finish : State → Nat
  | c | f => 1
  | start | ones | a => 0

def score : State → List Bool → Nat
  | s, [] => finish s
  | s, b :: w => charge s b + score (step s b) w

def hit (l x r : Bool) := if x && (!l || !r) then 1 else 0

def localCount : Bool → Bool → List Bool → Nat
  | l,x,[] => hit l x true
  | l,x,b :: w => hit l x b + localCount x b w

def bdes : List Bool → Nat
  | [] => 0
  | b :: w => localCount true b w

def left : State → Bool
  | c => false
  | a | start | ones | f => true

def current : State → Bool
  | a => false
  | c | start | ones | f => true

def pending : State → Nat
  | f => 1
  | c | start | ones | a => 0

def suffix (s : State) (w : List Bool) := match s with
  | start => bdes w
  | a | c | f | ones => localCount (left s) (current s) w

theorem local_score (w : List Bool) (s : State) :
    score s w = pending s + suffix s w := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons b w ih =>
    rw [score, ih, ← Nat.add_assoc]
    cases s <;> cases b <;> dsimp [suffix, localCount, bdes, left, current, step, pending, charge, hit] <;> try rfl
    all_goals try rw [Nat.zero_add]
    all_goals try rw [← Nat.add_assoc]
    all_goals cases w <;> repeat first | rfl | rw [Nat.zero_add]

theorem score_bdes (w : List Bool) : score start w = bdes w :=
  (local_score w start).trans (Nat.zero_add _)

def cap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _+2 => 2

def runs : Nat → List Bool → Nat
  | r, [] => cap (r+1)
  | r, false :: w => cap r + runs 0 w
  | r, true :: w => runs (r+1) w

def active : Nat → State
  | 0 => a
  | 1 => c
  | _+2 => f

theorem runs_tail (w : List Bool) (r : Nat) :
    runs r w = score (active r) w + 1 := by
  induction w generalizing r with
  | nil => cases r with
    | zero => rfl
    | succ r => cases r <;> rfl
  | cons b w ih =>
    cases b
    · rw [runs, ih, score, Nat.add_assoc]
      cases r with
      | zero => rfl
      | succ r => cases r <;> rfl
    · rw [runs, ih, score]; have z (s : State) : charge s true = 0 := by cases s <;> rfl
      rw [z, Nat.zero_add]
      cases r with
      | zero => rfl
      | succ r => cases r <;> rfl

theorem runs_leading (w : List Bool) (r : Nat) :
    runs (r+2) w = score ones w + 2 := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [runs, runs_tail, score]
      change 2 + (score a w + 1) = 1 + score a w + 2
      rw [Nat.add_comm 2, Nat.add_comm 1]
    · rw [runs, score, charge, Nat.zero_add]
      exact ih (r+1)

theorem run_formula (w : List Bool) : runs 1 w = bdes w + 2 := by
  rw [← score_bdes]
  cases w with
  | nil => rfl
  | cons b w =>
    cases b
    · rw [runs, runs_tail, score, charge, Nat.zero_add, cap, Nat.add_comm 1]; rfl
    · rw [runs, score, charge, Nat.zero_add]
      exact runs_leading w 0

-- Coefficient functions, with zero padding at the left.
abbrev Poly := Nat → Nat
def unit : Poly
  | 0 => 1
  | _+1 => 0
def t (p : Poly) : Poly
  | 0 => 0
  | k+1 => p k

structure Row where
  A : Poly
  C : Poly
  F : Poly

def advance (r : Row) : Row :=
  ⟨fun k => r.A k + t r.C k + t (t r.F) k + t unit k,
   r.A, fun k => r.C k + r.F k⟩

-- Index i corresponds to size i+2.
def row : Nat → Row
  | 0 => ⟨unit, fun _ => 0, fun _ => 0⟩
  | i+1 => advance (row i)

def readout (r : Row) (k : Nat) := r.A k + t r.C k + t r.F k + unit k

theorem acf_step (i : Nat) : row (i+1) = advance (row i) := rfl

-- Sum an arbitrary observable over the full binary tree.
def words : Nat → (List Bool → Nat) → Nat
  | 0, g => g []
  | i+1, g => words i (fun w => g (false :: w) + g (true :: w))

theorem words_congr (i : Nat) (g h : List Bool → Nat) (e : ∀ w, g w = h w) :
    words i g = words i h := by
  induction i generalizing g h with
  | zero => exact e []
  | succ i ih => apply ih; intro w; rw [e, e (true :: w)]

theorem words_add (i : Nat) (g h : List Bool → Nat) :
    words i (fun w => g w + h w) = words i g + words i h := by
  induction i generalizing g h with
  | zero => rfl
  | succ i ih =>
    rw [words, words.eq_2 (i := i), words.eq_2 (i := i), ← ih]
    apply words_congr
    intro w
    rw [Nat.add_assoc, Nat.add_left_comm (h _), ← Nat.add_assoc]

def delta : Nat → Poly
  | 0 => unit
  | i+1 => t (delta i)

def count (i : Nat) (s : State) (k : Nat) :=
  words i (fun w => delta (score s w) k)

theorem count_step (i : Nat) (s : State) (k : Nat) :
    count (i+1) s k =
      words i (fun w => delta (charge s false + score a w) k) +
      count i (step s true) k := by
  have z : charge s true = 0 := by cases s <;> rfl
  have h : step s false = a := by cases s <;> rfl
  unfold count
  rw [words, ← words_add]
  apply words_congr
  intro w
  rw [score, score, z, Nat.zero_add, h]

theorem count_zero (i : Nat) : words i (fun _ => 0) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih


def convP (p q : Poly) : Nat → Nat
  | 0 => p 0 * q 0
  | j+1 => p 0 * q (j+1) + convP (fun l => p (l+1)) q j

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem conv_add (p q r : Poly) (k : Nat) :
    convP (fun j => p j + q j) r k = convP p r k + convP q r k := by
  induction k generalizing p q with
  | zero => exact dist _ _ _
  | succ k ih =>
    rw [convP, convP.eq_2 p, convP.eq_2 q, dist, ih (fun i => p (i+1)) (fun i => q (i+1))]
    rw [Nat.add_assoc, Nat.add_left_comm (q 0 * _), ← Nat.add_assoc]

theorem conv_right (p q r : Poly) (k : Nat) (s : Poly) (h : ∀ j, s j = q j + r j) :
    convP p s k = convP p q k + convP p r k := by
  induction k generalizing p with
  | zero => rw [convP, convP, convP, h, Nat.mul_add]
  | succ k ih =>
    rw [convP, convP.eq_2 p q, convP.eq_2 p r, h, Nat.mul_add, ih]
    rw [Nat.add_assoc, Nat.add_left_comm (p 0 * r _), ← Nat.add_assoc]

theorem conv_shift (p q : Poly) (k : Nat) : convP (t p) q k = convP p (t q) k := by
  induction k generalizing p with
  | zero => exact Nat.zero_mul _
  | succ k ih =>
    rw [convP, convP.eq_2 p, ← ih]
    change 0 * _ + convP p q k = p 0 * q k + convP (t (fun j => p (j+1))) q k
    rw [Nat.zero_mul, Nat.zero_add]
    cases k with
    | zero => rw [convP, convP, t.eq_1, Nat.zero_mul, Nat.add_zero]
    | succ k => rw [convP, convP.eq_2 (t _), t.eq_1, Nat.zero_mul, Nat.zero_add]; rfl

theorem conv_zero (p : Poly) (k : Nat) : convP (fun _ => 0) p k = 0 := by
  induction k with
  | zero => exact Nat.zero_mul _
  | succ k ih => rw [convP, Nat.zero_mul, Nat.zero_add]; exact ih

theorem conv_unit (p : Poly) (k : Nat) : convP unit p k = p k := by
  cases k with
  | zero => exact Nat.one_mul _
  | succ k =>
    change 1 * p (k+1) + convP (fun _ => 0) p k = _
    rw [conv_zero, Nat.one_mul, Nat.add_zero]

theorem unit_right (p : Poly) (k : Nat) : convP p unit k = p k := by
  induction k generalizing p with
  | zero => exact Nat.mul_one _
  | succ k ih =>
    rw [convP, unit, Nat.mul_zero, Nat.zero_add, ih]

def mix (r : Row) (i k : Nat) :=
  convP r.A (count i a) k + convP r.C (count i c) k +
    convP r.F (count i f) k + count i ones k

theorem branch_a (i k : Nat) : count (i+1) a k = count i a k + count i c k := by
  rw [count_step]
  apply congrArg (· + count i c k)
  apply words_congr
  intro w
  rw [charge, Nat.zero_add]

theorem branch_c (i k : Nat) : count (i+1) c k = t (count i a) k + count i f k := by
  rw [count_step]
  apply congrArg (· + count i f k)
  apply Eq.trans (b := words i (fun w => delta (score a w + 1) k))
  · apply words_congr; intro w; rw [charge, Nat.add_comm]
  · cases k
    · exact count_zero i
    · rfl

theorem branch_f (i k : Nat) : count (i+1) f k = t (t (count i a)) k + count i f k := by
  rw [count_step]
  apply congrArg (· + count i f k)
  apply Eq.trans (b := words i (fun w => delta (score a w + 2) k))
  · apply words_congr; intro w; rw [charge, Nat.add_comm]
  · cases k with
    | zero => exact count_zero i
    | succ k => cases k
                · exact count_zero i
                · rfl

theorem branch_ones (i k : Nat) :
    count (i+1) ones k = t (count i a) k + count i ones k := by
  rw [count_step]
  apply congrArg (· + count i ones k)
  apply Eq.trans (b := words i (fun w => delta (score a w + 1) k))
  · apply words_congr; intro w; rw [charge, Nat.add_comm]
  · cases k
    · exact count_zero i
    · rfl

theorem transfer (r : Row) (i k : Nat) : mix r (i+1) k = mix (advance r) i k := by
  unfold mix
  dsimp only [advance]
  rw [conv_right _ _ _ _ _ (branch_a i), conv_right _ _ _ _ _ (branch_c i),
      conv_right _ _ _ _ _ (branch_f i), branch_ones,
      conv_add, conv_add, conv_add, conv_add, conv_shift, conv_shift,
      conv_shift, conv_shift, conv_unit]
  conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem transfer_all (n i k : Nat) : mix (row n) i k = readout (row (n+i)) k := by
  induction i generalizing n with
  | zero =>
    change convP _ unit k + convP _ (t unit) k + convP _ (t unit) k + unit k = _
    rw [← conv_shift, ← conv_shift, unit_right, unit_right, unit_right]
    rfl
  | succ i ih =>
    rw [transfer, Nat.add_comm n, Nat.succ_add, Nat.add_comm i, ← Nat.succ_add]
    exact ih (n+1)

theorem brute_force (n k : Nat) :
    words (n+1) (fun w => delta (bdes w) k) = readout (row n) k := by
  apply Eq.trans (b := count (n+1) start k)
  · apply words_congr; intro w; rw [score_bdes]
  rw [count_step, ← Nat.zero_add n] -- normalise the initial row separately
  have h := transfer_all 0 (0+n) k
  dsimp only [mix, row] at h
  rw [conv_unit, conv_zero, Nat.add_zero, conv_zero, Nat.add_zero, Nat.zero_add (0+n)] at h
  apply Eq.trans _ h
  apply congrArg (· + count (0+n) ones k)
  apply words_congr; intro w; rw [charge, Nat.zero_add]

theorem rank_length (w : List Bool) : (ranks w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg Nat.succ ih

def size : Parts → Nat
  | .last r => r+1
  | .more r p => size p + r + 1

theorem parts_size (w : List Bool) : size (parts w) = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h (p : Parts) : size (extend p) = size p + 1 := by cases p <;> rfl
      exact (h _).trans (congrArg Nat.succ ih)
    · exact congrArg Nat.succ ih

-- The remaining alphabet is a maximum and a consecutive interval below
-- it, separated by g missing values. A second-largest choice increases
-- g and cannot descend by two. A maximum resets g to zero.
def gapHit (g : Nat) : List Nat → Nat
  | [] => 0
  | r :: _ => if g+r == 0 then 0 else 1

def rankDescents : Nat → List Nat → Nat
  | _, [] => 0
  | g, 0 :: w => gapHit g w + rankDescents 0 w
  | g, (_+1) :: w => rankDescents (g+1) w

theorem rank_local (w : List Bool) (g : Nat) (b : Bool) :
    rankDescents g (ranks (b :: w)) = localCount (g == 0) b w := by
  induction w generalizing g b with
  | nil => cases g <;> cases b <;> rfl
  | cons x w ih =>
    cases b
    · change rankDescents (g+1) (ranks (x :: w)) = 0 + localCount false x w
      rw [Nat.zero_add, ih]; rfl
    · change gapHit g (ranks (x :: w)) +
        rankDescents 0 (ranks (x :: w)) = _
      rw [ih]
      cases g <;> cases x <;> rfl

theorem permutation_bdes (w : List Bool) : rankDescents 0 (ranks w) = bdes w := by
  cases w with
  | nil => rfl
  | cons b w => exact rank_local w 0 b
