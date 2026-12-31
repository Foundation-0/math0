/- Integer matrix multiplication in ordered bilinear form.
   The left input precedes the right. The coefficient equations test every
   pair of matrix units. No assumption of commuting input blocks is needed.

   Lower bound for 2 by 2 times 2 by p, reduced modulo two.
   Each of six invertible slices needs 2p active terms. The flattening
   (i,k,l) against (m,j,n) needs 4p. A first factor of rank one contributes
   to four slices and costs one in the flattening. Rank two contributes
   to two slices and costs two. Thus weighting the flattening twice gives
   20p units of demand and capacity at most six per product. -/
namespace Matmul

def xs (s : List α) (f : α → Bool) : Bool :=
  match s with
  | [] => false
  | a :: t => f a ^^ xs t f

def count (s : List α) (w : α → Bool) : Nat :=
  match s with
  | [] => 0
  | a :: t => count t w + (w a).toNat

theorem xsCong (s : List α) {f g : α → Bool} (h : ∀ a, f a = g a) :
    xs s f = xs s g := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [xs, xs, h a, ih]

private theorem hit (s : List α) (f : α → Bool) (h : xs s f = true) :
    ∃ a, a ∈ s ∧ f a = true := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    cases e : f a with
    | true => exact ⟨a, .head _, e⟩
    | false =>
      rw [xs, e, Bool.false_xor] at h
      obtain ⟨b, hb, fb⟩ := ih h
      exact ⟨b, .tail _ hb, fb⟩

private def dropAt [DecidableEq α] (w : α → Bool) (p t : α) :=
  if t = p then false else w t

private theorem drops [DecidableEq α] (s : List α) (w : α → Bool)
    (p : α) (hp : p ∈ s) (hw : w p = true) :
    count s (dropAt w p) + 1 ≤ count s w := by
  have weak (l : List α) : count l (dropAt w p) ≤ count l w := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      apply Nat.add_le_add ih
      by_cases e : a = p
      · rw [dropAt, ite_eq_left e]; exact Nat.zero_le _
      · rw [dropAt, ite_eq_right e]; exact Nat.le_refl _
  induction s with
  | nil => cases hp
  | cons a s ih =>
    rw [count, count]
    by_cases e : a = p
    · subst a
      rw [dropAt, ite_eq_left rfl, hw]
      exact Nat.succ_le_succ (weak s)
    · rw [dropAt, ite_eq_right e, Nat.add_right_comm]
      apply Nat.add_le_add_right
      apply ih
      cases hp with
      | head => exact False.elim (e rfl)
      | tail _ h => exact h

private theorem xsAxpy (s : List α) (f g : α → Bool) (b : Bool) :
    xs s (fun t => f t ^^ (b && g t)) = (xs s f ^^ (b && xs s g)) := by
  induction s with
  | nil => cases b <;> rfl
  | cons a s ih =>
    rw [xs, ih, xs, xs, Bool.and_xor_distrib_left, Bool.xor_assoc,
      Bool.xor_assoc, Bool.xor_left_comm (b && g a)]

/-- Pivot on the last diagonal entry. Remove its generator by a row operation. -/
theorem identityBound [DecidableEq α] (s : List α) (n : Nat)
    (w : α → Bool) (u v : Nat → α → Bool)
    (h : ∀ i, i < n → ∀ j, j < n →
      xs s (fun t => w t && u i t && v j t) = decide (i = j)) :
    n ≤ count s w := by
  induction n generalizing w u with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have diag := h n (Nat.lt_succ_self _) n (Nat.lt_succ_self _)
    rw [decide_eq_true (rfl : n = n)] at diag
    obtain ⟨p, hp, ep⟩ := hit s _ diag
    have wp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ep).1).1
    have up := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ep).1).2
    refine Nat.le_trans (Nat.succ_le_succ (ih (dropAt w p)
      (fun i t => u i t ^^ (u i p && u n t)) ?_)) (drops s w p hp wp)
    intro i hi j hj
    let f := fun k t => w t && u k t && v j t
    refine Eq.trans (xsCong s (g := fun t => f i t ^^ (u i p && f n t)) ?_) ?_
    · intro t
      dsimp [f]
      by_cases e : t = p
      · subst t
        rw [dropAt, ite_eq_left rfl, up, wp]
        cases u i p <;> cases v j p <;> rfl
      · rw [dropAt, ite_eq_right e]
        cases w t <;> cases u i t <;> cases u i p <;> cases u n t <;> cases v j t <;> rfl
    · rw [xsAxpy]
      have off : decide (n = j) = false := decide_eq_false (Nat.ne_of_gt hj)
      unfold f
      rw [h i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj),
        h n (Nat.lt_succ_self n) j (Nat.lt_succ_of_lt hj), off,
        Bool.and_false, Bool.xor_false]

private def lo (i : Nat) := decide (i % 2 = 1)
private theorem splitEq (i j : Nat) :
    ((lo i == lo j) && decide (i/2 = j/2)) = decide (i = j) := by
  by_cases h : i = j
  · subst j
    rw [decide_eq_true (rfl : i = i), decide_eq_true (rfl : i/2 = i/2)]
    cases lo i <;> rfl
  rw [decide_eq_false h]
  by_cases e : i/2 = j/2
  · have ne : i%2 ≠ j%2 := by
      intro f
      apply h
      exact (Nat.div_add_mod i 2).symm.trans (by rw [e, f, Nat.div_add_mod])
    unfold lo
    rw [decide_eq_true e]
    rcases Nat.mod_two_eq_zero_or_one i with a|a <;>
      rcases Nat.mod_two_eq_zero_or_one j with b|b <;>
      rw [a,b] at ne ⊢ <;> first | rfl | exact False.elim (ne rfl)
  · rw [decide_eq_false e, Bool.and_false]

private theorem half {i p : Nat} (h : i < p*2) : i/2 < p :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr h

structure Q where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def Q.entry (q : Q) (i j : Bool) :=
  if i then (if j then q.d else q.c) else (if j then q.b else q.a)

def dot (a b x y : Bool) := (a && x) ^^ (b && y)
def Q.pair (q u : Q) := dot q.a q.b u.a u.b ^^ dot q.c q.d u.c u.d
def Q.invRow (q : Q) (i x y : Bool) :=
  if i then dot q.c q.a x y else dot q.d q.b x y

def BinaryMM (s : List α) (p : Nat) (u : α → Q)
    (v w : α → Bool → Nat → Bool) : Prop :=
  ∀ (i j k : Bool) (l : Nat), l < p → ∀ (m : Bool) (n : Nat), n < p →
    xs s (fun t => (u t).entry i j && v t k l && w t m n) =
      ((j == k) && (i == m) && decide (l = n))

private theorem xsDot (s : List α) (a b : Bool) (f g : α → Bool) :
    xs s (fun t => dot a b (f t) (g t)) = dot a b (xs s f) (xs s g) := by
  induction s with
  | nil => cases a <;> cases b <;> rfl
  | cons t s ih =>
    rw [xs, ih, xs, xs]
    unfold dot
    rw [Bool.and_xor_distrib_left, Bool.and_xor_distrib_left, Bool.xor_assoc,
      Bool.xor_assoc, Bool.xor_left_comm (b && g t)]

private theorem sliceEntry {s : List α} {p u v w} (h : BinaryMM s p u v w)
    (q : Q) (k : Bool) (l : Nat) (hl : l < p) (m : Bool) (n : Nat) (hn : n < p) :
    xs s (fun t => q.pair (u t) && v t k l && w t m n) =
      (q.entry m k && decide (l = n)) := by
  let f := fun i j t => (u t).entry i j && v t k l && w t m n
  refine Eq.trans (xsCong s (g := fun t => dot true true
    (dot q.a q.b (f false false t) (f false true t))
    (dot q.c q.d (f true false t) (f true true t))) ?_) ?_
  · intro t
    unfold f
    simp only [Q.pair, dot, Bool.true_and, Bool.and_xor_distrib_right,
      Bool.and_assoc, Q.entry, ite_true, Bool.false_eq_true, ite_false]
  · rw [xsDot, xsDot, xsDot]
    unfold f
    rw [h _ _ _ _ hl _ _ hn, h _ _ _ _ hl _ _ hn,
        h _ _ _ _ hl _ _ hn, h _ _ _ _ hl _ _ hn]
    cases k <;> cases m <;> cases decide (l = n) <;>
      (obtain ⟨a,b,c,d⟩ := q) <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xsInv (s : List α) (q : Q) (i : Bool) (f g : α → Bool) :
    xs s (fun t => q.invRow i (f t) (g t)) = q.invRow i (xs s f) (xs s g) := by
  cases i <;> exact xsDot _ _ _ _ _

private theorem sliceBound [DecidableEq α] {s : List α} {p u v w}
    (h : BinaryMM s p u v w) (q : Q)
    (inv : ∀ i k z, q.invRow i (q.entry false k && z) (q.entry true k && z)
      = ((i == k) && z)) :
    p*2 ≤ count s (fun t => q.pair (u t)) := by
  apply identityBound s _ _ (fun x t => v t (lo x) (x/2))
    (fun y t => q.invRow (lo y) (w t false (y/2)) (w t true (y/2)))
  intro x hx y hy
  let f := fun m t => q.pair (u t) && v t (lo x) (x/2) && w t m (y/2)
  refine Eq.trans (xsCong s (g := fun t => q.invRow (lo y)
    (f false t) (f true t)) ?_) ?_
  · intro t
    unfold f
    generalize (q.pair (u t) && v t (lo x) (x/2)) = b
    cases b <;> cases lo y <;> simp [Q.invRow, dot]
  · rw [xsInv]
    unfold f
    rw [sliceEntry h q _ _ (half hx) _ _ (half hy),
      sliceEntry h q _ _ (half hx) _ _ (half hy), inv,
      show (lo y == lo x) = (lo x == lo y) by cases lo x <;> cases lo y <;> rfl,
      splitEq]

/- In the flattening (i,k,l) by (m,j,n), a product costs rank(U)
   generators. Equal rows share a generator. -/
private def Q.same (q : Q) := (q.a == q.c) && (q.b == q.d)
private def Q.active (q : Q) (b : Bool) :=
  if b then (q.c || q.d) && !q.same else q.a || q.b
private def Q.left (q : Q) (b i : Bool) :=
  if b then i else !i || q.same

private theorem splitTerm (q : Q) (i j v w : Bool) :
    ((q.active false && (q.left false i && v) && (q.entry false j && w)) ^^
     (q.active true && (q.left true i && v) && (q.entry true j && w))) =
    (q.entry i j && v && w) := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;>
    cases v <;> cases w <;> rfl

private def twice (s : List α) : List (α × Bool) :=
  match s with
  | [] => []
  | a :: t => (a,false) :: (a,true) :: twice t

private theorem xsTwice (s : List α) (f : α × Bool → Bool) :
    xs (twice s) f = xs s (fun t => f (t,false) ^^ f (t,true)) := by
  induction s with
  | nil => rfl
  | cons t s ih => rw [twice, xs, xs, ih, xs, Bool.xor_assoc]

private def active (u : α → Q) (t : α × Bool) := (u t.1).active t.2

private theorem flatBound [DecidableEq α] {s : List α} {p u v w}
    (h : BinaryMM s p u v w) :
    p*2*2 ≤ count (twice s) (active u) := by
  apply identityBound _ _ _
    (fun x t => (u t.1).left t.2 (lo x) && v t.1 (lo (x/2)) (x/2/2))
    (fun y t => (u t.1).entry t.2 (lo (y/2)) && w t.1 (lo y) (y/2/2))
  intro x hx y hy
  rw [xsTwice]
  refine Eq.trans (xsCong s (fun t => splitTerm (u t) (lo x) (lo (y/2))
    (v t (lo (x/2)) (x/2/2)) (w t (lo y) (y/2/2)))) ?_
  rw [h _ _ _ _ (half (half hx)) _ _ (half (half hy)),
      show (lo (y/2) == lo (x/2)) = (lo (x/2) == lo (y/2)) by
        cases lo (x/2) <;> cases lo (y/2) <;> rfl,
      Bool.and_comm (lo (x/2) == lo (y/2)), Bool.and_assoc, splitEq, splitEq]

private def q1 : Q := ⟨true,false,false,true⟩
private def q2 : Q := ⟨true,false,true,true⟩
private def q3 : Q := ⟨true,true,false,true⟩
private def q4 : Q := ⟨false,true,true,false⟩
private def q5 : Q := ⟨false,true,true,true⟩
private def q6 : Q := ⟨true,true,true,false⟩

private def cost (a b c d e f g : Nat) := a+b+c+d+e+f+(g+g)

private theorem localCost (q : Q) :
    cost (q1.pair q).toNat (q2.pair q).toNat (q3.pair q).toNat
      (q4.pair q).toNat (q5.pair q).toNat (q6.pair q).toNat
      ((q.active true).toNat + (q.active false).toNat) ≤ 6 := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem costAdd (a b c d e f g i j k l m n o r : Nat) :
    cost (a+i) (b+j) (c+k) (d+l) (e+m) (f+n) (g+o+r) =
    cost a b c d e f g + cost i j k l m n (o+r) := by
  simp only [cost, Nat.add_comm, Nat.add_left_comm]

private def hits (s : List α) (u : α → Q) (q : Q) :=
  count s (fun t => q.pair (u t))

private theorem budget (s : List α) (u : α → Q) :
    cost (hits s u q1) (hits s u q2) (hits s u q3)
      (hits s u q4) (hits s u q5) (hits s u q6) (count (twice s) (active u))
      ≤ s.length * 6 := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t s ih =>
    unfold hits
    rw [twice, count, count, count, count, count, count, count, count, costAdd,
        List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add ih (localCost (u t))

/-- Six invertible slices and twice the flattening give 20p ≤ 6r. -/
theorem binaryLower [DecidableEq α] {s : List α} {p u v w}
    (h : BinaryMM s p u v w) : p*20 ≤ s.length*6 := by
  have b1 := sliceBound h q1 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b2 := sliceBound h q2 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b3 := sliceBound h q3 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b4 := sliceBound h q4 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b5 := sliceBound h q5 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b6 := sliceBound h q6 (by intro i k z; cases i <;> cases k <;> cases z <;> rfl)
  have b7 := flatBound h
  have totals := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5) b6) (Nat.add_le_add b7 b7)
  apply Nat.le_trans _ (budget s u)
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at totals
  exact totals

def zs (s : List α) (f : α → Int) : Int :=
  match s with
  | [] => 0
  | t :: l => f t + zs l f

abbrev Factor (α : Type) := α → Nat → Nat → Int

def delta (i j : Nat) : Int := if i = j then 1 else 0

/-- Integer coefficient equations for ordered bilinear multiplication. -/
def MM (a b c : Nat) (s : List α) (u v w : Factor α) : Prop :=
  ∀ i, i < a → ∀ j, j < b → ∀ k, k < b → ∀ l, l < c →
  ∀ m, m < a → ∀ n, n < c →
    zs s (fun t => u t i j * v t k l * w t m n) = delta j k * delta i m * delta l n

/-- Labels only enumerate summands. Repeated labels count with multiplicity. -/
def RankLE (a b c r : Nat) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (s : List α) (u v w : Factor α),
    MM a b c s u v w ∧ s.length ≤ r

private def odd (z : Int) := decide (z % 2 = 1)

private theorem rem2 (z : Int) : z % 2 = 0 ∨ z % 2 = 1 := by
  have h := Int.emod_nonneg z (by decide : (2:Int) ≠ 0)
  have g : z % 2 ≤ 1 := Int.le_of_lt_add_one (Int.emod_lt_of_pos z (by decide))
  cases Int.lt_or_le 0 (z % 2) with
  | inl e => exact .inr (Int.le_antisymm g (Int.add_one_le_of_lt e))
  | inr e => exact .inl (Int.le_antisymm e h)

private theorem oddMul (x y : Int) : odd (x*y) = (odd x && odd y) := by
  unfold odd
  rw [Int.mul_emod]
  rcases rem2 x with a|a <;> rcases rem2 y with b|b <;> rw [a,b] <;> rfl

private theorem oddAdd (x y : Int) : odd (x+y) = (odd x ^^ odd y) := by
  unfold odd
  rw [Int.add_emod]
  rcases rem2 x with a|a <;> rcases rem2 y with b|b <;> rw [a,b] <;> rfl

private theorem oddSum (s : List α) (f : α → Int) :
    odd (zs s f) = xs s (fun t => odd (f t)) := by
  induction s with
  | nil => rfl
  | cons t s ih => rw [zs, oddAdd, ih, xs]

private def reduceU (u : Factor α) (t : α) : Q :=
  ⟨odd (u t 0 0), odd (u t 0 1), odd (u t 1 0), odd (u t 1 1)⟩
private def reduceVW (v : Factor α) (t : α) (i : Bool) (j : Nat) :=
  odd (v t i.toNat j)

private theorem reduceMM {s : List α} {p u v w} (h : MM 2 2 p s u v w) :
    BinaryMM s p (reduceU u) (reduceVW v) (reduceVW w) := by
  intro i j k l hl m n hn
  have small (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have d (x y : Bool) : odd (delta x.toNat y.toNat) = (x == y) := by
    cases x <;> cases y <;> rfl
  have dn : odd (delta l n) = decide (l = n) := by
    by_cases e : l = n
    · rw [delta, ite_eq_left e, decide_eq_true e]; rfl
    · rw [delta, ite_eq_right e, decide_eq_false e]; rfl
  have z := congrArg odd (h _ (small i) _ (small j) _ (small k) _ hl _ (small m) _ hn)
  rw [oddSum, oddMul, oddMul, d, d, dn] at z
  refine Eq.trans (xsCong s ?_) z
  intro t
  rw [oddMul, oddMul]
  cases i <;> cases j <;> rfl

theorem intLower {p r : Nat} (h : RankLE 2 2 p r) : p*20 ≤ r*6 := by
  obtain ⟨α, inst, s, u, v, w, hm, hr⟩ := h
  exact Nat.le_trans (binaryLower (reduceMM hm)) (Nat.mul_le_mul_right 6 hr)

theorem lower222 {r : Nat} (h : RankLE 2 2 2 r) : 7 ≤ r := by
  apply Nat.le_of_not_lt
  intro e
  exact absurd (Nat.le_trans (intLower h)
    (Nat.mul_le_mul_right 6 (Nat.le_of_lt_succ e))) (by decide)

theorem lower221 {r : Nat} (h : RankLE 2 2 1 r) : 4 ≤ r := by
  apply Nat.le_of_not_lt
  intro e
  exact absurd (Nat.le_trans (intLower h)
    (Nat.mul_le_mul_right 6 (Nat.le_of_lt_succ e))) (by decide)

def cart (s : List α) (t : List β) : List (α × β) :=
  s.flatMap (fun x => t.map (fun y => (x,y)))

theorem cartLength (s : List α) (t : List β) :
    (cart s t).length = s.length * t.length := by
  induction s with
  | nil => exact (Nat.zero_mul _).symm
  | cons x s ih =>
    change (t.map (fun y => (x,y)) ++ cart s t).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem zsAppend (s t : List α) (f : α → Int) :
    zs (s ++ t) f = zs s f + zs t f := by
  induction s with
  | nil => exact (Int.zero_add _).symm
  | cons x s ih => rw [List.cons_append, zs, ih, zs, Int.add_assoc]

private theorem zsCart (s : List α) (t : List β) (f : α → Int) (g : β → Int)
    (k : α × β → Int) (e : ∀ x y, k (x,y) = f x * g y) :
    zs (cart s t) k = zs s f * zs t g := by
  have row (x : α) (l : List β) :
      zs (l.map (fun y => (x,y))) k = f x * zs l g := by
    induction l with
    | nil => exact (Int.mul_zero _).symm
    | cons y l ih => rw [List.map_cons, zs, ih, e, zs, Int.mul_add]
  induction s with
  | nil => exact (Int.zero_mul _).symm
  | cons x s ih =>
    change zs (t.map (fun y => (x,y)) ++ cart s t) k = _
    rw [zsAppend, row, ih, zs, Int.add_mul]

def block (m n : Nat) (f : Factor α) (g : Factor β) : Factor (α × β) :=
  fun t i j => f t.1 (i/m) (j/n) * g t.2 (i%m) (j%n)

private theorem splitDelta (i j d : Nat) :
    delta (i/d) (j/d) * delta (i%d) (j%d) = delta i j := by
  unfold delta
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  rw [ite_eq_right e]
  by_cases q : i/d = j/d
  · have ne : i%d ≠ j%d := by
      intro h
      exact e ((Nat.div_add_mod i d).symm.trans (by rw [q,h,Nat.div_add_mod]))
    rw [ite_eq_right ne, Int.mul_zero]
  · rw [ite_eq_right q, Int.zero_mul]

private theorem shuffle (a b c d e f : Int) :
    a*d*(b*e)*(c*f) = a*b*c*(d*e*f) := by
  simp only [Int.mul_comm, Int.mul_left_comm]

theorem blockMM {a b c d e f : Nat} {s : List α} {t : List β} {u v w x y z}
    (h : MM a b c s u v w) (g : MM d e f t x y z) :
    MM (a*d) (b*e) (c*f) (cart s t) (block d e u x) (block e f v y) (block d f w z) := by
  intro i hi j hj k hk l hl m hm n hn
  have pos {i a d : Nat} (h : i < a*d) : 0 < d := by
    cases d with
    | zero => rw [Nat.mul_zero] at h; exact False.elim (Nat.not_lt_zero _ h)
    | succ d => exact Nat.succ_pos _
  have div {i a d : Nat} (h : i < a*d) : i/d < a :=
    (Nat.div_lt_iff_lt_mul (pos h)).mpr h
  have rem {i a d : Nat} (h : i < a*d) : i%d < d := Nat.mod_lt i (pos h)
  have outer := h _ (div hi) _ (div hj) _ (div hk) _ (div hl) _ (div hm) _ (div hn)
  have inner := g _ (rem hi) _ (rem hj) _ (rem hk) _ (rem hl) _ (rem hm) _ (rem hn)
  refine Eq.trans (zsCart s t (fun r => u r (i/d) (j/e) * v r (k/e) (l/f) * w r (m/d) (n/f))
    (fun r => x r (i%d) (j%e) * y r (k%e) (l%f) * z r (m%d) (n%f)) _
    (fun _ _ => shuffle _ _ _ _ _ _)) ?_
  rw [outer, inner, ← shuffle, splitDelta, splitDelta, splitDelta]

theorem rankSubmul {a b c d e f r q : Nat}
    (h : RankLE a b c r) (g : RankLE d e f q) :
    RankLE (a*d) (b*e) (c*f) (r*q) := by
  obtain ⟨α, ia, s, u, v, w, hs, hr⟩ := h
  obtain ⟨β, ib, t, x, y, z, ht, hq⟩ := g
  exact ⟨α × β, inferInstance, cart s t, _, _, _, blockMM hs ht,
    (cartLength s t).symm ▸ Nat.mul_le_mul hr hq⟩

/- Explicit row-major tables. Every entry outside its declared rectangle
   is irrelevant. Length and alphabet are checked separately. -/
abbrev Term := List Int × List Int × List Int

def lookup : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => lookup xs n

def read (n : Nat) (a : List Int) (i j : Nat) : Int := lookup a (i*n+j)

def TableMM (a b c : Nat) (s : List Term) :=
  MM a b c s (fun t => read b t.1) (fun t => read c t.2.1) (fun t => read c t.2.2)

theorem tableRank {a b c : Nat} {s : List Term} (h : TableMM a b c s) :
    RankLE a b c s.length :=
  ⟨Term, inferInstance, s, _, _, _, h, Nat.le_refl _⟩

def valid (d : Nat) (x : List Int) :=
  decide (x.length = d) && x.any (fun z => decide (z ≠ 0)) && x.all (fun z => z.natAbs ≤ 1)

def ternary (a b c : Nat) (s : List Term) :=
  s.all (fun t => valid (a*b) t.1 && valid (b*c) t.2.1 && valid (a*c) t.2.2)

def nnz (s : List Term) : Nat :=
  s.foldl (fun n t => n + (t.1 ++ t.2.1 ++ t.2.2).countP (fun z => decide (z ≠ 0))) 0

section Tables
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000

def school221 : List Term := [
  ([1,0,0,0], [1,0], [1,0]),
  ([0,1,0,0], [0,1], [1,0]),
  ([0,0,1,0], [1,0], [0,1]),
  ([0,0,0,1], [0,1], [0,1])]

theorem school221Cert :
    TableMM 2 2 1 school221 ∧ school221.length = 4 ∧
    ternary 2 2 1 school221 = true ∧ nnz school221 = 12 := by
  unfold TableMM MM
  decide +kernel

def strassen : List Term := [
  ([1,0,0,1], [1,0,0,1], [1,0,0,1]),
  ([0,0,1,1], [1,0,0,0], [0,0,1,-1]),
  ([1,0,0,0], [0,1,0,-1], [0,1,0,1]),
  ([0,0,0,1], [-1,0,1,0], [1,0,1,0]),
  ([1,1,0,0], [0,0,0,1], [-1,1,0,0]),
  ([-1,0,1,0], [1,1,0,0], [0,0,0,1]),
  ([0,1,0,-1], [0,0,1,1], [1,0,0,0])]

theorem strassenCert :
    TableMM 2 2 2 strassen ∧ strassen.length = 7 ∧
    ternary 2 2 2 strassen = true ∧ nnz strassen = 36 := by
  unfold TableMM MM
  decide +kernel

def rect223 : List Term := [
  ([1,0,0,1], [1,0,0,0,1,0], [1,0,0,0,1,0]),
  ([0,0,1,1], [1,0,0,0,0,0], [0,0,0,1,-1,0]),
  ([1,0,0,0], [0,1,0,0,-1,0], [0,1,0,0,1,0]),
  ([0,0,0,1], [-1,0,0,1,0,0], [1,0,0,1,0,0]),
  ([1,1,0,0], [0,0,0,0,1,0], [-1,1,0,0,0,0]),
  ([-1,0,1,0], [1,1,0,0,0,0], [0,0,0,0,1,0]),
  ([0,1,0,-1], [0,0,0,1,1,0], [1,0,0,0,0,0]),
  ([1,0,0,0], [0,0,1,0,0,0], [0,0,1,0,0,0]),
  ([0,1,0,0], [0,0,0,0,0,1], [0,0,1,0,0,0]),
  ([0,0,1,0], [0,0,1,0,0,0], [0,0,0,0,0,1]),
  ([0,0,0,1], [0,0,0,0,0,1], [0,0,0,0,0,1])]

theorem rect223Cert :
    TableMM 2 2 3 rect223 ∧ rect223.length = 11 ∧
    ternary 2 2 3 rect223 = true ∧ nnz rect223 = 48 := by
  unfold TableMM MM
  decide +kernel

def rect233 : List Term := [
  ([0,0,0,1,0,0], [1,0,-1,-1,0,0,0,0,0], [1,0,0,1,0,0]),
  ([0,1,0,0,0,0], [0,-1,0,0,1,-1,0,0,0], [0,1,0,0,1,0]),
  ([0,0,1,0,0,0], [0,0,-1,0,0,0,0,-1,1], [0,0,1,0,0,0]),
  ([0,0,0,0,0,1], [0,0,0,0,0,-1,-1,0,1], [0,0,0,0,0,1]),
  ([1,1,0,0,0,0], [0,1,0,0,0,0,0,0,0], [1,1,0,0,0,0]),
  ([1,0,1,0,0,0], [0,0,1,0,0,0,0,0,0], [1,0,1,1,0,1]),
  ([1,0,0,-1,0,0], [1,-1,0,0,0,0,-1,0,0], [1,0,0,0,0,0]),
  ([0,1,0,1,0,0], [0,-1,0,1,0,0,0,0,0], [1,0,0,0,-1,0]),
  ([0,0,0,1,1,0], [0,0,0,1,0,0,0,0,0], [0,0,0,1,1,0]),
  ([0,1,0,0,-1,0], [0,0,0,1,-1,0,0,1,0], [0,0,0,0,1,0]),
  ([0,0,0,0,1,1], [0,0,0,0,0,1,0,0,0], [0,1,1,0,1,1]),
  ([1,0,1,-1,0,0], [0,0,-1,0,0,0,1,0,0], [1,0,0,1,0,1]),
  ([0,1,0,0,-1,-1], [0,0,0,0,0,1,0,-1,0], [0,1,1,0,1,0]),
  ([0,1,1,0,-1,-1], [0,0,0,0,0,0,0,1,0], [0,1,1,0,0,0]),
  ([-1,0,-1,1,0,1], [0,0,0,0,0,0,1,0,0], [0,0,0,1,0,1])]

theorem rect233Cert :
    TableMM 2 3 3 rect233 ∧ rect233.length = 15 ∧
    ternary 2 3 3 rect233 = true ∧ nnz rect233 = 94 := by
  unfold TableMM MM
  decide +kernel

def laderman : List Term := [
  ([0,0,0,0,1,-1,0,0,0], [0,0,0,0,1,-1,0,0,0], [0,0,0,0,1,0,0,-1,0]),
  ([0,0,0,0,1,0,0,1,0], [0,0,0,0,1,0,0,1,0], [0,0,0,0,1,1,0,0,0]),
  ([0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1]),
  ([0,0,0,0,0,-1,0,0,0], [1,0,-1,0,1,-1,1,1,-1], [0,0,0,0,0,1,0,0,0]),
  ([-1,0,1,0,-1,1,-1,-1,1], [0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1,0]),
  ([0,0,0,0,0,0,0,1,0], [0,0,0,0,0,1,0,0,0], [-1,0,-1,0,-1,-1,1,1,1]),
  ([0,0,0,0,-1,1,0,-1,0], [0,0,0,0,1,-1,0,1,0], [0,0,0,0,1,1,0,-1,0]),
  ([1,0,-1,0,0,0,0,0,0], [0,1,-1,0,0,0,0,0,0], [0,1,0,0,0,0,0,-1,0]),
  ([1,0,0,0,0,0,1,0,0], [0,1,0,0,0,0,0,1,0], [0,1,1,0,0,0,0,0,0]),
  ([0,0,1,0,0,0,0,0,0], [0,-1,1,-1,0,1,-1,-1,1], [0,0,1,0,0,0,0,0,0]),
  ([0,0,0,0,0,0,-1,0,0], [0,0,1,0,0,0,0,0,0], [0,1,1,1,0,1,-1,-1,-1]),
  ([-1,0,1,0,0,0,-1,0,0], [0,1,-1,0,0,0,0,1,0], [0,1,1,0,0,0,0,-1,0]),
  ([0,0,0,1,0,-1,0,0,0], [1,0,-1,0,0,0,0,0,0], [0,0,0,1,0,0,-1,0,0]),
  ([0,0,0,1,0,0,1,0,0], [1,0,0,0,0,0,1,0,0], [0,0,0,1,0,1,0,0,0]),
  ([0,-1,1,-1,0,1,-1,-1,1], [0,0,0,0,0,0,1,0,0], [0,0,0,0,0,0,1,0,0]),
  ([0,0,0,-1,0,1,-1,0,0], [1,0,-1,0,0,0,1,0,0], [0,0,0,1,0,1,-1,0,0]),
  ([0,-1,1,0,0,0,0,-1,0], [0,0,0,1,0,-1,1,0,0], [1,0,1,0,0,0,-1,0,0]),
  ([0,1,-1,0,0,0,0,0,0], [0,0,0,1,0,-1,0,0,0], [1,0,0,0,0,0,-1,0,0]),
  ([0,1,0,0,0,0,0,1,0], [0,0,0,1,0,0,1,0,0], [1,0,1,0,0,0,0,0,0]),
  ([0,0,0,0,1,0,0,0,0], [0,0,0,1,0,0,0,0,0], [0,0,0,1,0,0,0,0,0]),
  ([0,0,0,1,0,0,0,0,0], [0,1,0,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0]),
  ([1,0,0,0,0,0,0,0,0], [1,0,0,0,0,0,0,0,0], [1,0,0,0,0,0,0,0,0]),
  ([0,1,0,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0], [0,1,0,0,0,0,0,0,0])]

theorem ladermanCert :
    TableMM 3 3 3 laderman ∧ laderman.length = 23 ∧
    ternary 3 3 3 laderman = true ∧ nnz laderman = 153 := by
  unfold TableMM MM
  decide +kernel

def sparse333 : List Term := [
  ([-1,0,0,0,1,0,0,0,0], [0,0,0,0,1,0,0,0,0], [0,0,0,0,1,0,0,0,0]),
  ([-1,1,0,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0], [1,1,0,0,0,0,0,0,0]),
  ([0,1,-1,0,0,1,0,0,0], [0,0,0,0,0,1,1,0,0], [0,0,1,1,0,1,0,0,0]),
  ([0,0,0,1,-1,0,-1,1,0], [0,0,0,-1,0,1,0,0,0], [0,0,0,1,0,0,0,0,0]),
  ([-1,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1,0]),
  ([0,0,1,0,0,-1,0,0,0], [0,0,0,0,0,1,0,-1,1], [0,0,1,0,0,0,0,0,0]),
  ([0,0,0,1,0,-1,0,0,0], [0,0,1,0,0,0,0,0,0], [0,0,0,0,1,1,0,0,1]),
  ([0,0,0,0,0,1,0,0,0], [0,0,1,0,0,0,-1,0,1], [0,0,1,0,0,1,0,0,1]),
  ([0,0,0,-1,0,0,1,-1,0], [-1,0,0,-1,0,1,0,0,0], [0,0,0,1,0,0,0,0,-1]),
  ([0,-1,0,0,0,0,0,1,0], [0,0,0,-1,1,0,-1,0,0], [1,0,0,0,0,0,0,0,0]),
  ([1,0,0,0,0,-1,0,0,0], [0,0,1,0,0,0,0,1,0], [0,0,1,0,-1,0,0,0,0]),
  ([0,-1,1,0,0,0,0,0,0], [0,0,0,0,0,0,-1,0,0], [-1,0,-1,-1,0,-1,0,0,0]),
  ([0,0,0,0,0,-1,0,0,1], [0,0,0,0,0,0,-1,0,1], [0,0,0,0,0,0,0,0,1]),
  ([0,0,0,0,0,0,0,-1,0], [1,0,0,1,0,0,1,0,0], [-1,0,0,0,0,0,-1,0,-1]),
  ([0,0,0,0,0,0,0,1,-1], [0,0,0,0,0,0,-1,0,0], [0,0,0,0,0,0,1,0,1]),
  ([0,0,0,0,0,0,1,-1,0], [1,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,1,1,0]),
  ([1,0,0,0,0,0,0,0,0], [0,1,0,0,1,0,0,1,0], [0,1,0,0,1,0,0,1,0]),
  ([-1,0,0,0,0,0,0,1,0], [1,0,0,0,1,0,0,0,0], [-1,0,0,0,0,0,0,1,0]),
  ([0,1,-1,0,-1,1,0,0,0], [0,0,0,0,0,1,0,0,0], [0,0,0,-1,0,-1,0,0,0]),
  ([1,0,0,0,0,0,-1,0,0], [1,-1,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,1,0]),
  ([-1,0,0,1,0,0,0,0,0], [0,1,-1,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0]),
  ([-1,0,1,0,0,0,0,0,0], [0,0,0,0,0,0,0,1,0], [0,1,1,0,0,0,0,0,0]),
  ([0,0,0,-1,0,0,1,0,0], [-1,0,1,-1,0,1,0,0,0], [0,0,0,0,0,0,0,0,1])]

theorem sparse333Cert :
    TableMM 3 3 3 sparse333 ∧ sparse333.length = 23 ∧
    ternary 3 3 3 sparse333 = true ∧ nnz sparse333 = 139 := by
  unfold TableMM MM
  decide +kernel

def grey333 : List Term := [
  ([-1,0,0,0,1,0,0,0,0], [0,0,0,0,1,0,0,0,0], [0,0,0,0,1,0,0,0,0]),
  ([-1,1,0,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0], [1,1,-1,0,0,0,0,0,0]),
  ([0,1,-1,0,0,1,0,0,0], [0,0,0,1,0,1,1,0,0], [0,0,1,1,0,0,0,0,0]),
  ([0,0,0,1,-1,0,-1,1,0], [0,0,0,0,0,1,0,0,0], [0,0,0,1,0,-1,0,0,0]),
  ([0,0,0,0,0,0,-1,0,1], [0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1,0]),
  ([0,0,1,0,0,-1,0,0,0], [0,0,0,1,0,1,1,-1,1], [0,0,1,0,0,0,0,0,0]),
  ([0,0,0,1,0,-1,0,0,0], [1,0,1,0,0,0,0,0,0], [0,0,0,0,1,1,0,0,1]),
  ([0,0,0,0,0,1,0,0,0], [1,0,1,0,0,0,0,0,1], [0,0,1,0,0,1,0,0,1]),
  ([0,0,0,-1,0,0,1,-1,0], [-1,0,0,0,0,1,0,0,0], [0,0,0,1,0,-1,0,0,-1]),
  ([0,-1,0,0,0,0,0,1,0], [0,0,0,-1,1,0,-1,0,0], [1,0,-1,0,0,0,0,0,0]),
  ([1,0,0,0,0,-1,0,0,0], [1,0,1,0,0,0,0,1,0], [0,0,1,0,-1,0,0,0,0]),
  ([0,-1,1,0,0,0,0,0,0], [0,0,0,0,0,0,-1,0,0], [-1,0,0,-1,0,0,0,0,0]),
  ([0,0,0,0,0,-1,0,0,1], [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1]),
  ([0,0,0,0,0,0,0,-1,0], [1,0,0,1,0,0,1,0,0], [-1,0,1,0,0,0,-1,0,0]),
  ([0,0,0,0,0,0,0,1,-1], [0,0,0,0,0,0,-1,0,0], [0,0,0,0,0,0,1,0,0]),
  ([0,0,0,0,0,0,1,-1,0], [1,0,0,0,0,0,0,0,0], [0,0,0,1,0,-1,1,1,-1]),
  ([1,0,0,0,0,0,0,0,0], [0,1,0,0,1,0,0,1,0], [0,1,0,0,1,0,0,1,0]),
  ([-1,0,0,0,0,0,0,1,0], [1,0,0,0,1,0,0,0,0], [-1,0,1,0,0,0,0,1,0]),
  ([0,1,-1,0,-1,1,0,0,0], [0,0,0,1,0,1,0,0,0], [0,0,0,-1,0,0,0,0,0]),
  ([1,0,0,0,0,0,-1,0,0], [1,-1,0,0,0,0,0,-1,0], [0,0,0,0,0,0,0,1,0]),
  ([-1,0,0,1,0,0,0,0,0], [-1,1,-1,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0]),
  ([-1,0,1,0,0,0,0,0,0], [0,0,0,0,0,0,0,1,0], [0,1,1,0,0,0,0,0,0]),
  ([0,0,0,-1,0,0,1,0,0], [0,0,1,0,0,1,0,0,0], [0,0,0,0,0,0,0,0,1])]

theorem grey333Cert :
    TableMM 3 3 3 grey333 ∧ grey333.length = 23 ∧
    ternary 3 3 3 grey333 = true ∧ nnz grey333 = 144 := by
  unfold TableMM MM
  decide +kernel

/- A column shear on V and the inverse transpose on W. Then the fifth
   and twentieth products share W, so subtract U20 from U5 and add V5
   to V20. The final table is written independently above. -/
def shear333 : List Term := grey333.map fun (u,v,w) =>
  (u, (List.range 9).map fun i =>
    if i%3 = 0 then lookup v i - lookup v (i+2) else lookup v i,
    (List.range 9).map fun i =>
    if i%3 = 2 then lookup w i + lookup w (i-2) else lookup w i)

theorem shear333Cert :
    TableMM 3 3 3 shear333 ∧ shear333.length = 23 ∧
    ternary 3 3 3 shear333 = true ∧ nnz shear333 = 140 := by
  unfold TableMM MM
  decide +kernel

theorem greyFlip :
    let x := shear333[4]
    let y := shear333[19]
    x.2.2 = y.2.2 ∧
    (shear333.set 4 (List.zipWith (· - ·) x.1 y.1, x.2)).set 19
      (y.1, List.zipWith (· + ·) y.2.1 x.2.1, y.2.2) = sparse333 := by
  decide +kernel

theorem rank222 : RankLE 2 2 2 7 ∧ ∀ r, RankLE 2 2 2 r → 7 ≤ r :=
  ⟨tableRank strassenCert.1, fun _ => lower222⟩

theorem rank221 : RankLE 2 2 1 4 ∧ ∀ r, RankLE 2 2 1 r → 4 ≤ r :=
  ⟨tableRank school221Cert.1, fun _ => lower221⟩

theorem sparseImprovement :
    TableMM 3 3 3 sparse333 ∧ sparse333.length = laderman.length ∧
    nnz sparse333 + 14 = nnz laderman :=
  ⟨sparse333Cert.1, rfl, by decide +kernel⟩

end Tables

/-- Repeated block composition of the certified ternary scheme. -/
theorem blockPowers (n : Nat) :
    RankLE (3^(n+1)) (3^(n+1)) (3^(n+1)) (23^(n+1)) := by
  have base : RankLE 3 3 3 23 := tableRank sparse333Cert.1
  induction n with
  | zero => exact base
  | succ n ih => exact rankSubmul ih base

/-- Strassen's seven ordered products, with all four recombinations. -/
theorem strassenIdentity (a b c d e f g h : Int) :
    let p := (a+d)*(e+h)
    let q := (c+d)*e
    let r := a*(f-h)
    let s := d*(g-e)
    let t := (a+b)*h
    let u := (c-a)*(e+f)
    let v := (b-d)*(g+h)
    p+s-t+v = a*e+b*g ∧ r+t = a*f+b*h ∧
    q+s = c*e+d*g ∧ p-q+r+u = c*f+d*h := by
  dsimp only
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.neg_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Int.add_zero (a*e+b*g), ← Int.add_right_neg (a*h),
        ← Int.add_zero (a*e+b*g), ← Int.add_right_neg (d*e),
        ← Int.add_zero (a*e+b*g), ← Int.add_right_neg (d*h),
        ← Int.add_zero (a*e+b*g), ← Int.add_right_neg (d*g),
        ← Int.add_zero (a*e+b*g), ← Int.add_right_neg (b*h)]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  · rw [← Int.add_zero (a*f+b*h), ← Int.add_right_neg (a*h)]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  · rw [← Int.add_zero (c*e+d*g), ← Int.add_right_neg (d*e)]
    simp only [Int.add_assoc, Int.add_left_comm]
  · rw [← Int.add_zero (c*f+d*h), ← Int.add_right_neg (a*e),
        ← Int.add_zero (c*f+d*h), ← Int.add_right_neg (a*h),
        ← Int.add_zero (c*f+d*h), ← Int.add_right_neg (d*e),
        ← Int.add_zero (c*f+d*h), ← Int.add_right_neg (c*e),
        ← Int.add_zero (c*f+d*h), ← Int.add_right_neg (a*f)]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- Three products give the polynomial coefficients and the complex product. -/
theorem karatsubaIdentity (a b c d : Int) :
    let p := a*c
    let q := b*d
    let r := (a+b)*(c+d)
    (p, r-p-q, q) = (a*c, a*d+b*c, b*d) ∧
    (p-q, r-p-q) = (a*c-b*d, a*d+b*c) := by
  have cross : (a+b)*(c+d)-a*c-b*d = a*d+b*c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ← Int.add_zero (a*d+b*c), ← Int.add_right_neg (a*c),
      ← Int.add_zero (a*d+b*c), ← Int.add_right_neg (b*d)]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  dsimp only
  rw [cross]
  exact ⟨rfl,rfl⟩


/- Kernel dependency checks for the public results. -/
/-- info: 'Matmul.identityBound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms identityBound

/-- info: 'Matmul.binaryLower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms binaryLower

/-- info: 'Matmul.intLower' depends on axioms: [propext] -/
#guard_msgs in
#print axioms intLower

/-- info: 'Matmul.lower222' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lower222

/-- info: 'Matmul.lower221' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lower221

/-- info: 'Matmul.blockMM' depends on axioms: [propext] -/
#guard_msgs in
#print axioms blockMM

/-- info: 'Matmul.rankSubmul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rankSubmul

/-- info: 'Matmul.blockPowers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms blockPowers

/-- info: 'Matmul.rank222' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rank222

/-- info: 'Matmul.rank221' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rank221

/-- info: 'Matmul.strassenIdentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms strassenIdentity

/-- info: 'Matmul.karatsubaIdentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms karatsubaIdentity

/-- info: 'Matmul.school221Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms school221Cert

/-- info: 'Matmul.strassenCert' does not depend on any axioms -/
#guard_msgs in
#print axioms strassenCert

/-- info: 'Matmul.rect223Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms rect223Cert

/-- info: 'Matmul.rect233Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms rect233Cert

/-- info: 'Matmul.ladermanCert' does not depend on any axioms -/
#guard_msgs in
#print axioms ladermanCert

/-- info: 'Matmul.grey333Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms grey333Cert

/-- info: 'Matmul.shear333Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms shear333Cert

/-- info: 'Matmul.greyFlip' does not depend on any axioms -/
#guard_msgs in
#print axioms greyFlip

/-- info: 'Matmul.sparse333Cert' does not depend on any axioms -/
#guard_msgs in
#print axioms sparse333Cert

/-- info: 'Matmul.sparseImprovement' does not depend on any axioms -/
#guard_msgs in
#print axioms sparseImprovement

end Matmul
