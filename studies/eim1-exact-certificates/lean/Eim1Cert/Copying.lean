import Eim1Cert.Basic
/-!
# Copying the word after the last time

A reader looks for an earlier place where the word before was the present word, and copies what
came next there. Words are written as signs `+1` and `-1`.
-/
namespace Eim1.Copying
open Eim1

/-- The product of two sign codes. -/
def agree : List Bool → List Bool → Int
  | a :: as, b :: bs => (if a = b then 1 else -1) + agree as bs
  | [], _ => 0
  | _ :: _, [] => 0

theorem agree_self : ∀ a : List Bool, agree a a = (a.length : Int)
  | [] => rfl
  | a :: as => by
    unfold agree; simp only [↓reduceIte]; rw [agree_self as, Int.add_comm]; rfl
theorem agree_le : ∀ a b : List Bool, a.length = b.length → agree a b ≤ (a.length : Int)
  | [], [], _ => Int.le_refl _
  | a :: as, b :: bs, h => by
    have ih := agree_le as bs (Nat.succ.inj h)
    show (if a = b then 1 else -1) + agree as bs ≤ ((as.length + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_one]
    by_cases e : a = b
    · simp only [e, ↓reduceIte]; lin_int [agree as bs] [as.length] [ih]
    · simp only [e, ↓reduceIte]; lin_int [agree as bs] [as.length] [ih]
/-- **Two different codes of `n` signs have product at most `n - 2`.** With six signs a match
scores 6 and everything else at most 4. -/
theorem agree_ne : ∀ a b : List Bool, a.length = b.length → a ≠ b → agree a b + 2 ≤ (a.length : Int)
  | [], [], _, h => absurd rfl h
  | a :: as, b :: bs, hl, h => by
    have hl' := Nat.succ.inj hl
    show (if a = b then 1 else -1) + agree as bs + 2 ≤ ((as.length + 1 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_one]
    by_cases e : a = b
    · have ih := agree_ne as bs hl' fun q => h (by rw [e, q])
      simp only [e, ↓reduceIte]; lin_int [agree as bs] [as.length] [ih]
    · have ih := agree_le as bs hl'
      simp only [e, ↓reduceIte]; lin_int [agree as bs] [as.length] [ih]

/-- **The match wins.** Let every other place weigh at most `c`, let the plain vocabulary add at
most `V c` in all, and let the match weigh at least `x c` with `x > n + V`. Then the match
outweighs everything else together. With `x = e^(2β)` this is the condition `2β > ln(n + V)`. -/
theorem match_wins {n V x c w plain : Nat} (other : Nat → Nat) (hc : 0 < c) (h : ∀ i, i < n → other i ≤ c)
    (hp : plain ≤ V * c) (hw : x * c ≤ w) (hx : n + V < x) : sum n other + plain < w := by
  have s : sum n other ≤ n * c := by rw [← sum_const c n]; exact sum_le n h
  refine Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add s hp) ?_) hw
  rw [← Nat.add_mul]
  exact Nat.mul_lt_mul_of_pos_right hx hc

/-! ### The half-shifted key -/

/-- The first `h` entries of the key at place `t + 1` come from place `t`. -/
def shifted (h : Nat) (k : Nat → Nat → Int) (t i : Nat) : Int :=
  if i < h then (match t with | 0 => k 0 i | t + 1 => k t i) else k t i
def dot (n : Nat) (a b : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => dot n a b + a n * b n

theorem dot_congr {a b c : Nat → Int} : ∀ n, (∀ i, i < n → a i * b i = a i * c i) → dot n a b = dot n a c
  | 0, _ => rfl
  | n + 1, h => by
    unfold dot; rw [dot_congr n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- **A question that uses only the first half sees the word before.** Asked at place `t + 1`, it
scores what the plain key scores at place `t`. So the best place is the one after the match. -/
theorem looks_back (n h : Nat) (k : Nat → Nat → Int) (q : Nat → Int) (hq : ∀ i, h ≤ i → q i = 0) (t : Nat) :
    dot n q (shifted h k (t + 1)) = dot n q (k t) := by
  apply dot_congr; intro i _
  unfold shifted
  by_cases e : i < h
  · simp only [e, ↓reduceIte]
  · rw [hq i (Nat.not_lt.mp e), Int.zero_mul, Int.zero_mul]

/-- A question that uses only the second half sees the word itself. -/
theorem looks_here (n h : Nat) (k : Nat → Nat → Int) (q : Nat → Int) (hq : ∀ i, i < h → q i = 0) (t : Nat) :
    dot n q (shifted h k t) = dot n q (k t) := by
  apply dot_congr; intro i _
  unfold shifted
  by_cases e : i < h
  · rw [hq i e, Int.zero_mul, Int.zero_mul]
  · simp only [e, ↓reduceIte]

/-- **Copying is a sum over places.** Pointer weight goes to the word at each place, so the final
weights add up to the plain weights plus the pointer weights. Nothing is lost or counted twice. -/
theorem pointer_total (V n : Nat) (plain ptr : Nat → Nat) (word : Nat → Nat) (hw : ∀ i, i < n → word i < V) :
    (sum V fun w => plain w + sum n fun i => if word i = w then ptr i else 0) = sum V plain + sum n ptr := by
  rw [sum_add, sum_comm]
  congr 1
  apply sum_congr; intro i hi
  have key : ∀ V, word i < V → (sum V fun w => if word i = w then ptr i else 0) = ptr i := by
    intro V
    induction V with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ V ih =>
      intro h; simp only [sum]
      by_cases e : word i = V
      · have z : (sum V fun w => if word i = w then ptr i else 0) = sum V fun _ => 0 := by
          apply sum_congr; intro w hw
          have : ¬ word i = w := fun q => absurd hw (Nat.not_lt.mpr (Nat.le_of_eq (e.symm.trans q)))
          simp only [this, ↓reduceIte]
        rw [z, sum_const, Nat.mul_zero, Nat.zero_add]; simp only [e, ↓reduceIte]
      · simp only [e, ↓reduceIte]; exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)
  exact key V (hw i hi)

/-! ### Without places the order is lost -/

/-- What a reader without places can compute: a sum over the words before. -/
def readout (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => f a + readout f l
inductive Shuffle : List Nat → List Nat → Prop
  | refl (l) : Shuffle l l
  | swap (a b l) : Shuffle (a :: b :: l) (b :: a :: l)
  | cons (a) {l m} : Shuffle l m → Shuffle (a :: l) (a :: m)
  | trans {l m n} : Shuffle l m → Shuffle m n → Shuffle l n
/-- **Such a sum is blind to order.** -/
theorem order_blind (f : Nat → Int) {l m} (h : Shuffle l m) : readout f l = readout f m := by
  induction h with
  | refl => rfl
  | swap a b l => exact Int.add_left_comm _ _ _
  | cons a _ ih => show _ + _ = _ + _; rw [ih]
  | trans _ _ i j => exact i.trans j

/-- The word after the first `a`. -/
def after (a : Nat) : List Nat → Option Nat
  | [] => none
  | [_] => none
  | x :: y :: l => if x = a then some y else after a (y :: l)
/-- `A B C` and `A C B` before the present `A` look alike, yet the words to copy are `B` and `C`. -/
theorem blind_pair (f : Nat → Int) : readout f [0, 1, 2] = readout f [0, 2, 1] ∧
    after 0 [0, 1, 2] = some 1 ∧ after 0 [0, 2, 1] = some 2 :=
  ⟨order_blind f (.cons 0 (.swap 1 2 [])), rfl, rfl⟩

/-- No map from more things to fewer keeps them all apart. -/
theorem pigeon : ∀ (k m : Nat) (f : Nat → Nat), (∀ i, i < m → f i < k) →
    (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ k
  | 0, 0, _, _, _ => Nat.le_refl 0
  | 0, m + 1, _, h, _ => absurd (h 0 (Nat.succ_pos m)) (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _ => Nat.zero_le _
  | k + 1, m + 1, f, h, inj => by
    apply Nat.succ_le_succ
    -- send the value `k` to the value of the last place
    apply pigeon k m fun i => if f i = k then f m else f i
    · intro i hi
      by_cases e : f i = k
      · simp only [e, ↓reduceIte]
        refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h m (Nat.lt_succ_self m))) fun q => ?_
        exact absurd (inj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) (e.trans q.symm)) (Nat.ne_of_lt hi)
      · simp only [e, ↓reduceIte]
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h i (Nat.lt_succ_of_lt hi))) e
    · intro i j hi hj q
      have ne {i} (hi : i < m) : f i ≠ f m := fun q => absurd (inj i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) q) (Nat.ne_of_lt hi)
      by_cases e : f i = k <;> by_cases g : f j = k <;> simp only [e, g, ↓reduceIte] at q
      · exact inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) (e.trans g.symm)
      · exact absurd q.symm (ne hj)
      · exact absurd q (ne hi)
      · exact inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) q

/-- **A short summary cannot keep a long memory.** If `b` bits keep all `2^n` histories of `n`
bits apart, then `n ≤ b`. -/
theorem summary_bound {n b : Nat} (f : Nat → Nat) (h : ∀ i, i < 2 ^ n → f i < 2 ^ b)
    (inj : ∀ i j, i < 2 ^ n → j < 2 ^ n → f i = f j → i = j) : n ≤ b := by
  have p := pigeon _ _ f h inj
  apply Nat.le_of_not_lt; intro q
  have : 2 ^ (b + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) q
  have s : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_succ (by decide)
  exact absurd (Nat.le_trans this p) (Nat.not_le.mpr s)

end Eim1.Copying
