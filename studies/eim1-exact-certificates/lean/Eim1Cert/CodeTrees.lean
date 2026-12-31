import Eim1Cert.Det
import Eim1Cert.Windows
/-!
# Letters with different costs

Trees of words whose letters have different costs, the gap left by equal use of the letters, and
the count of busy runs of a queue.
-/
namespace Eim1.CodeTrees
open Eim1 Windows

/-! ### Two letters of cost 1 and `k` -/

/-- `P_k(u) = u^k - u^(k-1) - 1` satisfies `u^2 P_k(u) + (u-2)^2 = (u^(k+1) - 4)(u-1)`. Here `u = p/q`. -/
theorem gap_identity (p q : Int) (k : Nat) :
    p * p * (p ^ (k + 1) - q * p ^ k - q ^ (k + 1)) + q ^ k * (q * ((p - 2 * q) * (p - 2 * q))) =
      (p ^ (k + 2) - 4 * q ^ (k + 2)) * (p - q) := by
  simp only [Int.pow_succ]
  generalize p ^ k = x; generalize q ^ k = y
  ring_int [p, q, x, y]

/-- **Equal use always loses.** Every fraction `u > 1` with `u^(k+1) ≤ 4` lies below the root of
`P_k`, unless `u = 2`. So the root exceeds `4^(1/(k+1))` for `k ≥ 2`. -/
theorem below_root {p q : Int} (k : Nat) (hq : 0 < q) (hpq : q < p) (h2 : p ≠ 2 * q) (h : p ^ (k + 2) ≤ 4 * q ^ (k + 2)) :
    p ^ (k + 1) - q * p ^ k - q ^ (k + 1) < 0 := by
  have hp := Int.lt_trans hq hpq
  have e := gap_identity p q k
  have a : 0 < q ^ k * (q * ((p - 2 * q) * (p - 2 * q))) := by
    refine Int.mul_pos (Int.pow_pos hq) (Int.mul_pos hq ?_)
    cases Int.lt_or_gt_of_ne h2 with
    | inl g =>
      have g : 0 < 2 * q - p := Int.sub_pos_of_lt g
      have := Int.mul_pos g g
      lin_int [p, q] [] [this]
    | inr g => have g := Int.sub_pos_of_lt g; exact Int.mul_pos g g
  have b : 0 ≤ (4 * q ^ (k + 2) - p ^ (k + 2)) * (p - q) :=
    Int.mul_nonneg (Int.sub_nonneg_of_le h) (Int.le_of_lt (Int.sub_pos_of_lt hpq))
  apply Int.not_le.mp; intro c
  have d := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hp)) c
  rw [show (4 * q ^ (k + 2) - p ^ (k + 2)) * (p - q) = -((p ^ (k + 2) - 4 * q ^ (k + 2)) * (p - q)) by
    generalize q ^ (k + 2) = x; generalize p ^ (k + 2) = y; ring_int [p, q, x, y], ← e] at b
  generalize p * p * (p ^ (k + 1) - q * p ^ k - q ^ (k + 1)) = x at *
  generalize q ^ k * (q * ((p - 2 * q) * (p - 2 * q))) = y at *
  lin_int [x, y] [] [a, b, d]

/-! ### Trees of words -/

inductive Tree
  | leaf
  | node (l r : Tree)
def leaves : Tree → Nat
  | .leaf => 1
  | .node l r => leaves l + leaves r
/-- Total cost of all the words, when the two letters cost `a` and `c`. -/
def spend (a c : Nat) : Tree → Nat
  | .leaf => 0
  | .node l r => spend a c l + a * leaves l + (spend a c r + c * leaves r)
/-- No word costs more than `b`. -/
def Fits (a c : Nat) : Tree → Nat → Prop
  | .leaf, _ => True
  | .node l r, b => a ≤ b ∧ c ≤ b ∧ Fits a c l (b - a) ∧ Fits a c r (b - c)

theorem leaves_pos : ∀ t, 0 < leaves t
  | .leaf => Nat.succ_pos 0
  | .node l _ => Nat.lt_of_lt_of_le (leaves_pos l) (Nat.le_add_right _ _)

/-- **No tree beats the growth rate.** If `x = p/q` satisfies `x^(-a) + x^(-c) ≤ 1`, a tree with words
of cost at most `b` has at most `x^b` words. -/
theorem tree_upper {a c p q : Nat} (hp : 0 < p) (hpq : q ≤ p) (h : q ^ a * p ^ c + q ^ c * p ^ a ≤ p ^ (a + c)) :
    ∀ t b, Fits a c t b → leaves t * q ^ b ≤ p ^ b
  | .leaf, b, _ => by show 1 * q ^ b ≤ p ^ b; rw [Nat.one_mul]; exact Nat.pow_le_pow_left hpq b
  | .node l r, b, ⟨ha, hc, hl, hr⟩ => by
    have il := tree_upper hp hpq h l _ hl
    have ir := tree_upper hp hpq h r _ hr
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hc
    have ex : b - a = x := by rw [hx]; exact Nat.add_sub_cancel_left _ _
    have ey : b - c = y := by rw [hy]; exact Nat.add_sub_cancel_left _ _
    rw [ex] at il; rw [ey] at ir
    show (leaves l + leaves r) * q ^ b ≤ p ^ b
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n := a + c))
    have e1 : leaves l * q ^ b * p ^ (a + c) ≤ p ^ b * (q ^ a * p ^ c) := by
      have := Nat.mul_le_mul_right (q ^ a * (p ^ a * p ^ c)) il
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_))
      · rw [hx, Nat.pow_add, Nat.pow_add]
        generalize q ^ a = A; generalize q ^ x = B; generalize p ^ a = C; generalize p ^ c = D; generalize leaves l = L
        lin_int [] [A, B, C, D, L] []
      · rw [show p ^ b = p ^ a * p ^ x by rw [hx, Nat.pow_add]]
        generalize q ^ a = A; generalize p ^ x = B; generalize p ^ a = C; generalize p ^ c = D
        lin_int [] [A, B, C, D] []
    have e2 : leaves r * q ^ b * p ^ (a + c) ≤ p ^ b * (q ^ c * p ^ a) := by
      have := Nat.mul_le_mul_right (q ^ c * (p ^ a * p ^ c)) ir
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans this (Nat.le_of_eq ?_))
      · rw [show q ^ b = q ^ c * q ^ y by rw [hy, Nat.pow_add], Nat.pow_add]
        generalize q ^ c = A; generalize q ^ y = B; generalize p ^ a = C; generalize p ^ c = D; generalize leaves r = L
        lin_int [] [A, B, C, D, L] []
      · rw [show p ^ b = p ^ c * p ^ y by rw [hy, Nat.pow_add]]
        generalize q ^ c = A; generalize p ^ y = B; generalize p ^ a = C; generalize p ^ c = D
        lin_int [] [A, B, C, D] []
    rw [Nat.add_mul, Nat.add_mul]
    refine Nat.le_trans (Nat.add_le_add e1 e2) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h

/-- The largest number of words of cost at most `b`. The first argument only bounds the depth. -/
def most (a c : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, b => bif Nat.ble a b && Nat.ble c b then most a c n (b - a) + most a c n (b - c) else 1
def best (a c : Nat) : Nat → Nat → Tree
  | 0, _ => .leaf
  | n + 1, b => bif Nat.ble a b && Nat.ble c b then .node (best a c n (b - a)) (best a c n (b - c)) else .leaf

theorem best_fits (a c : Nat) : ∀ n b, Fits a c (best a c n b) b ∧ leaves (best a c n b) = most a c n b
  | 0, _ => ⟨trivial, rfl⟩
  | n + 1, b => by
    unfold best most
    cases h : Nat.ble a b && Nat.ble c b with
    | false => exact ⟨trivial, rfl⟩
    | true =>
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      have l := best_fits a c n (b - a)
      have r := best_fits a c n (b - c)
      exact ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, l.1, r.1⟩, congr (congrArg _ l.2) r.2⟩

theorem most_pos (a c : Nat) (n b : Nat) : 0 < most a c n b := by
  rw [← (best_fits a c n b).2]; exact leaves_pos _

/-- **The recursion is exact.** With enough depth no tree has more words, and one tree has as many. -/
theorem most_upper {a c : Nat} (ha : 0 < a) (hc : 0 < c) : ∀ t n b, b ≤ n → Fits a c t b → leaves t ≤ most a c n b
  | .leaf, n, b, _, _ => most_pos a c n b
  | .node l r, 0, b, hb, ⟨h1, _, _, _⟩ => absurd (Nat.le_trans h1 hb) (Nat.not_le.mpr ha)
  | .node l r, n + 1, b, hb, ⟨h1, h2, hl, hr⟩ => by
    have e : (Nat.ble a b && Nat.ble c b) = true := by rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]; rfl
    unfold most; rw [e]
    have small {d : Nat} (hd : 0 < d) : b - d ≤ n := by
      apply Nat.sub_le_iff_le_add.mpr
      exact Nat.le_trans hb (Nat.add_le_add_left hd n)
    exact Nat.add_le_add (most_upper ha hc l n _ (small ha) hl) (most_upper ha hc r n _ (small hc) hr)
theorem most_met (a c b : Nat) : ∃ t, Fits a c t b ∧ leaves t = most a c b b := ⟨_, best_fits a c b b⟩

/-- **The price rule can miss.** With three letters of cost 1 the least price at the root is 1, but
two words that do not begin one another are both nonempty, so they cost at least 2. -/
theorem price_rule_misses (u v : List Nat) (h1 : ∀ w, u ++ w ≠ v) (h2 : ∀ w, v ++ w ≠ u) : 2 ≤ u.length + v.length := by
  match u, v with
  | [], v => exact absurd rfl (h1 v)
  | _ :: _, [] => exact absurd rfl (h2 _)
  | _ :: a, _ :: b =>
    show 2 ≤ a.length + 1 + (b.length + 1)
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))

/-- **Cheap is not likely.** Two guesses, with 0.55 for the first letter and 0.45 for the second. The
cheapest pair adds the doubled first letter and gains `0.8525`, the likeliest pair gains `1`. -/
theorem cheap_pair_loses : 5500 + 4500 - (5500 + 55 * 55) = 1475 ∧ 55 * 55 < 4500 := by decide +kernel

/-! ### Redundancy

Logarithms enter only through their values: `lp i` is the logarithm of the chance `p i`, `c i` the
cost of word `i`, `r` the logarithm of the growth rate, and `z` that of `Σ rate^(-c i)`. -/

/-- **What a code wastes.** With `h i = rate^(-c i) / Z` this says `E[c] log rate = H(p) + D(p, h) - log Z`.
The chances have total `N`. -/
theorem redundancy (n : Nat) (N r z : Int) (p c lp : Nat → Int) (hN : isum n p = N) :
    r * isum n (fun i => p i * c i) =
      -isum n (fun i => p i * lp i) + isum n (fun i => p i * (lp i - (-(c i * r) - z))) - N * z := by
  have e : isum n (fun i => p i * (lp i - (-(c i * r) - z))) =
      isum n (fun i => p i * lp i) + (r * isum n (fun i => p i * c i) + z * isum n p) := by
    rw [← isum_mul, ← isum_mul, ← isum_add, ← isum_add]
    apply isum_congr; intro i _
    generalize p i = x; generalize c i = y; generalize lp i = w
    ring_int [x, y, w, r, z]
  rw [e, hN]
  generalize isum n (fun i => p i * lp i) = a; generalize r * isum n (fun i => p i * c i) = b
  ring_int [a, b, N, z]

/-- **The gap of equal use.** With `m` letters used equally and `Σ rate^(-c i) = 1`, the capacity `r`
times the mean cost exceeds `log m` by the distance from equal use to the best use. -/
theorem equal_use_gap (m : Nat) (r lm : Int) (c : Nat → Int) :
    isum m (fun i => -lm - -(c i * r)) = r * isum m c - m * lm := by
  induction m with
  | zero => show (0 : Int) = r * 0 - ((0 : Nat) : Int) * lm; rw [Int.mul_zero]; ring_int [lm]
  | succ m ih =>
    simp only [isum]; rw [ih, Int.natCast_add, Int.natCast_one]
    generalize isum m c = s; generalize c m = d
    lin_int [r, lm, s, d] [m] []

/-! ### Busy runs of a queue without a limit -/

/-- Busy runs of `L + 1` places that leave `h` waiting. A run that leaves `q` can go on to every
`h ≥ q - 1`, by `h + 1 - q` arrivals. -/
def runs : Nat → Nat → Nat
  | 0, _ => 1
  | L + 1, h => sum (h + 2) (runs L)

theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl
theorem bin_over : ∀ n k, bin n (n + k + 1) = 0
  | 0, _ => rfl
  | n + 1, k => by
    have e : n + 1 + k + 1 = (n + k + 1) + 1 := by rw [Nat.add_right_comm n 1 k]
    rw [e]; show bin n (n + k + 1) + bin n (n + k + 1 + 1) = 0
    rw [bin_over n k]; exact (Nat.zero_add _).trans (bin_over n (k + 1))
theorem bin_full : ∀ b, bin b b = 1
  | 0 => rfl
  | b + 1 => by
    show bin b b + bin b (b + 1) = 1
    rw [bin_full b]; exact congrArg (1 + ·) (bin_over b 0)
/-- The two halves of a row mirror each other. -/
theorem bin_sym : ∀ n a b, a + b = n → bin n a = bin n b
  | 0, a, b, h => by
    have ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
    rw [h1, h2]
  | n + 1, 0, b, h => by rw [show b = n + 1 by rw [← h, Nat.zero_add], bin_full, bin_zero]
  | n + 1, a + 1, 0, h => by rw [show a + 1 = n + 1 from h, bin_full, bin_zero]
  | n + 1, a + 1, b + 1, h => by
    have h1 : a + (b + 1) = n := by rw [Nat.add_right_comm] at h; exact Nat.succ.inj h
    have h2 : a + 1 + b = n := Nat.succ.inj h
    show bin n a + bin n (a + 1) = bin n b + bin n (b + 1)
    rw [bin_sym n (a + 1) b h2, bin_sym n a (b + 1) h1, Nat.add_comm]

/-- **The count in closed form:** `C(2L+h+1, L) - C(2L+h+1, L-1)` for runs of `L + 1` places. -/
theorem runs_closed (L : Nat) : ∀ h, runs (L + 1) h + bin (2 * L + h + 3) L = bin (2 * L + h + 3) (L + 1) := by
  induction L with
  | zero =>
    intro h
    show sum (h + 2) (fun _ => 1) + bin (2 * 0 + h + 3) 0 = _
    rw [sum_const, bin_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
    have : ∀ n, bin n 1 = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => show bin n 0 + bin n 1 = n + 1; rw [ih, bin_zero, Nat.add_comm]
    rw [this]
  | succ L ih =>
    intro h
    induction h with
    | zero =>
      have a := ih 0
      have b := ih 1
      have e : runs (L + 2) 0 = runs (L + 1) 0 + runs (L + 1) 1 := by
        show 0 + runs (L + 1) 0 + runs (L + 1) 1 = _; rw [Nat.zero_add]
      rw [e, show 2 * (L + 1) + 0 + 3 = (2 * L + 3) + 1 + 1 from rfl]
      show _ + (bin (2 * L + 3 + 1) L + bin (2 * L + 3 + 1) (L + 1)) = bin (2 * L + 3 + 1) (L + 1) + bin (2 * L + 3 + 1) (L + 2)
      have s : bin (2 * L + 3) (L + 2) = bin (2 * L + 3) (L + 1) :=
        bin_sym _ _ _ (by lin_int [] [L] [])
      have p1 : bin (2 * L + 3 + 1) (L + 2) = bin (2 * L + 3) (L + 1) + bin (2 * L + 3) (L + 2) := rfl
      have p2 : bin (2 * L + 3 + 1) (L + 1) = bin (2 * L + 3) L + bin (2 * L + 3) (L + 1) := rfl
      have a : runs (L + 1) 0 + bin (2 * L + 3) L = bin (2 * L + 3) (L + 1) := a
      have b : runs (L + 1) 1 + bin (2 * L + 3 + 1) L = bin (2 * L + 3 + 1) (L + 1) := b
      rw [p1, s]
      rw [p2] at b ⊢
      generalize bin (2 * L + 3) L = x at *; generalize bin (2 * L + 3) (L + 1) = y at *
      generalize bin (2 * L + 3 + 1) L = z at *
      generalize runs (L + 1) 0 = r0 at *; generalize runs (L + 1) 1 = r1 at *
      lin_int [] [x, y, z, r0, r1] [a, b]
    | succ h ih2 =>
      have a := ih2
      have b := ih (h + 2)
      have e : runs (L + 2) (h + 1) = runs (L + 2) h + runs (L + 1) (h + 2) := rfl
      rw [e]
      rw [show 2 * (L + 1) + (h + 1) + 3 = (2 * L + h + 5) + 1 by lin_int [] [L, h] []]
      rw [show 2 * (L + 1) + h + 3 = 2 * L + h + 5 by lin_int [] [L, h] []] at a
      rw [show 2 * L + (h + 2) + 3 = 2 * L + h + 5 by lin_int [] [L, h] []] at b
      show _ + (bin (2 * L + h + 5) L + bin (2 * L + h + 5) (L + 1)) = bin (2 * L + h + 5) (L + 1) + bin (2 * L + h + 5) (L + 2)
      generalize bin (2 * L + h + 5) L = x at *; generalize bin (2 * L + h + 5) (L + 1) = y at *
      generalize bin (2 * L + h + 5) (L + 2) = z at *
      generalize runs (L + 2) h = r0 at *; generalize runs (L + 1) (h + 2) = r1 at *
      lin_int [] [x, y, z, r0, r1] [a, b]

end Eim1.CodeTrees
