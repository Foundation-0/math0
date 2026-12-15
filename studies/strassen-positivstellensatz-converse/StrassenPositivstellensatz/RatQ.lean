/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

Exact unreduced rational arithmetic (`RatQ`, `num / den` with `den > 0`), finite-sum
calculus, exact inner products, denominator clearing, and finite list extrema using
only the Lean 4 core library (`Init`; no Mathlib).

Every case split is on a decidable proposition (`0` `Classical.choice`).
-/
module

@[expose] public section

namespace StrassenPositivstellensatz

/-- Exact unreduced rational number `num / den` with positive natural denominator. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

def denInt (a : RatQ) : Int := (a.den : Int)

theorem denInt_pos (a : RatQ) : 0 < (a.den : Int) := by
  have := a.den_pos; omega

theorem denInt_nonneg (a : RatQ) : 0 ≤ (a.den : Int) := by
  have := a.den_pos; omega

theorem denInt_ne_zero (a : RatQ) : (a.den : Int) ≠ 0 := by
  have := a.den_pos; omega

def zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩
def one : RatQ := ⟨1, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (b : RatQ) : RatQ :=
  if hpos : 0 < b.num then
    ⟨(b.den : Int), b.num.natAbs, Int.natAbs_pos.mpr (Int.ne_of_gt hpos)⟩
  else if hneg : b.num < 0 then
    ⟨-(b.den : Int), b.num.natAbs, Int.natAbs_pos.mpr (Int.ne_of_lt hneg)⟩
  else
    zero

def div (a b : RatQ) : RatQ := mul a (inv b)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow a n) a

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : RatQ) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : RatQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : RatQ) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

/-! ### Helper Int lemmas -/

private theorem int_mul_cancel_right {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y :=
  Int.eq_of_mul_eq_mul_right hz h

private theorem int_le_of_mul_le_mul_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) :
    x ≤ y := by
  have h1 : 0 ≤ (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have h2 : 0 ≤ y - x := Int.nonneg_of_mul_nonneg_left h1 hz
  omega

private theorem int_lt_of_mul_lt_mul_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) :
    x < y := by
  have hle : x ≤ y := int_le_of_mul_le_mul_right hz (Int.le_of_lt h)
  have hne : x ≠ y := by
    intro heq
    subst heq
    exact Int.lt_irrefl _ h
  omega

private theorem int_mul_le_mul_right {x y z : Int} (hz : 0 ≤ z) (h : x ≤ y) :
    x * z ≤ y * z := by
  have h1 : 0 ≤ (y - x) * z := Int.mul_nonneg (by omega) hz
  rw [Int.sub_mul] at h1
  omega

private theorem int_mul_lt_mul_right {x y z : Int} (hz : 0 < z) (h : x < y) :
    x * z < y * z := by
  have h1 : 0 < (y - x) * z := Int.mul_pos (by omega) hz
  rw [Int.sub_mul] at h1
  omega

/-! ### Equivalence & Order -/

theorem eqv_refl (a : RatQ) : eqv a a := rfl
theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm
theorem eqv_of_eq {a b : RatQ} (h : a = b) : eqv a b := by subst h; exact eqv_refl a

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  simp only [eqv] at hab hbc ⊢
  apply int_mul_cancel_right (denInt_ne_zero b)
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]

theorem le_refl (a : RatQ) : le a a := Int.le_refl _
theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := Int.le_of_eq h
theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := Int.le_of_lt h
theorem le_antisymm_eqv {a b : RatQ} (hab : le a b) (hba : le b a) : eqv a b :=
  Int.le_antisymm hab hba

theorem le_total (a b : RatQ) : le a b ∨ le b a :=
  if h : le a b then Or.inl h else Or.inr (by unfold le at h ⊢; omega)

theorem not_le_of_lt {a b : RatQ} (h : lt a b) : ¬ le b a := by
  simp only [lt, le] at *; omega

theorem lt_of_not_le {a b : RatQ} (h : ¬ le a b) : lt b a := by
  simp only [lt, le] at *; omega

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  simp only [le] at hab hbc ⊢
  apply int_le_of_mul_le_mul_right (denInt_pos b)
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤
      (b.num * (a.den : Int)) * (c.den : Int) :=
    int_mul_le_mul_right (denInt_nonneg c) hab
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤
      (c.num * (b.den : Int)) * (a.den : Int) :=
    int_mul_le_mul_right (denInt_nonneg a) hbc
  have e1 : a.num * (c.den : Int) * (b.den : Int) =
      (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) =
      (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) =
      c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.le_trans h1 (e2 ▸ h2)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  simp only [le] at hab
  simp only [lt] at hbc ⊢
  apply int_lt_of_mul_lt_mul_right (denInt_pos b)
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤
      (b.num * (a.den : Int)) * (c.den : Int) :=
    int_mul_le_mul_right (denInt_nonneg c) hab
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) <
      (c.num * (b.den : Int)) * (a.den : Int) :=
    int_mul_lt_mul_right (denInt_pos a) hbc
  have e1 : a.num * (c.den : Int) * (b.den : Int) =
      (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) =
      (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) =
      c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.lt_of_le_of_lt h1 (e2 ▸ h2)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  simp only [lt] at hab ⊢
  simp only [le] at hbc
  apply int_lt_of_mul_lt_mul_right (denInt_pos b)
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) <
      (b.num * (a.den : Int)) * (c.den : Int) :=
    int_mul_lt_mul_right (denInt_pos c) hab
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤
      (c.num * (b.den : Int)) * (a.den : Int) :=
    int_mul_le_mul_right (denInt_nonneg a) hbc
  have e1 : a.num * (c.den : Int) * (b.den : Int) =
      (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) =
      (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) =
      c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.lt_of_lt_of_le h1 (e2 ▸ h2)

theorem lt_trans {a b c : RatQ} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_of_eqv_left {a a' b : RatQ} (h : eqv a a') (hle : le a b) : le a' b :=
  le_trans (le_of_eqv (eqv_symm h)) hle

theorem le_of_eqv_right {a b b' : RatQ} (h : eqv b b') (hle : le a b) : le a b' :=
  le_trans hle (le_of_eqv h)

theorem lt_of_eqv_left {a a' b : RatQ} (h : eqv a a') (hlt : lt a b) : lt a' b :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm h)) hlt

theorem lt_of_eqv_right {a b b' : RatQ} (h : eqv b b') (hlt : lt a b) : lt a b' :=
  lt_of_lt_of_le hlt (le_of_eqv h)

theorem nonneg_iff_num_nonneg (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  simp only [le, zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem pos_iff_num_pos (a : RatQ) : lt zero a ↔ 0 < a.num := by
  simp only [lt, zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem neg_iff_num_neg (a : RatQ) : lt a zero ↔ a.num < 0 := by
  simp only [lt, zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem eqv_zero_iff_num_zero (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  simp only [eqv, zero, Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem ne_zero_of_pos {a : RatQ} (h : lt zero a) : ¬ eqv a zero := by
  rw [eqv_zero_iff_num_zero]
  exact Int.ne_of_gt ((pos_iff_num_pos a).mp h)

theorem neg_pos_of_lt_zero {a : RatQ} (h : lt a zero) : lt zero (neg a) := by
  have ha : a.num < 0 := (neg_iff_num_neg a).mp h
  rw [pos_iff_num_pos]
  change 0 < -a.num
  omega

/-! ### Ring / arithmetic laws (all `RatQ.eqv`) -/

theorem add_comm (a b : RatQ) : eqv (add a b) (add b a) := by
  simp only [eqv, add, Int.natCast_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

theorem add_assoc (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  simp only [eqv, add, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm]
  omega

theorem zero_add (a : RatQ) : eqv (add zero a) a := by
  simp only [eqv, add, zero, Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one, Nat.one_mul]

theorem add_zero (a : RatQ) : eqv (add a zero) a :=
  eqv_trans (add_comm a zero) (zero_add a)

theorem add_neg_cancel (a : RatQ) : eqv (add a (neg a)) zero := by
  simp only [eqv, add, neg, zero, Int.neg_mul, Int.natCast_one, Int.mul_one, Int.zero_mul]
  omega

theorem neg_neg (a : RatQ) : eqv (neg (neg a)) a := by
  simp only [eqv, neg, Int.neg_neg]

theorem sub_self (a : RatQ) : eqv (sub a a) zero := add_neg_cancel a

theorem mul_comm (a b : RatQ) : eqv (mul a b) (mul b a) := by
  simp only [eqv, mul, Int.natCast_mul, Int.mul_comm]

theorem mul_assoc (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  simp only [eqv, mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem one_mul (a : RatQ) : eqv (mul one a) a := by
  simp only [eqv, mul, one, Int.one_mul, Nat.one_mul]

theorem mul_one (a : RatQ) : eqv (mul a one) a :=
  eqv_trans (mul_comm a one) (one_mul a)

theorem zero_mul (a : RatQ) : eqv (mul zero a) zero := by
  simp only [eqv, mul, zero, Int.zero_mul]

theorem mul_zero (a : RatQ) : eqv (mul a zero) zero :=
  eqv_trans (mul_comm a zero) (zero_mul a)

theorem mul_add (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  simp only [eqv, mul, add, Int.natCast_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm]

theorem add_mul (a b c : RatQ) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  simp only [eqv, mul, add, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm]

theorem neg_mul (a b : RatQ) : eqv (mul (neg a) b) (neg (mul a b)) := by
  simp only [eqv, mul, neg, Int.neg_mul]

theorem mul_neg (a b : RatQ) : eqv (mul a (neg b)) (neg (mul a b)) := by
  simp only [eqv, mul, neg, Int.mul_neg]

theorem mul_sub (a b c : RatQ) : eqv (mul a (sub b c)) (sub (mul a b) (mul a c)) := by
  simp only [eqv, mul, sub, add, neg, Int.natCast_mul, Int.mul_add,
    Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem sub_mul (a b c : RatQ) : eqv (mul (sub a b) c) (sub (mul a c) (mul b c)) := by
  simp only [eqv, mul, sub, add, neg, Int.natCast_mul, Int.mul_add,
    Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem add_congr {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  simp only [eqv] at ha hb
  simp only [eqv, add, Int.natCast_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
      a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc
      a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
      b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc
      b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h1, h2]

theorem neg_congr {a a' : RatQ} (ha : eqv a a') : eqv (neg a) (neg a') := by
  simp only [eqv] at ha
  simp only [eqv, neg, Int.neg_mul, ha]

theorem sub_congr {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (sub a b) (sub a' b') :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  simp only [eqv] at ha hb
  simp only [eqv, mul, Int.natCast_mul]
  calc
    a.num * b.num * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem pow_congr {a a' : RatQ} (ha : eqv a a') : ∀ n : Nat, eqv (pow a n) (pow a' n)
  | 0 => eqv_refl one
  | n + 1 => mul_congr (pow_congr ha n) ha

theorem neg_add (a b : RatQ) : eqv (neg (add a b)) (add (neg a) (neg b)) := by
  simp only [eqv, neg, add, Int.neg_add, Int.neg_mul]

theorem add_sub_cancel (a b : RatQ) : eqv (sub (add a b) b) a :=
  eqv_trans (add_assoc a b (neg b))
    (eqv_trans (add_congr (eqv_refl a) (add_neg_cancel b)) (add_zero a))

theorem sub_add_cancel (a b : RatQ) : eqv (add (sub a b) b) a :=
  eqv_trans (add_assoc a (neg b) b)
    (eqv_trans (add_congr (eqv_refl a) (eqv_trans (add_comm (neg b) b) (add_neg_cancel b)))
      (add_zero a))

theorem sub_eq_zero_iff (a b : RatQ) : eqv (sub a b) zero ↔ eqv a b := by
  simp only [eqv, sub, add, neg, zero, Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  constructor <;> (intro h; omega)

theorem ofNat_add (m n : Nat) : eqv (ofNat (m + n)) (add (ofNat m) (ofNat n)) := by
  simp only [eqv, ofNat, add, Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_add]

theorem ofNat_mul (m n : Nat) : eqv (ofNat (m * n)) (mul (ofNat m) (ofNat n)) := by
  simp only [eqv, ofNat, mul, Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_mul]

theorem ofInt_add (a b : Int) : eqv (ofInt (a + b)) (add (ofInt a) (ofInt b)) := by
  simp only [eqv, ofInt, add, Int.natCast_one, Int.mul_one, Nat.mul_one]

theorem ofInt_sub (a b : Int) : eqv (ofInt (a - b)) (sub (ofInt a) (ofInt b)) := by
  simp only [eqv, ofInt, sub, add, neg, Int.natCast_one, Int.mul_one, Nat.mul_one]
  omega

theorem ofInt_mul (a b : Int) : eqv (ofInt (a * b)) (mul (ofInt a) (ofInt b)) := by
  simp only [eqv, ofInt, mul, Int.natCast_one, Int.mul_one, Nat.mul_one]

theorem ofNat_le_ofNat (m n : Nat) : le (ofNat m) (ofNat n) ↔ m ≤ n := by
  simp only [le, ofNat, Int.natCast_one, Int.mul_one]
  exact Int.ofNat_le

theorem ofNat_lt_ofNat (m n : Nat) : lt (ofNat m) (ofNat n) ↔ m < n := by
  simp only [lt, ofNat, Int.natCast_one, Int.mul_one]
  exact Int.ofNat_lt

/-! ### Division & inversion -/

theorem mul_inv_cancel {b : RatQ} (hb : ¬ eqv b zero) : eqv (mul b (inv b)) one := by
  have hne : b.num ≠ 0 := by
    intro h0; exact hb ((eqv_zero_iff_num_zero b).mpr h0)
  unfold inv
  split
  · rename_i hpos
    simp only [eqv, mul, one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have hnat : (b.num.natAbs : Int) = b.num := by omega
    rw [hnat, Int.mul_comm]
  · split
    · rename_i _ hneg
      simp only [eqv, mul, one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul, Int.mul_neg]
      have hnat : (b.num.natAbs : Int) = -b.num := by omega
      rw [hnat, Int.mul_neg, Int.mul_comm]
    · rename_i h1 h2; omega

theorem inv_mul_cancel {b : RatQ} (hb : ¬ eqv b zero) : eqv (mul (inv b) b) one :=
  eqv_trans (mul_comm (inv b) b) (mul_inv_cancel hb)

theorem div_mul_cancel {a b : RatQ} (hb : ¬ eqv b zero) : eqv (mul (div a b) b) a := by
  unfold div
  exact eqv_trans (mul_assoc a (inv b) b)
    (eqv_trans (mul_congr (eqv_refl a) (inv_mul_cancel hb)) (mul_one a))

theorem mul_div_cancel {a b : RatQ} (hb : ¬ eqv b zero) : eqv (div (mul a b) b) a := by
  unfold div
  exact eqv_trans (mul_assoc a b (inv b))
    (eqv_trans (mul_congr (eqv_refl a) (mul_inv_cancel hb)) (mul_one a))

theorem inv_pos_of_pos {b : RatQ} (hb : lt zero b) : lt zero (inv b) := by
  have hpos : 0 < b.num := (pos_iff_num_pos b).mp hb
  unfold inv
  split
  · exact (pos_iff_num_pos _).mpr (denInt_pos b)
  · contradiction

theorem inv_congr {a b : RatQ} (h : eqv a b) : eqv (inv a) (inv b) := by
  if ha : eqv a zero then
    have hb : eqv b zero := eqv_trans (eqv_symm h) ha
    have ha0 : a.num = 0 := (eqv_zero_iff_num_zero a).mp ha
    have hb0 : b.num = 0 := (eqv_zero_iff_num_zero b).mp hb
    unfold inv
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · exact eqv_refl zero
  else
    have hb : ¬ eqv b zero := fun hb0 => ha (eqv_trans h hb0)
    have h1 : eqv (mul (inv a) one) (mul (inv a) (mul b (inv b))) :=
      mul_congr (eqv_refl (inv a)) (eqv_symm (mul_inv_cancel hb))
    have h2 : eqv (mul (inv a) (mul b (inv b))) (mul (mul (inv a) a) (inv b)) :=
      eqv_trans (eqv_symm (mul_assoc (inv a) b (inv b)))
        (mul_congr (mul_congr (eqv_refl (inv a)) (eqv_symm h)) (eqv_refl (inv b)))
    have h3 : eqv (mul (mul (inv a) a) (inv b)) (inv b) :=
      eqv_trans (mul_congr (inv_mul_cancel ha) (eqv_refl (inv b))) (one_mul (inv b))
    exact eqv_trans (eqv_symm (mul_one (inv a))) (eqv_trans h1 (eqv_trans h2 h3))

theorem div_congr {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (div a b) (div a' b') :=
  mul_congr ha (inv_congr hb)

theorem div_add_div_same (a b c : RatQ) : eqv (add (div a c) (div b c)) (div (add a b) c) :=
  eqv_symm (add_mul a b (inv c))

/-! ### Ordered field & algebraic classification lemmas -/

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  simp only [le] at hab hcd
  simp only [le, add, Int.natCast_mul, Int.add_mul]
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    int_mul_le_mul_right (Int.mul_nonneg (denInt_nonneg c) (denInt_nonneg d)) hab
  have h2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    int_mul_le_mul_right (Int.mul_nonneg (denInt_nonneg a) (denInt_nonneg b)) hcd
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
      (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3, e4]
  exact Int.add_le_add h1 h2

theorem add_le_add_left {a b : RatQ} (c : RatQ) (h : le a b) : le (add c a) (add c b) :=
  add_le_add (le_refl c) h

theorem add_le_add_right {a b : RatQ} (c : RatQ) (h : le a b) : le (add a c) (add b c) :=
  add_le_add h (le_refl c)

theorem le_of_add_le_add_right {a b c : RatQ} (h : le (add a c) (add b c)) : le a b := by
  have h1 := add_le_add_right (neg c) h
  have ha : eqv (add (add a c) (neg c)) a := add_sub_cancel a c
  have hb : eqv (add (add b c) (neg c)) b := add_sub_cancel b c
  exact le_of_eqv_right hb (le_of_eqv_left ha h1)

theorem sub_nonneg_iff_le (a b : RatQ) : le zero (sub b a) ↔ le a b := by
  simp only [le, zero, sub, add, neg, Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  constructor <;> (intro h; omega)

theorem sub_pos_iff_lt (a b : RatQ) : lt zero (sub b a) ↔ lt a b := by
  simp only [lt, zero, sub, add, neg, Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  constructor <;> (intro h; omega)

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [nonneg_iff_num_nonneg] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [pos_iff_num_pos] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem sq_nonneg (a : RatQ) : le zero (mul a a) := by
  rw [nonneg_iff_num_nonneg]
  change 0 ≤ a.num * a.num
  if h : 0 ≤ a.num then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -a.num := by omega
    have hsq : a.num * a.num = (-a.num) * (-a.num) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hsq]
    exact Int.mul_nonneg hn hn

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul a c) (mul b c) := by
  have hcn : 0 ≤ c.num := (nonneg_iff_num_nonneg c).mp hc
  simp only [le] at hab
  simp only [le, mul, Int.natCast_mul]
  have h1 := int_mul_le_mul_right (Int.mul_nonneg hcn (denInt_nonneg c)) hab
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [e1, e2]
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) :=
  le_of_eqv_right (mul_comm b c)
    (le_of_eqv_left (mul_comm a c) (mul_le_mul_of_nonneg_right hc hab))

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul a c) (mul b c) := by
  have hcn : 0 < c.num := (pos_iff_num_pos c).mp hc
  simp only [lt] at hab
  simp only [lt, mul, Int.natCast_mul]
  have h1 := int_mul_lt_mul_right (Int.mul_pos hcn (denInt_pos c)) hab
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [e1, e2]
  exact h1

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hc : lt zero c) (hab : lt a b) :
    lt (mul c a) (mul c b) :=
  lt_of_eqv_right (mul_comm b c)
    (lt_of_eqv_left (mul_comm a c) (mul_lt_mul_of_pos_right hc hab))

theorem le_of_mul_le_mul_right {a b c : RatQ} (hc : lt zero c) (h : le (mul a c) (mul b c)) :
    le a b := by
  have hne := ne_zero_of_pos hc
  have hinv : le zero (inv c) := le_of_lt (inv_pos_of_pos hc)
  have h1 := mul_le_mul_of_nonneg_right hinv h
  exact le_of_eqv_right (mul_div_cancel hne) (le_of_eqv_left (mul_div_cancel hne) h1)

theorem le_of_mul_le_mul_left {a b c : RatQ} (hc : lt zero c) (h : le (mul c a) (mul c b)) :
    le a b := by
  apply le_of_mul_le_mul_right hc
  exact le_of_eqv_right (mul_comm c b) (le_of_eqv_left (mul_comm c a) h)

theorem div_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (div a b) := by
  if hpos : 0 < b.num then
    exact mul_nonneg ha (le_of_lt (inv_pos_of_pos ((pos_iff_num_pos b).mpr hpos)))
  else
    have hbn : 0 ≤ b.num := (nonneg_iff_num_nonneg b).mp hb
    have hb0 : b.num = 0 := by omega
    unfold div inv
    split
    · omega
    · split
      · omega
      · exact le_of_eqv (eqv_symm (mul_zero a))

theorem le_div_iff_of_pos {a b c : RatQ} (hc : lt zero c) :
    le a (div b c) ↔ le (mul a c) b := by
  have hne := ne_zero_of_pos hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hc) h
    exact le_of_eqv_right (div_mul_cancel hne) h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos_of_pos hc)) h
    exact le_of_eqv_left (mul_div_cancel hne) h1

theorem div_le_iff_of_pos {a b c : RatQ} (hc : lt zero c) :
    le (div a c) b ↔ le a (mul b c) := by
  have hne := ne_zero_of_pos hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hc) h
    exact le_of_eqv_left (div_mul_cancel hne) h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos_of_pos hc)) h
    exact le_of_eqv_right (mul_div_cancel hne) h1

theorem zero_le_one : le zero one := by decide
theorem zero_lt_one : lt zero one := by decide

/-- Any nonnegative rational whose square equals `1` must equal `1`. -/
theorem sq_eq_one_of_nonneg {a : RatQ} (ha : le zero a) (hsq : eqv (mul a a) one) : eqv a one := by
  have hann : 0 ≤ a.num := (nonneg_iff_num_nonneg a).mp ha
  have hdpos : 0 < (a.den : Int) := denInt_pos a
  simp only [eqv, mul, one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hsq ⊢
  if hlt : a.num < (a.den : Int) then
    have h1 : a.num * a.num ≤ a.num * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hann
    have h2 : a.num * (a.den : Int) < (a.den : Int) * (a.den : Int) :=
      int_mul_lt_mul_right hdpos hlt
    omega
  else if hgt : (a.den : Int) < a.num then
    have h1 : (a.den : Int) * (a.den : Int) < a.num * (a.den : Int) :=
      int_mul_lt_mul_right hdpos hgt
    have h2 : a.num * (a.den : Int) ≤ a.num * a.num :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hann
    omega
  else
    omega

/-- Any idempotent rational (`a * a = a`) equals `0` or `1`. -/
theorem idem_eq_zero_or_one {a : RatQ} (hidem : eqv (mul a a) a) : eqv a zero ∨ eqv a one := by
  if h0 : eqv a zero then
    exact Or.inl h0
  else
    right
    have hmul := mul_congr hidem (eqv_refl (inv a))
    have hlhs : eqv (mul (mul a a) (inv a)) a :=
      eqv_trans (mul_assoc a a (inv a))
        (eqv_trans (mul_congr (eqv_refl a) (mul_inv_cancel h0)) (mul_one a))
    have hrhs : eqv (mul a (inv a)) one := mul_inv_cancel h0
    exact eqv_trans (eqv_symm hlhs) (eqv_trans hmul hrhs)

/-- Zero-product property in `RatQ`: `a * b = 0` implies `a = 0 ∨ b = 0`. -/
theorem mul_eq_zero_iff {a b : RatQ} (h : eqv (mul a b) zero) : eqv a zero ∨ eqv b zero := by
  if ha : eqv a zero then
    exact Or.inl ha
  else
    right
    have h1 := mul_congr (eqv_refl (inv a)) h
    have hlhs : eqv (mul (inv a) (mul a b)) b :=
      eqv_trans (eqv_symm (mul_assoc (inv a) a b))
        (eqv_trans (mul_congr (inv_mul_cancel ha) (eqv_refl b)) (one_mul b))
    exact eqv_trans (eqv_symm hlhs) (eqv_trans h1 (mul_zero (inv a)))

/-! ### Powers and Bernoulli Inequality -/

theorem pow_nonneg {a : RatQ} (ha : le zero a) : ∀ n : Nat, le zero (pow a n)
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : RatQ} (ha : lt zero a) : ∀ n : Nat, lt zero (pow a n)
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_mul_distrib (a b : RatQ) : ∀ n : Nat, eqv (pow (mul a b) n) (mul (pow a n) (pow b n))
  | 0 => eqv_symm (one_mul one)
  | n + 1 => by
    have ih := pow_mul_distrib a b n
    have h1 : eqv (mul (pow (mul a b) n) (mul a b)) (mul (mul (pow a n) (pow b n)) (mul a b)) :=
      mul_congr ih (eqv_refl (mul a b))
    have h2 : eqv (mul (mul (pow a n) (pow b n)) (mul a b))
        (mul (mul (pow a n) a) (mul (pow b n) b)) := by
      simp only [eqv, mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact eqv_trans h1 h2

theorem pow_le_pow_of_nonneg {a b : RatQ} (ha : le zero a) (hab : le a b) :
    ∀ n : Nat, le (pow a n) (pow b n)
  | 0 => le_refl one
  | n + 1 => by
    have ih := pow_le_pow_of_nonneg ha hab n
    have hb : le zero b := le_trans ha hab
    exact le_trans
      (mul_le_mul_of_nonneg_right ha ih)
      (mul_le_mul_of_nonneg_left (pow_nonneg hb n) hab)

theorem pow_lt_pow_of_nonneg {a b : RatQ} (ha : le zero a) (hab : lt a b) :
    ∀ n : Nat, 1 ≤ n → lt (pow a n) (pow b n)
  | 0, hn => absurd hn (by omega)
  | 1, _ =>
    lt_of_eqv_right (eqv_symm (one_mul b)) (lt_of_eqv_left (eqv_symm (one_mul a)) hab)
  | n + 2, _ => by
    have ih := pow_lt_pow_of_nonneg ha hab (n + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have hb_pos : lt zero b := lt_of_le_of_lt ha hab
    have hstep1 : le (mul (pow a (n + 1)) a) (mul (pow a (n + 1)) b) :=
      mul_le_mul_of_nonneg_left (pow_nonneg ha (n + 1)) (le_of_lt hab)
    have hstep2 : lt (mul (pow a (n + 1)) b) (mul (pow b (n + 1)) b) :=
      mul_lt_mul_of_pos_right hb_pos ih
    exact lt_of_le_of_lt hstep1 hstep2

theorem le_of_pow_le_pow_nonneg {a b : RatQ} (_ha : le zero a) (hb : le zero b)
    {n : Nat} (hn : 1 ≤ n) (hpow : le (pow a n) (pow b n)) : le a b := by
  if h : le a b then
    exact h
  else
    exact absurd hpow (not_le_of_lt (pow_lt_pow_of_nonneg hb (lt_of_not_le h) n hn))

theorem bernoulli_ineq {d : RatQ} (hd : le zero d) :
    ∀ n : Nat, le (add one (mul (ofNat n) d)) (pow (add one d) n)
  | 0 => by
    have h0 : eqv (add one (mul (ofNat 0) d)) one :=
      eqv_trans (add_congr (eqv_refl one) (zero_mul d)) (add_zero one)
    exact le_of_eqv h0
  | n + 1 => by
    have ih := bernoulli_ineq hd n
    have h1d : le zero (add one d) :=
      le_of_eqv_left (add_zero zero) (add_le_add zero_le_one hd)
    have step1 := mul_le_mul_of_nonneg_right h1d ih
    have hexp : eqv (mul (add one (mul (ofNat n) d)) (add one d))
        (add (add one (mul (ofNat (n + 1)) d)) (mul (ofNat n) (mul d d))) := by
      simp only [eqv, mul, add, ofNat, one, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.mul_add, Int.mul_one, Nat.one_mul,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    have hsq : le zero (mul (ofNat n) (mul d d)) :=
      mul_nonneg ((nonneg_iff_num_nonneg (ofNat n)).mpr (Int.natCast_nonneg n)) (sq_nonneg d)
    have hdrop : le (add one (mul (ofNat (n + 1)) d))
        (add (add one (mul (ofNat (n + 1)) d)) (mul (ofNat n) (mul d d))) :=
      le_of_eqv_left (add_zero _) (add_le_add_left _ hsq)
    exact le_trans hdrop (le_trans (le_of_eqv (eqv_symm hexp)) step1)

theorem archimedean_pow_gt {d B : RatQ} (hd : lt zero d) (hB : le zero B) :
    ∃ n : Nat, 1 ≤ n ∧ lt B (pow (add one d) n) := by
  have hd_pos : 0 < d.num := (pos_iff_num_pos d).mp hd
  have hB_nn : 0 ≤ B.num := (nonneg_iff_num_nonneg B).mp hB
  let n : Nat := d.den * B.num.natAbs + 1
  refine ⟨n, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  have hbern := bernoulli_ineq (le_of_lt hd) n
  have hlt : lt B (add one (mul (ofNat n) d)) := by
    simp only [lt, add, one, mul, ofNat, Int.one_mul, Int.mul_one, Nat.one_mul, Int.natCast_one]
    have hBn : (B.num.natAbs : Int) = B.num := by omega
    have hn_eq : (n : Int) = (d.den : Int) * B.num + 1 := by
      show ((d.den * B.num.natAbs + 1 : Nat) : Int) = (d.den : Int) * B.num + 1
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one, hBn]
    have hBd : (1 : Int) ≤ (B.den : Int) := by have := B.den_pos; omega
    have hdd : (1 : Int) ≤ (d.den : Int) := by have := d.den_pos; omega
    have hprod_nn : 0 ≤ (d.den : Int) * B.num := Int.mul_nonneg (denInt_nonneg d) hB_nn
    have hmul_ge : (d.den : Int) * B.num + 1 ≤ ((d.den : Int) * B.num + 1) * d.num := by
      have h1 := int_mul_le_mul_right (by omega : 0 ≤ (d.den : Int) * B.num + 1) (by omega : (1 : Int) ≤ d.num)
      rw [Int.one_mul] at h1
      rw [Int.mul_comm ((d.den : Int) * B.num + 1) d.num]
      exact h1
    have hinner : (d.den : Int) + (d.den : Int) * B.num + 1 ≤ (d.den : Int) + (n : Int) * d.num := by
      rw [hn_eq]; omega
    have hpos_in : 0 ≤ (d.den : Int) + (n : Int) * d.num := by omega
    have hRHS_ge : (d.den : Int) + (n : Int) * d.num ≤ ((d.den : Int) + (n : Int) * d.num) * (B.den : Int) := by
      have h1 := int_mul_le_mul_right hpos_in hBd
      rw [Int.one_mul] at h1
      rw [Int.mul_comm ((d.den : Int) + (n : Int) * d.num) (B.den : Int)]
      exact h1
    have hLHS_eq : B.num * (d.den : Int) = (d.den : Int) * B.num := Int.mul_comm _ _
    omega
  exact lt_of_lt_of_le hlt hbern

/-! ### Finite sums, inner products, and denominator clearing over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => zero
  | n + 1, f => add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

def dotFin (n : Nat) (a b : Fin n → RatQ) : RatQ :=
  sumFin n (fun i => mul (a i) (b i))

theorem sumFin_zero (f : Fin 0 → RatQ) : sumFin 0 f = zero := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → RatQ) :
    sumFin (n + 1) f = add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → RatQ},
    (∀ i, eqv (f i) (g i)) → eqv (sumFin n f) (sumFin n g)
  | 0, _, _, _ => eqv_refl zero
  | n + 1, _, _, h =>
    add_congr (sumFin_congr (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_zero_fn : ∀ {n : Nat} {f : Fin n → RatQ},
    (∀ i, eqv (f i) zero) → eqv (sumFin n f) zero
  | 0, _, _ => eqv_refl zero
  | n + 1, _, h =>
    eqv_trans (add_congr (sumFin_zero_fn (fun i => h i.castSucc)) (h (Fin.last n))) (add_zero zero)

theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → RatQ),
    eqv (sumFin n (fun i => add (f i) (g i))) (add (sumFin n f) (sumFin n g))
  | 0, _, _ => eqv_symm (add_zero zero)
  | n + 1, f, g => by
    have ih := sumFin_add (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)
    have h1 := add_congr ih (eqv_refl (add (f (Fin.last n)) (g (Fin.last n))))
    let A := sumFin n (fun i => f i.castSucc)
    let B := sumFin n (fun i => g i.castSucc)
    let C := f (Fin.last n)
    let D := g (Fin.last n)
    have h2 : eqv (add (add A B) (add C D)) (add (add A C) (add B D)) :=
      eqv_trans (add_assoc A B (add C D))
        (eqv_trans (add_congr (eqv_refl A)
          (eqv_trans (eqv_symm (add_assoc B C D))
            (eqv_trans (add_congr (add_comm B C) (eqv_refl D)) (add_assoc C B D))))
          (eqv_symm (add_assoc A C (add B D))))
    exact eqv_trans h1 h2

theorem sumFin_mul_left : ∀ {n : Nat} (c : RatQ) (f : Fin n → RatQ),
    eqv (sumFin n (fun i => mul c (f i))) (mul c (sumFin n f))
  | 0, c, _ => eqv_symm (mul_zero c)
  | n + 1, c, f =>
    eqv_trans
      (add_congr (sumFin_mul_left c (fun i => f i.castSucc)) (eqv_refl (mul c (f (Fin.last n)))))
      (eqv_symm (mul_add c _ _))

theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → RatQ) (c : RatQ),
    eqv (sumFin n (fun i => mul (f i) c)) (mul (sumFin n f) c)
  | 0, _, c => eqv_symm (zero_mul c)
  | n + 1, f, c =>
    eqv_trans
      (add_congr (sumFin_mul_right (fun i => f i.castSucc) c) (eqv_refl (mul (f (Fin.last n)) c)))
      (eqv_symm (add_mul _ _ c))

theorem sumFin_nonneg : ∀ {n : Nat} {f : Fin n → RatQ},
    (∀ i, le zero (f i)) → le zero (sumFin n f)
  | 0, _, _ => le_refl zero
  | n + 1, _, h =>
    le_of_eqv_left (add_zero zero)
      (add_le_add (sumFin_nonneg (fun i => h i.castSucc)) (h (Fin.last n)))

theorem sumFin_le_sumFin : ∀ {n : Nat} {f g : Fin n → RatQ},
    (∀ i, le (f i) (g i)) → le (sumFin n f) (sumFin n g)
  | 0, _, _, _ => le_refl zero
  | n + 1, _, _, h =>
    add_le_add (sumFin_le_sumFin (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_comm : ∀ {m n : Nat} (f : Fin m → Fin n → RatQ),
    eqv (sumFin m (fun i => sumFin n (fun j => f i j)))
        (sumFin n (fun j => sumFin m (fun i => f i j)))
  | 0, _, _ => eqv_symm (sumFin_zero_fn (fun _ => eqv_refl zero))
  | m + 1, n, f => by
    have ih := sumFin_comm (fun (i : Fin m) (j : Fin n) => f i.castSucc j)
    have h1 := add_congr ih (eqv_refl (sumFin n (fun j => f (Fin.last m) j)))
    exact eqv_trans h1 (eqv_symm (sumFin_add _ _))

theorem sumFin_ite_eq : ∀ {n : Nat} (k : Fin n) (f : Fin n → RatQ),
    eqv (sumFin n (fun j => if j = k then f j else zero)) (f k)
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
    cases k using Fin.lastCases with
    | last =>
      have h0 : eqv (sumFin n (fun j : Fin n =>
          if j.castSucc = Fin.last n then f j.castSucc else zero)) zero := by
        apply sumFin_zero_fn
        intro j
        have hne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j)
        simp only [hne, ite_false]
        exact eqv_refl zero
      simp only [sumFin_succ, ite_true]
      exact eqv_trans (add_congr h0 (eqv_refl (f (Fin.last n)))) (zero_add _)
    | cast k0 =>
      have hne : Fin.last n ≠ k0.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last k0)).symm
      have ih := sumFin_ite_eq k0 (fun j : Fin n => f j.castSucc)
      have hcongr : eqv (sumFin n (fun j : Fin n =>
          if j.castSucc = k0.castSucc then f j.castSucc else zero))
          (sumFin n (fun j : Fin n => if j = k0 then f j.castSucc else zero)) := by
        apply sumFin_congr
        intro j
        if hj : j = k0 then
          subst hj; simp only [ite_true]; exact eqv_refl _
        else
          have hjc : j.castSucc ≠ k0.castSucc := fun heq => hj (Fin.castSucc_inj.mp heq)
          simp only [hj, hjc, ite_false]
          exact eqv_refl zero
      simp only [sumFin_succ, hne, ite_false]
      exact eqv_trans (add_congr (eqv_trans hcongr ih) (eqv_refl zero)) (add_zero _)

/-- Product of all denominators of a finite rational vector. -/
def prodDen : (n : Nat) → (Fin n → RatQ) → Nat
  | 0, _ => 1
  | n + 1, f => prodDen n (fun i => f i.castSucc) * (f (Fin.last n)).den

theorem prodDen_pos : ∀ (n : Nat) (f : Fin n → RatQ), 0 < prodDen n f
  | 0, _ => Nat.zero_lt_one
  | n + 1, f => Nat.mul_pos (prodDen_pos n _) (f (Fin.last n)).den_pos

/-- Constructive `Fin (n + 1)` snoc avoiding `Fin.lastCases_castSucc` (which pulls in `Classical.choice`). -/
def finSnoc.{u} {n : Nat} {α : Sort u} (init : Fin n → α) (lastVal : α) (i : Fin (n + 1)) : α :=
  if h : i.val < n then init ⟨i.val, h⟩ else lastVal

theorem finSnoc_last.{u} {n : Nat} {α : Sort u} (init : Fin n → α) (lastVal : α) :
    finSnoc init lastVal (Fin.last n) = lastVal := by
  unfold finSnoc
  exact dite_eq_right (Nat.lt_irrefl n)

theorem finSnoc_castSucc.{u} {n : Nat} {α : Sort u} (init : Fin n → α) (lastVal : α) (j : Fin n) :
    finSnoc init lastVal j.castSucc = init j := by
  unfold finSnoc
  exact dite_eq_left j.isLt

/-- Exact integer cofactor `D / (f i).den` without division. -/
def cofactorDen : (n : Nat) → (Fin n → RatQ) → Fin n → Nat
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i =>
    finSnoc
      (fun j => cofactorDen n (fun k => f k.castSucc) j * (f (Fin.last n)).den)
      (prodDen n (fun j => f j.castSucc))
      i

theorem cofactorDen_mul_den : ∀ (n : Nat) (f : Fin n → RatQ) (i : Fin n),
    cofactorDen n f i * (f i).den = prodDen n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    cases i using Fin.lastCases with
    | last =>
      simp only [cofactorDen, finSnoc_last, prodDen]
    | cast j =>
      simp only [cofactorDen, finSnoc_castSucc, prodDen]
      have ih := cofactorDen_mul_den n (fun k => f k.castSucc) j
      calc
        cofactorDen n (fun k => f k.castSucc) j * (f (Fin.last n)).den * (f j.castSucc).den
            = (cofactorDen n (fun k => f k.castSucc) j * (f j.castSucc).den) * (f (Fin.last n)).den := by
              rw [Nat.mul_assoc, Nat.mul_comm (f (Fin.last n)).den, ← Nat.mul_assoc]
        _ = prodDen n (fun k => f k.castSucc) * (f (Fin.last n)).den := by rw [ih]

/-- Cleared natural multiplier `D * f i` for a nonnegative rational vector `f`. -/
def clearNat (n : Nat) (f : Fin n → RatQ) (i : Fin n) : Nat :=
  (f i).num.natAbs * cofactorDen n f i

theorem clearNat_eqv {n : Nat} (f : Fin n → RatQ) (hnn : ∀ i, le zero (f i)) (i : Fin n) :
    eqv (ofNat (clearNat n f i)) (mul (ofNat (prodDen n f)) (f i)) := by
  have hnum_nn : 0 ≤ (f i).num := (nonneg_iff_num_nonneg (f i)).mp (hnn i)
  have habs : ((f i).num.natAbs : Int) = (f i).num := by omega
  have hcof : ((cofactorDen n f i * (f i).den : Nat) : Int) = (prodDen n f : Int) :=
    congrArg Int.ofNat (cofactorDen_mul_den n f i)
  simp only [eqv, ofNat, mul, clearNat, Int.natCast_one, Int.mul_one, Nat.one_mul, Int.natCast_mul]
  rw [habs, Int.mul_assoc, ← Int.natCast_mul, hcof, Int.mul_comm]

/-! ### Constructive max/min over nonempty `List RatQ` (for Fourier-Motzkin lifting) -/

def maxOf (x : RatQ) : List RatQ → RatQ
  | [] => x
  | y :: ys => if le x y then maxOf y ys else maxOf x ys

def minOf (x : RatQ) : List RatQ → RatQ
  | [] => x
  | y :: ys => if le x y then minOf x ys else minOf y ys

theorem le_maxOf_head (x : RatQ) (xs : List RatQ) : le x (maxOf x xs) := by
  induction xs generalizing x with
  | nil => exact le_refl x
  | cons y ys ih =>
    unfold maxOf
    split
    · rename_i hxy
      exact le_trans hxy (ih y)
    · exact ih x

theorem le_maxOf_mem {x z : RatQ} {xs : List RatQ} (hz : z ∈ xs) : le z (maxOf x xs) := by
  induction xs generalizing x with
  | nil => cases hz
  | cons y ys ih =>
    unfold maxOf
    cases hz with
    | head =>
      split
      · exact le_maxOf_head z ys
      · rename_i hnot
        exact le_trans (le_of_lt (lt_of_not_le hnot)) (le_maxOf_head x ys)
    | tail _ hmem =>
      split
      · exact ih hmem
      · exact ih hmem

theorem maxOf_le {x u : RatQ} {xs : List RatQ}
    (hx : le x u) (hxs : ∀ z ∈ xs, le z u) : le (maxOf x xs) u := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    unfold maxOf
    split
    · exact ih (hxs y (List.Mem.head ys)) (fun z hz => hxs z (List.Mem.tail y hz))
    · exact ih hx (fun z hz => hxs z (List.Mem.tail y hz))

theorem minOf_le_head (x : RatQ) (xs : List RatQ) : le (minOf x xs) x := by
  induction xs generalizing x with
  | nil => exact le_refl x
  | cons y ys ih =>
    unfold minOf
    split
    · exact ih x
    · rename_i hnot
      exact le_trans (ih y) (le_of_lt (lt_of_not_le hnot))

theorem minOf_le_mem {x z : RatQ} {xs : List RatQ} (hz : z ∈ xs) : le (minOf x xs) z := by
  induction xs generalizing x with
  | nil => cases hz
  | cons y ys ih =>
    unfold minOf
    cases hz with
    | head =>
      split
      · rename_i hxy
        exact le_trans (minOf_le_head x ys) hxy
      · exact minOf_le_head z ys
    | tail _ hmem =>
      split
      · exact ih hmem
      · exact ih hmem

end RatQ

end StrassenPositivstellensatz

end
