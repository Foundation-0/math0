/-!
# Zero-Axiom Constructive Integer Ring, Order, Mod-2 & Linear Normalizer (Literal `[]` Axioms)

SPDX-License-Identifier: MIT

Pure-`Init` Lean 4.36.0 lemmas for `Int` addition, negation, subtraction, multiplication,
order, mod-2 parity, and certified linear-combination normalization proven constructively
from `Nat` induction so every theorem reports literal `[]` ("does not depend on any axioms"
— zero `propext`, zero `Quot.sound`, zero `Classical.choice`).
-/

namespace ZeroAxiomInt

/-! ## 1. Zero-Axiom `Nat` Arithmetic Helpers -/

theorem nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_succ (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := rfl

theorem nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (nat_zero_add a).symm
  | succ k ih =>
    exact Eq.trans (congrArg Nat.succ ih) (nat_succ_add k a).symm

theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem nat_succ_mul (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = (a * k + a) + Nat.succ k
    rw [ih]
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    apply congrArg Nat.succ
    rw [nat_add_assoc, nat_add_comm k a, ← nat_add_assoc]

theorem nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact (nat_zero_mul a).symm
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    rw [ih, nat_succ_mul]

theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * (b + k) + a = a * b + (a * k + a)
    rw [ih, nat_add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm, nat_mul_add, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, nat_mul_add]

theorem nat_mul_one (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  exact nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_mul_comm, nat_mul_one]

theorem nat_zero_sub (n : Nat) : 0 - n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (0 - k) = 0
    rw [ih]
    rfl

theorem nat_succ_sub_succ (a b : Nat) : Nat.succ a - Nat.succ b = a - b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (Nat.succ a - Nat.succ k) = Nat.pred (a - k)
    rw [ih]

/-! ## 2. Zero-Axiom Grothendieck Normal Form for `Int` via `Int.subNatNat` -/

theorem subNatNat_eq_ofNat (a : Nat) : Int.subNatNat a 0 = Int.ofNat a := by
  unfold Int.subNatNat
  rw [nat_zero_sub]
  rfl

theorem subNatNat_zero_succ (b : Nat) : Int.subNatNat 0 (Nat.succ b) = Int.negSucc b := by
  unfold Int.subNatNat
  rfl

theorem subNatNat_succ_succ (a b : Nat) : Int.subNatNat (Nat.succ a) (Nat.succ b) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [nat_succ_sub_succ b a]
  cases (b - a) with
  | zero => exact congrArg Int.ofNat (nat_succ_sub_succ a b)
  | succ k => rfl

theorem subNatNat_add_cancel_right (a b k : Nat) :
    Int.subNatNat (a + k) (b + k) = Int.subNatNat a b := by
  induction k with
  | zero => rfl
  | succ m ih =>
    exact Eq.trans (subNatNat_succ_succ (a + m) (b + m)) ih

theorem subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  have h := subNatNat_add_cancel_right 0 0 a
  rw [nat_zero_add] at h
  exact h

theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  calc
    Int.subNatNat a b = Int.subNatNat (a + d) (b + d) := (subNatNat_add_cancel_right a b d).symm
    _ = Int.subNatNat (c + b) (d + b) := by rw [h, nat_add_comm b d]
    _ = Int.subNatNat c d := subNatNat_add_cancel_right c d b

private theorem add_ofNat_subNatNat (m c d : Nat) :
    Int.ofNat m + Int.subNatNat c d = Int.subNatNat (m + c) d := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero =>
      rw [subNatNat_eq_ofNat]
      exact (subNatNat_eq_ofNat (m + 0)).symm
    | succ d' =>
      rw [subNatNat_zero_succ]
      rfl
  | succ c' ih =>
    cases d with
    | zero =>
      rw [subNatNat_eq_ofNat]
      exact (subNatNat_eq_ofNat (m + Nat.succ c')).symm
    | succ d' =>
      rw [subNatNat_succ_succ]
      have hs : Int.subNatNat (m + Nat.succ c') (Nat.succ d') = Int.subNatNat (m + c') d' := by
        exact subNatNat_succ_succ (m + c') d'
      rw [hs]
      exact ih d'

private theorem add_negSucc_subNatNat (m c d : Nat) :
    Int.negSucc m + Int.subNatNat c d = Int.subNatNat c (Nat.succ m + d) := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero =>
      rw [subNatNat_eq_ofNat]
      change Int.negSucc m = Int.subNatNat 0 (Nat.succ m)
      exact (subNatNat_zero_succ m).symm
    | succ d' =>
      rw [subNatNat_zero_succ]
      change Int.negSucc (m + d' + 1) = Int.subNatNat 0 (Nat.succ m + Nat.succ d')
      have heq : Nat.succ m + Nat.succ d' = Nat.succ (m + d' + 1) := by
        rw [nat_succ_add, nat_add_succ]
      rw [heq, subNatNat_zero_succ]
  | succ c' ih =>
    cases d with
    | zero =>
      rw [subNatNat_eq_ofNat]
      rfl
    | succ d' =>
      rw [subNatNat_succ_succ]
      have hs : Int.subNatNat (Nat.succ c') (Nat.succ m + Nat.succ d') = Int.subNatNat c' (Nat.succ m + d') := by
        rw [nat_add_succ, subNatNat_succ_succ]
      rw [hs]
      exact ih d'

theorem subNatNat_add_subNatNat (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [subNatNat_eq_ofNat, nat_zero_add, nat_zero_add]
      have h := add_ofNat_subNatNat 0 c d
      rw [nat_zero_add] at h
      exact h
    | succ b' =>
      rw [subNatNat_zero_succ, nat_zero_add]
      exact add_negSucc_subNatNat b' c d
  | succ a' iha =>
    cases b with
    | zero =>
      rw [subNatNat_eq_ofNat, nat_zero_add]
      exact add_ofNat_subNatNat (Nat.succ a') c d
    | succ b' =>
      rw [subNatNat_succ_succ]
      have hs : Int.subNatNat (Nat.succ a' + c) (Nat.succ b' + d) = Int.subNatNat (a' + c) (b' + d) := by
        rw [nat_succ_add, nat_succ_add, subNatNat_succ_succ]
      rw [hs]
      exact iha b'

theorem neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      rw [subNatNat_zero_succ, subNatNat_eq_ofNat]
      rfl
  | succ a' iha =>
    cases b with
    | zero =>
      rw [subNatNat_eq_ofNat, subNatNat_zero_succ]
      rfl
    | succ b' =>
      rw [subNatNat_succ_succ, subNatNat_succ_succ]
      exact iha b'

private theorem mul_ofNat_subNatNat (m c d : Nat) :
    Int.ofNat m * Int.subNatNat c d = Int.subNatNat (m * c) (m * d) := by
  cases m with
  | zero =>
    rw [nat_zero_mul, nat_zero_mul]
    cases Int.subNatNat c d with
    | ofNat k =>
      change Int.ofNat (0 * k) = Int.subNatNat 0 0
      rw [nat_zero_mul]
      rfl
    | negSucc k =>
      change Int.negOfNat (0 * (k + 1)) = Int.subNatNat 0 0
      rw [nat_zero_mul]
      rfl
  | succ m' =>
    induction c generalizing d with
    | zero =>
      cases d with
      | zero => rfl
      | succ d' =>
        rw [subNatNat_zero_succ, nat_mul_zero]
        change Int.negOfNat (Nat.succ m' * Nat.succ d') = Int.subNatNat 0 (Nat.succ m' * Nat.succ d')
        have hpos : Nat.succ m' * Nat.succ d' = Nat.succ (Nat.succ m' * d' + m') := rfl
        rw [hpos, subNatNat_zero_succ]
        rfl
    | succ c' ih =>
      cases d with
      | zero =>
        rw [subNatNat_eq_ofNat, nat_mul_zero]
        exact (subNatNat_eq_ofNat _).symm
      | succ d' =>
        rw [subNatNat_succ_succ]
        have hs : Int.subNatNat (Nat.succ m' * Nat.succ c') (Nat.succ m' * Nat.succ d')
                = Int.subNatNat (Nat.succ m' * c') (Nat.succ m' * d') := by
          change Int.subNatNat (Nat.succ m' * c' + Nat.succ m') (Nat.succ m' * d' + Nat.succ m') = _
          exact subNatNat_add_cancel_right _ _ _
        rw [hs]
        exact ih d'

private theorem mul_negSucc_subNatNat (m c d : Nat) :
    Int.negSucc m * Int.subNatNat c d = Int.subNatNat (Nat.succ m * d) (Nat.succ m * c) := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d' =>
      rw [subNatNat_zero_succ, nat_mul_zero]
      exact (subNatNat_eq_ofNat _).symm
  | succ c' ih =>
    cases d with
    | zero =>
      rw [subNatNat_eq_ofNat, nat_mul_zero]
      change Int.negOfNat (Nat.succ m * Nat.succ c') = Int.subNatNat 0 (Nat.succ m * Nat.succ c')
      have hpos : Nat.succ m * Nat.succ c' = Nat.succ (Nat.succ m * c' + m) := rfl
      rw [hpos, subNatNat_zero_succ]
      rfl
    | succ d' =>
      rw [subNatNat_succ_succ]
      have hs : Int.subNatNat (Nat.succ m * Nat.succ d') (Nat.succ m * Nat.succ c')
              = Int.subNatNat (Nat.succ m * d') (Nat.succ m * c') := by
        change Int.subNatNat (Nat.succ m * d' + Nat.succ m) (Nat.succ m * c' + Nat.succ m) = _
        exact subNatNat_add_cancel_right _ _ _
      rw [hs]
      exact ih d'

theorem subNatNat_mul_subNatNat (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      rw [subNatNat_eq_ofNat, nat_zero_mul, nat_zero_mul]
      have h := mul_ofNat_subNatNat 0 c d
      rw [nat_zero_mul, nat_zero_mul] at h
      exact h
    | succ b' =>
      rw [subNatNat_zero_succ, nat_zero_mul, nat_zero_mul, nat_zero_add, nat_zero_add]
      exact mul_negSucc_subNatNat b' c d
  | succ a' iha =>
    cases b with
    | zero =>
      rw [subNatNat_eq_ofNat, nat_zero_mul, nat_zero_mul]
      exact mul_ofNat_subNatNat (Nat.succ a') c d
    | succ b' =>
      rw [subNatNat_succ_succ]
      have h1 : Int.subNatNat (Nat.succ a' * c + Nat.succ b' * d) (Nat.succ a' * d + Nat.succ b' * c)
              = Int.subNatNat (a' * c + b' * d) (a' * d + b' * c) := by
        apply subNatNat_eq_of_add_eq
        rw [nat_succ_mul, nat_succ_mul, nat_succ_mul, nat_succ_mul]
        calc
          (a' * c + c + (b' * d + d)) + (a' * d + b' * c)
              = (a' * c + b' * d) + (c + d) + (a' * d + b' * c) := by
                apply congrArg (· + (a' * d + b' * c))
                rw [nat_add_assoc, ← nat_add_assoc c (b' * d) d, nat_add_comm c (b' * d),
                    nat_add_assoc (b' * d) c d, ← nat_add_assoc]
          _ = (a' * c + b' * d) + ((a' * d + b' * c) + (c + d)) := by
                rw [nat_add_assoc, nat_add_comm (c + d) (a' * d + b' * c)]
          _ = (a' * c + b' * d) + (a' * d + d + (b' * c + c)) := by
                apply congrArg ((a' * c + b' * d) + ·)
                rw [nat_add_comm c d, nat_add_assoc (a' * d) (b' * c) (d + c),
                    ← nat_add_assoc (b' * c) d c, nat_add_comm (b' * c) d,
                    nat_add_assoc d (b' * c) c, ← nat_add_assoc]
      rw [h1]
      exact iha b'

def posPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => Nat.succ n

theorem eq_subNatNat (x : Int) : x = Int.subNatNat (posPart x) (negPart x) := by
  cases x with
  | ofNat n => exact (subNatNat_eq_ofNat n).symm
  | negSucc n => exact (subNatNat_zero_succ n).symm

/-! ## 3. Core Zero-Axiom `Int` Ring & Order Lemmas -/

theorem z_add_comm (x y : Int) : x + y = y + x := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_add_subNatNat, subNatNat_add_subNatNat,
      nat_add_comm (posPart x), nat_add_comm (negPart x)]

theorem z_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z]
  rw [subNatNat_add_subNatNat, subNatNat_add_subNatNat, subNatNat_add_subNatNat, subNatNat_add_subNatNat]
  rw [nat_add_assoc, nat_add_assoc]

theorem z_add_zero (x : Int) : x + 0 = x := by
  rw [eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) + Int.subNatNat 0 0 = _
  rw [subNatNat_add_subNatNat]
  rfl

theorem z_zero_add (x : Int) : 0 + x = x := by
  rw [z_add_comm, z_add_zero]

theorem z_add_neg_self (x : Int) : x + (-x) = 0 := by
  rw [eq_subNatNat x, neg_subNatNat, subNatNat_add_subNatNat, nat_add_comm (negPart x), subNatNat_self]

theorem z_neg_add_self (x : Int) : (-x) + x = 0 := by
  rw [z_add_comm, z_add_neg_self]

theorem z_neg_neg (x : Int) : -(-x) = x := by
  rw [eq_subNatNat x, neg_subNatNat, neg_subNatNat]

theorem z_neg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_add_subNatNat, neg_subNatNat,
      neg_subNatNat, neg_subNatNat, subNatNat_add_subNatNat]

theorem z_sub_eq (x y : Int) : x - y = x + (-y) := rfl

theorem z_sub_self (x : Int) : x - x = 0 := z_add_neg_self x

theorem z_mul_comm (x y : Int) : x * y = y * x := by
  rw [eq_subNatNat x, eq_subNatNat y, subNatNat_mul_subNatNat, subNatNat_mul_subNatNat]
  rw [nat_mul_comm (posPart x), nat_mul_comm (negPart x),
      nat_mul_comm (posPart x), nat_mul_comm (negPart x),
      nat_add_comm (negPart y * posPart x)]

theorem z_mul_zero (x : Int) : x * 0 = 0 := by
  rw [eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) * Int.subNatNat 0 0 = 0
  rw [subNatNat_mul_subNatNat]
  rw [nat_mul_zero (posPart x), nat_mul_zero (negPart x)]
  rfl

theorem z_zero_mul (x : Int) : 0 * x = 0 := by
  rw [z_mul_comm, z_mul_zero]

theorem z_mul_one (x : Int) : x * 1 = x := by
  rw [eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) * Int.subNatNat 1 0 = _
  rw [subNatNat_mul_subNatNat, nat_mul_one, nat_mul_zero, nat_mul_zero, nat_mul_one, nat_zero_add]
  rfl

theorem z_one_mul (x : Int) : 1 * x = x := by
  rw [z_mul_comm, z_mul_one]

theorem z_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [eq_subNatNat x, eq_subNatNat y, neg_subNatNat, subNatNat_mul_subNatNat,
      subNatNat_mul_subNatNat, neg_subNatNat]

theorem z_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [z_mul_comm, z_mul_neg, z_mul_comm]

theorem z_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z]
  rw [subNatNat_add_subNatNat, subNatNat_mul_subNatNat,
      subNatNat_mul_subNatNat, subNatNat_mul_subNatNat, subNatNat_add_subNatNat]
  apply subNatNat_eq_of_add_eq
  rw [nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  have hL : (posPart x * posPart y + posPart x * posPart z) + (negPart x * negPart y + negPart x * negPart z)
          = (posPart x * posPart y + negPart x * negPart y) + (posPart x * posPart z + negPart x * negPart z) := by
    rw [nat_add_assoc, ← nat_add_assoc (posPart x * posPart z),
        nat_add_comm (posPart x * posPart z) (negPart x * negPart y),
        nat_add_assoc (negPart x * negPart y), ← nat_add_assoc]
  have hR : (posPart x * negPart y + posPart x * negPart z) + (negPart x * posPart y + negPart x * posPart z)
          = (posPart x * negPart y + negPart x * posPart y) + (posPart x * negPart z + negPart x * posPart z) := by
    rw [nat_add_assoc, ← nat_add_assoc (posPart x * negPart z),
        nat_add_comm (posPart x * negPart z) (negPart x * posPart y),
        nat_add_assoc (negPart x * posPart y), ← nat_add_assoc]
  rw [hL, hR]

theorem z_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [z_mul_comm, z_mul_add, z_mul_comm z x, z_mul_comm z y]

theorem z_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [z_sub_eq, z_mul_add, z_mul_neg, z_sub_eq]

theorem z_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [z_sub_eq, z_add_mul, z_neg_mul, z_sub_eq]

theorem z_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [eq_subNatNat x, eq_subNatNat y, eq_subNatNat z]
  rw [subNatNat_mul_subNatNat, subNatNat_mul_subNatNat,
      subNatNat_mul_subNatNat, subNatNat_mul_subNatNat]
  apply subNatNat_eq_of_add_eq
  let a := posPart x
  let b := negPart x
  let c := posPart y
  let d := negPart y
  let e := posPart z
  let f := negPart z
  change ((a * c + b * d) * e + (a * d + b * c) * f) + (a * (c * f + d * e) + b * (c * e + d * f))
       = (a * (c * e + d * f) + b * (c * f + d * e)) + ((a * c + b * d) * f + (a * d + b * c) * e)
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  rw [nat_mul_assoc a c e, nat_mul_assoc b d e, nat_mul_assoc a d f, nat_mul_assoc b c f,
      nat_mul_assoc a c f, nat_mul_assoc b d f, nat_mul_assoc a d e, nat_mul_assoc b c e]
  have h1 : (a * (c * e) + b * (d * e)) + (a * (d * f) + b * (c * f))
          = (a * (c * e) + a * (d * f)) + (b * (c * f) + b * (d * e)) := by
    rw [nat_add_assoc, ← nat_add_assoc (b * (d * e)),
        nat_add_comm (b * (d * e)) (a * (d * f)),
        nat_add_assoc (a * (d * f)), nat_add_comm (b * (d * e)) (b * (c * f)), ← nat_add_assoc]
  have h2 : (a * (c * f) + a * (d * e)) + (b * (c * e) + b * (d * f))
          = (a * (c * f) + b * (d * f)) + (a * (d * e) + b * (c * e)) := by
    rw [nat_add_assoc, ← nat_add_assoc (a * (d * e)),
        nat_add_comm (a * (d * e)) (b * (c * e)),
        nat_add_assoc (b * (c * e)), nat_add_comm (a * (d * e)) (b * (d * f)),
        ← nat_add_assoc (b * (c * e)), nat_add_comm (b * (c * e)) (b * (d * f)),
        nat_add_assoc (b * (d * f)), nat_add_comm (b * (c * e)) (a * (d * e)),
        ← nat_add_assoc]
  rw [h1, h2]

theorem z_eq_zero_of_eq_neg {x : Int} (h : x = -x) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | negSucc n => cases h

private theorem nonNeg_exists {m : Int} (h : Int.NonNeg m) : ∃ k : Nat, m = Int.ofNat k := by
  cases h with
  | mk k => exact ⟨k, rfl⟩

theorem z_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  have ⟨k, hk⟩ := nonNeg_exists h
  have hshift : (b - a) - 1 = b - (a + 1) := by
    rw [z_sub_eq, z_sub_eq, z_sub_eq, z_neg_add, z_add_assoc, z_add_comm (-a) (-1), ← z_add_assoc]
  change Int.NonNeg ((b - a) - (0 + 1))
  have h01 : (0 : Int) + 1 = 1 := rfl
  rw [h01, hshift, hk]
  exact Int.NonNeg.mk k

theorem z_mul_pos {p : Int} (hp : 0 < p) : 0 < p * p := by
  have ⟨k, hk⟩ := nonNeg_exists hp
  have hp_eq : p = Int.ofNat (Nat.succ k) := by
    have h01 : (0 : Int) + 1 = 1 := rfl
    rw [h01] at hk
    calc
      p = (p - 1) + 1 := by rw [z_sub_eq, z_add_assoc, z_neg_add_self, z_add_zero]
      _ = Int.ofNat k + 1 := by rw [hk]
      _ = Int.ofNat (Nat.succ k) := rfl
  rw [hp_eq]
  change Int.NonNeg (Int.ofNat (Nat.succ k * Nat.succ k) - (0 + 1))
  have hsq : Nat.succ k * Nat.succ k = Nat.succ (Nat.succ k * k + k) := rfl
  rw [hsq]
  have hsub : Int.ofNat (Nat.succ (Nat.succ k * k + k)) - (0 + 1) = Int.ofNat (Nat.succ k * k + k) := by
    change Int.subNatNat (Nat.succ (Nat.succ k * k + k)) 1 = Int.ofNat (Nat.succ k * k + k)
    rw [subNatNat_succ_succ, subNatNat_eq_ofNat]
  rw [hsub]
  exact Int.NonNeg.mk (Nat.succ k * k + k)

theorem z_lt_add_pos (x d : Int) (hd : 0 < d) : x < x + d := by
  have ⟨k, hk⟩ := nonNeg_exists hd
  have h01 : (0 : Int) + 1 = 1 := rfl
  rw [h01] at hk
  change Int.NonNeg ((x + d) - (x + 1))
  have heq : (x + d) - (x + 1) = d - 1 := by
    rw [z_sub_eq, z_neg_add, z_add_assoc, z_add_comm d (-x + -1),
        ← z_add_assoc x (-x + -1) d, ← z_add_assoc x (-x) (-1),
        z_add_neg_self, z_zero_add, z_add_comm (-1) d, z_sub_eq]
  rw [heq, hk]
  exact Int.NonNeg.mk k

theorem z_sub_add_sub (a b c : Int) : (b - a) + (c - b) = c - a := by
  rw [z_sub_eq, z_sub_eq, z_sub_eq]
  calc
    (b + -a) + (c + -b) = (b + -b) + (c + -a) := by
      rw [z_add_assoc b (-a) (c + -b), z_add_comm (-a) (c + -b),
          z_add_assoc c (-b) (-a), z_add_comm c (-b + -a),
          ← z_add_assoc b (-b + -a) c, ← z_add_assoc b (-b) (-a),
          z_add_assoc (b + -b) (-a) c, z_add_comm (-a) c]
    _ = 0 + (c + -a) := by rw [z_add_neg_self]
    _ = c + -a := z_zero_add _

/-! ## 4. Zero-Axiom Certified Linear-Combination Solver (`LinExpr`) -/

inductive LinExpr where
  | const : Int → LinExpr
  | var : Nat → LinExpr
  | add : LinExpr → LinExpr → LinExpr
  | neg : LinExpr → LinExpr
  | sub : LinExpr → LinExpr → LinExpr
  | scale : Int → LinExpr → LinExpr

def evalLin (env : Nat → Int) : LinExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalLin env a + evalLin env b
  | .neg a => -(evalLin env a)
  | .sub a b => evalLin env a - evalLin env b
  | .scale k a => k * evalLin env a

def evalForm (env : Nat → Int) (c0 : Int) : List (Nat × Int) → Int
  | [] => c0
  | (i, k) :: rest => k * env i + evalForm env c0 rest

def isZeroInt : Int → Bool
  | Int.ofNat n => match n with | 0 => true | Nat.succ _ => false
  | Int.negSucc _ => false

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem isZeroInt_eq {a : Int} (h : isZeroInt a = true) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

def addTerm (i : Nat) (k : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => match isZeroInt k with | true => [] | false => [(i, k)]
  | (j, c) :: rest =>
    match Nat.beq i j with
    | true =>
      match isZeroInt (c + k) with
      | true => rest
      | false => (j, c + k) :: rest
    | false =>
      match Nat.blt i j with
      | true => match isZeroInt k with | true => (j, c) :: rest | false => (i, k) :: (j, c) :: rest
      | false => (j, c) :: addTerm i k rest

def addForms : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | (i, k) :: xs, ys => addForms xs (addTerm i k ys)

def scaleForm (m : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, k) :: rest =>
    match isZeroInt (m * k) with
    | true => scaleForm m rest
    | false => (i, m * k) :: scaleForm m rest

def normLin : LinExpr → Int × List (Nat × Int)
  | .const c => (c, [])
  | .var i => (0, [(i, 1)])
  | .add a b =>
    let (ca, fa) := normLin a
    let (cb, fb) := normLin b
    (ca + cb, addForms fa fb)
  | .neg a =>
    let (ca, fa) := normLin a
    (-ca, scaleForm (-1) fa)
  | .sub a b =>
    let (ca, fa) := normLin a
    let (cb, fb) := normLin b
    (ca - cb, addForms fa (scaleForm (-1) fb))
  | .scale m a =>
    let (ca, fa) := normLin a
    (m * ca, scaleForm m fa)

private theorem evalForm_add_const (env : Nat → Int) (c1 c2 : Int) (xs : List (Nat × Int)) :
    evalForm env (c1 + c2) xs = evalForm env c1 xs + c2 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, k⟩
    change k * env i + evalForm env (c1 + c2) tl = (k * env i + evalForm env c1 tl) + c2
    rw [ih, z_add_assoc]

private theorem evalForm_addTerm (env : Nat → Int) (c0 : Int) (i : Nat) (k : Int) (xs : List (Nat × Int)) :
    evalForm env c0 (addTerm i k xs) = k * env i + evalForm env c0 xs := by
  induction xs with
  | nil =>
    unfold addTerm
    cases hk : isZeroInt k with
    | true =>
      have hk0 : k = 0 := isZeroInt_eq hk
      rw [hk0, z_zero_mul, z_zero_add]
    | false =>
      change k * env i + c0 = k * env i + c0
      rfl
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    unfold addTerm
    cases hij : Nat.beq i j with
    | true =>
      have heq : i = j := nat_eq_of_beq hij
      rw [heq]
      cases hs : isZeroInt (c + k) with
      | true =>
        have hs0 : c + k = 0 := isZeroInt_eq hs
        change evalForm env c0 tl = k * env j + (c * env j + evalForm env c0 tl)
        rw [← z_add_assoc, ← z_add_mul, z_add_comm k c, hs0, z_zero_mul, z_zero_add]
      | false =>
        change (c + k) * env j + evalForm env c0 tl = k * env j + (c * env j + evalForm env c0 tl)
        rw [z_add_mul, z_add_comm (c * env j) (k * env j), z_add_assoc]
    | false =>
      cases Nat.blt i j with
      | true =>
        cases hk : isZeroInt k with
        | true =>
          have hk0 : k = 0 := isZeroInt_eq hk
          rw [hk0, z_zero_mul, z_zero_add]
        | false => rfl
      | false =>
        change c * env j + evalForm env c0 (addTerm i k tl) = k * env i + (c * env j + evalForm env c0 tl)
        rw [ih, ← z_add_assoc, z_add_comm (c * env j) (k * env i), z_add_assoc]

private theorem evalForm_addForms (env : Nat → Int) (ca cb : Int) (xs ys : List (Nat × Int)) :
    evalForm env (ca + cb) (addForms xs ys) = evalForm env ca xs + evalForm env cb ys := by
  induction xs generalizing ys with
  | nil =>
    change evalForm env (ca + cb) ys = ca + evalForm env cb ys
    rw [z_add_comm ca cb, evalForm_add_const, z_add_comm]
  | cons hd tl ih =>
    rcases hd with ⟨i, k⟩
    change evalForm env (ca + cb) (addForms tl (addTerm i k ys)) = (k * env i + evalForm env ca tl) + evalForm env cb ys
    rw [ih, evalForm_addTerm, ← z_add_assoc (evalForm env ca tl) (k * env i),
        z_add_comm (evalForm env ca tl) (k * env i), z_add_assoc (k * env i)]

private theorem evalForm_scaleForm (env : Nat → Int) (m c0 : Int) (xs : List (Nat × Int)) :
    evalForm env (m * c0) (scaleForm m xs) = m * evalForm env c0 xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, k⟩
    unfold scaleForm
    cases hp : isZeroInt (m * k) with
    | true =>
      have hp0 : m * k = 0 := isZeroInt_eq hp
      rw [ih]
      change m * evalForm env c0 tl = m * (k * env i + evalForm env c0 tl)
      rw [z_mul_add, ← z_mul_assoc, hp0, z_zero_mul, z_zero_add]
    | false =>
      change (m * k) * env i + evalForm env (m * c0) (scaleForm m tl) = m * (k * env i + evalForm env c0 tl)
      rw [ih, z_mul_add, z_mul_assoc]

theorem eval_normLin (env : Nat → Int) (e : LinExpr) :
    evalForm env (normLin e).1 (normLin e).2 = evalLin env e := by
  induction e with
  | const c => rfl
  | var i =>
    change 1 * env i + 0 = env i
    rw [z_one_mul, z_add_zero]
  | add a b iha ihb =>
    unfold normLin
    dsimp only
    rw [evalForm_addForms, iha, ihb]
    rfl
  | neg a iha =>
    unfold normLin
    dsimp only
    have hm1 : -(normLin a).1 = (-1) * (normLin a).1 := by
      rw [z_neg_mul, z_one_mul]
    rw [hm1, evalForm_scaleForm, iha, z_neg_mul, z_one_mul]
    rfl
  | sub a b iha ihb =>
    unfold normLin
    dsimp only
    have hsub : (normLin a).1 - (normLin b).1 = (normLin a).1 + (-1) * (normLin b).1 := by
      rw [z_neg_mul, z_one_mul, z_sub_eq]
    rw [hsub, evalForm_addForms, evalForm_scaleForm, iha, ihb, z_neg_mul, z_one_mul]
    rfl
  | scale m a iha =>
    unfold normLin
    dsimp only
    rw [evalForm_scaleForm, iha]
    rfl

theorem z_lin_eq (env : Nat → Int) (e1 e2 : LinExpr) (h : normLin e1 = normLin e2) :
    evalLin env e1 = evalLin env e2 := by
  rw [← eval_normLin env e1, ← eval_normLin env e2, h]

theorem z_pos_add_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  have ⟨kx, hkx⟩ := nonNeg_exists hx
  have ⟨ky, hky⟩ := nonNeg_exists hy
  have h01 : (0 : Int) + 1 = 1 := rfl
  rw [h01] at hkx hky
  change Int.NonNeg ((x + y) - (0 + 1))
  have heq : (x + y) - (0 + 1) = (x - 1) + (y - 1) + 1 := by
    let env : Nat → Int := fun | 0 => x | 1 => y | _ => 0
    exact z_lin_eq env
      (.sub (.add (.var 0) (.var 1)) (.const 1))
      (.add (.add (.sub (.var 0) (.const 1)) (.sub (.var 1) (.const 1))) (.const 1))
      rfl
  rw [heq, hkx, hky]
  exact Int.NonNeg.mk (kx + ky + 1)

/-! ## 5. Zero-Axiom `Int` Structural Parity (`intEven`) -/

def natEven : Nat → Bool
  | 0 => true
  | Nat.succ k => !(natEven k)

def intEven : Int → Bool
  | Int.ofNat n => natEven n
  | Int.negSucc n => !(natEven n)

theorem bool_not_not (b : Bool) : (!(!b)) = b := by
  cases b <;> rfl

theorem intEven_add_one (t : Int) : intEven (t + 1) = !(intEven t) := by
  cases t with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : Int.negSucc (Nat.succ k) + 1 = Int.negSucc k := rfl
      rw [h1]
      change (!natEven k) = !(!(!natEven k))
      exact (bool_not_not (!natEven k)).symm

theorem z_add_left_cancel {a b c : Int} (h : c + a = c + b) : a = b := by
  calc
    a = 0 + a := (z_zero_add a).symm
    _ = ((-c) + c) + a := by rw [z_neg_add_self]
    _ = (-c) + (c + a) := z_add_assoc (-c) c a
    _ = (-c) + (c + b) := by rw [h]
    _ = ((-c) + c) + b := (z_add_assoc (-c) c b).symm
    _ = 0 + b := by rw [z_neg_add_self]
    _ = b := z_zero_add b

private theorem nat_pow_two (m : Nat) : m ^ 2 = m * m := by
  change (1 * m) * m = m * m
  rw [nat_one_mul]

private theorem nat_pow_three (m : Nat) : m ^ 3 = m * m * m := by
  change (1 * m) * m * m = m * m * m
  rw [nat_one_mul]

private theorem nat_pow_four (m : Nat) : m ^ 4 = m * m * m * m := by
  change (1 * m) * m * m * m = m * m * m * m
  rw [nat_one_mul]

private theorem nat_pow_five (m : Nat) : m ^ 5 = m * m * m * m * m := by
  change (1 * m) * m * m * m * m = m * m * m * m * m
  rw [nat_one_mul]

theorem z_pow2 (x : Int) : x ^ 2 = x * x := by
  cases x with
  | ofNat m => exact congrArg Int.ofNat (nat_pow_two m)
  | negSucc a =>
    change Int.ofNat ((a + 1) ^ 2) = Int.ofNat ((a + 1) * (a + 1))
    exact congrArg Int.ofNat (nat_pow_two (a + 1))

theorem z_pow3 (x : Int) : x ^ 3 = x ^ 2 * x := by
  cases x with
  | ofNat m =>
    rw [z_pow2]
    exact congrArg Int.ofNat (nat_pow_three m)
  | negSucc a =>
    rw [z_pow2]
    change -(Int.ofNat ((a + 1) ^ 3)) = Int.ofNat ((a + 1) * (a + 1)) * Int.negSucc a
    rw [nat_pow_three]
    have hneg : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
    rw [hneg, z_mul_neg]
    rfl

theorem z_pow4 (x : Int) : x ^ 4 = x ^ 3 * x := by
  cases x with
  | ofNat m =>
    rw [z_pow3, z_pow2]
    exact congrArg Int.ofNat (nat_pow_four m)
  | negSucc a =>
    rw [z_pow3, z_pow2]
    change Int.ofNat ((a + 1) ^ 4) = Int.ofNat ((a + 1) * (a + 1)) * Int.negSucc a * Int.negSucc a
    rw [nat_pow_four]
    have hneg : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
    rw [hneg, z_mul_neg, z_mul_neg, z_neg_mul, z_neg_neg]
    rfl

theorem z_pow5 (x : Int) : x ^ 5 = x ^ 4 * x := by
  cases x with
  | ofNat m =>
    rw [z_pow4, z_pow3, z_pow2]
    exact congrArg Int.ofNat (nat_pow_five m)
  | negSucc a =>
    rw [z_pow4, z_pow3, z_pow2]
    change -(Int.ofNat ((a + 1) ^ 5)) = Int.ofNat ((a + 1) * (a + 1)) * Int.negSucc a * Int.negSucc a * Int.negSucc a
    rw [nat_pow_five]
    have hneg : Int.negSucc a = -(Int.ofNat (a + 1)) := rfl
    rw [hneg, z_mul_neg, z_mul_neg, z_neg_mul, z_neg_neg, z_mul_neg, z_neg_mul, z_neg_mul]
    rfl

end ZeroAxiomInt
