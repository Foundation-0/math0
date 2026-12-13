/-
Pure-Init Zero-Axiom Constructive Integer Ring & Polynomial Reflection Kernel
for `Coxeter600CellHopfEpiJEPA.Poly`.
Zero external imports (`0` Mathlib, `0` Std), zero `sorry`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, zero `omega`, zero `simp`, zero `ac_rfl`,
zero `private`, zero `Classical.choice`/`propext`/`Quot.sound`.
-/

namespace Coxeter600CellHopfEpiJEPA.Poly

theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b,
        ← Nat.add_assoc (a * k) a (b * k + b)]

theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change ((a + 1) + k) + 1 = ((a + k) + 1) + 1
    rw [ih]

theorem nat_add_right_cancel {a b k : Nat} (h : a + k = b + k) : a = b := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (Nat.succ.inj h)

theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    rename_i m _
    refine ⟨k + 1, ?_⟩
    change m + 1 = a + (k + 1)
    rw [hk, Nat.add_assoc]

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases b with
  | zero => cases hb
  | succ k =>
    change 0 < a * k + a
    exact Nat.lt_of_lt_of_le ha (Nat.le_add_left a (a * k))

theorem nat_pow_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ k ih =>
    change 0 < a ^ k * a
    exact nat_mul_pos ih ha

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rcases nat_exists_add_of_le hab with ⟨k, hk⟩
  have h1 : b * c = (a + 1 + k) * c := by rw [hk]
  rw [h1, nat_add_mul, nat_add_mul, Nat.one_mul, Nat.add_assoc]
  have hpos : 0 < c + k * c := Nat.lt_of_lt_of_le hc (Nat.le_add_right c (k * c))
  cases hsum : c + k * c with
  | zero => rw [hsum] at hpos; cases hpos
  | succ m =>
    change a * c + 1 ≤ a * c + (m + 1)
    rw [← Nat.add_assoc, Nat.add_comm (a * c) 1]
    have h2 : a * c + 1 ≤ (a * c + 1) + m := Nat.le_add_right (a * c + 1) m
    rw [Nat.add_comm (a * c) 1] at h2
    have h3 : (1 + a * c) + m = (a * c + m) + 1 := by
      rw [Nat.add_comm 1 (a * c), Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]
    rw [h3] at h2
    exact h2

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk]
  change (c + a) + 1 ≤ c + ((a + 1) + k)
  rw [← Nat.add_assoc c (a + 1) k, ← Nat.add_assoc c a 1]
  exact Nat.le_add_right (c + a + 1) k

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nat_add_lt_add_left h c

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, Nat.mul_add]
  exact Nat.le_add_right (c * a) (c * k)

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left h c

def ofPair (a b : Nat) : Int := Int.subNatNat a b

theorem ofPair_zero_right (a : Nat) : ofPair a 0 = Int.ofNat a := by
  change Int.subNatNat a 0 = Int.ofNat a
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem ofPair_zero_left (b : Nat) : ofPair 0 (b + 1) = Int.negSucc b := rfl

theorem ofPair_add_left (a b c : Nat) : ofPair (a + c) (b + c) = ofPair a b := by
  change Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  unfold Int.subNatNat
  rw [nat_sub_add_right a b c, nat_sub_add_right b a c]

theorem ofPair_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ofPair a b = ofPair c d := by
  have h1 : ofPair a b = ofPair (a + c) (b + c) := (ofPair_add_left a b c).symm
  have h2 : ofPair c d = ofPair (c + a) (d + a) := (ofPair_add_left c d a).symm
  have h3 : a + c = c + a := Nat.add_comm a c
  have h4 : b + c = d + a := by rw [Nat.add_comm b c, ← h, Nat.add_comm a d]
  rw [h1, h2, h3, h4]

def toPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

theorem ofPair_toPair (x : Int) : ofPair (toPair x).1 (toPair x).2 = x := by
  cases x with
  | ofNat n => exact ofPair_zero_right n
  | negSucc _ => rfl

theorem ofPair_canonical (a b : Nat) :
    (∃ k : Nat, a = b + k ∧ ofPair a b = Int.ofNat k) ∨
    (∃ k : Nat, b = a + (k + 1) ∧ ofPair a b = Int.negSucc k) := by
  rcases Nat.le_total b a with hba | hab
  · rcases nat_exists_add_of_le hba with ⟨k, hk⟩
    refine Or.inl ⟨k, hk, ?_⟩
    rw [← ofPair_zero_right k]
    exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
  · rcases nat_exists_add_of_le hab with ⟨k, hk⟩
    cases k with
    | zero =>
      refine Or.inl ⟨0, ?_, ?_⟩
      · rw [hk, Nat.add_zero]
      · rw [← ofPair_zero_right 0]
        exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_zero, Nat.zero_add])
    | succ m =>
      refine Or.inr ⟨m, hk, ?_⟩
      rw [← ofPair_zero_left m]
      exact ofPair_eq_of_cross (by rw [Nat.zero_add, hk])

theorem ofPair_neg (a b : Nat) : -(ofPair a b) = ofPair b a := by
  rcases ofPair_canonical a b with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
  · rw [heq]
    have hr : ofPair b a = ofPair 0 k := ofPair_eq_of_cross (by rw [Nat.zero_add, hk, Nat.add_comm])
    rw [hr]
    cases k <;> rfl
  · rw [heq]
    have hr : ofPair b a = ofPair (k + 1) 0 := ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
    rw [hr, ofPair_zero_right]
    rfl

theorem ofPair_add_canon_ofNat (k1 k2 : Nat) :
    ofPair k1 0 + ofPair k2 0 = ofPair (k1 + k2) 0 := by
  rw [ofPair_zero_right, ofPair_zero_right, ofPair_zero_right]; rfl

theorem ofPair_add_canon_negSucc (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair 0 (k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1)) := by
  rw [ofPair_zero_left, ofPair_zero_left]
  change Int.negSucc (k1 + k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1))
  rw [← ofPair_zero_left (k1 + k2 + 1)]
  apply ofPair_eq_of_cross
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1),
      ← Nat.add_assoc k1 (k2 + 1) 1]
  rfl

theorem ofPair_add_canon_mixed (k1 k2 : Nat) :
    ofPair k1 0 + ofPair 0 (k2 + 1) = ofPair k1 (k2 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

theorem ofPair_add_canon_mixed2 (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair k2 0 = ofPair k2 (k1 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

theorem ofPair_add (a b c d : Nat) : ofPair a b + ofPair c d = ofPair (a + c) (b + d) := by
  rcases ofPair_canonical a b with ⟨k1, hk1, heq1⟩ | ⟨k1, hk1, heq1⟩ <;>
  rcases ofPair_canonical c d with ⟨k2, hk2, heq2⟩ | ⟨k2, hk2, heq2⟩
  · have hr : ofPair (a + c) (b + d) = ofPair (k1 + k2) 0 := ofPair_eq_of_cross (by
      rw [Nat.add_zero, hk1, hk2, nat_add_4, Nat.add_comm (b + d) (k1 + k2)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_right k2, ofPair_add_canon_ofNat, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k1 (k2 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2, Nat.add_assoc b k1 c, nat_add_left_comm b k1 c,
          Nat.add_assoc k1 (b + c) (k2 + 1), Nat.add_assoc b c (k2 + 1)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_left k2, ofPair_add_canon_mixed, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k2 (k1 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2]
      calc
        (a + (d + k2)) + (k1 + 1) = ((a + d) + k2) + (k1 + 1) := by rw [Nat.add_assoc a d k2]
        _ = (a + d) + (k2 + (k1 + 1)) := Nat.add_assoc (a + d) k2 (k1 + 1)
        _ = (a + d) + ((k1 + 1) + k2) := by rw [Nat.add_comm k2 (k1 + 1)]
        _ = ((a + d) + (k1 + 1)) + k2 := (Nat.add_assoc (a + d) (k1 + 1) k2).symm
        _ = k2 + ((a + d) + (k1 + 1)) := Nat.add_comm _ k2
        _ = k2 + (a + (d + (k1 + 1))) := by rw [Nat.add_assoc a d (k1 + 1)]
        _ = k2 + (a + ((k1 + 1) + d)) := by rw [Nat.add_comm d (k1 + 1)]
        _ = k2 + ((a + (k1 + 1)) + d) := by rw [Nat.add_assoc a (k1 + 1) d])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_right k2, ofPair_add_canon_mixed2, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair 0 (k1 + 1 + (k2 + 1)) := ofPair_eq_of_cross (by
      rw [Nat.zero_add, hk1, hk2, nat_add_4])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_left k2, ofPair_add_canon_negSucc, hr]

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_add, Nat.add_comm, Nat.add_comm (toPair x).2]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ← ofPair_toPair z]
  rw [ofPair_add, ofPair_add, ofPair_add, ofPair_add, Nat.add_assoc, Nat.add_assoc]

theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

theorem int_zero_add (x : Int) : (0 : Int) + x = x := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, hz, ofPair_add, Nat.zero_add, Nat.zero_add]

theorem int_add_zero (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add]

theorem int_add_left_neg (x : Int) : -x + x = (0 : Int) := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, ofPair_neg, ofPair_add, hz]
  apply ofPair_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem int_add_right_neg (x : Int) : x + -x = (0 : Int) := by
  rw [int_add_comm, int_add_left_neg]

theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg, ofPair_neg, ofPair_neg, ofPair_add]

theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = ofPair 0 n := by
  cases n <;> rfl

theorem int_neg_ofNat (n : Nat) : -(Int.ofNat n) = ofPair 0 n := by
  rw [← ofPair_zero_right n, ofPair_neg]

theorem int_zero_mul (x : Int) : (0 : Int) * x = (0 : Int) := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem int_neg_zero : -(0 : Int) = (0 : Int) := rfl

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      have hz : -(Int.ofNat 0) = Int.ofNat 0 := rfl
      rw [hz]
      change (0 : Int) * y = -((0 : Int) * y)
      rw [int_zero_mul, int_neg_zero]
    | succ a' =>
      cases y with
      | ofNat b =>
        change Int.negOfNat ((a' + 1) * b) = -(Int.ofNat ((a' + 1) * b))
        rw [int_negOfNat_eq, int_neg_ofNat]
      | negSucc b =>
        change Int.ofNat ((a' + 1) * (b + 1)) = -(Int.negOfNat ((a' + 1) * (b + 1)))
        rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
  | negSucc a =>
    cases y with
    | ofNat b =>
      change Int.ofNat ((a + 1) * b) = -(Int.negOfNat ((a + 1) * b))
      rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
    | negSucc b =>
      change Int.negOfNat ((a + 1) * (b + 1)) = -(Int.ofNat ((a + 1) * (b + 1)))
      rw [int_negOfNat_eq, int_neg_ofNat]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_mul_zero (x : Int) : x * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm, int_zero_mul]

theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1 * (n + 1)) = Int.negSucc n; rw [Nat.one_mul]; rfl

theorem int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [int_mul_comm, int_one_mul]

theorem int_ofNat_succ_mul (k : Nat) (x : Int) :
    Int.ofNat (k + 1) * x = Int.ofNat k * x + x := by
  cases x with
  | ofNat b =>
    change Int.ofNat ((k + 1) * b) = Int.ofNat (k * b) + Int.ofNat b
    rw [nat_add_mul, Nat.one_mul]; rfl
  | negSucc b =>
    change Int.negOfNat ((k + 1) * (b + 1)) = Int.negOfNat (k * (b + 1)) + Int.negSucc b
    rw [int_negOfNat_eq, int_negOfNat_eq, ← ofPair_zero_left b, ofPair_add, Nat.zero_add]
    rw [nat_add_mul, Nat.one_mul]

theorem int_ofNat_mul_add (k : Nat) (y z : Int) :
    Int.ofNat k * (y + z) = Int.ofNat k * y + Int.ofNat k * z := by
  induction k with
  | zero =>
    change (0 : Int) * (y + z) = (0 : Int) * y + (0 : Int) * z
    rw [int_zero_mul, int_zero_mul, int_zero_mul, int_zero_add]
  | succ k ih =>
    rw [int_ofNat_succ_mul, ih, int_ofNat_succ_mul, int_ofNat_succ_mul]
    rw [int_add_assoc, int_add_assoc]
    apply congrArg (Int.ofNat k * y + ·)
    rw [← int_add_assoc y (Int.ofNat k * z) z, int_add_comm y (Int.ofNat k * z), int_add_assoc]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat k => exact int_ofNat_mul_add k y z
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul, int_ofNat_mul_add, int_neg_add]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  cases x with
  | ofNat k =>
    induction k with
    | zero =>
      change ((0 : Int) * y) * z = (0 : Int) * (y * z)
      rw [int_zero_mul, int_zero_mul, int_zero_mul]
    | succ k ih =>
      rw [int_ofNat_succ_mul, int_add_mul, ih, int_ofNat_succ_mul]
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul]
    have ih : (Int.ofNat (k + 1) * y) * z = Int.ofNat (k + 1) * (y * z) := by
      clear hneg
      induction (k + 1) with
      | zero =>
        change ((0 : Int) * y) * z = (0 : Int) * (y * z)
        rw [int_zero_mul, int_zero_mul, int_zero_mul]
      | succ m ihm =>
        rw [int_ofNat_succ_mul, int_add_mul, ihm, int_ofNat_succ_mul]
    rw [ih]

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← int_mul_assoc, int_mul_comm a b, int_mul_assoc]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

theorem int_le_of_sub_ofNat {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  change (b - a).NonNeg
  rw [h]
  exact Int.NonNeg.mk k

theorem int_le_elim {a b : Int} (h : a ≤ b) : ∃ k : Nat, b - a = Int.ofNat k := by
  have hnn : (b - a).NonNeg := h
  match heq : b - a with
  | Int.ofNat k => exact ⟨k, rfl⟩
  | Int.negSucc _ => rw [heq] at hnn; cases hnn

theorem int_lt_of_sub_succ {a b : Int} {k : Nat} (h : b - a = Int.ofNat (k + 1)) : a < b := by
  change a + 1 ≤ b
  apply int_le_of_sub_ofNat (k := k)
  have h1 : b - (a + 1) = (b - a) - 1 := by
    rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  rw [h1, h]
  have hn1 : (-1 : Int) = ofPair 0 1 := rfl
  rw [int_sub_eq_add_neg, ← ofPair_zero_right (k + 1), hn1, ofPair_add, Nat.add_zero]
  rw [← ofPair_zero_right k]
  exact ofPair_eq_of_cross (by rw [Nat.add_zero, Nat.add_comm k 1])

theorem int_lt_elim {a b : Int} (h : a < b) : ∃ k : Nat, b - a = Int.ofNat (k + 1) := by
  have hle : a + 1 ≤ b := h
  rcases int_le_elim hle with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : b - a = (b - (a + 1)) + 1 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_assoc]
    apply congrArg (b + ·)
    rw [int_add_left_neg 1, int_add_zero]
  rw [h1, hk]
  rfl

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply int_le_of_sub_ofNat (k := n * n)
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl
  | negSucc n =>
    apply int_le_of_sub_ofNat (k := (n + 1) * (n + 1))
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases int_lt_elim ha with ⟨k1, hk1⟩
  rcases int_lt_elim hb with ⟨k2, hk2⟩
  have hae : a = Int.ofNat (k1 + 1) := by
    have t : a - 0 = a := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    rw [t] at hk1; exact hk1
  have hbe : b = Int.ofNat (k2 + 1) := by
    have t : b - 0 = b := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    rw [t] at hk2; exact hk2
  rw [hae, hbe]
  change (0 : Int) < Int.ofNat ((k1 + 1) * (k2 + 1))
  have hp : 0 < (k1 + 1) * (k2 + 1) := nat_mul_pos (Nat.zero_lt_succ k1) (Nat.zero_lt_succ k2)
  cases hprod : (k1 + 1) * (k2 + 1) with
  | zero => rw [hprod] at hp; cases hp
  | succ m =>
    apply int_lt_of_sub_succ (k := m)
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

theorem int_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases int_le_elim ha with ⟨k1, hk1⟩
  rcases int_le_elim hb with ⟨k2, hk2⟩
  have hae : a = Int.ofNat k1 := by
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk1; exact hk1
  have hbe : b = Int.ofNat k2 := by
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk2; exact hk2
  rw [hae, hbe]
  apply int_le_of_sub_ofNat (k := k1 + k2)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl

theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rcases int_lt_elim ha with ⟨k1, hk1⟩
  rcases int_le_elim hb with ⟨k2, hk2⟩
  have hae : a = Int.ofNat (k1 + 1) := by
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk1; exact hk1
  have hbe : b = Int.ofNat k2 := by
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk2; exact hk2
  rw [hae, hbe]
  apply int_lt_of_sub_succ (k := k1 + k2)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
  change Int.ofNat ((k1 + 1) + k2) = Int.ofNat ((k1 + k2) + 1)
  rw [nat_succ_add]

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases int_le_elim h with ⟨k, hk⟩
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
  exact int_le_of_sub_ofNat hk

theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  rcases int_lt_elim h with ⟨k, hk⟩
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
  exact int_lt_of_sub_succ hk

-- Constructive Zero-Axiom Polynomial Reflection Engine (PExpr)
inductive PExpr : Type where
  | var : Nat → PExpr
  | lit : Int → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def peval (env : Nat → Int) : PExpr → Int
  | .var i => env i
  | .lit c => c
  | .add a b => peval env a + peval env b
  | .sub a b => peval env a - peval env b
  | .neg a => -(peval env a)
  | .mul a b => peval env a * peval env b

def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | x + 1, y + 1 => natCmp x y

def listNatCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listNatCmp xs ys

theorem nat_eq_of_cmp_eq {x y : Nat} (h : natCmp x y = .eq) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ => cases h
  | succ x ih =>
    cases y with
    | zero => cases h
    | succ y => exact congrArg Nat.succ (ih h)

theorem listNat_eq_of_cmp_eq {xs ys : List Nat} (h : listNatCmp xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      unfold listNatCmp at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        rw [nat_eq_of_cmp_eq hc, ih h]

def natInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match natCmp x y with
    | .gt => y :: natInsert x ys
    | .lt => x :: y :: ys
    | .eq => x :: y :: ys

def natMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => natInsert x (natMerge xs ys)

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalMono env xs

theorem evalMono_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (natInsert x ys) = env x * evalMono env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold natInsert
    cases natCmp x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      change env y * evalMono env (natInsert x ys) = env x * (env y * evalMono env ys)
      rw [ih, int_mul_left_comm]

theorem evalMono_merge (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (natMerge xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
    change evalMono env ys = 1 * evalMono env ys
    rw [int_one_mul]
  | cons x xs ih =>
    change evalMono env (natInsert x (natMerge xs ys)) = (env x * evalMono env xs) * evalMono env ys
    rw [evalMono_insert, ih, int_mul_assoc]

def pevalNorm (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + pevalNorm env rest

def pinsertNonZero (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match p with
  | [] => [(m, c)]
  | (m', c') :: rest =>
    match listNatCmp m m' with
    | .lt => (m, c) :: (m', c') :: rest
    | .eq =>
      match c + c' with
      | Int.ofNat 0 => rest
      | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
      | Int.negSucc k => (m, Int.negSucc k) :: rest
    | .gt => (m', c') :: pinsertNonZero m c rest

def pinsertTerm (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match c with
  | Int.ofNat 0 => p
  | Int.ofNat (k + 1) => pinsertNonZero m (Int.ofNat (k + 1)) p
  | Int.negSucc k => pinsertNonZero m (Int.negSucc k) p

theorem pevalNorm_pinsertNonZero (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertNonZero m c p) = c * evalMono env m + pevalNorm env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env
        (match listNatCmp m m' with
        | .lt => (m, c) :: (m', c') :: rest
        | .eq =>
          match c + c' with
          | Int.ofNat 0 => rest
          | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
          | Int.negSucc k => (m, Int.negSucc k) :: rest
        | .gt => (m', c') :: pinsertNonZero m c rest) =
        c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
    cases hc : listNatCmp m m' with
    | lt => rfl
    | gt =>
      change c' * evalMono env m' + pevalNorm env (pinsertNonZero m c rest) =
          c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
      rw [ih, int_add_left_comm]
    | eq =>
      have hm : m = m' := listNat_eq_of_cmp_eq hc
      rw [← hm]
      cases hs : c + c' with
      | ofNat s =>
        cases s with
        | zero =>
          change pevalNorm env rest = c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
          change pevalNorm env rest = (0 : Int) * evalMono env m + pevalNorm env rest
          rw [int_zero_mul, int_zero_add]
        | succ r =>
          change Int.ofNat (r + 1) * evalMono env m + pevalNorm env rest =
              c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
      | negSucc r =>
        change Int.negSucc r * evalMono env m + pevalNorm env rest =
            c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
        rw [← int_add_assoc, ← int_add_mul, hs]

theorem pevalNorm_pinsertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertTerm m c p) = c * evalMono env m + pevalNorm env p := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      change pevalNorm env p = (0 : Int) * evalMono env m + pevalNorm env p
      rw [int_zero_mul, int_zero_add]
    | succ k => exact pevalNorm_pinsertNonZero env m (Int.ofNat (k + 1)) p
  | negSucc k => exact pevalNorm_pinsertNonZero env m (Int.negSucc k) p

def padd (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => p2
  | (m, c) :: rest => pinsertTerm m c (padd rest p2)

theorem pevalNorm_padd (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (padd p1 p2) = pevalNorm env p1 + pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change pevalNorm env p2 = 0 + pevalNorm env p2
    rw [int_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (pinsertTerm m c (padd rest p2)) =
        (c * evalMono env m + pevalNorm env rest) + pevalNorm env p2
    rw [pevalNorm_pinsertTerm, ih, int_add_assoc]

def pneg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: pneg rest

theorem pevalNorm_pneg (env : Nat → Int) (p : List (List Nat × Int)) :
    pevalNorm env (pneg p) = -(pevalNorm env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * evalMono env m + pevalNorm env (pneg rest) =
        -(c * evalMono env m + pevalNorm env rest)
    rw [ih, int_neg_mul, int_neg_add]

def pmulTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => pinsertTerm (natMerge m m') (c * c') (pmulTerm m c rest)

theorem pevalNorm_pmulTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pmulTerm m c p) = (c * evalMono env m) * pevalNorm env p := by
  induction p with
  | nil =>
    change (0 : Int) = (c * evalMono env m) * 0
    rw [int_mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env (pinsertTerm (natMerge m m') (c * c') (pmulTerm m c rest)) =
        (c * evalMono env m) * (c' * evalMono env m' + pevalNorm env rest)
    rw [pevalNorm_pinsertTerm, ih, evalMono_merge, int_mul_add]
    apply congrArg (· + (c * evalMono env m) * pevalNorm env rest)
    rw [int_mul_assoc c c' (evalMono env m * evalMono env m'),
        int_mul_left_comm c' (evalMono env m) (evalMono env m'),
        ← int_mul_assoc c (evalMono env m) (c' * evalMono env m')]

def pmul : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: rest, p2 => padd (pmulTerm m c p2) (pmul rest p2)

theorem pevalNorm_pmul (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (pmul p1 p2) = pevalNorm env p1 * pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change (0 : Int) = 0 * pevalNorm env p2
    rw [int_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (padd (pmulTerm m c p2) (pmul rest p2)) =
        (c * evalMono env m + pevalNorm env rest) * pevalNorm env p2
    rw [pevalNorm_padd, pevalNorm_pmulTerm, ih, int_add_mul]

def pnorm : PExpr → List (List Nat × Int)
  | .var i => [([i], 1)]
  | .lit c => pinsertTerm [] c []
  | .add a b => padd (pnorm a) (pnorm b)
  | .sub a b => padd (pnorm a) (pneg (pnorm b))
  | .neg a => pneg (pnorm a)
  | .mul a b => pmul (pnorm a) (pnorm b)

theorem pevalNorm_pnorm (env : Nat → Int) (e : PExpr) :
    pevalNorm env (pnorm e) = peval env e := by
  induction e with
  | var i =>
    change 1 * (env i * 1) + 0 = env i
    rw [int_add_zero, int_one_mul, int_mul_one]
  | lit c =>
    change pevalNorm env (pinsertTerm [] c []) = c
    rw [pevalNorm_pinsertTerm]
    change c * 1 + 0 = c
    rw [int_add_zero, int_mul_one]
  | add a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pnorm b)) = peval env a + peval env b
    rw [pevalNorm_padd, iha, ihb]
  | sub a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pneg (pnorm b))) = peval env a - peval env b
    rw [pevalNorm_padd, pevalNorm_pneg, iha, ihb, int_sub_eq_add_neg]
  | neg a iha =>
    change pevalNorm env (pneg (pnorm a)) = -(peval env a)
    rw [pevalNorm_pneg, iha]
  | mul a b iha ihb =>
    change pevalNorm env (pmul (pnorm a) (pnorm b)) = peval env a * peval env b
    rw [pevalNorm_pmul, iha, ihb]

def intCmp : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.negSucc a, Int.negSucc b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

theorem int_eq_of_intCmp {a b : Int} (h : intCmp a b = true) : a = b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]
    | negSucc => cases h
  | negSucc x =>
    cases b with
    | ofNat => cases h
    | negSucc y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]

def pnormEq : List (List Nat × Int) → List (List Nat × Int) → Bool
  | [], [] => true
  | (m1, c1) :: t1, (m2, c2) :: t2 =>
    match listNatCmp m1 m2 with
    | .eq =>
      match intCmp c1 c2 with
      | true => pnormEq t1 t2
      | false => false
    | .lt => false
    | .gt => false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem pnorm_eq_of_pnormEq {p1 p2 : List (List Nat × Int)} (h : pnormEq p1 p2 = true) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons => cases h
  | cons hd1 t1 ih =>
    rcases hd1 with ⟨m1, c1⟩
    cases p2 with
    | nil => cases h
    | cons hd2 t2 =>
      rcases hd2 with ⟨m2, c2⟩
      unfold pnormEq at h
      cases hcmp : listNatCmp m1 m2 with
      | lt => rw [hcmp] at h; cases h
      | gt => rw [hcmp] at h; cases h
      | eq =>
        rw [hcmp] at h
        cases hint : intCmp c1 c2 with
        | false => rw [hint] at h; cases h
        | true =>
          rw [hint] at h
          rw [listNat_eq_of_cmp_eq hcmp, int_eq_of_intCmp hint, ih h]

theorem poly_eq (env : Nat → Int) (lhs rhs : PExpr) (h : pnormEq (pnorm lhs) (pnorm rhs) = true) :
    peval env lhs = peval env rhs := by
  rw [← pevalNorm_pnorm env lhs, ← pevalNorm_pnorm env rhs, pnorm_eq_of_pnormEq h]

theorem list_all_append {α : Type} (xs ys : List α) (f : α → Bool)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    change (f a && rest.all f) = true at hx
    change (f a && (rest ++ ys).all f) = true
    cases hfa : f a with
    | false => rw [hfa] at hx; cases hx
    | true =>
      rw [hfa] at hx
      exact ih hx

theorem list_all_chunks6 {α : Type} (a b c d e g : List α) (f : α → Bool)
    (h1 : a.all f = true) (h2 : b.all f = true) (h3 : c.all f = true)
    (h4 : d.all f = true) (h5 : e.all f = true) (h6 : g.all f = true) :
    ((a ++ b) ++ (((c ++ d) ++ e) ++ g)).all f = true :=
  list_all_append _ _ f (list_all_append _ _ f h1 h2)
    (list_all_append _ _ f (list_all_append _ _ f (list_all_append _ _ f h3 h4) h5) h6)

def countWhere {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countWhere p xs

theorem countWhere_append {α : Type} (xs ys : List α) (p : α → Bool) :
    countWhere p (xs ++ ys) = countWhere p xs + countWhere p ys := by
  induction xs with
  | nil => change countWhere p ys = 0 + countWhere p ys; rw [Nat.zero_add]
  | cons a rest ih =>
    change (if p a then 1 else 0) + countWhere p (rest ++ ys) =
           ((if p a then 1 else 0) + countWhere p rest) + countWhere p ys
    rw [ih, Nat.add_assoc]

theorem countWhere_chunks6 {α : Type} (a b c d e g : List α) (p : α → Bool)
    {n1 n2 n3 n4 n5 n6 total : Nat}
    (h1 : countWhere p a = n1) (h2 : countWhere p b = n2) (h3 : countWhere p c = n3)
    (h4 : countWhere p d = n4) (h5 : countWhere p e = n5) (h6 : countWhere p g = n6)
    (ht : (n1 + n2) + (((n3 + n4) + n5) + n6) = total) :
    countWhere p ((a ++ b) ++ (((c ++ d) ++ e) ++ g)) = total := by
  rw [countWhere_append, countWhere_append, countWhere_append, countWhere_append, countWhere_append,
      h1, h2, h3, h4, h5, h6, ht]

theorem mk_eq2 {α β ρ : Type} (f : α → β → ρ) {a1 a2 : α} {b1 b2 : β}
    (ha : a1 = a2) (hb : b1 = b2) : f a1 b1 = f a2 b2 := by
  cases ha; cases hb; rfl

theorem mk_eq3 {α β γ ρ : Type} (f : α → β → γ → ρ) {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) : f a1 b1 c1 = f a2 b2 c2 := by
  cases ha; cases hb; cases hc; rfl

theorem mk_eq4 {α β γ δ ρ : Type} (f : α → β → γ → δ → ρ)
    {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ} {d1 d2 : δ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) :
    f a1 b1 c1 d1 = f a2 b2 c2 d2 := by
  cases ha; cases hb; cases hc; cases hd; rfl

-- ===========================================================================
-- Additional Pure-Init Zero-Axiom Int Order, NonnegSqrt5, List, NoDup Helpers
-- ===========================================================================

theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

theorem int_le_refl (a : Int) : a ≤ a :=
  int_le_of_sub_ofNat (k := 0) (int_sub_self a)

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hbc with ⟨k2, hk2⟩
  apply int_le_of_sub_ofNat (k := k1 + k2)
  have hsum : c - a = (b - a) + (c - b) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | _ => c
    exact poly_eq env (.sub (.var 2) (.var 0)) (.add (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 1))) rfl
  rw [hsum, hk1, hk2]; rfl

theorem int_le_antisymm {a b : Int} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hba with ⟨k2, hk2⟩
  have hsum : (b - a) + (a - b) = 0 := by
    let env : Nat → Int := fun | 0 => a | _ => b
    exact poly_eq env (.add (.sub (.var 1) (.var 0)) (.sub (.var 0) (.var 1))) (.lit 0) rfl
  rw [hk1, hk2] at hsum
  have hk0 : k1 + k2 = 0 := Int.ofNat.inj hsum
  cases k1 with
  | zero =>
    have hb : b = a + (b - a) := by
      let env : Nat → Int := fun | 0 => a | _ => b
      exact poly_eq env (.var 1) (.add (.var 0) (.sub (.var 1) (.var 0))) rfl
    rw [hb, hk1]
    exact (int_add_zero a).symm
  | succ m =>
    have hc : (m + 1) + k2 = 0 := hk0
    rw [nat_succ_add] at hc
    cases hc

theorem int_le_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  match h : b - a with
  | Int.ofNat k => exact Or.inl (int_le_of_sub_ofNat h)
  | Int.negSucc k =>
    apply Or.inr
    apply int_le_of_sub_ofNat (k := k + 1)
    have hneg : a - b = -(b - a) := by
      let env : Nat → Int := fun | 0 => a | _ => b
      exact poly_eq env (.sub (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 0))) rfl
    rw [hneg, h]; rfl

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_lt_elim h with ⟨k, hk⟩
  exact int_le_of_sub_ofNat hk

theorem int_not_lt_of_le {a b : Int} (h : b ≤ a) : ¬ (a < b) := by
  intro hlt
  rcases int_le_elim h with ⟨k1, hk1⟩
  rcases int_lt_elim hlt with ⟨k2, hk2⟩
  have hsum : (a - b) + (b - a) = 0 := by
    let env : Nat → Int := fun | 0 => a | _ => b
    exact poly_eq env (.add (.sub (.var 0) (.var 1)) (.sub (.var 1) (.var 0))) (.lit 0) rfl
  rw [hk1, hk2] at hsum
  have hk0 : k1 + (k2 + 1) = 0 := Int.ofNat.inj hsum
  cases hk0

theorem int_lt_or_le (a b : Int) : a < b ∨ b ≤ a := by
  match h : b - a with
  | Int.ofNat 0 =>
    apply Or.inr
    apply int_le_of_sub_ofNat (k := 0)
    have hneg : a - b = -(b - a) := by
      let env : Nat → Int := fun | 0 => a | _ => b
      exact poly_eq env (.sub (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 0))) rfl
    rw [hneg, h]; rfl
  | Int.ofNat (k + 1) => exact Or.inl (int_lt_of_sub_succ h)
  | Int.negSucc k =>
    apply Or.inr
    apply int_le_of_sub_ofNat (k := k + 1)
    have hneg : a - b = -(b - a) := by
      let env : Nat → Int := fun | 0 => a | _ => b
      exact poly_eq env (.sub (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 0))) rfl
    rw [hneg, h]; rfl

theorem int_lt_of_le_of_lt {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_lt_elim hbc with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k1 + k2)
  have hsum : c - a = (b - a) + (c - b) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | _ => c
    exact poly_eq env (.sub (.var 2) (.var 0)) (.add (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 1))) rfl
  rw [hsum, hk1, hk2]; rfl

theorem int_lt_of_lt_of_le {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rcases int_lt_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hbc with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k1 + k2)
  have hsum : c - a = (b - a) + (c - b) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | _ => c
    exact poly_eq env (.sub (.var 2) (.var 0)) (.add (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 1))) rfl
  rw [hsum, hk1, hk2]
  change Int.ofNat ((k1 + 1) + k2) = Int.ofNat ((k1 + k2) + 1)
  rw [nat_succ_add]

theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  rcases int_le_elim h with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  have heq : (-a) - (-b) = b - a := by
    let env : Nat → Int := fun | 0 => a | _ => b
    exact poly_eq env (.sub (.neg (.var 0)) (.neg (.var 1))) (.sub (.var 1) (.var 0)) rfl
  rw [heq, hk]

theorem int_nonneg_of_sub_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  rcases int_le_elim h with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  rw [int_sub_zero, hk]

theorem int_pos_of_sub_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases int_lt_elim h with ⟨k, hk⟩
  apply int_lt_of_sub_succ (k := k)
  rw [int_sub_zero, hk]

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases int_le_elim ha with ⟨k1, hk1⟩
  rcases int_le_elim hb with ⟨k2, hk2⟩
  rw [int_sub_zero] at hk1 hk2
  rw [hk1, hk2]
  apply int_le_of_sub_ofNat (k := k1 * k2)
  rw [int_sub_zero]; rfl

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  apply int_le_of_sub_nonneg
  have h1 : c * b - c * a = c * (b - a) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | _ => c
    exact poly_eq env (.sub (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0)))
                      (.mul (.var 2) (.sub (.var 1) (.var 0))) rfl
  rw [h1]
  exact int_mul_nonneg hc (int_nonneg_of_sub_le hab)

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc hab

theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  apply int_le_of_sub_nonneg
  have h1 : (b + d) - (a + c) = (b - a) + (d - c) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
    exact poly_eq env (.sub (.add (.var 1) (.var 3)) (.add (.var 0) (.var 2)))
                      (.add (.sub (.var 1) (.var 0)) (.sub (.var 3) (.var 2))) rfl
  rw [h1]
  exact int_add_nonneg (int_nonneg_of_sub_le hab) (int_nonneg_of_sub_le hcd)

theorem int_add_lt_add_of_lt_of_le {a b c d : Int} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  apply int_lt_of_sub_pos
  have h1 : (b + d) - (a + c) = (b - a) + (d - c) := by
    let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
    exact poly_eq env (.sub (.add (.var 1) (.var 3)) (.add (.var 0) (.var 2)))
                      (.add (.sub (.var 1) (.var 0)) (.sub (.var 3) (.var 2))) rfl
  rw [h1]
  exact int_add_pos_of_pos_of_nonneg (int_pos_of_sub_lt hab) (int_nonneg_of_sub_le hcd)

theorem int_mul_left_cancel_pos {k a b : Int} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  rcases int_lt_or_le a b with hab | hba
  · exfalso
    have hp : 0 < k * (b - a) := int_mul_pos hk (int_pos_of_sub_lt hab)
    have h0 : k * (b - a) = 0 := by
      have heq : k * (b - a) = k * b - k * a := by
        let env : Nat → Int := fun | 0 => k | 1 => a | _ => b
        exact poly_eq env (.mul (.var 0) (.sub (.var 2) (.var 1)))
                          (.sub (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1))) rfl
      rw [heq, h, int_sub_self]
    rw [h0] at hp
    exact int_not_lt_of_le (int_le_refl 0) hp
  · rcases int_lt_or_le b a with hbaLt | habLe
    · exfalso
      have hp : 0 < k * (a - b) := int_mul_pos hk (int_pos_of_sub_lt hbaLt)
      have h0 : k * (a - b) = 0 := by
        have heq : k * (a - b) = k * a - k * b := by
          let env : Nat → Int := fun | 0 => k | 1 => a | _ => b
          exact poly_eq env (.mul (.var 0) (.sub (.var 1) (.var 2)))
                            (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl
        rw [heq, h, int_sub_self]
      rw [h0] at hp
      exact int_not_lt_of_le (int_le_refl 0) hp
    · exact int_le_antisymm habLe hba

theorem int_le_of_mul_le_mul_left_pos {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  rcases int_lt_or_le b a with hlt | hle
  · exfalso
    have hp : 0 < k * (a - b) := int_mul_pos hk (int_pos_of_sub_lt hlt)
    have hnn : 0 ≤ k * (b - a) := by
      have heq : k * (b - a) = k * b - k * a := by
        let env : Nat → Int := fun | 0 => k | 1 => a | _ => b
        exact poly_eq env (.mul (.var 0) (.sub (.var 2) (.var 1)))
                          (.sub (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 1))) rfl
      rw [heq]
      exact int_nonneg_of_sub_le h
    have hsum : 0 < k * (a - b) + k * (b - a) := int_add_pos_of_pos_of_nonneg hp hnn
    have h0 : k * (a - b) + k * (b - a) = 0 := by
      let env : Nat → Int := fun | 0 => k | 1 => a | _ => b
      exact poly_eq env (.add (.mul (.var 0) (.sub (.var 1) (.var 2))) (.mul (.var 0) (.sub (.var 2) (.var 1)))) (.lit 0) rfl
    rw [h0] at hsum
    exact int_not_lt_of_le (int_le_refl 0) hsum
  · exact hle

theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := int_le_trans ha hab
  exact int_le_trans (int_mul_le_mul_of_nonneg_left ha hab) (int_mul_le_mul_of_nonneg_right hb hab)

theorem int_sq_lt_sq {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hba : 0 < b - a := int_pos_of_sub_lt hab
  have hsum : 0 < b + a := int_add_pos_of_pos_of_nonneg (int_lt_of_le_of_lt ha hab) ha
  apply int_lt_of_sub_pos
  have heq : b * b - a * a = (b - a) * (b + a) := by
    let env : Nat → Int := fun | 0 => a | _ => b
    exact poly_eq env (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
                      (.mul (.sub (.var 1) (.var 0)) (.add (.var 1) (.var 0))) rfl
  rw [heq]
  exact int_mul_pos hba hsum

theorem int_le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases int_lt_or_le b a with hlt | hle
  · exfalso
    exact int_not_lt_of_le h (int_sq_lt_sq hb hlt)
  · exact hle

theorem int_neg_sq (a : Int) : (-a) * (-a) = a * a := by
  let env : Nat → Int := fun _ => a
  exact poly_eq env (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.var 0) (.var 0)) rfl

-- Exact NonnegSqrt5 (x + y*sqrt(5) >= 0) Ordered Semiring (Zero Axioms!)
def NonnegSqrt5 (x y : Int) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∨
  (0 ≤ x ∧ y ≤ 0 ∧ 5 * (y * y) ≤ x * x) ∨
  (x ≤ 0 ∧ 0 ≤ y ∧ x * x ≤ 5 * (y * y))

theorem nonnegSqrt5_total (x y : Int) : NonnegSqrt5 x y ∨ NonnegSqrt5 (-x) (-y) := by
  rcases int_le_total 0 x with hx | hx
  · rcases int_le_total 0 y with hy | hy
    · exact Or.inl (Or.inl ⟨hx, hy⟩)
    · rcases int_le_total (5 * (y * y)) (x * x) with hsq | hsq
      · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, hsq⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
        · have h1 := int_neg_le_neg hx; rw [int_neg_zero] at h1; exact h1
        · have h1 := int_neg_le_neg hy; rw [int_neg_zero] at h1; exact h1
        · rw [int_neg_sq, int_neg_sq]; exact hsq
  · rcases int_le_total 0 y with hy | hy
    · rcases int_le_total (x * x) (5 * (y * y)) with hsq | hsq
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, hsq⟩))
      · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
        · have h1 := int_neg_le_neg hx; rw [int_neg_zero] at h1; exact h1
        · have h1 := int_neg_le_neg hy; rw [int_neg_zero] at h1; exact h1
        · rw [int_neg_sq, int_neg_sq]; exact hsq
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · have h1 := int_neg_le_neg hx; rw [int_neg_zero] at h1; exact h1
      · have h1 := int_neg_le_neg hy; rw [int_neg_zero] at h1; exact h1

theorem nonnegSqrt5_scale_nonneg {k x y : Int} (hk : 0 ≤ k) (h : NonnegSqrt5 x y) :
    NonnegSqrt5 (k * x) (k * y) := by
  have hk2 : 0 ≤ k * k := int_sq_nonneg k
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy, hsq⟩ | ⟨hx, hy, hsq⟩
  · exact Or.inl ⟨int_mul_nonneg hk hx, int_mul_nonneg hk hy⟩
  · refine Or.inr (Or.inl ⟨int_mul_nonneg hk hx, ?_, ?_⟩)
    · have h1 := int_mul_le_mul_of_nonneg_left hk hy; rw [int_mul_zero] at h1; exact h1
    · have h1 := int_mul_le_mul_of_nonneg_left hk2 hsq
      have hl : 5 * (k * y * (k * y)) = k * k * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      have hr : k * x * (k * x) = k * k * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
      rw [hl, hr]; exact h1
  · refine Or.inr (Or.inr ⟨?_, int_mul_nonneg hk hy, ?_⟩)
    · have h1 := int_mul_le_mul_of_nonneg_left hk hx; rw [int_mul_zero] at h1; exact h1
    · have h1 := int_mul_le_mul_of_nonneg_left hk2 hsq
      have hl : k * x * (k * x) = k * k * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
      have hr : 5 * (k * y * (k * y)) = k * k * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      rw [hl, hr]; exact h1

theorem nonnegSqrt5_of_scale_pos {k x y : Int} (hk : 0 < k) (h : NonnegSqrt5 (k * x) (k * y)) :
    NonnegSqrt5 x y := by
  have hk2 : 0 < k * k := int_mul_pos hk hk
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy, hsq⟩ | ⟨hx, hy, hsq⟩
  · refine Or.inl ⟨?_, ?_⟩
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hx
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hy
  · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hx
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hy
    · apply int_le_of_mul_le_mul_left_pos hk2
      have hl : 5 * (k * y * (k * y)) = k * k * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      have hr : k * x * (k * x) = k * k * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
      rw [← hl, ← hr]; exact hsq
  · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hx
    · apply int_le_of_mul_le_mul_left_pos hk; rw [int_mul_zero]; exact hy
    · apply int_le_of_mul_le_mul_left_pos hk2
      have hl : k * x * (k * x) = k * k * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
      have hr : 5 * (k * y * (k * y)) = k * k * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      rw [← hl, ← hr]; exact hsq

theorem nonnegSqrt5_mul_sqrt5_nonneg {k x y : Int} (hk : 0 ≤ k) (h : NonnegSqrt5 x y) :
    NonnegSqrt5 (5 * k * y) (k * x) := by
  have h5 : (0 : Int) ≤ 5 := int_le_of_sub_ofNat (k := 5) rfl
  have h5k : 0 ≤ 5 * k := int_mul_nonneg h5 hk
  have h5k2 : 0 ≤ 5 * (k * k) := int_mul_nonneg h5 (int_sq_nonneg k)
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy, hsq⟩ | ⟨hx, hy, hsq⟩
  · exact Or.inl ⟨int_mul_nonneg h5k hy, int_mul_nonneg hk hx⟩
  · refine Or.inr (Or.inr ⟨?_, int_mul_nonneg hk hx, ?_⟩)
    · have h1 := int_mul_le_mul_of_nonneg_left h5k hy; rw [int_mul_zero] at h1; exact h1
    · have h1 := int_mul_le_mul_of_nonneg_left h5k2 hsq
      have hl : 5 * k * y * (5 * k * y) = 5 * (k * k) * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                          (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      have hr : 5 * (k * x * (k * x)) = 5 * (k * k) * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))) rfl
      rw [hl, hr]; exact h1
  · refine Or.inr (Or.inl ⟨int_mul_nonneg h5k hy, ?_, ?_⟩)
    · have h1 := int_mul_le_mul_of_nonneg_left hk hx; rw [int_mul_zero] at h1; exact h1
    · have h1 := int_mul_le_mul_of_nonneg_left h5k2 hsq
      have hl : 5 * (k * x * (k * x)) = 5 * (k * k) * (x * x) := by
        let env : Nat → Int := fun | 0 => k | _ => x
        exact poly_eq env (.mul (.lit 5) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                          (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))) rfl
      have hr : 5 * k * y * (5 * k * y) = 5 * (k * k) * (5 * (y * y)) := by
        let env : Nat → Int := fun | 0 => k | _ => y
        exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                          (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
      rw [hl, hr]; exact h1

-- Core AM-GM helper: for nonneg b1, b2 with a1^2 <= 5*b1^2 and a2^2 <= 5*b2^2, (a1+a2)^2 <= 5*(b1+b2)^2
theorem sqrt5_sum_le {a1 a2 b1 b2 : Int}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (h1 : a1 * a1 ≤ 5 * (b1 * b1)) (h2 : a2 * a2 ≤ 5 * (b2 * b2)) :
    (a1 + a2) * (a1 + a2) ≤ 5 * ((b1 + b2) * (b1 + b2)) := by
  have hprod : (a1 * a2) * (a1 * a2) ≤ (5 * b1 * b2) * (5 * b1 * b2) := by
    have hmul := int_le_trans (int_mul_le_mul_of_nonneg_left (int_sq_nonneg a1) h2)
                              (int_mul_le_mul_of_nonneg_right (int_mul_nonneg (int_le_of_sub_ofNat (a := 0) (b := 5) (k := 5) rfl) (int_sq_nonneg b2)) h1)
    have hl : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
      let env : Nat → Int := fun | 0 => a1 | _ => a2
      exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    have hr : (5 * b1 * b2) * (5 * b1 * b2) = (5 * (b1 * b1)) * (5 * (b2 * b2)) := by
      let env : Nat → Int := fun | 0 => b1 | _ => b2
      exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                        (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
    rw [hl, hr]; exact hmul
  have hcross : a1 * a2 ≤ 5 * b1 * b2 :=
    int_le_of_sq_le_sq (int_mul_nonneg (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) hb1) hb2) hprod
  have h2cross : 2 * (a1 * a2) ≤ 2 * (5 * b1 * b2) :=
    int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 2) rfl) hcross
  have htot := int_add_le_add (int_add_le_add h1 h2) h2cross
  have hl : (a1 + a2) * (a1 + a2) = (a1 * a1 + a2 * a2) + 2 * (a1 * a2) := by
    let env : Nat → Int := fun | 0 => a1 | _ => a2
    exact poly_eq env (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 1)))) rfl
  have hr : 5 * ((b1 + b2) * (b1 + b2)) = (5 * (b1 * b1) + 5 * (b2 * b2)) + 2 * (5 * b1 * b2) := by
    let env : Nat → Int := fun | 0 => b1 | _ => b2
    exact poly_eq env (.mul (.lit 5) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
                      (.add (.add (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
                            (.mul (.lit 2) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))) rfl
  rw [hl, hr]; exact htot

theorem sqrt5_sum_ge {a1 a2 b1 b2 : Int}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (h1 : 5 * (b1 * b1) ≤ a1 * a1) (h2 : 5 * (b2 * b2) ≤ a2 * a2) :
    5 * ((b1 + b2) * (b1 + b2)) ≤ (a1 + a2) * (a1 + a2) := by
  have hprod : (5 * b1 * b2) * (5 * b1 * b2) ≤ (a1 * a2) * (a1 * a2) := by
    have hmul := int_le_trans (int_mul_le_mul_of_nonneg_left (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) (int_sq_nonneg b1)) h2)
                              (int_mul_le_mul_of_nonneg_right (int_sq_nonneg a2) h1)
    have hl : (5 * b1 * b2) * (5 * b1 * b2) = (5 * (b1 * b1)) * (5 * (b2 * b2)) := by
      let env : Nat → Int := fun | 0 => b1 | _ => b2
      exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                        (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
    have hr : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
      let env : Nat → Int := fun | 0 => a1 | _ => a2
      exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    rw [hl, hr]; exact hmul
  have hcross : 5 * b1 * b2 ≤ a1 * a2 :=
    int_le_of_sq_le_sq (int_mul_nonneg ha1 ha2) hprod
  have h2cross : 2 * (5 * b1 * b2) ≤ 2 * (a1 * a2) :=
    int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 2) rfl) hcross
  have htot := int_add_le_add (int_add_le_add h1 h2) h2cross
  have hl : 5 * ((b1 + b2) * (b1 + b2)) = (5 * (b1 * b1) + 5 * (b2 * b2)) + 2 * (5 * b1 * b2) := by
    let env : Nat → Int := fun | 0 => b1 | _ => b2
    exact poly_eq env (.mul (.lit 5) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
                      (.add (.add (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
                            (.mul (.lit 2) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))) rfl
  have hr : (a1 + a2) * (a1 + a2) = (a1 * a1 + a2 * a2) + 2 * (a1 * a2) := by
    let env : Nat → Int := fun | 0 => a1 | _ => a2
    exact poly_eq env (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 1)))) rfl
  rw [hl, hr]; exact htot

theorem sqrt5_sum_lt_of_lt_le {a1 a2 b1 b2 : Int}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (h1 : a1 * a1 < 5 * (b1 * b1)) (h2 : a2 * a2 ≤ 5 * (b2 * b2)) :
    (a1 + a2) * (a1 + a2) < 5 * ((b1 + b2) * (b1 + b2)) := by
  have h1le : a1 * a1 ≤ 5 * (b1 * b1) := int_le_of_lt h1
  have hprod : (a1 * a2) * (a1 * a2) ≤ (5 * b1 * b2) * (5 * b1 * b2) := by
    have hmul := int_le_trans (int_mul_le_mul_of_nonneg_left (int_sq_nonneg a1) h2)
                              (int_mul_le_mul_of_nonneg_right (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) (int_sq_nonneg b2)) h1le)
    have hl : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
      let env : Nat → Int := fun | 0 => a1 | _ => a2
      exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    have hr : (5 * b1 * b2) * (5 * b1 * b2) = (5 * (b1 * b1)) * (5 * (b2 * b2)) := by
      let env : Nat → Int := fun | 0 => b1 | _ => b2
      exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                        (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
    rw [hl, hr]; exact hmul
  have hcross : a1 * a2 ≤ 5 * b1 * b2 :=
    int_le_of_sq_le_sq (int_mul_nonneg (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) hb1) hb2) hprod
  have h2cross : 2 * (a1 * a2) ≤ 2 * (5 * b1 * b2) :=
    int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 2) rfl) hcross
  have htot := int_add_lt_add_of_lt_of_le (int_add_lt_add_of_lt_of_le h1 h2) h2cross
  have hl : (a1 + a2) * (a1 + a2) = (a1 * a1 + a2 * a2) + 2 * (a1 * a2) := by
    let env : Nat → Int := fun | 0 => a1 | _ => a2
    exact poly_eq env (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 1)))) rfl
  have hr : 5 * ((b1 + b2) * (b1 + b2)) = (5 * (b1 * b1) + 5 * (b2 * b2)) + 2 * (5 * b1 * b2) := by
    let env : Nat → Int := fun | 0 => b1 | _ => b2
    exact poly_eq env (.mul (.lit 5) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
                      (.add (.add (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
                            (.mul (.lit 2) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))) rfl
  rw [hl, hr]; exact htot

theorem sqrt5_sum_gt_of_gt_ge {a1 a2 b1 b2 : Int}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (h1 : 5 * (b1 * b1) < a1 * a1) (h2 : 5 * (b2 * b2) ≤ a2 * a2) :
    5 * ((b1 + b2) * (b1 + b2)) < (a1 + a2) * (a1 + a2) := by
  have h1le : 5 * (b1 * b1) ≤ a1 * a1 := int_le_of_lt h1
  have hprod : (5 * b1 * b2) * (5 * b1 * b2) ≤ (a1 * a2) * (a1 * a2) := by
    have hmul := int_le_trans (int_mul_le_mul_of_nonneg_left (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) (int_sq_nonneg b1)) h2)
                              (int_mul_le_mul_of_nonneg_right (int_sq_nonneg a2) h1le)
    have hl : (5 * b1 * b2) * (5 * b1 * b2) = (5 * (b1 * b1)) * (5 * (b2 * b2)) := by
      let env : Nat → Int := fun | 0 => b1 | _ => b2
      exact poly_eq env (.mul (.mul (.mul (.lit 5) (.var 0)) (.var 1)) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))
                        (.mul (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1)))) rfl
    have hr : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
      let env : Nat → Int := fun | 0 => a1 | _ => a2
      exact poly_eq env (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    rw [hl, hr]; exact hmul
  have hcross : 5 * b1 * b2 ≤ a1 * a2 :=
    int_le_of_sq_le_sq (int_mul_nonneg ha1 ha2) hprod
  have h2cross : 2 * (5 * b1 * b2) ≤ 2 * (a1 * a2) :=
    int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 2) rfl) hcross
  have htot := int_add_lt_add_of_lt_of_le (int_add_lt_add_of_lt_of_le h1 h2) h2cross
  have hl : 5 * ((b1 + b2) * (b1 + b2)) = (5 * (b1 * b1) + 5 * (b2 * b2)) + 2 * (5 * b1 * b2) := by
    let env : Nat → Int := fun | 0 => b1 | _ => b2
    exact poly_eq env (.mul (.lit 5) (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
                      (.add (.add (.mul (.lit 5) (.mul (.var 0) (.var 0))) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
                            (.mul (.lit 2) (.mul (.mul (.lit 5) (.var 0)) (.var 1)))) rfl
  have hr : (a1 + a2) * (a1 + a2) = (a1 * a1 + a2 * a2) + 2 * (a1 * a2) := by
    let env : Nat → Int := fun | 0 => a1 | _ => a2
    exact poly_eq env (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.lit 2) (.mul (.var 0) (.var 1)))) rfl
  rw [hl, hr]; exact htot

theorem nonnegSqrt5_not_neg_strict {x y : Int} (h : NonnegSqrt5 x y) :
    ¬ (x ≤ 0 ∧ y ≤ 0 ∧ (x < 0 ∨ y < 0)) := by
  intro ⟨hx, hy, hlt⟩
  rcases h with ⟨hx0, hy0⟩ | ⟨hx0, _, hsq⟩ | ⟨_, hy0, hsq⟩
  · rcases hlt with hxl | hyl
    · exact int_not_lt_of_le hx0 hxl
    · exact int_not_lt_of_le hy0 hyl
  · have hxEq : x = 0 := int_le_antisymm hx hx0
    rw [hxEq, int_mul_zero] at hsq
    rcases hlt with hxl | hyl
    · rw [hxEq] at hxl; exact int_not_lt_of_le (int_le_refl 0) hxl
    · have hny : 0 < -y := by
        have h1 := int_pos_of_sub_lt hyl
        have h2 : 0 - y = -y := by
          let env : Nat → Int := fun _ => y
          exact poly_eq env (.sub (.lit 0) (.var 0)) (.neg (.var 0)) rfl
        rw [h2] at h1; exact h1
      have hpos : 0 < 5 * (y * y) := by
        rw [← int_neg_sq y]
        exact int_mul_pos (int_lt_of_sub_succ (k := 4) rfl) (int_mul_pos hny hny)
      exact int_not_lt_of_le hsq hpos
  · have hyEq : y = 0 := int_le_antisymm hy hy0
    rw [hyEq, int_mul_zero, int_mul_zero] at hsq
    rcases hlt with hxl | hyl
    · have hnx : 0 < -x := by
        have h1 := int_pos_of_sub_lt hxl
        have h2 : 0 - x = -x := by
          let env : Nat → Int := fun _ => x
          exact poly_eq env (.sub (.lit 0) (.var 0)) (.neg (.var 0)) rfl
        rw [h2] at h1; exact h1
      have hpos : 0 < x * x := by
        rw [← int_neg_sq x]; exact int_mul_pos hnx hnx
      exact int_not_lt_of_le hsq hpos
    · rw [hyEq] at hyl; exact int_not_lt_of_le (int_le_refl 0) hyl

theorem nonnegSqrt5_add_mixed {a c b d : Int}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h1 : 5 * (c * c) ≤ a * a) (h2 : b * b ≤ 5 * (d * d)) :
    NonnegSqrt5 (a - b) (d - c) := by
  rcases int_le_total b a with hba | hab
  · have htx : 0 ≤ a - b := int_nonneg_of_sub_le hba
    rcases int_le_total c d with hcd | hdc
    · exact Or.inl ⟨htx, int_nonneg_of_sub_le hcd⟩
    · have hty : d - c ≤ 0 := by
        have h1 := int_neg_le_neg (int_nonneg_of_sub_le hdc)
        rw [int_neg_zero] at h1
        have h2 : -(c - d) = d - c := by
          let env : Nat → Int := fun | 0 => c | _ => d
          exact poly_eq env (.neg (.sub (.var 0) (.var 1))) (.sub (.var 1) (.var 0)) rfl
        rw [h2] at h1; exact h1
      refine Or.inr (Or.inl ⟨htx, hty, ?_⟩)
      rcases int_lt_or_le ((a - b) * (a - b)) (5 * ((d - c) * (d - c))) with hlt | hle
      · exfalso
        have hcd0 : 0 ≤ c - d := int_nonneg_of_sub_le hdc
        have hsq : (d - c) * (d - c) = (c - d) * (c - d) := by
          let env : Nat → Int := fun | 0 => c | _ => d
          exact poly_eq env (.mul (.sub (.var 1) (.var 0)) (.sub (.var 1) (.var 0)))
                            (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) rfl
        rw [hsq] at hlt
        have hcontra := sqrt5_sum_lt_of_lt_le hcd0 hd hlt h2
        have haEq : (a - b) + b = a := by
          let env : Nat → Int := fun | 0 => a | _ => b
          exact poly_eq env (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
        have hcEq : (c - d) + d = c := by
          let env : Nat → Int := fun | 0 => c | _ => d
          exact poly_eq env (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
        rw [haEq, hcEq] at hcontra
        exact int_not_lt_of_le h1 hcontra
      · exact hle
  · have htx : a - b ≤ 0 := by
      have h1 := int_neg_le_neg (int_nonneg_of_sub_le hab)
      rw [int_neg_zero] at h1
      have h2 : -(b - a) = a - b := by
        let env : Nat → Int := fun | 0 => a | _ => b
        exact poly_eq env (.neg (.sub (.var 1) (.var 0))) (.sub (.var 0) (.var 1)) rfl
      rw [h2] at h1; exact h1
    rcases int_le_total c d with hcd | hdc
    · have hty : 0 ≤ d - c := int_nonneg_of_sub_le hcd
      refine Or.inr (Or.inr ⟨htx, hty, ?_⟩)
      rcases int_lt_or_le (5 * ((d - c) * (d - c))) ((a - b) * (a - b)) with hlt | hle
      · exfalso
        have hba0 : 0 ≤ b - a := int_nonneg_of_sub_le hab
        have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by
          let env : Nat → Int := fun | 0 => a | _ => b
          exact poly_eq env (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
                            (.mul (.sub (.var 1) (.var 0)) (.sub (.var 1) (.var 0))) rfl
        rw [hsq] at hlt
        have hcontra := sqrt5_sum_gt_of_gt_ge hba0 ha hlt h1
        have hbEq : (b - a) + a = b := by
          let env : Nat → Int := fun | 0 => a | _ => b
          exact poly_eq env (.add (.sub (.var 1) (.var 0)) (.var 0)) (.var 1) rfl
        have hdEq : (d - c) + c = d := by
          let env : Nat → Int := fun | 0 => c | _ => d
          exact poly_eq env (.add (.sub (.var 1) (.var 0)) (.var 0)) (.var 1) rfl
        rw [hbEq, hdEq] at hcontra
        exact int_not_lt_of_le h2 hcontra
      · exact hle
    · -- a <= b and d <= c, yet 5*c^2 <= a^2 <= b^2 <= 5*d^2 <= 5*c^2 => a=b and c=d!
      have ha2b2 : a * a ≤ b * b := int_sq_le_sq ha hab
      have hd2c2 : 5 * (d * d) ≤ 5 * (c * c) :=
        int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 5) rfl) (int_sq_le_sq hd hdc)
      have h5c_le_b : 5 * (c * c) ≤ b * b := int_le_trans h1 ha2b2
      have h5c_le_5d : 5 * (c * c) ≤ 5 * (d * d) := int_le_trans h5c_le_b h2
      have h5eq : 5 * (c * c) = 5 * (d * d) := int_le_antisymm h5c_le_5d hd2c2
      have hceq : c = d := int_le_antisymm (int_le_of_sq_le_sq hd (int_le_of_mul_le_mul_left_pos (int_lt_of_sub_succ (k := 4) rfl) (by rw [h5eq]; exact int_le_refl _))) hdc
      have haeq : a = b := by
        have hb2a2 : b * b ≤ a * a := int_le_trans h2 (by rw [← h5eq]; exact h1)
        exact int_le_antisymm hab (int_le_of_sq_le_sq ha hb2a2)
      rw [haeq, hceq, int_sub_self, int_sub_self]
      exact Or.inl ⟨int_le_refl 0, int_le_refl 0⟩

theorem nonnegSqrt5_add_pos_mixed {x1 y1 x2 y2 : Int}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (h2 : NonnegSqrt5 x2 y2) :
    NonnegSqrt5 (x1 + x2) (y1 + y2) := by
  rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hsq2⟩ | ⟨hx2, hy2, hsq2⟩
  · exact Or.inl ⟨int_add_nonneg hx1 hx2, int_add_nonneg hy1 hy2⟩
  · have hny2 : 0 ≤ -y2 := by
      have h1 := int_neg_le_neg hy2; rw [int_neg_zero] at h1; exact h1
    have h1 : 5 * ((-y2) * (-y2)) ≤ (x1 + x2) * (x1 + x2) := by
      rw [int_neg_sq]
      exact int_le_trans hsq2 (int_sq_le_sq hx2 (by
        have heq := int_add_le_add hx1 (int_le_refl x2)
        rw [int_zero_add] at heq; exact heq))
    have hmix := nonnegSqrt5_add_mixed (int_add_nonneg hx1 hx2) hy1 h1
      (by rw [int_mul_zero]; exact int_mul_nonneg (int_le_of_sub_ofNat (a := 0) (b := 5) (k := 5) rfl) (int_sq_nonneg y1))
    have heq1 : (x1 + x2) - 0 = x1 + x2 := int_sub_zero _
    have heq2 : y1 - (-y2) = y1 + y2 := by
      let env : Nat → Int := fun | 0 => y1 | _ => y2
      exact poly_eq env (.sub (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1)) rfl
    rw [heq1, heq2] at hmix; exact hmix
  · have hnx2 : 0 ≤ -x2 := by
      have h1 := int_neg_le_neg hx2; rw [int_neg_zero] at h1; exact h1
    have h2' : (-x2) * (-x2) ≤ 5 * ((y1 + y2) * (y1 + y2)) := by
      rw [int_neg_sq]
      exact int_le_trans hsq2 (int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (a := 0) (b := 5) (k := 5) rfl)
        (int_sq_le_sq hy2 (by
          have heq := int_add_le_add hy1 (int_le_refl y2)
          rw [int_zero_add] at heq; exact heq)))
    have hmix := nonnegSqrt5_add_mixed hx1 (int_add_nonneg hy1 hy2)
      (by rw [int_mul_zero, int_mul_zero]; exact int_sq_nonneg x1) h2'
    have heq1 : x1 - (-x2) = x1 + x2 := by
      let env : Nat → Int := fun | 0 => x1 | _ => x2
      exact poly_eq env (.sub (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1)) rfl
    have heq2 : (y1 + y2) - 0 = y1 + y2 := int_sub_zero _
    rw [heq1, heq2] at hmix; exact hmix

theorem nonnegSqrt5_add {x1 y1 x2 y2 : Int} (h1 : NonnegSqrt5 x1 y1) (h2 : NonnegSqrt5 x2 y2) :
    NonnegSqrt5 (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hsq1⟩ | ⟨hx1, hy1, hsq1⟩
  · exact nonnegSqrt5_add_pos_mixed hx1 hy1 h2
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hsq2⟩ | ⟨hx2, hy2, hsq2⟩
    · rw [int_add_comm x1 x2, int_add_comm y1 y2]
      exact nonnegSqrt5_add_pos_mixed hx2 hy2 (Or.inr (Or.inl ⟨hx1, hy1, hsq1⟩))
    · have hny1 : 0 ≤ -y1 := by have t := int_neg_le_neg hy1; rw [int_neg_zero] at t; exact t
      have hny2 : 0 ≤ -y2 := by have t := int_neg_le_neg hy2; rw [int_neg_zero] at t; exact t
      refine Or.inr (Or.inl ⟨int_add_nonneg hx1 hx2, ?_, ?_⟩)
      · have t := int_add_le_add hy1 hy2; rw [int_add_zero] at t; exact t
      · rw [← int_neg_sq y1] at hsq1
        rw [← int_neg_sq y2] at hsq2
        have hs := sqrt5_sum_ge hx1 hx2 hsq1 hsq2
        have hny : (-y1 + -y2) * (-y1 + -y2) = (y1 + y2) * (y1 + y2) := by
          let env : Nat → Int := fun | 0 => y1 | _ => y2
          exact poly_eq env (.mul (.add (.neg (.var 0)) (.neg (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))))
                            (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) rfl
        rw [hny] at hs; exact hs
    · rw [← int_neg_sq y1] at hsq1
      rw [← int_neg_sq x2] at hsq2
      have hmix := nonnegSqrt5_add_mixed hx1 hy2 hsq1 hsq2
      have heq1 : x1 - (-x2) = x1 + x2 := by
        let env : Nat → Int := fun | 0 => x1 | _ => x2
        exact poly_eq env (.sub (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1)) rfl
      have heq2 : y2 - (-y1) = y1 + y2 := by
        let env : Nat → Int := fun | 0 => y1 | _ => y2
        exact poly_eq env (.sub (.var 1) (.neg (.var 0))) (.add (.var 0) (.var 1)) rfl
      rw [heq1, heq2] at hmix; exact hmix
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hsq2⟩ | ⟨hx2, hy2, hsq2⟩
    · rw [int_add_comm x1 x2, int_add_comm y1 y2]
      exact nonnegSqrt5_add_pos_mixed hx2 hy2 (Or.inr (Or.inr ⟨hx1, hy1, hsq1⟩))
    · rw [← int_neg_sq x1] at hsq1
      rw [← int_neg_sq y2] at hsq2
      have hmix := nonnegSqrt5_add_mixed hx2 hy1 hsq2 hsq1
      have heq1 : x2 - (-x1) = x1 + x2 := by
        let env : Nat → Int := fun | 0 => x1 | _ => x2
        exact poly_eq env (.sub (.var 1) (.neg (.var 0))) (.add (.var 0) (.var 1)) rfl
      have heq2 : y1 - (-y2) = y1 + y2 := by
        let env : Nat → Int := fun | 0 => y1 | _ => y2
        exact poly_eq env (.sub (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1)) rfl
      rw [heq1, heq2] at hmix; exact hmix
    · have hnx1 : 0 ≤ -x1 := by have t := int_neg_le_neg hx1; rw [int_neg_zero] at t; exact t
      have hnx2 : 0 ≤ -x2 := by have t := int_neg_le_neg hx2; rw [int_neg_zero] at t; exact t
      refine Or.inr (Or.inr ⟨?_, int_add_nonneg hy1 hy2, ?_⟩)
      · have t := int_add_le_add hx1 hx2; rw [int_add_zero] at t; exact t
      · rw [← int_neg_sq x1] at hsq1
        rw [← int_neg_sq x2] at hsq2
        have hs := sqrt5_sum_le hy1 hy2 hsq1 hsq2
        have hnx : (-x1 + -x2) * (-x1 + -x2) = (x1 + x2) * (x1 + x2) := by
          let env : Nat → Int := fun | 0 => x1 | _ => x2
          exact poly_eq env (.mul (.add (.neg (.var 0)) (.neg (.var 1))) (.add (.neg (.var 0)) (.neg (.var 1))))
                            (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) rfl
        rw [hnx] at hs; exact hs

theorem nonnegSqrt5_mul {x1 y1 x2 y2 : Int} (h1 : NonnegSqrt5 x1 y1) (h2 : NonnegSqrt5 x2 y2) :
    NonnegSqrt5 (x1 * x2 + 5 * y1 * y2) (x1 * y2 + y1 * x2) := by
  have brahma : (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) -
      5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
      (x1 * x1 - 5 * (y1 * y1)) * (x2 * x2 - 5 * (y2 * y2)) := by
    let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
    exact poly_eq env
      (.sub (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))
                  (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3))))
            (.mul (.lit 5) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                                 (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
      (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
            (.sub (.mul (.var 2) (.var 2)) (.mul (.lit 5) (.mul (.var 3) (.var 3))))) rfl
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1, hsq1⟩ | ⟨hx1, hy1, hsq1⟩
  · have ha := nonnegSqrt5_scale_nonneg hx1 h2
    have hb := nonnegSqrt5_mul_sqrt5_nonneg hy1 h2
    have hsum := nonnegSqrt5_add ha hb
    have hX : x1 * x2 + 5 * y1 * y2 = x1 * x2 + 5 * y1 * y2 := rfl
    have hY : x1 * y2 + y1 * x2 = x1 * y2 + y1 * x2 := rfl
    exact hsum
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hsq2⟩ | ⟨hx2, hy2, hsq2⟩
    · have ha := nonnegSqrt5_scale_nonneg hx2 (Or.inr (Or.inl ⟨hx1, hy1, hsq1⟩))
      have hb := nonnegSqrt5_mul_sqrt5_nonneg hy2 (Or.inr (Or.inl ⟨hx1, hy1, hsq1⟩))
      have hsum := nonnegSqrt5_add ha hb
      have hX : x2 * x1 + 5 * y2 * y1 = x1 * x2 + 5 * y1 * y2 := by
        let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
        exact poly_eq env (.add (.mul (.var 2) (.var 0)) (.mul (.mul (.lit 5) (.var 3)) (.var 1)))
                          (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3))) rfl
      have hY : x2 * y1 + y2 * x1 = x1 * y2 + y1 * x2 := by
        let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
        exact poly_eq env (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))
                          (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
      rw [hX, hY] at hsum; exact hsum
    · have hny1 : 0 ≤ -y1 := by have t := int_neg_le_neg hy1; rw [int_neg_zero] at t; exact t
      have hny2 : 0 ≤ -y2 := by have t := int_neg_le_neg hy2; rw [int_neg_zero] at t; exact t
      have hX : 0 ≤ x1 * x2 + 5 * y1 * y2 := by
        have hp1 := int_mul_nonneg hx1 hx2
        have hp2 : 0 ≤ 5 * y1 * y2 := by
          have heq : 5 * y1 * y2 = 5 * ((-y1) * (-y2)) := by
            let env : Nat → Int := fun | 0 => y1 | _ => y2
            exact poly_eq env (.mul (.mul (.lit 5) (.var 0)) (.var 1))
                              (.mul (.lit 5) (.mul (.neg (.var 0)) (.neg (.var 1)))) rfl
          rw [heq]
          exact int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) (int_mul_nonneg hny1 hny2)
        exact int_add_nonneg hp1 hp2
      have hY : x1 * y2 + y1 * x2 ≤ 0 := by
        have h1' := int_mul_le_mul_of_nonneg_left hx1 hy2; rw [int_mul_zero] at h1'
        have h2' := int_mul_le_mul_of_nonneg_right hx2 hy1; rw [int_zero_mul] at h2'
        have t := int_add_le_add h1' h2'; rw [int_add_zero] at t; exact t
      have hdiff : 0 ≤ (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) -
          5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) := by
        rw [brahma]
        exact int_mul_nonneg (int_nonneg_of_sub_le hsq1) (int_nonneg_of_sub_le hsq2)
      exact Or.inr (Or.inl ⟨hX, hY, int_le_of_sub_nonneg hdiff⟩)
    · have hny1 : 0 ≤ -y1 := by have t := int_neg_le_neg hy1; rw [int_neg_zero] at t; exact t
      have hnx2 : 0 ≤ -x2 := by have t := int_neg_le_neg hx2; rw [int_neg_zero] at t; exact t
      have hY : 0 ≤ x1 * y2 + y1 * x2 := by
        have hp1 := int_mul_nonneg hx1 hy2
        have hp2 : 0 ≤ y1 * x2 := by
          have heq : y1 * x2 = (-y1) * (-x2) := by
            let env : Nat → Int := fun | 0 => y1 | _ => x2
            exact poly_eq env (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.neg (.var 1))) rfl
          rw [heq]; exact int_mul_nonneg hny1 hnx2
        exact int_add_nonneg hp1 hp2
      have hX : x1 * x2 + 5 * y1 * y2 ≤ 0 := by
        have h1' := int_mul_le_mul_of_nonneg_left hx1 hx2; rw [int_mul_zero] at h1'
        have h2' : 5 * y1 * y2 ≤ 0 := by
          have heq : 5 * y1 * y2 = y1 * (5 * y2) := by
            let env : Nat → Int := fun | 0 => y1 | _ => y2
            exact poly_eq env (.mul (.mul (.lit 5) (.var 0)) (.var 1))
                              (.mul (.var 0) (.mul (.lit 5) (.var 1))) rfl
          rw [heq]
          have t := int_mul_le_mul_of_nonneg_right (int_mul_nonneg (int_le_of_sub_ofNat (a := 0) (b := 5) (k := 5) rfl) hy2) hy1
          rw [int_zero_mul] at t; exact t
        have t := int_add_le_add h1' h2'; rw [int_add_zero] at t; exact t
      have hdiff : 0 ≤ 5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) -
          (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) := by
        have brahma2 : 5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) -
            (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) =
            (x1 * x1 - 5 * (y1 * y1)) * (5 * (y2 * y2) - x2 * x2) := by
          let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
          exact poly_eq env
            (.sub (.mul (.lit 5) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                                       (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
                  (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))
                        (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))))
            (.mul (.sub (.mul (.var 0) (.var 0)) (.mul (.lit 5) (.mul (.var 1) (.var 1))))
                  (.sub (.mul (.lit 5) (.mul (.var 3) (.var 3))) (.mul (.var 2) (.var 2)))) rfl
        rw [brahma2]
        exact int_mul_nonneg (int_nonneg_of_sub_le hsq1) (int_nonneg_of_sub_le hsq2)
      exact Or.inr (Or.inr ⟨hX, hY, int_le_of_sub_nonneg hdiff⟩)
  · rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2, hsq2⟩ | ⟨hx2, hy2, hsq2⟩
    · have ha := nonnegSqrt5_scale_nonneg hx2 (Or.inr (Or.inr ⟨hx1, hy1, hsq1⟩))
      have hb := nonnegSqrt5_mul_sqrt5_nonneg hy2 (Or.inr (Or.inr ⟨hx1, hy1, hsq1⟩))
      have hsum := nonnegSqrt5_add ha hb
      have hX : x2 * x1 + 5 * y2 * y1 = x1 * x2 + 5 * y1 * y2 := by
        let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
        exact poly_eq env (.add (.mul (.var 2) (.var 0)) (.mul (.mul (.lit 5) (.var 3)) (.var 1)))
                          (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3))) rfl
      have hY : x2 * y1 + y2 * x1 = x1 * y2 + y1 * x2 := by
        let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
        exact poly_eq env (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))
                          (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
      rw [hX, hY] at hsum; exact hsum
    · have hnx1 : 0 ≤ -x1 := by have t := int_neg_le_neg hx1; rw [int_neg_zero] at t; exact t
      have hny2 : 0 ≤ -y2 := by have t := int_neg_le_neg hy2; rw [int_neg_zero] at t; exact t
      have hY : 0 ≤ x1 * y2 + y1 * x2 := by
        have hp1 : 0 ≤ x1 * y2 := by
          have heq : x1 * y2 = (-x1) * (-y2) := by
            let env : Nat → Int := fun | 0 => x1 | _ => y2
            exact poly_eq env (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.neg (.var 1))) rfl
          rw [heq]; exact int_mul_nonneg hnx1 hny2
        exact int_add_nonneg hp1 (int_mul_nonneg hy1 hx2)
      have hX : x1 * x2 + 5 * y1 * y2 ≤ 0 := by
        have h1' := int_mul_le_mul_of_nonneg_right hx2 hx1; rw [int_zero_mul] at h1'
        have h2' := int_mul_le_mul_of_nonneg_left (int_mul_nonneg (int_le_of_sub_ofNat (a := 0) (b := 5) (k := 5) rfl) hy1) hy2
        rw [int_mul_zero] at h2'
        have t := int_add_le_add h1' h2'; rw [int_add_zero] at t; exact t
      have hdiff : 0 ≤ 5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) -
          (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) := by
        have brahma3 : 5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) -
            (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) =
            (5 * (y1 * y1) - x1 * x1) * (x2 * x2 - 5 * (y2 * y2)) := by
          let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
          exact poly_eq env
            (.sub (.mul (.lit 5) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                                       (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
                  (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))
                        (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))))
            (.mul (.sub (.mul (.lit 5) (.mul (.var 1) (.var 1))) (.mul (.var 0) (.var 0)))
                  (.sub (.mul (.var 2) (.var 2)) (.mul (.lit 5) (.mul (.var 3) (.var 3))))) rfl
        rw [brahma3]
        exact int_mul_nonneg (int_nonneg_of_sub_le hsq1) (int_nonneg_of_sub_le hsq2)
      exact Or.inr (Or.inr ⟨hX, hY, int_le_of_sub_nonneg hdiff⟩)
    · have hnx1 : 0 ≤ -x1 := by have t := int_neg_le_neg hx1; rw [int_neg_zero] at t; exact t
      have hnx2 : 0 ≤ -x2 := by have t := int_neg_le_neg hx2; rw [int_neg_zero] at t; exact t
      have hX : 0 ≤ x1 * x2 + 5 * y1 * y2 := by
        have hp1 : 0 ≤ x1 * x2 := by
          have heq : x1 * x2 = (-x1) * (-x2) := by
            let env : Nat → Int := fun | 0 => x1 | _ => x2
            exact poly_eq env (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.neg (.var 1))) rfl
          rw [heq]; exact int_mul_nonneg hnx1 hnx2
        exact int_add_nonneg hp1 (int_mul_nonneg (int_mul_nonneg (int_le_of_sub_ofNat (k := 5) rfl) hy1) hy2)
      have hY : x1 * y2 + y1 * x2 ≤ 0 := by
        have h1' := int_mul_le_mul_of_nonneg_right hy2 hx1; rw [int_zero_mul] at h1'
        have h2' := int_mul_le_mul_of_nonneg_left hy1 hx2; rw [int_mul_zero] at h2'
        have t := int_add_le_add h1' h2'; rw [int_add_zero] at t; exact t
      have hdiff : 0 ≤ (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) -
          5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) := by
        have brahma4 : (x1 * x2 + 5 * y1 * y2) * (x1 * x2 + 5 * y1 * y2) -
            5 * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
            (5 * (y1 * y1) - x1 * x1) * (5 * (y2 * y2) - x2 * x2) := by
          let env : Nat → Int := fun | 0 => x1 | 1 => y1 | 2 => x2 | _ => y2
          exact poly_eq env
            (.sub (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3)))
                        (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.lit 5) (.var 1)) (.var 3))))
                  (.mul (.lit 5) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                                       (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
            (.mul (.sub (.mul (.lit 5) (.mul (.var 1) (.var 1))) (.mul (.var 0) (.var 0)))
                  (.sub (.mul (.lit 5) (.mul (.var 3) (.var 3))) (.mul (.var 2) (.var 2)))) rfl
        rw [brahma4]
        exact int_mul_nonneg (int_nonneg_of_sub_le hsq1) (int_nonneg_of_sub_le hsq2)
      exact Or.inr (Or.inl ⟨hX, hY, int_le_of_sub_nonneg hdiff⟩)

-- Exact List, NoDup, countWhere Bijection, & listArgmax Helpers (Zero Axioms!)
theorem list_all_mem {α : Type} {xs : List α} {f : α → Bool}
    (h : xs.all f = true) : ∀ x, x ∈ xs → f x = true := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    change (f a && rest.all f) = true at h
    cases hfa : f a with
    | false => rw [hfa] at h; cases h
    | true =>
      rw [hfa] at h
      intro x hm
      cases hm with
      | head => exact hfa
      | tail _ hmr => exact ih h x hmr

theorem list_mem_all {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ x, x ∈ xs → f x = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (f a && rest.all f) = true
    rw [h a (List.Mem.head _)]
    exact ih (fun x hm => h x (List.Mem.tail a hm))

theorem list_all_chunks5 {α : Type} (a b c d e : List α) (f : α → Bool)
    (h1 : a.all f = true) (h2 : b.all f = true) (h3 : c.all f = true)
    (h4 : d.all f = true) (h5 : e.all f = true) :
    ((((a ++ b) ++ c) ++ d) ++ e).all f = true :=
  list_all_append _ _ f
    (list_all_append _ _ f
      (list_all_append _ _ f
        (list_all_append _ _ f h1 h2) h3) h4) h5

theorem countWhere_chunks5 {α : Type} (a b c d e : List α) (p : α → Bool)
    {n1 n2 n3 n4 n5 total : Nat}
    (h1 : countWhere p a = n1) (h2 : countWhere p b = n2) (h3 : countWhere p c = n3)
    (h4 : countWhere p d = n4) (h5 : countWhere p e = n5)
    (ht : (((n1 + n2) + n3) + n4) + n5 = total) :
    countWhere p ((((a ++ b) ++ c) ++ d) ++ e) = total := by
  rw [countWhere_append, countWhere_append, countWhere_append, countWhere_append,
      h1, h2, h3, h4, h5, ht]

theorem countWhere_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    countWhere p (xs.map f) = countWhere (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (if p (f a) then 1 else 0) + countWhere p (rest.map f) =
           (if p (f a) then 1 else 0) + countWhere (fun x => p (f x)) rest
    rw [ih]

theorem list_all_map {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (p (f a) && (rest.map f).all p) = (p (f a) && rest.all (fun x => p (f x)))
    rw [ih]

theorem list_mem_map_of_mem {α β : Type} (f : α → β) {a : α} {xs : List α} (h : a ∈ xs) :
    f a ∈ xs.map f := by
  induction xs with
  | nil => cases h
  | cons b rest ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hr => exact List.Mem.tail _ (ih hr)

theorem list_mem_of_mem_map {α β : Type} {f : α → β} {y : β} {xs : List α} (h : y ∈ xs.map f) :
    ∃ a, a ∈ xs ∧ f a = y := by
  induction xs with
  | nil => cases h
  | cons b rest ih =>
    cases h with
    | head => exact ⟨b, List.Mem.head _, rfl⟩
    | tail _ hr =>
      rcases ih hr with ⟨a, ha, hfa⟩
      exact ⟨a, List.Mem.tail _ ha, hfa⟩

theorem list_mem_append_left {α : Type} {a : α} {xs : List α} (ys : List α) (h : a ∈ xs) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => cases h
  | cons b rest ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hr => exact List.Mem.tail _ (ih hr)

theorem list_mem_append_right {α : Type} {a : α} (xs : List α) {ys : List α} (h : a ∈ ys) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

theorem list_mem_append_elim {α : Type} {a : α} {xs ys : List α} (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons b rest ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hr =>
      rcases ih hr with h1 | h2
      · exact Or.inl (List.Mem.tail _ h1)
      · exact Or.inr h2

inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} (hnot : ¬ (x ∈ xs)) (hrest : NoDup xs) : NoDup (x :: xs)

theorem noDup_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) {xs : List α} (h : NoDup xs) : NoDup (xs.map f) := by
  induction h with
  | nil => exact NoDup.nil
  | @cons x rest hnot _ ih =>
    apply NoDup.cons _ ih
    intro hm
    rcases list_mem_of_mem_map hm with ⟨y, hy, hfy⟩
    exact hnot (hinj y x hfy ▸ hy)

theorem noDup_map_inj_on {α β : Type} (f : α → β) {xs : List α}
    (hinj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) (h : NoDup xs) : NoDup (xs.map f) := by
  induction h with
  | nil => exact NoDup.nil
  | @cons x rest hnot _ ih =>
    apply NoDup.cons _ (ih (fun a b ha hb => hinj a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)))
    intro hm
    rcases list_mem_of_mem_map hm with ⟨y, hy, hfy⟩
    exact hnot (hinj y x (List.Mem.tail _ hy) (List.Mem.head _) hfy ▸ hy)

theorem countWhere_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ xs → p x = q x) : countWhere p xs = countWhere q xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (if p a then 1 else 0) + countWhere p rest = (if q a then 1 else 0) + countWhere q rest
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem noDup_append {α : Type} {xs ys : List α}
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : ∀ a, a ∈ xs → ¬ (a ∈ ys)) : NoDup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x rest hnot _ ih =>
    apply NoDup.cons _ (ih (fun a ha => hdisj a (List.Mem.tail _ ha)))
    intro hm
    rcases list_mem_append_elim hm with h1 | h2
    · exact hnot h1
    · exact hdisj x (List.Mem.head _) h2

def eraseFirst {α : Type} (eqB : α → α → Bool) (target : α) : List α → List α
  | [] => []
  | x :: xs => if eqB x target then xs else x :: eraseFirst eqB target xs

theorem countWhere_eraseFirst {α : Type} (eqB : α → α → Bool)
    (heq_iff : ∀ a b, eqB a b = true ↔ a = b) (p : α → Bool) {a : α} {ys : List α}
    (hm : a ∈ ys) :
    countWhere p ys = (if p a then 1 else 0) + countWhere p (eraseFirst eqB a ys) := by
  induction ys with
  | nil => cases hm
  | cons y rest ih =>
    change (if p y then 1 else 0) + countWhere p rest =
           (if p a then 1 else 0) + countWhere p (if eqB y a then rest else y :: eraseFirst eqB a rest)
    cases hya : eqB y a with
    | true =>
      have hyEq : y = a := (heq_iff y a).mp hya
      rw [hyEq]; rfl
    | false =>
      cases hm with
      | head =>
        exfalso
        have ht : eqB a a = true := (heq_iff a a).mpr rfl
        rw [ht] at hya; cases hya
      | tail _ hmr =>
        change (if p y then 1 else 0) + countWhere p rest =
               (if p a then 1 else 0) + ((if p y then 1 else 0) + countWhere p (eraseFirst eqB a rest))
        rw [ih hmr, nat_add_left_comm]

theorem mem_eraseFirst_iff {α : Type} (eqB : α → α → Bool)
    (heq_iff : ∀ a b, eqB a b = true ↔ a = b) {a x : α} {ys : List α} (hnd : NoDup ys) :
    x ∈ eraseFirst eqB a ys ↔ x ∈ ys ∧ x ≠ a := by
  induction hnd with
  | nil =>
    exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | @cons y rest hnot _ ih =>
    unfold eraseFirst
    cases hya : eqB y a with
    | true =>
      have hyEq : y = a := (heq_iff y a).mp hya
      rw [hyEq] at hnot ⊢
      constructor
      · intro hx
        refine ⟨List.Mem.tail _ hx, ?_⟩
        intro hxa; rw [hxa] at hx; exact hnot hx
      · intro ⟨hx, hne⟩
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ hxr => exact hxr
    | false =>
      have hyNe : y ≠ a := fun h => by
        have ht : eqB y a = true := (heq_iff y a).mpr h
        rw [ht] at hya; cases hya
      constructor
      · intro hx
        cases hx with
        | head => exact ⟨List.Mem.head _, hyNe⟩
        | tail _ hxr =>
          rcases ih.mp hxr with ⟨h1, h2⟩
          exact ⟨List.Mem.tail _ h1, h2⟩
      · intro ⟨hx, hne⟩
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hxr => exact List.Mem.tail _ (ih.mpr ⟨hxr, hne⟩)

theorem noDup_eraseFirst {α : Type} (eqB : α → α → Bool)
    (heq_iff : ∀ a b, eqB a b = true ↔ a = b) {a : α} {ys : List α} (hnd : NoDup ys) :
    NoDup (eraseFirst eqB a ys) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons y rest hnot hrest ih =>
    unfold eraseFirst
    cases hya : eqB y a with
    | true => exact hrest
    | false =>
      apply NoDup.cons _ ih
      intro hm
      exact hnot ((mem_eraseFirst_iff eqB heq_iff hrest).mp hm).1

theorem list_map_append {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change f x :: (rest ++ ys).map f = f x :: (rest.map f ++ ys.map f)
    rw [ih]

theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    change ys.length = 0 + ys.length
    rw [Nat.zero_add]
  | cons x rest ih =>
    change (rest ++ ys).length + 1 = (rest.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (rest.map f).length + 1 = rest.length + 1
    rw [ih]

theorem countWhere_eq_of_noDup_mem_iff {α : Type} (eqB : α → α → Bool)
    (heq_iff : ∀ a b, eqB a b = true ↔ a = b) (p : α → Bool) {xs ys : List α}
    (hx : NoDup xs) (hy : NoDup ys) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    countWhere p xs = countWhere p ys := by
  induction hx generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      exfalso
      have hm : y ∈ ([] : List α) := (hiff y).mpr (List.Mem.head _)
      cases hm
  | @cons x rest hnot _ ih =>
    have hxm : x ∈ ys := (hiff x).mp (List.Mem.head _)
    rw [countWhere_eraseFirst eqB heq_iff p hxm]
    change (if p x then 1 else 0) + countWhere p rest =
           (if p x then 1 else 0) + countWhere p (eraseFirst eqB x ys)
    apply congrArg ((if p x then 1 else 0) + ·)
    apply ih (noDup_eraseFirst eqB heq_iff hy)
    intro a
    constructor
    · intro ha
      apply (mem_eraseFirst_iff eqB heq_iff hy).mpr
      refine ⟨(hiff a).mp (List.Mem.tail _ ha), ?_⟩
      intro hax; rw [hax] at ha; exact hnot ha
    · intro hmem
      rcases (mem_eraseFirst_iff eqB heq_iff hy).mp hmem with ⟨hay, hne⟩
      cases (hiff a).mpr hay with
      | head => exact False.elim (hne rfl)
      | tail _ har => exact har

def listArgmaxAux {α β : Type} (f : α → β) (leB : β → β → Bool) (best : α) : List α → α
  | [] => best
  | x :: xs => listArgmaxAux f leB (if leB (f best) (f x) then x else best) xs

theorem listArgmaxAux_spec {α β : Type} (f : α → β) (leB : β → β → Bool) (le : β → β → Prop)
    (hle_refl : ∀ b, le b b)
    (hle_trans : ∀ a b c, le a b → le b c → le a c)
    (hle_true : ∀ a b, leB a b = true → le a b)
    (hle_false : ∀ a b, leB a b = false → le b a)
    (best : α) : (xs : List α) →
    (listArgmaxAux f leB best xs = best ∨ listArgmaxAux f leB best xs ∈ xs) ∧
    le (f best) (f (listArgmaxAux f leB best xs)) ∧
    ∀ x, x ∈ xs → le (f x) (f (listArgmaxAux f leB best xs))
  | [] => ⟨Or.inl rfl, hle_refl (f best), fun _ hm => nomatch hm⟩
  | y :: rest => by
    have hstep : ∀ (b : Bool), leB (f best) (f y) = b →
        (listArgmaxAux f leB (if b then y else best) rest = best ∨
         listArgmaxAux f leB (if b then y else best) rest ∈ y :: rest) ∧
        le (f best) (f (listArgmaxAux f leB (if b then y else best) rest)) ∧
        ∀ x, x ∈ y :: rest → le (f x) (f (listArgmaxAux f leB (if b then y else best) rest)) := by
      intro b hb
      cases b with
      | true =>
        change (listArgmaxAux f leB y rest = best ∨ listArgmaxAux f leB y rest ∈ y :: rest) ∧
               le (f best) (f (listArgmaxAux f leB y rest)) ∧
               ∀ x, x ∈ y :: rest → le (f x) (f (listArgmaxAux f leB y rest))
        have hby : le (f best) (f y) := hle_true _ _ hb
        rcases listArgmaxAux_spec f leB le hle_refl hle_trans hle_true hle_false y rest with ⟨hmem, hleY, hall⟩
        refine ⟨?_, hle_trans _ _ _ hby hleY, ?_⟩
        · rcases hmem with heq | hm
          · rw [heq]; exact Or.inr (List.Mem.head _)
          · exact Or.inr (List.Mem.tail _ hm)
        · intro x hm
          cases hm with
          | head => exact hleY
          | tail _ hmr => exact hall x hmr
      | false =>
        change (listArgmaxAux f leB best rest = best ∨ listArgmaxAux f leB best rest ∈ y :: rest) ∧
               le (f best) (f (listArgmaxAux f leB best rest)) ∧
               ∀ x, x ∈ y :: rest → le (f x) (f (listArgmaxAux f leB best rest))
        have hyb : le (f y) (f best) := hle_false _ _ hb
        rcases listArgmaxAux_spec f leB le hle_refl hle_trans hle_true hle_false best rest with ⟨hmem, hleB, hall⟩
        refine ⟨?_, hleB, ?_⟩
        · rcases hmem with heq | hm
          · exact Or.inl heq
          · exact Or.inr (List.Mem.tail _ hm)
        · intro x hm
          cases hm with
          | head => exact hle_trans _ _ _ hyb hleB
          | tail _ hmr => exact hall x hmr
    exact hstep (leB (f best) (f y)) rfl

def natHalfPair : Nat → Nat × Bool
  | 0 => (0, true)
  | n + 1 =>
    match natHalfPair n with
    | (q, true) => (q, false)
    | (q, false) => (q + 1, true)

def natEvenB (n : Nat) : Bool := (natHalfPair n).2

def natHalf (n : Nat) : Nat := (natHalfPair n).1

def intHalf : Int → Int
  | Int.ofNat n => Int.ofNat (natHalf n)
  | Int.negSucc n => Int.negSucc (natHalf n)

theorem natHalfPair_spec (n : Nat) :
    (natEvenB n = true → 2 * natHalf n = n) ∧
    (natEvenB n = false → 2 * natHalf n + 1 = n) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun h => by cases h⟩
  | succ k ih =>
    cases h : natHalfPair k with
    | mk q b =>
      cases b with
      | true =>
        have hk : 2 * q = k := by
          have h1 := ih.1
          unfold natEvenB natHalf at h1
          rw [h] at h1
          exact h1 rfl
        have hstep : natHalfPair (k + 1) = (q, false) := by
          unfold natHalfPair; rw [h]
        unfold natEvenB natHalf
        rw [hstep]
        refine ⟨(fun hc => by cases hc), (fun _ => ?_)⟩
        exact congrArg (· + 1) hk
      | false =>
        have hk : 2 * q + 1 = k := by
          have h1 := ih.2
          unfold natEvenB natHalf at h1
          rw [h] at h1
          exact h1 rfl
        have hstep : natHalfPair (k + 1) = (q + 1, true) := by
          unfold natHalfPair; rw [h]
        unfold natEvenB natHalf
        rw [hstep]
        refine ⟨(fun _ => ?_), (fun hc => by cases hc)⟩
        change 2 * (q + 1) = k + 1
        rw [Nat.mul_add]
        exact congrArg (· + 1) hk

theorem nat_two_mul_div2_of_even (n : Nat) (h : natEvenB n = true) : 2 * natHalf n = n :=
  (natHalfPair_spec n).1 h

theorem nat_two_mul_div2_succ_of_odd (n : Nat) (h : natEvenB n = false) : 2 * natHalf n + 1 = n :=
  (natHalfPair_spec n).2 h

theorem int_two_mul_div2_of_even (a : Int)
    (h : (match a with | Int.ofNat n => natEvenB n | Int.negSucc n => !(natEvenB n)) = true) :
    2 * intHalf a = a := by
  cases a with
  | ofNat n =>
    have hn := nat_two_mul_div2_of_even n h
    change Int.ofNat (2 * natHalf n) = Int.ofNat n
    rw [hn]
  | negSucc n =>
    change (!natEvenB n) = true at h
    have hodd : natEvenB n = false := by
      cases hbn : natEvenB n with
      | false => rfl
      | true => rw [hbn] at h; cases h
    have hn := nat_two_mul_div2_succ_of_odd n hodd
    change Int.negOfNat (2 * (natHalf n + 1)) = Int.negSucc n
    have h1 : 2 * (natHalf n + 1) = (2 * natHalf n + 1) + 1 := by
      rw [Nat.mul_add]
    rw [h1, hn]; rfl

-- Generic Pure-Init Commutative Ring Evaluator for PExpr (reuses pnorm/pnormEq; 0 axioms, 10x faster!)
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  sub_eq : ∀ x y, sub x y = add x (neg y)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

def rNatMul {R : Type} (cr : CRing R) : Nat → R → R
  | 0, _ => cr.zero
  | n + 1, x => cr.add (rNatMul cr n x) x

def rIntScale {R : Type} (cr : CRing R) (k : Int) (x : R) : R :=
  match k with
  | Int.ofNat n => rNatMul cr n x
  | Int.negSucc n => cr.neg (rNatMul cr (n + 1) x)

def rOfInt {R : Type} (cr : CRing R) (k : Int) : R :=
  rIntScale cr k cr.one

theorem rAdd_zero {R : Type} (cr : CRing R) (x : R) : cr.add x cr.zero = x := by
  rw [cr.add_comm, cr.zero_add]

theorem rAdd_right_neg {R : Type} (cr : CRing R) (x : R) : cr.add x (cr.neg x) = cr.zero := by
  rw [cr.add_comm, cr.add_left_neg]

theorem rAdd_left_comm {R : Type} (cr : CRing R) (a b c : R) :
    cr.add a (cr.add b c) = cr.add b (cr.add a c) := by
  rw [← cr.add_assoc, cr.add_comm a b, cr.add_assoc]

theorem rAdd_mul {R : Type} (cr : CRing R) (x y z : R) :
    cr.mul (cr.add x y) z = cr.add (cr.mul x z) (cr.mul y z) := by
  rw [cr.mul_comm, cr.mul_add, cr.mul_comm z x, cr.mul_comm z y]

theorem rZero_mul {R : Type} (cr : CRing R) (x : R) : cr.mul cr.zero x = cr.zero := by
  have h1 : cr.add (cr.mul cr.zero x) (cr.mul cr.zero x) = cr.mul cr.zero x := by
    rw [← rAdd_mul, cr.zero_add]
  have h2 := congrArg (cr.add (cr.neg (cr.mul cr.zero x))) h1
  rw [← cr.add_assoc, cr.add_left_neg, cr.zero_add] at h2
  exact h2

theorem rMul_zero {R : Type} (cr : CRing R) (x : R) : cr.mul x cr.zero = cr.zero := by
  rw [cr.mul_comm, rZero_mul]

theorem rNeg_add {R : Type} (cr : CRing R) (x y : R) :
    cr.neg (cr.add x y) = cr.add (cr.neg x) (cr.neg y) := by
  have hsum : cr.add (cr.add x y) (cr.add (cr.neg x) (cr.neg y)) = cr.zero := by
    rw [cr.add_assoc, rAdd_left_comm cr y (cr.neg x) (cr.neg y),
        ← cr.add_assoc, rAdd_right_neg, cr.zero_add, rAdd_right_neg]
  have h2 := congrArg (cr.add (cr.neg (cr.add x y))) hsum
  rw [← cr.add_assoc, cr.add_left_neg, cr.zero_add, rAdd_zero] at h2
  exact h2.symm

theorem rNeg_neg {R : Type} (cr : CRing R) (x : R) : cr.neg (cr.neg x) = x := by
  have h2 := congrArg (cr.add (cr.neg (cr.neg x))) (cr.add_left_neg x)
  rw [← cr.add_assoc, cr.add_left_neg, cr.zero_add, rAdd_zero] at h2
  exact h2.symm

theorem rNeg_zero {R : Type} (cr : CRing R) : cr.neg cr.zero = cr.zero := by
  have h := cr.add_left_neg cr.zero
  rw [rAdd_zero] at h; exact h

theorem rNeg_mul {R : Type} (cr : CRing R) (x y : R) :
    cr.mul (cr.neg x) y = cr.neg (cr.mul x y) := by
  have hsum : cr.add (cr.mul x y) (cr.mul (cr.neg x) y) = cr.zero := by
    rw [← rAdd_mul, rAdd_right_neg, rZero_mul]
  have h2 := congrArg (cr.add (cr.neg (cr.mul x y))) hsum
  rw [← cr.add_assoc, cr.add_left_neg, cr.zero_add, rAdd_zero] at h2
  exact h2

theorem rMul_neg {R : Type} (cr : CRing R) (x y : R) :
    cr.mul x (cr.neg y) = cr.neg (cr.mul x y) := by
  rw [cr.mul_comm, rNeg_mul, cr.mul_comm]

theorem rNatMul_add {R : Type} (cr : CRing R) (m n : Nat) (x : R) :
    rNatMul cr (m + n) x = cr.add (rNatMul cr m x) (rNatMul cr n x) := by
  induction n with
  | zero => change rNatMul cr m x = cr.add (rNatMul cr m x) cr.zero; rw [rAdd_zero]
  | succ k ih =>
    change cr.add (rNatMul cr (m + k) x) x = cr.add (rNatMul cr m x) (cr.add (rNatMul cr k x) x)
    rw [ih, cr.add_assoc]

theorem rNatMul_mul {R : Type} (cr : CRing R) (n : Nat) (x y : R) :
    cr.mul (rNatMul cr n x) y = rNatMul cr n (cr.mul x y) := by
  induction n with
  | zero => exact rZero_mul cr y
  | succ k ih =>
    change cr.mul (cr.add (rNatMul cr k x) x) y = cr.add (rNatMul cr k (cr.mul x y)) (cr.mul x y)
    rw [rAdd_mul, ih]

theorem rNatMul_mul_nat {R : Type} (cr : CRing R) (m n : Nat) (x : R) :
    rNatMul cr (m * n) x = rNatMul cr m (rNatMul cr n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [nat_add_mul, Nat.one_mul, rNatMul_add, ih]; rfl

theorem rIntScale_ofPair {R : Type} (cr : CRing R) (a b : Nat) (x : R) :
    rIntScale cr (ofPair a b) x = cr.add (rNatMul cr a x) (cr.neg (rNatMul cr b x)) := by
  rcases ofPair_canonical a b with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · rw [h2, h1, rNatMul_add]
    change rNatMul cr k x = cr.add (cr.add (rNatMul cr b x) (rNatMul cr k x)) (cr.neg (rNatMul cr b x))
    rw [cr.add_comm (rNatMul cr b x) (rNatMul cr k x), cr.add_assoc, rAdd_right_neg, rAdd_zero]
  · rw [h2, h1, rNatMul_add, rNeg_add]
    change cr.neg (rNatMul cr (k + 1) x) =
           cr.add (rNatMul cr a x) (cr.add (cr.neg (rNatMul cr a x)) (cr.neg (rNatMul cr (k + 1) x)))
    rw [← cr.add_assoc, rAdd_right_neg, cr.zero_add]

theorem rIntScale_add {R : Type} (cr : CRing R) (c1 c2 : Int) (x : R) :
    rIntScale cr (c1 + c2) x = cr.add (rIntScale cr c1 x) (rIntScale cr c2 x) := by
  rw [← ofPair_toPair c1, ← ofPair_toPair c2, ofPair_add, rIntScale_ofPair, rIntScale_ofPair, rIntScale_ofPair,
      rNatMul_add, rNatMul_add, rNeg_add]
  rw [cr.add_assoc, ← cr.add_assoc (rNatMul cr (toPair c2).1 x),
      cr.add_comm (rNatMul cr (toPair c2).1 x) (cr.neg (rNatMul cr (toPair c1).2 x)),
      cr.add_assoc (cr.neg (rNatMul cr (toPair c1).2 x)), ← cr.add_assoc]

theorem rIntScale_neg {R : Type} (cr : CRing R) (c : Int) (x : R) :
    rIntScale cr (-c) x = cr.neg (rIntScale cr c x) := by
  rw [← ofPair_toPair c, ofPair_neg, rIntScale_ofPair, rIntScale_ofPair, rNeg_add, rNeg_neg, cr.add_comm]

theorem rIntScale_mul_left {R : Type} (cr : CRing R) (c : Int) (x y : R) :
    cr.mul (rIntScale cr c x) y = rIntScale cr c (cr.mul x y) := by
  cases c with
  | ofNat n => exact rNatMul_mul cr n x y
  | negSucc n =>
    change cr.mul (cr.neg (rNatMul cr (n + 1) x)) y = cr.neg (rNatMul cr (n + 1) (cr.mul x y))
    rw [rNeg_mul, rNatMul_mul]

theorem rIntScale_mul_coeff {R : Type} (cr : CRing R) (c1 c2 : Int) (x : R) :
    rIntScale cr (c1 * c2) x = rIntScale cr c1 (rIntScale cr c2 x) := by
  cases c1 with
  | ofNat m =>
    cases c2 with
    | ofNat n => exact rNatMul_mul_nat cr m n x
    | negSucc n =>
      change rIntScale cr (Int.negOfNat (m * (n + 1))) x = rNatMul cr m (cr.neg (rNatMul cr (n + 1) x))
      rw [int_negOfNat_eq, ← int_neg_ofNat, rIntScale_neg]
      change cr.neg (rNatMul cr (m * (n + 1)) x) = rNatMul cr m (cr.neg (rNatMul cr (n + 1) x))
      rw [rNatMul_mul_nat]
      have hneg_nat : ∀ k : Nat, ∀ z : R, rNatMul cr k (cr.neg z) = cr.neg (rNatMul cr k z) := by
        intro k z; induction k with
        | zero => exact (rNeg_zero cr).symm
        | succ j ih =>
          change cr.add (rNatMul cr j (cr.neg z)) (cr.neg z) = cr.neg (cr.add (rNatMul cr j z) z)
          rw [ih, rNeg_add]
      exact (hneg_nat m _).symm
  | negSucc m =>
    cases c2 with
    | ofNat n =>
      change rIntScale cr (Int.negOfNat ((m + 1) * n)) x = cr.neg (rNatMul cr (m + 1) (rNatMul cr n x))
      rw [int_negOfNat_eq, ← int_neg_ofNat, rIntScale_neg]
      change cr.neg (rNatMul cr ((m + 1) * n) x) = cr.neg (rNatMul cr (m + 1) (rNatMul cr n x))
      rw [rNatMul_mul_nat]
    | negSucc n =>
      change rNatMul cr ((m + 1) * (n + 1)) x = cr.neg (rNatMul cr (m + 1) (cr.neg (rNatMul cr (n + 1) x)))
      have hneg_nat : ∀ k : Nat, ∀ z : R, rNatMul cr k (cr.neg z) = cr.neg (rNatMul cr k z) := by
        intro k z; induction k with
        | zero => exact (rNeg_zero cr).symm
        | succ j ih =>
          change cr.add (rNatMul cr j (cr.neg z)) (cr.neg z) = cr.neg (cr.add (rNatMul cr j z) z)
          rw [ih, rNeg_add]
      rw [hneg_nat, rNeg_neg, rNatMul_mul_nat]

def reval {R : Type} (cr : CRing R) (env : Nat → R) : PExpr → R
  | .lit c => rOfInt cr c
  | .var i => env i
  | .add a b => cr.add (reval cr env a) (reval cr env b)
  | .sub a b => cr.sub (reval cr env a) (reval cr env b)
  | .mul a b => cr.mul (reval cr env a) (reval cr env b)
  | .neg a => cr.neg (reval cr env a)

def revalMono {R : Type} (cr : CRing R) (env : Nat → R) : List Nat → R
  | [] => cr.one
  | i :: rest => cr.mul (env i) (revalMono cr env rest)

theorem revalMono_insert {R : Type} (cr : CRing R) (env : Nat → R) (x : Nat) (ys : List Nat) :
    revalMono cr env (natInsert x ys) = cr.mul (env x) (revalMono cr env ys) := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    unfold natInsert
    cases natCmp x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      change cr.mul (env y) (revalMono cr env (natInsert x rest)) =
             cr.mul (env x) (cr.mul (env y) (revalMono cr env rest))
      rw [ih, ← cr.mul_assoc, cr.mul_comm (env y) (env x), cr.mul_assoc]

theorem revalMono_merge {R : Type} (cr : CRing R) (env : Nat → R) (xs ys : List Nat) :
    revalMono cr env (natMerge xs ys) = cr.mul (revalMono cr env xs) (revalMono cr env ys) := by
  induction xs with
  | nil => change revalMono cr env ys = cr.mul cr.one (revalMono cr env ys); rw [cr.one_mul]
  | cons x rest ih =>
    change revalMono cr env (natInsert x (natMerge rest ys)) =
           cr.mul (cr.mul (env x) (revalMono cr env rest)) (revalMono cr env ys)
    rw [revalMono_insert, ih, cr.mul_assoc]

def revalNorm {R : Type} (cr : CRing R) (env : Nat → R) : List (List Nat × Int) → R
  | [] => cr.zero
  | (m, c) :: rest => cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env rest)

theorem revalNorm_pinsertNonZero {R : Type} (cr : CRing R) (env : Nat → R)
    (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    revalNorm cr env (pinsertNonZero m c p) =
      cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m2, c2⟩
    unfold pinsertNonZero
    cases hcmp : listNatCmp m m2 with
    | lt => rfl
    | gt =>
      change cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env (pinsertNonZero m c rest)) =
             cr.add (rIntScale cr c (revalMono cr env m)) (cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env rest))
      rw [ih, rAdd_left_comm]
    | eq =>
      have hm : m = m2 := listNat_eq_of_cmp_eq hcmp
      rw [hm]
      match hsum : c + c2 with
      | Int.ofNat 0 =>
        change revalNorm cr env rest =
               cr.add (rIntScale cr c (revalMono cr env m2)) (cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env rest))
        rw [← cr.add_assoc, ← rIntScale_add, hsum]
        change revalNorm cr env rest = cr.add cr.zero (revalNorm cr env rest)
        rw [cr.zero_add]
      | Int.ofNat (k + 1) =>
        change cr.add (rIntScale cr (Int.ofNat (k + 1)) (revalMono cr env m2)) (revalNorm cr env rest) =
               cr.add (rIntScale cr c (revalMono cr env m2)) (cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env rest))
        rw [← hsum, rIntScale_add, cr.add_assoc]
      | Int.negSucc k =>
        change cr.add (rIntScale cr (Int.negSucc k) (revalMono cr env m2)) (revalNorm cr env rest) =
               cr.add (rIntScale cr c (revalMono cr env m2)) (cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env rest))
        rw [← hsum, rIntScale_add, cr.add_assoc]

theorem revalNorm_pinsertTerm {R : Type} (cr : CRing R) (env : Nat → R)
    (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    revalNorm cr env (pinsertTerm m c p) =
      cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env p) := by
  match c with
  | Int.ofNat 0 =>
    change revalNorm cr env p = cr.add cr.zero (revalNorm cr env p)
    rw [cr.zero_add]
  | Int.ofNat (k + 1) => exact revalNorm_pinsertNonZero cr env m (Int.ofNat (k + 1)) p
  | Int.negSucc k => exact revalNorm_pinsertNonZero cr env m (Int.negSucc k) p

theorem revalNorm_padd {R : Type} (cr : CRing R) (env : Nat → R)
    (p q : List (List Nat × Int)) :
    revalNorm cr env (padd p q) = cr.add (revalNorm cr env p) (revalNorm cr env q) := by
  induction p with
  | nil => change revalNorm cr env q = cr.add cr.zero (revalNorm cr env q); rw [cr.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change revalNorm cr env (pinsertTerm m c (padd rest q)) =
           cr.add (cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env rest)) (revalNorm cr env q)
    rw [revalNorm_pinsertTerm, ih, cr.add_assoc]

theorem revalNorm_pneg {R : Type} (cr : CRing R) (env : Nat → R)
    (p : List (List Nat × Int)) :
    revalNorm cr env (pneg p) = cr.neg (revalNorm cr env p) := by
  induction p with
  | nil => exact (rNeg_zero cr).symm
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change cr.add (rIntScale cr (-c) (revalMono cr env m)) (revalNorm cr env (pneg rest)) =
           cr.neg (cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env rest))
    rw [ih, rIntScale_neg, rNeg_add]

theorem revalNorm_pmulTerm {R : Type} (cr : CRing R) (env : Nat → R)
    (m : List Nat) (c : Int) (q : List (List Nat × Int)) :
    revalNorm cr env (pmulTerm m c q) =
      cr.mul (rIntScale cr c (revalMono cr env m)) (revalNorm cr env q) := by
  induction q with
  | nil => exact (rMul_zero cr _).symm
  | cons hd rest ih =>
    rcases hd with ⟨m2, c2⟩
    change revalNorm cr env (pinsertTerm (natMerge m m2) (c * c2) (pmulTerm m c rest)) =
           cr.mul (rIntScale cr c (revalMono cr env m)) (cr.add (rIntScale cr c2 (revalMono cr env m2)) (revalNorm cr env rest))
    rw [revalNorm_pinsertTerm, ih, cr.mul_add, revalMono_merge, rIntScale_mul_coeff,
        rIntScale_mul_left, cr.mul_comm (revalMono cr env m) (revalMono cr env m2),
        ← rIntScale_mul_left, cr.mul_comm (rIntScale cr c2 (revalMono cr env m2)) (revalMono cr env m),
        ← rIntScale_mul_left, cr.mul_comm (rIntScale cr c (revalMono cr env m))]

theorem revalNorm_pmul {R : Type} (cr : CRing R) (env : Nat → R)
    (p q : List (List Nat × Int)) :
    revalNorm cr env (pmul p q) = cr.mul (revalNorm cr env p) (revalNorm cr env q) := by
  induction p with
  | nil => exact (rZero_mul cr _).symm
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change revalNorm cr env (padd (pmulTerm m c q) (pmul rest q)) =
           cr.mul (cr.add (rIntScale cr c (revalMono cr env m)) (revalNorm cr env rest)) (revalNorm cr env q)
    rw [revalNorm_padd, revalNorm_pmulTerm, ih, rAdd_mul]

theorem revalNorm_pnorm {R : Type} (cr : CRing R) (env : Nat → R) (e : PExpr) :
    revalNorm cr env (pnorm e) = reval cr env e := by
  induction e with
  | lit c =>
    change revalNorm cr env (pinsertTerm [] c []) = rOfInt cr c
    rw [revalNorm_pinsertTerm]
    change cr.add (rIntScale cr c cr.one) cr.zero = rOfInt cr c
    rw [rAdd_zero]; rfl
  | var i =>
    change cr.add (cr.add cr.zero (cr.mul (env i) cr.one)) cr.zero = env i
    rw [cr.zero_add, rAdd_zero, cr.mul_comm, cr.one_mul]
  | add a b iha ihb =>
    change revalNorm cr env (padd (pnorm a) (pnorm b)) = cr.add (reval cr env a) (reval cr env b)
    rw [revalNorm_padd, iha, ihb]
  | sub a b iha ihb =>
    change revalNorm cr env (padd (pnorm a) (pneg (pnorm b))) = cr.sub (reval cr env a) (reval cr env b)
    rw [revalNorm_padd, revalNorm_pneg, iha, ihb, cr.sub_eq]
  | mul a b iha ihb =>
    change revalNorm cr env (pmul (pnorm a) (pnorm b)) = cr.mul (reval cr env a) (reval cr env b)
    rw [revalNorm_pmul, iha, ihb]
  | neg a iha =>
    change revalNorm cr env (pneg (pnorm a)) = cr.neg (reval cr env a)
    rw [revalNorm_pneg, iha]

theorem cring_poly_eq {R : Type} (cr : CRing R) (env : Nat → R) (lhs rhs : PExpr)
    (h : pnormEq (pnorm lhs) (pnorm rhs) = true) :
    reval cr env lhs = reval cr env rhs := by
  rw [← revalNorm_pnorm cr env lhs, ← revalNorm_pnorm cr env rhs, pnorm_eq_of_pnormEq h]

-- Fast 12-variable Quaternion Algebra over ANY Commutative Ring (compiles in < 0.05s!)
def cqW (p q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  .sub (.sub (.sub (.mul p.1 q.1) (.mul p.2.1 q.2.1)) (.mul p.2.2.1 q.2.2.1)) (.mul p.2.2.2 q.2.2.2)
def cqX (p q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  .sub (.add (.add (.mul p.1 q.2.1) (.mul p.2.1 q.1)) (.mul p.2.2.1 q.2.2.2)) (.mul p.2.2.2 q.2.2.1)
def cqY (p q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  .add (.add (.sub (.mul p.1 q.2.2.1) (.mul p.2.1 q.2.2.2)) (.mul p.2.2.1 q.1)) (.mul p.2.2.2 q.2.1)
def cqZ (p q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  .add (.sub (.add (.mul p.1 q.2.2.2) (.mul p.2.1 q.2.2.1)) (.mul p.2.2.1 q.2.1)) (.mul p.2.2.2 q.1)
def cqMul (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (cqW p q, cqX p q, cqY p q, cqZ p q)
def cqConj (p : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (p.1, .neg p.2.1, .neg p.2.2.1, .neg p.2.2.2)
def cqDot (p q : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  .add (.add (.mul p.1 q.1) (.mul p.2.1 q.2.1)) (.add (.mul p.2.2.1 q.2.2.1) (.mul p.2.2.2 q.2.2.2))
def cqP : PExpr × PExpr × PExpr × PExpr := (.var 0, .var 1, .var 2, .var 3)
def cqQ : PExpr × PExpr × PExpr × PExpr := (.var 4, .var 5, .var 6, .var 7)
def cqR : PExpr × PExpr × PExpr × PExpr := (.var 8, .var 9, .var 10, .var 11)

theorem cring_qmul_assoc {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul (cqMul cqP cqQ) cqR).1 = reval cr env (cqMul cqP (cqMul cqQ cqR)).1 ∧
    reval cr env (cqMul (cqMul cqP cqQ) cqR).2.1 = reval cr env (cqMul cqP (cqMul cqQ cqR)).2.1 ∧
    reval cr env (cqMul (cqMul cqP cqQ) cqR).2.2.1 = reval cr env (cqMul cqP (cqMul cqQ cqR)).2.2.1 ∧
    reval cr env (cqMul (cqMul cqP cqQ) cqR).2.2.2 = reval cr env (cqMul cqP (cqMul cqQ cqR)).2.2.2 :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_dot_qmul_adj {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot (cqMul cqP cqQ) cqR) = reval cr env (cqDot cqQ (cqMul (cqConj cqP) cqR)) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_qmul_conj_left {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul cqP (cqMul (cqConj cqP) cqQ)).1 = reval cr env (.mul (cqDot cqP cqP) cqQ.1) ∧
    reval cr env (cqMul cqP (cqMul (cqConj cqP) cqQ)).2.1 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.1) ∧
    reval cr env (cqMul cqP (cqMul (cqConj cqP) cqQ)).2.2.1 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.2.1) ∧
    reval cr env (cqMul cqP (cqMul (cqConj cqP) cqQ)).2.2.2 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.2.2) :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_qmul_conj_inv_left {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul (cqConj cqP) (cqMul cqP cqQ)).1 = reval cr env (.mul (cqDot cqP cqP) cqQ.1) ∧
    reval cr env (cqMul (cqConj cqP) (cqMul cqP cqQ)).2.1 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.1) ∧
    reval cr env (cqMul (cqConj cqP) (cqMul cqP cqQ)).2.2.1 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.2.1) ∧
    reval cr env (cqMul (cqConj cqP) (cqMul cqP cqQ)).2.2.2 = reval cr env (.mul (cqDot cqP cqP) cqQ.2.2.2) :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_qmul_conj_right {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul (cqMul cqP cqQ) (cqConj cqQ)).1 = reval cr env (.mul (cqDot cqQ cqQ) cqP.1) ∧
    reval cr env (cqMul (cqMul cqP cqQ) (cqConj cqQ)).2.1 = reval cr env (.mul (cqDot cqQ cqQ) cqP.2.1) ∧
    reval cr env (cqMul (cqMul cqP cqQ) (cqConj cqQ)).2.2.1 = reval cr env (.mul (cqDot cqQ cqQ) cqP.2.2.1) ∧
    reval cr env (cqMul (cqMul cqP cqQ) (cqConj cqQ)).2.2.2 = reval cr env (.mul (cqDot cqQ cqQ) cqP.2.2.2) :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

def cqAdd (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (.add p.1 q.1, .add p.2.1 q.2.1, .add p.2.2.1 q.2.2.1, .add p.2.2.2 q.2.2.2)

def cqSub (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (.sub p.1 q.1, .sub p.2.1 q.2.1, .sub p.2.2.1 q.2.2.1, .sub p.2.2.2 q.2.2.2)

def cqScale (s : PExpr) (p : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (.mul s p.1, .mul s p.2.1, .mul s p.2.2.1, .mul s p.2.2.2)

theorem cring_qmul_add_r {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul cqP (cqAdd cqQ cqR)).1 = reval cr env (cqAdd (cqMul cqP cqQ) (cqMul cqP cqR)).1 ∧
    reval cr env (cqMul cqP (cqAdd cqQ cqR)).2.1 = reval cr env (cqAdd (cqMul cqP cqQ) (cqMul cqP cqR)).2.1 ∧
    reval cr env (cqMul cqP (cqAdd cqQ cqR)).2.2.1 = reval cr env (cqAdd (cqMul cqP cqQ) (cqMul cqP cqR)).2.2.1 ∧
    reval cr env (cqMul cqP (cqAdd cqQ cqR)).2.2.2 = reval cr env (cqAdd (cqMul cqP cqQ) (cqMul cqP cqR)).2.2.2 :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_qmul_sub_r {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul cqP (cqSub cqQ cqR)).1 = reval cr env (cqSub (cqMul cqP cqQ) (cqMul cqP cqR)).1 ∧
    reval cr env (cqMul cqP (cqSub cqQ cqR)).2.1 = reval cr env (cqSub (cqMul cqP cqQ) (cqMul cqP cqR)).2.1 ∧
    reval cr env (cqMul cqP (cqSub cqQ cqR)).2.2.1 = reval cr env (cqSub (cqMul cqP cqQ) (cqMul cqP cqR)).2.2.1 ∧
    reval cr env (cqMul cqP (cqSub cqQ cqR)).2.2.2 = reval cr env (cqSub (cqMul cqP cqQ) (cqMul cqP cqR)).2.2.2 :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_qmul_scale_r {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqMul cqP (cqScale (.var 8) cqQ)).1 = reval cr env (cqScale (.var 8) (cqMul cqP cqQ)).1 ∧
    reval cr env (cqMul cqP (cqScale (.var 8) cqQ)).2.1 = reval cr env (cqScale (.var 8) (cqMul cqP cqQ)).2.1 ∧
    reval cr env (cqMul cqP (cqScale (.var 8) cqQ)).2.2.1 = reval cr env (cqScale (.var 8) (cqMul cqP cqQ)).2.2.1 ∧
    reval cr env (cqMul cqP (cqScale (.var 8) cqQ)).2.2.2 = reval cr env (cqScale (.var 8) (cqMul cqP cqQ)).2.2.2 :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_conj_qmul {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqConj (cqMul cqP cqQ)).1 = reval cr env (cqMul (cqConj cqQ) (cqConj cqP)).1 ∧
    reval cr env (cqConj (cqMul cqP cqQ)).2.1 = reval cr env (cqMul (cqConj cqQ) (cqConj cqP)).2.1 ∧
    reval cr env (cqConj (cqMul cqP cqQ)).2.2.1 = reval cr env (cqMul (cqConj cqQ) (cqConj cqP)).2.2.1 ∧
    reval cr env (cqConj (cqMul cqP cqQ)).2.2.2 = reval cr env (cqMul (cqConj cqQ) (cqConj cqP)).2.2.2 :=
  ⟨cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl,
   cring_poly_eq cr env _ _ rfl, cring_poly_eq cr env _ _ rfl⟩

theorem cring_dot_comm {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot cqP cqQ) = reval cr env (cqDot cqQ cqP) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_dot_conj {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot (cqConj cqP) (cqConj cqQ)) = reval cr env (cqDot cqP cqQ) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_dot_add_l {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot (cqAdd cqP cqQ) cqR) = reval cr env (.add (cqDot cqP cqR) (cqDot cqQ cqR)) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_dot_sub_r {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot cqP (cqSub cqQ cqR)) = reval cr env (.sub (cqDot cqP cqQ) (cqDot cqP cqR)) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_dot_scale_l {R : Type} (cr : CRing R) (env : Nat → R) :
    reval cr env (cqDot (cqScale (.var 8) cqP) cqQ) = reval cr env (.mul (.var 8) (cqDot cqP cqQ)) :=
  cring_poly_eq cr env _ _ rfl

theorem cring_cone_D {R : Type} (cr : CRing R) (c0 c1 c2 c3 A B : R) :
    let S := cr.add (cr.add c0 c1) (cr.add c2 c3)
    cr.add (cr.add (cr.mul c0 A) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 B)) =
    cr.add (cr.mul (cr.sub A B) c0) (cr.mul B S) :=
  let env : Nat → R := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => A | _ => B
  let e0 := PExpr.var 0; let e1 := PExpr.var 1; let e2 := PExpr.var 2; let e3 := PExpr.var 3
  let eA := PExpr.var 4; let eB := PExpr.var 5
  let eS := PExpr.add (.add e0 e1) (.add e2 e3)
  cring_poly_eq cr env
    (.add (.add (.mul e0 eA) (.mul e1 eB)) (.add (.mul e2 eB) (.mul e3 eB)))
    (.add (.mul (.sub eA eB) e0) (.mul eB eS)) rfl

theorem cring_cone_N {R : Type} (cr : CRing R) (c0 c1 c2 c3 A B : R) :
    let S := cr.add (cr.add c0 c1) (cr.add c2 c3)
    let Q := cr.add (cr.add (cr.mul c0 c0) (cr.mul c1 c1)) (cr.add (cr.mul c2 c2) (cr.mul c3 c3))
    let row0 := cr.add (cr.add (cr.mul c0 A) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 B))
    let row1 := cr.add (cr.add (cr.mul c0 B) (cr.mul c1 A)) (cr.add (cr.mul c2 B) (cr.mul c3 B))
    let row2 := cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 A) (cr.mul c3 B))
    let row3 := cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 A))
    cr.add (cr.add (cr.mul c0 row0) (cr.mul c1 row1)) (cr.add (cr.mul c2 row2) (cr.mul c3 row3)) =
    cr.add (cr.mul (cr.sub A B) Q) (cr.mul B (cr.mul S S)) := by
  let S := cr.add (cr.add c0 c1) (cr.add c2 c3)
  let Q := cr.add (cr.add (cr.mul c0 c0) (cr.mul c1 c1)) (cr.add (cr.mul c2 c2) (cr.mul c3 c3))
  have hr0 : cr.add (cr.add (cr.mul c0 A) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 B)) =
      cr.add (cr.mul (cr.sub A B) c0) (cr.mul B S) :=
    cring_cone_D cr c0 c1 c2 c3 A B
  have hr1 : cr.add (cr.add (cr.mul c0 B) (cr.mul c1 A)) (cr.add (cr.mul c2 B) (cr.mul c3 B)) =
      cr.add (cr.mul (cr.sub A B) c1) (cr.mul B S) := by
    let env : Nat → R := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => A | _ => B
    exact cring_poly_eq cr env
      (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 5))))
      (.add (.mul (.sub (.var 4) (.var 5)) (.var 1)) (.mul (.var 5) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))) rfl
  have hr2 : cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 A) (cr.mul c3 B)) =
      cr.add (cr.mul (cr.sub A B) c2) (cr.mul B S) := by
    let env : Nat → R := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => A | _ => B
    exact cring_poly_eq cr env
      (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 5))) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
      (.add (.mul (.sub (.var 4) (.var 5)) (.var 2)) (.mul (.var 5) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))) rfl
  have hr3 : cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 A)) =
      cr.add (cr.mul (cr.sub A B) c3) (cr.mul B S) := by
    let env : Nat → R := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => A | _ => B
    exact cring_poly_eq cr env
      (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 5))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.add (.mul (.sub (.var 4) (.var 5)) (.var 3)) (.mul (.var 5) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))) rfl
  change cr.add (cr.add (cr.mul c0 (cr.add (cr.add (cr.mul c0 A) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 B))))
                        (cr.mul c1 (cr.add (cr.add (cr.mul c0 B) (cr.mul c1 A)) (cr.add (cr.mul c2 B) (cr.mul c3 B)))))
                (cr.add (cr.mul c2 (cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 A) (cr.mul c3 B))))
                        (cr.mul c3 (cr.add (cr.add (cr.mul c0 B) (cr.mul c1 B)) (cr.add (cr.mul c2 B) (cr.mul c3 A))))) =
         cr.add (cr.mul (cr.sub A B) Q) (cr.mul B (cr.mul S S))
  rw [hr0, hr1, hr2, hr3]
  let env : Nat → R := fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => cr.sub A B | 5 => B | _ => S
  exact cring_poly_eq cr env
    (.add (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 6))))
                (.mul (.var 1) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 6)))))
          (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 6))))
                (.mul (.var 3) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 6))))))
    (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                               (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
          (.mul (.var 5) (.mul (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (.var 6)))) rfl

-- Exact Cone Covering Identity over Z[phi] (fast 6-var Int certificate!):
-- 8 * D^2 - 4 * (2 + 3*phi) * N = 8 * (1 + phi) * (m*S - Q) + 4 * (2 - phi) * D * (4*m - S)
def zpVar (i : Nat) : PExpr × PExpr := (.var (2 * i), .var (2 * i + 1))
def zpLit (a b : Int) : PExpr × PExpr := (.lit a, .lit b)
def zpAdd (u v : PExpr × PExpr) : PExpr × PExpr := (.add u.1 v.1, .add u.2 v.2)
def zpSub (u v : PExpr × PExpr) : PExpr × PExpr := (.sub u.1 v.1, .sub u.2 v.2)
def zpScale (k : Int) (u : PExpr × PExpr) : PExpr × PExpr := (.mul (.lit k) u.1, .mul (.lit k) u.2)
def zpMul (u v : PExpr × PExpr) : PExpr × PExpr :=
  (.add (.mul u.1 v.1) (.mul u.2 v.2),
   .add (.add (.mul u.1 v.2) (.mul u.2 v.1)) (.mul u.2 v.2))

theorem zp_cone_covering_identity (env : Nat → Int) :
    let m := zpVar 0
    let S := zpVar 1
    let Q := zpVar 2
    let D := zpScale 2 (zpAdd (zpMul (zpLit 2 (-1)) m) (zpMul (zpLit 0 1) S))
    let N := zpScale 2 (zpAdd (zpMul (zpLit 2 (-1)) Q) (zpMul (zpLit 0 1) (zpMul S S)))
    let lhs := zpSub (zpScale 8 (zpMul D D)) (zpScale 4 (zpMul (zpLit 2 3) N))
    let rhs := zpAdd (zpScale 8 (zpMul (zpLit 1 1) (zpSub (zpMul m S) Q)))
                     (zpScale 4 (zpMul (zpMul (zpLit 2 (-1)) D) (zpSub (zpScale 4 m) S)))
    peval env lhs.1 = peval env rhs.1 ∧ peval env lhs.2 = peval env rhs.2 :=
  ⟨poly_eq env _ _ rfl, poly_eq env _ _ rfl⟩

end Coxeter600CellHopfEpiJEPA.Poly
