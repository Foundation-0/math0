import Init

/- Integer arithmetic and sparse polynomial reflection adapted from the
   Coxeter600CellHopfEpiJEPA.Poly development in this repository. -/
namespace Krzyz
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

theorem poly_eq (env : Nat → Int) (lhs rhs : PExpr) (h : pnorm lhs = pnorm rhs) :
    peval env lhs = peval env rhs := by
  rw [← pevalNorm_pnorm env lhs, ← pevalNorm_pnorm env rhs, h]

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

inductive Degree where
  | unit
  | up (d : Degree)
open Degree

/- Homogeneous binary forms. A row [a₀,...,aₘ] denotes
   ∑ aᵢ xⁱ y^(m-i). No division is needed even on an axis. -/
inductive Row : Degree → Type where
  | last : Int → Row unit
  | more {n} : Int → Row n → Row (up n)

namespace Row
variable {n : Degree}

def pow (y : Int) : Degree → Int
  | unit => 1
  | up k => y * pow y k

def val (x y : Int) : {m : Degree} → Row m → Int
  | _, .last a => a
  | up k, .more a r => a * pow y (up k) + x * val x y r

def scale (b : Int) : {m : Degree} → Row m → Row m
  | _, .last a => .last (b*a)
  | _, .more a r => .more (b*a) (scale b r)

def plus : {m : Degree} → Row m → Row m → Row m
  | _, .last a, .last b => .last (a+b)
  | _, .more a r, .more b s => .more (a+b) (plus r s)

def Y : {m : Degree} → Row m → Row (up m)
  | _, .last a => .more a (.last 0)
  | _, .more a r => .more a (Y r)

def X (r : Row n) : Row (up n) := .more 0 r

theorem valX (x y : Int) (r : Row n) : val x y (X r) = x * val x y r := by
  change 0 * pow y (up n) + x * val x y r = _
  rw [int_zero_mul, int_zero_add]

theorem valY (x y : Int) (r : Row n) : val x y (Y r) = y * val x y r := by
  induction r with
  | last a =>
    change a * (y*1) + x * 0 = y * a
    rw [int_mul_zero, int_add_zero, int_mul_one, int_mul_comm]
  | @more k a r ih =>
    change a * (y * pow y (up k)) + x * val x y (Y r) =
      y * (a * pow y (up k) + x * val x y r)
    rw [ih, int_mul_add, int_mul_left_comm a y, int_mul_left_comm x y]

theorem valScale (x y b : Int) (r : Row n) :
    val x y (scale b r) = b * val x y r := by
  induction r with
  | last => rfl
  | @more k a r ih =>
    change b*a * pow y (up k) + x * val x y (scale b r) =
      b * (a * pow y (up k) + x * val x y r)
    rw [ih, int_mul_assoc, int_mul_left_comm x b, int_mul_add]

theorem valPlus (x y : Int) (r s : Row n) :
    val x y (plus r s) = val x y r + val x y s := by
  induction r with
  | last a => cases s; rfl
  | @more k a r ih =>
    cases s with
    | more b s =>
      change (a+b)*pow y (up k) + x * val x y (plus r s) =
        (a*pow y (up k) + x * val x y r) + (b*pow y (up k) + x * val x y s)
      rw [ih, int_add_mul, int_mul_add, int_add_assoc, int_add_left_comm (b * _),
        ← int_add_assoc]

-- Each subdivision replaces one coordinate by the sum of the two.
def liftX (left : Bool) (r : Row n) := if left then X r else plus (X r) (Y r)
def liftY (left : Bool) (r : Row n) := if left then plus (X r) (Y r) else Y r
def u (left : Bool) (x y : Int) := if left then x else x+y
def v (left : Bool) (x y : Int) := if left then x+y else y

theorem evalX (l : Bool) (x y : Int) (r : Row n) :
    val x y (liftX l r) = u l x y * val x y r := by
  cases l
  · change val x y (plus (X r) (Y r)) = (x+y)*_
    rw [valPlus, valX, valY, int_add_mul]
  · exact valX x y r

theorem evalY (l : Bool) (x y : Int) (r : Row n) :
    val x y (liftY l r) = v l x y * val x y r := by
  cases l
  · exact valY x y r
  · change val x y (plus (X r) (Y r)) = (x+y)*_
    rw [valPlus, valX, valY, int_add_mul]

def basis (l : Bool) : (m : Degree) → Row m
  | unit => .last 1
  | up k => liftY l (basis l k)

def splitRow (l : Bool) : {m : Degree} → Row m → Row m
  | _, .last a => .last a
  | up k, .more a r => plus (scale a (basis l (up k))) (liftX l (splitRow l r))

theorem valBasis (l : Bool) (x y : Int) (m : Degree) :
    val x y (basis l m) = pow (v l x y) m := by
  induction m with
  | unit => rfl
  | up k ih =>
    change val x y (liftY l (basis l k)) = _ * pow (v l x y) k
    rw [evalY, ih]

theorem valSplit (l : Bool) (x y : Int) (r : Row n) :
    val x y (splitRow l r) = val (u l x y) (v l x y) r := by
  induction r with
  | last => rfl
  | @more k a r ih =>
    change val x y (plus (scale a (basis l (up k))) (liftX l (splitRow l r))) =
      a * pow (v l x y) (up k) + u l x y * val (u l x y) (v l x y) r
    rw [valPlus, valScale, valBasis, evalX, ih]
end Row

open Row
variable {d : Degree}

def positive : Int → Bool
  | .ofNat k => Nat.rec false (fun _ _ => true) k
  | .negSucc _ => false

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim (Bool.false_ne_true h)
  | true => exact ⟨rfl, h⟩

theorem positive_sound {a : Int} (h : positive a = true) : 0 < a := by
  cases a with
  | negSucc => exact False.elim (Bool.false_ne_true h)
  | ofNat k =>
    cases k with
    | zero => exact False.elim (Bool.false_ne_true h)
    | succ k => exact int_lt_of_sub_succ (int_sub_zero _)

def good : {m : Degree} → Row m → Bool
  | _, .last a => positive a
  | _, .more a r => positive a && good r

theorem powN {y : Int} (h : 0 ≤ y) (m : Degree) : 0 ≤ pow y m := by
  induction m with
  | unit => exact int_le_of_sub_ofNat (k := 1) rfl
  | up _ ih => exact int_mul_nonneg h ih

theorem powP {y : Int} (h : 0 < y) (m : Degree) : 0 < pow y m := by
  induction m with
  | unit => exact positive_sound rfl
  | up _ ih => exact int_mul_pos h ih

def Covers (r : Row d) :=
  ∀ x y : Int, 0 ≤ x → 0 ≤ y → (0 < x ∨ 0 < y) → 0 < val x y r

theorem bernstein_pos (r : Row d) (h : good r = true) : Covers r := by
  intro x y hx hy hn
  induction r with
  | last => exact positive_sound h
  | @more k a r ih =>
    change (positive a && good r) = true at h
    have ha := positive_sound (both h).1
    have hr := ih (both h).2
    change 0 < a * pow y (up k) + x * val x y r
    cases hn with
    | inl hp =>
      rw [int_add_comm]
      exact int_add_pos_of_pos_of_nonneg (int_mul_pos hp hr)
        (int_mul_nonneg (int_le_of_lt ha) (powN hy _))
    | inr hp =>
      exact int_add_pos_of_pos_of_nonneg (int_mul_pos ha (powP hp _))
        (int_mul_nonneg hx (int_le_of_lt hr))

theorem joinRows (r : Row d) (hl : Covers (splitRow true r))
    (hr : Covers (splitRow false r)) : Covers r := by
  intro x y hx hy hn
  cases int_lt_or_le x y with
  | inl h =>
    have hp := int_pos_of_sub_lt h
    have e := hl x (y-x) hx (int_le_of_lt hp) (.inr hp)
    rw [valSplit] at e
    change 0 < val x (x+(y-x)) r at e
    rw [int_sub_eq_add_neg, int_add_left_comm, int_add_right_neg, int_add_zero] at e
    exact e
  | inr h =>
    have hp := int_nonneg_of_sub_le h
    have nz : 0 < x-y ∨ 0 < y := by
      cases int_lt_or_le y x with
      | inl hs => exact .inl (int_pos_of_sub_lt hs)
      | inr hs =>
        have he := int_le_antisymm hs h
        rw [he] at hn
        exact .inr (Or.elim hn id id)
    have e := hr (x-y) y hp hy nz
    rw [valSplit] at e
    change 0 < val (x-y+y) y r at e
    rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero] at e
    exact e

inductive Tree where
  | leaf
  | fork (l r : Tree)

def check (r : Row d) : Tree → Bool
  | .leaf => good r
  | .fork l s => check (splitRow true r) l && check (splitRow false r) s

theorem cover (r : Row d) (t : Tree) (h : check r t = true) : Covers r := by
  induction t generalizing r with
  | leaf => exact bernstein_pos r h
  | fork l s il ir =>
    change (check (splitRow true r) l && check (splitRow false r) s) = true at h
    exact joinRows r (il _ (both h).1) (ir _ (both h).2)

theorem rational_pos (r : Row d) (t : Tree) (h : check r t = true)
    (p q : Nat) (hp : 0 < p) (_hq : 0 < q) : 0 < val (.ofNat p) (.ofNat q) r := by
  apply cover r t h
  · exact int_le_of_sub_ofNat (int_sub_zero _)
  · exact int_le_of_sub_ofNat (int_sub_zero _)
  · cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ hp)
    | succ p => exact .inl (int_lt_of_sub_succ (int_sub_zero _))

/- The common denominator s is arbitrary. All moments and determinants
   below are numerators, with no division by a Schur defect. -/
instance : Add PExpr := ⟨.add⟩
instance : Sub PExpr := ⟨.sub⟩
instance : Mul PExpr := ⟨.mul⟩
instance : Neg PExpr := ⟨.neg⟩
instance (n : Nat) : OfNat PExpr n := ⟨.lit (.ofNat n)⟩

section
variable {R : Type} [Add R] [Sub R] [Mul R]

def gap (s a : R) := s*s-a*a
def c2 (s a b : R) := a*a*s + gap s a*b
def c3 (s a b c : R) :=
  a*a*a*s*s + (a+a)*gap s a*b*s - a*gap s a*b*b + gap s a*gap s b*c

def minor3 (a b c d e f g h i : R) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def toeplitz4 (u x y z : R) :=
  u * minor3 u x y x u x y x u -
  x * minor3 x x y y u x z x u +
  y * minor3 x u y y x x z y u -
  z * minor3 x u x y x u z y x

def det3 (s a b : R) :=
  let u := s*s*s
  let x := a*s*s
  let y := c2 s a b
  minor3 u x y x u x y x u

def det4 (s a b c : R) :=
  toeplitz4 (s*s*s*s*s) (a*s*s*s*s) (c2 s a b*s*s) (c3 s a b c)

def factor3 (s a b : R) := s*s*s*(gap s a*gap s a)*gap s b
def factor4 (s a b c : R) :=
  let h := s*s*s*s
  h*h*(gap s a*gap s a*gap s a)*(gap s b*gap s b)*gap s c
end

def env4 (s a b c : Int) : Nat → Int
  | 0 => s
  | 1 => a
  | 2 => b
  | _ => c

open PExpr in
theorem toeplitz_three (s a b : Int) : det3 s a b = factor3 s a b :=
  poly_eq (env4 s a b 0) (det3 (var 0) (var 1) (var 2))
    (factor3 (var 0) (var 1) (var 2)) rfl

open PExpr in
theorem toeplitz_four (s a b c : Int) : det4 s a b c = factor4 s a b c :=
  poly_eq (env4 s a b c) (det4 (var 0) (var 1) (var 2) (var 3))
    (factor4 (var 0) (var 1) (var 2) (var 3)) rfl

def Inside (s a : Int) := -s ≤ a ∧ a ≤ s
def Edge (s a : Int) := a = -s ∨ a = s
def Sharp (x : Int) (B : Prop) := 0 ≤ x ∧ (x = 0 ↔ B)

variable {x y s a b c : Int} {B C : Prop}

theorem mul_zero_cases (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    cases int_lt_or_le 0 x with
    | inr he => exact .inl (int_le_antisymm he hx)
    | inl hp =>
      cases int_lt_or_le 0 y with
      | inr he => exact .inr (int_le_antisymm he hy)
      | inl hq =>
        have he := int_mul_pos hp hq
        rw [h] at he
        exact False.elim (int_not_lt_of_le (int_le_refl _) he)
  · intro h
    cases h with
    | inl e => rw [e, int_zero_mul]
    | inr e => rw [e, int_mul_zero]

theorem Sharp.mul (hx : Sharp x B) (hy : Sharp y C) : Sharp (x*y) (B ∨ C) :=
  ⟨int_mul_nonneg hx.1 hy.1, Iff.trans (mul_zero_cases hx.1 hy.1)
    ⟨Or.imp hx.2.mp hy.2.mp, Or.imp hx.2.mpr hy.2.mpr⟩⟩

theorem Sharp.again (hx : Sharp x B) (hy : Sharp y B) : Sharp (x*y) B :=
  ⟨(hx.mul hy).1, Iff.trans (hx.mul hy).2 ⟨fun h => Or.elim h id id, Or.inl⟩⟩

theorem Sharp.prefactor (hx : 0 < x) (hy : Sharp y B) : Sharp (x*y) B := by
  have h := int_le_of_lt hx
  refine ⟨int_mul_nonneg h hy.1, Iff.trans (mul_zero_cases h hy.1) ⟨?_, fun b => .inr (hy.2.mpr b)⟩⟩
  intro e
  cases e with
  | inr z => exact hy.2.mp z
  | inl z =>
    rw [z] at hx
    exact False.elim (int_not_lt_of_le (int_le_refl _) hx)

theorem sub_zero_eq (x y : Int) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have k : x-y+y = x := by
      rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]
    rw [h, int_zero_add] at k
    exact k.symm
  · intro e
    rw [e, int_sub_self]

open PExpr in
theorem toeplitz_two (s a : Int) : s*s-a*a = (a - -s)*(s-a) :=
  poly_eq (env4 s a 0 0) (gap (var 0) (var 1))
    ((var 1 - -var 0)*(var 0-var 1)) rfl

theorem boundary2 (ha : Inside s a) : Sharp (gap s a) (Edge s a) := by
  unfold gap
  rw [toeplitz_two]
  have l := int_nonneg_of_sub_le ha.1
  have r := int_nonneg_of_sub_le ha.2
  exact ⟨int_mul_nonneg l r, Iff.trans (mul_zero_cases l r)
    ⟨Or.imp (sub_zero_eq _ _).mp (fun h => ((sub_zero_eq _ _).mp h).symm),
     Or.imp (sub_zero_eq _ _).mpr (fun h => (sub_zero_eq _ _).mpr h.symm)⟩⟩

theorem boundary3 (hs : 0 < s) (ha : Inside s a) (hb : Inside s b) :
    Sharp (det3 s a b) (Edge s a ∨ Edge s b) := by
  rw [toeplitz_three]
  have u := boundary2 ha
  exact (Sharp.prefactor (int_mul_pos (int_mul_pos hs hs) hs) (u.again u)).mul (boundary2 hb)

theorem boundary4 (hs : 0 < s) (ha : Inside s a) (hb : Inside s b) (hc : Inside s c) :
    Sharp (det4 s a b c) ((Edge s a ∨ Edge s b) ∨ Edge s c) := by
  rw [toeplitz_four]
  have h := int_mul_pos (int_mul_pos (int_mul_pos hs hs) hs) hs
  have u := boundary2 ha
  have v := boundary2 hb
  exact ((Sharp.prefactor (int_mul_pos h h) ((u.again u).again u)).mul
    (v.again v)).mul (boundary2 hc)

/- For t = p/s and real parameters a/s,b/s,c/s these numerators
   carry denominators s⁴ (order two) and 3s⁶ (order three). -/
section
variable {R : Type} [Add R] [Mul R] [Sub R]

def schur2 (p s a b : R) := (p+p)*(p*a*a - c2 s a b)
def first (p s : R) := (p+p)*(s*s*s)
def second (p s : R) := (p+p)*((p-s)*(s*s))
def twiceGap (p s : R) := (p+p)*(s*s)*(p-(s+s))

def schur3 [OfNat R 3] (p s a b c : R) :=
  (p+p)*(3*((p+p)*a*c2 s a b - c3 s a b c) - (p+p)*p*a*a*a)

def thirdBound [OfNat R 3] (p s : R) := (p+p)*3*(s*s*s*s*s)
end

def AbsLe (v bound : Int) := 0 ≤ bound+v ∧ 0 ≤ bound-v
open PExpr
variable {p : Int}

theorem margins (h : Inside s b) : 0 ≤ s-b ∧ 0 ≤ s+b := by
  have e := int_nonneg_of_sub_le h.1
  rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm] at e
  exact ⟨int_nonneg_of_sub_le h.2, e⟩

theorem regimeI (hp : 0 < p) (_hs : 0 < s) (ht : p ≤ s+s)
    (ha : Inside s a) (hb : Inside s b) : AbsLe (schur2 p s a b) (first p s) := by
  have t := int_le_of_lt hp
  have u := int_add_nonneg t t
  have g := (boundary2 ha).1
  have l : first p s + schur2 p s a b =
      (p+p)*(p*(a*a) + gap s a*(s-b)) :=
    poly_eq (env4 p s a b) (first (var 0) (var 1) + schur2 (var 0) (var 1) (var 2) (var 3))
      ((var 0+var 0)*(var 0*(var 2*var 2) + gap (var 1) (var 2)*(var 1-var 3))) rfl
  have r : first p s - schur2 p s a b =
      (p+p)*((s+s-p)*(a*a) + gap s a*(s+b)) :=
    poly_eq (env4 p s a b) (first (var 0) (var 1) - schur2 (var 0) (var 1) (var 2) (var 3))
      ((var 0+var 0)*((var 1+var 1-var 0)*(var 2*var 2) + gap (var 1) (var 2)*(var 1+var 3))) rfl
  unfold AbsLe
  rw [l,r]
  exact ⟨int_mul_nonneg u (int_add_nonneg (int_mul_nonneg t (int_sq_nonneg _))
          (int_mul_nonneg g (margins hb).1)),
    int_mul_nonneg u (int_add_nonneg (int_mul_nonneg (int_nonneg_of_sub_le ht)
          (int_sq_nonneg _)) (int_mul_nonneg g (margins hb).2))⟩

theorem regimeII (hp : 0 < p) (hs : 0 < s) (ht : s+s ≤ p)
    (ha : Inside s a) (hb : Inside s b) : AbsLe (schur2 p s a b) (second p s) := by
  have t := int_le_of_lt hp
  have u := int_add_nonneg t t
  have g := (boundary2 ha).1
  have w := int_nonneg_of_sub_le ht
  have l : second p s + schur2 p s a b =
      (p+p)*(((p-(s+s))+(p-(s+s))+(s+s))*(a*a) + gap s a*((p-(s+s))+(s-b))) :=
    poly_eq (env4 p s a b) (second (var 0) (var 1) + schur2 (var 0) (var 1) (var 2) (var 3))
      (let z := var 0-(var 1+var 1)
       (var 0+var 0)*((z+z+(var 1+var 1))*(var 2*var 2) +
         gap (var 1) (var 2)*(z+(var 1-var 3)))) rfl
  have r : second p s - schur2 p s a b =
      (p+p)*(gap s a*((p-(s+s))+(s+b))) :=
    poly_eq (env4 p s a b) (second (var 0) (var 1) - schur2 (var 0) (var 1) (var 2) (var 3))
      ((var 0+var 0)*(gap (var 1) (var 2)*((var 0-(var 1+var 1))+(var 1+var 3)))) rfl
  unfold AbsLe
  rw [l,r]
  have v := int_le_of_lt hs
  exact ⟨int_mul_nonneg u (int_add_nonneg
      (int_mul_nonneg (int_add_nonneg (int_add_nonneg w w) (int_add_nonneg v v)) (int_sq_nonneg _))
      (int_mul_nonneg g (int_add_nonneg w (margins hb).1))),
    int_mul_nonneg u (int_mul_nonneg g (int_add_nonneg w (margins hb).2))⟩

theorem twoFold (p s : Int) :
    schur2 p s 0 s = -first p s ∧ schur2 p s 0 (-s) = first p s :=
  ⟨poly_eq (env4 p s 0 0) (schur2 (var 0) (var 1) 0 (var 1)) (-first (var 0) (var 1)) rfl,
   poly_eq (env4 p s 0 0) (schur2 (var 0) (var 1) 0 (-var 1)) (first (var 0) (var 1)) rfl⟩

theorem oneAtom (p s b : Int) :
    schur2 p s s b = second p s ∧ schur2 p s (-s) b = second p s :=
  ⟨poly_eq (env4 p s b 0) (schur2 (var 0) (var 1) (var 1) (var 2)) (second (var 0) (var 1)) rfl,
   poly_eq (env4 p s b 0) (schur2 (var 0) (var 1) (-var 1) (var 2)) (second (var 0) (var 1)) rfl⟩

theorem threeFold (p s : Int) :
    schur3 p s 0 0 s = -thirdBound p s ∧ schur3 p s 0 0 (-s) = thirdBound p s :=
  ⟨poly_eq (env4 p s 0 0) (schur3 (var 0) (var 1) 0 0 (var 1)) (-thirdBound (var 0) (var 1)) rfl,
   poly_eq (env4 p s 0 0) (schur3 (var 0) (var 1) 0 0 (-var 1)) (thirdBound (var 0) (var 1)) rfl⟩

theorem crossover (s : Int) : first (s+s) s = second (s+s) s :=
  poly_eq (env4 s 0 0 0) (first (var 0+var 0) (var 0)) (second (var 0+var 0) (var 0)) rfl

theorem dominance (hp : 0 < p) (hs : 0 < s) :
    (p < s+s → second p s < first p s) ∧ (s+s < p → first p s < second p s) := by
  have h := int_mul_pos (int_add_pos_of_pos_of_nonneg hp (int_le_of_lt hp)) (int_mul_pos hs hs)
  constructor
  · intro ht
    apply int_lt_of_sub_pos
    have e : first p s - second p s = (p+p)*(s*s)*(s+s-p) :=
      poly_eq (env4 p s 0 0) (first (var 0) (var 1)-second (var 0) (var 1))
        ((var 0+var 0)*(var 1*var 1)*(var 1+var 1-var 0)) rfl
    rw [e]
    exact int_mul_pos h (int_pos_of_sub_lt ht)
  · intro ht
    apply int_lt_of_sub_pos
    have e : second p s - first p s = twiceGap p s :=
      poly_eq (env4 p s 0 0) (second (var 0) (var 1)-first (var 0) (var 1))
        (twiceGap (var 0) (var 1)) rfl
    rw [e]
    exact int_mul_pos h (int_pos_of_sub_lt ht)

def critical (p q : Int) := p*p - 3*p*q + q*q

theorem critical_bracket : critical 2618 1000 < 0 ∧ 0 < critical 2619 1000 :=
  ⟨int_lt_of_sub_succ (k := 75) rfl, positive_sound rfl⟩

-- Aₙ is stored multiplied by n!, and Tₘ by m!.
abbrev D0 := Degree.unit
abbrev D1 := up D0
abbrev D2 := up D1
abbrev D3 := up D2
abbrev D4 := up D3
abbrev D5 := up D4
abbrev D6 := up D5
abbrev D7 := up D6
abbrev D8 := up D7
abbrev D9 := up D8
abbrev D10 := up D9
abbrev D11 := up D10
abbrev D12 := up D11
abbrev D13 := up D12
abbrev D14 := up D13
abbrev D15 := up D14
abbrev D16 := up D15
abbrev D17 := up D16
def A0 : Row D0 := .last (1)
def A1 : Row D1 := .more (0) (.last (-2))
def A2 : Row D2 := .more (0) (.more (-4) (.last (4)))
def A3 : Row D3 := .more (0) (.more (-12) (.more (24) (.last (-8))))
def A4 : Row D4 := .more (0) (.more (-48) (.more (144) (.more (-96) (.last (16)))))
def A5 : Row D5 := .more (0) (.more (-240) (.more (960) (.more (-960) (.more (320) (.last (-32))))))
def A6 : Row D6 := .more (0) (.more (-1440) (.more (7200) (.more (-9600) (.more (4800) (.more (-960) (.last (64)))))))
def A7 : Row D7 := .more (0) (.more (-10080) (.more (60480) (.more (-100800) (.more (67200) (.more (-20160) (.more (2688) (.last (-128))))))))
def A8 : Row D8 := .more (0) (.more (-80640) (.more (564480) (.more (-1128960) (.more (940800) (.more (-376320) (.more (75264) (.more (-7168) (.last (256)))))))))

theorem recurrence2 :
    scale 2 A2 =
    plus (scale 4 (Y A1)) (plus (scale (-4) (X A1))
      (scale (0) (Y (Y A0)))) := rfl

theorem recurrence3 :
    scale 3 A3 =
    plus (scale 12 (Y A2)) (plus (scale (-6) (X A2))
      (scale (-6) (Y (Y A1)))) := rfl

theorem recurrence4 :
    scale 4 A4 =
    plus (scale 24 (Y A3)) (plus (scale (-8) (X A3))
      (scale (-24) (Y (Y A2)))) := rfl

theorem recurrence5 :
    scale 5 A5 =
    plus (scale 40 (Y A4)) (plus (scale (-10) (X A4))
      (scale (-60) (Y (Y A3)))) := rfl

theorem recurrence6 :
    scale 6 A6 =
    plus (scale 60 (Y A5)) (plus (scale (-12) (X A5))
      (scale (-120) (Y (Y A4)))) := rfl

theorem recurrence7 :
    scale 7 A7 =
    plus (scale 84 (Y A6)) (plus (scale (-14) (X A6))
      (scale (-210) (Y (Y A5)))) := rfl

theorem recurrence8 :
    scale 8 A8 =
    plus (scale 112 (Y A7)) (plus (scale (-16) (X A7))
      (scale (-336) (Y (Y A6)))) := rfl
def T3 : Row D3 := .more (6) (.more (6) (.more (3) (.last (1))))
def T4 : Row D4 := .more (24) (.more (24) (.more (12) (.more (4) (.last (1)))))
def T5 : Row D5 := .more (120) (.more (120) (.more (60) (.more (20) (.more (5) (.last (1))))))
def T6 : Row D6 := .more (720) (.more (720) (.more (360) (.more (120) (.more (30) (.more (6) (.last (1)))))))
def T7 : Row D7 := .more (5040) (.more (5040) (.more (2520) (.more (840) (.more (210) (.more (42) (.more (7) (.last (1))))))))
def T8 : Row D8 := .more (40320) (.more (40320) (.more (20160) (.more (6720) (.more (1680) (.more (336) (.more (56) (.more (8) (.last (1)))))))))
def T9 : Row D9 := .more (362880) (.more (362880) (.more (181440) (.more (60480) (.more (15120) (.more (3024) (.more (504) (.more (72) (.more (9) (.last (1))))))))))
def T10 : Row D10 := .more (3628800) (.more (3628800) (.more (1814400) (.more (604800) (.more (151200) (.more (30240) (.more (5040) (.more (720) (.more (90) (.more (10) (.last (1)))))))))))
def T11 : Row D11 := .more (39916800) (.more (39916800) (.more (19958400) (.more (6652800) (.more (1663200) (.more (332640) (.more (55440) (.more (7920) (.more (990) (.more (110) (.more (11) (.last (1))))))))))))
def T16 : Row D16 := .more (20922789888000) (.more (20922789888000) (.more (10461394944000) (.more (3487131648000) (.more (871782912000) (.more (174356582400) (.more (29059430400) (.more (4151347200) (.more (518918400) (.more (57657600) (.more (5765760) (.more (524160) (.more (43680) (.more (3360) (.more (240) (.more (16) (.last (1)))))))))))))))))
def T17 : Row D17 := .more (355687428096000) (.more (355687428096000) (.more (177843714048000) (.more (59281238016000) (.more (14820309504000) (.more (2964061900800) (.more (494010316800) (.more (70572902400) (.more (8821612800) (.more (980179200) (.more (98017920) (.more (8910720) (.more (742560) (.more (57120) (.more (4080) (.more (272) (.more (17) (.last (1))))))))))))))))))

-- P = 100 m! den(eHi) q^m (2 (r/100) T_m ± eHi A_n).
def P (r sign : Int) (taylor atom : Row d) :=
  plus (scale (2*r*1728000) taylor) (scale (sign*100*4697191) atom)

def P2_3 (r s : Int) := P r s T3 (scale 3 (Y (A2)))
def P2_4 (r s : Int) := P r s T4 (scale 12 (Y (Y (A2))))
def P2_11 (r s : Int) := P r s T11 (scale 19958400 (Y (Y (Y (Y (Y (Y (Y (Y (Y (A2)))))))))))

theorem failure2 : val 3 1 (P2_3 100 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 6862975199) rfl

theorem peak_failure2 : val 3 1 (P2_4 84 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 21189628799) rfl

theorem unit2_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P2_4 100 (1)) :=
  rational_pos _ (.fork .leaf .leaf) (by decide +kernel) p q hp hq

theorem unit2_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P2_4 100 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)))) (by decide +kernel) p q hp hq

theorem peak2_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P2_11 84 (1)) :=
  rational_pos _ (.fork .leaf .leaf) (by decide +kernel) p q hp hq

theorem peak2_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P2_11 84 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf .leaf) .leaf)) .leaf))) (by decide +kernel) p q hp hq
def P3_5 (r s : Int) := P r s T5 (scale 20 (Y (Y (A3))))
def P3_6 (r s : Int) := P r s T6 (scale 120 (Y (Y (Y (A3)))))
def P3_10 (r s : Int) := P r s T10 (scale 604800 (Y (Y (Y (Y (Y (Y (Y (A3)))))))))

theorem failure3 : val 5 1 (P3_5 100 (1)) < 0 :=
  int_lt_of_sub_succ (k := 530183719999) rfl

theorem peak_failure3 : val 4 1 (P3_6 76 (1)) < 0 :=
  int_lt_of_sub_succ (k := 738013631999) rfl

theorem unit3_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P3_6 100 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))) (by decide +kernel) p q hp hq

theorem unit3_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P3_6 100 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf .leaf)) (by decide +kernel) p q hp hq

theorem peak3_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P3_10 76 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))) (by decide +kernel) p q hp hq

theorem peak3_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P3_10 76 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf .leaf)) (by decide +kernel) p q hp hq
def P4_7 (r s : Int) := P r s T7 (scale 210 (Y (Y (Y (A4)))))
def P4_8 (r s : Int) := P r s T8 (scale 1680 (Y (Y (Y (Y (A4))))))
def P4_16 (r s : Int) := P r s T16 (scale 871782912000 (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (A4))))))))))))))

theorem failure4 : val 7 1 (P4_7 100 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 60581046287999) rfl

theorem peak_failure4 : val 6 1 (P4_8 69 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 577209072383999) rfl

theorem unit4_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P4_8 100 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf .leaf)) (by decide +kernel) p q hp hq

theorem unit4_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P4_8 100 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))) (by decide +kernel) p q hp hq

theorem peak4_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P4_16 69 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf .leaf))) (by decide +kernel) p q hp hq

theorem peak4_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P4_16 69 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))))))) (by decide +kernel) p q hp hq
def P5_8 (r s : Int) := P r s T8 (scale 336 (Y (Y (Y (A5)))))
def P5_9 (r s : Int) := P r s T9 (scale 3024 (Y (Y (Y (Y (A5))))))
def P5_16 (r s : Int) := P r s T16 (scale 174356582400 (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (A5)))))))))))))

theorem failure5 : val 8 1 (P5_8 100 (1)) < 0 :=
  int_lt_of_sub_succ (k := 2194139872665599) rfl

theorem peak_failure5 : val 7 1 (P5_9 65 (1)) < 0 :=
  int_lt_of_sub_succ (k := 1643193936921599) rfl

theorem unit5_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P5_9 100 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))) (by decide +kernel) p q hp hq

theorem unit5_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P5_9 100 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) (by decide +kernel) p q hp hq

theorem peak5_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P5_16 65 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))) (by decide +kernel) p q hp hq

theorem peak5_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P5_16 65 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) (by decide +kernel) p q hp hq
def P6_10 (r s : Int) := P r s T10 (scale 5040 (Y (Y (Y (Y (A6))))))
def P6_11 (r s : Int) := P r s T11 (scale 55440 (Y (Y (Y (Y (Y (A6)))))))
def P6_17 (r s : Int) := P r s T17 (scale 494010316800 (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (Y (A6)))))))))))))

theorem failure6 : val 10 1 (P6_10 100 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 715980236198399999) rfl

theorem peak_failure6 : val 9 1 (P6_11 62 (-1)) < 0 :=
  int_lt_of_sub_succ (k := 6580567529012735999) rfl

theorem unit6_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P6_11 100 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))) (by decide +kernel) p q hp hq

theorem unit6_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P6_11 100 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))) (by decide +kernel) p q hp hq

theorem peak6_plus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P6_17 62 (1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))) (by decide +kernel) p q hp hq

theorem peak6_minus (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    0 < val (.ofNat p) (.ofNat q) (P6_17 62 (-1)) :=
  rational_pos _ (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))) (by decide +kernel) p q hp hq

-- Formal derivative of the quadratic a₀ + a₁ t + a₂ t², homogenized
-- back to degree two. A2 carries a factor 2! throughout.
def slope2 : Row D2 → Row D2
  | .more _ (.more b (.last c)) => .more b (.more (c+c) (.last 0))

theorem stationary_equation (p q : Int) :
    val p q (slope2 A2) - val p q A2 = (-4)*critical p q :=
  poly_eq (env4 p q 0 0)
    (((-4)*(var 1*(var 1*1)) + var 0*(8*(var 1*1) + var 0*0)) -
     (0*(var 1*(var 1*1)) + var 0*((-4)*(var 1*1) + var 0*4)))
    ((-4)*(var 0*var 0 - 3*var 0*var 1 + var 1*var 1)) rfl

theorem symmetric_at_one : schur3 1 1 0 0 1 = -6 ∧ schur3 1 1 0 0 (-1) = 6 :=
  threeFold 1 1

theorem peak_order : (62 : Nat) < 65 ∧ (65 : Nat) < 69 ∧ (69 : Nat) < 76 ∧
    (76 : Nat) < 84 ∧ (84 : Nat) < 100 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩
#print axioms nat_add_left_comm
#print axioms nat_add_4
#print axioms nat_mul_assoc
#print axioms nat_add_mul
#print axioms nat_succ_add
#print axioms nat_add_right_cancel
#print axioms nat_sub_add_right
#print axioms nat_exists_add_of_le
#print axioms nat_mul_pos
#print axioms nat_pow_pos
#print axioms nat_mul_lt_mul_of_pos_right
#print axioms nat_add_lt_add_left
#print axioms nat_add_lt_add_right
#print axioms nat_mul_le_mul_left
#print axioms nat_mul_le_mul_right
#print axioms ofPair_zero_right
#print axioms ofPair_zero_left
#print axioms ofPair_add_left
#print axioms ofPair_eq_of_cross
#print axioms ofPair_toPair
#print axioms ofPair_canonical
#print axioms ofPair_neg
#print axioms ofPair_add_canon_ofNat
#print axioms ofPair_add_canon_negSucc
#print axioms ofPair_add_canon_mixed
#print axioms ofPair_add_canon_mixed2
#print axioms ofPair_add
#print axioms int_add_comm
#print axioms int_add_assoc
#print axioms int_add_left_comm
#print axioms int_zero_add
#print axioms int_add_zero
#print axioms int_add_left_neg
#print axioms int_add_right_neg
#print axioms int_neg_neg
#print axioms int_neg_add
#print axioms int_negOfNat_eq
#print axioms int_neg_ofNat
#print axioms int_zero_mul
#print axioms int_neg_zero
#print axioms int_neg_mul
#print axioms int_mul_comm
#print axioms int_mul_neg
#print axioms int_mul_zero
#print axioms int_one_mul
#print axioms int_mul_one
#print axioms int_ofNat_succ_mul
#print axioms int_ofNat_mul_add
#print axioms int_mul_add
#print axioms int_add_mul
#print axioms int_mul_assoc
#print axioms int_mul_left_comm
#print axioms int_sub_eq_add_neg
#print axioms int_le_of_sub_ofNat
#print axioms int_le_elim
#print axioms int_lt_of_sub_succ
#print axioms int_lt_elim
#print axioms int_sq_nonneg
#print axioms int_mul_pos
#print axioms int_add_nonneg
#print axioms int_add_pos_of_pos_of_nonneg
#print axioms int_le_of_sub_nonneg
#print axioms int_lt_of_sub_pos
#print axioms nat_eq_of_cmp_eq
#print axioms listNat_eq_of_cmp_eq
#print axioms evalMono_insert
#print axioms evalMono_merge
#print axioms pevalNorm_pinsertNonZero
#print axioms pevalNorm_pinsertTerm
#print axioms pevalNorm_padd
#print axioms pevalNorm_pneg
#print axioms pevalNorm_pmulTerm
#print axioms pevalNorm_pmul
#print axioms pevalNorm_pnorm
#print axioms poly_eq
#print axioms int_sub_zero
#print axioms int_sub_self
#print axioms int_le_refl
#print axioms int_le_trans
#print axioms int_le_antisymm
#print axioms int_le_total
#print axioms int_le_of_lt
#print axioms int_not_lt_of_le
#print axioms int_lt_or_le
#print axioms int_lt_of_le_of_lt
#print axioms int_lt_of_lt_of_le
#print axioms int_neg_le_neg
#print axioms int_nonneg_of_sub_le
#print axioms int_pos_of_sub_lt
#print axioms int_mul_nonneg
#print axioms Row.valX
#print axioms Row.valY
#print axioms Row.valScale
#print axioms Row.valPlus
#print axioms Row.evalX
#print axioms Row.evalY
#print axioms Row.valBasis
#print axioms Row.valSplit
#print axioms both
#print axioms positive_sound
#print axioms powN
#print axioms powP
#print axioms bernstein_pos
#print axioms joinRows
#print axioms cover
#print axioms rational_pos
#print axioms toeplitz_three
#print axioms toeplitz_four
#print axioms mul_zero_cases
#print axioms Sharp.mul
#print axioms Sharp.again
#print axioms Sharp.prefactor
#print axioms sub_zero_eq
#print axioms toeplitz_two
#print axioms boundary2
#print axioms boundary3
#print axioms boundary4
#print axioms margins
#print axioms regimeI
#print axioms regimeII
#print axioms twoFold
#print axioms oneAtom
#print axioms threeFold
#print axioms crossover
#print axioms dominance
#print axioms critical_bracket
#print axioms recurrence2
#print axioms recurrence3
#print axioms recurrence4
#print axioms recurrence5
#print axioms recurrence6
#print axioms recurrence7
#print axioms recurrence8
#print axioms failure2
#print axioms peak_failure2
#print axioms unit2_plus
#print axioms unit2_minus
#print axioms peak2_plus
#print axioms peak2_minus
#print axioms failure3
#print axioms peak_failure3
#print axioms unit3_plus
#print axioms unit3_minus
#print axioms peak3_plus
#print axioms peak3_minus
#print axioms failure4
#print axioms peak_failure4
#print axioms unit4_plus
#print axioms unit4_minus
#print axioms peak4_plus
#print axioms peak4_minus
#print axioms failure5
#print axioms peak_failure5
#print axioms unit5_plus
#print axioms unit5_minus
#print axioms peak5_plus
#print axioms peak5_minus
#print axioms failure6
#print axioms peak_failure6
#print axioms unit6_plus
#print axioms unit6_minus
#print axioms peak6_plus
#print axioms peak6_minus
#print axioms stationary_equation
#print axioms symmetric_at_one
#print axioms peak_order
end Krzyz
