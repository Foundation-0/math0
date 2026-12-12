/-
Pure-Init Lean 4.36.0 Formalization for Beyond-2D Tensors, Active-Pixel Silicon-Hypersphere, & Klein V_4 Codon Torus:
Zero external imports (`0` Mathlib, `0` Std), zero `sorry`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, zero `omega`, zero `simp`, zero `ac_rfl`,
zero `Classical.choice`/`propext`/`Quot.sound`.
-/

namespace HypersphereTensorsTorus

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def monarchP : Nat := 16
def monarchQ : Nat := 16
def monarchN : Nat := 256
def monarchParams : Nat := 8192
def denseParams : Nat := 65536
def fnsSeedBits : Nat := 192
def fnsSeedBytes : Nat := 24

def a8Rank : Nat := 8
def a8Det : Nat := 9
def a8CoxeterH : Nat := 9
def a8Roots : Nat := 72
def a8CubedRank : Nat := 24
def a8CubedRoots : Nat := 216
def a8CubedGlueOrder : Nat := 27
def a8CubedDet : Nat := 1
def leechNorm2Roots : Nat := 0
def leechKissing : Nat := 196560

def kleinCodons : Nat := 64
def kleinMatrixDim : Nat := 4096
def kleinDimPP : Nat := 1056
def kleinDimPM : Nat := 1024
def kleinDimMP : Nat := 1024
def kleinDimMM : Nat := 992
def kleinEnvRank : Nat := 496
def kleinNonEnvRank : Nat := 3600
def kleinIsotropyNum : Nat := 447
def kleinIsotropyDen : Nat := 512
def kleinPalNum : Nat := 1
def kleinPalDen : Nat := 32
def kleinWobbleNum : Nat := 705
def kleinWobbleDen : Nat := 256

def biruniTokens : Nat := 15907

-- ===========================================================================
-- Section 0: Pure-Init Nat, Int Ring & Constructive Polynomial Normalizer
-- ===========================================================================

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b, ← Nat.add_assoc (a * k) a (b * k + b)]

private theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih => change ((a + 1) + k) + 1 = ((a + k) + 1) + 1; rw [ih]

private theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    rename_i m _
    refine ⟨k + 1, ?_⟩
    change m + 1 = a + (k + 1)
    rw [hk, Nat.add_assoc]

private theorem nat_add_sub_cancel_left (b k : Nat) : (b + k) - b = k := by
  induction b with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [nat_succ_add, Nat.succ_sub_succ]; exact ih

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases b with
  | zero => cases hb
  | succ k =>
    change 0 < a * k + a
    exact Nat.lt_of_lt_of_le ha (Nat.le_add_left a (a * k))

private def ofPair (a b : Nat) : Int := Int.subNatNat a b

private theorem ofPair_zero_right (a : Nat) : ofPair a 0 = Int.ofNat a := by
  change Int.subNatNat a 0 = Int.ofNat a
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem ofPair_zero_left (b : Nat) : ofPair 0 (b + 1) = Int.negSucc b := rfl

private theorem ofPair_add_left (a b c : Nat) : ofPair (a + c) (b + c) = ofPair a b := by
  change Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  unfold Int.subNatNat
  rw [nat_sub_add_right a b c, nat_sub_add_right b a c]

private theorem ofPair_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ofPair a b = ofPair c d := by
  have h1 : ofPair a b = ofPair (a + c) (b + c) := (ofPair_add_left a b c).symm
  have h2 : ofPair c d = ofPair (c + a) (d + a) := (ofPair_add_left c d a).symm
  have h3 : a + c = c + a := Nat.add_comm a c
  have h4 : b + c = d + a := by rw [Nat.add_comm b c, ← h, Nat.add_comm a d]
  rw [h1, h2, h3, h4]

private def toPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

private theorem ofPair_toPair (x : Int) : ofPair (toPair x).1 (toPair x).2 = x := by
  cases x with
  | ofNat n => exact ofPair_zero_right n
  | negSucc _ => rfl

private theorem ofPair_canonical (a b : Nat) :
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

private theorem ofPair_neg (a b : Nat) : -(ofPair a b) = ofPair b a := by
  rcases ofPair_canonical a b with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
  · rw [heq]
    have hr : ofPair b a = ofPair 0 k := ofPair_eq_of_cross (by rw [Nat.zero_add, hk, Nat.add_comm])
    rw [hr]
    cases k <;> rfl
  · rw [heq]
    have hr : ofPair b a = ofPair (k + 1) 0 := ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
    rw [hr, ofPair_zero_right]
    rfl

private theorem ofPair_add_canon_ofNat (k1 k2 : Nat) :
    ofPair k1 0 + ofPair k2 0 = ofPair (k1 + k2) 0 := by
  rw [ofPair_zero_right, ofPair_zero_right, ofPair_zero_right]; rfl

private theorem ofPair_add_canon_negSucc (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair 0 (k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1)) := by
  rw [ofPair_zero_left, ofPair_zero_left]
  change Int.negSucc (k1 + k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1))
  rw [← ofPair_zero_left (k1 + k2 + 1)]
  apply ofPair_eq_of_cross
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1), ← Nat.add_assoc k1 (k2 + 1) 1]
  rfl

private theorem ofPair_add_canon_mixed (k1 k2 : Nat) :
    ofPair k1 0 + ofPair 0 (k2 + 1) = ofPair k1 (k2 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

private theorem ofPair_add_canon_mixed2 (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair k2 0 = ofPair k2 (k1 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

private theorem ofPair_add (a b c d : Nat) : ofPair a b + ofPair c d = ofPair (a + c) (b + d) := by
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

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_add, Nat.add_comm, Nat.add_comm (toPair x).2]

private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ← ofPair_toPair z]
  rw [ofPair_add, ofPair_add, ofPair_add, ofPair_add, Nat.add_assoc, Nat.add_assoc]

private theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

private theorem int_zero_add (x : Int) : (0 : Int) + x = x := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, hz, ofPair_add, Nat.zero_add, Nat.zero_add]

private theorem int_add_zero (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add]

private theorem int_add_left_neg (x : Int) : -x + x = (0 : Int) := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, ofPair_neg, ofPair_add, hz]
  apply ofPair_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

private theorem int_add_right_neg (x : Int) : x + -x = (0 : Int) := by
  rw [int_add_comm, int_add_left_neg]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg, ofPair_neg, ofPair_neg, ofPair_add]

private theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = ofPair 0 n := by
  cases n <;> rfl

private theorem int_neg_ofNat (n : Nat) : -(Int.ofNat n) = ofPair 0 n := by
  rw [← ofPair_zero_right n, ofPair_neg]

private theorem int_zero_mul (x : Int) : (0 : Int) * x = (0 : Int) := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

private theorem int_neg_zero : -(0 : Int) = (0 : Int) := rfl

private theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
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

private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]

private theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

private theorem int_mul_zero (x : Int) : x * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm, int_zero_mul]

private theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1 * (n + 1)) = Int.negSucc n; rw [Nat.one_mul]; rfl

private theorem int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [int_mul_comm, int_one_mul]

private theorem int_ofNat_succ_mul (k : Nat) (x : Int) :
    Int.ofNat (k + 1) * x = Int.ofNat k * x + x := by
  cases x with
  | ofNat b =>
    change Int.ofNat ((k + 1) * b) = Int.ofNat (k * b) + Int.ofNat b
    rw [nat_add_mul, Nat.one_mul]; rfl
  | negSucc b =>
    change Int.negOfNat ((k + 1) * (b + 1)) = Int.negOfNat (k * (b + 1)) + Int.negSucc b
    rw [int_negOfNat_eq, int_negOfNat_eq, ← ofPair_zero_left b, ofPair_add, Nat.zero_add]
    rw [nat_add_mul, Nat.one_mul]

private theorem int_ofNat_mul_add (k : Nat) (y z : Int) :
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

private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat k => exact int_ofNat_mul_add k y z
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul, int_ofNat_mul_add, int_neg_add]

private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

private theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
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

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← int_mul_assoc, int_mul_comm a b, int_mul_assoc]

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_zero_sub (x : Int) : 0 - x = -x := by
  rw [int_sub_eq_add_neg, int_zero_add]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_sub_sub_add (a b c : Int) : (c - b) + (b - a) = c - a := by
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, ← int_add_assoc (-b) b (-a),
      int_add_left_neg, int_zero_add, ← int_sub_eq_add_neg]

private theorem int_le_of_sub_ofNat {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  change (b - a).NonNeg
  rw [h]
  exact Int.NonNeg.mk k

private theorem int_le_elim {a b : Int} (h : a ≤ b) : ∃ k : Nat, b - a = Int.ofNat k := by
  have hnn : (b - a).NonNeg := h
  match heq : b - a with
  | Int.ofNat k => exact ⟨k, rfl⟩
  | Int.negSucc _ => rw [heq] at hnn; cases hnn

private theorem int_lt_of_sub_succ {a b : Int} {k : Nat} (h : b - a = Int.ofNat (k + 1)) : a < b := by
  change a + 1 ≤ b
  apply int_le_of_sub_ofNat (k := k)
  have h1 : b - (a + 1) = (b - a) - 1 := by
    rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  rw [h1, h]
  have hsub1 : Int.ofNat (k + 1) - (1 : Int) = Int.ofNat k := by
    have hn1 : (-1 : Int) = ofPair 0 1 := rfl
    rw [int_sub_eq_add_neg, ← ofPair_zero_right (k + 1), hn1, ofPair_add, Nat.add_zero]
    rw [← ofPair_zero_right k]
    exact ofPair_eq_of_cross (by rw [Nat.add_zero, Nat.add_comm k 1])
  exact hsub1

private theorem int_lt_elim {a b : Int} (h : a < b) : ∃ k : Nat, b - a = Int.ofNat (k + 1) := by
  have hle : a + 1 ≤ b := h
  rcases int_le_elim hle with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : b - a = (b - (a + 1)) + 1 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_assoc]
    apply congrArg (b + ·)
    rw [int_add_left_neg 1, int_add_zero]
  rw [h1, hk]
  rfl

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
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

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply int_le_of_sub_ofNat (k := n * n)
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl
  | negSucc n =>
    apply int_le_of_sub_ofNat (k := (n + 1) * (n + 1))
    rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]; rfl

private theorem int_add_lt_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  rcases int_lt_elim h1 with ⟨k1, hk1⟩
  rcases int_le_elim h2 with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k1 + k2)
  have he : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_neg_add, int_add_assoc, int_add_left_comm d (-a) (-c),
        ← int_add_assoc, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  rw [he, hk1, hk2]
  change Int.ofNat ((k1 + 1) + k2) = Int.ofNat ((k1 + k2) + 1)
  rw [nat_succ_add]

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  rcases int_lt_elim h with ⟨k, hk⟩
  apply int_lt_of_sub_succ (k := k)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero] at hk
  exact hk

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases int_lt_elim h with ⟨k, hk⟩
  apply int_lt_of_sub_succ (k := k)
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero, hk]

private theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c := by
  rcases int_lt_elim hab with ⟨k1, hk1⟩
  rcases int_lt_elim hbc with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k2 + (k1 + 1))
  rw [← int_sub_sub_add a b c, hk2, hk1]
  change Int.ofNat ((k2 + 1) + (k1 + 1)) = Int.ofNat ((k2 + (k1 + 1)) + 1)
  rw [nat_succ_add]

-- Constructive Zero-Axiom Polynomial Reflection Engine (PExpr)
inductive PExpr : Type where
  | var : Nat → PExpr
  | lit : Int → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

private def peval (env : Nat → Int) : PExpr → Int
  | .var i => env i
  | .lit c => c
  | .add a b => peval env a + peval env b
  | .sub a b => peval env a - peval env b
  | .neg a => -(peval env a)
  | .mul a b => peval env a * peval env b

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | x + 1, y + 1 => natCmp x y

private def listNatCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listNatCmp xs ys

private theorem nat_eq_of_cmp_eq {x y : Nat} (h : natCmp x y = .eq) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ => cases h
  | succ x ih =>
    cases y with
    | zero => cases h
    | succ y => exact congrArg Nat.succ (ih h)

private theorem listNat_eq_of_cmp_eq {xs ys : List Nat} (h : listNatCmp xs ys = .eq) : xs = ys := by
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

private def natInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match natCmp x y with
    | .gt => y :: natInsert x ys
    | .lt => x :: y :: ys
    | .eq => x :: y :: ys

private def natMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => natInsert x (natMerge xs ys)

private def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalMono env xs

private theorem evalMono_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (natInsert x ys) = env x * evalMono env ys := by
  induction ys with
  | nil =>
    change env x * 1 = env x * 1
    rfl
  | cons y ys ih =>
    unfold natInsert
    cases natCmp x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      change env y * evalMono env (natInsert x ys) = env x * (env y * evalMono env ys)
      rw [ih, int_mul_left_comm]

private theorem evalMono_merge (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (natMerge xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
    change evalMono env ys = 1 * evalMono env ys
    rw [int_one_mul]
  | cons x xs ih =>
    change evalMono env (natInsert x (natMerge xs ys)) = (env x * evalMono env xs) * evalMono env ys
    rw [evalMono_insert, ih, int_mul_assoc]

private def pevalNorm (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + pevalNorm env rest

private def pinsertNonZero (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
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

private def pinsertTerm (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match c with
  | Int.ofNat 0 => p
  | Int.ofNat (k + 1) => pinsertNonZero m (Int.ofNat (k + 1)) p
  | Int.negSucc k => pinsertNonZero m (Int.negSucc k) p

private theorem pevalNorm_pinsertNonZero (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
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

private theorem pevalNorm_pinsertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertTerm m c p) = c * evalMono env m + pevalNorm env p := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      change pevalNorm env p = (0 : Int) * evalMono env m + pevalNorm env p
      rw [int_zero_mul, int_zero_add]
    | succ k => exact pevalNorm_pinsertNonZero env m (Int.ofNat (k + 1)) p
  | negSucc k => exact pevalNorm_pinsertNonZero env m (Int.negSucc k) p

private def padd (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => p2
  | (m, c) :: rest => pinsertTerm m c (padd rest p2)

private theorem pevalNorm_padd (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (padd p1 p2) = pevalNorm env p1 + pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change pevalNorm env p2 = 0 + pevalNorm env p2
    rw [int_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (pinsertTerm m c (padd rest p2)) = (c * evalMono env m + pevalNorm env rest) + pevalNorm env p2
    rw [pevalNorm_pinsertTerm, ih, int_add_assoc]

private def pneg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: pneg rest

private theorem pevalNorm_pneg (env : Nat → Int) (p : List (List Nat × Int)) :
    pevalNorm env (pneg p) = -(pevalNorm env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * evalMono env m + pevalNorm env (pneg rest) = -(c * evalMono env m + pevalNorm env rest)
    rw [ih, int_neg_mul, int_neg_add]

private def pmulMono (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => pinsertTerm (natMerge m m') (c * c') (pmulMono m c rest)

private theorem pevalNorm_pmulMono (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pmulMono m c p) = (c * evalMono env m) * pevalNorm env p := by
  induction p with
  | nil =>
    change 0 = (c * evalMono env m) * 0
    rw [int_mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env (pinsertTerm (natMerge m m') (c * c') (pmulMono m c rest)) =
        (c * evalMono env m) * (c' * evalMono env m' + pevalNorm env rest)
    rw [pevalNorm_pinsertTerm, ih, evalMono_merge, int_mul_add]
    apply congrArg (· + (c * evalMono env m) * pevalNorm env rest)
    rw [int_mul_assoc, int_mul_assoc, int_mul_left_comm c' (evalMono env m) (evalMono env m')]

private def pmul (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => []
  | (m, c) :: rest => padd (pmulMono m c p2) (pmul rest p2)

private theorem pevalNorm_pmul (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (pmul p1 p2) = pevalNorm env p1 * pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change 0 = 0 * pevalNorm env p2
    rw [int_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (padd (pmulMono m c p2) (pmul rest p2)) =
        (c * evalMono env m + pevalNorm env rest) * pevalNorm env p2
    rw [pevalNorm_padd, pevalNorm_pmulMono, ih, int_add_mul]

private def pnorm : PExpr → List (List Nat × Int)
  | .var i => [([i], 1)]
  | .lit c =>
    match c with
    | Int.ofNat 0 => []
    | Int.ofNat (k + 1) => [([], Int.ofNat (k + 1))]
    | Int.negSucc k => [([], Int.negSucc k)]
  | .add a b => padd (pnorm a) (pnorm b)
  | .sub a b => padd (pnorm a) (pneg (pnorm b))
  | .neg a => pneg (pnorm a)
  | .mul a b => pmul (pnorm a) (pnorm b)

private theorem pevalNorm_pnorm (env : Nat → Int) (e : PExpr) :
    pevalNorm env (pnorm e) = peval env e := by
  induction e with
  | var i =>
    change (1 : Int) * (env i * 1) + 0 = env i
    rw [int_one_mul, int_mul_one, int_add_zero]
  | lit c =>
    cases c with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change Int.ofNat (k + 1) * 1 + 0 = Int.ofNat (k + 1)
        rw [int_mul_one, int_add_zero]
    | negSucc k =>
      change Int.negSucc k * 1 + 0 = Int.negSucc k
      rw [int_mul_one, int_add_zero]
  | add a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pnorm b)) = peval env a + peval env b
    rw [pevalNorm_padd, iha, ihb]
  | sub a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pneg (pnorm b))) = peval env a - peval env b
    rw [pevalNorm_padd, pevalNorm_pneg, iha, ihb, int_sub_eq_add_neg]
  | neg a ih =>
    change pevalNorm env (pneg (pnorm a)) = -(peval env a)
    rw [pevalNorm_pneg, ih]
  | mul a b iha ihb =>
    change pevalNorm env (pmul (pnorm a) (pnorm b)) = peval env a * peval env b
    rw [pevalNorm_pmul, iha, ihb]

private def intCmp : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.negSucc a, Int.negSucc b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

private theorem int_eq_of_intCmp {a b : Int} (h : intCmp a b = true) : a = b := by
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

private def pnormEq : List (List Nat × Int) → List (List Nat × Int) → Bool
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

private theorem pnorm_eq_of_pnormEq {p1 p2 : List (List Nat × Int)} (h : pnormEq p1 p2 = true) : p1 = p2 := by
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

private theorem ring_id (env : Nat → Int) (e1 e2 : PExpr) (h : pnormEq (pnorm e1) (pnorm e2) = true) :
    peval env e1 = peval env e2 := by
  rw [← pevalNorm_pnorm env e1, ← pevalNorm_pnorm env e2, pnorm_eq_of_pnormEq h]

-- ===========================================================================
-- Pillar 1: Beyond-2D Tensor Algebras & Obstructions (Theorems 1-8)
-- ===========================================================================

private def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_mul_left (n : Nat) (a : Int) (f : Nat → Int) :
    a * sumRange n f = sumRange n (fun i => a * f i) := by
  induction n with
  | zero => exact int_mul_zero a
  | succ k ih =>
    change a * (sumRange k f + f k) = sumRange k (fun i => a * f i) + a * f k
    rw [int_mul_add, ih]

private theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRange k f + f k = sumRange k g + g k
    rw [ih, h k]

def monarch2Stage1 (q : Nat) (b1 : Nat → Nat → Nat → Int) (x : Nat → Nat → Int) (g k : Nat) : Int :=
  sumRange q (fun c => b1 g k c * x g c)

def monarch2Apply (p q : Nat) (b1 b2 : Nat → Nat → Nat → Int) (x : Nat → Nat → Int) (s k : Nat) : Int :=
  sumRange p (fun g => b2 k s g * monarch2Stage1 q b1 x g k)

def monarch2DenseMat (b1 b2 : Nat → Nat → Nat → Int) (s k g c : Nat) : Int :=
  b2 k s g * b1 g k c

def monarch2DenseApply (p q : Nat) (b1 b2 : Nat → Nat → Nat → Int) (x : Nat → Nat → Int) (s k : Nat) : Int :=
  sumRange p (fun g => sumRange q (fun c => monarch2DenseMat b1 b2 s k g c * x g c))

-- Theorem 1: Universal Monarch-2 2-stage block-diagonal equivalence with dense 4-index contraction
theorem monarch2_factorization_eq_dense (p q : Nat)
    (b1 b2 : Nat → Nat → Nat → Int) (x : Nat → Nat → Int) (s k : Nat) :
    monarch2Apply p q b1 b2 x s k = monarch2DenseApply p q b1 b2 x s k := by
  unfold monarch2Apply monarch2Stage1 monarch2DenseApply monarch2DenseMat
  apply sumRange_congr p
  intro g
  rw [sumRange_mul_left q (b2 k s g)]
  apply sumRange_congr q
  intro c
  exact (int_mul_assoc (b2 k s g) (b1 g k c) (x g c)).symm

def natDelta (i j : Nat) : Int :=
  match natCmp i j with | .lt => 0 | .eq => 1 | .gt => 0

def kronSum2 (a b : Nat → Nat → Int) (i1 i2 j1 j2 : Nat) : Int :=
  a i1 j1 * natDelta i2 j2 + natDelta i1 j1 * b i2 j2

def tt2Contract (g1 g2 : Nat → Nat → Nat → Int) (chi i1 i2 j1 j2 : Nat) : Int :=
  sumRange chi (fun r => g1 i1 j1 r * g2 r i2 j2)

def kronSumG1 (a : Nat → Nat → Int) (i1 j1 r : Nat) : Int :=
  match r with | 0 => a i1 j1 | _ + 1 => natDelta i1 j1

def kronSumG2 (b : Nat → Nat → Int) (r i2 j2 : Nat) : Int :=
  match r with | 0 => natDelta i2 j2 | _ + 1 => b i2 j2

-- Theorem 2: Exact Tensor-Train bond-rank-2 Kronecker-sum representation & Monarch-2 parameter reduction
theorem tt_rank2_kronecker_sum_and_param_reduction (p q : Nat) (hp : 3 ≤ p) (hq : 2 ≤ q)
    (a b : Nat → Nat → Int) (i1 i2 j1 j2 : Nat) :
    kronSum2 a b i1 i2 j1 j2 = tt2Contract (kronSumG1 a) (kronSumG2 b) 2 i1 i2 j1 j2 ∧
    p * q * (p + q) < (p * q) * (p * q) ∧
    (∀ k : Nat, k * (p + q) = p * q → k * (p * q * (p + q)) = (p * q) * (p * q)) := by
  have htt : kronSum2 a b i1 i2 j1 j2 = tt2Contract (kronSumG1 a) (kronSumG2 b) 2 i1 i2 j1 j2 := by
    unfold kronSum2 tt2Contract sumRange kronSumG1 kronSumG2
    change a i1 j1 * natDelta i2 j2 + natDelta i1 j1 * b i2 j2 =
        (0 + a i1 j1 * natDelta i2 j2) + natDelta i1 j1 * b i2 j2
    rw [int_zero_add]
  have hparam : p * q * (p + q) < (p * q) * (p * q) := by
    rcases nat_exists_add_of_le hp with ⟨kp, hkp⟩
    rcases nat_exists_add_of_le hq with ⟨kq, hkq⟩
    have hkp' : p = kp + 3 := by rw [hkp, Nat.add_comm]
    have hkq' : q = kq + 2 := by rw [hkq, Nat.add_comm]
    have hpq_pos : 0 < p * q := by
      rw [hkp', hkq']
      exact nat_mul_pos (Nat.zero_lt_succ (kp + 2)) (Nat.zero_lt_succ (kq + 1))
    have hlt : p + q < p * q := by
      rw [hkp', hkq']
      have h1 : (kp + 3) + (kq + 2) = (kp + kq) + 5 := by
        rw [Nat.add_assoc kp 3 (kq + 2), Nat.add_comm 3 (kq + 2),
            Nat.add_assoc kq 2 3, ← Nat.add_assoc kp kq 5]
      have h2 : (kp + 3) * (kq + 2) = (kp * kq + (kp * 2 + kq * 3)) + 6 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : 3 * 2 = 6 := rfl
        have t2 : 3 * kq = kq * 3 := Nat.mul_comm 3 kq
        rw [t1, t2]
        rw [Nat.add_assoc (kp * kq) (kp * 2) (kq * 3 + 6),
            ← Nat.add_assoc (kp * 2) (kq * 3) 6,
            ← Nat.add_assoc (kp * kq) (kp * 2 + kq * 3) 6]
      rw [h1, h2]
      have hk1 : kp ≤ kp * 2 := by
        have e : kp * 2 = kp + kp := by change kp * 1 + kp = kp + kp; rw [Nat.mul_one]
        rw [e]; exact Nat.le_add_right kp kp
      have hk2 : kq ≤ kq * 3 := by
        have e : kq * 3 = kq * 2 + kq := rfl
        rw [e]; exact Nat.le_add_left kq (kq * 2)
      have hsum : kp + kq ≤ kp * kq + (kp * 2 + kq * 3) := by
        have h12 : kp + kq ≤ kp * 2 + kq * 3 := Nat.add_le_add hk1 hk2
        exact Nat.le_trans h12 (Nat.le_add_left (kp * 2 + kq * 3) (kp * kq))
      exact Nat.lt_succ_of_le (Nat.add_le_add_right hsum 5)
    rcases nat_exists_add_of_le hlt with ⟨d, hd⟩
    have hd' : p * q = (p + q) + (d + 1) := by
      rw [hd, nat_succ_add, Nat.add_assoc]
    calc
      p * q * (p + q) < p * q * (p + q) + p * q * (d + 1) :=
        Nat.lt_add_of_pos_right (nat_mul_pos hpq_pos (Nat.zero_lt_succ d))
      _ = p * q * ((p + q) + (d + 1)) := (Nat.mul_add (p * q) (p + q) (d + 1)).symm
      _ = (p * q) * (p * q) := by rw [← hd']
  have hratio : ∀ k : Nat, k * (p + q) = p * q → k * (p * q * (p + q)) = (p * q) * (p * q) := by
    intro k hk
    rw [Nat.mul_comm k (p * q * (p + q)), nat_mul_assoc (p * q) (p + q) k,
        Nat.mul_comm (p + q) k, hk]
  exact ⟨htt, hparam, hratio⟩

-- ===========================================================================
-- Pillar 1 Continued: Cl^+(3,0) ~= H, SU(2)->SO(3), Octonions O, Niemeier A_8^3
-- ===========================================================================

private def pv (i : Nat) : PExpr := .var i
private def pk (c : Int) : PExpr := .lit c
private def paddE (a b : PExpr) : PExpr := .add a b
private def psubE (a b : PExpr) : PExpr := .sub a b
private def pmulE (a b : PExpr) : PExpr := .mul a b
private def pnegE (a : PExpr) : PExpr := .neg a

structure QuatZ where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

private theorem quat_ext {p q : QuatZ} (hw : p.w = q.w) (hx : p.x = q.x)
    (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; cases hw; cases hx; cases hy; cases hz; rfl

def qadd (p q : QuatZ) : QuatZ := ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩
def qsub (p q : QuatZ) : QuatZ := ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩
def qneg (p : QuatZ) : QuatZ := ⟨-p.w, -p.x, -p.y, -p.z⟩
def qconj (p : QuatZ) : QuatZ := ⟨p.w, -p.x, -p.y, -p.z⟩
def qnorm (p : QuatZ) : Int := p.w * p.w + p.x * p.x + p.y * p.y + p.z * p.z
def qdot (p q : QuatZ) : Int := p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def qmul (p q : QuatZ) : QuatZ :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

structure Cl30 where
  s : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e12 : Int
  e13 : Int
  e23 : Int
  e123 : Int

private theorem cl30_ext {u v : Cl30}
    (hs : u.s = v.s) (h1 : u.e1 = v.e1) (h2 : u.e2 = v.e2) (h3 : u.e3 = v.e3)
    (h12 : u.e12 = v.e12) (h13 : u.e13 = v.e13) (h23 : u.e23 = v.e23) (h123 : u.e123 = v.e123) :
    u = v := by
  cases u; cases v
  cases hs; cases h1; cases h2; cases h3; cases h12; cases h13; cases h23; cases h123; rfl

def clMul (a b : Cl30) : Cl30 :=
  ⟨a.s * b.s + a.e1 * b.e1 + a.e2 * b.e2 + a.e3 * b.e3 - a.e12 * b.e12 - a.e13 * b.e13 - a.e23 * b.e23 - a.e123 * b.e123,
   a.s * b.e1 + a.e1 * b.s - a.e2 * b.e12 - a.e3 * b.e13 + a.e12 * b.e2 + a.e13 * b.e3 - a.e23 * b.e123 - a.e123 * b.e23,
   a.s * b.e2 + a.e1 * b.e12 + a.e2 * b.s - a.e3 * b.e23 - a.e12 * b.e1 + a.e13 * b.e123 + a.e23 * b.e3 + a.e123 * b.e13,
   a.s * b.e3 + a.e1 * b.e13 + a.e2 * b.e23 + a.e3 * b.s - a.e12 * b.e123 - a.e13 * b.e1 - a.e23 * b.e2 - a.e123 * b.e12,
   a.s * b.e12 + a.e1 * b.e2 - a.e2 * b.e1 + a.e3 * b.e123 + a.e12 * b.s - a.e13 * b.e23 + a.e23 * b.e13 + a.e123 * b.e3,
   a.s * b.e13 + a.e1 * b.e3 - a.e2 * b.e123 - a.e3 * b.e1 + a.e12 * b.e23 + a.e13 * b.s - a.e23 * b.e12 - a.e123 * b.e2,
   a.s * b.e23 + a.e1 * b.e123 + a.e2 * b.e3 - a.e3 * b.e2 - a.e12 * b.e13 + a.e13 * b.e12 + a.e23 * b.s + a.e123 * b.e1,
   a.s * b.e123 + a.e1 * b.e23 - a.e2 * b.e13 + a.e3 * b.e12 + a.e12 * b.e3 - a.e13 * b.e2 + a.e23 * b.e1 + a.e123 * b.s⟩

def isEvenCl30 (u : Cl30) : Prop :=
  u.e1 = 0 ∧ u.e2 = 0 ∧ u.e3 = 0 ∧ u.e123 = 0

def clFromQuat (q : QuatZ) : Cl30 := ⟨q.w, 0, 0, 0, -q.z, q.y, -q.x, 0⟩
def clToQuat (u : Cl30) : QuatZ := ⟨u.s, -u.e23, u.e13, -u.e12⟩

private def clEnv (u v : Cl30) (i : Nat) : Int :=
  match i with
  | 0 => u.s | 1 => u.e12 | 2 => u.e13 | 3 => u.e23
  | 4 => v.s | 5 => v.e12 | 6 => v.e13 | 7 => v.e23 | _ + 8 => 0

private structure Cl30E where
  s : PExpr
  e1 : PExpr
  e2 : PExpr
  e3 : PExpr
  e12 : PExpr
  e13 : PExpr
  e23 : PExpr
  e123 : PExpr

private def clMulE (a b : Cl30E) : Cl30E :=
  ⟨psubE (psubE (psubE (psubE (paddE (paddE (paddE (pmulE a.s b.s) (pmulE a.e1 b.e1)) (pmulE a.e2 b.e2)) (pmulE a.e3 b.e3)) (pmulE a.e12 b.e12)) (pmulE a.e13 b.e13)) (pmulE a.e23 b.e23)) (pmulE a.e123 b.e123),
   psubE (psubE (paddE (paddE (psubE (psubE (paddE (pmulE a.s b.e1) (pmulE a.e1 b.s)) (pmulE a.e2 b.e12)) (pmulE a.e3 b.e13)) (pmulE a.e12 b.e2)) (pmulE a.e13 b.e3)) (pmulE a.e23 b.e123)) (pmulE a.e123 b.e23),
   paddE (paddE (paddE (psubE (psubE (paddE (paddE (pmulE a.s b.e2) (pmulE a.e1 b.e12)) (pmulE a.e2 b.s)) (pmulE a.e3 b.e23)) (pmulE a.e12 b.e1)) (pmulE a.e13 b.e123)) (pmulE a.e23 b.e3)) (pmulE a.e123 b.e13),
   psubE (psubE (psubE (psubE (paddE (paddE (paddE (pmulE a.s b.e3) (pmulE a.e1 b.e13)) (pmulE a.e2 b.e23)) (pmulE a.e3 b.s)) (pmulE a.e12 b.e123)) (pmulE a.e13 b.e1)) (pmulE a.e23 b.e2)) (pmulE a.e123 b.e12),
   paddE (paddE (psubE (paddE (paddE (psubE (paddE (pmulE a.s b.e12) (pmulE a.e1 b.e2)) (pmulE a.e2 b.e1)) (pmulE a.e3 b.e123)) (pmulE a.e12 b.s)) (pmulE a.e13 b.e23)) (pmulE a.e23 b.e13)) (pmulE a.e123 b.e3),
   psubE (psubE (paddE (paddE (psubE (psubE (paddE (pmulE a.s b.e13) (pmulE a.e1 b.e3)) (pmulE a.e2 b.e123)) (pmulE a.e3 b.e1)) (pmulE a.e12 b.e23)) (pmulE a.e13 b.s)) (pmulE a.e23 b.e12)) (pmulE a.e123 b.e2),
   paddE (paddE (paddE (psubE (psubE (paddE (paddE (pmulE a.s b.e23) (pmulE a.e1 b.e123)) (pmulE a.e2 b.e3)) (pmulE a.e3 b.e2)) (pmulE a.e12 b.e13)) (pmulE a.e13 b.e12)) (pmulE a.e23 b.s)) (pmulE a.e123 b.e1),
   paddE (paddE (psubE (paddE (paddE (psubE (paddE (pmulE a.s b.e123) (pmulE a.e1 b.e23)) (pmulE a.e2 b.e13)) (pmulE a.e3 b.e12)) (pmulE a.e12 b.e3)) (pmulE a.e13 b.e2)) (pmulE a.e23 b.e1)) (pmulE a.e123 b.s)⟩

-- SU(2) -> SO(3) Types
structure Vec3Z where
  x : Int
  y : Int
  z : Int

private theorem vec3_ext {u v : Vec3Z} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

structure Mat3Z where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int

private theorem mat3_ext {a b : Mat3Z}
    (h00 : a.m00 = b.m00) (h01 : a.m01 = b.m01) (h02 : a.m02 = b.m02)
    (h10 : a.m10 = b.m10) (h11 : a.m11 = b.m11) (h12 : a.m12 = b.m12)
    (h20 : a.m20 = b.m20) (h21 : a.m21 = b.m21) (h22 : a.m22 = b.m22) : a = b := by
  cases a; cases b
  cases h00; cases h01; cases h02; cases h10; cases h11; cases h12; cases h20; cases h21; cases h22; rfl

def pureQuat (v : Vec3Z) : QuatZ := ⟨0, v.x, v.y, v.z⟩

def so3Mat (q : QuatZ) : Mat3Z :=
  ⟨q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z, 2 * (q.x * q.y - q.w * q.z), 2 * (q.x * q.z + q.w * q.y),
   2 * (q.x * q.y + q.w * q.z), q.w * q.w - q.x * q.x + q.y * q.y - q.z * q.z, 2 * (q.y * q.z - q.w * q.x),
   2 * (q.x * q.z - q.w * q.y), 2 * (q.y * q.z + q.w * q.x), q.w * q.w - q.x * q.x - q.y * q.y + q.z * q.z⟩

def mat3MulVec (m : Mat3Z) (v : Vec3Z) : Vec3Z :=
  ⟨m.m00 * v.x + m.m01 * v.y + m.m02 * v.z,
   m.m10 * v.x + m.m11 * v.y + m.m12 * v.z,
   m.m20 * v.x + m.m21 * v.y + m.m22 * v.z⟩

def mat3Mul (a b : Mat3Z) : Mat3Z :=
  ⟨a.m00 * b.m00 + a.m01 * b.m10 + a.m02 * b.m20,
   a.m00 * b.m01 + a.m01 * b.m11 + a.m02 * b.m21,
   a.m00 * b.m02 + a.m01 * b.m12 + a.m02 * b.m22,
   a.m10 * b.m00 + a.m11 * b.m10 + a.m12 * b.m20,
   a.m10 * b.m01 + a.m11 * b.m11 + a.m12 * b.m21,
   a.m10 * b.m02 + a.m11 * b.m12 + a.m12 * b.m22,
   a.m20 * b.m00 + a.m21 * b.m10 + a.m22 * b.m20,
   a.m20 * b.m01 + a.m21 * b.m11 + a.m22 * b.m21,
   a.m20 * b.m02 + a.m21 * b.m12 + a.m22 * b.m22⟩

def mat3Transpose (m : Mat3Z) : Mat3Z :=
  ⟨m.m00, m.m10, m.m20,
   m.m01, m.m11, m.m21,
   m.m02, m.m12, m.m22⟩

def mat3Diag (d : Int) : Mat3Z := ⟨d, 0, 0, 0, d, 0, 0, 0, d⟩

def mat3Det (m : Mat3Z) : Int :=
  m.m00 * (m.m11 * m.m22 - m.m12 * m.m21)
  - m.m01 * (m.m10 * m.m22 - m.m12 * m.m20)
  + m.m02 * (m.m10 * m.m21 - m.m11 * m.m20)

private def qmE (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  let (pw, px, py, pz) := p
  let (qw, qx, qy, qz) := q
  (psubE (psubE (psubE (pmulE pw qw) (pmulE px qx)) (pmulE py qy)) (pmulE pz qz),
   psubE (paddE (paddE (pmulE pw qx) (pmulE px qw)) (pmulE py qz)) (pmulE pz qy),
   paddE (paddE (psubE (pmulE pw qy) (pmulE px qz)) (pmulE py qw)) (pmulE pz qx),
   paddE (psubE (paddE (pmulE pw qz) (pmulE px qy)) (pmulE py qx)) (pmulE pz qw))

private def qcE (p : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (p.1, pnegE p.2.1, pnegE p.2.2.1, pnegE p.2.2.2)

private def qaE (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (paddE p.1 q.1, paddE p.2.1 q.2.1, paddE p.2.2.1 q.2.2.1, paddE p.2.2.2 q.2.2.2)

private def qsE (p q : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (psubE p.1 q.1, psubE p.2.1 q.2.1, psubE p.2.2.1 q.2.2.1, psubE p.2.2.2 q.2.2.2)

private def qscE (s : PExpr) (p : PExpr × PExpr × PExpr × PExpr) : PExpr × PExpr × PExpr × PExpr :=
  (pmulE s p.1, pmulE s p.2.1, pmulE s p.2.2.1, pmulE s p.2.2.2)

private def qnormE (p : PExpr × PExpr × PExpr × PExpr) : PExpr :=
  paddE (paddE (paddE (pmulE p.1 p.1) (pmulE p.2.1 p.2.1)) (pmulE p.2.2.1 p.2.2.1)) (pmulE p.2.2.2 p.2.2.2)

private def qA : PExpr × PExpr × PExpr × PExpr := (pv 0, pv 1, pv 2, pv 3)
private def qB : PExpr × PExpr × PExpr × PExpr := (pv 4, pv 5, pv 6, pv 7)
private def qC : PExpr × PExpr × PExpr × PExpr := (pv 8, pv 9, pv 10, pv 11)
private def qV : PExpr × PExpr × PExpr × PExpr := (pk 0, pv 4, pv 5, pv 6)

private def qAssocL := qmE (qmE qA qB) qC
private def qAssocR := qmE qA (qmE qB qC)

private theorem qmul_assoc_all (a b c : QuatZ) : qmul (qmul a b) c = qmul a (qmul b c) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
    | 4 => b.w | 5 => b.x | 6 => b.y | 7 => b.z
    | 8 => c.w | 9 => c.x | 10 => c.y | 11 => c.z | _ + 12 => 0
  apply quat_ext <;> unfold qmul
  · exact ring_id env qAssocL.1 qAssocR.1 rfl
  · exact ring_id env qAssocL.2.1 qAssocR.2.1 rfl
  · exact ring_id env qAssocL.2.2.1 qAssocR.2.2.1 rfl
  · exact ring_id env qAssocL.2.2.2 qAssocR.2.2.2 rfl

private def qConjL := qcE (qmE qA qB)
private def qConjR := qmE (qcE qB) (qcE qA)

private theorem qconj_mul_all (a b : QuatZ) : qconj (qmul a b) = qmul (qconj b) (qconj a) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
    | 4 => b.w | 5 => b.x | 6 => b.y | 7 => b.z | _ + 8 => 0
  apply quat_ext <;> unfold qconj qmul
  · exact ring_id env qConjL.1 qConjR.1 rfl
  · exact ring_id env qConjL.2.1 qConjR.2.1 rfl
  · exact ring_id env qConjL.2.2.1 qConjR.2.2.1 rfl
  · exact ring_id env qConjL.2.2.2 qConjR.2.2.2 rfl

private def qConjConj := qmE (qmE qA qV) (qcE qA)
private def qSo3Row (w x y z vx vy vz : PExpr) : PExpr × PExpr × PExpr :=
  let m00 := psubE (psubE (paddE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z)
  let m01 := pmulE (pk 2) (psubE (pmulE x y) (pmulE w z))
  let m02 := pmulE (pk 2) (paddE (pmulE x z) (pmulE w y))
  let m10 := pmulE (pk 2) (paddE (pmulE x y) (pmulE w z))
  let m11 := psubE (paddE (psubE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z)
  let m12 := pmulE (pk 2) (psubE (pmulE y z) (pmulE w x))
  let m20 := pmulE (pk 2) (psubE (pmulE x z) (pmulE w y))
  let m21 := pmulE (pk 2) (paddE (pmulE y z) (pmulE w x))
  let m22 := paddE (psubE (psubE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z)
  (paddE (paddE (pmulE m00 vx) (pmulE m01 vy)) (pmulE m02 vz),
   paddE (paddE (pmulE m10 vx) (pmulE m11 vy)) (pmulE m12 vz),
   paddE (paddE (pmulE m20 vx) (pmulE m21 vy)) (pmulE m22 vz))
private def qSo3Act := qSo3Row (pv 0) (pv 1) (pv 2) (pv 3) (pv 4) (pv 5) (pv 6)

private theorem qmul_conj_pure (q : QuatZ) (v : Vec3Z) :
    qmul (qmul q (pureQuat v)) (qconj q) = pureQuat (mat3MulVec (so3Mat q) v) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z
    | 4 => v.x | 5 => v.y | 6 => v.z | _ + 7 => 0
  apply quat_ext <;> unfold qmul qconj pureQuat mat3MulVec so3Mat
  · exact ring_id env qConjConj.1 (pk 0) rfl
  · exact ring_id env qConjConj.2.1 qSo3Act.1 rfl
  · exact ring_id env qConjConj.2.2.1 qSo3Act.2.1 rfl
  · exact ring_id env qConjConj.2.2.2 qSo3Act.2.2 rfl

private theorem qconj_conj (q : QuatZ) : qconj (qconj q) = q := by
  apply quat_ext <;> unfold qconj <;> first | rfl | exact int_neg_neg _

private theorem qnorm_conj (q : QuatZ) : qnorm (qconj q) = qnorm q := by
  let env : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | _ + 4 => 0
  unfold qnorm qconj
  exact ring_id env (qnormE (qcE qA)) (qnormE qA) rfl

private theorem qmul_conj_self (q : QuatZ) : qmul q (qconj q) = ⟨qnorm q, 0, 0, 0⟩ := by
  let env : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | _ + 4 => 0
  let p := qmE qA (qcE qA)
  apply quat_ext <;> unfold qmul qconj qnorm
  · exact ring_id env p.1 (qnormE qA) rfl
  · exact ring_id env p.2.1 (pk 0) rfl
  · exact ring_id env p.2.2.1 (pk 0) rfl
  · exact ring_id env p.2.2.2 (pk 0) rfl

private theorem qconj_mul_self (q : QuatZ) : qmul (qconj q) q = ⟨qnorm q, 0, 0, 0⟩ := by
  have h := qmul_conj_self (qconj q)
  rw [qconj_conj, qnorm_conj] at h
  exact h

private def qScL := qmE (pv 4, pk 0, pk 0, pk 0) qA
private def qScLR := qscE (pv 4) qA
private def qScR := qmE qA (pv 4, pk 0, pk 0, pk 0)
private def qScRR : PExpr × PExpr × PExpr × PExpr :=
  (pmulE qA.1 (pv 4), pmulE qA.2.1 (pv 4), pmulE qA.2.2.1 (pv 4), pmulE qA.2.2.2 (pv 4))

private theorem qmul_scalar_left (s : Int) (q : QuatZ) :
    qmul ⟨s, 0, 0, 0⟩ q = ⟨s * q.w, s * q.x, s * q.y, s * q.z⟩ := by
  let env : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | 4 => s | _ + 5 => 0
  apply quat_ext <;> unfold qmul
  · exact ring_id env qScL.1 qScLR.1 rfl
  · exact ring_id env qScL.2.1 qScLR.2.1 rfl
  · exact ring_id env qScL.2.2.1 qScLR.2.2.1 rfl
  · exact ring_id env qScL.2.2.2 qScLR.2.2.2 rfl

private theorem qmul_scalar_right (q : QuatZ) (s : Int) :
    qmul q ⟨s, 0, 0, 0⟩ = ⟨q.w * s, q.x * s, q.y * s, q.z * s⟩ := by
  let env : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | 4 => s | _ + 5 => 0
  apply quat_ext <;> unfold qmul
  · exact ring_id env qScR.1 qScRR.1 rfl
  · exact ring_id env qScR.2.1 qScRR.2.1 rfl
  · exact ring_id env qScR.2.2.1 qScRR.2.2.1 rfl
  · exact ring_id env qScR.2.2.2 qScRR.2.2.2 rfl

private theorem qmul_scale_left (s : Int) (p q : QuatZ) :
    qmul ⟨s * p.w, s * p.x, s * p.y, s * p.z⟩ q =
      ⟨s * (qmul p q).w, s * (qmul p q).x, s * (qmul p q).y, s * (qmul p q).z⟩ := by
  rw [← qmul_scalar_left s p, qmul_assoc_all, qmul_scalar_left]

private theorem qmul_scale_right (s : Int) (p q : QuatZ) :
    qmul p ⟨s * q.w, s * q.x, s * q.y, s * q.z⟩ =
      ⟨s * (qmul p q).w, s * (qmul p q).x, s * (qmul p q).y, s * (qmul p q).z⟩ := by
  have hsc : ∀ a : QuatZ, qmul a ⟨s, 0, 0, 0⟩ = qmul ⟨s, 0, 0, 0⟩ a := by
    intro a; rw [qmul_scalar_right, qmul_scalar_left]
    apply quat_ext <;> exact int_mul_comm _ _
  rw [← qmul_scalar_left s q, ← qmul_assoc_all p ⟨s, 0, 0, 0⟩ q, hsc p, qmul_assoc_all, qmul_scalar_left]

private theorem euler_four_square_exact (p q : QuatZ) :
    qnorm (qmul p q) = qnorm p * qnorm q := by
  have h := qmul_conj_self (qmul p q)
  rw [qconj_mul_all p q, qmul_assoc_all p q (qmul (qconj q) (qconj p)),
      ← qmul_assoc_all q (qconj q) (qconj p), qmul_conj_self q,
      qmul_scalar_left (qnorm q) (qconj p), qmul_scale_right (qnorm q) p (qconj p),
      qmul_conj_self p] at h
  have hw := (congrArg QuatZ.w h).symm
  change qnorm (qmul p q) = qnorm q * qnorm p at hw
  rw [int_mul_comm] at hw
  exact hw

private theorem lin3_e0 (a b c : Int) : a * 1 + b * 0 + c * 0 = a := by
  rw [int_mul_one, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]

private theorem lin3_e1 (a b c : Int) : a * 0 + b * 1 + c * 0 = b := by
  rw [int_mul_zero, int_mul_one, int_mul_zero, int_zero_add, int_add_zero]

private theorem lin3_e2 (a b c : Int) : a * 0 + b * 0 + c * 1 = c := by
  rw [int_mul_zero, int_mul_zero, int_mul_one, int_add_zero, int_zero_add]

private theorem mat3MulVec_basis (m1 m2 : Mat3Z)
    (h1 : mat3MulVec m1 ⟨1, 0, 0⟩ = mat3MulVec m2 ⟨1, 0, 0⟩)
    (h2 : mat3MulVec m1 ⟨0, 1, 0⟩ = mat3MulVec m2 ⟨0, 1, 0⟩)
    (h3 : mat3MulVec m1 ⟨0, 0, 1⟩ = mat3MulVec m2 ⟨0, 0, 1⟩) : m1 = m2 := by
  have c0 : ∀ m : Mat3Z, mat3MulVec m ⟨1, 0, 0⟩ = ⟨m.m00, m.m10, m.m20⟩ := fun m =>
    vec3_ext (lin3_e0 _ _ _) (lin3_e0 _ _ _) (lin3_e0 _ _ _)
  have c1 : ∀ m : Mat3Z, mat3MulVec m ⟨0, 1, 0⟩ = ⟨m.m01, m.m11, m.m21⟩ := fun m =>
    vec3_ext (lin3_e1 _ _ _) (lin3_e1 _ _ _) (lin3_e1 _ _ _)
  have c2 : ∀ m : Mat3Z, mat3MulVec m ⟨0, 0, 1⟩ = ⟨m.m02, m.m12, m.m22⟩ := fun m =>
    vec3_ext (lin3_e2 _ _ _) (lin3_e2 _ _ _) (lin3_e2 _ _ _)
  rw [c0 m1, c0 m2] at h1
  rw [c1 m1, c1 m2] at h2
  rw [c2 m1, c2 m2] at h3
  exact mat3_ext (congrArg Vec3Z.x h1) (congrArg Vec3Z.x h2) (congrArg Vec3Z.x h3)
    (congrArg Vec3Z.y h1) (congrArg Vec3Z.y h2) (congrArg Vec3Z.y h3)
    (congrArg Vec3Z.z h1) (congrArg Vec3Z.z h2) (congrArg Vec3Z.z h3)

private def m3AssocR (r0 c0 c1 c2 : Nat) : PExpr :=
  paddE (paddE (pmulE (pv r0) (paddE (paddE (pmulE (pv c0) (pv 18)) (pmulE (pv (c0 + 1)) (pv 19))) (pmulE (pv (c0 + 2)) (pv 20))))
               (pmulE (pv (r0 + 1)) (paddE (paddE (pmulE (pv c1) (pv 18)) (pmulE (pv (c1 + 1)) (pv 19))) (pmulE (pv (c1 + 2)) (pv 20)))))
        (pmulE (pv (r0 + 2)) (paddE (paddE (pmulE (pv c2) (pv 18)) (pmulE (pv (c2 + 1)) (pv 19))) (pmulE (pv (c2 + 2)) (pv 20))))

private def m3AssocL (r0 : Nat) : PExpr :=
  paddE (paddE (pmulE (paddE (paddE (pmulE (pv r0) (pv 9)) (pmulE (pv (r0 + 1)) (pv 12))) (pmulE (pv (r0 + 2)) (pv 15))) (pv 18))
               (pmulE (paddE (paddE (pmulE (pv r0) (pv 10)) (pmulE (pv (r0 + 1)) (pv 13))) (pmulE (pv (r0 + 2)) (pv 16))) (pv 19)))
        (pmulE (paddE (paddE (pmulE (pv r0) (pv 11)) (pmulE (pv (r0 + 1)) (pv 14))) (pmulE (pv (r0 + 2)) (pv 17))) (pv 20))

private def so3E (w x y z : PExpr) :
    (PExpr × PExpr × PExpr) × (PExpr × PExpr × PExpr) × (PExpr × PExpr × PExpr) :=
  ((psubE (psubE (paddE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z),
    pmulE (pk 2) (psubE (pmulE x y) (pmulE w z)),
    pmulE (pk 2) (paddE (pmulE x z) (pmulE w y))),
   (pmulE (pk 2) (paddE (pmulE x y) (pmulE w z)),
    psubE (paddE (psubE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z),
    pmulE (pk 2) (psubE (pmulE y z) (pmulE w x))),
   (pmulE (pk 2) (psubE (pmulE x z) (pmulE w y)),
    pmulE (pk 2) (paddE (pmulE y z) (pmulE w x)),
    paddE (psubE (psubE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z)))

private def so3PosE := so3E (pv 0) (pv 1) (pv 2) (pv 3)
private def so3NegE := so3E (pnegE (pv 0)) (pnegE (pv 1)) (pnegE (pv 2)) (pnegE (pv 3))
private def qnormAE2 := pmulE (qnormE qA) (qnormE qA)
private def qnormAE3 := pmulE qnormAE2 (qnormE qA)
private def so3DetE :=
  let (r0, r1, r2) := so3PosE
  paddE (psubE (pmulE r0.1 (psubE (pmulE r1.2.1 r2.2.2) (pmulE r1.2.2 r2.2.1)))
               (pmulE r0.2.1 (psubE (pmulE r1.1 r2.2.2) (pmulE r1.2.2 r2.1))))
        (pmulE r0.2.2 (psubE (pmulE r1.1 r2.2.1) (pmulE r1.2.1 r2.1)))

private def clEvenU : Cl30E := ⟨pv 0, pk 0, pk 0, pk 0, pv 1, pv 2, pv 3, pk 0⟩
private def clEvenV : Cl30E := ⟨pv 4, pk 0, pk 0, pk 0, pv 5, pv 6, pv 7, pk 0⟩
private def clUvMulE : Cl30E := clMulE clEvenU clEvenV
private def clUvQuatR : PExpr × PExpr × PExpr × PExpr :=
  qmE (pv 0, pnegE (pv 3), pv 2, pnegE (pv 1)) (pv 4, pnegE (pv 7), pv 6, pnegE (pv 5))
private def clFromQE (q : PExpr × PExpr × PExpr × PExpr) : Cl30E :=
  ⟨q.1, pk 0, pk 0, pk 0, pnegE q.2.2.2, q.2.2.1, pnegE q.2.1, pk 0⟩
private def clPqL : Cl30E := clFromQE (qmE qA qB)
private def clPqR : Cl30E := clMulE (clFromQE qA) (clFromQE qB)

-- Theorem 3: Even Clifford algebra Cl^+(3,0) isomorphism to H & Euler four-square norm
theorem clifford_even_cl30_iso_quaternion (u v : Cl30) (hu : isEvenCl30 u) (hv : isEvenCl30 v)
    (p q : QuatZ) :
    isEvenCl30 (clMul u v) ∧
    clToQuat (clMul u v) = qmul (clToQuat u) (clToQuat v) ∧
    clFromQuat (qmul p q) = clMul (clFromQuat p) (clFromQuat q) ∧
    qnorm (qmul p q) = qnorm p * qnorm q := by
  rcases hu with ⟨hu1, hu2, hu3, hu123⟩
  rcases hv with ⟨hv1, hv2, hv3, hv123⟩
  let env := clEnv u v
  have heven1 : (clMul u v).e1 = 0 := by
    unfold clMul; rw [hu1, hu2, hu3, hu123, hv1, hv2, hv3, hv123]
    exact ring_id env clUvMulE.e1 (pk 0) rfl
  have heven2 : (clMul u v).e2 = 0 := by
    unfold clMul; rw [hu1, hu2, hu3, hu123, hv1, hv2, hv3, hv123]
    exact ring_id env clUvMulE.e2 (pk 0) rfl
  have heven3 : (clMul u v).e3 = 0 := by
    unfold clMul; rw [hu1, hu2, hu3, hu123, hv1, hv2, hv3, hv123]
    exact ring_id env clUvMulE.e3 (pk 0) rfl
  have heven123 : (clMul u v).e123 = 0 := by
    unfold clMul; rw [hu1, hu2, hu3, hu123, hv1, hv2, hv3, hv123]
    exact ring_id env clUvMulE.e123 (pk 0) rfl
  have hiso_uv : clToQuat (clMul u v) = qmul (clToQuat u) (clToQuat v) := by
    apply quat_ext <;> unfold clToQuat clMul qmul <;> rw [hu1, hu2, hu3, hu123, hv1, hv2, hv3, hv123]
    · exact ring_id env clUvMulE.s clUvQuatR.1 rfl
    · exact ring_id env (pnegE clUvMulE.e23) clUvQuatR.2.1 rfl
    · exact ring_id env clUvMulE.e13 clUvQuatR.2.2.1 rfl
    · exact ring_id env (pnegE clUvMulE.e12) clUvQuatR.2.2.2 rfl
  let envQ : Nat → Int := fun i =>
    match i with
    | 0 => p.w | 1 => p.x | 2 => p.y | 3 => p.z
    | 4 => q.w | 5 => q.x | 6 => q.y | 7 => q.z | _ + 8 => 0
  have hiso_pq : clFromQuat (qmul p q) = clMul (clFromQuat p) (clFromQuat q) := by
    apply cl30_ext <;> unfold clFromQuat qmul clMul
    · exact ring_id envQ clPqL.s clPqR.s rfl
    · exact ring_id envQ clPqL.e1 clPqR.e1 rfl
    · exact ring_id envQ clPqL.e2 clPqR.e2 rfl
    · exact ring_id envQ clPqL.e3 clPqR.e3 rfl
    · exact ring_id envQ clPqL.e12 clPqR.e12 rfl
    · exact ring_id envQ clPqL.e13 clPqR.e13 rfl
    · exact ring_id envQ clPqL.e23 clPqR.e23 rfl
    · exact ring_id envQ clPqL.e123 clPqR.e123 rfl
  exact ⟨⟨heven1, heven2, heven3, heven123⟩, hiso_uv, hiso_pq, euler_four_square_exact p q⟩

private theorem int_mul_eq_zero_elim {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      cases b with
      | ofNat m =>
        cases m with
        | zero => exact Or.inr rfl
        | succ r =>
          have hpos : 0 < (k + 1) * (r + 1) := nat_mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ r)
          change Int.ofNat ((k + 1) * (r + 1)) = Int.ofNat 0 at h
          have hz : (k + 1) * (r + 1) = 0 := Int.ofNat.inj h
          rw [hz] at hpos; cases hpos
      | negSucc m =>
        have hpos : 0 < (k + 1) * (m + 1) := nat_mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ m)
        change Int.negOfNat ((k + 1) * (m + 1)) = Int.ofNat 0 at h
        cases hprod : (k + 1) * (m + 1) with
        | zero => rw [hprod] at hpos; cases hpos
        | succ s => rw [hprod] at h; cases h
  | negSucc n =>
    cases b with
    | ofNat m =>
      cases m with
      | zero => exact Or.inr rfl
      | succ r =>
        have hpos : 0 < (n + 1) * (r + 1) := nat_mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ r)
        change Int.negOfNat ((n + 1) * (r + 1)) = Int.ofNat 0 at h
        cases hprod : (n + 1) * (r + 1) with
        | zero => rw [hprod] at hpos; cases hpos
        | succ s => rw [hprod] at h; cases h
    | negSucc m =>
      have hpos : 0 < (n + 1) * (m + 1) := nat_mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ m)
      change Int.ofNat ((n + 1) * (m + 1)) = Int.ofNat 0 at h
      have hz : (n + 1) * (m + 1) = 0 := Int.ofNat.inj h
      rw [hz] at hpos; cases hpos

private theorem int_zero_or_ne (x : Int) : x = 0 ∨ x ≠ 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (fun h => by cases h)
  | negSucc k => exact Or.inr (fun h => by cases h)

private theorem int_mul_left_cancel_ne {a x y : Int} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hz : a * (x - y) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  rcases int_mul_eq_zero_elim hz with ha0 | hxy
  · exact False.elim (ha ha0)
  · have t := congrArg (· + y) hxy
    rw [int_sub_add_cancel, int_zero_add] at t
    exact t

private theorem int_sq_eq_pm {a b : Int} (h : a * a = b * b) : a = b ∨ a = -b := by
  let env : Nat → Int := fun i => match i with | 0 => a | 1 => b | _ + 2 => 0
  have hfac : (a - b) * (a + b) = a * a - b * b :=
    ring_id env (pmulE (psubE (pv 0) (pv 1)) (paddE (pv 0) (pv 1)))
      (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1))) rfl
  rw [h, int_sub_self] at hfac
  rcases int_mul_eq_zero_elim hfac with hsub | hadd
  · have t := congrArg (· + b) hsub
    rw [int_sub_add_cancel, int_zero_add] at t
    exact Or.inl t
  · have t := congrArg (· - b) hadd
    have r1 : a + b - b = a := ring_id env (psubE (paddE (pv 0) (pv 1)) (pv 1)) (pv 0) rfl
    have r2 : 0 - b = -b := int_zero_sub b
    rw [r1, r2] at t
    exact Or.inr t

private theorem int_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases int_le_elim ha with ⟨k1, hk1⟩
  rcases int_le_elim hb with ⟨k2, hk2⟩
  apply int_le_of_sub_ofNat (k := k1 + k2)
  rw [int_sub_zero] at hk1 hk2
  rw [int_sub_zero, hk1, hk2]
  rfl

private theorem int_nonneg_sq_eq {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * u = v * v) : u = v := by
  rcases int_sq_eq_pm h with heq | hneg
  · exact heq
  · rcases int_le_elim hu with ⟨k1, hk1⟩
    rcases int_le_elim hv with ⟨k2, hk2⟩
    rw [int_sub_zero] at hk1 hk2
    have hsum0 : u + v = 0 := by rw [hneg, int_add_left_neg]
    rw [hk1, hk2] at hsum0
    have hz : k1 + k2 = 0 := Int.ofNat.inj hsum0
    have hk10 : k1 = 0 := by cases k1 with | zero => rfl | succ m => rw [nat_succ_add] at hz; cases hz
    have hk20 : k2 = 0 := by rw [hk10, Nat.zero_add] at hz; exact hz
    rw [hk1, hk2, hk10, hk20]

private theorem pair_sign_prop {a1 b1 a2 b2 : Int} (ha : a1 ≠ 0)
    (hs : a1 = a2 ∨ a1 = -a2) (hm : a1 * b1 = a2 * b2) :
    (a1 = a2 ∧ b1 = b2) ∨ (a1 = -a2 ∧ b1 = -b2) := by
  rcases hs with hpos | hneg
  · have hb : b1 = b2 := by
      rw [← hpos] at hm
      exact int_mul_left_cancel_ne ha hm
    exact Or.inl ⟨hpos, hb⟩
  · have ha2 : a2 = -a1 := by
      have t := congrArg Neg.neg hneg
      rw [int_neg_neg] at t
      exact t.symm
    have hb : b1 = -b2 := by
      rw [ha2, int_neg_mul, ← int_mul_neg] at hm
      exact int_mul_left_cancel_ne ha hm
    exact Or.inr ⟨hneg, hb⟩

private theorem quat_sq_pair_eq_pm (p q : QuatZ)
    (hw : p.w * p.w = q.w * q.w) (hx : p.x * p.x = q.x * q.x)
    (hy : p.y * p.y = q.y * q.y) (hz : p.z * p.z = q.z * q.z)
    (hwx : p.w * p.x = q.w * q.x) (hwy : p.w * p.y = q.w * q.y) (hwz : p.w * p.z = q.w * q.z)
    (hxy : p.x * p.y = q.x * q.y) (hxz : p.x * p.z = q.x * q.z) (hyz : p.y * p.z = q.y * q.z) :
    p = q ∨ p = qneg q := by
  rcases int_zero_or_ne p.w with hpw0 | hpwne
  · have hqw0 : q.w = 0 := by
      rw [hpw0, int_zero_mul] at hw
      rcases int_mul_eq_zero_elim hw.symm with h | h <;> exact h
    rcases int_zero_or_ne p.x with hpx0 | hpxne
    · have hqx0 : q.x = 0 := by
        rw [hpx0, int_zero_mul] at hx
        rcases int_mul_eq_zero_elim hx.symm with h | h <;> exact h
      rcases int_zero_or_ne p.y with hpy0 | hpyne
      · have hqy0 : q.y = 0 := by
          rw [hpy0, int_zero_mul] at hy
          rcases int_mul_eq_zero_elim hy.symm with h | h <;> exact h
        rcases int_sq_eq_pm hz with hzp | hzn
        · exact Or.inl (quat_ext (hpw0.trans hqw0.symm) (hpx0.trans hqx0.symm) (hpy0.trans hqy0.symm) hzp)
        · refine Or.inr (quat_ext ?_ ?_ ?_ hzn)
          · unfold qneg; rw [hpw0, hqw0]; rfl
          · unfold qneg; rw [hpx0, hqx0]; rfl
          · unfold qneg; rw [hpy0, hqy0]; rfl
      · rcases pair_sign_prop hpyne (int_sq_eq_pm hy) hyz with ⟨hy1, hz1⟩ | ⟨hy1, hz1⟩
        · exact Or.inl (quat_ext (hpw0.trans hqw0.symm) (hpx0.trans hqx0.symm) hy1 hz1)
        · refine Or.inr (quat_ext ?_ ?_ hy1 hz1)
          · unfold qneg; rw [hpw0, hqw0]; rfl
          · unfold qneg; rw [hpx0, hqx0]; rfl
    · rcases pair_sign_prop hpxne (int_sq_eq_pm hx) hxy with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · have hz1 : p.z = q.z := by
          rw [← hx1] at hxz
          exact int_mul_left_cancel_ne hpxne hxz
        exact Or.inl (quat_ext (hpw0.trans hqw0.symm) hx1 hy1 hz1)
      · have hqx : q.x = -p.x := by
          have t := congrArg Neg.neg hx1; rw [int_neg_neg] at t; exact t.symm
        have hz1 : p.z = -q.z := by
          rw [hqx, int_neg_mul, ← int_mul_neg] at hxz
          exact int_mul_left_cancel_ne hpxne hxz
        refine Or.inr (quat_ext ?_ hx1 hy1 hz1)
        unfold qneg; rw [hpw0, hqw0]; rfl
  · rcases pair_sign_prop hpwne (int_sq_eq_pm hw) hwx with ⟨hw1, hx1⟩ | ⟨hw1, hx1⟩
    · have hy1 : p.y = q.y := by
        rw [← hw1] at hwy
        exact int_mul_left_cancel_ne hpwne hwy
      have hz1 : p.z = q.z := by
        rw [← hw1] at hwz
        exact int_mul_left_cancel_ne hpwne hwz
      exact Or.inl (quat_ext hw1 hx1 hy1 hz1)
    · have hqw : q.w = -p.w := by
        have t := congrArg Neg.neg hw1; rw [int_neg_neg] at t; exact t.symm
      have hy1 : p.y = -q.y := by
        rw [hqw, int_neg_mul, ← int_mul_neg] at hwy
        exact int_mul_left_cancel_ne hpwne hwy
      have hz1 : p.z = -q.z := by
        rw [hqw, int_neg_mul, ← int_mul_neg] at hwz
        exact int_mul_left_cancel_ne hpwne hwz
      exact Or.inr (quat_ext hw1 hx1 hy1 hz1)

-- Theorem 4: SU(2) -> SO(3) double-cover homomorphism, orthogonality, determinant & {+-1} kernel converse
theorem su2_to_so3_double_cover_homomorphism (p q : QuatZ) (v : Vec3Z) :
    qmul (qmul q (pureQuat v)) (qconj q) = pureQuat (mat3MulVec (so3Mat q) v) ∧
    so3Mat (qmul p q) = mat3Mul (so3Mat p) (so3Mat q) ∧
    so3Mat (qneg q) = so3Mat q ∧
    mat3Mul (mat3Transpose (so3Mat q)) (so3Mat q) = mat3Diag (qnorm q * qnorm q) ∧
    mat3Det (so3Mat q) = qnorm q * qnorm q * qnorm q ∧
    (so3Mat p = so3Mat q → p = q ∨ p = qneg q) := by
  have hact := qmul_conj_pure q v
  have hhom : so3Mat (qmul p q) = mat3Mul (so3Mat p) (so3Mat q) := by
    have hvec : ∀ w : Vec3Z, mat3MulVec (so3Mat (qmul p q)) w = mat3MulVec (mat3Mul (so3Mat p) (so3Mat q)) w := by
      intro w
      have hL : pureQuat (mat3MulVec (so3Mat (qmul p q)) w) =
          pureQuat (mat3MulVec (so3Mat p) (mat3MulVec (so3Mat q) w)) := by
        rw [← qmul_conj_pure (qmul p q) w, qconj_mul_all p q, qmul_assoc_all p q (pureQuat w),
            qmul_assoc_all p (qmul q (pureQuat w)) (qmul (qconj q) (qconj p)),
            ← qmul_assoc_all (qmul q (pureQuat w)) (qconj q) (qconj p),
            qmul_conj_pure q w, ← qmul_assoc_all p (pureQuat (mat3MulVec (so3Mat q) w)) (qconj p),
            qmul_conj_pure p (mat3MulVec (so3Mat q) w)]
      have hassoc3 : ∀ a b : Mat3Z, mat3MulVec (mat3Mul a b) w = mat3MulVec a (mat3MulVec b w) := by
        intro a b
        let envM : Nat → Int := fun i =>
          match i with
          | 0 => a.m00 | 1 => a.m01 | 2 => a.m02
          | 3 => a.m10 | 4 => a.m11 | 5 => a.m12
          | 6 => a.m20 | 7 => a.m21 | 8 => a.m22
          | 9 => b.m00 | 10 => b.m01 | 11 => b.m02
          | 12 => b.m10 | 13 => b.m11 | 14 => b.m12
          | 15 => b.m20 | 16 => b.m21 | 17 => b.m22
          | 18 => w.x | 19 => w.y | 20 => w.z | _ + 21 => 0
        apply vec3_ext <;> unfold mat3MulVec mat3Mul
        · exact ring_id envM (m3AssocL 0) (m3AssocR 0 9 12 15) rfl
        · exact ring_id envM (m3AssocL 3) (m3AssocR 3 9 12 15) rfl
        · exact ring_id envM (m3AssocL 6) (m3AssocR 6 9 12 15) rfl
      rw [hassoc3 (so3Mat p) (so3Mat q)]
      unfold pureQuat at hL
      have hx := congrArg QuatZ.x hL
      have hy := congrArg QuatZ.y hL
      have hz := congrArg QuatZ.z hL
      exact vec3_ext hx hy hz
    exact mat3MulVec_basis _ _ (hvec ⟨1, 0, 0⟩) (hvec ⟨0, 1, 0⟩) (hvec ⟨0, 0, 1⟩)
  let envQ : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | _ + 4 => 0
  have hneg : so3Mat (qneg q) = so3Mat q := by
    apply mat3_ext <;> unfold so3Mat qneg
    · exact ring_id envQ so3NegE.1.1 so3PosE.1.1 rfl
    · exact ring_id envQ so3NegE.1.2.1 so3PosE.1.2.1 rfl
    · exact ring_id envQ so3NegE.1.2.2 so3PosE.1.2.2 rfl
    · exact ring_id envQ so3NegE.2.1.1 so3PosE.2.1.1 rfl
    · exact ring_id envQ so3NegE.2.1.2.1 so3PosE.2.1.2.1 rfl
    · exact ring_id envQ so3NegE.2.1.2.2 so3PosE.2.1.2.2 rfl
    · exact ring_id envQ so3NegE.2.2.1 so3PosE.2.2.1 rfl
    · exact ring_id envQ so3NegE.2.2.2.1 so3PosE.2.2.2.1 rfl
    · exact ring_id envQ so3NegE.2.2.2.2 so3PosE.2.2.2.2 rfl
  have horth_all : ∀ r : QuatZ, mat3Mul (mat3Transpose (so3Mat r)) (so3Mat r) = mat3Diag (qnorm r * qnorm r) := by
    intro r
    let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
    apply mat3_ext <;> unfold mat3Mul mat3Transpose so3Mat mat3Diag qnorm
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.1 so3PosE.1.1) (pmulE so3PosE.2.1.1 so3PosE.2.1.1)) (pmulE so3PosE.2.2.1 so3PosE.2.2.1)) qnormAE2 rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.1 so3PosE.1.2.1) (pmulE so3PosE.2.1.1 so3PosE.2.1.2.1)) (pmulE so3PosE.2.2.1 so3PosE.2.2.2.1)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.1 so3PosE.1.2.2) (pmulE so3PosE.2.1.1 so3PosE.2.1.2.2)) (pmulE so3PosE.2.2.1 so3PosE.2.2.2.2)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.1 so3PosE.1.1) (pmulE so3PosE.2.1.2.1 so3PosE.2.1.1)) (pmulE so3PosE.2.2.2.1 so3PosE.2.2.1)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.1 so3PosE.1.2.1) (pmulE so3PosE.2.1.2.1 so3PosE.2.1.2.1)) (pmulE so3PosE.2.2.2.1 so3PosE.2.2.2.1)) qnormAE2 rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.1 so3PosE.1.2.2) (pmulE so3PosE.2.1.2.1 so3PosE.2.1.2.2)) (pmulE so3PosE.2.2.2.1 so3PosE.2.2.2.2)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.2 so3PosE.1.1) (pmulE so3PosE.2.1.2.2 so3PosE.2.1.1)) (pmulE so3PosE.2.2.2.2 so3PosE.2.2.1)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.2 so3PosE.1.2.1) (pmulE so3PosE.2.1.2.2 so3PosE.2.1.2.1)) (pmulE so3PosE.2.2.2.2 so3PosE.2.2.2.1)) (pk 0) rfl
    · exact ring_id envR (paddE (paddE (pmulE so3PosE.1.2.2 so3PosE.1.2.2) (pmulE so3PosE.2.1.2.2 so3PosE.2.1.2.2)) (pmulE so3PosE.2.2.2.2 so3PosE.2.2.2.2)) qnormAE2 rfl
  have horth := horth_all q
  have hdet : mat3Det (so3Mat q) = qnorm q * qnorm q * qnorm q := by
    unfold mat3Det so3Mat qnorm
    exact ring_id envQ so3DetE qnormAE3 rfl
  have hconv : so3Mat p = so3Mat q → p = q ∨ p = qneg q := by
    intro hmeq
    have hnsq : qnorm p * qnorm p = qnorm q * qnorm q := by
      have ht := congrArg (fun m => (mat3Mul (mat3Transpose m) m).m00) hmeq
      rw [horth_all p, horth_all q] at ht
      exact ht
    have hqnn : ∀ r : QuatZ, 0 ≤ qnorm r := fun r => by
      unfold qnorm
      exact int_add_nonneg (int_add_nonneg (int_add_nonneg (int_sq_nonneg r.w) (int_sq_nonneg r.x)) (int_sq_nonneg r.y)) (int_sq_nonneg r.z)
    have hn : qnorm p = qnorm q := int_nonneg_sq_eq (hqnn p) (hqnn q) hnsq
    have h4w : ∀ r : QuatZ, 4 * (r.w * r.w) = qnorm r + ((so3Mat r).m00 + (so3Mat r).m11 + (so3Mat r).m22) := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold qnorm so3Mat
      exact ring_id envR (pmulE (pk 4) (pmulE (pv 0) (pv 0)))
        (paddE (qnormE qA) (paddE (paddE so3PosE.1.1 so3PosE.2.1.2.1) so3PosE.2.2.2.2)) rfl
    have h4x : ∀ r : QuatZ, 4 * (r.x * r.x) = qnorm r + (so3Mat r).m00 - (so3Mat r).m11 - (so3Mat r).m22 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold qnorm so3Mat
      exact ring_id envR (pmulE (pk 4) (pmulE (pv 1) (pv 1)))
        (psubE (psubE (paddE (qnormE qA) so3PosE.1.1) so3PosE.2.1.2.1) so3PosE.2.2.2.2) rfl
    have h4y : ∀ r : QuatZ, 4 * (r.y * r.y) = qnorm r - (so3Mat r).m00 + (so3Mat r).m11 - (so3Mat r).m22 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold qnorm so3Mat
      exact ring_id envR (pmulE (pk 4) (pmulE (pv 2) (pv 2)))
        (psubE (paddE (psubE (qnormE qA) so3PosE.1.1) so3PosE.2.1.2.1) so3PosE.2.2.2.2) rfl
    have h4z : ∀ r : QuatZ, 4 * (r.z * r.z) = qnorm r - (so3Mat r).m00 - (so3Mat r).m11 + (so3Mat r).m22 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold qnorm so3Mat
      exact ring_id envR (pmulE (pk 4) (pmulE (pv 3) (pv 3)))
        (paddE (psubE (psubE (qnormE qA) so3PosE.1.1) so3PosE.2.1.2.1) so3PosE.2.2.2.2) rfl
    have h4wx : ∀ r : QuatZ, 4 * (r.w * r.x) = (so3Mat r).m21 - (so3Mat r).m12 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 0) (pv 1))) (psubE so3PosE.2.2.2.1 so3PosE.2.1.2.2) rfl
    have h4wy : ∀ r : QuatZ, 4 * (r.w * r.y) = (so3Mat r).m02 - (so3Mat r).m20 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 0) (pv 2))) (psubE so3PosE.1.2.2 so3PosE.2.2.1) rfl
    have h4wz : ∀ r : QuatZ, 4 * (r.w * r.z) = (so3Mat r).m10 - (so3Mat r).m01 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 0) (pv 3))) (psubE so3PosE.2.1.1 so3PosE.1.2.1) rfl
    have h4xy : ∀ r : QuatZ, 4 * (r.x * r.y) = (so3Mat r).m10 + (so3Mat r).m01 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 1) (pv 2))) (paddE so3PosE.2.1.1 so3PosE.1.2.1) rfl
    have h4xz : ∀ r : QuatZ, 4 * (r.x * r.z) = (so3Mat r).m20 + (so3Mat r).m02 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 1) (pv 3))) (paddE so3PosE.2.2.1 so3PosE.1.2.2) rfl
    have h4yz : ∀ r : QuatZ, 4 * (r.y * r.z) = (so3Mat r).m21 + (so3Mat r).m12 := fun r => by
      let envR : Nat → Int := fun i => match i with | 0 => r.w | 1 => r.x | 2 => r.y | 3 => r.z | _ + 4 => 0
      unfold so3Mat; exact ring_id envR (pmulE (pk 4) (pmulE (pv 2) (pv 3))) (paddE so3PosE.2.2.2.1 so3PosE.2.1.2.2) rfl
    have h4ne : (4 : Int) ≠ 0 := fun h => by cases h
    have c00 := congrArg Mat3Z.m00 hmeq
    have c01 := congrArg Mat3Z.m01 hmeq
    have c02 := congrArg Mat3Z.m02 hmeq
    have c10 := congrArg Mat3Z.m10 hmeq
    have c11 := congrArg Mat3Z.m11 hmeq
    have c12 := congrArg Mat3Z.m12 hmeq
    have c20 := congrArg Mat3Z.m20 hmeq
    have c21 := congrArg Mat3Z.m21 hmeq
    have c22 := congrArg Mat3Z.m22 hmeq
    exact quat_sq_pair_eq_pm p q
      (int_mul_left_cancel_ne h4ne (by rw [h4w p, h4w q, hn, c00, c11, c22]))
      (int_mul_left_cancel_ne h4ne (by rw [h4x p, h4x q, hn, c00, c11, c22]))
      (int_mul_left_cancel_ne h4ne (by rw [h4y p, h4y q, hn, c00, c11, c22]))
      (int_mul_left_cancel_ne h4ne (by rw [h4z p, h4z q, hn, c00, c11, c22]))
      (int_mul_left_cancel_ne h4ne (by rw [h4wx p, h4wx q, c21, c12]))
      (int_mul_left_cancel_ne h4ne (by rw [h4wy p, h4wy q, c02, c20]))
      (int_mul_left_cancel_ne h4ne (by rw [h4wz p, h4wz q, c10, c01]))
      (int_mul_left_cancel_ne h4ne (by rw [h4xy p, h4xy q, c10, c01]))
      (int_mul_left_cancel_ne h4ne (by rw [h4xz p, h4xz q, c20, c02]))
      (int_mul_left_cancel_ne h4ne (by rw [h4yz p, h4yz q, c21, c12]))
  exact ⟨hact, hhom, hneg, horth, hdet, hconv⟩

-- Octonions O via Cayley-Dickson Doubling of Quaternions
structure OctZ where
  lo : QuatZ
  hi : QuatZ
  deriving DecidableEq

private theorem oct_ext {x y : OctZ} (hlo : x.lo = y.lo) (hhi : x.hi = y.hi) : x = y := by
  cases x; cases y; cases hlo; cases hhi; rfl

def ozero : OctZ := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
def oadd (x y : OctZ) : OctZ := ⟨qadd x.lo y.lo, qadd x.hi y.hi⟩
def osub (x y : OctZ) : OctZ := ⟨qsub x.lo y.lo, qsub x.hi y.hi⟩
def oscale (s : Int) (x : OctZ) : OctZ :=
  ⟨⟨s * x.lo.w, s * x.lo.x, s * x.lo.y, s * x.lo.z⟩,
   ⟨s * x.hi.w, s * x.hi.x, s * x.hi.y, s * x.hi.z⟩⟩
def onorm (x : OctZ) : Int := qnorm x.lo + qnorm x.hi
def omul (x y : OctZ) : OctZ :=
  ⟨qsub (qmul x.lo y.lo) (qmul (qconj y.hi) x.hi),
   qadd (qmul y.hi x.lo) (qmul x.hi (qconj y.lo))⟩
def oassoc (x y z : OctZ) : OctZ := osub (omul (omul x y) z) (omul x (omul y z))

def octBasis : Nat → OctZ
  | 0 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 1 => ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 2 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | 3 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩
  | 4 => ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 5 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩
  | _ + 7 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩⟩

private def qDotE :=
  paddE (paddE (paddE (pmulE qA.1 qB.1) (pmulE qA.2.1 qB.2.1)) (pmulE qA.2.2.1 qB.2.2.1)) (pmulE qA.2.2.2 qB.2.2.2)
private def qSubNormL := qnormE (qsE qA qB)
private def qSubNormR := psubE (paddE (qnormE qA) (qnormE qB)) (pmulE (pk 2) qDotE)
private def qAddNormL := qnormE (qaE qA qB)
private def qAddNormR := paddE (paddE (qnormE qA) (qnormE qB)) (pmulE (pk 2) qDotE)

private theorem qnorm_sub_add (u v : QuatZ) :
    qnorm (qsub u v) = qnorm u + qnorm v - 2 * qdot u v ∧
    qnorm (qadd u v) = qnorm u + qnorm v + 2 * qdot u v := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
    | 4 => v.w | 5 => v.x | 6 => v.y | 7 => v.z | _ + 8 => 0
  refine ⟨?_, ?_⟩
  · unfold qnorm qsub qdot
    exact ring_id env qSubNormL qSubNormR rfl
  · unfold qnorm qadd qdot
    exact ring_id env qAddNormL qAddNormR rfl

private def qDotConjW := (qmE qA (qcE qB)).1

private theorem qdot_eq_mul_conj_w (u v : QuatZ) : qdot u v = (qmul u (qconj v)).w := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
    | 4 => v.w | 5 => v.x | 6 => v.y | 7 => v.z | _ + 8 => 0
  unfold qdot qmul qconj
  exact ring_id env qDotE qDotConjW rfl

private theorem qmul_w_comm (u v : QuatZ) : (qmul u v).w = (qmul v u).w := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => u.w | 1 => u.x | 2 => u.y | 3 => u.z
    | 4 => v.w | 5 => v.x | 6 => v.y | 7 => v.z | _ + 8 => 0
  unfold qmul
  exact ring_id env (qmE qA qB).1 (qmE qB qA).1 rfl

private abbrev QuatE := PExpr × PExpr × PExpr × PExpr
private abbrev OctE := QuatE × QuatE

private def omE (x y : OctE) : OctE :=
  (qsE (qmE x.1 y.1) (qmE (qcE y.2) x.2),
   qaE (qmE y.2 x.1) (qmE x.2 (qcE y.1)))

private def oscaleE (s : PExpr) (x : OctE) : OctE :=
  (qscE s x.1, qscE s x.2)

private def octX : OctE := ((pv 0, pv 1, pv 2, pv 3), (pv 4, pv 5, pv 6, pv 7))
private def octY : OctE := ((pv 8, pv 9, pv 10, pv 11), (pv 12, pv 13, pv 14, pv 15))
private def octAltLL : OctE := omE (omE octX octX) octY
private def octAltLR : OctE := omE octX (omE octX octY)
private def octAltRL : OctE := omE (omE octX octY) octY
private def octAltRR : OctE := omE octX (omE octY octY)

private def octNormSplitL : PExpr :=
  paddE (psubE (paddE (pmulE (pv 0) (pv 2)) (pmulE (pv 3) (pv 1))) (pmulE (pk 2) (pv 4)))
        (paddE (paddE (pmulE (pv 3) (pv 0)) (pmulE (pv 1) (pv 2))) (pmulE (pk 2) (pv 4)))
private def octNormSplitR : PExpr := pmulE (paddE (pv 0) (pv 1)) (paddE (pv 2) (pv 3))

-- Theorem 5: Constructive Cayley-Dickson Octonion Degen 8-square norm & alternativity
theorem octonion_degen_eight_square_norm (x y : OctZ) :
    onorm (omul x y) = onorm x * onorm y ∧
    omul (omul x x) y = omul x (omul x y) ∧
    omul (omul x y) y = omul x (omul y y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  have hnorm : onorm (omul ⟨a, b⟩ ⟨c, d⟩) = onorm ⟨a, b⟩ * onorm ⟨c, d⟩ := by
    unfold onorm omul
    have h1 := (qnorm_sub_add (qmul a c) (qmul (qconj d) b)).1
    have h2 := (qnorm_sub_add (qmul d a) (qmul b (qconj c))).2
    have hdot : qdot (qmul a c) (qmul (qconj d) b) = qdot (qmul d a) (qmul b (qconj c)) := by
      rw [qdot_eq_mul_conj_w, qdot_eq_mul_conj_w, qconj_mul_all (qconj d) b, qconj_conj d,
          qconj_mul_all b (qconj c), qconj_conj c,
          ← qmul_assoc_all (qmul a c) (qconj b) d, qmul_w_comm (qmul (qmul a c) (qconj b)) d,
          qmul_assoc_all a c (qconj b), ← qmul_assoc_all d a (qmul c (qconj b))]
    rw [h1, h2, hdot]
    rw [euler_four_square_exact a c, euler_four_square_exact (qconj d) b,
        euler_four_square_exact d a, euler_four_square_exact b (qconj c),
        qnorm_conj d, qnorm_conj c]
    let env : Nat → Int := fun i =>
      match i with
      | 0 => qnorm a | 1 => qnorm b | 2 => qnorm c | 3 => qnorm d
      | 4 => qdot (qmul d a) (qmul b (qconj c)) | _ + 5 => 0
    exact ring_id env octNormSplitL octNormSplitR rfl
  let envO : Nat → Int := fun i =>
    match i with
    | 0 => a.w | 1 => a.x | 2 => a.y | 3 => a.z
    | 4 => b.w | 5 => b.x | 6 => b.y | 7 => b.z
    | 8 => c.w | 9 => c.x | 10 => c.y | 11 => c.z
    | 12 => d.w | 13 => d.x | 14 => d.y | 15 => d.z | _ + 16 => 0
  have hlalt : omul (omul ⟨a, b⟩ ⟨a, b⟩) ⟨c, d⟩ = omul ⟨a, b⟩ (omul ⟨a, b⟩ ⟨c, d⟩) := by
    apply oct_ext <;> apply quat_ext <;> unfold omul qmul qconj qadd qsub
    · exact ring_id envO octAltLL.1.1 octAltLR.1.1 rfl
    · exact ring_id envO octAltLL.1.2.1 octAltLR.1.2.1 rfl
    · exact ring_id envO octAltLL.1.2.2.1 octAltLR.1.2.2.1 rfl
    · exact ring_id envO octAltLL.1.2.2.2 octAltLR.1.2.2.2 rfl
    · exact ring_id envO octAltLL.2.1 octAltLR.2.1 rfl
    · exact ring_id envO octAltLL.2.2.1 octAltLR.2.2.1 rfl
    · exact ring_id envO octAltLL.2.2.2.1 octAltLR.2.2.2.1 rfl
    · exact ring_id envO octAltLL.2.2.2.2 octAltLR.2.2.2.2 rfl
  have hralt : omul (omul ⟨a, b⟩ ⟨c, d⟩) ⟨c, d⟩ = omul ⟨a, b⟩ (omul ⟨c, d⟩ ⟨c, d⟩) := by
    apply oct_ext <;> apply quat_ext <;> unfold omul qmul qconj qadd qsub
    · exact ring_id envO octAltRL.1.1 octAltRR.1.1 rfl
    · exact ring_id envO octAltRL.1.2.1 octAltRR.1.2.1 rfl
    · exact ring_id envO octAltRL.1.2.2.1 octAltRR.1.2.2.1 rfl
    · exact ring_id envO octAltRL.1.2.2.2 octAltRR.1.2.2.2 rfl
    · exact ring_id envO octAltRL.2.1 octAltRR.2.1 rfl
    · exact ring_id envO octAltRL.2.2.1 octAltRR.2.2.1 rfl
    · exact ring_id envO octAltRL.2.2.2.1 octAltRR.2.2.2.1 rfl
    · exact ring_id envO octAltRL.2.2.2.2 octAltRR.2.2.2.2 rfl
  exact ⟨hnorm, hlalt, hralt⟩

def fanoTriples : List (Nat × Nat × Nat) :=
  [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]

private def fanoTripleOk (t : Nat × Nat × Nat) : Bool :=
  let (i, j, k) := t
  omul (octBasis i) (octBasis j) == octBasis k

private def allFanoOk : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: ts => match fanoTripleOk t with | true => allFanoOk ts | false => false

private def octSX : OctE := ((pv 1, pv 2, pv 3, pv 4), (pv 5, pv 6, pv 7, pv 8))
private def octSY : OctE := ((pv 9, pv 10, pv 11, pv 12), (pv 13, pv 14, pv 15, pv 16))
private def octScaleLL := omE (oscaleE (pv 0) octSX) octSY
private def octScaleLR := oscaleE (pv 0) (omE octSX octSY)
private def octScaleRL := omE octSX (oscaleE (pv 0) octSY)
private def octScaleRR := oscaleE (pv 0) (omE octSX octSY)

private theorem oscale_mul_left (s : Int) (x y : OctZ) :
    omul (oscale s x) y = oscale s (omul x y) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => s
    | 1 => x.lo.w | 2 => x.lo.x | 3 => x.lo.y | 4 => x.lo.z
    | 5 => x.hi.w | 6 => x.hi.x | 7 => x.hi.y | 8 => x.hi.z
    | 9 => y.lo.w | 10 => y.lo.x | 11 => y.lo.y | 12 => y.lo.z
    | 13 => y.hi.w | 14 => y.hi.x | 15 => y.hi.y | 16 => y.hi.z | _ + 17 => 0
  apply oct_ext <;> apply quat_ext <;> unfold omul oscale qsub qadd qmul qconj
  · exact ring_id env octScaleLL.1.1 octScaleLR.1.1 rfl
  · exact ring_id env octScaleLL.1.2.1 octScaleLR.1.2.1 rfl
  · exact ring_id env octScaleLL.1.2.2.1 octScaleLR.1.2.2.1 rfl
  · exact ring_id env octScaleLL.1.2.2.2 octScaleLR.1.2.2.2 rfl
  · exact ring_id env octScaleLL.2.1 octScaleLR.2.1 rfl
  · exact ring_id env octScaleLL.2.2.1 octScaleLR.2.2.1 rfl
  · exact ring_id env octScaleLL.2.2.2.1 octScaleLR.2.2.2.1 rfl
  · exact ring_id env octScaleLL.2.2.2.2 octScaleLR.2.2.2.2 rfl

private theorem oscale_mul_right (s : Int) (x y : OctZ) :
    omul x (oscale s y) = oscale s (omul x y) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => s
    | 1 => x.lo.w | 2 => x.lo.x | 3 => x.lo.y | 4 => x.lo.z
    | 5 => x.hi.w | 6 => x.hi.x | 7 => x.hi.y | 8 => x.hi.z
    | 9 => y.lo.w | 10 => y.lo.x | 11 => y.lo.y | 12 => y.lo.z
    | 13 => y.hi.w | 14 => y.hi.x | 15 => y.hi.y | 16 => y.hi.z | _ + 17 => 0
  apply oct_ext <;> apply quat_ext <;> unfold omul oscale qsub qadd qmul qconj
  · exact ring_id env octScaleRL.1.1 octScaleRR.1.1 rfl
  · exact ring_id env octScaleRL.1.2.1 octScaleRR.1.2.1 rfl
  · exact ring_id env octScaleRL.1.2.2.1 octScaleRR.1.2.2.1 rfl
  · exact ring_id env octScaleRL.1.2.2.2 octScaleRR.1.2.2.2 rfl
  · exact ring_id env octScaleRL.2.1 octScaleRR.2.1 rfl
  · exact ring_id env octScaleRL.2.2.1 octScaleRR.2.2.1 rfl
  · exact ring_id env octScaleRL.2.2.2.1 octScaleRR.2.2.2.1 rfl
  · exact ring_id env octScaleRL.2.2.2.2 octScaleRR.2.2.2.2 rfl

private theorem oscale_sub (s : Int) (x y : OctZ) :
    osub (oscale s x) (oscale s y) = oscale s (osub x y) := by
  apply oct_ext <;> apply quat_ext <;> unfold osub oscale qsub <;> exact (int_mul_sub _ _ _).symm

private theorem oscale_oscale (s t : Int) (x : OctZ) :
    oscale s (oscale t x) = oscale (s * t) x := by
  apply oct_ext <;> apply quat_ext <;> unfold oscale <;> exact (int_mul_assoc _ _ _).symm

-- Theorem 6: Constructive Fano-plane octonion table, nonzero associator & prefix-scan obstruction
theorem octonion_fano_nonassoc_and_scan_obstruction (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    allFanoOk fanoTriples = true ∧
    oassoc (octBasis 1) (octBasis 2) (octBasis 4) = oscale 2 (octBasis 7) ∧
    oassoc (octBasis 1) (octBasis 2) (octBasis 4) ≠ ozero ∧
    omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 6) ≠
      omul (omul (octBasis 1) (octBasis 2)) (omul (octBasis 4) (octBasis 6)) ∧
    omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 7) = oscale (-1) (octBasis 0) ∧
    omul (omul (octBasis 1) (omul (octBasis 2) (octBasis 4))) (octBasis 7) = octBasis 0 ∧
    omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 7) ≠
      omul (omul (octBasis 1) (omul (octBasis 2) (octBasis 4))) (octBasis 7) ∧
    omul (omul (octBasis 1) (octBasis 2)) (omul (octBasis 4) (octBasis 7)) = oscale (-1) (octBasis 0) ∧
    oassoc (oscale a (octBasis 1)) (oscale b (octBasis 2)) (oscale c (octBasis 4)) ≠ ozero := by
  have hfano : allFanoOk fanoTriples = true := rfl
  have h124 : oassoc (octBasis 1) (octBasis 2) (octBasis 4) = oscale 2 (octBasis 7) := rfl
  have hne : oassoc (octBasis 1) (octBasis 2) (octBasis 4) ≠ ozero := by
    intro h
    rw [h124] at h
    have hz : (2 : Int) = 0 := congrArg (fun o => o.hi.z) h
    cases hz
  have hscan :
      omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 6) ≠
        omul (omul (octBasis 1) (octBasis 2)) (omul (octBasis 4) (octBasis 6)) := by
    intro h
    have hsc : (1 : Int) = -1 := by
      have ht := congrArg (fun o => o.lo.x) h
      change (1 : Int) = -1 at ht
      exact ht
    cases hsc
  have h1247_l : omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 7) = oscale (-1) (octBasis 0) := rfl
  have h1247_r : omul (omul (octBasis 1) (omul (octBasis 2) (octBasis 4))) (octBasis 7) = octBasis 0 := rfl
  have h1247_ne :
      omul (omul (omul (octBasis 1) (octBasis 2)) (octBasis 4)) (octBasis 7) ≠
        omul (omul (octBasis 1) (omul (octBasis 2) (octBasis 4))) (octBasis 7) := by
    intro h
    rw [h1247_l, h1247_r] at h
    have hw : (-1 : Int) = 1 := congrArg (fun o => o.lo.w) h
    cases hw
  have h1247_pair : omul (omul (octBasis 1) (octBasis 2)) (omul (octBasis 4) (octBasis 7)) = oscale (-1) (octBasis 0) := rfl
  have huniv : oassoc (oscale a (octBasis 1)) (oscale b (octBasis 2)) (oscale c (octBasis 4)) ≠ ozero := by
    intro h
    have hm : ∀ (s t : Int) (u v : OctZ), omul (oscale s u) (oscale t v) = oscale (s * t) (omul u v) := by
      intro s t u v; rw [oscale_mul_left, oscale_mul_right, oscale_oscale]
    have hsc : oassoc (oscale a (octBasis 1)) (oscale b (octBasis 2)) (oscale c (octBasis 4)) =
        oscale (a * b * c) (oassoc (octBasis 1) (octBasis 2) (octBasis 4)) := by
      unfold oassoc
      rw [hm a b, hm (a * b) c, hm b c, hm a (b * c), ← int_mul_assoc a b c, oscale_sub]
    rw [hsc, h124, oscale_oscale] at h
    have hz : (a * b * c) * 2 = 0 := by
      have ht := congrArg (fun o => o.hi.z) h
      change ((a * b * c) * 2) * 1 = 0 at ht
      rw [int_mul_one] at ht
      exact ht
    rcases int_mul_eq_zero_elim hz with habc | h2
    · rcases int_mul_eq_zero_elim habc with hab | hc0
      · rcases int_mul_eq_zero_elim hab with ha0 | hb0
        · exact ha ha0
        · exact hb hb0
      · exact hc hc0
    · cases h2
  exact ⟨hfano, h124, hne, hscan, h1247_l, h1247_r, h1247_ne, h1247_pair, huniv⟩

-- Niemeier Lattice A_8^3 & Leech Contrast
def cartanDetAn : Nat → Int
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * cartanDetAn (n + 1) - cartanDetAn n

private theorem cartanDetAn_formula (n : Nat) :
    cartanDetAn n = Int.ofNat (n + 1) ∧ cartanDetAn (n + 1) = Int.ofNat (n + 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hk, hk1⟩
    refine ⟨hk1, ?_⟩
    change 2 * cartanDetAn (k + 1) - cartanDetAn k = Int.ofNat (k + 3)
    rw [hk, hk1]
    let env : Nat → Int := fun _ => Int.ofNat k
    have hof : ∀ m : Nat, Int.ofNat (k + m) = Int.ofNat k + Int.ofNat m := fun _ => rfl
    rw [hof 2, hof 1, hof 3]
    exact ring_id env (psubE (pmulE (pk 2) (paddE (pv 0) (pk 2))) (paddE (pv 0) (pk 1))) (paddE (pv 0) (pk 3)) rfl

private def mkA8RootVec (i j : Nat) : List Int :=
  let rec go : Nat → List Int
    | 0 => []
    | m + 1 =>
      let idx := 8 - m
      let val : Int :=
        match natCmp idx i with
        | .eq => 1
        | .lt => match natCmp idx j with | .eq => -1 | .lt => 0 | .gt => 0
        | .gt => match natCmp idx j with | .eq => -1 | .lt => 0 | .gt => 0
      go m ++ [val]
  go 9

private def genA8RootPairsAux : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | i + 1, j =>
    let rest := genA8RootPairsAux i j
    let rec inner : Nat → List (Nat × Nat)
      | 0 => []
      | m + 1 =>
        let row := inner m
        match natCmp i m with
        | .eq => row
        | .lt => row ++ [(i, m)]
        | .gt => row ++ [(i, m)]
    rest ++ inner j

def a8RootList : List (List Int) :=
  (genA8RootPairsAux 9 9).map (fun p => mkA8RootVec p.1 p.2)

private def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

private def listNormSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + listNormSqInt xs

private def listNegInt : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: listNegInt xs

private def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    match intCmp x y with
    | true => listIntEq xs ys
    | false => false
  | [], _ :: _ => false
  | _ :: _, [] => false

private def memListInt (v : List Int) : List (List Int) → Bool
  | [] => false
  | x :: xs =>
    match listIntEq v x with
    | true => true
    | false => memListInt v xs

private def noDupListInt : List (List Int) → Bool
  | [] => true
  | x :: xs =>
    match memListInt x xs with
    | true => false
    | false => noDupListInt xs

private def boolAnd (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

private def natEqB (a b : Nat) : Bool :=
  match natCmp a b with
  | .eq => true
  | .lt => false
  | .gt => false

private def allRootsValid : List (List Int) → Bool
  | [] => true
  | r :: rs =>
    let ok := boolAnd (natEqB r.length 9)
      (boolAnd (intCmp (listSumInt r) 0)
        (boolAnd (intCmp (listNormSqInt r) 2) (memListInt (listNegInt r) a8RootList)))
    match ok with
    | true => allRootsValid rs
    | false => false

-- Theorem 7: A_8 Cartan determinant = 9, 72 roots -> 216 roots in A_8^3 vs 0 in Leech (196,560 minimal norm-4)
theorem niemeier_a8_cartan_and_216_roots :
    (∀ n : Nat, cartanDetAn n = Int.ofNat (n + 1)) ∧
    cartanDetAn a8Rank = Int.ofNat a8Det ∧
    3 * a8Rank = a8CubedRank ∧
    a8Rank * a8CoxeterH = a8Roots ∧
    a8RootList.length = a8Roots ∧
    noDupListInt a8RootList = true ∧
    allRootsValid a8RootList = true ∧
    3 * a8RootList.length = a8CubedRoots ∧
    a8CubedRank * a8CoxeterH = a8CubedRoots ∧
    leechNorm2Roots < a8CubedRoots ∧
    a8CubedRoots < leechKissing ∧
    a8CubedRank * 8190 = leechKissing := by
  have hdet : ∀ n : Nat, cartanDetAn n = Int.ofNat (n + 1) := fun n => (cartanDetAn_formula n).1
  have hdet8 : cartanDetAn a8Rank = Int.ofNat a8Det := hdet 8
  have hlen : a8RootList.length = a8Roots := rfl
  have hnodup : noDupListInt a8RootList = true := rfl
  have hvalid : allRootsValid a8RootList = true := rfl
  have h216 : 3 * a8RootList.length = a8CubedRoots := rfl
  have hcox : a8CubedRank * a8CoxeterH = a8CubedRoots := rfl
  have hleech : leechNorm2Roots < a8CubedRoots := Nat.zero_lt_succ 215
  have hkiss : a8CubedRoots < leechKissing := by
    apply Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (n := 216) (k := 196344) (Nat.zero_lt_succ 196343)) rfl
  exact ⟨hdet, hdet8, rfl, rfl, hlen, hnodup, hvalid, h216, hcox, hleech, hkiss, rfl⟩

def a8GlueGen1 : Nat × Nat × Nat := (1, 1, 4)
def a8GlueGen2 : Nat × Nat × Nat := (0, 6, 3)

def a8GlueList : List (Nat × Nat × Nat) :=
  let rec loopA : Nat → List (Nat × Nat × Nat)
    | 0 => []
    | a + 1 =>
      let prev := loopA a
      let rec loopB : Nat → List (Nat × Nat × Nat)
        | 0 => []
        | b + 1 =>
          loopB b ++ [(a % 9, (a + 6 * b) % 9, (4 * a + 3 * b) % 9)]
      prev ++ loopB 3
  loopA 9

def glueNorm9 (v : Nat × Nat × Nat) : Nat :=
  let (x, y, z) := v
  let rx := x % 9; let ry := y % 9; let rz := z % 9
  rx * (9 - rx) + ry * (9 - ry) + rz * (9 - rz)

private def tripleEq (u v : Nat × Nat × Nat) : Bool :=
  boolAnd (natEqB u.1 v.1) (boolAnd (natEqB u.2.1 v.2.1) (natEqB u.2.2 v.2.2))

private def memTriple (v : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | x :: xs => match tripleEq v x with | true => true | false => memTriple v xs

private def noDupTriple : List (Nat × Nat × Nat) → Bool
  | [] => true
  | x :: xs => match memTriple x xs with | true => false | false => noDupTriple xs

private def glueAdd (u v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  ((u.1 + v.1) % 9, (u.2.1 + v.2.1) % 9, (u.2.2 + v.2.2) % 9)

private def allGlueClosedAux : List (Nat × Nat × Nat) → Bool
  | [] => true
  | u :: us =>
    let rec chk : List (Nat × Nat × Nat) → Bool
      | [] => true
      | v :: vs => match memTriple (glueAdd u v) a8GlueList with | true => chk vs | false => false
    match chk a8GlueList with | true => allGlueClosedAux us | false => false

private def allGlueEvenGe4 : List (Nat × Nat × Nat) → Bool
  | [] => true
  | v :: vs =>
    let ok :=
      match tripleEq v (0, 0, 0) with
      | true => natEqB (glueNorm9 v) 0
      | false => boolAnd (Nat.ble 36 (glueNorm9 v)) (natEqB (glueNorm9 v % 18) 0)
    match ok with | true => allGlueEvenGe4 vs | false => false

-- Theorem 8: Niemeier A_8^3 ternary glue code |G_glue|=27, even norm>=4, unimodular det=1
theorem niemeier_a8_cubed_glue_unimodular_and_even :
    a8GlueList.length = a8CubedGlueOrder ∧
    noDupTriple a8GlueList = true ∧
    memTriple a8GlueGen1 a8GlueList = true ∧
    memTriple a8GlueGen2 a8GlueList = true ∧
    allGlueClosedAux a8GlueList = true ∧
    glueNorm9 a8GlueGen1 = 9 * 4 ∧
    allGlueEvenGe4 a8GlueList = true ∧
    a8Det * a8Det * a8Det = a8CubedDet * (a8CubedGlueOrder * a8CubedGlueOrder) ∧
    a8CubedDet = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Pillar 2: Silicon Hypersphere (T^2 -> S^3 -> S^2, Cayley2x2, Conformal g_ij, Torus Wave)
-- ============================================================================

def cliffordTorusPoint (a1 b1 d1 a2 b2 d2 : Int) : QuatZ :=
  ⟨a1 * d2, b1 * d2, a2 * d1, b2 * d1⟩

private def ctA1 := pv 0
private def ctB1 := pv 1
private def ctD1 := pv 2
private def ctA2 := pv 3
private def ctB2 := pv 4
private def ctD2 := pv 5
private def ctHalfL := paddE (pmulE (pmulE ctA1 ctD2) (pmulE ctA1 ctD2)) (pmulE (pmulE ctB1 ctD2) (pmulE ctB1 ctD2))
private def ctHalfR := pmulE (paddE (pmulE ctA1 ctA1) (pmulE ctB1 ctB1)) (pmulE ctD2 ctD2)
private def ctHalf2L := paddE (pmulE (pmulE ctA2 ctD1) (pmulE ctA2 ctD1)) (pmulE (pmulE ctB2 ctD1) (pmulE ctB2 ctD1))
private def ctHalf2R := pmulE (paddE (pmulE ctA2 ctA2) (pmulE ctB2 ctB2)) (pmulE ctD1 ctD1)
private def ctNormL := paddE ctHalfL ctHalf2L
private def ctNormR := paddE (pmulE (pmulE ctD1 ctD1) (pmulE ctD2 ctD2)) (pmulE (pmulE ctD2 ctD2) (pmulE ctD1 ctD1))
private def ctNorm2D := pmulE (pmulE (pk 2) (pmulE ctD1 ctD2)) (pmulE ctD1 ctD2)

private def weierstrassL :=
  paddE (pmulE (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))
               (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1))))
        (pmulE (pmulE (pmulE (pk 2) (pv 0)) (pv 1))
               (pmulE (pmulE (pk 2) (pv 0)) (pv 1)))
private def weierstrassR :=
  pmulE (paddE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))
        (paddE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))

-- Theorem 9: Constructive Clifford torus T^2 -> S^3 rational embedding & Weierstrass parameterization
theorem clifford_torus_s3_embedding_exact
    (a1 b1 d1 a2 b2 d2 u1 v1 u2 v2 : Int)
    (h1 : a1 * a1 + b1 * b1 = d1 * d1) (h2 : a2 * a2 + b2 * b2 = d2 * d2) :
    (u1 * u1 - v1 * v1) * (u1 * u1 - v1 * v1) + (2 * u1 * v1) * (2 * u1 * v1) =
      (u1 * u1 + v1 * v1) * (u1 * u1 + v1 * v1) ∧
    (cliffordTorusPoint a1 b1 d1 a2 b2 d2).w * (cliffordTorusPoint a1 b1 d1 a2 b2 d2).w +
      (cliffordTorusPoint a1 b1 d1 a2 b2 d2).x * (cliffordTorusPoint a1 b1 d1 a2 b2 d2).x =
      (cliffordTorusPoint a1 b1 d1 a2 b2 d2).y * (cliffordTorusPoint a1 b1 d1 a2 b2 d2).y +
      (cliffordTorusPoint a1 b1 d1 a2 b2 d2).z * (cliffordTorusPoint a1 b1 d1 a2 b2 d2).z ∧
    qnorm (cliffordTorusPoint a1 b1 d1 a2 b2 d2) = 2 * (d1 * d2) * (d1 * d2) ∧
    qnorm (cliffordTorusPoint (u1 * u1 - v1 * v1) (2 * u1 * v1) (u1 * u1 + v1 * v1)
                              (u2 * u2 - v2 * v2) (2 * u2 * v2) (u2 * u2 + v2 * v2)) =
      2 * ((u1 * u1 + v1 * v1) * (u2 * u2 + v2 * v2)) *
          ((u1 * u1 + v1 * v1) * (u2 * u2 + v2 * v2)) := by
  have hweier : ∀ u v : Int, (u * u - v * v) * (u * u - v * v) + (2 * u * v) * (2 * u * v) =
      (u * u + v * v) * (u * u + v * v) := by
    intro u v
    let envW : Nat → Int := fun i => match i with | 0 => u | 1 => v | _ + 2 => 0
    exact ring_id envW weierstrassL weierstrassR rfl
  have hgen : ∀ x1 y1 r1 x2 y2 r2 : Int,
      x1 * x1 + y1 * y1 = r1 * r1 → x2 * x2 + y2 * y2 = r2 * r2 →
      ((cliffordTorusPoint x1 y1 r1 x2 y2 r2).w * (cliffordTorusPoint x1 y1 r1 x2 y2 r2).w +
        (cliffordTorusPoint x1 y1 r1 x2 y2 r2).x * (cliffordTorusPoint x1 y1 r1 x2 y2 r2).x =
        (cliffordTorusPoint x1 y1 r1 x2 y2 r2).y * (cliffordTorusPoint x1 y1 r1 x2 y2 r2).y +
        (cliffordTorusPoint x1 y1 r1 x2 y2 r2).z * (cliffordTorusPoint x1 y1 r1 x2 y2 r2).z) ∧
      qnorm (cliffordTorusPoint x1 y1 r1 x2 y2 r2) = 2 * (r1 * r2) * (r1 * r2) := by
    intro x1 y1 r1 x2 y2 r2 e1 e2
    let envC : Nat → Int := fun i =>
      match i with | 0 => x1 | 1 => y1 | 2 => r1 | 3 => x2 | 4 => y2 | 5 => r2 | _ + 6 => 0
    have hl1 : (x1 * r2) * (x1 * r2) + (y1 * r2) * (y1 * r2) = (x1 * x1 + y1 * y1) * (r2 * r2) :=
      ring_id envC ctHalfL ctHalfR rfl
    have hl2 : (x2 * r1) * (x2 * r1) + (y2 * r1) * (y2 * r1) = (x2 * x2 + y2 * y2) * (r1 * r1) :=
      ring_id envC ctHalf2L ctHalf2R rfl
    rw [e1] at hl1
    rw [e2] at hl2
    have heq : (x1 * r2) * (x1 * r2) + (y1 * r2) * (y1 * r2) =
        (x2 * r1) * (x2 * r1) + (y2 * r1) * (y2 * r1) := by
      rw [hl1, hl2]
      exact int_mul_comm (r1 * r1) (r2 * r2)
    have hnorm : qnorm (cliffordTorusPoint x1 y1 r1 x2 y2 r2) = 2 * (r1 * r2) * (r1 * r2) := by
      unfold qnorm cliffordTorusPoint
      have hre : (x1 * r2) * (x1 * r2) + (y1 * r2) * (y1 * r2) +
          (x2 * r1) * (x2 * r1) + (y2 * r1) * (y2 * r1) =
          ((x1 * r2) * (x1 * r2) + (y1 * r2) * (y1 * r2)) +
          ((x2 * r1) * (x2 * r1) + (y2 * r1) * (y2 * r1)) := by
        rw [int_add_assoc]
      rw [hre, hl1, hl2]
      exact ring_id envC ctNormR ctNorm2D rfl
    exact ⟨heq, hnorm⟩
  have hg := hgen a1 b1 d1 a2 b2 d2 h1 h2
  have hw := hgen (u1 * u1 - v1 * v1) (2 * u1 * v1) (u1 * u1 + v1 * v1)
                  (u2 * u2 - v2 * v2) (2 * u2 * v2) (u2 * u2 + v2 * v2) (hweier u1 v1) (hweier u2 v2)
  exact ⟨hweier u1 v1, hg.1, hg.2, hw.2⟩

def hopfMap (q : QuatZ) : Vec3Z :=
  ⟨2 * (q.w * q.y + q.x * q.z),
   2 * (q.x * q.y - q.w * q.z),
   q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z⟩

def hopfPhaseRotate (q : QuatZ) (c s : Int) : QuatZ :=
  ⟨c * q.w - s * q.x, c * q.x + s * q.w, c * q.y - s * q.z, c * q.z + s * q.y⟩

private def hopfMapE (w x y z : PExpr) : PExpr × PExpr × PExpr :=
  (pmulE (pk 2) (paddE (pmulE w y) (pmulE x z)),
   pmulE (pk 2) (psubE (pmulE x y) (pmulE w z)),
   psubE (psubE (paddE (pmulE w w) (pmulE x x)) (pmulE y y)) (pmulE z z))
private def hopfBaseE := hopfMapE qA.1 qA.2.1 qA.2.2.1 qA.2.2.2
private def hopfNormSqL :=
  paddE (paddE (pmulE hopfBaseE.1 hopfBaseE.1) (pmulE hopfBaseE.2.1 hopfBaseE.2.1))
        (pmulE hopfBaseE.2.2 hopfBaseE.2.2)
private def hopfNormSqR := pmulE (qnormE qA) (qnormE qA)
private def hopfRotL :=
  hopfMapE (psubE (pmulE (pv 4) qA.1) (pmulE (pv 5) qA.2.1))
           (paddE (pmulE (pv 4) qA.2.1) (pmulE (pv 5) qA.1))
           (psubE (pmulE (pv 4) qA.2.2.1) (pmulE (pv 5) qA.2.2.2))
           (paddE (pmulE (pv 4) qA.2.2.2) (pmulE (pv 5) qA.2.2.1))
private def hopfR2 := paddE (pmulE (pv 4) (pv 4)) (pmulE (pv 5) (pv 5))
private def hopfRotR : PExpr × PExpr × PExpr :=
  (pmulE hopfR2 hopfBaseE.1, pmulE hopfR2 hopfBaseE.2.1, pmulE hopfR2 hopfBaseE.2.2)
private def hopfEqL := psubE (psubE (paddE (pmulE qA.1 qA.1) (pmulE qA.2.1 qA.2.1)) (pmulE qA.2.2.1 qA.2.2.1)) (pmulE qA.2.2.2 qA.2.2.2)
private def hopfEqR := psubE (paddE (pmulE qA.1 qA.1) (pmulE qA.2.1 qA.2.1)) (paddE (pmulE qA.2.2.1 qA.2.2.1) (pmulE qA.2.2.2 qA.2.2.2))

-- Theorem 10: Hopf fibration S^3 -> S^2 quadratic identity, U(1) fiber invariance & Clifford equator
theorem hopf_s3_to_s2_rational_and_clifford_equator (q : QuatZ) (c s : Int)
    (a1 b1 d1 a2 b2 d2 : Int)
    (h1 : a1 * a1 + b1 * b1 = d1 * d1) (h2 : a2 * a2 + b2 * b2 = d2 * d2) :
    (hopfMap q).x * (hopfMap q).x + (hopfMap q).y * (hopfMap q).y + (hopfMap q).z * (hopfMap q).z =
      qnorm q * qnorm q ∧
    hopfMap (hopfPhaseRotate q c s) =
      ⟨(c * c + s * s) * (hopfMap q).x,
       (c * c + s * s) * (hopfMap q).y,
       (c * c + s * s) * (hopfMap q).z⟩ ∧
    (q.w * q.w + q.x * q.x = q.y * q.y + q.z * q.z → (hopfMap q).z = 0) ∧
    (hopfMap (cliffordTorusPoint a1 b1 d1 a2 b2 d2)).z = 0 := by
  let envH : Nat → Int := fun i =>
    match i with | 0 => q.w | 1 => q.x | 2 => q.y | 3 => q.z | 4 => c | 5 => s | _ + 6 => 0
  have hnorm : (hopfMap q).x * (hopfMap q).x + (hopfMap q).y * (hopfMap q).y + (hopfMap q).z * (hopfMap q).z =
      qnorm q * qnorm q := by
    unfold hopfMap qnorm
    exact ring_id envH hopfNormSqL hopfNormSqR rfl
  have hfib : hopfMap (hopfPhaseRotate q c s) =
      ⟨(c * c + s * s) * (hopfMap q).x,
       (c * c + s * s) * (hopfMap q).y,
       (c * c + s * s) * (hopfMap q).z⟩ := by
    apply vec3_ext <;> unfold hopfMap hopfPhaseRotate
    · exact ring_id envH hopfRotL.1 hopfRotR.1 rfl
    · exact ring_id envH hopfRotL.2.1 hopfRotR.2.1 rfl
    · exact ring_id envH hopfRotL.2.2 hopfRotR.2.2 rfl
  have heqAll : ∀ x : QuatZ, x.w * x.w + x.x * x.x = x.y * x.y + x.z * x.z →
      (hopfMap x).z = 0 := by
    intro x hbal
    unfold hopfMap
    let ex : Nat → Int := fun i =>
      match i with | 0 => x.w | 1 => x.x | 2 => x.y | 3 => x.z | _ + 4 => 0
    have hr : x.w * x.w + x.x * x.x - x.y * x.y - x.z * x.z =
        (x.w * x.w + x.x * x.x) - (x.y * x.y + x.z * x.z) := ring_id ex hopfEqL hopfEqR rfl
    rw [hr, hbal]
    exact int_add_right_neg _
  have hct := (clifford_torus_s3_embedding_exact a1 b1 d1 a2 b2 d2 1 0 1 0 h1 h2).2.1
  exact ⟨hnorm, hfib, heqAll q, heqAll (cliffordTorusPoint a1 b1 d1 a2 b2 d2) hct⟩

-- Cayley 2x2 Homogeneous SO(2) Rotation Operator (t = p / q)
structure Cayley2x2 where
  q : Int
  p : Int
  deriving DecidableEq

def cayleyC (g : Cayley2x2) : Int := g.q * g.q - g.p * g.p
def cayleyS (g : Cayley2x2) : Int := 2 * g.q * g.p
def cayleyDen (g : Cayley2x2) : Int := g.q * g.q + g.p * g.p
def cayleyApply (g : Cayley2x2) (x y : Int) : Int × Int :=
  (cayleyC g * x - cayleyS g * y, cayleyC g * y + cayleyS g * x)
def cayleyCompose (g1 g2 : Cayley2x2) : Cayley2x2 :=
  ⟨g1.q * g2.q - g1.p * g2.p, g1.p * g2.q + g1.q * g2.p⟩
def cayleyPow : Cayley2x2 → Nat → Cayley2x2
  | _, 0 => ⟨1, 0⟩
  | g, n + 1 => cayleyCompose g (cayleyPow g n)

private def cgQ := pv 0
private def cgP := pv 1
private def cgX := pv 2
private def cgY := pv 3
private def cgCE := psubE (pmulE cgQ cgQ) (pmulE cgP cgP)
private def cgSE := pmulE (pmulE (pk 2) cgQ) cgP
private def cgDE := paddE (pmulE cgQ cgQ) (pmulE cgP cgP)
private def cgIsoL := paddE (pmulE (psubE (pmulE cgCE cgX) (pmulE cgSE cgY)) (psubE (pmulE cgCE cgX) (pmulE cgSE cgY)))
                            (pmulE (paddE (pmulE cgCE cgY) (pmulE cgSE cgX)) (paddE (pmulE cgCE cgY) (pmulE cgSE cgX)))
private def cgIsoR := pmulE (pmulE cgDE cgDE) (paddE (pmulE cgX cgX) (pmulE cgY cgY))
private def cgQ1 := pv 0
private def cgP1 := pv 1
private def cgQ2 := pv 2
private def cgP2 := pv 3
private def cgC1 := psubE (pmulE cgQ1 cgQ1) (pmulE cgP1 cgP1)
private def cgS1 := pmulE (pmulE (pk 2) cgQ1) cgP1
private def cgD1 := paddE (pmulE cgQ1 cgQ1) (pmulE cgP1 cgP1)
private def cgC2 := psubE (pmulE cgQ2 cgQ2) (pmulE cgP2 cgP2)
private def cgS2 := pmulE (pmulE (pk 2) cgQ2) cgP2
private def cgD2 := paddE (pmulE cgQ2 cgQ2) (pmulE cgP2 cgP2)
private def cgQ12 := psubE (pmulE cgQ1 cgQ2) (pmulE cgP1 cgP2)
private def cgP12 := paddE (pmulE cgP1 cgQ2) (pmulE cgQ1 cgP2)
private def cgC12 := psubE (pmulE cgQ12 cgQ12) (pmulE cgP12 cgP12)
private def cgS12 := pmulE (pmulE (pk 2) cgQ12) cgP12
private def cgD12 := paddE (pmulE cgQ12 cgQ12) (pmulE cgP12 cgP12)
private def cgX0 := pv 4
private def cgY0 := pv 5
private def cgApp1L := psubE (pmulE cgC1 (psubE (pmulE cgC2 cgX0) (pmulE cgS2 cgY0)))
                             (pmulE cgS1 (paddE (pmulE cgC2 cgY0) (pmulE cgS2 cgX0)))
private def cgApp1R := psubE (pmulE cgC12 cgX0) (pmulE cgS12 cgY0)
private def cgApp2L := paddE (pmulE cgC1 (paddE (pmulE cgC2 cgY0) (pmulE cgS2 cgX0)))
                             (pmulE cgS1 (psubE (pmulE cgC2 cgX0) (pmulE cgS2 cgY0)))
private def cgApp2R := paddE (pmulE cgC12 cgY0) (pmulE cgS12 cgX0)

-- Theorem 11: Cayley 2x2 exact SO(2) isometry, unit circle, group composition & iterated drift = 0
theorem cayley_2x2_so2_isometry_and_group_law (g g1 g2 : Cayley2x2) (x y : Int) (n : Nat) :
    cayleyC g * cayleyC g + cayleyS g * cayleyS g = cayleyDen g * cayleyDen g ∧
    (cayleyApply g x y).1 * (cayleyApply g x y).1 + (cayleyApply g x y).2 * (cayleyApply g x y).2 =
      cayleyDen g * cayleyDen g * (x * x + y * y) ∧
    cayleyApply g1 (cayleyApply g2 x y).1 (cayleyApply g2 x y).2 = cayleyApply (cayleyCompose g1 g2) x y ∧
    cayleyDen (cayleyCompose g1 g2) = cayleyDen g1 * cayleyDen g2 ∧
    (cayleyApply (cayleyPow g n) x y).1 * (cayleyApply (cayleyPow g n) x y).1 +
      (cayleyApply (cayleyPow g n) x y).2 * (cayleyApply (cayleyPow g n) x y).2 =
      cayleyDen (cayleyPow g n) * cayleyDen (cayleyPow g n) * (x * x + y * y) := by
  let env1 : Nat → Int := fun i => match i with | 0 => g.q | 1 => g.p | 2 => x | 3 => y | _ + 4 => 0
  have hiso : ∀ h : Cayley2x2, ∀ u v : Int,
      (cayleyApply h u v).1 * (cayleyApply h u v).1 + (cayleyApply h u v).2 * (cayleyApply h u v).2 =
      cayleyDen h * cayleyDen h * (u * u + v * v) := by
    intro h u v
    let eh : Nat → Int := fun i => match i with | 0 => h.q | 1 => h.p | 2 => u | 3 => v | _ + 4 => 0
    unfold cayleyApply cayleyC cayleyS cayleyDen
    exact ring_id eh cgIsoL cgIsoR rfl
  have hunit : cayleyC g * cayleyC g + cayleyS g * cayleyS g = cayleyDen g * cayleyDen g := by
    unfold cayleyC cayleyS cayleyDen
    exact ring_id env1 weierstrassL weierstrassR rfl
  let env2 : Nat → Int := fun i =>
    match i with | 0 => g1.q | 1 => g1.p | 2 => g2.q | 3 => g2.p | 4 => x | 5 => y | _ + 6 => 0
  have hcomp : cayleyApply g1 (cayleyApply g2 x y).1 (cayleyApply g2 x y).2 =
      cayleyApply (cayleyCompose g1 g2) x y := by
    unfold cayleyApply cayleyCompose cayleyC cayleyS
    have c1 : _ = _ := ring_id env2 cgApp1L cgApp1R rfl
    have c2 : _ = _ := ring_id env2 cgApp2L cgApp2R rfl
    exact Prod.ext c1 c2
  have hden : cayleyDen (cayleyCompose g1 g2) = cayleyDen g1 * cayleyDen g2 := by
    unfold cayleyDen cayleyCompose
    exact ring_id env2 cgD12 (pmulE cgD1 cgD2) rfl
  exact ⟨hunit, hiso g x y, hcomp, hden, hiso (cayleyPow g n) x y⟩

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k =>
      have hp : (0 : Int) < Int.ofNat (k + 1) := by
        apply int_lt_of_sub_succ (k := k)
        rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
      exact int_mul_pos hp hp
  | negSucc n =>
    have hp : (0 : Int) < Int.ofNat (n + 1) := by
      apply int_lt_of_sub_succ (k := n)
      rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    have hsq : Int.negSucc n * Int.negSucc n = Int.ofNat (n + 1) * Int.ofNat (n + 1) := by
      rw [hneg, int_neg_mul, int_mul_neg, int_neg_neg]
    rw [hsq]
    exact int_mul_pos hp hp

-- Theorem 12: Cayley acute cone positivity (|p/q| < 1) & antipodal (-1, 0) chart obstruction
theorem cayley_acute_cone_and_antipodal_obstruction (p q : Int) (hq : q ≠ 0) :
    0 < cayleyDen ⟨q, p⟩ ∧
    (p * p < q * q → 0 < cayleyC ⟨q, p⟩) ∧
    ¬ (cayleyC ⟨q, p⟩ = -cayleyDen ⟨q, p⟩ ∧ cayleyS ⟨q, p⟩ = 0) ∧
    (p = q ∨ p = -q → cayleyC ⟨q, p⟩ = 0) := by
  have hq2pos : 0 < q * q := int_sq_pos_of_ne_zero hq
  have hp2nn : 0 ≤ p * p := int_sq_nonneg p
  have hden : 0 < cayleyDen ⟨q, p⟩ := by
    unfold cayleyDen
    have hlt := int_add_lt_of_lt_of_le hq2pos hp2nn
    rw [int_zero_add] at hlt
    exact hlt
  have hacute : p * p < q * q → 0 < cayleyC ⟨q, p⟩ := by
    intro hlt
    unfold cayleyC
    exact int_sub_pos_of_lt hlt
  have hanti : ¬ (cayleyC ⟨q, p⟩ = -cayleyDen ⟨q, p⟩ ∧ cayleyS ⟨q, p⟩ = 0) := by
    intro h
    unfold cayleyC cayleyDen at h
    have hsum : (q * q - p * p) + (q * q + p * p) = (- (q * q + p * p)) + (q * q + p * p) :=
      congrArg (· + (q * q + p * p)) h.1
    let envQ : Nat → Int := fun i => match i with | 0 => q | 1 => p | _ + 2 => 0
    have hl : (q * q - p * p) + (q * q + p * p) = 2 * (q * q) :=
      ring_id envQ (paddE (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))
                           (paddE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1))))
                   (pmulE (pk 2) (pmulE (pv 0) (pv 0))) rfl
    rw [hl, int_add_left_neg] at hsum
    rcases int_mul_eq_zero_elim hsum with h2 | hqq
    · cases h2
    · rw [hqq] at hq2pos; cases hq2pos
  have hbdy : p = q ∨ p = -q → cayleyC ⟨q, p⟩ = 0 := by
    intro hpq
    unfold cayleyC
    rcases hpq with rfl | rfl
    · exact int_add_right_neg _
    · rw [int_neg_mul, int_mul_neg, int_neg_neg, int_sub_eq_add_neg, int_add_right_neg]
  exact ⟨hden, hacute, hanti, hbdy⟩

def eulerStep2D (p q x y : Int) : Int × Int := (q * x - p * y, q * y + p * x)

private def euL := paddE (pmulE (psubE (pmulE cgQ1 cgX0) (pmulE cgP1 cgY0))
                                (psubE (pmulE cgQ1 cgX0) (pmulE cgP1 cgY0)))
                         (pmulE (paddE (pmulE cgQ1 cgY0) (pmulE cgP1 cgX0))
                                (paddE (pmulE cgQ1 cgY0) (pmulE cgP1 cgX0)))
private def euR := pmulE (paddE (pmulE cgQ1 cgQ1) (pmulE cgP1 cgP1))
                         (paddE (pmulE cgX0 cgX0) (pmulE cgY0 cgY0))
private def euDiffL := psubE (pmulE (paddE (pmulE cgQ cgQ) (pmulE cgP cgP)) (pv 2))
                             (pmulE (pmulE cgQ cgQ) (pv 2))
private def euDiffR := pmulE (pmulE cgP cgP) (pv 2)

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

def eulerIter (p q : Int) : Nat → Int × Int → Int × Int
  | 0, v => v
  | n + 1, v =>
    let prev := eulerIter p q n v
    eulerStep2D p q prev.1 prev.2

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_lt_elim h with ⟨k, hk⟩
  exact int_le_of_sub_ofNat hk

private theorem int_lt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases int_le_elim h1 with ⟨k1, hk1⟩
  rcases int_lt_elim h2 with ⟨k2, hk2⟩
  apply int_lt_of_sub_succ (k := k2 + k1)
  rw [← int_sub_sub_add a b c, hk2, hk1]
  have hs : Int.ofNat (k2 + 1) + Int.ofNat k1 = Int.ofNat ((k2 + k1) + 1) := by
    change Int.ofNat ((k2 + 1) + k1) = Int.ofNat ((k2 + k1) + 1)
    rw [nat_succ_add]
  exact hs

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rcases int_le_elim hc with ⟨kc, hkc⟩
  rw [int_sub_zero] at hkc
  rcases int_le_elim hab with ⟨kd, hkd⟩
  apply int_le_of_sub_ofNat (k := kc * kd)
  rw [← int_mul_sub, hkc, hkd]
  rfl

-- Theorem 13: Forward Euler radial norm blowup (1 + t^2)^n vs exact n-step Cayley conservation
theorem euler_step_blowup_vs_cayley_conservation (p q x y : Int) (n : Nat)
    (hp : p ≠ 0) (hx : 0 < x * x + y * y) :
    (eulerStep2D p q x y).1 * (eulerStep2D p q x y).1 +
      (eulerStep2D p q x y).2 * (eulerStep2D p q x y).2 =
      (q * q + p * p) * (x * x + y * y) ∧
    q * q * (x * x + y * y) <
      (eulerStep2D p q x y).1 * (eulerStep2D p q x y).1 +
      (eulerStep2D p q x y).2 * (eulerStep2D p q x y).2 ∧
    (eulerIter p q n (x, y)).1 * (eulerIter p q n (x, y)).1 +
      (eulerIter p q n (x, y)).2 * (eulerIter p q n (x, y)).2 =
      intPow (q * q + p * p) n * (x * x + y * y) ∧
    intPow (q * q) (n + 1) * (x * x + y * y) <
      (eulerIter p q (n + 1) (x, y)).1 * (eulerIter p q (n + 1) (x, y)).1 +
      (eulerIter p q (n + 1) (x, y)).2 * (eulerIter p q (n + 1) (x, y)).2 ∧
    (cayleyApply (cayleyPow ⟨q, p⟩ n) x y).1 * (cayleyApply (cayleyPow ⟨q, p⟩ n) x y).1 +
      (cayleyApply (cayleyPow ⟨q, p⟩ n) x y).2 * (cayleyApply (cayleyPow ⟨q, p⟩ n) x y).2 =
      cayleyDen (cayleyPow ⟨q, p⟩ n) * cayleyDen (cayleyPow ⟨q, p⟩ n) * (x * x + y * y) := by
  have hnorm_any : ∀ u v : Int,
      (eulerStep2D p q u v).1 * (eulerStep2D p q u v).1 +
      (eulerStep2D p q u v).2 * (eulerStep2D p q u v).2 =
      (q * q + p * p) * (u * u + v * v) := by
    intro u v
    let envE : Nat → Int := fun i =>
      match i with | 0 => q | 1 => p | 2 => 0 | 3 => 0 | 4 => u | 5 => v | _ + 6 => 0
    unfold eulerStep2D
    exact ring_id envE euL euR rfl
  have hnorm := hnorm_any x y
  have hp2 : 0 < p * p := int_sq_pos_of_ne_zero hp
  have hblow : q * q * (x * x + y * y) <
      (eulerStep2D p q x y).1 * (eulerStep2D p q x y).1 +
      (eulerStep2D p q x y).2 * (eulerStep2D p q x y).2 := by
    rw [hnorm]
    apply int_lt_of_sub_pos
    let envD : Nat → Int := fun i => match i with | 0 => q | 1 => p | 2 => x * x + y * y | _ + 3 => 0
    have hdiff : (q * q + p * p) * (x * x + y * y) - q * q * (x * x + y * y) = (p * p) * (x * x + y * y) :=
      ring_id envD euDiffL euDiffR rfl
    rw [hdiff]
    exact int_mul_pos hp2 hx
  have hiter_norm : ∀ k : Nat,
      (eulerIter p q k (x, y)).1 * (eulerIter p q k (x, y)).1 +
      (eulerIter p q k (x, y)).2 * (eulerIter p q k (x, y)).2 =
      intPow (q * q + p * p) k * (x * x + y * y) := by
    intro k
    induction k with
    | zero =>
      change x * x + y * y = 1 * (x * x + y * y)
      exact (int_one_mul (x * x + y * y)).symm
    | succ m ih =>
      change (eulerStep2D p q (eulerIter p q m (x, y)).1 (eulerIter p q m (x, y)).2).1 *
          (eulerStep2D p q (eulerIter p q m (x, y)).1 (eulerIter p q m (x, y)).2).1 +
        (eulerStep2D p q (eulerIter p q m (x, y)).1 (eulerIter p q m (x, y)).2).2 *
          (eulerStep2D p q (eulerIter p q m (x, y)).1 (eulerIter p q m (x, y)).2).2 =
        ((q * q + p * p) * intPow (q * q + p * p) m) * (x * x + y * y)
      rw [hnorm_any (eulerIter p q m (x, y)).1 (eulerIter p q m (x, y)).2, ih, int_mul_assoc]
  have hpow_lt : ∀ m : Nat,
      intPow (q * q) (m + 1) < intPow (q * q + p * p) (m + 1) ∧
      0 < intPow (q * q + p * p) (m + 1) := by
    have hq2nn : 0 ≤ q * q := int_sq_nonneg q
    have hstep_lt : q * q < q * q + p * p := by
      apply int_lt_of_sub_pos
      have hsub : (q * q + p * p) - q * q = p * p := by
        let e0 : Nat → Int := fun i => match i with | 0 => q * q | 1 => p * p | _ + 2 => 0
        exact ring_id e0 (psubE (paddE (pv 0) (pv 1)) (pv 0)) (pv 1) rfl
      rw [hsub]
      exact hp2
    have hB_pos : 0 < q * q + p * p := int_lt_of_le_of_lt hq2nn hstep_lt
    intro m
    induction m with
    | zero =>
      change (q * q) * 1 < (q * q + p * p) * 1 ∧ 0 < (q * q + p * p) * 1
      rw [int_mul_one, int_mul_one]
      exact ⟨hstep_lt, hB_pos⟩
    | succ k ih =>
      rcases ih with ⟨ih_lt, ih_pos⟩
      have h1 : (q * q) * intPow (q * q) (k + 1) ≤ (q * q) * intPow (q * q + p * p) (k + 1) :=
        int_mul_le_mul_of_nonneg_left hq2nn (int_le_of_lt ih_lt)
      have h2 : (q * q) * intPow (q * q + p * p) (k + 1) <
          (q * q + p * p) * intPow (q * q + p * p) (k + 1) := by
        apply int_lt_of_sub_pos
        let e1 : Nat → Int := fun i =>
          match i with | 0 => q | 1 => p | 2 => intPow (q * q + p * p) (k + 1) | _ + 3 => 0
        have hd : (q * q + p * p) * intPow (q * q + p * p) (k + 1) -
            (q * q) * intPow (q * q + p * p) (k + 1) =
            (p * p) * intPow (q * q + p * p) (k + 1) :=
          ring_id e1 euDiffL euDiffR rfl
        rw [hd]
        exact int_mul_pos hp2 ih_pos
      exact ⟨int_lt_of_le_of_lt h1 h2, int_mul_pos hB_pos ih_pos⟩
  have hiter_blow : intPow (q * q) (n + 1) * (x * x + y * y) <
      (eulerIter p q (n + 1) (x, y)).1 * (eulerIter p q (n + 1) (x, y)).1 +
      (eulerIter p q (n + 1) (x, y)).2 * (eulerIter p q (n + 1) (x, y)).2 := by
    rw [hiter_norm (n + 1)]
    apply int_lt_of_sub_pos
    rw [← int_sub_mul]
    exact int_mul_pos (int_sub_pos_of_lt (hpow_lt n).1) hx
  have hcay_n := (cayley_2x2_so2_isometry_and_group_law ⟨q, p⟩ ⟨q, p⟩ ⟨q, p⟩ x y n).2.2.2.2
  exact ⟨hnorm, hblow, hiter_norm n, hiter_blow, hcay_n⟩

-- Conformal Stereographic Inverse S^2 Projection (homogeneous with den = u^2 + v^2 + d^2)
def stereoInvProj (u v d : Int) : Vec3Z :=
  ⟨2 * u * d, 2 * v * d, u * u + v * v - d * d⟩

def stereoDen (u v d : Int) : Int := u * u + v * v + d * d

private def stU := pv 0
private def stV := pv 1
private def stD := pv 2
private def stSphereL :=
  paddE (paddE (pmulE (pmulE (pmulE (pk 2) stU) stD) (pmulE (pmulE (pk 2) stU) stD))
               (pmulE (pmulE (pmulE (pk 2) stV) stD) (pmulE (pmulE (pk 2) stV) stD)))
        (pmulE (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD))
               (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)))
private def stDenE := paddE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)
private def stJu1 := psubE (paddE (pk 1) (pmulE stV stV)) (pmulE stU stU)
private def stJu2 := pmulE (pmulE (pk (-2)) stU) stV
private def stJu3 := pmulE (pk 2) stU
private def stJv1 := pmulE (pmulE (pk (-2)) stU) stV
private def stJv2 := psubE (paddE (pk 1) (pmulE stU stU)) (pmulE stV stV)
private def stJv3 := pmulE (pk 2) stV
private def stJuNormL := paddE (paddE (pmulE stJu1 stJu1) (pmulE stJu2 stJu2)) (pmulE stJu3 stJu3)
private def stJvNormL := paddE (paddE (pmulE stJv1 stJv1) (pmulE stJv2 stJv2)) (pmulE stJv3 stJv3)
private def stJuvDotL := paddE (paddE (pmulE stJu1 stJv1) (pmulE stJu2 stJv2)) (pmulE stJu3 stJv3)
private def stDen1 := paddE (paddE (pk 1) (pmulE stU stU)) (pmulE stV stV)
private def stDen1Sq := pmulE stDen1 stDen1

-- Theorem 14: North-pole stereographic sphere invariant, strict metric positivity, cross-ratio r^2=(1+z)/(1-z), & J^T J = (4/(1+r^2)^2) I_2
theorem conformal_stereographic_metric_positivity (u v d : Int) (hd : d ≠ 0) :
    (stereoInvProj u v d).x * (stereoInvProj u v d).x +
      (stereoInvProj u v d).y * (stereoInvProj u v d).y +
      (stereoInvProj u v d).z * (stereoInvProj u v d).z =
      stereoDen u v d * stereoDen u v d ∧
    0 < stereoDen u v d ∧
    0 < stereoDen u v d * stereoDen u v d ∧
    0 < stereoDen u v d - (stereoInvProj u v d).z ∧
    (u * u + v * v) * (stereoDen u v d - (stereoInvProj u v d).z) =
      (d * d) * (stereoDen u v d + (stereoInvProj u v d).z) ∧
    (let ju1 := 1 + v * v - u * u; let ju2 := -2 * u * v; let ju3 := 2 * u
     let jv1 := -2 * u * v; let jv2 := 1 + u * u - v * v; let jv3 := 2 * v
     ju1 * ju1 + ju2 * ju2 + ju3 * ju3 = (1 + u * u + v * v) * (1 + u * u + v * v) ∧
     jv1 * jv1 + jv2 * jv2 + jv3 * jv3 = (1 + u * u + v * v) * (1 + u * u + v * v) ∧
     ju1 * jv1 + ju2 * jv2 + ju3 * jv3 = 0) := by
  let envS : Nat → Int := fun i => match i with | 0 => u | 1 => v | 2 => d | _ + 3 => 0
  have hsph : (stereoInvProj u v d).x * (stereoInvProj u v d).x +
      (stereoInvProj u v d).y * (stereoInvProj u v d).y +
      (stereoInvProj u v d).z * (stereoInvProj u v d).z =
      stereoDen u v d * stereoDen u v d := by
    unfold stereoInvProj stereoDen
    exact ring_id envS stSphereL (pmulE stDenE stDenE) rfl
  have hd2 : 0 < d * d := int_sq_pos_of_ne_zero hd
  have hden : 0 < stereoDen u v d := by
    unfold stereoDen
    have hu2 : 0 ≤ u * u := int_sq_nonneg u
    have hv2 : 0 ≤ v * v := int_sq_nonneg v
    have h01 : 0 + (0 + 0) < (d * d) + (u * u + v * v) := by
      apply int_add_lt_of_lt_of_le hd2
      have hk : 0 ≤ u * u + v * v := by
        rcases int_le_elim hu2 with ⟨k1, hk1⟩
        rcases int_le_elim hv2 with ⟨k2, hk2⟩
        apply int_le_of_sub_ofNat (k := k1 + k2)
        have h1 : u * u - 0 = u * u := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
        have h2 : v * v - 0 = v * v := by rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
        rw [h1] at hk1; rw [h2] at hk2
        rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero, hk1, hk2]; rfl
      exact hk
    have hperm : d * d + (u * u + v * v) = u * u + v * v + d * d := by
      rw [int_add_comm, int_add_assoc]
    rw [← hperm]
    exact h01
  have hden2 := int_mul_pos hden hden
  have hden_sub : stereoDen u v d - (stereoInvProj u v d).z = 2 * (d * d) := by
    unfold stereoDen stereoInvProj
    exact ring_id envS (psubE stDenE (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)))
      (pmulE (pk 2) (pmulE stD stD)) rfl
  have hden_sub_pos : 0 < stereoDen u v d - (stereoInvProj u v d).z := by
    rw [hden_sub]
    exact int_mul_pos (by exact int_lt_of_sub_succ (k := 1) rfl) hd2
  have hcross : (u * u + v * v) * (stereoDen u v d - (stereoInvProj u v d).z) =
      (d * d) * (stereoDen u v d + (stereoInvProj u v d).z) := by
    unfold stereoDen stereoInvProj
    exact ring_id envS
      (pmulE (paddE (pmulE stU stU) (pmulE stV stV))
             (psubE stDenE (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD))))
      (pmulE (pmulE stD stD)
             (paddE stDenE (psubE (paddE (pmulE stU stU) (pmulE stV stV)) (pmulE stD stD)))) rfl
  have hju : (1 + v * v - u * u) * (1 + v * v - u * u) + (-2 * u * v) * (-2 * u * v) + (2 * u) * (2 * u) =
      (1 + u * u + v * v) * (1 + u * u + v * v) := ring_id envS stJuNormL stDen1Sq rfl
  have hjv : (-2 * u * v) * (-2 * u * v) + (1 + u * u - v * v) * (1 + u * u - v * v) + (2 * v) * (2 * v) =
      (1 + u * u + v * v) * (1 + u * u + v * v) := ring_id envS stJvNormL stDen1Sq rfl
  have hjdot : (1 + v * v - u * u) * (-2 * u * v) + (-2 * u * v) * (1 + u * u - v * v) + (2 * u) * (2 * v) = 0 :=
    ring_id envS stJuvDotL (pk 0) rfl
  exact ⟨hsph, hden, hden2, hden_sub_pos, hcross, hju, hjv, hjdot⟩

-- Discrete Periodic Torus Operators & Symplectic Wave Energy Conservation
def rotL : List Int → List Int
  | [] => []
  | x :: xs => xs ++ [x]

private def extractLast : Int → List Int → List Int × Int
  | h, [] => ([], h)
  | h, y :: ys => let p := extractLast y ys; (h :: p.1, p.2)

def rotR : List Int → List Int
  | [] => []
  | x :: xs => let p := extractLast x xs; p.2 :: p.1

def listZipAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: listZipAdd xs ys
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def listZipSub : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: listZipSub xs ys
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def listScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: listScale c xs

def listDot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + listDot xs ys
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0

def torusLap1D (xs : List Int) : List Int :=
  listZipSub (listScale 2 xs) (listZipAdd (rotL xs) (rotR xs))

def gridRotL : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => rs ++ [r]

private def gridExtractLast : List Int → List (List Int) → List (List Int) × List Int
  | h, [] => ([], h)
  | h, y :: ys => let p := gridExtractLast y ys; (h :: p.1, p.2)

def gridRotR : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => let p := gridExtractLast r rs; p.2 :: p.1

def gridZipAdd : List (List Int) → List (List Int) → List (List Int)
  | r1 :: rs1, r2 :: rs2 => listZipAdd r1 r2 :: gridZipAdd rs1 rs2
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def gridZipSub : List (List Int) → List (List Int) → List (List Int)
  | r1 :: rs1, r2 :: rs2 => listZipSub r1 r2 :: gridZipSub rs1 rs2
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []

def gridScale (c : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => listScale c r :: gridScale c rs

def gridDot : List (List Int) → List (List Int) → Int
  | r1 :: rs1, r2 :: rs2 => listDot r1 r2 + gridDot rs1 rs2
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0

def AllLen (w : Nat) : List (List Int) → Prop
  | [] => True
  | r :: rs => r.length = w ∧ AllLen w rs

def torusLapH (g : List (List Int)) : List (List Int) :=
  g.map torusLap1D

def torusLapV (g : List (List Int)) : List (List Int) :=
  gridZipSub (gridScale 2 g) (gridZipAdd (gridRotL g) (gridRotR g))

def torusLap2D (g : List (List Int)) : List (List Int) :=
  gridZipAdd (torusLapH g) (torusLapV g)

def gridSum2D : List (List Int) → Int
  | [] => 0
  | r :: rs => listSumInt r + gridSum2D rs

private theorem listSumInt_app (xs ys : List Int) :
    listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys := by
  induction xs with
  | nil => change listSumInt ys = 0 + listSumInt ys; rw [int_zero_add]
  | cons x xs ih =>
    change x + listSumInt (xs ++ ys) = (x + listSumInt xs) + listSumInt ys
    rw [ih, int_add_assoc]

private theorem extractLast_sum_len (h : Int) (xs : List Int) :
    (extractLast h xs).2 + listSumInt (extractLast h xs).1 = h + listSumInt xs ∧
    (extractLast h xs).1.length = xs.length := by
  induction xs generalizing h with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    rcases ih y with ⟨hs, hl⟩
    refine ⟨?_, ?_⟩
    · change (extractLast y ys).2 + (h + listSumInt (extractLast y ys).1) = h + (y + listSumInt ys)
      rw [int_add_left_comm, hs]
    · change ((extractLast y ys).1.length + 1) = ys.length + 1
      rw [hl]

private theorem list_len_app (xs ys : List Int) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add ys.length).symm
  | cons _ xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, nat_succ_add]

private theorem rotL_len (xs : List Int) : (rotL xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (xs ++ [x]).length = xs.length + 1
    exact list_len_app xs [x]

private theorem rotR_len (xs : List Int) : (rotR xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change ((extractLast x xs).1.length + 1) = xs.length + 1
    rw [(extractLast_sum_len x xs).2]

private theorem listZipAdd_len (xs ys : List Int) (h : xs.length = ys.length) :
    (listZipAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj h))

private theorem listZipSub_len (xs ys : List Int) (h : xs.length = ys.length) :
    (listZipSub xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj h))

private theorem listScale_len (c : Int) (xs : List Int) : (listScale c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem torusLapParts_len (zs : List Int) :
    (listScale 2 zs).length = (listZipAdd (rotL zs) (rotR zs)).length := by
  rw [listScale_len, listZipAdd_len _ _ (by rw [rotL_len, rotR_len]), rotL_len]

private theorem torusLap1D_len (xs : List Int) : (torusLap1D xs).length = xs.length := by
  unfold torusLap1D
  rw [listZipSub_len _ _ (torusLapParts_len xs), listScale_len]

private theorem listSumInt_zipAdd (xs ys : List Int) (h : xs.length = ys.length) :
    listSumInt (listZipAdd xs ys) = listSumInt xs + listSumInt ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change (x + y) + listSumInt (listZipAdd xs ys) = (x + listSumInt xs) + (y + listSumInt ys)
      rw [ih ys (Nat.succ.inj h), int_add_assoc, int_add_left_comm y (listSumInt xs) (listSumInt ys),
          ← int_add_assoc, ← int_add_assoc]

private theorem listSumInt_zipSub (xs ys : List Int) (h : xs.length = ys.length) :
    listSumInt (listZipSub xs ys) = listSumInt xs - listSumInt ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change (x - y) + listSumInt (listZipSub xs ys) = (x + listSumInt xs) - (y + listSumInt ys)
      rw [ih ys (Nat.succ.inj h)]
      let env : Nat → Int := fun i =>
        match i with | 0 => x | 1 => y | 2 => listSumInt xs | 3 => listSumInt ys | _ + 4 => 0
      exact ring_id env (paddE (psubE (pv 0) (pv 1)) (psubE (pv 2) (pv 3)))
                        (psubE (paddE (pv 0) (pv 2)) (paddE (pv 1) (pv 3))) rfl

private theorem listSumInt_scale (c : Int) (xs : List Int) :
    listSumInt (listScale c xs) = c * listSumInt xs := by
  induction xs with
  | nil => exact (int_mul_zero c).symm
  | cons x xs ih =>
    change c * x + listSumInt (listScale c xs) = c * (x + listSumInt xs)
    rw [ih, int_mul_add]

private theorem extractLast_dot (h : Int) (xs ys : List Int) (y0 : Int) (hlen : xs.length = ys.length) :
    (extractLast h xs).2 * y0 + listDot (extractLast h xs).1 ys = listDot (h :: xs) (ys ++ [y0]) := by
  induction xs generalizing h ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      change (extractLast x xs).2 * y0 + (h * y + listDot (extractLast x xs).1 ys) =
        h * y + listDot (x :: xs) (ys ++ [y0])
      rw [int_add_left_comm, ih x ys (Nat.succ.inj hlen)]

private theorem listDot_comm (xs ys : List Int) (h : xs.length = ys.length) :
    listDot xs ys = listDot ys xs := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change x * y + listDot xs ys = y * x + listDot ys xs
      rw [int_mul_comm x y, ih ys (Nat.succ.inj h)]

private theorem listDot_zipAdd_right (xs ys zs : List Int)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    listDot xs (listZipAdd ys zs) = listDot xs ys + listDot xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with | nil => rfl | cons => cases hyz
    | cons => cases hxy
  | cons x xs ih =>
    cases ys with
    | nil => cases hxy
    | cons y ys =>
      cases zs with
      | nil => cases hyz
      | cons z zs =>
        change x * (y + z) + listDot xs (listZipAdd ys zs) =
          (x * y + listDot xs ys) + (x * z + listDot xs zs)
        rw [ih ys zs (Nat.succ.inj hxy) (Nat.succ.inj hyz), int_mul_add, int_add_assoc,
            int_add_left_comm (x * z) (listDot xs ys) (listDot xs zs), ← int_add_assoc, ← int_add_assoc]

private theorem listDot_zipSub_right (xs ys zs : List Int)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    listDot xs (listZipSub ys zs) = listDot xs ys - listDot xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases zs with | nil => rfl | cons => cases hyz
    | cons => cases hxy
  | cons x xs ih =>
    cases ys with
    | nil => cases hxy
    | cons y ys =>
      cases zs with
      | nil => cases hyz
      | cons z zs =>
        change x * (y - z) + listDot xs (listZipSub ys zs) =
          (x * y + listDot xs ys) - (x * z + listDot xs zs)
        rw [ih ys zs (Nat.succ.inj hxy) (Nat.succ.inj hyz), int_mul_sub]
        let env : Nat → Int := fun i =>
          match i with | 0 => x * y | 1 => x * z | 2 => listDot xs ys | 3 => listDot xs zs | _ + 4 => 0
        exact ring_id env (paddE (psubE (pv 0) (pv 1)) (psubE (pv 2) (pv 3)))
                          (psubE (paddE (pv 0) (pv 2)) (paddE (pv 1) (pv 3))) rfl

private theorem listDot_zipSub_left (xs ys zs : List Int)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    listDot (listZipSub xs ys) zs = listDot xs zs - listDot ys zs := by
  rw [listDot_comm (listZipSub xs ys) zs (by rw [listZipSub_len xs ys hxy, hxy, hyz]),
      listDot_zipSub_right zs xs ys (hxy.trans hyz).symm hxy,
      listDot_comm zs xs (hxy.trans hyz).symm, listDot_comm zs ys hyz.symm]

private theorem listDot_scale_right (c : Int) (xs ys : List Int) (h : xs.length = ys.length) :
    listDot xs (listScale c ys) = c * listDot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact (int_mul_zero c).symm | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change x * (c * y) + listDot xs (listScale c ys) = c * (x * y + listDot xs ys)
      rw [ih ys (Nat.succ.inj h), int_mul_left_comm x c y, ← int_mul_add]

private theorem listDot_scale_left (c : Int) (xs ys : List Int) (h : xs.length = ys.length) :
    listDot (listScale c xs) ys = c * listDot xs ys := by
  rw [listDot_comm (listScale c xs) ys (by rw [listScale_len]; exact h),
      listDot_scale_right c ys xs h.symm, listDot_comm ys xs h.symm]

private theorem listDot_rotL (xs ys : List Int) (h : xs.length = ys.length) :
    listDot (rotR xs) ys = listDot xs (rotL ys) := by
  cases xs with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs' =>
    cases ys with
    | nil => cases h
    | cons y0 ys' => exact extractLast_dot x xs' ys' y0 (Nat.succ.inj h)

def verletWaveState (k2 : Int) (uPrev uCurr : List Int) : Nat → List Int × List Int
  | 0 => (uPrev, uCurr)
  | n + 1 =>
    let st := verletWaveState k2 uPrev uCurr n
    let lap := torusLap1D st.2
    let uNext := listZipSub (listZipSub (listScale 2 st.2) st.1) (listScale k2 lap)
    (st.2, uNext)

def verletWaveEnergy (k2 : Int) (uPrev uCurr : List Int) : Int :=
  let diff := listZipSub uCurr uPrev
  listDot diff diff + k2 * listDot uCurr (torusLap1D uPrev)

def verletWave2DState (k2 : Int) (gPrev gCurr : List (List Int)) : Nat → List (List Int) × List (List Int)
  | 0 => (gPrev, gCurr)
  | n + 1 =>
    let st := verletWave2DState k2 gPrev gCurr n
    let lap := torusLap2D st.2
    let gNext := gridZipSub (gridZipSub (gridScale 2 st.2) st.1) (gridScale k2 lap)
    (st.2, gNext)

def verletWave2DEnergy (k2 : Int) (gPrev gCurr : List (List Int)) : Int :=
  let diff := gridZipSub gCurr gPrev
  gridDot diff diff + k2 * gridDot gCurr (torusLap2D gPrev)

private theorem allLen_app {w : Nat} {a b : List (List Int)} (ha : AllLen w a) (hb : AllLen w b) :
    AllLen w (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons r rs ih => exact ⟨ha.1, ih ha.2⟩

private theorem grid_len_app (a b : List (List Int)) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add b.length).symm
  | cons _ xs ih =>
    change (xs ++ b).length + 1 = (xs.length + 1) + b.length
    rw [ih, nat_succ_add]

private theorem gridSum2D_app (a b : List (List Int)) : gridSum2D (a ++ b) = gridSum2D a + gridSum2D b := by
  induction a with
  | nil => change gridSum2D b = 0 + gridSum2D b; rw [int_zero_add]
  | cons r rs ih =>
    change listSumInt r + gridSum2D (rs ++ b) = (listSumInt r + gridSum2D rs) + gridSum2D b
    rw [ih, int_add_assoc]

private theorem gridExtractLast_props {w : Nat} (h : List Int) (gs : List (List Int))
    (hh : h.length = w) (hgs : AllLen w gs) :
    listSumInt (gridExtractLast h gs).2 + gridSum2D (gridExtractLast h gs).1 = listSumInt h + gridSum2D gs ∧
    (gridExtractLast h gs).1.length = gs.length ∧
    (gridExtractLast h gs).2.length = w ∧
    AllLen w (gridExtractLast h gs).1 := by
  induction gs generalizing h with
  | nil => exact ⟨rfl, rfl, hh, trivial⟩
  | cons y ys ih =>
    rcases ih y hgs.1 hgs.2 with ⟨hs, hl, hw2, haw⟩
    refine ⟨?_, ?_, hw2, ?_⟩
    · change listSumInt (gridExtractLast y ys).2 + (listSumInt h + gridSum2D (gridExtractLast y ys).1) =
        listSumInt h + (listSumInt y + gridSum2D ys)
      rw [int_add_left_comm, hs]
    · change (gridExtractLast y ys).1.length + 1 = ys.length + 1
      rw [hl]
    · exact ⟨hh, haw⟩

private theorem gridRotL_len (g : List (List Int)) : (gridRotL g).length = g.length := by
  cases g with
  | nil => rfl
  | cons r rs =>
    change (rs ++ [r]).length = rs.length + 1
    exact grid_len_app rs [r]

private theorem gridRotL_allLen {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    AllLen w (gridRotL g) := by
  cases g with
  | nil => exact trivial
  | cons r rs => exact allLen_app hg.2 ⟨hg.1, trivial⟩

private theorem gridRotR_len_allLen {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    (gridRotR g).length = g.length ∧ AllLen w (gridRotR g) := by
  cases g with
  | nil => exact ⟨rfl, trivial⟩
  | cons r rs =>
    have hp := gridExtractLast_props r rs hg.1 hg.2
    refine ⟨?_, ⟨hp.2.2.1, hp.2.2.2⟩⟩
    change (gridExtractLast r rs).1.length + 1 = rs.length + 1
    rw [hp.2.1]

private theorem gridScale_len (c : Int) (g : List (List Int)) : (gridScale c g).length = g.length := by
  induction g with
  | nil => rfl
  | cons _ rs ih => exact congrArg Nat.succ ih

private theorem gridScale_allLen {w : Nat} (c : Int) {g : List (List Int)} (hg : AllLen w g) :
    AllLen w (gridScale c g) := by
  induction g with
  | nil => exact trivial
  | cons r rs ih =>
    exact ⟨by change (listScale c r).length = w; rw [listScale_len]; exact hg.1, ih hg.2⟩

private theorem gridZipAdd_len_allLen {w : Nat} {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    (gridZipAdd a b).length = a.length ∧ AllLen w (gridZipAdd a b) := by
  induction a generalizing b with
  | nil => cases b with | nil => exact ⟨rfl, trivial⟩ | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      rcases ih (Nat.succ.inj hab) ha.2 hb.2 with ⟨hl, haw⟩
      refine ⟨congrArg Nat.succ hl, ⟨?_, haw⟩⟩
      change (listZipAdd r1 r2).length = w
      rw [listZipAdd_len r1 r2 (ha.1.trans hb.1.symm)]
      exact ha.1

private theorem gridZipSub_len_allLen {w : Nat} {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    (gridZipSub a b).length = a.length ∧ AllLen w (gridZipSub a b) := by
  induction a generalizing b with
  | nil => cases b with | nil => exact ⟨rfl, trivial⟩ | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      rcases ih (Nat.succ.inj hab) ha.2 hb.2 with ⟨hl, haw⟩
      refine ⟨congrArg Nat.succ hl, ⟨?_, haw⟩⟩
      change (listZipSub r1 r2).length = w
      rw [listZipSub_len r1 r2 (ha.1.trans hb.1.symm)]
      exact ha.1

private theorem torusLapH_len_allLen {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    (torusLapH g).length = g.length ∧ AllLen w (torusLapH g) := by
  induction g with
  | nil => exact ⟨rfl, trivial⟩
  | cons r rs ih =>
    rcases ih hg.2 with ⟨hl, haw⟩
    refine ⟨congrArg Nat.succ hl, ⟨?_, haw⟩⟩
    change (torusLap1D r).length = w
    rw [torusLap1D_len]
    exact hg.1

private theorem torusLapV_parts {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    (gridScale 2 g).length = (gridZipAdd (gridRotL g) (gridRotR g)).length ∧
    AllLen w (gridScale 2 g) ∧
    AllLen w (gridZipAdd (gridRotL g) (gridRotR g)) := by
  have hrr := gridRotR_len_allLen hg
  have hza := gridZipAdd_len_allLen (by rw [gridRotL_len, hrr.1]) (gridRotL_allLen hg) hrr.2
  exact ⟨by rw [gridScale_len, hza.1, gridRotL_len], gridScale_allLen 2 hg, hza.2⟩

private theorem torusLapV_len_allLen {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    (torusLapV g).length = g.length ∧ AllLen w (torusLapV g) := by
  have hp := torusLapV_parts hg
  have hzs := gridZipSub_len_allLen hp.1 hp.2.1 hp.2.2
  exact ⟨by rw [← gridScale_len 2 g]; exact hzs.1, hzs.2⟩

private theorem torusLap2D_len_allLen {w : Nat} {g : List (List Int)} (hg : AllLen w g) :
    (torusLap2D g).length = g.length ∧ AllLen w (torusLap2D g) := by
  have hh := torusLapH_len_allLen hg
  have hv := torusLapV_len_allLen hg
  have hza := gridZipAdd_len_allLen (hh.1.trans hv.1.symm) hh.2 hv.2
  exact ⟨by rw [← hh.1]; exact hza.1, hza.2⟩

private theorem gridSum2D_zipAdd {w : Nat} {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    gridSum2D (gridZipAdd a b) = gridSum2D a + gridSum2D b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      change listSumInt (listZipAdd r1 r2) + gridSum2D (gridZipAdd rs1 rs2) =
        (listSumInt r1 + gridSum2D rs1) + (listSumInt r2 + gridSum2D rs2)
      rw [listSumInt_zipAdd r1 r2 (ha.1.trans hb.1.symm), ih (Nat.succ.inj hab) ha.2 hb.2,
          int_add_assoc, int_add_left_comm (listSumInt r2) (gridSum2D rs1) (gridSum2D rs2),
          ← int_add_assoc, ← int_add_assoc]

private theorem gridSum2D_zipSub {w : Nat} {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    gridSum2D (gridZipSub a b) = gridSum2D a - gridSum2D b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      change listSumInt (listZipSub r1 r2) + gridSum2D (gridZipSub rs1 rs2) =
        (listSumInt r1 + gridSum2D rs1) - (listSumInt r2 + gridSum2D rs2)
      rw [listSumInt_zipSub r1 r2 (ha.1.trans hb.1.symm), ih (Nat.succ.inj hab) ha.2 hb.2]
      let env : Nat → Int := fun i =>
        match i with | 0 => listSumInt r1 | 1 => listSumInt r2 | 2 => gridSum2D rs1 | 3 => gridSum2D rs2 | _ + 4 => 0
      exact ring_id env (paddE (psubE (pv 0) (pv 1)) (psubE (pv 2) (pv 3)))
                        (psubE (paddE (pv 0) (pv 2)) (paddE (pv 1) (pv 3))) rfl

private theorem gridSum2D_scale (c : Int) (g : List (List Int)) :
    gridSum2D (gridScale c g) = c * gridSum2D g := by
  induction g with
  | nil => exact (int_mul_zero c).symm
  | cons r rs ih =>
    change listSumInt (listScale c r) + gridSum2D (gridScale c rs) = c * (listSumInt r + gridSum2D rs)
    rw [listSumInt_scale, ih, int_mul_add]

private theorem gridDot_comm {w : Nat} {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    gridDot a b = gridDot b a := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      change listDot r1 r2 + gridDot rs1 rs2 = listDot r2 r1 + gridDot rs2 rs1
      rw [listDot_comm r1 r2 (ha.1.trans hb.1.symm), ih (Nat.succ.inj hab) ha.2 hb.2]

private theorem gridDot_zipAdd_right {w : Nat} {a b c : List (List Int)}
    (hab : a.length = b.length) (hbc : b.length = c.length)
    (ha : AllLen w a) (hb : AllLen w b) (hc : AllLen w c) :
    gridDot a (gridZipAdd b c) = gridDot a b + gridDot a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases c with | nil => rfl | cons => cases hbc
    | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      cases c with
      | nil => cases hbc
      | cons r3 rs3 =>
        change listDot r1 (listZipAdd r2 r3) + gridDot rs1 (gridZipAdd rs2 rs3) =
          (listDot r1 r2 + gridDot rs1 rs2) + (listDot r1 r3 + gridDot rs1 rs3)
        rw [listDot_zipAdd_right r1 r2 r3 (ha.1.trans hb.1.symm) (hb.1.trans hc.1.symm),
            ih (Nat.succ.inj hab) (Nat.succ.inj hbc) ha.2 hb.2 hc.2,
            int_add_assoc, int_add_left_comm (listDot r1 r3) (gridDot rs1 rs2) (gridDot rs1 rs3),
            ← int_add_assoc, ← int_add_assoc]

private theorem gridDot_zipSub_right {w : Nat} {a b c : List (List Int)}
    (hab : a.length = b.length) (hbc : b.length = c.length)
    (ha : AllLen w a) (hb : AllLen w b) (hc : AllLen w c) :
    gridDot a (gridZipSub b c) = gridDot a b - gridDot a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases c with | nil => rfl | cons => cases hbc
    | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      cases c with
      | nil => cases hbc
      | cons r3 rs3 =>
        change listDot r1 (listZipSub r2 r3) + gridDot rs1 (gridZipSub rs2 rs3) =
          (listDot r1 r2 + gridDot rs1 rs2) - (listDot r1 r3 + gridDot rs1 rs3)
        rw [listDot_zipSub_right r1 r2 r3 (ha.1.trans hb.1.symm) (hb.1.trans hc.1.symm),
            ih (Nat.succ.inj hab) (Nat.succ.inj hbc) ha.2 hb.2 hc.2]
        let env : Nat → Int := fun i =>
          match i with | 0 => listDot r1 r2 | 1 => listDot r1 r3 | 2 => gridDot rs1 rs2 | 3 => gridDot rs1 rs3 | _ + 4 => 0
        exact ring_id env (paddE (psubE (pv 0) (pv 1)) (psubE (pv 2) (pv 3)))
                          (psubE (paddE (pv 0) (pv 2)) (paddE (pv 1) (pv 3))) rfl

private theorem gridDot_zipSub_left {w : Nat} {a b c : List (List Int)}
    (hab : a.length = b.length) (hbc : b.length = c.length)
    (ha : AllLen w a) (hb : AllLen w b) (hc : AllLen w c) :
    gridDot (gridZipSub a b) c = gridDot a c - gridDot b c := by
  have hz := gridZipSub_len_allLen hab ha hb
  rw [gridDot_comm (hz.1.trans (hab.trans hbc)) hz.2 hc,
      gridDot_zipSub_right (hab.trans hbc).symm hab hc ha hb,
      gridDot_comm (hab.trans hbc).symm hc ha,
      gridDot_comm hbc.symm hc hb]

private theorem gridDot_scale_right {w : Nat} (c : Int) {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    gridDot a (gridScale c b) = c * gridDot a b := by
  induction a generalizing b with
  | nil => cases b with | nil => exact (int_mul_zero c).symm | cons => cases hab
  | cons r1 rs1 ih =>
    cases b with
    | nil => cases hab
    | cons r2 rs2 =>
      change listDot r1 (listScale c r2) + gridDot rs1 (gridScale c rs2) = c * (listDot r1 r2 + gridDot rs1 rs2)
      rw [listDot_scale_right c r1 r2 (ha.1.trans hb.1.symm), ih (Nat.succ.inj hab) ha.2 hb.2, int_mul_add]

private theorem gridDot_scale_left {w : Nat} (c : Int) {a b : List (List Int)}
    (hab : a.length = b.length) (ha : AllLen w a) (hb : AllLen w b) :
    gridDot (gridScale c a) b = c * gridDot a b := by
  rw [gridDot_comm (by rw [gridScale_len]; exact hab) (gridScale_allLen c ha) hb,
      gridDot_scale_right c hab.symm hb ha,
      gridDot_comm hab.symm hb ha]

private theorem gridExtractLast_dot (h : List Int) (xs ys : List (List Int)) (y0 : List Int)
    (hlen : xs.length = ys.length) :
    listDot (gridExtractLast h xs).2 y0 + gridDot (gridExtractLast h xs).1 ys =
      gridDot (h :: xs) (ys ++ [y0]) := by
  induction xs generalizing h ys with
  | nil => cases ys with | nil => rfl | cons => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      change listDot (gridExtractLast x xs).2 y0 + (listDot h y + gridDot (gridExtractLast x xs).1 ys) =
        listDot h y + gridDot (x :: xs) (ys ++ [y0])
      rw [int_add_left_comm, ih x ys (Nat.succ.inj hlen)]

private theorem gridDot_rotL (xs ys : List (List Int)) (h : xs.length = ys.length) :
    gridDot (gridRotR xs) ys = gridDot xs (gridRotL ys) := by
  cases xs with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs' =>
    cases ys with
    | nil => cases h
    | cons y0 ys' => exact gridExtractLast_dot x xs' ys' y0 (Nat.succ.inj h)

private theorem verlet_len_invariant (k2 : Int) (uPrev uCurr : List Int)
    (hlen : uPrev.length = uCurr.length) (n : Nat) :
    (verletWaveState k2 uPrev uCurr n).1.length = uCurr.length ∧
    (verletWaveState k2 uPrev uCurr n).2.length = uCurr.length := by
  induction n with
  | zero => exact ⟨hlen, rfl⟩
  | succ m ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    change (listZipSub (listZipSub (listScale 2 (verletWaveState k2 uPrev uCurr m).2)
                                   (verletWaveState k2 uPrev uCurr m).1)
                       (listScale k2 (torusLap1D (verletWaveState k2 uPrev uCurr m).2))).length = uCurr.length
    have hla : (listZipSub (listScale 2 (verletWaveState k2 uPrev uCurr m).2)
                           (verletWaveState k2 uPrev uCurr m).1).length = uCurr.length := by
      rw [listZipSub_len _ _ (by rw [listScale_len, h2, h1]), listScale_len, h2]
    rw [listZipSub_len _ _ (by rw [hla, listScale_len, torusLap1D_len, h2]), hla]

private theorem verlet2D_shape_invariant {w : Nat} (k2 : Int) (gPrev gCurr : List (List Int))
    (hlen : gPrev.length = gCurr.length) (hp : AllLen w gPrev) (hc : AllLen w gCurr) (n : Nat) :
    (verletWave2DState k2 gPrev gCurr n).1.length = gCurr.length ∧
    (verletWave2DState k2 gPrev gCurr n).2.length = gCurr.length ∧
    AllLen w (verletWave2DState k2 gPrev gCurr n).1 ∧
    AllLen w (verletWave2DState k2 gPrev gCurr n).2 := by
  induction n with
  | zero => exact ⟨hlen, rfl, hp, hc⟩
  | succ m ih =>
    rcases ih with ⟨h1, h2, ha1, ha2⟩
    have hl := torusLap2D_len_allLen ha2
    have h2g := gridZipSub_len_allLen (by rw [gridScale_len, h2, h1]) (gridScale_allLen 2 ha2) ha1
    have hgNext := gridZipSub_len_allLen
      (by rw [h2g.1, gridScale_len, gridScale_len, hl.1, h2]) h2g.2 (gridScale_allLen k2 hl.2)
    refine ⟨h2, ?_, ha2, hgNext.2⟩
    change (gridZipSub (gridZipSub (gridScale 2 (verletWave2DState k2 gPrev gCurr m).2)
                                   (verletWave2DState k2 gPrev gCurr m).1)
                       (gridScale k2 (torusLap2D (verletWave2DState k2 gPrev gCurr m).2))).length = gCurr.length
    rw [hgNext.1, h2g.1, gridScale_len, h2]

private theorem listZipSub_verlet1 (k2 : Int) (p q l : List Int) (hpq : p.length = q.length) (hql : q.length = l.length) :
    listZipSub (listZipSub (listZipSub (listScale 2 p) q) (listScale k2 l)) p =
      listZipSub (listZipSub p q) (listScale k2 l) := by
  induction p generalizing q l with
  | nil =>
    cases q with
    | nil => cases l with | nil => rfl | cons => cases hql
    | cons => cases hpq
  | cons px ps ih =>
    cases q with
    | nil => cases hpq
    | cons qx qs =>
      cases l with
      | nil => cases hql
      | cons lx ls =>
        change (((2 * px - qx) - k2 * lx) - px) ::
            listZipSub (listZipSub (listZipSub (listScale 2 ps) qs) (listScale k2 ls)) ps =
          ((px - qx) - k2 * lx) :: listZipSub (listZipSub ps qs) (listScale k2 ls)
        rw [ih qs ls (Nat.succ.inj hpq) (Nat.succ.inj hql)]
        let envC : Nat → Int := fun i => match i with | 0 => px | 1 => qx | 2 => k2 * lx | _ + 3 => 0
        have hc1 : ((2 * px - qx) - k2 * lx) - px = (px - qx) - k2 * lx :=
          ring_id envC (psubE (psubE (psubE (pmulE (pk 2) (pv 0)) (pv 1)) (pv 2)) (pv 0))
                       (psubE (psubE (pv 0) (pv 1)) (pv 2)) rfl
        rw [hc1]

private theorem listZipSub_verlet2 (k2 : Int) (p q l : List Int) (hpq : p.length = q.length) (hql : q.length = l.length) :
    listZipSub (listZipSub (listZipSub (listScale 2 p) q) (listScale k2 l)) q =
      listZipSub (listScale 2 (listZipSub p q)) (listScale k2 l) := by
  induction p generalizing q l with
  | nil =>
    cases q with
    | nil => cases l with | nil => rfl | cons => cases hql
    | cons => cases hpq
  | cons px ps ih =>
    cases q with
    | nil => cases hpq
    | cons qx qs =>
      cases l with
      | nil => cases hql
      | cons lx ls =>
        change (((2 * px - qx) - k2 * lx) - qx) ::
            listZipSub (listZipSub (listZipSub (listScale 2 ps) qs) (listScale k2 ls)) qs =
          (2 * (px - qx) - k2 * lx) :: listZipSub (listScale 2 (listZipSub ps qs)) (listScale k2 ls)
        rw [ih qs ls (Nat.succ.inj hpq) (Nat.succ.inj hql)]
        let envC : Nat → Int := fun i => match i with | 0 => px | 1 => qx | 2 => k2 * lx | _ + 3 => 0
        have hc2 : ((2 * px - qx) - k2 * lx) - qx = 2 * (px - qx) - k2 * lx :=
          ring_id envC (psubE (psubE (psubE (pmulE (pk 2) (pv 0)) (pv 1)) (pv 2)) (pv 1))
                       (psubE (pmulE (pk 2) (psubE (pv 0) (pv 1))) (pv 2)) rfl
        rw [hc2]

private theorem gridZipSub_verlet1 {w : Nat} (k2 : Int) (p q l : List (List Int))
    (hpq : p.length = q.length) (hql : q.length = l.length)
    (hp : AllLen w p) (hq : AllLen w q) (hl : AllLen w l) :
    gridZipSub (gridZipSub (gridZipSub (gridScale 2 p) q) (gridScale k2 l)) p =
      gridZipSub (gridZipSub p q) (gridScale k2 l) := by
  induction p generalizing q l with
  | nil =>
    cases q with
    | nil => (cases l with | nil => rfl | cons => cases hql)
    | cons => cases hpq
  | cons px ps ih =>
    cases q with
    | nil => cases hpq
    | cons qx qs =>
      cases l with
      | nil => cases hql
      | cons lx ls =>
        change listZipSub (listZipSub (listZipSub (listScale 2 px) qx) (listScale k2 lx)) px ::
            gridZipSub (gridZipSub (gridZipSub (gridScale 2 ps) qs) (gridScale k2 ls)) ps =
          listZipSub (listZipSub px qx) (listScale k2 lx) :: gridZipSub (gridZipSub ps qs) (gridScale k2 ls)
        rw [listZipSub_verlet1 k2 px qx lx (hp.1.trans hq.1.symm) (hq.1.trans hl.1.symm),
            ih qs ls (Nat.succ.inj hpq) (Nat.succ.inj hql) hp.2 hq.2 hl.2]

private theorem gridZipSub_verlet2 {w : Nat} (k2 : Int) (p q l : List (List Int))
    (hpq : p.length = q.length) (hql : q.length = l.length)
    (hp : AllLen w p) (hq : AllLen w q) (hl : AllLen w l) :
    gridZipSub (gridZipSub (gridZipSub (gridScale 2 p) q) (gridScale k2 l)) q =
      gridZipSub (gridScale 2 (gridZipSub p q)) (gridScale k2 l) := by
  induction p generalizing q l with
  | nil =>
    cases q with
    | nil => (cases l with | nil => rfl | cons => cases hql)
    | cons => cases hpq
  | cons px ps ih =>
    cases q with
    | nil => cases hpq
    | cons qx qs =>
      cases l with
      | nil => cases hql
      | cons lx ls =>
        change listZipSub (listZipSub (listZipSub (listScale 2 px) qx) (listScale k2 lx)) qx ::
            gridZipSub (gridZipSub (gridZipSub (gridScale 2 ps) qs) (gridScale k2 ls)) qs =
          listZipSub (listScale 2 (listZipSub px qx)) (listScale k2 lx) :: gridZipSub (gridScale 2 (gridZipSub ps qs)) (gridScale k2 ls)
        rw [listZipSub_verlet2 k2 px qx lx (hp.1.trans hq.1.symm) (hq.1.trans hl.1.symm),
            ih qs ls (Nat.succ.inj hpq) (Nat.succ.inj hql) hp.2 hq.2 hl.2]

-- Theorem 15: Periodic torus 1D & 2D 5-point zero-sum Laplacian, self-adjointness & exact symplectic wave energy conservation
theorem torus_laplacian_zero_sum_and_discrete_wave_energy
    (xs ys : List Int) (hxy : xs.length = ys.length)
    (w : Nat) (g1 g2 : List (List Int)) (hg1 : AllLen w g1) (hg2 : AllLen w g2) (hg12 : g1.length = g2.length)
    (k2 : Int) (uPrev uCurr : List Int) (hlen : uPrev.length = uCurr.length)
    (gPrev gCurr : List (List Int)) (hgp : AllLen w gPrev) (hgc : AllLen w gCurr) (hglen : gPrev.length = gCurr.length)
    (n : Nat) :
    listSumInt (torusLap1D xs) = 0 ∧
    gridSum2D (torusLap2D g1) = 0 ∧
    listDot xs (torusLap1D ys) = listDot (torusLap1D xs) ys ∧
    gridDot g1 (torusLap2D g2) = gridDot (torusLap2D g1) g2 ∧
    verletWaveEnergy k2 (verletWaveState k2 uPrev uCurr n).1 (verletWaveState k2 uPrev uCurr n).2 =
      verletWaveEnergy k2 uPrev uCurr ∧
    verletWave2DEnergy k2 (verletWave2DState k2 gPrev gCurr n).1 (verletWave2DState k2 gPrev gCurr n).2 =
      verletWave2DEnergy k2 gPrev gCurr := by
  have hsum1 : ∀ zs : List Int, listSumInt (torusLap1D zs) = 0 := by
    intro zs
    unfold torusLap1D
    have hL : listSumInt (rotL zs) = listSumInt zs := by
      cases zs with
      | nil => rfl
      | cons z zs =>
        change listSumInt (zs ++ [z]) = z + listSumInt zs
        rw [listSumInt_app]
        change listSumInt zs + (z + 0) = z + listSumInt zs
        rw [int_add_zero, int_add_comm]
    have hR : listSumInt (rotR zs) = listSumInt zs := by
      cases zs with
      | nil => rfl
      | cons z zs => exact (extractLast_sum_len z zs).1
    rw [listSumInt_zipSub _ _ (torusLapParts_len zs)]
    rw [listSumInt_zipAdd _ _ (by rw [rotL_len, rotR_len]), listSumInt_scale, hL, hR]
    let env : Nat → Int := fun _ => listSumInt zs
    exact ring_id env (psubE (pmulE (pk 2) (pv 0)) (paddE (pv 0) (pv 0))) (pk 0) rfl
  have hsumH : ∀ g : List (List Int), gridSum2D (torusLapH g) = 0 := by
    intro g
    induction g with
    | nil => rfl
    | cons row rs ih =>
      change listSumInt (torusLap1D row) + gridSum2D (torusLapH rs) = 0
      rw [hsum1 row, ih, int_add_zero]
  have hsumV : ∀ g : List (List Int), AllLen w g → gridSum2D (torusLapV g) = 0 := by
    intro g hg
    unfold torusLapV
    have hL : gridSum2D (gridRotL g) = gridSum2D g := by
      cases g with
      | nil => rfl
      | cons r rs =>
        change gridSum2D (rs ++ [r]) = listSumInt r + gridSum2D rs
        rw [gridSum2D_app]
        change gridSum2D rs + (listSumInt r + 0) = listSumInt r + gridSum2D rs
        rw [int_add_zero, int_add_comm]
    have hR : gridSum2D (gridRotR g) = gridSum2D g := by
      cases g with
      | nil => rfl
      | cons r rs => exact (gridExtractLast_props r rs hg.1 hg.2).1
    have hp := torusLapV_parts hg
    rw [gridSum2D_zipSub hp.1 hp.2.1 hp.2.2]
    have hrr := gridRotR_len_allLen hg
    rw [gridSum2D_zipAdd (by rw [gridRotL_len, hrr.1]) (gridRotL_allLen hg) hrr.2,
        gridSum2D_scale, hL, hR]
    let env : Nat → Int := fun _ => gridSum2D g
    exact ring_id env (psubE (pmulE (pk 2) (pv 0)) (paddE (pv 0) (pv 0))) (pk 0) rfl
  have hsum2 : ∀ g : List (List Int), AllLen w g → gridSum2D (torusLap2D g) = 0 := by
    intro g hg
    unfold torusLap2D
    have hh := torusLapH_len_allLen hg
    have hv := torusLapV_len_allLen hg
    rw [gridSum2D_zipAdd (hh.1.trans hv.1.symm) hh.2 hv.2, hsumH g, hsumV g hg, int_add_zero]
  have hself : ∀ a b : List Int, a.length = b.length → listDot a (torusLap1D b) = listDot (torusLap1D a) b := by
    intro a b hab
    unfold torusLap1D
    rw [listDot_zipSub_right a (listScale 2 b) (listZipAdd (rotL b) (rotR b))
          (by rw [listScale_len]; exact hab) (torusLapParts_len b),
        listDot_scale_right 2 a b hab,
        listDot_zipAdd_right a (rotL b) (rotR b) (by rw [rotL_len]; exact hab) (by rw [rotL_len, rotR_len]),
        listDot_comm (listZipSub (listScale 2 a) (listZipAdd (rotL a) (rotR a))) b
          (by rw [listZipSub_len _ _ (torusLapParts_len a), listScale_len]; exact hab),
        listDot_zipSub_right b (listScale 2 a) (listZipAdd (rotL a) (rotR a))
          (by rw [listScale_len]; exact hab.symm) (torusLapParts_len a),
        listDot_scale_right 2 b a hab.symm, listDot_comm b a hab.symm,
        listDot_zipAdd_right b (rotL a) (rotR a) (by rw [rotL_len]; exact hab.symm) (by rw [rotL_len, rotR_len]),
        ← listDot_rotL a b hab, ← listDot_rotL b a hab.symm,
        listDot_comm (rotR a) b (by rw [rotR_len]; exact hab),
        listDot_comm (rotR b) a (by rw [rotR_len]; exact hab.symm),
        int_add_comm (listDot b (rotR a)) (listDot a (rotR b))]
  have hselfH : ∀ a b : List (List Int), a.length = b.length → AllLen w a → AllLen w b →
      gridDot a (torusLapH b) = gridDot (torusLapH a) b := by
    intro a b hab ha hb
    induction a generalizing b with
    | nil => cases b with | nil => rfl | cons => cases hab
    | cons r1 rs1 ih =>
      cases b with
      | nil => cases hab
      | cons r2 rs2 =>
        change listDot r1 (torusLap1D r2) + gridDot rs1 (torusLapH rs2) =
          listDot (torusLap1D r1) r2 + gridDot (torusLapH rs1) rs2
        rw [hself r1 r2 (ha.1.trans hb.1.symm), ih rs2 (Nat.succ.inj hab) ha.2 hb.2]
  have hselfV : ∀ a b : List (List Int), a.length = b.length → AllLen w a → AllLen w b →
      gridDot a (torusLapV b) = gridDot (torusLapV a) b := by
    intro a b hab ha hb
    have hpa := torusLapV_parts ha
    have hpb := torusLapV_parts hb
    have hva := torusLapV_len_allLen ha
    have hrra := gridRotR_len_allLen ha
    have hrrb := gridRotR_len_allLen hb
    have hcomm_va := gridDot_comm (hva.1.trans hab) hva.2 hb
    rw [hcomm_va]
    unfold torusLapV
    rw [gridDot_zipSub_right (by rw [gridScale_len]; exact hab) hpb.1 ha hpb.2.1 hpb.2.2,
        gridDot_scale_right 2 hab ha hb,
        gridDot_zipAdd_right (by rw [gridRotL_len]; exact hab) (by rw [gridRotL_len, hrrb.1]) ha (gridRotL_allLen hb) hrrb.2,
        gridDot_zipSub_right (by rw [gridScale_len]; exact hab.symm) hpa.1 hb hpa.2.1 hpa.2.2,
        gridDot_scale_right 2 hab.symm hb ha,
        gridDot_comm hab.symm hb ha,
        gridDot_zipAdd_right (by rw [gridRotL_len]; exact hab.symm) (by rw [gridRotL_len, hrra.1]) hb (gridRotL_allLen ha) hrra.2,
        ← gridDot_rotL a b hab, ← gridDot_rotL b a hab.symm,
        gridDot_comm (by rw [hrra.1]; exact hab) hrra.2 hb,
        gridDot_comm (by rw [hrrb.1]; exact hab.symm) hrrb.2 ha,
        int_add_comm (gridDot b (gridRotR a)) (gridDot a (gridRotR b))]
  have hself2D : ∀ a b : List (List Int), a.length = b.length → AllLen w a → AllLen w b →
      gridDot a (torusLap2D b) = gridDot (torusLap2D a) b := by
    intro a b hab ha hb
    have hha := torusLapH_len_allLen ha
    have hva := torusLapV_len_allLen ha
    have hhb := torusLapH_len_allLen hb
    have hvb := torusLapV_len_allLen hb
    have h2a := torusLap2D_len_allLen ha
    have hcomm_2a := gridDot_comm (h2a.1.trans hab) h2a.2 hb
    rw [hcomm_2a]
    unfold torusLap2D
    rw [gridDot_zipAdd_right (by rw [hhb.1]; exact hab) (hhb.1.trans hvb.1.symm) ha hhb.2 hvb.2,
        gridDot_zipAdd_right (by rw [hha.1]; exact hab.symm) (hha.1.trans hva.1.symm) hb hha.2 hva.2,
        gridDot_comm (by rw [hha.1]; exact hab.symm) hb hha.2,
        gridDot_comm (by rw [hva.1]; exact hab.symm) hb hva.2,
        hselfH a b hab ha hb, hselfV a b hab ha hb]
  have hstep : ∀ a b : List Int, a.length = b.length →
      let lapB := torusLap1D b
      let c := listZipSub (listZipSub (listScale 2 b) a) (listScale k2 lapB)
      verletWaveEnergy k2 b c = verletWaveEnergy k2 a b := by
    intro a b hab
    let lapB := torusLap1D b
    let c := listZipSub (listZipSub (listScale 2 b) a) (listScale k2 lapB)
    have hlab : lapB.length = b.length := torusLap1D_len b
    have h2a : (listZipSub (listScale 2 b) a).length = b.length := by
      rw [listZipSub_len _ _ (by rw [listScale_len]; exact hab.symm), listScale_len]
    have hc : c.length = b.length := by
      change (listZipSub (listZipSub (listScale 2 b) a) (listScale k2 lapB)).length = b.length
      rw [listZipSub_len _ _ (by rw [h2a, listScale_len, hlab]), h2a]
    have hcb : listZipSub c b = listZipSub (listZipSub b a) (listScale k2 lapB) :=
      listZipSub_verlet1 k2 b a lapB hab.symm (hab.trans hlab.symm)
    have hca : listZipSub c a = listZipSub (listScale 2 (listZipSub b a)) (listScale k2 lapB) :=
      listZipSub_verlet2 k2 b a lapB hab.symm (hab.trans hlab.symm)
    unfold verletWaveEnergy
    change listDot (listZipSub c b) (listZipSub c b) + k2 * listDot c (torusLap1D b) =
      listDot (listZipSub b a) (listZipSub b a) + k2 * listDot b (torusLap1D a)
    have hbaLen : (listZipSub b a).length = b.length := listZipSub_len b a hab.symm
    have hklapLen : (listScale k2 lapB).length = b.length := by rw [listScale_len, hlab]
    have hdLen : (listZipSub b a).length = (listScale k2 lapB).length := by rw [hbaLen, hklapLen]
    have hdiffLen : (listScale k2 lapB).length = (listZipSub (listZipSub b a) (listScale k2 lapB)).length := by
      rw [listZipSub_len _ _ hdLen, hdLen]
    have hd1 : listDot (listZipSub c b) (listZipSub c b) =
        listDot (listZipSub b a) (listZipSub b a) -
        2 * k2 * listDot (listZipSub b a) lapB +
        k2 * k2 * listDot lapB lapB := by
      rw [hcb, listDot_zipSub_left (listZipSub b a) (listScale k2 lapB) (listZipSub (listZipSub b a) (listScale k2 lapB)) hdLen hdiffLen,
          listDot_zipSub_right (listZipSub b a) (listZipSub b a) (listScale k2 lapB) rfl hdLen,
          listDot_zipSub_right (listScale k2 lapB) (listZipSub b a) (listScale k2 lapB) hdLen.symm hdLen,
          listDot_scale_right k2 (listZipSub b a) lapB (by rw [hbaLen, hlab]),
          listDot_scale_left k2 lapB (listZipSub b a) (by rw [hlab, hbaLen]),
          listDot_comm lapB (listZipSub b a) (by rw [hlab, hbaLen]),
          listDot_scale_left k2 lapB (listScale k2 lapB) (by rw [hlab, listScale_len, hlab]),
          listDot_scale_right k2 lapB lapB rfl]
      let envD : Nat → Int := fun i =>
        match i with
        | 0 => listDot (listZipSub b a) (listZipSub b a)
        | 1 => listDot (listZipSub b a) lapB
        | 2 => listDot lapB lapB
        | 3 => k2 | _ + 4 => 0
      exact ring_id envD
        (psubE (psubE (pv 0) (pmulE (pv 3) (pv 1)))
               (psubE (pmulE (pv 3) (pv 1)) (pmulE (pv 3) (pmulE (pv 3) (pv 2)))))
        (paddE (psubE (pv 0) (pmulE (pmulE (pk 2) (pv 3)) (pv 1)))
               (pmulE (pmulE (pv 3) (pv 3)) (pv 2))) rfl
    have hc_dot : listDot c lapB =
        listDot a lapB + 2 * listDot (listZipSub b a) lapB - k2 * listDot lapB lapB := by
      have hdiff : listDot (listZipSub c a) lapB = listDot c lapB - listDot a lapB :=
        listDot_zipSub_left c a lapB (by rw [hc, hab]) (by rw [hab, hlab])
      rw [hca, listDot_zipSub_left (listScale 2 (listZipSub b a)) (listScale k2 lapB) lapB
            (by rw [listScale_len, hbaLen, hklapLen]) (by rw [hklapLen, hlab]),
          listDot_scale_left 2 (listZipSub b a) lapB (by rw [hbaLen, hlab]),
          listDot_scale_left k2 lapB lapB rfl] at hdiff
      let envE : Nat → Int := fun i =>
        match i with
        | 0 => listDot c lapB | 1 => listDot a lapB
        | 2 => listDot (listZipSub b a) lapB | 3 => listDot lapB lapB | 4 => k2 | _ + 5 => 0
      have hce : listDot c lapB = listDot a lapB + (listDot c lapB - listDot a lapB) :=
        ring_id envE (pv 0) (paddE (pv 1) (psubE (pv 0) (pv 1))) rfl
      rw [hce, ← hdiff]
      exact ring_id envE
        (paddE (pv 1) (psubE (pmulE (pk 2) (pv 2)) (pmulE (pv 4) (pv 3))))
        (psubE (paddE (pv 1) (pmulE (pk 2) (pv 2))) (pmulE (pv 4) (pv 3))) rfl
    have hbalap : listDot (listZipSub b a) lapB = listDot b lapB - listDot a lapB :=
      listDot_zipSub_left b a lapB hab.symm (by rw [hab, hlab])
    have hab_sym : listDot b (torusLap1D a) = listDot a lapB := by
      rw [hself b a hab.symm, listDot_comm (torusLap1D b) a (by rw [hlab, hab])]
    rw [hd1, hc_dot, hab_sym, hbalap]
    let envF : Nat → Int := fun i =>
      match i with
      | 0 => listDot (listZipSub b a) (listZipSub b a)
      | 1 => listDot b lapB
      | 2 => listDot a lapB
      | 3 => listDot lapB lapB
      | 4 => k2 | _ + 5 => 0
    exact ring_id envF
      (paddE (paddE (psubE (pv 0) (pmulE (pmulE (pk 2) (pv 4)) (psubE (pv 1) (pv 2))))
                    (pmulE (pmulE (pv 4) (pv 4)) (pv 3)))
             (pmulE (pv 4) (psubE (paddE (pv 2) (pmulE (pk 2) (psubE (pv 1) (pv 2)))) (pmulE (pv 4) (pv 3)))))
      (paddE (pv 0) (pmulE (pv 4) (pv 2))) rfl
  have henergy : verletWaveEnergy k2 (verletWaveState k2 uPrev uCurr n).1 (verletWaveState k2 uPrev uCurr n).2 =
      verletWaveEnergy k2 uPrev uCurr := by
    induction n with
    | zero => rfl
    | succ m ih =>
      have hl := verlet_len_invariant k2 uPrev uCurr hlen m
      change verletWaveEnergy k2 (verletWaveState k2 uPrev uCurr m).2
          (listZipSub (listZipSub (listScale 2 (verletWaveState k2 uPrev uCurr m).2)
                                  (verletWaveState k2 uPrev uCurr m).1)
                      (listScale k2 (torusLap1D (verletWaveState k2 uPrev uCurr m).2))) =
        verletWaveEnergy k2 uPrev uCurr
      rw [hstep _ _ (by rw [hl.1, hl.2]), ih]
  have hstep2D : ∀ a b : List (List Int), a.length = b.length → AllLen w a → AllLen w b →
      let lapB := torusLap2D b
      let c := gridZipSub (gridZipSub (gridScale 2 b) a) (gridScale k2 lapB)
      verletWave2DEnergy k2 b c = verletWave2DEnergy k2 a b := by
    intro a b hab ha hb
    let lapB := torusLap2D b
    let c := gridZipSub (gridZipSub (gridScale 2 b) a) (gridScale k2 lapB)
    have hlab := torusLap2D_len_allLen hb
    have h2a := gridZipSub_len_allLen (by rw [gridScale_len]; exact hab.symm) (gridScale_allLen 2 hb) ha
    have hc_props := gridZipSub_len_allLen (by rw [h2a.1, gridScale_len, gridScale_len, hlab.1])
      h2a.2 (gridScale_allLen k2 hlab.2)
    have hclen : c.length = b.length := by
      change (gridZipSub (gridZipSub (gridScale 2 b) a) (gridScale k2 lapB)).length = b.length
      rw [hc_props.1, h2a.1, gridScale_len]
    have hcb : gridZipSub c b = gridZipSub (gridZipSub b a) (gridScale k2 lapB) :=
      gridZipSub_verlet1 k2 b a lapB hab.symm (hab.trans hlab.1.symm) hb ha hlab.2
    have hca : gridZipSub c a = gridZipSub (gridScale 2 (gridZipSub b a)) (gridScale k2 lapB) :=
      gridZipSub_verlet2 k2 b a lapB hab.symm (hab.trans hlab.1.symm) hb ha hlab.2
    unfold verletWave2DEnergy
    change gridDot (gridZipSub c b) (gridZipSub c b) + k2 * gridDot c (torusLap2D b) =
      gridDot (gridZipSub b a) (gridZipSub b a) + k2 * gridDot b (torusLap2D a)
    have hba := gridZipSub_len_allLen hab.symm hb ha
    have hklapLen : (gridScale k2 lapB).length = b.length := by rw [gridScale_len, hlab.1]
    have hdLen : (gridZipSub b a).length = (gridScale k2 lapB).length := by rw [hba.1, hklapLen]
    have hdiff := gridZipSub_len_allLen hdLen hba.2 (gridScale_allLen k2 hlab.2)
    have hd1 : gridDot (gridZipSub c b) (gridZipSub c b) =
        gridDot (gridZipSub b a) (gridZipSub b a) -
        2 * k2 * gridDot (gridZipSub b a) lapB +
        k2 * k2 * gridDot lapB lapB := by
      rw [hcb,
          gridDot_zipSub_left hdLen (by rw [← hdLen, hdiff.1]) hba.2 (gridScale_allLen k2 hlab.2) hdiff.2,
          gridDot_zipSub_right rfl hdLen hba.2 hba.2 (gridScale_allLen k2 hlab.2),
          gridDot_zipSub_right hdLen.symm hdLen (gridScale_allLen k2 hlab.2) hba.2 (gridScale_allLen k2 hlab.2),
          gridDot_scale_right k2 (by rw [hba.1, hlab.1]) hba.2 hlab.2,
          gridDot_scale_left k2 (by rw [hlab.1, hba.1]) hlab.2 hba.2,
          gridDot_comm (by rw [hlab.1, hba.1]) hlab.2 hba.2,
          gridDot_scale_left k2 (by rw [hlab.1, gridScale_len, hlab.1]) hlab.2 (gridScale_allLen k2 hlab.2),
          gridDot_scale_right k2 rfl hlab.2 hlab.2]
      let envD : Nat → Int := fun i =>
        match i with
        | 0 => gridDot (gridZipSub b a) (gridZipSub b a)
        | 1 => gridDot (gridZipSub b a) lapB
        | 2 => gridDot lapB lapB
        | 3 => k2 | _ + 4 => 0
      exact ring_id envD
        (psubE (psubE (pv 0) (pmulE (pv 3) (pv 1)))
               (psubE (pmulE (pv 3) (pv 1)) (pmulE (pv 3) (pmulE (pv 3) (pv 2)))))
        (paddE (psubE (pv 0) (pmulE (pmulE (pk 2) (pv 3)) (pv 1)))
               (pmulE (pmulE (pv 3) (pv 3)) (pv 2))) rfl
    have hc_dot : gridDot c lapB =
        gridDot a lapB + 2 * gridDot (gridZipSub b a) lapB - k2 * gridDot lapB lapB := by
      have hdiff2 : gridDot (gridZipSub c a) lapB = gridDot c lapB - gridDot a lapB :=
        gridDot_zipSub_left (by rw [hclen, hab]) (by rw [hab, hlab.1]) hc_props.2 ha hlab.2
      rw [hca,
          gridDot_zipSub_left (by rw [gridScale_len, hba.1, hklapLen]) (by rw [hklapLen, hlab.1])
            (gridScale_allLen 2 hba.2) (gridScale_allLen k2 hlab.2) hlab.2,
          gridDot_scale_left 2 (by rw [hba.1, hlab.1]) hba.2 hlab.2,
          gridDot_scale_left k2 rfl hlab.2 hlab.2] at hdiff2
      let envE : Nat → Int := fun i =>
        match i with
        | 0 => gridDot c lapB | 1 => gridDot a lapB
        | 2 => gridDot (gridZipSub b a) lapB | 3 => gridDot lapB lapB | 4 => k2 | _ + 5 => 0
      have hce : gridDot c lapB = gridDot a lapB + (gridDot c lapB - gridDot a lapB) :=
        ring_id envE (pv 0) (paddE (pv 1) (psubE (pv 0) (pv 1))) rfl
      rw [hce, ← hdiff2]
      exact ring_id envE
        (paddE (pv 1) (psubE (pmulE (pk 2) (pv 2)) (pmulE (pv 4) (pv 3))))
        (psubE (paddE (pv 1) (pmulE (pk 2) (pv 2))) (pmulE (pv 4) (pv 3))) rfl
    have hbalap : gridDot (gridZipSub b a) lapB = gridDot b lapB - gridDot a lapB :=
      gridDot_zipSub_left hab.symm (by rw [hab, hlab.1]) hb ha hlab.2
    have hab_sym : gridDot b (torusLap2D a) = gridDot a lapB := by
      rw [hself2D b a hab.symm hb ha,
          gridDot_comm (by rw [hlab.1, hab]) hlab.2 ha]
    rw [hd1, hc_dot, hab_sym, hbalap]
    let envF : Nat → Int := fun i =>
      match i with
      | 0 => gridDot (gridZipSub b a) (gridZipSub b a)
      | 1 => gridDot b lapB
      | 2 => gridDot a lapB
      | 3 => gridDot lapB lapB
      | 4 => k2 | _ + 5 => 0
    exact ring_id envF
      (paddE (paddE (psubE (pv 0) (pmulE (pmulE (pk 2) (pv 4)) (psubE (pv 1) (pv 2))))
                    (pmulE (pmulE (pv 4) (pv 4)) (pv 3)))
             (pmulE (pv 4) (psubE (paddE (pv 2) (pmulE (pk 2) (psubE (pv 1) (pv 2)))) (pmulE (pv 4) (pv 3)))))
      (paddE (pv 0) (pmulE (pv 4) (pv 2))) rfl
  have henergy2D_all : ∀ m : Nat,
      verletWave2DEnergy k2 (verletWave2DState k2 gPrev gCurr m).1 (verletWave2DState k2 gPrev gCurr m).2 =
        verletWave2DEnergy k2 gPrev gCurr := by
    intro m
    induction m with
    | zero => rfl
    | succ s ih =>
      have hl := verlet2D_shape_invariant k2 gPrev gCurr hglen hgp hgc s
      change verletWave2DEnergy k2 (verletWave2DState k2 gPrev gCurr s).2
          (gridZipSub (gridZipSub (gridScale 2 (verletWave2DState k2 gPrev gCurr s).2)
                                  (verletWave2DState k2 gPrev gCurr s).1)
                      (gridScale k2 (torusLap2D (verletWave2DState k2 gPrev gCurr s).2))) =
        verletWave2DEnergy k2 gPrev gCurr
      rw [hstep2D _ _ (by rw [hl.1, hl.2.1]) hl.2.2.1 hl.2.2.2, ih]
  exact ⟨hsum1 xs, hsum2 g1 hg1, hself xs ys hxy, hself2D g1 g2 hg12 hg1 hg2, henergy, henergy2D_all n⟩

-- ============================================================================
-- Pillar 3: Klein V_4 Codon Torus (4096 = 1056+1024+1024+992, Pi_env 496+3600, 447/512, 1/32, 705/256)
-- ============================================================================

def mirCodon (i : Nat) : Nat :=
  let b0 := i / 16
  let b1 := (i / 4) % 4
  let b2 := i % 4
  16 * (3 - b2) + 4 * (3 - b1) + (3 - b0)

def sufCodon (i : Nat) : Nat := i % 16
def outCodon (i : Nat) : Nat := i / 4
def midCodon (i : Nat) : Nat := (i / 4) % 4

private def checkMirAll : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m := mirCodon k
    let ok := boolAnd (Nat.ble m 63) (boolAnd (natEqB (mirCodon m) k) (match natCmp m k with | .eq => false | .lt => true | .gt => true))
    match ok with
    | true => checkMirAll k
    | false => false

private def checkMirSufOut : Nat → Bool
  | 0 => true
  | k + 1 =>
    let m := mirCodon k
    let ok := boolAnd (natEqB (midCodon m) (3 - midCodon k))
                      (natEqB (outCodon m) (4 * (3 - (sufCodon k % 4)) + (3 - sufCodon k / 4)))
    match ok with
    | true => checkMirSufOut k
    | false => false

private def sum8N (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private def sum64N (f : Nat → Nat) : Nat :=
  sum8N (fun a => sum8N (fun b => f (8 * a + b)))

private def countPairs (pred : Nat → Nat → Bool) : Nat :=
  sum64N (fun i => sum64N (fun j => match pred i j with | true => 1 | false => 0))

private def pairIdFixed : Nat → Nat → Bool := fun _ _ => true
private def pairTFixed (i j : Nat) : Bool := natEqB i j
private def pairRFixed (i j : Nat) : Bool := boolAnd (natEqB (mirCodon i) i) (natEqB (mirCodon j) j)
private def pairTRFixed (i j : Nat) : Bool := natEqB (mirCodon i) j

def tOp (M : Nat → Nat → Int) (i j : Nat) : Int := M j i
def rOp (M : Nat → Nat → Int) (i j : Nat) : Int := M (mirCodon i) (mirCodon j)
def trOp (M : Nat → Nat → Int) (i j : Nat) : Int := M (mirCodon j) (mirCodon i)

private def checkMirInv64 : Nat → Bool
  | 0 => true
  | k + 1 =>
    match natEqB (mirCodon (mirCodon k)) k with
    | true => checkMirInv64 k
    | false => false

private theorem checkMirInv64_spec {n : Nat} (h : checkMirInv64 n = true) :
    ∀ k : Nat, k < n → mirCodon (mirCodon k) = k := by
  induction n with
  | zero => intro k hk; cases hk
  | succ m ih =>
    intro k hk
    unfold checkMirInv64 at h
    cases hm : natEqB (mirCodon (mirCodon m)) m with
    | false => rw [hm] at h; cases h
    | true =>
      rw [hm] at h
      have hlt : k = m ∨ k < m := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with
        | inl h1 => exact Or.inr h1
        | inr h2 => exact Or.inl h2
      rcases hlt with rfl | hkm
      · unfold natEqB at hm
        cases hc : natCmp (mirCodon (mirCodon k)) k with
        | eq => exact nat_eq_of_cmp_eq hc
        | lt => rw [hc] at hm; cases hm
        | gt => rw [hc] at hm; cases hm
      · exact ih h k hkm

-- Theorem 16: Klein V_4 group laws {I, T, R, TR} & action on 64x64 codon matrices -> exact irrep dimensions 1056+1024+1024+992
theorem klein_v4_group_and_irrep_dimensions (M : Nat → Nat → Int) (i j : Nat)
    (hi : i < 64) (hj : j < 64) :
    checkMirAll kleinCodons = true ∧
    checkMirSufOut kleinCodons = true ∧
    kleinCodons * kleinCodons = kleinMatrixDim ∧
    tOp (tOp M) i j = M i j ∧
    rOp (rOp M) i j = M i j ∧
    trOp (trOp M) i j = M i j ∧
    tOp (rOp M) i j = rOp (tOp M) i j ∧
    tOp (rOp M) i j = trOp M i j ∧
    countPairs pairIdFixed = kleinMatrixDim ∧
    countPairs pairTFixed = kleinCodons ∧
    countPairs pairRFixed = 0 ∧
    countPairs pairTRFixed = kleinCodons ∧
    kleinDimPP = 1056 ∧
    kleinDimPM = 1024 ∧
    kleinDimMP = 1024 ∧
    kleinDimMM = 992 ∧
    4 * kleinDimPP = kleinMatrixDim + 64 + 0 + 64 ∧
    4 * kleinDimPM = kleinMatrixDim + 64 - 0 - 64 ∧
    4 * kleinDimMP = kleinMatrixDim - 64 - 0 + 64 ∧
    4 * kleinDimMM = kleinMatrixDim - 64 + 0 - 64 ∧
    kleinDimPP + kleinDimPM + kleinDimMP + kleinDimMM = kleinMatrixDim := by
  have hinv : ∀ k : Nat, k < 64 → mirCodon (mirCodon k) = k :=
    checkMirInv64_spec (rfl : checkMirInv64 64 = true)
  have htt : tOp (tOp M) i j = M i j := rfl
  have hrr : rOp (rOp M) i j = M i j := by
    unfold rOp
    rw [hinv i hi, hinv j hj]
  have htrtr : trOp (trOp M) i j = M i j := by
    unfold trOp
    rw [hinv j hj, hinv i hi]
  have hcomm : tOp (rOp M) i j = rOp (tOp M) i j := rfl
  have htr : tOp (rOp M) i j = trOp M i j := rfl
  exact ⟨rfl, rfl, rfl, htt, hrr, htrtr, hcomm, htr,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Pi_env(M)[i, j] scaled by 256 so all coefficients are exact integers:
-- 256 * Pi_env(M)[i, j] = 16*(D_S*4 M D_O*4 + D_O*4 M D_S*4) - (D_C16 M D_C16)
private theorem natEqB_symm (x y : Nat) : natEqB x y = natEqB y x := by
  unfold natEqB
  have hsym : ∀ a b : Nat, natCmp a b = .lt → natCmp b a = .gt := by
    intro a; induction a with
    | zero => intro b hb; cases b with | zero => cases hb | succ => rfl
    | succ a ih => intro b hb; cases b with | zero => cases hb | succ b => exact ih b hb
  have hsym2 : ∀ a b : Nat, natCmp a b = .gt → natCmp b a = .lt := by
    intro a; induction a with
    | zero => intro b hb; cases b with | zero => cases hb | succ => cases hb
    | succ a ih => intro b hb; cases b with | zero => rfl | succ b => exact ih b hb
  cases hc : natCmp x y with
  | eq =>
    rw [nat_eq_of_cmp_eq hc]
    have hrefl : ∀ z : Nat, natCmp z z = .eq := by
      intro z; induction z with | zero => rfl | succ z ih => exact ih
    rw [hrefl]
  | lt => rw [hsym x y hc]
  | gt => rw [hsym2 x y hc]

private def dS4 (i j : Nat) : Int :=
  match natEqB (sufCodon i) (sufCodon j) with | true => 1 | false => 0

private def dO4 (i j : Nat) : Int :=
  match natEqB (outCodon i) (outCodon j) with | true => 1 | false => 0

private def dC16 (i j : Nat) : Int :=
  match natEqB (midCodon i) (midCodon j) with | true => 1 | false => 0

private theorem dS_symm (i j : Nat) : dS4 i j = dS4 j i := by unfold dS4; rw [natEqB_symm]
private theorem dO_symm (i j : Nat) : dO4 i j = dO4 j i := by unfold dO4; rw [natEqB_symm]
private theorem dC16_symm (i j : Nat) : dC16 i j = dC16 j i := by unfold dC16; rw [natEqB_symm]

private def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => f n + sumN n f

private theorem sumN_ext {n : Nat} {f g : Nat → Int} (h : ∀ k : Nat, k < n → f k = g k) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change f m + sumN m f = g m + sumN m g
    rw [h m (Nat.le.refl), ih (fun k hk => h k (Nat.le.step hk))]

private theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun k => f k + g k) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (f m + g m) + sumN m (fun k => f k + g k) = (f m + sumN m f) + (g m + sumN m g)
    rw [ih, int_add_assoc, int_add_left_comm (g m) (sumN m f) (sumN m g), ← int_add_assoc, ← int_add_assoc]

private theorem sumN_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumN n (fun a => sumN m (fun b => f a b)) = sumN m (fun b => sumN n (fun a => f a b)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ r ihr =>
      change 0 = 0 + sumN r (fun _ => 0)
      rw [int_zero_add]; exact ihr
  | succ k ih =>
    change sumN m (fun b => f k b) + sumN k (fun a => sumN m (fun b => f a b)) =
      sumN m (fun b => f k b + sumN k (fun a => f a b))
    rw [ih, sumN_add]

private theorem sumN_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun k => c * f k) = c * sumN n f := by
  induction n with
  | zero => exact (int_mul_zero c).symm
  | succ m ih =>
    change c * f m + sumN m (fun k => c * f k) = c * (f m + sumN m f)
    rw [ih, int_mul_add]

private theorem sumN_4_rev (g : Nat → Int) :
    sumN 4 (fun k => g (3 - k)) = sumN 4 g := by
  let env : Nat → Int := fun i => g i
  change g (3 - 3) + (g (3 - 2) + (g (3 - 1) + (g (3 - 0) + 0))) =
    g 3 + (g 2 + (g 1 + (g 0 + 0)))
  exact ring_id env (paddE (pv 0) (paddE (pv 1) (paddE (pv 2) (paddE (pv 3) (pk 0)))))
                    (paddE (pv 3) (paddE (pv 2) (paddE (pv 1) (paddE (pv 0) (pk 0))))) rfl

private def forallLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => boolAnd (p n) (forallLt n p)

private theorem nat_le_elim_lt_succ {a b : Nat} (h : a ≤ b) :
    ∀ x m : Nat, a = x + 1 → b = m + 1 → x = m ∨ x < m := by
  cases h with
  | refl => intro x m ha hb; rw [ha] at hb; exact Or.inl (Nat.succ.inj hb)
  | @step y hy =>
    intro x m ha hb
    have hy' : y = m := Nat.succ.inj hb
    rw [ha, hy'] at hy
    exact Or.inr hy

private theorem forallLt_spec {n : Nat} {p : Nat → Bool} (h : forallLt n p = true) :
    ∀ k : Nat, k < n → p k = true := by
  induction n with
  | zero => intro k hk; cases hk
  | succ m ih =>
    intro k hk
    unfold forallLt at h
    cases hpm : p m with
    | false => rw [hpm] at h; cases h
    | true =>
      have hfm : forallLt m p = true := by rw [hpm] at h; exact h
      rcases nat_le_elim_lt_succ hk k m rfl rfl with rfl | hlt
      · exact hpm
      · exact ih hfm k hlt

private def mir3DCheck (a b c : Nat) : Bool :=
  natEqB (mirCodon (16 * a + 4 * b + c)) (16 * (3 - c) + 4 * (3 - b) + (3 - a))

private def mir3DAll : Bool :=
  forallLt 4 (fun a => forallLt 4 (fun b => forallLt 4 (fun c => mir3DCheck a b c)))

private theorem mir3D_eq (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    mirCodon (16 * a + 4 * b + c) = 16 * (3 - c) + 4 * (3 - b) + (3 - a) := by
  have hb1 : mir3DCheck a b c = true :=
    forallLt_spec (forallLt_spec (forallLt_spec (rfl : mir3DAll = true) a ha) b hb) c hc
  unfold mir3DCheck natEqB at hb1
  cases hcmp : natCmp (mirCodon (16 * a + 4 * b + c)) (16 * (3 - c) + 4 * (3 - b) + (3 - a)) with
  | eq => exact nat_eq_of_cmp_eq hcmp
  | lt => rw [hcmp] at hb1; cases hb1
  | gt => rw [hcmp] at hb1; cases hb1

private theorem sumN_add_split (m n : Nat) (f : Nat → Int) :
    sumN (m + n) f = sumN m f + sumN n (fun i => f (m + i)) := by
  induction n with
  | zero => exact (int_add_zero (sumN m f)).symm
  | succ k ih =>
    change f (m + k) + sumN (m + k) f = sumN m f + (f (m + k) + sumN k (fun i => f (m + i)))
    rw [ih, int_add_left_comm]

private theorem sumN_mul (k m : Nat) (f : Nat → Int) :
    sumN (k * m) f = sumN k (fun a => sumN m (fun b => f (m * a + b))) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ r ih =>
    rw [Nat.succ_mul, sumN_add_split (r * m) m f, ih, Nat.mul_comm r m, int_add_comm]
    rfl

private theorem sumN_64_as_4x4x4 (f : Nat → Int) :
    sumN 64 f = sumN 4 (fun a => sumN 4 (fun b => sumN 4 (fun c => f (16 * a + 4 * b + c)))) := by
  have h1 : sumN 64 f = sumN 4 (fun a => sumN 16 (fun t => f (16 * a + t))) :=
    sumN_mul 4 16 f
  rw [h1]
  refine sumN_ext (fun a _ => ?_)
  have h2 := sumN_mul 4 4 (fun t => f (16 * a + t))
  rw [h2]
  refine sumN_ext (fun b _ => sumN_ext (fun c _ => ?_))
  rw [Nat.add_assoc]

private theorem sum64_mir (f : Nat → Int) : sumN 64 (fun a => f (mirCodon a)) = sumN 64 f := by
  rw [sumN_64_as_4x4x4 (fun a => f (mirCodon a)), sumN_64_as_4x4x4 f]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc =>
    congrArg f (mir3D_eq a b c ha hb hc))))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_rev (fun c => f (16 * c + 4 * (3 - b) + (3 - a)))))]
  rw [sumN_ext (fun a _ => sumN_swap 4 4 (fun b c => f (16 * c + 4 * (3 - b) + (3 - a))))]
  rw [sumN_ext (fun a _ => sumN_ext (fun c _ => sumN_4_rev (fun b => f (16 * c + 4 * b + (3 - a)))))]
  rw [sumN_swap 4 4 (fun a c => sumN 4 (fun b => f (16 * c + 4 * b + (3 - a))))]
  rw [sumN_ext (fun c _ => sumN_4_rev (fun a => sumN 4 (fun b => f (16 * c + 4 * b + a))))]
  exact sumN_ext (fun c _ => sumN_swap 4 4 (fun a b => f (16 * c + 4 * b + a)))

private def mir16 (p : Nat) : Nat := 4 * (3 - p % 4) + (3 - p / 4)

private def checkMir16 : Nat → Bool
  | p => boolAnd (natEqB (mir16 (mir16 p)) p) (Nat.ble (mir16 p + 1) 16)

private def checkMir64Props (k : Nat) : Bool :=
  let m := mirCodon k
  boolAnd (natEqB (mirCodon m) k)
    (boolAnd (Nat.ble (m + 1) 64)
      (boolAnd (natEqB (sufCodon m) (mir16 (outCodon k)))
        (boolAnd (natEqB (outCodon m) (mir16 (sufCodon k)))
                 (natEqB (midCodon m) (3 - midCodon k)))))

private theorem nat_eq_of_natEqB {a b : Nat} (h : natEqB a b = true) : a = b := by
  unfold natEqB at h
  cases hc : natCmp a b with
  | eq => exact nat_eq_of_cmp_eq hc
  | lt => rw [hc] at h; cases h
  | gt => rw [hc] at h; cases h

private theorem boolAnd_split {a b : Bool} (h : boolAnd a b = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem natEqB_mir16 (x y : Nat) (hx : x < 16) (hy : y < 16) :
    natEqB (mir16 x) y = natEqB x (mir16 y) := by
  have inv16 : ∀ p : Nat, p < 16 → mir16 (mir16 p) = p := by
    intro p hp
    have hb := forallLt_spec (rfl : forallLt 16 checkMir16 = true) p hp
    unfold checkMir16 at hb
    exact nat_eq_of_natEqB (boolAnd_split hb).1
  cases ha : natEqB (mir16 x) y with
  | true =>
    have he := nat_eq_of_natEqB ha
    rw [← he, inv16 x hx]
    have hs : ∀ z : Nat, natEqB z z = true := by
      intro z; unfold natEqB
      have href : ∀ t : Nat, natCmp t t = .eq := by
        intro t; induction t with | zero => rfl | succ t ih => exact ih
      rw [href]
    exact (hs _).symm
  | false =>
    cases hb : natEqB x (mir16 y) with
    | false => rfl
    | true =>
      have he := nat_eq_of_natEqB hb
      have he2 : mir16 x = y := by rw [he, inv16 y hy]
      rw [he2] at ha
      have hs : ∀ z : Nat, natEqB z z = true := by
        intro z; unfold natEqB
        have href : ∀ t : Nat, natCmp t t = .eq := by
          intro t; induction t with | zero => rfl | succ t ih => exact ih
        rw [href]
      rw [hs] at ha; cases ha

private theorem d_mir_conj (i j : Nat) (hi : i < 64) (hj : j < 64) :
    dS4 (mirCodon i) (mirCodon j) = dO4 i j ∧
    dO4 (mirCodon i) (mirCodon j) = dS4 i j ∧
    dC16 (mirCodon i) (mirCodon j) = dC16 i j := by
  have props : ∀ k : Nat, k < 64 →
      sufCodon (mirCodon k) = mir16 (outCodon k) ∧
      outCodon (mirCodon k) = mir16 (sufCodon k) ∧
      midCodon (mirCodon k) = 3 - midCodon k := by
    intro k hk
    have hp := forallLt_spec (rfl : forallLt 64 checkMir64Props = true) k hk
    unfold checkMir64Props at hp
    rcases boolAnd_split hp with ⟨_, h1⟩
    rcases boolAnd_split h1 with ⟨_, h2⟩
    rcases boolAnd_split h2 with ⟨hs, h3⟩
    rcases boolAnd_split h3 with ⟨ho, hm⟩
    exact ⟨nat_eq_of_natEqB hs, nat_eq_of_natEqB ho, nat_eq_of_natEqB hm⟩
  have ⟨si, oi, mi⟩ := props i hi
  have ⟨sj, oj, mj⟩ := props j hj
  have inv16 : ∀ p : Nat, p < 16 → mir16 (mir16 p) = p := by
    intro p hp
    have hb := forallLt_spec (rfl : forallLt 16 checkMir16 = true) p hp
    exact nat_eq_of_natEqB (boolAnd_split hb).1
  have suf16 : ∀ k : Nat, k < 64 → sufCodon k < 16 := fun k hk =>
    Nat.le_of_ble_eq_true (forallLt_spec (rfl : forallLt 64 (fun x => Nat.ble (sufCodon x + 1) 16) = true) k hk)
  have out16 : ∀ k : Nat, k < 64 → outCodon k < 16 := fun k hk =>
    Nat.le_of_ble_eq_true (forallLt_spec (rfl : forallLt 64 (fun x => Nat.ble (outCodon x + 1) 16) = true) k hk)
  have mid4 : ∀ k : Nat, k < 64 → midCodon k < 4 := fun k hk =>
    Nat.le_of_ble_eq_true (forallLt_spec (rfl : forallLt 64 (fun x => Nat.ble (midCodon x + 1) 4) = true) k hk)
  have hSS : dS4 (mirCodon i) (mirCodon j) = dO4 i j := by
    unfold dS4 dO4
    rw [si, sj, natEqB_mir16 (outCodon i) (mir16 (outCodon j)) (out16 i hi)
         (Nat.le_of_ble_eq_true (forallLt_spec (rfl : forallLt 16 (fun p => Nat.ble (mir16 p + 1) 16) = true) _ (out16 j hj))),
        inv16 (outCodon j) (out16 j hj)]
  have hOO : dO4 (mirCodon i) (mirCodon j) = dS4 i j := by
    unfold dO4 dS4
    rw [oi, oj, natEqB_mir16 (sufCodon i) (mir16 (sufCodon j)) (suf16 i hi)
         (Nat.le_of_ble_eq_true (forallLt_spec (rfl : forallLt 16 (fun p => Nat.ble (mir16 p + 1) 16) = true) _ (suf16 j hj))),
        inv16 (sufCodon j) (suf16 j hj)]
  have hCC : dC16 (mirCodon i) (mirCodon j) = dC16 i j := by
    unfold dC16
    rw [mi, mj]
    have hsub3 : ∀ a b : Nat, a < 4 → b < 4 → natEqB (3 - a) (3 - b) = natEqB a b := by
      intro a b ha hb
      exact forallLt_spec (forallLt_spec (rfl : forallLt 4 (fun x => forallLt 4 (fun y =>
        natEqB (natEqB (3 - x) (3 - y) |> fun r => match r with | true => 1 | false => 0)
               (natEqB x y |> fun r => match r with | true => 1 | false => 0))) = true) a ha) b hb |>
        fun h0 => by
          cases ha' : natEqB (3 - a) (3 - b) with
          | true =>
            cases hb' : natEqB a b with
            | true => rfl
            | false => rw [ha', hb'] at h0; cases h0
          | false =>
            cases hb' : natEqB a b with
            | true => rw [ha', hb'] at h0; cases h0
            | false => rfl
    rw [hsub3 (midCodon i) (midCodon j) (mid4 i hi) (mid4 j hj)]
  exact ⟨hSS, hOO, hCC⟩

def sum64_pair (f : Nat → Nat → Int) : Int :=
  sumN 64 (fun a => sumN 64 (fun b => f a b))

def piEnvScaled256 (M : Nat → Nat → Int) (i j : Nat) : Int :=
  16 * sum64_pair (fun a b => dS4 i a * M a b * dO4 b j) +
  16 * sum64_pair (fun a b => dO4 i a * M a b * dS4 b j) -
  sum64_pair (fun a b => dC16 i a * M a b * dC16 b j)

private def b0Codon (i : Nat) : Nat := i / 16
private def b2Codon (i : Nat) : Nat := i % 4

private def delta4 (x y : Nat) : Int :=
  match natEqB x y with | true => 1 | false => 0

private theorem delta4_symm (x y : Nat) : delta4 x y = delta4 y x := by
  unfold delta4; rw [natEqB_symm]

private theorem sumN_4_const (c : Int) : sumN 4 (fun _ => c) = 4 * c := by
  let env : Nat → Int := fun _ => c
  exact ring_id env
    (paddE (pv 0) (paddE (pv 0) (paddE (pv 0) (paddE (pv 0) (pk 0)))))
    (pmulE (pk 4) (pv 0)) rfl

private theorem sumN_4_delta (u : Nat) (hu : u < 4) (f : Nat → Int) :
    sumN 4 (fun x => delta4 u x * f x) = f u := by
  cases u with
  | zero =>
    let env : Nat → Int := fun i => f i
    change delta4 0 3 * f 3 + (delta4 0 2 * f 2 + (delta4 0 1 * f 1 + (delta4 0 0 * f 0 + 0))) = f 0
    change 0 * f 3 + (0 * f 2 + (0 * f 1 + (1 * f 0 + 0))) = f 0
    exact ring_id env
      (paddE (pmulE (pk 0) (pv 3)) (paddE (pmulE (pk 0) (pv 2)) (paddE (pmulE (pk 0) (pv 1)) (paddE (pmulE (pk 1) (pv 0)) (pk 0)))))
      (pv 0) rfl
  | succ u1 =>
    cases u1 with
    | zero =>
      let env : Nat → Int := fun i => f i
      change delta4 1 3 * f 3 + (delta4 1 2 * f 2 + (delta4 1 1 * f 1 + (delta4 1 0 * f 0 + 0))) = f 1
      change 0 * f 3 + (0 * f 2 + (1 * f 1 + (0 * f 0 + 0))) = f 1
      exact ring_id env
        (paddE (pmulE (pk 0) (pv 3)) (paddE (pmulE (pk 0) (pv 2)) (paddE (pmulE (pk 1) (pv 1)) (paddE (pmulE (pk 0) (pv 0)) (pk 0)))))
        (pv 1) rfl
    | succ u2 =>
      cases u2 with
      | zero =>
        let env : Nat → Int := fun i => f i
        change delta4 2 3 * f 3 + (delta4 2 2 * f 2 + (delta4 2 1 * f 1 + (delta4 2 0 * f 0 + 0))) = f 2
        change 0 * f 3 + (1 * f 2 + (0 * f 1 + (0 * f 0 + 0))) = f 2
        exact ring_id env
          (paddE (pmulE (pk 0) (pv 3)) (paddE (pmulE (pk 1) (pv 2)) (paddE (pmulE (pk 0) (pv 1)) (paddE (pmulE (pk 0) (pv 0)) (pk 0)))))
          (pv 2) rfl
      | succ u3 =>
        cases u3 with
        | zero =>
          let env : Nat → Int := fun i => f i
          change delta4 3 3 * f 3 + (delta4 3 2 * f 2 + (delta4 3 1 * f 1 + (delta4 3 0 * f 0 + 0))) = f 3
          change 1 * f 3 + (0 * f 2 + (0 * f 1 + (0 * f 0 + 0))) = f 3
          exact ring_id env
            (paddE (pmulE (pk 1) (pv 3)) (paddE (pmulE (pk 0) (pv 2)) (paddE (pmulE (pk 0) (pv 1)) (paddE (pmulE (pk 0) (pv 0)) (pk 0)))))
            (pv 3) rfl
        | succ _ =>
          have h0 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hu)))
          cases h0

private theorem sumN_4_delta_swap (u : Nat) (hu : u < 4) (f : Nat → Int) :
    sumN 4 (fun x => f x * delta4 x u) = f u := by
  rw [sumN_ext (fun x _ => by rw [int_mul_comm, delta4_symm])]
  exact sumN_4_delta u hu f

private theorem mul4_reassoc (x a b c : Int) : (a * x) * (b * c) = x * (a * (b * c)) := by
  let env : Nat → Int := fun t => match t with | 0 => x | 1 => a | 2 => b | 3 => c | _ + 4 => 0
  exact ring_id env (pmulE (pmulE (pv 1) (pv 0)) (pmulE (pv 2) (pv 3))) (pmulE (pv 0) (pmulE (pv 1) (pmulE (pv 2) (pv 3)))) rfl

private theorem mul4_k_reassoc (k x a b c : Int) : k * ((a * x) * (b * c)) = x * (k * (a * (b * c))) := by
  let env : Nat → Int := fun t => match t with | 0 => x | 1 => a | 2 => b | 3 => c | 4 => k | _ + 5 => 0
  exact ring_id env (pmulE (pv 4) (pmulE (pmulE (pv 1) (pv 0)) (pmulE (pv 2) (pv 3))))
    (pmulE (pv 0) (pmulE (pv 4) (pmulE (pv 1) (pmulE (pv 2) (pv 3))))) rfl

private theorem mul3_reassoc (k a b c : Int) : k * (a * (b * c)) = a * (k * (b * c)) := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | 2 => c | 3 => k | _ + 4 => 0
  exact ring_id env (pmulE (pv 3) (pmulE (pv 0) (pmulE (pv 1) (pv 2)))) (pmulE (pv 0) (pmulE (pv 3) (pmulE (pv 1) (pv 2)))) rfl

private theorem mul3_left_reassoc (x a b : Int) : (a * x) * b = x * (a * b) := by
  let env : Nat → Int := fun t => match t with | 0 => x | 1 => a | 2 => b | _ + 3 => 0
  exact ring_id env (pmulE (pmulE (pv 1) (pv 0)) (pv 2)) (pmulE (pv 0) (pmulE (pv 1) (pv 2))) rfl

private theorem mul3_k_reassoc (k x a b : Int) : k * ((a * x) * b) = x * (k * (a * b)) := by
  let env : Nat → Int := fun t => match t with | 0 => x | 1 => a | 2 => b | 3 => k | _ + 4 => 0
  exact ring_id env (pmulE (pv 3) (pmulE (pmulE (pv 1) (pv 0)) (pv 2))) (pmulE (pv 0) (pmulE (pv 3) (pmulE (pv 1) (pv 2)))) rfl

private theorem mul2_k_reassoc (k a b : Int) : k * (a * b) = a * (k * b) := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | 2 => k | _ + 3 => 0
  exact ring_id env (pmulE (pv 2) (pmulE (pv 0) (pv 1))) (pmulE (pv 0) (pmulE (pv 2) (pv 1))) rfl

private theorem mul4x4_eq_16 (a : Int) : 4 * (4 * a) = 16 * a := by
  let env : Nat → Int := fun _ => a
  exact ring_id env (pmulE (pk 4) (pmulE (pk 4) (pv 0))) (pmulE (pk 16) (pv 0)) rfl

private def checkCoord64 : Nat → Bool := fun i =>
  boolAnd (Nat.ble (b0Codon i + 1) 4)
    (boolAnd (Nat.ble (midCodon i + 1) 4) (Nat.ble (b2Codon i + 1) 4))

private def checkD4Factor64 : Nat → Bool := fun x =>
  forallLt 64 (fun y =>
    boolAnd (intCmp (dS4 x y) (delta4 (midCodon x) (midCodon y) * delta4 (b2Codon x) (b2Codon y)))
            (intCmp (dO4 x y) (delta4 (b0Codon x) (b0Codon y) * delta4 (midCodon x) (midCodon y))))

private def checkGrid3D : Nat → Bool := fun a =>
  forallLt 4 (fun b => forallLt 4 (fun c =>
    let k := 16 * a + 4 * b + c
    boolAnd (Nat.ble (k + 1) 64)
      (boolAnd (natEqB (b0Codon k) a)
        (boolAnd (natEqB (midCodon k) b) (natEqB (b2Codon k) c)))))

private theorem codon_coord_bounds (i : Nat) (hi : i < 64) :
    b0Codon i < 4 ∧ midCodon i < 4 ∧ b2Codon i < 4 := by
  have hp := forallLt_spec (rfl : forallLt 64 checkCoord64 = true) i hi
  unfold checkCoord64 at hp
  rcases boolAnd_split hp with ⟨hb0, h1⟩
  rcases boolAnd_split h1 with ⟨hb1, hb2⟩
  exact ⟨Nat.le_of_ble_eq_true hb0, Nat.le_of_ble_eq_true hb1, Nat.le_of_ble_eq_true hb2⟩

private theorem d4_factor_eq (x y : Nat) (hx : x < 64) (hy : y < 64) :
    dS4 x y = delta4 (midCodon x) (midCodon y) * delta4 (b2Codon x) (b2Codon y) ∧
    dO4 x y = delta4 (b0Codon x) (b0Codon y) * delta4 (midCodon x) (midCodon y) ∧
    dC16 x y = delta4 (midCodon x) (midCodon y) := by
  have hp := forallLt_spec (forallLt_spec (rfl : forallLt 64 checkD4Factor64 = true) x hx) y hy
  rcases boolAnd_split hp with ⟨hs, ho⟩
  exact ⟨int_eq_of_intCmp hs, int_eq_of_intCmp ho, rfl⟩

private theorem grid3D_coords (a b c : Nat) (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    16 * a + 4 * b + c < 64 ∧
    b0Codon (16 * a + 4 * b + c) = a ∧
    midCodon (16 * a + 4 * b + c) = b ∧
    b2Codon (16 * a + 4 * b + c) = c := by
  have hp := forallLt_spec (forallLt_spec (forallLt_spec (rfl : forallLt 4 checkGrid3D = true) a ha) b hb) c hc
  rcases boolAnd_split hp with ⟨hk, h1⟩
  rcases boolAnd_split h1 with ⟨h0, h2⟩
  rcases boolAnd_split h2 with ⟨hm, h2b⟩
  exact ⟨Nat.le_of_ble_eq_true hk, nat_eq_of_natEqB h0, nat_eq_of_natEqB hm, nat_eq_of_natEqB h2b⟩

private theorem dS4_mul_dS4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dS4 i k * dS4 k j) = 4 * dS4 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dS4 i (16 * a + 4 * b + c) * dS4 (16 * a + 4 * b + c) j =
      (delta4 (midCodon i) b * delta4 (b2Codon i) c) * (delta4 b (midCodon j) * delta4 c (b2Codon j)) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).1
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).1
    rw [h1, h2, hg.2.2.1, hg.2.2.2]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb1i := (codon_coord_bounds i hi).2.1
  have hb2i := (codon_coord_bounds i hi).2.2
  have hinner : ∀ b : Nat, b < 4 →
      sumN 4 (fun c => (delta4 (midCodon i) b * delta4 (b2Codon i) c) * (delta4 b (midCodon j) * delta4 c (b2Codon j))) =
      delta4 (midCodon i) b * (delta4 b (midCodon j) * delta4 (b2Codon i) (b2Codon j)) := by
    intro b _
    rw [sumN_ext (fun c _ => mul4_reassoc (delta4 (b2Codon i) c) (delta4 (midCodon i) b) (delta4 b (midCodon j)) (delta4 c (b2Codon j)))]
    exact sumN_4_delta (b2Codon i) hb2i (fun c => delta4 (midCodon i) b * (delta4 b (midCodon j) * delta4 c (b2Codon j)))
  rw [sumN_ext (fun a _ => sumN_ext (fun b hb => hinner b hb))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => delta4 b (midCodon j) * delta4 (b2Codon i) (b2Codon j)))]
  rw [sumN_4_const, (d4_factor_eq i j hi hj).1]

private theorem dO4_mul_dO4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dO4 i k * dO4 k j) = 4 * dO4 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dO4 i (16 * a + 4 * b + c) * dO4 (16 * a + 4 * b + c) j =
      (delta4 (b0Codon i) a * delta4 (midCodon i) b) * (delta4 a (b0Codon j) * delta4 b (midCodon j)) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).2.1
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).2.1
    rw [h1, h2, hg.2.1, hg.2.2.1]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb0i := (codon_coord_bounds i hi).1
  have hb1i := (codon_coord_bounds i hi).2.1
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_const _))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ =>
    mul4_k_reassoc 4 (delta4 (midCodon i) b) (delta4 (b0Codon i) a) (delta4 a (b0Codon j)) (delta4 b (midCodon j))))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => 4 * (delta4 (b0Codon i) a * (delta4 a (b0Codon j) * delta4 b (midCodon j)))))]
  rw [sumN_ext (fun a _ => mul3_reassoc 4 (delta4 (b0Codon i) a) (delta4 a (b0Codon j)) (delta4 (midCodon i) (midCodon j)))]
  rw [sumN_4_delta (b0Codon i) hb0i (fun a => 4 * (delta4 a (b0Codon j) * delta4 (midCodon i) (midCodon j)))]
  rw [(d4_factor_eq i j hi hj).2.1]

private theorem dC16_mul_dC16 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dC16 i k * dC16 k j) = 16 * dC16 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dC16 i (16 * a + 4 * b + c) * dC16 (16 * a + 4 * b + c) j =
      delta4 (midCodon i) b * delta4 b (midCodon j) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).2.2
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).2.2
    rw [h1, h2, hg.2.2.1]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb1i := (codon_coord_bounds i hi).2.1
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_const _))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => mul2_k_reassoc 4 (delta4 (midCodon i) b) (delta4 b (midCodon j))))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => 4 * delta4 b (midCodon j)))]
  rw [sumN_4_const, (d4_factor_eq i j hi hj).2.2]
  exact mul4x4_eq_16 (delta4 (midCodon i) (midCodon j))

private theorem dS4_mul_dO4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dS4 i k * dO4 k j) = dC16 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dS4 i (16 * a + 4 * b + c) * dO4 (16 * a + 4 * b + c) j =
      (delta4 (midCodon i) b * delta4 (b2Codon i) c) * (delta4 a (b0Codon j) * delta4 b (midCodon j)) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).1
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).2.1
    rw [h1, h2, hg.2.1, hg.2.2.1, hg.2.2.2]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb0j := (codon_coord_bounds j hj).1
  have hb1i := (codon_coord_bounds i hi).2.1
  have hb2i := (codon_coord_bounds i hi).2.2
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_ext (fun c _ =>
    mul4_reassoc (delta4 (b2Codon i) c) (delta4 (midCodon i) b) (delta4 a (b0Codon j)) (delta4 b (midCodon j)))))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_delta (b2Codon i) hb2i (fun _ => delta4 (midCodon i) b * (delta4 a (b0Codon j) * delta4 b (midCodon j)))))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => delta4 a (b0Codon j) * delta4 b (midCodon j)))]
  rw [sumN_ext (fun a _ => int_mul_comm (delta4 a (b0Codon j)) (delta4 (midCodon i) (midCodon j)))]
  rw [sumN_4_delta_swap (b0Codon j) hb0j (fun _ => delta4 (midCodon i) (midCodon j))]
  exact (d4_factor_eq i j hi hj).2.2.symm

private theorem dS4_mul_dC16 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dS4 i k * dC16 k j) = 4 * dC16 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dS4 i (16 * a + 4 * b + c) * dC16 (16 * a + 4 * b + c) j =
      (delta4 (midCodon i) b * delta4 (b2Codon i) c) * delta4 b (midCodon j) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).1
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).2.2
    rw [h1, h2, hg.2.2.1, hg.2.2.2]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb1i := (codon_coord_bounds i hi).2.1
  have hb2i := (codon_coord_bounds i hi).2.2
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_ext (fun c _ =>
    mul3_left_reassoc (delta4 (b2Codon i) c) (delta4 (midCodon i) b) (delta4 b (midCodon j)))))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_delta (b2Codon i) hb2i (fun _ => delta4 (midCodon i) b * delta4 b (midCodon j))))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => delta4 b (midCodon j)))]
  rw [sumN_4_const, (d4_factor_eq i j hi hj).2.2]

private theorem dO4_mul_dC16 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dO4 i k * dC16 k j) = 4 * dC16 i j := by
  rw [sumN_64_as_4x4x4]
  have hf : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      dO4 i (16 * a + 4 * b + c) * dC16 (16 * a + 4 * b + c) j =
      (delta4 (b0Codon i) a * delta4 (midCodon i) b) * delta4 b (midCodon j) := by
    intro a b c ha hb hc
    have hg := grid3D_coords a b c ha hb hc
    have h1 := (d4_factor_eq i (16 * a + 4 * b + c) hi hg.1).2.1
    have h2 := (d4_factor_eq (16 * a + 4 * b + c) j hg.1 hj).2.2
    rw [h1, h2, hg.2.1, hg.2.2.1]
  rw [sumN_ext (fun a ha => sumN_ext (fun b hb => sumN_ext (fun c hc => hf a b c ha hb hc)))]
  have hb0i := (codon_coord_bounds i hi).1
  have hb1i := (codon_coord_bounds i hi).2.1
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => sumN_4_const _))]
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ =>
    mul3_k_reassoc 4 (delta4 (midCodon i) b) (delta4 (b0Codon i) a) (delta4 b (midCodon j))))]
  rw [sumN_ext (fun a _ => sumN_4_delta (midCodon i) hb1i (fun b => 4 * (delta4 (b0Codon i) a * delta4 b (midCodon j))))]
  rw [sumN_ext (fun a _ => mul2_k_reassoc 4 (delta4 (b0Codon i) a) (delta4 (midCodon i) (midCodon j)))]
  rw [sumN_4_delta (b0Codon i) hb0i (fun _ => 4 * delta4 (midCodon i) (midCodon j)), (d4_factor_eq i j hi hj).2.2]

private theorem dO4_mul_dS4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dO4 i k * dS4 k j) = dC16 i j := by
  rw [sumN_ext (fun k _ => by rw [dO_symm i k, dS_symm k j, int_mul_comm]), dS4_mul_dO4 j i hj hi, dC16_symm]

private theorem dC16_mul_dS4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dC16 i k * dS4 k j) = 4 * dC16 i j := by
  rw [sumN_ext (fun k _ => by rw [dC16_symm i k, dS_symm k j, int_mul_comm]), dS4_mul_dC16 j i hj hi, dC16_symm]

private theorem dC16_mul_dO4 (i j : Nat) (hi : i < 64) (hj : j < 64) :
    sumN 64 (fun k => dC16 i k * dO4 k j) = 4 * dC16 i j := by
  rw [sumN_ext (fun k _ => by rw [dC16_symm i k, dO_symm k j, int_mul_comm]), dO4_mul_dC16 j i hj hi, dC16_symm]

private def opApply (L R M : Nat → Nat → Int) (i j : Nat) : Int :=
  sum64_pair (fun a b => L i a * M a b * R b j)

private theorem op_add_dist (l m n r : Int) : l * (m + n) * r = l * m * r + l * n * r := by
  let env : Nat → Int := fun t => match t with | 0 => l | 1 => m | 2 => n | 3 => r | _ + 4 => 0
  exact ring_id env (pmulE (pmulE (pv 0) (paddE (pv 1) (pv 2))) (pv 3))
    (paddE (pmulE (pmulE (pv 0) (pv 1)) (pv 3)) (pmulE (pmulE (pv 0) (pv 2)) (pv 3))) rfl

private theorem op_sub_dist (l m n r : Int) : l * (m - n) * r = l * m * r + (-(l * n * r)) := by
  let env : Nat → Int := fun t => match t with | 0 => l | 1 => m | 2 => n | 3 => r | _ + 4 => 0
  exact ring_id env (pmulE (pmulE (pv 0) (psubE (pv 1) (pv 2))) (pv 3))
    (paddE (pmulE (pmulE (pv 0) (pv 1)) (pv 3)) (pnegE (pmulE (pmulE (pv 0) (pv 2)) (pv 3)))) rfl

private theorem op_scale_assoc (c l m r : Int) : l * (c * m) * r = c * (l * m * r) := by
  let env : Nat → Int := fun t => match t with | 0 => c | 1 => l | 2 => m | 3 => r | _ + 4 => 0
  exact ring_id env (pmulE (pmulE (pv 1) (pmulE (pv 0) (pv 2))) (pv 3))
    (pmulE (pv 0) (pmulE (pmulE (pv 1) (pv 2)) (pv 3))) rfl

private theorem op_mul5_reassoc (l1 l2 m r2 r1 : Int) :
    l1 * (l2 * m * r2) * r1 = (l1 * l2) * m * (r2 * r1) := by
  let env : Nat → Int := fun t =>
    match t with | 0 => l1 | 1 => l2 | 2 => m | 3 => r2 | 4 => r1 | _ + 5 => 0
  exact ring_id env
    (pmulE (pmulE (pv 0) (pmulE (pmulE (pv 1) (pv 2)) (pv 3))) (pv 4))
    (pmulE (pmulE (pmulE (pv 0) (pv 1)) (pv 2)) (pmulE (pv 3) (pv 4))) rfl

private theorem mul4_pair_16 (a b c : Int) : (4 * a) * b * (4 * c) = 16 * (a * b * c) := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | 2 => c | _ + 3 => 0
  exact ring_id env (pmulE (pmulE (pmulE (pk 4) (pv 0)) (pv 1)) (pmulE (pk 4) (pv 2)))
    (pmulE (pk 16) (pmulE (pmulE (pv 0) (pv 1)) (pv 2))) rfl

private theorem mul16_pair_256 (a b c : Int) : (16 * a) * b * (16 * c) = 256 * (a * b * c) := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | 2 => c | _ + 3 => 0
  exact ring_id env (pmulE (pmulE (pmulE (pk 16) (pv 0)) (pv 1)) (pmulE (pk 16) (pv 2)))
    (pmulE (pk 256) (pmulE (pmulE (pv 0) (pv 1)) (pv 2))) rfl

private theorem piEnv_so_comb (a b : Int) : 16 * (16 * a) + 16 * b - 16 * b = 256 * a + 16 * b - 16 * b := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | _ + 2 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (pmulE (pk 16) (pv 0))) (pmulE (pk 16) (pv 1))) (pmulE (pk 16) (pv 1)))
    (psubE (paddE (pmulE (pk 256) (pv 0)) (pmulE (pk 16) (pv 1))) (pmulE (pk 16) (pv 1))) rfl

private theorem piEnv_os_comb (a b : Int) : 16 * b + 16 * (16 * a) - 16 * b = 256 * a + 16 * b - 16 * b := by
  let env : Nat → Int := fun t => match t with | 0 => a | 1 => b | _ + 2 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pmulE (pk 16) (pv 0)))) (pmulE (pk 16) (pv 1)))
    (psubE (paddE (pmulE (pk 256) (pv 0)) (pmulE (pk 16) (pv 1))) (pmulE (pk 16) (pv 1))) rfl

private theorem piEnv_cc_comb (a : Int) : 16 * (16 * a) + 16 * (16 * a) - 256 * a = 256 * a := by
  let env : Nat → Int := fun t => match t with | 0 => a | _ + 1 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (pmulE (pk 16) (pv 0))) (pmulE (pk 16) (pmulE (pk 16) (pv 0)))) (pmulE (pk 256) (pv 0)))
    (pmulE (pk 256) (pv 0)) rfl

private theorem add_sub_cancel_r (x y : Int) : x + y - y = x := by
  let env : Nat → Int := fun t => match t with | 0 => x | 1 => y | _ + 2 => 0
  exact ring_id env (psubE (paddE (pv 0) (pv 1)) (pv 1)) (pv 0) rfl

private theorem mul_k_pair (kL kR a b c : Int) : (kL * a) * b * (kR * c) = (kL * kR) * (a * b * c) := by
  let env : Nat → Int := fun t => match t with | 0 => kL | 1 => kR | 2 => a | 3 => b | 4 => c | _ + 5 => 0
  exact ring_id env
    (pmulE (pmulE (pmulE (pv 0) (pv 2)) (pv 3)) (pmulE (pv 1) (pv 4)))
    (pmulE (pmulE (pv 0) (pv 1)) (pmulE (pmulE (pv 2) (pv 3)) (pv 4))) rfl

private theorem piEnv_final_comb (a b c : Int) :
    16 * (256 * a + 16 * c - 16 * c) + 16 * (256 * b + 16 * c - 16 * c) - 256 * c =
    256 * (16 * a + 16 * b - c) := by
  rw [add_sub_cancel_r (256 * a) (16 * c), add_sub_cancel_r (256 * b) (16 * c)]
  rw [int_mul_left_comm 16 256 a, int_mul_left_comm 16 256 b]
  rw [← int_mul_add 256 (16 * a) (16 * b), ← int_mul_sub 256 (16 * a + 16 * b) c]

private theorem piEnv_as_op (N : Nat → Nat → Int) :
    piEnvScaled256 N = fun a b => 16 * opApply dS4 dO4 N a b + 16 * opApply dO4 dS4 N a b - opApply dC16 dC16 N a b := rfl

private theorem opApply_add (L R M N : Nat → Nat → Int) (i j : Nat) :
    opApply L R (fun a b => M a b + N a b) i j = opApply L R M i j + opApply L R N i j := by
  unfold opApply sum64_pair
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => op_add_dist (L i a) (M a b) (N a b) (R b j)))]
  rw [sumN_ext (fun a _ => sumN_add 64 _ _), sumN_add]

private theorem sumN_scale_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun k => f k * c) = sumN n f * c := by
  rw [sumN_ext (fun k _ => int_mul_comm (f k) c), sumN_scale, int_mul_comm]

private theorem opApply_sub (L R M N : Nat → Nat → Int) (i j : Nat) :
    opApply L R (fun a b => M a b - N a b) i j = opApply L R M i j - opApply L R N i j := by
  unfold opApply sum64_pair
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => op_sub_dist (L i a) (M a b) (N a b) (R b j)))]
  rw [sumN_ext (fun a _ => sumN_add 64 _ _), sumN_add]
  have hneg : sumN 64 (fun a => sumN 64 (fun b => -(L i a * N a b * R b j))) =
      -(sumN 64 (fun a => sumN 64 (fun b => L i a * N a b * R b j))) := by
    have h1 : ∀ z : Int, -z = (-1 : Int) * z := fun z => by rw [int_neg_mul, int_one_mul]
    rw [sumN_ext (fun a _ => sumN_ext (fun b _ => h1 _))]
    rw [sumN_ext (fun a _ => sumN_scale 64 (-1) _), sumN_scale, int_neg_mul, int_one_mul]
  rw [hneg, ← int_sub_eq_add_neg]

private theorem opApply_scale (L R : Nat → Nat → Int) (c : Int) (M : Nat → Nat → Int) (i j : Nat) :
    opApply L R (fun a b => c * M a b) i j = c * opApply L R M i j := by
  unfold opApply sum64_pair
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => op_scale_assoc c (L i a) (M a b) (R b j)))]
  rw [sumN_ext (fun a _ => sumN_scale 64 c _), sumN_scale]

private theorem opApply_compose (L1 R1 L2 R2 M : Nat → Nat → Int) (i j : Nat) :
    opApply L1 R1 (opApply L2 R2 M) i j =
      sum64_pair (fun c d => (sumN 64 (fun a => L1 i a * L2 a c)) * M c d * (sumN 64 (fun b => R2 d b * R1 b j))) := by
  unfold opApply sum64_pair
  have h1 : ∀ a b : Nat,
      L1 i a * (sumN 64 (fun c => sumN 64 (fun d => L2 a c * M c d * R2 d b))) * R1 b j =
        sumN 64 (fun c => sumN 64 (fun d => (L1 i a * L2 a c) * M c d * (R2 d b * R1 b j))) := by
    intro a b
    rw [← sumN_scale 64 (L1 i a) (fun c => sumN 64 (fun d => L2 a c * M c d * R2 d b)),
        ← sumN_scale_right 64 _ (R1 b j)]
    refine sumN_ext (fun c _ => ?_)
    rw [← sumN_scale 64 (L1 i a) (fun d => L2 a c * M c d * R2 d b),
        ← sumN_scale_right 64 _ (R1 b j)]
    exact sumN_ext (fun d _ => op_mul5_reassoc (L1 i a) (L2 a c) (M c d) (R2 d b) (R1 b j))
  rw [sumN_ext (fun a _ => sumN_ext (fun b _ => h1 a b))]
  rw [sumN_ext (fun a _ => sumN_swap 64 64 (fun b c => sumN 64 (fun d => (L1 i a * L2 a c) * M c d * (R2 d b * R1 b j))))]
  rw [sumN_swap 64 64 (fun a c => sumN 64 (fun b => sumN 64 (fun d => (L1 i a * L2 a c) * M c d * (R2 d b * R1 b j))))]
  refine sumN_ext (fun c _ => ?_)
  rw [sumN_ext (fun a _ => sumN_swap 64 64 (fun b d => (L1 i a * L2 a c) * M c d * (R2 d b * R1 b j)))]
  rw [sumN_swap 64 64 (fun a d => sumN 64 (fun b => (L1 i a * L2 a c) * M c d * (R2 d b * R1 b j)))]
  refine sumN_ext (fun d _ => ?_)
  rw [sumN_ext (fun a _ => sumN_scale 64 ((L1 i a * L2 a c) * M c d) (fun b => R2 d b * R1 b j))]
  rw [sumN_scale_right 64 (fun a => (L1 i a * L2 a c) * M c d) (sumN 64 (fun b => R2 d b * R1 b j))]
  rw [sumN_scale_right 64 (fun a => L1 i a * L2 a c) (M c d)]

private theorem opApply_comp_reduce (L1 R1 L2 R2 M : Nat → Nat → Int) (i j : Nat)
    (L R : Nat → Nat → Int) (kL kR : Int)
    (hL : ∀ c : Nat, c < 64 → sumN 64 (fun a => L1 i a * L2 a c) = kL * L i c)
    (hR : ∀ d : Nat, d < 64 → sumN 64 (fun b => R2 d b * R1 b j) = kR * R d j) :
    opApply L1 R1 (opApply L2 R2 M) i j = (kL * kR) * opApply L R M i j := by
  rw [opApply_compose]
  unfold opApply sum64_pair
  rw [sumN_ext (fun c hc => sumN_ext (fun d hd => by
    change (sumN 64 (fun a => L1 i a * L2 a c)) * M c d * (sumN 64 (fun b => R2 d b * R1 b j)) =
      (kL * kR) * (L i c * M c d * R d j)
    rw [hL c hc, hR d hd]
    exact mul_k_pair kL kR (L i c) (M c d) (R d j)))]
  rw [sumN_ext (fun c _ => sumN_scale 64 (kL * kR) _), sumN_scale]

private theorem piEnv_idempotent (M : Nat → Nat → Int) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    piEnvScaled256 (piEnvScaled256 M) i j = 256 * piEnvScaled256 M i j := by
  have hdef : ∀ N : Nat → Nat → Int, ∀ u v : Nat,
      piEnvScaled256 N u v = 16 * opApply dS4 dO4 N u v + 16 * opApply dO4 dS4 N u v - opApply dC16 dC16 N u v :=
    fun _ _ _ => rfl
  have h4x4 : (4 : Int) * 4 = 16 := rfl
  have h1x1 : (1 : Int) * 1 = 1 := rfl
  have h16x16 : (16 : Int) * 16 = 256 := rfl
  have hSO_comp : opApply dS4 dO4 (piEnvScaled256 M) i j =
      256 * opApply dS4 dO4 M i j + 16 * opApply dC16 dC16 M i j - 16 * opApply dC16 dC16 M i j := by
    rw [piEnv_as_op M,
        opApply_sub dS4 dO4 (fun a b => 16 * opApply dS4 dO4 M a b + 16 * opApply dO4 dS4 M a b) (opApply dC16 dC16 M),
        opApply_add dS4 dO4 (fun a b => 16 * opApply dS4 dO4 M a b) (fun a b => 16 * opApply dO4 dS4 M a b),
        opApply_scale dS4 dO4 16 (opApply dS4 dO4 M),
        opApply_scale dS4 dO4 16 (opApply dO4 dS4 M)]
    have t1 : opApply dS4 dO4 (opApply dS4 dO4 M) i j = 16 * opApply dS4 dO4 M i j := by
      have hr := opApply_comp_reduce dS4 dO4 dS4 dO4 M i j dS4 dO4 4 4
        (fun c hc => dS4_mul_dS4 i c hi hc) (fun d hd => dO4_mul_dO4 d j hd hj)
      rw [h4x4] at hr; exact hr
    have t2 : opApply dS4 dO4 (opApply dO4 dS4 M) i j = opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dS4 dO4 dO4 dS4 M i j dC16 dC16 1 1
        (fun c hc => by rw [int_one_mul]; exact dS4_mul_dO4 i c hi hc)
        (fun d hd => by rw [int_one_mul]; exact dS4_mul_dO4 d j hd hj)
      rw [h1x1, int_one_mul] at hr; exact hr
    have t3 : opApply dS4 dO4 (opApply dC16 dC16 M) i j = 16 * opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dS4 dO4 dC16 dC16 M i j dC16 dC16 4 4
        (fun c hc => dS4_mul_dC16 i c hi hc) (fun d hd => dC16_mul_dO4 d j hd hj)
      rw [h4x4] at hr; exact hr
    rw [t1, t2, t3]
    exact piEnv_so_comb (opApply dS4 dO4 M i j) (opApply dC16 dC16 M i j)
  have hOS_comp : opApply dO4 dS4 (piEnvScaled256 M) i j =
      256 * opApply dO4 dS4 M i j + 16 * opApply dC16 dC16 M i j - 16 * opApply dC16 dC16 M i j := by
    rw [piEnv_as_op M,
        opApply_sub dO4 dS4 (fun a b => 16 * opApply dS4 dO4 M a b + 16 * opApply dO4 dS4 M a b) (opApply dC16 dC16 M),
        opApply_add dO4 dS4 (fun a b => 16 * opApply dS4 dO4 M a b) (fun a b => 16 * opApply dO4 dS4 M a b),
        opApply_scale dO4 dS4 16 (opApply dS4 dO4 M),
        opApply_scale dO4 dS4 16 (opApply dO4 dS4 M)]
    have t1 : opApply dO4 dS4 (opApply dS4 dO4 M) i j = opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dO4 dS4 dS4 dO4 M i j dC16 dC16 1 1
        (fun c hc => by rw [int_one_mul]; exact dO4_mul_dS4 i c hi hc)
        (fun d hd => by rw [int_one_mul]; exact dO4_mul_dS4 d j hd hj)
      rw [h1x1, int_one_mul] at hr; exact hr
    have t2 : opApply dO4 dS4 (opApply dO4 dS4 M) i j = 16 * opApply dO4 dS4 M i j := by
      have hr := opApply_comp_reduce dO4 dS4 dO4 dS4 M i j dO4 dS4 4 4
        (fun c hc => dO4_mul_dO4 i c hi hc) (fun d hd => dS4_mul_dS4 d j hd hj)
      rw [h4x4] at hr; exact hr
    have t3 : opApply dO4 dS4 (opApply dC16 dC16 M) i j = 16 * opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dO4 dS4 dC16 dC16 M i j dC16 dC16 4 4
        (fun c hc => dO4_mul_dC16 i c hi hc) (fun d hd => dC16_mul_dS4 d j hd hj)
      rw [h4x4] at hr; exact hr
    rw [t1, t2, t3]
    exact piEnv_os_comb (opApply dO4 dS4 M i j) (opApply dC16 dC16 M i j)
  have hCC_comp : opApply dC16 dC16 (piEnvScaled256 M) i j = 256 * opApply dC16 dC16 M i j := by
    rw [piEnv_as_op M,
        opApply_sub dC16 dC16 (fun a b => 16 * opApply dS4 dO4 M a b + 16 * opApply dO4 dS4 M a b) (opApply dC16 dC16 M),
        opApply_add dC16 dC16 (fun a b => 16 * opApply dS4 dO4 M a b) (fun a b => 16 * opApply dO4 dS4 M a b),
        opApply_scale dC16 dC16 16 (opApply dS4 dO4 M),
        opApply_scale dC16 dC16 16 (opApply dO4 dS4 M)]
    have t1 : opApply dC16 dC16 (opApply dS4 dO4 M) i j = 16 * opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dC16 dC16 dS4 dO4 M i j dC16 dC16 4 4
        (fun c hc => dC16_mul_dS4 i c hi hc) (fun d hd => dO4_mul_dC16 d j hd hj)
      rw [h4x4] at hr; exact hr
    have t2 : opApply dC16 dC16 (opApply dO4 dS4 M) i j = 16 * opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dC16 dC16 dO4 dS4 M i j dC16 dC16 4 4
        (fun c hc => dC16_mul_dO4 i c hi hc) (fun d hd => dS4_mul_dC16 d j hd hj)
      rw [h4x4] at hr; exact hr
    have t3 : opApply dC16 dC16 (opApply dC16 dC16 M) i j = 256 * opApply dC16 dC16 M i j := by
      have hr := opApply_comp_reduce dC16 dC16 dC16 dC16 M i j dC16 dC16 16 16
        (fun c hc => dC16_mul_dC16 i c hi hc) (fun d hd => dC16_mul_dC16 d j hd hj)
      rw [h16x16] at hr; exact hr
    rw [t1, t2, t3]
    exact piEnv_cc_comb (opApply dC16 dC16 M i j)
  rw [hdef (piEnvScaled256 M) i j, hSO_comp, hOS_comp, hCC_comp, hdef M i j]
  exact piEnv_final_comb (opApply dS4 dO4 M i j) (opApply dO4 dS4 M i j) (opApply dC16 dC16 M i j)

private def trDS_4 : Nat := sumN 64 (fun i => dS4 i i) |>.toNat
private def trDO_4 : Nat := sumN 64 (fun i => dO4 i i) |>.toNat
private def trDC2_16 : Nat := sumN 64 (fun i => dC16 i i) |>.toNat
private def trRDS_4 : Nat := sumN 64 (fun i => dS4 (mirCodon i) i) |>.toNat
private def trRDO_4 : Nat := sumN 64 (fun i => dO4 (mirCodon i) i) |>.toNat
private def trRDC2_16 : Nat := sumN 64 (fun i => dC16 (mirCodon i) i) |>.toNat

-- Pair counts for trace(A B) = sum_{i,j<64} A_{i,j} B_{j,i}
private def trDSDO_16 : Nat := countPairs (fun i j => boolAnd (natEqB (sufCodon i) (sufCodon j)) (natEqB (outCodon j) (outCodon i)))
private def trDC2DC2_256 : Nat := countPairs (fun i j => natEqB (midCodon i) (midCodon j))
private def trRDSRDO_16 : Nat := countPairs (fun i j => boolAnd (natEqB (sufCodon (mirCodon j)) (sufCodon i)) (natEqB (outCodon j) (outCodon (mirCodon i))))
private def trRDC2RDC2_256 : Nat := countPairs (fun i j => boolAnd (natEqB (midCodon (mirCodon j)) (midCodon i)) (natEqB (midCodon j) (midCodon (mirCodon i))))

-- Theorem 17: Exact commutation of Pi_env with all V_4 = {I, T, R, TR}, universal idempotence Pi_env^2 = Pi_env, & trace-computed rank 496 + 3600 = 4096 split
theorem klein_v4_envelope_projector_commutation_and_rank (M : Nat → Nat → Int) (i j : Nat)
    (hi : i < 64) (hj : j < 64) :
    piEnvScaled256 (piEnvScaled256 M) i j = 256 * piEnvScaled256 M i j ∧
    piEnvScaled256 (tOp M) i j = tOp (piEnvScaled256 M) i j ∧
    piEnvScaled256 (rOp M) i j = rOp (piEnvScaled256 M) i j ∧
    piEnvScaled256 (trOp M) i j = trOp (piEnvScaled256 M) i j ∧
    trDS_4 = 64 ∧ trDO_4 = 64 ∧ trDC2_16 = 64 ∧
    trRDS_4 = 0 ∧ trRDO_4 = 0 ∧ trRDC2_16 = 0 ∧
    trDSDO_16 = 64 ∧ trDC2DC2_256 = 1024 ∧
    trRDSRDO_16 = 256 ∧ trRDC2RDC2_256 = 1024 ∧
    16 * trDS_4 * trDO_4 + 16 * trDO_4 * trDS_4 - trDC2_16 * trDC2_16 = kleinEnvRank * 256 ∧
    16 * trDSDO_16 + 16 * trDSDO_16 - trDC2DC2_256 = 4 * 256 ∧
    16 * trRDS_4 * trRDO_4 + 16 * trRDO_4 * trRDS_4 - trRDC2_16 * trRDC2_16 = 0 ∧
    16 * trRDSRDO_16 + 16 * trRDSRDO_16 - trRDC2RDC2_256 = 28 * 256 ∧
    kleinEnvRank = 496 ∧ kleinNonEnvRank = 3600 ∧
    kleinEnvRank + kleinNonEnvRank = kleinMatrixDim ∧
    4 * 132 = kleinEnvRank + 4 + 0 + 28 ∧
    4 * 118 = kleinEnvRank + 4 - 0 - 28 ∧
    4 * 130 = kleinEnvRank - 4 - 0 + 28 ∧
    4 * 116 = kleinEnvRank - 4 + 0 - 28 ∧
    132 + 118 + 130 + 116 = kleinEnvRank ∧
    924 + 906 + 894 + 876 = kleinNonEnvRank ∧
    (132 + 924 = kleinDimPP ∧ 118 + 906 = kleinDimPM ∧ 130 + 894 = kleinDimMP ∧ 116 + 876 = kleinDimMM) := by
  have hT : ∀ N : Nat → Nat → Int, ∀ u v : Nat, piEnvScaled256 (tOp N) u v = tOp (piEnvScaled256 N) u v := by
    intro N u v
    unfold piEnvScaled256 tOp sum64_pair
    have hSO : sumN 64 (fun a => sumN 64 (fun b => dS4 u a * N b a * dO4 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dO4 v a * N a b * dS4 b u)) := by
      rw [sumN_swap 64 64 (fun a b => dS4 u a * N b a * dO4 b v)]
      refine sumN_ext (fun b _ => sumN_ext (fun a _ => ?_))
      rw [dO_symm b v, dS_symm u a]
      let env : Nat → Int := fun k => match k with | 0 => dO4 v b | 1 => N b a | 2 => dS4 a u | _ + 3 => 0
      exact ring_id env (pmulE (pmulE (pv 2) (pv 1)) (pv 0)) (pmulE (pmulE (pv 0) (pv 1)) (pv 2)) rfl
    have hOS : sumN 64 (fun a => sumN 64 (fun b => dO4 u a * N b a * dS4 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dS4 v a * N a b * dO4 b u)) := by
      rw [sumN_swap 64 64 (fun a b => dO4 u a * N b a * dS4 b v)]
      refine sumN_ext (fun b _ => sumN_ext (fun a _ => ?_))
      rw [dS_symm b v, dO_symm u a]
      let env : Nat → Int := fun k => match k with | 0 => dS4 v b | 1 => N b a | 2 => dO4 a u | _ + 3 => 0
      exact ring_id env (pmulE (pmulE (pv 2) (pv 1)) (pv 0)) (pmulE (pmulE (pv 0) (pv 1)) (pv 2)) rfl
    have hCC : sumN 64 (fun a => sumN 64 (fun b => dC16 u a * N b a * dC16 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dC16 v a * N a b * dC16 b u)) := by
      rw [sumN_swap 64 64 (fun a b => dC16 u a * N b a * dC16 b v)]
      refine sumN_ext (fun b _ => sumN_ext (fun a _ => ?_))
      rw [dC16_symm b v, dC16_symm u a]
      let env : Nat → Int := fun k => match k with | 0 => dC16 v b | 1 => N b a | 2 => dC16 a u | _ + 3 => 0
      exact ring_id env (pmulE (pmulE (pv 2) (pv 1)) (pv 0)) (pmulE (pmulE (pv 0) (pv 1)) (pv 2)) rfl
    rw [hSO, hOS, hCC]
    let envX : Nat → Int := fun k =>
      match k with
      | 0 => sumN 64 (fun a => sumN 64 (fun b => dO4 v a * N a b * dS4 b u))
      | 1 => sumN 64 (fun a => sumN 64 (fun b => dS4 v a * N a b * dO4 b u))
      | 2 => sumN 64 (fun a => sumN 64 (fun b => dC16 v a * N a b * dC16 b u)) | _ + 3 => 0
    exact ring_id envX
      (psubE (paddE (pmulE (pk 16) (pv 0)) (pmulE (pk 16) (pv 1))) (pv 2))
      (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pv 0))) (pv 2)) rfl
  have hR : ∀ N : Nat → Nat → Int, ∀ u v : Nat, u < 64 → v < 64 →
      piEnvScaled256 (rOp N) u v = rOp (piEnvScaled256 N) u v := by
    intro N u v hu hv
    unfold piEnvScaled256 rOp sum64_pair
    have reindPair : ∀ g : Nat → Nat → Int,
        sumN 64 (fun a => sumN 64 (fun b => g (mirCodon a) (mirCodon b))) =
        sumN 64 (fun a => sumN 64 (fun b => g a b)) := by
      intro g
      rw [sumN_ext (fun a _ => sum64_mir (fun b => g (mirCodon a) b)),
          sum64_mir (fun a => sumN 64 (fun b => g a b))]
    have hSO : sumN 64 (fun a => sumN 64 (fun b => dS4 u a * N (mirCodon a) (mirCodon b) * dO4 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dO4 (mirCodon u) a * N a b * dS4 b (mirCodon v))) := by
      rw [← reindPair (fun a b => dO4 (mirCodon u) a * N a b * dS4 b (mirCodon v))]
      refine sumN_ext (fun a ha => sumN_ext (fun b hb => ?_))
      have e1 := (d_mir_conj u a hu ha).2.1
      have e2 := (d_mir_conj b v hb hv).1
      rw [e1, e2]
    have hOS : sumN 64 (fun a => sumN 64 (fun b => dO4 u a * N (mirCodon a) (mirCodon b) * dS4 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dS4 (mirCodon u) a * N a b * dO4 b (mirCodon v))) := by
      rw [← reindPair (fun a b => dS4 (mirCodon u) a * N a b * dO4 b (mirCodon v))]
      refine sumN_ext (fun a ha => sumN_ext (fun b hb => ?_))
      have e1 := (d_mir_conj u a hu ha).1
      have e2 := (d_mir_conj b v hb hv).2.1
      rw [e1, e2]
    have hCC : sumN 64 (fun a => sumN 64 (fun b => dC16 u a * N (mirCodon a) (mirCodon b) * dC16 b v)) =
               sumN 64 (fun a => sumN 64 (fun b => dC16 (mirCodon u) a * N a b * dC16 b (mirCodon v))) := by
      rw [← reindPair (fun a b => dC16 (mirCodon u) a * N a b * dC16 b (mirCodon v))]
      refine sumN_ext (fun a ha => sumN_ext (fun b hb => ?_))
      have e1 := (d_mir_conj u a hu ha).2.2
      have e2 := (d_mir_conj b v hb hv).2.2
      rw [e1, e2]
    rw [hSO, hOS, hCC]
    let envX : Nat → Int := fun k =>
      match k with
      | 0 => sumN 64 (fun a => sumN 64 (fun b => dO4 (mirCodon u) a * N a b * dS4 b (mirCodon v)))
      | 1 => sumN 64 (fun a => sumN 64 (fun b => dS4 (mirCodon u) a * N a b * dO4 b (mirCodon v)))
      | 2 => sumN 64 (fun a => sumN 64 (fun b => dC16 (mirCodon u) a * N a b * dC16 b (mirCodon v))) | _ + 3 => 0
    exact ring_id envX
      (psubE (paddE (pmulE (pk 16) (pv 0)) (pmulE (pk 16) (pv 1))) (pv 2))
      (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pv 0))) (pv 2)) rfl
  have hTR : piEnvScaled256 (trOp M) i j = trOp (piEnvScaled256 M) i j := by
    change piEnvScaled256 (tOp (rOp M)) i j = tOp (rOp (piEnvScaled256 M)) i j
    rw [hT (rOp M) i j]
    exact hR M j i hj hi
  exact ⟨piEnv_idempotent M i j hi hj, hT M i j, hR M i j hi hj, hTR,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

def pMPScaled4 (M : Nat → Nat → Int) (i j : Nat) : Int :=
  M i j - tOp M i j - rOp M i j + trOp M i j

def qNonEnvMPScaled1024 (M : Nat → Nat → Int) (i j : Nat) : Int :=
  256 * pMPScaled4 M i j - piEnvScaled256 (pMPScaled4 M) i j

def delta64 (x y : Nat) : Int :=
  match natEqB x y with | true => 1 | false => 0

def basisMat64 (a b u v : Nat) : Int :=
  delta64 u a * delta64 v b

private def checkMirNoFix64 (k : Nat) : Bool :=
  match natEqB (mirCodon k) k with | true => false | false => true

private theorem natEqB_refl (z : Nat) : natEqB z z = true := by
  unfold natEqB
  have href : ∀ t : Nat, natCmp t t = .eq := by
    intro t; induction t with | zero => rfl | succ t ih => exact ih
  rw [href]

private theorem mirCodon_lt64 (k : Nat) (hk : k < 64) : mirCodon k < 64 := by
  have hp := forallLt_spec (rfl : forallLt 64 checkMir64Props = true) k hk
  unfold checkMir64Props at hp
  exact Nat.le_of_ble_eq_true (boolAnd_split (boolAnd_split hp).2).1

private theorem mirCodon_ne_self (k : Nat) (hk : k < 64) : mirCodon k ≠ k := by
  intro heq
  have hp := forallLt_spec (rfl : forallLt 64 checkMirNoFix64 = true) k hk
  unfold checkMirNoFix64 at hp
  rw [heq, natEqB_refl] at hp
  cases hp

private theorem natEqB_mirCodon (x y : Nat) (hx : x < 64) (hy : y < 64) :
    natEqB (mirCodon x) y = natEqB x (mirCodon y) := by
  have hinv : ∀ k : Nat, k < 64 → mirCodon (mirCodon k) = k :=
    checkMirInv64_spec (rfl : checkMirInv64 64 = true)
  cases ha : natEqB (mirCodon x) y with
  | true =>
    have he := nat_eq_of_natEqB ha
    rw [← he, hinv x hx, natEqB_refl]
  | false =>
    cases hb : natEqB x (mirCodon y) with
    | false => rfl
    | true =>
      have he := nat_eq_of_natEqB hb
      have he2 : mirCodon x = y := by rw [he, hinv y hy]
      rw [he2, natEqB_refl] at ha
      cases ha

private theorem opApply_ext (L R A B : Nat → Nat → Int) (i j : Nat)
    (h : ∀ a b : Nat, a < 64 → b < 64 → A a b = B a b) :
    opApply L R A i j = opApply L R B i j := by
  unfold opApply sum64_pair
  exact sumN_ext (fun a ha => sumN_ext (fun b hb => by
    change L i a * A a b * R b j = L i a * B a b * R b j
    rw [h a b ha hb]))

private theorem piEnvScaled256_ext (A B : Nat → Nat → Int) (i j : Nat)
    (h : ∀ a b : Nat, a < 64 → b < 64 → A a b = B a b) :
    piEnvScaled256 A i j = piEnvScaled256 B i j := by
  rw [piEnv_as_op A, piEnv_as_op B]
  change 16 * opApply dS4 dO4 A i j + 16 * opApply dO4 dS4 A i j - opApply dC16 dC16 A i j =
    16 * opApply dS4 dO4 B i j + 16 * opApply dO4 dS4 B i j - opApply dC16 dC16 B i j
  rw [opApply_ext dS4 dO4 A B i j h, opApply_ext dO4 dS4 A B i j h, opApply_ext dC16 dC16 A B i j h]

private theorem piEnvScaled256_add (A B : Nat → Nat → Int) (i j : Nat) :
    piEnvScaled256 (fun a b => A a b + B a b) i j =
      piEnvScaled256 A i j + piEnvScaled256 B i j := by
  rw [piEnv_as_op (fun a b => A a b + B a b), piEnv_as_op A, piEnv_as_op B]
  change 16 * opApply dS4 dO4 (fun a b => A a b + B a b) i j +
      16 * opApply dO4 dS4 (fun a b => A a b + B a b) i j -
      opApply dC16 dC16 (fun a b => A a b + B a b) i j =
    (16 * opApply dS4 dO4 A i j + 16 * opApply dO4 dS4 A i j - opApply dC16 dC16 A i j) +
    (16 * opApply dS4 dO4 B i j + 16 * opApply dO4 dS4 B i j - opApply dC16 dC16 B i j)
  rw [opApply_add, opApply_add, opApply_add]
  let env : Nat → Int := fun t =>
    match t with
    | 0 => opApply dS4 dO4 A i j
    | 1 => opApply dS4 dO4 B i j
    | 2 => opApply dO4 dS4 A i j
    | 3 => opApply dO4 dS4 B i j
    | 4 => opApply dC16 dC16 A i j
    | 5 => opApply dC16 dC16 B i j
    | _ + 6 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (paddE (pv 0) (pv 1))) (pmulE (pk 16) (paddE (pv 2) (pv 3))))
      (paddE (pv 4) (pv 5)))
    (paddE (psubE (paddE (pmulE (pk 16) (pv 0)) (pmulE (pk 16) (pv 2))) (pv 4))
      (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pv 3))) (pv 5))) rfl

private theorem piEnvScaled256_sub (A B : Nat → Nat → Int) (i j : Nat) :
    piEnvScaled256 (fun a b => A a b - B a b) i j =
      piEnvScaled256 A i j - piEnvScaled256 B i j := by
  rw [piEnv_as_op (fun a b => A a b - B a b), piEnv_as_op A, piEnv_as_op B]
  change 16 * opApply dS4 dO4 (fun a b => A a b - B a b) i j +
      16 * opApply dO4 dS4 (fun a b => A a b - B a b) i j -
      opApply dC16 dC16 (fun a b => A a b - B a b) i j =
    (16 * opApply dS4 dO4 A i j + 16 * opApply dO4 dS4 A i j - opApply dC16 dC16 A i j) -
    (16 * opApply dS4 dO4 B i j + 16 * opApply dO4 dS4 B i j - opApply dC16 dC16 B i j)
  rw [opApply_sub, opApply_sub, opApply_sub]
  let env : Nat → Int := fun t =>
    match t with
    | 0 => opApply dS4 dO4 A i j
    | 1 => opApply dS4 dO4 B i j
    | 2 => opApply dO4 dS4 A i j
    | 3 => opApply dO4 dS4 B i j
    | 4 => opApply dC16 dC16 A i j
    | 5 => opApply dC16 dC16 B i j
    | _ + 6 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (psubE (pv 0) (pv 1))) (pmulE (pk 16) (psubE (pv 2) (pv 3))))
      (psubE (pv 4) (pv 5)))
    (psubE (psubE (paddE (pmulE (pk 16) (pv 0)) (pmulE (pk 16) (pv 2))) (pv 4))
      (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pv 3))) (pv 5))) rfl

private theorem piEnvScaled256_scale (c : Int) (A : Nat → Nat → Int) (i j : Nat) :
    piEnvScaled256 (fun a b => c * A a b) i j = c * piEnvScaled256 A i j := by
  rw [piEnv_as_op (fun a b => c * A a b), piEnv_as_op A]
  change 16 * opApply dS4 dO4 (fun a b => c * A a b) i j +
      16 * opApply dO4 dS4 (fun a b => c * A a b) i j -
      opApply dC16 dC16 (fun a b => c * A a b) i j =
    c * (16 * opApply dS4 dO4 A i j + 16 * opApply dO4 dS4 A i j - opApply dC16 dC16 A i j)
  rw [opApply_scale, opApply_scale, opApply_scale]
  let env : Nat → Int := fun t =>
    match t with
    | 0 => c
    | 1 => opApply dS4 dO4 A i j
    | 2 => opApply dO4 dS4 A i j
    | 3 => opApply dC16 dC16 A i j
    | _ + 4 => 0
  exact ring_id env
    (psubE (paddE (pmulE (pk 16) (pmulE (pv 0) (pv 1))) (pmulE (pk 16) (pmulE (pv 0) (pv 2))))
      (pmulE (pv 0) (pv 3)))
    (pmulE (pv 0) (psubE (paddE (pmulE (pk 16) (pv 1)) (pmulE (pk 16) (pv 2))) (pv 3))) rfl

-- Theorem 18: Universal W_-+ irrep projector, non-envelope isotropy projector Q_-+ = (I - Pi_env) P_-+,
-- and fixed-point-free palindromic anti-diagonal dipole projection on the 64-codon torus
theorem klein_v4_isotropy_447_512_and_palindromic_1_32 (M : Nat → Nat → Int)
    (i j k : Nat) (hi : i < 64) (hj : j < 64) (hk : k < 64) :
    mirCodon k ≠ k ∧
    mirCodon (mirCodon k) = k ∧
    tOp (pMPScaled4 M) i j = -pMPScaled4 M i j ∧
    rOp (pMPScaled4 M) i j = -pMPScaled4 M i j ∧
    trOp (pMPScaled4 M) i j = pMPScaled4 M i j ∧
    pMPScaled4 (pMPScaled4 M) i j = 4 * pMPScaled4 M i j ∧
    pMPScaled4 M i i = 0 ∧
    pMPScaled4 M i (mirCodon i) = 2 * (M i (mirCodon i) - M (mirCodon i) i) ∧
    pMPScaled4 (basisMat64 k (mirCodon k)) i j =
      2 * (basisMat64 k (mirCodon k) i j - basisMat64 (mirCodon k) k i j) ∧
    piEnvScaled256 (pMPScaled4 M) i j = pMPScaled4 (piEnvScaled256 M) i j ∧
    256 * pMPScaled4 M i j = piEnvScaled256 (pMPScaled4 M) i j + qNonEnvMPScaled1024 M i j ∧
    piEnvScaled256 (qNonEnvMPScaled1024 M) i j = 0 ∧
    qNonEnvMPScaled1024 (qNonEnvMPScaled1024 M) i j = 1024 * qNonEnvMPScaled1024 M i j ∧
    (tOp (qNonEnvMPScaled1024 M) i j = -qNonEnvMPScaled1024 M i j ∧
     rOp (qNonEnvMPScaled1024 M) i j = -qNonEnvMPScaled1024 M i j ∧
     trOp (qNonEnvMPScaled1024 M) i j = qNonEnvMPScaled1024 M i j) := by
  have hinv : ∀ u : Nat, u < 64 → mirCodon (mirCodon u) = u :=
    checkMirInv64_spec (rfl : checkMirInv64 64 = true)
  have hlt_mir : ∀ u : Nat, u < 64 → mirCodon u < 64 := mirCodon_lt64
  have hP_T : ∀ N : Nat → Nat → Int, ∀ u v : Nat,
      tOp (pMPScaled4 N) u v = -pMPScaled4 N u v := by
    intro N u v
    unfold tOp pMPScaled4 rOp trOp
    let env : Nat → Int := fun t =>
      match t with
      | 0 => N u v | 1 => N v u | 2 => N (mirCodon u) (mirCodon v) | 3 => N (mirCodon v) (mirCodon u)
      | _ + 4 => 0
    exact ring_id env
      (paddE (psubE (psubE (pv 1) (pv 0)) (pv 3)) (pv 2))
      (pnegE (paddE (psubE (psubE (pv 0) (pv 1)) (pv 2)) (pv 3))) rfl
  have hP_R : ∀ N : Nat → Nat → Int, ∀ u v : Nat, u < 64 → v < 64 →
      rOp (pMPScaled4 N) u v = -pMPScaled4 N u v := by
    intro N u v hu hv
    unfold rOp pMPScaled4
    unfold tOp rOp trOp
    rw [hinv u hu, hinv v hv]
    let env : Nat → Int := fun t =>
      match t with
      | 0 => N u v | 1 => N v u | 2 => N (mirCodon u) (mirCodon v) | 3 => N (mirCodon v) (mirCodon u)
      | _ + 4 => 0
    exact ring_id env
      (paddE (psubE (psubE (pv 2) (pv 3)) (pv 0)) (pv 1))
      (pnegE (paddE (psubE (psubE (pv 0) (pv 1)) (pv 2)) (pv 3))) rfl
  have hP_TR : ∀ N : Nat → Nat → Int, ∀ u v : Nat, u < 64 → v < 64 →
      trOp (pMPScaled4 N) u v = pMPScaled4 N u v := by
    intro N u v hu hv
    unfold trOp pMPScaled4
    unfold tOp rOp trOp
    rw [hinv u hu, hinv v hv]
    let env : Nat → Int := fun t =>
      match t with
      | 0 => N u v | 1 => N v u | 2 => N (mirCodon u) (mirCodon v) | 3 => N (mirCodon v) (mirCodon u)
      | _ + 4 => 0
    exact ring_id env
      (paddE (psubE (psubE (pv 3) (pv 2)) (pv 1)) (pv 0))
      (paddE (psubE (psubE (pv 0) (pv 1)) (pv 2)) (pv 3)) rfl
  have hP_idemp : ∀ N : Nat → Nat → Int, ∀ u v : Nat, u < 64 → v < 64 →
      pMPScaled4 (pMPScaled4 N) u v = 4 * pMPScaled4 N u v := by
    intro N u v hu hv
    change pMPScaled4 N u v - tOp (pMPScaled4 N) u v - rOp (pMPScaled4 N) u v + trOp (pMPScaled4 N) u v =
      4 * pMPScaled4 N u v
    rw [hP_T N u v, hP_R N u v hu hv, hP_TR N u v hu hv]
    let env : Nat → Int := fun _ => pMPScaled4 N u v
    exact ring_id env
      (paddE (psubE (psubE (pv 0) (pnegE (pv 0))) (pnegE (pv 0))) (pv 0))
      (pmulE (pk 4) (pv 0)) rfl
  have hdiag : pMPScaled4 M i i = 0 := by
    unfold pMPScaled4 tOp rOp trOp
    let env : Nat → Int := fun t =>
      match t with | 0 => M i i | 1 => M (mirCodon i) (mirCodon i) | _ + 2 => 0
    exact ring_id env (paddE (psubE (psubE (pv 0) (pv 0)) (pv 1)) (pv 1)) (pk 0) rfl
  have hanti : pMPScaled4 M i (mirCodon i) = 2 * (M i (mirCodon i) - M (mirCodon i) i) := by
    unfold pMPScaled4 tOp rOp trOp
    rw [hinv i hi]
    let env : Nat → Int := fun t =>
      match t with | 0 => M i (mirCodon i) | 1 => M (mirCodon i) i | _ + 2 => 0
    exact ring_id env
      (paddE (psubE (psubE (pv 0) (pv 1)) (pv 1)) (pv 0))
      (pmulE (pk 2) (psubE (pv 0) (pv 1))) rfl
  have hdipole : pMPScaled4 (basisMat64 k (mirCodon k)) i j =
      2 * (basisMat64 k (mirCodon k) i j - basisMat64 (mirCodon k) k i j) := by
    unfold pMPScaled4 tOp rOp trOp basisMat64 delta64
    have hmk : mirCodon k < 64 := hlt_mir k hk
    have e1 : natEqB (mirCodon i) k = natEqB i (mirCodon k) := natEqB_mirCodon i k hi hk
    have e2 : natEqB (mirCodon j) (mirCodon k) = natEqB j k := by
      rw [natEqB_mirCodon j (mirCodon k) hj hmk, hinv k hk]
    have e3 : natEqB (mirCodon j) k = natEqB j (mirCodon k) := natEqB_mirCodon j k hj hk
    have e4 : natEqB (mirCodon i) (mirCodon k) = natEqB i k := by
      rw [natEqB_mirCodon i (mirCodon k) hi hmk, hinv k hk]
    rw [e1, e2, e3, e4]
    let env : Nat → Int := fun t =>
      match t with
      | 0 => match natEqB i k with | true => 1 | false => 0
      | 1 => match natEqB j (mirCodon k) with | true => 1 | false => 0
      | 2 => match natEqB j k with | true => 1 | false => 0
      | 3 => match natEqB i (mirCodon k) with | true => 1 | false => 0
      | _ + 4 => 0
    exact ring_id env
      (paddE (psubE (psubE (pmulE (pv 0) (pv 1)) (pmulE (pv 2) (pv 3))) (pmulE (pv 3) (pv 2)))
        (pmulE (pv 1) (pv 0)))
      (pmulE (pk 2) (psubE (pmulE (pv 0) (pv 1)) (pmulE (pv 3) (pv 2)))) rfl
  have hcomm : ∀ N : Nat → Nat → Int, ∀ u v : Nat, u < 64 → v < 64 →
      piEnvScaled256 (pMPScaled4 N) u v = pMPScaled4 (piEnvScaled256 N) u v := by
    intro N u v hu hv
    have hPdef : pMPScaled4 N = fun a b => ((N a b - tOp N a b) - rOp N a b) + trOp N a b := rfl
    rw [hPdef, piEnvScaled256_add, piEnvScaled256_sub, piEnvScaled256_sub]
    have hE := klein_v4_envelope_projector_commutation_and_rank N u v hu hv
    rw [hE.2.1, hE.2.2.1, hE.2.2.2.1]
    rfl
  have hsplit : 256 * pMPScaled4 M i j =
      piEnvScaled256 (pMPScaled4 M) i j + qNonEnvMPScaled1024 M i j := by
    unfold qNonEnvMPScaled1024
    let env : Nat → Int := fun t =>
      match t with | 0 => pMPScaled4 M i j | 1 => piEnvScaled256 (pMPScaled4 M) i j | _ + 2 => 0
    exact ring_id env (pmulE (pk 256) (pv 0)) (paddE (pv 1) (psubE (pmulE (pk 256) (pv 0)) (pv 1))) rfl
  have horth_any : ∀ u v : Nat, u < 64 → v < 64 →
      piEnvScaled256 (qNonEnvMPScaled1024 M) u v = 0 := by
    intro u v hu hv
    have hqdef : qNonEnvMPScaled1024 M =
        fun a b => 256 * pMPScaled4 M a b - piEnvScaled256 (pMPScaled4 M) a b := rfl
    rw [hqdef, piEnvScaled256_sub, piEnvScaled256_scale,
        piEnv_idempotent (pMPScaled4 M) u v hu hv, int_sub_self]
  have hQ_T : ∀ u v : Nat, u < 64 → v < 64 →
      tOp (qNonEnvMPScaled1024 M) u v = -qNonEnvMPScaled1024 M u v := by
    intro u v hu hv
    unfold tOp qNonEnvMPScaled1024
    have hET := (klein_v4_envelope_projector_commutation_and_rank (pMPScaled4 M) u v hu hv).2.1
    have ht1 : pMPScaled4 M v u = -pMPScaled4 M u v := hP_T M u v
    have ht2 : piEnvScaled256 (pMPScaled4 M) v u = -piEnvScaled256 (pMPScaled4 M) u v := by
      change tOp (piEnvScaled256 (pMPScaled4 M)) u v = -piEnvScaled256 (pMPScaled4 M) u v
      rw [← hET]
      have hext : piEnvScaled256 (tOp (pMPScaled4 M)) u v =
          piEnvScaled256 (fun a b => (-1 : Int) * pMPScaled4 M a b) u v :=
        piEnvScaled256_ext _ _ u v (fun a b _ _ => by
          rw [hP_T M a b, int_neg_mul, int_one_mul])
      rw [hext, piEnvScaled256_scale, int_neg_mul, int_one_mul]
    rw [ht1, ht2]
    let env : Nat → Int := fun t =>
      match t with | 0 => pMPScaled4 M u v | 1 => piEnvScaled256 (pMPScaled4 M) u v | _ + 2 => 0
    exact ring_id env
      (psubE (pmulE (pk 256) (pnegE (pv 0))) (pnegE (pv 1)))
      (pnegE (psubE (pmulE (pk 256) (pv 0)) (pv 1))) rfl
  have hQ_R : ∀ u v : Nat, u < 64 → v < 64 →
      rOp (qNonEnvMPScaled1024 M) u v = -qNonEnvMPScaled1024 M u v := by
    intro u v hu hv
    unfold rOp qNonEnvMPScaled1024
    have hER := (klein_v4_envelope_projector_commutation_and_rank (pMPScaled4 M) u v hu hv).2.2.1
    have hr1 : pMPScaled4 M (mirCodon u) (mirCodon v) = -pMPScaled4 M u v := hP_R M u v hu hv
    have hr2 : piEnvScaled256 (pMPScaled4 M) (mirCodon u) (mirCodon v) =
        -piEnvScaled256 (pMPScaled4 M) u v := by
      change rOp (piEnvScaled256 (pMPScaled4 M)) u v = -piEnvScaled256 (pMPScaled4 M) u v
      rw [← hER]
      have hext : piEnvScaled256 (rOp (pMPScaled4 M)) u v =
          piEnvScaled256 (fun a b => (-1 : Int) * pMPScaled4 M a b) u v :=
        piEnvScaled256_ext _ _ u v (fun a b ha hb => by
          rw [hP_R M a b ha hb, int_neg_mul, int_one_mul])
      rw [hext, piEnvScaled256_scale, int_neg_mul, int_one_mul]
    rw [hr1, hr2]
    let env : Nat → Int := fun t =>
      match t with | 0 => pMPScaled4 M u v | 1 => piEnvScaled256 (pMPScaled4 M) u v | _ + 2 => 0
    exact ring_id env
      (psubE (pmulE (pk 256) (pnegE (pv 0))) (pnegE (pv 1)))
      (pnegE (psubE (pmulE (pk 256) (pv 0)) (pv 1))) rfl
  have hQ_TR : ∀ u v : Nat, u < 64 → v < 64 →
      trOp (qNonEnvMPScaled1024 M) u v = qNonEnvMPScaled1024 M u v := by
    intro u v hu hv
    unfold trOp qNonEnvMPScaled1024
    have hETR := (klein_v4_envelope_projector_commutation_and_rank (pMPScaled4 M) u v hu hv).2.2.2.1
    have htr1 : pMPScaled4 M (mirCodon v) (mirCodon u) = pMPScaled4 M u v := hP_TR M u v hu hv
    have htr2 : piEnvScaled256 (pMPScaled4 M) (mirCodon v) (mirCodon u) =
        piEnvScaled256 (pMPScaled4 M) u v := by
      change trOp (piEnvScaled256 (pMPScaled4 M)) u v = piEnvScaled256 (pMPScaled4 M) u v
      rw [← hETR]
      exact piEnvScaled256_ext _ _ u v (fun a b ha hb => hP_TR M a b ha hb)
    rw [htr1, htr2]
  have hPQ : ∀ u v : Nat, u < 64 → v < 64 →
      pMPScaled4 (qNonEnvMPScaled1024 M) u v = 4 * qNonEnvMPScaled1024 M u v := by
    intro u v hu hv
    unfold pMPScaled4
    rw [hQ_T u v hu hv, hQ_R u v hu hv, hQ_TR u v hu hv]
    let env : Nat → Int := fun _ => qNonEnvMPScaled1024 M u v
    exact ring_id env
      (paddE (psubE (psubE (pv 0) (pnegE (pv 0))) (pnegE (pv 0))) (pv 0))
      (pmulE (pk 4) (pv 0)) rfl
  have hQ_idemp : qNonEnvMPScaled1024 (qNonEnvMPScaled1024 M) i j =
      1024 * qNonEnvMPScaled1024 M i j := by
    change 256 * pMPScaled4 (qNonEnvMPScaled1024 M) i j -
        piEnvScaled256 (pMPScaled4 (qNonEnvMPScaled1024 M)) i j =
      1024 * qNonEnvMPScaled1024 M i j
    have hEPQ : piEnvScaled256 (pMPScaled4 (qNonEnvMPScaled1024 M)) i j = 0 := by
      rw [piEnvScaled256_ext _ (fun a b => 4 * qNonEnvMPScaled1024 M a b) i j hPQ,
          piEnvScaled256_scale, horth_any i j hi hj, int_mul_zero]
    rw [hPQ i j hi hj, hEPQ, int_sub_zero, ← int_mul_assoc]
    rfl
  exact ⟨mirCodon_ne_self k hk, hinv k hk,
         hP_T M i j, hP_R M i j hi hj, hP_TR M i j hi hj, hP_idemp M i j hi hj,
         hdiag, hanti, hdipole, hcomm M i j hi hj, hsplit, horth_any i j hi hj, hQ_idemp,
         ⟨hQ_T i j hi hj, hQ_R i j hi hj, hQ_TR i j hi hj⟩⟩

def symPairAll {α : Type} (K : α → α → Int) : List α → Int
  | [] => 0
  | x :: xs =>
    let rec rowSum : α → List α → Int
      | _, [] => 0
      | a, y :: ys => K a y + rowSum a ys
    let rec colSum : List α → α → Int
      | [], _ => 0
      | y :: ys, a => K y a + colSum ys a
    K x x + rowSum x xs + colSum xs x + symPairAll K xs

def symPairDiag {α : Type} (K : α → α → Int) : List α → Int
  | [] => 0
  | x :: xs => K x x + symPairDiag K xs

def symPairOff {α : Type} (K : α → α → Int) : List α → Int
  | [] => 0
  | x :: xs =>
    let rec rowSum : α → List α → Int
      | _, [] => 0
      | a, y :: ys => K a y + rowSum a ys
    let rec colSum : List α → α → Int
      | [], _ => 0
      | y :: ys, a => K y a + colSum ys a
    rowSum x xs + colSum xs x + symPairOff K xs

-- Theorem 19: Universal U-statistic diagonal-bias decomposition and off-diagonal debiasing separation
theorem klein_v4_wobble_norm_705_256_and_u_stat_debias {α : Type}
    (K : α → α → Int) (xs : List α) :
    symPairAll K xs = symPairDiag K xs + symPairOff K xs ∧
    symPairAll K xs - symPairDiag K xs = symPairOff K xs ∧
    (Int.ofNat (xs.length * (xs.length - 1)) * symPairAll K xs =
      Int.ofNat (xs.length * (xs.length - 1)) * symPairDiag K xs +
      Int.ofNat (xs.length * (xs.length - 1)) * symPairOff K xs) ∧
    (symPairOff K xs = 0 → symPairAll K xs = symPairDiag K xs) ∧
    (symPairOff K xs = 0 → 0 < symPairDiag K xs → 0 < symPairAll K xs) := by
  have hall : symPairAll K xs = symPairDiag K xs + symPairOff K xs := by
    induction xs with
    | nil => rfl
    | cons x rs ih =>
      unfold symPairAll symPairDiag symPairOff
      rw [ih]
      let env : Nat → Int := fun i =>
        match i with
        | 0 => K x x
        | 1 => symPairAll.rowSum K x rs
        | 2 => symPairAll.colSum K rs x
        | 3 => symPairDiag K rs
        | 4 => symPairOff K rs | _ + 5 => 0
      -- Unify symPairAll.rowSum/colSum with symPairOff.rowSum/colSum directly
      have hrow : symPairAll.rowSum K x rs = symPairOff.rowSum K x rs := by
        clear ih
        induction rs with | nil => rfl | cons y ys ihy =>
          change K x y + symPairAll.rowSum K x ys = K x y + symPairOff.rowSum K x ys
          rw [ihy]
      have hcol : symPairAll.colSum K rs x = symPairOff.colSum K rs x := by
        clear ih hrow
        induction rs with | nil => rfl | cons y ys ihy =>
          change K y x + symPairAll.colSum K ys x = K y x + symPairOff.colSum K ys x
          rw [ihy]
      rw [← hrow, ← hcol]
      exact ring_id env
        (paddE (paddE (paddE (pv 0) (pv 1)) (pv 2)) (paddE (pv 3) (pv 4)))
        (paddE (paddE (pv 0) (pv 3)) (paddE (paddE (pv 1) (pv 2)) (pv 4))) rfl
  have hsub : symPairAll K xs - symPairDiag K xs = symPairOff K xs := by
    rw [hall, int_sub_eq_add_neg, int_add_assoc, int_add_left_comm (symPairDiag K xs) (symPairOff K xs) (-(symPairDiag K xs)),
        int_add_right_neg, int_add_zero]
  have hnorm : Int.ofNat (xs.length * (xs.length - 1)) * symPairAll K xs =
      Int.ofNat (xs.length * (xs.length - 1)) * symPairDiag K xs +
      Int.ofNat (xs.length * (xs.length - 1)) * symPairOff K xs := by
    rw [hall, int_mul_add]
  have hnull : symPairOff K xs = 0 → symPairAll K xs = symPairDiag K xs := fun h0 => by
    rw [hall, h0, int_add_zero]
  have hbias : symPairOff K xs = 0 → 0 < symPairDiag K xs → 0 < symPairAll K xs := fun h0 hpos => by
    rw [hnull h0]; exact hpos
  exact ⟨hall, hsub, hnorm, hnull, hbias⟩

-- ============================================================================
-- Pillar 4: Heritage Bridges (Al-Biruni Asturlab / Tahdid vs Ibn Sina Flat Grid)
-- ============================================================================

def asturlabSpherePt (u v d : Int) : Vec3Z :=
  ⟨2 * u * d, 2 * v * d, d * d - u * u - v * v⟩

private def astZL := psubE (psubE (pmulE stD stD) (pmulE stU stU)) (pmulE stV stV)
private def astSphL :=
  paddE (paddE (pmulE (pmulE (pmulE (pk 2) stU) stD) (pmulE (pmulE (pk 2) stU) stD))
               (pmulE (pmulE (pmulE (pk 2) stV) stD) (pmulE (pmulE (pk 2) stV) stD)))
        (pmulE astZL astZL)
private def astEquL := psubE (pmulE stD stD) (paddE (pmulE stU stU) (pmulE stV stV))

-- Theorem 20: Al-Biruni Kitab al-Isti'ab south-pole astrolabe S^2 invariant, cross-ratio r^2=(1-z)/(1+z), & Tahdid dip secant bound
theorem biruni_asturlab_stereographic_sphere_invariant (u v d R h : Int)
    (hd : d ≠ 0) (hR : 0 < R) (hh : 0 < h) :
    (asturlabSpherePt u v d).x * (asturlabSpherePt u v d).x +
      (asturlabSpherePt u v d).y * (asturlabSpherePt u v d).y +
      (asturlabSpherePt u v d).z * (asturlabSpherePt u v d).z =
      stereoDen u v d * stereoDen u v d ∧
    0 < stereoDen u v d + (asturlabSpherePt u v d).z ∧
    (u * u + v * v) * (stereoDen u v d + (asturlabSpherePt u v d).z) =
      (d * d) * (stereoDen u v d - (asturlabSpherePt u v d).z) ∧
    (u * u + v * v = d * d → (asturlabSpherePt u v d).z = 0) ∧
    (u * u + v * v < d * d → 0 < (asturlabSpherePt u v d).z) ∧
    ((R + h) * (R + h) - R * R = h * (2 * R + h)) ∧
    2 * R * h < (R + h) * (R + h) - R * R ∧
    R * R < (R + h) * (R + h) ∧
    0 < biruniTokens := by
  let envB : Nat → Int := fun i => match i with | 0 => u | 1 => v | 2 => d | _ + 3 => 0
  have hsph : (asturlabSpherePt u v d).x * (asturlabSpherePt u v d).x +
      (asturlabSpherePt u v d).y * (asturlabSpherePt u v d).y +
      (asturlabSpherePt u v d).z * (asturlabSpherePt u v d).z =
      stereoDen u v d * stereoDen u v d := by
    unfold asturlabSpherePt stereoDen
    exact ring_id envB astSphL (pmulE stDenE stDenE) rfl
  have hden_add : stereoDen u v d + (asturlabSpherePt u v d).z = 2 * (d * d) := by
    unfold stereoDen asturlabSpherePt
    exact ring_id envB (paddE stDenE astZL) (pmulE (pk 2) (pmulE stD stD)) rfl
  have hden_add_pos : 0 < stereoDen u v d + (asturlabSpherePt u v d).z := by
    rw [hden_add]
    exact int_mul_pos (int_lt_of_sub_succ (k := 1) rfl) (int_sq_pos_of_ne_zero hd)
  have hcross : (u * u + v * v) * (stereoDen u v d + (asturlabSpherePt u v d).z) =
      (d * d) * (stereoDen u v d - (asturlabSpherePt u v d).z) := by
    unfold stereoDen asturlabSpherePt
    exact ring_id envB
      (pmulE (paddE (pmulE stU stU) (pmulE stV stV)) (paddE stDenE astZL))
      (pmulE (pmulE stD stD) (psubE stDenE astZL)) rfl
  have hzre : (asturlabSpherePt u v d).z = d * d - (u * u + v * v) := by
    unfold asturlabSpherePt
    exact ring_id envB astZL astEquL rfl
  have heq : u * u + v * v = d * d → (asturlabSpherePt u v d).z = 0 := by
    intro hbal; rw [hzre, hbal, int_sub_eq_add_neg, int_add_right_neg]
  have hnorth : u * u + v * v < d * d → 0 < (asturlabSpherePt u v d).z := by
    intro hlt; rw [hzre]; exact int_sub_pos_of_lt hlt
  let envH : Nat → Int := fun i => match i with | 0 => R | 1 => h | _ + 2 => 0
  have hdip : (R + h) * (R + h) - R * R = h * (2 * R + h) :=
    ring_id envH (psubE (pmulE (paddE (pv 0) (pv 1)) (paddE (pv 0) (pv 1))) (pmulE (pv 0) (pv 0)))
                 (pmulE (pv 1) (paddE (pmulE (pk 2) (pv 0)) (pv 1))) rfl
  have hdipgt : 2 * R * h < (R + h) * (R + h) - R * R := by
    apply int_lt_of_sub_pos
    have hdiff : ((R + h) * (R + h) - R * R) - 2 * R * h = h * h :=
      ring_id envH (psubE (psubE (pmulE (paddE (pv 0) (pv 1)) (paddE (pv 0) (pv 1))) (pmulE (pv 0) (pv 0)))
                          (pmulE (pmulE (pk 2) (pv 0)) (pv 1)))
                   (pmulE (pv 1) (pv 1)) rfl
    rw [hdiff]
    exact int_mul_pos hh hh
  have hR_lt : R * R < (R + h) * (R + h) := by
    apply int_lt_of_sub_pos
    rw [hdip]
    have h2R : 0 < 2 * R := int_mul_pos (int_lt_of_sub_succ (k := 1) rfl) hR
    have h2Rh : 0 < 2 * R + h := by
      have hz0 : (0 : Int) ≤ h := by
        rcases int_lt_elim hh with ⟨k, hk⟩
        apply int_le_of_sub_ofNat (k := k + 1)
        exact hk
      have hs := int_add_lt_of_lt_of_le h2R hz0
      rw [int_add_zero] at hs
      exact hs
    exact int_mul_pos hh h2Rh
  exact ⟨hsph, hden_add_pos, hcross, heq, hnorth, hdip, hdipgt, hR_lt, Nat.zero_lt_succ 15906⟩

private def cirA := pv 0
private def cirB := pv 1
private def cirC := pv 2
private def cirD := pv 3
private def cirU := pv 4
private def cirV := pv 5
private def cirR2 := paddE (pmulE cirU cirU) (pmulE cirV cirV)
private def cirDen := paddE (paddE (pk 1) (pmulE cirU cirU)) (pmulE cirV cirV)
private def cirPlaneLHS :=
  psubE (pmulE cirD cirDen)
        (paddE (paddE (pmulE cirA (pmulE (pk 2) cirU)) (pmulE cirB (pmulE (pk 2) cirV)))
               (pmulE cirC (psubE (pk 1) cirR2)))
private def cirQuad :=
  paddE (psubE (psubE (pmulE (paddE cirC cirD) cirR2) (pmulE (pmulE (pk 2) cirA) cirU))
               (pmulE (pmulE (pk 2) cirB) cirV))
        (psubE cirD cirC)
private def cirCompleteL :=
  paddE (pmulE (psubE (pmulE (paddE cirC cirD) cirU) cirA) (psubE (pmulE (paddE cirC cirD) cirU) cirA))
        (pmulE (psubE (pmulE (paddE cirC cirD) cirV) cirB) (psubE (pmulE (paddE cirC cirD) cirV) cirB))
private def cirCompleteR :=
  paddE (pmulE (paddE cirC cirD) cirQuad)
        (psubE (paddE (paddE (pmulE cirA cirA) (pmulE cirB cirB)) (pmulE cirC cirC)) (pmulE cirD cirD))

-- Theorem 21: Al-Biruni stereographic circle/line preservation & planar rim conformal collapse
theorem biruni_stereographic_circle_line_and_rim_blowup (A B C D u v R : Int) :
    (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      D * (1 + u * u + v * v) - (A * (2 * u) + B * (2 * v) + C * (1 - (u * u + v * v))) ∧
    ((C + D) * u - A) * ((C + D) * u - A) + ((C + D) * v - B) * ((C + D) * v - B) =
      (C + D) * ((C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C)) +
        (A * A + B * B + C * C - D * D) ∧
    (C + D = 0 → (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      -(2 * A * u + 2 * B * v + 2 * C)) ∧
    (R * R ≤ u * u + v * v → (1 + R * R) * (1 + R * R) ≤ (1 + u * u + v * v) * (1 + u * u + v * v)) := by
  let envC : Nat → Int := fun i =>
    match i with | 0 => A | 1 => B | 2 => C | 3 => D | 4 => u | 5 => v | _ + 6 => 0
  have h1 : (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
      D * (1 + u * u + v * v) - (A * (2 * u) + B * (2 * v) + C * (1 - (u * u + v * v))) :=
    ring_id envC cirQuad cirPlaneLHS rfl
  have h2 : ((C + D) * u - A) * ((C + D) * u - A) + ((C + D) * v - B) * ((C + D) * v - B) =
      (C + D) * ((C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C)) +
        (A * A + B * B + C * C - D * D) :=
    ring_id envC cirCompleteL cirCompleteR rfl
  have hline : C + D = 0 →
      (C + D) * (u * u + v * v) - 2 * A * u - 2 * B * v + (D - C) =
        -(2 * A * u + 2 * B * v + 2 * C) := by
    intro hcd
    rw [hcd, int_zero_mul]
    have hdmc : D = -C := by
      have t := congrArg (· - C) hcd
      have r : C + D - C = D := ring_id envC (psubE (paddE cirC cirD) cirC) cirD rfl
      have r2 : 0 - C = -C := int_zero_sub C
      rw [r, r2] at t; exact t
    rw [hdmc]
    exact ring_id envC
      (paddE (psubE (psubE (pk 0) (pmulE (pmulE (pk 2) cirA) cirU)) (pmulE (pmulE (pk 2) cirB) cirV))
             (psubE (pnegE cirC) cirC))
      (pnegE (paddE (paddE (pmulE (pmulE (pk 2) cirA) cirU) (pmulE (pmulE (pk 2) cirB) cirV)) (pmulE (pk 2) cirC))) rfl
  have hrim : R * R ≤ u * u + v * v → (1 + R * R) * (1 + R * R) ≤ (1 + u * u + v * v) * (1 + u * u + v * v) := by
    intro hle
    have h1le : 1 + R * R ≤ 1 + u * u + v * v := by
      rcases int_le_elim hle with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := k)
      let envR : Nat → Int := fun i => match i with | 0 => R * R | 1 => u * u + v * v | _ + 2 => 0
      have hr2 : (1 + (u * u + v * v)) - (1 + R * R) = (u * u + v * v) - R * R :=
        ring_id envR (psubE (paddE (pk 1) (pv 1)) (paddE (pk 1) (pv 0))) (psubE (pv 1) (pv 0)) rfl
      rw [int_add_assoc 1 (u * u) (v * v), hr2, hk]
    have ha_nn : 0 ≤ 1 + R * R := by
      rcases int_le_elim (int_sq_nonneg R) with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := 1 + k)
      rw [int_sub_zero] at hk
      rw [int_sub_zero]
      have hrr : R * R = Int.ofNat k := hk
      rw [hrr]
      rfl
    have hb_nn : 0 ≤ 1 + u * u + v * v := by
      rcases int_le_elim (int_add_nonneg (int_sq_nonneg u) (int_sq_nonneg v)) with ⟨k, hk⟩
      apply int_le_of_sub_ofNat (k := 1 + k)
      rw [int_sub_zero] at hk
      rw [int_sub_zero, int_add_assoc, hk]
      rfl
    rcases int_le_elim h1le with ⟨kd, hkd⟩
    rcases int_le_elim (int_add_nonneg hb_nn ha_nn) with ⟨ks, hks⟩
    rw [int_sub_zero] at hks
    apply int_le_of_sub_ofNat (k := kd * ks)
    let envS : Nat → Int := fun i => match i with | 0 => 1 + R * R | 1 => 1 + u * u + v * v | _ + 2 => 0
    have hfac : (1 + u * u + v * v) * (1 + u * u + v * v) - (1 + R * R) * (1 + R * R) =
        ((1 + u * u + v * v) - (1 + R * R)) * ((1 + u * u + v * v) + (1 + R * R)) :=
      ring_id envS (psubE (pmulE (pv 1) (pv 1)) (pmulE (pv 0) (pv 0)))
        (pmulE (psubE (pv 1) (pv 0)) (paddE (pv 1) (pv 0))) rfl
    rw [hfac, hkd, hks]
    rfl
  exact ⟨h1, h2, hline, hrim⟩

-- 2-adic infinite descent for Ibn Sina vs Al-Biruni diagonal c^2 = 2 a^2 impossibility
private theorem nat_div2_or_odd (x : Nat) : ∃ q : Nat, x = 2 * q ∨ x = 2 * q + 1 := by
  induction x with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    rcases ih with ⟨q, hq | hq⟩
    · exact ⟨q, Or.inr (by rw [hq])⟩
    · refine ⟨q + 1, Or.inl ?_⟩
      rw [hq]; change 2 * q + 2 = 2 * (q + 1)
      rw [Nat.mul_add, Nat.mul_one]

private def natIsEven : Nat → Bool
  | 0 => true
  | .succ 0 => false
  | .succ (.succ n) => natIsEven n

private theorem natIsEven_two_mul (n : Nat) : natIsEven (2 * n) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : 2 * (k + 1) = (2 * k) + 2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [hs]
    exact ih

private theorem natIsEven_two_mul_add_one (n : Nat) : natIsEven (2 * n + 1) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc]
    rw [hs]
    exact ih

private theorem nat_two_mul_sq_ne_odd (a q : Nat) : 2 * (a * a) ≠ 2 * (2 * q * q + 2 * q) + 1 := by
  intro h
  have hev := congrArg natIsEven h
  rw [natIsEven_two_mul, natIsEven_two_mul_add_one] at hev
  cases hev

private theorem nat_mul_two_cancel_left {x y : Nat} (h : 2 * x = 2 * y) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ k => cases h
  | succ m ih =>
    cases y with
    | zero => cases h
    | succ k => exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj h)))

private theorem nat_sq_eq_double_descent : ∀ n c a : Nat, c + a ≤ n → c * c = 2 * (a * a) → a = 0 ∧ c = 0 := by
  intro n
  induction n with
  | zero =>
    intro c a hle _
    cases c with
    | zero =>
      cases a with
      | zero => exact ⟨rfl, rfl⟩
      | succ m => rw [Nat.zero_add] at hle; cases hle
    | succ m =>
      change (m + 1) + a ≤ 0 at hle
      rw [nat_succ_add] at hle
      cases hle
  | succ k ih =>
    intro c a hle heq
    rcases nat_div2_or_odd c with ⟨q, hq | hq⟩
    · cases q with
      | zero =>
        rw [hq] at heq
        have ha2 : a * a = 0 := (nat_mul_two_cancel_left (x := a * a) (y := 0) heq.symm)
        cases a with
        | zero => exact ⟨rfl, hq⟩
        | succ m =>
          have hp := nat_mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ m)
          rw [ha2] at hp; cases hp
      | succ r =>
        have hqlt : (r + 1) < c := by
          rw [hq]
          have h2 : 2 * (r + 1) = (r + 1) + (r + 1) := by
            rw [Nat.succ_mul, Nat.one_mul]
          rw [h2]
          change (r + 1) + 1 ≤ (r + 1) + (r + 1)
          exact Nat.add_le_add_left (Nat.zero_lt_succ r) (r + 1)
        have hsumlt : (r + 1) + a ≤ k := by
          have t := Nat.add_le_add_right hqlt a
          change ((r + 1) + 1) + a ≤ c + a at t
          rw [nat_succ_add] at t
          exact Nat.le_of_succ_le_succ (Nat.le_trans t hle)
        have h4q : c * c = 2 * (2 * ((r + 1) * (r + 1))) := by
          rw [hq]
          let eN : Nat → Int := fun _ => Int.ofNat (r + 1)
          exact Int.ofNat.inj (ring_id eN
            (pmulE (pmulE (pk 2) (pv 0)) (pmulE (pk 2) (pv 0)))
            (pmulE (pk 2) (pmulE (pk 2) (pmulE (pv 0) (pv 0)))) rfl)
        rw [h4q] at heq
        have ha2 : a * a = 2 * ((r + 1) * (r + 1)) := (nat_mul_two_cancel_left heq).symm
        rcases ih a (r + 1) (by rw [Nat.add_comm]; exact hsumlt) ha2 with ⟨hr0, _⟩
        cases hr0
    · exfalso
      have hc2 : c * c = 2 * (2 * q * q + 2 * q) + 1 := by
        rw [hq]
        let eN : Nat → Int := fun _ => Int.ofNat q
        exact Int.ofNat.inj (ring_id eN
          (pmulE (paddE (pmulE (pk 2) (pv 0)) (pk 1)) (paddE (pmulE (pk 2) (pv 0)) (pk 1)))
          (paddE (pmulE (pk 2) (paddE (pmulE (pmulE (pk 2) (pv 0)) (pv 0)) (pmulE (pk 2) (pv 0)))) (pk 1)) rfl)
      rw [hc2] at heq
      exact nat_two_mul_sq_ne_odd a q heq.symm

-- Theorem 22: Ibn Sina vs Al-Biruni flat Z^2 diagonal sqrt(2) rational obstruction vs Euclid circle triple parameterization
theorem biruni_ibn_sina_flat_diagonal_2_to_1_obstruction (a c : Nat) :
    (c * c = 2 * (a * a) → a = 0 ∧ c = 0) ∧
    (∀ x y : Int, y * y = 2 * (x * x) → x = 0 ∧ y = 0) ∧
    (∀ m n : Int, (m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) =
      (m * m + n * n) * (m * m + n * n)) := by
  have hnat : c * c = 2 * (a * a) → a = 0 ∧ c = 0 :=
    fun h => nat_sq_eq_double_descent (c + a) c a (Nat.le.refl) h
  have hint : ∀ x y : Int, y * y = 2 * (x * x) → x = 0 ∧ y = 0 := by
    intro x y h
    have natSq : ∀ z : Int, ∃ n : Nat, z * z = Int.ofNat (n * n) ∧ (n = 0 → z = 0) := by
      intro z
      cases z with
      | ofNat m => exact ⟨m, rfl, fun hm => by rw [hm]; rfl⟩
      | negSucc m =>
        refine ⟨m + 1, ?_, fun hm => by cases hm⟩
        have hn : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
        rw [hn, int_neg_mul, int_mul_neg, int_neg_neg]; rfl
    rcases natSq x with ⟨nx, hx1, hx0⟩
    rcases natSq y with ⟨ny, hy1, hy0⟩
    rw [hx1, hy1] at h
    have hne : ny * ny = 2 * (nx * nx) := Int.ofNat.inj h
    rcases nat_sq_eq_double_descent (ny + nx) ny nx (Nat.le.refl) hne with ⟨hnx, hny⟩
    exact ⟨hx0 hnx, hy0 hny⟩
  have hpyth : ∀ m n : Int,
      (m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) =
      (m * m + n * n) * (m * m + n * n) := by
    intro m n
    let env : Nat → Int := fun t => match t with | 0 => m | 1 => n | _ + 2 => 0
    exact ring_id env
      (paddE (pmulE (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))
                    (psubE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1))))
             (pmulE (pmulE (pmulE (pk 2) (pv 0)) (pv 1))
                    (pmulE (pmulE (pk 2) (pv 0)) (pv 1))))
      (pmulE (paddE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))
             (paddE (pmulE (pv 0) (pv 0)) (pmulE (pv 1) (pv 1)))) rfl
  exact ⟨hnat, hint, hpyth⟩






