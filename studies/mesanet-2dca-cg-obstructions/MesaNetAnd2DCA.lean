/-
Pure-Init Lean 4.36.0 Formalization (CPU-Only):
Zero external imports (0 Mathlib, 0 Std), 0 sorry, 0 axioms, 0 native_decide,
0 bv_decide, 0 omega, 0 simp, 0 ac_rfl, 0 Classical.choice / propext / Quot.sound.
-/

namespace MesaNetAnd2DCA

-- ===========================================================================
-- Section 0: Cross-Bound Specification Constants
-- ===========================================================================

def lambdaMinNum : Nat := 1
def lambdaMinDen : Nat := 4
def bGammaNum : Nat := 399
def bGammaDen : Nat := 400
def cgTolEpsNum : Nat := 1
def cgTolEpsDen : Nat := 10000
def fixedCgSteps : Nat := 30
def minStepCutFactor : Nat := 2
def bf16MantissaBits : Nat := 7
def fp32MantissaBits : Nat := 23
def screamingMaxStepsT : Nat := 2000
def screamingKappaCap : Nat := 1601
def bug1EarlyDim : Nat := 4
def bug1Fixed30Dim : Nat := 32
def bimodalHeadCount : Nat := 16
def bimodalHeadDim : Nat := 32
def kdcaK : Nat := 2
def kdcaLayersT : Nat := 24
def kdcaStackSlots : Nat := 4
def grnV3XiDen : Nat := 5
def cuesRidgeRelDen : Nat := 20
def cochainAlphaDen : Nat := 16
def sfastGammaNum : Nat := 9
def sfastGammaDen : Nat := 10
def sfastEtaNum : Nat := 3
def sfastEtaDen : Nat := 20
def u8u8MaxN : Nat := 33025
def freivaldsPExp : Nat := 61
def kashiContractionLDen : Nat := 625

-- ===========================================================================
-- Section 1: Pure-Init Nat, Int, and Rational Field Q (Zero Axioms)
-- ===========================================================================

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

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

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_mul_right_comm (a b c : Nat) : (a * b) * c = (a * c) * b := by
  rw [nat_mul_assoc, Nat.mul_comm b c, ← nat_mul_assoc]

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    rename_i m _
    refine ⟨k + 1, ?_⟩
    change m + 1 = a + (k + 1)
    rw [hk, Nat.add_assoc]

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

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nat_exists_add_of_le ha with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have ha' : a = ka + 1 := by rw [hka, Nat.add_comm]
  have hb' : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [ha', hb', Nat.mul_add, Nat.mul_one]
  exact Nat.zero_lt_succ _

private theorem nat_mul_eq_zero_elim {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a' =>
    cases b with
    | zero => exact Or.inr rfl
    | succ b' =>
      exfalso
      have hp : 0 < (a' + 1) * (b' + 1) := nat_mul_pos (Nat.zero_lt_succ a') (Nat.zero_lt_succ b')
      rw [h] at hp
      exact Nat.not_lt_zero 0 hp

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
  | ofNat _ => exact ofPair_zero_right _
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
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), nat_add_left_comm 1 k2 1, Nat.add_assoc, Nat.add_assoc]

private theorem ofPair_add_canon_mixed (k1 k2 : Nat) :
    ofPair k1 0 + ofPair 0 (k2 + 1) = ofPair k1 (k2 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

private theorem ofPair_add_canon_mixed2 (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair k2 0 = ofPair k2 (k1 + 1) := by
  rw [ofPair_zero_left, ofPair_zero_right]; rfl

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
      rw [hk1, hk2, ← Nat.add_assoc a d k2, Nat.add_assoc (a + d) k2 (k1 + 1),
          Nat.add_comm k2 (k1 + 1), ← Nat.add_assoc (a + d) (k1 + 1) k2,
          Nat.add_comm _ k2, Nat.add_assoc a d (k1 + 1), Nat.add_comm d (k1 + 1),
          ← Nat.add_assoc a (k1 + 1) d])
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

private theorem int_add_4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, int_add_left_comm b c d, ← int_add_assoc]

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

private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg, ofPair_neg, ofPair_neg, ofPair_add]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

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

private theorem int_mul_zero (x : Int) : x * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm, int_zero_mul]

private theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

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

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [int_mul_assoc, int_mul_comm b c, ← int_mul_assoc]

private theorem int_mul_4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [int_mul_assoc, int_mul_left_comm b c d, ← int_mul_assoc]

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [int_sub_add_cancel, int_zero_add] at h1
  exact h1

private theorem int_ofNat_zero : Int.ofNat 0 = (0 : Int) := rfl
private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_nonneg_exists {x : Int} (h : Int.NonNeg x) : ∃ n : Nat, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

private theorem int_le_iff_exists {a b : Int} (h : a ≤ b) : ∃ k : Nat, b = a + Int.ofNat k := by
  rcases int_nonneg_exists h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : (b - a) + a = Int.ofNat k + a := congrArg (· + a) hk
  rw [int_sub_add_cancel, int_add_comm] at h1
  exact h1

private theorem int_le_of_exists {a b : Int} {k : Nat} (h : b = a + Int.ofNat k) : a ≤ b := by
  show Int.NonNeg (b - a)
  have hsub : b - a = Int.ofNat k := by
    rw [h, int_sub_eq_add_neg, int_add_assoc, int_add_comm (Int.ofNat k) (-a), ← int_add_assoc, int_add_right_neg, int_zero_add]
  rw [hsub]
  exact Int.NonNeg.mk k

private theorem int_lt_iff_exists {a b : Int} (h : a < b) : ∃ k : Nat, b = a + Int.ofNat (k + 1) := by
  rcases int_le_iff_exists h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, int_add_assoc, int_add_comm (1 : Int) (Int.ofNat k)]
  rfl

private theorem int_lt_of_exists {a b : Int} {k : Nat} (h : b = a + Int.ofNat (k + 1)) : a < b := by
  apply int_le_of_exists (k := k)
  rw [h, int_add_assoc]
  have h1 : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) := by rw [int_add_comm]; rfl
  rw [h1]

private theorem int_le_refl (a : Int) : a ≤ a :=
  int_le_of_exists (k := 0) (int_add_zero a).symm

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_lt_iff_exists h with ⟨k, hk⟩
  exact int_le_of_exists hk

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hbc with ⟨k2, rfl⟩
  exact int_le_of_exists (k := k1 + k2) (by rw [int_add_assoc, int_ofNat_add])

private theorem int_le_lt_trans {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_lt_iff_exists hbc with ⟨k2, rfl⟩
  exact int_lt_of_exists (k := k1 + k2) (by
    rw [int_add_assoc, ← int_ofNat_add, Nat.add_assoc, Nat.add_comm k2 1, ← Nat.add_assoc])

private theorem int_lt_le_trans {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rcases int_lt_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hbc with ⟨k2, rfl⟩
  exact int_lt_of_exists (k := k1 + k2) (by
    rw [int_add_assoc, ← int_ofNat_add, Nat.add_assoc, Nat.add_comm 1 k2, ← Nat.add_assoc])

private theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c :=
  int_lt_le_trans hab (int_le_of_lt hbc)

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hcd with ⟨k2, rfl⟩
  exact int_le_of_exists (k := k1 + k2) (by rw [int_add_4, int_ofNat_add])

private theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  rcases int_le_iff_exists h with ⟨k, rfl⟩
  exact int_le_of_exists (k := k) (by
    rw [int_neg_add, int_add_comm (-a) (-Int.ofNat k), int_add_assoc, int_add_comm (-a) (Int.ofNat k), ← int_add_assoc, int_add_left_neg, int_zero_add])

private theorem int_neg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  rcases int_lt_iff_exists h with ⟨k, rfl⟩
  exact int_lt_of_exists (k := k) (by
    rw [int_neg_add, int_add_comm (-a) (-Int.ofNat (k + 1)), int_add_assoc, int_add_comm (-a) (Int.ofNat (k + 1)), ← int_add_assoc, int_add_left_neg, int_zero_add])

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hc with ⟨k2, rfl⟩
  rw [int_zero_add]
  exact int_le_of_exists (k := k1 * k2) (by rw [int_add_mul, int_ofNat_mul])

private theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  rw [int_mul_comm c a, int_mul_comm c b]
  exact int_mul_le_mul_of_nonneg_right hab hc

private theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rcases int_lt_iff_exists hab with ⟨k1, rfl⟩
  rcases int_lt_iff_exists hc with ⟨k2, hk2⟩
  rw [int_zero_add] at hk2
  rw [hk2]
  have hprod : (k1 + 1) * (k2 + 1) = k1 * k2 + k1 + k2 + 1 := by
    rw [nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  exact int_lt_of_exists (k := k1 * k2 + k1 + k2) (by rw [int_add_mul, ← int_ofNat_mul, hprod])

private theorem int_mul_lt_mul_of_pos_left {a b c : Int} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  rw [int_mul_comm c a, int_mul_comm c b]
  exact int_mul_lt_mul_of_pos_right hab hc

private theorem int_not_lt_and_ge {a b : Int} (hlt : a < b) (hle : b ≤ a) : False := by
  have h : a < a := int_lt_le_trans hlt hle
  rcases int_lt_iff_exists h with ⟨k, hk⟩
  have h1 : a - a = (a + Int.ofNat (k + 1)) - a := congrArg (· - a) hk
  rw [int_sub_self, int_sub_eq_add_neg, int_add_assoc, int_add_comm (Int.ofNat (k + 1)) (-a), ← int_add_assoc, int_add_right_neg, int_zero_add] at h1
  exact Nat.noConfusion (Int.ofNat.inj h1.symm)

private theorem int_le_antisymm {a b : Int} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rcases int_le_iff_exists hab with ⟨k1, hk1⟩
  rcases int_le_iff_exists hba with ⟨k2, hk2⟩
  have hloop : a = a + Int.ofNat (k1 + k2) := by
    rw [hk1, int_add_assoc, ← int_ofNat_add] at hk2
    exact hk2
  have hs : a - a = (a + Int.ofNat (k1 + k2)) - a := congrArg (· - a) hloop
  rw [int_sub_self, int_sub_eq_add_neg, int_add_assoc, int_add_comm (Int.ofNat (k1 + k2)) (-a), ← int_add_assoc, int_add_right_neg, int_zero_add] at hs
  have hsum : k1 + k2 = 0 := (Int.ofNat.inj hs).symm
  cases k1 with
  | zero => rw [hk1, int_ofNat_zero, int_add_zero]
  | succ m =>
    exfalso
    rw [nat_succ_add] at hsum
    exact Nat.noConfusion hsum

private theorem int_le_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases hd : b - a with
  | ofNat n =>
    refine Or.inl ?_
    show Int.NonNeg (b - a)
    rw [hd]
    exact Int.NonNeg.mk n
  | negSucc n =>
    refine Or.inr ?_
    show Int.NonNeg (a - b)
    have hneg : a - b = -(b - a) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm]
    rw [hneg, hd]
    exact Int.NonNeg.mk (n + 1)

private theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  cases hd : b - a with
  | ofNat n =>
    cases n with
    | zero =>
      refine Or.inr ?_
      rw [int_ofNat_zero] at hd
      have heq : b = a := int_eq_of_sub_eq_zero hd
      rw [heq]; exact int_le_refl a
    | succ m =>
      refine Or.inl ?_
      apply int_lt_of_exists (k := m)
      have h1 : (b - a) + a = Int.ofNat (m + 1) + a := congrArg (· + a) hd
      rw [int_sub_add_cancel, int_add_comm] at h1
      exact h1
  | negSucc n =>
    refine Or.inr ?_
    show Int.NonNeg (a - b)
    have hneg : a - b = -(b - a) := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm]
    rw [hneg, hd]
    exact Int.NonNeg.mk (n + 1)

private theorem int_eq_of_mul_pos_right {a b c : Int} (hc : 0 < c) (heq : a * c = b * c) : a = b := by
  rcases int_lt_iff_exists hc with ⟨k, hk⟩
  rw [int_zero_add] at hk
  have hsub : (a - b) * Int.ofNat (k + 1) = 0 := by
    rw [int_sub_mul, ← hk, heq, int_sub_self]
  cases hd : a - b with
  | ofNat m =>
    rw [hd] at hsub
    change Int.ofNat (m * (k + 1)) = 0 at hsub
    have hm : m * (k + 1) = 0 := Int.ofNat.inj hsub
    rcases nat_mul_eq_zero_elim hm with hm0 | hk0
    · rw [hm0, int_ofNat_zero] at hd
      exact int_eq_of_sub_eq_zero hd
    · exact Nat.noConfusion hk0
  | negSucc m =>
    exfalso
    rw [hd] at hsub
    have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
    rw [hneg, int_neg_mul] at hsub
    change -(Int.ofNat ((m + 1) * (k + 1))) = 0 at hsub
    have hpos : (0 : Int) < Int.ofNat ((m + 1) * (k + 1)) := by
      have hp := nat_mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ k)
      rcases nat_exists_add_of_le hp with ⟨r, hr⟩
      have hr' : (m + 1) * (k + 1) = r + 1 := by rw [hr, Nat.add_comm]
      exact int_lt_of_exists (k := r) (by rw [int_zero_add, hr'])
    have hneg_lt : -(Int.ofNat ((m + 1) * (k + 1))) < 0 := by
      have := int_neg_lt_neg hpos
      rw [int_neg_zero] at this
      exact this
    rw [hsub] at hneg_lt
    exact int_not_lt_and_ge hneg_lt (int_le_refl 0)

private theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (hle : a * c ≤ b * c) : a ≤ b := by
  rcases int_le_total a b with hab | hba
  · exact hab
  · have hge : b * c ≤ a * c := int_mul_le_mul_of_nonneg_right hba (int_le_of_lt hc)
    have heq : b * c = a * c := int_le_antisymm hge hle
    have habeq : b = a := int_eq_of_mul_pos_right hc heq
    rw [habeq]
    exact int_le_refl a

private theorem int_lt_of_mul_pos_right {a b c : Int} (hc : 0 < c) (hlt : a * c < b * c) : a < b := by
  rcases int_lt_or_ge a b with hab | hba
  · exact hab
  · exfalso
    have hge : b * c ≤ a * c := int_mul_le_mul_of_nonneg_right hba (int_le_of_lt hc)
    exact int_not_lt_and_ge hlt hge

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := int_mul_le_mul_of_nonneg_right ha hb
  rw [int_zero_mul] at h
  exact h

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := int_mul_lt_mul_of_pos_right ha hb
  rw [int_zero_mul] at h
  exact h

private theorem int_sq_nonneg (a : Int) : (0 : Int) ≤ a * a := by
  rcases int_le_total 0 a with ha | ha
  · exact int_mul_nonneg ha ha
  · have hna : 0 ≤ -a := by
      have h := int_neg_le_neg ha
      rw [int_neg_zero] at h
      exact h
    have h := int_mul_nonneg hna hna
    rw [int_neg_mul, int_mul_neg, int_neg_neg] at h
    exact h

private theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : (0 : Int) < a * a := by
  rcases int_lt_or_ge 0 a with hpos | hle
  · exact int_mul_pos hpos hpos
  · rcases int_lt_or_ge a 0 with hneg | hge
    · have hna : 0 < -a := by
        have h := int_neg_lt_neg hneg
        rw [int_neg_zero] at h
        exact h
      have h := int_mul_pos hna hna
      rw [int_neg_mul, int_mul_neg, int_neg_neg] at h
      exact h
    · exfalso
      exact ha (int_le_antisymm hle hge)

-- Exact Rationals Q (denPred stores den - 1)
structure Q where
  num : Int
  denPred : Nat
  deriving DecidableEq, Repr

def Q.den (q : Q) : Int := Int.ofNat (q.denPred + 1)
def Q.ofInt (z : Int) : Q := ⟨z, 0⟩
def Q.ofNat (n : Nat) : Q := ⟨Int.ofNat n, 0⟩
def Q.zero : Q := Q.ofNat 0
def Q.one : Q := Q.ofNat 1
def Q.mkFrac (n : Int) (d : Nat) : Q := ⟨n, d - 1⟩

instance : Inhabited Q := ⟨Q.zero⟩

def Q.eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def Q.le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def Q.lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

def Q.add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩

def Q.neg (a : Q) : Q := ⟨-a.num, a.denPred⟩
def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

def Q.inv (a : Q) : Q :=
  match a.num with
  | Int.ofNat 0 => Q.zero
  | Int.ofNat (k + 1) => ⟨a.den, k⟩
  | Int.negSucc k => ⟨-a.den, k⟩

def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)
def Q.sq (a : Q) : Q := Q.mul a a

def Q.reduce (a : Q) : Q :=
  let d := a.denPred + 1
  let g := Nat.gcd a.num.natAbs d
  if 0 < g then ⟨a.num / Int.ofNat g, (d / g) - 1⟩ else a

def Q.addR (a b : Q) : Q := Q.reduce (Q.add a b)
def Q.subR (a b : Q) : Q := Q.reduce (Q.sub a b)
def Q.mulR (a b : Q) : Q := Q.reduce (Q.mul a b)
def Q.divR (a b : Q) : Q := Q.reduce (Q.div a b)

def Q.beq (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)
def Q.ble (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def Q.blt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

instance (a b : Q) : Decidable (Q.eqv a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (Q.le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (Q.lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

private theorem dec_eq_true_iff (P : Prop) (d : Decidable P) : @decide P d = true ↔ P := by
  cases d with
  | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => False.elim (Bool.noConfusion h), fun hp => False.elim (hn hp)⟩

private theorem dec_eq_false_iff (P : Prop) (d : Decidable P) : @decide P d = false ↔ ¬ P := by
  cases d with
  | isTrue hp => exact ⟨fun h => False.elim (Bool.noConfusion h), fun hn => False.elim (hn hp)⟩
  | isFalse hn => exact ⟨fun _ => hn, fun _ => rfl⟩

private theorem q_den_pos (a : Q) : (0 : Int) < a.den :=
  int_lt_of_exists (k := a.denPred) (int_zero_add _).symm

private theorem q_den_mul (a b : Q) :
    Q.den ⟨0, a.denPred * b.denPred + a.denPred + b.denPred⟩ = a.den * b.den := by
  change Int.ofNat (a.denPred * b.denPred + a.denPred + b.denPred + 1) =
         Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1)
  rw [← int_ofNat_mul]
  apply congrArg Int.ofNat
  rw [Nat.mul_add, nat_add_mul, nat_add_mul, Nat.one_mul, Nat.mul_one,
      Nat.add_assoc (a.denPred * b.denPred) b.denPred (a.denPred + 1),
      nat_add_left_comm b.denPred a.denPred 1,
      ← Nat.add_assoc (a.denPred * b.denPred) a.denPred (b.denPred + 1),
      ← Nat.add_assoc]

private theorem q_add_den (a b : Q) : (Q.add a b).den = a.den * b.den := q_den_mul a b
private theorem q_mul_den (a b : Q) : (Q.mul a b).den = a.den * b.den := q_den_mul a b
private theorem q_neg_den (a : Q) : (Q.neg a).den = a.den := rfl
private theorem q_one_den : Q.one.den = (1 : Int) := rfl
private theorem q_zero_den : Q.zero.den = (1 : Int) := rfl

private theorem q_eqv_refl (a : Q) : Q.eqv a a := rfl
private theorem q_eqv_symm {a b : Q} (h : Q.eqv a b) : Q.eqv b a := h.symm

private theorem q_eqv_trans {a b c : Q} (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  apply int_eq_of_mul_pos_right (q_den_pos b)
  calc
    (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm a.num c.den b.den
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm b.num a.den c.den
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm c.num b.den a.den

private theorem q_eqv_zero_iff (a : Q) : Q.eqv a Q.zero ↔ a.num = 0 := by
  constructor
  · intro h
    change a.num * (1 : Int) = (0 : Int) * a.den at h
    rw [int_mul_one, int_zero_mul] at h
    exact h
  · intro h
    change a.num * (1 : Int) = (0 : Int) * a.den
    rw [h, int_zero_mul, int_zero_mul]

private theorem q_le_refl (a : Q) : Q.le a a := int_le_refl _

private theorem q_le_trans {a b c : Q} (hab : Q.le a b) (hbc : b.le c) : a.le c := by
  apply int_le_of_mul_pos_right (q_den_pos b)
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    int_mul_le_mul_of_nonneg_right hab (int_le_of_lt (q_den_pos c))
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    int_mul_le_mul_of_nonneg_right hbc (int_le_of_lt (q_den_pos a))
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact int_le_trans h1 h2

private theorem q_le_lt_trans {a b c : Q} (hab : a.le b) (hbc : b.lt c) : a.lt c := by
  apply int_lt_of_mul_pos_right (q_den_pos b)
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    int_mul_le_mul_of_nonneg_right hab (int_le_of_lt (q_den_pos c))
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    int_mul_lt_mul_of_pos_right hbc (q_den_pos a)
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact int_le_lt_trans h1 h2

private theorem q_lt_le_trans {a b c : Q} (hab : a.lt b) (hbc : b.le c) : a.lt c := by
  apply int_lt_of_mul_pos_right (q_den_pos b)
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    int_mul_lt_mul_of_pos_right hab (q_den_pos c)
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    int_mul_le_mul_of_nonneg_right hbc (int_le_of_lt (q_den_pos a))
  rw [int_mul_right_comm a.num b.den c.den, int_mul_right_comm b.num a.den c.den] at h1
  rw [int_mul_right_comm c.num b.den a.den] at h2
  exact int_lt_le_trans h1 h2

private theorem q_lt_trans {a b c : Q} (hab : a.lt b) (hbc : b.lt c) : a.lt c :=
  q_lt_le_trans hab (int_le_of_lt hbc)

private theorem q_le_of_eqv {a b : Q} (h : Q.eqv a b) : Q.le a b := by
  unfold Q.le; rw [h]; exact int_le_refl _

private theorem q_le_of_lt {a b : Q} (h : Q.lt a b) : Q.le a b := int_le_of_lt h

private theorem q_not_lt_and_ge {a b : Q} (hlt : Q.lt a b) (hle : Q.le b a) : False :=
  int_not_lt_and_ge (q_lt_le_trans hlt hle) (int_le_refl _)

private theorem q_add_comm (a b : Q) : Q.eqv (Q.add a b) (Q.add b a) := by
  unfold Q.eqv
  rw [q_add_den a b, q_add_den b a]
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [int_add_comm (a.num * b.den) (b.num * a.den), int_mul_comm b.den a.den]

private theorem q_add_assoc (a b c : Q) : Q.eqv (Q.add (Q.add a b) c) (Q.add a (Q.add b c)) := by
  unfold Q.eqv
  rw [q_add_den (Q.add a b) c, q_add_den a (Q.add b c)]
  change ((Q.add a b).num * c.den + c.num * (Q.add a b).den) * (a.den * (Q.add b c).den) =
         (a.num * (Q.add b c).den + (Q.add b c).num * a.den) * ((Q.add a b).den * c.den)
  rw [q_add_den a b, q_add_den b c]
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
  rw [int_add_mul (a.num * b.den) (b.num * a.den) c.den,
      int_add_mul ((a.num * b.den) * c.den + (b.num * a.den) * c.den) (c.num * (a.den * b.den)) (a.den * (b.den * c.den)),
      int_add_mul ((a.num * b.den) * c.den) ((b.num * a.den) * c.den) (a.den * (b.den * c.den)),
      int_add_mul (a.num * (b.den * c.den)) ((b.num * c.den + c.num * b.den) * a.den) ((a.den * b.den) * c.den),
      int_add_mul (b.num * c.den) (c.num * b.den) a.den,
      int_add_mul ((b.num * c.den) * a.den) ((c.num * b.den) * a.den) ((a.den * b.den) * c.den),
      int_add_assoc]
  have t1 : ((a.num * b.den) * c.den) * (a.den * (b.den * c.den)) =
            (a.num * (b.den * c.den)) * ((a.den * b.den) * c.den) := by
    rw [int_mul_assoc a.num b.den c.den, int_mul_assoc a.den b.den c.den]
  have t2 : ((b.num * a.den) * c.den) * (a.den * (b.den * c.den)) =
            ((b.num * c.den) * a.den) * ((a.den * b.den) * c.den) := by
    rw [int_mul_right_comm b.num a.den c.den, int_mul_assoc a.den b.den c.den]
  have t3 : (c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
            ((c.num * b.den) * a.den) * ((a.den * b.den) * c.den) := by
    calc
      (c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
          = (c.num * (b.den * a.den)) * (a.den * (b.den * c.den)) :=
              congrArg (fun x => (c.num * x) * (a.den * (b.den * c.den))) (int_mul_comm a.den b.den)
      _ = ((c.num * b.den) * a.den) * ((a.den * b.den) * c.den) := by
              rw [int_mul_assoc c.num b.den a.den, int_mul_assoc a.den b.den c.den]
  rw [t1, t2, t3]

private theorem q_zero_add (a : Q) : Q.eqv (Q.add Q.zero a) a := by
  unfold Q.eqv
  rw [q_add_den Q.zero a, q_zero_den]
  change ((0 : Int) * a.den + a.num * (1 : Int)) * a.den = a.num * ((1 : Int) * a.den)
  rw [int_zero_mul, int_zero_add, int_mul_one, int_one_mul]

private theorem q_add_zero (a : Q) : Q.eqv (Q.add a Q.zero) a :=
  q_eqv_trans (q_add_comm a Q.zero) (q_zero_add a)

private theorem q_mul_comm (a b : Q) : Q.eqv (Q.mul a b) (Q.mul b a) := by
  unfold Q.eqv
  rw [q_mul_den a b, q_mul_den b a]
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [int_mul_comm a.num b.num, int_mul_comm b.den a.den]

private theorem q_mul_assoc (a b c : Q) : Q.eqv (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) := by
  unfold Q.eqv
  rw [q_mul_den (Q.mul a b) c, q_mul_den a b, q_mul_den a (Q.mul b c), q_mul_den b c]
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  rw [int_mul_assoc a.num b.num c.num, int_mul_assoc a.den b.den c.den]

private theorem q_one_mul (a : Q) : Q.eqv (Q.mul Q.one a) a := by
  unfold Q.eqv
  rw [q_mul_den Q.one a, q_one_den]
  change ((1 : Int) * a.num) * a.den = a.num * ((1 : Int) * a.den)
  rw [int_one_mul, int_one_mul]

private theorem q_mul_one (a : Q) : Q.eqv (Q.mul a Q.one) a :=
  q_eqv_trans (q_mul_comm a Q.one) (q_one_mul a)

private theorem q_zero_mul (a : Q) : Q.eqv (Q.mul Q.zero a) Q.zero := by
  unfold Q.eqv
  rw [q_mul_den Q.zero a, q_zero_den]
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 : Int) * a.den)
  rw [int_zero_mul, int_zero_mul, int_zero_mul]

private theorem q_mul_zero (a : Q) : Q.eqv (Q.mul a Q.zero) Q.zero :=
  q_eqv_trans (q_mul_comm a Q.zero) (q_zero_mul a)

private theorem q_mul_add (a b c : Q) : Q.eqv (Q.mul a (Q.add b c)) (Q.add (Q.mul a b) (Q.mul a c)) := by
  unfold Q.eqv
  rw [q_mul_den a (Q.add b c), q_add_den (Q.mul a b) (Q.mul a c)]
  change (a.num * (Q.add b c).num) * ((Q.mul a b).den * (Q.mul a c).den) =
         ((Q.mul a b).num * (Q.mul a c).den + (Q.mul a c).num * (Q.mul a b).den) * (a.den * (Q.add b c).den)
  rw [q_add_den b c, q_mul_den a b, q_mul_den a c]
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  rw [int_mul_add, int_add_mul, int_add_mul]
  have t1 : (a.num * (b.num * c.den)) * ((a.den * b.den) * (a.den * c.den)) =
            ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
    calc
      (a.num * (b.num * c.den)) * ((a.den * b.den) * (a.den * c.den))
          = ((a.num * b.num) * c.den) * ((a.den * c.den) * (a.den * b.den)) := by
              rw [← int_mul_assoc a.num b.num c.den, int_mul_comm (a.den * b.den) (a.den * c.den)]
      _ = ((a.num * b.num) * (a.den * c.den)) * (c.den * (a.den * b.den)) :=
              int_mul_4 (a.num * b.num) c.den (a.den * c.den) (a.den * b.den)
      _ = ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
              rw [int_mul_comm c.den (a.den * b.den), int_mul_assoc a.den b.den c.den]
  have t2 : (a.num * (c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
            ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
    calc
      (a.num * (c.num * b.den)) * ((a.den * b.den) * (a.den * c.den))
          = ((a.num * c.num) * b.den) * ((a.den * b.den) * (a.den * c.den)) := by
              rw [← int_mul_assoc a.num c.num b.den]
      _ = ((a.num * c.num) * (a.den * b.den)) * (b.den * (a.den * c.den)) :=
              int_mul_4 (a.num * c.num) b.den (a.den * b.den) (a.den * c.den)
      _ = ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
              rw [int_mul_left_comm b.den a.den c.den]
  rw [t1, t2]

private theorem q_add_mul (a b c : Q) : Q.eqv (Q.mul (Q.add a b) c) (Q.add (Q.mul a c) (Q.mul b c)) := by
  refine q_eqv_trans (q_mul_comm (Q.add a b) c) ?_
  refine q_eqv_trans (q_mul_add c a b) ?_
  unfold Q.eqv
  rw [q_add_den (Q.mul c a) (Q.mul c b), q_add_den (Q.mul a c) (Q.mul b c)]
  change ((Q.mul c a).num * (Q.mul c b).den + (Q.mul c b).num * (Q.mul c a).den) *
           ((Q.mul a c).den * (Q.mul b c).den) =
         ((Q.mul a c).num * (Q.mul b c).den + (Q.mul b c).num * (Q.mul a c).den) *
           ((Q.mul c a).den * (Q.mul c b).den)
  rw [q_mul_den c a, q_mul_den c b, q_mul_den a c, q_mul_den b c]
  change ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
           ((a.den * c.den) * (b.den * c.den)) =
         ((a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den)) *
           ((c.den * a.den) * (c.den * b.den))
  rw [int_mul_comm c.num a.num, int_mul_comm c.num b.num,
      int_mul_comm c.den b.den, int_mul_comm c.den a.den]

private theorem q_add_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.eqv (Q.add a1 b1) (Q.add a2 b2) := by
  unfold Q.eqv
  rw [q_add_den a1 b1, q_add_den a2 b2]
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [int_add_mul, int_add_mul]
  have t1 : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
    calc
      (a1.num * b1.den) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) :=
        int_mul_4 a1.num b1.den a2.den b2.den
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = (a2.num * b2.den) * (a1.den * b1.den) := by
        rw [int_mul_comm b1.den b2.den, int_mul_4 a2.num a1.den b2.den b1.den]
  have t2 : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
    calc
      (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [int_mul_comm a2.den b2.den, int_mul_4 b1.num a1.den b2.den a2.den]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = (b2.num * a2.den) * (a1.den * b1.den) := by
        rw [int_mul_comm a1.den a2.den, int_mul_4 b2.num b1.den a2.den a1.den, int_mul_comm b1.den a1.den]
  rw [t1, t2]

private theorem q_mul_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.eqv (Q.mul a1 b1) (Q.mul a2 b2) := by
  unfold Q.eqv
  rw [q_mul_den a1 b1, q_mul_den a2 b2]
  change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
  calc
    (a1.num * b1.num) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) :=
      int_mul_4 a1.num b1.num a2.den b2.den
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := int_mul_4 a2.num a1.den b2.num b1.den

private theorem q_neg_congr {a b : Q} (h : Q.eqv a b) : Q.eqv (Q.neg a) (Q.neg b) := by
  unfold Q.eqv
  rw [q_neg_den a, q_neg_den b]
  change (-a.num) * b.den = (-b.num) * a.den
  rw [int_neg_mul, int_neg_mul, h]

private theorem q_sub_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.eqv (Q.sub a1 b1) (Q.sub a2 b2) :=
  q_add_congr ha (q_neg_congr hb)

private theorem q_add_right_neg (a : Q) : Q.eqv (Q.add a (Q.neg a)) Q.zero := by
  unfold Q.eqv
  rw [q_add_den a (Q.neg a), q_neg_den a, q_zero_den]
  change (a.num * a.den + (-a.num) * a.den) * (1 : Int) = (0 : Int) * (a.den * a.den)
  rw [int_neg_mul, ← int_sub_eq_add_neg, int_sub_self, int_zero_mul, int_zero_mul]

private theorem q_add_left_neg (a : Q) : Q.eqv (Q.add (Q.neg a) a) Q.zero :=
  q_eqv_trans (q_add_comm (Q.neg a) a) (q_add_right_neg a)

private theorem q_sub_self (a : Q) : Q.eqv (Q.sub a a) Q.zero := q_add_right_neg a

private theorem q_neg_mul (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.neg (Q.mul a b)) := by
  unfold Q.eqv
  rw [q_mul_den (Q.neg a) b, q_neg_den (Q.mul a b), q_mul_den a b, q_neg_den a]
  change ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [int_neg_mul]

private theorem q_mul_neg (a b : Q) : Q.eqv (Q.mul a (Q.neg b)) (Q.neg (Q.mul a b)) := by
  refine q_eqv_trans (q_mul_comm a (Q.neg b)) ?_
  refine q_eqv_trans (q_neg_mul b a) ?_
  exact q_neg_congr (q_mul_comm b a)

private theorem q_neg_neg (a : Q) : Q.eqv (Q.neg (Q.neg a)) a := by
  unfold Q.eqv
  rw [q_neg_den (Q.neg a), q_neg_den a]
  change (-(-a.num)) * a.den = a.num * a.den
  rw [int_neg_neg]

private theorem q_neg_add (a b : Q) : Q.eqv (Q.neg (Q.add a b)) (Q.add (Q.neg a) (Q.neg b)) := by
  unfold Q.eqv
  rw [q_neg_den (Q.add a b), q_add_den a b, q_add_den (Q.neg a) (Q.neg b), q_neg_den a, q_neg_den b]
  change (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  rw [int_neg_add, int_neg_mul, int_neg_mul]

private theorem q_sub_add_cancel (a b : Q) : Q.eqv (Q.add (Q.sub a b) b) a := by
  refine q_eqv_trans (q_add_assoc a (Q.neg b) b) ?_
  refine q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_left_neg b)) ?_
  exact q_add_zero a

private theorem q_mul_sub (a b c : Q) : Q.eqv (Q.mul a (Q.sub b c)) (Q.sub (Q.mul a b) (Q.mul a c)) := by
  refine q_eqv_trans (q_mul_add a b (Q.neg c)) ?_
  exact q_add_congr (q_eqv_refl (Q.mul a b)) (q_mul_neg a c)

private theorem q_sub_mul (a b c : Q) : Q.eqv (Q.mul (Q.sub a b) c) (Q.sub (Q.mul a c) (Q.mul b c)) := by
  refine q_eqv_trans (q_add_mul a (Q.neg b) c) ?_
  exact q_add_congr (q_eqv_refl (Q.mul a c)) (q_neg_mul b c)

private theorem q_add_left_comm (a b c : Q) : Q.eqv (Q.add a (Q.add b c)) (Q.add b (Q.add a c)) := by
  refine q_eqv_trans (q_eqv_symm (q_add_assoc a b c)) ?_
  refine q_eqv_trans (q_add_congr (q_add_comm a b) (q_eqv_refl c)) ?_
  exact q_add_assoc b a c

private theorem q_add_4 (a b c d : Q) : Q.eqv (Q.add (Q.add a b) (Q.add c d)) (Q.add (Q.add a c) (Q.add b d)) := by
  refine q_eqv_trans (q_add_assoc a b (Q.add c d)) ?_
  refine q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_left_comm b c d)) ?_
  exact q_eqv_symm (q_add_assoc a c (Q.add b d))

private theorem q_mul_left_comm (a b c : Q) : Q.eqv (Q.mul a (Q.mul b c)) (Q.mul b (Q.mul a c)) := by
  refine q_eqv_trans (q_eqv_symm (q_mul_assoc a b c)) ?_
  refine q_eqv_trans (q_mul_congr (q_mul_comm a b) (q_eqv_refl c)) ?_
  exact q_mul_assoc b a c

private theorem q_mul_right_comm (a b c : Q) : Q.eqv (Q.mul (Q.mul a b) c) (Q.mul (Q.mul a c) b) := by
  refine q_eqv_trans (q_mul_assoc a b c) ?_
  refine q_eqv_trans (q_mul_congr (q_eqv_refl a) (q_mul_comm b c)) ?_
  exact q_eqv_symm (q_mul_assoc a c b)

private theorem q_mul_inv_cancel {a : Q} (ha : ¬ Q.eqv a Q.zero) : Q.eqv (Q.mul a (Q.inv a)) Q.one := by
  have hnz : a.num ≠ 0 := fun h => ha ((q_eqv_zero_iff a).mpr h)
  cases hnum : a.num with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hnz hnum)
    | succ k =>
      have hinv : Q.inv a = ⟨a.den, k⟩ := by unfold Q.inv; rw [hnum]
      unfold Q.eqv
      rw [q_mul_den a (Q.inv a), hinv, q_one_den]
      change (a.num * a.den) * (1 : Int) = (1 : Int) * (a.den * Int.ofNat (k + 1))
      rw [hnum, int_mul_one, int_one_mul, int_mul_comm]
  | negSucc k =>
    have hinv : Q.inv a = ⟨-a.den, k⟩ := by unfold Q.inv; rw [hnum]
    unfold Q.eqv
    rw [q_mul_den a (Q.inv a), hinv, q_one_den]
    change (a.num * (-a.den)) * (1 : Int) = (1 : Int) * (a.den * Int.ofNat (k + 1))
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hnum, hneg, int_neg_mul, int_mul_neg, int_neg_neg, int_mul_one, int_one_mul, int_mul_comm]

private theorem q_mul_div_cancel {a b : Q} (hb : ¬ Q.eqv b Q.zero) :
    Q.eqv (Q.mul (Q.div a b) b) a := by
  refine q_eqv_trans (q_mul_assoc a (Q.inv b) b) ?_
  refine q_eqv_trans (q_mul_congr (q_eqv_refl a) (q_eqv_trans (q_mul_comm (Q.inv b) b) (q_mul_inv_cancel hb))) ?_
  exact q_mul_one a

private theorem q_div_mul_cancel {a b : Q} (hb : ¬ Q.eqv b Q.zero) :
    Q.eqv (Q.mul b (Q.div a b)) a :=
  q_eqv_trans (q_mul_comm b (Q.div a b)) (q_mul_div_cancel hb)

private theorem q_le_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.le a1 b1 ↔ Q.le a2 b2 := by
  constructor
  · intro h; exact q_le_trans (q_le_of_eqv (q_eqv_symm ha)) (q_le_trans h (q_le_of_eqv hb))
  · intro h; exact q_le_trans (q_le_of_eqv ha) (q_le_trans h (q_le_of_eqv (q_eqv_symm hb)))

private theorem q_lt_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.lt a1 b1 ↔ Q.lt a2 b2 := by
  constructor
  · intro h; exact q_le_lt_trans (q_le_of_eqv (q_eqv_symm ha)) (q_lt_le_trans h (q_le_of_eqv hb))
  · intro h; exact q_le_lt_trans (q_le_of_eqv ha) (q_lt_le_trans h (q_le_of_eqv (q_eqv_symm hb)))

private theorem q_nonneg_iff_num_nonneg (a : Q) : Q.le Q.zero a ↔ (0 : Int) ≤ a.num := by
  unfold Q.le
  rw [q_zero_den]
  change (0 : Int) * a.den ≤ a.num * (1 : Int) ↔ 0 ≤ a.num
  rw [int_zero_mul, int_mul_one]

private theorem q_pos_iff_num_pos (a : Q) : Q.lt Q.zero a ↔ (0 : Int) < a.num := by
  unfold Q.lt
  rw [q_zero_den]
  change (0 : Int) * a.den < a.num * (1 : Int) ↔ 0 < a.num
  rw [int_zero_mul, int_mul_one]

private theorem q_lt_sub_iff {a b : Q} : Q.lt a b ↔ Q.lt Q.zero (Q.sub b a) := by
  unfold Q.lt Q.sub
  rw [q_add_den b (Q.neg a), q_neg_den a, q_zero_den]
  change a.num * b.den < b.num * a.den ↔ (0 : Int) * (b.den * a.den) < (b.num * a.den + (-a.num) * b.den) * (1 : Int)
  rw [int_zero_mul, int_mul_one, int_neg_mul, ← int_sub_eq_add_neg]
  constructor
  · intro h
    rcases int_lt_iff_exists h with ⟨k, hk⟩
    exact int_lt_of_exists (k := k) (by
      have hk1 : b.num * a.den - a.num * b.den = Int.ofNat (k + 1) := by
        rw [hk, int_sub_eq_add_neg, int_add_comm (a.num * b.den) (Int.ofNat (k + 1)),
            int_add_assoc, int_add_right_neg, int_add_zero]
      rw [hk1, int_zero_add])
  · intro h
    rcases int_lt_iff_exists h with ⟨k, hk⟩
    rw [int_zero_add] at hk
    exact int_lt_of_exists (k := k) (by
      have h1 : (b.num * a.den - a.num * b.den) + a.num * b.den = Int.ofNat (k + 1) + a.num * b.den :=
        congrArg (· + a.num * b.den) hk
      rw [int_sub_add_cancel, int_add_comm] at h1
      exact h1)

private theorem q_ne_zero_of_pos {a : Q} (ha : Q.lt Q.zero a) : ¬ Q.eqv a Q.zero := by
  intro hz
  have hlt := (q_lt_congr (q_eqv_refl Q.zero) hz).mp ha
  exact q_not_lt_and_ge hlt (q_le_refl Q.zero)

private theorem q_add_le_add {a b c d : Q} (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (Q.add a c) (Q.add b d) := by
  unfold Q.le
  rw [q_add_den a c, q_add_den b d]
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  rw [int_add_mul, int_add_mul]
  have h1 : (a.num * c.den) * (b.den * d.den) ≤ (b.num * d.den) * (a.den * c.den) := by
    have h1' : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
      int_mul_le_mul_of_nonneg_right hab (int_le_of_lt (int_mul_pos (q_den_pos c) (q_den_pos d)))
    rw [int_mul_4 a.num b.den c.den d.den, int_mul_comm c.den d.den, int_mul_4 b.num a.den d.den c.den] at h1'
    exact h1'
  have h2 : (c.num * a.den) * (b.den * d.den) ≤ (d.num * b.den) * (a.den * c.den) := by
    have h2' : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
      int_mul_le_mul_of_nonneg_right hcd (int_le_of_lt (int_mul_pos (q_den_pos a) (q_den_pos b)))
    rw [int_mul_4 c.num d.den a.den b.den, int_mul_comm d.den b.den,
        int_mul_comm a.den b.den, int_mul_4 d.num c.den b.den a.den, int_mul_comm c.den a.den] at h2'
    exact h2'
  exact int_add_le_add h1 h2

private theorem q_add_nonneg {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.add a b) :=
  (q_le_congr (q_zero_add Q.zero) (q_eqv_refl (Q.add a b))).mp (q_add_le_add ha hb)

private theorem q_add_pos_nonneg {a b : Q} (ha : Q.lt Q.zero a) (hb : Q.le Q.zero b) :
    Q.lt Q.zero (Q.add a b) := by
  have hle : Q.le a (Q.add a b) :=
    (q_le_congr (q_add_zero a) (q_eqv_refl (Q.add a b))).mp (q_add_le_add (q_le_refl a) hb)
  exact q_lt_le_trans ha hle

private theorem q_add_nonneg_pos {a b : Q} (ha : Q.le Q.zero a) (hb : Q.lt Q.zero b) :
    Q.lt Q.zero (Q.add a b) :=
  (q_lt_congr (q_eqv_refl Q.zero) (q_add_comm b a)).mp (q_add_pos_nonneg hb ha)

private theorem q_mul_nonneg {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.mul a b) :=
  (q_nonneg_iff_num_nonneg (Q.mul a b)).mpr
    (int_mul_nonneg ((q_nonneg_iff_num_nonneg a).mp ha) ((q_nonneg_iff_num_nonneg b).mp hb))

private theorem q_mul_pos {a b : Q} (ha : Q.lt Q.zero a) (hb : Q.lt Q.zero b) :
    Q.lt Q.zero (Q.mul a b) :=
  (q_pos_iff_num_pos (Q.mul a b)).mpr
    (int_mul_pos ((q_pos_iff_num_pos a).mp ha) ((q_pos_iff_num_pos b).mp hb))

private theorem q_mul_le_mul_of_nonneg_left {a b c : Q} (hc : Q.le Q.zero c) (hab : Q.le a b) :
    Q.le (Q.mul c a) (Q.mul c b) := by
  have hc' := (q_nonneg_iff_num_nonneg c).mp hc
  unfold Q.le
  rw [q_mul_den c a, q_mul_den c b]
  change (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  rw [int_mul_4 c.num a.num c.den b.den, int_mul_4 c.num b.num c.den a.den]
  exact int_mul_le_mul_of_nonneg_left (int_mul_nonneg hc' (int_le_of_lt (q_den_pos c))) hab

private theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (hab : Q.le a b) (hc : Q.le Q.zero c) :
    Q.le (Q.mul a c) (Q.mul b c) :=
  (q_le_congr (q_mul_comm c a) (q_mul_comm c b)).mp (q_mul_le_mul_of_nonneg_left hc hab)

private theorem q_sq_nonneg (a : Q) : Q.le Q.zero (Q.mul a a) :=
  (q_nonneg_iff_num_nonneg (Q.mul a a)).mpr (int_sq_nonneg a.num)

private theorem q_sq_pos_of_ne_zero {a : Q} (ha : ¬ Q.eqv a Q.zero) : Q.lt Q.zero (Q.mul a a) :=
  (q_pos_iff_num_pos (Q.mul a a)).mpr (int_sq_pos_of_ne_zero (fun h => ha ((q_eqv_zero_iff a).mpr h)))

private theorem q_inv_pos_of_pos {a : Q} (ha : Q.lt Q.zero a) : Q.lt Q.zero (Q.inv a) := by
  have ha' := (q_pos_iff_num_pos a).mp ha
  cases hnum : a.num with
  | ofNat n =>
    cases n with
    | zero => exfalso; rw [hnum] at ha'; exact int_not_lt_and_ge ha' (int_le_refl 0)
    | succ k =>
      have hinv : Q.inv a = ⟨a.den, k⟩ := by unfold Q.inv; rw [hnum]
      refine (q_pos_iff_num_pos (Q.inv a)).mpr ?_
      rw [hinv]
      exact q_den_pos a
  | negSucc k =>
    exfalso
    rw [hnum] at ha'
    have hneg : Int.negSucc k < 0 := by
      have hpos : (0 : Int) < Int.ofNat (k + 1) := int_lt_of_exists (k := k) (int_zero_add _).symm
      have h1 := int_neg_lt_neg hpos
      rw [int_neg_zero] at h1
      exact h1
    exact int_not_lt_and_ge (int_lt_trans ha' hneg) (int_le_refl 0)

private theorem q_div_pos_of_pos {a b : Q} (ha : Q.lt Q.zero a) (hb : Q.lt Q.zero b) :
    Q.lt Q.zero (Q.div a b) :=
  q_mul_pos ha (q_inv_pos_of_pos hb)

-- ===========================================================================
-- Section 2: Pure-Init Linear Algebra over List Q (Zero Axioms)
-- ===========================================================================

private def vecZero : Nat → List Q
  | 0 => []
  | n + 1 => Q.zero :: vecZero n

private theorem vecZero_length (n : Nat) : (vecZero n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => change (vecZero k).length + 1 = k + 1; rw [ih]

private def vecAdd : List Q → List Q → List Q
  | [], _ => []
  | _ :: _, [] => []
  | a :: xs, b :: ys => Q.add a b :: vecAdd xs ys

private def vecNeg : List Q → List Q
  | [] => []
  | a :: xs => Q.neg a :: vecNeg xs

private def vecSub (u v : List Q) : List Q := vecAdd u (vecNeg v)

private def vecScale (c : Q) : List Q → List Q
  | [] => []
  | a :: xs => Q.mul c a :: vecScale c xs

private def dotQ : List Q → List Q → Q
  | [], _ => Q.zero
  | _ :: _, [] => Q.zero
  | a :: xs, b :: ys => Q.add (Q.mul a b) (dotQ xs ys)

private def normSqQ (v : List Q) : Q := dotQ v v

private def vecEqv : List Q → List Q → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: xs, b :: ys => Q.eqv a b ∧ vecEqv xs ys

private def vecZeroB : List Q → Bool
  | [] => true
  | a :: xs => Q.beq a Q.zero && vecZeroB xs

private def matVec (A : List (List Q)) (x : List Q) : List Q :=
  match A with
  | [] => []
  | row :: rest => dotQ row x :: matVec rest x

private def matAdd : List (List Q) → List (List Q) → List (List Q)
  | [], _ => []
  | _ :: _, [] => []
  | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2

private def matScale (c : Q) : List (List Q) → List (List Q)
  | [] => []
  | row :: rest => vecScale c row :: matScale c rest

private def outerMat (u v : List Q) : List (List Q) :=
  match u with
  | [] => []
  | ui :: us => vecScale ui v :: outerMat us v

private theorem vecAdd_length (u v : List Q) (h : u.length = v.length) :
    (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons _ us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons _ vs =>
      change (vecAdd us vs).length + 1 = us.length + 1
      rw [ih vs (Nat.succ.inj h)]

private theorem vecNeg_length (v : List Q) : (vecNeg v).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ vs ih => change (vecNeg vs).length + 1 = vs.length + 1; rw [ih]

private theorem vecSub_length (u v : List Q) (h : u.length = v.length) :
    (vecSub u v).length = u.length :=
  vecAdd_length u (vecNeg v) (by rw [vecNeg_length, h])

private theorem vecScale_length (c : Q) (v : List Q) : (vecScale c v).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ vs ih => change (vecScale c vs).length + 1 = vs.length + 1; rw [ih]

private theorem matVec_length (A : List (List Q)) (x : List Q) :
    (matVec A x).length = A.length := by
  induction A with
  | nil => rfl
  | cons _ rs ih => change (matVec rs x).length + 1 = rs.length + 1; rw [ih]

private theorem matAdd_length (A B : List (List Q)) (h : A.length = B.length) :
    (matAdd A B).length = A.length := by
  induction A generalizing B with
  | nil => cases B with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons _ rs1 ih =>
    cases B with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons _ rs2 =>
      change (matAdd rs1 rs2).length + 1 = rs1.length + 1
      rw [ih rs2 (Nat.succ.inj h)]

private theorem matScale_length (c : Q) (A : List (List Q)) : (matScale c A).length = A.length := by
  induction A with
  | nil => rfl
  | cons _ rs ih => change (matScale c rs).length + 1 = rs.length + 1; rw [ih]

private theorem outerMat_length (u v : List Q) : (outerMat u v).length = u.length := by
  induction u with
  | nil => rfl
  | cons _ us ih => change (outerMat us v).length + 1 = us.length + 1; rw [ih]

private theorem vecEqv_refl (u : List Q) : vecEqv u u := by
  induction u with
  | nil => trivial
  | cons a us ih => exact ⟨q_eqv_refl a, ih⟩

private theorem vecEqv_symm {u v : List Q} (h : vecEqv u v) : vecEqv v u := by
  induction u generalizing v with
  | nil => cases v with | nil => trivial | cons _ _ => exact False.elim h
  | cons _ _ ih =>
    cases v with
    | nil => exact False.elim h
    | cons _ _ => exact ⟨q_eqv_symm h.1, ih h.2⟩

private theorem vecEqv_trans {u v w : List Q} (huv : vecEqv u v) (hvw : vecEqv v w) : vecEqv u w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => cases w with | nil => trivial | cons _ _ => exact False.elim hvw
    | cons _ _ => exact False.elim huv
  | cons _ _ ih =>
    cases v with
    | nil => exact False.elim huv
    | cons _ _ =>
      cases w with
      | nil => exact False.elim hvw
      | cons _ _ => exact ⟨q_eqv_trans huv.1 hvw.1, ih huv.2 hvw.2⟩

private theorem vecEqv_length {u v : List Q} (h : vecEqv u v) : u.length = v.length := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ us ih =>
    cases v with
    | nil => exact False.elim h
    | cons _ vs => change us.length + 1 = vs.length + 1; rw [ih h.2]

private theorem vecEqv_vecZero_len {u : List Q} {m n : Nat} (hm : u.length = m) (hn : u.length = n) :
    vecEqv u (vecZero m) → vecEqv u (vecZero n) := by
  intro h
  have hmn : m = n := hm.symm.trans hn
  rw [← hmn]
  exact h

private theorem vecZeroB_true_iff (u : List Q) :
    vecZeroB u = true ↔ vecEqv u (vecZero u.length) := by
  induction u with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons a us ih =>
    unfold vecZeroB
    cases ha : Q.beq a Q.zero with
    | false =>
      constructor
      · intro h; exact False.elim (Bool.noConfusion h)
      · intro h
        have hq : Q.beq a Q.zero = true := (dec_eq_true_iff _ _).mpr h.1
        exact False.elim (Bool.noConfusion (ha.symm.trans hq))
    | true =>
      have hqa : Q.eqv a Q.zero := (dec_eq_true_iff _ _).mp ha
      cases hus : vecZeroB us with
      | false =>
        constructor
        · intro h; exact False.elim (Bool.noConfusion h)
        · intro h
          have hqt : vecZeroB us = true := ih.mpr h.2
          exact False.elim (Bool.noConfusion (hus.symm.trans hqt))
      | true =>
        constructor
        · intro _; exact ⟨hqa, ih.mp hus⟩
        · intro _; rfl

private theorem vecZeroB_false_iff (u : List Q) :
    vecZeroB u = false ↔ ¬ vecEqv u (vecZero u.length) := by
  cases hz : vecZeroB u with
  | true =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro hn; exact False.elim (hn ((vecZeroB_true_iff u).mp hz))
  | false =>
    constructor
    · intro _ h; exact Bool.noConfusion (hz.symm.trans ((vecZeroB_true_iff u).mpr h))
    · intro _; rfl

private theorem vecSub_self_eq_zero (u : List Q) : vecEqv (vecSub u u) (vecZero u.length) := by
  induction u with
  | nil => trivial
  | cons a us ih => exact ⟨q_add_right_neg a, ih⟩

private theorem vecAdd_sub_cancel (u v : List Q) (h : u.length = v.length) :
    vecEqv (vecAdd (vecSub u v) v) u := by
  induction u generalizing v with
  | nil => cases v with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons a us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b vs => exact ⟨q_sub_add_cancel a b, ih vs (Nat.succ.inj h)⟩

private theorem vecAdd_comm (u v : List Q) (h : u.length = v.length) :
    vecEqv (vecAdd u v) (vecAdd v u) := by
  induction u generalizing v with
  | nil => cases v with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons a us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b vs => exact ⟨q_add_comm a b, ih vs (Nat.succ.inj h)⟩

private theorem vecAdd_congr {u1 u2 v1 v2 : List Q} (hu : vecEqv u1 u2) (hv : vecEqv v1 v2) :
    vecEqv (vecAdd u1 v1) (vecAdd u2 v2) := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => trivial
    | cons _ _ => exact False.elim hu
  | cons _ _ ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons _ _ =>
      cases v1 with
      | nil => cases v2 with | nil => trivial | cons _ _ => exact False.elim hv
      | cons _ _ =>
        cases v2 with
        | nil => exact False.elim hv
        | cons _ _ => exact ⟨q_add_congr hu.1 hv.1, ih hu.2 hv.2⟩

private theorem vecSub_congr {u1 u2 v1 v2 : List Q} (hu : vecEqv u1 u2) (hv : vecEqv v1 v2) :
    vecEqv (vecSub u1 v1) (vecSub u2 v2) := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => trivial
    | cons _ _ => exact False.elim hu
  | cons _ _ ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons _ _ =>
      cases v1 with
      | nil => cases v2 with | nil => trivial | cons _ _ => exact False.elim hv
      | cons _ _ =>
        cases v2 with
        | nil => exact False.elim hv
        | cons _ _ => exact ⟨q_sub_congr hu.1 hv.1, ih hu.2 hv.2⟩

private theorem vecScale_congr {c1 c2 : Q} {u1 u2 : List Q} (hc : Q.eqv c1 c2) (hu : vecEqv u1 u2) :
    vecEqv (vecScale c1 u1) (vecScale c2 u2) := by
  induction u1 generalizing u2 with
  | nil => cases u2 with | nil => trivial | cons _ _ => exact False.elim hu
  | cons _ _ ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons _ _ => exact ⟨q_mul_congr hc hu.1, ih hu.2⟩

private theorem vecSub_zero_iff (u v : List Q) (h : u.length = v.length) :
    vecEqv (vecSub u v) (vecZero u.length) ↔ vecEqv u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons a us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b vs =>
      have hlen := Nat.succ.inj h
      constructor
      · intro hsub
        have hba : Q.eqv a b := by
          have h1 := q_add_congr hsub.1 (q_eqv_refl b)
          have h2 := q_eqv_trans (q_eqv_symm (q_sub_add_cancel a b)) h1
          exact q_eqv_trans h2 (q_zero_add b)
        exact ⟨hba, (ih vs hlen).mp hsub.2⟩
      · intro huv
        have hzero : Q.eqv (Q.sub a b) Q.zero :=
          q_eqv_trans (q_sub_congr huv.1 (q_eqv_refl b)) (q_sub_self b)
        exact ⟨hzero, (ih vs hlen).mpr huv.2⟩

private theorem dotQ_comm (u v : List Q) : Q.eqv (dotQ u v) (dotQ v u) := by
  induction u generalizing v with
  | nil => cases v with | nil => exact q_eqv_refl Q.zero | cons _ _ => exact q_eqv_refl Q.zero
  | cons a us ih =>
    cases v with
    | nil => exact q_eqv_refl Q.zero
    | cons b vs => exact q_add_congr (q_mul_comm a b) (ih vs)

private theorem dotQ_congr {u1 u2 v1 v2 : List Q} (hu : vecEqv u1 u2) (hv : vecEqv v1 v2) :
    Q.eqv (dotQ u1 v1) (dotQ u2 v2) := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim hu
  | cons _ _ ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons _ _ =>
      cases v1 with
      | nil => cases v2 with | nil => exact q_eqv_refl Q.zero | cons _ _ => exact False.elim hv
      | cons _ _ =>
        cases v2 with
        | nil => exact False.elim hv
        | cons _ _ => exact q_add_congr (q_mul_congr hu.1 hv.1) (ih hu.2 hv.2)

private theorem dotQ_zero_right (u : List Q) (n : Nat) : Q.eqv (dotQ u (vecZero n)) Q.zero := by
  induction u generalizing n with
  | nil => exact q_eqv_refl Q.zero
  | cons a us ih =>
    cases n with
    | zero => exact q_eqv_refl Q.zero
    | succ k => exact q_eqv_trans (q_add_congr (q_mul_zero a) (ih k)) (q_add_zero Q.zero)

private theorem dotQ_zero_left (u : List Q) (n : Nat) : Q.eqv (dotQ (vecZero n) u) Q.zero :=
  q_eqv_trans (dotQ_comm _ _) (dotQ_zero_right u n)

private theorem dotQ_add_left (u v w : List Q) (huv : u.length = v.length) :
    Q.eqv (dotQ (vecAdd u v) w) (Q.add (dotQ u w) (dotQ v w)) := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => exact q_eqv_symm (q_add_zero Q.zero)
    | cons _ _ => exact False.elim (Nat.noConfusion huv)
  | cons a us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion huv)
    | cons b vs =>
      cases w with
      | nil => exact q_eqv_symm (q_add_zero Q.zero)
      | cons c ws =>
        have hlen : us.length = vs.length := Nat.succ.inj huv
        have step := q_add_congr (q_add_mul a b c) (ih vs ws hlen)
        exact q_eqv_trans step (q_add_4 (Q.mul a c) (Q.mul b c) (dotQ us ws) (dotQ vs ws))

private theorem dotQ_add_right (u v w : List Q) (hvw : v.length = w.length) :
    Q.eqv (dotQ u (vecAdd v w)) (Q.add (dotQ u v) (dotQ u w)) := by
  refine q_eqv_trans (dotQ_comm u (vecAdd v w)) ?_
  refine q_eqv_trans (dotQ_add_left v w u hvw) ?_
  exact q_add_congr (dotQ_comm v u) (dotQ_comm w u)

private theorem dotQ_scale_left (c : Q) (u v : List Q) :
    Q.eqv (dotQ (vecScale c u) v) (Q.mul c (dotQ u v)) := by
  induction u generalizing v with
  | nil => cases v <;> exact q_eqv_symm (q_mul_zero c)
  | cons a us ih =>
    cases v with
    | nil => exact q_eqv_symm (q_mul_zero c)
    | cons b vs =>
      have h1 := q_add_congr (q_mul_assoc c a b) (ih vs)
      exact q_eqv_trans h1 (q_eqv_symm (q_mul_add c (Q.mul a b) (dotQ us vs)))

private theorem dotQ_scale_right (c : Q) (u v : List Q) :
    Q.eqv (dotQ u (vecScale c v)) (Q.mul c (dotQ u v)) := by
  refine q_eqv_trans (dotQ_comm u (vecScale c v)) ?_
  refine q_eqv_trans (dotQ_scale_left c v u) ?_
  exact q_mul_congr (q_eqv_refl c) (dotQ_comm v u)

private theorem dotQ_neg_left (u v : List Q) : Q.eqv (dotQ (vecNeg u) v) (Q.neg (dotQ u v)) := by
  induction u generalizing v with
  | nil => cases v <;> exact q_eqv_refl Q.zero
  | cons a us ih =>
    cases v with
    | nil => exact q_eqv_refl Q.zero
    | cons b vs =>
      have h1 := q_add_congr (q_neg_mul a b) (ih vs)
      exact q_eqv_trans h1 (q_eqv_symm (q_neg_add (Q.mul a b) (dotQ us vs)))

private theorem dotQ_neg_right (u v : List Q) : Q.eqv (dotQ u (vecNeg v)) (Q.neg (dotQ u v)) := by
  refine q_eqv_trans (dotQ_comm u (vecNeg v)) ?_
  refine q_eqv_trans (dotQ_neg_left v u) ?_
  exact q_neg_congr (dotQ_comm v u)

private theorem dotQ_sub_left (u v w : List Q) (huv : u.length = v.length) :
    Q.eqv (dotQ (vecSub u v) w) (Q.sub (dotQ u w) (dotQ v w)) := by
  have h1 := dotQ_add_left u (vecNeg v) w (by rw [vecNeg_length, huv])
  exact q_eqv_trans h1 (q_add_congr (q_eqv_refl (dotQ u w)) (dotQ_neg_left v w))

private theorem dotQ_sub_right (u v w : List Q) (hvw : v.length = w.length) :
    Q.eqv (dotQ u (vecSub v w)) (Q.sub (dotQ u v) (dotQ u w)) := by
  have h1 := dotQ_add_right u v (vecNeg w) (by rw [vecNeg_length, hvw])
  exact q_eqv_trans h1 (q_add_congr (q_eqv_refl (dotQ u v)) (dotQ_neg_right u w))

private theorem normSqQ_nonneg (v : List Q) : Q.le Q.zero (normSqQ v) := by
  induction v with
  | nil => exact q_le_refl Q.zero
  | cons a vs ih => exact q_add_nonneg (q_sq_nonneg a) ih

private theorem normSqQ_pos_of_nonZero {v : List Q} (hv : ¬ vecEqv v (vecZero v.length)) :
    Q.lt Q.zero (normSqQ v) := by
  induction v with
  | nil => exact False.elim (hv trivial)
  | cons a vs ih =>
    by_cases ha : Q.eqv a Q.zero
    · have hvs : ¬ vecEqv vs (vecZero vs.length) := fun h => hv ⟨ha, h⟩
      exact q_add_nonneg_pos (q_sq_nonneg a) (ih hvs)
    · exact q_add_pos_nonneg (q_sq_pos_of_ne_zero ha) (normSqQ_nonneg vs)

private theorem matVec_congr {A : List (List Q)} {x y : List Q} (hxy : vecEqv x y) :
    vecEqv (matVec A x) (matVec A y) := by
  induction A with
  | nil => trivial
  | cons row rs ih => exact ⟨dotQ_congr (vecEqv_refl row) hxy, ih⟩

private theorem matVec_add (A : List (List Q)) (u v : List Q) (huv : u.length = v.length) :
    vecEqv (matVec A (vecAdd u v)) (vecAdd (matVec A u) (matVec A v)) := by
  induction A with
  | nil => trivial
  | cons row rs ih => exact ⟨dotQ_add_right row u v huv, ih⟩

private theorem matVec_sub (A : List (List Q)) (u v : List Q) (huv : u.length = v.length) :
    vecEqv (matVec A (vecSub u v)) (vecSub (matVec A u) (matVec A v)) := by
  induction A with
  | nil => trivial
  | cons row rs ih => exact ⟨dotQ_sub_right row u v huv, ih⟩

private theorem matVec_scale (A : List (List Q)) (c : Q) (u : List Q) :
    vecEqv (matVec A (vecScale c u)) (vecScale c (matVec A u)) := by
  induction A with
  | nil => trivial
  | cons row rs ih => exact ⟨dotQ_scale_right c row u, ih⟩

private theorem matVec_matAdd (A B : List (List Q)) (x : List Q)
    (hAB : A.length = B.length) (hrowsA : ∀ r ∈ A, r.length = x.length) (hrowsB : ∀ r ∈ B, r.length = x.length) :
    vecEqv (matVec (matAdd A B) x) (vecAdd (matVec A x) (matVec B x)) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => trivial
    | cons _ _ => exact False.elim (Nat.noConfusion hAB)
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim (Nat.noConfusion hAB)
    | cons rb rsb =>
      have hra : ra.length = x.length := hrowsA ra (List.Mem.head rsa)
      have hrb : rb.length = x.length := hrowsB rb (List.Mem.head rsb)
      refine ⟨dotQ_add_left ra rb x (hra.trans hrb.symm),
              ih rsb (Nat.succ.inj hAB) (fun r hr => hrowsA r (List.Mem.tail ra hr)) (fun r hr => hrowsB r (List.Mem.tail rb hr))⟩

private theorem matVec_matScale (c : Q) (A : List (List Q)) (x : List Q) :
    vecEqv (matVec (matScale c A) x) (vecScale c (matVec A x)) := by
  induction A with
  | nil => trivial
  | cons row rs ih => exact ⟨dotQ_scale_left c row x, ih⟩

private theorem matAdd_row_length (A B : List (List Q)) (n : Nat)
    (hA : ∀ r ∈ A, r.length = n) (hB : ∀ r ∈ B, r.length = n) :
    ∀ r ∈ matAdd A B, r.length = n := by
  intro row hmem
  induction A generalizing B with
  | nil => cases hmem
  | cons ra rsa ih =>
    cases B with
    | nil => cases hmem
    | cons rb rsb =>
      cases hmem with
      | head _ =>
        have hra := hA ra (List.Mem.head rsa)
        have hrb := hB rb (List.Mem.head rsb)
        rw [vecAdd_length ra rb (hra.trans hrb.symm), hra]
      | tail _ ht =>
        exact ih rsb (fun r hr => hA r (List.Mem.tail ra hr)) (fun r hr => hB r (List.Mem.tail rb hr)) ht

private theorem matScale_row_length (c : Q) (A : List (List Q)) (n : Nat)
    (hA : ∀ r ∈ A, r.length = n) :
    ∀ r ∈ matScale c A, r.length = n := by
  intro row hmem
  induction A with
  | nil => cases hmem
  | cons ra rsa ih =>
    cases hmem with
    | head _ => rw [vecScale_length, hA ra (List.Mem.head rsa)]
    | tail _ ht => exact ih (fun r hr => hA r (List.Mem.tail ra hr)) ht

-- ===========================================================================
-- Section 3: Symmetric Matrix & Outer-Product Foundations
-- ===========================================================================

private def isSquareMat (n : Nat) (A : List (List Q)) : Prop :=
  A.length = n ∧ ∀ row ∈ A, row.length = n

private def isSymMat (n : Nat) (A : List (List Q)) : Prop :=
  isSquareMat n A ∧ ∀ (x y : List Q), x.length = n → y.length = n → Q.eqv (dotQ x (matVec A y)) (dotQ (matVec A x) y)

private def isSymPSD (n : Nat) (A : List (List Q)) : Prop :=
  isSymMat n A ∧ ∀ (x : List Q), x.length = n → Q.le Q.zero (dotQ x (matVec A x))

private def isSymSPD (n : Nat) (A : List (List Q)) : Prop :=
  isSymMat n A ∧ ∀ (x : List Q), x.length = n → ¬ vecEqv x (vecZero n) → Q.lt Q.zero (dotQ x (matVec A x))

private theorem dotQ_outerMat (u v x y : List Q) :
    Q.eqv (dotQ x (matVec (outerMat u v) y)) (Q.mul (dotQ x u) (dotQ v y)) := by
  induction u generalizing x with
  | nil => cases x <;> exact q_eqv_symm (q_zero_mul (dotQ v y))
  | cons ui us ih =>
    cases x with
    | nil => exact q_eqv_symm (q_zero_mul (dotQ v y))
    | cons xi xs =>
      change Q.eqv (Q.add (Q.mul xi (dotQ (vecScale ui v) y)) (dotQ xs (matVec (outerMat us v) y)))
                   (Q.mul (Q.add (Q.mul xi ui) (dotQ xs us)) (dotQ v y))
      have h1 : Q.eqv (Q.mul xi (dotQ (vecScale ui v) y)) (Q.mul (Q.mul xi ui) (dotQ v y)) :=
        q_eqv_trans (q_mul_congr (q_eqv_refl xi) (dotQ_scale_left ui v y)) (q_eqv_symm (q_mul_assoc xi ui (dotQ v y)))
      exact q_eqv_trans (q_add_congr h1 (ih xs)) (q_eqv_symm (q_add_mul (Q.mul xi ui) (dotQ xs us) (dotQ v y)))

private theorem outerMat_row_length (u v : List Q) (n : Nat) (hv : v.length = n) :
    ∀ row ∈ outerMat u v, row.length = n := by
  intro row hmem
  induction u with
  | nil => cases hmem
  | cons _ _ ih =>
    cases hmem with
    | head _ => rw [vecScale_length, hv]
    | tail _ h => exact ih h

private theorem outerMat_isSymPSD (n : Nat) (k : List Q) (hk : k.length = n) :
    isSymPSD n (outerMat k k) := by
  refine ⟨⟨⟨by rw [outerMat_length, hk], outerMat_row_length k k n hk⟩, ?_⟩, ?_⟩
  · intro x y _ _
    refine q_eqv_trans (dotQ_outerMat k k x y) ?_
    refine q_eqv_trans (q_mul_congr (dotQ_comm x k) (dotQ_comm k y)) ?_
    refine q_eqv_trans (q_mul_comm (dotQ k x) (dotQ y k)) ?_
    exact q_eqv_symm (q_eqv_trans (dotQ_comm (matVec (outerMat k k) x) y) (dotQ_outerMat k k y x))
  · intro x _
    have h1 := q_eqv_trans (dotQ_outerMat k k x x) (q_mul_congr (dotQ_comm x k) (q_eqv_refl (dotQ k x)))
    exact (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm h1)).mp (q_sq_nonneg (dotQ k x))

private theorem matScale_isSymPSD (n : Nat) (c : Q) (A : List (List Q))
    (hc : Q.le Q.zero c) (hA : isSymPSD n A) :
    isSymPSD n (matScale c A) := by
  refine ⟨⟨⟨by rw [matScale_length, hA.1.1.1], matScale_row_length c A n hA.1.1.2⟩, ?_⟩, ?_⟩
  · intro x y hx hy
    have hL := dotQ_congr (vecEqv_refl x) (matVec_matScale c A y)
    have hL2 := q_eqv_trans hL (dotQ_scale_right c x (matVec A y))
    have hR := dotQ_congr (matVec_matScale c A x) (vecEqv_refl y)
    have hR2 := q_eqv_trans hR (dotQ_scale_left c (matVec A x) y)
    exact q_eqv_trans hL2 (q_eqv_trans (q_mul_congr (q_eqv_refl c) (hA.1.2 x y hx hy)) (q_eqv_symm hR2))
  · intro x hx
    have h1 := dotQ_congr (vecEqv_refl x) (matVec_matScale c A x)
    have h2 := q_eqv_trans h1 (dotQ_scale_right c x (matVec A x))
    exact (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm h2)).mp (q_mul_nonneg hc (hA.2 x hx))

private theorem matAdd_isSymPSD (n : Nat) (A B : List (List Q))
    (hA : isSymPSD n A) (hB : isSymPSD n B) :
    isSymPSD n (matAdd A B) := by
  have hlen : A.length = B.length := hA.1.1.1.trans hB.1.1.1.symm
  refine ⟨⟨⟨by rw [matAdd_length A B hlen, hA.1.1.1], matAdd_row_length A B n hA.1.1.2 hB.1.1.2⟩, ?_⟩, ?_⟩
  · intro x y hx hy
    have hrA : ∀ r ∈ A, r.length = y.length := fun r hr => (hA.1.1.2 r hr).trans hy.symm
    have hrB : ∀ r ∈ B, r.length = y.length := fun r hr => (hB.1.1.2 r hr).trans hy.symm
    have hrAx : ∀ r ∈ A, r.length = x.length := fun r hr => (hA.1.1.2 r hr).trans hx.symm
    have hrBx : ∀ r ∈ B, r.length = x.length := fun r hr => (hB.1.1.2 r hr).trans hx.symm
    have hmvLen : (matVec A y).length = (matVec B y).length := by rw [matVec_length, matVec_length, hlen]
    have hmvLenX : (matVec A x).length = (matVec B x).length := by rw [matVec_length, matVec_length, hlen]
    have hL := q_eqv_trans (dotQ_congr (vecEqv_refl x) (matVec_matAdd A B y hlen hrA hrB))
                           (dotQ_add_right x (matVec A y) (matVec B y) hmvLen)
    have hR := q_eqv_trans (dotQ_congr (matVec_matAdd A B x hlen hrAx hrBx) (vecEqv_refl y))
                           (dotQ_add_left (matVec A x) (matVec B x) y hmvLenX)
    exact q_eqv_trans hL (q_eqv_trans (q_add_congr (hA.1.2 x y hx hy) (hB.1.2 x y hx hy)) (q_eqv_symm hR))
  · intro x hx
    have hrAx : ∀ r ∈ A, r.length = x.length := fun r hr => (hA.1.1.2 r hr).trans hx.symm
    have hrBx : ∀ r ∈ B, r.length = x.length := fun r hr => (hB.1.1.2 r hr).trans hx.symm
    have hmvLenX : (matVec A x).length = (matVec B x).length := by rw [matVec_length, matVec_length, hlen]
    have hL := q_eqv_trans (dotQ_congr (vecEqv_refl x) (matVec_matAdd A B x hlen hrAx hrBx))
                           (dotQ_add_right x (matVec A x) (matVec B x) hmvLenX)
    exact (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm hL)).mp (q_add_nonneg (hA.2 x hx) (hB.2 x hx))

private def vecElemMul : List Q → List Q → List Q
  | [], _ => []
  | _ :: _, [] => []
  | a :: xs, b :: ys => Q.mul a b :: vecElemMul xs ys

private theorem dotQ_vecElemMul_lb (d x : List Q) (lamMin : Q)
    (hfloor : ∀ entry ∈ d, Q.le lamMin entry) (hdx : d.length = x.length) :
    Q.le (Q.mul lamMin (normSqQ x)) (dotQ x (vecElemMul d x)) := by
  induction d generalizing x with
  | nil =>
    cases x with
    | nil => exact q_le_of_eqv (q_mul_zero lamMin)
    | cons _ _ => exact False.elim (Nat.noConfusion hdx)
  | cons di ds ih =>
    cases x with
    | nil => exact False.elim (Nat.noConfusion hdx)
    | cons xi xs =>
      have hdi : Q.le lamMin di := hfloor di (List.Mem.head ds)
      have hterm1 : Q.le (Q.mul lamMin (Q.mul xi xi)) (Q.mul xi (Q.mul di xi)) := by
        have h1 := q_mul_le_mul_of_nonneg_right hdi (q_sq_nonneg xi)
        have h2 : Q.eqv (Q.mul di (Q.mul xi xi)) (Q.mul xi (Q.mul di xi)) := q_mul_left_comm di xi xi
        exact (q_le_congr (q_eqv_refl _) h2).mp h1
      have hrest := ih xs (fun e he => hfloor e (List.Mem.tail di he)) (Nat.succ.inj hdx)
      have hsum := q_add_le_add hterm1 hrest
      exact (q_le_congr (q_eqv_symm (q_mul_add lamMin (Q.mul xi xi) (dotQ xs xs))) (q_eqv_refl _)).mp hsum

-- ===========================================================================
-- Pillar 1 Public Theorems (1 - 7 Universal + 8 - 10 Concrete fla-org Bugs)
-- ===========================================================================

-- Theorem 1: Outer product k k^T is universally symmetric PSD
theorem mesanet_outer_product_psd_universal (k x : List Q) :
    Q.eqv (dotQ x (matVec (outerMat k k) x)) (Q.mul (dotQ k x) (dotQ k x)) ∧
    Q.le Q.zero (dotQ x (matVec (outerMat k k) x)) := by
  have h1 := q_eqv_trans (dotQ_outerMat k k x x) (q_mul_congr (dotQ_comm x k) (q_eqv_refl (dotQ k x)))
  refine ⟨h1, (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm h1)).mp (q_sq_nonneg (dotQ k x))⟩

-- Theorem 2: Forget-gated MesaNet recurrence preserves PSD and diagonal Lambda >= lamMin > 0 yields SPD
theorem mesanet_recurrence_preserves_spd_universal
    (n : Nat) (H : List (List Q)) (k lam x : List Q) (gamma beta lamMin : Q)
    (hH : isSymPSD n H) (hk : k.length = n) (hlam : lam.length = n) (hx : x.length = n)
    (hgamma : Q.le Q.zero gamma) (hbeta : Q.le Q.zero beta)
    (hlamMin : Q.lt Q.zero lamMin) (hfloor : ∀ entry ∈ lam, Q.le lamMin entry)
    (hxnz : ¬ vecEqv x (vecZero n)) :
    let Hnext := matAdd (matScale gamma H) (matScale beta (outerMat k k))
    isSymPSD n Hnext ∧
    Q.le (Q.mul lamMin (normSqQ x)) (Q.add (dotQ x (matVec Hnext x)) (dotQ x (vecElemMul lam x))) ∧
    Q.lt Q.zero (Q.add (dotQ x (matVec Hnext x)) (dotQ x (vecElemMul lam x))) := by
  intro Hnext
  have hHnext : isSymPSD n Hnext :=
    matAdd_isSymPSD n (matScale gamma H) (matScale beta (outerMat k k))
      (matScale_isSymPSD n gamma H hgamma hH)
      (matScale_isSymPSD n beta (outerMat k k) hbeta (outerMat_isSymPSD n k hk))
  have hHge0 : Q.le Q.zero (dotQ x (matVec Hnext x)) := hHnext.2 x hx
  have hLamLb : Q.le (Q.mul lamMin (normSqQ x)) (dotQ x (vecElemMul lam x)) :=
    dotQ_vecElemMul_lb lam x lamMin hfloor (hlam.trans hx.symm)
  have hLb : Q.le (Q.mul lamMin (normSqQ x)) (Q.add (dotQ x (matVec Hnext x)) (dotQ x (vecElemMul lam x))) := by
    have hsum := q_add_le_add hHge0 hLamLb
    exact (q_le_congr (q_zero_add (Q.mul lamMin (normSqQ x))) (q_eqv_refl _)).mp hsum
  have hxnz' : ¬ vecEqv x (vecZero x.length) := fun h => hxnz (by rw [← hx]; exact h)
  have hNormPos : Q.lt Q.zero (normSqQ x) := normSqQ_pos_of_nonZero hxnz'
  have hPos : Q.lt Q.zero (Q.add (dotQ x (matVec Hnext x)) (dotQ x (vecElemMul lam x))) :=
    q_lt_le_trans (q_mul_pos hlamMin hNormPos) hLb
  exact ⟨hHnext, hLb, hPos⟩

private def phi2 (A : List (List Q)) (q x : List Q) : Q :=
  Q.sub (dotQ x (matVec A x)) (Q.mul (Q.ofNat 2) (dotQ q x))

-- Theorem 3: SPD uniqueness and strict quadratic energy minimization
theorem mesanet_spd_unique_solution_and_energy_min_universal
    (n : Nat) (A : List (List Q)) (q xStar x : List Q)
    (hA : isSymSPD n A) (hq : q.length = n) (hxStar : xStar.length = n) (hx : x.length = n)
    (hSol : vecEqv (matVec A xStar) q) :
    (vecEqv (matVec A x) q → vecEqv x xStar) ∧
    Q.eqv (Q.sub (phi2 A q x) (phi2 A q xStar)) (dotQ (vecSub x xStar) (matVec A (vecSub x xStar))) ∧
    (¬ vecEqv x xStar → Q.lt (phi2 A q xStar) (phi2 A q x)) := by
  have hSym := hA.1.2
  have hdxLen : (vecSub x xStar).length = n := by rw [vecSub_length x xStar (hx.trans hxStar.symm), hx]
  have hDiff : Q.eqv (Q.sub (phi2 A q x) (phi2 A q xStar)) (dotQ (vecSub x xStar) (matVec A (vecSub x xStar))) := by
    let d := vecSub x xStar
    have hxEq : vecEqv x (vecAdd xStar d) := vecEqv_symm (by
      have hcomm := vecAdd_comm xStar d (hxStar.trans hdxLen.symm)
      exact vecEqv_trans hcomm (vecAdd_sub_cancel x xStar (hx.trans hxStar.symm)))
    have hAx : vecEqv (matVec A x) (vecAdd (matVec A xStar) (matVec A d)) :=
      vecEqv_trans (matVec_congr hxEq) (matVec_add A xStar d (hxStar.trans hdxLen.symm))
    have hmvLen : (matVec A xStar).length = (matVec A d).length := by rw [matVec_length, matVec_length]
    have hQuad : Q.eqv (dotQ x (matVec A x))
        (Q.add (Q.add (dotQ xStar (matVec A xStar)) (Q.mul (Q.ofNat 2) (dotQ d (matVec A xStar))))
               (dotQ d (matVec A d))) := by
      have h1 := dotQ_congr hxEq hAx
      have h2 := dotQ_add_left xStar d (vecAdd (matVec A xStar) (matVec A d)) (hxStar.trans hdxLen.symm)
      have h3a := dotQ_add_right xStar (matVec A xStar) (matVec A d) hmvLen
      have h3b := dotQ_add_right d (matVec A xStar) (matVec A d) hmvLen
      have hmid : Q.eqv (Q.add (dotQ xStar (matVec A d)) (dotQ d (matVec A xStar)))
                        (Q.mul (Q.ofNat 2) (dotQ d (matVec A xStar))) := by
        have htwo : Q.eqv (Q.add (dotQ d (matVec A xStar)) (dotQ d (matVec A xStar)))
                          (Q.mul (Q.ofNat 2) (dotQ d (matVec A xStar))) := by
          unfold Q.eqv Q.ofNat
          rw [q_add_den, q_mul_den]
          change ((dotQ d (matVec A xStar)).num * (dotQ d (matVec A xStar)).den +
                  (dotQ d (matVec A xStar)).num * (dotQ d (matVec A xStar)).den) * ((1 : Int) * (dotQ d (matVec A xStar)).den) =
                 ((2 : Int) * (dotQ d (matVec A xStar)).num) * ((dotQ d (matVec A xStar)).den * (dotQ d (matVec A xStar)).den)
          rw [int_one_mul]
          have h2n : (2 : Int) = (1 : Int) + (1 : Int) := rfl
          rw [h2n, int_add_mul (1 : Int) (1 : Int), int_one_mul, int_add_mul, int_mul_assoc, ← int_add_mul]
        exact q_eqv_trans (q_add_congr (q_eqv_trans (hSym xStar d hxStar hdxLen) (dotQ_comm (matVec A xStar) d)) (q_eqv_refl _)) htwo
      have h12 := q_eqv_trans h1 h2
      have h13 := q_eqv_trans h12 (q_add_congr h3a h3b)
      have hre : Q.eqv (Q.add (Q.add (dotQ xStar (matVec A xStar)) (dotQ xStar (matVec A d)))
                              (Q.add (dotQ d (matVec A xStar)) (dotQ d (matVec A d))))
                       (Q.add (Q.add (dotQ xStar (matVec A xStar)) (Q.add (dotQ xStar (matVec A d)) (dotQ d (matVec A xStar))))
                              (dotQ d (matVec A d))) := by
        refine q_eqv_trans (q_add_assoc (dotQ xStar (matVec A xStar)) (dotQ xStar (matVec A d)) (Q.add (dotQ d (matVec A xStar)) (dotQ d (matVec A d)))) ?_
        refine q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_add_assoc (dotQ xStar (matVec A d)) (dotQ d (matVec A xStar)) (dotQ d (matVec A d))))) ?_
        exact q_eqv_symm (q_add_assoc (dotQ xStar (matVec A xStar)) (Q.add (dotQ xStar (matVec A d)) (dotQ d (matVec A xStar))) (dotQ d (matVec A d)))
      exact q_eqv_trans h13 (q_eqv_trans hre (q_add_congr (q_add_congr (q_eqv_refl _) hmid) (q_eqv_refl _)))
    have hLin : Q.eqv (Q.mul (Q.ofNat 2) (dotQ q x))
                      (Q.add (Q.mul (Q.ofNat 2) (dotQ xStar (matVec A xStar)))
                             (Q.mul (Q.ofNat 2) (dotQ d (matVec A xStar)))) := by
      have hqx := dotQ_congr (vecEqv_symm hSol) hxEq
      have hqx2 := q_eqv_trans hqx (dotQ_add_right (matVec A xStar) xStar d (hxStar.trans hdxLen.symm))
      have hqx3 := q_eqv_trans hqx2 (q_add_congr (dotQ_comm (matVec A xStar) xStar) (dotQ_comm (matVec A xStar) d))
      exact q_eqv_trans (q_mul_congr (q_eqv_refl (Q.ofNat 2)) hqx3) (q_mul_add (Q.ofNat 2) _ _)
    have hLinStar : Q.eqv (Q.mul (Q.ofNat 2) (dotQ q xStar)) (Q.mul (Q.ofNat 2) (dotQ xStar (matVec A xStar))) :=
      q_mul_congr (q_eqv_refl (Q.ofNat 2)) (q_eqv_trans (dotQ_congr (vecEqv_symm hSol) (vecEqv_refl xStar)) (dotQ_comm (matVec A xStar) xStar))
    -- Expand phi2(x) - phi2(xStar)
    let a := dotQ xStar (matVec A xStar)
    let b := Q.mul (Q.ofNat 2) (dotQ d (matVec A xStar))
    let c := dotQ d (matVec A d)
    have hPhiX : Q.eqv (phi2 A q x) (Q.sub (Q.add (Q.add a b) c) (Q.add (Q.mul (Q.ofNat 2) a) b)) :=
      q_sub_congr hQuad hLin
    have hPhiS : Q.eqv (phi2 A q xStar) (Q.sub a (Q.mul (Q.ofNat 2) a)) :=
      q_sub_congr (q_eqv_refl a) hLinStar
    have hAddSubR : ∀ u v : Q, Q.eqv (Q.sub (Q.add u v) v) u := fun u v =>
      q_eqv_trans (q_add_assoc u v (Q.neg v))
        (q_eqv_trans (q_add_congr (q_eqv_refl u) (q_add_right_neg v)) (q_add_zero u))
    have hAddSubL : ∀ u v : Q, Q.eqv (Q.sub (Q.add u v) u) v := fun u v =>
      q_eqv_trans (q_sub_congr (q_add_comm u v) (q_eqv_refl u)) (hAddSubR v u)
    have hCancel : Q.eqv (Q.sub (Q.sub (Q.add (Q.add a b) c) (Q.add (Q.mul (Q.ofNat 2) a) b))
                                (Q.sub a (Q.mul (Q.ofNat 2) a))) c := by
      let d2 := Q.mul (Q.ofNat 2) a
      have hPerm1 : Q.eqv (Q.add (Q.add a b) c) (Q.add (Q.add a c) b) :=
        q_eqv_trans (q_add_assoc a b c) (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_comm b c)) (q_eqv_symm (q_add_assoc a c b)))
      have hDropB : Q.eqv (Q.sub (Q.add (Q.add a c) b) (Q.add d2 b)) (Q.sub (Q.add a c) d2) := by
        refine q_eqv_trans (q_add_congr (q_eqv_refl _) (q_neg_add d2 b)) ?_
        refine q_eqv_trans (q_add_4 (Q.add a c) b (Q.neg d2) (Q.neg b)) ?_
        refine q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_right_neg b)) ?_
        exact q_add_zero _
      have hRearr : Q.eqv (Q.sub (Q.add a c) d2) (Q.add (Q.sub a d2) c) :=
        q_eqv_trans (q_add_assoc a c (Q.neg d2))
          (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_comm c (Q.neg d2))) (q_eqv_symm (q_add_assoc a (Q.neg d2) c)))
      have hStep1 := q_sub_congr hPerm1 (q_eqv_refl (Q.add d2 b))
      have hStep2 := q_eqv_trans hStep1 (q_eqv_trans hDropB hRearr)
      exact q_eqv_trans (q_sub_congr hStep2 (q_eqv_refl (Q.sub a d2))) (hAddSubL (Q.sub a d2) c)
    exact q_eqv_trans (q_sub_congr hPhiX hPhiS) hCancel
  refine ⟨?_, hDiff, ?_⟩
  · intro hAx
    have hAd : vecEqv (matVec A (vecSub x xStar)) (vecZero n) := by
      have h1 := matVec_sub A x xStar (hx.trans hxStar.symm)
      have h2 := vecSub_congr hAx hSol
      have h3 : vecEqv (vecSub q q) (vecZero n) := by rw [← hq]; exact vecSub_self_eq_zero q
      exact vecEqv_trans h1 (vecEqv_trans h2 h3)
    have hDotZero : Q.eqv (dotQ (vecSub x xStar) (matVec A (vecSub x xStar))) Q.zero :=
      q_eqv_trans (dotQ_congr (vecEqv_refl (vecSub x xStar)) hAd) (dotQ_zero_right (vecSub x xStar) n)
    cases hz : vecZeroB (vecSub x xStar) with
    | true =>
      have hz0 : vecEqv (vecSub x xStar) (vecZero (vecSub x xStar).length) := (vecZeroB_true_iff _).mp hz
      exact (vecSub_zero_iff x xStar (hx.trans hxStar.symm)).mp (vecEqv_vecZero_len rfl (vecSub_length x xStar (hx.trans hxStar.symm)) hz0)
    | false =>
      exfalso
      have hnz : ¬ vecEqv (vecSub x xStar) (vecZero n) := by
        rw [← hdxLen]; exact (vecZeroB_false_iff _).mp hz
      have hPos := hA.2 (vecSub x xStar) hdxLen hnz
      have hlt0 := (q_lt_congr (q_eqv_refl Q.zero) hDotZero).mp hPos
      exact q_not_lt_and_ge hlt0 (q_le_refl Q.zero)
  · intro hne
    have hnz : ¬ vecEqv (vecSub x xStar) (vecZero n) := by
      intro hz
      exact hne ((vecSub_zero_iff x xStar (hx.trans hxStar.symm)).mp (vecEqv_vecZero_len hdxLen (vecSub_length x xStar (hx.trans hxStar.symm)) hz))
    have hPos := hA.2 (vecSub x xStar) hdxLen hnz
    exact q_lt_sub_iff.mpr ((q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hDiff)).mp hPos)


-- Theorem 4: Spectral condition bound kappa(H_t + Lambda) <= (lamMaxH + lamMin) / lamMin = 1 + 4 * lamMaxH
theorem mesanet_kappa_spectral_floor_bound_universal
    (n : Nat) (A : List (List Q)) (x1 x2 : List Q) (lamMin lamMaxH : Q)
    (_hx1 : x1.length = n) (_hx2 : x2.length = n)
    (hlamMin : Q.lt Q.zero lamMin) (hlamMax : Q.le Q.zero lamMaxH)
    (hUb : Q.le (dotQ x1 (matVec A x1)) (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)))
    (hLb : Q.le (Q.mul lamMin (normSqQ x2)) (dotQ x2 (matVec A x2))) :
    Q.le (Q.mul (Q.mul (dotQ x1 (matVec A x1)) (normSqQ x2)) lamMin)
         (Q.mul (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)) (dotQ x2 (matVec A x2))) := by
  have h1 : Q.le (Q.mul (dotQ x1 (matVec A x1)) (Q.mul (normSqQ x2) lamMin))
                 (Q.mul (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)) (Q.mul (normSqQ x2) lamMin)) :=
    q_mul_le_mul_of_nonneg_right hUb (q_mul_nonneg (normSqQ_nonneg x2) (q_le_of_lt hlamMin))
  have h2 : Q.le (Q.mul (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)) (Q.mul lamMin (normSqQ x2)))
                 (Q.mul (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)) (dotQ x2 (matVec A x2))) :=
    q_mul_le_mul_of_nonneg_left
      (q_mul_nonneg (q_add_nonneg hlamMax (q_le_of_lt hlamMin)) (normSqQ_nonneg x1)) hLb
  have h1' : Q.le (Q.mul (Q.mul (dotQ x1 (matVec A x1)) (normSqQ x2)) lamMin)
                  (Q.mul (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1)) (Q.mul lamMin (normSqQ x2))) := by
    have hL := q_mul_assoc (dotQ x1 (matVec A x1)) (normSqQ x2) lamMin
    have hR := q_mul_congr (q_eqv_refl (Q.mul (Q.add lamMaxH lamMin) (normSqQ x1))) (q_mul_comm (normSqQ x2) lamMin)
    exact (q_le_congr (q_eqv_symm hL) hR).mp h1
  exact q_le_trans h1' h2

-- Theorem 5: Universal 1-step CG guarantees (alpha > 0, residual consistency, strict energy drop, r_{k+1} perp p_k, p_{k+1} perp_A p_k)
theorem mesanet_cg_step_energy_descent_and_orthogonality_universal
    (n : Nat) (A : List (List Q)) (q x r p : List Q)
    (hA : isSymSPD n A) (hq : q.length = n) (hx : x.length = n) (hr : r.length = n) (hp : p.length = n)
    (hRes : vecEqv r (vecSub q (matVec A x)))
    (hrnz : ¬ vecEqv r (vecZero n))
    (hrp : Q.eqv (dotQ r p) (dotQ r r)) :
    let Ap := matVec A p
    let rr := dotQ r r
    let pAp := dotQ p Ap
    let alpha := Q.div rr pAp
    let xNext := vecAdd x (vecScale alpha p)
    let rNext := vecSub r (vecScale alpha Ap)
    let rrNext := dotQ rNext rNext
    let betaHS := Q.div (Q.neg (dotQ rNext Ap)) pAp
    let pNextHS := vecAdd rNext (vecScale betaHS p)
    let betaFR := Q.div rrNext rr
    let pNextFR := vecAdd rNext (vecScale betaFR p)
    Q.lt Q.zero pAp ∧
    Q.lt Q.zero alpha ∧
    vecEqv rNext (vecSub q (matVec A xNext)) ∧
    Q.eqv (Q.sub (phi2 A q x) (phi2 A q xNext)) (Q.mul alpha rr) ∧
    Q.lt (phi2 A q xNext) (phi2 A q x) ∧
    Q.eqv (dotQ rNext p) Q.zero ∧
    Q.eqv (dotQ pNextHS Ap) Q.zero ∧
    (Q.eqv (dotQ rNext r) Q.zero → Q.eqv (dotQ pNextFR Ap) Q.zero) := by
  intro Ap rr pAp alpha xNext rNext rrNext betaHS pNextHS betaFR pNextFR
  have hSym := hA.1.2
  have hAr : ∀ row ∈ A, row.length = n := hA.1.1.2
  have hApLen : Ap.length = n := by change (matVec A p).length = n; rw [matVec_length, hA.1.1.1]
  have hrPos : Q.lt Q.zero rr := normSqQ_pos_of_nonZero (by rw [hr]; exact hrnz)
  have hpnz : ¬ vecEqv p (vecZero n) := by
    intro hpz
    have hdot0 : Q.eqv (dotQ r p) Q.zero :=
      q_eqv_trans (dotQ_congr (vecEqv_refl r) hpz) (dotQ_zero_right r n)
    have hrr0 : Q.eqv rr Q.zero := q_eqv_trans (q_eqv_symm hrp) hdot0
    exact q_ne_zero_of_pos hrPos hrr0
  have hpApPos : Q.lt Q.zero pAp := hA.2 p hp hpnz
  have hAlphaPos : Q.lt Q.zero alpha := q_div_pos_of_pos hrPos hpApPos
  have hpApNz : ¬ Q.eqv pAp Q.zero := q_ne_zero_of_pos hpApPos
  have hrrNz : ¬ Q.eqv rr Q.zero := q_ne_zero_of_pos hrPos
  have hxNextLen : xNext.length = n := by
    change (vecAdd x (vecScale alpha p)).length = n
    rw [vecAdd_length x (vecScale alpha p) (by rw [vecScale_length, hx, hp]), hx]
  have hAxNext : vecEqv (matVec A xNext) (vecAdd (matVec A x) (vecScale alpha Ap)) :=
    vecEqv_trans (matVec_add A x (vecScale alpha p) (by rw [vecScale_length, hx, hp]))
      (vecAdd_congr (vecEqv_refl (matVec A x)) (matVec_scale A alpha p))
  have hResNext : vecEqv rNext (vecSub q (matVec A xNext)) := by
    have hsub : vecEqv (vecSub q (matVec A xNext)) (vecSub q (vecAdd (matVec A x) (vecScale alpha Ap))) :=
      vecSub_congr (vecEqv_refl q) hAxNext
    have h1 := vecSub_congr hRes (vecEqv_refl (vecScale alpha Ap))
    -- componentwise: (q_i - (Ax)_i) - (alpha Ap)_i = q_i - ((Ax)_i + (alpha Ap)_i)
    have hcomp : ∀ u v w : List Q, u.length = v.length → v.length = w.length →
        vecEqv (vecSub (vecSub u v) w) (vecSub u (vecAdd v w)) := by
      intro u v w huv hvw
      induction u generalizing v w with
      | nil =>
        cases v with
        | nil => cases w with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hvw)
        | cons _ _ => exact False.elim (Nat.noConfusion huv)
      | cons a us ih =>
        cases v with
        | nil => exact False.elim (Nat.noConfusion huv)
        | cons b vs =>
          cases w with
          | nil => exact False.elim (Nat.noConfusion hvw)
          | cons c ws =>
            have he : Q.eqv (Q.sub (Q.sub a b) c) (Q.sub a (Q.add b c)) :=
              q_eqv_trans (q_add_assoc a (Q.neg b) (Q.neg c))
                (q_add_congr (q_eqv_refl a) (q_eqv_symm (q_neg_add b c)))
            exact ⟨he, ih vs ws (Nat.succ.inj huv) (Nat.succ.inj hvw)⟩
    have hmvLen : (matVec A x).length = (vecScale alpha Ap).length := by
      rw [matVec_length, hA.1.1.1, vecScale_length, hApLen]
    exact vecEqv_symm (vecEqv_trans hsub (vecEqv_symm (vecEqv_trans h1 (hcomp q (matVec A x) (vecScale alpha Ap) (hq.trans (by rw [matVec_length, hA.1.1.1])) hmvLen))))
  -- Energy descent: phi2(x) - phi2(x + alpha p) = alpha * (r . r)
  have hEnergyDrop : Q.eqv (Q.sub (phi2 A q x) (phi2 A q xNext)) (Q.mul alpha rr) := by
    have hspLen : (vecScale alpha p).length = n := by rw [vecScale_length, hp]
    have hmvLen : (matVec A x).length = (matVec A (vecScale alpha p)).length := by
      rw [matVec_length, matVec_length]
    have hxAx := dotQ_congr (vecEqv_refl xNext) hAxNext
    have hQuad1 := dotQ_add_left x (vecScale alpha p) (vecAdd (matVec A x) (vecScale alpha Ap)) (hx.trans hspLen.symm)
    have hmvLen2 : (matVec A x).length = (vecScale alpha Ap).length := by
      rw [matVec_length, hA.1.1.1, vecScale_length, hApLen]
    have hQ_a := dotQ_add_right x (matVec A x) (vecScale alpha Ap) hmvLen2
    have hQ_b := dotQ_add_right (vecScale alpha p) (matVec A x) (vecScale alpha Ap) hmvLen2
    have hCross1 : Q.eqv (dotQ x (vecScale alpha Ap)) (Q.mul alpha (dotQ p (matVec A x))) :=
      q_eqv_trans (dotQ_scale_right alpha x Ap) (q_mul_congr (q_eqv_refl alpha) (q_eqv_trans (hSym x p hx hp) (dotQ_comm (matVec A x) p)))
    have hCross2 : Q.eqv (dotQ (vecScale alpha p) (matVec A x)) (Q.mul alpha (dotQ p (matVec A x))) :=
      dotQ_scale_left alpha p (matVec A x)
    have hDiag2 : Q.eqv (dotQ (vecScale alpha p) (vecScale alpha Ap)) (Q.mul alpha (Q.mul alpha pAp)) :=
      q_eqv_trans (dotQ_scale_left alpha p (vecScale alpha Ap))
        (q_mul_congr (q_eqv_refl alpha) (dotQ_scale_right alpha p Ap))
    have hQuad : Q.eqv (dotQ xNext (matVec A xNext))
                       (Q.add (Q.add (dotQ x (matVec A x))
                                     (Q.mul (Q.ofNat 2) (Q.mul alpha (dotQ p (matVec A x)))))
                              (Q.mul alpha (Q.mul alpha pAp))) := by
      have hsum := q_add_congr (q_eqv_trans hQ_a (q_add_congr (q_eqv_refl _) hCross1))
                               (q_eqv_trans hQ_b (q_add_congr hCross2 hDiag2))
      have h12 := q_eqv_trans hxAx (q_eqv_trans hQuad1 hsum)
      have hre : Q.eqv (Q.add (Q.add (dotQ x (matVec A x)) (Q.mul alpha (dotQ p (matVec A x))))
                              (Q.add (Q.mul alpha (dotQ p (matVec A x))) (Q.mul alpha (Q.mul alpha pAp))))
                       (Q.add (Q.add (dotQ x (matVec A x))
                                     (Q.mul (Q.ofNat 2) (Q.mul alpha (dotQ p (matVec A x)))))
                              (Q.mul alpha (Q.mul alpha pAp))) := by
        have htwo : Q.eqv (Q.add (Q.mul alpha (dotQ p (matVec A x))) (Q.mul alpha (dotQ p (matVec A x))))
                          (Q.mul (Q.ofNat 2) (Q.mul alpha (dotQ p (matVec A x)))) := by
          unfold Q.eqv Q.ofNat
          rw [q_add_den, q_mul_den]
          let t := Q.mul alpha (dotQ p (matVec A x))
          change (t.num * t.den + t.num * t.den) * ((1 : Int) * t.den) = ((2 : Int) * t.num) * (t.den * t.den)
          rw [int_one_mul]
          have h2n : (2 : Int) = (1 : Int) + (1 : Int) := rfl
          rw [h2n, int_add_mul (1 : Int) (1 : Int), int_one_mul, int_add_mul, int_mul_assoc, ← int_add_mul]
        refine q_eqv_trans (q_add_assoc _ _ _) ?_
        refine q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_add_assoc _ _ _))) ?_
        exact q_eqv_symm (q_add_assoc _ _ _) |> fun h => q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr htwo (q_eqv_refl _))) h
      exact q_eqv_trans h12 hre
    have hLin : Q.eqv (Q.mul (Q.ofNat 2) (dotQ q xNext))
                      (Q.add (Q.mul (Q.ofNat 2) (dotQ q x))
                             (Q.mul (Q.ofNat 2) (Q.mul alpha (dotQ p q)))) := by
      have h1 := dotQ_add_right q x (vecScale alpha p) (hx.trans hspLen.symm)
      have h2 := q_add_congr (q_eqv_refl (dotQ q x))
                   (q_eqv_trans (dotQ_scale_right alpha q p) (q_mul_congr (q_eqv_refl alpha) (dotQ_comm q p)))
      exact q_eqv_trans (q_mul_congr (q_eqv_refl (Q.ofNat 2)) (q_eqv_trans h1 h2)) (q_mul_add (Q.ofNat 2) _ _)
    have hrpDot : Q.eqv (dotQ p r) (Q.sub (dotQ p q) (dotQ p (matVec A x))) :=
      q_eqv_trans (dotQ_congr (vecEqv_refl p) hRes)
        (dotQ_sub_right p q (matVec A x) (hq.trans (by rw [matVec_length, hA.1.1.1])))
    have hprEq : Q.eqv (Q.sub (dotQ p q) (dotQ p (matVec A x))) rr :=
      q_eqv_trans (q_eqv_symm hrpDot) (q_eqv_trans (dotQ_comm p r) hrp)
    have haPAp : Q.eqv (Q.mul alpha (Q.mul alpha pAp)) (Q.mul alpha rr) :=
      q_mul_congr (q_eqv_refl alpha) (q_mul_div_cancel hpApNz)
    -- phi2(x) - phi2(xNext) = 2 * alpha * (p . q - p . Ax) - alpha * rr = 2 * alpha * rr - alpha * rr = alpha * rr
    let ux := dotQ x (matVec A x)
    let vx := Q.mul (Q.ofNat 2) (dotQ q x)
    let ax := Q.mul alpha (dotQ p (matVec A x))
    let aq := Q.mul alpha (dotQ p q)
    let u2 := Q.mul (Q.ofNat 2) ax
    let v2 := Q.mul (Q.ofNat 2) aq
    let ar := Q.mul alpha rr
    have hPhiN : Q.eqv (phi2 A q xNext) (Q.sub (Q.add (Q.add ux u2) ar) (Q.add vx v2)) :=
      q_sub_congr (q_eqv_trans hQuad (q_add_congr (q_eqv_refl _) haPAp)) hLin
    have hTwoDiff : Q.eqv (Q.sub v2 u2) (Q.mul (Q.ofNat 2) ar) := by
      have h1 := q_mul_sub (Q.ofNat 2) aq ax
      have h2 := q_mul_sub alpha (dotQ p q) (dotQ p (matVec A x))
      have h3 := q_eqv_trans (q_eqv_symm h2) (q_mul_congr (q_eqv_refl alpha) hprEq)
      exact q_eqv_trans (q_eqv_symm h1) (q_mul_congr (q_eqv_refl (Q.ofNat 2)) h3)
    have hTwoCancel : Q.eqv (Q.sub (Q.mul (Q.ofNat 2) ar) ar) ar := by
      have hTwo : Q.eqv (Q.mul (Q.ofNat 2) ar) (Q.add ar ar) := by
        have h2d : Q.eqv (Q.ofNat 2) (Q.add Q.one Q.one) := rfl
        exact q_eqv_trans (q_mul_congr h2d (q_eqv_refl ar))
          (q_eqv_trans (q_add_mul Q.one Q.one ar) (q_add_congr (q_one_mul ar) (q_one_mul ar)))
      have hSubR : Q.eqv (Q.sub (Q.add ar ar) ar) ar :=
        q_eqv_trans (q_add_assoc ar ar (Q.neg ar))
          (q_eqv_trans (q_add_congr (q_eqv_refl ar) (q_add_right_neg ar)) (q_add_zero ar))
      exact q_eqv_trans (q_sub_congr hTwo (q_eqv_refl ar)) hSubR
    -- (ux - vx) - ((ux + u2 + ar) - (vx + v2)) = (v2 - u2) - ar
    have hAlg : Q.eqv (Q.sub (Q.sub ux vx) (Q.sub (Q.add (Q.add ux u2) ar) (Q.add vx v2)))
                      (Q.sub (Q.sub v2 u2) ar) := by
      have h1 : Q.eqv (Q.sub (Q.add (Q.add ux u2) ar) (Q.add vx v2))
                      (Q.add (Q.sub ux vx) (Q.sub (Q.add u2 ar) v2)) := by
        refine q_eqv_trans (q_add_congr (q_add_assoc ux u2 ar) (q_neg_add vx v2)) ?_
        refine q_eqv_trans (q_add_4 ux (Q.add u2 ar) (Q.neg vx) (Q.neg v2)) ?_
        exact q_add_congr (q_eqv_refl (Q.sub ux vx)) (q_eqv_refl _)
      have h2 := q_sub_congr (q_eqv_refl (Q.sub ux vx)) h1
      have h3 : Q.eqv (Q.sub (Q.sub ux vx) (Q.add (Q.sub ux vx) (Q.sub (Q.add u2 ar) v2)))
                      (Q.neg (Q.sub (Q.add u2 ar) v2)) := by
        let s := Q.sub ux vx
        let t := Q.sub (Q.add u2 ar) v2
        refine q_eqv_trans (q_add_congr (q_eqv_refl s) (q_neg_add s t)) ?_
        refine q_eqv_trans (q_eqv_symm (q_add_assoc s (Q.neg s) (Q.neg t))) ?_
        refine q_eqv_trans (q_add_congr (q_add_right_neg s) (q_eqv_refl (Q.neg t))) ?_
        exact q_zero_add (Q.neg t)
      have h4 : Q.eqv (Q.neg (Q.sub (Q.add u2 ar) v2)) (Q.sub (Q.sub v2 u2) ar) := by
        refine q_eqv_trans (q_neg_add (Q.add u2 ar) (Q.neg v2)) ?_
        refine q_eqv_trans (q_add_congr (q_neg_add u2 ar) (q_neg_neg v2)) ?_
        refine q_eqv_trans (q_add_comm (Q.add (Q.neg u2) (Q.neg ar)) v2) ?_
        exact q_eqv_symm (q_add_assoc v2 (Q.neg u2) (Q.neg ar))
      exact q_eqv_trans h2 (q_eqv_trans h3 h4)
    have hFinal := q_eqv_trans (q_sub_congr (q_eqv_refl (phi2 A q x)) hPhiN) hAlg
    exact q_eqv_trans hFinal (q_eqv_trans (q_sub_congr hTwoDiff (q_eqv_refl ar)) hTwoCancel)
  have hEnergyLt : Q.lt (phi2 A q xNext) (phi2 A q x) :=
    q_lt_sub_iff.mpr ((q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hEnergyDrop)).mp (q_mul_pos hAlphaPos hrPos))
  have hRNextP : Q.eqv (dotQ rNext p) Q.zero := by
    have h1 := dotQ_sub_left r (vecScale alpha Ap) p (hr.trans (by rw [vecScale_length, hApLen]))
    have h2 := q_eqv_trans h1 (q_sub_congr hrp (dotQ_scale_left alpha Ap p))
    have h3 : Q.eqv (Q.mul alpha (dotQ Ap p)) rr :=
      q_eqv_trans (q_mul_congr (q_eqv_refl alpha) (dotQ_comm Ap p)) (q_mul_div_cancel hpApNz)
    exact q_eqv_trans h2 (q_eqv_trans (q_sub_congr (q_eqv_refl rr) h3) (q_sub_self rr))
  have hPNextHS : Q.eqv (dotQ pNextHS Ap) Q.zero := by
    have hrnLen : rNext.length = (vecScale betaHS p).length := by
      rw [vecSub_length r (vecScale alpha Ap) (hr.trans (by rw [vecScale_length, hApLen])), hr, vecScale_length, hp]
    have h1 := dotQ_add_left rNext (vecScale betaHS p) Ap hrnLen
    have h2 : Q.eqv (dotQ (vecScale betaHS p) Ap) (Q.neg (dotQ rNext Ap)) :=
      q_eqv_trans (dotQ_scale_left betaHS p Ap) (q_mul_div_cancel hpApNz)
    exact q_eqv_trans h1 (q_eqv_trans (q_add_congr (q_eqv_refl _) h2) (q_add_right_neg (dotQ rNext Ap)))
  have hPNextFR : Q.eqv (dotQ rNext r) Q.zero → Q.eqv (dotQ pNextFR Ap) Q.zero := by
    intro hrnr
    have hrnLen : rNext.length = (vecScale betaFR p).length := by
      rw [vecSub_length r (vecScale alpha Ap) (hr.trans (by rw [vecScale_length, hApLen])), hr, vecScale_length, hp]
    have haAp : vecEqv (vecScale alpha Ap) (vecSub r rNext) := by
      have hlen : r.length = (vecScale alpha Ap).length := hr.trans (by rw [vecScale_length, hApLen])
      have hSubSub : ∀ u v : List Q, u.length = v.length → vecEqv v (vecSub u (vecSub u v)) := by
        intro u v huv
        induction u generalizing v with
        | nil => cases v with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion huv)
        | cons a us ih =>
          cases v with
          | nil => exact False.elim (Nat.noConfusion huv)
          | cons b vs =>
            have he : Q.eqv b (Q.sub a (Q.sub a b)) :=
              q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_neg_add a (Q.neg b)))
                (q_eqv_trans (q_eqv_symm (q_add_assoc a (Q.neg a) (Q.neg (Q.neg b))))
                  (q_eqv_trans (q_add_congr (q_add_right_neg a) (q_neg_neg b)) (q_zero_add b))))
            exact ⟨he, ih vs (Nat.succ.inj huv)⟩
      exact hSubSub r (vecScale alpha Ap) hlen
    have hMulAlpha : Q.eqv (Q.mul alpha (dotQ rNext Ap)) (Q.neg rrNext) := by
      have ha1 := q_eqv_trans (dotQ_congr (vecEqv_refl rNext) haAp) (dotQ_sub_right rNext r rNext (hr.trans (by rw [vecSub_length r (vecScale alpha Ap) (hr.trans (by rw [vecScale_length, hApLen])), hr])))
      have ha0 := q_eqv_trans (q_eqv_symm (dotQ_scale_right alpha rNext Ap)) ha1
      exact q_eqv_trans ha0 (q_eqv_trans (q_sub_congr hrnr (q_eqv_refl rrNext)) (q_zero_add (Q.neg rrNext)))
    have hBetaPAp : Q.eqv (Q.mul alpha (Q.mul betaFR pAp)) rrNext := by
      have hb1 : Q.eqv (Q.mul alpha (Q.mul betaFR pAp)) (Q.mul betaFR (Q.mul alpha pAp)) := q_mul_left_comm alpha betaFR pAp
      have hb2 : Q.eqv (Q.mul betaFR (Q.mul alpha pAp)) (Q.mul betaFR rr) := q_mul_congr (q_eqv_refl betaFR) (q_mul_div_cancel hpApNz)
      exact q_eqv_trans hb1 (q_eqv_trans hb2 (q_mul_div_cancel hrrNz))
    have hSum : Q.eqv (Q.mul alpha (dotQ pNextFR Ap)) Q.zero := by
      have h1 := dotQ_add_left rNext (vecScale betaFR p) Ap hrnLen
      have h2 := q_eqv_trans h1 (q_add_congr (q_eqv_refl (dotQ rNext Ap)) (dotQ_scale_left betaFR p Ap))
      have h3 := q_eqv_trans (q_mul_congr (q_eqv_refl alpha) h2) (q_mul_add alpha (dotQ rNext Ap) (Q.mul betaFR pAp))
      exact q_eqv_trans h3 (q_eqv_trans (q_add_congr hMulAlpha hBetaPAp) (q_add_left_neg rrNext))
    have hAlphaNz : ¬ Q.eqv alpha Q.zero := q_ne_zero_of_pos hAlphaPos
    have hInv := q_mul_congr (q_eqv_refl (Q.inv alpha)) hSum
    have hL := q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv alpha) alpha (dotQ pNextFR Ap)))
                 (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv alpha) alpha) (q_mul_inv_cancel hAlphaNz)) (q_eqv_refl _)) (q_one_mul _))
    exact q_eqv_trans (q_eqv_symm hL) (q_eqv_trans hInv (q_mul_zero (Q.inv alpha)))
  exact ⟨hpApPos, hAlphaPos, hResNext, hEnergyDrop, hEnergyLt, hRNextP, hPNextHS, hPNextFR⟩


-- ===========================================================================
-- Section 4: CG Trajectory, Krylov Orthogonality & Finite-n Termination
-- ===========================================================================

structure CGState where
  x : List Q
  r : List Q
  p : List Q

private def cgInit (A : List (List Q)) (q x0 : List Q) : CGState :=
  let r0 := vecSub q (matVec A x0)
  ⟨x0, r0, r0⟩

private def cgStepRaw (A : List (List Q)) (st : CGState) : CGState :=
  let Ap := matVec A st.p
  let rr := dotQ st.r st.r
  let pAp := dotQ st.p Ap
  let alpha := Q.div rr pAp
  let xNext := vecAdd st.x (vecScale alpha st.p)
  let rNext := vecSub st.r (vecScale alpha Ap)
  let rrNext := dotQ rNext rNext
  let beta := Q.div rrNext rr
  let pNext := vecAdd rNext (vecScale beta st.p)
  ⟨xNext, rNext, pNext⟩

private def cgStep (A : List (List Q)) (st : CGState) : CGState :=
  if vecZeroB st.r then st else cgStepRaw A st

private def cgTrace (A : List (List Q)) (q x0 : List Q) : Nat → CGState
  | 0 => cgInit A q x0
  | k + 1 => cgStep A (cgTrace A q x0 k)

private def cgSol (A : List (List Q)) (q x0 : List Q) (k : Nat) : List Q :=
  (cgTrace A q x0 k).x

private def cgRes (A : List (List Q)) (q x0 : List Q) (k : Nat) : List Q :=
  (cgTrace A q x0 k).r

private def cgDir (A : List (List Q)) (q x0 : List Q) (k : Nat) : List Q :=
  (cgTrace A q x0 k).p

private theorem cgStep_eq_raw {A : List (List Q)} {st : CGState} (hnz : ¬ vecEqv st.r (vecZero st.r.length)) :
    cgStep A st = cgStepRaw A st := by
  unfold cgStep
  have hf : vecZeroB st.r = false := (vecZeroB_false_iff st.r).mpr hnz
  rw [hf]
  rfl

private theorem cgTrace_lengths_and_res (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSquareMat n A) (hq : q.length = n) (hx0 : x0.length = n) :
    ∀ k : Nat,
      (cgSol A q x0 k).length = n ∧
      (cgRes A q x0 k).length = n ∧
      (cgDir A q x0 k).length = n ∧
      vecEqv (cgRes A q x0 k) (vecSub q (matVec A (cgSol A q x0 k))) := by
  intro k
  induction k with
  | zero =>
    have hr0 : (cgRes A q x0 0).length = n := by
      change (vecSub q (matVec A x0)).length = n
      rw [vecSub_length q (matVec A x0) (by rw [hq, matVec_length, hA.1]), hq]
    exact ⟨hx0, hr0, hr0, vecEqv_refl _⟩
  | succ m ih =>
    rcases ih with ⟨hxLen, hrLen, hpLen, hResM⟩
    let st := cgTrace A q x0 m
    have hxSt : st.x.length = n := hxLen
    have hrSt : st.r.length = n := hrLen
    have hpSt : st.p.length = n := hpLen
    have hResSt : vecEqv st.r (vecSub q (matVec A st.x)) := hResM
    cases hz : vecZeroB st.r with
    | true =>
      have hStep : cgTrace A q x0 (m + 1) = st := by
        change cgStep A st = st
        unfold cgStep
        rw [hz]
        rfl
      change (cgTrace A q x0 (m + 1)).x.length = n ∧ (cgTrace A q x0 (m + 1)).r.length = n ∧
             (cgTrace A q x0 (m + 1)).p.length = n ∧ vecEqv (cgTrace A q x0 (m + 1)).r (vecSub q (matVec A (cgTrace A q x0 (m + 1)).x))
      rw [hStep]
      exact ⟨hxSt, hrSt, hpSt, hResSt⟩
    | false =>
      have hStep : cgTrace A q x0 (m + 1) = cgStepRaw A st := by
        change cgStep A st = cgStepRaw A st
        unfold cgStep
        rw [hz]
        rfl
      let Ap := matVec A st.p
      let rr := dotQ st.r st.r
      let pAp := dotQ st.p Ap
      let alpha := Q.div rr pAp
      let xNext := vecAdd st.x (vecScale alpha st.p)
      let rNext := vecSub st.r (vecScale alpha Ap)
      let beta := Q.div (dotQ rNext rNext) rr
      let pNext := vecAdd rNext (vecScale beta st.p)
      have hApLen : Ap.length = n := by change (matVec A st.p).length = n; rw [matVec_length, hA.1]
      have hxN : xNext.length = n := by
        change (vecAdd st.x (vecScale alpha st.p)).length = n
        rw [vecAdd_length st.x (vecScale alpha st.p) (by rw [vecScale_length, hxSt, hpSt]), hxSt]
      have hrN : rNext.length = n := by
        change (vecSub st.r (vecScale alpha Ap)).length = n
        rw [vecSub_length st.r (vecScale alpha Ap) (by rw [vecScale_length, hrSt, hApLen]), hrSt]
      have hpN : pNext.length = n := by
        change (vecAdd rNext (vecScale beta st.p)).length = n
        rw [vecAdd_length rNext (vecScale beta st.p) (by rw [vecScale_length, hrN, hpSt]), hrN]
      have hAxN : vecEqv (matVec A xNext) (vecAdd (matVec A st.x) (vecScale alpha Ap)) :=
        vecEqv_trans (matVec_add A st.x (vecScale alpha st.p) (by rw [vecScale_length, hxSt, hpSt]))
          (vecAdd_congr (vecEqv_refl (matVec A st.x)) (matVec_scale A alpha st.p))
      have hResN : vecEqv rNext (vecSub q (matVec A xNext)) := by
        have hsub := vecSub_congr (vecEqv_refl q) hAxN
        have h1 := vecSub_congr hResSt (vecEqv_refl (vecScale alpha Ap))
        have hcomp : ∀ u v w : List Q, u.length = v.length → v.length = w.length →
            vecEqv (vecSub (vecSub u v) w) (vecSub u (vecAdd v w)) := by
          intro u v w huv hvw
          induction u generalizing v w with
          | nil =>
            cases v with
            | nil => cases w with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hvw)
            | cons _ _ => exact False.elim (Nat.noConfusion huv)
          | cons a us ihu =>
            cases v with
            | nil => exact False.elim (Nat.noConfusion huv)
            | cons b vs =>
              cases w with
              | nil => exact False.elim (Nat.noConfusion hvw)
              | cons c ws =>
                have he : Q.eqv (Q.sub (Q.sub a b) c) (Q.sub a (Q.add b c)) :=
                  q_eqv_trans (q_add_assoc a (Q.neg b) (Q.neg c))
                    (q_add_congr (q_eqv_refl a) (q_eqv_symm (q_neg_add b c)))
                exact ⟨he, ihu vs ws (Nat.succ.inj huv) (Nat.succ.inj hvw)⟩
        have hmvLen : (matVec A st.x).length = (vecScale alpha Ap).length := by
          rw [matVec_length, hA.1, vecScale_length, hApLen]
        have h12 := vecEqv_trans h1 (hcomp q (matVec A st.x) (vecScale alpha Ap) (hq.trans (by rw [matVec_length, hA.1])) hmvLen)
        exact vecEqv_trans h12 (vecEqv_symm hsub)
      change (cgTrace A q x0 (m + 1)).x.length = n ∧ (cgTrace A q x0 (m + 1)).r.length = n ∧
             (cgTrace A q x0 (m + 1)).p.length = n ∧ vecEqv (cgTrace A q x0 (m + 1)).r (vecSub q (matVec A (cgTrace A q x0 (m + 1)).x))
      rw [hStep]
      exact ⟨hxN, hrN, hpN, hResN⟩

-- Theorem 6: Full inductive Krylov residual orthogonality and A-conjugacy invariant
theorem mesanet_cg_krylov_inductive_orthogonality_universal
    (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSymSPD n A) (hq : q.length = n) (hx0 : x0.length = n) :
    ∀ k : Nat, (∀ j : Nat, j ≤ k → ¬ vecEqv (cgRes A q x0 j) (vecZero n)) →
      (cgSol A q x0 k).length = n ∧
      (cgRes A q x0 k).length = n ∧
      (cgDir A q x0 k).length = n ∧
      vecEqv (cgRes A q x0 k) (vecSub q (matVec A (cgSol A q x0 k))) ∧
      Q.eqv (dotQ (cgRes A q x0 k) (cgDir A q x0 k)) (dotQ (cgRes A q x0 k) (cgRes A q x0 k)) ∧
      Q.lt Q.zero (dotQ (cgDir A q x0 k) (matVec A (cgDir A q x0 k))) ∧
      (∀ j : Nat, j < k →
        Q.eqv (dotQ (cgRes A q x0 k) (cgRes A q x0 j)) Q.zero ∧
        Q.eqv (dotQ (cgRes A q x0 k) (cgDir A q x0 j)) Q.zero ∧
        Q.eqv (dotQ (cgDir A q x0 k) (matVec A (cgDir A q x0 j))) Q.zero) := by
  have hStrong : ∀ k : Nat, (∀ j : Nat, j ≤ k → ¬ vecEqv (cgRes A q x0 j) (vecZero n)) →
      ∀ m : Nat, m ≤ k →
        (cgSol A q x0 m).length = n ∧
        (cgRes A q x0 m).length = n ∧
        (cgDir A q x0 m).length = n ∧
        vecEqv (cgRes A q x0 m) (vecSub q (matVec A (cgSol A q x0 m))) ∧
        Q.eqv (dotQ (cgRes A q x0 m) (cgDir A q x0 m)) (dotQ (cgRes A q x0 m) (cgRes A q x0 m)) ∧
        Q.lt Q.zero (dotQ (cgDir A q x0 m) (matVec A (cgDir A q x0 m))) ∧
        (∀ j : Nat, j < m →
          Q.eqv (dotQ (cgRes A q x0 m) (cgRes A q x0 j)) Q.zero ∧
          Q.eqv (dotQ (cgRes A q x0 m) (cgDir A q x0 j)) Q.zero ∧
          Q.eqv (dotQ (cgDir A q x0 m) (matVec A (cgDir A q x0 j))) Q.zero) := by
    intro k
    induction k with
    | zero =>
      intro hk0 m hm
      cases m with
      | succ m' => exact False.elim (Nat.not_succ_le_zero m' hm)
      | zero =>
        have hr0Len : (cgRes A q x0 0).length = n := by
          change (vecSub q (matVec A x0)).length = n
          rw [vecSub_length q (matVec A x0) (by rw [hq, matVec_length, hA.1.1.1]), hq]
        have hr0nz : ¬ vecEqv (cgRes A q x0 0) (vecZero n) := hk0 0 (Nat.le_refl 0)
        have hp0Pos : Q.lt Q.zero (dotQ (cgDir A q x0 0) (matVec A (cgDir A q x0 0))) :=
          hA.2 (cgRes A q x0 0) hr0Len hr0nz
        refine ⟨hx0, hr0Len, hr0Len, vecEqv_refl _, q_eqv_refl _, hp0Pos, ?_⟩
        intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
    | succ k ih =>
      intro hk1 m hm
      have hk : ∀ j : Nat, j ≤ k → ¬ vecEqv (cgRes A q x0 j) (vecZero n) :=
        fun j hj => hk1 j (Nat.le_trans hj (Nat.le_succ k))
      have hPrev := ih hk
      rcases hPrev k (Nat.le_refl k) with ⟨hxLen, hrLen, hpLen, hResK, hrpK, hpApPosK, hOrthoK⟩
      have hrknz : ¬ vecEqv (cgRes A q x0 k) (vecZero n) := hk k (Nat.le_refl k)
      have hrknz' : ¬ vecEqv (cgTrace A q x0 k).r (vecZero (cgTrace A q x0 k).r.length) := by
        change ¬ vecEqv (cgRes A q x0 k) (vecZero (cgRes A q x0 k).length)
        rw [hrLen]; exact hrknz
      have hStepEq : cgTrace A q x0 (k + 1) = cgStepRaw A (cgTrace A q x0 k) :=
        cgStep_eq_raw hrknz'
      let st := cgTrace A q x0 k
      have hxSt : st.x.length = n := hxLen
      have hrSt : st.r.length = n := hrLen
      have hpSt : st.p.length = n := hpLen
      have hResSt : vecEqv st.r (vecSub q (matVec A st.x)) := hResK
      have hrnzSt : ¬ vecEqv st.r (vecZero n) := hrknz
      have hrpSt : Q.eqv (dotQ st.r st.p) (dotQ st.r st.r) := hrpK
      let Ap := matVec A st.p
      let rr := dotQ st.r st.r
      let pAp := dotQ st.p Ap
      let alpha := Q.div rr pAp
      let xNext := vecAdd st.x (vecScale alpha st.p)
      let rNext := vecSub st.r (vecScale alpha Ap)
      let rrNext := dotQ rNext rNext
      let beta := Q.div rrNext rr
      let pNext := vecAdd rNext (vecScale beta st.p)
      have hxNextEq : cgSol A q x0 (k + 1) = xNext := by unfold cgSol; rw [hStepEq]; rfl
      have hrNextEq : cgRes A q x0 (k + 1) = rNext := by unfold cgRes; rw [hStepEq]; rfl
      have hpNextEq : cgDir A q x0 (k + 1) = pNext := by unfold cgDir; rw [hStepEq]; rfl
      rcases mesanet_cg_step_energy_descent_and_orthogonality_universal n A q st.x st.r st.p hA hq hxSt hrSt hpSt hResSt hrnzSt hrpSt with
        ⟨_, hAlphaPos, hResNext, _, _, hRNextPk, _, hPNextFR_cond⟩
      have hApLen : Ap.length = n := by change (matVec A st.p).length = n; rw [matVec_length, hA.1.1.1]
      have hxNextLen : xNext.length = n := by
        change (vecAdd st.x (vecScale alpha st.p)).length = n
        rw [vecAdd_length st.x (vecScale alpha st.p) (by rw [vecScale_length, hxSt, hpSt]), hxSt]
      have hrNextLen : rNext.length = n := by
        change (vecSub st.r (vecScale alpha Ap)).length = n
        rw [vecSub_length st.r (vecScale alpha Ap) (by rw [vecScale_length, hrSt, hApLen]), hrSt]
      have hpNextLen : pNext.length = n := by
        change (vecAdd rNext (vecScale beta st.p)).length = n
        rw [vecAdd_length rNext (vecScale beta st.p) (by rw [vecScale_length, hrNextLen, hpSt]), hrNextLen]
      have hRNextP_all : ∀ j : Nat, j ≤ k → Q.eqv (dotQ rNext (cgDir A q x0 j)) Q.zero := by
        intro j hj
        cases Nat.eq_or_lt_of_le hj with
        | inl heq => rw [heq]; exact hRNextPk
        | inr hlt =>
          rcases hOrthoK j hlt with ⟨_, _, hpkApj⟩
          have hpjLen : (cgDir A q x0 j).length = n := (hPrev j (Nat.le_of_lt hlt)).2.2.1
          have h1 := dotQ_sub_left st.r (vecScale alpha Ap) (cgDir A q x0 j) (hrSt.trans (by rw [vecScale_length, hApLen]))
          have hrkPj : Q.eqv (dotQ st.r (cgDir A q x0 j)) Q.zero := (hOrthoK j hlt).2.1
          have hApPj : Q.eqv (dotQ Ap (cgDir A q x0 j)) Q.zero :=
            q_eqv_trans (q_eqv_symm (hA.1.2 st.p (cgDir A q x0 j) hpSt hpjLen)) hpkApj
          have hsAp : Q.eqv (dotQ (vecScale alpha Ap) (cgDir A q x0 j)) Q.zero :=
            q_eqv_trans (dotQ_scale_left alpha Ap (cgDir A q x0 j))
              (q_eqv_trans (q_mul_congr (q_eqv_refl alpha) hApPj) (q_mul_zero alpha))
          exact q_eqv_trans h1 (q_eqv_trans (q_sub_congr hrkPj hsAp) (q_sub_self Q.zero))
      have hRNextR_all : ∀ j : Nat, j ≤ k → Q.eqv (dotQ rNext (cgRes A q x0 j)) Q.zero := by
        intro j hj
        cases j with
        | zero =>
          change Q.eqv (dotQ rNext (cgRes A q x0 0)) Q.zero
          have hr0p0 : cgRes A q x0 0 = cgDir A q x0 0 := rfl
          rw [hr0p0]
          exact hRNextP_all 0 (Nat.zero_le k)
        | succ t =>
          have htLe : t ≤ k := Nat.le_of_lt hj
          have hrtLen : (cgRes A q x0 t).length = n := (hPrev t htLe).2.1
          have hrtnz : ¬ vecEqv (cgTrace A q x0 t).r (vecZero (cgTrace A q x0 t).r.length) := by
            change ¬ vecEqv (cgRes A q x0 t) (vecZero (cgRes A q x0 t).length)
            rw [hrtLen]; exact hk t htLe
          have hStepT : cgTrace A q x0 (t + 1) = cgStepRaw A (cgTrace A q x0 t) := cgStep_eq_raw hrtnz
          let stm := cgTrace A q x0 t
          let rmt := (cgStepRaw A stm).r
          let betam := Q.div (dotQ rmt rmt) (dotQ stm.r stm.r)
          have hr1Eq : cgRes A q x0 (t + 1) = rmt := by unfold cgRes; rw [hStepT]
          have hp1Eq : cgDir A q x0 (t + 1) = vecAdd (cgRes A q x0 (t + 1)) (vecScale betam stm.p) := by
            rw [hr1Eq]
            unfold cgDir
            rw [hStepT]
            rfl
          have hrt1Len : (cgRes A q x0 (t + 1)).length = n := (hPrev (t + 1) hj).2.1
          have hptLen : stm.p.length = n := (hPrev t htLe).2.2.1
          have hdAdd := dotQ_add_right rNext (cgRes A q x0 (t + 1)) (vecScale betam stm.p)
                          (hrt1Len.trans (by rw [vecScale_length, hptLen]))
          have hPNext0 : Q.eqv (dotQ rNext (vecAdd (cgRes A q x0 (t + 1)) (vecScale betam stm.p))) Q.zero := by
            rw [← hp1Eq]; exact hRNextP_all (t + 1) hj
          have hPrev0 : Q.eqv (dotQ rNext (vecScale betam stm.p)) Q.zero :=
            q_eqv_trans (dotQ_scale_right betam rNext stm.p)
              (q_eqv_trans (q_mul_congr (q_eqv_refl betam) (hRNextP_all t htLe)) (q_mul_zero betam))
          have hSum0 := q_eqv_trans (q_eqv_symm hdAdd) hPNext0
          have hSub := q_sub_congr hSum0 hPrev0
          have hClean : Q.eqv (Q.sub (Q.add (dotQ rNext (cgRes A q x0 (t + 1))) (dotQ rNext (vecScale betam stm.p)))
                                     (dotQ rNext (vecScale betam stm.p)))
                              (dotQ rNext (cgRes A q x0 (t + 1))) :=
            q_eqv_trans (q_add_assoc _ _ _)
              (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_right_neg _)) (q_add_zero _))
          exact q_eqv_trans (q_eqv_symm hClean) (q_eqv_trans hSub (q_sub_self Q.zero))
      have hrNextRk : Q.eqv (dotQ rNext st.r) Q.zero := hRNextR_all k (Nat.le_refl k)
      have hPNextApk : Q.eqv (dotQ pNext Ap) Q.zero := hPNextFR_cond hrNextRk
      have hrpNext : Q.eqv (dotQ rNext pNext) rrNext := by
        have hd1 := dotQ_add_right rNext rNext (vecScale beta st.p) (hrNextLen.trans (by rw [vecScale_length, hpSt]))
        have hb0 : Q.eqv (dotQ rNext (vecScale beta st.p)) Q.zero :=
          q_eqv_trans (dotQ_scale_right beta rNext st.p)
            (q_eqv_trans (q_mul_congr (q_eqv_refl beta) hRNextPk) (q_mul_zero beta))
        exact q_eqv_trans hd1 (q_eqv_trans (q_add_congr (q_eqv_refl rrNext) hb0) (q_add_zero rrNext))
      have hrNextNz : ¬ vecEqv rNext (vecZero n) := by rw [← hrNextEq]; exact hk1 (k + 1) (Nat.le_refl (k + 1))
      have hrrNextPos : Q.lt Q.zero rrNext := normSqQ_pos_of_nonZero (by rw [hrNextLen]; exact hrNextNz)
      have hpNextNz : ¬ vecEqv pNext (vecZero n) := by
        intro hpz
        have h0 : Q.eqv (dotQ rNext pNext) Q.zero :=
          q_eqv_trans (dotQ_congr (vecEqv_refl rNext) hpz) (dotQ_zero_right rNext n)
        exact q_ne_zero_of_pos hrrNextPos (q_eqv_trans (q_eqv_symm hrpNext) h0)
      have hpNextApPos : Q.lt Q.zero (dotQ pNext (matVec A pNext)) := hA.2 pNext hpNextLen hpNextNz
      have hPNextAp_all : ∀ j : Nat, j ≤ k → Q.eqv (dotQ pNext (matVec A (cgDir A q x0 j))) Q.zero := by
        intro j hj
        cases Nat.eq_or_lt_of_le hj with
        | inl heq => rw [heq]; exact hPNextApk
        | inr hlt =>
          rcases hPrev j (Nat.le_of_lt hlt) with ⟨hxjLen, hrjLen, hpjLen, hResJ, hrpJ, _, _⟩
          have hrjnz : ¬ vecEqv (cgRes A q x0 j) (vecZero n) := hk j (Nat.le_of_lt hlt)
          have hrjnz' : ¬ vecEqv (cgTrace A q x0 j).r (vecZero (cgTrace A q x0 j).r.length) := by
            change ¬ vecEqv (cgRes A q x0 j) (vecZero (cgRes A q x0 j).length); rw [hrjLen]; exact hrjnz
          have hStepJ : cgTrace A q x0 (j + 1) = cgStepRaw A (cgTrace A q x0 j) := cgStep_eq_raw hrjnz'
          let stj := cgTrace A q x0 j
          have hxjSt : stj.x.length = n := hxjLen
          have hrjSt : stj.r.length = n := hrjLen
          have hpjSt : stj.p.length = n := hpjLen
          let Apj := matVec A stj.p
          let alphaj := Q.div (dotQ stj.r stj.r) (dotQ stj.p Apj)
          have hAlphaJPos : Q.lt Q.zero alphaj :=
            (mesanet_cg_step_energy_descent_and_orthogonality_universal n A q stj.x stj.r stj.p hA hq
              hxjSt hrjSt hpjSt hResJ hrjnz hrpJ).2.1
          have hAlphaJNz : ¬ Q.eqv alphaj Q.zero := q_ne_zero_of_pos hAlphaJPos
          have hrj1Eq : cgRes A q x0 (j + 1) = vecSub stj.r (vecScale alphaj Apj) := by
            unfold cgRes; rw [hStepJ]; rfl
          have hApjLen : Apj.length = n := by change (matVec A stj.p).length = n; rw [matVec_length, hA.1.1.1]
          have haApj : vecEqv (vecScale alphaj Apj) (vecSub stj.r (cgRes A q x0 (j + 1))) := by
            rw [hrj1Eq]
            have hSubSub : ∀ u v : List Q, u.length = v.length → vecEqv v (vecSub u (vecSub u v)) := by
              intro u v huv
              induction u generalizing v with
              | nil => cases v with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion huv)
              | cons a us ihu =>
                cases v with
                | nil => exact False.elim (Nat.noConfusion huv)
                | cons b vs =>
                  have he : Q.eqv b (Q.sub a (Q.sub a b)) :=
                    q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_neg_add a (Q.neg b)))
                      (q_eqv_trans (q_eqv_symm (q_add_assoc a (Q.neg a) (Q.neg (Q.neg b))))
                        (q_eqv_trans (q_add_congr (q_add_right_neg a) (q_neg_neg b)) (q_zero_add b))))
                  exact ⟨he, ihu vs (Nat.succ.inj huv)⟩
            exact hSubSub stj.r (vecScale alphaj Apj) (hrjSt.trans (by rw [vecScale_length, hApjLen]))
          have hrj1Len : (cgRes A q x0 (j + 1)).length = n := (hPrev (j + 1) hlt).2.1
          have hrNextApj : Q.eqv (Q.mul alphaj (dotQ rNext Apj)) Q.zero := by
            have ha1 := q_eqv_trans (q_eqv_symm (dotQ_scale_right alphaj rNext Apj)) (dotQ_congr (vecEqv_refl rNext) haApj)
            have ha2 := q_eqv_trans ha1 (dotQ_sub_right rNext stj.r (cgRes A q x0 (j + 1)) (hrjSt.trans hrj1Len.symm))
            have h0a := hRNextR_all j (Nat.le_of_lt hlt)
            have h0b := hRNextR_all (j + 1) hlt
            exact q_eqv_trans ha2 (q_eqv_trans (q_sub_congr h0a h0b) (q_sub_self Q.zero))
          have hpkApj0 : Q.eqv (dotQ st.p Apj) Q.zero := (hOrthoK j hlt).2.2
          have hMul0 : Q.eqv (Q.mul alphaj (dotQ pNext Apj)) Q.zero := by
            have hd1 := dotQ_add_left rNext (vecScale beta st.p) Apj (hrNextLen.trans (by rw [vecScale_length, hpSt]))
            have hd4 : Q.eqv (dotQ (vecScale beta st.p) Apj) Q.zero :=
              q_eqv_trans (dotQ_scale_left beta st.p Apj) (q_eqv_trans (q_mul_congr (q_eqv_refl beta) hpkApj0) (q_mul_zero beta))
            exact q_eqv_trans (q_mul_congr (q_eqv_refl alphaj) hd1)
              (q_eqv_trans (q_mul_add alphaj (dotQ rNext Apj) (dotQ (vecScale beta st.p) Apj))
                (q_eqv_trans (q_add_congr hrNextApj (q_eqv_trans (q_mul_congr (q_eqv_refl alphaj) hd4) (q_mul_zero alphaj))) (q_add_zero Q.zero)))
          have hL := q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv alphaj) alphaj (dotQ pNext Apj)))
                       (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv alphaj) alphaj) (q_mul_inv_cancel hAlphaJNz)) (q_eqv_refl _)) (q_one_mul _))
          exact q_eqv_trans (q_eqv_symm hL) (q_eqv_trans (q_mul_congr (q_eqv_refl (Q.inv alphaj)) hMul0) (q_mul_zero (Q.inv alphaj)))
      have hCurr :
          (cgSol A q x0 (k + 1)).length = n ∧
          (cgRes A q x0 (k + 1)).length = n ∧
          (cgDir A q x0 (k + 1)).length = n ∧
          vecEqv (cgRes A q x0 (k + 1)) (vecSub q (matVec A (cgSol A q x0 (k + 1)))) ∧
          Q.eqv (dotQ (cgRes A q x0 (k + 1)) (cgDir A q x0 (k + 1))) (dotQ (cgRes A q x0 (k + 1)) (cgRes A q x0 (k + 1))) ∧
          Q.lt Q.zero (dotQ (cgDir A q x0 (k + 1)) (matVec A (cgDir A q x0 (k + 1)))) ∧
          (∀ j : Nat, j < k + 1 →
            Q.eqv (dotQ (cgRes A q x0 (k + 1)) (cgRes A q x0 j)) Q.zero ∧
            Q.eqv (dotQ (cgRes A q x0 (k + 1)) (cgDir A q x0 j)) Q.zero ∧
            Q.eqv (dotQ (cgDir A q x0 (k + 1)) (matVec A (cgDir A q x0 j))) Q.zero) := by
        rw [hxNextEq, hrNextEq, hpNextEq]
        refine ⟨hxNextLen, hrNextLen, hpNextLen, hResNext, hrpNext, hpNextApPos, ?_⟩
        intro j hj
        have hjLe : j ≤ k := Nat.le_of_lt_succ hj
        exact ⟨hRNextR_all j hjLe, hRNextP_all j hjLe, hPNextAp_all j hjLe⟩
      cases Nat.eq_or_lt_of_le hm with
      | inl heq => rw [heq]; exact hCurr
      | inr hlt => exact hPrev m (Nat.le_of_lt_succ hlt)
  intro k hk
  exact hStrong k hk k (Nat.le_refl k)

-- Linear combination & finite-dimensional termination helpers (Theorem 7)
private def linComb (n : Nat) : List Q → List (List Q) → List Q
  | [], _ => vecZero n
  | _ :: _, [] => vecZero n
  | c :: cs, v :: vs => vecAdd (vecScale c v) (linComb n cs vs)

private theorem linComb_length (n : Nat) (cs : List Q) (vs : List (List Q))
    (hLen : cs.length = vs.length) (hvLen : ∀ v ∈ vs, v.length = n) :
    (linComb n cs vs).length = n := by
  induction cs generalizing vs with
  | nil => exact vecZero_length n
  | cons c cs' ih =>
    cases vs with
    | nil => exact False.elim (Nat.noConfusion hLen)
    | cons v vs' =>
      have hv : v.length = n := hvLen v (List.Mem.head vs')
      have hRest : (linComb n cs' vs').length = n :=
        ih vs' (Nat.succ.inj hLen) (fun w hw => hvLen w (List.Mem.tail v hw))
      change (vecAdd (vecScale c v) (linComb n cs' vs')).length = n
      rw [vecAdd_length (vecScale c v) (linComb n cs' vs') (by rw [vecScale_length, hv, hRest]), vecScale_length, hv]

private theorem dotQ_linComb_right (n : Nat) (w : List Q) (cs : List Q) (vs : List (List Q))
    (hLen : cs.length = vs.length) (hvLen : ∀ v ∈ vs, v.length = n)
    (hOrth : ∀ v ∈ vs, Q.eqv (dotQ w v) Q.zero) :
    Q.eqv (dotQ w (linComb n cs vs)) Q.zero := by
  induction cs generalizing vs with
  | nil => exact dotQ_zero_right w n
  | cons c cs' ih =>
    cases vs with
    | nil => exact dotQ_zero_right w n
    | cons v vs' =>
      have hv : v.length = n := hvLen v (List.Mem.head vs')
      have hRestLen : (linComb n cs' vs').length = n :=
        linComb_length n cs' vs' (Nat.succ.inj hLen) (fun u hu => hvLen u (List.Mem.tail v hu))
      have hd1 := dotQ_add_right w (vecScale c v) (linComb n cs' vs') (by rw [vecScale_length, hv, hRestLen])
      have hc0 : Q.eqv (dotQ w (vecScale c v)) Q.zero :=
        q_eqv_trans (dotQ_scale_right c w v) (q_eqv_trans (q_mul_congr (q_eqv_refl c) (hOrth v (List.Mem.head vs'))) (q_mul_zero c))
      have hr0 := ih vs' (Nat.succ.inj hLen) (fun u hu => hvLen u (List.Mem.tail v hu)) (fun u hu => hOrth u (List.Mem.tail v hu))
      exact q_eqv_trans hd1 (q_eqv_trans (q_add_congr hc0 hr0) (q_add_zero Q.zero))

private def pairwiseOrtho : List (List Q) → Prop
  | [] => True
  | v :: vs => (∀ w ∈ vs, Q.eqv (dotQ v w) Q.zero) ∧ pairwiseOrtho vs

private theorem ortho_linear_independent (n : Nat) (vs : List (List Q))
    (hOrth : pairwiseOrtho vs) (hLen : ∀ v ∈ vs, v.length = n) (hNZ : ∀ v ∈ vs, ¬ vecEqv v (vecZero n)) :
    ∀ cs : List Q, cs.length = vs.length → vecEqv (linComb n cs vs) (vecZero n) → vecEqv cs (vecZero cs.length) := by
  induction vs with
  | nil =>
    intro cs hcs _
    cases cs with
    | nil => trivial
    | cons _ _ => exact False.elim (Nat.noConfusion hcs)
  | cons v vs' ih =>
    intro cs hcs hComb
    cases cs with
    | nil => exact False.elim (Nat.noConfusion hcs)
    | cons c cs' =>
      have hvLen : v.length = n := hLen v (List.Mem.head vs')
      have hvNz : ¬ vecEqv v (vecZero n) := hNZ v (List.Mem.head vs')
      have hvsLen : ∀ w ∈ vs', w.length = n := fun w hw => hLen w (List.Mem.tail v hw)
      have hRestLen : (linComb n cs' vs').length = n := linComb_length n cs' vs' (Nat.succ.inj hcs) hvsLen
      have hDot0 : Q.eqv (dotQ v (linComb n (c :: cs') (v :: vs'))) Q.zero :=
        q_eqv_trans (dotQ_congr (vecEqv_refl v) hComb) (dotQ_zero_right v n)
      have hd1 := dotQ_add_right v (vecScale c v) (linComb n cs' vs') (by rw [vecScale_length, hvLen, hRestLen])
      have hd2 := dotQ_linComb_right n v cs' vs' (Nat.succ.inj hcs) hvsLen hOrth.1
      have hcVV : Q.eqv (Q.mul c (normSqQ v)) Q.zero := by
        have hsum := q_eqv_trans (q_eqv_symm hd1) hDot0
        have h3 := q_eqv_trans (q_add_congr (dotQ_scale_right c v v) hd2) (q_add_zero _)
        exact q_eqv_trans (q_eqv_symm h3) hsum
      have hvvPos : Q.lt Q.zero (normSqQ v) := normSqQ_pos_of_nonZero (by rw [hvLen]; exact hvNz)
      have hvvNz : ¬ Q.eqv (normSqQ v) Q.zero := q_ne_zero_of_pos hvvPos
      have hc0 : Q.eqv c Q.zero := by
        have hInv := q_mul_congr hcVV (q_eqv_refl (Q.inv (normSqQ v)))
        have hL := q_eqv_trans (q_mul_assoc c (normSqQ v) (Q.inv (normSqQ v)))
                     (q_eqv_trans (q_mul_congr (q_eqv_refl c) (q_mul_inv_cancel hvvNz)) (q_mul_one c))
        exact q_eqv_trans (q_eqv_symm hL) (q_eqv_trans hInv (q_zero_mul (Q.inv (normSqQ v))))
      have hScale0 : vecEqv (vecScale c v) (vecZero n) := by
        clear hComb hDot0 hd1
        have hs : ∀ u : List Q, vecEqv (vecScale Q.zero u) (vecZero u.length) := by
          intro u
          induction u with
          | nil => trivial
          | cons a us ihu => exact ⟨q_zero_mul a, ihu⟩
        have h1 := vecScale_congr hc0 (vecEqv_refl v)
        have h2 := hs v
        rw [hvLen] at h2
        exact vecEqv_trans h1 h2
      have hTail0 : vecEqv (linComb n cs' vs') (vecZero n) := by
        have hAdd0 := vecEqv_trans (vecEqv_symm (vecAdd_congr hScale0 (vecEqv_refl (linComb n cs' vs')))) hComb
        have hzAdd : ∀ u : List Q, vecEqv (vecAdd (vecZero u.length) u) u := by
          intro u
          induction u with
          | nil => trivial
          | cons a us ihu => exact ⟨q_zero_add a, ihu⟩
        have hz := hzAdd (linComb n cs' vs')
        rw [hRestLen] at hz
        exact vecEqv_trans (vecEqv_symm hz) hAdd0
      exact ⟨hc0, ih hOrth.2 hvsLen (fun w hw => hNZ w (List.Mem.tail v hw)) cs' (Nat.succ.inj hcs) hTail0⟩

private def vHead : List Q → Q
  | [] => Q.zero
  | a :: _ => a

private def vTail : List Q → List Q
  | [] => []
  | _ :: xs => xs

private def findNonZeroHead : List (List Q) → Option (List (List Q) × List Q × List (List Q))
  | [] => none
  | v :: vs =>
    if Q.beq (vHead v) Q.zero then
      match findNonZeroHead vs with
      | none => none
      | some (pref, vp, suff) => some (v :: pref, vp, suff)
    else
      some ([], v, vs)

private theorem findNonZeroHead_none_iff (vs : List (List Q)) :
    findNonZeroHead vs = none → ∀ v ∈ vs, Q.eqv (vHead v) Q.zero := by
  induction vs with
  | nil => intro _ v hv; cases hv
  | cons v vs' ih =>
    intro hNone
    unfold findNonZeroHead at hNone
    cases hb : Q.beq (vHead v) Q.zero with
    | false =>
      rw [hb] at hNone
      cases hNone
    | true =>
      rw [hb] at hNone
      have hv0 : Q.eqv (vHead v) Q.zero := (dec_eq_true_iff _ _).mp hb
      cases hsub : findNonZeroHead vs' with
      | some _ => rw [hsub] at hNone; cases hNone
      | none =>
        intro w hw
        cases hw with
        | head _ => exact hv0
        | tail _ ht => exact ih hsub w ht

private theorem findNonZeroHead_some_spec (vs : List (List Q)) (pref : List (List Q)) (vp : List Q) (suff : List (List Q))
    (hSome : findNonZeroHead vs = some (pref, vp, suff)) :
    vs = pref ++ vp :: suff ∧ ¬ Q.eqv (vHead vp) Q.zero := by
  induction vs generalizing pref vp suff with
  | nil => cases hSome
  | cons v vs' ih =>
    unfold findNonZeroHead at hSome
    cases hb : Q.beq (vHead v) Q.zero with
    | false =>
      rw [hb] at hSome
      cases hSome
      refine ⟨rfl, (dec_eq_false_iff _ _).mp hb⟩
    | true =>
      rw [hb] at hSome
      cases hsub : findNonZeroHead vs' with
      | none => rw [hsub] at hSome; cases hSome
      | some res =>
        cases res with
        | mk p' r2 =>
          cases r2 with
          | mk vp' s' =>
            have hr := ih p' vp' s' hsub
            rw [hsub] at hSome
            cases hSome
            refine ⟨by rw [hr.1]; rfl, hr.2⟩

private theorem vecEqv_zero_cons_split {n : Nat} {v : List Q} (hv : v.length = n + 1) :
    vecEqv v (vecZero (n + 1)) ↔ Q.eqv (vHead v) Q.zero ∧ vecEqv (vTail v) (vecZero n) := by
  cases v with
  | nil => exact False.elim (Nat.noConfusion hv)
  | cons a xs =>
    constructor
    · intro h; exact h
    · intro h; exact h

private theorem linComb_head_tail (n : Nat) (cs : List Q) (vs : List (List Q))
    (hcs : cs.length = vs.length) (hv : ∀ v ∈ vs, v.length = n + 1) :
    Q.eqv (vHead (linComb (n + 1) cs vs)) (dotQ cs (vs.map vHead)) ∧
    vecEqv (vTail (linComb (n + 1) cs vs)) (linComb n cs (vs.map vTail)) := by
  induction cs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨q_eqv_refl Q.zero, vecEqv_refl (vecZero n)⟩
    | cons _ _ => exact False.elim (Nat.noConfusion hcs)
  | cons c cs' ih =>
    cases vs with
    | nil => exact False.elim (Nat.noConfusion hcs)
    | cons v vs' =>
      have hv1 : v.length = n + 1 := hv v (List.Mem.head vs')
      have hRest := ih vs' (Nat.succ.inj hcs) (fun w hw => hv w (List.Mem.tail v hw))
      cases v with
      | nil => exact False.elim (Nat.noConfusion hv1)
      | cons a xs =>
        have hlcLen : (linComb (n + 1) cs' vs').length = n + 1 :=
          linComb_length (n + 1) cs' vs' (Nat.succ.inj hcs) (fun w hw => hv w (List.Mem.tail (a :: xs) hw))
        cases hlc : linComb (n + 1) cs' vs' with
        | nil => rw [hlc] at hlcLen; exact False.elim (Nat.noConfusion hlcLen)
        | cons b ys =>
          have hL : linComb (n + 1) (c :: cs') ((a :: xs) :: vs') = (Q.add (Q.mul c a) b) :: vecAdd (vecScale c xs) ys := by
            unfold linComb
            rw [hlc]
            rfl
          rw [hL]
          have hbh : Q.eqv b (dotQ cs' (vs'.map vHead)) := by rw [hlc] at hRest; exact hRest.1
          have hyt : vecEqv ys (linComb n cs' (vs'.map vTail)) := by rw [hlc] at hRest; exact hRest.2
          exact ⟨q_add_congr (q_eqv_refl _) hbh, vecAdd_congr (vecEqv_refl _) hyt⟩

private theorem list_mem_append_elim {α : Type} {l1 l2 : List α} {x : α} :
    x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
  induction l1 with
  | nil => intro h; exact Or.inr h
  | cons a t ih =>
    intro h
    cases h with
    | head _ => exact Or.inl (List.Mem.head t)
    | tail _ ht =>
      cases ih ht with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h2 => exact Or.inr h2

private theorem list_mem_append_left {α : Type} {l1 l2 : List α} {x : α} (h : x ∈ l1) : x ∈ l1 ++ l2 := by
  induction l1 with
  | nil => cases h
  | cons a t ih =>
    cases h with
    | head _ => exact List.Mem.head (t ++ l2)
    | tail _ ht => exact List.Mem.tail a (ih ht)

private theorem list_mem_append_right {α : Type} (l1 : List α) {l2 : List α} {x : α} (h : x ∈ l2) : x ∈ l1 ++ l2 := by
  induction l1 with
  | nil => exact h
  | cons a t ih => exact List.Mem.tail a ih

private theorem list_mem_map_elim {α β : Type} (f : α → β) (l : List α) (y : β) :
    y ∈ l.map f → ∃ x : α, x ∈ l ∧ f x = y := by
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    cases h with
    | head _ => exact ⟨a, List.Mem.head t, rfl⟩
    | tail _ ht =>
      rcases ih ht with ⟨x, hxt, hfx⟩
      exact ⟨x, List.Mem.tail a hxt, hfx⟩

private theorem list_length_append {α : Type} (l1 l2 : List α) : (l1 ++ l2).length = l1.length + l2.length := by
  induction l1 with
  | nil => change l2.length = 0 + l2.length; exact (Nat.zero_add l2.length).symm
  | cons a t ih => change (t ++ l2).length + 1 = (t.length + 1) + l2.length; rw [ih]; exact Nat.add_right_comm t.length l2.length 1

private theorem list_length_map {α β : Type} (f : α → β) (l : List α) : (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => change (t.map f).length + 1 = t.length + 1; rw [ih]

private theorem list_take_append_drop_eq {α : Type} (k : Nat) (l : List α) :
    l.take k ++ l.drop k = l := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a t => change a :: (t.take k ++ t.drop k) = a :: t; rw [ih t]

private theorem list_length_take_le {α : Type} (k : Nat) (l : List α) (h : k ≤ l.length) :
    (l.take k).length = k := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => exact False.elim (Nat.not_succ_le_zero k h)
    | cons a t => change (t.take k).length + 1 = k + 1; rw [ih t (Nat.le_of_succ_le_succ h)]

private theorem nat_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ k ih => change (a + k + 1) - (k + 1) = a; rw [Nat.succ_sub_succ, ih]

private theorem list_length_drop_le {α : Type} (k : Nat) (l : List α) (h : k ≤ l.length) :
    (l.drop k).length = l.length - k := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => exact False.elim (Nat.not_succ_le_zero k h)
    | cons a t =>
      change (t.drop k).length = t.length + 1 - (k + 1)
      rw [Nat.succ_sub_succ, ih t (Nat.le_of_succ_le_succ h)]

private theorem linComb_append_elim (n : Nat) (cs1 cs2 : List Q) (pref : List (List Q)) (vp : List Q) (suff : List (List Q))
    (h1 : cs1.length = pref.length) (h2 : cs2.length = suff.length)
    (hvp : vp.length = n) (hpref : ∀ v ∈ pref, v.length = n) (hsuff : ∀ v ∈ suff, v.length = n)
    (cp : Q) :
    vecEqv (linComb n (cs1 ++ cp :: cs2) (pref ++ vp :: suff))
           (vecAdd (vecScale cp vp) (linComb n (cs1 ++ cs2) (pref ++ suff))) := by
  induction cs1 generalizing pref with
  | nil =>
    cases pref with
    | nil => exact vecEqv_refl _
    | cons _ _ => exact False.elim (Nat.noConfusion h1)
  | cons c cs1' ih =>
    cases pref with
    | nil => exact False.elim (Nat.noConfusion h1)
    | cons v pref' =>
      have hvLen := hpref v (List.Mem.head pref')
      have ihStep := ih pref' (Nat.succ.inj h1) (fun w hw => hpref w (List.Mem.tail v hw))
      -- vecAdd (c*v) (cp*vp + rest) = vecAdd (cp*vp) (vecAdd (c*v) rest)
      have hlen1 : (linComb n (cs1' ++ cp :: cs2) (pref' ++ vp :: suff)).length = n := by
        apply linComb_length
        · rw [list_length_append, list_length_append, Nat.succ.inj h1]; change pref'.length + (cs2.length + 1) = pref'.length + (suff.length + 1); rw [h2]
        · intro w hw
          cases list_mem_append_elim hw with
          | inl hp => exact hpref w (List.Mem.tail v hp)
          | inr hs =>
            cases hs with
            | head _ => exact hvp
            | tail _ hss => exact hsuff w hss
      have hlen2 : (linComb n (cs1' ++ cs2) (pref' ++ suff)).length = n := by
        apply linComb_length
        · rw [list_length_append, list_length_append, Nat.succ.inj h1, h2]
        · intro w hw
          cases list_mem_append_elim hw with
          | inl hp => exact hpref w (List.Mem.tail v hp)
          | inr hs => exact hsuff w hs
      have hSwap : ∀ x y z : List Q, x.length = n → y.length = n → z.length = n →
          vecEqv (vecAdd x (vecAdd y z)) (vecAdd y (vecAdd x z)) := by
        intro x y z hx hy hz
        clear ih ihStep h1 h2 hvp hpref hsuff hvLen hlen1 hlen2
        induction n generalizing x y z with
        | zero =>
          cases x with
          | nil =>
            cases y with
            | nil => trivial
            | cons _ _ => exact False.elim (Nat.noConfusion hy)
          | cons _ _ => exact False.elim (Nat.noConfusion hx)
        | succ m ihm =>
          cases x with
          | nil => exact False.elim (Nat.noConfusion hx)
          | cons a xs =>
            cases y with
            | nil => exact False.elim (Nat.noConfusion hy)
            | cons b ys =>
              cases z with
              | nil => exact False.elim (Nat.noConfusion hz)
              | cons d zs => exact ⟨q_add_left_comm a b d, ihm xs ys zs (Nat.succ.inj hx) (Nat.succ.inj hy) (Nat.succ.inj hz)⟩
      exact vecEqv_trans (vecAdd_congr (vecEqv_refl (vecScale c v)) ihStep)
        (hSwap (vecScale c v) (vecScale cp vp) (linComb n (cs1' ++ cs2) (pref' ++ suff))
          (by rw [vecScale_length, hvLen]) (by rw [vecScale_length, hvp]) hlen2)

private theorem vecAdd_four_comm (m : Nat) (a b c1 d : List Q)
    (ha : a.length = m) (hb : b.length = m) (hc1 : c1.length = m) (hd : d.length = m) :
    vecEqv (vecAdd (vecAdd a b) (vecAdd c1 d)) (vecAdd (vecAdd a c1) (vecAdd b d)) := by
  induction m generalizing a b c1 d with
  | zero => cases a <;> cases b <;> cases c1 <;> cases d <;> trivial
  | succ m' ihm =>
    cases a with | nil => exact False.elim (Nat.noConfusion ha) | cons xa xas =>
    cases b with | nil => exact False.elim (Nat.noConfusion hb) | cons xb xbs =>
    cases c1 with | nil => exact False.elim (Nat.noConfusion hc1) | cons xc xcs =>
    cases d with | nil => exact False.elim (Nat.noConfusion hd) | cons xd xds =>
    exact ⟨q_add_4 xa xb xc xd, ihm xas xbs xcs xds (Nat.succ.inj ha) (Nat.succ.inj hb) (Nat.succ.inj hc1) (Nat.succ.inj hd)⟩

private theorem linComb_elim_sub (n : Nat) (cs : List Q) (rest : List (List Q)) (vp : List Q)
    (hcs : cs.length = rest.length) (hvp : vp.length = n) (hrest : ∀ v ∈ rest, v.length = n) :
    let ratios := rest.map (fun w => Q.div (vHead w) (vHead vp))
    let elim := rest.map (fun w => vecSub w (vecScale (Q.div (vHead w) (vHead vp)) vp))
    vecEqv (vecAdd (vecScale (Q.neg (dotQ cs ratios)) vp) (linComb n cs rest)) (linComb n cs elim) := by
  intro ratios elim
  induction cs generalizing rest with
  | nil =>
    cases rest with
    | nil =>
      change vecEqv (vecAdd (vecScale (Q.neg Q.zero) vp) (vecZero n)) (vecZero n)
      have hzScale : ∀ u : List Q, vecEqv (vecScale (Q.neg Q.zero) u) (vecZero u.length) := by
        intro u
        induction u with
        | nil => trivial
        | cons a us ihu => exact ⟨q_zero_mul a, ihu⟩
      have h1 := hzScale vp
      rw [hvp] at h1
      have hzAdd : ∀ u : List Q, vecEqv (vecAdd (vecZero u.length) u) u := by
        intro u
        induction u with
        | nil => trivial
        | cons a us ihu => exact ⟨q_zero_add a, ihu⟩
      have h2 := hzAdd (vecZero n)
      rw [vecZero_length n] at h2
      exact vecEqv_trans (vecAdd_congr h1 (vecEqv_refl (vecZero n))) h2
    | cons _ _ => exact False.elim (Nat.noConfusion hcs)
  | cons c cs' ih =>
    cases rest with
    | nil => exact False.elim (Nat.noConfusion hcs)
    | cons w rest' =>
      have hwLen := hrest w (List.Mem.head rest')
      have hRestLen := linComb_length n cs' rest' (Nat.succ.inj hcs) (fun u hu => hrest u (List.Mem.tail w hu))
      have ihStep := ih rest' (Nat.succ.inj hcs) (fun u hu => hrest u (List.Mem.tail w hu))
      -- Componentwise: -(c*r + s)*vp + (c*w + restSum) = c*(w - r*vp) + (-s*vp + restSum)
      let r := Q.div (vHead w) (vHead vp)
      let s := dotQ cs' (rest'.map (fun u => Q.div (vHead u) (vHead vp)))
      have hScaleDist : vecEqv (vecScale (Q.neg (Q.add (Q.mul c r) s)) vp)
                               (vecAdd (vecScale (Q.neg (Q.mul c r)) vp) (vecScale (Q.neg s) vp)) := by
        have hNeg : Q.eqv (Q.neg (Q.add (Q.mul c r) s)) (Q.add (Q.neg (Q.mul c r)) (Q.neg s)) := q_neg_add (Q.mul c r) s
        have hd : ∀ a b : Q, ∀ u : List Q, vecEqv (vecScale (Q.add a b) u) (vecAdd (vecScale a u) (vecScale b u)) := by
          intro a b u
          induction u with
          | nil => trivial
          | cons x xs ihu => exact ⟨q_add_mul a b x, ihu⟩
        exact vecEqv_trans (vecScale_congr hNeg (vecEqv_refl vp)) (hd (Q.neg (Q.mul c r)) (Q.neg s) vp)
      have hScaleSub : vecEqv (vecAdd (vecScale (Q.neg (Q.mul c r)) vp) (vecScale c w))
                              (vecScale c (vecSub w (vecScale r vp))) := by
        have hAux : ∀ u v : List Q, u.length = v.length →
            vecEqv (vecAdd (vecScale (Q.neg (Q.mul c r)) u) (vecScale c v))
                   (vecScale c (vecSub v (vecScale r u))) := by
          intro u v huv
          induction u generalizing v with
          | nil => cases v with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion huv)
          | cons x xs ihv =>
            cases v with
            | nil => exact False.elim (Nat.noConfusion huv)
            | cons y ys =>
              have hx : Q.eqv (Q.add (Q.mul (Q.neg (Q.mul c r)) x) (Q.mul c y)) (Q.mul c (Q.sub y (Q.mul r x))) := by
                have h1 := q_neg_mul (Q.mul c r) x
                have h2 := q_mul_assoc c r x
                have h3 := q_neg_congr h2
                have h4 := q_mul_neg c (Q.mul r x)
                have h5 := q_eqv_trans h1 (q_eqv_trans h3 (q_eqv_symm h4))
                exact q_eqv_trans (q_add_comm _ _) (q_eqv_trans (q_add_congr (q_eqv_refl _) h5) (q_eqv_symm (q_mul_add c y (Q.neg (Q.mul r x)))))
              exact ⟨hx, ihv ys (Nat.succ.inj huv)⟩
        exact hAux vp w (hvp.trans hwLen.symm)
      have hStep1 := vecAdd_congr hScaleDist (vecEqv_refl (vecAdd (vecScale c w) (linComb n cs' rest')))
      have hStep2 := vecAdd_four_comm n (vecScale (Q.neg (Q.mul c r)) vp) (vecScale (Q.neg s) vp) (vecScale c w) (linComb n cs' rest')
                       (by rw [vecScale_length, hvp]) (by rw [vecScale_length, hvp]) (by rw [vecScale_length, hwLen]) hRestLen
      exact vecEqv_trans hStep1 (vecEqv_trans hStep2 (vecAdd_congr hScaleSub ihStep))

private theorem vecZeroB_append_nonZero_mid_aux :
    ∀ cs1 cs2 : List Q, ∀ cp : Q,
      ¬ vecEqv (cs1 ++ cs2) (vecZero (cs1 ++ cs2).length) →
      ¬ vecEqv (cs1 ++ cp :: cs2) (vecZero (cs1 ++ cp :: cs2).length) := by
  intro cs1
  induction cs1 with
  | nil =>
    intro cs2 cp hnz hz
    exact hnz hz.2
  | cons c cs1' ih =>
    intro cs2 cp hnz hz
    exact ih cs2 cp (fun h => hnz ⟨hz.1, h⟩) hz.2

private theorem vecZeroB_append_nonZero_mid {cs1 cs2 : List Q} {cp : Q}
    (hnz : ¬ vecEqv (cs1 ++ cs2) (vecZero (cs1 ++ cs2).length)) :
    ¬ vecEqv (cs1 ++ cp :: cs2) (vecZero (cs1 ++ cp :: cs2).length) :=
  vecZeroB_append_nonZero_mid_aux cs1 cs2 cp hnz

private theorem exists_linear_dep_of_gt_dim (n : Nat) :
    ∀ vs : List (List Q), (∀ v ∈ vs, v.length = n) → n < vs.length →
      ∃ cs : List Q, cs.length = vs.length ∧ ¬ vecEqv cs (vecZero cs.length) ∧ vecEqv (linComb n cs vs) (vecZero n) := by
  induction n with
  | zero =>
    intro vs hv hgt
    cases vs with
    | nil => exact False.elim (Nat.not_lt_zero 0 hgt)
    | cons v vs' =>
      refine ⟨Q.one :: vecZero vs'.length, by rw [List.length_cons, List.length_cons, vecZero_length], ?_, ?_⟩
      · intro hz
        have h10 : Q.eqv Q.one Q.zero := hz.1
        cases h10
      · have hv0 : v.length = 0 := hv v (List.Mem.head vs')
        cases v with
        | nil => trivial
        | cons _ _ => exact False.elim (Nat.noConfusion hv0)
  | succ m ih =>
    intro vs hv hgt
    cases hfind : findNonZeroHead vs with
    | none =>
      have hAll0 := findNonZeroHead_none_iff vs hfind
      have hTailsLen : ∀ u ∈ vs.map vTail, u.length = m := by
        intro u hu
        rcases list_mem_map_elim vTail vs u hu with ⟨v, hvMem, hveq⟩
        rw [← hveq]
        have hv1 := hv v hvMem
        cases v with
        | nil => exact False.elim (Nat.noConfusion hv1)
        | cons _ xs => exact Nat.succ.inj hv1
      have hmLt : m < (vs.map vTail).length := by
        rw [list_length_map]
        exact Nat.lt_trans (Nat.lt_succ_self m) hgt
      rcases ih (vs.map vTail) hTailsLen hmLt with ⟨cs, hcsLen, hcsNz, hComb⟩
      rw [list_length_map] at hcsLen
      refine ⟨cs, hcsLen, hcsNz, ?_⟩
      have hHT := linComb_head_tail m cs vs hcsLen hv
      have hlcLen := linComb_length (m + 1) cs vs hcsLen hv
      refine (vecEqv_zero_cons_split hlcLen).mpr ⟨?_, vecEqv_trans hHT.2 hComb⟩
      have hDot0 : Q.eqv (dotQ cs (vs.map vHead)) Q.zero := by
        have hmap0 : ∀ l : List (List Q), (∀ v ∈ l, Q.eqv (vHead v) Q.zero) →
            ∀ c : List Q, Q.eqv (dotQ c (l.map vHead)) Q.zero := by
          intro l hl c
          induction c generalizing l with
          | nil => exact q_eqv_refl Q.zero
          | cons a as ihc =>
            cases l with
            | nil => exact q_eqv_refl Q.zero
            | cons x xs =>
              exact q_eqv_trans (q_add_congr (q_eqv_trans (q_mul_congr (q_eqv_refl a) (hl x (List.Mem.head xs))) (q_mul_zero a))
                                             (ihc xs (fun y hy => hl y (List.Mem.tail x hy)))) (q_add_zero Q.zero)
        exact hmap0 vs hAll0 cs
      exact q_eqv_trans hHT.1 hDot0
    | some res =>
      rcases res with ⟨pref, vp, suff⟩
      rcases findNonZeroHead_some_spec vs pref vp suff hfind with ⟨hvsEq, hvpNz⟩
      let rest := pref ++ suff
      have hvpLen : vp.length = m + 1 := hv vp (by rw [hvsEq]; exact list_mem_append_right pref (List.Mem.head suff))
      have hprefLen : ∀ v ∈ pref, v.length = m + 1 := fun v hvMem => hv v (by rw [hvsEq]; exact list_mem_append_left hvMem)
      have hsuffLen : ∀ v ∈ suff, v.length = m + 1 := fun v hvMem => hv v (by rw [hvsEq]; exact list_mem_append_right pref (List.Mem.tail vp hvMem))
      have hrestLen : ∀ v ∈ rest, v.length = m + 1 := by
        intro v hvMem
        cases list_mem_append_elim hvMem with
        | inl h1 => exact hprefLen v h1
        | inr h2 => exact hsuffLen v h2
      let elim := rest.map (fun w => vecSub w (vecScale (Q.div (vHead w) (vHead vp)) vp))
      have helimLen : ∀ u ∈ elim, u.length = m + 1 := by
        intro u hu
        rcases list_mem_map_elim _ rest u hu with ⟨w, hwMem, hweq⟩
        rw [← hweq]
        have hw1 := hrestLen w hwMem
        rw [vecSub_length w (vecScale (Q.div (vHead w) (vHead vp)) vp) (by rw [vecScale_length, hw1, hvpLen]), hw1]
      have helimHead0 : ∀ u ∈ elim, Q.eqv (vHead u) Q.zero := by
        intro u hu
        rcases list_mem_map_elim _ rest u hu with ⟨w, hwMem, hweq⟩
        rw [← hweq]
        have hw1 := hrestLen w hwMem
        cases w with
        | nil => exact False.elim (Nat.noConfusion hw1)
        | cons aw xw =>
          cases vp with
          | nil => exact False.elim (Nat.noConfusion hvpLen)
          | cons ap xp =>
            change Q.eqv (Q.sub aw (Q.mul (Q.div aw ap) ap)) Q.zero
            exact q_eqv_trans (q_sub_congr (q_eqv_refl aw) (q_mul_div_cancel hvpNz)) (q_sub_self aw)
      have hTailsLen : ∀ u ∈ elim.map vTail, u.length = m := by
        intro u hu
        rcases list_mem_map_elim vTail elim u hu with ⟨w, hwMem, hweq⟩
        rw [← hweq]
        have hw1 := helimLen w hwMem
        cases w with
        | nil => exact False.elim (Nat.noConfusion hw1)
        | cons _ _ => exact Nat.succ.inj hw1
      have hmLtElim : m < (elim.map vTail).length := by
        rw [list_length_map, list_length_map]
        have hlenVs : vs.length = rest.length + 1 := by
          rw [hvsEq, list_length_append]
          change pref.length + (suff.length + 1) = (pref ++ suff).length + 1
          rw [list_length_append]
          exact (Nat.add_assoc pref.length suff.length 1).symm
        rw [hlenVs] at hgt
        exact Nat.lt_of_succ_lt_succ hgt
      rcases ih (elim.map vTail) hTailsLen hmLtElim with ⟨csRest, hcsRestLen, hcsRestNz, hElimTailComb⟩
      rw [list_length_map, list_length_map] at hcsRestLen
      have hElimComb : vecEqv (linComb (m + 1) csRest elim) (vecZero (m + 1)) := by
        have hHT := linComb_head_tail m csRest elim (by rw [list_length_map, hcsRestLen]) helimLen
        have hlcLen := linComb_length (m + 1) csRest elim (by rw [list_length_map, hcsRestLen]) helimLen
        refine (vecEqv_zero_cons_split hlcLen).mpr ⟨?_, vecEqv_trans hHT.2 hElimTailComb⟩
        have hmap0 : ∀ l : List (List Q), (∀ v ∈ l, Q.eqv (vHead v) Q.zero) →
            ∀ c : List Q, Q.eqv (dotQ c (l.map vHead)) Q.zero := by
          intro l hl c
          induction c generalizing l with
          | nil => exact q_eqv_refl Q.zero
          | cons a as ihc =>
            cases l with
            | nil => exact q_eqv_refl Q.zero
            | cons x xs =>
              exact q_eqv_trans (q_add_congr (q_eqv_trans (q_mul_congr (q_eqv_refl a) (hl x (List.Mem.head xs))) (q_mul_zero a))
                                             (ihc xs (fun y hy => hl y (List.Mem.tail x hy)))) (q_add_zero Q.zero)
        exact q_eqv_trans hHT.1 (hmap0 elim helimHead0 csRest)
      let ratios := rest.map (fun w => Q.div (vHead w) (vHead vp))
      let cp := Q.neg (dotQ csRest ratios)
      let cs1 := csRest.take pref.length
      let cs2 := csRest.drop pref.length
      have hcsSplit : csRest = cs1 ++ cs2 := (list_take_append_drop_eq pref.length csRest).symm
      have hPrefLe : pref.length ≤ csRest.length := by
        rw [hcsRestLen, list_length_append]
        exact Nat.le_add_right pref.length suff.length
      have hcs1Len : cs1.length = pref.length := list_length_take_le pref.length csRest hPrefLe
      have hcs2Len : cs2.length = suff.length := by
        rw [list_length_drop_le pref.length csRest hPrefLe, hcsRestLen, list_length_append, Nat.add_comm pref.length suff.length, nat_add_sub_cancel]
      let cs := cs1 ++ cp :: cs2
      have hcsLen : cs.length = vs.length := by
        rw [hvsEq, list_length_append, list_length_append]
        change cs1.length + (cs2.length + 1) = pref.length + (suff.length + 1)
        rw [hcs1Len, hcs2Len]
      have hcsNz : ¬ vecEqv cs (vecZero cs.length) := by
        have hnz1 : ¬ vecEqv (cs1 ++ cs2) (vecZero (cs1 ++ cs2).length) := by
          rw [← hcsSplit]; exact hcsRestNz
        exact vecZeroB_append_nonZero_mid hnz1
      have hApp := linComb_append_elim (m + 1) cs1 cs2 pref vp suff hcs1Len hcs2Len hvpLen hprefLen hsuffLen cp
      have hSub := linComb_elim_sub (m + 1) csRest rest vp hcsRestLen hvpLen hrestLen
      have hApp' : vecEqv (linComb (m + 1) cs vs)
                          (vecAdd (vecScale cp vp) (linComb (m + 1) csRest rest)) := by
        rw [hvsEq]
        rw [← hcsSplit] at hApp
        exact hApp
      exact ⟨cs, hcsLen, hcsNz, vecEqv_trans hApp' (vecEqv_trans hSub hElimComb)⟩

private def cgResidualPrefix (A : List (List Q)) (q x0 : List Q) : Nat → List (List Q)
  | 0 => [cgRes A q x0 0]
  | k + 1 => cgResidualPrefix A q x0 k ++ [cgRes A q x0 (k + 1)]

private theorem cgResidualPrefix_length (A : List (List Q)) (q x0 : List Q) (k : Nat) :
    (cgResidualPrefix A q x0 k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih => change (cgResidualPrefix A q x0 m ++ [cgRes A q x0 (m + 1)]).length = m + 2; rw [list_length_append, ih]; rfl

private theorem cgResidualPrefix_mem_iff (A : List (List Q)) (q x0 : List Q) (k : Nat) (v : List Q) :
    v ∈ cgResidualPrefix A q x0 k → ∃ j : Nat, j ≤ k ∧ v = cgRes A q x0 j := by
  induction k with
  | zero =>
    intro h
    cases h with
    | head _ => exact ⟨0, Nat.le_refl 0, rfl⟩
    | tail _ h0 => cases h0
  | succ m ih =>
    intro h
    cases list_mem_append_elim h with
    | inl hl =>
      rcases ih hl with ⟨j, hj, rfl⟩
      exact ⟨j, Nat.le_trans hj (Nat.le_succ m), rfl⟩
    | inr hr =>
      cases hr with
      | head _ => exact ⟨m + 1, Nat.le_refl (m + 1), rfl⟩
      | tail _ h0 => cases h0

private theorem cgResidualPrefix_ortho (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSymSPD n A) (hq : q.length = n) (hx0 : x0.length = n) :
    ∀ k : Nat, (∀ j : Nat, j ≤ k → ¬ vecEqv (cgRes A q x0 j) (vecZero n)) →
      pairwiseOrtho (cgResidualPrefix A q x0 k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ hm => False.elim (by cases hm), trivial⟩
  | succ m ih =>
    intro hm1
    have hm : ∀ j : Nat, j ≤ m → ¬ vecEqv (cgRes A q x0 j) (vecZero n) :=
      fun j hj => hm1 j (Nat.le_trans hj (Nat.le_succ m))
    have ihP := ih hm
    have hK := (mesanet_cg_krylov_inductive_orthogonality_universal n A q x0 hA hq hx0 (m + 1) hm1).2.2.2.2.2.2
    have hApp : ∀ l : List (List Q), pairwiseOrtho l → ∀ w : List Q, (∀ u ∈ l, Q.eqv (dotQ u w) Q.zero) →
        pairwiseOrtho (l ++ [w]) := by
      intro l hl w hwu
      induction l with
      | nil => exact ⟨fun _ hm => False.elim (by cases hm), trivial⟩
      | cons u us ihl =>
        refine ⟨?_, ihl hl.2 (fun z hz => hwu z (List.Mem.tail u hz))⟩
        intro z hz
        cases list_mem_append_elim hz with
        | inl h1 => exact hl.1 z h1
        | inr h2 =>
          cases h2 with
          | head _ => exact hwu u (List.Mem.head us)
          | tail _ h0 => cases h0
    apply hApp (cgResidualPrefix A q x0 m) ihP (cgRes A q x0 (m + 1))
    intro u hu
    rcases cgResidualPrefix_mem_iff A q x0 m u hu with ⟨j, hj, rfl⟩
    exact q_eqv_trans (dotQ_comm _ _) (hK j (Nat.lt_succ_of_le hj)).1

private def findCgZeroStep (A : List (List Q)) (q x0 : List Q) : Nat → Option Nat
  | 0 => if vecZeroB (cgRes A q x0 0) then some 0 else none
  | k + 1 =>
    match findCgZeroStep A q x0 k with
    | some j => some j
    | none => if vecZeroB (cgRes A q x0 (k + 1)) then some (k + 1) else none

private theorem findCgZeroStep_none_bool (A : List (List Q)) (q x0 : List Q) :
    ∀ b s : Nat, findCgZeroStep A q x0 b = none → s ≤ b → vecZeroB (cgRes A q x0 s) = false := by
  intro b
  induction b with
  | zero =>
    intro s hb hs
    unfold findCgZeroStep at hb
    cases hzb : vecZeroB (cgRes A q x0 0) with
    | false => rw [Nat.eq_zero_of_le_zero hs]; exact hzb
    | true => rw [hzb] at hb; cases hb
  | succ b' ihb =>
    intro s hb hs
    unfold findCgZeroStep at hb
    cases hsub : findCgZeroStep A q x0 b' with
    | some _ => rw [hsub] at hb; cases hb
    | none =>
      rw [hsub] at hb
      cases hzb : vecZeroB (cgRes A q x0 (b' + 1)) with
      | true => rw [hzb] at hb; cases hb
      | false =>
        cases Nat.eq_or_lt_of_le hs with
        | inl heq => rw [heq]; exact hzb
        | inr hlt => exact ihb s hsub (Nat.le_of_lt_succ hlt)

private theorem findCgZeroStep_none_spec (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSquareMat n A) (hq : q.length = n) (hx0 : x0.length = n)
    (b : Nat) (hb : findCgZeroStep A q x0 b = none) :
    ∀ s : Nat, s ≤ b → ¬ vecEqv (cgRes A q x0 s) (vecZero n) := by
  intro s hs
  have hLenS := (cgTrace_lengths_and_res n A q x0 hA hq hx0 s).2.1
  have hFalse := findCgZeroStep_none_bool A q x0 b s hb hs
  intro hz
  exact (vecZeroB_false_iff (cgRes A q x0 s)).mp hFalse (vecEqv_vecZero_len hLenS rfl hz)

private theorem findCgZeroStep_some_spec (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSquareMat n A) (hq : q.length = n) (hx0 : x0.length = n) (k j : Nat)
    (hSome : findCgZeroStep A q x0 k = some j) :
    j ≤ k ∧ vecEqv (cgRes A q x0 j) (vecZero n) := by
  induction k generalizing j with
  | zero =>
    unfold findCgZeroStep at hSome
    cases hz : vecZeroB (cgRes A q x0 0) with
    | false => rw [hz] at hSome; cases hSome
    | true =>
      rw [hz] at hSome
      cases hSome
      have hr0Len := (cgTrace_lengths_and_res n A q x0 hA hq hx0 0).2.1
      refine ⟨Nat.le_refl 0, vecEqv_vecZero_len rfl hr0Len ((vecZeroB_true_iff _).mp hz)⟩
  | succ m ih =>
    unfold findCgZeroStep at hSome
    cases hsub : findCgZeroStep A q x0 m with
    | some j0 =>
      rw [hsub] at hSome
      cases hSome
      have hr := ih j hsub
      exact ⟨Nat.le_trans hr.1 (Nat.le_succ m), hr.2⟩
    | none =>
      rw [hsub] at hSome
      cases hz : vecZeroB (cgRes A q x0 (m + 1)) with
      | false => rw [hz] at hSome; cases hSome
      | true =>
        rw [hz] at hSome
        cases hSome
        have hLenM1 := (cgTrace_lengths_and_res n A q x0 hA hq hx0 (m + 1)).2.1
        exact ⟨Nat.le_refl (m + 1), vecEqv_vecZero_len rfl hLenM1 ((vecZeroB_true_iff _).mp hz)⟩

-- Theorem 7: Linear independence of orthogonal nonzero vectors, dim+1 linear dependence, and exact <= n CG termination
theorem orthogonal_nonzero_dim_termination_universal
    (n : Nat) (A : List (List Q)) (q x0 : List Q)
    (hA : isSymSPD n A) (hq : q.length = n) (hx0 : x0.length = n) :
    (∀ vs : List (List Q), pairwiseOrtho vs → (∀ v ∈ vs, v.length = n) →
      (∀ v ∈ vs, ¬ vecEqv v (vecZero n)) →
      ∀ cs : List Q, cs.length = vs.length → vecEqv (linComb n cs vs) (vecZero n) → vecEqv cs (vecZero cs.length)) ∧
    (∀ vs : List (List Q), (∀ v ∈ vs, v.length = n) → n < vs.length →
      ∃ cs : List Q, cs.length = vs.length ∧ ¬ vecEqv cs (vecZero cs.length) ∧ vecEqv (linComb n cs vs) (vecZero n)) ∧
    (∃ k : Nat, k ≤ n ∧ vecEqv (cgRes A q x0 k) (vecZero n) ∧ vecEqv (matVec A (cgSol A q x0 k)) q) := by
  refine ⟨fun vs hO hL hNZ => ortho_linear_independent n vs hO hL hNZ, exists_linear_dep_of_gt_dim n, ?_⟩
  cases hfind : findCgZeroStep A q x0 n with
  | some k =>
    rcases findCgZeroStep_some_spec n A q x0 hA.1.1 hq hx0 n k hfind with ⟨hkLe, hkZero⟩
    have hResK := (cgTrace_lengths_and_res n A q x0 hA.1.1 hq hx0 k).2.2.2
    have hSubZero : vecEqv (vecSub q (matVec A (cgSol A q x0 k))) (vecZero q.length) := by
      rw [hq]; exact vecEqv_trans (vecEqv_symm hResK) hkZero
    have hEqQ : vecEqv (matVec A (cgSol A q x0 k)) q :=
      vecEqv_symm ((vecSub_zero_iff q (matVec A (cgSol A q x0 k)) (by rw [hq, matVec_length, hA.1.1.1])).mp hSubZero)
    exact ⟨k, hkLe, hkZero, hEqQ⟩
  | none =>
    exfalso
    have hAllNZ := findCgZeroStep_none_spec n A q x0 hA.1.1 hq hx0 n hfind
    let vs := cgResidualPrefix A q x0 n
    have hVsLen : ∀ v ∈ vs, v.length = n := by
      intro v hv
      rcases cgResidualPrefix_mem_iff A q x0 n v hv with ⟨j, _, rfl⟩
      exact (cgTrace_lengths_and_res n A q x0 hA.1.1 hq hx0 j).2.1
    have hVsNZ : ∀ v ∈ vs, ¬ vecEqv v (vecZero n) := by
      intro v hv
      rcases cgResidualPrefix_mem_iff A q x0 n v hv with ⟨j, hj, rfl⟩
      exact hAllNZ j hj
    have hVsOrtho : pairwiseOrtho vs := cgResidualPrefix_ortho n A q x0 hA hq hx0 n hAllNZ
    have hGt : n < vs.length := by change n < (cgResidualPrefix A q x0 n).length; rw [cgResidualPrefix_length]; exact Nat.lt_succ_self n
    rcases exists_linear_dep_of_gt_dim n vs hVsLen hGt with ⟨cs, hcsLen, hcsNz, hComb0⟩
    exact hcsNz (ortho_linear_independent n vs hVsOrtho hVsLen hVsNZ cs hcsLen hComb0)


-- ===========================================================================
-- Section 5: Congruence, Diagonal SPD, Krylov Poly Obstruction, BF16 & LDL^T Guard (Theorems 8 - 10)
-- ===========================================================================

private theorem q_lt_of_blt {a b : Q} (h : Q.blt a b = true) : Q.lt a b := (dec_eq_true_iff _ _).mp h
private theorem q_eqv_of_beq {a b : Q} (h : Q.beq a b = true) : Q.eqv a b := (dec_eq_true_iff _ _).mp h
private theorem q_neqv_of_beq_false {a b : Q} (h : Q.beq a b = false) : ¬ Q.eqv a b := (dec_eq_false_iff _ _).mp h

private theorem q_sub_zero (a : Q) : Q.eqv (Q.sub a Q.zero) a := q_add_zero a

private theorem q_add_right_comm (a b c : Q) : Q.eqv (Q.add (Q.add a b) c) (Q.add (Q.add a c) b) :=
  q_eqv_trans (q_add_assoc a b c) (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_comm b c)) (q_eqv_symm (q_add_assoc a c b)))

private theorem q_two_mul (a : Q) : Q.eqv (Q.mul (Q.ofNat 2) a) (Q.add a a) := by
  have h2 : Q.eqv (Q.ofNat 2) (Q.add Q.one Q.one) := q_eqv_of_beq rfl
  exact q_eqv_trans (q_mul_congr h2 (q_eqv_refl a)) (q_eqv_trans (q_add_mul Q.one Q.one a) (q_add_congr (q_one_mul a) (q_one_mul a)))

private theorem q_mul_4 (a b c d : Q) : Q.eqv (Q.mul (Q.mul a b) (Q.mul c d)) (Q.mul (Q.mul a c) (Q.mul b d)) :=
  q_eqv_trans (q_mul_assoc a b (Q.mul c d))
    (q_eqv_trans (q_mul_congr (q_eqv_refl a) (q_mul_left_comm b c d)) (q_eqv_symm (q_mul_assoc a c (Q.mul b d))))

private theorem q_mul_eq_zero_left {a b : Q} (hm : Q.eqv (Q.mul a b) Q.zero) (ha : ¬ Q.eqv a Q.zero) :
    Q.eqv b Q.zero := by
  have hL := q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv a) a b))
    (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv a) a) (q_mul_inv_cancel ha)) (q_eqv_refl b)) (q_one_mul b))
  exact q_eqv_trans (q_eqv_symm hL) (q_eqv_trans (q_mul_congr (q_eqv_refl (Q.inv a)) hm) (q_mul_zero (Q.inv a)))

private theorem q_add_le_add_right {a b : Q} (hb : Q.le Q.zero b) : Q.le a (Q.add a b) :=
  (q_le_congr (q_add_zero a) (q_eqv_refl (Q.add a b))).mp (q_add_le_add (q_le_refl a) hb)

private theorem q_add_le_lt {a b c d : Q} (hab : Q.le a b) (hcd : Q.lt c d) :
    Q.lt (Q.add a c) (Q.add b d) := by
  have h1 : Q.le Q.zero (Q.sub b a) := by
    have h0 := q_add_le_add hab (q_le_refl (Q.neg a))
    exact (q_le_congr (q_add_right_neg a) (q_eqv_refl (Q.sub b a))).mp h0
  have h2 : Q.lt Q.zero (Q.sub d c) := q_lt_sub_iff.mp hcd
  have hsum := q_add_nonneg_pos h1 h2
  have hEq : Q.eqv (Q.add (Q.sub b a) (Q.sub d c)) (Q.sub (Q.add b d) (Q.add a c)) :=
    q_eqv_trans (q_add_4 b (Q.neg a) d (Q.neg c)) (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_neg_add a c)))
  exact q_lt_sub_iff.mpr ((q_lt_congr (q_eqv_refl Q.zero) hEq).mp hsum)

private theorem q_add_lt_le {a b c d : Q} (hab : Q.lt a b) (hcd : Q.le c d) :
    Q.lt (Q.add a c) (Q.add b d) :=
  (q_lt_congr (q_add_comm c a) (q_add_comm d b)).mp (q_add_le_lt hcd hab)

private theorem q_inv_congr {a b : Q} (ha : ¬ Q.eqv a Q.zero) (hab : Q.eqv a b) :
    Q.eqv (Q.inv a) (Q.inv b) := by
  have hb : ¬ Q.eqv b Q.zero := fun h => ha (q_eqv_trans hab h)
  have h1 : Q.eqv (Q.mul a (Q.inv b)) Q.one :=
    q_eqv_trans (q_mul_congr hab (q_eqv_refl (Q.inv b))) (q_mul_inv_cancel hb)
  have h2 : Q.eqv (Q.mul (Q.inv a) (Q.mul a (Q.inv b))) (Q.inv a) :=
    q_eqv_trans (q_mul_congr (q_eqv_refl (Q.inv a)) h1) (q_mul_one (Q.inv a))
  have hL : Q.eqv (Q.mul (Q.inv a) (Q.mul a (Q.inv b))) (Q.inv b) :=
    q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv a) a (Q.inv b)))
      (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv a) a) (q_mul_inv_cancel ha)) (q_eqv_refl (Q.inv b))) (q_one_mul (Q.inv b)))
  exact q_eqv_trans (q_eqv_symm h2) hL

private theorem q_div_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb1 : ¬ Q.eqv b1 Q.zero) (hb : Q.eqv b1 b2) :
    Q.eqv (Q.div a1 b1) (Q.div a2 b2) :=
  q_mul_congr ha (q_inv_congr hb1 hb)

private def prepZeros : Nat → List Q → List Q
  | 0, r => r
  | m + 1, r => Q.zero :: prepZeros m r

private theorem prepZeros_length (k : Nat) (r : List Q) : (prepZeros k r).length = k + r.length := by
  induction k with
  | zero => change r.length = 0 + r.length; exact (Nat.zero_add r.length).symm
  | succ m ih => change (prepZeros m r).length + 1 = (m + 1) + r.length; rw [ih]; exact Nat.add_right_comm m r.length 1

private def listDrop : Nat → List Q → List Q
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDrop k xs

private theorem dotQ_prepZeros_eq (k : Nat) (r x : List Q) (hk : k ≤ x.length) :
    Q.eqv (dotQ (prepZeros k r) x) (dotQ r (listDrop k x)) := by
  induction k generalizing x with
  | zero => cases x <;> exact q_eqv_refl _
  | succ m ih =>
    cases x with
    | nil => exact False.elim (Nat.not_succ_le_zero m hk)
    | cons xi xs =>
      change Q.eqv (Q.add (Q.mul Q.zero xi) (dotQ (prepZeros m r) xs)) (dotQ r (listDrop m xs))
      exact q_eqv_trans (q_add_congr (q_zero_mul xi) (ih xs (Nat.le_of_succ_le_succ hk))) (q_zero_add _)

private theorem listDrop_length (k : Nat) (x : List Q) (hk : k ≤ x.length) :
    (listDrop k x).length = x.length - k := by
  induction k generalizing x with
  | zero => cases x <;> rfl
  | succ m ih =>
    cases x with
    | nil => exact False.elim (Nat.not_succ_le_zero m hk)
    | cons _ xs => change (listDrop m xs).length = xs.length + 1 - (m + 1); rw [Nat.succ_sub_succ, ih xs (Nat.le_of_succ_le_succ hk)]

private def diagMatAux : Nat → List Q → List (List Q)
  | _, [] => []
  | pref, c :: cs => prepZeros pref (c :: vecZero cs.length) :: diagMatAux (pref + 1) cs

private def diagMat (d : List Q) : List (List Q) := diagMatAux 0 d

private theorem diagMatAux_square (pref : Nat) (d : List Q) :
    (diagMatAux pref d).length = d.length ∧ ∀ row ∈ diagMatAux pref d, row.length = pref + d.length := by
  induction d generalizing pref with
  | nil => exact ⟨rfl, fun _ hm => False.elim (by cases hm)⟩
  | cons c cs ih =>
    rcases ih (pref + 1) with ⟨ihL, ihR⟩
    refine ⟨by change (diagMatAux (pref + 1) cs).length + 1 = cs.length + 1; rw [ihL], ?_⟩
    intro row hrow
    cases hrow with
    | head _ =>
      rw [prepZeros_length, List.length_cons, vecZero_length]
      rfl
    | tail _ ht =>
      have h1 := ihR row ht
      rw [h1]
      change (pref + 1) + cs.length = pref + (cs.length + 1)
      exact Nat.add_assoc pref 1 cs.length |>.trans (Nat.add_comm 1 cs.length ▸ rfl)

private theorem diagMat_square (d : List Q) : isSquareMat d.length (diagMat d) := by
  rcases diagMatAux_square 0 d with ⟨hl, hr⟩
  refine ⟨hl, fun row hrow => ?_⟩
  rw [hr row hrow, Nat.zero_add]

private theorem matVec_diagMatAux_eqv (pref : Nat) (d x : List Q) (hLen : pref + d.length = x.length) :
    vecEqv (matVec (diagMatAux pref d) x) (vecElemMul d (listDrop pref x)) := by
  induction d generalizing pref with
  | nil =>
    cases listDrop pref x <;> trivial
  | cons c cs ih =>
    have hPrefLe : pref ≤ x.length := by
      rw [← hLen]
      exact Nat.le_add_right pref (cs.length + 1)
    have hDropPos : 0 < (listDrop pref x).length := by
      rw [listDrop_length pref x hPrefLe, ← hLen]
      change 0 < (pref + (cs.length + 1)) - pref
      rw [Nat.add_comm pref (cs.length + 1), nat_add_sub_cancel]
      exact Nat.succ_pos cs.length
    cases hDrop : listDrop pref x with
    | nil =>
      rw [hDrop] at hDropPos
      exact False.elim (Nat.lt_irrefl 0 hDropPos)
    | cons xi xs =>
      have hStep : ∀ k : Nat, ∀ a : Q, ∀ l : List Q, listDrop k l = a :: xs → listDrop (k + 1) l = xs := by
        intro k a l hl
        induction k generalizing l with
        | zero => cases l with | nil => cases hl | cons _ t => cases hl; rfl
        | succ m ihm =>
          cases l with
          | nil => cases hl
          | cons _ t => exact ihm t hl
      have hDrop1 : listDrop (pref + 1) x = xs := hStep pref xi x hDrop
      have hDot1 : Q.eqv (dotQ (prepZeros pref (c :: vecZero cs.length)) x) (Q.mul c xi) := by
        have hd := dotQ_prepZeros_eq pref (c :: vecZero cs.length) x hPrefLe
        rw [hDrop] at hd
        have hz : Q.eqv (dotQ (vecZero cs.length) xs) Q.zero := dotQ_zero_left xs cs.length
        have h2 : Q.eqv (Q.add (Q.mul c xi) (dotQ (vecZero cs.length) xs)) (Q.mul c xi) :=
          q_eqv_trans (q_add_congr (q_eqv_refl _) hz) (q_add_zero _)
        exact q_eqv_trans hd h2
      have hLen1 : (pref + 1) + cs.length = x.length := by
        rw [← hLen]
        change (pref + 1) + cs.length = pref + (cs.length + 1)
        rw [Nat.add_assoc, Nat.add_comm 1 cs.length]
      have hRest := ih (pref + 1) hLen1
      rw [hDrop1] at hRest
      exact ⟨hDot1, hRest⟩

private theorem matVec_diagMat_eqv (d x : List Q) (h : d.length = x.length) :
    vecEqv (matVec (diagMat d) x) (vecElemMul d x) := by
  have h1 := matVec_diagMatAux_eqv 0 d x (by rw [Nat.zero_add]; exact h)
  cases x <;> exact h1

private theorem dotQ_vecElemMul_comm (d x y : List Q) (h1 : d.length = x.length) (h2 : d.length = y.length) :
    Q.eqv (dotQ x (vecElemMul d y)) (dotQ (vecElemMul d x) y) := by
  induction d generalizing x y with
  | nil => cases x <;> cases y <;> exact q_eqv_refl _
  | cons c cs ih =>
    cases x with
    | nil => exact False.elim (Nat.noConfusion h1)
    | cons xi xs =>
      cases y with
      | nil => exact False.elim (Nat.noConfusion h2)
      | cons yi ys =>
        have ht : Q.eqv (Q.mul xi (Q.mul c yi)) (Q.mul (Q.mul c xi) yi) :=
          q_eqv_trans (q_mul_left_comm xi c yi) (q_eqv_symm (q_mul_assoc c xi yi))
        exact q_add_congr ht (ih xs ys (Nat.succ.inj h1) (Nat.succ.inj h2))

private theorem diagMat_isSymMat (d : List Q) : isSymMat d.length (diagMat d) := by
  refine ⟨diagMat_square d, ?_⟩
  intro x y hx hy
  have hL := dotQ_congr (vecEqv_refl x) (matVec_diagMat_eqv d y hy.symm)
  have hR := dotQ_congr (matVec_diagMat_eqv d x hx.symm) (vecEqv_refl y)
  exact q_eqv_trans hL (q_eqv_trans (dotQ_vecElemMul_comm d x y hx.symm hy.symm) (q_eqv_symm hR))

private theorem diagMat_isSymPSD (d : List Q) (hnonneg : ∀ c ∈ d, Q.le Q.zero c) :
    isSymPSD d.length (diagMat d) := by
  refine ⟨diagMat_isSymMat d, ?_⟩
  intro x hx
  have h1 := dotQ_congr (vecEqv_refl x) (matVec_diagMat_eqv d x hx.symm)
  have h2 := dotQ_vecElemMul_lb d x Q.zero hnonneg hx.symm
  have h3 := (q_le_congr (q_zero_mul _) (q_eqv_symm h1)).mp h2
  exact h3

private theorem diagMat_isSymSPD_aux (d : List Q) :
    ∀ x : List Q, d.length = x.length → (∀ c ∈ d, Q.lt Q.zero c) → ¬ vecEqv x (vecZero d.length) →
      Q.lt Q.zero (dotQ x (vecElemMul d x)) := by
  induction d with
  | nil =>
    intro x hx _ hnz
    cases x with
    | nil => exact False.elim (hnz trivial)
    | cons _ _ => exact False.elim (Nat.noConfusion hx)
  | cons c cs ih =>
    intro x hx hpos hnz
    cases x with
    | nil => exact False.elim (Nat.noConfusion hx)
    | cons xi xs =>
      have hc : Q.lt Q.zero c := hpos c (List.Mem.head cs)
      have hcsNonneg : ∀ w ∈ cs, Q.le Q.zero w := fun w hw => q_le_of_lt (hpos w (List.Mem.tail c hw))
      have hRestGe0 : Q.le Q.zero (dotQ xs (vecElemMul cs xs)) := by
        have hb := dotQ_vecElemMul_lb cs xs Q.zero hcsNonneg (Nat.succ.inj hx)
        exact (q_le_congr (q_zero_mul _) (q_eqv_refl _)).mp hb
      cases hxB : Q.beq xi Q.zero with
      | false =>
        have hxiNz : ¬ Q.eqv xi Q.zero := q_neqv_of_beq_false hxB
        have hx2Pos : Q.lt Q.zero (Q.mul xi xi) := q_sq_pos_of_ne_zero hxiNz
        have ht1Pos : Q.lt Q.zero (Q.mul xi (Q.mul c xi)) :=
          (q_lt_congr (q_eqv_refl Q.zero) (q_mul_left_comm c xi xi)).mp (q_mul_pos hc hx2Pos)
        exact q_lt_le_trans ht1Pos (q_add_le_add_right hRestGe0)
      | true =>
        have hxi0 : Q.eqv xi Q.zero := q_eqv_of_beq hxB
        have hxsNz : ¬ vecEqv xs (vecZero cs.length) := fun hxs0 => hnz ⟨hxi0, hxs0⟩
        have hRestPos := ih xs (Nat.succ.inj hx) (fun w hw => hpos w (List.Mem.tail c hw)) hxsNz
        have ht1Ge0 : Q.le Q.zero (Q.mul xi (Q.mul c xi)) :=
          (q_le_congr (q_eqv_refl Q.zero) (q_mul_left_comm c xi xi)).mp (q_mul_nonneg (q_le_of_lt hc) (q_sq_nonneg xi))
        have hsum := q_add_le_lt ht1Ge0 hRestPos
        exact (q_lt_congr (q_zero_add Q.zero) (q_eqv_refl _)).mp hsum

private theorem diagMat_isSymSPD (d : List Q) (hpos : ∀ c ∈ d, Q.lt Q.zero c) :
    isSymSPD d.length (diagMat d) := by
  refine ⟨diagMat_isSymMat d, ?_⟩
  intro x hx hnz
  have h1 := dotQ_congr (vecEqv_refl x) (matVec_diagMat_eqv d x hx.symm)
  exact (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm h1)).mp (diagMat_isSymSPD_aux d x hx.symm hpos hnz)

private def cgStateEqv (s1 s2 : CGState) : Prop :=
  vecEqv s1.x s2.x ∧ vecEqv s1.r s2.r ∧ vecEqv s1.p s2.p

private theorem cgStateEqv_symm {s1 s2 : CGState} (h : cgStateEqv s1 s2) : cgStateEqv s2 s1 :=
  ⟨vecEqv_symm h.1, vecEqv_symm h.2.1, vecEqv_symm h.2.2⟩

private theorem cgStateEqv_trans {s1 s2 s3 : CGState} (h12 : cgStateEqv s1 s2) (h23 : cgStateEqv s2 s3) :
    cgStateEqv s1 s3 :=
  ⟨vecEqv_trans h12.1 h23.1, vecEqv_trans h12.2.1 h23.2.1, vecEqv_trans h12.2.2 h23.2.2⟩

private theorem cgStep_congr_state (A : List (List Q)) (s1 s2 : CGState)
    (heqv : cgStateEqv s1 s2)
    (hrr : ¬ Q.eqv (dotQ s1.r s1.r) Q.zero)
    (hpAp : ¬ Q.eqv (dotQ s1.p (matVec A s1.p)) Q.zero) :
    cgStateEqv (cgStep A s1) (cgStep A s2) := by
  have hrLen : s1.r.length = s2.r.length := vecEqv_length heqv.2.1
  have hr1Nz : ¬ vecEqv s1.r (vecZero s1.r.length) := by
    intro hz
    apply hrr
    exact q_eqv_trans (dotQ_congr (vecEqv_refl s1.r) hz) (dotQ_zero_right s1.r s1.r.length)
  have hr2Nz : ¬ vecEqv s2.r (vecZero s2.r.length) := by
    intro hz
    apply hr1Nz
    exact vecEqv_trans heqv.2.1 (vecEqv_vecZero_len rfl hrLen.symm hz)
  rw [cgStep_eq_raw hr1Nz, cgStep_eq_raw hr2Nz]
  have hApEq : vecEqv (matVec A s1.p) (matVec A s2.p) := matVec_congr heqv.2.2
  have hrrEq : Q.eqv (dotQ s1.r s1.r) (dotQ s2.r s2.r) := dotQ_congr heqv.2.1 heqv.2.1
  have hpApEq : Q.eqv (dotQ s1.p (matVec A s1.p)) (dotQ s2.p (matVec A s2.p)) := dotQ_congr heqv.2.2 hApEq
  have hAlphaEq : Q.eqv (Q.div (dotQ s1.r s1.r) (dotQ s1.p (matVec A s1.p)))
                        (Q.div (dotQ s2.r s2.r) (dotQ s2.p (matVec A s2.p))) :=
    q_div_congr hrrEq hpAp hpApEq
  have hxNext : vecEqv (cgStepRaw A s1).x (cgStepRaw A s2).x :=
    vecAdd_congr heqv.1 (vecScale_congr hAlphaEq heqv.2.2)
  have hrNext : vecEqv (cgStepRaw A s1).r (cgStepRaw A s2).r :=
    vecSub_congr heqv.2.1 (vecScale_congr hAlphaEq hApEq)
  have hrrNextEq : Q.eqv (dotQ (cgStepRaw A s1).r (cgStepRaw A s1).r) (dotQ (cgStepRaw A s2).r (cgStepRaw A s2).r) :=
    dotQ_congr hrNext hrNext
  have hBetaEq : Q.eqv (Q.div (dotQ (cgStepRaw A s1).r (cgStepRaw A s1).r) (dotQ s1.r s1.r))
                       (Q.div (dotQ (cgStepRaw A s2).r (cgStepRaw A s2).r) (dotQ s2.r s2.r)) :=
    q_div_congr hrrNextEq hrr hrrEq
  have hpNext : vecEqv (cgStepRaw A s1).p (cgStepRaw A s2).p :=
    vecAdd_congr hrNext (vecScale_congr hBetaEq heqv.2.2)
  exact ⟨hxNext, hrNext, hpNext⟩

private def vecEqvB : List Q → List Q → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: xs, b :: ys => Q.beq a b && vecEqvB xs ys

private theorem vecEqvB_true_iff (u v : List Q) : vecEqvB u v = true → vecEqv u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => intro _; trivial
    | cons _ _ => intro h; cases h
  | cons a xs ih =>
    cases v with
    | nil => intro h; cases h
    | cons b ys =>
      intro h
      unfold vecEqvB at h
      cases hb : Q.beq a b with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        exact ⟨(dec_eq_true_iff _ _).mp hb, ih ys h⟩

private def cgStateEqvB (s1 s2 : CGState) : Bool :=
  vecEqvB s1.x s2.x && vecEqvB s1.r s2.r && vecEqvB s1.p s2.p

private theorem cgStateEqvB_true_iff (s1 s2 : CGState) : cgStateEqvB s1 s2 = true → cgStateEqv s1 s2 := by
  intro h
  unfold cgStateEqvB at h
  cases hx : vecEqvB s1.x s2.x with
  | false => rw [hx] at h; cases h
  | true =>
    rw [hx] at h
    cases hr : vecEqvB s1.r s2.r with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      exact ⟨vecEqvB_true_iff _ _ hx, vecEqvB_true_iff _ _ hr, vecEqvB_true_iff _ _ h⟩

-- Polynomial Krylov root-counting obstruction for fixed-30 < 32
private def evalPoly : List Q → Q → Q
  | [], _ => Q.zero
  | c :: cs, x => Q.add c (Q.mul x (evalPoly cs x))

private theorem evalPoly_congr (p q : List Q) {x y : Q} (hp : vecEqv p q) (hxy : Q.eqv x y) :
    Q.eqv (evalPoly p x) (evalPoly q y) := by
  induction p generalizing q with
  | nil => cases q with | nil => exact q_eqv_refl Q.zero | cons _ _ => exact False.elim hp
  | cons a ps ih =>
    cases q with
    | nil => exact False.elim hp
    | cons b qs => exact q_add_congr hp.1 (q_mul_congr hxy (ih qs hp.2))

private def polyAdd : List Q → List Q → List Q
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => Q.add x y :: polyAdd xs ys

private def polyScale (c : Q) : List Q → List Q
  | [] => []
  | a :: xs => Q.mul c a :: polyScale c xs

private theorem evalPoly_polyAdd (p q : List Q) (x : Q) :
    Q.eqv (evalPoly (polyAdd p q) x) (Q.add (evalPoly p x) (evalPoly q x)) := by
  induction p generalizing q with
  | nil => exact q_eqv_symm (q_zero_add _)
  | cons a ps ih =>
    cases q with
    | nil => exact q_eqv_symm (q_add_zero _)
    | cons b qs =>
      change Q.eqv (Q.add (Q.add a b) (Q.mul x (evalPoly (polyAdd ps qs) x)))
                   (Q.add (Q.add a (Q.mul x (evalPoly ps x))) (Q.add b (Q.mul x (evalPoly qs x))))
      have h1 := q_add_congr (q_eqv_refl (Q.add a b)) (q_eqv_trans (q_mul_congr (q_eqv_refl x) (ih qs)) (q_mul_add x (evalPoly ps x) (evalPoly qs x)))
      exact q_eqv_trans h1 (q_add_4 a b (Q.mul x (evalPoly ps x)) (Q.mul x (evalPoly qs x)))

private theorem evalPoly_polyScale (c : Q) (p : List Q) (x : Q) :
    Q.eqv (evalPoly (polyScale c p) x) (Q.mul c (evalPoly p x)) := by
  induction p with
  | nil => exact q_eqv_symm (q_mul_zero c)
  | cons a ps ih =>
    change Q.eqv (Q.add (Q.mul c a) (Q.mul x (evalPoly (polyScale c ps) x))) (Q.mul c (Q.add a (Q.mul x (evalPoly ps x))))
    have h1 := q_eqv_trans (q_mul_congr (q_eqv_refl x) ih) (q_mul_left_comm x c (evalPoly ps x))
    exact q_eqv_trans (q_add_congr (q_eqv_refl (Q.mul c a)) h1) (q_eqv_symm (q_mul_add c a (Q.mul x (evalPoly ps x))))

private theorem evalPoly_mulX (p : List Q) (x : Q) :
    Q.eqv (evalPoly (Q.zero :: p) x) (Q.mul x (evalPoly p x)) :=
  q_zero_add _

private theorem polyAdd_length_bound (p q : List Q) (b : Nat) (hp : p.length ≤ b) (hq : q.length ≤ b) :
    (polyAdd p q).length ≤ b := by
  induction p generalizing q b with
  | nil => cases q with | nil => exact Nat.zero_le b | cons _ _ => exact hq
  | cons a ps ih =>
    cases q with
    | nil => exact hp
    | cons b' qs =>
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero ps.length hp)
      | succ m => exact Nat.succ_le_succ (ih qs m (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

private theorem polyScale_length (c : Q) (p : List Q) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ xs ih => change (polyScale c xs).length + 1 = xs.length + 1; rw [ih]

private def applyPolyDiag (d q p : List Q) : List Q :=
  match d, q with
  | [], _ => []
  | _ :: _, [] => []
  | di :: ds, qi :: qs => Q.mul (evalPoly p di) qi :: applyPolyDiag ds qs p

private theorem applyPolyDiag_add (d q p1 p2 : List Q) :
    vecEqv (applyPolyDiag d q (polyAdd p1 p2)) (vecAdd (applyPolyDiag d q p1) (applyPolyDiag d q p2)) := by
  induction d generalizing q with
  | nil => cases q <;> trivial
  | cons di ds ih =>
    cases q with
    | nil => trivial
    | cons qi qs =>
      have h1 := q_eqv_trans (q_mul_congr (evalPoly_polyAdd p1 p2 di) (q_eqv_refl qi))
        (q_add_mul (evalPoly p1 di) (evalPoly p2 di) qi)
      exact ⟨h1, ih qs⟩

private theorem applyPolyDiag_sub (d q p1 p2 : List Q) :
    vecEqv (applyPolyDiag d q (polyAdd p1 (polyScale (Q.neg Q.one) p2)))
           (vecSub (applyPolyDiag d q p1) (applyPolyDiag d q p2)) := by
  induction d generalizing q with
  | nil => cases q <;> trivial
  | cons di ds ih =>
    cases q with
    | nil => trivial
    | cons qi qs =>
      have hSc := q_eqv_trans (evalPoly_polyScale (Q.neg Q.one) p2 di)
        (q_eqv_trans (q_neg_mul Q.one (evalPoly p2 di)) (q_neg_congr (q_one_mul (evalPoly p2 di))))
      have hSum := q_eqv_trans (evalPoly_polyAdd p1 (polyScale (Q.neg Q.one) p2) di)
        (q_add_congr (q_eqv_refl (evalPoly p1 di)) hSc)
      have hMul := q_eqv_trans (q_mul_congr hSum (q_eqv_refl qi))
        (q_add_mul (evalPoly p1 di) (Q.neg (evalPoly p2 di)) qi)
      exact ⟨q_eqv_trans hMul (q_add_congr (q_eqv_refl _) (q_neg_mul (evalPoly p2 di) qi)), ih qs⟩

private theorem applyPolyDiag_scale (d q : List Q) (c : Q) (p : List Q) :
    vecEqv (applyPolyDiag d q (polyScale c p)) (vecScale c (applyPolyDiag d q p)) := by
  induction d generalizing q with
  | nil => cases q <;> trivial
  | cons di ds ih =>
    cases q with
    | nil => trivial
    | cons qi qs =>
      exact ⟨q_eqv_trans (q_mul_congr (evalPoly_polyScale c p di) (q_eqv_refl qi))
             (q_mul_assoc c (evalPoly p di) qi), ih qs⟩

private theorem applyPolyDiag_mulX (d q p : List Q) (hdq : d.length = q.length) :
    vecEqv (matVec (diagMat d) (applyPolyDiag d q p)) (applyPolyDiag d q (Q.zero :: p)) := by
  have hLen : d.length = (applyPolyDiag d q p).length := by
    induction d generalizing q with
    | nil => rfl
    | cons _ ds ih => cases q with | nil => exact False.elim (Nat.noConfusion hdq) | cons _ qs => change ds.length + 1 = (applyPolyDiag ds qs p).length + 1; rw [ih qs (Nat.succ.inj hdq)]
  have hDiag := matVec_diagMat_eqv d (applyPolyDiag d q p) hLen
  have hElem : vecEqv (vecElemMul d (applyPolyDiag d q p)) (applyPolyDiag d q (Q.zero :: p)) := by
    clear hLen hDiag hdq
    induction d generalizing q with
    | nil => cases q <;> trivial
    | cons di ds ih =>
      cases q with
      | nil => trivial
      | cons qi qs =>
        have h1 : Q.eqv (Q.mul di (Q.mul (evalPoly p di) qi)) (Q.mul (evalPoly (Q.zero :: p) di) qi) :=
          q_eqv_trans (q_eqv_symm (q_mul_assoc di (evalPoly p di) qi))
            (q_mul_congr (q_eqv_symm (evalPoly_mulX p di)) (q_eqv_refl qi))
        exact ⟨h1, ih qs⟩
  exact vecEqv_trans hDiag hElem

private theorem vecElemMul_vecZero (a : List Q) (m : Nat) (h : a.length = m) :
    vecEqv (vecElemMul a (vecZero m)) (vecZero a.length) := by
  induction a generalizing m with
  | nil => cases m with | zero => trivial | succ _ => exact False.elim (Nat.noConfusion h)
  | cons ai as iha =>
    cases m with
    | zero => exact False.elim (Nat.noConfusion h)
    | succ k => exact ⟨q_mul_zero ai, iha k (Nat.succ.inj h)⟩

private theorem applyPolyDiag_congr (d q p1 p2 : List Q) (hp : vecEqv p1 p2) :
    vecEqv (applyPolyDiag d q p1) (applyPolyDiag d q p2) := by
  induction d generalizing q with
  | nil => cases q <;> trivial
  | cons di ds ihd =>
    cases q with
    | nil => trivial
    | cons qi qs => exact ⟨q_mul_congr (evalPoly_congr p1 p2 hp (q_eqv_refl di)) (q_eqv_refl qi), ihd qs⟩

private theorem applyPolyDiag_scale_zero_cons (d q : List Q) (alpha : Q) (rp : List Q) :
    vecEqv (applyPolyDiag d q (polyScale alpha (Q.zero :: rp))) (applyPolyDiag d q (Q.zero :: polyScale alpha rp)) := by
  have hq0 : Q.eqv (Q.mul alpha Q.zero) Q.zero := q_mul_zero alpha
  induction d generalizing q with
  | nil => cases q <;> trivial
  | cons di ds ihd =>
    cases q with
    | nil => trivial
    | cons qi qs =>
      have hC := q_add_congr hq0 (q_eqv_refl (Q.mul di (evalPoly (polyScale alpha rp) di)))
      exact ⟨q_mul_congr hC (q_eqv_refl qi), ihd qs⟩

private theorem cgTrace_diag_poly (d q : List Q) (hdq : d.length = q.length) :
    ∀ k : Nat, ∃ (rx rp : List Q),
      rx.length ≤ k ∧ rp.length ≤ k + 1 ∧
      vecEqv (cgRes (diagMat d) q (vecZero d.length) k) (applyPolyDiag d q (Q.one :: rx)) ∧
      vecEqv (cgDir (diagMat d) q (vecZero d.length) k) (applyPolyDiag d q rp) := by
  intro k
  induction k with
  | zero =>
    have hr0 : vecEqv (cgRes (diagMat d) q (vecZero d.length) 0) (applyPolyDiag d q [Q.one]) := by
      have hzMv : vecEqv (matVec (diagMat d) (vecZero d.length)) (vecZero d.length) :=
        vecEqv_trans (matVec_diagMat_eqv d (vecZero d.length) (vecZero_length d.length).symm)
          (vecElemMul_vecZero d d.length rfl)
      have hSub : vecEqv (vecSub q (matVec (diagMat d) (vecZero d.length))) q := by
        have h1 := vecSub_congr (vecEqv_refl q) hzMv
        have h2 : ∀ u : List Q, vecEqv (vecSub u (vecZero u.length)) u := by
          intro u; induction u with | nil => trivial | cons a us ihu => exact ⟨q_sub_zero a, ihu⟩
        have h3 := h2 q; rw [← hdq] at h3
        exact vecEqv_trans h1 h3
      have hQ1 : vecEqv q (applyPolyDiag d q [Q.one]) := by
        clear hzMv hSub
        induction d generalizing q with
        | nil => cases q <;> trivial
        | cons di ds ihd =>
          cases q with
          | nil => exact False.elim (Nat.noConfusion hdq)
          | cons qi qs =>
            have hE : Q.eqv qi (Q.mul (Q.add Q.one (Q.mul di Q.zero)) qi) :=
              q_eqv_trans (q_eqv_symm (q_one_mul qi))
                (q_mul_congr (q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl Q.one) (q_mul_zero di)) (q_add_zero Q.one))) (q_eqv_refl qi))
            exact ⟨hE, ihd qs (Nat.succ.inj hdq)⟩
      exact vecEqv_trans hSub hQ1
    exact ⟨[], [Q.one], Nat.le_refl 0, Nat.le_refl 1, hr0, hr0⟩
  | succ k ih =>
    rcases ih with ⟨rx, rp, hrxLen, hrpLen, hRk, hPk⟩
    let st := cgTrace (diagMat d) q (vecZero d.length) k
    cases hz : vecZeroB st.r with
    | true =>
      have hStep : cgTrace (diagMat d) q (vecZero d.length) (k + 1) = st := by
        change cgStep (diagMat d) st = st; unfold cgStep; rw [hz]; rfl
      refine ⟨rx, rp, Nat.le_trans hrxLen (Nat.le_succ k), Nat.le_trans hrpLen (Nat.le_succ (k + 1)), ?_, ?_⟩
      · change vecEqv (cgTrace (diagMat d) q (vecZero d.length) (k + 1)).r _
        rw [hStep]; exact hRk
      · change vecEqv (cgTrace (diagMat d) q (vecZero d.length) (k + 1)).p _
        rw [hStep]; exact hPk
    | false =>
      have hStep : cgTrace (diagMat d) q (vecZero d.length) (k + 1) = cgStepRaw (diagMat d) st := by
        change cgStep (diagMat d) st = cgStepRaw (diagMat d) st; unfold cgStep; rw [hz]; rfl
      let alpha := Q.div (dotQ st.r st.r) (dotQ st.p (matVec (diagMat d) st.p))
      let rNext := (cgStepRaw (diagMat d) st).r
      let beta := Q.div (dotQ rNext rNext) (dotQ st.r st.r)
      let rx' := polyAdd rx (polyScale (Q.neg alpha) rp)
      let rp' := polyAdd (Q.one :: rx') (polyScale beta rp)
      have hAp : vecEqv (matVec (diagMat d) st.p) (applyPolyDiag d q (Q.zero :: rp)) :=
        vecEqv_trans (matVec_congr hPk) (applyPolyDiag_mulX d q rp hdq)
      have hAlphaAp : vecEqv (vecScale alpha (matVec (diagMat d) st.p)) (applyPolyDiag d q (Q.zero :: polyScale alpha rp)) :=
        vecEqv_trans (vecScale_congr (q_eqv_refl alpha) hAp)
          (vecEqv_trans (vecEqv_symm (applyPolyDiag_scale d q alpha (Q.zero :: rp))) (applyPolyDiag_scale_zero_cons d q alpha rp))
      have hRNextEq : vecEqv (cgRes (diagMat d) q (vecZero d.length) (k + 1)) (applyPolyDiag d q (Q.one :: rx')) := by
        have hr1 : cgRes (diagMat d) q (vecZero d.length) (k + 1) = vecSub st.r (vecScale alpha (matVec (diagMat d) st.p)) := by
          unfold cgRes; rw [hStep]; rfl
        rw [hr1]
        have hSub1 := vecSub_congr hRk hAlphaAp
        have hSub2 := applyPolyDiag_sub d q (Q.one :: rx) (Q.zero :: polyScale alpha rp)
        have hMulNeg : Q.eqv (Q.add Q.one (Q.mul (Q.neg Q.one) Q.zero)) Q.one :=
          q_eqv_trans (q_add_congr (q_eqv_refl Q.one) (q_mul_zero _)) (q_add_zero Q.one)
        have hTail : vecEqv (polyScale (Q.neg Q.one) (polyScale alpha rp)) (polyScale (Q.neg alpha) rp) := by
          clear hSub1 hSub2 hr1 hAp hAlphaAp hdq hRk hPk hStep hrxLen hrpLen
          induction rp with
          | nil => trivial
          | cons a as iha =>
            exact ⟨q_eqv_trans (q_neg_mul Q.one (Q.mul alpha a)) (q_eqv_trans (q_neg_congr (q_one_mul (Q.mul alpha a))) (q_eqv_symm (q_neg_mul alpha a))), iha⟩
        have hTailP : vecEqv (polyAdd rx (polyScale (Q.neg Q.one) (polyScale alpha rp))) rx' := by
          clear hSub1 hSub2 hAp hAlphaAp hdq hRk hPk hStep hrxLen hrpLen
          have hpa : ∀ u v1 v2 : List Q, vecEqv v1 v2 → vecEqv (polyAdd u v1) (polyAdd u v2) := by
            intro u
            induction u with
            | nil => intro v1 v2 h; exact h
            | cons a us ihu =>
              intro v1 v2 h
              cases v1 with
              | nil => cases v2 with | nil => exact vecEqv_refl _ | cons _ _ => exact False.elim h
              | cons b1 bs1 =>
                cases v2 with
                | nil => exact False.elim h
                | cons b2 bs2 => exact ⟨q_add_congr (q_eqv_refl a) h.1, ihu bs1 bs2 h.2⟩
          exact hpa rx _ _ hTail
        have hClean := applyPolyDiag_congr d q (polyAdd (Q.one :: rx) (polyScale (Q.neg Q.one) (Q.zero :: polyScale alpha rp))) (Q.one :: rx') ⟨hMulNeg, hTailP⟩
        exact vecEqv_trans hSub1 (vecEqv_trans (vecEqv_symm hSub2) hClean)
      have hPNextEq : vecEqv (cgDir (diagMat d) q (vecZero d.length) (k + 1)) (applyPolyDiag d q rp') := by
        have hp1 : cgDir (diagMat d) q (vecZero d.length) (k + 1) = vecAdd (cgRes (diagMat d) q (vecZero d.length) (k + 1)) (vecScale beta st.p) := by
          unfold cgDir cgRes; rw [hStep]; rfl
        rw [hp1]
        have h1 := vecAdd_congr hRNextEq (vecScale_congr (q_eqv_refl beta) hPk)
        have h2 := vecAdd_congr (vecEqv_refl (applyPolyDiag d q (Q.one :: rx'))) (vecEqv_symm (applyPolyDiag_scale d q beta rp))
        exact vecEqv_trans h1 (vecEqv_trans h2 (vecEqv_symm (applyPolyDiag_add d q (Q.one :: rx') (polyScale beta rp))))
      have hrx'Len : rx'.length ≤ k + 1 :=
        polyAdd_length_bound rx (polyScale (Q.neg alpha) rp) (k + 1) (Nat.le_trans hrxLen (Nat.le_succ k)) (by rw [polyScale_length]; exact hrpLen)
      have hrp'Len : rp'.length ≤ k + 2 :=
        polyAdd_length_bound (Q.one :: rx') (polyScale beta rp) (k + 2) (Nat.succ_le_succ hrx'Len) (by rw [polyScale_length]; exact Nat.le_trans hrpLen (Nat.le_succ (k + 1)))
      exact ⟨rx', rp', hrx'Len, hrp'Len, hRNextEq, hPNextEq⟩

private def trimStep (c : Q) : List Q → List Q
  | [] =>
    match Q.beq c Q.zero with
    | true => []
    | false => [c]
  | d :: ds => c :: d :: ds

private def trimPoly : List Q → List Q
  | [] => []
  | c :: cs => trimStep c (trimPoly cs)

private theorem trimPoly_eval (p : List Q) (x : Q) : Q.eqv (evalPoly (trimPoly p) x) (evalPoly p x) := by
  induction p with
  | nil => exact q_eqv_refl Q.zero
  | cons c cs ih =>
    unfold trimPoly
    cases ht : trimPoly cs with
    | nil =>
      rw [ht] at ih
      unfold trimStep
      have hcs0 : Q.eqv (evalPoly cs x) Q.zero := q_eqv_symm ih
      cases hb : Q.beq c Q.zero with
      | true =>
        have hc0 : Q.eqv c Q.zero := q_eqv_of_beq hb
        change Q.eqv Q.zero (Q.add c (Q.mul x (evalPoly cs x)))
        exact q_eqv_symm (q_eqv_trans (q_add_congr hc0 (q_eqv_trans (q_mul_congr (q_eqv_refl x) hcs0) (q_mul_zero x))) (q_add_zero Q.zero))
      | false =>
        change Q.eqv (Q.add c (Q.mul x Q.zero)) (Q.add c (Q.mul x (evalPoly cs x)))
        exact q_add_congr (q_eqv_refl c) (q_mul_congr (q_eqv_refl x) (q_eqv_symm hcs0))
    | cons d ds =>
      rw [ht] at ih
      exact q_add_congr (q_eqv_refl c) (q_mul_congr (q_eqv_refl x) ih)

private theorem trimPoly_length_le (p : List Q) : (trimPoly p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    unfold trimPoly
    cases ht : trimPoly cs with
    | nil =>
      unfold trimStep
      cases Q.beq c Q.zero
      · exact Nat.succ_le_succ (Nat.zero_le cs.length)
      · exact Nat.zero_le (cs.length + 1)
    | cons d ds =>
      rw [ht] at ih
      exact Nat.succ_le_succ ih

private def polyLastNz : List Q → Prop
  | [] => False
  | [c] => ¬ Q.eqv c Q.zero
  | _ :: c :: cs => polyLastNz (c :: cs)

private theorem trimPoly_lastNz (p : List Q) (hne : trimPoly p ≠ []) : polyLastNz (trimPoly p) := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    unfold trimPoly
    cases ht : trimPoly cs with
    | nil =>
      unfold trimStep
      cases hb : Q.beq c Q.zero with
      | true =>
        unfold trimPoly at hne
        rw [ht] at hne
        unfold trimStep at hne
        rw [hb] at hne
        exact False.elim (hne rfl)
      | false =>
        exact q_neqv_of_beq_false hb
    | cons d ds =>
      have ih1 := ih (by rw [ht]; exact fun h => by cases h)
      rw [ht] at ih1
      exact ih1

private theorem trimPoly_cons_nz (c : Q) (cs : List Q) (hc : ¬ Q.eqv c Q.zero) : trimPoly (c :: cs) ≠ [] := by
  unfold trimPoly
  cases trimPoly cs with
  | nil =>
    unfold trimStep
    have hf : Q.beq c Q.zero = false := (dec_eq_false_iff _ _).mpr hc
    rw [hf]
    exact fun h => by cases h
  | cons _ _ => exact fun h => by cases h

private def divLin (r : Q) : List Q → List Q × Q
  | [] => ([], Q.zero)
  | [a] => ([], a)
  | a :: b :: cs =>
    let res := divLin r (b :: cs)
    (res.2 :: res.1, Q.add a (Q.mul r res.2))

private theorem divLin_spec (r x : Q) (p : List Q) :
    let res := divLin r p
    Q.eqv (evalPoly p x) (Q.add res.2 (Q.mul (Q.sub x r) (evalPoly res.1 x))) := by
  induction p with
  | nil => exact q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl Q.zero) (q_mul_zero _)) (q_add_zero Q.zero))
  | cons a cs ih =>
    cases cs with
    | nil =>
      change Q.eqv (Q.add a (Q.mul x Q.zero)) (Q.add a (Q.mul (Q.sub x r) Q.zero))
      exact q_eqv_trans (q_add_congr (q_eqv_refl a) (q_mul_zero x)) (q_eqv_trans (q_add_zero a) (q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_mul_zero (Q.sub x r))) (q_add_zero a))))
    | cons b ds =>
      change Q.eqv (Q.add a (Q.mul x (evalPoly (b :: ds) x)))
                   (Q.add (Q.add a (Q.mul r (divLin r (b :: ds)).2))
                          (Q.mul (Q.sub x r) (Q.add (divLin r (b :: ds)).2 (Q.mul x (evalPoly (divLin r (b :: ds)).1 x)))))
      let rem := (divLin r (b :: ds)).2
      let qv := evalPoly (divLin r (b :: ds)).1 x
      have hIH : Q.eqv (evalPoly (b :: ds) x) (Q.add rem (Q.mul (Q.sub x r) qv)) := ih
      have hx1 : Q.eqv (Q.mul x (Q.add rem (Q.mul (Q.sub x r) qv)))
                       (Q.add (Q.mul r rem) (Q.mul (Q.sub x r) (Q.add rem (Q.mul x qv)))) := by
        have hSub : Q.eqv (Q.mul x rem) (Q.add (Q.mul r rem) (Q.mul (Q.sub x r) rem)) := by
          have hadd := q_add_mul r (Q.sub x r) rem
          have hxr : Q.eqv (Q.add r (Q.sub x r)) x :=
            q_eqv_trans (q_add_left_comm r x (Q.neg r)) (q_eqv_trans (q_add_congr (q_eqv_refl x) (q_add_right_neg r)) (q_add_zero x))
          exact q_eqv_symm (q_eqv_trans (q_eqv_symm hadd) (q_mul_congr hxr (q_eqv_refl rem)))
        have hSwap : Q.eqv (Q.mul x (Q.mul (Q.sub x r) qv)) (Q.mul (Q.sub x r) (Q.mul x qv)) := q_mul_left_comm x (Q.sub x r) qv
        have hL := q_eqv_trans (q_mul_add x rem (Q.mul (Q.sub x r) qv)) (q_add_congr hSub hSwap)
        have hR := q_mul_add (Q.sub x r) rem (Q.mul x qv)
        exact q_eqv_trans hL (q_eqv_trans (q_add_assoc _ _ _) (q_add_congr (q_eqv_refl _) (q_eqv_symm hR)))
      have hL := q_add_congr (q_eqv_refl a) (q_eqv_trans (q_mul_congr (q_eqv_refl x) hIH) hx1)
      exact q_eqv_trans hL (q_eqv_symm (q_add_assoc a (Q.mul r rem) _))

private theorem divLin_len_and_lastNz (r : Q) (p : List Q) (hLen : 2 ≤ p.length) (hnz : polyLastNz p) :
    (divLin r p).1.length + 1 = p.length ∧ polyLastNz (divLin r p).1 := by
  induction p with
  | nil => exact False.elim (Nat.not_succ_le_zero 1 hLen)
  | cons a cs ih =>
    cases cs with
    | nil => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hLen))
    | cons b ds =>
      cases ds with
      | nil => exact ⟨rfl, hnz⟩
      | cons c es =>
        rcases ih (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le es.length))) hnz with ⟨ihL, ihN⟩
        change ((divLin r (b :: c :: es)).1.length + 1) + 1 = (b :: c :: es).length + 1 ∧
               polyLastNz ((divLin r (b :: c :: es)).2 :: (divLin r (b :: c :: es)).1)
        refine ⟨by rw [ihL], ?_⟩
        cases hq : (divLin r (b :: c :: es)).1 with
        | nil => rw [hq] at ihL; change Nat.succ 0 = Nat.succ (c :: es).length at ihL; exact False.elim (Nat.noConfusion (Nat.succ.inj ihL))
        | cons _ _ => rw [hq] at ihN; exact ihN

private def pairwiseDistinctQ : List Q → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ¬ Q.eqv x y) ∧ pairwiseDistinctQ xs

private theorem poly_roots_bound_aux :
    ∀ k : Nat, ∀ p : List Q, p.length = k + 1 → polyLastNz p →
      ∀ roots : List Q, pairwiseDistinctQ roots → (∀ r ∈ roots, Q.eqv (evalPoly p r) Q.zero) →
        roots.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro p hp hnz roots _ hroots
    cases p with
    | nil => exact False.elim (Nat.noConfusion hp)
    | cons a cs =>
      cases cs with
      | cons _ _ => exact False.elim (Nat.noConfusion (Nat.succ.inj hp))
      | nil =>
        cases roots with
        | nil => exact Nat.le_refl 0
        | cons r _ =>
          exfalso
          have hr0 : Q.eqv (Q.add a (Q.mul r Q.zero)) Q.zero := hroots r (List.Mem.head _)
          exact hnz (q_eqv_trans (q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_mul_zero r)) (q_add_zero a))) hr0)
  | succ m ih =>
    intro p hp hnz roots hdist hroots
    cases roots with
    | nil => exact Nat.zero_le (m + 1)
    | cons r rs =>
      rcases divLin_len_and_lastNz r p (by rw [hp]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) hnz with ⟨hQLen, hQNz⟩
      have hQEqLen : (divLin r p).1.length = m + 1 := Nat.succ.inj (hQLen.trans hp)
      have hRem0 : Q.eqv (divLin r p).2 Q.zero := by
        have hs := divLin_spec r r p
        have hSub0 : Q.eqv (Q.sub r r) Q.zero := q_sub_self r
        have h0 := q_eqv_trans (q_eqv_symm (q_add_zero (divLin r p).2))
          (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_eqv_trans (q_mul_congr hSub0 (q_eqv_refl _)) (q_zero_mul _)))) (q_eqv_symm hs))
        exact q_eqv_trans h0 (hroots r (List.Mem.head rs))
      have hRsRoots : ∀ s ∈ rs, Q.eqv (evalPoly (divLin r p).1 s) Q.zero := by
        intro s hsMem
        have hsP0 : Q.eqv (evalPoly p s) Q.zero := hroots s (List.Mem.tail r hsMem)
        have hMul0 : Q.eqv (Q.mul (Q.sub s r) (evalPoly (divLin r p).1 s)) Q.zero := by
          let prod := Q.mul (Q.sub s r) (evalPoly (divLin r p).1 s)
          have h1 := q_eqv_trans (q_eqv_symm (divLin_spec r s p)) hsP0
          have h2 : Q.eqv (Q.add (divLin r p).2 prod) prod :=
            q_eqv_trans (q_add_congr hRem0 (q_eqv_refl prod)) (q_zero_add prod)
          exact q_eqv_trans (q_eqv_symm h2) h1
        have hNe : ¬ Q.eqv (Q.sub s r) Q.zero := by
          intro h0
          have hrs : Q.eqv r s :=
            q_eqv_symm (q_eqv_trans (q_eqv_symm (q_add_zero s))
              (q_eqv_trans (q_add_congr (q_eqv_refl s) (q_eqv_symm (q_add_left_neg r)))
                (q_eqv_trans (q_eqv_symm (q_add_assoc s (Q.neg r) r))
                  (q_eqv_trans (q_add_congr h0 (q_eqv_refl r)) (q_zero_add r)))))
          exact hdist.1 s hsMem hrs
        exact q_mul_eq_zero_left hMul0 hNe
      exact Nat.succ_le_succ (ih (divLin r p).1 hQEqLen hQNz rs hdist.2 hRsRoots)

private theorem poly_const1_roots_bound (tail roots : List Q)
    (hdist : pairwiseDistinctQ roots) (hroots : ∀ r ∈ roots, Q.eqv (evalPoly (Q.one :: tail) r) Q.zero) :
    roots.length ≤ tail.length := by
  let p := trimPoly (Q.one :: tail)
  have h1nz : ¬ Q.eqv Q.one Q.zero := by intro h; cases h
  have hne : p ≠ [] := trimPoly_cons_nz Q.one tail h1nz
  have hpnz : polyLastNz p := trimPoly_lastNz (Q.one :: tail) hne
  have hplenPos : 0 < p.length := by
    cases hpeq : p with
    | nil => exact False.elim (hne hpeq)
    | cons _ _ => exact Nat.succ_pos _
  have hlen : p.length = (p.length - 1) + 1 := by
    cases hpLen : p.length with
    | zero => exact False.elim (Nat.lt_irrefl 0 (hpLen ▸ hplenPos))
    | succ m => rfl
  have hroots' : ∀ r ∈ roots, Q.eqv (evalPoly p r) Q.zero :=
    fun r hr => q_eqv_trans (trimPoly_eval (Q.one :: tail) r) (hroots r hr)
  have hLe := poly_roots_bound_aux (p.length - 1) p hlen hpnz roots hdist hroots'
  have htrim : (p.length - 1) + 1 ≤ tail.length + 1 := by
    rw [← hlen]
    exact trimPoly_length_le (Q.one :: tail)
  exact Nat.le_trans hLe (Nat.le_of_succ_le_succ htrim)

private theorem vecEqv_applyPolyDiag_zero_roots (d : List Q) (p : List Q)
    (hz : vecEqv (applyPolyDiag d (List.replicate d.length Q.one) p) (vecZero d.length)) :
    ∀ x ∈ d, Q.eqv (evalPoly p x) Q.zero := by
  induction d with
  | nil => intro x hx; cases hx
  | cons di ds ih =>
    intro x hx
    cases hx with
    | head _ =>
      have h1 : Q.eqv (Q.mul (evalPoly p di) Q.one) Q.zero := hz.1
      exact q_eqv_trans (q_eqv_symm (q_mul_one _)) h1
    | tail _ ht => exact ih hz.2 x ht

private def checkDistinctQ : List Q → Bool
  | [] => true
  | x :: xs => xs.all (fun y => ! Q.beq x y) && checkDistinctQ xs

private theorem checkDistinctQ_spec (l : List Q) : checkDistinctQ l = true → pairwiseDistinctQ l := by
  induction l with
  | nil => intro _; trivial
  | cons a xs ih =>
    intro h
    unfold checkDistinctQ at h
    cases hAll : xs.all (fun y => ! Q.beq a y) with
    | false => rw [hAll] at h; cases h
    | true =>
      rw [hAll] at h
      refine ⟨?_, ih h⟩
      have hMemAll : ∀ u : List Q, u.all (fun y => ! Q.beq a y) = true → ∀ y ∈ u, ¬ Q.eqv a y := by
        intro u
        induction u with
        | nil => intro _ y hy; cases hy
        | cons b bs ihu =>
          intro ha1 y hy
          cases hbb : ! Q.beq a b with
          | false => change ((! Q.beq a b) && bs.all (fun y => ! Q.beq a y)) = true at ha1; rw [hbb] at ha1; cases ha1
          | true =>
            change ((! Q.beq a b) && bs.all (fun y => ! Q.beq a y)) = true at ha1
            rw [hbb] at ha1
            cases hy with
            | head _ =>
              have hf : Q.beq a b = false := by cases hb0 : Q.beq a b <;> rw [hb0] at hbb <;> first | rfl | cases hbb
              exact q_neqv_of_beq_false hf
            | tail _ ht => exact ihu ha1 y ht
      exact hMemAll xs hAll

private theorem d32_pairwiseDistinct :
    pairwiseDistinctQ ((List.range bug1Fixed30Dim).map (fun i => Q.ofNat ((i + 1) * (i + 1)))) :=
  checkDistinctQ_spec _ rfl

-- Explicit normalized states s0..s4 for A4 = diag(1, 10, 100, 1000), q4 = [1, 1, 1, 1]
private def a4List : List Q := [Q.ofNat 1, Q.ofNat 10, Q.ofNat 100, Q.ofNat 1000]
private def q4List : List Q := [Q.one, Q.one, Q.one, Q.one]

private def a4MatLit : List (List Q) :=
  [[Q.ofNat 1, Q.zero, Q.zero, Q.zero],
   [Q.zero, Q.ofNat 10, Q.zero, Q.zero],
   [Q.zero, Q.zero, Q.ofNat 100, Q.zero],
   [Q.zero, Q.zero, Q.zero, Q.ofNat 1000]]

private theorem diagMat_a4List_eq : diagMat a4List = a4MatLit := rfl

private def a4State0 : CGState :=
  ⟨[Q.zero, Q.zero, Q.zero, Q.zero],
   [Q.one, Q.one, Q.one, Q.one],
   [Q.one, Q.one, Q.one, Q.one]⟩

private def a4State1 : CGState :=
  ⟨[Q.mkFrac 4 1111, Q.mkFrac 4 1111, Q.mkFrac 4 1111, Q.mkFrac 4 1111],
   [Q.mkFrac 1107 1111, Q.mkFrac 1071 1111, Q.mkFrac 711 1111, Q.mkFrac (-2889) 1111],
   [Q.mkFrac 39960 12221, Q.mkFrac 39564 12221, Q.mkFrac 35604 12221, Q.mkFrac (-3996) 12221]⟩

private def a4State2 : CGState :=
  ⟨[Q.mkFrac 35191 1122211, Q.mkFrac 348823 11222110, Q.mkFrac 317953 11222110, Q.mkFrac 9253 11222110],
   [Q.mkFrac 1087020 1122211, Q.mkFrac 773388 1122211, Q.mkFrac (-2057319) 1122211, Q.mkFrac 196911 1122211],
   [Q.mkFrac 305613000 113343311, Q.mkFrac 271995570 113343311, Q.mkFrac (-33311817) 113343311, Q.mkFrac 305613 113343311]⟩

private def a4State3 : CGState :=
  ⟨[Q.mkFrac 21202201 102121201, Q.mkFrac 191941291 1021212010, Q.mkFrac 23284798 2553030025, Q.mkFrac 2555053 2553030025],
   [Q.mkFrac 80919000 102121201, Q.mkFrac (-89820090) 102121201, Q.mkFrac 8982009 102121201, Q.mkFrac (-80919) 102121201],
   [Q.mkFrac 161838000000 102223322201, Q.mkFrac (-17964018000) 102223322201, Q.mkFrac 179640180 102223322201, Q.mkFrac (-161838) 102223322201]⟩

private def a4State4 : CGState :=
  ⟨[Q.one, Q.mkFrac 1 10, Q.mkFrac 1 100, Q.mkFrac 1 1000],
   [Q.zero, Q.zero, Q.zero, Q.zero],
   [Q.zero, Q.zero, Q.zero, Q.zero]⟩

private theorem a4_witness_states :
    cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 0) a4State0 ∧
    cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 2) a4State2 ∧
    cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 4) a4State4 := by
  have hS0 : cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 0) a4State0 :=
    cgStateEqvB_true_iff (cgTrace a4MatLit q4List (vecZero 4) 0) a4State0 rfl
  have h01 : cgStateEqv (cgStep a4MatLit a4State0) a4State1 := by
    have hRaw : cgStep a4MatLit a4State0 = cgStepRaw a4MatLit a4State0 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a4MatLit a4State0) a4State1 rfl
  have hS1 : cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 1) a4State1 :=
    cgStateEqv_trans (cgStep_congr_state a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 0) a4State0 hS0
      (q_neqv_of_beq_false rfl) (q_neqv_of_beq_false rfl)) h01
  have h12 : cgStateEqv (cgStep a4MatLit a4State1) a4State2 := by
    have hRaw : cgStep a4MatLit a4State1 = cgStepRaw a4MatLit a4State1 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a4MatLit a4State1) a4State2 rfl
  have hS1rNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 1).r (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State1.r (vecZero 4) := vecEqv_trans (vecEqv_symm hS1.2.1) hz
    exact (q_neqv_of_beq_false (a := a4State1.r.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hS1pNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 1).p (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State1.p (vecZero 4) := vecEqv_trans (vecEqv_symm hS1.2.2) hz
    exact (q_neqv_of_beq_false (a := a4State1.p.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hA4LitSPD : isSymSPD 4 a4MatLit := by
    rw [← diagMat_a4List_eq]
    apply diagMat_isSymSPD a4List
    intro c hc
    cases hc with
    | head _ => exact q_lt_of_blt rfl
    | tail _ ht => cases ht with | head _ => exact q_lt_of_blt rfl | tail _ ht2 =>
      cases ht2 with | head _ => exact q_lt_of_blt rfl | tail _ ht3 =>
      cases ht3 with | head _ => exact q_lt_of_blt rfl | tail _ h0 => cases h0
  have hS1Len : (cgTrace a4MatLit q4List (vecZero 4) 1).r.length = 4 ∧
                (cgTrace a4MatLit q4List (vecZero 4) 1).p.length = 4 :=
    let h := cgTrace_lengths_and_res 4 a4MatLit q4List (vecZero 4) hA4LitSPD.1.1 rfl rfl 1
    ⟨h.2.1, h.2.2.1⟩
  have hS2 : cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 2) a4State2 := by
    have hrr0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 1).r (cgTrace a4MatLit q4List (vecZero 4) 1).r) Q.zero :=
      q_ne_zero_of_pos (normSqQ_pos_of_nonZero (by rw [hS1Len.1]; exact hS1rNz))
    have hpAp0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 1).p (matVec a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 1).p)) Q.zero :=
      q_ne_zero_of_pos (hA4LitSPD.2 _ hS1Len.2 hS1pNz)
    exact cgStateEqv_trans (cgStep_congr_state a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 1) a4State1 hS1 hrr0 hpAp0) h12
  have h23 : cgStateEqv (cgStep a4MatLit a4State2) a4State3 := by
    have hRaw : cgStep a4MatLit a4State2 = cgStepRaw a4MatLit a4State2 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a4MatLit a4State2) a4State3 rfl
  have hS2rNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 2).r (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State2.r (vecZero 4) := vecEqv_trans (vecEqv_symm hS2.2.1) hz
    exact (q_neqv_of_beq_false (a := a4State2.r.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hS2pNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 2).p (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State2.p (vecZero 4) := vecEqv_trans (vecEqv_symm hS2.2.2) hz
    exact (q_neqv_of_beq_false (a := a4State2.p.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hS2Len : (cgTrace a4MatLit q4List (vecZero 4) 2).r.length = 4 ∧
                (cgTrace a4MatLit q4List (vecZero 4) 2).p.length = 4 :=
    let h := cgTrace_lengths_and_res 4 a4MatLit q4List (vecZero 4) hA4LitSPD.1.1 rfl rfl 2
    ⟨h.2.1, h.2.2.1⟩
  have hS3 : cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 3) a4State3 := by
    have hrr0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 2).r (cgTrace a4MatLit q4List (vecZero 4) 2).r) Q.zero :=
      q_ne_zero_of_pos (normSqQ_pos_of_nonZero (by rw [hS2Len.1]; exact hS2rNz))
    have hpAp0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 2).p (matVec a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 2).p)) Q.zero :=
      q_ne_zero_of_pos (hA4LitSPD.2 _ hS2Len.2 hS2pNz)
    exact cgStateEqv_trans (cgStep_congr_state a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 2) a4State2 hS2 hrr0 hpAp0) h23
  have h34 : cgStateEqv (cgStep a4MatLit a4State3) a4State4 := by
    have hRaw : cgStep a4MatLit a4State3 = cgStepRaw a4MatLit a4State3 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a4MatLit a4State3) a4State4 rfl
  have hS3rNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 3).r (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State3.r (vecZero 4) := vecEqv_trans (vecEqv_symm hS3.2.1) hz
    exact (q_neqv_of_beq_false (a := a4State3.r.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hS3pNz : ¬ vecEqv (cgTrace a4MatLit q4List (vecZero 4) 3).p (vecZero 4) := by
    intro hz
    have h1 : vecEqv a4State3.p (vecZero 4) := vecEqv_trans (vecEqv_symm hS3.2.2) hz
    exact (q_neqv_of_beq_false (a := a4State3.p.headD Q.zero) (b := Q.zero) rfl) h1.1
  have hS3Len : (cgTrace a4MatLit q4List (vecZero 4) 3).r.length = 4 ∧
                (cgTrace a4MatLit q4List (vecZero 4) 3).p.length = 4 :=
    let h := cgTrace_lengths_and_res 4 a4MatLit q4List (vecZero 4) hA4LitSPD.1.1 rfl rfl 3
    ⟨h.2.1, h.2.2.1⟩
  have hS4 : cgStateEqv (cgTrace a4MatLit q4List (vecZero 4) 4) a4State4 := by
    have hrr0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 3).r (cgTrace a4MatLit q4List (vecZero 4) 3).r) Q.zero :=
      q_ne_zero_of_pos (normSqQ_pos_of_nonZero (by rw [hS3Len.1]; exact hS3rNz))
    have hpAp0 : ¬ Q.eqv (dotQ (cgTrace a4MatLit q4List (vecZero 4) 3).p (matVec a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 3).p)) Q.zero :=
      q_ne_zero_of_pos (hA4LitSPD.2 _ hS3Len.2 hS3pNz)
    exact cgStateEqv_trans (cgStep_congr_state a4MatLit (cgTrace a4MatLit q4List (vecZero 4) 3) a4State3 hS3 hrr0 hpAp0) h34
  exact ⟨hS0, hS2, hS4⟩

private theorem a4_step2_viol_lit :
    Q.lt (Q.mul (Q.mkFrac 1 100000000) (normSqQ (cgRes a4MatLit q4List (vecZero 4) 0)))
         (normSqQ (cgRes a4MatLit q4List (vecZero 4) 2)) := by
  rcases a4_witness_states with ⟨hS0, hS2, _⟩
  have hBase : Q.lt (Q.mul (Q.mkFrac 1 100000000) (normSqQ a4State0.r)) (normSqQ a4State2.r) := by decide
  have h0r : vecEqv a4State0.r (cgRes a4MatLit q4List (vecZero 4) 0) := vecEqv_symm hS0.2.1
  have h2r : vecEqv a4State2.r (cgRes a4MatLit q4List (vecZero 4) 2) := vecEqv_symm hS2.2.1
  have hL : Q.eqv (Q.mul (Q.mkFrac 1 100000000) (normSqQ a4State0.r))
                  (Q.mul (Q.mkFrac 1 100000000) (normSqQ (cgRes a4MatLit q4List (vecZero 4) 0))) :=
    q_mul_congr (q_eqv_refl (Q.mkFrac 1 100000000)) (@dotQ_congr a4State0.r (cgRes a4MatLit q4List (vecZero 4) 0) a4State0.r (cgRes a4MatLit q4List (vecZero 4) 0) h0r h0r)
  have hR : Q.eqv (normSqQ a4State2.r) (normSqQ (cgRes a4MatLit q4List (vecZero 4) 2)) :=
    @dotQ_congr a4State2.r (cgRes a4MatLit q4List (vecZero 4) 2) a4State2.r (cgRes a4MatLit q4List (vecZero 4) 2) h2r h2r
  exact (q_lt_congr hL hR).mp hBase

private theorem bug1_part1 : isSymSPD bug1EarlyDim (diagMat a4List) := by
  apply diagMat_isSymSPD a4List
  intro c hc
  cases hc with | head _ => exact by decide | tail _ ht =>
  cases ht with | head _ => exact by decide | tail _ ht2 =>
  cases ht2 with | head _ => exact by decide | tail _ ht3 =>
  cases ht3 with | head _ => exact by decide | tail _ h0 => cases h0

private theorem bug1_part2 :
    Q.lt (Q.mul (Q.mkFrac 1 100000000) (normSqQ (cgRes (diagMat a4List) q4List (vecZero bug1EarlyDim) 0)))
         (normSqQ (cgRes (diagMat a4List) q4List (vecZero bug1EarlyDim) 2)) := by
  change Q.lt (Q.mul (Q.mkFrac 1 100000000) (normSqQ (cgRes (diagMat a4List) q4List (vecZero 4) 0)))
              (normSqQ (cgRes (diagMat a4List) q4List (vecZero 4) 2))
  rw [diagMat_a4List_eq]
  exact a4_step2_viol_lit

private theorem bug1_part3 :
    vecEqv (cgRes (diagMat a4List) q4List (vecZero bug1EarlyDim) bug1EarlyDim) (vecZero bug1EarlyDim) := by
  rcases a4_witness_states with ⟨_, _, hS4⟩
  change vecEqv (cgTrace (diagMat a4List) q4List (vecZero 4) 4).r (vecZero 4)
  rw [diagMat_a4List_eq]; exact hS4.2.1

private def d32VecDef : List Q := (List.range bug1Fixed30Dim).map (fun i => Q.ofNat ((i + 1) * (i + 1)))

private theorem bug1_part4 : isSymSPD bug1Fixed30Dim (diagMat d32VecDef) := by
  have hD32Pos : ∀ c ∈ d32VecDef, Q.lt Q.zero c := by
    have hAll : d32VecDef.all (fun c => Q.blt Q.zero c) = true := by decide
    have hMemAll : ∀ l : List Q, l.all (fun c => Q.blt Q.zero c) = true → ∀ c ∈ l, Q.lt Q.zero c := by
      intro l
      induction l with
      | nil => intro _ c hc; cases hc
      | cons a xs ih =>
        intro ha c hc
        cases h0 : Q.blt Q.zero a with
        | false => change (Q.blt Q.zero a && xs.all (fun c => Q.blt Q.zero c)) = true at ha; rw [h0] at ha; cases ha
        | true =>
          change (Q.blt Q.zero a && xs.all (fun c => Q.blt Q.zero c)) = true at ha
          rw [h0] at ha
          cases hc with
          | head _ => exact q_lt_of_blt h0
          | tail _ ht => exact ih ha c ht
    exact hMemAll d32VecDef hAll
  have hd32Len : d32VecDef.length = bug1Fixed30Dim := rfl
  rw [← hd32Len]
  exact diagMat_isSymSPD d32VecDef hD32Pos

private theorem bug1_part5 :
    ∀ k : Nat, k ≤ fixedCgSteps →
      ¬ vecEqv (cgRes (diagMat d32VecDef) (List.replicate bug1Fixed30Dim Q.one) (vecZero bug1Fixed30Dim) k)
               (vecZero bug1Fixed30Dim) := by
  intro k hk hzero
  rcases cgTrace_diag_poly d32VecDef (List.replicate bug1Fixed30Dim Q.one) (by rfl) k with ⟨rx, _, hrxLen, _, hRk, _⟩
  have hPoly0 : vecEqv (applyPolyDiag d32VecDef (List.replicate bug1Fixed30Dim Q.one) (Q.one :: rx)) (vecZero d32VecDef.length) :=
    vecEqv_trans (vecEqv_symm hRk) hzero
  have hRoots := vecEqv_applyPolyDiag_zero_roots d32VecDef (Q.one :: rx) hPoly0
  have hBound := poly_const1_roots_bound rx d32VecDef d32_pairwiseDistinct hRoots
  have h32Le30 : 32 ≤ 30 := Nat.le_trans hBound (Nat.le_trans hrxLen hk)
  exact Nat.not_succ_le_self 30 (Nat.le_trans (Nat.le_succ 31) h32Le30)

private def qAddFast (a b : Q) : Q :=
  if a.denPred == b.denPred then ⟨a.num + b.num, a.denPred⟩ else Q.add a b

private theorem qAddFast_eqv (a b : Q) : Q.eqv (qAddFast a b) (Q.add a b) := by
  unfold qAddFast
  cases hdp : (a.denPred == b.denPred)
  · exact q_eqv_refl (Q.add a b)
  · have hdp' : a.denPred = b.denPred := Nat.eq_of_beq_eq_true hdp
    have hden : a.den = b.den := by unfold Q.den; rw [hdp']
    change (a.num + b.num) * (Q.add a b).den = (a.num * b.den + b.num * a.den) * a.den
    rw [q_add_den a b, ← hden, ← int_mul_assoc (a.num + b.num) a.den a.den, int_add_mul a.num b.num a.den]

private def vecAddF : List Q → List Q → List Q
  | [], _ => []
  | a :: as, v =>
    match v with
    | [] => []
    | b :: bs => qAddFast a b :: vecAddF as bs

private def vecSubF : List Q → List Q → List Q
  | [], _ => []
  | a :: as, v =>
    match v with
    | [] => []
    | b :: bs => qAddFast a (Q.neg b) :: vecSubF as bs

private def dotQF : List Q → List Q → Q
  | [], _ => Q.zero
  | a :: as, v =>
    match v with
    | [] => Q.zero
    | b :: bs => qAddFast (Q.mul a b) (dotQF as bs)

private theorem vecAddF_eqv (u v : List Q) : vecEqv (vecAddF u v) (vecAdd u v) := by
  induction u generalizing v with
  | nil => cases v <;> trivial
  | cons a as ih =>
    cases v with
    | nil => trivial
    | cons b bs => exact ⟨qAddFast_eqv a b, ih bs⟩

private theorem vecSubF_eqv (u v : List Q) : vecEqv (vecSubF u v) (vecSub u v) := by
  induction u generalizing v with
  | nil => cases v <;> trivial
  | cons a as ih =>
    cases v with
    | nil => trivial
    | cons b bs => exact ⟨qAddFast_eqv a (Q.neg b), ih bs⟩

private theorem dotQF_eqv (u v : List Q) : Q.eqv (dotQF u v) (dotQ u v) := by
  induction u generalizing v with
  | nil => cases v <;> exact q_eqv_refl Q.zero
  | cons a as ih =>
    cases v with
    | nil => exact q_eqv_refl Q.zero
    | cons b bs =>
      exact q_eqv_trans (qAddFast_eqv (Q.mul a b) (dotQF as bs))
        (q_add_congr (q_eqv_refl (Q.mul a b)) (ih bs))

private theorem vecElemMul_congr {u1 u2 v1 v2 : List Q} (hu : vecEqv u1 u2) (hv : vecEqv v1 v2) :
    vecEqv (vecElemMul u1 v1) (vecElemMul u2 v2) := by
  induction u1 generalizing u2 v1 v2 with
  | nil => cases u2 <;> cases v1 <;> cases v2 <;> trivial
  | cons a1 as1 ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons a2 as2 =>
      cases v1 with
      | nil => cases v2 <;> trivial
      | cons b1 bs1 =>
        cases v2 with
        | nil => exact False.elim hv
        | cons b2 bs2 => exact ⟨q_mul_congr hu.1 hv.1, ih hu.2 hv.2⟩

private structure RPState where
  r : List Q
  p : List Q

private instance : Inhabited RPState := ⟨⟨[], []⟩⟩

private def diagStepRP (d : List Q) (st : RPState) : RPState :=
  let Ap := vecElemMul d st.p
  let rr := dotQF st.r st.r
  let pAp := dotQF st.p Ap
  let alpha := Q.div rr pAp
  let rNext := vecSubF st.r (vecScale alpha Ap)
  let rrNext := dotQF rNext rNext
  let beta := Q.div rrNext rr
  ⟨rNext, vecAddF rNext (vecScale beta st.p)⟩

private def rpEqvB (a b : RPState) : Bool :=
  vecEqvB a.r b.r && vecEqvB a.p b.p

private def rpNzB (n : Nat) (s : RPState) : Bool :=
  (s.r.length == n) && (s.p.length == n) && (! vecZeroB s.r) && (! vecZeroB s.p)

private theorem rpEqvB_true_iff (a b : RPState) (h : rpEqvB a b = true) :
    vecEqv a.r b.r ∧ vecEqv a.p b.p := by
  unfold rpEqvB at h
  cases hr : vecEqvB a.r b.r with
  | false => rw [hr] at h; cases h
  | true => rw [hr] at h; exact ⟨vecEqvB_true_iff a.r b.r hr, vecEqvB_true_iff a.p b.p h⟩

private theorem rpStepPack (d : List Q) (n : Nat) (s s' : RPState)
    (hnz : rpNzB n s = true) (hchk : rpEqvB (diagStepRP d s) s' = true) :
    s.r.length = n ∧ s.p.length = n ∧ ¬ vecEqv s.r (vecZero n) ∧ ¬ vecEqv s.p (vecZero n) ∧
    rpEqvB (diagStepRP d s) s' = true := by
  unfold rpNzB at hnz
  cases hlr : (s.r.length == n) <;> rw [hlr] at hnz
  · cases hnz
  · cases hlp : (s.p.length == n) <;> rw [hlp] at hnz
    · cases hnz
    · cases hzr : vecZeroB s.r <;> rw [hzr] at hnz
      · cases hzp : vecZeroB s.p <;> rw [hzp] at hnz
        · have hR : s.r.length = n := Nat.eq_of_beq_eq_true hlr
          have hP : s.p.length = n := Nat.eq_of_beq_eq_true hlp
          have hRnz : ¬ vecEqv s.r (vecZero n) := by rw [← hR]; exact (vecZeroB_false_iff s.r).mp hzr
          have hPnz : ¬ vecEqv s.p (vecZero n) := by rw [← hP]; exact (vecZeroB_false_iff s.p).mp hzp
          exact ⟨hR, hP, hRnz, hPnz, hchk⟩
        · cases hnz
      · cases hnz

private def cgRPStateEqv (s : CGState) (rp : RPState) : Prop :=
  vecEqv s.r rp.r ∧ vecEqv s.p rp.p

private theorem cgStep_diag_congr_rp (n : Nat) (d : List Q) (hd : d.length = n)
    (s : CGState) (rp rp' : RPState) (hsr : s.r.length = n) (hsp : s.p.length = n)
    (hrnz : ¬ vecEqv s.r (vecZero n))
    (hrr0 : ¬ Q.eqv (dotQ s.r s.r) Q.zero)
    (hpAp0 : ¬ Q.eqv (dotQ s.p (matVec (diagMat d) s.p)) Q.zero)
    (hEq : cgRPStateEqv s rp) (hB : rpEqvB (diagStepRP d rp) rp' = true) :
    cgRPStateEqv (cgStep (diagMat d) s) rp' := by
  have hrnz' : ¬ vecEqv s.r (vecZero s.r.length) := by rw [hsr]; exact hrnz
  rw [cgStep_eq_raw hrnz']
  have hB' := rpEqvB_true_iff (diagStepRP d rp) rp' hB
  have hAp : vecEqv (matVec (diagMat d) s.p) (vecElemMul d rp.p) :=
    vecEqv_trans (matVec_diagMat_eqv d s.p (hd.trans hsp.symm)) (vecElemMul_congr (vecEqv_refl d) hEq.2)
  have hrr : Q.eqv (dotQ s.r s.r) (dotQF rp.r rp.r) :=
    q_eqv_trans (dotQ_congr hEq.1 hEq.1) (q_eqv_symm (dotQF_eqv rp.r rp.r))
  have hpAp : Q.eqv (dotQ s.p (matVec (diagMat d) s.p)) (dotQF rp.p (vecElemMul d rp.p)) :=
    q_eqv_trans (dotQ_congr hEq.2 hAp) (q_eqv_symm (dotQF_eqv rp.p (vecElemMul d rp.p)))
  have hAlpha : Q.eqv (Q.div (dotQ s.r s.r) (dotQ s.p (matVec (diagMat d) s.p)))
                      (Q.div (dotQF rp.r rp.r) (dotQF rp.p (vecElemMul d rp.p))) :=
    q_div_congr hrr hpAp0 hpAp
  have hRNext : vecEqv (cgStepRaw (diagMat d) s).r (diagStepRP d rp).r := by
    change vecEqv (vecSub s.r (vecScale (Q.div (dotQ s.r s.r) (dotQ s.p (matVec (diagMat d) s.p))) (matVec (diagMat d) s.p)))
                  (vecSubF rp.r (vecScale (Q.div (dotQF rp.r rp.r) (dotQF rp.p (vecElemMul d rp.p))) (vecElemMul d rp.p)))
    exact vecEqv_trans (vecSub_congr hEq.1 (vecScale_congr hAlpha hAp)) (vecEqv_symm (vecSubF_eqv _ _))
  have hrrNext : Q.eqv (dotQ (cgStepRaw (diagMat d) s).r (cgStepRaw (diagMat d) s).r)
                       (dotQF (diagStepRP d rp).r (diagStepRP d rp).r) :=
    q_eqv_trans (dotQ_congr hRNext hRNext) (q_eqv_symm (dotQF_eqv _ _))
  have hBeta : Q.eqv (Q.div (dotQ (cgStepRaw (diagMat d) s).r (cgStepRaw (diagMat d) s).r) (dotQ s.r s.r))
                     (Q.div (dotQF (diagStepRP d rp).r (diagStepRP d rp).r) (dotQF rp.r rp.r)) :=
    q_div_congr hrrNext hrr0 hrr
  have hPNext : vecEqv (cgStepRaw (diagMat d) s).p (diagStepRP d rp).p := by
    change vecEqv (vecAdd (cgStepRaw (diagMat d) s).r (vecScale _ s.p))
                  (vecAddF (diagStepRP d rp).r (vecScale _ rp.p))
    exact vecEqv_trans (vecAdd_congr hRNext (vecScale_congr hBeta hEq.2)) (vecEqv_symm (vecAddF_eqv _ _))
  exact ⟨vecEqv_trans hRNext hB'.1, vecEqv_trans hPNext hB'.2⟩

private theorem diagRP_trace_of_steps (n len : Nat) (d q : List Q)
    (hSPD : isSymSPD n (diagMat d)) (hd : d.length = n) (hq : q.length = n)
    (getS : Nat → RPState)
    (hHead : cgRPStateEqv (cgInit (diagMat d) q (vecZero n)) (getS 0))
    (hStep : ∀ k : Nat, k + 1 < len →
      let s := getS k
      let s' := getS (k + 1)
      s.r.length = n ∧ s.p.length = n ∧
      ¬ vecEqv s.r (vecZero n) ∧ ¬ vecEqv s.p (vecZero n) ∧
      rpEqvB (diagStepRP d s) s' = true) :
    ∀ k : Nat, k < len →
      cgRPStateEqv (cgTrace (diagMat d) q (vecZero n) k) (getS k) := by
  intro k
  induction k with
  | zero => intro _; exact hHead
  | succ j ih =>
    intro hkj
    have hj : j < len := Nat.lt_trans (Nat.lt_succ_self j) hkj
    have ihj := ih hj
    rcases hStep j hkj with ⟨_, _, hrnz, hpnz, hStepEq⟩
    have hTrLen := cgTrace_lengths_and_res n (diagMat d) q (vecZero n) hSPD.1.1 hq (vecZero_length n) j
    have hTrRnz : ¬ vecEqv (cgTrace (diagMat d) q (vecZero n) j).r (vecZero n) :=
      fun hz => hrnz (vecEqv_trans (vecEqv_symm ihj.1) hz)
    have hTrPnz : ¬ vecEqv (cgTrace (diagMat d) q (vecZero n) j).p (vecZero n) :=
      fun hz => hpnz (vecEqv_trans (vecEqv_symm ihj.2) hz)
    have hLenR : (cgTrace (diagMat d) q (vecZero n) j).r.length = n := hTrLen.2.1
    have hTrRnzLen : ¬ vecEqv (cgTrace (diagMat d) q (vecZero n) j).r (vecZero (cgTrace (diagMat d) q (vecZero n) j).r.length) := by
      rw [hLenR]; exact hTrRnz
    have hrr0 : ¬ Q.eqv (dotQ (cgTrace (diagMat d) q (vecZero n) j).r (cgTrace (diagMat d) q (vecZero n) j).r) Q.zero :=
      q_ne_zero_of_pos (normSqQ_pos_of_nonZero hTrRnzLen)
    have hpAp0 : ¬ Q.eqv (dotQ (cgTrace (diagMat d) q (vecZero n) j).p (matVec (diagMat d) (cgTrace (diagMat d) q (vecZero n) j).p)) Q.zero :=
      q_ne_zero_of_pos (hSPD.2 _ hTrLen.2.2.1 hTrPnz)
    exact cgStep_diag_congr_rp n d hd (cgTrace (diagMat d) q (vecZero n) j)
      (getS j) (getS (j + 1)) hTrLen.2.1 hTrLen.2.2.1 hTrRnz hrr0 hpAp0 ihj hStepEq

private def dFastList : List Q :=
  List.replicate (bimodalHeadDim - 3) Q.one ++ [Q.ofNat 2, Q.ofNat 4, Q.ofNat 8]

private def dSlowList : List Q :=
  [Q.one, Q.one] ++ ((List.range (bimodalHeadDim - 2)).map (fun i => Q.ofNat ((i + 2) * (i + 2))))

private def qBimodalList : List Q := List.replicate bimodalHeadDim Q.one

private def tolRelSqDef : Q := Q.sq (Q.mkFrac (Int.ofNat cgTolEpsNum) cgTolEpsDen)

private def fastS0 : RPState := ⟨[Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1], [Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1]⟩
private def fastS1 : RPState := ⟨[Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (11) 43, Q.mkFrac (-21) 43, Q.mkFrac (-85) 43, Q.mkFrac (-213) 43], [Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (2240) 1849, Q.mkFrac (864) 1849, Q.mkFrac (-1888) 1849, Q.mkFrac (-7392) 1849]⟩
private def fastS2 : RPState := ⟨[Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (20) 453, Q.mkFrac (-492) 755, Q.mkFrac (-2861) 2265, Q.mkFrac (479) 755], [Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (146072) 1026045, Q.mkFrac (-349866) 570025, Q.mkFrac (-6904847) 5130225, Q.mkFrac (530689) 1710075]⟩
private def fastS3 : RPState := ⟨[Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (168) 26119, Q.mkFrac (-8526) 26119, Q.mkFrac (4263) 26119, Q.mkFrac (-609) 26119], [Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (9674112) 682202161, Q.mkFrac (-245480592) 682202161, Q.mkFrac (61370148) 682202161, Q.mkFrac (-4383582) 682202161]⟩
private def fastS4 : RPState := ⟨[Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0], [Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0]⟩

private def getFastS : Nat → RPState
  | 0 => fastS0
  | 1 => fastS1
  | 2 => fastS2
  | 3 => fastS3
  | 4 => fastS4
  | _ => ⟨[], []⟩

private theorem fastChk0 : rpEqvB (diagStepRP dFastList fastS0) fastS1 = true := rfl
private theorem fastNz0 : rpNzB bimodalHeadDim fastS0 = true := rfl
private theorem fastTol0 : Q.blt (Q.mul tolRelSqDef (dotQF fastS0.r fastS0.r)) (dotQF fastS0.r fastS0.r) = true := rfl
private theorem fastChk1 : rpEqvB (diagStepRP dFastList fastS1) fastS2 = true := rfl
private theorem fastNz1 : rpNzB bimodalHeadDim fastS1 = true := rfl
private theorem fastTol1 : Q.blt (Q.mul tolRelSqDef (dotQF fastS0.r fastS0.r)) (dotQF fastS1.r fastS1.r) = true := rfl
private theorem fastChk2 : rpEqvB (diagStepRP dFastList fastS2) fastS3 = true := rfl
private theorem fastNz2 : rpNzB bimodalHeadDim fastS2 = true := rfl
private theorem fastTol2 : Q.blt (Q.mul tolRelSqDef (dotQF fastS0.r fastS0.r)) (dotQF fastS2.r fastS2.r) = true := rfl
private theorem fastChk3 : rpEqvB (diagStepRP dFastList fastS3) fastS4 = true := rfl
private theorem fastNz3 : rpNzB bimodalHeadDim fastS3 = true := rfl
private theorem fastTol3 : Q.blt (Q.mul tolRelSqDef (dotQF fastS0.r fastS0.r)) (dotQF fastS3.r fastS3.r) = true := rfl

private def slowS0 : RPState := ⟨[Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1], [Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1]⟩
private def slowS1 : RPState := ⟨[Q.mkFrac (10385) 10417, Q.mkFrac (10385) 10417, Q.mkFrac (10289) 10417, Q.mkFrac (10129) 10417, Q.mkFrac (9905) 10417, Q.mkFrac (9617) 10417, Q.mkFrac (9265) 10417, Q.mkFrac (8849) 10417, Q.mkFrac (8369) 10417, Q.mkFrac (7825) 10417, Q.mkFrac (7217) 10417, Q.mkFrac (595) 947, Q.mkFrac (5809) 10417, Q.mkFrac (5009) 10417, Q.mkFrac (4145) 10417, Q.mkFrac (3217) 10417, Q.mkFrac (2225) 10417, Q.mkFrac (1169) 10417, Q.mkFrac (49) 10417, Q.mkFrac (-1135) 10417, Q.mkFrac (-2383) 10417, Q.mkFrac (-3695) 10417, Q.mkFrac (-461) 947, Q.mkFrac (-6511) 10417, Q.mkFrac (-8015) 10417, Q.mkFrac (-9583) 10417, Q.mkFrac (-11215) 10417, Q.mkFrac (-12911) 10417, Q.mkFrac (-14671) 10417, Q.mkFrac (-16495) 10417, Q.mkFrac (-18383) 10417, Q.mkFrac (-20335) 10417], [Q.mkFrac (17998848) 9864899, Q.mkFrac (17998848) 9864899, Q.mkFrac (17907936) 9864899, Q.mkFrac (17756416) 9864899, Q.mkFrac (17544288) 9864899, Q.mkFrac (17271552) 9864899, Q.mkFrac (16938208) 9864899, Q.mkFrac (16544256) 9864899, Q.mkFrac (16089696) 9864899, Q.mkFrac (15574528) 9864899, Q.mkFrac (14998752) 9864899, Q.mkFrac (14362368) 9864899, Q.mkFrac (13665376) 9864899, Q.mkFrac (12907776) 9864899, Q.mkFrac (12089568) 9864899, Q.mkFrac (11210752) 9864899, Q.mkFrac (10271328) 9864899, Q.mkFrac (9271296) 9864899, Q.mkFrac (8210656) 9864899, Q.mkFrac (7089408) 9864899, Q.mkFrac (5907552) 9864899, Q.mkFrac (4665088) 9864899, Q.mkFrac (3362016) 9864899, Q.mkFrac (1998336) 9864899, Q.mkFrac (574048) 9864899, Q.mkFrac (-910848) 9864899, Q.mkFrac (-2456352) 9864899, Q.mkFrac (-4062464) 9864899, Q.mkFrac (-5729184) 9864899, Q.mkFrac (-7456512) 9864899, Q.mkFrac (-9244448) 9864899, Q.mkFrac (-11092992) 9864899]⟩
private def slowS2 : RPState := ⟨[Q.mkFrac (8179102) 8264839, Q.mkFrac (8179102) 8264839, Q.mkFrac (100670107) 105012072, Q.mkFrac (270018779) 297534204, Q.mkFrac (373541353) 446301306, Q.mkFrac (667696787) 892602612, Q.mkFrac (382055809) 595068408, Q.mkFrac (232345991) 446301306, Q.mkFrac (28686121) 74383551, Q.mkFrac (3957099) 16529678, Q.mkFrac (50186833) 595068408, Q.mkFrac (-6224899) 81145692, Q.mkFrac (-35802293) 148767102, Q.mkFrac (-360710683) 892602612, Q.mkFrac (-1005745253) 1785205224, Q.mkFrac (-3126197) 4375503, Q.mkFrac (-190376651) 223150653, Q.mkFrac (-4265087) 4375503, Q.mkFrac (-71045343) 66118712, Q.mkFrac (-20078449) 17502012, Q.mkFrac (-529935919) 446301306, Q.mkFrac (-353863123) 297534204, Q.mkFrac (-186137191) 162291384, Q.mkFrac (-470352539) 446301306, Q.mkFrac (-67209607) 74383551, Q.mkFrac (-307498069) 446301306, Q.mkFrac (-79932277) 198356136, Q.mkFrac (-1255439) 33059356, Q.mkFrac (20521009) 49589034, Q.mkFrac (857372281) 892602612, Q.mkFrac (958394233) 595068408, Q.mkFrac (529451144) 223150653], [Q.mkFrac (9387666312050) 3287529803547, Q.mkFrac (9387666312050) 3287529803547, Q.mkFrac (58795554040115) 20885483457828, Q.mkFrac (2927379334401635) 1065159656349228, Q.mkFrac (1885871873567335) 710106437566152, Q.mkFrac (901319550048419) 355053218783076, Q.mkFrac (2554246096107485) 1065159656349228, Q.mkFrac (396899777772095) 177526609391538, Q.mkFrac (486102034708265) 236702145855384, Q.mkFrac (987392317654915) 532579828174614, Q.mkFrac (194005161178973) 118351072927692, Q.mkFrac (501410074924015) 355053218783076, Q.mkFrac (2505271713095125) 2130319312698456, Q.mkFrac (331625840254325) 355053218783076, Q.mkFrac (244961222771915) 355053218783076, Q.mkFrac (7013191561399) 15664112593371, Q.mkFrac (150316398254795) 710106437566152, Q.mkFrac (-403120526395) 29587768231923, Q.mkFrac (-237878227637455) 1065159656349228, Q.mkFrac (-2870086519105) 6961827819276, Q.mkFrac (-408288840652537) 710106437566152, Q.mkFrac (-751679914904635) 1065159656349228, Q.mkFrac (-283473513242905) 355053218783076, Q.mkFrac (-150316366651235) 177526609391538, Q.mkFrac (-1798083367650575) 2130319312698456, Q.mkFrac (-139077583965853) 177526609391538, Q.mkFrac (-25943329483625) 39450357642564, Q.mkFrac (-489040820782735) 1065159656349228, Q.mkFrac (-14211108301265) 78900715285128, Q.mkFrac (66581757354505) 355053218783076, Q.mkFrac (694701749655257) 1065159656349228, Q.mkFrac (108524217902180) 88763304695769]⟩
private def slowS3 : RPState := ⟨[Q.mkFrac (4570022449) 4673024906, Q.mkFrac (4570022449) 4673024906, Q.mkFrac (3978798250169) 4359657353480, Q.mkFrac (119538981360399) 148228350018320, Q.mkFrac (6145371418049) 9264271876145, Q.mkFrac (10787891495) 22074214448, Q.mkFrac (1649249571261) 5701090385320, Q.mkFrac (415964052253) 5701090385320, Q.mkFrac (-1402679173943) 9264271876145, Q.mkFrac (-27736230664601) 74114175009160, Q.mkFrac (-8678494745051) 14822835001832, Q.mkFrac (-10442654574893) 13475304547120, Q.mkFrac (-7819155711) 8383956449, Q.mkFrac (-2392425989861) 2280436154128, Q.mkFrac (-6362042255603) 5701090385320, Q.mkFrac (-490944973329) 435965735348, Q.mkFrac (-9955035869167) 9264271876145, Q.mkFrac (-2089748691271) 2179828676740, Q.mkFrac (-57723510355991) 74114175009160, Q.mkFrac (-361569398689) 670716515920, Q.mkFrac (-35293588175) 142527259633, Q.mkFrac (12206303544489) 148228350018320, Q.mkFrac (171240940891) 396332486680, Q.mkFrac (57540733147243) 74114175009160, Q.mkFrac (2006672532405) 1852854375229, Q.mkFrac (1495676857589) 1140218077064, Q.mkFrac (1611741148057) 1140218077064, Q.mkFrac (15161175937337) 11402180770640, Q.mkFrac (9179287492129) 9264271876145, Q.mkFrac (2756199536887) 8719314706960, Q.mkFrac (-191471074215) 242997295112, Q.mkFrac (-368808997009) 151873309445], [Q.mkFrac (1485229946718497735) 379522865023064191, Q.mkFrac (1485229946718497735) 379522865023064191, Q.mkFrac (1078240510806104042369) 283258006553684615024, Q.mkFrac (8743943819027988833045) 2407693055706319227704, Q.mkFrac (163406602671485283950707) 48153861114126384554080, Q.mkFrac (2360684994154428665969) 761928182185544059400, Q.mkFrac (300078372979543422229) 108945387136032544240, Q.mkFrac (219586504073796451027) 92603579065627662604, Q.mkFrac (1110208260849915288635) 566516013107369230048, Q.mkFrac (542308249397743366349) 354072508192105768780, Q.mkFrac (132378584702580189598877) 120384652785315961385200, Q.mkFrac (479263206270002041727) 708145016384211537560, Q.mkFrac (204681475466424736787) 740828632525021300832, Q.mkFrac (-214167843401876434231) 2407693055706319227704, Q.mkFrac (-753232300339255749679) 1852071581312553252080, Q.mkFrac (-589402544525373525443) 885181270480264421950, Q.mkFrac (-41265756733026896783321) 48153861114126384554080, Q.mkFrac (-585479643557874007145) 601923263926579806926, Q.mkFrac (-4855942800608429056471) 4815386111412638455408, Q.mkFrac (-52450540439643922583) 54472693568016272120, Q.mkFrac (-15533083650358469762917) 18520715813125532520800, Q.mkFrac (-7741927553250141016457) 12038465278531596138520, Q.mkFrac (-1871634763928466866315) 4815386111412638455408, Q.mkFrac (-6659638897656137659) 70814501638421153756, Q.mkFrac (2073993167229233468267) 9630772222825276910816, Q.mkFrac (68962792184584303103) 136181733920040680300, Q.mkFrac (208906544010752685517) 283258006553684615024, Q.mkFrac (158852082043739665483) 185207158131255325208, Q.mkFrac (456426103717424152295) 566516013107369230048, Q.mkFrac (6126100153310000365873) 12038465278531596138520, Q.mkFrac (-231884703543023295443) 1973518898119933793200, Q.mkFrac (-28901118618151805746) 24668986226499172415]⟩
private def slowS4 : RPState := ⟨[Q.mkFrac (328104004278) 341127017737, Q.mkFrac (328104004278) 341127017737, Q.mkFrac (82243834264214013) 96772919021148260, Q.mkFrac (1105032586626628719) 1645139623359520420, Q.mkFrac (35428119252504182979) 80611841544616500580, Q.mkFrac (2730519472750813551) 16122368308923300116, Q.mkFrac (-9635518826535451209) 80611841544616500580, Q.mkFrac (-1169102853223399326) 2878994340879160735, Q.mkFrac (-13472349472148246268) 20152960386154125145, Q.mkFrac (-17850057686652981008) 20152960386154125145, Q.mkFrac (-16748642921722161969) 16122368308923300116, Q.mkFrac (-8153335948912445103) 7328349231328772780, Q.mkFrac (-17680807592177946273) 16122368308923300116, Q.mkFrac (-260899727497457361) 264301119818414756, Q.mkFrac (-9066403168076062209) 11515977363516642940, Q.mkFrac (-120545696946898008) 237093651601813237, Q.mkFrac (-3427668388845032763) 20152960386154125145, Q.mkFrac (237431179030743276) 1185468258009066185, Q.mkFrac (45804944949187517857) 80611841544616500580, Q.mkFrac (4239362283062907183) 4741873032036264740, Q.mkFrac (18306843530175807951) 16122368308923300116, Q.mkFrac (14413661129961273837) 11515977363516642940, Q.mkFrac (8850151366499475561) 7328349231328772780, Q.mkFrac (19779896086902908916) 20152960386154125145, Q.mkFrac (2303916214695674412) 4030592077230825029, Q.mkFrac (27608749817879154) 4030592077230825029, Q.mkFrac (-10349888312931359565) 16122368308923300116, Q.mkFrac (-100620260437864991381) 80611841544616500580, Q.mkFrac (-314908084973978193) 195186057008756660, Q.mkFrac (-1978878536042889939) 1366302399061296620, Q.mkFrac (-1576707245732001) 4479679996922284, Q.mkFrac (12394183347415326) 5599599996152855], [Q.mkFrac (52579765502943753967866) 10578876566376319327379, Q.mkFrac (52579765502943753967866) 10578876566376319327379, Q.mkFrac (14251696550693641712146951341) 3001077933035318833375153420, Q.mkFrac (224049305266729051660296543873) 51018324861600420167377608140, Q.mkFrac (4893942396153382002466638418701) 1249948959109210294100751399430, Q.mkFrac (852744966283780903704872978577) 255091624308002100836888040700, Q.mkFrac (397298922626037521343681205539) 147052818718730622835382517580, Q.mkFrac (8849168335414574002736689825332) 4374821356882236029352629898005, Q.mkFrac (196873082689778229999301580853) 147052818718730622835382517580, Q.mkFrac (3587519576263762767685958674) 5251886382811807958406518485, Q.mkFrac (1093523100110362722960605784123) 12499489591092102941007513994300, Q.mkFrac (-61667282364439700813952960387) 147052818718730622835382517580, Q.mkFrac (-492514608870233886900883119) 605302159374920239273971622, Q.mkFrac (-539098958798634159864448309395) 499979583643684117640300559772, Q.mkFrac (-21066714038967669653594905014633) 17499285427528944117410519592020, Q.mkFrac (-218824470568405490417759744364) 183816023398413278544228146975, Q.mkFrac (-374215776600057617082533530473) 357128274031202941171643256980, Q.mkFrac (-497488911412588095204938826936) 624974479554605147050375699715, Q.mkFrac (-1161682586379209804117638903351) 2499897918218420588201502798860, Q.mkFrac (-1937538990345942429752566233) 21007545531247231833626073940, Q.mkFrac (1727692267404060584597054651949) 6249744795546051470503756997150, Q.mkFrac (10375473842676372439877452236219) 17499285427528944117410519592020, Q.mkFrac (2023777323811242160665856846407) 2499897918218420588201502798860, Q.mkFrac (4648767281935172274480463998) 5251886382811807958406518485, Q.mkFrac (396077346164913661183982454945) 499979583643684117640300559772, Q.mkFrac (96604246750996278454638478536) 183816023398413278544228146975, Q.mkFrac (476714745942333128020038249) 4201509106249446366725214788, Q.mkFrac (-924165845846928746097889602067) 2499897918218420588201502798860, Q.mkFrac (-6875309639404974858865538391) 8723472296873850507183708670, Q.mkFrac (-39282827463637948687491572157) 42371151156244416749178013540, Q.mkFrac (-234341151912475670628101439) 496149310963049376454075100, Q.mkFrac (175979447772413187184345818) 173652258837067281758926285]⟩
private def slowS5 : RPState := ⟨[Q.mkFrac (3519687774579) 3739669291333, Q.mkFrac (3519687774579) 3739669291333, Q.mkFrac (305053893541009655) 395683812977189316, Q.mkFrac (2275867772279764105) 4484416547074812248, Q.mkFrac (968559770565101111) 5403354364098339348, Q.mkFrac (-186166212372513742315) 1046979369137642930136, Q.mkFrac (-57466916066098069430167) 109758337197929567175924, Q.mkFrac (-1373917997091676954604) 1679974548947901538407, Q.mkFrac (-84331112240064973593676) 82318752898447175381943, Q.mkFrac (-443638959150083210749) 397675134775107127449, Q.mkFrac (-15392720514192265575607) 14316304851903856588164, Q.mkFrac (-25820419813336026644593) 28632609703807713176328, Q.mkFrac (-171213407309172048719) 280711859841252089964, Q.mkFrac (-6589621896467114065013) 28632609703807713176328, Q.mkFrac (955335097223150881) 4952025199551662604, Q.mkFrac (975356243291649416426) 1614093194087199517293, Q.mkFrac (77731231548732728905067) 82318752898447175381943, Q.mkFrac (5597416671388813768832) 4842279582261598551879, Q.mkFrac (43671755430579246583069) 36586112399309855725308, Q.mkFrac (39991086545688283497389) 38738236658092788415032, Q.mkFrac (222635162549688864314965) 329275011593788701527772, Q.mkFrac (12148592780723558719) 73441510336520285832, Q.mkFrac (-353720706099451930495) 842135579523756269892, Q.mkFrac (-1149728180553616760405) 1193025404325321382347, Q.mkFrac (-526499533297369120988) 397675134775107127449, Q.mkFrac (-37253756490623818542794) 27439584299482391793981, Q.mkFrac (-105432463890712480292863) 109758337197929567175924, Q.mkFrac (-1046076128805728549975) 8130247199846634605624, Q.mkFrac (36200064903510795245) 37965526529896079964, Q.mkFrac (391907330285591168077) 218860094113518578616, Q.mkFrac (14373418269064906175) 10165632786693485892, Q.mkFrac (-13969581092741288317) 7624224590020114419], [Q.mkFrac (934100591578214576929556) 155637336819989565981587, Q.mkFrac (934100591578214576929556) 155637336819989565981587, Q.mkFrac (553915170871255132865808840815) 98805274066248783603999615144, Q.mkFrac (6272221942210772344496369296055) 1259767244344671990950995093086, Q.mkFrac (702581256826621043722879793908) 168657363313904173651909179129, Q.mkFrac (256020320472115910824977968534573) 79365336393714335429912690864418, Q.mkFrac (9311796835856803219806177332184727) 4180804500197697534172349884857816, Q.mkFrac (89333348691936432626470809179232506) 71944677440902045067215854268594917, Q.mkFrac (27847110098723312067839536553475719) 82222488503888051505389547735537048, Q.mkFrac (-241347436835622203543360360696954) 574536022154497254307846218648939, Q.mkFrac (-3525244548652499327232108903273187) 3574890804516871804582154249371176, Q.mkFrac (-1187543538802037840618122603381199) 893722701129217951145538562342794, Q.mkFrac (-275467544705509713037793273405873) 191512007384832418102615406216313, Q.mkFrac (-1186849759093160199901484964785299) 893722701129217951145538562342794, Q.mkFrac (-25845658113688864848215042560328707) 25024235631618102632075079745598232, Q.mkFrac (-1102416266278582537182102997519868) 1813731364056354077324769435342729, Q.mkFrac (-3071051212149716571830576535871) 25044924917419449133533215880456, Q.mkFrac (3550605937604894012244671140920908) 10277811062986006438173693466942131, Q.mkFrac (533195331638490989097236197375937581) 740002396534992463548505929619833432, Q.mkFrac (162101704160371253490193394931661) 172736320386319435935692327175498, Q.mkFrac (9842074864615526451592271994632951) 10277811062986006438173693466942131, Q.mkFrac (5442583664030384994201888592857359) 7076525649924791318086805337894582, Q.mkFrac (1445079131770696065823742765289685) 3574890804516871804582154249371176, Q.mkFrac (-30567995522766834365864606900210) 489419574427905068484461593663911, Q.mkFrac (-1849497422275701270092107032975887) 3574890804516871804582154249371176, Q.mkFrac (-2818051303383186199937156160886846) 3425937020995335479391231155647377, Q.mkFrac (-3308719921156631023777867305868981) 3915356595423240547875692749311288, Q.mkFrac (-93437441180752103505523938523165985) 185000599133748115887126482404958358, Q.mkFrac (61390245867318984111458082985150) 406467104185887260266756238805621, Q.mkFrac (98331485692789133977926321300427) 116133458338824931504787496801606, Q.mkFrac (3045093645720374409578585214761) 3263703747226930159385128715736, Q.mkFrac (-761950870828398698461073154524) 951913592941187963153995875423]⟩
private def slowS6 : RPState := ⟨[Q.mkFrac (701248567514010) 765523255700717, Q.mkFrac (701248567514010) 765523255700717, Q.mkFrac (28552317394500260111715) 42172878955711710852536, Q.mkFrac (28661714489134986143685) 89617367780887385561639, Q.mkFrac (-28770312059677637900895) 287950886640228320821004, Q.mkFrac (-20376878510211606200626310) 39521259191371337032682799, Q.mkFrac (-10053657120538765210070264095) 11698292720645915761674108504, Q.mkFrac (-448152064295659669198856887) 417796168594496991488361018, Q.mkFrac (-543596355610191931991394034) 487428863360246490069754521, Q.mkFrac (-41243526216989984712260155) 42385118553064912179978654, Q.mkFrac (-112263334538638941444921583) 169540474212259648719914616, Q.mkFrac (-1319923670016571425406750) 5779788893599760751815271, Q.mkFrac (65513016948697375706675287) 254310711318389473079871924, Q.mkFrac (45131324345366648980637503) 63577677829597368269967981, Q.mkFrac (75624458095691374061377475) 72660203233825563737106264, Q.mkFrac (101248605408846513569790973) 86016858240043498247603739, Q.mkFrac (1573055805245872832116938215) 1462286590080739470209263563, Q.mkFrac (21153814653523750470576613) 28672286080014499415867913, Q.mkFrac (841782308929631801654641753) 3899430906881971920558036168, Q.mkFrac (-11084443928462583924852965) 28672286080014499415867913, Q.mkFrac (-5429196292197060879920420735) 5849146360322957880837054252, Q.mkFrac (-4298468878740448481010170) 3424558758971286815478369, Q.mkFrac (-57311580627164850616411375) 46238311148798086014522168, Q.mkFrac (-34981376838400765027594175) 42385118553064912179978654, Q.mkFrac (-1606434945486175467347590) 21192559276532456089989327, Q.mkFrac (775609667356502561911341617) 974857726720492980139509042, Q.mkFrac (1861458277113948077201441505) 1299810302293990640186012056, Q.mkFrac (229657415088921834967327610) 162476287786748830023251507, Q.mkFrac (720002414568238285774005) 1573620220694903922743356, Q.mkFrac (-9846344435915934148813895) 8261506158648245594402619, Q.mkFrac (-2278727485089329237981125) 1083476217527638766479032, Q.mkFrac (188196178662728569561780) 135434527190954845809879], [Q.mkFrac (6505174433125353729147538758) 931678624830882897994712741, Q.mkFrac (6505174433125353729147538758) 931678624830882897994712741, Q.mkFrac (1334341468687498917760004926714575) 210354189583053265374792323347862, Q.mkFrac (19139278160172919426216257861429105) 3576021222911905511371469496913654, Q.mkFrac (1440529123954156896707267707482856809) 350450079845366740114404010697538092, Q.mkFrac (4328718484508955473988308197154261879) 1577025359304150330514818048138921414, Q.mkFrac (81208998110980310147411487677636672021) 58349938294253562229048267781140092318, Q.mkFrac (74484876433160887092190889478939884729) 408449568059774935603337874467980646226, Q.mkFrac (-60132995907851001905751825397971615419) 77799917725671416305397690374853456424, Q.mkFrac (-3545765469253883920123990987374609961) 2536953838880589662132533381788699666, Q.mkFrac (-1402812844115941202369540546331868435) 845651279626863220710844460596233222, Q.mkFrac (-43851865200756084262166477553357432761) 27906492227686486283457867199675696326, Q.mkFrac (-6069433478840594353422120378018424361) 5073907677761179324265066763577399332, Q.mkFrac (-1604296479992828460296636054307927493) 2536953838880589662132533381788699666, Q.mkFrac (-55232447352049471281252020842469017) 17758676872164127634927733672520897662, Q.mkFrac (965761174094354280902539138778169445) 1716174655713340065560243170033532127, Q.mkFrac (222153007456669861304946598153372796803) 233399753177014248916193071124560369272, Q.mkFrac (148881219844826647540134967394617027) 136971686136745451241897342209249043, Q.mkFrac (55090255642050954569307974476591398607) 58349938294253562229048267781140092318, Q.mkFrac (642892780791991931576945876071204751) 1144116437142226710373495446689021418, Q.mkFrac (4630086761639775372034517614689860041) 116699876588507124458096535562280184636, Q.mkFrac (-195170864696804658799657304080131219163) 408449568059774935603337874467980646226, Q.mkFrac (-346088519947682808619245886009986745) 416514809368455019156087570144413378, Q.mkFrac (-17280332288908036122833576882721534385) 19449979431417854076349422593713364106, Q.mkFrac (-2025200611700500117635543543311002781) 3382605118507452882843377842384932888, Q.mkFrac (-695838275073255084104238126330175327) 19449979431417854076349422593713364106, Q.mkFrac (3747174938200728150844862002318021701) 6483326477139284692116474197904454702, Q.mkFrac (52689887938408675242387997047775699555) 58349938294253562229048267781140092318, Q.mkFrac (938740805920866902748369004093872585) 1538416452202542130332722691028175692, Q.mkFrac (-110778706472359877276000983682454547) 329660668329116170785583433791751934, Q.mkFrac (-382450944207605491039155836544116581) 329660668329116170785583433791751934, Q.mkFrac (95691252794054044997493144190997704) 164830334164558085392791716895875967]⟩
private def slowS7 : RPState := ⟨[Q.mkFrac (683510690634171) 771009731214236, Q.mkFrac (683510690634171) 771009731214236, Q.mkFrac (17300961108048759501540405) 30366486393425879452630072, Q.mkFrac (7053445307504147731272375) 60732972786851758905260144, Q.mkFrac (-5739526609327093329801381) 15183243196712939726315036, Q.mkFrac (-440426739648441949995996815) 546596755081665830147341296, Q.mkFrac (-140826209765601820947865050613) 131456519597140632150435581688, Q.mkFrac (-291949650081768585549365907707) 262913039194281264300871163376, Q.mkFrac (-4962812539529161681483960219) 5477354983214193006268149237, Q.mkFrac (-43324220113229815328829590119) 87637679731427088100290387792, Q.mkFrac (156515091570900757852601207) 3983530896883049459104108536, Q.mkFrac (205348780648798558869456769) 356734110168631294845144048, Q.mkFrac (5891585458309910806284529801) 5975296345324574188656162804, Q.mkFrac (23495688971266398295343425163) 20224079938021635715451627952, Q.mkFrac (137158289975497206615831470209) 131456519597140632150435581688, Q.mkFrac (84352425165788659976843198791) 131456519597140632150435581688, Q.mkFrac (746138578269410129369030063) 16432064949642579018804447711, Q.mkFrac (-25876063693974995185782954137) 43818839865713544050145193896, Q.mkFrac (-47220765465093384487213726157) 43818839865713544050145193896, Q.mkFrac (-109052002103808792876169846027) 87637679731427088100290387792, Q.mkFrac (-65420017149946648680278334845) 65728259798570316075217790844, Q.mkFrac (-8703199335834455947822782541) 23901185381298296754624651216, Q.mkFrac (103965326459050696201496105) 225482880955644309005892936, Q.mkFrac (174681286596565993677665155) 150321920637096206003928624, Q.mkFrac (142870025496444219642951569) 103346320438003641627700929, Q.mkFrac (1471920653827926886100498639) 1653541127008058266043214864, Q.mkFrac (-4664366050844029545153957) 21199245218052029051836088, Q.mkFrac (-755173733473383700296780395) 551180375669352755347738288, Q.mkFrac (-3655940718671610953603715) 2335510066395562522659908, Q.mkFrac (89298902695883846986739) 28026120796746750271918896, Q.mkFrac (531105069118717276141525) 229722301612678280917368, Q.mkFrac (-27840599399489951087041) 28715287701584785114671], [Q.mkFrac (15834563694322460606611131975) 2008297316307596089550436026, Q.mkFrac (15834563694322460606611131975) 2008297316307596089550436026, Q.mkFrac (30024305147122141986349830117910393965) 4334108943375794532431085850730153296, Q.mkFrac (25142194619080431960357597002135601699135) 4587654316563278512578304372997867263816, Q.mkFrac (68664799999306668761171592174002999079765) 18350617266253114050313217491991469055264, Q.mkFrac (8924510406228037512641660343407204298913) 4587654316563278512578304372997867263816, Q.mkFrac (329615510282826972467508161666253964932905) 1018459258277047829792383570805526532567152, Q.mkFrac (-157465327313659405521641536046682442978015) 169743209712841304965397261800921088761192, Q.mkFrac (-29670474122391821928447155504983817386656265) 17653293810135495716401315227295793231163968, Q.mkFrac (-37638100907985156384385384824614574796046005) 19859955536402432680951479630707767385059464, Q.mkFrac (-651298197126250735264017632044006109574991) 401211222957624902645484436983995300708272, Q.mkFrac (-2205155347945274383547137548228424095041855) 2206661726266936964550164403411974153895496, Q.mkFrac (-512578869305837571665773829457245566240775) 2407267337745749415872906621903971804249632, Q.mkFrac (15145418222019613209740205909238334463294275) 28686602441470180539152137244355664000641448, Q.mkFrac (4590988784858660142388186054825448223068365) 4413323452533873929100328806823948307790992, Q.mkFrac (3990836484845257074725188602210648770763253) 3309992589400405446825246605117961230843244, Q.mkFrac (17642373789017065373746261345391287777509515) 17653293810135495716401315227295793231163968, Q.mkFrac (550443472627247463714687543987238659254485) 1103330863133468482275082201705987076947748, Q.mkFrac (-5217503282260684974959981981604330802032035) 39719911072804865361902959261415534770118928, Q.mkFrac (-115622810845423937616973680896643639229445) 169743209712841304965397261800921088761192, Q.mkFrac (-648789185236769277991142723263040021095891) 678972838851365219861589047203684355044768, Q.mkFrac (-507362068534085155689395998442506294675495) 601816834436437353968226655475992951062408, Q.mkFrac (-30953454746989968252846496987067616177785) 83270253821393847718874128430640534109264, Q.mkFrac (1027938590252632135213632771154984620705) 3785011537336083987221551292301842459512, Q.mkFrac (260592606355302320370457762125967130832475) 333081015285575390875496513722562136437056, Q.mkFrac (35569126996822145097893071400043055401525) 41635126910696923859437064215320267054632, Q.mkFrac (388901456272881624276039814589527952827575) 1082513299678120020345363669598326943420432, Q.mkFrac (-6009087458603626691522777406880019849095) 12921246282630079818445985446133875982472, Q.mkFrac (-92837027601352531045655174076108549945) 97335188569718115393190097522665732448, Q.mkFrac (-235425547178689161536635285736848012695) 705680117130456336600628207039326560248, Q.mkFrac (916845808100923290208517142847498007) 797829414505886191747459815759555184, Q.mkFrac (-19331283600508176836883296865962490) 49864338406617886984216238484972199]⟩
private def slowS8 : RPState := ⟨[Q.mkFrac (353457816504306) 414468350225467, Q.mkFrac (353457816504306) 414468350225467, Q.mkFrac (110492316456381940179895837) 244859701663028650321892010, Q.mkFrac (-7735656899772396391568269) 81619900554342883440630670, Q.mkFrac (-155247632763501889010064523) 244859701663028650321892010, Q.mkFrac (-1340390186318172460566859409) 1322242388980354711738216854, Q.mkFrac (-1188360998646257582116517260303) 1059997648499251027243470511290, Q.mkFrac (-41029359785313576840525238297) 44788633035179620869442415970, Q.mkFrac (-18441226431813273763336349984269) 41339908291470790062495349940310, Q.mkFrac (744450954555821079061412920069) 4593323143496754451388372215590, Q.mkFrac (551287108873049729101407586447) 751634696208559819318097271642, Q.mkFrac (4106542577719097720155141443199) 3758173481042799096590486358210, Q.mkFrac (279885044928342829000353794917) 250544898736186606439365757214, Q.mkFrac (496222925938913628784919006477) 635998589099550616346082306774, Q.mkFrac (133776143583351580141916680553) 779998269650392265330100942270, Q.mkFrac (-714302668542635991708294738308) 1377996943049026335416511664677, Q.mkFrac (-585803191262711266192686990551) 558647409344199865709396620815, Q.mkFrac (-24949849306572157719123914434252) 20669954145735395031247674970155, Q.mkFrac (-4113982667014399760698452048119) 4593323143496754451388372215590, Q.mkFrac (-613248148032477023727153827299) 3179992945497753081730411533870, Q.mkFrac (406474031244279346217053675541) 635998589099550616346082306774, Q.mkFrac (41498275472099210666295206317) 33857418748133325194508886110, Q.mkFrac (87247576830640521651899560571) 70908933604581115030009176570, Q.mkFrac (12945802767636576264713943713) 23636311201527038343336392190, Q.mkFrac (-9439487314444741355545873717) 17333294881119828118446687606, Q.mkFrac (-72438420732633511461218976257) 51999884643359484355340062818, Q.mkFrac (-5034084439735712027720017027) 3999991126412268027333850986, Q.mkFrac (766699061996169160306724599) 9629608267288793399137048670, Q.mkFrac (7192734226768814515923612883) 4406769885030464775876276510, Q.mkFrac (5301111064470039673877158607) 4406769885030464775876276510, Q.mkFrac (-10165419730171957321485919) 4816141950852966968170794, Q.mkFrac (22524201226053312722918954) 36121064631397252261280955], [Q.mkFrac (443395775142810739821350073610) 51070922884454704888840244567, Q.mkFrac (443395775142810739821350073610) 51070922884454704888840244567, Q.mkFrac (132695299290953211098637195841899417162251) 18103014525968606815483717955920618119006, Q.mkFrac (290396608578850404629483517213828073611865) 54309043577905820446451153867761854357018, Q.mkFrac (4163021633195488983934097426597419121951) 1350971233281239314588337160889598367090, Q.mkFrac (11216753705322315246346823768516583209753473) 12219534805028809600451509620246417230329050, Q.mkFrac (-2820296859427678963922421453509225281907267437) 3526557744731314450690305676403116012672963830, Q.mkFrac (-431936351395674084959861722592224232510395621) 235103849648754296712687045093541067511530922, Q.mkFrac (-3232104767701506804622483923703475520324841975) 1528175022716902928632465793108016938824950993, Q.mkFrac (-236531904985308096786137494280059193722395587981) 137535752044521263576921921379721524494245589370, Q.mkFrac (-6102081142256060118089820244733793584397568859) 6946250103258649675602117241400076994658868150, Q.mkFrac (1534313190942010594697035032261260504527866659) 15281750227169029286324657931080169388249509930, Q.mkFrac (754922845050405768511113134185483292060958337) 833550012391037961072254068968009239359064178, Q.mkFrac (51830223298945560496383341545965879788773289747) 39732550590639476144444110620808440409448725818, Q.mkFrac (18406173037381805395387977215337769783609988479) 15281750227169029286324657931080169388249509930, Q.mkFrac (77805983797206556897898848391459810221060434844) 114613126703767719647434934483101270411871324475, Q.mkFrac (-859622000012920626809635090358016450143306929) 15281750227169029286324657931080169388249509930, Q.mkFrac (-17828847556949168921587100657556550918741820) 25052049552736113584138783493574048177458213, Q.mkFrac (-28224491453331424174684512106530975220500552697) 27507150408904252715384384275944304898849117874, Q.mkFrac (-1021787229624064270150915223468031059431608469) 1175519248243771483563435225467705337557654610, Q.mkFrac (-1820400696592220157759728910588829778393150167) 5877596241218857417817176127338526687788273050, Q.mkFrac (27447199067792001762987485152510680855216509) 70639831558562539073919836353221121979581710, Q.mkFrac (49668957729648151990887305347979545941372335) 57666981989317091646508143136151582597167962, Q.mkFrac (1428360640021171741329076590757215409567099) 1747484302706578534742671004125805533247514, Q.mkFrac (6697586683913624627127395519716550355601105) 28833490994658545823254071568075791298583981, Q.mkFrac (-10471314697747850824806468363334061646888695) 19222327329772363882169381045383860865722654, Q.mkFrac (-225348698142532206401108801605518136132561465) 249890255287040730468201953589990191254394502, Q.mkFrac (-198346133336080052618664548974441827234969467) 519002837903853824818573288225364243374511658, Q.mkFrac (223212523497068175278636326121503371076055) 325802158131734981053718322803116285859706, Q.mkFrac (1419970347215162524180976333222889129659897) 1629010790658674905268591614015581429298530, Q.mkFrac (-388398181963659857309417653687167859496653) 400576423932461042279161872298913466220950, Q.mkFrac (3186212597816058761334528389943040029974) 13352547464415368075972062409963782207365]⟩
private def slowS9 : RPState := ⟨[Q.mkFrac (5076460923022424517) 6227388558968942759, Q.mkFrac (5076460923022424517) 6227388558968942759, Q.mkFrac (67882832350924311689447329971) 209375005902792115905341059930, Q.mkFrac (-2158952927680327324042233078159) 7118750200694931940781596037620, Q.mkFrac (-3017067899079594238937404922427) 3559375100347465970390798018810, Q.mkFrac (-1584847976020983471987821345355) 1423750040138986388156319207524, Q.mkFrac (-243690119882305427044772347388559) 244579917609590161679710549578230, Q.mkFrac (-257314541795528689546749093747051) 489159835219180323359421099156460, Q.mkFrac (446313991314371906339201272152999) 3179538928924672101836237144516990, Q.mkFrac (34079998400370345367204675014802999) 44513545004945409425707320023237860, Q.mkFrac (18483730576707437300175030539543787) 16591412229116016240490910190479566, Q.mkFrac (172560940718737750294369563734454621) 165914122291160162404909101904795660, Q.mkFrac (9159562777951161671102475557842677) 16591412229116016240490910190479566, Q.mkFrac (-53969869963291995402806483755227) 308546972984406050119019462544844, Q.mkFrac (-110975529206709837767719882623505401) 130361096085911556175285722925196590, Q.mkFrac (-15384323472519868738233663944557482) 13036109608591155617528572292519659, Q.mkFrac (-449976181742141513869398527908471449) 456263836300690446613500030238188065, Q.mkFrac (-8480235511609572445829390179509438) 26839049194158261565500001778716945, Q.mkFrac (71009501934956452455989347029061411) 130361096085911556175285722925196590, Q.mkFrac (23398123946338789488192689943802257) 20055553243986393257736265065414860, Q.mkFrac (2358255581705242690057770208622865) 2005555324398639325773626506541486, Q.mkFrac (11454897706708166605498503424862319) 23702017470165737486415585986399380, Q.mkFrac (-128730786034225897884984112529631) 223603938397789976286939490437730, Q.mkFrac (-592849484696631990923443526504073) 447207876795579952573878980875460, Q.mkFrac (-553059297810677927486673670146897) 491928664475137947831266878963006, Q.mkFrac (80721528611473994483036653289337) 983857328950275895662533757926012, Q.mkFrac (4024652018577198898162979249337) 2910820499852887265273768514574, Q.mkFrac (6329509455237137030704652666821267) 4919286644751379478312668789630060, Q.mkFrac (-28971905590875479519103325324539) 41688869870774402358581938895170, Q.mkFrac (-164518280427378753092562240943023) 83377739741548804717163877790340, Q.mkFrac (228272299144862014562980376955) 136684819248440663470760455394, Q.mkFrac (-126416385885085543225482970533) 341712048121101658676901138485], [Q.mkFrac (8843112439031162232955563810681305688) 945862640594567938205998856444354441, Q.mkFrac (8843112439031162232955563810681305688) 945862640594567938205998856444354441, Q.mkFrac (43535429660244595427564087293724949638696334393) 5782082112164534273732254573323473305474760740, Q.mkFrac (1816540762941461489382448388475363574761038808) 366773865323869711393463909501862112660712435, Q.mkFrac (4045640032564279673954151120052430705188438527) 1854630111449001559499025051820736720623979860, Q.mkFrac (-25907010508871902810522334311358621647892300244) 122869244883496353316810409683123807741338665725, Q.mkFrac (-708196161584443187556675642419937538347380469669) 397311642278734426523602064252655808561908559420, Q.mkFrac (-27563744327970100424581163611868546934662363899182) 11820021357792349189077161411516510304716779642745, Q.mkFrac (-42555379938885042206106128868137269219373438555292) 21951468235900077065429014049959233423045447907955, Q.mkFrac (-142117407860054157739199385668357657307815246327094) 153660277651300539458003098349714633961318135355685, Q.mkFrac (31569231174749003195496779908087411721978423183794083) 126001427674066442355562540646765999848280870991661700, Q.mkFrac (4642146664571158418921366405581712338139673680973852) 4076516777690384899738788079748311759797322296789055, Q.mkFrac (7269331257241183186582109453258946262600520637257373) 5040057106962657694222501625870639993931234839666468, Q.mkFrac (2591207431640246001288721630752092138689613144787768) 2340026513946948215174732897725654282896644746988003, Q.mkFrac (8382739786274512033122971095332295565560934309740731) 25200285534813288471112508129353199969656174198332340, Q.mkFrac (-2307795169821165974699095046907208240425453837831144) 4500050988359515798412947880241642851724316821130775, Q.mkFrac (-26246415279268089171281961043729595950115137084356771) 25200285534813288471112508129353199969656174198332340, Q.mkFrac (-108762992874159672694850804238296473140583483058159688) 107101213522956476002228159549751099871038740342912445, Q.mkFrac (-1670009665949096883112029007185621232924478940315087) 3600040790687612638730358304193314281379453456904620, Q.mkFrac (21617539485707055022883429123708592010527707273688) 69231553667069473821737659696025274641912566478935, Q.mkFrac (1206593538601824822077601734243909961056167951622427) 1384631073341389476434753193920505492838251329578700, Q.mkFrac (778707398989628006379158543188904559942090370173756) 900010197671903159682589576048328570344863364226155, Q.mkFrac (202430275170202774952463367318387621339024073920107) 747178277312523377849697006530687869720263925017940, Q.mkFrac (-521637115272712175665099614563213998981547778834) 998901440257384194986225944559743141337251236655, Q.mkFrac (-3042846243002169483593084542425911857065111930114) 3396264896875106262953168211503126680546654204627, Q.mkFrac (-1539942406391125208534723644001657074959707298858) 3396264896875106262953168211503126680546654204627, Q.mkFrac (87635748248167814413139690975908556005756692440847) 176605774637505525673564746998162587388426018640604, Q.mkFrac (15470229489596588514333091436717203074289739459892) 16981324484375531314765841057515633402733271023135, Q.mkFrac (-1456625196646289968908179566189661972381413581) 67722131542873504744828877597270721446593304180, Q.mkFrac (-4525405468059158152998729908877873818919085992) 4053789564186090072753841264625360086591852715, Q.mkFrac (67659290079555753036882406598878177654127427993) 94366904608922096775581222881442808573121817300, Q.mkFrac (-638829171290000207491867614637185945190109688) 4718345230446104838779061144072140428656090865]⟩
private def slowS10 : RPState := ⟨[Q.mkFrac (6285279280836846418) 8119939682596455383, Q.mkFrac (6285279280836846418) 8119939682596455383, Q.mkFrac (155478877943488879319419553012461) 810936057947914361086865111781064, Q.mkFrac (-3442097761580907394185293539760559) 6892956492557272069238353450139044, Q.mkFrac (-1725265509097751747450165954668142) 1723239123139318017309588362534761, Q.mkFrac (-7513059391187867837931429429088509) 6892956492557272069238353450139044, Q.mkFrac (-676438762092766440506386609393281633) 947289163691442247229613717004822904, Q.mkFrac (-52580044020056093804288162687700258) 2249811763767175337170332577886454397, Q.mkFrac (40137482916299824669318392228479806577) 58495105857946558766428647025047814322, Q.mkFrac (3800283726515429503553719685353608026) 3470048652590050096313563806570633053, Q.mkFrac (18730213814065359451744003347181987919) 18658622263107154616243425058281436744, Q.mkFrac (1324482864429511852867210470299235087621) 3052380978405574975630003944761585947348, Q.mkFrac (-3035190749041526396253859089997845215268) 8394047690615331182982510848094361355207, Q.mkFrac (-28330037058291765429411091004259794109) 28382240712139750407379580213336809316, Q.mkFrac (-10918068835466744123013148326792534046509) 9593197360703235637694298112107841548808, Q.mkFrac (-806463887405138970467128586310815864769) 1199149670087904454711787264013480193601, Q.mkFrac (901151792149563421988297500654604571) 4826939442562007580783502500341783413, Q.mkFrac (10243999043737482794121170670355685333) 10505691727929075322881740736037999193, Q.mkFrac (246134956072327043175568490511648753089) 204110582142622034844559534300166841464, Q.mkFrac (6759946222965130960643154513679583) 10077544294589811140740571457498116, Q.mkFrac (-701651153807428280100013381982429496) 1962601751371365719659226291347758091, Q.mkFrac (-3296746675581217986927097367167666377) 2758251110035432903304858571623876236, Q.mkFrac (-9841775528266699315195612458065613) 8539119865398570675001444768446088, Q.mkFrac (-53159349910368749964111914062667926) 481392882411844421803206448821148211, Q.mkFrac (18699581354364671520588239855843193) 16318402793621844806888354197327058, Q.mkFrac (639623560320357753253817689367190686) 481392882411844421803206448821148211, Q.mkFrac (-2119255522859731239166687504981033) 22787828753223404582400305269640152, Q.mkFrac (-3148075637008953444957538761143102659) 1925571529647377687212825795284592844, Q.mkFrac (-5065021615577526091271873161962034) 8159201396810922403444177098663529, Q.mkFrac (70393027767670088448577101470580733) 32636805587243689613776708394654116, Q.mkFrac (-1250450700569537150671189250598267) 1070059199581760315205793717857512, Q.mkFrac (27075567261681489259822391415112) 133757399947720039400724214732189], [Q.mkFrac (17579155827730676886623680922446128162) 1781984336459584448386058795565126397, Q.mkFrac (17579155827730676886623680922446128162) 1781984336459584448386058795565126397, Q.mkFrac (95504490910553065550828609463041883840281999244351) 12711876210385344569032328425532227212931197568084, Q.mkFrac (932806847269172185945929665771917601721647088476797) 216101895576550857673549583234047862619830358657428, Q.mkFrac (484030239535592760475496695147263046865365644383583) 432203791153101715347099166468095725239660717314856, Q.mkFrac (-279848702457149507615489918224879789651774718525457) 216101895576550857673549583234047862619830358657428, Q.mkFrac (-254383359779146551122887425410769367241719439680530081) 103945011772320962540977349535577021920138402514222868, Q.mkFrac (-7917668308617817065833868062710101466352528431994439249) 3456171641429672004487496872057935978844601883597910361, Q.mkFrac (-15390116228071713128289633818519242826942023313258976897) 12837208953881638873810702667643762207137092710506524198, Q.mkFrac (23718189055056309344371727138314793937801778128972021) 121105744847939989375572666675884549123934836891570983, Q.mkFrac (1313139506477842002852109791505585574261680959516165484959) 1052651134218294387652477618746788500985241602261534984236, Q.mkFrac (379698052896860257225356553510572355671352648796868492351) 246365159072366771578239442685418585336971438827167762268, Q.mkFrac (2191330664270032871216842965767461022723762435852334976647) 2105302268436588775304955237493577001970483204523069968472, Q.mkFrac (1075292235044907126166690754552735901624170170472154481893) 13684464744837827039482209043708250512808140829399954795068, Q.mkFrac (-6002823204973702778211310660601758347020008431160305706311) 7368557939528060713567343331227519506896691215830744889652, Q.mkFrac (-308214789768530005107684985672090489474379203404051796719) 263162783554573596913119404686697125246310400565383746059, Q.mkFrac (-468369891998033447537621635823993268419291229260517597) 567008421340314779236454413545267169935492379349062744, Q.mkFrac (-1176554063999128311547611018738766258108308828356528451) 95186538732505343564319784673911726152920783183223908149, Q.mkFrac (16905666701783212805050210956781153815745613125572776853) 22396832642942433779839949335038053212451948984287978388, Q.mkFrac (31896284708517351018871539033485577344090095194039095637) 32733832324300480139766079797363308541275925438574737644, Q.mkFrac (1687774707490368480707529322406550662182846325852299857) 3445666560452682119975376820775085109607992151428919752, Q.mkFrac (-7926723483091074987528437287669852360427605485357136071) 22396832642942433779839949335038053212451948984287978388, Q.mkFrac (-4132950175157242777432967216653214793971151022353772821) 4648399227780505124117725333687143119565498845795618156, Q.mkFrac (-65310752681124864323817397715523777266553505839716649) 105645436995011480093584666674707798171943155586264049, Q.mkFrac (58050312842549780824863074153754906240557807663999083) 211290873990022960187169333349415596343886311172528098, Q.mkFrac (93792228526301332069946056846148631557321287554278499) 105645436995011480093584666674707798171943155586264049, Q.mkFrac (2139793513725980194731512471900979836058672614422679283) 5493562723740596964866402667084805504941044090485730548, Q.mkFrac (-316531184985111318582532965177672889152695340744428041) 422581747980045920374338666698831192687772622345056196, Q.mkFrac (-9192064266246634974902493571787007918778604831223843) 14324805016272743063536903955892582802975343130340888, Q.mkFrac (7673598707050810594911619608837166640886126262397007) 7162402508136371531768451977946291401487671565170444, Q.mkFrac (-55351799481887469404123597496723513309108615676991) 117416434559612648061777901277808055762092976478204, Q.mkFrac (2077450890704373502762069147840600155528159504468) 29354108639903162015444475319452013940523244119551]⟩
private def slowS11 : RPState := ⟨[Q.mkFrac (500159542454315485375) 685254564120395032318, Q.mkFrac (500159542454315485375) 685254564120395032318, Q.mkFrac (14408058611383085685758754454879441) 251969563298833612625177223601605912, Q.mkFrac (-1922694064273012323349309124706273547) 2855655050720114276418675200818200336, Q.mkFrac (-56743893160995691205086801286564957915) 52472661556982099829193156815034431174, Q.mkFrac (-132233558180687893767053049139123006729) 139927097485285599544515084840091816464, Q.mkFrac (-3585509912734357748249942199077866165235) 11217488981737062230151959301347360619864, Q.mkFrac (21885493021232260433835716101505560412539) 45671205139929467651332977155485682523732, Q.mkFrac (713241999940728687703415568280141516623749) 692679944622263592711883486858199518276602, Q.mkFrac (157645397747941349893150744388850738867895) 153928876582725242824862997079599892950356, Q.mkFrac (640381112604060266172337995434166852115307) 1437968492633559863351251795503097734143832, Q.mkFrac (-273316588713168263606413652737111022229829285) 681597065508307375228493351068468325984176368, Q.mkFrac (-29326695536072762087480652768076004774874151) 28399877729512807301187222961186180249340682, Q.mkFrac (-55451318452987496621759692680320908277511323) 52430543500639028863730257774497563537244336, Q.mkFrac (-120500278149842637560394465996497747842865) 284710553679326388984333062267530629066072, Q.mkFrac (188318648145875426264752537905926035144003) 371240231758337350342316640015505624174388, Q.mkFrac (6714570647319281084442909781186460523535) 5924046251462830058653988936417642938953, Q.mkFrac (23484895953409252810312119016856177241029) 23696185005851320234615955745670571755812, Q.mkFrac (250408393640774921039138558583351773333) 2256779524366792403296757690063863976744, Q.mkFrac (-49562430913300962258621470327573611205) 54820555247776333683322049151348922512, Q.mkFrac (-4577687562962040864109025282515832081) 3707504050467285548516126858435029726, Q.mkFrac (-5441816725534561597030799176338004640205) 10961500546924420244584251637453053601328, Q.mkFrac (560334935160632672957977856017368275413) 723872677627084355774431711907277124616, Q.mkFrac (39686895615169053617467497350884049062399) 29316843443896916408864484332244723546948, Q.mkFrac (112487994967964892690151318195739603225) 257165293367516810604074423967058978482, Q.mkFrac (-33876809150699347229939789690994291987877) 29316843443896916408864484332244723546948, Q.mkFrac (-637381156372655612263309974766378672025) 501142622972596861689991185166576470888, Q.mkFrac (1172448946978657285928431643187553589611) 1447745355254168711548863423814554249232, Q.mkFrac (6434328032846027711021216401767872191) 3943616282472009202160947583029960122, Q.mkFrac (-52548066680689097821776050236762534555) 27994121216421023068860811011930984528, Q.mkFrac (3969354519090093062165308001937507187) 5430553569305717589860976999582240168, Q.mkFrac (-207867555583632186042753249378754195) 2036457588489644096197866374843340063], [Q.mkFrac (7112847099471685511559766521400895145629) 696467428943720052892142495484124980237, Q.mkFrac (7112847099471685511559766521400895145629) 696467428943720052892142495484124980237, Q.mkFrac (111292672983395238498454291604407234341469451313708391) 15289107915559348417445421534942855225360117840469296, Q.mkFrac (90799180344761320110483069449325315826640277520410614711) 26121440873733146771205502692449868152527761330441792216, Q.mkFrac (-8297011546167961552711363758995474776709863012830857713) 1706600803750565589052092842573391385965147073588863758112, Q.mkFrac (-44490417148829879122436590638930818565692030658515883157) 20316676235125780822048724316349897451966036590343616168, Q.mkFrac (-1096746097044630857746610950887579471020113770563305615737539) 410437493302011024167028328638900628324617871198121733825936, Q.mkFrac (-3918874353713185083926963609721110201542286881948674635950517) 2274507775381977758925615321207240981965590702889591274952062, Q.mkFrac (-9737244693734225519632859282232408834183380750053975699099) 79325556217211833309276993093746835051784518142359990809864, Q.mkFrac (537031096891847066596521419363434891721262895836032585759) 442946541497416560213813822458878566168778243673040250686, Q.mkFrac (759476775345436460236654674997366545468016670829582210649801637) 461833388296607293526610653791794073671489464624819866495028208, Q.mkFrac (748526620757195240203131595937953993747899358186702560440942153) 692750082444910940289915980687691110507234196937229799742542312, Q.mkFrac (-38103036061337926822663019400358967082471101993558679969393647) 1187571569905561611925570252607470475155258623320965370987215392, Q.mkFrac (-8844372913454748042743040645942148960519878781360464327930398921) 9005751071783842223768907748939984436594044560183987396653050056, Q.mkFrac (-1299965249802779818000019470849184930863570857728392220291763287) 1077611239358750351562091525514186171900142084124579688488399152, Q.mkFrac (-2100542848025083247394436088637507453421838676901975552456403) 3395833737475053628872137160233779953466834298711910783051678, Q.mkFrac (18683573424017999590581978393638030129046174531470742655201) 55048976494023159130652679395887010390546452664022869836704, Q.mkFrac (400911354547149325196786459532953136488622917999620744937059) 409426762674297246034229303006909639779689241688670094410486, Q.mkFrac (207229920121894298983272214349761367241232102237828908797467) 247720394223104216087937057281491546757459036988102914265168, Q.mkFrac (13377569613536070414894633832511751486164961043293291097) 410490798032354797285086698791936105737983752204252169112, Q.mkFrac (-7085129348144328538822895357757467532204714209312783899) 9275495826255475654615241391673150532140878904268767776, Q.mkFrac (-1370207699308189075485157232394047860409321268224012822927261) 1637707050697188984136917212027638559118756966754680377641944, Q.mkFrac (-237187964646114942793047826366247056433092592320660831739) 2942869812573565110758162106069431373079527343674178576176, Q.mkFrac (45531758733997985001961283749324608176308261512260962991) 59952830688747176552165777311776645175915924254931706406, Q.mkFrac (250832972985088837922688769026078578283770857206144933981403) 357558682227688160957116695887435911829162572256412697005384, Q.mkFrac (-9002246735124649147509431874140961825119457749453386809229) 29796556852307346746426391323952992652430214354701058083782, Q.mkFrac (-44142874728597111745459117865522005089763449486799361905823) 49187966867301016851243566630017638664329242744268413344656, Q.mkFrac (32113798842802224077036524939305267577716497026460153423179) 357558682227688160957116695887435911829162572256412697005384, Q.mkFrac (6377441003416973500329018011469128407288374721427379491909) 6284772820072359389076752972283870389966448225473669501664, Q.mkFrac (-1711500577970019879545360955319157720721433342206095399543) 2020105549308972660774670598234101196774929786759393768392, Q.mkFrac (1126394252203851665798332467043487568711838800162799543) 4055079724273615244111081829844298153445827608081753968, Q.mkFrac (-140919213083980890536729735677128356346780087863458886) 4139560551862648895030062701299387698309282349916790509]⟩
private def slowS12 : RPState := ⟨[Q.mkFrac (238646449639293086338) 349289630032464517901, Q.mkFrac (238646449639293086338) 349289630032464517901, Q.mkFrac (-175363772423036462744944685073056233) 2312501289334098822654620123531131068, Q.mkFrac (-224610931445970704681137755900581208977) 275187653430757759895899794700204597092, Q.mkFrac (-14577005727307969890126837459653342649413) 13484195018107130234899089940310025257508, Q.mkFrac (-3123479940480866338969959739609399913471) 4494731672702376744966363313436675085836, Q.mkFrac (259050338344343841474850261916872441392949) 2161965934569843214328820753763040716287116, Q.mkFrac (21324595302475899727973799389718244872919) 24656274163761717330280668860442841302194, Q.mkFrac (21885469594106388878630351873976772565009977) 20538676378413510536123797160748886804727602, Q.mkFrac (271866999396594331458043247578385651331813161) 472389556703510742330847334697224396508734846, Q.mkFrac (-17001153742918636486367539628699716399632949) 55575241965118910862452627611438164295145276, Q.mkFrac (-943139976232340335366271387014728630656313253) 944779113407021484661694669394448793017469692, Q.mkFrac (-955670537274676989165237323720724396551750533) 944779113407021484661694669394448793017469692, Q.mkFrac (-21759405634869733247351225119636937343286141) 72675316415924729589361128414957599462882284, Q.mkFrac (12665905402556054141969600790614397958758453) 19281206396061662952279483048866301898315708, Q.mkFrac (15881630050121130086772582522097353342534714) 13893810491279727715613156902859541073786319, Q.mkFrac (217725092485659525173670591869314971891507) 295612989176164419481130997933181724974177, Q.mkFrac (-89185879014177814666051118485107466114718) 295612989176164419481130997933181724974177, Q.mkFrac (-190415629813373322430558497292389694731671) 168921708100665382560646284533246699985244, Q.mkFrac (-8515695083093892489381618496226378699591) 8890616215824493818981383396486668420276, Q.mkFrac (8728772550705589340260709074898510110179) 54182434673798330255301638435192337731116, Q.mkFrac (1142433109666351957931150436476558892363) 960745746976015892783869801627699531532, Q.mkFrac (51597137604626649377659541089673386320939) 54182434673798330255301638435192337731116, Q.mkFrac (-1701844069489810621435044777716830468423) 3533637043943369364476193810990804634638, Q.mkFrac (-6733826360060560697794167548905638563239) 4780803059452793846056026920752265093922, Q.mkFrac (-23806665539060983544438658916542980609801) 81273652010697495382952457652788506596674, Q.mkFrac (88028680703056849803730380593057809771) 58702529440734919019828427340403399492, Q.mkFrac (1627823304617121723945083313603054944957) 3187202039635195897370684613834843395948, Q.mkFrac (-37535637688059089144287293088089801041) 18741762253129827137772963830920905476, Q.mkFrac (3796203765519718518448772753471018358793) 2755039051210084589252625683145373104972, Q.mkFrac (-18568485577282093088783241543615297557) 45164574610001386709059437428612673852, Q.mkFrac (7984087460342166448844185910463166) 168524532126870845929326259061987589], [Q.mkFrac (1677614503562240218180199285812269866026250) 161571865858448135290188449484991165482277, Q.mkFrac (1677614503562240218180199285812269866026250) 161571865858448135290188449484991165482277, Q.mkFrac (51200832063080652280416150517635734252052377292652170403375) 7487900618696726090072543976525008978984782000798299842052, Q.mkFrac (316359335930870652875259175146487127850936959035943785983875) 127294310517844343531233247600925152642741294013571097314884, Q.mkFrac (-25267639241575427489456110684837375328249992317626655477625) 23273959758859600123247869897184076416023594800988745404587, Q.mkFrac (-48480496817488347376604995347504653678465913711267324050525) 17471768110292360876835935945225020950964491335196032964788, Q.mkFrac (-2418280159432454916763522717104344402919935157121541107672608625) 1000066534865024444229212137568734974212256519535285730871500332, Q.mkFrac (-2700607890928418420013549781383113652307883108745112222140268325) 3500232872027585554802242481490572409742897818373500058050251162, Q.mkFrac (474525463243603192942264148047885963580205603764128583560143725) 500033267432512222114606068784367487106128259767642865435750166, Q.mkFrac (2837455559459821716927697330428579183665525073582830284582299925) 1642966450135397301233705654577207457634421424950826557860321974, Q.mkFrac (365689923255902066245628989953032353576768887915028679850932045) 291158611416399521737618723595960815276986075307741415317019084, Q.mkFrac (13695591624582950746437332667843893559905893058587205492862275) 489394261742458770580252748171934136316636169134288761915840588, Q.mkFrac (-50352162078000540783164677369977226532449076885889125976544975) 48322542651041097095108989840506101695130041910318428172362411, Q.mkFrac (-7000394716685594475604670212839298463196351025822872226109106177425) 5681377984568203867666154153527983388499829287479958237080993386092, Q.mkFrac (-1495496585260211217288279926046785484528780014050906175896609471275) 3059203530152109774897159928822760286115292693258439050735919515588, Q.mkFrac (3570609328476811385803682990794751172995764690511792634847928310) 6426898172588465913649495648787311525452295574072350946924200663, Q.mkFrac (1356376570836539284216545151649230508877420798584350296381525) 1280960321408832709880810334104800742528734979136449438820908, Q.mkFrac (1460622709214530970305777717999692836983858360309988008110887950) 2324622743276679160256200553816687147504021803387871619100242793, Q.mkFrac (-426184118027553208919055117667269219897173167145153819964325) 1280960321408832709880810334104800742528734979136449438820908, Q.mkFrac (-28083106935082158768476611064649916006415425655531948765662675) 30298632908425247158201207698519674705934772261615202032519028, Q.mkFrac (-187428717250594265185389910388022710046997174338915654312652455) 332088963325239880036600079116669592500574543341124517014320399, Q.mkFrac (3667945406086399600284196540165806635749561827963758392606919325) 9298490973106716641024802215266748590016087213551486476400971172, Q.mkFrac (56135135883317098278514778389190001809734311440683643274975) 64100557511024442414052034766524073252053185994522900548052, Q.mkFrac (29610018005075877780782914572327718802172974041354019921061775) 123526352934994887992050703283289498019081636067588095277563922, Q.mkFrac (-1213221142813137618193162960946840932721357746527248236081475) 1634564216531123281558326886546363867927356242860333963975326, Q.mkFrac (-21800219278268551073650242135126417531292618529720627530533193) 37594976980215835475841518390566368962329193585787681171432498, Q.mkFrac (1585533755545916610522262608856868525029591247641480931941075) 2449797998710806321734033779836404995038995070753081981095852, Q.mkFrac (786250657622797733732403270940290004558905955809949100481275) 1319121999305818788626018189142679612713305038097813374436228, Q.mkFrac (-40652335533518991875328575168921547330630194611299606841675) 39126499979409879323653081881350666478784471469002939072261, Q.mkFrac (2261690922321172719872045882158323329245302445896874889575) 3945529409688391192301151114085781493658938299395254360228, Q.mkFrac (-3305586494288331674094971334578162644874412278763011545) 22440281018635881655777707908818429371763784238781975284, Q.mkFrac (4135490400775856523349080573550756484113709572463501150) 274893442478289550283276921883025759804106356925079197229]⟩
private def slowS13 : RPState := ⟨[Q.mkFrac (151066459203497651491) 238013799637830772559, Q.mkFrac (151066459203497651491) 238013799637830772559, Q.mkFrac (-123575053960904952849496147833489110209) 606679273927754989330007400069680761620, Q.mkFrac (-18992809159334320412604931047494484626629) 20627095313543669637220251602369145895080, Q.mkFrac (-505284038504109987238165675052850963094001) 505363835181819906111896164258044074429460, Q.mkFrac (-24974375844208266799272787142053239178199) 67381844690909320814919488567739209923928, Q.mkFrac (3283215043873501757383316099289077021331679) 6232820633909112175380052692515876917963340, Q.mkFrac (5182801151306057307472463097397902205503217) 4975781178330803837488277359571498379886700, Q.mkFrac (3793711765547423018406600090447644324032721) 4853425903453816857877909883516461534479650, Q.mkFrac (-1068021858428879515418029322930590583772821767) 13618713085091410103205415133147191065749897900, Q.mkFrac (-183205345202464290751325201265464587217323) 205147444228235446308735635055316578530540, Q.mkFrac (-2511028788987023969825619537211692840211613051) 2476129651834801836946439115117671102863617800, Q.mkFrac (-383926700075144559250287383483766385214104891) 1238064825917400918473219557558835551431808900, Q.mkFrac (5912152618899045011746892837290495557900579907) 8771374529380908202064504662027004415228747800, Q.mkFrac (40839285475870123577450459078248870993587698991) 36965078373819541708700412504256661464178294300, Q.mkFrac (425211944315892424345062649036671747769762233) 761045731225696446943832022146460677203670765, Q.mkFrac (-42962722938612953338446799378554282577411107) 80962311832520898611045959802814965659964975, Q.mkFrac (-1179133678631909646749219028837293166265681) 1024839390285074665962607086111581843797025, Q.mkFrac (-406164760766553667856982103564208174604197) 651608143521294958640208932014607369496700, Q.mkFrac (2952759481167021607123258904063851638018319) 4869913493685467585626824649793381393080600, Q.mkFrac (191343835885866352600978755596265498895203741) 157298205846040603015746436188326218996503380, Q.mkFrac (7679137561124288336332605434315097198761829) 20428338421563714677369667037444963506039400, Q.mkFrac (-1388299907824121752984701038761032517012659) 1349041216518358516430072351529384382474300, Q.mkFrac (-3204241505919383460972416809152986790349) 2982405047571905342144596208244770189700, Q.mkFrac (772549889230520267562304138316760159729559) 1309363533679583265946834929425578959460350, Q.mkFrac (2495288660841162392544092829145103893429645) 1780734405804233241687695504018787384866076, Q.mkFrac (-426174074808330585303423615404738549823833) 781023862194839141091094519306485695116700, Q.mkFrac (-139708708550424134360415510025126842223471) 91885160258216369540128766977233611190200, Q.mkFrac (3413591376476698361655545367268980574877) 1891098939939077823465119901468488365900, Q.mkFrac (-69551637940977175707669044640518050169483) 79426155477441268585535035861676511367800, Q.mkFrac (27163276881821631283223523249221043049) 130206812258100440304155796494551657980, Q.mkFrac (-3288779949898628802709433672275816099) 162758515322625550380194745618189572475], [Q.mkFrac (841810847622938861095741026462849882081180) 81148112090702296106064281577734371152689, Q.mkFrac (841810847622938861095741026462849882081180) 81148112090702296106064281577734371152689, Q.mkFrac (171263714094430611727206172290041413772483601661675470572787) 27578724594235900203369988795793582856342761963311560967336, Q.mkFrac (23615013464073622906827647326957406583472492327307787559665) 16744225646500367980617493197446103877065248334867733444454, Q.mkFrac (-115908592400691867885521563504310325516689141080747492236297759) 57432693967496262173518001667240136298333801788596325714477220, Q.mkFrac (-426914466282007240957718183892888789711762210468131674007299749) 143581734918740655433795004168100340745834504471490814286193050, Q.mkFrac (-7400856292194281624652892908809222717575701559274538211961751159) 4250019353594723400840332123375770086076701332356128102871314280, Q.mkFrac (22462503644237393854157202882174732537906688413222840773075173587) 70656571753512276538970521551122177681025159650420629710235599905, Q.mkFrac (13499701767120566132133982056136477642202111685382175640974620761) 8075036771829974461596631034413963163545732531476643395455497132, Q.mkFrac (1789337916262992563237449606865274352228614592263346752014845375119) 1160786535950558828854515711197007204759699051399767488096727712725, Q.mkFrac (1203147431832606511991126591513522006674965634426423173127406821077) 4221041948911123014016420767989117108217087459635518138533555319000, Q.mkFrac (-2293354904908609625466478802267701385072032066631914755984628144563) 2321573071901117657709031422394014409519398102799534976193455425450, Q.mkFrac (-108689490957318145170937983898548303616750570250575392756709084659) 84420838978222460280328415359782342164341749192710362770671106380, Q.mkFrac (-4249637191795243915915700709369951678599286342404801699350460127537) 8821977673224247099294319405097254756173712790638232909535130616710, Q.mkFrac (10934275149986134818938212434531349057663605422706349875729317869437) 16918861291114994437002804338542680354305750557388391881300250497800, Q.mkFrac (95953512626741657231122514280168231105440075853534632932820676144) 88859565604595559017871871525959455642362135280401217863971903875, Q.mkFrac (5375889516936815755507749626642488456215310844927182353745182147) 11622393351194581515439456432510710435641542442050237678064858200, Q.mkFrac (-10533827989428153541113153252902162167445004503032842315712425456) 18770165262179249147434722138504797353561091043911133850074745993, Q.mkFrac (-5901698832913595970605731438148362414119092274236998578928120077) 6309299247791344251238562063362957093633980182827271882378065880, Q.mkFrac (-39418363740950267522288210907349061712532293384886924906719762243) 149845857135044425966915849004870230973807029342147707206479064650, Q.mkFrac (12973963693057094555043586709550050338234152158610116326862114391) 18883466058530431737861893499501808202777757589447820774723084500, Q.mkFrac (63639866690898348925882582965272912526117858528900198988369889463) 85318933009905677942885100629567260698004959290505153863976118150, Q.mkFrac (-22120969717480459150574030229253039179486733867728685893990657) 106512499714451690437989627683386564639302545291026436941834280, Q.mkFrac (-449350345345163422196389964476431258853415817759142070787581319) 528931390627447599106834855654999190311081957865665374358881595, Q.mkFrac (-537160645606104352120479989661503674514255761571991347470252971) 5059343736436455295804507314960861820366870901323755754737128300, Q.mkFrac (27110686100368815193603522581147824189268974078888118350752382097) 31620898352727845598778170718505386377292943133273473467107051875, Q.mkFrac (32702112590388756264125857827198946883755602601395988681655793) 532562498572258452189948138416932823196512726455132184709171400, Q.mkFrac (-25600283571416845602227247796141358084814289742348174607704961) 26628124928612922609497406920846641159825636322756609235458570, Q.mkFrac (5247742325894447581683118575938514054797924865322242560365413) 6318538118653913839541757574438186037924727263026992021973220, Q.mkFrac (-762745127097723241737439589801318301436601701585654585783683) 2256620756662112085550627705156495013544545451081068579276150, Q.mkFrac (52122250122822982388068292923881568494596960910677699356881) 739875657922003962475615641034916397883457524944612648943000, Q.mkFrac (-112750496566649264280135490054829174407022921016156522636) 18496891448050099061890391025872909947086438123615316223575]⟩
private def slowS14 : RPState := ⟨[Q.mkFrac (12697447025633163247054) 21708114115612989414001, Q.mkFrac (12697447025633163247054) 21708114115612989414001, Q.mkFrac (-3565724839988566702663557432806573674463) 11043255985025275092891372748616725149240, Q.mkFrac (-13137546107795548067065587281401846986479) 13382740937676211884658520991546573549330, Q.mkFrac (-5630881558441815095146093685277128118236801) 6664604986962753518559943453790193627566340, Q.mkFrac (-250985543525322346513910621028696032660393) 17994433464799434500111847325233522794429118, Q.mkFrac (14182714745816070173432182721230243145525459) 17137555680761366190582711738317640756599160, Q.mkFrac (590289700148228686511646367854294480472382962) 610525421127123670539509105677565951953845075, Q.mkFrac (327533203771267572705081202256837371271833291) 1221050842254247341079018211355131903907690150, Q.mkFrac (-7400206612909352531784812985650986224313484536) 10921621422385212328540107334898679807174339675, Q.mkFrac (-2944744279519470112968312541129728425232339937) 2859479063315401046017773556773472531332918024, Q.mkFrac (-7872959139418415565204228336158560004965746377) 17871744145721256537611084729834203320830737650, Q.mkFrac (6904833290276900779529363271028153007521754251) 11914496097147504358407389819889468880553825100, Q.mkFrac (568109442567859676973426601109746079559118479457) 533599218065106088051530958362192642007660595550, Q.mkFrac (1060734711730740494755092598849211587543204454531) 2134396872260424352206123833448770568030642382200, Q.mkFrac (-127048944606389246012035548342288962419924075) 209254595319649446294718022887134369414768861, Q.mkFrac (-1978999375984223434226236371064046716681868657) 1800961681029769824667655115012222031848420525, Q.mkFrac (-40899307244457084834319011491690960406996135181) 109858662542815959304726962015745543942753652025, Q.mkFrac (11592243311957669204265452228923326243895066831) 13950306354643296419647868192475624627651257400, Q.mkFrac (1754467217155775049470912883359738003595642551) 1652009963049864049695142285951060811169227850, Q.mkFrac (-82402973882337148801679730161450768135426401) 805432781985065793285329748471234176615336748, Q.mkFrac (-19444905202343941989363496523289287186460745051) 16169673274700184486410029041278564909323048350, Q.mkFrac (-2001696610824904759524254151384239721389569877) 3661058099932117242206044311232882620978803400, Q.mkFrac (21531275445542628251827071432898579488330688) 19897054890935419794598066908874362070536975, Q.mkFrac (40615320504489672646845952499732081963180249) 45972190752572248475190054136485968984893650, Q.mkFrac (-3862310021287304925514522059555010381147198) 3300954024528958169202171100291943346784167, Q.mkFrac (-1578751538019380873751587160408476495416749271) 2119559952592278403382446706503247833198254600, Q.mkFrac (36163093423105655711950508844532254046976839) 19625555116595170401689321356511554011094950, Q.mkFrac (-23700188410027927848722639789230387983972479) 17962372479595579689681751750027524010154700, Q.mkFrac (4386107568829161768719219013994814509034311) 8981186239797789844840875875013762005077350, Q.mkFrac (-750884905356344096857241595643607006785) 7852403269768559427183279453563944922472, Q.mkFrac (581794996385381000597297166575153035372) 73616280654080244629843244877161983648175], [Q.mkFrac (273716876814189538723560638469863686638473877218) 26860806452019127526994376379784715494365196057, Q.mkFrac (273716876814189538723560638469863686638473877218) 26860806452019127526994376379784715494365196057, Q.mkFrac (658155252717405229382245062231152269905548602701859714511370381853) 121272534099571172906446138511145178670093066473851837738118861785, Q.mkFrac (117943435465552168236462871731761698610160757433913838031872019801) 363817602298713518719338415533435536010279199421555513214356585355, Q.mkFrac (-658159051922164152544225732044933055783636487444198832970239315857) 242545068199142345812892277022290357340186132947703675476237723570, Q.mkFrac (-45300865622533078361265352402232730744791002182000258442835531200973) 16371792103442108342370228699004599120462563973969998094646046340975, Q.mkFrac (-1101292874858549180976637416939615468499822970493132441708293349967) 1403296466009323572203162459914679924611076912054571265255375400655, Q.mkFrac (392318862064435801646252267842267138049841415539611211471067373860799) 311064049965400058505034345281087383288788715505429963798274880478525, Q.mkFrac (322827018778827483302666802855292007008082085475278374381891320472197) 177750885694514319145733911589192790450736408860245693599014217416300, Q.mkFrac (2098902489561969410680892819471888913857669200823811435478026679169777) 2799576449688600526545309107529786449599098439548869674184473924306725, Q.mkFrac (-108292422703253112115175566037472073577879621416140110215604534251249) 141392749984272753865924702400494265131267597957013619908306763853875, Q.mkFrac (-421551520973093788033342710519707969650335391402578663530631937346573) 311064049965400058505034345281087383288788715505429963798274880478525, Q.mkFrac (-1761606044095590713264310856748007899308017384840683800018384234529) 2875784745442835671849315981027002002669849449973158371016408756350, Q.mkFrac (522335553210210196897924235765588418872738422566131748511610237866697) 844316707048943015942236080048665754640997942086167044595317532727425, Q.mkFrac (6473893444471752612772785767119808056895877195148031717930133212997457) 5910216949342601111595652560340660282486985594603169312167222729091975, Q.mkFrac (114386395987687506189522718664715413601439997134482395795810523976516897) 291289263931885340500071447616789685351144290019727630385384548790961625, Q.mkFrac (-38380954319377695136745951470217734073033033933951825402407839509032147) 57235785193633610764926319531720078525137123652999113338882578008048600, Q.mkFrac (-2061127725042686148885863922277353599623365305538368606225951428032457589) 2310894827192957034633900151093198170452411367489839201057384087074962225, Q.mkFrac (-6140941290500652923504607501078782974993582933366115617373693596384171) 174773558359131204300042868570073811210686574011836578231230729274576975, Q.mkFrac (301979647594037750228688449737536874825704492505484145481628236799392129) 368966400980388097966757166981266934778116100691654998488153761801884725, Q.mkFrac (103669622821833969816936351447612286781833478827886506194394652219087207) 194192842621256893666714298411193123567429526679818420256923032527307750, Q.mkFrac (-2711132288205405985494194610471311356860121379137376919869613645990283) 5296168435125188009092208138487085188202623454904138734279719068926575, Q.mkFrac (-171712180768695318971048407303075066170703148054182379665922583917) 232340894008514965921338938767414990927877779255833766354701466275, Q.mkFrac (226404240657313802002436458335036341623542240047803750784017110859787) 766112415143895120812080422548446285085914084671667867222852443932775, Q.mkFrac (3452245965758916242287289140711986937458804010850572539647531490169019) 4396819078217137215095418077234561288319159094637398194496370547788100, Q.mkFrac (-3446057835374695237061093628028330518262759221402653973165248384125247) 9160039746285702531448787660905336017331581447161246238534105307891875, Q.mkFrac (-13267447141893031352981088448894290082057499675251447253477287196773) 19284294202706742171471131917695444247013855678234202607440221700825, Q.mkFrac (495929675414861174228707342711976912508918097290056079955954369593043) 520675943473082038629720561777776994669374103312323470400885985922275, Q.mkFrac (-359818284377597898207065803237856155345713453381848694120058903127) 653704888227347192253258709074421838881825616211328901947126159350, Q.mkFrac (57330546525822648167070524796029713600967026293923684225616394957) 326852444113673596126629354537210919440912808105664450973563079675, Q.mkFrac (-2443051979162657275518874254091918464016859168233917664076469671) 80373551831231212162285906853412521173994952812868307616449937625, Q.mkFrac (12104201010397702793085978859067924443464665465489274442065848) 5358236788748747477485727123560834744932996854191220507763329175]⟩
private def slowS15 : RPState := ⟨[Q.mkFrac (744558513931792070239) 1392874665167614372088, Q.mkFrac (744558513931792070239) 1392874665167614372088, Q.mkFrac (-486406469216508023399727723822763974599) 1130681410398663266581410186385722852168, Q.mkFrac (-1110503808435367980347167660057231877396209) 1114851870653081980849270443776322732237648, Q.mkFrac (-175669686089400834080004741054573818616511) 278712967663270495212317610944080683059412, Q.mkFrac (9872440316172838227961158474833529249433507) 30101000507633213482930301981960713770416496, Q.mkFrac (2079612679982096016528726787332936754089323) 2150071464830943820209307284425765269315464, Q.mkFrac (270185544648468693330025133160705740923859981) 408513578317879325839768384040895401169938160, Q.mkFrac (-5213641420473166571280372061126695308484301) 17021399096578305243323682668370641715414090, Q.mkFrac (-21435606238090428296542365349371849075269011879) 21923562036392857153400903276861386529453347920, Q.mkFrac (-7138790926208040906240900990883698795991547027) 10961781018196428576700451638430693264726673960, Q.mkFrac (342749028371516584702855442559323525534101183) 926347691678571429016939575078650135047324560, Q.mkFrac (3339642345880937160001910601576528953458506817) 3288534305458928573010135491529207979418002188, Q.mkFrac (19561819112629038299394698464487801714777141599) 35704086744982653078395756765174258062252595184, Q.mkFrac (-50363506301517039232219199168591853079256001943) 89260216862456632695989391912935645155631487960, Q.mkFrac (-4286140643224297453227575602835176655293168241923) 4105969975673005104015512027995039677159048446160, Q.mkFrac (-449672334953208696926263214798467410749276109421) 1796361864356939733006786512247829858757083695195, Q.mkFrac (508227562702006506611504174226988318220836025563) 563564506464922269178599690116966230198300767120, Q.mkFrac (607162079580749991840436027261445014548560305009) 684328329278834184002585337999173279526508074360, Q.mkFrac (-28698824720743559358321319850418005560266489319) 72034560976719387789745825052544555739632428880, Q.mkFrac (-1188484061193940161475565637942063709255531558997) 1026492493918251276003878006998759919289762111540, Q.mkFrac (-355978778744601017736891533214273182955141158873) 4105969975673005104015512027995039677159048446160, Q.mkFrac (47308706393639270513041996142168784048513282301) 38735565808235897207693509698066412048670268360, Q.mkFrac (1042163986111693912486536433412416110679442059) 3368310070281382365886392147657948873797414640, Q.mkFrac (-2618487700381305609398244973341138678206163133) 1936778290411794860384675484903320602433513418, Q.mkFrac (-121555358335175543830694687025896228024692145) 15494226323294358883077403879226564819468107344, Q.mkFrac (23467912631832814611450179359639894537368235) 15101585110423351737892206509967412104744744, Q.mkFrac (-720098090725790295151167196443629634494622077) 453047553312700552136766195299022363142342320, Q.mkFrac (1561864256247777929660046975145095148629073) 1919693022511443017528670319063654081111620, Q.mkFrac (-573780667673355281930029635450157371653741) 2383067200359032711414901085734191273104080, Q.mkFrac (283919717310867168025045215268195252807) 7170465740860339139970131924288394575640, Q.mkFrac (-400404812106836115063662843449960747763) 141616698381991698014410105504695792868890], [Q.mkFrac (72819624739220624912561521430825137805679647) 7396630612800839052250455500312357832641524, Q.mkFrac (72819624739220624912561521430825137805679647) 7396630612800839052250455500312357832641524, Q.mkFrac (108757989487363628471848501298937267381624043376814337699361537) 24017186736534332044974737183025978343619601962750509484673456, Q.mkFrac (-4143605267633482509546419379950603554478488114584874142348222537) 5920236530555712849086272715615903661702231883818000587972006904, Q.mkFrac (-73637503689295821236610342365697694601495345186829041574295939763) 23680946122222851396345090862463614646808927535272002351888027616, Q.mkFrac (-3951510775363242137315608358168114351831451363237922907661871085) 1796026812640497156464374868782352796246744504079618155901620072, Q.mkFrac (672146201123251067589741470344831164754191277650092979742491083) 2686493887815197427316459887758477291864878333833378418071330864, Q.mkFrac (27542007020901329602892034124724550059455336992840761067333477377131) 15185406700875403457906289515554792892266224781993171508148197708760, Q.mkFrac (7827442022090789817888834492277254328889799301446013060843652665933) 5784916838428725126821443624973254435149038012187874860246932460480, Q.mkFrac (-1929182640018207625508340456812279100230948148139002876662109833137) 6589893473964797727015936959580381821172135282751753673347331081160, Q.mkFrac (-62914982557071360175959818527128086292103158229799360798880256465127) 46568580549351237270912621181034698202949755998112392624987806306864, Q.mkFrac (-17836951026616443093497270010215279082354032776414984241984255128303) 20544962007066722325402626991632955089536657057990761452200502782440, Q.mkFrac (127373029752655310518963548285520569205637424918224884055434210039517) 279411483296107423625475727086208189217698535988674355749926837841184, Q.mkFrac (211049248867427081875662544767764724303880113952784564634165114716999) 189600649379501466031572814808498414112009720849457598544593211392232, Q.mkFrac (73344295365803081078575776487640180147361210159330347485436616397657) 168000575399558261040634139703732771997983296955215593647107908828560, Q.mkFrac (-2987564003459123813908258010034544474319609723410376834824235089376551) 4360814935728533718726174740595463524576223579537524766525643862021336, Q.mkFrac (-2107508916336707699146335532708587186459080009645918651486746166054673653) 2442056364007978882486657854733459573762685204541013869254360562731948160, Q.mkFrac (75155248997571662638779990125738261120416463504749185343781036285524571) 864894962252825854214024656884766932374284343274942412027586032634231640, Q.mkFrac (37290851853404001495174986446569957776050322421520223184443727537963419) 43608149357285337187261747405954635245762235795375247665256438620213360, Q.mkFrac (48247198880056285219964033589782554862369208831207448076424923621901433) 138092472964736901092995533452189678278247080018688284273312055630675640, Q.mkFrac (-58439439369046859365005069047194951053260248539247500801458738822956057) 87216298714570674374523494811909270491524471590750495330512877240426720, Q.mkFrac (-12088331733415327482032958800908163133106008643701240261861030409379809) 21804074678642668593630873702977317622881117897687623832628219310106680, Q.mkFrac (449310557616710355332317469442959220518700245332364102324069790512477) 822795270892176173344561271810464815957778033875004672929366766419120, Q.mkFrac (322498922760853349042306058576920331193688295919912484142977906017339) 556596800897648587850732625048255610794967493503679631687512812577640, Q.mkFrac (-417716556664555837029327307978812141028045182414860321881726822703855) 658236216713740938675649017448371852766222427100003738343493413135296, Q.mkFrac (-723177430585494820440707003365940838031541432329399982413308949447897) 2056988177230440433361403179526162039894445084687511682323416916047800, Q.mkFrac (890552014597095682536209261200578988252298702877743371959097307041) 962333650166287922040422540129198615155295946052637044361832475344, Q.mkFrac (-46718272762816309046667122366616051195923460343243146835861898392807) 64957521386224434737728521458720906522982476358553000494423692085720, Q.mkFrac (331217998761854122540438447041307138599590845258586468816726253) 1066061427014830976005785465967872621197846400855917851292602720, Q.mkFrac (-856906302889535110926359882146722543893708312536388890914607241773) 10642757741245811341209757753123764345573400081344841888916876104440, Q.mkFrac (142269513043341775648737781121628155342680682307129702780612737) 12032512991798543065245627759325906552372413885070482633032081520, Q.mkFrac (-574119825827612711616142171859010025970824908482049070180519) 752032061987408941577851734957869159523275867816905164564505095]⟩
private def slowS16 : RPState := ⟨[Q.mkFrac (2691254819006193087686) 5557822959715839592891, Q.mkFrac (2691254819006193087686) 5557822959715839592891, Q.mkFrac (-4380151147341026161575485469791252687305) 8378730731675882853818203968731104866159, Q.mkFrac (-3981609971856632739026233777246173415586965) 4130714250716210246932374556584434699016387, Q.mkFrac (-1553105999990771860177775746055537937777097) 4130714250716210246932374556584434699016387, Q.mkFrac (67933873491684924528245708628728514585471433) 111529284769337676667174113027779736873442449, Q.mkFrac (7903074374319170702482177505623184861619157) 8579175751487513589782624079059979759495573, Q.mkFrac (33765023315542984084136423112189152531529931) 163004339278262758205869857502139615430415887, Q.mkFrac (-528998297074292653422410560081975216585701985) 706352136872471952225436049175938333531802177, Q.mkFrac (-69577348160202115511366575685747611571010143497) 81230495740334274505925145655232908356157250355, Q.mkFrac (3191698830336669404364483061998067004478737999) 81230495740334274505925145655232908356157250355, Q.mkFrac (221013620352034484482034457476376239316298623389) 243691487221002823517775436965698725068471751065, Q.mkFrac (2549461014643652646267155042553403638944858041) 3749099803400043438735006722549211154899565401, Q.mkFrac (-26283525230344294369133167842333872464185049) 63544064464407515910762825805918833133890939, Q.mkFrac (-18775303412351731968685548416968657083000223943) 18745499017000217193675033612746055774497827005, Q.mkFrac (-1434887054181887107947517330822184452097142906811) 5604904206083064940908835050211070676574850274495, Q.mkFrac (80756232933894627889635233238953599303062382328) 91883675509558441654243197544443781583194266795, Q.mkFrac (17000493508162816447664933995409787268550620655) 21980016494443391925132686471415963437548432449, Q.mkFrac (-197627795771618318518669578150238244637164785709) 373660280405537662727255670014071378438323351633, Q.mkFrac (-7889744801429364366897241094021587218755014327) 7563973287561491148325013563037882154621930195, Q.mkFrac (91447645960145475801089499468464864539474448293) 431146477391004995454525773093159282813450021115, Q.mkFrac (6518298127009383309386804046749444619677074420813) 5604904206083064940908835050211070676574850274495, Q.mkFrac (-2740721713437094965031275351216910450791251075) 21150581909747414871354094529098379911603208583, Q.mkFrac (-19595597961944014177786449808854038094455243) 15586279962967881261130504442961223221520419, Q.mkFrac (10920514695795170112996691498316899469039615887) 21150581909747414871354094529098379911603208583, Q.mkFrac (29745609658512375656856361624730461615881745) 26671603921497370581783221348169457643888031, Q.mkFrac (-99031607357413250861466098117382832214134633) 60258068118938503906991722305123589491747033, Q.mkFrac (197114818561822387103808974708240629602100613) 180774204356815511720975166915370768475241099, Q.mkFrac (-17183700126867643255049236868708205834057865) 39831604349806807667333511354234237121663293, Q.mkFrac (6509880846627257069456580473713857718045699) 61807661922114011897586483135880712774994765, Q.mkFrac (-434729341894914382524775385998544107185877) 29383970421988628607049311654762961811063085, Q.mkFrac (874383139783178800433089844649970559966) 947870013612536406679010053379450381002035], [Q.mkFrac (121203754945824437914692474501937548895728774) 12953617699034805054589118702966083355825563, Q.mkFrac (121203754945824437914692474501937548895728774) 12953617699034805054589118702966083355825563, Q.mkFrac (23162372641829011676653435249131040374892398833485611892391517) 6509435768163483086848049266746080435636484196713672460617029, Q.mkFrac (-5117553281029206359010629137465814049436367707664425300753616359) 3209151833704597161816088288505817654768786708979840523084195297, Q.mkFrac (-192452552664515454253307278948516574041738692747062899094721207) 60550034598199946449360156386902219901297862433581896661965949, Q.mkFrac (-39675873187534890206842284295354015149768537424358711310578018719) 28882366503341374456344794596552358892919080380818564707757757673, Q.mkFrac (7642767287937425367971579977945463403332256158857590943045751591) 6665161500771086413002644906896698206058249318650438009482559463, Q.mkFrac (5324884987729731160003199416796579095748797902994017807456199271) 2891280103074215567284252356872996938701067056035578131967320315, Q.mkFrac (1290996154608649538852512099917045097642175729969307743240883260809) 2743824817817430573352755486672474094827312636177763647236986978935, Q.mkFrac (-21942789387394625398477864995007594827403975876103399839000804314871) 19585232320283038920138633991075935780319093644441278447519182918605, Q.mkFrac (-74358684685200175928521971934116213979546555248643246416058871502491) 63107970809800903187113376193466904181028190632088563886450700515505, Q.mkFrac (7857325663085717733424268344025658269807981494662545258041855324949) 63107970809800903187113376193466904181028190632088563886450700515505, Q.mkFrac (3177300696012052636811739357265813989035629849168753916290037804723) 2912675575836964762482155824313857116047454952250241410143878485331, Q.mkFrac (7441033687899887397642905146073769072983469219188731064478532531697) 12621594161960180637422675238693380836205638126417712777290140103101, Q.mkFrac (-2952196958241713864902998446638603348668353149069102170877652815663) 4854459293061607937470259707189761860079091587083735683573130808885, Q.mkFrac (-3803296951023045089971080812659037717322899054643199381306281732067721) 4354449985876262319910822957349216388490945153614110908165098335569845, Q.mkFrac (146796070915454795710614467122982428616765170291477796106938179202888) 1451483328625420773303607652449738796163648384538036969388366111856615, Q.mkFrac (21017468455953047193353209403684824782760701264885295214337184098935033) 24675216586632153146161330091645559534782022537146628479602223901562455, Q.mkFrac (3158336142903097624233298173691086802819108586623432004445368451207421) 13063349957628786959732468872047649165472835460842332724495295006709535, Q.mkFrac (-1544794913125804083832961102147781691333489212375899778814467700633381) 2121398711067922668674503492041925932854563023555592493721458163482745, Q.mkFrac (-1508322408705699056766423040781506983497959041311699889933305373439) 3850088404841964915924688733288431820062727810445721404213172710495, Q.mkFrac (2888388037047863835501636554375046705154018543214947168265089279004879) 4354449985876262319910822957349216388490945153614110908165098335569845, Q.mkFrac (9929163466478502086794813612655704736491930481280989374147099620937) 27386477898592844779313351933013939550257516689396923950723888902955, Q.mkFrac (-463002396182878967010064093875837753357461226255154997925064906743349) 629888991667635429924207094459320609655922883856129250866649444767965, Q.mkFrac (-913515748669010376865497008936391843263223502966369919236232386363) 16431886739155706867588011159808363730154510013638154370434333341773, Q.mkFrac (8409858473199242729442448686476562371859215368763695122149313999997) 10533260730228017222812827666543822903945198726691124596432264962675, Q.mkFrac (-4433639897286917440605276667199821475701258977033059230191540721375) 5477295579718568955862670386602787910051503337879384790144777780591, Q.mkFrac (25153356445336073323649676910582190157676282270808941169855274685187) 56879607943231293003189269399336643681304073124132072820734230798445, Q.mkFrac (-70278662062613650129921860840339831994587281246001836401866401933) 464177591501573640327344948017185416106059604905032609334303201745, Q.mkFrac (441019712884979372392053089812590320027530104644711702129965192099) 13461150153545635569493003492498377067075728542245945670694792850605, Q.mkFrac (-94485177032692076904592270793848775222349894361408385201567783) 22828406139421654442328440066418954890461947782214718491850977135, Q.mkFrac (55306481502324457423994012930741029782576349333353814555547566) 235893530107357095904060547352995867201440127082885424415793430395]⟩
private def slowS17 : RPState := ⟨[Q.mkFrac (406911009412841472026) 936370346815303899197, Q.mkFrac (406911009412841472026) 936370346815303899197, Q.mkFrac (-2402317823997198429854868620850181998101) 4015102352971835684226459312811861522083, Q.mkFrac (-2859751911677492929437701001236728543300489) 3221450454534402830644362521979383561217927, Q.mkFrac (-1024914006672169602883372762404038893425343) 9664351363603208491933087565938150683653781, Q.mkFrac (206507304098847531025074228414000386333978279) 260937486817286629282193364280330068458652087, Q.mkFrac (61065858742208148204812613794242425184018013) 86979162272428876427397788093443356152884029, Q.mkFrac (-6739559986072969155282866747622674349493615099) 24789061247642229781808369606631356503571948265, Q.mkFrac (-369298272068955023372001845647739594009826749) 406378053240036553800137206666087811533966365, Q.mkFrac (-23745668738266301942312981231947986329929550861) 63349823188419031664621388994724577731350534455, Q.mkFrac (5191698121836921597917275843590886728765272707) 7810252173914675136734143848664673966878833015, Q.mkFrac (1863626013046663366678492193806819403719439567) 2253551022512929980164397236966486954870177115, Q.mkFrac (-80073668588628001465663314577858890776753671) 520683478260978342448942923244311597791922201, Q.mkFrac (-4672678102672260211372789259506193457815413247) 4957812249528445956361673921326271300714389653, Q.mkFrac (-151638915262452937544205329755955334879880663) 411065903890246059828112834140245998256780685, Q.mkFrac (3440701674983849198139077640939418204702398234169) 4371137800000913184858875840635995863463186877395, Q.mkFrac (9723169294483450222057918266612571404519834585512) 13113413400002739554576627521907987590389560632185, Q.mkFrac (-6991801884225831480054265698776865205950611842529) 13113413400002739554576627521907987590389560632185, Q.mkFrac (-1376467205158846762672818991047786162025457567021) 1457045933333637728286291946878665287821062292465, Q.mkFrac (243156096092872826768014597034217223815967741553) 690179652631723134451401448521473031073134770115, Q.mkFrac (13689148788787810631068516964348622416627203438567) 13113413400002739554576627521907987590389560632185, Q.mkFrac (-1703735973707650810777855987696200314761370533471) 4371137800000913184858875840635995863463186877395, Q.mkFrac (-23865681802265161656799663408681783576210635067) 22492990394515848292584266761420218851440069695, Q.mkFrac (8678857673146617436585898269731560461696073981) 10757517145203231792105518885896626407210468115, Q.mkFrac (595809910517422367029464378881577368732915825) 868150506454997653397989243423236517073125497, Q.mkFrac (-75884652795629909249378339104558829736926017145) 49484578867934866243685386875124481473168153329, Q.mkFrac (62403935973687471696496807751139138767172595871) 49484578867934866243685386875124481473168153329, Q.mkFrac (-196173658746874157183946823824596007266296691) 315993479361014471543329418104243176712440315, Q.mkFrac (28728373568841418404446367140442106595952977) 144607185470294758163896513369738402902303195, Q.mkFrac (-5918652645198645742832360604684884044485299) 144607185470294758163896513369738402902303195, Q.mkFrac (126889943648407181301054454891955217317) 25490425783588006022192228692003949039715, Q.mkFrac (-234995114218104411155416747224332486) 859227835401842899624457146921481428305], [Q.mkFrac (529288639671131537517709752311356061553401600) 60498470421255862847567384593518403669891821, Q.mkFrac (529288639671131537517709752311356061553401600) 60498470421255862847567384593518403669891821, Q.mkFrac (55195580878198313984129808262547546054037105361480731463859128840) 21531359676816010791921977968086995669377004458211498555343519177, Q.mkFrac (-4317266369653875934459442972703879618367890564359426633571843183680) 1873228291882992938897212083223568623235799387864400374314886168399, Q.mkFrac (-1829720837832836664528171788683653448511546625829007720183518559000) 624409430627664312965737361074522874411933129288133458104962056133, Q.mkFrac (-7236645430114891290649297005954754080357336907171280713773353193920) 16859054626946936450074908749012117609122194490779603368833975515591, Q.mkFrac (87042668454813460429194772462536692487190023109793380252608035871400) 50577163880840809350224726247036352827366583472338810106501926546773, Q.mkFrac (437120445284851313240088510592113575949843769691766602840597835557888) 320322037911991792551423266231230234573321695324812464007845534796229, Q.mkFrac (-157172218323460345284883134501074270526355986075807121971322729073768) 320322037911991792551423266231230234573321695324812464007845534796229, Q.mkFrac (-90865157187879494944314744281842433366417802910486502938674241918035200) 66306661847782301058144616109864658556677590932236180049624025702819403, Q.mkFrac (-2816311975439996525060459348136768605057292210402150303443568087980168) 7367406871975811228682735123318295395186398992470686672180447300313267, Q.mkFrac (75985041011456051485966181253301528401453591439142630065968987946901440) 81041475591733923515510086356501249347050388917177553393984920303445937, Q.mkFrac (18024929513518200730853317161054006886288181296249284921429775904935336) 22102220615927433686048205369954886185559196977412060016541341900939801, Q.mkFrac (-3084193740828450339035022373420305110331246917448425647565405633736512) 7367406871975811228682735123318295395186398992470686672180447300313267, Q.mkFrac (-6698997922010639894015553386282257912920202252804196421884917871458120) 7367406871975811228682735123318295395186398992470686672180447300313267, Q.mkFrac (5606905810616633169273965641475397782359751220449640392664728104074880) 508351074166330974779108723508962382267861530480477380380450863721615423, Q.mkFrac (2309342550117060478794968867192185228215073255158648188454233429413040) 2777874722220387840322998489120013017857166833226652351805742424708281, Q.mkFrac (37903053659884296510532089100188568708187946647825214612534447465960832) 169450358055443658259702907836320794089287176826825793460150287907205141, Q.mkFrac (-18247242652641674552062150337752702404155688217202030165006791709418728) 25000872499983490562906986402080117160714501499039871166251681822374529, Q.mkFrac (-948974767634632625769953464490765392221583483242952685023497100750869952) 3219556803053429506934355248890095087696456359709690075742855470236897679, Q.mkFrac (589510187362522689644121903005582554934309169586113568358254101834628952) 847251790277218291298514539181603970446435884134128967300751439536025705, Q.mkFrac (101488768353202601612223386743589772819882776480563407182683328575738304) 508351074166330974779108723508962382267861530480477380380450863721615423, Q.mkFrac (-25985137300131798723512285870389342972886084629070031774553100356836280) 35168942237922268695410037475462806320418093303680825057767040886401067, Q.mkFrac (11296184990230088616157602739375935873688911228806106438650668338709760) 73535061042928379999493714721422231397237831453150816029876540035202231, Q.mkFrac (6108826907540960613404683824482991809572738384323847194208888603936216) 9591529701251527826020919311489856269204934537367497743027374787200291, Q.mkFrac (-65865761684193443706291443932142313203128386698797628586430165132106752) 79929414177096065216840994262415468910041121144729147858561456560002425, Q.mkFrac (1732260369034503659311241730324449383588106922557025394528709331275128) 3197176567083842608673639770496618756401644845789165914342458262400097, Q.mkFrac (-678285334446062078188466574134063630865061107602603894279342577627200) 2976681631422887946006492200117541600787738304700257920249874933958711, Q.mkFrac (119832555765498229779394187892685975748550812347889398443092809160) 1868601149669107310738538732026077589948360517702610119428672274927, Q.mkFrac (-640362634087644030988407925419393929845553736114740809767994220224) 54189433340404112011417623228756250108502455013375693463431495972883, Q.mkFrac (19271538922566728915999619926806507759279300977251304076598248) 14822325354329248895334786346055612823493076555018060175267098955, Q.mkFrac (-1996130036913226156405985881578888743222959598806150914337024) 30632805732280447717025225115181599835219024880370657695552004507]⟩
private def slowS18 : RPState := ⟨[Q.mkFrac (2789025666623061349852) 7223553295869517338143, Q.mkFrac (2789025666623061349852) 7223553295869517338143, Q.mkFrac (-3742701131108965701530553871719989291272231) 5713015848905037727620198931665528832045980, Q.mkFrac (-64020026784494905452137417740302833939555473) 82838729809123047050492884509150168064666710, Q.mkFrac (62368212874580677373506474263649820592382568) 405909776064702930547415134094835823516866879, Q.mkFrac (2072199911271813221556996740646951855054149963) 2435458656388217583284490804569014941101201274, Q.mkFrac (21062126859783283196292507687526664901735425) 58685750756342592368300983242626866050631356, Q.mkFrac (-53070820637923616263362478838555500596439977827) 82631632984600239432866652297877292644505043225, Q.mkFrac (-14656243173870858616628825911256420254415335999) 19945566582489712966554019520177277534880527675, Q.mkFrac (638601032352571112738466704086256974035229432471) 2660738582104127709738306203991648823153062391845, Q.mkFrac (848020606083657125309181730219206539685181903109) 967541302583319167177565892360599572055659051580, Q.mkFrac (19211516333178846401259047908140457677302722829) 96754130258331916717756589236059957205565905158, Q.mkFrac (-12312781163039279982891453728677508932052380544) 15309197825685429860404523613300626140121187525, Q.mkFrac (-14650247546472079484432315170279785004525895034803) 26607385821041277097383062039916488231530623918450, Q.mkFrac (17736557826516219169504541101703947740098489533) 28687208432389517086127290609074380842620618780, Q.mkFrac (47329433586302086708725079759456918179239502372532) 61196987388394937323981042691807922932520435012435, Q.mkFrac (-26765843033579317508252524788941701316981216651624) 61196987388394937323981042691807922932520435012435, Q.mkFrac (-272709037255458395743650916098735231402919591732996) 305984936941974686619905213459039614662602175062175, Q.mkFrac (446941608386591076717107756376794713844134890667019) 1223939747767898746479620853836158458650408700248700, Q.mkFrac (30331194585556721628890662420908665819492080744303) 32208940730734177538937390890425222596063386848650, Q.mkFrac (-30458795657842359832223264342135021892785337236192) 61196987388394937323981042691807922932520435012435, Q.mkFrac (-3942138117585500228349987176919484650399037109) 4492742057541859978414765308142976289525994950, Q.mkFrac (386208784471759954686467926739579507101560004009) 419876414328610204624226708005543210514719965780, Q.mkFrac (542564988160547143675801246567713511800043729) 1521291356263080451537053289875156559835941905, Q.mkFrac (-2589783404712841399579580904006050032180021829563) 1924433565672796771194372411692073048192466509825, Q.mkFrac (101556504027913258953958958491806267912576442343) 76977342626911870847774896467682921927698660393, Q.mkFrac (-5909463707829691497824391362987499511971331775423) 7697734262691187084777489646768292192769866039300, Q.mkFrac (7944827159882875043591827706026266850853987777) 26543911250659265809577550506097559285413331170, Q.mkFrac (-2565292831396218861415273310075184678174424) 32135485775616544563653208845154430127619045, Q.mkFrac (31761438069553257557099579419091139378181813) 2249484004293158119455724619160810108933333150, Q.mkFrac (-715478339838817587058328785023181740623) 475829509104845715379317740700330007177860, Q.mkFrac (43640963958270621714685718062037731736) 594786886381057144224147175875412508972325], [Q.mkFrac (30652966584943825288459637945966878121913757100) 3809119721933517768498556946650194038796256777, Q.mkFrac (30652966584943825288459637945966878121913757100) 3809119721933517768498556946650194038796256777, Q.mkFrac (478907015288439276330574007059028826051877274266417563680631374335) 301258403592403248398059826828686602987831838850186523797141850522, Q.mkFrac (-24383793732606352725113721411064608834603885750242283760646466738175) 8736493704179694203543734978031911486647123326655409190117113665138, Q.mkFrac (-2065421205584123682641832504672154266790230238744536362944575593363537) 856176383009610031947286027847127325691418086012230100631477139183524, Q.mkFrac (435700535179260024217928544760968848548922014557958180945569993985547) 917331838938867891372092172693350706097947949298817964962296934839490, Q.mkFrac (2396352291512894346899915633548690768455980394731808067016569557286693) 1284264574514415047920929041770690988537127129018345150947215708775286, Q.mkFrac (47204399490300069813306467846387712960435123609020920425643528596381827) 85403594205208600686741781277750950737718954079719952537989844633556519, Q.mkFrac (-56829118991035291364046923305787107028775881498667662973102387247936795) 48802053831547771820995303587286257564410830902697115735994196933460868, Q.mkFrac (-3154435255159599729321458795799824442861974728554042358773685337238613) 3285852570625289086308231798909789004629534867570356153184620987908665, Q.mkFrac (22289552309950082381349164389143726039220048915444633742160735492699433) 41145426617507285626205717833855715688469542183359005202634403572932550, Q.mkFrac (2861132045299254376167388619020507573367970241843134913236720750308258377) 2806118095313996879707229956268959809953622776905084154819666323673999910, Q.mkFrac (-1313886475262291398176249705678979741589161496971211647988844873728695) 14577236858774009764712882889708882129629209230675761843219045837267532, Q.mkFrac (-514749794730557723045999578323807098980837707703532819753476014502958713) 561223619062799375941445991253791961990724555381016830963933264734799982, Q.mkFrac (-699131294667820176756688967856662416605644429628605921398719417074683361) 3928565333439595631590121938776543733935071887667117816747532853143599874, Q.mkFrac (25269408417042103514969759745734908100214406706048395385921477518442224112) 32270358096110964116633144497093037814466661934408467780426162722250998965, Q.mkFrac (76556368544505918386424713770861855024059677020266126363050113976144381) 263431494662130319319454240792596227056870709668640553309601328344906114, Q.mkFrac (-4488002717228800888451123792193704716795841026305341596788397895421206456) 6454071619222192823326628899418607562893332386881693556085232544450199793, Q.mkFrac (-3536342859154281014687028446660555830074902173712411425691939018344673935) 12908143238444385646653257798837215125786664773763387112170465088900399586, Q.mkFrac (598764156315207791064406811372854195145980581142307863939946118665354444267) 875909719751583311737185350635382454964095109648229839754424416746812829050, Q.mkFrac (360053274668339244957621937809754602882524855753560739243538290883354238361) 3227035809611096411663314449709303781446666193440846778042616272225099896500, Q.mkFrac (-4654460040420092472946387438551218617737134575869007584369727934871002177) 6624413685418672985819120571250770225843596291520799837624138975242140550, Q.mkFrac (332207079572938714471641831189610438930968369380578486175287882888956029) 1217749362117394872325779037626152370357232525826734633223628781971735810, Q.mkFrac (29776427635834338956811482840922764147557837471632346966121794637017721) 60623885992857320483750904470566027095706381155876399489488012955302865, Q.mkFrac (-3198695636475641390377032067790869314947851535093080923027430879768382771) 4059164540391316241085930125420507901190775086089115444078762606572452700, Q.mkFrac (15163501313700048767510805511995503303856926568305712930105638446928401297) 25369778377445726506787063283878174382442344288056971525492266291077829375, Q.mkFrac (-85021028106176370440239044370075471092768772116358097465787923805147311) 289940324313665445791852151815750564370769649006365388862768757612318050, Q.mkFrac (16825311109349872509532484573894840958107901623691996607839398816921) 168639989214429424224592028476132442924419405321525361199782409911610, Q.mkFrac (-78617566145778847665513149399986627110169169164884223775610814649237) 3321350296053677812694507408292642350477548287857838469731307801987980, Q.mkFrac (129735280897456030363136768357991296396149930355218097767349948160331) 34399699494841663060050255300173795772803178695670469865074259377732650, Q.mkFrac (-163591485748647051623360702255248160466743423780091496560573011) 448060940660604719009285040888181713389625979108591511581620215250, Q.mkFrac (158583623294159399637765830508317623980417500354359803023518288) 9722922412335122402501485387273543180554883746656435801321158670925]⟩
private def slowS19 : RPState := ⟨[Q.mkFrac (1269201174871282829851) 3740278385529202223759, Q.mkFrac (1269201174871282829851) 3740278385529202223759, Q.mkFrac (-15275627689209866646600046097743861730402557) 22072262730205841037925788888923772400746060, Q.mkFrac (-802477125669626967684229420209103604910627799) 1280191238351938780199695755557578799243271480, Q.mkFrac (592746903162532665656894896930327467958406375) 1568234266981125005744627300558034029073007563, Q.mkFrac (29426483973285783919434787347097567365408334829) 37637622407547000137871055213392816697752181512, Q.mkFrac (-592724046799208246087018229458821093243632983) 18818811203773500068935527606696408348876090756, Q.mkFrac (-7677867113925889351638217143373242906646653197) 9601434287639540851497718166681840994324536100, Q.mkFrac (-35483341964883356414314105919166303076621348073) 117617570023584375430847047541852552180475567225, Q.mkFrac (5076096122176369640998200635641200051472241665) 7336146740454076298059612456847752407188984532, Q.mkFrac (25655248152204251863356095939497814600221111) 45679618558244559763758483542015892946382220, Q.mkFrac (-203998994682886329186570118125628120114626823331) 393484234260718637805015577230924901840136443080, Q.mkFrac (-31919907551775105737499999696421516943238158903) 43795334292716971673503446095907737362343953425, Q.mkFrac (7579711393392166193278184865269788658378859829369) 21641632884339525079275856747700869601207504369400, Q.mkFrac (6457307172562969883384882055114417863697465611) 7865284526038966341363884196816083444665852860, Q.mkFrac (-3117851300282552894717940214116401271024121347584) 12443938908495226920583617629928000020694315012405, Q.mkFrac (-10823034395166494906827956397352095420416795792632) 12443938908495226920583617629928000020694315012405, Q.mkFrac (17215600672594787144607151904599569375078916591802) 62219694542476134602918088149640000103471575062025, Q.mkFrac (219270906624802848665252547675825228749341582984547) 248878778169904538411672352598560000413886300248100, Q.mkFrac (-245140854344142228728416573594817809797086180843159) 497757556339809076823344705197120000827772600496200, Q.mkFrac (-9421197470783170481447522738149610404041401933069) 12443938908495226920583617629928000020694315012405, Q.mkFrac (852696367545839804044992350462468097121892864561) 923483406938421292807689620031762524726850835800, Q.mkFrac (13016331357932402181996197445929628595255387033) 85378654603740836504861870531238422097388096140, Q.mkFrac (-1427173258556879779847340226500231687860062463) 1237371805851316471084954645380266986918668060, Q.mkFrac (8570451903229348322560420834129291671459481021) 6632522603397946338654523840703549739203877525, Q.mkFrac (-693258827102538988454409133842107684021786582605) 813943173888995974679683165731139623995099849868, Q.mkFrac (601617175634314730577163162699594603192271129569) 1565275334401915335922467626406037738452115095900, Q.mkFrac (-34632569102172872484348852934360883018083438471) 280670059961722749889545919217634353101758568920, Q.mkFrac (26160106860942122233159141259728803571847) 933500718282610322118863313258768436200405, Q.mkFrac (-7892905975317851484993231787652289765042431) 1829661407833916231352972093987186134952793800, Q.mkFrac (39290348035841534263502893042578063049) 96756288092750726142409946799956961129180, Q.mkFrac (-2143306289277346072189340131529235508) 120945360115938407678012433499946201411475], [Q.mkFrac (46399028020105032874901860313577307196814522) 6373997307081562329732552020643391977603173, Q.mkFrac (46399028020105032874901860313577307196814522) 6373997307081562329732552020643391977603173, Q.mkFrac (221316172416565353616686075202903264747752397952430935033166154857) 325991966929862702325336247627409609072831886275809594349981448440, Q.mkFrac (-14340753737932062228916311165945870078148411762862987579202061314719) 4726883520483009183717375590597439331556062350999239118074731002380, Q.mkFrac (-10878056220689905174691031472706787865410905091228689726262531688197) 6389442551825308965576590453497228337827504971005868049259636389424, Q.mkFrac (5631868056827753478202511805875873772499589065395181864042214627819) 4726883520483009183717375590597439331556062350999239118074731002380, Q.mkFrac (438511618721466136536493214653006476850515023480129766429065865192815) 277940751004400940002581684727129432695496466238755260142794182939944, Q.mkFrac (-17933478505360621185636844286041742859682561238515456762701023034029) 55524693408413429795036295464894578449442787205230788270535367596450, Q.mkFrac (-6049626204706369026194742529182082124403127634245473905634122109997947) 4632345850073349000043028078785490544924941103979254335713236382332400, Q.mkFrac (-155244209330514747746688245073871193731967770755772647041044506195139) 1141542370196646717867746205129281598570789057766316247015047537074770, Q.mkFrac (4982519376633290522649637943463544881081344372343820414959938084470941) 4842907025076683045499529355093921933330620245069220441882019854256600, Q.mkFrac (384497895355957850649739159188931701352200742705461415002714275251825) 1065439545516870270009896458120662825332736453915228497214044367936452, Q.mkFrac (-3348142349435636457637693634217481742128814841891163243188227161203653) 4151063164351442610428168018651933085711960210059331807327445589362800, Q.mkFrac (-152622517414849718700223325811879855863335040286418709741617887232084081) 346267852292982837753216348889215418233139347522449261594564419579346900, Q.mkFrac (49783545318758633638566304368030341865843387777020328941972755095491329) 74580768186180918900692752068446397773291551774065994804983105755551640, Q.mkFrac (7806712678982042202837868010325646798372903290840591506307424958410436) 18378832160166012157670713902581433736989703830037691576942265346903797, Q.mkFrac (-21673534031447768398828455781741882606631669220217564940385397783642337) 35007299352697166014610883623964635689504197771500364908461457803626280, Q.mkFrac (-49471673761508430742021941598084112561848485326143679718942473077066392) 153156934668050101313922615854845281141580865250314096474518877890864975, Q.mkFrac (2370006924656009807421154947728211084554383837984889729745061698600872353) 3675766432033202431534142780516286747397940766007538315388453069380759400, Q.mkFrac (107514609380919293647346928224566252784607163071180698391975293729091) 1107825928882821709323129228606475812958993600363935598369033474798300, Q.mkFrac (-8097321017718808368353910403610007346477412154473017621730795268049353823) 12252554773444008105113809268387622491326469220025127717961510231269198000, Q.mkFrac (371212635609779521416540182675040652830383827169808943313372754607699687) 1169562046556018955488136339255182146899344789184216736714507794802968900, Q.mkFrac (1792687774605775210933653064039234207009183698798561609243725305092607) 4623605574884531360420305384297216034462818573594387818098683106139320, Q.mkFrac (-251977649461439616413448554010663450929505102138795536425196222255733) 345269247475143575615802025450766132443652036339840648754122439744170, Q.mkFrac (28323543921560666369843066271058942171240420552774439538082323725895647) 46236055748845313604203053842972160344628185735943878180986831061393200, Q.mkFrac (-1675373109466317574586221220043842439393801316389064910300474105434161) 4982333593625572586659811836527172450929761393959469631571856795408750, Q.mkFrac (5644051071606846905929354853862700991756839754620046675878709045146701) 42933480338213505489617121425617006034297601040519315453773485985579400, Q.mkFrac (-2977332552056160808377858859873207722753535194574728636386745424563) 79717337498009161386556989384434759214876182303351514105149708726540, Q.mkFrac (57579783714573380884328560374162097422028475301103429446991923381) 7566391355743242436690154924624316128869603744046923372692175743536, Q.mkFrac (-207932195630228171163115567379764859027181547789429824729205229931) 195915490461208955950012940012593899765373668372643551614350979073700, Q.mkFrac (465445352736870276458525238612431231664307441889360285078069) 5103653824603682883401878746684291413185445925413966379879569000, Q.mkFrac (-101197538187437910681152549558090853877470788674528897416864) 27687321998474979642455192200762280916531044145370767610846661825]⟩
private def slowS20 : RPState := ⟨[Q.mkFrac (115430625082379023808572) 391728850982427669873409, Q.mkFrac (115430625082379023808572) 391728850982427669873409, Q.mkFrac (-27821414955113426452203397190341301634313111) 39255013220829696313146361405507664574397818, Q.mkFrac (-2962966299720016692959979277156389836153278271) 6450907172623013427460385390971759545059374758, Q.mkFrac (516914115794284189096462562254586653960397053417) 948283354375582973836676652472848653123728089426, Q.mkFrac (1704291847259988357623877655747961688726159720461) 2844850063126748921510029957418545959371184268278, Q.mkFrac (-4684333417108652028100270345023728126255711330029) 12327683606882578659876796482147032490608465162538, Q.mkFrac (-104264242981716076789334138590336438296475247782) 148407106021860898794664484134996378297854717045, Q.mkFrac (6507032316930568643670515210036503345909100169793) 30819209017206446649691991205367581226521162906345, Q.mkFrac (179459094480198146687070499570424307553067120662886) 236280602465249424314305265907818122736662248948645, Q.mkFrac (-147078788256393967565104026010540195149013424969) 2112792272416537326208392839712233586318887471970, Q.mkFrac (-138137487700475210592927263258872798239733930307) 175666054453533089821052198849313378598980648510, Q.mkFrac (-417895616753379719305083102474865483796425052443) 25776065723481755379742392644489249753090427158034, Q.mkFrac (52821146214881674345871148833757269684447121287035) 65431551451915225194730689020626557065537238170394, Q.mkFrac (124611532530495057485624148469692179306644377239) 6826726877005601344554566270209833401701316984070, Q.mkFrac (-34897796661810957615005203772354298058586662881254) 41696576905632251349583282219026727541763926285055, Q.mkFrac (12847789197014043815465225977245377298789846786008) 125089730716896754048749846657080182625291778855165, Q.mkFrac (35419300733206579630094604386149701239939454996898) 41696576905632251349583282219026727541763926285055, Q.mkFrac (-11139003870600244014191311852105294365957533754713) 27797717937088167566388854812684485027842617523370, Q.mkFrac (-58996633664668898116917549838626933139875022671017) 83393153811264502699166564438053455083527852570110, Q.mkFrac (118651554575915289772627402164906629963217302526233) 137195188528209343150241767301313748685803886486310, Q.mkFrac (1188305848889827261987105765972782772821630892463) 18411475516772682414101709031778035537921733684310, Q.mkFrac (-386233522200320897837073232552033764984457782090889) 386640985852226330696135889667338746296356407370510, Q.mkFrac (3405092477993743642960488105419547668338788849622) 2801746274291495149971999200487961929683742082395, Q.mkFrac (-41243100800475335758900969567219658548016744986225) 47256120493049884862861053181563624547332449789729, Q.mkFrac (62059797745559075877733186630995580431421115713162) 141768361479149654588583159544690873641997349369187, Q.mkFrac (-389927018599097680677496575316501096978493714473) 2423390794515378710915951445208391002427305117422, Q.mkFrac (237162875823390667383325350889089820377429273163) 5431737987706883317570235997880876384750856297670, Q.mkFrac (-112876491546719441340215988812521679154928799) 13151907960549354279831079898016649842011758590, Q.mkFrac (963358607052486452898259384966074600085381909) 828570201514609319629358033575048940046740791170, Q.mkFrac (-14244192754264487686642639048111910399197) 146055032877597271219699988291036301788602290, Q.mkFrac (839047747020544696989840301443877999132) 219082549316395906829549982436554452682903435], [Q.mkFrac (476008727221452315098613385369040431015453924652) 73547756852384940315172183783478507167318980969, Q.mkFrac (476008727221452315098613385369040431015453924652) 73547756852384940315172183783478507167318980969, Q.mkFrac (-1155059074425446540826564034274787961274857552765787154283076596463) 8710230903272346547629366296816666835739582963639730120276949171654, Q.mkFrac (-39084018594465921380085989991165536285126680428515926762002777758791597) 12882431505939800543943832752991850250058843203223160847889607824876266, Q.mkFrac (-1412699589963418034131877912434881564140003594668501934729674866138011) 1570246626345896086202108967404479259335530639198842988921867620445117, Q.mkFrac (1016400479503031514385370307244713328762052089503781298009923157052120103) 631239143791050226653247804896600662252883316957934881546590783418937034, Q.mkFrac (1815866750471346667141188521805013053750333281079196118069006564285828659) 1893717431373150679959743414689801986758649950873804644639772350256811102, Q.mkFrac (-634627675837866982139442836836788793993569169722355239280943748128231006) 649805000961375233319519799158265387613262238044932966297961100578317535, Q.mkFrac (-12269730440221094317808692419057559895507124974885250252839722369225636877) 13676848115472754910820369106093014348812471867421922433509466974076969070, Q.mkFrac (911771223901660377043879484427648773189360275717097641924199598426987107666) 1415553779951430133269908202480626985102090838278168971868229831816966298745, Q.mkFrac (167048534392633522175593768866530024165889524060540806062168417755354701) 207909786289407378023045928248604976882145970225184544593997184668717970, Q.mkFrac (-171859756820377785266025112169362070631565035145958763116836995157088758429) 357956128263580033700436556949124065198229867150801349208058118390497224970, Q.mkFrac (-198371335150673686528162461821147363212558188073181603608290757476724050227) 283110755990286026653981640496125397020418167655633794373645966363393259749, Q.mkFrac (1062993819200208148900886266184214304615070127506368999632598699532303671313) 2453626551915812231001174217633086774176957453015492884571598375149408251158, Q.mkFrac (3862576380422197136708161606212688142445383598712172479110982595418465102287) 6605917639773340621926238278242925930476423911964788535385072548479176060810, Q.mkFrac (-39675701593025812273923187954860082193992715567783881706196114972610357258) 83267869408907654898229894263566293241299461075186410109895872459821546985, Q.mkFrac (-11731941905917557041320505849921331410801029058590523664114443091413612951) 27755956469635884966076631421188764413766487025062136703298624153273848995, Q.mkFrac (90491562133215220137658214458482372785798682613582938112620019031170962238) 157283753327936681474434244720069665011343426475352107985358870201885144305, Q.mkFrac (840957307565152127926742128869200232691762185481473433246477685300065553) 5742611683372941717119303052659744361468928350012855869647991204125623930, Q.mkFrac (-889747102054617342747196341012442009693082524924576718990292871423849807) 1423382383058250511080852893394295610962383950003186497605057648885838410, Q.mkFrac (11034588806169434004884719888424662319909962629812508056491245331267576001) 36296250767985388032561748781554538079540790725081255688928970046588879455, Q.mkFrac (112150892423030278106261472902290344833816901294613087906025005421051545381) 335894117276610540097944319232691149007275792133802806883986739753178443770, Q.mkFrac (-6954220992288471622664679255244791531359737479122012642919660416070089749757) 10380727719643820977312660151524597890748666147373239127033685433324419524130, Q.mkFrac (2156140764606251036329817494879951365982866826030398271688817984073683706354) 3617526326542543673911987628561602295260898808933098483663254014643358319015, Q.mkFrac (-3918107854653775034474038231296426696950096077257751015348274339877090707) 11102382587854353986430652568475505765506594810024854681319449661309539598, Q.mkFrac (119847896518960866542219759915973480028992701584819233711121436377550668634) 786418766639683407372171223600348325056717132376760539926794351009425721525, Q.mkFrac (-4483963672841883835454233314170760213111024874689975195939014645176788325) 90875057478363415963006452504929139784331757519092329058207347227755861154, Q.mkFrac (2545423144415531396628006626095923768078178328371293050945914964552851) 212689321606405248782196409357768309684034383333809476653629303856504590, Q.mkFrac (-151903284647129341325953104776703293307885013513131644578371987055489) 71497257828141877415484103710662228396610428295828609383564652991310865, Q.mkFrac (1396942268489852008869122382248983576341313793453221192996651415285563) 5331652655184294287268957448137954746147234795774647728317249837352038790, Q.mkFrac (-5872435288645000789772705521359588782540612623237249619473426301) 291671218759512078298416680545120520768827009743502674829076925400830, Q.mkFrac (1097256967572760263089519642825047875364497645617343774175065116) 1506967963590812404541819516149789357305606217008097153283564114570955]⟩
private def slowS21 : RPState := ⟨[Q.mkFrac (398970669274141990072778) 1580416867727604646834393, Q.mkFrac (398970669274141990072778) 1580416867727604646834393, Q.mkFrac (-17654691023099162658788924735635013425029955) 25032356841775850355724901679624683192668974, Q.mkFrac (-492734953539369914548049024377030005537304400755) 1752415173065360180002877466983805571585984193844, Q.mkFrac (186201912811828137315070779319897498686984739) 291389287174153671433800709508447883536079846, Q.mkFrac (104052101730364380007837483328843704422672369227) 309249736423298855294625435350083336162232504796, Q.mkFrac (-20680593101520868900853087545463288153521160278333) 34172095874774523510056110606184208645926691779958, Q.mkFrac (-6669571812671060271093097371364376490092758849073) 17086047937387261755028055303092104322963345889979, Q.mkFrac (130096494106404233368546205126915274080720950244695) 222118623186034402815364718940197356198523496569727, Q.mkFrac (345372653145494326587832716482771680826872420345273) 823988440851417945927965892842667611704200067919955, Q.mkFrac (-30334878771999827063318875474242992220780677597749867) 51087283332787912647533885356245391925660404211037210, Q.mkFrac (-42515389849146292543634287217027872937232757084577) 104366258085368565163501297969857797600940560185980, Q.mkFrac (4884580719268589828261338812978066194346557019179) 7607934971375712978039297893707429921915175608494, Q.mkFrac (518131397652734559102795711028405575047659513064177) 1571916410239628081462581087884473597712627821878068, Q.mkFrac (-37263556697657348806547332690846977760674512648610881) 51087283332787912647533885356245391925660404211037210, Q.mkFrac (-206648356685440581946300851564274947574611362801807) 1502567156846703313162761334007217409578247182677565, Q.mkFrac (1215028876110355807133025514676695005530368454231896) 1502567156846703313162761334007217409578247182677565, Q.mkFrac (-70708548854298197805710217395274890896910751552175) 300513431369340662632552266801443481915649436535513, Q.mkFrac (-426882666877399097005431293354102066849278118261963) 601026862738681325265104533602886963831298873071026, Q.mkFrac (353551229489170497052402549463805681648029578120747) 462328355952831788665465025848374587562537594670020, Q.mkFrac (280963458211954913963720190478732447734206794120531) 3929791025599070203656452719711183994281569554695170, Q.mkFrac (-91554900479647955823749322801759474457264819061650333) 102174566665575825295067770712490783851320808422074420, Q.mkFrac (1967621030943984265127820509985904691518559820875) 1762542119468273681129338808219609864607914583786, Q.mkFrac (-62313097854753552799117023564578207387680248590687) 74039541062011467605121572980065785399507832189909, Q.mkFrac (772066706164881613455620703782938030470157746560957) 1702909444426263754917796178541513064188680140367907, Q.mkFrac (-312709683333514023920486110274681513499790541320543) 1702909444426263754917796178541513064188680140367907, Q.mkFrac (14855702051350429665831459516913200860728923562673) 261986068373271346910430181314078932952104636979678, Q.mkFrac (-1128476121720640837332779177212101958312443941) 85133766328443026829700725077377513801286330148, Q.mkFrac (4546867330976046298024548807291714441248501315) 1990542892374358567992748309224445428624991397274, Q.mkFrac (-321835136784855088858508935295809528724167297) 1170907583749622687054557828955556134485289057220, Q.mkFrac (108890095393900909285863163852496836233599) 5263201724945421914311867554797581778490194070, Q.mkFrac (-28873007530990897186422207578895676778) 39277624813025536673969160856698371481270105], [Q.mkFrac (18455309836246473154406187777669410446079226527368) 3266245929889604695261395528803375690699342348741, Q.mkFrac (18455309836246473154406187777669410446079226527368) 3266245929889604695261395528803375690699342348741, Q.mkFrac (-89457240712435089574381588234795043725576623951294397415865433456469) 109645928135487736846753899183992119886073670363122900232147080592188, Q.mkFrac (-28602486564219311102612457838395998372979920229641222534662517232196909) 10173355764728357965688561921197875595384548892596383476314747806293713, Q.mkFrac (-100798225185506214217022494385183111788332700058561317041225447850761101) 905428663060823858946282010986610927989224851441078129392012554760140457, Q.mkFrac (4561671574588494905390660755827333032431855234860755903914193403384560885) 2716285989182471576838846032959832783967674554323234388176037664280421371, Q.mkFrac (283286232824568309012277888451336846420019823149263081466851374038196517) 1456153313788541463872371069215580461508444090977404001908803696315277436, Q.mkFrac (-12513768790125187703089238461158602431592986177079406969459718514619568528) 10385799370403567793795587773081713585758755648882955013614261657542787595, Q.mkFrac (-1491978252134510206795507509244882038404539934524123183222936480880347408757) 9181046643436753929715299591404234809810739993612532232035007305267824233980, Q.mkFrac (753530789730199297475337954886389203579873116016245144102535911319242894544) 787925644772557240236760785829467912782264999451821796032855104556567005155, Q.mkFrac (189605407240631051133732869102851391747229765650527709561247854220178781615) 2484283209400533416275904595321145889713494351212802839256531388484234792724, Q.mkFrac (-469085798350400508780566436964824162218411978685702134265121558717303294184927) 580701200197374686054492699156317851720529304595992663676214212058189882799235, Q.mkFrac (608707104356643470007570278684956284341030309903661013844675026728140800333) 10558203639952267019172594530114870031282350992654412066840258401057997869077, Q.mkFrac (3059244251193740245463500654747000107637790321022628456653261804908211341233) 4427633784496111975782055770693332593763566545306688931255592232701741041871, Q.mkFrac (-51048031435483181059505950343482695335327055008604717342660687136862173894667) 211164072799045340383451890602297400625647019853088241336805168021159957381540, Q.mkFrac (-332227201196719725943679210490071391851450275706139591960795386278738721876) 621070802350133354068976148830286472428373587803200709814132847121058698181, Q.mkFrac (28047188631450883046699115988353575005093400361422471864702418421992382307) 61492158648528054858314470181216482418650850277544624734072559120896900810, Q.mkFrac (211642105053973331141696802710346213237983463449371379326592269799767470364) 865426527864939919604311027058595904203471392840525579249201508283442448285, Q.mkFrac (-235654409284867420009787845712964335178168468363986677990119626764847019187) 400690840225892486496113644406636433824757153421419812783311514271650773020, Q.mkFrac (58136581008020498183604987001053202175078392244715842854410738001535048813) 238873385519282059257298518780879412472451379924307965313128018123484114685, Q.mkFrac (1430096254122975640610751890811558962960891599663419933043992550646807789) 4399618151492735652626299912540574227553275686579886685073863822426034615, Q.mkFrac (-32603439817128417796878669734029845000942925269743860520895842985984900050867) 52791018199761335095862972650574350156411754963272060334201292005289989345385, Q.mkFrac (56315906346594528672970322972561743731856453246173442368776640655935092560777) 100991513077804293226868295505446582907918139929737854552385080357946066573780, Q.mkFrac (-139438448613997374865247959770584180151175735107678492974063322692922315907136) 404731139531503569068282790321070017865823454718419129228876572040556584981285, Q.mkFrac (5726431589096555564103856048769460482565614766272687717416722875023906555) 36004104484065701685158037613349940430630352916127577380529440412814996996, Q.mkFrac (-4973826410002740413800067026635565563673154718922343367579914343241782980576) 87985030332935558493104954417623916927352924938786767223668820008816648908975, Q.mkFrac (2846131733209990041969739843405178916162298849395898214479714418032141463663) 183008863092505961665658305188657747208894083872676475825231145618338629730668, Q.mkFrac (-116859186250103706672686766530850485726865921406555548418359717029352401) 35693724272996169774079089013234854737262849873747167230697290064428660815, Q.mkFrac (5268538054587944961781015265729053821007431368979125918570910905092477) 10284632417642964172192279885169364924296075387350878693590744594835376845, Q.mkFrac (-16803212516958847584362238652890120737698833281881928203423901339171579) 298254340111645960993576116669911582804586186233175482114131593250225928505, Q.mkFrac (84778665788765406373755827304700679849061543084351085699319493677) 21754907282163858640279809381638000897506240903968014158838169423237180, Q.mkFrac (-21552525588046705224393848816802147822784611530038790139901581496) 168600531436769904462168522707694506955673367005752109730995813030088145]⟩
private def slowS22 : RPState := ⟨[Q.mkFrac (2446646969322422721898828) 11490672088004235822977801, Q.mkFrac (2446646969322422721898828) 11490672088004235822977801, Q.mkFrac (-1702574601182413411686132665281682895939477277) 2494805344970189067064241787594629568095363604, Q.mkFrac (-100239969246915997639487662201442072137911042748) 962129729046930736903863762294861133676519216991, Q.mkFrac (38861712258918982222896812023823403014394043252489) 59652043200909705688039553262281390287944191453442, Q.mkFrac (3829699148869648139498955154319557490238881995606) 89478064801364558532059329893422085431916287180163, Q.mkFrac (-3043793767466271558359597236084167646054174450993073) 4652859369670957043667085154457948442459646933368476, Q.mkFrac (131496749306694951072526043744561017211148830134787) 5816074212088696304583856443072435553074558666710595, Q.mkFrac (49785047255945817641806045752953813147137671073389851) 75608964757153051959590133759941662189969262667237735, Q.mkFrac (-213351423765781200315088364452908678245107784549895281) 1739006189414520195070573076478658230369293041346467905, Q.mkFrac (-63404629586835708275103334845027498745598573441062969) 97972179685325081412426652195980745372917917822336220, Q.mkFrac (480501324682655509431115363135461339119270288292543634) 1739006189414520195070573076478658230369293041346467905, Q.mkFrac (406209913541989624980564735729460121101478482947279025) 695602475765808078028229230591463292147717216538587162, Q.mkFrac (-1002535193759492798731869056772852100676756786922172) 2057995490431384846237364587548707964934074605143749, Q.mkFrac (-2768419276890761840030259564955631824874516411667529921) 6956024757658080780282292305914632921477172165385871620, Q.mkFrac (72049371591425422157728098892300534467929328415803448) 102294481730265893827680769204626954727605473020380465, Q.mkFrac (-827261092434353424742928749433493796388029959627752) 102294481730265893827680769204626954727605473020380465, Q.mkFrac (-74638406468039191775898781613483584892474751696282464) 102294481730265893827680769204626954727605473020380465, Q.mkFrac (3587962716908653384171471139291451939467902588673759) 5763069393254416553672156011528279139583406930725660, Q.mkFrac (1181687865176659537022704267374019682554351834432684) 7868806286943530294436982246509765748277344078490805, Q.mkFrac (-224183731847489775437783753269800422261689613526564809) 267539413756080030010857396381332035441429698668687370, Q.mkFrac (1754637478135621286432107363188661538652659703552653534) 1739006189414520195070573076478658230369293041346467905, Q.mkFrac (-5366211403172617692314452504777477720519947828316309177) 6956024757658080780282292305914632921477172165385871620, Q.mkFrac (10917039234028717702142344103449820605539537049061993) 25202988252384350653196711253313887396656420889079245, Q.mkFrac (-297639290493241279374006132425120579505943139065171) 1588133506314630315132943448838957288008486795750199, Q.mkFrac (7361576056958046569616415619826839460794654166715277) 115933745960968013004704871765243882024619536089764527, Q.mkFrac (-46183871919556337433500020739031898754168821846055) 2743993987241846461649819450064943953245432806858332, Q.mkFrac (68736439400958887993002247849757814758039493909234) 19988576889822071207707736511248945176658540705131815, Q.mkFrac (-11474315185815184881833596871994947959203278963) 21857383149067327728493971034717271926362537676470, Q.mkFrac (19158907750997956299703540197627910108135515652) 338789438810543579791656551038117714858619333985285, Q.mkFrac (-27269528715157042810794211689312105176197) 7095401119645293857651021274052027893641466540, Q.mkFrac (22245283351791203596528797772854303218512) 179158878271043669905688287169813704314447030135], [Q.mkFrac (4371708252285795267061784578559796576213490859693700) 903935654463809737986554692449550884519757965600653, Q.mkFrac (4371708252285795267061784578559796576213490859693700) 903935654463809737986554692449550884519757965600653, Q.mkFrac (-2141733071748260838165284803579771473246738125184933904846531531262655165) 1586423883973041155924667311611197057326914963393032668137942086005500147, Q.mkFrac (-21131907596654877113007303627888037791640397115564027537133268731224307095) 8787718817963025728886078478924945497327742437671518038112420768547321039, Q.mkFrac (876554395668012916726408344698344720098381335000160706983300059685213502905) 1564213949597418579741721969248640298524338153905530210784010896801423144942, Q.mkFrac (1108210563587132249113059590470467738113458897967539666821584517004247921967) 782106974798709289870860984624320149262169076952765105392005448400711572471, Q.mkFrac (-5032764912712257246442063618632393980810540668619596559783970684526708738395) 10167390672383220768321192800116161940408198000385946370096070829209250442123, Q.mkFrac (-9794210953813957605175882103294986578895393525609057237495593397014552344517) 10167390672383220768321192800116161940408198000385946370096070829209250442123, Q.mkFrac (2864177339124045819653465953207482828873002580426142552249549384659395372847) 5450559948081726597450536346454024957744600989897620734484491578545165185468, Q.mkFrac (2005969590066097029562513562917292132416225882238060915610212831802857992443879) 3040049811042583009728036647234732420182051202115397964658725177933565882194777, Q.mkFrac (-8887876182325542036967621046645069054363966283672171629855170396906422169051677) 15200249055212915048640183236173662100910256010576989823293625889667829410973885, Q.mkFrac (-40324639457950464825074099899463837896597300365882590327128565665086165959391) 104829303829054586542346091283956290351105213866048205677887075101157444213613, Q.mkFrac (3837410924384649246160922271264620229968156779669465499459476634419334460817599) 6080099622085166019456073294469464840364102404230795929317450355867131764389554, Q.mkFrac (3091474786949047305249196029326701612570971259692406886700719935427984116634919) 39520647543553579126464476414051521462366665627500173540563427313136356468532101, Q.mkFrac (-24811709315937866655676657927573991897246505231910918541863947453260656409007) 41644517959487438489425159551160718084685632905690383077516783259363916194449, Q.mkFrac (3265765824169589361159789547530783341535499785142232478424948356303356020452) 12248387635143364261595635162106093554319303795791289140446112723342328292485, Q.mkFrac (130588351336539563536560301225224411990432722780001441532625652437137675049751) 357652918946186236438592546733497931786123670837105642901026491521595986140562, Q.mkFrac (-1609819033445628699587690896778749188707264081643903534737394802080965758487508) 3040049811042583009728036647234732420182051202115397964658725177933565882194777, Q.mkFrac (871611069631789155033014330316050333742683314582281658725929224832467441131) 6166429637003210973079181840232722961829718462708717981052180888303379071389, Q.mkFrac (4805183391694507727244153167185194275163674900128655064883042071018546261057) 13755881497930239863022790258980689684081679647580986265424095827753691774637, Q.mkFrac (-1337560276321242112536126205022126368018882420889777045913039723598007164996287) 2338499854648140776713874344026717246293885540088767665122096290718127601688290, Q.mkFrac (1531092713727220674641422644920758870974468447534838951177680284165777478090243) 3040049811042583009728036647234732420182051202115397964658725177933565882194777, Q.mkFrac (-958120342971106840381159236875525346669887354243396940986233822384154828672559) 3040049811042583009728036647234732420182051202115397964658725177933565882194777, Q.mkFrac (10576223153056955431851676413486868185742845984206062927113087390111217286029107) 69921145653979409223744842886398845664187177648654153187150679092472015290479871, Q.mkFrac (-696439057911274887509132436059170648549859889104663659038137487841387893833097) 12160199244170332038912146588938929680728204808461591858634900711734263528779108, Q.mkFrac (1310416056784635353217656102037281336473473400633969678481901568065816227437683) 76001245276064575243200916180868310504551280052884949116468129448339147054869425, Q.mkFrac (-162253436768799273232112637769261072836599985922093995452727507865247850643491) 39520647543553579126464476414051521462366665627500173540563427313136356468532101, Q.mkFrac (959726171212896498288469744976998145953808743332534230059997070059006633) 1263003660591019114968025196192244462061508600795761514191410543387439086911, Q.mkFrac (-375944695416260715166820960007461764734489305462118106405935213828193617) 3553535723018799543808342077422247130545939453086379853487697461056184549614, Q.mkFrac (538550074095048758987164896744974768256398375162938338310753056699304803) 51526267983772593385220960122622583392916122069752507875571613185314675969403, Q.mkFrac (-3075036470945122767792287216249649366904465636390870681609196431497) 4697958385799576340307168267348290759579507473673162154267183317102306385, Q.mkFrac (569917191672540038998907086835774251526417898015571718720694603048) 29127341991957373309904443257559402709392946336773605356456536566034299587]⟩
private def slowS23 : RPState := ⟨[Q.mkFrac (2139383929621860569192112041) 12135153760527655151868403154, Q.mkFrac (2139383929621860569192112041) 12135153760527655151868403154, Q.mkFrac (-3689103173221994683405873478439537451867154690560079) 5750303541967894002717542690129311237130286421836420, Q.mkFrac (6639796900433527700227188080443447991369138124789269) 111172535144712617385872492009166683917852204155504120, Q.mkFrac (48657533722903690428239452027157888049187410453022979) 83379401358534463039404369006875012938389153116628090, Q.mkFrac (-406098696011671566007874694360449364493742807251492529) 1800995069344344401651134370548500279469205707319166744, Q.mkFrac (-122052402590869676437597100273754209937328633924378747) 235069637565024871701453281296491000332326046136035820, Q.mkFrac (222478184586496369504677997161147636315957997758953703923) 585323397536911930536618670428262590827491854878729191800, Q.mkFrac (384024440616242743905925483248465011747911179883649621477) 951150520997481887122005339445926710094674264177934936675, Q.mkFrac (-445964283922082198022426578778797350182802384280502266767) 845467129775539455219560301729712631195266012602608832600, Q.mkFrac (-31095332771458914266864575762887909112384620250882578707) 152184083359597101939520854311348273615147882268469589868, Q.mkFrac (1734261816359114344957159442913377519947703836627385237) 2757957291765079774184865065446688539600360316572482600, Q.mkFrac (-66171198658172726386475654934143750340496674854684745013) 634100347331654591414670226297284473396449509451956624450, Q.mkFrac (-26441480861125657397765116875347709796139534600927381851) 45024876733608610041278359263712506986730142682979168600, Q.mkFrac (1850665852656612734627052164121271203224497591265459872571) 3804602083989927548488021357783706840378697056711739746700, Q.mkFrac (6340564148878492606405212472532854842215304116290425217) 25364013893266183656586809051891378935857980378078264978, Q.mkFrac (-681031383610916321319391583926026163717539323543049516584) 951150520997481887122005339445926710094674264177934936675, Q.mkFrac (816832602045912526671003411763953513954784557299312941021) 1902301041994963774244010678891853420189348528355869873350, Q.mkFrac (116561554204557834194717620838285306288297261523262647557) 422733564887769727609780150864856315597633006301304416300, Q.mkFrac (-471119057976602299331301691165362188575000204038303884353) 585323397536911930536618670428262590827491854878729191800, Q.mkFrac (168953096548256857879395143849298874150237440821618557) 188813999205455461463425377557504061557255437057654578, Q.mkFrac (-1707375910419933851002071641383542916317424228754415361777) 2536401389326618365658680905189137893585798037807826497800, Q.mkFrac (1460323977041652965048849780198615826111601967515061693011) 3804602083989927548488021357783706840378697056711739746700, Q.mkFrac (-1315217760230032929006974478676614774960768155688720004837) 7609204167979855096976042715567413680757394113423479493400, Q.mkFrac (19792932213899510410612999735590438386052662090962903489) 317050173665827295707335113148642236698224754725978312225, Q.mkFrac (-5514236437460303878753776615349976355571327049870325155) 304368166719194203879041708622696547230295764536939179736, Q.mkFrac (1328052154751941711899311837476309491480269929278293) 317076596715553591839988445519102161878381286499853300, Q.mkFrac (-82614513973058769154746102183145003883603524395209) 109191157145233043422389293778859954952249259021388200, Q.mkFrac (114753216093377276385215850063283670845852389509917) 1111806570423707641288141834536442676907860039950829850, Q.mkFrac (-44567986837508957053725859077132193377654757739119) 4447226281694830565152567338145770707631440159803319400, Q.mkFrac (9693773209505007665044850844005724744248747) 15678569651665187961052590650963408100234232891956, Q.mkFrac (-5363114120781305491050669951766646307786787) 293973180968722274269736074705563901879391866724175], [Q.mkFrac (1066393627082958625416317177001208720907080073886124510895) 263372345800448261678062089197570005152129698822434129569, Q.mkFrac (1066393627082958625416317177001208720907080073886124510895) 263372345800448261678062089197570005152129698822434129569, Q.mkFrac (-171984862950808794255521503483973696755522103760303068170747125327987115872180137) 99840246793666278639122651366759285443524728174673689630014245435295928750867496, Q.mkFrac (-120948129001218446991451764377224967299849837866164038546659690262913179453056355) 64821652769022136131370676633642222638706353367138888043367457857244371651682628, Q.mkFrac (1030646390547137269508481481032894774067792751696542107537233914103805797999161367) 998402467936662786391226513667592854435247281746736896300142454352959287508674960, Q.mkFrac (888408641060945064132335070208130433275359776415127916776218641691575869411468868473) 977186415493008702180412950252156506278498277009618737253764427197958902649115617100, Q.mkFrac (-236563986878902109182300580671756146424976988653256189232668838331024481032890638353) 258374713248998911084990542778536296575331747819492411884046187530307777649596671640, Q.mkFrac (-994095915300054798158558216636381790283222724694124754803665899655955258151857684399) 2540684680281822625669073670655606916324095520225008716859787510714693146887700604460, Q.mkFrac (613709383186805238921551592712883837887104799554737250353101474105594093751447391101) 744313258448759304421362427459670758585087138319439173389909580603741090919213698208, Q.mkFrac (1337842753617170745483135639211823907308506235012552232427933947449383321414369850311) 1486300537964866236016408097333530046049595879331630099362975693768095490929304853609100, Q.mkFrac (-204580980613823295223488751077861998165627399328171942662423791910229898334693714953) 304189545438052073436157282358840393370908470831876158769361186584002679218457431000, Q.mkFrac (52977482914770207504805277750719312626848098915910143557827068065059561112827078509421) 165144504218318470668489788592614449561066208814625566595886188196455054547700539289900, Q.mkFrac (158949686148398965227677692247115917634928952259180115559124906090826727142902044583243) 396346810123964329604375492622274678946558901155101359830126851671492130914481294295760, Q.mkFrac (-3692808808593282607844433935187525815381019534412574516541859398559322701084226379097) 7038946081436524979312679513783566702602822015049614313923017857553821997115104953340, Q.mkFrac (39047879113905827466681179533478990857330644284495613961170931897009391455960627927) 4180873524514391662493412369433277204077625539610773837870536410036836823992418716200, Q.mkFrac (287033627157910986386328113818912115970906443788126796966156165628222697483233452628247) 619291890818694265006836707222304185853998283054845874734573205736706454553877022337125, Q.mkFrac (-279841487857735865494351362590689381490945189076132952725511204820380165511609886064691) 660578016873273882673959154370457798244264835258502266383544752785820218190802157159600, Q.mkFrac (8854910011718682368726328315264418146812591141643149878300537866536625979700053391) 1651445042183184706684897885926144495610662088146255665958861881964550545477005392899, Q.mkFrac (231219597319561956378642182166877923889049728020974074359682249944937805100910749785531) 594520215185946494406563238933412018419838351732652039745190277507238196371721941443640, Q.mkFrac (-6671430542304054194541897623296618408857425499897832451482256565453873384507924785951) 12703423401409113128345368353278034581620477601125043584298937553573465734438503022300, Q.mkFrac (8536720851848781970549937185807476434166523389832891487396038993021384060869663865231) 19543728309860174043608259005043130125569965540192374745075288543959178052982312342000, Q.mkFrac (-133695546087221917250198805758817473619454160799721591633937038545574605657807241844711) 495433512654955412005469365777843348683198626443876699787658564589365163643101617869700, Q.mkFrac (8683950836040118781888157671807855109944844092615514959456295839152640834189308274941) 66057801687327388267395915437045779824426483525850226638354475278582021819080215715960, Q.mkFrac (-24061720988481597263123734438902405146572733431641163359655361934249055453241030081) 465195786530474565263351517162294224115679461449649483368693487877338181824508561380, Q.mkFrac (65664708140786518903504184823592763185153825856544856630826319189230614108101122868983) 3963468101239643296043754926222746789465589011551013598301268516714921309144812942957600, Q.mkFrac (-613644682674299786338819707062054048408402036412416857314184741507165975814561818169) 142365951912343509196973955683288318587126042081573764306798438100392288403190120077500, Q.mkFrac (3868222613890850116460779111274552194059639702516723045742486856579420620919898457133) 4293757109676280237380734503407975688587721429180264731493040893107831418240214021537400, Q.mkFrac (-4555127850171661490445940832453811020344497477615597015524150249080950297806641867) 30751045613066197986546374427590276814819225089619933090268462629684734295089065936740, Q.mkFrac (1428306315755027785151290489725362607189324402603147596753433424302106632663433) 77215431545677835496663840370597054148949717739158651827416102020551749642408200720, Q.mkFrac (-4624218790691284786614001208941511441537360766759992874914133575528404339518877) 2799059393530821536754064213434143212899427268044501128743833698245000924537297276100, Q.mkFrac (144164903942744084527012029934578660825905190002090197655907911116881766229) 1531242032238455225343677426704066383175893397788709383145480605907292761285197000, Q.mkFrac (-1018847531196222185309956869952648745339080624543208666619673755303959998) 395570858328267599880450001898550482320439127762083257312582489859383963332009225]⟩
private def slowS24 : RPState := ⟨[Q.mkFrac (14005079797367366733083062676) 98146904892589781791029500449, Q.mkFrac (14005079797367366733083062676) 98146904892589781791029500449, Q.mkFrac (-21410875194667611393562224313714754217318633340868137) 36639366899971875432286697545740868015474888213414035, Q.mkFrac (566364440044723376986519548018653586043295407079376599) 2844869552523622715016583257825750623008001804183470395, Q.mkFrac (645529956820259428581091773213930487239004958374206683) 1445753379151349248614984934304889660872918949667009545, Q.mkFrac (-197209369898823600890050344308291504412498456833796123649) 476231163092454442493776037360030654291539502020312944123, Q.mkFrac (-7605178560189639939942213907381751608929502409075359591613) 30955025601009538762095442428401992528950067631320341367995, Q.mkFrac (937692140137988314910494237191667336734928243093561672309) 1739046382079187570904238338674269243199442001759569739775, Q.mkFrac (-22920230069987229564824075593378721487931469004513011218376) 670692221355206673178734585948709838127251465345274062973225, Q.mkFrac (-354180380528826606557434410791312425199549265820701433601693) 670692221355206673178734585948709838127251465345274062973225, Q.mkFrac (4314331932190162041577220687119799463319082470612678124461) 12194404024640121330522447017249269784131844824459528417695, Q.mkFrac (56100027842404292723703701852302126787743872373678478209019) 182916060369601819957836705258739046761977672366892926265425, Q.mkFrac (-106749365195640225501915084292803934020370701940921659617767) 182916060369601819957836705258739046761977672366892926265425, Q.mkFrac (22985818177239611732317755763916303126236886094778571793349) 154775128005047693810477212142009962644750338156601706839975, Q.mkFrac (180568422057960450521474027880841321758504898667871318791) 383179711305583702063645735640093223077843152930074688425, Q.mkFrac (-247663050080759655905916280522964561068072090876824973574318) 402415332813124003907240751569225902876350879207164437783935, Q.mkFrac (370183089426855046448218749288357736813673644512062435923904) 2012076664065620019536203757846129514381754396035822188919675, Q.mkFrac (279364964014530933474784646798872373936181192433157656596326) 670692221355206673178734585948709838127251465345274062973225, Q.mkFrac (-516418983053934955356143376435710560543863242220444705044971) 670692221355206673178734585948709838127251465345274062973225, Q.mkFrac (39644297548579552514424682423933626729418242589047746080397) 51591709335015897936825737380669987548250112718867235613325, Q.mkFrac (-17184268671691745829465652788357116619035407979318650055959) 30955025601009538762095442428401992528950067631320341367995, Q.mkFrac (942907727779385947891599328587627375224731120696614715757) 2998623940485275737013716479651459782983240530604802069925, Q.mkFrac (-26373893318527517631432555007152964649500155937584459615511) 182916060369601819957836705258739046761977672366892926265425, Q.mkFrac (9918113314288307112346533188585371090876222287430734886901) 182916060369601819957836705258739046761977672366892926265425, Q.mkFrac (-33732193200994811823449851975308656945602654692761282500712) 2012076664065620019536203757846129514381754396035822188919675, Q.mkFrac (341192260934241345561764862738355552363139301931941831487) 80483066562624800781448150313845180575270175841432887556787, Q.mkFrac (-4961455245454821673469266544958478089272947178659197913) 5732412148335099770758415264518887505361123635429692845925, Q.mkFrac (1075716914903165616232403260773156296827704644151739009) 7709105992588582450330282597111607334795993854543380034175, Q.mkFrac (-72225677021061258963909258456438948580197818471381) 4214929465603380235281729140028216148056858313036293075, Q.mkFrac (24985602563500033213675087242067356040075211732293) 16562891843709057544276090564336229652223429145593320675, Q.mkFrac (-133662961585600882678010335037631495622470077) 1574366681487048023139056329539487251816216012339765, Q.mkFrac (1428602767674262011378626244014789171679099212) 621874839187383969139927250168097464467405324874207175], [Q.mkFrac (237458683896485090608139871695549777904076666997122071419876) 71875619167655477884428897369174547704628654623358895888869, Q.mkFrac (237458683896485090608139871695549777904076666997122071419876) 71875619167655477884428897369174547704628654623358895888869, Q.mkFrac (-4296438820586455662517819727050276527242261582957213602342850843932336213641141972311) 2227055517771630958907283743733971833105083183450753872663086821575666374799449169805, Q.mkFrac (-81221172414765055907470909415405040446696729257883735345251956461632703323008584438611) 64584610015377297808311228568285183160047412320071862307229517825694324869184025924345, Q.mkFrac (19791198759136248937622241156007738468174546073645121699689204417610702127082313341) 15802449233026008761514858959697867178871400127250272157384271550206587929822369935, Q.mkFrac (2577909641564948783804350361877791523779164654548909210239836606802900090133503156463491) 8718922352075935204122015856718499726606400663209701411475984906468733857339843499786575, Q.mkFrac (-21773345127866759989491879845390479290389837032220659505062400917745309871980199769027217) 22669198115397431530717241227468099289176641724345223669837560756818708029083593099445095, Q.mkFrac (26492817418722105328652077457689046194484387174553377997683635039947706465044538766979041) 113345990576987157653586206137340496445883208621726118349187803784093540145417965497225475, Q.mkFrac (299383829367333597662810638926827092718636538191753781391930240578031967586496027946815744) 491165959166944349832206893261808817932160570694146512846480483064405340630144517154643725, Q.mkFrac (-777092009903813899649615477394753297453081319141444715684439117329291782393245233912295731) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (-38234829536408354537160107698273532970348018332631481810028776639981219009491482388610919) 223257254166792886287366769664458553605527532133702960384763855938366063922792962343019875, Q.mkFrac (820948272409398784017147319303237351082036645222211094969889812104073166757265321610814061) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (-614165380832196981502312730910157619129525786235226363978401396729307909851570587897993) 2270412754238571724956272233875849697683330835257996207302683280729146412774165718742575, Q.mkFrac (-161316035361548263818144397392772976759313624424239684875513478681751502342928048614190689) 617918464758413859466324801200340125785621363131345612935894801274574460792762457065519525, Q.mkFrac (705110529551589127072020164769451984249006704963235635206064501892038723479051123565778889) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (-1868376464503585527919699291456711087158958542086508780406962548050042926012560856244460918) 7367489387504165247483103398927132268982408560412197692697207245966080109452167757319655875, Q.mkFrac (-216233026395608544762268576136239975748447262555665831420181558873909579411049672640212144) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (206642522739998881842018877967219059104927365294603091381501216585300522682051830010599806) 491165959166944349832206893261808817932160570694146512846480483064405340630144517154643725, Q.mkFrac (-22166684300340310822949983082263908100482549922793124467449190559848552693788651291558843) 47532189596801066112794215476949240445047797163949662533530369328813420060981727466578425, Q.mkFrac (13542029070577732617879787733589722898800585385599766936720793943443248925717197206080193) 37781996858995719217862068712446832148627736207242039449729267928031180048472655165741825, Q.mkFrac (-121351766715029765531943270714453864324854683925460743355233403346516985875225294821614731) 566729952884935788267931030686702482229416043108630591745939018920467700727089827486127375, Q.mkFrac (2129695777344537766529357089676123276058677541253346644931481348754931973957152977699) 20523112072939441055985914171698350262496785549290911020508397971965625609571897871275, Q.mkFrac (-61231355136012794464164940045439281760089587033989389294907356460642242909536753899839121) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (1854118344851378589839285241137518406074284206234675010907200204015117526409707119250121) 133954352500075731772420061798675132163316519280221776230858313563019638353675777405811925, Q.mkFrac (-5644432495683762400863601596307331584759276305613921576046946486416281650340243406662208) 1473497877500833049496620679785426453796481712082439538539441449193216021890433551463931175, Q.mkFrac (32204394990563244084229250450279362339412780347678168037987054314888359937207577770451083) 36837446937520826237415516994635661344912042802060988463486036229830400547260838786598279375, Q.mkFrac (-345184087438460080649784186460273902159943825735817459598291824176763174017443680523119) 2128385823056758849272896537467838211039362473007968222334748759945756476063959574336789475, Q.mkFrac (3642193807952738463174379651659349677725970712654494652983200347043832770883210045703) 152430814913879280982409035839871702116877418491286848814424977502746485023148298427303225, Q.mkFrac (-28648410559500927812875990884944312860617256306770872382215428435081558586066479) 10631988206310893560885055160763876830360425367321395606781403187748237777997370330425, Q.mkFrac (5463560220502802190768025783949819439712420172240402131517439229759400288590215763) 24974540296624288974518994572634346674516639187837958280329516088020610540515822906168325, Q.mkFrac (-25952844820031365735735945328970239879375247439009112599542188122174055619047) 2277078383689006817640638466477720844154400990885862094524837805942906557424079843375, Q.mkFrac (4044089503417291575512397965710875483952047542068913386691670194836859659268) 14117885978871842269371958492161869233757286143492344986053994396846020656029295028925]⟩
private def slowS25 : RPState := ⟨[Q.mkFrac (2407061456488266880485000692) 21451838156370437733560801509, Q.mkFrac (2407061456488266880485000692) 21451838156370437733560801509, Q.mkFrac (-7435671366329534189047187034563986912041555008535330079) 14490068883843856659361162450175896368960279450973947189, Q.mkFrac (127546868842888973023034148151064627912873927558609759209) 420211997631471843121473711055100994699848104078244468481, Q.mkFrac (58127892773453965173491930261517051749153440072115809) 222216815246679980497870814941883127815890060326940491, Q.mkFrac (-5472223313893251057083778955319419437515941558874821276837) 11345723936049739764279790198487726856895898810112600648987, Q.mkFrac (10825975190123353672145395960829047902740409157043611329719) 147494411168646616935637272580340449139646684531463808436831, Q.mkFrac (63940243375475501742742062505564455030695042147155228612745) 147494411168646616935637272580340449139646684531463808436831, Q.mkFrac (-668245635030337477678624602062070161318080302117025620040) 1695338059409731229145256006670579875168352695763951821113, Q.mkFrac (-212324436786387904217037968388726804237842683346253279875) 1585961410415555020813304006240219883222007360553374284267, Q.mkFrac (2287665482578484786167797733415479074611647205770136050205) 4469527611171109604110220381222437852716566197923145710207, Q.mkFrac (-4229186634138170324084477592186562712853459848414670199525) 13408582833513328812330661143667313558149698593769437130621, Q.mkFrac (-3005300739579550309089095124174613553597204003523865531675) 13408582833513328812330661143667313558149698593769437130621, Q.mkFrac (6304293594617071877074698199978563410896793503089762324325) 11345723936049739764279790198487726856895898810112600648987, Q.mkFrac (-4473431135257069159534498192424677017645084188663217026875) 11345723936049739764279790198487726856895898810112600648987, Q.mkFrac (-13110750424770830168778256427865285202045212427527979852390) 147494411168646616935637272580340449139646684531463808436831, Q.mkFrac (78269146449529741714371359443705077319288716696499382033600) 147494411168646616935637272580340449139646684531463808436831, Q.mkFrac (-34685445468333539199612055777717616903826345049302803848090) 49164803722882205645212424193446816379882228177154602812277, Q.mkFrac (214879130712208370041849914192674034508033151810296324905095) 344153626060175439516486969354127714659175597240082219685939, Q.mkFrac (-1450277313978685275508555424996528132501899097079409218413) 3407461644160152866499870983704234798605698982575071482039, Q.mkFrac (242893693136454106151764863770291052123814085428249593714931) 1032460878180526318549460908062383143977526791720246659057817, Q.mkFrac (-817540261167898138204981391491222351134359046132812303) 7579752873664968237609192280196333271989654377484136309, Q.mkFrac (125398527442246920989339240426386925838624394285780849661) 3027744510793332312461762193731328867969286779238259997237, Q.mkFrac (-1252764661898803787775463827255047613529640968902482964109) 93860079834593301686314628005671194907047890156386059914347, Q.mkFrac (3713240519969563558083674638215722283791420062051545975304) 1032460878180526318549460908062383143977526791720246659057817, Q.mkFrac (-828946947823322704297767882175345737418826073610820752175) 1032460878180526318549460908062383143977526791720246659057817, Q.mkFrac (430078878190325510557685479547140239669991887425871629) 2941483983420302901850315977385706962898936728547711279367, Q.mkFrac (-2705791589324686218392070601157441773766435009375879) 127606090493205576387277333835419990604069557745673792987, Q.mkFrac (22594738027873143677729866693601610520327166893777) 9578181126608651012120090433167117938804252518440405769, Q.mkFrac (-1108872111959174377176859372506470495267001923293) 5858499135692670036539472789218722622763766103512092849, Q.mkFrac (3114368184185208632885089446182519585491886411) 319103866195846120446095027651786583894589057991404317, Q.mkFrac (-77563380665736676738268102074450292311736044) 319103866195846120446095027651786583894589057991404317], [Q.mkFrac (9340183482870703518665527211299907226273121741319879062656) 3575255183769090208923742759539549587372266617628935721937, Q.mkFrac (9340183482870703518665527211299907226273121741319879062656) 3575255183769090208923742759539549587372266617628935721937, Q.mkFrac (-26038979958118956734473778324762201014513129391965575027726482852264481962010875484) 13196595153282321183397603413989005703009891263412753226082144271791592739667098919, Q.mkFrac (-248069113600309162595127468428464589763560930716651271145700028006290168665597161536) 382701259445187314318530499005681165387286846638969843556382183881956189450345868651, Q.mkFrac (462837837068197495629336291807176975627362790129697821235265164150946509964226356524) 382701259445187314318530499005681165387286846638969843556382183881956189450345868651, Q.mkFrac (-890549828662784898585312601863267973388037168803439479432131998052086766409009008384) 3444311335006685828866774491051130488485581619750728592007439654937605705053112817859, Q.mkFrac (-87781378500046216507454651140843749308933450639667450059333073558115767768956989971076) 134328142065260747325804205150994089050937683170278415088290146542566622497071399896501, Q.mkFrac (191318298070268625555705239655442674793618842773837828349740064487210097763810694264480) 313432331485608410426876478685652874452187927397316301872677008599322119159833266425169, Q.mkFrac (289586587903284102203056163238116385462939789922324439077249711980007998688831960) 4314100332892081681787076633940138390048420951609930792571222228941986141795015573, Q.mkFrac (-214787986019982422301961281701213559859710177283858793626736903675337161945799442666400) 402984426195782241977412615452982267152813049510835245264870439627699867491214199689503, Q.mkFrac (1555881079059709493623927813739314813878552793839175614869015507899990610151879189140) 4070549759553355979569824398514972395482960096069042881463337774017170378699133330197, Q.mkFrac (4756629901408882373956521892310950034045271465213092722490003480654099928127687596800) 44776047355086915775268068383664696350312561056759471696096715514188874165690466632167, Q.mkFrac (-5236976289291945692839151785104208284940580624485962034183567499682368313866139937900) 12211649278660067938709473195544917186448880288207128644390013322051511136097399990591, Q.mkFrac (208436080123316618548655750909915368356592027642897013020300644903067975039670343707200) 582088615616129905078484888987641052554063293737873132049257301684455364153976066218171, Q.mkFrac (-10072907958683950620822024923282364913790236863920261898102563893056191795998225374700) 313432331485608410426876478685652874452187927397316301872677008599322119159833266425169, Q.mkFrac (-37720699873272928201281521033036122706821462379118582045003166365977298770348869328320) 134328142065260747325804205150994089050937683170278415088290146542566622497071399896501, Q.mkFrac (18788061755681585512065405911200485714930650050869013418682088645220345899186214666800) 44776047355086915775268068383664696350312561056759471696096715514188874165690466632167, Q.mkFrac (-17332696780781467268644158539491327405185932549050831886662134179164886044874543755840) 44776047355086915775268068383664696350312561056759471696096715514188874165690466632167, Q.mkFrac (765701231242326601144563690314747092952039382228207271941556523688695473557267955073180) 2820890983370475693841888308170875870069691346575846716854093077393899072438499397826521, Q.mkFrac (-6911849672252984817365675222672987863840318068572687049704164179620704342051260275264) 44776047355086915775268068383664696350312561056759471696096715514188874165690466632167, Q.mkFrac (22945812653568965904440092808228267407322832277258437146642905927395882193919012426372) 313432331485608410426876478685652874452187927397316301872677008599322119159833266425169, Q.mkFrac (-17547677702785170590711324672551426726585022950557158940834367825808143083651596240128) 598370814654343328996764186581700942135995134122149303575110652780524045668772599538959, Q.mkFrac (3124277682823265791130396573470893354895602356953103879620493272092724922171212952332) 313432331485608410426876478685652874452187927397316301872677008599322119159833266425169, Q.mkFrac (-11690976194198164731517118888594645110803336574572983472465418419216618134800151584) 4070549759553355979569824398514972395482960096069042881463337774017170378699133330197, Q.mkFrac (655861445246491101465243272616787350529996385627325484329447212078326048170224997784) 940296994456825231280629436056958623356563782191948905618031025797966357479499799275507, Q.mkFrac (-44280223872429876681884289505948123285420531123298000173416509069156493496963186336) 313432331485608410426876478685652874452187927397316301872677008599322119159833266425169, Q.mkFrac (13664103110214379551851380184857402029754183848038726854948456454324274531076714252) 582088615616129905078484888987641052554063293737873132049257301684455364153976066218171, Q.mkFrac (-910882639107393793793676607686342178516194784977748645475706786992970557522580224) 291816308624531968328471204293538883110657725507846212088354456282127490252258558395847, Q.mkFrac (410042410009826525012148356597613862271495411939544636592441126179919312457324) 1282306440911314361769804413091507960938232315477039224493710730681037308076465730553, Q.mkFrac (-1774513332559756398881268869414284845029601968016857900389377387872150564672) 74822709831847316883952370180389800537643334303489210282329197564889500873677074821, Q.mkFrac (2872544221316385019365978984298460438149973672674389909964165345632595268) 2532534116348876290526275996889087480457338345247608738302259507599152023850821061, Q.mkFrac (-44995950543879710032648855194237066273946679876515260065892164555083904) 1712024620709364968985052620949943873081752090089504972621776676476685324534667197]⟩
private def slowS26 : RPState := ⟨[Q.mkFrac (213414062785863262993290174680) 2513967039977734305355865813963, Q.mkFrac (213414062785863262993290174680) 2513967039977734305355865813963, Q.mkFrac (-209086116675925798614387161377318263386677903431597661) 485536174003649835827728850718887968834296194553139638, Q.mkFrac (82979934314643936279309706942324803557905519590779591167) 227635542912044498030566876178705309388479199212996966949, Q.mkFrac (40462563236163557414833879533256071446934994070838557515) 682906628736133494091700628536115928165437597638990900847, Q.mkFrac (-7646950582784261609319509814219325711960005779837513459219) 18438478975875604340475916970475130060466815136252754322869, Q.mkFrac (3925997596239648530195572369889695117143379055493280487915) 12292319317250402893650611313650086706977876757501836215246, Q.mkFrac (2226812364327672293194867553070506342267196047891898873260) 18438478975875604340475916970475130060466815136252754322869, Q.mkFrac (-8096094185912716644973145198457276785078448629114924760440) 18438478975875604340475916970475130060466815136252754322869, Q.mkFrac (650556278652804755853325302966405379073606743860788927300) 2048719886208400482275101885608347784496312792916972702541, Q.mkFrac (4136477115346494951889903063029692479076409439276901139595) 36876957951751208680951833940950260120933630272505508645738, Q.mkFrac (-3993197978349632749433460815680925858899945593800219225) 8877457378852000163926777549578781926079352496992178297, Q.mkFrac (33684724632393826606178119074564532096214305080103118470325) 79900075562127618808728973538725563595356198923761935399099, Q.mkFrac (-23309469908666726547412516962182093601473549809035520675) 302270147145501710499605196237297214106013362889389415129, Q.mkFrac (-157444916408180203494651457664804606445192591574164037020925) 479400453372765712852373841232353381572137193542571612394594, Q.mkFrac (3514111657982594605051169618385204401929450476828851232880) 6146159658625201446825305656825043353488938378750918107623, Q.mkFrac (-10925250627451969317556706534516736681035769358390718267200) 18438478975875604340475916970475130060466815136252754322869, Q.mkFrac (108356437963757322978427055624566987854763318326446437360) 233398468049058282790834392031330760259073609319655118011, Q.mkFrac (-8467413652626885653397143559409254629568327017238692637085) 28682078406917606751851426398516868982948379100837617835574, Q.mkFrac (20271863615417114094592919746168875587025769035079195022165) 129069352831129230383331418793325910423267705953769280260083, Q.mkFrac (-295339912148753646870021141357172237584119475133161024551) 4163527510681588076881658670752448723331216321089331621293, Q.mkFrac (168209121561080323860089389949374130666673362785636773395) 6146159658625201446825305656825043353488938378750918107623, Q.mkFrac (-2330830442061657397040939035470218942559752698292654786969) 258138705662258460766662837586651820846535411907538560520166, Q.mkFrac (327749492984336505324868226644236368054874761632490675348) 129069352831129230383331418793325910423267705953769280260083, Q.mkFrac (-26003998827473101978893173515031184049707378599463169960) 43023117610376410127777139597775303474422568651256426753361, Q.mkFrac (201964865388725457492331800060406698387760491937979773900) 1677901586804679994983308444313236835502480177399000643381079, Q.mkFrac (-5088925971877970074468127057242478116368395282966784635) 258138705662258460766662837586651820846535411907538560520166, Q.mkFrac (5548109054252489699746950328701403619884647198709883) 2142913903965108550425681282647812050450166254660281792313, Q.mkFrac (-166826152748977542475053468547180308666026994225289) 635809619857779460016410930016383795188510866767336355961, Q.mkFrac (832968091713916314408903826560908581062100245385) 43210362514606371069076470971987248216694913275450043609, Q.mkFrac (-1434590009613771414697630648503351734979400691) 1569070100124962531329059231487638486275189870393567598, Q.mkFrac (49494690484261479561633246807206181797537360) 2353605150187443796993588847231457729412784805590351397], [Q.mkFrac (2893518758494013607146827948296674909326989164888336984421832) 1458468525714094881942549234251421550342473848994818890561239, Q.mkFrac (2893518758494013607146827948296674909326989164888336984421832) 1458468525714094881942549234251421550342473848994818890561239, Q.mkFrac (-25478349952562004021414937580023864336378948846226897629754354628132347667129419051777) 13661576307890857326689731489052476206564944000824575600141853682083672999662081812679, Q.mkFrac (-4371671643030576718587824561743758562054414462918150754200143378387433575605663496121) 40984728923672571980069194467157428619694832002473726800425561046251018998986245438037, Q.mkFrac (179478272666513516291828276111315165090033409809339925272066639782133233619780505217009) 191262068310472002573656240846734666891909216011544058401985951549171421995269145377506, Q.mkFrac (-222305604395033863376746598664289909320237595117127691650882519845541160711849626129131) 368862560313053147820622750204416857577253488022263541203830049416259170990876208942333, Q.mkFrac (-12429465678392304270446808211339685010789303344798673617580083981018547292578972456079) 79856842954372330971475028394770659887859002561520972837942588017953016400086601935969, Q.mkFrac (10202594962984425198306736646417742683301341571738028270003945897172571597243334185396520) 18074265455339604243210514760016426021285420913090913518987672421396699378552934238174317, Q.mkFrac (-1007748041593441878099170211396466910441874041061237379263119295531186691333071729266965) 2582037922191372034744359251430918003040774416155844788426810345913814196936133462596331, Q.mkFrac (-232059072957015461216330382403885396748045556439432379395878206456527748761850592920000) 3319763042817478330385604751839751718195281392200371870834470444746332538917885880480997, Q.mkFrac (12747442388559615031405039097664189392807237290391684357387144482193311385641831057615) 32684024331536354870181762676340734215706005267795503650972282859668534138432069146789, Q.mkFrac (-962044271210377007478405047443006481780574128710288752114887665739653951625276710055275) 2582037922191372034744359251430918003040774416155844788426810345913814196936133462596331, Q.mkFrac (3160353839063972774473698216107431773141394394667053007843210879481531966831121019359225) 28771279704418145530008574515944514891025772065736556213898743854468215337288344297501974, Q.mkFrac (6148849854189643879339676184541336483116546398317823953751919214850375007557991041507875) 33566492988487836451676670268601934039530067410025982249548534496879584560169735013752303, Q.mkFrac (-82656591367871013137516752779241316060855516577531292203524559765572015397451876293362125) 234965450919414855161736691880213538276710471870181875746839741478157091921188145096266121, Q.mkFrac (2847703414910024739914754952955147649692246888365563071601237540799328806111377072388520) 7746113766574116104233077754292754009122323248467534365280431037741442590808400387788993, Q.mkFrac (-991126980172338841121220508438462474409427324851297449261248512240282029473427235350) 3447313647785543437575913553312307080161247551609939637418972424451020289634357092919, Q.mkFrac (472164397974484038469134897192844908445857936733096235290766257562536297806814329578840) 2582037922191372034744359251430918003040774416155844788426810345913814196936133462596331, Q.mkFrac (-15925323431390966171461250035080618791908260503225603920529383773682737185598541093552555) 162668389098056438188894632840147834191568788217818221670889051792570294406976408143568853, Q.mkFrac (115805397671401575467137075731020823983522764654339394584025853728822559302903305580293) 2582037922191372034744359251430918003040774416155844788426810345913814196936133462596331, Q.mkFrac (-640490501235541224616553391350157332409761058482314571706739304838060987951194011446611) 36148530910679208486421029520032852042570841826181827037975344842793398757105868476348634, Q.mkFrac (2296561603026727317297422468560527543186973639013612934269447946742859222664550172769541) 379559574562131689107420809960344946446993839174909183898741120849330686949611619001660657, Q.mkFrac (-5796503717915236214586463165060474060992724722905338561900020390039981282669835027) 3250182603010178788565098859920234853674774485360710936699815216938805858398297830997, Q.mkFrac (1165897598348937803259898952129009547639074725270065074824544604516119292534647718544) 2582037922191372034744359251430918003040774416155844788426810345913814196936133462596331, Q.mkFrac (-5280597434066501394477706760997605742459704954760576337746449023199239538846249665463) 54222796366018812729631544280049278063856262739272740556963017264190098135658802714522951, Q.mkFrac (4152145502197922119801757633878454640822720733408376282011544779581884134511693211656) 234965450919414855161736691880213538276710471870181875746839741478157091921188145096266121, Q.mkFrac (-88949007824953644733863542272943757109643287467517626173916192068363559396957383939) 33566492988487836451676670268601934039530067410025982249548534496879584560169735013752303, Q.mkFrac (2030185657386952856466290691118173137550664944436325992701858527837151609250621750313) 6344067174824201089366890680765765533471182740494910645164673019910241481872079917599185267, Q.mkFrac (-7575003142328543138992718692844000668516892612770174004897290787086186624476132863) 253039716374754459404947206640229964297995892783272789265827413899553791299741079334440438, Q.mkFrac (1067786159528913955352548073274468607523097694895636919057729221595110093535118289) 524153698204848523053104928040476354617277206479636492050642500220504281978035092907055193, Q.mkFrac (-367748347799269231565449740158180167364202997771876137412630756927834313047) 4096305534941362297320506480324037022275157719972255084759614509646452982976414800523, Q.mkFrac (570108530350814132872655178178185795146423855897275233506463081797201171936) 296299433694091872839516635410105344611236408411326451130945449531093432435294003904497]⟩
private def slowS27 : RPState := ⟨[Q.mkFrac (30844054961067237375041534594) 507352942773171917144311144729, Q.mkFrac (30844054961067237375041534594) 507352942773171917144311144729, Q.mkFrac (-527507554639376863565139074855088083252410494360187271933) 1551397962291852113500412147937771989228354074842193308858, Q.mkFrac (407831119288491791192292121578673537572923207248864400087) 1084109419432860513048480778076997293677645016154785685708, Q.mkFrac (-28551501654507496342694289352919945257754416953542843021) 231910004672493357172742022114409214884650866857853638953, Q.mkFrac (-6950204315356998534131431794717685602352744892384739784963) 29993693937642474194341301526796925125081512113615737304588, Q.mkFrac (5810447339024237518565644701693562524036502382444950449097) 14996846968821237097170650763398462562540756056807868652294, Q.mkFrac (-22726343896118047384593934252336288442386425745274656310) 105611598371980542937821484249284947623526451104280765157, Q.mkFrac (-1017477430392271390794503712549915593628267519303118635960) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (2896756231856648040012913513377353510325006643611068609100) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (-5422187882211957804439457680469029478787646509397890726765) 14996846968821237097170650763398462562540756056807868652294, Q.mkFrac (2932722551673736090205785585370458102489624323937488878075) 29993693937642474194341301526796925125081512113615737304588, Q.mkFrac (1720613598398253954488271778081339986976481308028482893875) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (-13591244269963128304889706673623294802734238832038008604975) 29993693937642474194341301526796925125081512113615737304588, Q.mkFrac (7634108103552659925243462200742344574996295974898446534575) 14996846968821237097170650763398462562540756056807868652294, Q.mkFrac (-3246312562490847406477307858709423046837150450317409819430) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (2260430619950858285221143996586279628015781850658344196800) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (-1332053698892100964212977960019824458929441697921226723790) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (9453996823562157426415847534401872279533581515390684691515) 104977928781748659680194555343789237937785292397655080566058, Q.mkFrac (-8313497762286720160138921460112529908475178259119079627939) 209955857563497319360389110687578475875570584795310161132116, Q.mkFrac (795136121550009345032749346006074556192240605895130933247) 52488964390874329840097277671894618968892646198827540283029, Q.mkFrac (-151215092207761497082072333735433102263130814370805476247) 29993693937642474194341301526796925125081512113615737304588, Q.mkFrac (152742780492178489636632919565936451782266849094487255599) 104977928781748659680194555343789237937785292397655080566058, Q.mkFrac (-56997985775930372266887160305117795637913027483538650624) 157466893172622989520291833015683856906677938596482620849087, Q.mkFrac (12112085787238859169444995641378366287304291016661857368) 157466893172622989520291833015683856906677938596482620849087, Q.mkFrac (-2170115959356297038728362421877501807136228142807497050) 157466893172622989520291833015683856906677938596482620849087, Q.mkFrac (214591261687265668475707939069864423975407505173493837) 104977928781748659680194555343789237937785292397655080566058, Q.mkFrac (-143005401955919085578933911379528137593236443377153) 584835257837039886797741255397154528901310821156852816524, Q.mkFrac (170097540158528662676656782287752725828210922100051) 7498423484410618548585325381699231281270378028403934326147, Q.mkFrac (-33282867604888892358739135718680766250277157463163) 21719571472085929589005770071128807849196957047790706324012, Q.mkFrac (11173772402778231888942271143005022563124894737) 166543514725143299333994535183166427188448375035941428714, Q.mkFrac (-1337593179804202231404373278989456074820392) 935637723174962355808958062826777680833979635033378813], [Q.mkFrac (39970272098699360861381921007139566872458932123860818372438100) 28057363930925122951177971196685255138173613865210387908695069, Q.mkFrac (39970272098699360861381921007139566872458932123860818372438100) 28057363930925122951177971196685255138173613865210387908695069, Q.mkFrac (-278322718242113081870885760087724104266502089569134935003906349218299493950217862653191315) 171589178104674038079565988772024897902713796014982404116833066261660108193175687384667076, Q.mkFrac (753543720920195225632953607596371759476783896154165421233506325531000834352792230551808505) 2488043082517773552153706837194361019589350042217244859694079460794071568801047467077672602, Q.mkFrac (5194541528086183120914766123848576822493509398610679822275275963636239196819271216760371155) 9952172330071094208614827348777444078357400168868979438776317843176286275204189868310690408, Q.mkFrac (-535770215163392718425816598047561393538054691238083607156721924135892804357804744833866423) 829347694172591184051235612398120339863116680739081619898026486931357189600349155692557534, Q.mkFrac (465181537458216245783451533872491108957524663847437787068994833688045067118607079576602995) 1658695388345182368102471224796240679726233361478163239796052973862714379200698311385115068, Q.mkFrac (501725003398486807923987962607794211834186717226306774482550848508480322336946936419602400) 2902716929604069144179324643393421189520908382586785669643092704259750163601222044923951369, Q.mkFrac (-6262512918964451409168853064042403786717275655983011105895987950255077044731172828283525) 15501826059300769795350198362581688595572274406337974203701429662268358684118675807337524, Q.mkFrac (140268949038586668809151889185959083841763443614938723098816371715024402616117723123185100) 414673847086295592025617806199060169931558340369540809949013243465678594800174577846278767, Q.mkFrac (-5000070910008290504982257932382128589630549570334799817719688876355076946257684703723865) 53506302849844592519434555638588409023426882628327846445033966898797238038732203593068228, Q.mkFrac (-131325222065789481136027351642660841785711037289102540351986717793401400199500773653301825) 829347694172591184051235612398120339863116680739081619898026486931357189600349155692557534, Q.mkFrac (1011711592883305936949327331001201520374677803057854201416983497026651496629970145039794075) 3317390776690364736204942449592481359452466722956326479592105947725428758401396622770230136, Q.mkFrac (-271373139355409181756722740692831398724233371351682947373524816929929724237644126360033675) 829347694172591184051235612398120339863116680739081619898026486931357189600349155692557534, Q.mkFrac (3102732173449052786414732441956543623272399798133144581524138749684635008122475834384938175) 11610867718416276576717298573573684758083633530347142678572370817039000654404888179695805476, Q.mkFrac (-74731467723348332796558086188247163411563254999997610923799547422419432950114749683686340) 414673847086295592025617806199060169931558340369540809949013243465678594800174577846278767, Q.mkFrac (1285077611102175239917227913461715308464103532635435747583474799226015688359346146976025) 12378323793620763941063218095494333430792786279687785371612335625841152083587300831232202, Q.mkFrac (-21538123385544222754919819306431292459228072475850696165587271074696464091155084541285300) 414673847086295592025617806199060169931558340369540809949013243465678594800174577846278767, Q.mkFrac (264245479827651033358287955091990126124878482694441722934906306159205746422718570633376525) 11610867718416276576717298573573684758083633530347142678572370817039000654404888179695805476, Q.mkFrac (-50887372834130194404230013671190198687077520586902346459480189610403767569544306106498735) 5805433859208138288358649286786842379041816765173571339286185408519500327202444089847902738, Q.mkFrac (68939923515554487420873317711313135427175337952867634123499828129109262242475457075934487) 23221735436832553153434597147147369516167267060694285357144741634078001308809776359391610952, Q.mkFrac (-1156582170334682962098076657087908330180740279061071664803738901894339789040040454987205) 1310904419821192516726146613145416021073958624394032237903332189020532331948938988030171586, Q.mkFrac (2659257309786589959580495531300123555126013077634664063859087492125127663219395983907805) 11610867718416276576717298573573684758083633530347142678572370817039000654404888179695805476, Q.mkFrac (-449083673119154368965013735684463596728252199060383099449655410378867481416131188120260) 8708150788812207432537973930180263568562725147760357008929278112779250490803666134771854107, Q.mkFrac (347377151907504304342505894793463232254908569944045728548868935084813406188044127101075) 34832603155248829730151895720721054274250900591041428035717112451117001963214664539087416428, Q.mkFrac (-14227817165235808028809648749962184453208449728524835223271807655767503239245122643544) 8708150788812207432537973930180263568562725147760357008929278112779250490803666134771854107, Q.mkFrac (2583939980540584761551264744628593057122544914635457653243063718949035508753029768175) 11610867718416276576717298573573684758083633530347142678572370817039000654404888179695805476, Q.mkFrac (-396837093672044999372514856041079734906675625148927529724509846952810198274088285) 16171124956011527265622978514726580443013417173185435485476839578048747429533270445258782, Q.mkFrac (342318041939774505946219442107789521561455103010321983189385552497952645786678594195) 162552148057827872074042180030031586613170869424859997500013191438546009161668434515741276664, Q.mkFrac (-590040450133989289218036505825765219100949053614683729357965927612312528067671935) 4469670316381487000771703433189869796253434146638059349715912659656606446607191467405022462, Q.mkFrac (99080271708593284099045514240708088320136500594597245357050033485737428323503) 18420202620438302342756158498530435893310894019588275005667431227454786865793053695974308, Q.mkFrac (-142688381529385454009030471320055084797548994405157314464024242897506625920) 1334173554284082646321123629566456805356630174315973189662827962736211198223328655549541]⟩
private def slowS28 : RPState := ⟨[Q.mkFrac (817265332241265877491873645448) 20439286441274583329118023115581, Q.mkFrac (817265332241265877491873645448) 20439286441274583329118023115581, Q.mkFrac (-14448518137608443238538207195022874080849171406701168756027) 58913764263419511646309208756121551763086919760501974536415, Q.mkFrac (574695070115520466305459623790937628448376301266751891853773) 1708499163639165837742967053927525001129520673054557261556035, Q.mkFrac (-418754835687216125732455395111304835215688643550269366375832) 1708499163639165837742967053927525001129520673054557261556035, Q.mkFrac (476851501684537689480635245030250441656093638273034653455) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (136662217147590776494814637325508431233351603446656446292969) 569499721213055279247655684642508333709840224351519087185345, Q.mkFrac (-38600928036606835897682015576722730625293517030055456777942) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (27560805566322052117481793187395025079744499347478257191872) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (-68873077197225906042595385117231195887387201872091405338) 4952171488809176341283962475152246380085567168274079019003, Q.mkFrac (-14107731479820857471957813026926072901618711677211759725) 62685715048217422041569145255091726330197052762963025557, Q.mkFrac (1870186050878731113884201950929025650423264249471387922123) 4952171488809176341283962475152246380085567168274079019003, Q.mkFrac (-2040388765982531514671068213302263848445486180208873945608) 4952171488809176341283962475152246380085567168274079019003, Q.mkFrac (1756125127301184630083259475070364210751782919708177933183) 4952171488809176341283962475152246380085567168274079019003, Q.mkFrac (-1267837970893176574729886010934543890451294714633410276793) 4952171488809176341283962475152246380085567168274079019003, Q.mkFrac (18151898077380773642955486940065655088161019762284476999700) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (-9881787142470669171554850425633219627900118889827832342016) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (4740106330308608731982082945958491023029773038905830089988) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (-2010507435140479659470919583644202152149691771863703904293) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (3773028409261567360231447898373721762333919649088312273623) 569499721213055279247655684642508333709840224351519087185345, Q.mkFrac (-250274940635136883940227605559775574209809080865753302440) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (365511047293384499687432149472473994786806315200427685027) 569499721213055279247655684642508333709840224351519087185345, Q.mkFrac (-4066007035213677686702086101932116933847166831208962101) 24760857444045881706419812375761231900427835841370395095015, Q.mkFrac (2713060866847353858089458456053367870620191621066374438) 74282572332137645119259437127283695701283507524111185285045, Q.mkFrac (-103832760635850075765182825302466782053164696046690496) 14856514466427529023851887425456739140256701504822237057009, Q.mkFrac (387713862838382613813374071302027887383974164763777250) 341699832727833167548593410785505000225904134610911452311207, Q.mkFrac (-17464552270686445151544601642324634033191513488793993) 113899944242611055849531136928501666741968044870303817437069, Q.mkFrac (9562399112467075047397070103663963572938500913811553) 569499721213055279247655684642508333709840224351519087185345, Q.mkFrac (-815589483591460423181465728384636026458137915766168) 569499721213055279247655684642508333709840224351519087185345, Q.mkFrac (5260214905636993027602348903557770105944147669619) 58913764263419511646309208756121551763086919760501974536415, Q.mkFrac (-395120506164200267044017675594253153804756195) 109134408408761790976874292809167997517056574452542782597, Q.mkFrac (3950190753461705988239250256628165271163882904) 55112876246424704443321517868629838746113570098534105211485], [Q.mkFrac (44339638388496260182354658574874819948508045722226598114473769960) 47207380615817225385724782728757501500920911329814367407601334393, Q.mkFrac (44339638388496260182354658574874819948508045722226598114473769960) 47207380615817225385724782728757501500920911329814367407601334393, Q.mkFrac (-157709951126952275005057048417702679176242396951023303625100157841582227413645226517991161) 124264428540506483201535900249220963331175054495978257479009160428954362336023039258024821, Q.mkFrac (138783292558959321991272436113176285108561588504899288142261070946812312613313179420885457415) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (110985807737142975677122197271195957731403195219712545041930679874090123752803944438403098496) 1315338976101261124688257504138003896860487951839929855415311963140481925326803870546192730285, Q.mkFrac (-29824724583603956927105017917286413303364330194327754479432839547273560904554308555987773117) 73895448095576467679115590120112578475308311901119654798613031637105726141955273626190602825, Q.mkFrac (548498911411495339942345515416053387786993457800776895854565483207025693962433568793071099429) 1315338976101261124688257504138003896860487951839929855415311963140481925326803870546192730285, Q.mkFrac (-60451224418901125081065468191076608434430670402223562826785682997325218148129720317117647390) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (-3430492155223653572352410016093396152068173976838586317098111148163601342137009011994415920) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (2283195767093182993343776849078099108386690230946339672163910914897256666640052385406478062) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (-16244081287267900211125564145190687204828144043605142958693368652117662581798073956560853843) 57188651134837440203837282788608865080890780514779558931100520136542692405513211762877944795, Q.mkFrac (3176182511442876296155231962111113730921377215356043639590935341012321155143341014798536463) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (-2510657771131830284411383589827763465204477027108250154966283486325458267583507898193960640) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (1693533270623700571990120416237970400093500841617116209129762822553541961104283827326608115) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (-998867535242159555980513204725807207062946732724732499838629200717638356454085688464235733) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (59986728649668744650916063495778153393970631334821892638171127881986363818270800107727547284) 1315338976101261124688257504138003896860487951839929855415311963140481925326803870546192730285, Q.mkFrac (-699775010291421234083231193900855005756434715640970703787595509634351871001050259796704) 32970020706887106772484208651159390822421054062913394044750268533412255303341367854272283, Q.mkFrac (32715083220558944765239747450421803661160380669114169223079544033332083443091481616923820) 3705180214369749647009176067994377174254895638985717902578343558142202606554377100130120367, Q.mkFrac (-864266844062644962408739365471514353929786084278350767613136017790799505464156822221792785) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (1436343112649033862700580953361537970705799537581732808441414808607944719966418844074081643) 1315338976101261124688257504138003896860487951839929855415311963140481925326803870546192730285, Q.mkFrac (-2126251471533824601293733570301523731057413631789571294404105586931903652441329268946918976) 6576694880506305623441287520690019484302439759199649277076559815702409626634019352730963651425, Q.mkFrac (1043376341919864282256734225874913552578216891432639854554323644437889185695450606649301) 12292887627114589950357546767644896232341008895700279022573009001312915189970129631272829255, Q.mkFrac (-224588291146957419160846698926778668774866673963489879927464184978703670128094434331725) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (1044341225014064382051552876642700259576964638753499147367890397608676517941369108745406) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (-7935229619704288927118182937870027447443706765851832690176717259563924517488672940208) 11437730226967488040767456557721773016178156102955911786220104027308538481102642352575588959, Q.mkFrac (679377623905547735813183889537641841554228630398274898751408775395322119543287271581582) 6576694880506305623441287520690019484302439759199649277076559815702409626634019352730963651425, Q.mkFrac (-3380902787748914074365782400070738615608259976855262103652104048550826775970346452421) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (342038987112535262704999562811881749893759506247827704584153933212734770609914316681) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (-27037351573295408931821216187537409076781951890644166175727087215533518216131479040) 263067795220252224937651500827600779372097590367985971083062392628096385065360774109238546057, Q.mkFrac (2010545932745666926172577703497898076926131507564777347219475611476852664191831701) 337564869972890023150083784247806309813753545162459874398619884345787396765285949078226452905, Q.mkFrac (-47753476628848444066584064457423168340374807692020834094932681049363001784795081) 212151447758267923336815726473871596267820637393537073454082574700077729891419979120353666175, Q.mkFrac (5476428086324205940460973342449578793491532986780224620382595643382864993141528) 1315338976101261124688257504138003896860487951839929855415311963140481925326803870546192730285]⟩
private def slowS29 : RPState := ⟨[Q.mkFrac (15597834031364392373506913896) 689989195546527542362139889517, Q.mkFrac (15597834031364392373506913896) 689989195546527542362139889517, Q.mkFrac (-105629327748231187512383120021479685326250515322594525579269) 698072370851224796426364622812824683823055838477213523305905, Q.mkFrac (57828562974956969396837067453754998402729071201221234564753) 232690790283741598808788207604274894607685279492404507768635, Q.mkFrac (-188536183067965370105705248573785280185520190550167772435464) 698072370851224796426364622812824683823055838477213523305905, Q.mkFrac (8883505701440829205945765479423800717673289226292287407153) 46538158056748319761757641520854978921537055898480901553727, Q.mkFrac (-225539916465352708963241248221683447841936875989842431803) 5966430520095938430994569425750638323273981525446269429965, Q.mkFrac (-467383135789394270973189020465977059675511115517944579602) 3579858312057563058596741655450382993964388915267761657979, Q.mkFrac (3993225302534964374878934479362821276638361584368709218752) 15512719352249439920585880506951659640512351966160300517909, Q.mkFrac (-23463056456016557214413058923448416705821435177618333138) 74940673199272656621187828535998355751267400802706765787, Q.mkFrac (202687252395971288813866307719512196346654062866959829845) 674466058793453909590690456823985201761406607224360892083, Q.mkFrac (-493855684828166719790331170177318491909258243876665750539) 2023398176380361728772071370471955605284219821673082676249, Q.mkFrac (8967587697660150737543030312301467332678341616906259864) 51882004522573377660822342832614246289338969786489299391, Q.mkFrac (-16870172384847909884927352307512545329811074143116475067) 155646013567720132982467028497842738868016909359467898173, Q.mkFrac (9447562525928858448765497328473770088405577183629619073) 155646013567720132982467028497842738868016909359467898173, Q.mkFrac (-473109101250658819313993139867520838747057993742030052060) 15512719352249439920585880506951659640512351966160300517909, Q.mkFrac (641211355547918220765125296092373319831259348478843207168) 46538158056748319761757641520854978921537055898480901553727, Q.mkFrac (-86852594340633071003467194403226771843956232902171067692) 15512719352249439920585880506951659640512351966160300517909, Q.mkFrac (3523346385414289294049267963725577228526278704346939723) 1723635483583271102287320056327962182279150218462255613101, Q.mkFrac (-3991300989193915076389382744350766853201619980923336401) 5966430520095938430994569425750638323273981525446269429965, Q.mkFrac (699896522544222094242647162746649160131059660861522792) 3579858312057563058596741655450382993964388915267761657979, Q.mkFrac (-3937976103645890918916575022726191190661227555000765857) 77563596761247199602929402534758298202561759830801502589545, Q.mkFrac (117732838938518943557463121675918061277573852706674617) 10116990881901808643860356852359778026421099108365413381245, Q.mkFrac (-70841056719342569788255494445720457801879689161892966) 30350972645705425931581070557079334079263297325096240143735, Q.mkFrac (819673720696814986487961668361230418932308286124352) 2023398176380361728772071370471955605284219821673082676249, Q.mkFrac (-643896058775914329249334460081771971585489991835050) 10739574936172689175790224966351148981893166745803284973937, Q.mkFrac (8853988739520042361647266950174461834912730978843) 1193286104019187686198913885150127664654796305089253885993, Q.mkFrac (-495315628883329746374680551826186583193596687871) 662936724455104270110507713972293147030442391716252158885, Q.mkFrac (4562013507786068190861108522231050838802520886952) 77563596761247199602929402534758298202561759830801502589545, Q.mkFrac (-2370575077120308536120226580047088210526866540423) 698072370851224796426364622812824683823055838477213523305905, Q.mkFrac (192027850803795383421839332883212091216779721) 1501230905056397411669601339382418674888292125757448437217, Q.mkFrac (-53120438162507122373900051745322038323742872) 22518463575845961175044020090736280123324381886361726558255], [Q.mkFrac (29675755231608472276143582125888186860579009896685440220191104) 55701955526600474125895829881349233446677353118864041079714813, Q.mkFrac (29675755231608472276143582125888186860579009896685440220191104) 55701955526600474125895829881349233446677353118864041079714813, Q.mkFrac (-1528210375219245298142303883671052614744959045640816877753829865972169294132603978805954156) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (2918052938095759212988439684059618460226238355617697449757777642956442140201791480710875888) 5453661295242249599617965639420667956012238941389239855669376545181815409103954457873805085, Q.mkFrac (-407663498407136270322541687750044375517843435759628362273083748939885949922470746725037304) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (-85841263734936033216355042453995410045978050237217871973093992867372488879422786804554512) 3029811830690138666454425355233704420006799411882911030927431413989897449502196921041002825, Q.mkFrac (26386300460529168941484861461776642754197867554736026741321734793768942663143886499316588) 139837469108775630759435016395401742461852280548442047581266065261072189977024473278815515, Q.mkFrac (-2380696484189501692084078873634136209428256477100844103572722338046447072972194462826208) 9322497940585042050629001093026782830790152036562803172084404350738145998468298218587701, Q.mkFrac (10112839663505536177275780755747934456014673159335478853810165710322246256754751665123728) 40397491075868515552725671403116058933423992158438813745699085519865299326695958947213371, Q.mkFrac (-3235289429233796214475201128687795916475828712052455859399428351083094193621188564537568) 15807713899252897390197001853393240452209388235910840161360511725164682345228853501083493, Q.mkFrac (1284263237366866670167042972933716826287801952263704172201100883948671561374300134711356) 8782063277362720772331667696329578029005215686617133422978062069535934636238251945046385, Q.mkFrac (-491322499016041197955833961199522969146289794205010720859031645531897503578079777674704) 5269237966417632463399000617797746817403129411970280053786837241721560781742951167027831, Q.mkFrac (65202011852156568800940954661570991776391093659089767082084315380310024962702986394984) 1215977992250222876169000142568710804016106787377756935489270132704975565017604115467961, Q.mkFrac (-147362012718441200826736819560006890606283754184747605724337705347810876874486092658064) 5269237966417632463399000617797746817403129411970280053786837241721560781742951167027831, Q.mkFrac (5376789167900682938379918907430026601070204989385901249617097531338800022286306048828) 405325997416740958723000047522903601338702262459252311829756710901658521672534705155987, Q.mkFrac (-10412042731628402011765937661422402885357139062057690560117167653683523376712962830034752) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (272692350777635435265072204587387297660602424734724666293826007584833855090360791781408) 121192473227605546658177014209348176800271976475316441237097256559595897980087876841640113, Q.mkFrac (-32440709147349550908200081911804536275918039251431386445872249585729825358292508154688) 40397491075868515552725671403116058933423992158438813745699085519865299326695958947213371, Q.mkFrac (94424209855296644469119207073599398236998467188466280451148492403370495663398714375252) 363577419682816639974531042628044530400815929425949323711291769678787693940263630524920339, Q.mkFrac (-1178425826527651152270967156999196170144481329774771064599905757242751298219054041456) 15537496567641736751048335155044638051316920060938005286807340584563576664113830364312835, Q.mkFrac (4640051371587244035228157157397059112395667276427397079245960970650736140907026796952) 233062448514626051265725027325669570769753800914070079302110108768453649961707455464692525, Q.mkFrac (-8490263722422382485647253349832976460934280016210080384037585142521756230353284733168) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (25608789549568496401484058709234457051562117962819246049117710845498962507741409148) 26346189832088162316995003088988734087015647059851400268934186208607803908714755835139155, Q.mkFrac (-323292346247905742240655977047400659871660709889432668840569834673124456247793710432) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (1340824883542813679568966843195331682472597464109533853494328501960285490539154864) 47423141697758692170591005560179721356628164707732520484081535175494047035686560503250479, Q.mkFrac (-2690305696694808023107084995911212503027130048711353328406277220742765147224925792) 699187345543878153797175081977008712309261402742210237906330326305360949885122366394077575, Q.mkFrac (17749869923612602604758363844423251981516305400319108721229528570310260008496228) 40397491075868515552725671403116058933423992158438813745699085519865299326695958947213371, Q.mkFrac (-17181229184258639833104784558166258804685697636783925774259874650682063984452272) 419512407326326892278305049186205227385556841645326142743798195783216569931073419836446545, Q.mkFrac (604578941472089127071254368323665187087924840314095158816474535740557711267288) 201987455379342577763628357015580294667119960792194068728495427599326496633479794736066855, Q.mkFrac (-292457078169191809092051042364818987788345097658202598153538019024477180090128) 1817887098414083199872655213140222652004079647129746618556458848393938469701318152624601695, Q.mkFrac (154214410453341531759586863117564209372421284020813416041699838506708763212324) 27268306476211247998089828197103339780061194706946199278346882725909077045519772289369025425, Q.mkFrac (-5498314638036852846547396781448099147480339634322899423953581949192506317952) 56354500050836579196052311607346902212126469061022145175250224300212092560740862731362652545]⟩
private def slowS30 : RPState := ⟨[Q.mkFrac (6353187064824793828670486192) 707132428245467731971383265067, Q.mkFrac (6353187064824793828670486192) 707132428245467731971383265067, Q.mkFrac (-508254965185983506293638895360) 7778456710700145051685215915737, Q.mkFrac (975401072893688934872351115360) 7778456710700145051685215915737, Q.mkFrac (-1387237081448802040707343808512) 7778456710700145051685215915737, Q.mkFrac (1625668454822814891453918525600) 7778456710700145051685215915737, Q.mkFrac (-1645000728339626744217154313472) 7778456710700145051685215915737, Q.mkFrac (1473045242847984474902057042400) 7778456710700145051685215915737, Q.mkFrac (-1183986129259290504159895142400) 7778456710700145051685215915737, Q.mkFrac (861627405785178987988236191520) 7778456710700145051685215915737, Q.mkFrac (-51889636000311893284446624000) 707132428245467731971383265067, Q.mkFrac (31393229780188695437090207520) 707132428245467731971383265067, Q.mkFrac (-17376994381499796820837939200) 707132428245467731971383265067, Q.mkFrac (96870709998256679846719831200) 7778456710700145051685215915737, Q.mkFrac (-44938838247711974556111448320) 7778456710700145051685215915737, Q.mkFrac (19065112721550388495688364000) 7778456710700145051685215915737, Q.mkFrac (-7384463518436916432939909120) 7778456710700145051685215915737, Q.mkFrac (2605114693393882872460490400) 7778456710700145051685215915737, Q.mkFrac (-834460860760868067896390400) 7778456710700145051685215915737, Q.mkFrac (241736099972268755718380256) 7778456710700145051685215915737, Q.mkFrac (-63023913957247842455500800) 7778456710700145051685215915737, Q.mkFrac (1336228175728187428984416) 707132428245467731971383265067, Q.mkFrac (-276701509028555476673280) 707132428245467731971383265067, Q.mkFrac (50404648166703115413280) 707132428245467731971383265067, Q.mkFrac (-87812710303277109952512) 7778456710700145051685215915737, Q.mkFrac (11910361097992229540000) 7778456710700145051685215915737, Q.mkFrac (-1356025954061936365312) 7778456710700145051685215915737, Q.mkFrac (126063930895627373280) 7778456710700145051685215915737, Q.mkFrac (-9191520478219233280) 7778456710700145051685215915737, Q.mkFrac (492989076669794336) 7778456710700145051685215915737, Q.mkFrac (-17297525155564800) 7778456710700145051685215915737, Q.mkFrac (9609736197536) 250917958409682098441458577927], [Q.mkFrac (415632812125860839049379840389124806610543470870195824413424) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (415632812125860839049379840389124806610543470870195824413424) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (-8312656242517216780987596807782496132210869417403916488268480) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (7090206795088214313195303159579187877473976856020987592934880) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-5672165436070571450556242527663350301979181484816790074347904) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (4254124077052928587917181895747512726484386113612592555760928) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-2989384486577733602320181872687441375367406458214254228372544) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (1966700320116930001526435442557527220636451617246219887087200) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-1210277120071956924016267964650785981930124072151519930515200) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (695909344041375231309354079674201939609821341487123960046240) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-33946797270310986893139223398741558029747382511567022441280) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (16973398635155493446569611699370779014873691255783511220640) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (-7894604016351392300730051953195711169708693607341168009600) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (37499369077669113428467746777679628056116294634870548045600) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-14999747631067645371387098711071851222446517853948219218240) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (5543384994090216767686536480178727625686756598198254928480) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-1887109785222201452829459227294886000233789480237703805440) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (589721807881937954009206008529651875073059212574282439200) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-168491945109125129716916002437043392878016917878366411200) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (43807905728372533726398160633631282148284398648375266912) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-10307742524322949112093684854972066387831623211382415744) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (198225817775441329078724708749462815150608138680431072) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (-37401097693479496052589567688577889651058139373666240) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (6233516282246582675431594614762981608509689895611040) 1951754477426971614548339748016961876017706709237203080137199, Q.mkFrac (-9973626051594532280690551383620770573615503832977664) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (1246703256449316535086318922952596321701937979122208) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-131231921731507003693296728731852244389677682012864) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (11313096700991983077008338683780365895661869139040) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-766989606846914106915819571781719721739787738240) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (38349480342345705345790978589085986086989386912) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (-1257360011224449355599704216035606101212766784) 21469299251696687760031737228186580636194773801609233881509189, Q.mkFrac (628680005612224677799852108017803050606383392) 665548276802597320560983854073783999722037987849886250326784859]⟩
private def slowS31 : RPState := ⟨[Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0], [Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0, Q.ofNat 0]⟩

private def getSlowS : Nat → RPState
  | 0 => slowS0
  | 1 => slowS1
  | 2 => slowS2
  | 3 => slowS3
  | 4 => slowS4
  | 5 => slowS5
  | 6 => slowS6
  | 7 => slowS7
  | 8 => slowS8
  | 9 => slowS9
  | 10 => slowS10
  | 11 => slowS11
  | 12 => slowS12
  | 13 => slowS13
  | 14 => slowS14
  | 15 => slowS15
  | 16 => slowS16
  | 17 => slowS17
  | 18 => slowS18
  | 19 => slowS19
  | 20 => slowS20
  | 21 => slowS21
  | 22 => slowS22
  | 23 => slowS23
  | 24 => slowS24
  | 25 => slowS25
  | 26 => slowS26
  | 27 => slowS27
  | 28 => slowS28
  | 29 => slowS29
  | 30 => slowS30
  | 31 => slowS31
  | _ => ⟨[], []⟩

private theorem slowChk0 : rpEqvB (diagStepRP dSlowList slowS0) slowS1 = true := rfl
private theorem slowNz0 : rpNzB bimodalHeadDim slowS0 = true := rfl
private theorem slowTol0 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS0.r slowS0.r) = true := rfl
private theorem slowChk1 : rpEqvB (diagStepRP dSlowList slowS1) slowS2 = true := rfl
private theorem slowNz1 : rpNzB bimodalHeadDim slowS1 = true := rfl
private theorem slowTol1 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS1.r slowS1.r) = true := rfl
private theorem slowChk2 : rpEqvB (diagStepRP dSlowList slowS2) slowS3 = true := rfl
private theorem slowNz2 : rpNzB bimodalHeadDim slowS2 = true := rfl
private theorem slowTol2 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS2.r slowS2.r) = true := rfl
private theorem slowChk3 : rpEqvB (diagStepRP dSlowList slowS3) slowS4 = true := rfl
private theorem slowNz3 : rpNzB bimodalHeadDim slowS3 = true := rfl
private theorem slowTol3 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS3.r slowS3.r) = true := rfl
private theorem slowChk4 : rpEqvB (diagStepRP dSlowList slowS4) slowS5 = true := rfl
private theorem slowNz4 : rpNzB bimodalHeadDim slowS4 = true := rfl
private theorem slowTol4 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS4.r slowS4.r) = true := rfl
private theorem slowChk5 : rpEqvB (diagStepRP dSlowList slowS5) slowS6 = true := rfl
private theorem slowNz5 : rpNzB bimodalHeadDim slowS5 = true := rfl
private theorem slowTol5 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS5.r slowS5.r) = true := rfl
private theorem slowChk6 : rpEqvB (diagStepRP dSlowList slowS6) slowS7 = true := rfl
private theorem slowNz6 : rpNzB bimodalHeadDim slowS6 = true := rfl
private theorem slowTol6 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS6.r slowS6.r) = true := rfl
private theorem slowChk7 : rpEqvB (diagStepRP dSlowList slowS7) slowS8 = true := rfl
private theorem slowNz7 : rpNzB bimodalHeadDim slowS7 = true := rfl
private theorem slowTol7 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS7.r slowS7.r) = true := rfl
private theorem slowChk8 : rpEqvB (diagStepRP dSlowList slowS8) slowS9 = true := rfl
private theorem slowNz8 : rpNzB bimodalHeadDim slowS8 = true := rfl
private theorem slowTol8 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS8.r slowS8.r) = true := rfl
private theorem slowChk9 : rpEqvB (diagStepRP dSlowList slowS9) slowS10 = true := rfl
private theorem slowNz9 : rpNzB bimodalHeadDim slowS9 = true := rfl
private theorem slowTol9 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS9.r slowS9.r) = true := rfl
private theorem slowChk10 : rpEqvB (diagStepRP dSlowList slowS10) slowS11 = true := rfl
private theorem slowNz10 : rpNzB bimodalHeadDim slowS10 = true := rfl
private theorem slowTol10 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS10.r slowS10.r) = true := rfl
private theorem slowChk11 : rpEqvB (diagStepRP dSlowList slowS11) slowS12 = true := rfl
private theorem slowNz11 : rpNzB bimodalHeadDim slowS11 = true := rfl
private theorem slowTol11 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS11.r slowS11.r) = true := rfl
private theorem slowChk12 : rpEqvB (diagStepRP dSlowList slowS12) slowS13 = true := rfl
private theorem slowNz12 : rpNzB bimodalHeadDim slowS12 = true := rfl
private theorem slowTol12 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS12.r slowS12.r) = true := rfl
private theorem slowChk13 : rpEqvB (diagStepRP dSlowList slowS13) slowS14 = true := rfl
private theorem slowNz13 : rpNzB bimodalHeadDim slowS13 = true := rfl
private theorem slowTol13 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS13.r slowS13.r) = true := rfl
private theorem slowChk14 : rpEqvB (diagStepRP dSlowList slowS14) slowS15 = true := rfl
private theorem slowNz14 : rpNzB bimodalHeadDim slowS14 = true := rfl
private theorem slowTol14 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS14.r slowS14.r) = true := rfl
private theorem slowChk15 : rpEqvB (diagStepRP dSlowList slowS15) slowS16 = true := rfl
private theorem slowNz15 : rpNzB bimodalHeadDim slowS15 = true := rfl
private theorem slowTol15 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS15.r slowS15.r) = true := rfl
private theorem slowChk16 : rpEqvB (diagStepRP dSlowList slowS16) slowS17 = true := rfl
private theorem slowNz16 : rpNzB bimodalHeadDim slowS16 = true := rfl
private theorem slowTol16 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS16.r slowS16.r) = true := rfl
private theorem slowChk17 : rpEqvB (diagStepRP dSlowList slowS17) slowS18 = true := rfl
private theorem slowNz17 : rpNzB bimodalHeadDim slowS17 = true := rfl
private theorem slowTol17 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS17.r slowS17.r) = true := rfl
private theorem slowChk18 : rpEqvB (diagStepRP dSlowList slowS18) slowS19 = true := rfl
private theorem slowNz18 : rpNzB bimodalHeadDim slowS18 = true := rfl
private theorem slowTol18 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS18.r slowS18.r) = true := rfl
private theorem slowChk19 : rpEqvB (diagStepRP dSlowList slowS19) slowS20 = true := rfl
private theorem slowNz19 : rpNzB bimodalHeadDim slowS19 = true := rfl
private theorem slowTol19 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS19.r slowS19.r) = true := rfl
private theorem slowChk20 : rpEqvB (diagStepRP dSlowList slowS20) slowS21 = true := rfl
private theorem slowNz20 : rpNzB bimodalHeadDim slowS20 = true := rfl
private theorem slowTol20 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS20.r slowS20.r) = true := rfl
private theorem slowChk21 : rpEqvB (diagStepRP dSlowList slowS21) slowS22 = true := rfl
private theorem slowNz21 : rpNzB bimodalHeadDim slowS21 = true := rfl
private theorem slowTol21 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS21.r slowS21.r) = true := rfl
private theorem slowChk22 : rpEqvB (diagStepRP dSlowList slowS22) slowS23 = true := rfl
private theorem slowNz22 : rpNzB bimodalHeadDim slowS22 = true := rfl
private theorem slowTol22 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS22.r slowS22.r) = true := rfl
private theorem slowChk23 : rpEqvB (diagStepRP dSlowList slowS23) slowS24 = true := rfl
private theorem slowNz23 : rpNzB bimodalHeadDim slowS23 = true := rfl
private theorem slowTol23 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS23.r slowS23.r) = true := rfl
private theorem slowChk24 : rpEqvB (diagStepRP dSlowList slowS24) slowS25 = true := rfl
private theorem slowNz24 : rpNzB bimodalHeadDim slowS24 = true := rfl
private theorem slowTol24 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS24.r slowS24.r) = true := rfl
private theorem slowChk25 : rpEqvB (diagStepRP dSlowList slowS25) slowS26 = true := rfl
private theorem slowNz25 : rpNzB bimodalHeadDim slowS25 = true := rfl
private theorem slowTol25 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS25.r slowS25.r) = true := rfl
private theorem slowChk26 : rpEqvB (diagStepRP dSlowList slowS26) slowS27 = true := rfl
private theorem slowNz26 : rpNzB bimodalHeadDim slowS26 = true := rfl
private theorem slowTol26 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS26.r slowS26.r) = true := rfl
private theorem slowChk27 : rpEqvB (diagStepRP dSlowList slowS27) slowS28 = true := rfl
private theorem slowNz27 : rpNzB bimodalHeadDim slowS27 = true := rfl
private theorem slowTol27 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS27.r slowS27.r) = true := rfl
private theorem slowChk28 : rpEqvB (diagStepRP dSlowList slowS28) slowS29 = true := rfl
private theorem slowNz28 : rpNzB bimodalHeadDim slowS28 = true := rfl
private theorem slowTol28 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS28.r slowS28.r) = true := rfl
private theorem slowChk29 : rpEqvB (diagStepRP dSlowList slowS29) slowS30 = true := rfl
private theorem slowNz29 : rpNzB bimodalHeadDim slowS29 = true := rfl
private theorem slowTol29 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS29.r slowS29.r) = true := rfl
private theorem slowChk30 : rpEqvB (diagStepRP dSlowList slowS30) slowS31 = true := rfl
private theorem slowNz30 : rpNzB bimodalHeadDim slowS30 = true := rfl
private theorem slowTol30 : Q.blt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF slowS30.r slowS30.r) = true := rfl

private theorem diagMat_all_pos_isSymSPD (n : Nat) (d : List Q) (hlen : d.length = n)
    (hAll : d.all (fun c => Q.blt Q.zero c) = true) : isSymSPD n (diagMat d) := by
  have hMem : ∀ l : List Q, l.all (fun c => Q.blt Q.zero c) = true → ∀ c ∈ l, Q.lt Q.zero c := by
    intro l
    induction l with
    | nil => intro _ c hc; cases hc
    | cons a xs ih =>
      intro ha c hc
      cases h0 : Q.blt Q.zero a with
      | false => change (Q.blt Q.zero a && xs.all (fun c => Q.blt Q.zero c)) = true at ha; rw [h0] at ha; cases ha
      | true =>
        change (Q.blt Q.zero a && xs.all (fun c => Q.blt Q.zero c)) = true at ha
        rw [h0] at ha
        cases hc with
        | head _ => exact q_lt_of_blt h0
        | tail _ ht => exact ih ha c ht
  rw [← hlen]
  exact diagMat_isSymSPD d (hMem d hAll)

private theorem dFast_isSymSPD : isSymSPD bimodalHeadDim (diagMat dFastList) :=
  diagMat_all_pos_isSymSPD bimodalHeadDim dFastList rfl (by decide)

private theorem dSlow_isSymSPD : isSymSPD bimodalHeadDim (diagMat dSlowList) :=
  diagMat_all_pos_isSymSPD bimodalHeadDim dSlowList rfl (by decide)

private theorem bimodal_init_eqv (d : List Q) (hd : d.length = bimodalHeadDim) (s0 : RPState)
    (hs0 : rpEqvB ⟨qBimodalList, qBimodalList⟩ s0 = true) :
    cgRPStateEqv (cgInit (diagMat d) qBimodalList (vecZero bimodalHeadDim)) s0 := by
  have hB := rpEqvB_true_iff ⟨qBimodalList, qBimodalList⟩ s0 hs0
  have hzMv : vecEqv (matVec (diagMat d) (vecZero bimodalHeadDim)) (vecZero bimodalHeadDim) := by
    have h1 := matVec_diagMat_eqv d (vecZero bimodalHeadDim) (hd.trans (vecZero_length bimodalHeadDim).symm)
    have h2 : vecEqv (vecElemMul d (vecZero bimodalHeadDim)) (vecZero bimodalHeadDim) := by
      have hAux : ∀ xs : List Q, ∀ m : Nat, xs.length = m → vecEqv (vecElemMul xs (vecZero m)) (vecZero m) := by
        intro xs
        induction xs with
        | nil => intro m hm; rw [← hm]; trivial
        | cons a as ih =>
          intro m hm
          cases m with
          | zero => exact False.elim (Nat.noConfusion hm)
          | succ m' => exact ⟨q_mul_zero a, ih m' (Nat.succ.inj hm)⟩
      exact hAux d bimodalHeadDim hd
    exact vecEqv_trans h1 h2
  have hSubZ : vecEqv (vecSub qBimodalList (matVec (diagMat d) (vecZero bimodalHeadDim))) qBimodalList := by
    have hSub0 : vecEqv (vecSub qBimodalList (vecZero bimodalHeadDim)) qBimodalList := by
      have hAux : ∀ v : List Q, ∀ m : Nat, v.length = m → vecEqv (vecSub v (vecZero m)) v := by
        intro v
        induction v with
        | nil => intro m hm; rw [← hm]; trivial
        | cons a as ih =>
          intro m hm
          cases m with
          | zero => exact False.elim (Nat.noConfusion hm)
          | succ m' => exact ⟨q_sub_zero a, ih m' (Nat.succ.inj hm)⟩
      exact hAux qBimodalList bimodalHeadDim rfl
    exact vecEqv_trans (vecSub_congr (vecEqv_refl qBimodalList) hzMv) hSub0
  exact ⟨vecEqv_trans hSubZ hB.1, vecEqv_trans hSubZ hB.2⟩

private theorem fastStepSpec : ∀ k : Nat, k + 1 < 5 →
    let s := getFastS k
    let s' := getFastS (k + 1)
    s.r.length = bimodalHeadDim ∧ s.p.length = bimodalHeadDim ∧
    ¬ vecEqv s.r (vecZero bimodalHeadDim) ∧ ¬ vecEqv s.p (vecZero bimodalHeadDim) ∧
    rpEqvB (diagStepRP dFastList s) s' = true
  | 0 => fun _ => rpStepPack dFastList bimodalHeadDim fastS0 fastS1 fastNz0 fastChk0
  | 1 => fun _ => rpStepPack dFastList bimodalHeadDim fastS1 fastS2 fastNz1 fastChk1
  | 2 => fun _ => rpStepPack dFastList bimodalHeadDim fastS2 fastS3 fastNz2 fastChk2
  | 3 => fun _ => rpStepPack dFastList bimodalHeadDim fastS3 fastS4 fastNz3 fastChk3
  | k + 4 => fun hk => False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 k) (Nat.lt_of_succ_lt_succ hk))

private theorem fastTolSpec : ∀ k : Nat, k < 4 →
    Q.lt (Q.mul tolRelSqDef (dotQF fastS0.r fastS0.r)) (dotQF (getFastS k).r (getFastS k).r)
  | 0 => fun _ => q_lt_of_blt fastTol0
  | 1 => fun _ => q_lt_of_blt fastTol1
  | 2 => fun _ => q_lt_of_blt fastTol2
  | 3 => fun _ => q_lt_of_blt fastTol3
  | k + 4 => fun hk => False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 k) hk)

private theorem slowStepSpec : ∀ k : Nat, k + 1 < 32 →
    let s := getSlowS k
    let s' := getSlowS (k + 1)
    s.r.length = bimodalHeadDim ∧ s.p.length = bimodalHeadDim ∧
    ¬ vecEqv s.r (vecZero bimodalHeadDim) ∧ ¬ vecEqv s.p (vecZero bimodalHeadDim) ∧
    rpEqvB (diagStepRP dSlowList s) s' = true
  | 0 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS0 slowS1 slowNz0 slowChk0
  | 1 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS1 slowS2 slowNz1 slowChk1
  | 2 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS2 slowS3 slowNz2 slowChk2
  | 3 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS3 slowS4 slowNz3 slowChk3
  | 4 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS4 slowS5 slowNz4 slowChk4
  | 5 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS5 slowS6 slowNz5 slowChk5
  | 6 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS6 slowS7 slowNz6 slowChk6
  | 7 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS7 slowS8 slowNz7 slowChk7
  | 8 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS8 slowS9 slowNz8 slowChk8
  | 9 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS9 slowS10 slowNz9 slowChk9
  | 10 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS10 slowS11 slowNz10 slowChk10
  | 11 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS11 slowS12 slowNz11 slowChk11
  | 12 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS12 slowS13 slowNz12 slowChk12
  | 13 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS13 slowS14 slowNz13 slowChk13
  | 14 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS14 slowS15 slowNz14 slowChk14
  | 15 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS15 slowS16 slowNz15 slowChk15
  | 16 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS16 slowS17 slowNz16 slowChk16
  | 17 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS17 slowS18 slowNz17 slowChk17
  | 18 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS18 slowS19 slowNz18 slowChk18
  | 19 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS19 slowS20 slowNz19 slowChk19
  | 20 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS20 slowS21 slowNz20 slowChk20
  | 21 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS21 slowS22 slowNz21 slowChk21
  | 22 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS22 slowS23 slowNz22 slowChk22
  | 23 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS23 slowS24 slowNz23 slowChk23
  | 24 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS24 slowS25 slowNz24 slowChk24
  | 25 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS25 slowS26 slowNz25 slowChk25
  | 26 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS26 slowS27 slowNz26 slowChk26
  | 27 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS27 slowS28 slowNz27 slowChk27
  | 28 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS28 slowS29 slowNz28 slowChk28
  | 29 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS29 slowS30 slowNz29 slowChk29
  | 30 => fun _ => rpStepPack dSlowList bimodalHeadDim slowS30 slowS31 slowNz30 slowChk30
  | k + 31 => fun hk => False.elim (Nat.not_lt.mpr (Nat.le_add_left 31 k) (Nat.lt_of_succ_lt_succ hk))

private theorem slowTolSpec : ∀ k : Nat, k < 31 →
    Q.lt (Q.mul tolRelSqDef (dotQF slowS0.r slowS0.r)) (dotQF (getSlowS k).r (getSlowS k).r)
  | 0 => fun _ => q_lt_of_blt slowTol0
  | 1 => fun _ => q_lt_of_blt slowTol1
  | 2 => fun _ => q_lt_of_blt slowTol2
  | 3 => fun _ => q_lt_of_blt slowTol3
  | 4 => fun _ => q_lt_of_blt slowTol4
  | 5 => fun _ => q_lt_of_blt slowTol5
  | 6 => fun _ => q_lt_of_blt slowTol6
  | 7 => fun _ => q_lt_of_blt slowTol7
  | 8 => fun _ => q_lt_of_blt slowTol8
  | 9 => fun _ => q_lt_of_blt slowTol9
  | 10 => fun _ => q_lt_of_blt slowTol10
  | 11 => fun _ => q_lt_of_blt slowTol11
  | 12 => fun _ => q_lt_of_blt slowTol12
  | 13 => fun _ => q_lt_of_blt slowTol13
  | 14 => fun _ => q_lt_of_blt slowTol14
  | 15 => fun _ => q_lt_of_blt slowTol15
  | 16 => fun _ => q_lt_of_blt slowTol16
  | 17 => fun _ => q_lt_of_blt slowTol17
  | 18 => fun _ => q_lt_of_blt slowTol18
  | 19 => fun _ => q_lt_of_blt slowTol19
  | 20 => fun _ => q_lt_of_blt slowTol20
  | 21 => fun _ => q_lt_of_blt slowTol21
  | 22 => fun _ => q_lt_of_blt slowTol22
  | 23 => fun _ => q_lt_of_blt slowTol23
  | 24 => fun _ => q_lt_of_blt slowTol24
  | 25 => fun _ => q_lt_of_blt slowTol25
  | 26 => fun _ => q_lt_of_blt slowTol26
  | 27 => fun _ => q_lt_of_blt slowTol27
  | 28 => fun _ => q_lt_of_blt slowTol28
  | 29 => fun _ => q_lt_of_blt slowTol29
  | 30 => fun _ => q_lt_of_blt slowTol30
  | k + 31 => fun hk => False.elim (Nat.not_lt.mpr (Nat.le_add_left 31 k) hk)

private theorem fastInitB : rpEqvB ⟨qBimodalList, qBimodalList⟩ fastS0 = true := rfl
private theorem fastS4ZeroB : vecZeroB fastS4.r = true := rfl
private theorem slowInitB : rpEqvB ⟨qBimodalList, qBimodalList⟩ slowS0 = true := rfl
private theorem slowS31ZeroB : vecZeroB slowS31.r = true := rfl

private theorem rp_true_zero_of_step_and_check (A : List (List Q)) (q x0 : List Q) (k n : Nat) (s : RPState)
    (h : cgRPStateEqv (cgTrace A q x0 k) s)
    (hlen : s.r.length = n) (hz : vecZeroB s.r = true) :
    True ∧ vecEqv (cgRes A q x0 k) (vecZero n) :=
  ⟨True.intro, vecEqv_trans h.1 (vecEqv_vecZero_len rfl hlen ((vecZeroB_true_iff _).mp hz))⟩

private theorem and_of_and_right {P Q R : Prop} (hp : P) (hq : R ∧ Q) : P ∧ Q :=
  ⟨hp, hq.2⟩

private theorem and_cons_right {P Q R S : Prop} (hp : P) (hq : R ∧ Q) (hr : S) : P ∧ Q ∧ S :=
  ⟨hp, hq.2, hr⟩

private theorem bimodal_fast_lt4 :
    ∀ k : Nat, k < 4 →
      ¬ vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k)) := by
  have hInit : cgRPStateEqv (cgInit (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim)) (getFastS 0) :=
    bimodal_init_eqv dFastList rfl fastS0 fastInitB
  have hTr := diagRP_trace_of_steps bimodalHeadDim 5 dFastList qBimodalList dFast_isSymSPD rfl rfl getFastS hInit fastStepSpec
  intro k hk
  have hK5 : k < 5 := Nat.lt_trans hk (by decide)
  rcases fastStepSpec k (Nat.succ_lt_succ hk) with ⟨_, _, hrnz, _, _⟩
  have hEqK := hTr k hK5
  have hEq0 := hTr 0 (by decide)
  have hNz : ¬ vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) :=
    fun hz => hrnz (vecEqv_trans (vecEqv_symm hEqK.1) hz)
  have h0Eq : Q.eqv (dotQF fastS0.r fastS0.r)
                    (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 0)) :=
    q_eqv_trans (dotQF_eqv _ _) (dotQ_congr (vecEqv_symm hEq0.1) (vecEqv_symm hEq0.1))
  have hKEq : Q.eqv (dotQF (getFastS k).r (getFastS k).r)
                    (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k)) :=
    q_eqv_trans (dotQF_eqv _ _) (dotQ_congr (vecEqv_symm hEqK.1) (vecEqv_symm hEqK.1))
  have hLt := (q_lt_congr (q_mul_congr (q_eqv_refl tolRelSqDef) h0Eq) hKEq).mp (fastTolSpec k hk)
  exact ⟨hNz, hLt⟩

private theorem bimodal_fast_step4 :
    cgRPStateEqv (cgTrace (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 4) (getFastS 4) := by
  have hInit : cgRPStateEqv (cgInit (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim)) (getFastS 0) :=
    bimodal_init_eqv dFastList rfl fastS0 fastInitB
  have hTr := diagRP_trace_of_steps bimodalHeadDim 5 dFastList qBimodalList dFast_isSymSPD rfl rfl getFastS hInit fastStepSpec
  exact hTr 4 (Nat.lt_succ_self 4)

private theorem bimodal_fast_trace :
    (∀ k : Nat, k < 4 →
      ¬ vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 4) (vecZero bimodalHeadDim) :=
  and_of_and_right bimodal_fast_lt4
    (rp_true_zero_of_step_and_check (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 4 bimodalHeadDim (getFastS 4)
      bimodal_fast_step4 rfl fastS4ZeroB)

private theorem bimodal_slow_le30 :
    ∀ k : Nat, k ≤ 30 →
      ¬ vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k)) := by
  have hInit : cgRPStateEqv (cgInit (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim)) (getSlowS 0) :=
    bimodal_init_eqv dSlowList rfl slowS0 slowInitB
  have hTr := diagRP_trace_of_steps bimodalHeadDim 32 dSlowList qBimodalList dSlow_isSymSPD rfl rfl getSlowS hInit slowStepSpec
  intro k hk
  have hk31 : k < 31 := Nat.lt_succ_of_le hk
  have hK32 : k < 32 := Nat.lt_trans hk31 (by decide)
  rcases slowStepSpec k (Nat.succ_lt_succ hk31) with ⟨_, _, hrnz, _, _⟩
  have hEqK := hTr k hK32
  have hEq0 := hTr 0 (by decide)
  have hNz : ¬ vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) :=
    fun hz => hrnz (vecEqv_trans (vecEqv_symm hEqK.1) hz)
  have h0Eq : Q.eqv (dotQF slowS0.r slowS0.r)
                    (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 0)) :=
    q_eqv_trans (dotQF_eqv _ _) (dotQ_congr (vecEqv_symm hEq0.1) (vecEqv_symm hEq0.1))
  have hKEq : Q.eqv (dotQF (getSlowS k).r (getSlowS k).r)
                    (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k)) :=
    q_eqv_trans (dotQF_eqv _ _) (dotQ_congr (vecEqv_symm hEqK.1) (vecEqv_symm hEqK.1))
  have hLt := (q_lt_congr (q_mul_congr (q_eqv_refl tolRelSqDef) h0Eq) hKEq).mp (slowTolSpec k hk31)
  exact ⟨hNz, hLt⟩

private theorem bimodal_slow_step31 :
    cgRPStateEqv (cgTrace (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 31) (getSlowS 31) := by
  have hInit : cgRPStateEqv (cgInit (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim)) (getSlowS 0) :=
    bimodal_init_eqv dSlowList rfl slowS0 slowInitB
  have hTr := diagRP_trace_of_steps bimodalHeadDim 32 dSlowList qBimodalList dSlow_isSymSPD rfl rfl getSlowS hInit slowStepSpec
  exact hTr 31 (Nat.lt_succ_self 31)

private theorem bimodal_slow_trace :
    (∀ k : Nat, k ≤ 30 →
      ¬ vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 31) (vecZero bimodalHeadDim) :=
  and_of_and_right bimodal_slow_le30
    (rp_true_zero_of_step_and_check (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 31 bimodalHeadDim (getSlowS 31)
      bimodal_slow_step31 rfl slowS31ZeroB)

private theorem bimodal_block_all :
    isSymSPD bimodalHeadDim (diagMat dFastList) ∧
    isSymSPD bimodalHeadDim (diagMat dSlowList) ∧
    (∀ k : Nat, k < 4 →
      ¬ vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dFastList) qBimodalList (vecZero bimodalHeadDim) 4) (vecZero bimodalHeadDim) ∧
    (∀ k : Nat, k ≤ 30 →
      ¬ vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tolRelSqDef (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dSlowList) qBimodalList (vecZero bimodalHeadDim) 31) (vecZero bimodalHeadDim) :=
  And.intro dFast_isSymSPD
    (And.intro dSlow_isSymSPD
      (and_cons_right bimodal_fast_lt4 bimodal_fast_trace bimodal_slow_trace))

private theorem bimodal_witness_of_eq (dF dS qB : List Q) (tRS : Q)
    (hdF : dF = dFastList) (hdS : dS = dSlowList) (hqB : qB = qBimodalList) (htRS : tRS = tolRelSqDef) :
    isSymSPD bimodalHeadDim (diagMat dF) ∧
    isSymSPD bimodalHeadDim (diagMat dS) ∧
    (∀ k : Nat, k < 4 →
      ¬ vecEqv (cgRes (diagMat dF) qB (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tRS (normSqQ (cgRes (diagMat dF) qB (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dF) qB (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dF) qB (vecZero bimodalHeadDim) 4) (vecZero bimodalHeadDim) ∧
    (∀ k : Nat, k ≤ 30 →
      ¬ vecEqv (cgRes (diagMat dS) qB (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
      Q.lt (Q.mul tRS (normSqQ (cgRes (diagMat dS) qB (vecZero bimodalHeadDim) 0)))
           (normSqQ (cgRes (diagMat dS) qB (vecZero bimodalHeadDim) k))) ∧
    vecEqv (cgRes (diagMat dS) qB (vecZero bimodalHeadDim) 31) (vecZero bimodalHeadDim) :=
  hdF.symm ▸ hdS.symm ▸ hqB.symm ▸ htRS.symm ▸ bimodal_block_all

-- Theorem 8: Concrete fla-org Bug 1 witness (fixed-30 floor, n=4 vs n=32 Krylov obstruction, fast-4 vs slow-31 bimodal convergence)
theorem fla_bug1_fixed_truncation_residual_floor_witness :
    let A4 := diagMat a4List
    let q4 := q4List
    let d32 := (List.range bug1Fixed30Dim).map (fun i => Q.ofNat ((i + 1) * (i + 1)))
    let D32 := diagMat d32
    let q32 := List.replicate bug1Fixed30Dim Q.one
    let dFast := List.replicate (bimodalHeadDim - 3) Q.one ++ [Q.ofNat 2, Q.ofNat 4, Q.ofNat 8]
    let dSlow := [Q.one, Q.one] ++ ((List.range (bimodalHeadDim - 2)).map (fun i => Q.ofNat ((i + 2) * (i + 2))))
    let DFast := diagMat dFast
    let DSlow := diagMat dSlow
    let qBimodal := List.replicate bimodalHeadDim Q.one
    let tolRelSq := Q.sq (Q.mkFrac (Int.ofNat cgTolEpsNum) cgTolEpsDen)
    isSymSPD bug1EarlyDim A4 ∧
    Q.lt (Q.mul (Q.mkFrac 1 100000000) (normSqQ (cgRes A4 q4 (vecZero bug1EarlyDim) 0)))
         (normSqQ (cgRes A4 q4 (vecZero bug1EarlyDim) 2)) ∧
    vecEqv (cgRes A4 q4 (vecZero bug1EarlyDim) bug1EarlyDim) (vecZero bug1EarlyDim) ∧
    isSymSPD bug1Fixed30Dim D32 ∧
    (∀ k : Nat, k ≤ fixedCgSteps → ¬ vecEqv (cgRes D32 q32 (vecZero bug1Fixed30Dim) k) (vecZero bug1Fixed30Dim)) ∧
    (isSymSPD bimodalHeadDim DFast ∧
     isSymSPD bimodalHeadDim DSlow ∧
     (∀ k : Nat, k < 4 →
       ¬ vecEqv (cgRes DFast qBimodal (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
       Q.lt (Q.mul tolRelSq (normSqQ (cgRes DFast qBimodal (vecZero bimodalHeadDim) 0)))
            (normSqQ (cgRes DFast qBimodal (vecZero bimodalHeadDim) k))) ∧
     vecEqv (cgRes DFast qBimodal (vecZero bimodalHeadDim) 4) (vecZero bimodalHeadDim) ∧
     (∀ k : Nat, k ≤ 30 →
       ¬ vecEqv (cgRes DSlow qBimodal (vecZero bimodalHeadDim) k) (vecZero bimodalHeadDim) ∧
       Q.lt (Q.mul tolRelSq (normSqQ (cgRes DSlow qBimodal (vecZero bimodalHeadDim) 0)))
            (normSqQ (cgRes DSlow qBimodal (vecZero bimodalHeadDim) k))) ∧
     vecEqv (cgRes DSlow qBimodal (vecZero bimodalHeadDim) 31) (vecZero bimodalHeadDim)) :=
  And.intro bug1_part1
    (And.intro bug1_part2
      (And.intro bug1_part3
        (And.intro bug1_part4
          (And.intro bug1_part5
            (bimodal_witness_of_eq _ _ _ _ rfl rfl rfl rfl)))))

-- Exact IEEE-754 BF16 RNE quantization (bf16MantissaBits = 7) & exact 2x2 LDL^T Cholesky SPD guard (Bug 2)
private def rneDiv (num den : Nat) : Nat :=
  let q := num / den
  let rem := num % den
  let twice := 2 * rem
  if twice > den then q + 1
  else if twice == den then (if q % 2 == 1 then q + 1 else q)
  else q

private def bf16Finish (num den : Nat) (exp2 : Int) : Q :=
  let m := rneDiv num den
  let (m', e') := if m ≥ 256 then (128, exp2 + 1) else (m, exp2)
  match e' with
  | Int.ofNat k => ⟨Int.ofNat (m' <<< k), 0⟩
  | Int.negSucc k => ⟨Int.ofNat m', (1 <<< (k + 1)) - 1⟩

private def bf16Pos (num den : Nat) : Q :=
  let bn := Nat.log2 num
  let bd := Nat.log2 den
  if bn < bd + 7 then
    let sh := bd + 7 - bn
    if 133 < sh then
      bf16Finish (num <<< 133) den (-133)
    else
      let n1 := num <<< sh
      let e0 : Int := - Int.ofNat sh
      if 256 * den ≤ n1 then bf16Finish n1 (den * 2) (e0 + 1)
      else if n1 < 128 * den then bf16Finish (n1 * 2) den (e0 - 1)
      else bf16Finish n1 den e0
  else
    let sh := bn - (bd + 7)
    let d1 := den <<< sh
    let e0 : Int := Int.ofNat sh
    if 256 * d1 ≤ num then bf16Finish num (d1 * 2) (e0 + 1)
    else if num < 128 * d1 then bf16Finish (num * 2) d1 (e0 - 1)
    else bf16Finish num d1 e0

private def bf16RoundQ (a : Q) : Q :=
  let d := a.denPred + 1
  match a.num with
  | Int.ofNat 0 => Q.zero
  | Int.ofNat (k + 1) => bf16Pos (k + 1) d
  | Int.negSucc k => Q.neg (bf16Pos (k + 1) d)

private def bf16Add (a b : Q) : Q := bf16RoundQ (Q.add a b)
private def bf16Sub (a b : Q) : Q := bf16RoundQ (Q.sub a b)
private def bf16Mul (a b : Q) : Q := bf16RoundQ (Q.mul a b)
private def bf16Div (a b : Q) : Q := bf16RoundQ (Q.div a b)

private def bf16Dot : List Q → List Q → Q
  | [], _ => Q.zero
  | _ :: _, [] => Q.zero
  | a :: xs, b :: ys => bf16Add (bf16Mul a b) (bf16Dot xs ys)

private def bf16MatVec : List (List Q) → List Q → List Q
  | [], _ => []
  | row :: rows, x => bf16Dot row x :: bf16MatVec rows x

private def bf16VecAdd : List Q → List Q → List Q
  | [], _ => []
  | _ :: _, [] => []
  | a :: xs, b :: ys => bf16Add a b :: bf16VecAdd xs ys

private def bf16VecSub : List Q → List Q → List Q
  | [], _ => []
  | _ :: _, [] => []
  | a :: xs, b :: ys => bf16Sub a b :: bf16VecSub xs ys

private def bf16VecScale (c : Q) : List Q → List Q
  | [] => []
  | a :: xs => bf16Mul c a :: bf16VecScale c xs

private def bf16CgStep (A : List (List Q)) (s : CGState) : CGState :=
  let Ap := bf16MatVec A s.p
  let rr := bf16Dot s.r s.r
  let pAp := bf16Dot s.p Ap
  let a := bf16Div rr pAp
  let xn := bf16VecAdd s.x (bf16VecScale a s.p)
  let rn := bf16VecSub s.r (bf16VecScale a Ap)
  let b := bf16Div (bf16Dot rn rn) rr
  ⟨xn, rn, bf16VecAdd rn (bf16VecScale b s.p)⟩

private def bf16CgTrace (A : List (List Q)) (q x0 : List Q) : Nat → CGState
  | 0 => ⟨x0, q, q⟩
  | k + 1 => bf16CgStep A (bf16CgTrace A q x0 k)

private def ldlt2x2Guard (a11 a12 a21 a22 : Q) : Bool :=
  Q.beq a12 a21 && Q.blt Q.zero a11 && Q.blt Q.zero (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))

private theorem dotQ_mat2x2 (a11 a12 a21 a22 u1 u2 v1 v2 : Q) :
    Q.eqv (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [v1, v2]))
          (Q.add (Q.mul u1 (Q.add (Q.mul a11 v1) (Q.mul a12 v2)))
                 (Q.mul u2 (Q.add (Q.mul a21 v1) (Q.mul a22 v2)))) := by
  have hr1 : Q.eqv (dotQ [a11, a12] [v1, v2]) (Q.add (Q.mul a11 v1) (Q.mul a12 v2)) :=
    q_add_congr (q_eqv_refl _) (q_add_zero _)
  have hr2 : Q.eqv (dotQ [a21, a22] [v1, v2]) (Q.add (Q.mul a21 v1) (Q.mul a22 v2)) :=
    q_add_congr (q_eqv_refl _) (q_add_zero _)
  change Q.eqv (Q.add (Q.mul u1 (dotQ [a11, a12] [v1, v2])) (Q.add (Q.mul u2 (dotQ [a21, a22] [v1, v2])) Q.zero))
               (Q.add (Q.mul u1 (Q.add (Q.mul a11 v1) (Q.mul a12 v2)))
                      (Q.mul u2 (Q.add (Q.mul a21 v1) (Q.mul a22 v2))))
  exact q_add_congr (q_mul_congr (q_eqv_refl u1) hr1)
    (q_eqv_trans (q_add_zero _) (q_mul_congr (q_eqv_refl u2) hr2))

private theorem ldlt2x2Guard_iff_isSymSPD (a11 a12 a21 a22 : Q) :
    ldlt2x2Guard a11 a12 a21 a22 = true ↔ isSymSPD 2 [[a11, a12], [a21, a22]] := by
  constructor
  · intro hG
    unfold ldlt2x2Guard at hG
    cases hSymB : Q.beq a12 a21 with
    | false => rw [hSymB] at hG; cases hG
    | true =>
      rw [hSymB] at hG
      cases ha11B : Q.blt Q.zero a11 with
      | false => rw [ha11B] at hG; cases hG
      | true =>
        rw [ha11B] at hG
        have hSym : Q.eqv a12 a21 := q_eqv_of_beq hSymB
        have ha11Pos : Q.lt Q.zero a11 := q_lt_of_blt ha11B
        have hDetPos : Q.lt Q.zero (Q.sub (Q.mul a11 a22) (Q.mul a12 a21)) := q_lt_of_blt hG
        have ha11Nz : ¬ Q.eqv a11 Q.zero := q_ne_zero_of_pos ha11Pos
        have hSq : isSquareMat 2 [[a11, a12], [a21, a22]] := by
          refine ⟨rfl, fun r hr => ?_⟩
          cases hr with
          | head _ => rfl
          | tail _ ht => cases ht with | head _ => rfl | tail _ h0 => cases h0
        have hSymM : isSymMat 2 [[a11, a12], [a21, a22]] := by
          refine ⟨hSq, ?_⟩
          intro x y hx hy
          cases x with | nil => exact False.elim (Nat.noConfusion hx) | cons u1 xs =>
          cases xs with | nil => change Nat.succ 0 = 2 at hx; exact False.elim (Nat.noConfusion (Nat.succ.inj hx)) | cons u2 xs2 =>
          cases xs2 with | cons c _ => change (c :: _).length + 2 = 2 at hx; exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hx))) | nil =>
          cases y with | nil => exact False.elim (Nat.noConfusion hy) | cons v1 ys =>
          cases ys with | nil => change Nat.succ 0 = 2 at hy; exact False.elim (Nat.noConfusion (Nat.succ.inj hy)) | cons v2 ys2 =>
          cases ys2 with | cons d _ => change (d :: _).length + 2 = 2 at hy; exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hy))) | nil =>
          have hL := dotQ_mat2x2 a11 a12 a21 a22 u1 u2 v1 v2
          have hR := q_eqv_trans (dotQ_comm (matVec [[a11, a12], [a21, a22]] [u1, u2]) [v1, v2]) (dotQ_mat2x2 a11 a12 a21 a22 v1 v2 u1 u2)
          have h12 : Q.eqv (Q.mul u1 (Q.mul a12 v2)) (Q.mul v2 (Q.mul a21 u1)) :=
            q_eqv_trans (q_mul_left_comm u1 a12 v2) (q_eqv_trans (q_mul_congr (q_eqv_refl a12) (q_mul_comm u1 v2))
              (q_eqv_trans (q_mul_left_comm a12 v2 u1) (q_mul_congr (q_eqv_refl v2) (q_mul_congr hSym (q_eqv_refl u1)))))
          have h21 : Q.eqv (Q.mul u2 (Q.mul a21 v1)) (Q.mul v1 (Q.mul a12 u2)) :=
            q_eqv_trans (q_mul_left_comm u2 a21 v1) (q_eqv_trans (q_mul_congr (q_eqv_refl a21) (q_mul_comm u2 v1))
              (q_eqv_trans (q_mul_left_comm a21 v1 u2) (q_mul_congr (q_eqv_refl v1) (q_mul_congr (q_eqv_symm hSym) (q_eqv_refl u2)))))
          have h11 : Q.eqv (Q.mul u1 (Q.mul a11 v1)) (Q.mul v1 (Q.mul a11 u1)) :=
            q_eqv_trans (q_mul_left_comm u1 a11 v1) (q_eqv_trans (q_mul_congr (q_eqv_refl a11) (q_mul_comm u1 v1)) (q_mul_left_comm a11 v1 u1))
          have h22 : Q.eqv (Q.mul u2 (Q.mul a22 v2)) (Q.mul v2 (Q.mul a22 u2)) :=
            q_eqv_trans (q_mul_left_comm u2 a22 v2) (q_eqv_trans (q_mul_congr (q_eqv_refl a22) (q_mul_comm u2 v2)) (q_mul_left_comm a22 v2 u2))
          have hExpL := q_eqv_trans hL (q_add_congr (q_mul_add u1 _ _) (q_mul_add u2 _ _))
          have hExpR := q_eqv_trans hR (q_add_congr (q_mul_add v1 _ _) (q_mul_add v2 _ _))
          have h4 := q_add_4 (Q.mul u1 (Q.mul a11 v1)) (Q.mul u1 (Q.mul a12 v2)) (Q.mul u2 (Q.mul a21 v1)) (Q.mul u2 (Q.mul a22 v2))
          exact q_eqv_trans hExpL (q_eqv_trans h4 (q_eqv_trans (q_add_congr (q_add_congr h11 h21) (q_add_congr h12 h22)) (q_eqv_symm hExpR)))
        refine ⟨hSymM, ?_⟩
        intro x hx hnz
        cases x with | nil => exact False.elim (Nat.noConfusion hx) | cons u1 xs =>
        cases xs with | nil => change Nat.succ 0 = 2 at hx; exact False.elim (Nat.noConfusion (Nat.succ.inj hx)) | cons u2 xs2 =>
        cases xs2 with | cons c _ => change (c :: _).length + 2 = 2 at hx; exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hx))) | nil =>
        have hQuad := dotQ_mat2x2 a11 a12 a21 a22 u1 u2 u1 u2
        let w := Q.add (Q.mul a11 u1) (Q.mul a12 u2)
        let det := Q.sub (Q.mul a11 a22) (Q.mul a12 a21)
        have hSqId : Q.eqv (Q.mul a11 (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))) (Q.add (Q.mul w w) (Q.mul det (Q.mul u2 u2))) := by
          have hQuadExp : Q.eqv (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))
              (Q.add (Q.add (Q.mul u1 (Q.mul a11 u1)) (Q.mul u1 (Q.mul a12 u2)))
                     (Q.add (Q.mul u2 (Q.mul a21 u1)) (Q.mul u2 (Q.mul a22 u2)))) :=
            q_eqv_trans hQuad (q_add_congr (q_mul_add u1 _ _) (q_mul_add u2 _ _))
          have hQuad2 : Q.eqv (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))
              (Q.add (Q.add (Q.mul a11 (Q.mul u1 u1)) (Q.mul (Q.mul (Q.ofNat 2) a12) (Q.mul u1 u2)))
                     (Q.mul a22 (Q.mul u2 u2))) := by
            have t1 : Q.eqv (Q.mul u1 (Q.mul a11 u1)) (Q.mul a11 (Q.mul u1 u1)) := q_mul_left_comm u1 a11 u1
            have t2a : Q.eqv (Q.mul u1 (Q.mul a12 u2)) (Q.mul a12 (Q.mul u1 u2)) := q_mul_left_comm u1 a12 u2
            have t2b : Q.eqv (Q.mul u2 (Q.mul a21 u1)) (Q.mul a12 (Q.mul u1 u2)) :=
              q_eqv_trans (q_mul_left_comm u2 a21 u1) (q_mul_congr (q_eqv_symm hSym) (q_mul_comm u2 u1))
            have t3 : Q.eqv (Q.mul u2 (Q.mul a22 u2)) (Q.mul a22 (Q.mul u2 u2)) := q_mul_left_comm u2 a22 u2
            have hSwapEnd : Q.eqv (Q.add (Q.add (Q.mul u1 (Q.mul a11 u1)) (Q.mul u1 (Q.mul a12 u2)))
                                         (Q.add (Q.mul u2 (Q.mul a21 u1)) (Q.mul u2 (Q.mul a22 u2))))
                                  (Q.add (Q.add (Q.mul a11 (Q.mul u1 u1)) (Q.mul a22 (Q.mul u2 u2)))
                                         (Q.add (Q.mul a12 (Q.mul u1 u2)) (Q.mul a12 (Q.mul u1 u2)))) := by
              have hComm := q_add_congr
                (q_eqv_refl (Q.add (Q.mul u1 (Q.mul a11 u1)) (Q.mul u1 (Q.mul a12 u2))))
                (q_add_comm (Q.mul u2 (Q.mul a21 u1)) (Q.mul u2 (Q.mul a22 u2)))
              have h4 := q_add_4 (Q.mul u1 (Q.mul a11 u1)) (Q.mul u1 (Q.mul a12 u2)) (Q.mul u2 (Q.mul a22 u2)) (Q.mul u2 (Q.mul a21 u1))
              exact q_eqv_trans hComm (q_eqv_trans h4 (q_add_congr (q_add_congr t1 t3) (q_add_congr t2a t2b)))
            have hMid : Q.eqv (Q.add (Q.mul a12 (Q.mul u1 u2)) (Q.mul a12 (Q.mul u1 u2))) (Q.mul (Q.mul (Q.ofNat 2) a12) (Q.mul u1 u2)) :=
              q_eqv_trans (q_eqv_symm (q_two_mul (Q.mul a12 (Q.mul u1 u2)))) (q_eqv_symm (q_mul_assoc (Q.ofNat 2) a12 (Q.mul u1 u2)))
            exact q_eqv_trans hQuadExp (q_eqv_trans hSwapEnd (q_eqv_trans (q_add_congr (q_eqv_refl _) hMid)
              (q_add_right_comm (Q.mul a11 (Q.mul u1 u1)) (Q.mul a22 (Q.mul u2 u2)) (Q.mul (Q.mul (Q.ofNat 2) a12) (Q.mul u1 u2)))))
          have hLhs := q_eqv_trans (q_mul_congr (q_eqv_refl a11) hQuad2) (q_mul_add a11 _ _)
          have hLhs2 := q_eqv_trans hLhs (q_add_congr (q_mul_add a11 _ _) (q_eqv_refl _))
          have hwSq : Q.eqv (Q.mul w w)
              (Q.add (Q.add (Q.mul (Q.mul a11 u1) (Q.mul a11 u1))
                            (Q.mul (Q.ofNat 2) (Q.mul (Q.mul a11 u1) (Q.mul a12 u2))))
                     (Q.mul (Q.mul a12 u2) (Q.mul a12 u2))) := by
            let p1 := Q.mul a11 u1
            let p2 := Q.mul a12 u2
            have hm1 : Q.eqv (Q.mul (Q.add p1 p2) (Q.add p1 p2))
                             (Q.add (Q.add (Q.mul p1 p1) (Q.mul p1 p2)) (Q.add (Q.mul p2 p1) (Q.mul p2 p2))) :=
              q_eqv_trans (q_add_mul p1 p2 (Q.add p1 p2)) (q_add_congr (q_mul_add p1 p1 p2) (q_mul_add p2 p1 p2))
            have hm2 : Q.eqv (Q.add (Q.mul p1 p2) (Q.mul p2 p1)) (Q.mul (Q.ofNat 2) (Q.mul p1 p2)) :=
              q_eqv_trans (q_add_congr (q_eqv_refl (Q.mul p1 p2)) (q_mul_comm p2 p1)) (q_eqv_symm (q_two_mul (Q.mul p1 p2)))
            exact q_eqv_trans hm1 (q_eqv_trans (q_add_congr (q_eqv_refl (Q.add (Q.mul p1 p1) (Q.mul p1 p2))) (q_add_comm (Q.mul p2 p1) (Q.mul p2 p2)))
              (q_eqv_trans (q_add_4 (Q.mul p1 p1) (Q.mul p1 p2) (Q.mul p2 p2) (Q.mul p2 p1))
                (q_eqv_trans (q_add_right_comm (Q.mul p1 p1) (Q.mul p2 p2) (Q.add (Q.mul p1 p2) (Q.mul p2 p1)))
                  (q_add_congr (q_add_congr (q_eqv_refl (Q.mul p1 p1)) hm2) (q_eqv_refl (Q.mul p2 p2))))))
          have hDetExp : Q.eqv (Q.add (Q.mul (Q.mul a12 u2) (Q.mul a12 u2)) (Q.mul det (Q.mul u2 u2)))
                               (Q.mul a11 (Q.mul a22 (Q.mul u2 u2))) := by
            have ha1221 : Q.eqv (Q.mul (Q.mul a12 u2) (Q.mul a12 u2)) (Q.mul (Q.mul a12 a21) (Q.mul u2 u2)) :=
              q_eqv_trans (q_mul_4 a12 u2 a12 u2) (q_mul_congr (q_mul_congr (q_eqv_refl a12) hSym) (q_eqv_refl (Q.mul u2 u2)))
            have hd1 : Q.eqv (Q.add (Q.mul (Q.mul a12 a21) (Q.mul u2 u2)) (Q.mul det (Q.mul u2 u2)))
                             (Q.mul (Q.add (Q.mul a12 a21) det) (Q.mul u2 u2)) :=
              q_eqv_symm (q_add_mul (Q.mul a12 a21) det (Q.mul u2 u2))
            have hCanc : Q.eqv (Q.add (Q.mul a12 a21) det) (Q.mul a11 a22) :=
              q_eqv_trans (q_add_left_comm (Q.mul a12 a21) (Q.mul a11 a22) (Q.neg (Q.mul a12 a21)))
                (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_right_neg _)) (q_add_zero _))
            exact q_eqv_trans (q_add_congr ha1221 (q_eqv_refl _)) (q_eqv_trans hd1 (q_eqv_trans (q_mul_congr hCanc (q_eqv_refl _)) (q_mul_assoc a11 a22 (Q.mul u2 u2))))
          have ht11 : Q.eqv (Q.mul a11 (Q.mul a11 (Q.mul u1 u1))) (Q.mul (Q.mul a11 u1) (Q.mul a11 u1)) :=
            q_eqv_trans (q_eqv_symm (q_mul_assoc a11 a11 (Q.mul u1 u1))) (q_eqv_symm (q_mul_4 a11 u1 a11 u1))
          have ht12 : Q.eqv (Q.mul a11 (Q.mul (Q.mul (Q.ofNat 2) a12) (Q.mul u1 u2))) (Q.mul (Q.ofNat 2) (Q.mul (Q.mul a11 u1) (Q.mul a12 u2))) := by
            have h1 := q_eqv_trans (q_eqv_symm (q_mul_assoc a11 (Q.mul (Q.ofNat 2) a12) (Q.mul u1 u2)))
              (q_mul_congr (q_mul_left_comm a11 (Q.ofNat 2) a12) (q_eqv_refl _))
            exact q_eqv_trans h1 (q_eqv_trans (q_mul_assoc (Q.ofNat 2) (Q.mul a11 a12) (Q.mul u1 u2)) (q_mul_congr (q_eqv_refl _) (q_mul_4 a11 a12 u1 u2)))
          have hComb : Q.eqv (Q.add (Q.mul w w) (Q.mul det (Q.mul u2 u2)))
                             (Q.add (Q.add (Q.mul (Q.mul a11 u1) (Q.mul a11 u1)) (Q.mul (Q.ofNat 2) (Q.mul (Q.mul a11 u1) (Q.mul a12 u2))))
                                    (Q.add (Q.mul (Q.mul a12 u2) (Q.mul a12 u2)) (Q.mul det (Q.mul u2 u2)))) :=
            q_eqv_trans (q_add_congr hwSq (q_eqv_refl _)) (q_add_assoc _ _ _)
          exact q_eqv_trans hLhs2 (q_eqv_symm (q_eqv_trans hComb (q_add_congr (q_add_congr (q_eqv_symm ht11) (q_eqv_symm ht12)) hDetExp)))
        have hRhsPos : Q.lt Q.zero (Q.add (Q.mul w w) (Q.mul det (Q.mul u2 u2))) := by
          cases hu2B : Q.beq u2 Q.zero with
          | false =>
            have hu2Nz : ¬ Q.eqv u2 Q.zero := q_neqv_of_beq_false hu2B
            have hu2SqPos : Q.lt Q.zero (Q.mul u2 u2) := q_sq_pos_of_ne_zero hu2Nz
            have ht2Pos : Q.lt Q.zero (Q.mul det (Q.mul u2 u2)) := q_mul_pos hDetPos hu2SqPos
            have ht1Ge0 : Q.le Q.zero (Q.mul w w) := q_sq_nonneg w
            exact (q_lt_congr (q_zero_add Q.zero) (q_eqv_refl _)).mp (q_add_le_lt ht1Ge0 ht2Pos)
          | true =>
            have hu20 : Q.eqv u2 Q.zero := q_eqv_of_beq hu2B
            have hu1Nz : ¬ Q.eqv u1 Q.zero := fun hu10 => hnz ⟨hu10, ⟨hu20, trivial⟩⟩
            have hwNz : ¬ Q.eqv w Q.zero := by
              intro hw0
              have hwEq : Q.eqv w (Q.mul a11 u1) :=
                q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_mul_congr (q_eqv_refl a12) hu20) (q_mul_zero a12))) (q_add_zero _)
              exact hu1Nz (q_mul_eq_zero_left (q_eqv_trans (q_eqv_symm hwEq) hw0) ha11Nz)
            have hwSqPos : Q.lt Q.zero (Q.mul w w) := q_sq_pos_of_ne_zero hwNz
            have ht2Ge0 : Q.le Q.zero (Q.mul det (Q.mul u2 u2)) := q_mul_nonneg (q_le_of_lt hDetPos) (q_sq_nonneg u2)
            exact (q_lt_congr (q_add_zero Q.zero) (q_eqv_refl _)).mp (q_add_lt_le hwSqPos ht2Ge0)
        have hScaledPos : Q.lt Q.zero (Q.mul a11 (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))) :=
          (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hSqId)).mp hRhsPos
        have hDivPos := q_mul_pos (q_inv_pos_of_pos ha11Pos) hScaledPos
        have hFinal : Q.eqv (Q.mul (Q.inv a11) (Q.mul a11 (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))))
                            (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2])) :=
          q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv a11) a11 (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))))
            (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv a11) a11) (q_mul_inv_cancel ha11Nz))
                                      (q_eqv_refl (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))))
                         (q_one_mul (dotQ [u1, u2] (matVec [[a11, a12], [a21, a22]] [u1, u2]))))
        exact (q_lt_congr (q_eqv_refl Q.zero) hFinal).mp hDivPos
  · intro hSPD
    have hE1 : Q.lt Q.zero (dotQ [Q.one, Q.zero] (matVec [[a11, a12], [a21, a22]] [Q.one, Q.zero])) :=
      hSPD.2 [Q.one, Q.zero] rfl (fun h => by cases h.1)
    have ha11Pos : Q.lt Q.zero a11 := by
      have hd : Q.eqv (dotQ [Q.one, Q.zero] (matVec [[a11, a12], [a21, a22]] [Q.one, Q.zero])) a11 := by
        have h1 := dotQ_mat2x2 a11 a12 a21 a22 Q.one Q.zero Q.one Q.zero
        have hm1 : Q.eqv (Q.add (Q.mul a11 Q.one) (Q.mul a12 Q.zero)) a11 :=
          q_eqv_trans (q_add_congr (q_mul_one a11) (q_mul_zero a12)) (q_add_zero a11)
        have hm2 : Q.eqv (Q.mul Q.one (Q.add (Q.mul a11 Q.one) (Q.mul a12 Q.zero))) a11 :=
          q_eqv_trans (q_one_mul _) hm1
        exact q_eqv_trans h1 (q_eqv_trans (q_add_congr hm2 (q_zero_mul _)) (q_add_zero a11))
      exact (q_lt_congr (q_eqv_refl Q.zero) hd).mp hE1
    have hSym : Q.eqv a12 a21 := by
      have hs := hSPD.1.2 [Q.one, Q.zero] [Q.zero, Q.one] rfl rfl
      have hL : Q.eqv (dotQ [Q.one, Q.zero] (matVec [[a11, a12], [a21, a22]] [Q.zero, Q.one])) a12 := by
        have h1 := dotQ_mat2x2 a11 a12 a21 a22 Q.one Q.zero Q.zero Q.one
        have hm1 : Q.eqv (Q.add (Q.mul a11 Q.zero) (Q.mul a12 Q.one)) a12 :=
          q_eqv_trans (q_add_congr (q_mul_zero a11) (q_mul_one a12)) (q_zero_add a12)
        exact q_eqv_trans h1 (q_eqv_trans (q_add_congr (q_eqv_trans (q_one_mul _) hm1) (q_zero_mul _)) (q_add_zero a12))
      have hR : Q.eqv (dotQ (matVec [[a11, a12], [a21, a22]] [Q.one, Q.zero]) [Q.zero, Q.one]) a21 := by
        have h1 := q_eqv_trans (dotQ_comm (matVec [[a11, a12], [a21, a22]] [Q.one, Q.zero]) [Q.zero, Q.one]) (dotQ_mat2x2 a11 a12 a21 a22 Q.zero Q.one Q.one Q.zero)
        have hm2 : Q.eqv (Q.add (Q.mul a21 Q.one) (Q.mul a22 Q.zero)) a21 :=
          q_eqv_trans (q_add_congr (q_mul_one a21) (q_mul_zero a22)) (q_add_zero a21)
        exact q_eqv_trans h1 (q_eqv_trans (q_add_congr (q_zero_mul _) (q_eqv_trans (q_one_mul _) hm2)) (q_zero_add a21))
      exact q_eqv_trans (q_eqv_symm hL) (q_eqv_trans hs hR)
    have hOrthNz : ¬ vecEqv [a12, Q.neg a11] (vecZero 2) := fun hz =>
      q_ne_zero_of_pos ha11Pos (q_eqv_trans (q_eqv_symm (q_neg_neg a11)) (q_neg_congr hz.2.1))
    have hOrthPos : Q.lt Q.zero (dotQ [a12, Q.neg a11] (matVec [[a11, a12], [a21, a22]] [a12, Q.neg a11])) :=
      hSPD.2 [a12, Q.neg a11] rfl hOrthNz
    have hDetId : Q.eqv (dotQ [a12, Q.neg a11] (matVec [[a11, a12], [a21, a22]] [a12, Q.neg a11]))
                        (Q.mul a11 (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))) := by
      have h1 := dotQ_mat2x2 a11 a12 a21 a22 a12 (Q.neg a11) a12 (Q.neg a11)
      have hRow1 : Q.eqv (Q.add (Q.mul a11 a12) (Q.mul a12 (Q.neg a11))) Q.zero :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_mul_neg a12 a11) (q_neg_congr (q_mul_comm a12 a11)))) (q_add_right_neg _)
      have hRow2 : Q.eqv (Q.add (Q.mul a21 a12) (Q.mul a22 (Q.neg a11))) (Q.neg (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))) := by
        have ha : Q.eqv (Q.mul a21 a12) (Q.mul a12 a21) := q_mul_comm a21 a12
        have hb : Q.eqv (Q.mul a22 (Q.neg a11)) (Q.neg (Q.mul a11 a22)) :=
          q_eqv_trans (q_mul_neg a22 a11) (q_neg_congr (q_mul_comm a22 a11))
        have hNegSub : Q.eqv (Q.neg (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))) (Q.add (Q.mul a12 a21) (Q.neg (Q.mul a11 a22))) :=
          q_eqv_trans (q_neg_add (Q.mul a11 a22) (Q.neg (Q.mul a12 a21)))
            (q_eqv_trans (q_add_comm _ _) (q_add_congr (q_neg_neg _) (q_eqv_refl _)))
        exact q_eqv_trans (q_add_congr ha hb) (q_eqv_symm hNegSub)
      have hT1 : Q.eqv (Q.mul a12 (Q.add (Q.mul a11 a12) (Q.mul a12 (Q.neg a11)))) Q.zero :=
        q_eqv_trans (q_mul_congr (q_eqv_refl a12) hRow1) (q_mul_zero a12)
      have hT2 : Q.eqv (Q.mul (Q.neg a11) (Q.add (Q.mul a21 a12) (Q.mul a22 (Q.neg a11))))
                       (Q.mul a11 (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))) :=
        q_eqv_trans (q_mul_congr (q_eqv_refl (Q.neg a11)) hRow2)
          (q_eqv_trans (q_neg_mul a11 _) (q_eqv_trans (q_neg_congr (q_mul_neg a11 _)) (q_neg_neg _)))
      exact q_eqv_trans h1 (q_eqv_trans (q_add_congr hT1 hT2) (q_zero_add _))
    have hMulPos := (q_lt_congr (q_eqv_refl Q.zero) hDetId).mp hOrthPos
    have hDetPos := q_mul_pos (q_inv_pos_of_pos ha11Pos) hMulPos
    have hClean : Q.eqv (Q.mul (Q.inv a11) (Q.mul a11 (Q.sub (Q.mul a11 a22) (Q.mul a12 a21))))
                        (Q.sub (Q.mul a11 a22) (Q.mul a12 a21)) :=
      q_eqv_trans (q_eqv_symm (q_mul_assoc (Q.inv a11) a11 _))
        (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm (Q.inv a11) a11) (q_mul_inv_cancel (q_ne_zero_of_pos ha11Pos))) (q_eqv_refl _)) (q_one_mul _))
    have hDetPos' : Q.lt Q.zero (Q.sub (Q.mul a11 a22) (Q.mul a12 a21)) :=
      (q_lt_congr (q_eqv_refl Q.zero) hClean).mp hDetPos
    have hb1 : Q.beq a12 a21 = true := (dec_eq_true_iff _ _).mpr hSym
    have hb2 : Q.blt Q.zero a11 = true := (dec_eq_true_iff _ _).mpr ha11Pos
    have hb3 : Q.blt Q.zero (Q.sub (Q.mul a11 a22) (Q.mul a12 a21)) = true := (dec_eq_true_iff _ _).mpr hDetPos'
    unfold ldlt2x2Guard
    rw [hb1, hb2, hb3]
    rfl

private def a2Exact : List (List Q) := [[Q.mkFrac 257 4, Q.ofNat 48], [Q.ofNat 48, Q.mkFrac 145 4]]
private def q2Vec : List Q := [Q.one, Q.neg Q.one]

private def a2State0 : CGState :=
  ⟨[Q.zero, Q.zero], [Q.one, Q.neg Q.one], [Q.one, Q.neg Q.one]⟩

private def a2State1 : CGState :=
  ⟨[Q.mkFrac 4 9, Q.mkFrac (-4) 9], [Q.mkFrac (-56) 9, Q.mkFrac (-56) 9], [Q.mkFrac 2632 81, Q.mkFrac (-3640) 81]⟩

private def a2State2 : CGState :=
  ⟨[Q.mkFrac 1348 401, Q.mkFrac (-1796) 401], [Q.zero, Q.zero], [Q.zero, Q.zero]⟩

private def matEqvB : List (List Q) → List (List Q) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | r1 :: rs1, r2 :: rs2 => vecEqvB r1 r2 && matEqvB rs1 rs2

private theorem ldlt2x2Guard_congr {a11 a12 a21 a22 b11 b12 b21 b22 : Q}
    (h11 : Q.eqv a11 b11) (h12 : Q.eqv a12 b12) (h21 : Q.eqv a21 b21) (h22 : Q.eqv a22 b22) :
    ldlt2x2Guard a11 a12 a21 a22 = true → ldlt2x2Guard b11 b12 b21 b22 = true := by
  intro ha
  have hSPD := (ldlt2x2Guard_iff_isSymSPD a11 a12 a21 a22).mp ha
  have hDet : Q.eqv (Q.sub (Q.mul a11 a22) (Q.mul a12 a21)) (Q.sub (Q.mul b11 b22) (Q.mul b12 b21)) :=
    q_sub_congr (q_mul_congr h11 h22) (q_mul_congr h12 h21)
  unfold ldlt2x2Guard at ha ⊢
  cases hs : Q.beq a12 a21 with
  | false => rw [hs] at ha; cases ha
  | true =>
    rw [hs] at ha
    cases ha1 : Q.blt Q.zero a11 with
    | false => rw [ha1] at ha; cases ha
    | true =>
      rw [ha1] at ha
      have hsB : Q.beq b12 b21 = true := (dec_eq_true_iff _ _).mpr (q_eqv_trans (q_eqv_symm h12) (q_eqv_trans (q_eqv_of_beq hs) h21))
      have hb1 : Q.blt Q.zero b11 = true := (dec_eq_true_iff _ _).mpr ((q_lt_congr (q_eqv_refl Q.zero) h11).mp (q_lt_of_blt ha1))
      have hdB : Q.blt Q.zero (Q.sub (Q.mul b11 b22) (Q.mul b12 b21)) = true := (dec_eq_true_iff _ _).mpr ((q_lt_congr (q_eqv_refl Q.zero) hDet).mp (q_lt_of_blt ha))
      rw [hsB, hb1, hdB]; rfl

-- Theorem 9: Concrete fla-org Bug 2 witness (BF16 breaks SPD & symmetry, causes stagnation; LDL^T guard catches both)
theorem fla_bug2_bf16_spd_drift_and_cholesky_guard_witness :
    let hExact := [[Q.mkFrac 1027 8, Q.mkFrac 515 256], [Q.mkFrac 515 256, Q.mkFrac 65 2048]]
    let hBf16 := hExact.map (fun row => row.map bf16RoundQ)
    let x10 := (bf16CgTrace a2Exact q2Vec (vecZero 2) 10).x
    let trueRes10 := vecSub q2Vec (matVec a2Exact x10)
    (∀ b11 b12 b21 b22 : Q, ldlt2x2Guard b11 b12 b21 b22 = true ↔ isSymSPD 2 [[b11, b12], [b21, b22]]) ∧
    (ldlt2x2Guard (Q.mkFrac 1027 8) (Q.mkFrac 515 256) (Q.mkFrac 515 256) (Q.mkFrac 65 2048) = true ∧
     isSymSPD 2 hExact) ∧
    (matEqvB hBf16 [[Q.mkFrac 128 1, Q.mkFrac 129 64], [Q.mkFrac 129 64, Q.mkFrac 65 2048]] = true ∧
     ldlt2x2Guard (bf16RoundQ (Q.mkFrac 1027 8)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 65 2048)) = false ∧
     ¬ isSymSPD 2 hBf16) ∧
    (Q.eqv (bf16Add (bf16Add (Q.ofNat 64) (Q.mkFrac 1 4)) (Q.mkFrac 1 4)) (Q.ofNat 64) ∧
     ¬ Q.eqv (Q.ofNat 64) (Q.add (Q.ofNat 64) (Q.mkFrac 1 2)) ∧
     Q.eqv (bf16RoundQ (Q.mkFrac 1 (1 <<< 134))) Q.zero ∧
     Q.eqv (bf16RoundQ (Q.mkFrac 3 (1 <<< 134))) (Q.mkFrac 1 (1 <<< 132))) ∧
    (vecEqv (cgRes a2Exact q2Vec (vecZero 2) 2) (vecZero 2) ∧
     Q.lt (normSqQ (bf16CgTrace a2Exact q2Vec (vecZero 2) 10).r) (Q.mkFrac 1 100) ∧
     Q.lt (Q.mul (Q.ofNat 3) (normSqQ q2Vec)) (normSqQ trueRes10)) := by
  intro hExact hBf16 x10 trueRes10
  have hExactG : ldlt2x2Guard (Q.mkFrac 1027 8) (Q.mkFrac 515 256) (Q.mkFrac 515 256) (Q.mkFrac 65 2048) = true := rfl
  have hExactSPD : isSymSPD 2 hExact := (ldlt2x2Guard_iff_isSymSPD _ _ _ _).mp hExactG
  have hBf16MatB : matEqvB hBf16 [[Q.mkFrac 128 1, Q.mkFrac 129 64], [Q.mkFrac 129 64, Q.mkFrac 65 2048]] = true := rfl
  have hBf16G : ldlt2x2Guard (bf16RoundQ (Q.mkFrac 1027 8)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 65 2048)) = false := rfl
  have hBf16EqDef : hBf16 = [[bf16RoundQ (Q.mkFrac 1027 8), bf16RoundQ (Q.mkFrac 515 256)], [bf16RoundQ (Q.mkFrac 515 256), bf16RoundQ (Q.mkFrac 65 2048)]] := rfl
  have hBf16NotSPD : ¬ isSymSPD 2 hBf16 := by
    intro hSPD
    rw [hBf16EqDef] at hSPD
    have ht := (ldlt2x2Guard_iff_isSymSPD (bf16RoundQ (Q.mkFrac 1027 8)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 515 256)) (bf16RoundQ (Q.mkFrac 65 2048))).mpr hSPD
    rw [hBf16G] at ht
    cases ht
  have hAsym1 : Q.eqv (bf16Add (bf16Add (Q.ofNat 64) (Q.mkFrac 1 4)) (Q.mkFrac 1 4)) (Q.ofNat 64) :=
    q_eqv_of_beq rfl
  have hAsym2 : ¬ Q.eqv (Q.ofNat 64) (Q.add (Q.ofNat 64) (Q.mkFrac 1 2)) :=
    q_neqv_of_beq_false rfl
  have hS0 : cgStateEqv (cgTrace a2Exact q2Vec (vecZero 2) 0) a2State0 :=
    cgStateEqvB_true_iff (cgTrace a2Exact q2Vec (vecZero 2) 0) a2State0 rfl
  have h01 : cgStateEqv (cgStep a2Exact a2State0) a2State1 := by
    have hRaw : cgStep a2Exact a2State0 = cgStepRaw a2Exact a2State0 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a2Exact a2State0) a2State1 rfl
  have hS1 : cgStateEqv (cgTrace a2Exact q2Vec (vecZero 2) 1) a2State1 :=
    cgStateEqv_trans (cgStep_congr_state a2Exact (cgTrace a2Exact q2Vec (vecZero 2) 0) a2State0 hS0 (q_neqv_of_beq_false rfl) (q_neqv_of_beq_false rfl)) h01
  have h12 : cgStateEqv (cgStep a2Exact a2State1) a2State2 := by
    have hRaw : cgStep a2Exact a2State1 = cgStepRaw a2Exact a2State1 := rfl
    rw [hRaw]
    exact cgStateEqvB_true_iff (cgStepRaw a2Exact a2State1) a2State2 rfl
  have hS2 : cgStateEqv (cgTrace a2Exact q2Vec (vecZero 2) 2) a2State2 := by
    have hrr0 : ¬ Q.eqv (dotQ (cgTrace a2Exact q2Vec (vecZero 2) 1).r (cgTrace a2Exact q2Vec (vecZero 2) 1).r) Q.zero := by
      intro hz
      exact (q_neqv_of_beq_false rfl) (q_eqv_trans (dotQ_congr (vecEqv_symm hS1.2.1) (vecEqv_symm hS1.2.1)) hz)
    have hpAp0 : ¬ Q.eqv (dotQ (cgTrace a2Exact q2Vec (vecZero 2) 1).p (matVec a2Exact (cgTrace a2Exact q2Vec (vecZero 2) 1).p)) Q.zero := by
      intro hz
      exact (q_neqv_of_beq_false rfl) (q_eqv_trans (dotQ_congr (vecEqv_symm hS1.2.2) (matVec_congr (vecEqv_symm hS1.2.2))) hz)
    exact cgStateEqv_trans (cgStep_congr_state a2Exact (cgTrace a2Exact q2Vec (vecZero 2) 1) a2State1 hS1 hrr0 hpAp0) h12
  have hCompTiny : Q.lt (normSqQ (bf16CgTrace a2Exact q2Vec (vecZero 2) 10).r) (Q.mkFrac 1 100) := by decide
  have hStall : Q.lt (Q.mul (Q.ofNat 3) (normSqQ q2Vec)) (normSqQ trueRes10) := by decide
  exact ⟨ldlt2x2Guard_iff_isSymSPD, ⟨hExactG, hExactSPD⟩, ⟨hBf16MatB, hBf16G, hBf16NotSPD⟩, ⟨hAsym1, hAsym2, by decide, by decide⟩, ⟨hS2.2.1, hCompTiny, hStall⟩⟩

-- Screaming b_gamma = 399/400 uniform spectral cap (Bug 3)
private def screamingRecur (gamma beta : Q) : Nat → Q
  | 0 => Q.zero
  | t + 1 => Q.add (Q.mul gamma (screamingRecur gamma beta t)) beta

private theorem screamingRecur_uncapped (t : Nat) :
    Q.eqv (screamingRecur Q.one Q.one t) (Q.ofNat t) := by
  induction t with
  | zero => exact q_eqv_refl Q.zero
  | succ m ih =>
    change Q.eqv (Q.add (Q.mul Q.one (screamingRecur Q.one Q.one m)) Q.one) (Q.ofNat (m + 1))
    have h1 := q_add_congr (q_eqv_trans (q_one_mul _) ih) (q_eqv_refl Q.one)
    have h2 : Q.eqv (Q.add (Q.ofNat m) Q.one) (Q.ofNat (m + 1)) := by
      unfold Q.eqv Q.add Q.ofNat Q.one Q.den
      change (Int.ofNat m * 1 + 1 * 1) * 1 = Int.ofNat (m + 1) * 1
      rw [int_mul_one, int_mul_one, int_mul_one, int_mul_one]
      exact (int_ofNat_add m 1).symm
    exact q_eqv_trans h1 h2

-- Theorem 10: Singular Lambda=0 witness, universal b_gamma=399/400 cap (<= 400*beta, kappa <= 1601), vs uncapped divergence
theorem fla_bug3_nocap_singular_and_screaming_bgamma_bound :
    let kSing := [Q.one, Q.one]
    let HSing := outerMat kSing kSing
    let lamFloor := diagMat [Q.mkFrac (Int.ofNat lambdaMinNum) lambdaMinDen, Q.mkFrac (Int.ofNat lambdaMinNum) lambdaMinDen]
    let bGamma := Q.mkFrac (Int.ofNat bGammaNum) bGammaDen
    let oneMinusB := Q.mkFrac 1 bGammaDen
    isSymPSD 2 HSing ∧ ¬ isSymSPD 2 HSing ∧ isSymSPD 2 (matAdd HSing lamFloor) ∧
    (∀ t : Nat, ∀ gamma beta : Q, Q.le Q.zero gamma → Q.le gamma bGamma → Q.le Q.zero beta →
      Q.le Q.zero (screamingRecur gamma beta t) ∧
      Q.le (screamingRecur gamma beta t) (Q.mul (Q.ofNat bGammaDen) beta) ∧
      Q.le (Q.mul oneMinusB (screamingRecur gamma beta t)) beta) ∧
    (∀ t : Nat, ∀ gamma beta : Q, Q.le Q.zero gamma → Q.le gamma bGamma → Q.le Q.zero beta → Q.le beta Q.one →
      Q.le (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (screamingRecur gamma beta t))) (Q.ofNat screamingKappaCap)) ∧
    Q.lt (Q.ofNat screamingKappaCap) (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (screamingRecur Q.one Q.one screamingMaxStepsT))) := by
  intro kSing HSing lamFloor bGamma oneMinusB
  have hSingPSD : isSymPSD 2 HSing := outerMat_isSymPSD 2 kSing rfl
  have hNotSPD : ¬ isSymSPD 2 HSing := by
    intro hSPD
    have hVnz : ¬ vecEqv [Q.one, Q.neg Q.one] (vecZero 2) := fun hz => by cases hz.1
    have hPos := hSPD.2 [Q.one, Q.neg Q.one] rfl hVnz
    have h0 : Q.eqv (dotQ [Q.one, Q.neg Q.one] (matVec HSing [Q.one, Q.neg Q.one])) Q.zero :=
      q_eqv_of_beq rfl
    exact q_ne_zero_of_pos hPos (q_eqv_symm h0)
  have hRegSPD : isSymSPD 2 (matAdd HSing lamFloor) := by
    have hLamSPD : isSymSPD 2 lamFloor := diagMat_isSymSPD [Q.mkFrac (Int.ofNat lambdaMinNum) lambdaMinDen, Q.mkFrac (Int.ofNat lambdaMinNum) lambdaMinDen] (fun c hc => by
      cases hc with | head _ => exact q_lt_of_blt rfl | tail _ ht =>
      cases ht with | head _ => exact q_lt_of_blt rfl | tail _ h0 => cases h0)
    have hSym : isSymMat 2 (matAdd HSing lamFloor) :=
      (matAdd_isSymPSD 2 HSing lamFloor hSingPSD ⟨hLamSPD.1, fun x hx => by
        cases hxb : vecZeroB x with
        | true =>
          have hxz : vecEqv x (vecZero 2) := by rw [← hx]; exact (vecZeroB_true_iff x).mp hxb
          exact q_le_of_eqv (q_eqv_symm (q_eqv_trans (dotQ_congr hxz (matVec_congr hxz)) (dotQ_zero_left _ 2)))
        | false =>
          have hxnz : ¬ vecEqv x (vecZero 2) := by rw [← hx]; exact (vecZeroB_false_iff x).mp hxb
          exact q_le_of_lt (hLamSPD.2 x hx hxnz)⟩).1
    refine ⟨hSym, fun x hx hnz => ?_⟩
    have hHge0 : Q.le Q.zero (dotQ x (matVec HSing x)) := hSingPSD.2 x hx
    have hLpos : Q.lt Q.zero (dotQ x (matVec lamFloor x)) := hLamSPD.2 x hx hnz
    have hmvLen : (matVec HSing x).length = (matVec lamFloor x).length := by rw [matVec_length, matVec_length]; rfl
    have hHr : ∀ row ∈ HSing, row.length = x.length := fun row hr => (hSingPSD.1.1.2 row hr).trans hx.symm
    have hLr : ∀ row ∈ lamFloor, row.length = x.length := fun row hr => (hLamSPD.1.1.2 row hr).trans hx.symm
    have hAddEq : Q.eqv (dotQ x (matVec (matAdd HSing lamFloor) x)) (Q.add (dotQ x (matVec HSing x)) (dotQ x (matVec lamFloor x))) :=
      q_eqv_trans (dotQ_congr (vecEqv_refl x) (matVec_matAdd HSing lamFloor x rfl hHr hLr))
        (dotQ_add_right x (matVec HSing x) (matVec lamFloor x) hmvLen)
    exact (q_lt_congr (q_zero_add Q.zero) (q_eqv_symm hAddEq)).mp (q_add_le_lt hHge0 hLpos)
  have hbGammaPos : Q.le Q.zero bGamma := (q_nonneg_iff_num_nonneg bGamma).mpr (Int.NonNeg.mk bGammaNum)
  have hOneMinusPos : Q.le Q.zero oneMinusB := (q_nonneg_iff_num_nonneg oneMinusB).mpr (Int.NonNeg.mk 1)
  have h400Pos : Q.le Q.zero (Q.ofNat bGammaDen) := (q_nonneg_iff_num_nonneg (Q.ofNat bGammaDen)).mpr (Int.NonNeg.mk bGammaDen)
  have h4Pos : Q.le Q.zero (Q.ofNat lambdaMinDen) := (q_nonneg_iff_num_nonneg (Q.ofNat lambdaMinDen)).mpr (Int.NonNeg.mk lambdaMinDen)
  have hCapUniv : ∀ t : Nat, ∀ gamma beta : Q, Q.le Q.zero gamma → Q.le gamma bGamma → Q.le Q.zero beta →
      Q.le Q.zero (screamingRecur gamma beta t) ∧
      Q.le (screamingRecur gamma beta t) (Q.mul (Q.ofNat bGammaDen) beta) ∧
      Q.le (Q.mul oneMinusB (screamingRecur gamma beta t)) beta := by
    intro t gamma beta hgnn hgb hbnn
    have hCore : Q.le Q.zero (screamingRecur gamma beta t) ∧
        Q.le (screamingRecur gamma beta t) (Q.mul (Q.ofNat bGammaDen) beta) := by
      induction t with
      | zero => exact ⟨q_le_refl Q.zero, q_mul_nonneg h400Pos hbnn⟩
      | succ m ih =>
        have hm0 : Q.le Q.zero (Q.mul gamma (screamingRecur gamma beta m)) := q_mul_nonneg hgnn ih.1
        have hGe0 : Q.le Q.zero (Q.add (Q.mul gamma (screamingRecur gamma beta m)) beta) :=
          (q_le_congr (q_zero_add Q.zero) (q_eqv_refl _)).mp (q_add_le_add hm0 hbnn)
        have h1 : Q.le (Q.mul gamma (screamingRecur gamma beta m)) (Q.mul bGamma (screamingRecur gamma beta m)) :=
          q_mul_le_mul_of_nonneg_right hgb ih.1
        have h2 : Q.le (Q.mul bGamma (screamingRecur gamma beta m)) (Q.mul bGamma (Q.mul (Q.ofNat bGammaDen) beta)) :=
          q_mul_le_mul_of_nonneg_left hbGammaPos ih.2
        have h3 : Q.eqv (Q.mul bGamma (Q.mul (Q.ofNat bGammaDen) beta)) (Q.mul (Q.ofNat bGammaNum) beta) := by
          have hbMul : Q.eqv (Q.mul bGamma (Q.ofNat bGammaDen)) (Q.ofNat bGammaNum) := by decide
          exact q_eqv_trans (q_eqv_symm (q_mul_assoc bGamma (Q.ofNat bGammaDen) beta)) (q_mul_congr hbMul (q_eqv_refl beta))
        have hSum : Q.le (Q.add (Q.mul gamma (screamingRecur gamma beta m)) beta)
                         (Q.add (Q.mul (Q.ofNat bGammaNum) beta) beta) :=
          q_add_le_add ((q_le_congr (q_eqv_refl _) h3).mp (q_le_trans h1 h2)) (q_le_refl beta)
        have hRhs : Q.eqv (Q.add (Q.mul (Q.ofNat bGammaNum) beta) beta) (Q.mul (Q.ofNat bGammaDen) beta) := by
          have h400 : Q.eqv (Q.add (Q.ofNat bGammaNum) Q.one) (Q.ofNat bGammaDen) := by decide
          exact q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_one_mul beta)))
            (q_eqv_trans (q_eqv_symm (q_add_mul (Q.ofNat bGammaNum) Q.one beta)) (q_mul_congr h400 (q_eqv_refl beta)))
        exact ⟨hGe0, (q_le_congr (q_eqv_refl _) hRhs).mp hSum⟩
    have hMul := q_mul_le_mul_of_nonneg_left hOneMinusPos hCore.2
    have hId : Q.eqv (Q.mul oneMinusB (Q.mul (Q.ofNat bGammaDen) beta)) beta := by
      have h4 : Q.eqv (Q.mul oneMinusB (Q.ofNat bGammaDen)) Q.one := by decide
      exact q_eqv_trans (q_eqv_symm (q_mul_assoc oneMinusB (Q.ofNat bGammaDen) beta))
        (q_eqv_trans (q_mul_congr h4 (q_eqv_refl beta)) (q_one_mul beta))
    exact ⟨hCore.1, hCore.2, (q_le_congr (q_eqv_refl _) hId).mp hMul⟩
  have hKappaUniv : ∀ t : Nat, ∀ gamma beta : Q, Q.le Q.zero gamma → Q.le gamma bGamma → Q.le Q.zero beta → Q.le beta Q.one →
      Q.le (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (screamingRecur gamma beta t))) (Q.ofNat screamingKappaCap) := by
    intro t gamma beta hgnn hgb hbnn hb1
    have htLe : Q.le (screamingRecur gamma beta t) (Q.ofNat bGammaDen) :=
      q_le_trans (hCapUniv t gamma beta hgnn hgb hbnn).2.1
        ((q_le_congr (q_eqv_refl _) (q_mul_one (Q.ofNat bGammaDen))).mp (q_mul_le_mul_of_nonneg_left h400Pos hb1))
    have h4Le := q_add_le_add (q_le_refl Q.one) (q_mul_le_mul_of_nonneg_left h4Pos htLe)
    have h1601 : Q.eqv (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (Q.ofNat bGammaDen))) (Q.ofNat screamingKappaCap) := by decide
    exact (q_le_congr (q_eqv_refl _) h1601).mp h4Le
  have hUncapped : Q.lt (Q.ofNat screamingKappaCap)
      (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (screamingRecur Q.one Q.one screamingMaxStepsT))) := by
    have h1 := screamingRecur_uncapped screamingMaxStepsT
    have h2 : Q.eqv (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (screamingRecur Q.one Q.one screamingMaxStepsT)))
                    (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (Q.ofNat screamingMaxStepsT))) :=
      q_add_congr (q_eqv_refl Q.one) (q_mul_congr (q_eqv_refl (Q.ofNat lambdaMinDen)) h1)
    have hCmp : Q.lt (Q.ofNat screamingKappaCap) (Q.add Q.one (Q.mul (Q.ofNat lambdaMinDen) (Q.ofNat screamingMaxStepsT))) := by decide
    exact (q_lt_congr (q_eqv_refl _) (q_eqv_symm h2)).mp hCmp
  exact ⟨hSingPSD, hNotSPD, hRegSPD, hCapUniv, hKappaUniv, hUncapped⟩


-- ===========================================================================
-- Section 6: Pillar 2 — 2-DCA Eckart-Young Obstructions, GRN & Lemma C.1
-- ===========================================================================

private theorem mem_list_map_elim {α β : Type} (f : α → β) (l : List α) (y : β)
    (h : y ∈ l.map f) : ∃ x : α, x ∈ l ∧ f x = y := by
  induction l with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | head _ => exact ⟨a, List.Mem.head xs, rfl⟩
    | tail _ ht =>
      rcases ih ht with ⟨x, hx, hfx⟩
      exact ⟨x, List.Mem.tail a hx, hfx⟩

private theorem mem_list_map_intro {α β : Type} (f : α → β) (l : List α) (x : α)
    (hx : x ∈ l) : f x ∈ l.map f := by
  induction hx with
  | head xs => exact List.Mem.head (xs.map f)
  | tail a _ ih => exact List.Mem.tail (f a) ih

private def matEqv : List (List Q) → List (List Q) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | r1 :: A1, r2 :: B1 => vecEqv r1 r2 ∧ matEqv A1 B1

private theorem matEqv_refl (A : List (List Q)) : matEqv A A := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨vecEqv_refl r, ih⟩

private theorem matEqv_symm {A B : List (List Q)} (h : matEqv A B) : matEqv B A := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim h
    | cons rb rsb => exact ⟨vecEqv_symm h.1, ih h.2⟩

private theorem matEqv_trans {A B C : List (List Q)} (hab : matEqv A B) (hbc : matEqv B C) :
    matEqv A C := by
  induction A generalizing B C with
  | nil =>
    cases B with
    | nil => cases C with | nil => trivial | cons _ _ => exact False.elim hbc
    | cons _ _ => exact False.elim hab
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim hab
    | cons rb rsb =>
      cases C with
      | nil => exact False.elim hbc
      | cons rc rsc => exact ⟨vecEqv_trans hab.1 hbc.1, ih hab.2 hbc.2⟩

private theorem matEqv_congr_matVec {A B : List (List Q)} (h : matEqv A B) (x : List Q) :
    vecEqv (matVec A x) (matVec B x) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim h
    | cons rb rsb => exact ⟨dotQ_congr h.1 (vecEqv_refl x), ih h.2⟩

private def isRectMat (m n : Nat) (A : List (List Q)) : Prop :=
  A.length = m ∧ ∀ r ∈ A, r.length = n

private def frobDotMat : List (List Q) → List (List Q) → Q
  | [], [] => Q.zero
  | [], _ :: _ => Q.zero
  | _ :: _, [] => Q.zero
  | r1 :: A1, r2 :: B1 => Q.add (dotQ r1 r2) (frobDotMat A1 B1)

private def frobNormSq (A : List (List Q)) : Q := frobDotMat A A

private theorem frobNormSq_nonneg (A : List (List Q)) : Q.le Q.zero (frobNormSq A) := by
  induction A with
  | nil => exact q_le_refl Q.zero
  | cons r rs ih => exact q_add_nonneg (normSqQ_nonneg r) ih

private theorem frobDotMat_congr {A1 A2 B1 B2 : List (List Q)}
    (hA : matEqv A1 A2) (hB : matEqv B1 B2) :
    Q.eqv (frobDotMat A1 B1) (frobDotMat A2 B2) := by
  induction A1 generalizing A2 B1 B2 with
  | nil =>
    cases A2 with
    | cons _ _ => exact False.elim hA
    | nil =>
      cases B1 with
      | nil =>
        cases B2 with
        | nil => exact q_eqv_refl Q.zero
        | cons _ _ => exact False.elim hB
      | cons _ _ =>
        cases B2 with
        | nil => exact False.elim hB
        | cons _ _ => exact q_eqv_refl Q.zero
  | cons ra1 rsa1 ih =>
    cases A2 with
    | nil => exact False.elim hA
    | cons ra2 rsa2 =>
      cases B1 with
      | nil =>
        cases B2 with
        | nil => exact q_eqv_refl Q.zero
        | cons _ _ => exact False.elim hB
      | cons rb1 rsb1 =>
        cases B2 with
        | nil => exact False.elim hB
        | cons rb2 rsb2 =>
          exact q_add_congr (dotQ_congr hA.1 hB.1) (ih hA.2 hB.2)

private theorem frobNormSq_congr {A B : List (List Q)} (h : matEqv A B) :
    Q.eqv (frobNormSq A) (frobNormSq B) :=
  frobDotMat_congr h h

private def matSub : List (List Q) → List (List Q) → List (List Q)
  | [], _ => []
  | _ :: _, [] => []
  | r1 :: A1, r2 :: B1 => vecSub r1 r2 :: matSub A1 B1

private theorem matSub_isRectMat (m n : Nat) (A B : List (List Q))
    (hA : isRectMat m n A) (hB : isRectMat m n B) :
    isRectMat m n (matSub A B) := by
  rcases hA with ⟨hAl, hAr⟩
  rcases hB with ⟨hBl, hBr⟩
  have hAux : ∀ xs ys : List (List Q), xs.length = ys.length →
      (∀ r ∈ xs, r.length = n) → (∀ r ∈ ys, r.length = n) →
      (matSub xs ys).length = xs.length ∧ ∀ r ∈ matSub xs ys, r.length = n := by
    intro xs
    induction xs with
    | nil =>
      intro ys hxy _ _
      cases ys with
      | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
      | cons _ _ => exact False.elim (Nat.noConfusion hxy)
    | cons rx rxs ih =>
      intro ys hxy hrx hry
      cases ys with
      | nil => exact False.elim (Nat.noConfusion hxy)
      | cons ry rys =>
        have hSub := ih rys (Nat.succ.inj hxy) (fun r hm => hrx r (List.Mem.tail rx hm)) (fun r hm => hry r (List.Mem.tail ry hm))
        refine ⟨congrArg Nat.succ hSub.1, ?_⟩
        intro row hm
        cases hm with
        | head _ =>
          have h1 := hrx rx (List.Mem.head rxs)
          have h2 := hry ry (List.Mem.head rys)
          rw [vecSub_length rx ry (h1.trans h2.symm), h1]
        | tail _ ht => exact hSub.2 row ht
  have hRes := hAux A B (hAl.trans hBl.symm) hAr hBr
  exact ⟨hRes.1.trans hAl, hRes.2⟩

private theorem matVec_matSub (A B : List (List Q)) (x : List Q)
    (hAB : A.length = B.length) (hA : ∀ r ∈ A, r.length = x.length) (hB : ∀ r ∈ B, r.length = x.length) :
    vecEqv (matVec (matSub A B) x) (vecSub (matVec A x) (matVec B x)) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => trivial
    | cons _ _ => exact False.elim (Nat.noConfusion hAB)
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim (Nat.noConfusion hAB)
    | cons rb rsb =>
      have hra := hA ra (List.Mem.head rsa)
      have hrb := hB rb (List.Mem.head rsb)
      exact ⟨dotQ_sub_left ra rb x (hra.trans hrb.symm),
             ih rsb (Nat.succ.inj hAB) (fun r hr => hA r (List.Mem.tail ra hr)) (fun r hr => hB r (List.Mem.tail rb hr))⟩

private def idRowAux : Nat → Nat → List Q
  | 0, _ => []
  | n + 1, 0 => Q.one :: vecZero n
  | n + 1, k + 1 => Q.zero :: idRowAux n k

private theorem idRowAux_length (n k : Nat) : (idRowAux n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
    cases k with
    | zero =>
      change (vecZero m).length + 1 = m + 1
      rw [vecZero_length]
    | succ j =>
      change (idRowAux m j).length + 1 = m + 1
      rw [ih j]

private def idMatAux : Nat → Nat → Nat → List (List Q)
  | _, 0, _ => []
  | n, m + 1, i => idRowAux n i :: idMatAux n m (i + 1)

private def idMat (n : Nat) : List (List Q) := idMatAux n n 0

private theorem idMatAux_rect (n m i : Nat) : isRectMat m n (idMatAux n m i) := by
  induction m generalizing i with
  | zero => exact ⟨rfl, fun _ h => by cases h⟩
  | succ k ih =>
    have hSub := ih (i + 1)
    refine ⟨congrArg Nat.succ hSub.1, ?_⟩
    intro r hr
    cases hr with
    | head _ => exact idRowAux_length n i
    | tail _ ht => exact hSub.2 r ht

private theorem idMat_isSquare (n : Nat) : isSquareMat n (idMat n) := idMatAux_rect n n 0

private theorem dotQ_idRowAux_normSq (n k : Nat) (hk : k < n) :
    Q.eqv (normSqQ (idRowAux n k)) Q.one := by
  induction n generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    cases k with
    | zero =>
      change Q.eqv (Q.add (Q.mul Q.one Q.one) (normSqQ (vecZero m))) Q.one
      exact q_eqv_trans (q_add_congr (q_mul_one Q.one) (dotQ_zero_left (vecZero m) m)) (q_add_zero Q.one)
    | succ j =>
      change Q.eqv (Q.add (Q.mul Q.zero Q.zero) (normSqQ (idRowAux m j))) Q.one
      have ihj := ih j (Nat.lt_of_succ_lt_succ hk)
      exact q_eqv_trans (q_add_congr (q_mul_zero Q.zero) ihj) (q_zero_add Q.one)

private theorem matVec_idMatAux_tail (n m i : Nat) (x : List Q) (hLen : i + m = n) (hx : x.length = n) :
    vecEqv (matVec (idMatAux n m i) x) (listDrop i x) := by
  induction m generalizing n i x with
  | zero =>
    change vecEqv [] (listDrop i x)
    have hi : i = n := hLen
    have hl : (listDrop i x).length = 0 := by
      have hsub : x.length - i = 0 := by rw [hx, hi, Nat.sub_self]
      rw [listDrop_length i x (by rw [hx, hi]; exact Nat.le_refl _), hx, hi, Nat.sub_self]
    cases hd : listDrop i x with
    | nil => trivial
    | cons _ _ => rw [hd] at hl; exact False.elim (Nat.noConfusion hl)
  | succ k ih =>
    have hAux : ∀ d l : Nat, ∀ y : List Q, l + (k + 1) ≤ d → y.length = d →
        ∃ c rest, listDrop l y = c :: rest ∧ Q.eqv (dotQ (idRowAux d l) y) c ∧
                  rest = listDrop (l + 1) y := by
      intro d l y
      induction d generalizing l y with
      | zero =>
        intro hle _
        have hlt : 0 < l + (k + 1) := Nat.succ_pos _
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hle))
      | succ d' ihd =>
        intro hle hy
        cases y with
        | nil => exact False.elim (Nat.noConfusion hy)
        | cons a ys =>
          cases l with
          | zero =>
            refine ⟨a, ys, rfl, ?_, rfl⟩
            change Q.eqv (Q.add (Q.mul Q.one a) (dotQ (vecZero d') ys)) a
            exact q_eqv_trans (q_add_congr (q_one_mul a) (dotQ_zero_left ys d')) (q_add_zero a)
          | succ l' =>
            have hSub := ihd l' ys (Nat.le_of_succ_le_succ (by rw [Nat.succ_add] at hle; exact hle)) (Nat.succ.inj hy)
            rcases hSub with ⟨c, rest, hDrp, hDot, hRest⟩
            refine ⟨c, rest, ?_, ?_, ?_⟩
            · exact hDrp
            · change Q.eqv (Q.add (Q.mul Q.zero a) (dotQ (idRowAux d' l') ys)) c
              exact q_eqv_trans (q_add_congr (q_zero_mul a) hDot) (q_zero_add c)
            · exact hRest
    have hStep := hAux n i x (by rw [hLen]; exact Nat.le_refl _) hx
    rcases hStep with ⟨c, rest, hDrp, hDot, hRest⟩
    have hTail := ih n (i + 1) x (by rw [← hLen, Nat.add_assoc, Nat.add_comm 1 k]) hx
    change vecEqv (dotQ (idRowAux n i) x :: matVec (idMatAux n k (i + 1)) x) (listDrop i x)
    rw [hDrp]
    rw [← hRest] at hTail
    exact ⟨hDot, hTail⟩

private theorem matVec_idMat_eqv (n : Nat) (x : List Q) (hx : x.length = n) :
    vecEqv (matVec (idMat n) x) x :=
  matVec_idMatAux_tail n n 0 x (Nat.zero_add n) hx

private theorem idMatAux_pairwiseOrtho (n m i : Nat) (hLen : i + m ≤ n) :
    pairwiseOrtho (idMatAux n m i) := by
  have hDotLt : ∀ d a b : Nat, a < b → Q.eqv (dotQ (idRowAux d a) (idRowAux d b)) Q.zero := by
    intro d
    induction d with
    | zero => intro _ _ _; exact q_eqv_refl Q.zero
    | succ d' ihd =>
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact False.elim (Nat.lt_irrefl 0 hab)
        | succ b' =>
          change Q.eqv (Q.add (Q.mul Q.one Q.zero) (dotQ (vecZero d') (idRowAux d' b'))) Q.zero
          exact q_eqv_trans (q_add_congr (q_mul_zero Q.one) (dotQ_zero_left _ d')) (q_zero_add Q.zero)
      | succ a' =>
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero _ hab)
        | succ b' =>
          change Q.eqv (Q.add (Q.mul Q.zero Q.zero) (dotQ (idRowAux d' a') (idRowAux d' b'))) Q.zero
          exact q_eqv_trans (q_add_congr (q_mul_zero Q.zero) (ihd a' b' (Nat.lt_of_succ_lt_succ hab))) (q_zero_add Q.zero)
  have hMemLt : ∀ (k start : Nat) (v : List Q), v ∈ idMatAux n k start →
      ∃ j : Nat, start ≤ j ∧ j < start + k ∧ v = idRowAux n j := by
    intro k
    induction k with
    | zero => intro start v hv; cases hv
    | succ k' ihk =>
      intro start v hv
      cases hv with
      | head _ =>
        exact ⟨start, Nat.le_refl start, Nat.lt_of_succ_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k')) start), rfl⟩
      | tail _ ht =>
        rcases ihk (start + 1) v ht with ⟨j, hsj, hjlt, hveq⟩
        refine ⟨j, Nat.le_trans (Nat.le_succ start) hsj, ?_, hveq⟩
        rw [Nat.add_assoc, Nat.add_comm 1 k'] at hjlt
        exact hjlt
  induction m generalizing i with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_, ih (i + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hLen)⟩
    intro w hw
    rcases hMemLt k (i + 1) w hw with ⟨j, hij, _, hweq⟩
    rw [hweq]
    exact hDotLt n i j (Nat.lt_of_succ_le hij)

private theorem idMat_pairwiseOrtho (n : Nat) : pairwiseOrtho (idMat n) :=
  idMatAux_pairwiseOrtho n n 0 (by rw [Nat.zero_add]; exact Nat.le_refl n)

private theorem idMat_norms_one (n : Nat) : ∀ e ∈ idMat n, Q.eqv (normSqQ e) Q.one := by
  have hAux : ∀ k start : Nat, start + k ≤ n → ∀ e ∈ idMatAux n k start, Q.eqv (normSqQ e) Q.one := by
    intro k
    induction k with
    | zero => intro _ _ e he; cases he
    | succ k' ihk =>
      intro start hle e he
      cases he with
      | head _ =>
        exact dotQ_idRowAux_normSq n start (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k')) start)) hle)
      | tail _ ht =>
        exact ihk (start + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 k']; exact hle) e ht
  exact hAux n 0 (by rw [Nat.zero_add]; exact Nat.le_refl n)

private def colHeads : List (List Q) → List Q
  | [] => []
  | [] :: rs => Q.zero :: colHeads rs
  | (a :: _) :: rs => a :: colHeads rs

private def colTails : List (List Q) → List (List Q)
  | [] => []
  | [] :: rs => [] :: colTails rs
  | (_ :: t) :: rs => t :: colTails rs

private theorem colHeads_length (A : List (List Q)) : (colHeads A).length = A.length := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => change (colHeads rs).length + 1 = rs.length + 1; rw [ih]
    | cons _ _ => change (colHeads rs).length + 1 = rs.length + 1; rw [ih]

private theorem colTails_length (A : List (List Q)) : (colTails A).length = A.length := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => change (colTails rs).length + 1 = rs.length + 1; rw [ih]
    | cons _ _ => change (colTails rs).length + 1 = rs.length + 1; rw [ih]

private theorem colTails_row_length (n : Nat) (A : List (List Q))
    (h : ∀ r ∈ A, r.length = n + 1) : ∀ t ∈ colTails A, t.length = n := by
  intro t ht
  induction A with
  | nil => cases ht
  | cons r rs ih =>
    cases r with
    | nil =>
      have h0 : (0 : Nat) = n + 1 := h [] (List.Mem.head rs)
      exact False.elim (Nat.noConfusion h0)
    | cons a xs =>
      have hHead := h (a :: xs) (List.Mem.head rs)
      cases ht with
      | head _ => exact Nat.succ.inj hHead
      | tail _ htl => exact ih (fun row hm => h row (List.Mem.tail _ hm)) htl

private def matTranspose : Nat → List (List Q) → List (List Q)
  | 0, _ => []
  | n + 1, A => colHeads A :: matTranspose n (colTails A)

private theorem matTranspose_rect (m n : Nat) (A : List (List Q)) (hA : isRectMat m n A) :
    isRectMat n m (matTranspose n A) := by
  rcases hA with ⟨hAl, hAr⟩
  induction n generalizing A with
  | zero => exact ⟨rfl, fun _ hm => by cases hm⟩
  | succ k ih =>
    have hSub := ih (colTails A) (hAl ▸ colTails_length A) (colTails_row_length k A hAr)
    refine ⟨congrArg Nat.succ hSub.1, ?_⟩
    intro r hr
    cases hr with
    | head _ => exact (colHeads_length A).trans hAl
    | tail _ ht => exact hSub.2 r ht

private theorem matVec_consCol (A : List (List Q)) (y0 : Q) (ys : List Q)
    (hNe : ∀ r ∈ A, 0 < r.length) :
    vecEqv (matVec A (y0 :: ys)) (vecAdd (vecScale y0 (colHeads A)) (matVec (colTails A) ys)) := by
  induction A with
  | nil => trivial
  | cons r rs ih =>
    cases r with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hNe [] (List.Mem.head rs)))
    | cons a as =>
      have hTail := ih (fun row hm => hNe row (List.Mem.tail (a :: as) hm))
      change vecEqv (Q.add (Q.mul a y0) (dotQ as ys) :: matVec rs (y0 :: ys))
                    (Q.add (Q.mul y0 a) (dotQ as ys) :: vecAdd (vecScale y0 (colHeads rs)) (matVec (colTails rs) ys))
      exact ⟨q_add_congr (q_mul_comm a y0) (q_eqv_refl _), hTail⟩

private theorem dotQ_matVec_transpose (n : Nat) (A : List (List Q)) (hCols : ∀ r ∈ A, r.length = n)
    (x y : List Q) (hx : x.length = A.length) (hy : y.length = n) :
    Q.eqv (dotQ x (matVec A y)) (dotQ (matVec (matTranspose n A) x) y) := by
  induction n generalizing A x y with
  | zero =>
    cases y with
    | cons _ _ => exact False.elim (Nat.noConfusion hy)
    | nil =>
      have hNil : ∀ xs : List Q, ∀ M : List (List Q), (∀ r ∈ M, r.length = 0) →
          Q.eqv (dotQ xs (matVec M [])) Q.zero := by
        intro xs M hM
        induction M generalizing xs with
        | nil => exact dotQ_zero_right xs 0
        | cons r rs ihm =>
          cases xs with
          | nil => exact q_eqv_refl Q.zero
          | cons b bs =>
            cases r with
            | cons _ _ => exact False.elim (Nat.noConfusion (hM _ (List.Mem.head rs)))
            | nil =>
              change Q.eqv (Q.add (Q.mul b Q.zero) (dotQ bs (matVec rs []))) Q.zero
              exact q_eqv_trans (q_add_congr (q_mul_zero b) (ihm bs (fun row hm => hM row (List.Mem.tail [] hm)))) (q_zero_add Q.zero)
      exact hNil x A hCols
  | succ k ih =>
    cases y with
    | nil => exact False.elim (Nat.noConfusion hy)
    | cons y0 ys =>
      have hNe : ∀ r ∈ A, 0 < r.length := fun r hr => by rw [hCols r hr]; exact Nat.succ_pos k
      have hmv := matVec_consCol A y0 ys hNe
      have hSplit := dotQ_congr (vecEqv_refl x) hmv
      have hLen1 : (vecScale y0 (colHeads A)).length = (matVec (colTails A) ys).length := by
        rw [vecScale_length, colHeads_length, matVec_length, colTails_length]
      have hAdd := dotQ_add_right x (vecScale y0 (colHeads A)) (matVec (colTails A) ys) hLen1
      have hTerm1 : Q.eqv (dotQ x (vecScale y0 (colHeads A))) (Q.mul (dotQ (colHeads A) x) y0) :=
        q_eqv_trans (dotQ_scale_right y0 x (colHeads A))
          (q_eqv_trans (q_mul_comm y0 (dotQ x (colHeads A))) (q_mul_congr (dotQ_comm x (colHeads A)) (q_eqv_refl y0)))
      have hTerm2 : Q.eqv (dotQ x (matVec (colTails A) ys)) (dotQ (matVec (matTranspose k (colTails A)) x) ys) :=
        ih (colTails A) (colTails_row_length k A hCols) x ys (hx.trans (colTails_length A).symm) (Nat.succ.inj hy)
      exact q_eqv_trans hSplit (q_eqv_trans hAdd (q_add_congr hTerm1 hTerm2))

private theorem frobNormSq_consCol (A : List (List Q)) (hNe : ∀ r ∈ A, 0 < r.length) :
    Q.eqv (frobNormSq A) (Q.add (normSqQ (colHeads A)) (frobNormSq (colTails A))) := by
  induction A with
  | nil => exact q_eqv_symm (q_add_zero Q.zero)
  | cons r rs ih =>
    cases r with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hNe [] (List.Mem.head rs)))
    | cons a as =>
      have ihs := ih (fun row hm => hNe row (List.Mem.tail (a :: as) hm))
      change Q.eqv (Q.add (Q.add (Q.mul a a) (normSqQ as)) (frobNormSq rs))
                   (Q.add (Q.add (Q.mul a a) (normSqQ (colHeads rs))) (Q.add (normSqQ as) (frobNormSq (colTails rs))))
      exact q_eqv_trans (q_add_congr (q_eqv_refl _) ihs) (q_add_4 (Q.mul a a) (normSqQ as) (normSqQ (colHeads rs)) (frobNormSq (colTails rs)))

private theorem frobNormSq_transpose (n : Nat) (A : List (List Q)) (hCols : ∀ r ∈ A, r.length = n) :
    Q.eqv (frobNormSq (matTranspose n A)) (frobNormSq A) := by
  induction n generalizing A with
  | zero =>
    have h0 : Q.eqv (frobNormSq A) Q.zero := by
      induction A with
      | nil => exact q_eqv_refl Q.zero
      | cons r rs ih =>
        cases r with
        | cons _ _ => exact False.elim (Nat.noConfusion (hCols _ (List.Mem.head rs)))
        | nil => exact q_eqv_trans (q_add_congr (q_eqv_refl Q.zero) (ih (fun row hm => hCols row (List.Mem.tail [] hm)))) (q_zero_add Q.zero)
    exact q_eqv_symm h0
  | succ k ih =>
    have hNe : ∀ r ∈ A, 0 < r.length := fun r hr => by rw [hCols r hr]; exact Nat.succ_pos k
    have hStep := ih (colTails A) (colTails_row_length k A hCols)
    have hFrob := frobNormSq_consCol A hNe
    change Q.eqv (Q.add (normSqQ (colHeads A)) (frobNormSq (matTranspose k (colTails A)))) (frobNormSq A)
    exact q_eqv_trans (q_add_congr (q_eqv_refl (normSqQ (colHeads A))) hStep) (q_eqv_symm hFrob)

private theorem matTranspose_cons_head_tail (k : Nat) (r : List Q) (hr : r.length = k) (B : List (List Q)) :
    colHeads (matTranspose k (r :: B)) = r ∧ colTails (matTranspose k (r :: B)) = matTranspose k B := by
  induction k generalizing r B with
  | zero =>
    cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => exact False.elim (Nat.noConfusion hr)
  | succ k' ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hr)
    | cons a t =>
      have hSub := ih t (Nat.succ.inj hr) (colTails B)
      change colHeads ((a :: colHeads B) :: matTranspose k' (t :: colTails B)) = a :: t ∧
             colTails ((a :: colHeads B) :: matTranspose k' (t :: colTails B)) = colHeads B :: matTranspose k' (colTails B)
      exact ⟨congrArg (List.cons a) hSub.1, congrArg (List.cons (colHeads B)) hSub.2⟩

private theorem matTranspose_invol (k : Nat) (B : List (List Q)) (hCols : ∀ r ∈ B, r.length = k) :
    matTranspose B.length (matTranspose k B) = B := by
  induction B with
  | nil => rfl
  | cons r rs ih =>
    have hSplit := matTranspose_cons_head_tail k r (hCols r (List.Mem.head rs)) rs
    change colHeads (matTranspose k (r :: rs)) :: matTranspose rs.length (colTails (matTranspose k (r :: rs))) = r :: rs
    rw [hSplit.1, hSplit.2, ih (fun row hm => hCols row (List.Mem.tail r hm))]

private def matMul (n : Nat) (A B : List (List Q)) : List (List Q) :=
  let bt := matTranspose n B
  A.map (fun row => matVec bt row)

private def matMulRightT (A B : List (List Q)) : List (List Q) :=
  A.map (fun row => matVec B row)

private theorem matMul_isRectMat (m k n : Nat) (A B : List (List Q))
    (hA : isRectMat m k A) (hB : isRectMat k n B) :
    isRectMat m n (matMul n A B) := by
  rcases hA with ⟨hAl, _⟩
  have hBt := matTranspose_rect k n B hB
  refine ⟨(list_length_map _ A).trans hAl, ?_⟩
  intro r hr
  rcases mem_list_map_elim _ A r hr with ⟨row, _, rfl⟩
  rw [matVec_length]
  exact hBt.1

private theorem matMulRightT_isRectMat (m k n : Nat) (A B : List (List Q))
    (hA : isRectMat m k A) (hB : isRectMat n k B) :
    isRectMat m n (matMulRightT A B) := by
  rcases hA with ⟨hAl, _⟩
  rcases hB with ⟨hBl, _⟩
  refine ⟨(list_length_map _ A).trans hAl, ?_⟩
  intro r hr
  rcases mem_list_map_elim _ A r hr with ⟨row, _, rfl⟩
  rw [matVec_length]
  exact hBl

private theorem matMul_matTranspose_eq_rightT (n k : Nat) (A B : List (List Q))
    (hBn : B.length = n) (hBk : ∀ r ∈ B, r.length = k) :
    matMul n A (matTranspose k B) = matMulRightT A B := by
  unfold matMul matMulRightT
  have hInv := matTranspose_invol k B hBk
  rw [hBn] at hInv
  rw [hInv]

private theorem matVec_matMul (m k n : Nat) (A B : List (List Q))
    (hA : isRectMat m k A) (hB : isRectMat k n B) (x : List Q) (hx : x.length = n) :
    vecEqv (matVec (matMul n A B) x) (matVec A (matVec B x)) := by
  rcases hA with ⟨_, hAr⟩
  rcases hB with ⟨hBl, hBr⟩
  unfold matMul
  have hAux : ∀ xs : List (List Q), (∀ r ∈ xs, r.length = k) →
      vecEqv (matVec (xs.map (fun row => matVec (matTranspose n B) row)) x) (matVec xs (matVec B x)) := by
    intro xs hxs
    induction xs with
    | nil => trivial
    | cons r rs ih =>
      have hrk := hxs r (List.Mem.head rs)
      have hDot := dotQ_matVec_transpose n B hBr r x (hrk.trans hBl.symm) hx
      exact ⟨q_eqv_symm hDot, ih (fun row hm => hxs row (List.Mem.tail r hm))⟩
  exact hAux A hAr

private def isOrthogonalMat (n : Nat) (U : List (List Q)) : Prop :=
  isSquareMat n U ∧
  matEqv (matMul n (matTranspose n U) U) (idMat n) ∧
  matEqv (matMul n U (matTranspose n U)) (idMat n)

private theorem orthogonal_dotQ_preserve (n : Nat) (U : List (List Q))
    (hU : isOrthogonalMat n U) (x y : List Q) (hx : x.length = n) (hy : y.length = n) :
    Q.eqv (dotQ (matVec U x) (matVec U y)) (dotQ x y) := by
  rcases hU with ⟨hUSq, hUTU, _⟩
  have hUT := matTranspose_rect n n U hUSq
  have h1 := dotQ_matVec_transpose n U hUSq.2 (matVec U x) y (by rw [matVec_length, hUSq.1]) hy
  have h2 := vecEqv_symm (matVec_matMul n n n (matTranspose n U) U hUT hUSq x hx)
  have hMv : vecEqv (matVec (matTranspose n U) (matVec U x)) x :=
    vecEqv_trans h2 (vecEqv_trans (matEqv_congr_matVec hUTU x) (matVec_idMat_eqv n x hx))
  exact q_eqv_trans h1 (dotQ_congr hMv (vecEqv_refl y))

private theorem orthogonal_transpose_isOrthogonal (n : Nat) (U : List (List Q))
    (hU : isOrthogonalMat n U) : isOrthogonalMat n (matTranspose n U) := by
  rcases hU with ⟨hUSq, hUTU, hUUT⟩
  have hInv : matTranspose n (matTranspose n U) = U := by
    have h0 := matTranspose_invol n U hUSq.2
    rw [hUSq.1] at h0
    exact h0
  refine ⟨matTranspose_rect n n U hUSq, ?_, ?_⟩
  · rw [hInv]; exact hUUT
  · rw [hInv]; exact hUTU

private theorem frobNormSq_right_orth (m n : Nat) (E V : List (List Q))
    (hE : isRectMat m n E) (hV : isOrthogonalMat n V) :
    Q.eqv (frobNormSq (matMulRightT E V)) (frobNormSq E) := by
  rcases hE with ⟨_, hEr⟩
  have hAux : ∀ rows : List (List Q), (∀ r ∈ rows, r.length = n) →
      Q.eqv (frobNormSq (rows.map (fun row => matVec V row))) (frobNormSq rows) := by
    intro rows hrows
    induction rows with
    | nil => exact q_eqv_refl Q.zero
    | cons r rs ih =>
      have hrn := hrows r (List.Mem.head rs)
      have hNorm := orthogonal_dotQ_preserve n V hV r r hrn hrn
      exact q_add_congr hNorm (ih (fun row hm => hrows row (List.Mem.tail r hm)))
  exact hAux E hEr

private theorem colHeads_matMul (k m : Nat) (U E : List (List Q))
    (_hU : ∀ r ∈ U, r.length = m) (_hE : E.length = m) :
    vecEqv (colHeads (matMul (k + 1) U E)) (matVec U (colHeads E)) := by
  unfold matMul
  have hAux : ∀ rows : List (List Q),
      vecEqv (colHeads (rows.map (fun row => matVec (matTranspose (k + 1) E) row))) (matVec rows (colHeads E)) := by
    intro rows
    induction rows with
    | nil => trivial
    | cons row rs ih =>
      change vecEqv (colHeads ((dotQ (colHeads E) row :: matVec (matTranspose k (colTails E)) row) ::
                                (rs.map (fun r => matVec (matTranspose (k + 1) E) r))))
                    (dotQ row (colHeads E) :: matVec rs (colHeads E))
      exact ⟨dotQ_comm (colHeads E) row, ih⟩
  exact hAux U

private theorem colTails_matMul (k : Nat) (U E : List (List Q)) :
    colTails (matMul (k + 1) U E) = matMul k U (colTails E) := by
  unfold matMul
  induction U with
  | nil => rfl
  | cons row rs ih =>
    change colTails ((dotQ (colHeads E) row :: matVec (matTranspose k (colTails E)) row) ::
                     (rs.map (fun r => matVec (matTranspose (k + 1) E) r))) =
           matVec (matTranspose k (colTails E)) row :: (rs.map (fun r => matVec (matTranspose k (colTails E)) r))
    exact congrArg (List.cons (matVec (matTranspose k (colTails E)) row)) ih

private theorem frobNormSq_left_orth (m k : Nat) (U E : List (List Q))
    (hU : isOrthogonalMat m U) (hE : isRectMat m k E) :
    Q.eqv (frobNormSq (matMul k U E)) (frobNormSq E) := by
  rcases hE with ⟨hEl, hEr⟩
  have hUSq := hU.1
  induction k generalizing E with
  | zero =>
    have h1 : ∀ r ∈ matMul 0 U E, r.length = 0 :=
      (matMul_isRectMat m m 0 U E hUSq ⟨hEl, hEr⟩).2
    have hF1 : Q.eqv (frobNormSq (matMul 0 U E)) Q.zero :=
      q_eqv_trans (q_eqv_symm (frobNormSq_transpose 0 (matMul 0 U E) h1)) (q_eqv_refl Q.zero)
    have hF2 : Q.eqv (frobNormSq E) Q.zero :=
      q_eqv_trans (q_eqv_symm (frobNormSq_transpose 0 E hEr)) (q_eqv_refl Q.zero)
    exact q_eqv_trans hF1 (q_eqv_symm hF2)
  | succ k' ih =>
    have hMulRect := matMul_isRectMat m m (k' + 1) U E hUSq ⟨hEl, hEr⟩
    have hNeM : ∀ r ∈ matMul (k' + 1) U E, 0 < r.length := fun r hr => by rw [hMulRect.2 r hr]; exact Nat.succ_pos k'
    have hNeE : ∀ r ∈ E, 0 < r.length := fun r hr => by rw [hEr r hr]; exact Nat.succ_pos k'
    have hL := frobNormSq_consCol (matMul (k' + 1) U E) hNeM
    have hR := frobNormSq_consCol E hNeE
    have hColEq := colHeads_matMul k' m U E hUSq.2 hEl
    have hColNorm : Q.eqv (normSqQ (colHeads (matMul (k' + 1) U E))) (normSqQ (colHeads E)) :=
      q_eqv_trans (dotQ_congr hColEq hColEq)
        (orthogonal_dotQ_preserve m U hU (colHeads E) (colHeads E)
          ((colHeads_length E).trans hEl) ((colHeads_length E).trans hEl))
    have hTailEq : colTails (matMul (k' + 1) U E) = matMul k' U (colTails E) := colTails_matMul k' U E
    have hTailNorm : Q.eqv (frobNormSq (colTails (matMul (k' + 1) U E))) (frobNormSq (colTails E)) := by
      rw [hTailEq]
      exact ih (colTails E) ((colTails_length E).trans hEl) (colTails_row_length k' E hEr)
    exact q_eqv_trans hL (q_eqv_trans (q_add_congr hColNorm hTailNorm) (q_eqv_symm hR))

-- Bessel & Unnormalized Orthogonal Projection Inequality
private def besselSum (x : List Q) : List (List Q) → Q
  | [] => Q.zero
  | u :: us => Q.add (Q.div (Q.sq (dotQ x u)) (normSqQ u)) (besselSum x us)

private def sumSqDots (x : List Q) : List (List Q) → Q
  | [] => Q.zero
  | u :: us => Q.add (Q.sq (dotQ x u)) (sumSqDots x us)

private def orthoProjRes (x : List Q) : List (List Q) → List Q
  | [] => x
  | u :: us => orthoProjRes (vecSub x (vecScale (Q.div (dotQ x u) (normSqQ u)) u)) us

private theorem besselSum_nonneg (x : List Q) (us : List (List Q)) :
    Q.le Q.zero (besselSum x us) := by
  induction us with
  | nil => exact q_le_refl Q.zero
  | cons u us ih =>
    have hTerm : Q.le Q.zero (Q.div (Q.sq (dotQ x u)) (normSqQ u)) := by
      unfold Q.div
      have hs : Q.le Q.zero (Q.inv (normSqQ u)) := by
        have hnn := (q_nonneg_iff_num_nonneg (normSqQ u)).mp (normSqQ_nonneg u)
        cases hn : (normSqQ u).num with
        | ofNat m =>
          cases m with
          | zero => unfold Q.inv; rw [hn]; exact q_le_refl Q.zero
          | succ k =>
            have hPos : Q.lt Q.zero (normSqQ u) := (q_pos_iff_num_pos (normSqQ u)).mpr (by rw [hn]; exact int_lt_of_exists (k := k) (int_zero_add _).symm)
            exact q_le_of_lt (q_inv_pos_of_pos hPos)
        | negSucc k => rw [hn] at hnn; cases hnn
      exact q_mul_nonneg (q_sq_nonneg (dotQ x u)) hs
    exact q_add_nonneg hTerm ih

private theorem bessel_single_step {n : Nat} {x u : List Q}
    (hx : x.length = n) (hu : u.length = n) (hnz : ¬ vecEqv u (vecZero n)) :
    let c := Q.div (dotQ x u) (normSqQ u)
    let x' := vecSub x (vecScale c u)
    x'.length = n ∧ Q.eqv (dotQ x' u) Q.zero ∧
    Q.eqv (normSqQ x) (Q.add (Q.div (Q.sq (dotQ x u)) (normSqQ u)) (normSqQ x')) ∧
    (∀ v : List Q, Q.eqv (dotQ u v) Q.zero → Q.eqv (dotQ x' v) (dotQ x v)) := by
  intro c x'
  have hsPos : Q.lt Q.zero (normSqQ u) := normSqQ_pos_of_nonZero (by rw [hu]; exact hnz)
  have hsNz : ¬ Q.eqv (normSqQ u) Q.zero := q_ne_zero_of_pos hsPos
  have hx'Len : x'.length = n := by rw [vecSub_length x (vecScale c u) (by rw [vecScale_length, hx, hu]), hx]
  have hcu : Q.eqv (Q.mul c (normSqQ u)) (dotQ x u) :=
    q_eqv_trans (q_mul_comm c (normSqQ u)) (q_div_mul_cancel (a := dotQ x u) hsNz)
  have hDot0 : Q.eqv (dotQ x' u) Q.zero := by
    have h1 := dotQ_sub_left x (vecScale c u) u (by rw [vecScale_length, hx, hu])
    have h2 := dotQ_scale_left c u u
    have h3 : Q.eqv (Q.sub (dotQ x u) (dotQ (vecScale c u) u)) (Q.sub (dotQ x u) (dotQ x u)) :=
      q_sub_congr (q_eqv_refl (dotQ x u)) (q_eqv_trans h2 hcu)
    exact q_eqv_trans h1 (q_eqv_trans h3 (q_sub_self (dotQ x u)))
  have hPyth : Q.eqv (normSqQ x) (Q.add (Q.div (Q.sq (dotQ x u)) (normSqQ u)) (normSqQ x')) := by
    have hSub : Q.eqv (normSqQ x') (Q.sub (normSqQ x) (Q.div (Q.sq (dotQ x u)) (normSqQ u))) := by
      have h1 := dotQ_sub_left x (vecScale c u) x' (by rw [vecScale_length, hx, hu])
      have h2 : Q.eqv (dotQ (vecScale c u) x') Q.zero :=
        q_eqv_trans (dotQ_scale_left c u x') (q_eqv_trans (q_mul_congr (q_eqv_refl c) (q_eqv_trans (dotQ_comm u x') hDot0)) (q_mul_zero c))
      have h3 : Q.eqv (dotQ x x') (Q.sub (normSqQ x) (Q.mul c (dotQ x u))) := by
        have ha := dotQ_sub_right x x (vecScale c u) (by rw [vecScale_length, hx, hu])
        have hb := dotQ_scale_right c x u
        exact q_eqv_trans ha (q_sub_congr (q_eqv_refl (normSqQ x)) hb)
      have h4' : Q.eqv (Q.mul (Q.mul (dotQ x u) (Q.inv (normSqQ u))) (dotQ x u))
                       (Q.mul (Q.mul (dotQ x u) (dotQ x u)) (Q.inv (normSqQ u))) :=
        q_mul_right_comm (dotQ x u) (Q.inv (normSqQ u)) (dotQ x u)
      exact q_eqv_trans h1 (q_eqv_trans (q_sub_congr h3 h2) (q_eqv_trans (q_sub_zero _) (q_sub_congr (q_eqv_refl (normSqQ x)) h4')))
    have hAdd := q_add_congr (q_eqv_refl (Q.div (Q.sq (dotQ x u)) (normSqQ u))) hSub
    exact q_eqv_symm (q_eqv_trans hAdd (q_eqv_trans (q_add_comm _ _) (q_sub_add_cancel (normSqQ x) _)))
  have hOrth : ∀ v : List Q, Q.eqv (dotQ u v) Q.zero → Q.eqv (dotQ x' v) (dotQ x v) := by
    intro v huv
    have h1 := dotQ_sub_left x (vecScale c u) v (by rw [vecScale_length, hx, hu])
    have h2 : Q.eqv (dotQ (vecScale c u) v) Q.zero :=
      q_eqv_trans (dotQ_scale_left c u v) (q_eqv_trans (q_mul_congr (q_eqv_refl c) huv) (q_mul_zero c))
    exact q_eqv_trans h1 (q_eqv_trans (q_sub_congr (q_eqv_refl (dotQ x v)) h2) (q_sub_zero (dotQ x v)))
  exact ⟨hx'Len, hDot0, hPyth, hOrth⟩

private theorem besselSum_congr_list (x y : List Q) (us : List (List Q))
    (h : ∀ u ∈ us, Q.eqv (dotQ x u) (dotQ y u)) :
    Q.eqv (besselSum x us) (besselSum y us) := by
  induction us with
  | nil => exact q_eqv_refl Q.zero
  | cons u us ih =>
    have h1 := h u (List.Mem.head us)
    have hSq : Q.eqv (Q.sq (dotQ x u)) (Q.sq (dotQ y u)) := q_mul_congr h1 h1
    have hTerm : Q.eqv (Q.div (Q.sq (dotQ x u)) (normSqQ u)) (Q.div (Q.sq (dotQ y u)) (normSqQ u)) :=
      q_mul_congr hSq (q_eqv_refl (Q.inv (normSqQ u)))
    exact q_add_congr hTerm (ih (fun v hv => h v (List.Mem.tail u hv)))

private theorem bessel_pythagorean (n : Nat) (x : List Q) (us : List (List Q))
    (hx : x.length = n) (hOrth : pairwiseOrtho us)
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n)) :
    Q.eqv (normSqQ x) (Q.add (besselSum x us) (normSqQ (orthoProjRes x us))) := by
  induction us generalizing x with
  | nil => exact q_eqv_symm (q_zero_add (normSqQ x))
  | cons u us ih =>
    have hStep := bessel_single_step hx (hLen u (List.Mem.head us)) (hNZ u (List.Mem.head us))
    rcases hStep with ⟨hx'Len, _, hPyth, hPres⟩
    have ihx' := ih (vecSub x (vecScale (Q.div (dotQ x u) (normSqQ u)) u)) hx'Len hOrth.2
      (fun v hv => hLen v (List.Mem.tail u hv)) (fun v hv => hNZ v (List.Mem.tail u hv))
    have hBess : Q.eqv (besselSum (vecSub x (vecScale (Q.div (dotQ x u) (normSqQ u)) u)) us) (besselSum x us) :=
      besselSum_congr_list _ x us (fun v hv => hPres v (hOrth.1 v hv))
    have hSum := q_eqv_trans ihx' (q_add_congr hBess (q_eqv_refl _))
    exact q_eqv_trans hPyth (q_eqv_trans (q_add_congr (q_eqv_refl _) hSum)
      (q_eqv_symm (q_add_assoc _ (besselSum x us) _)))

private theorem bessel_inequality (n : Nat) (x : List Q) (us : List (List Q))
    (hx : x.length = n) (hOrth : pairwiseOrtho us)
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n)) :
    Q.le (besselSum x us) (normSqQ x) := by
  have hPy := bessel_pythagorean n x us hx hOrth hLen hNZ
  have hRes := normSqQ_nonneg (orthoProjRes x us)
  exact (q_le_congr (q_eqv_refl (besselSum x us)) (q_eqv_symm hPy)).mp (q_add_le_add_right hRes)

private theorem besselSum_orthonormal_eqv (x : List Q) (us : List (List Q))
    (hUnit : ∀ u ∈ us, Q.eqv (normSqQ u) Q.one) :
    Q.eqv (besselSum x us) (sumSqDots x us) := by
  induction us with
  | nil => exact q_eqv_refl Q.zero
  | cons u us ih =>
    have hu1 : Q.eqv (normSqQ u) Q.one := hUnit u (List.Mem.head us)
    have hNz : ¬ Q.eqv (normSqQ u) Q.zero := fun h0 => by
      have h10 := q_eqv_trans (q_eqv_symm hu1) h0
      cases h10
    have hInv1 : Q.eqv (Q.inv (normSqQ u)) Q.one :=
      q_eqv_trans (q_eqv_symm (q_one_mul _)) (q_eqv_trans (q_mul_congr (q_eqv_symm hu1) (q_eqv_refl _)) (q_mul_inv_cancel hNz))
    have hTerm : Q.eqv (Q.div (Q.sq (dotQ x u)) (normSqQ u)) (Q.sq (dotQ x u)) :=
      q_eqv_trans (q_mul_congr (q_eqv_refl _) hInv1) (q_mul_one _)
    exact q_add_congr hTerm (ih (fun v hv => hUnit v (List.Mem.tail u hv)))

private def frobBesselSum (E : List (List Q)) : List (List Q) → Q
  | [] => Q.zero
  | u :: us => Q.add (Q.div (normSqQ (matVec E u)) (normSqQ u)) (frobBesselSum E us)

private theorem besselSum_foldr_eq (E : List (List Q)) (us : List (List Q)) :
    Q.eqv (frobBesselSum E us) (E.foldr (fun row acc => Q.add (besselSum row us) acc) Q.zero) := by
  have hDivSum : ∀ (rows : List (List Q)) (u : List Q),
      Q.eqv (Q.div (normSqQ (matVec rows u)) (normSqQ u))
            (rows.foldr (fun r acc => Q.add (Q.div (Q.sq (dotQ r u)) (normSqQ u)) acc) Q.zero) := by
    intro rows u
    induction rows with
    | nil =>
      have h0 : Q.div (normSqQ (matVec [] u)) (normSqQ u) = Q.mul Q.zero (Q.inv (normSqQ u)) := rfl
      rw [h0]
      exact q_zero_mul (Q.inv (normSqQ u))
    | cons r rs ihr =>
      change Q.eqv (Q.div (Q.add (Q.sq (dotQ r u)) (normSqQ (matVec rs u))) (normSqQ u))
                   (Q.add (Q.div (Q.sq (dotQ r u)) (normSqQ u))
                          (rs.foldr (fun row acc => Q.add (Q.div (Q.sq (dotQ row u)) (normSqQ u)) acc) Q.zero))
      unfold Q.div
      exact q_eqv_trans (q_add_mul (Q.sq (dotQ r u)) (normSqQ (matVec rs u)) (Q.inv (normSqQ u)))
        (q_add_congr (q_eqv_refl _) ihr)
  have hPair : ∀ (rows : List (List Q)) (f g : List Q → Q),
      Q.eqv (Q.add (rows.foldr (fun r acc => Q.add (f r) acc) Q.zero)
                   (rows.foldr (fun r acc => Q.add (g r) acc) Q.zero))
            (rows.foldr (fun r acc => Q.add (Q.add (f r) (g r)) acc) Q.zero) := by
    intro rows f g
    induction rows with
    | nil => exact q_zero_add Q.zero
    | cons r rs ihr =>
      exact q_eqv_trans (q_add_4 (f r) _ (g r) _) (q_add_congr (q_eqv_refl _) ihr)
  induction us with
  | nil =>
    have h0 : Q.eqv (E.foldr (fun row acc => Q.add (besselSum row []) acc) Q.zero) Q.zero := by
      induction E with
      | nil => exact q_eqv_refl Q.zero
      | cons r rs ihr => exact q_eqv_trans (q_add_congr (q_eqv_refl Q.zero) ihr) (q_zero_add Q.zero)
    exact q_eqv_symm h0
  | cons u us ih =>
    have h1 := hDivSum E u
    have h2 := q_add_congr h1 ih
    exact q_eqv_trans h2 (hPair E (fun r => Q.div (Q.sq (dotQ r u)) (normSqQ u)) (fun r => besselSum r us))

private theorem frobNormSq_bessel_lower (m n : Nat) (E : List (List Q)) (us : List (List Q))
    (hE : isRectMat m n E) (hOrth : pairwiseOrtho us)
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n)) :
    Q.le (frobBesselSum E us) (frobNormSq E) := by
  have hRows : ∀ rows : List (List Q), (∀ r ∈ rows, r.length = n) →
      Q.le (rows.foldr (fun row acc => Q.add (besselSum row us) acc) Q.zero) (frobNormSq rows) := by
    intro rows hrows
    induction rows with
    | nil => exact q_le_refl Q.zero
    | cons r rs ih =>
      have hB := bessel_inequality n r us (hrows r (List.Mem.head rs)) hOrth hLen hNZ
      exact q_add_le_add hB (ih (fun row hm => hrows row (List.Mem.tail r hm)))
  have hFold := besselSum_foldr_eq E us
  exact (q_le_congr (q_eqv_symm hFold) (q_eqv_refl (frobNormSq E))).mp (hRows E hE.2)

-- Theorem 11: Universal Orthogonal Frobenius Invariance (O(m) x O(k) -> ||UEV^T||_F^2 = ||E||_F^2) and Bessel Inequality
theorem dca_orthogonal_frobenius_invariance_and_bessel_universal :
    (∀ (m k : Nat) (U E V : List (List Q)),
      isOrthogonalMat m U → isRectMat m k E → isOrthogonalMat k V →
      Q.eqv (frobNormSq (matMul k U E)) (frobNormSq E) ∧
      Q.eqv (frobNormSq (matMulRightT E V)) (frobNormSq E) ∧
      Q.eqv (frobNormSq (matMulRightT (matMul k U E) V)) (frobNormSq E)) ∧
    (∀ (n : Nat) (U : List (List Q)) (x y : List Q),
      isOrthogonalMat n U → x.length = n → y.length = n →
      Q.eqv (dotQ (matVec U x) (matVec U y)) (dotQ x y)) ∧
    (∀ (n : Nat) (x : List Q) (us : List (List Q)),
      x.length = n → pairwiseOrtho us → (∀ u ∈ us, u.length = n ∧ ¬ vecEqv u (vecZero n)) →
      Q.eqv (normSqQ x) (Q.add (besselSum x us) (normSqQ (orthoProjRes x us))) ∧
      Q.le (besselSum x us) (normSqQ x)) ∧
    (∀ (m n : Nat) (E : List (List Q)) (us : List (List Q)),
      isRectMat m n E → pairwiseOrtho us → (∀ u ∈ us, u.length = n ∧ ¬ vecEqv u (vecZero n)) →
      Q.le (frobBesselSum E us) (frobNormSq E)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m k U E V hU hE hV
    have hLeft := frobNormSq_left_orth m k U E hU hE
    have hRight := frobNormSq_right_orth m k E V hE hV
    have hBoth := q_eqv_trans (frobNormSq_right_orth m k (matMul k U E) V (matMul_isRectMat m m k U E hU.1 hE) hV) hLeft
    exact ⟨hLeft, hRight, hBoth⟩
  · intro n U x y hU hx hy
    exact orthogonal_dotQ_preserve n U hU x y hx hy
  · intro n x us hx hOrth hU
    exact ⟨bessel_pythagorean n x us hx hOrth (fun u hu => (hU u hu).1) (fun u hu => (hU u hu).2),
           bessel_inequality n x us hx hOrth (fun u hu => (hU u hu).1) (fun u hu => (hU u hu).2)⟩
  · intro m n E us hE hOrth hU
    exact frobNormSq_bessel_lower m n E us hE hOrth (fun u hu => (hU u hu).1) (fun u hu => (hU u hu).2)

-- Section 6.2: Constructive Rational Orthogonal Nullspace & Universal Diagonal Eckart-Young
private def killWithPivot (w p : List Q) : List (List Q) → List (List Q)
  | [] => []
  | u :: rest =>
    match Q.beq (dotQ w u) Q.zero with
    | true => u :: killWithPivot w p rest
    | false =>
      vecSub (vecScale (dotQ w p) u) (vecScale (dotQ w u) p) ::
      killWithPivot w (vecAdd (vecScale (Q.mul (dotQ w u) (normSqQ p)) u) (vecScale (Q.mul (dotQ w p) (normSqQ u)) p)) rest

private def killConstraint (w : List Q) : List (List Q) → List (List Q)
  | [] => []
  | u :: rest =>
    match Q.beq (dotQ w u) Q.zero with
    | true => u :: killConstraint w rest
    | false => killWithPivot w u rest

private def nullspaceBasis : List (List Q) → List (List Q) → List (List Q)
  | [], us => us
  | w :: ws, us => nullspaceBasis ws (killConstraint w us)

private theorem killWithPivot_length (w p : List Q) (rest : List (List Q)) :
    (killWithPivot w p rest).length = rest.length := by
  induction rest generalizing p with
  | nil => rfl
  | cons u us ih =>
    unfold killWithPivot
    cases Q.beq (dotQ w u) Q.zero with
    | true =>
      dsimp only
      exact congrArg Nat.succ (ih p)
    | false =>
      dsimp only
      exact congrArg Nat.succ (ih _)

private theorem killConstraint_length_bound (w : List Q) (us : List (List Q)) :
    us.length ≤ (killConstraint w us).length + 1 := by
  induction us with
  | nil => exact Nat.zero_le 1
  | cons u rest ih =>
    unfold killConstraint
    cases hq : Q.beq (dotQ w u) Q.zero with
    | true => dsimp only; exact Nat.succ_le_succ ih
    | false =>
      dsimp only
      change rest.length + 1 ≤ (killWithPivot w u rest).length + 1
      rw [killWithPivot_length w u rest]
      exact Nat.le_refl _

private theorem killWithPivot_cons_true (w p u : List Q) (rest : List (List Q))
    (h : Q.beq (dotQ w u) Q.zero = true) :
    killWithPivot w p (u :: rest) = u :: killWithPivot w p rest := by
  change (match Q.beq (dotQ w u) Q.zero with
    | true => u :: killWithPivot w p rest
    | false =>
      vecSub (vecScale (dotQ w p) u) (vecScale (dotQ w u) p) ::
      killWithPivot w (vecAdd (vecScale (Q.mul (dotQ w u) (normSqQ p)) u) (vecScale (Q.mul (dotQ w p) (normSqQ u)) p)) rest) =
    u :: killWithPivot w p rest
  rw [h]

private theorem killWithPivot_cons_false (w p u : List Q) (rest : List (List Q))
    (h : Q.beq (dotQ w u) Q.zero = false) :
    killWithPivot w p (u :: rest) =
      vecSub (vecScale (dotQ w p) u) (vecScale (dotQ w u) p) ::
      killWithPivot w (vecAdd (vecScale (Q.mul (dotQ w u) (normSqQ p)) u) (vecScale (Q.mul (dotQ w p) (normSqQ u)) p)) rest := by
  change (match Q.beq (dotQ w u) Q.zero with
    | true => u :: killWithPivot w p rest
    | false =>
      vecSub (vecScale (dotQ w p) u) (vecScale (dotQ w u) p) ::
      killWithPivot w (vecAdd (vecScale (Q.mul (dotQ w u) (normSqQ p)) u) (vecScale (Q.mul (dotQ w p) (normSqQ u)) p)) rest) =
    vecSub (vecScale (dotQ w p) u) (vecScale (dotQ w u) p) ::
    killWithPivot w (vecAdd (vecScale (Q.mul (dotQ w u) (normSqQ p)) u) (vecScale (Q.mul (dotQ w p) (normSqQ u)) p)) rest
  rw [h]

private theorem killWithPivot_spec (n : Nat) (w p : List Q) (rest prev : List (List Q))
    (_hw : w.length = n) (hpLen : p.length = n)
    (hpNz : ¬ vecEqv p (vecZero n)) (hwp : ¬ Q.eqv (dotQ w p) Q.zero)
    (hprevP : ∀ w0 ∈ prev, Q.eqv (dotQ w0 p) Q.zero)
    (hOrth : pairwiseOrtho rest)
    (hLen : ∀ q ∈ rest, q.length = n) (hNZ : ∀ q ∈ rest, ¬ vecEqv q (vecZero n))
    (hPRest : ∀ q ∈ rest, Q.eqv (dotQ p q) Q.zero)
    (hPrevRest : ∀ w0 ∈ prev, ∀ q ∈ rest, Q.eqv (dotQ w0 q) Q.zero) :
    pairwiseOrtho (killWithPivot w p rest) ∧
    (∀ y ∈ killWithPivot w p rest, y.length = n ∧ ¬ vecEqv y (vecZero n)) ∧
    (∀ y ∈ killWithPivot w p rest, Q.eqv (dotQ w y) Q.zero) ∧
    (∀ w0 ∈ prev, ∀ y ∈ killWithPivot w p rest, Q.eqv (dotQ w0 y) Q.zero) ∧
    (∀ z : List Q, z.length = n → Q.eqv (dotQ z p) Q.zero → (∀ q ∈ rest, Q.eqv (dotQ z q) Q.zero) →
      ∀ y ∈ killWithPivot w p rest, Q.eqv (dotQ z y) Q.zero) := by
  induction rest generalizing p with
  | nil =>
    refine ⟨trivial, (fun _ hm => by cases hm), (fun _ hm => by cases hm),
            (fun _ _ _ hm => by cases hm), (fun _ _ _ _ _ hm => by cases hm)⟩
  | cons u us ih =>
    have huLen := hLen u (List.Mem.head us)
    have huNz := hNZ u (List.Mem.head us)
    have hpu := hPRest u (List.Mem.head us)
    have hPrevU : ∀ w0 ∈ prev, Q.eqv (dotQ w0 u) Q.zero := fun w0 hw0 => hPrevRest w0 hw0 u (List.Mem.head us)
    cases hcuB : Q.beq (dotQ w u) Q.zero with
    | true =>
      rw [killWithPivot_cons_true w p u us hcuB]
      have hwu : Q.eqv (dotQ w u) Q.zero := q_eqv_of_beq hcuB
      have hSub := ih p hpLen hpNz hwp hprevP hOrth.2
        (fun q hq => hLen q (List.Mem.tail u hq)) (fun q hq => hNZ q (List.Mem.tail u hq))
        (fun q hq => hPRest q (List.Mem.tail u hq)) (fun w0 hw0 q hq => hPrevRest w0 hw0 q (List.Mem.tail u hq))
      refine ⟨⟨hSub.2.2.2.2 u huLen (q_eqv_trans (dotQ_comm u p) hpu) hOrth.1, hSub.1⟩, ?_, ?_, ?_, ?_⟩
      · intro y hy; cases hy with | head _ => exact ⟨huLen, huNz⟩ | tail _ ht => exact hSub.2.1 y ht
      · intro y hy; cases hy with | head _ => exact hwu | tail _ ht => exact hSub.2.2.1 y ht
      · intro w0 hw0 y hy; cases hy with | head _ => exact hPrevU w0 hw0 | tail _ ht => exact hSub.2.2.2.1 w0 hw0 y ht
      · intro z hz hzp hzRest y hy
        cases hy with
        | head _ => exact hzRest u (List.Mem.head us)
        | tail _ ht => exact hSub.2.2.2.2 z hz hzp (fun q hq => hzRest q (List.Mem.tail u hq)) y ht
    | false =>
      rw [killWithPivot_cons_false w p u us hcuB]
      have hcuNz : ¬ Q.eqv (dotQ w u) Q.zero := q_neqv_of_beq_false hcuB
      let cp := dotQ w p
      let cu := dotQ w u
      let sp := normSqQ p
      let su := normSqQ u
      let v := vecSub (vecScale cp u) (vecScale cu p)
      let p' := vecAdd (vecScale (Q.mul cu sp) u) (vecScale (Q.mul cp su) p)
      have hvLen : v.length = n := by rw [vecSub_length (vecScale cp u) (vecScale cu p) (by rw [vecScale_length, vecScale_length, huLen, hpLen]), vecScale_length, huLen]
      have hp'Len : p'.length = n := by rw [vecAdd_length (vecScale _ u) (vecScale _ p) (by rw [vecScale_length, vecScale_length, huLen, hpLen]), vecScale_length, huLen]
      have hScaleZero : ∀ (a b : Q) (z : List Q), Q.eqv (dotQ z u) Q.zero → Q.eqv (dotQ z p) Q.zero →
          Q.eqv (dotQ z (vecSub (vecScale a u) (vecScale b p))) Q.zero ∧
          Q.eqv (dotQ z (vecAdd (vecScale a u) (vecScale b p))) Q.zero := by
        intro a b z hzu hzp
        have hlenS : (vecScale a u).length = (vecScale b p).length := by rw [vecScale_length, vecScale_length, huLen, hpLen]
        have h1 := dotQ_sub_right z (vecScale a u) (vecScale b p) hlenS
        have h2 := dotQ_add_right z (vecScale a u) (vecScale b p) hlenS
        have ha0 : Q.eqv (dotQ z (vecScale a u)) Q.zero :=
          q_eqv_trans (dotQ_scale_right a z u) (q_eqv_trans (q_mul_congr (q_eqv_refl a) hzu) (q_mul_zero a))
        have hb0 : Q.eqv (dotQ z (vecScale b p)) Q.zero :=
          q_eqv_trans (dotQ_scale_right b z p) (q_eqv_trans (q_mul_congr (q_eqv_refl b) hzp) (q_mul_zero b))
        exact ⟨q_eqv_trans h1 (q_eqv_trans (q_sub_congr ha0 hb0) (q_sub_zero Q.zero)),
               q_eqv_trans h2 (q_eqv_trans (q_add_congr ha0 hb0) (q_zero_add Q.zero))⟩
      have hspPos : Q.lt Q.zero sp := normSqQ_pos_of_nonZero (by rw [hpLen]; exact hpNz)
      have hsuPos : Q.lt Q.zero su := normSqQ_pos_of_nonZero (by rw [huLen]; exact huNz)
      have hcpSqPos : Q.lt Q.zero (Q.mul cp cp) := q_sq_pos_of_ne_zero hwp
      have hcuSqPos : Q.lt Q.zero (Q.mul cu cu) := q_sq_pos_of_ne_zero hcuNz
      have hSumPos : Q.lt Q.zero (Q.add (Q.mul (Q.mul cu cu) sp) (Q.mul (Q.mul cp cp) su)) :=
        q_add_pos_nonneg (q_mul_pos hcuSqPos hspPos) (q_le_of_lt (q_mul_pos hcpSqPos hsuPos))
      have hvNorm : Q.eqv (normSqQ v) (Q.add (Q.mul (Q.mul cp cp) su) (Q.mul (Q.mul cu cu) sp)) := by
        have hv1 := dotQ_sub_left (vecScale cp u) (vecScale cu p) v (by rw [vecScale_length, vecScale_length, huLen, hpLen])
        have hvU : Q.eqv (dotQ (vecScale cp u) v) (Q.mul (Q.mul cp cp) su) := by
          have ha := dotQ_sub_right (vecScale cp u) (vecScale cp u) (vecScale cu p) (by rw [vecScale_length, vecScale_length, huLen, hpLen])
          have hb : Q.eqv (dotQ (vecScale cp u) (vecScale cp u)) (Q.mul (Q.mul cp cp) su) :=
            q_eqv_trans (dotQ_scale_left cp u (vecScale cp u))
              (q_eqv_trans (q_mul_congr (q_eqv_refl cp) (dotQ_scale_right cp u u))
                (q_eqv_symm (q_mul_assoc cp cp su)))
          have hc : Q.eqv (dotQ (vecScale cp u) (vecScale cu p)) Q.zero :=
            q_eqv_trans (dotQ_scale_left cp u (vecScale cu p))
              (q_eqv_trans (q_mul_congr (q_eqv_refl cp) (dotQ_scale_right cu u p))
                (q_eqv_trans (q_mul_congr (q_eqv_refl cp) (q_eqv_trans (q_mul_congr (q_eqv_refl cu) (q_eqv_trans (dotQ_comm u p) hpu)) (q_mul_zero cu))) (q_mul_zero cp)))
          exact q_eqv_trans ha (q_eqv_trans (q_sub_congr hb hc) (q_sub_zero _))
        have hvP : Q.eqv (dotQ (vecScale cu p) v) (Q.neg (Q.mul (Q.mul cu cu) sp)) := by
          have ha := dotQ_sub_right (vecScale cu p) (vecScale cp u) (vecScale cu p) (by rw [vecScale_length, vecScale_length, huLen, hpLen])
          have hb : Q.eqv (dotQ (vecScale cu p) (vecScale cp u)) Q.zero :=
            q_eqv_trans (dotQ_scale_left cu p (vecScale cp u))
              (q_eqv_trans (q_mul_congr (q_eqv_refl cu) (dotQ_scale_right cp p u))
                (q_eqv_trans (q_mul_congr (q_eqv_refl cu) (q_eqv_trans (q_mul_congr (q_eqv_refl cp) hpu) (q_mul_zero cp))) (q_mul_zero cu)))
          have hc : Q.eqv (dotQ (vecScale cu p) (vecScale cu p)) (Q.mul (Q.mul cu cu) sp) :=
            q_eqv_trans (dotQ_scale_left cu p (vecScale cu p))
              (q_eqv_trans (q_mul_congr (q_eqv_refl cu) (dotQ_scale_right cu p p))
                (q_eqv_symm (q_mul_assoc cu cu sp)))
          exact q_eqv_trans ha (q_eqv_trans (q_sub_congr hb hc) (q_zero_add (Q.neg _)))
        exact q_eqv_trans hv1 (q_eqv_trans (q_sub_congr hvU hvP) (q_add_congr (q_eqv_refl _) (q_neg_neg _)))
      have hvNz : ¬ vecEqv v (vecZero n) := fun hz => by
        have hNorm0 := dotQ_congr hz hz
        have hZ0 := q_eqv_trans hNorm0 (dotQ_zero_left (vecZero n) n)
        have hPos := (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_trans (q_add_comm _ _) (q_eqv_symm hvNorm))).mp hSumPos
        exact q_ne_zero_of_pos hPos hZ0
      have hwv : Q.eqv (dotQ w v) Q.zero := by
        have h1 := dotQ_sub_right w (vecScale cp u) (vecScale cu p) (by rw [vecScale_length, vecScale_length, huLen, hpLen])
        have ha : Q.eqv (dotQ w (vecScale cp u)) (Q.mul cp cu) := dotQ_scale_right cp w u
        have hb : Q.eqv (dotQ w (vecScale cu p)) (Q.mul cp cu) :=
          q_eqv_trans (dotQ_scale_right cu w p) (q_mul_comm cu cp)
        exact q_eqv_trans h1 (q_eqv_trans (q_sub_congr ha hb) (q_sub_self (Q.mul cp cu)))
      have hwp'Id : Q.eqv (dotQ w p') (Q.add (Q.mul (Q.mul cu cu) sp) (Q.mul (Q.mul cp cp) su)) := by
        have h1 := dotQ_add_right w (vecScale (Q.mul cu sp) u) (vecScale (Q.mul cp su) p) (by rw [vecScale_length, vecScale_length, huLen, hpLen])
        have ha : Q.eqv (dotQ w (vecScale (Q.mul cu sp) u)) (Q.mul (Q.mul cu cu) sp) :=
          q_eqv_trans (dotQ_scale_right (Q.mul cu sp) w u)
            (q_eqv_trans (q_mul_right_comm cu sp cu) (q_mul_congr (q_eqv_refl _) (q_eqv_refl _)))
        have hb : Q.eqv (dotQ w (vecScale (Q.mul cp su) p)) (Q.mul (Q.mul cp cp) su) :=
          q_eqv_trans (dotQ_scale_right (Q.mul cp su) w p) (q_mul_right_comm cp su cp)
        exact q_eqv_trans h1 (q_add_congr ha hb)
      have hwp' : ¬ Q.eqv (dotQ w p') Q.zero :=
        q_ne_zero_of_pos ((q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hwp'Id)).mp hSumPos)
      have hp'Nz : ¬ vecEqv p' (vecZero n) := fun hz =>
        hwp' (q_eqv_trans (dotQ_congr (vecEqv_refl w) hz) (dotQ_zero_right w n))
      have hvp' : Q.eqv (dotQ v p') Q.zero := by
        have h1 := dotQ_add_right v (vecScale (Q.mul cu sp) u) (vecScale (Q.mul cp su) p) (by rw [vecScale_length, vecScale_length, huLen, hpLen])
        have hvu : Q.eqv (dotQ v u) (Q.mul cp su) := by
          have ha := dotQ_sub_left (vecScale cp u) (vecScale cu p) u (by rw [vecScale_length, vecScale_length, huLen, hpLen])
          have hb := dotQ_scale_left cp u u
          have hc : Q.eqv (dotQ (vecScale cu p) u) Q.zero :=
            q_eqv_trans (dotQ_scale_left cu p u) (q_eqv_trans (q_mul_congr (q_eqv_refl cu) hpu) (q_mul_zero cu))
          exact q_eqv_trans ha (q_eqv_trans (q_sub_congr hb hc) (q_sub_zero _))
        have hvp : Q.eqv (dotQ v p) (Q.neg (Q.mul cu sp)) := by
          have ha := dotQ_sub_left (vecScale cp u) (vecScale cu p) p (by rw [vecScale_length, vecScale_length, huLen, hpLen])
          have hb : Q.eqv (dotQ (vecScale cp u) p) Q.zero :=
            q_eqv_trans (dotQ_scale_left cp u p) (q_eqv_trans (q_mul_congr (q_eqv_refl cp) (q_eqv_trans (dotQ_comm u p) hpu)) (q_mul_zero cp))
          have hc := dotQ_scale_left cu p p
          exact q_eqv_trans ha (q_eqv_trans (q_sub_congr hb hc) (q_zero_add (Q.neg _)))
        have ha : Q.eqv (dotQ v (vecScale (Q.mul cu sp) u)) (Q.mul (Q.mul cu sp) (Q.mul cp su)) :=
          q_eqv_trans (dotQ_scale_right (Q.mul cu sp) v u) (q_mul_congr (q_eqv_refl _) hvu)
        have hb : Q.eqv (dotQ v (vecScale (Q.mul cp su) p)) (Q.neg (Q.mul (Q.mul cp su) (Q.mul cu sp))) :=
          q_eqv_trans (dotQ_scale_right (Q.mul cp su) v p) (q_eqv_trans (q_mul_congr (q_eqv_refl _) hvp) (q_mul_neg _ _))
        exact q_eqv_trans h1 (q_eqv_trans (q_add_congr ha (q_eqv_trans hb (q_neg_congr (q_mul_comm (Q.mul cp su) (Q.mul cu sp))))) (q_add_right_neg _))
      have hPrevP' : ∀ w0 ∈ prev, Q.eqv (dotQ w0 p') Q.zero := fun w0 hw0 => by
        have hzu := hPrevU w0 hw0
        have hzp := hprevP w0 hw0
        have hlenS : (vecScale (Q.mul cu sp) u).length = (vecScale (Q.mul cp su) p).length := by rw [vecScale_length, vecScale_length, huLen, hpLen]
        exact q_eqv_trans (dotQ_add_right w0 _ _ hlenS)
          (q_eqv_trans (q_add_congr (q_eqv_trans (dotQ_scale_right _ w0 u) (q_eqv_trans (q_mul_congr (q_eqv_refl _) hzu) (q_mul_zero _)))
                                    (q_eqv_trans (dotQ_scale_right _ w0 p) (q_eqv_trans (q_mul_congr (q_eqv_refl _) hzp) (q_mul_zero _))))
            (q_zero_add Q.zero))
      have hP'Rest : ∀ q ∈ us, Q.eqv (dotQ p' q) Q.zero := fun q hq => by
        have hlenS : (vecScale (Q.mul cu sp) u).length = (vecScale (Q.mul cp su) p).length := by rw [vecScale_length, vecScale_length, huLen, hpLen]
        exact q_eqv_trans (dotQ_add_left _ _ q hlenS)
          (q_eqv_trans (q_add_congr (q_eqv_trans (dotQ_scale_left _ u q) (q_eqv_trans (q_mul_congr (q_eqv_refl _) (hOrth.1 q hq)) (q_mul_zero _)))
                                    (q_eqv_trans (dotQ_scale_left _ p q) (q_eqv_trans (q_mul_congr (q_eqv_refl _) (hPRest q (List.Mem.tail u hq))) (q_mul_zero _))))
            (q_zero_add Q.zero))
      have hvRest : ∀ q ∈ us, Q.eqv (dotQ v q) Q.zero := fun q hq => by
        have hlenS : (vecScale cp u).length = (vecScale cu p).length := by rw [vecScale_length, vecScale_length, huLen, hpLen]
        exact q_eqv_trans (dotQ_sub_left _ _ q hlenS)
          (q_eqv_trans (q_sub_congr (q_eqv_trans (dotQ_scale_left cp u q) (q_eqv_trans (q_mul_congr (q_eqv_refl cp) (hOrth.1 q hq)) (q_mul_zero cp)))
                                    (q_eqv_trans (dotQ_scale_left cu p q) (q_eqv_trans (q_mul_congr (q_eqv_refl cu) (hPRest q (List.Mem.tail u hq))) (q_mul_zero cu))))
            (q_sub_zero Q.zero))
      have hSub := ih p' hp'Len hp'Nz hwp' hPrevP' hOrth.2
        (fun q hq => hLen q (List.Mem.tail u hq)) (fun q hq => hNZ q (List.Mem.tail u hq))
        hP'Rest (fun w0 hw0 q hq => hPrevRest w0 hw0 q (List.Mem.tail u hq))
      have hvOrthTail := hSub.2.2.2.2 v hvLen hvp' hvRest
      refine ⟨⟨hvOrthTail, hSub.1⟩, ?_, ?_, ?_, ?_⟩
      · intro y hy; cases hy with | head _ => exact ⟨hvLen, hvNz⟩ | tail _ ht => exact hSub.2.1 y ht
      · intro y hy; cases hy with | head _ => exact hwv | tail _ ht => exact hSub.2.2.1 y ht
      · intro w0 hw0 y hy
        cases hy with
        | head _ => exact (hScaleZero cp cu w0 (hPrevU w0 hw0) (hprevP w0 hw0)).1
        | tail _ ht => exact hSub.2.2.2.1 w0 hw0 y ht
      · intro z hz hzp hzRest y hy
        cases hy with
        | head _ => exact (hScaleZero cp cu z (hzRest u (List.Mem.head us)) hzp).1
        | tail _ ht =>
          have hzp' : Q.eqv (dotQ z p') Q.zero :=
            (hScaleZero (Q.mul cu sp) (Q.mul cp su) z (hzRest u (List.Mem.head us)) hzp).2
          exact hSub.2.2.2.2 z hz hzp' (fun q hq => hzRest q (List.Mem.tail u hq)) y ht

private theorem killConstraint_cons_true (w u : List Q) (rest : List (List Q))
    (h : Q.beq (dotQ w u) Q.zero = true) :
    killConstraint w (u :: rest) = u :: killConstraint w rest := by
  change (match Q.beq (dotQ w u) Q.zero with | true => u :: killConstraint w rest | false => killWithPivot w u rest) =
    u :: killConstraint w rest
  rw [h]

private theorem killConstraint_cons_false (w u : List Q) (rest : List (List Q))
    (h : Q.beq (dotQ w u) Q.zero = false) :
    killConstraint w (u :: rest) = killWithPivot w u rest := by
  change (match Q.beq (dotQ w u) Q.zero with | true => u :: killConstraint w rest | false => killWithPivot w u rest) =
    killWithPivot w u rest
  rw [h]

private theorem killConstraint_spec (n : Nat) (w : List Q) (us prev : List (List Q))
    (hw : w.length = n) (hOrth : pairwiseOrtho us)
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n))
    (hPrev : ∀ w0 ∈ prev, ∀ u ∈ us, Q.eqv (dotQ w0 u) Q.zero) :
    us.length ≤ (killConstraint w us).length + 1 ∧
    pairwiseOrtho (killConstraint w us) ∧
    (∀ y ∈ killConstraint w us, y.length = n ∧ ¬ vecEqv y (vecZero n)) ∧
    (∀ y ∈ killConstraint w us, Q.eqv (dotQ w y) Q.zero) ∧
    (∀ w0 ∈ prev, ∀ y ∈ killConstraint w us, Q.eqv (dotQ w0 y) Q.zero) ∧
    (∀ z : List Q, z.length = n → (∀ u ∈ us, Q.eqv (dotQ z u) Q.zero) →
      ∀ y ∈ killConstraint w us, Q.eqv (dotQ z y) Q.zero) := by
  induction us with
  | nil =>
    refine ⟨Nat.zero_le 1, trivial, (fun _ hm => by cases hm), (fun _ hm => by cases hm),
            (fun _ _ _ hm => by cases hm), (fun _ _ _ _ hm => by cases hm)⟩
  | cons u rest ih =>
    have huLen := hLen u (List.Mem.head rest)
    have huNz := hNZ u (List.Mem.head rest)
    have hPrevU : ∀ w0 ∈ prev, Q.eqv (dotQ w0 u) Q.zero := fun w0 hw0 => hPrev w0 hw0 u (List.Mem.head rest)
    cases hwuB : Q.beq (dotQ w u) Q.zero with
    | true =>
      rw [killConstraint_cons_true w u rest hwuB]
      have hwu := q_eqv_of_beq hwuB
      have hSub := ih hOrth.2 (fun q hq => hLen q (List.Mem.tail u hq)) (fun q hq => hNZ q (List.Mem.tail u hq))
        (fun w0 hw0 q hq => hPrev w0 hw0 q (List.Mem.tail u hq))
      refine ⟨Nat.succ_le_succ hSub.1,
              ⟨hSub.2.2.2.2.2 u huLen hOrth.1, hSub.2.1⟩, ?_, ?_, ?_, ?_⟩
      · intro y hy; cases hy with | head _ => exact ⟨huLen, huNz⟩ | tail _ ht => exact hSub.2.2.1 y ht
      · intro y hy; cases hy with | head _ => exact hwu | tail _ ht => exact hSub.2.2.2.1 y ht
      · intro w0 hw0 y hy; cases hy with | head _ => exact hPrevU w0 hw0 | tail _ ht => exact hSub.2.2.2.2.1 w0 hw0 y ht
      · intro z hz hzRest y hy
        cases hy with
        | head _ => exact hzRest u (List.Mem.head rest)
        | tail _ ht => exact hSub.2.2.2.2.2 z hz (fun q hq => hzRest q (List.Mem.tail u hq)) y ht
    | false =>
      rw [killConstraint_cons_false w u rest hwuB]
      have hwuNz := q_neqv_of_beq_false hwuB
      have hPivot := killWithPivot_spec n w u rest prev hw huLen huNz hwuNz hPrevU hOrth.2
        (fun q hq => hLen q (List.Mem.tail u hq)) (fun q hq => hNZ q (List.Mem.tail u hq))
        hOrth.1 (fun w0 hw0 q hq => hPrev w0 hw0 q (List.Mem.tail u hq))
      have hLenEq : (u :: rest).length ≤ (killWithPivot w u rest).length + 1 := by
        rw [killWithPivot_length w u rest]
        exact Nat.le_refl _
      refine ⟨hLenEq, hPivot.1, hPivot.2.1, hPivot.2.2.1, hPivot.2.2.2.1, ?_⟩
      intro z hz hzAll y hy
      exact hPivot.2.2.2.2 z hz (hzAll u (List.Mem.head rest)) (fun q hq => hzAll q (List.Mem.tail u hq)) y hy

private theorem nullspaceBasis_spec (n : Nat) (ws us prev : List (List Q))
    (hWs : ∀ w ∈ ws, w.length = n) (hOrth : pairwiseOrtho us)
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n))
    (hPrev : ∀ w0 ∈ prev, ∀ u ∈ us, Q.eqv (dotQ w0 u) Q.zero) :
    us.length ≤ (nullspaceBasis ws us).length + ws.length ∧
    pairwiseOrtho (nullspaceBasis ws us) ∧
    (∀ y ∈ nullspaceBasis ws us, y.length = n ∧ ¬ vecEqv y (vecZero n)) ∧
    (∀ w ∈ ws, ∀ y ∈ nullspaceBasis ws us, Q.eqv (dotQ w y) Q.zero) ∧
    (∀ w0 ∈ prev, ∀ y ∈ nullspaceBasis ws us, Q.eqv (dotQ w0 y) Q.zero) := by
  induction ws generalizing us prev with
  | nil =>
    refine ⟨Nat.le_refl _, hOrth, (fun y hy => ⟨hLen y hy, hNZ y hy⟩),
            (fun _ hm => by cases hm), hPrev⟩
  | cons w ws ih =>
    have hwLen := hWs w (List.Mem.head ws)
    have hK := killConstraint_spec n w us prev hwLen hOrth hLen hNZ hPrev
    have hPrev' : ∀ w0 ∈ (w :: prev), ∀ u ∈ killConstraint w us, Q.eqv (dotQ w0 u) Q.zero := by
      intro w0 hw0 u hu
      cases hw0 with
      | head _ => exact hK.2.2.2.1 u hu
      | tail _ ht => exact hK.2.2.2.2.1 w0 ht u hu
    have hSub := ih (killConstraint w us) (w :: prev) (fun v hv => hWs v (List.Mem.tail w hv))
      hK.2.1 (fun u hu => (hK.2.2.1 u hu).1) (fun u hu => (hK.2.2.1 u hu).2) hPrev'
    have hDim : us.length ≤ (nullspaceBasis ws (killConstraint w us)).length + (w :: ws).length := by
      have h1 := Nat.le_trans hK.1 (Nat.succ_le_succ hSub.1)
      change us.length ≤ (nullspaceBasis ws (killConstraint w us)).length + (ws.length + 1)
      rw [← Nat.add_assoc]
      exact h1
    refine ⟨hDim, hSub.2.1, hSub.2.2.1, ?_, ?_⟩
    · intro v hv y hy
      cases hv with
      | head _ => exact hSub.2.2.2.2 w (List.Mem.head prev) y hy
      | tail _ ht => exact hSub.2.2.2.1 v ht y hy
    · intro w0 hw0 y hy
      exact hSub.2.2.2.2 w0 (List.Mem.tail w hw0) y hy

private def sumQ : List Q → Q := List.foldr Q.add Q.zero

private def sumSqVec (d : List Q) : Q := sumQ (d.map Q.sq)

private def tailSumSq (r : Nat) (d : List Q) : Q := sumSqVec (listDrop r d)

private def isSortedDescNonneg : List Q → Prop
  | [] => True
  | [a] => Q.le Q.zero a
  | a :: b :: xs => Q.le b a ∧ isSortedDescNonneg (b :: xs)

private theorem sortedDescNonneg_bounds (a : Q) (xs : List Q)
    (h : isSortedDescNonneg (a :: xs)) :
    Q.le Q.zero a ∧ ∀ x ∈ xs, Q.le Q.zero x ∧ Q.le x a := by
  induction xs generalizing a with
  | nil => exact ⟨h, fun _ hm => by cases hm⟩
  | cons b ys ih =>
    rcases h with ⟨hba, hSub⟩
    have ihb := ih b hSub
    refine ⟨q_le_trans ihb.1 hba, ?_⟩
    intro x hx
    cases hx with
    | head _ => exact ⟨ihb.1, hba⟩
    | tail _ ht =>
      have hxb := ihb.2 x ht
      exact ⟨hxb.1, q_le_trans hxb.2 hba⟩

private def listTake : Nat → List Q → List Q
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: xs => a :: listTake k xs

private theorem listTake_length (k : Nat) (l : List Q) (h : k ≤ l.length) :
    (listTake k l).length = k := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => exact False.elim (Nat.not_lt_zero j h)
    | cons _ xs =>
      change (listTake j xs).length + 1 = j + 1
      rw [ih xs (Nat.le_of_succ_le_succ h)]

private theorem listTake_append_listDrop (k : Nat) (l : List Q) :
    listTake k l ++ listDrop k l = l := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons a xs => change a :: (listTake j xs ++ listDrop j xs) = a :: xs; rw [ih xs]

private theorem sortedDesc_pivot_bounds (r : Nat) (d : List Q) (hs : isSortedDescNonneg d) (hr : r ≤ d.length) :
    ∃ tau : Q, Q.le Q.zero tau ∧ (∀ x ∈ listTake r d, Q.le tau x) ∧ (∀ x ∈ listDrop r d, Q.le Q.zero x ∧ Q.le x tau) := by
  induction r generalizing d with
  | zero =>
    cases d with
    | nil => exact ⟨Q.zero, q_le_refl Q.zero, (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    | cons a ds =>
      have hb := sortedDescNonneg_bounds a ds hs
      refine ⟨a, hb.1, (fun _ hm => by cases hm), ?_⟩
      intro x hx
      cases hx with
      | head _ => exact ⟨hb.1, q_le_refl a⟩
      | tail _ ht => exact hb.2 x ht
  | succ k ih =>
    cases d with
    | nil => exact False.elim (Nat.not_lt_zero k hr)
    | cons a ds =>
      cases k with
      | zero =>
        have hb := sortedDescNonneg_bounds a ds hs
        refine ⟨a, hb.1, ?_, hb.2⟩
        intro x hx
        cases hx with | head _ => exact q_le_refl a | tail _ ht => cases ht
      | succ j =>
        have hSubSorted : isSortedDescNonneg ds := by
          cases ds with
          | nil => exact False.elim (Nat.not_lt_zero j (Nat.le_of_succ_le_succ hr))
          | cons b ys => exact hs.2
        rcases ih ds hSubSorted (Nat.le_of_succ_le_succ hr) with ⟨tau, htnn, hPref, hSuff⟩
        have haGeTau : Q.le tau a := by
          cases hds : ds with
          | nil => rw [hds] at hr; exact False.elim (Nat.not_lt_zero j (Nat.le_of_succ_le_succ hr))
          | cons b ys =>
            have hInTake : b ∈ listTake (j + 1) ds := by rw [hds]; exact List.Mem.head _
            have htb := hPref b hInTake
            have hba : Q.le b a := by rw [hds] at hs; exact hs.1
            exact q_le_trans htb hba
        refine ⟨tau, htnn, ?_, hSuff⟩
        intro x hx
        cases hx with
        | head _ => exact haGeTau
        | tail _ ht => exact hPref x ht

private theorem q_sq_le_sq {a b : Q} (ha : Q.le Q.zero a) (hab : Q.le a b) :
    Q.le (Q.sq a) (Q.sq b) := by
  have hb : Q.le Q.zero b := q_le_trans ha hab
  exact q_le_trans (q_mul_le_mul_of_nonneg_right hab ha) (q_mul_le_mul_of_nonneg_left hb hab)

private theorem sumQ_append (l1 l2 : List Q) : Q.eqv (sumQ (l1 ++ l2)) (Q.add (sumQ l1) (sumQ l2)) := by
  induction l1 with
  | nil => exact q_eqv_symm (q_zero_add (sumQ l2))
  | cons a xs ih =>
    change Q.eqv (Q.add a (sumQ (xs ++ l2))) (Q.add (Q.add a (sumQ xs)) (sumQ l2))
    exact q_eqv_trans (q_add_congr (q_eqv_refl a) ih) (q_eqv_symm (q_add_assoc a (sumQ xs) (sumQ l2)))

private theorem dotQ_append (u1 u2 v1 v2 : List Q) (h1 : u1.length = v1.length) :
    Q.eqv (dotQ (u1 ++ u2) (v1 ++ v2)) (Q.add (dotQ u1 v1) (dotQ u2 v2)) := by
  induction u1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil => exact q_eqv_symm (q_zero_add (dotQ u2 v2))
    | cons _ _ => exact False.elim (Nat.noConfusion h1)
  | cons a us ih =>
    cases v1 with
    | nil => exact False.elim (Nat.noConfusion h1)
    | cons b vs =>
      have ihs := ih vs (Nat.succ.inj h1)
      change Q.eqv (Q.add (Q.mul a b) (dotQ (us ++ u2) (vs ++ v2)))
                   (Q.add (Q.add (Q.mul a b) (dotQ us vs)) (dotQ u2 v2))
      exact q_eqv_trans (q_add_congr (q_eqv_refl _) ihs) (q_eqv_symm (q_add_assoc _ _ _))

private theorem q_one_add_ofNat (m : Nat) : Q.eqv (Q.add Q.one (Q.ofNat m)) (Q.ofNat (m + 1)) := by
  unfold Q.eqv Q.add Q.one Q.ofNat Q.den
  change (1 * 1 + Int.ofNat m * 1) * 1 = Int.ofNat (m + 1) * 1
  rw [int_mul_one, int_mul_one, int_mul_one, int_mul_one]
  exact congrArg Int.ofNat (Nat.add_comm 1 m)

private theorem sumQ_replicate_one (k : Nat) : Q.eqv (sumQ (List.replicate k Q.one)) (Q.ofNat k) := by
  induction k with
  | zero => exact q_eqv_refl Q.zero
  | succ m ih =>
    change Q.eqv (Q.add Q.one (sumQ (List.replicate m Q.one))) (Q.ofNat (m + 1))
    exact q_eqv_trans (q_add_congr (q_eqv_refl Q.one) ih) (q_one_add_ofNat m)

private theorem list_map_append_eq {α β : Type} (f : α → β) (l1 l2 : List α) :
    (l1 ++ l2).map f = l1.map f ++ l2.map f := by
  induction l1 with
  | nil => rfl
  | cons a xs ih => change f a :: (xs ++ l2).map f = f a :: (xs.map f ++ l2.map f); rw [ih]

private theorem tailSumSq_le_weighted (r : Nat) (d w : List Q)
    (hdw : d.length = w.length) (hr : r ≤ d.length)
    (hs : isSortedDescNonneg d)
    (hwB : ∀ y ∈ w, Q.le Q.zero y ∧ Q.le y Q.one)
    (hwSum : Q.le (Q.ofNat (d.length - r)) (sumQ w)) :
    Q.le (tailSumSq r d) (dotQ (d.map Q.sq) w) := by
  rcases sortedDesc_pivot_bounds r d hs hr with ⟨tau, htnn, hPrefB, hSuffB⟩
  let d1 := listTake r d
  let d2 := listDrop r d
  let w1 := listTake r w
  let w2 := listDrop r w
  have hd1w1 : d1.length = w1.length := by
    rw [listTake_length r d hr, listTake_length r w (hdw ▸ hr)]
  have hw1B : ∀ y ∈ w1, Q.le Q.zero y := fun y hy => by
    have hmem : ∀ (k : Nat) (l : List Q) (z : Q), z ∈ listTake k l → z ∈ l := by
      intro k l z hz
      induction k generalizing l with
      | zero => cases hz
      | succ j ihj =>
        cases l with
        | nil => cases hz
        | cons a xs =>
          cases hz with
          | head _ => exact List.Mem.head xs
          | tail _ ht => exact List.Mem.tail a (ihj xs ht)
    exact (hwB y (hmem r w y hy)).1
  have hw2B : ∀ y ∈ w2, Q.le Q.zero y ∧ Q.le y Q.one := fun y hy => by
    have hmem : ∀ (k : Nat) (l : List Q) (z : Q), z ∈ listDrop k l → z ∈ l := by
      intro k l z hz
      induction k generalizing l with
      | zero => exact hz
      | succ j ihj =>
        cases l with
        | nil => cases hz
        | cons a xs => exact List.Mem.tail a (ihj xs hz)
    exact hwB y (hmem r w y hy)
  let t2 := Q.sq tau
  have ht2nn : Q.le Q.zero t2 := q_sq_nonneg tau
  have hPrefIneq : ∀ (xs ys : List Q), xs.length = ys.length →
      (∀ x ∈ xs, Q.le tau x) → (∀ y ∈ ys, Q.le Q.zero y) →
      Q.le (Q.mul t2 (sumQ ys)) (dotQ (xs.map Q.sq) ys) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hxy _ _
      cases ys with
      | nil => exact q_le_of_eqv (q_mul_zero t2)
      | cons _ _ => exact False.elim (Nat.noConfusion hxy)
    | cons x xs' ih =>
      intro ys hxy hxB hyB
      cases ys with
      | nil => exact False.elim (Nat.noConfusion hxy)
      | cons y ys' =>
        have hSub := ih ys' (Nat.succ.inj hxy) (fun a ha => hxB a (List.Mem.tail x ha)) (fun b hb => hyB b (List.Mem.tail y hb))
        have hSq : Q.le t2 (Q.sq x) := q_sq_le_sq htnn (hxB x (List.Mem.head xs'))
        have hTerm := q_mul_le_mul_of_nonneg_right hSq (hyB y (List.Mem.head ys'))
        have hDist : Q.eqv (Q.mul t2 (Q.add y (sumQ ys'))) (Q.add (Q.mul t2 y) (Q.mul t2 (sumQ ys'))) :=
          q_mul_add t2 y (sumQ ys')
        exact (q_le_congr (q_eqv_symm hDist) (q_eqv_refl _)).mp (q_add_le_add hTerm hSub)
  have hSuffIneq : ∀ (xs ys : List Q), xs.length = ys.length →
      (∀ x ∈ xs, Q.le Q.zero x ∧ Q.le x tau) → (∀ y ∈ ys, Q.le Q.zero y ∧ Q.le y Q.one) →
      Q.le (Q.sub (Q.mul t2 (sumQ ys)) (Q.mul t2 (Q.ofNat xs.length)))
           (Q.sub (dotQ (xs.map Q.sq) ys) (sumSqVec xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hxy _ _
      cases ys with
      | nil => exact q_le_of_eqv (q_eqv_trans (q_sub_congr (q_mul_zero t2) (q_mul_zero t2)) (q_sub_self Q.zero))
      | cons _ _ => exact False.elim (Nat.noConfusion hxy)
    | cons x xs' ih =>
      intro ys hxy hxB hyB
      cases ys with
      | nil => exact False.elim (Nat.noConfusion hxy)
      | cons y ys' =>
        have hSub := ih ys' (Nat.succ.inj hxy) (fun a ha => hxB a (List.Mem.tail x ha)) (fun b hb => hyB b (List.Mem.tail y hb))
        have hx0 := hxB x (List.Mem.head xs')
        have hy0 := hyB y (List.Mem.head ys')
        have hDiff1 : Q.le Q.zero (Q.sub t2 (Q.sq x)) :=
          (q_le_congr (q_sub_self (Q.sq x)) (q_eqv_refl _)).mp
            (q_add_le_add (q_sq_le_sq hx0.1 hx0.2) (q_le_refl (Q.neg (Q.sq x))))
        have hDiff2 : Q.le Q.zero (Q.sub Q.one y) :=
          (q_le_congr (q_sub_self y) (q_eqv_refl _)).mp (q_add_le_add hy0.2 (q_le_refl (Q.neg y)))
        have hProd : Q.le Q.zero (Q.mul (Q.sub t2 (Q.sq x)) (Q.sub Q.one y)) :=
          q_mul_nonneg hDiff1 hDiff2
        have hExpand : Q.eqv (Q.mul (Q.sub t2 (Q.sq x)) (Q.sub Q.one y))
                             (Q.sub (Q.sub (Q.mul (Q.sq x) y) (Q.sq x)) (Q.sub (Q.mul t2 y) t2)) := by
          have h1 := q_sub_mul t2 (Q.sq x) (Q.sub Q.one y)
          have h2a := q_eqv_trans (q_mul_sub t2 Q.one y) (q_sub_congr (q_mul_one t2) (q_eqv_refl _))
          have h2b := q_eqv_trans (q_mul_sub (Q.sq x) Q.one y) (q_sub_congr (q_mul_one (Q.sq x)) (q_eqv_refl _))
          have h3 := q_eqv_trans h1 (q_sub_congr h2a h2b)
          have h4 : Q.eqv (Q.sub (Q.sub t2 (Q.mul t2 y)) (Q.sub (Q.sq x) (Q.mul (Q.sq x) y)))
                          (Q.sub (Q.sub (Q.mul (Q.sq x) y) (Q.sq x)) (Q.sub (Q.mul t2 y) t2)) := by
            unfold Q.sub
            have hn1 := q_neg_add (Q.sq x) (Q.neg (Q.mul (Q.sq x) y))
            have hn2 := q_neg_add (Q.mul t2 y) (Q.neg t2)
            exact q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans hn1 (q_add_congr (q_eqv_refl _) (q_neg_neg _))))
              (q_eqv_trans (q_add_comm _ _)
                (q_eqv_trans (q_add_congr (q_add_comm _ _) (q_add_comm _ _))
                  (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_eqv_trans hn2 (q_add_congr (q_eqv_refl _) (q_neg_neg _)))))))
          exact q_eqv_trans h3 h4
        have hTerm : Q.le (Q.sub (Q.mul t2 y) t2) (Q.sub (Q.mul (Q.sq x) y) (Q.sq x)) := by
          have hPos := (q_le_congr (q_eqv_refl Q.zero) hExpand).mp hProd
          have hAdd := q_add_le_add hPos (q_le_refl (Q.sub (Q.mul t2 y) t2))
          exact (q_le_congr (q_zero_add _) (q_sub_add_cancel _ _)).mp hAdd
        have hSum := q_add_le_add hTerm hSub
        have hLhs : Q.eqv (Q.add (Q.sub (Q.mul t2 y) t2) (Q.sub (Q.mul t2 (sumQ ys')) (Q.mul t2 (Q.ofNat xs'.length))))
                          (Q.sub (Q.mul t2 (Q.add y (sumQ ys'))) (Q.mul t2 (Q.ofNat (xs'.length + 1)))) := by
          unfold Q.sub
          have hA : Q.eqv (Q.add (Q.mul t2 y) (Q.mul t2 (sumQ ys'))) (Q.mul t2 (Q.add y (sumQ ys'))) :=
            q_eqv_symm (q_mul_add t2 y (sumQ ys'))
          have hB : Q.eqv (Q.add t2 (Q.mul t2 (Q.ofNat xs'.length))) (Q.mul t2 (Q.ofNat (xs'.length + 1))) :=
            q_eqv_trans (q_add_congr (q_eqv_symm (q_mul_one t2)) (q_eqv_refl _))
              (q_eqv_trans (q_eqv_symm (q_mul_add t2 Q.one (Q.ofNat xs'.length))) (q_mul_congr (q_eqv_refl t2) (q_one_add_ofNat xs'.length)))
          exact q_eqv_trans (q_add_4 _ (Q.neg t2) _ (Q.neg _))
            (q_add_congr hA (q_eqv_trans (q_eqv_symm (q_neg_add _ _)) (q_neg_congr hB)))
        have hRhs : Q.eqv (Q.add (Q.sub (Q.mul (Q.sq x) y) (Q.sq x)) (Q.sub (dotQ (xs'.map Q.sq) ys') (sumSqVec xs')))
                          (Q.sub (Q.add (Q.mul (Q.sq x) y) (dotQ (xs'.map Q.sq) ys')) (Q.add (Q.sq x) (sumSqVec xs'))) := by
          unfold Q.sub
          exact q_eqv_trans (q_add_4 _ (Q.neg (Q.sq x)) _ (Q.neg (sumSqVec xs')))
            (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_neg_add _ _)))
        exact (q_le_congr hLhs hRhs).mp hSum
  have h1 := hPrefIneq d1 w1 hd1w1 hPrefB hw1B
  have h2 := hSuffIneq d2 w2 (by rw [listDrop_length r d hr, listDrop_length r w (hdw ▸ hr), hdw]) hSuffB hw2B
  have hComb := q_add_le_add h1 h2
  have hLHS : Q.eqv (Q.add (Q.mul t2 (sumQ w1)) (Q.sub (Q.mul t2 (sumQ w2)) (Q.mul t2 (Q.ofNat d2.length))))
                    (Q.mul t2 (Q.sub (sumQ w) (Q.ofNat (d.length - r)))) := by
    have hwSplit : Q.eqv (Q.add (sumQ w1) (sumQ w2)) (sumQ w) :=
      q_eqv_trans (q_eqv_symm (sumQ_append w1 w2)) (by rw [listTake_append_listDrop]; exact q_eqv_refl _)
    have hd2Len : d2.length = d.length - r := listDrop_length r d hr
    rw [hd2Len]
    unfold Q.sub
    exact q_eqv_trans (q_eqv_symm (q_add_assoc (Q.mul t2 (sumQ w1)) (Q.mul t2 (sumQ w2)) _))
      (q_eqv_trans (q_add_congr (q_eqv_trans (q_eqv_symm (q_mul_add t2 (sumQ w1) (sumQ w2))) (q_mul_congr (q_eqv_refl t2) hwSplit))
                                (q_eqv_symm (q_mul_neg t2 (Q.ofNat (d.length - r)))))
        (q_eqv_symm (q_mul_add t2 (sumQ w) (Q.neg (Q.ofNat (d.length - r))))))
  have hRHS : Q.eqv (Q.add (dotQ (d1.map Q.sq) w1) (Q.sub (dotQ (d2.map Q.sq) w2) (sumSqVec d2)))
                    (Q.sub (dotQ (d.map Q.sq) w) (tailSumSq r d)) := by
    have hdSplit : Q.eqv (Q.add (dotQ (d1.map Q.sq) w1) (dotQ (d2.map Q.sq) w2)) (dotQ (d.map Q.sq) w) := by
      have hm := q_eqv_symm (dotQ_append (d1.map Q.sq) (d2.map Q.sq) w1 w2 (by rw [list_length_map]; exact hd1w1))
      have hdEq : d1.map Q.sq ++ d2.map Q.sq = d.map Q.sq := by rw [← list_map_append_eq, listTake_append_listDrop]
      have hwEq : w1 ++ w2 = w := listTake_append_listDrop r w
      rw [hdEq, hwEq] at hm
      exact hm
    unfold Q.sub
    exact q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _)) (q_add_congr hdSplit (q_eqv_refl _))
  have hDiffGe0 : Q.le Q.zero (Q.sub (sumQ w) (Q.ofNat (d.length - r))) :=
    (q_le_congr (q_sub_self (Q.ofNat (d.length - r))) (q_eqv_refl _)).mp (q_add_le_add hwSum (q_le_refl _))
  have hProdGe0 : Q.le Q.zero (Q.mul t2 (Q.sub (sumQ w) (Q.ofNat (d.length - r)))) :=
    q_mul_nonneg ht2nn hDiffGe0
  have hFinal0 : Q.le Q.zero (Q.sub (dotQ (d.map Q.sq) w) (tailSumSq r d)) :=
    q_le_trans hProdGe0 ((q_le_congr hLHS hRHS).mp hComb)
  have hFinal1 := q_add_le_add hFinal0 (q_le_refl (tailSumSq r d))
  exact (q_le_congr (q_zero_add (tailSumSq r d)) (q_sub_add_cancel (dotQ (d.map Q.sq) w) (tailSumSq r d))).mp hFinal1

private theorem normSqQ_diag_vs_weights (d u : List Q) (hd : d.length = u.length) :
    Q.eqv (normSqQ (vecElemMul d u)) (dotQ (d.map Q.sq) (u.map Q.sq)) := by
  induction d generalizing u with
  | nil =>
    cases u with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim (Nat.noConfusion hd)
  | cons a ds ih =>
    cases u with
    | nil => exact False.elim (Nat.noConfusion hd)
    | cons x xs =>
      have hSq : Q.eqv (Q.mul (Q.mul a x) (Q.mul a x)) (Q.mul (Q.mul a a) (Q.mul x x)) :=
        q_mul_4 a x a x
      exact q_add_congr hSq (ih xs (Nat.succ.inj hd))

private theorem diagWeights_sum_id (n : Nat) (us : List (List Q))
    (hLen : ∀ u ∈ us, u.length = n) (hNZ : ∀ u ∈ us, ¬ vecEqv u (vecZero n)) :
    let weights := (idMat n).map (fun e => besselSum e us)
    Q.eqv (sumQ weights) (Q.ofNat us.length) := by
  intro weights
  have hEach : ∀ rows : List (List Q), ∀ x : List Q,
      Q.eqv (sumQ (rows.map (fun e => Q.sq (dotQ e x)))) (normSqQ (matVec rows x)) := by
    intro rows x
    induction rows with
    | nil => exact q_eqv_refl Q.zero
    | cons r rs ih => exact q_add_congr (q_eqv_refl (Q.sq (dotQ r x))) ih
  have hDivRows : ∀ (u : List Q) (rows : List (List Q)),
      Q.eqv (sumQ (rows.map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u))))
            (Q.div (normSqQ (matVec rows u)) (normSqQ u)) := by
    intro u rows
    induction rows with
    | nil => exact q_eqv_symm (q_zero_mul (Q.inv (normSqQ u)))
    | cons r rs ihr =>
      change Q.eqv (Q.add (Q.div (Q.sq (dotQ r u)) (normSqQ u)) (sumQ (rs.map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u)))))
                   (Q.div (Q.add (Q.sq (dotQ r u)) (normSqQ (matVec rs u))) (normSqQ u))
      unfold Q.div at ihr ⊢
      exact q_eqv_trans (q_add_congr (q_eqv_refl _) ihr) (q_eqv_symm (q_add_mul _ _ _))
  have hSwap : ∀ rows : List (List Q), ∀ vs : List (List Q),
      Q.eqv (sumQ (rows.map (fun e => besselSum e vs)))
            (vs.foldr (fun u acc => Q.add (Q.div (normSqQ (matVec rows u)) (normSqQ u)) acc) Q.zero) := by
    intro rows vs
    induction vs with
    | nil =>
      induction rows with
      | nil => exact q_eqv_refl Q.zero
      | cons _ rs ihr => exact q_eqv_trans (q_add_congr (q_eqv_refl Q.zero) ihr) (q_zero_add Q.zero)
    | cons u vs' ihv =>
      have hDiv := hDivRows u rows
      have hAdd : ∀ l : List Q, ∀ f g : List Q → Q,
          ∀ M : List (List Q),
          Q.eqv (sumQ (M.map (fun e => Q.add (f e) (g e))))
                (Q.add (sumQ (M.map f)) (sumQ (M.map g))) := by
        intro _ f g M
        induction M with
        | nil => exact q_eqv_symm (q_zero_add Q.zero)
        | cons r rs ihr =>
          exact q_eqv_trans (q_add_congr (q_eqv_refl _) ihr) (q_eqv_symm (q_add_4 (f r) _ (g r) _))
      have hSumSplit := hAdd [] (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u)) (fun e => besselSum e vs') rows
      exact q_eqv_trans hSumSplit (q_add_congr hDiv ihv)
  have hU : Q.eqv (us.foldr (fun u acc => Q.add (Q.div (normSqQ (matVec (idMat n) u)) (normSqQ u)) acc) Q.zero)
                  (Q.ofNat us.length) := by
    induction us with
    | nil => exact q_eqv_refl Q.zero
    | cons u us' ihu =>
      have huLen := hLen u (List.Mem.head us')
      have huNz := hNZ u (List.Mem.head us')
      have hsPos : Q.lt Q.zero (normSqQ u) := normSqQ_pos_of_nonZero (by rw [huLen]; exact huNz)
      have hsNz : ¬ Q.eqv (normSqQ u) Q.zero := q_ne_zero_of_pos hsPos
      have hIdU := matVec_idMat_eqv n u huLen
      have hNormEq := dotQ_congr hIdU hIdU
      have hOne : Q.eqv (Q.div (normSqQ (matVec (idMat n) u)) (normSqQ u)) Q.one :=
        q_eqv_trans (q_mul_congr hNormEq (q_eqv_refl (Q.inv (normSqQ u)))) (q_mul_inv_cancel hsNz)
      exact q_eqv_trans (q_add_congr hOne (ihu (fun v hv => hLen v (List.Mem.tail u hv)) (fun v hv => hNZ v (List.Mem.tail u hv))))
        (q_one_add_ofNat us'.length)
  exact q_eqv_trans (hSwap (idMat n) us) hU

private theorem diagWeights_dot_eq_frobBessel (n : Nat) (d : List Q) (us : List (List Q))
    (hd : d.length = n) (hLen : ∀ u ∈ us, u.length = n) :
    let weights := (idMat n).map (fun e => besselSum e us)
    Q.eqv (dotQ (d.map Q.sq) weights) (frobBesselSum (diagMat d) us) := by
  intro weights
  induction us with
  | nil =>
    have h0 : Q.eqv (dotQ (d.map Q.sq) ((idMat n).map (fun _ => Q.zero))) Q.zero := by
      have hZ : vecEqv ((idMat n).map (fun _ => Q.zero)) (vecZero n) := by
        have hAux : ∀ m : Nat, ∀ rows : List (List Q), rows.length = m → vecEqv (rows.map (fun _ => Q.zero)) (vecZero m) := by
          intro m rows hrm
          induction rows generalizing m with
          | nil => cases hrm; trivial
          | cons _ rs ihr =>
            cases m with
            | zero => exact False.elim (Nat.noConfusion hrm)
            | succ k => exact ⟨q_eqv_refl Q.zero, ihr k (Nat.succ.inj hrm)⟩
        exact hAux n (idMat n) (idMat_isSquare n).1
      exact q_eqv_trans (dotQ_congr (vecEqv_refl _) hZ) (dotQ_zero_right (d.map Q.sq) n)
    exact h0
  | cons u us' ih =>
    have huLen := hLen u (List.Mem.head us')
    have hSplit : Q.eqv (dotQ (d.map Q.sq) ((idMat n).map (fun e => Q.add (Q.div (Q.sq (dotQ e u)) (normSqQ u)) (besselSum e us'))))
                        (Q.add (dotQ (d.map Q.sq) ((idMat n).map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u))))
                               (dotQ (d.map Q.sq) ((idMat n).map (fun e => besselSum e us')))) := by
      have hIdSq := (idMat_isSquare n).1
      have hVec : vecEqv ((idMat n).map (fun e => Q.add (Q.div (Q.sq (dotQ e u)) (normSqQ u)) (besselSum e us')))
                         (vecAdd ((idMat n).map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u))) ((idMat n).map (fun e => besselSum e us'))) := by
        have hAux : ∀ rows : List (List Q), ∀ f g : List Q → Q,
            vecEqv (rows.map (fun e => Q.add (f e) (g e))) (vecAdd (rows.map f) (rows.map g)) := by
          intro rows f g
          induction rows with
          | nil => trivial
          | cons r rs ihr => exact ⟨q_eqv_refl _, ihr⟩
        exact hAux (idMat n) (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u)) (fun e => besselSum e us')
      have hlen1 : ((idMat n).map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u))).length =
                   ((idMat n).map (fun e => besselSum e us')).length := by rw [list_length_map, list_length_map]
      exact q_eqv_trans (dotQ_congr (vecEqv_refl _) hVec) (dotQ_add_right _ _ _ hlen1)
    have hTerm : Q.eqv (dotQ (d.map Q.sq) ((idMat n).map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u))))
                       (Q.div (normSqQ (matVec (diagMat d) u)) (normSqQ u)) := by
      have hMvId := matVec_idMat_eqv n u huLen
      have hDotsSq : vecEqv ((idMat n).map (fun e => Q.sq (dotQ e u))) (u.map Q.sq) := by
        have hAux : ∀ xs ys : List Q, vecEqv xs ys → vecEqv (xs.map Q.sq) (ys.map Q.sq) := by
          intro xs ys h
          induction xs generalizing ys with
          | nil => cases ys with | nil => trivial | cons _ _ => exact False.elim h
          | cons a as iha => cases ys with | nil => exact False.elim h | cons b bs => exact ⟨q_mul_congr h.1 h.1, iha bs h.2⟩
        have hComm : vecEqv ((idMat n).map (fun e => Q.sq (dotQ e u))) ((matVec (idMat n) u).map Q.sq) := by
          have hAux2 : ∀ rows : List (List Q), vecEqv (rows.map (fun e => Q.sq (dotQ e u))) ((matVec rows u).map Q.sq) := by
            intro rows
            induction rows with
            | nil => trivial
            | cons r rs ihr => exact ⟨q_eqv_refl _, ihr⟩
          exact hAux2 (idMat n)
        exact vecEqv_trans hComm (hAux (matVec (idMat n) u) u hMvId)
      have hScale : vecEqv ((idMat n).map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u)))
                           (vecScale (Q.inv (normSqQ u)) ((idMat n).map (fun e => Q.sq (dotQ e u)))) := by
        have hAux : ∀ rows : List (List Q),
            vecEqv (rows.map (fun e => Q.div (Q.sq (dotQ e u)) (normSqQ u)))
                   (vecScale (Q.inv (normSqQ u)) (rows.map (fun e => Q.sq (dotQ e u)))) := by
          intro rows
          induction rows with
          | nil => trivial
          | cons r rs ihr => exact ⟨q_mul_comm _ _, ihr⟩
        exact hAux (idMat n)
      have hDot1 := q_eqv_trans (dotQ_congr (vecEqv_refl (d.map Q.sq)) (vecEqv_trans hScale (vecScale_congr (q_eqv_refl _) hDotsSq)))
        (dotQ_scale_right (Q.inv (normSqQ u)) (d.map Q.sq) (u.map Q.sq))
      have hDot2 := normSqQ_diag_vs_weights d u (hd.trans huLen.symm)
      have hDot3 := dotQ_congr (matVec_diagMat_eqv d u (hd.trans huLen.symm)) (matVec_diagMat_eqv d u (hd.trans huLen.symm))
      exact q_eqv_trans hDot1
        (q_eqv_trans (q_mul_comm (Q.inv (normSqQ u)) _)
          (q_mul_congr (q_eqv_trans (q_eqv_symm hDot2) (q_eqv_symm hDot3)) (q_eqv_refl _)))
    exact q_eqv_trans hSplit (q_add_congr hTerm (ih (fun v hv => hLen v (List.Mem.tail u hv))))

-- Theorem 12: Constructive Nullspace & Universal Diagonal Eckart-Young Lower Bound
theorem dca_eckart_young_diagonal_lower_bound_universal :
    (∀ (n r : Nat) (d : List Q) (L RT : List (List Q)),
      d.length = n → r ≤ n → isSortedDescNonneg d →
      isRectMat n r L → isRectMat r n RT →
      Q.le (tailSumSq r d) (frobNormSq (matSub (diagMat d) (matMul n L RT)))) ∧
    (∀ (n r : Nat) (d : List Q) (L R : List (List Q)),
      d.length = n → r ≤ n → isSortedDescNonneg d →
      isRectMat n r L → isRectMat n r R →
      Q.le (tailSumSq r d) (frobNormSq (matSub (diagMat d) (matMulRightT L R)))) := by
  have hCore : ∀ (n r : Nat) (d : List Q) (L RT : List (List Q)),
      d.length = n → r ≤ n → isSortedDescNonneg d →
      isRectMat n r L → isRectMat r n RT →
      Q.le (tailSumSq r d) (frobNormSq (matSub (diagMat d) (matMul n L RT))) := by
    intro n r d L RT hd hr hSorted hL hRT
    let us := nullspaceBasis RT (idMat n)
    have hNull := nullspaceBasis_spec n RT (idMat n) [] hRT.2 (idMat_pairwiseOrtho n)
      (fun e he => (idMat_isSquare n).2 e he)
      (fun e he hz => by
        have h0 := q_eqv_trans (idMat_norms_one n e he).symm (q_eqv_trans (dotQ_congr hz hz) (dotQ_zero_left (vecZero n) n))
        cases h0)
      (fun _ hm => by cases hm)
    have hUsLen : n ≤ us.length + r := by
      have h0 : (idMat n).length = n := (idMat_isSquare n).1
      rw [h0] at hNull
      exact Nat.le_trans hNull.1 (Nat.add_le_add_left (hRT.1 ▸ Nat.le_refl _) _)
    let E := matSub (diagMat d) (matMul n L RT)
    have hDiagRect : isRectMat n n (diagMat d) := by rw [← hd]; exact diagMat_square d
    have hMulRect : isRectMat n n (matMul n L RT) := matMul_isRectMat n r n L RT hL hRT
    have hERect : isRectMat n n E := matSub_isRectMat n n (diagMat d) (matMul n L RT) hDiagRect hMulRect
    have hBess := frobNormSq_bessel_lower n n E us hERect hNull.2.1
      (fun u hu => (hNull.2.2.1 u hu).1) (fun u hu => (hNull.2.2.1 u hu).2)
    have hEMatch : Q.eqv (frobBesselSum E us) (frobBesselSum (diagMat d) us) := by
      have hKill : ∀ u ∈ us, vecEqv (matVec E u) (matVec (diagMat d) u) := by
        intro u hu
        have huLen := (hNull.2.2.1 u hu).1
        have hRTu0 : vecEqv (matVec RT u) (vecZero r) := by
          have hAux : ∀ rows : List (List Q), (∀ w ∈ rows, Q.eqv (dotQ w u) Q.zero) →
              vecEqv (matVec rows u) (vecZero rows.length) := by
            intro rows hrows
            induction rows with
            | nil => trivial
            | cons row rs ihr => exact ⟨hrows row (List.Mem.head rs), ihr (fun w hw => hrows w (List.Mem.tail row hw))⟩
          rw [← hRT.1]
          exact hAux RT (fun w hw => hNull.2.2.2.1 w hw u hu)
        have hLRu0 : vecEqv (matVec (matMul n L RT) u) (vecZero n) := by
          have h1 := matVec_matMul n r n L RT hL hRT u huLen
          have h2 := vecEqv_trans h1 (matVec_congr (A := L) hRTu0)
          have h3 : vecEqv (matVec L (vecZero r)) (vecZero n) := by
            have hAux : ∀ rows : List (List Q), vecEqv (matVec rows (vecZero r)) (vecZero rows.length) := by
              intro rows
              induction rows with
              | nil => trivial
              | cons row rs ihr => exact ⟨dotQ_zero_right row r, ihr⟩
            rw [← hL.1]
            exact hAux L
          exact vecEqv_trans h2 h3
        have hSub := matVec_matSub (diagMat d) (matMul n L RT) u (hDiagRect.1.trans hMulRect.1.symm)
          (fun row hr => (hDiagRect.2 row hr).trans huLen.symm)
          (fun row hr => (hMulRect.2 row hr).trans huLen.symm)
        have hSubZero : vecEqv (vecSub (matVec (diagMat d) u) (matVec (matMul n L RT) u)) (matVec (diagMat d) u) := by
          have hSubR : vecEqv (vecSub (matVec (diagMat d) u) (vecZero n)) (matVec (diagMat d) u) := by
            have hAux : ∀ m : Nat, ∀ v : List Q, v.length = m → vecEqv (vecSub v (vecZero m)) v := by
              intro m v hv
              induction v generalizing m with
              | nil => cases hv; trivial
              | cons a vs ihv =>
                cases m with
                | zero => exact False.elim (Nat.noConfusion hv)
                | succ k => exact ⟨q_sub_zero a, ihv k (Nat.succ.inj hv)⟩
            exact hAux n (matVec (diagMat d) u) (by rw [matVec_length, hDiagRect.1])
          exact vecEqv_trans (vecSub_congr (vecEqv_refl _) hLRu0) hSubR
        exact vecEqv_trans hSub hSubZero
      have hAuxF : ∀ vs : List (List Q), (∀ u ∈ vs, vecEqv (matVec E u) (matVec (diagMat d) u)) →
          Q.eqv (frobBesselSum E vs) (frobBesselSum (diagMat d) vs) := by
        intro vs hvs
        induction vs with
        | nil => exact q_eqv_refl Q.zero
        | cons u vs' ihv =>
          have hU := hvs u (List.Mem.head vs')
          have hN := dotQ_congr hU hU
          exact q_add_congr (q_mul_congr hN (q_eqv_refl _)) (ihv (fun q hq => hvs q (List.Mem.tail u hq)))
      exact hAuxF us hKill
    let weights := (idMat n).map (fun e => besselSum e us)
    have hdw : d.length = weights.length := by rw [hd, list_length_map, (idMat_isSquare n).1]
    have hwB : ∀ y ∈ weights, Q.le Q.zero y ∧ Q.le y Q.one := by
      intro y hy
      rcases mem_list_map_elim _ (idMat n) y hy with ⟨e, he, rfl⟩
      have hB := bessel_inequality n e us ((idMat_isSquare n).2 e he) hNull.2.1
        (fun u hu => (hNull.2.2.1 u hu).1) (fun u hu => (hNull.2.2.1 u hu).2)
      exact ⟨besselSum_nonneg e us, (q_le_congr (q_eqv_refl _) (idMat_norms_one n e he)).mp hB⟩
    have hSumEq := diagWeights_sum_id n us (fun u hu => (hNull.2.2.1 u hu).1) (fun u hu => (hNull.2.2.1 u hu).2)
    have hDimSub : d.length - r ≤ us.length := by
      rw [hd]
      have hNatSub : ∀ a b c : Nat, a ≤ c + b → a - b ≤ c := by
        intro a b c hle
        induction b generalizing a c with
        | zero => exact hle
        | succ k ih =>
          cases a with
          | zero => rw [Nat.zero_sub (k + 1)]; exact Nat.zero_le c
          | succ m =>
            have hm : m ≤ c + k := Nat.le_of_succ_le_succ hle
            rw [Nat.succ_sub_succ m k]
            exact ih m c hm
      exact hNatSub n r us.length hUsLen
    have hSumGe : Q.le (Q.ofNat (d.length - r)) (sumQ weights) := by
      have hNat : Q.le (Q.ofNat (d.length - r)) (Q.ofNat us.length) := by
        have hEx := nat_exists_add_of_le hDimSub
        rcases hEx with ⟨k, hk⟩
        unfold Q.le Q.ofNat Q.den
        change Int.ofNat (d.length - r) * 1 ≤ Int.ofNat us.length * 1
        rw [int_mul_one, int_mul_one, hk, int_ofNat_add]
        exact int_le_of_exists rfl
      exact (q_le_congr (q_eqv_refl _) (q_eqv_symm hSumEq)).mp hNat
    have hDotEq := diagWeights_dot_eq_frobBessel n d us hd (fun u hu => (hNull.2.2.1 u hu).1)
    have hWLow := tailSumSq_le_weighted r d weights hdw (hd ▸ hr) hSorted hwB hSumGe
    exact q_le_trans hWLow ((q_le_congr (q_eqv_symm hDotEq) (q_eqv_refl (frobNormSq E))).mp ((q_le_congr hEMatch (q_eqv_refl (frobNormSq E))).mp hBess))
  refine ⟨hCore, ?_⟩
  intro n r d L R hd hr hSorted hL hR
  have hRT : isRectMat r n (matTranspose r R) := matTranspose_rect n r R hR
  have hEq : matMul n L (matTranspose r R) = matMulRightT L R :=
    matMul_matTranspose_eq_rightT n r L R hR.1 hR.2
  have hLow := hCore n r d L (matTranspose r R) hd hr hSorted hL hRT
  rw [hEq] at hLow
  exact hLow

-- Section 6.3: Matrix Scaling, Orthogonal Transformations, Hadamard H4/H16, Vandermonde V4 & Rank Collapse (Theorem 13)
private theorem vecSub_vecZero_self (v : List Q) (hv : v.length = n) : vecEqv (vecSub v v) (vecZero n) := by
  rw [← hv]; exact vecSub_self_eq_zero v

private theorem frobNormSq_zero_of_matEqv_zero (A B : List (List Q))
    (h : matEqv A B) (hAl : A.length = B.length) (hAr : ∀ r ∈ A, r.length = n) (hBr : ∀ r ∈ B, r.length = n) :
    Q.eqv (frobNormSq (matSub A B)) Q.zero := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim (Nat.noConfusion hAl)
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim (Nat.noConfusion hAl)
    | cons rb rsb =>
      have hra := hAr ra (List.Mem.head rsa)
      have hrb := hBr rb (List.Mem.head rsb)
      have hSubZ : vecEqv (vecSub ra rb) (vecZero n) :=
        (vecSub_zero_iff ra rb (hra.trans hrb.symm)).mpr h.1 |> fun h0 => by rw [← hra]; exact h0
      have hNormZ : Q.eqv (normSqQ (vecSub ra rb)) Q.zero :=
        q_eqv_trans (dotQ_congr hSubZ hSubZ) (dotQ_zero_left (vecZero n) n)
      exact q_eqv_trans (q_add_congr hNormZ (ih rsb h.2 (Nat.succ.inj hAl) (fun r hr => hAr r (List.Mem.tail ra hr)) (fun r hr => hBr r (List.Mem.tail rb hr))))
        (q_zero_add Q.zero)

private theorem frobNormSq_self_zero (A : List (List Q)) : Q.eqv (frobNormSq (matSub A A)) Q.zero := by
  induction A with
  | nil => exact q_eqv_refl Q.zero
  | cons r rs ih =>
    have hr0 : Q.eqv (normSqQ (vecSub r r)) Q.zero :=
      q_eqv_trans (dotQ_congr (vecSub_self_eq_zero r) (vecSub_self_eq_zero r)) (dotQ_zero_left (vecZero r.length) r.length)
    exact q_eqv_trans (q_add_congr hr0 ih) (q_zero_add Q.zero)

private theorem matScale_congr_scalar {a b : Q} (hab : Q.eqv a b) (A : List (List Q)) :
    matEqv (matScale a A) (matScale b A) := by
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨vecScale_congr hab (vecEqv_refl r), ih⟩

private theorem matScale_one_eqv (A : List (List Q)) : matEqv (matScale Q.one A) A := by
  induction A with
  | nil => trivial
  | cons r rs ih =>
    have h1 : vecEqv (vecScale Q.one r) r := by
      induction r with
      | nil => trivial
      | cons x xs ihx => exact ⟨q_one_mul x, ihx⟩
    exact ⟨h1, ih⟩

private theorem matScale_mul_eqv (a b : Q) (A : List (List Q)) :
    matEqv (matScale a (matScale b A)) (matScale (Q.mul a b) A) := by
  induction A with
  | nil => trivial
  | cons r rs ih =>
    have h1 : vecEqv (vecScale a (vecScale b r)) (vecScale (Q.mul a b) r) := by
      induction r with
      | nil => trivial
      | cons x xs ihx => exact ⟨q_eqv_symm (q_mul_assoc a b x), ihx⟩
    exact ⟨h1, ih⟩

private theorem matScale_isRectMat (c : Q) (m n : Nat) (A : List (List Q)) (hA : isRectMat m n A) :
    isRectMat m n (matScale c A) :=
  ⟨(matScale_length c A).trans hA.1, matScale_row_length c A n hA.2⟩

private theorem colHeads_vecScale (c : Q) (A : List (List Q)) (hNe : ∀ r ∈ A, 0 < r.length) :
    colHeads (matScale c A) = vecScale c (colHeads A) := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hNe [] (List.Mem.head rs)))
    | cons a as =>
      change Q.mul c a :: colHeads (matScale c rs) = Q.mul c a :: vecScale c (colHeads rs)
      rw [ih (fun row hm => hNe row (List.Mem.tail (a :: as) hm))]

private theorem colTails_vecScale (c : Q) (A : List (List Q)) (hNe : ∀ r ∈ A, 0 < r.length) :
    colTails (matScale c A) = matScale c (colTails A) := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => exact False.elim (Nat.lt_irrefl 0 (hNe [] (List.Mem.head rs)))
    | cons a as =>
      change vecScale c as :: colTails (matScale c rs) = vecScale c as :: matScale c (colTails rs)
      rw [ih (fun row hm => hNe row (List.Mem.tail (a :: as) hm))]

private theorem matTranspose_matScale (n : Nat) (c : Q) (A : List (List Q)) (hCols : ∀ r ∈ A, r.length = n) :
    matTranspose n (matScale c A) = matScale c (matTranspose n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ k ih =>
    have hNe : ∀ r ∈ A, 0 < r.length := fun r hr => by rw [hCols r hr]; exact Nat.succ_pos k
    change colHeads (matScale c A) :: matTranspose k (colTails (matScale c A)) =
           vecScale c (colHeads A) :: matScale c (matTranspose k (colTails A))
    rw [colHeads_vecScale c A hNe, colTails_vecScale c A hNe, ih (colTails A) (colTails_row_length k A hCols)]

private theorem matMul_matScale_left (n : Nat) (c : Q) (A B : List (List Q)) :
    matEqv (matMul n (matScale c A) B) (matScale c (matMul n A B)) := by
  unfold matMul
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨matVec_scale (matTranspose n B) c r, ih⟩

private theorem matMul_matScale_right (n : Nat) (c : Q) (A B : List (List Q)) (hCols : ∀ r ∈ B, r.length = n) :
    matEqv (matMul n A (matScale c B)) (matScale c (matMul n A B)) := by
  unfold matMul
  rw [matTranspose_matScale n c B hCols]
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨matVec_matScale c (matTranspose n B) r, ih⟩

private theorem list_length_replicate {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => change (List.replicate m x).length + 1 = m + 1; rw [ih]

private def listDropMat : Nat → List (List Q) → List (List Q)
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDropMat k xs

private theorem listDropMat_length (k : Nat) (xs : List (List Q)) (hk : k ≤ xs.length) :
    (listDropMat k xs).length = xs.length - k := by
  induction k generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero j hk)
    | cons _ ys =>
      change (listDropMat j ys).length = ys.length.succ - j.succ
      rw [Nat.succ_sub_succ ys.length j]
      exact ih ys (Nat.le_of_succ_le_succ hk)

private theorem q_mul_lt_mul_of_pos_left {a b c : Q} (hc : Q.lt Q.zero c) (hab : Q.lt a b) :
    Q.lt (Q.mul c a) (Q.mul c b) := by
  have h1 := int_mul_lt_mul_of_pos_left ((q_pos_iff_num_pos c).mp hc) hab
  unfold Q.lt Q.mul
  change (c.num * a.num) * Q.den ⟨0, c.denPred * b.denPred + c.denPred + b.denPred⟩ <
         (c.num * b.num) * Q.den ⟨0, c.denPred * a.denPred + c.denPred + a.denPred⟩
  rw [q_den_mul c b, q_den_mul c a]
  rw [int_mul_4 c.num a.num c.den b.den, int_mul_4 c.num b.num c.den a.den,
      int_mul_comm a.num b.den, int_mul_comm b.num a.den,
      int_mul_right_comm c.num c.den (b.den * a.num), int_mul_right_comm c.num c.den (a.den * b.num),
      int_mul_comm b.den a.num, int_mul_comm a.den b.num]
  exact int_mul_lt_mul_of_pos_right h1 (q_den_pos c)

private theorem matEqv_congr_matTranspose (n : Nat) (B C : List (List Q))
    (hBC : matEqv B C) (hB : ∀ r ∈ B, r.length = n) (hC : ∀ r ∈ C, r.length = n) :
    matEqv (matTranspose n B) (matTranspose n C) := by
  induction n generalizing B C with
  | zero => trivial
  | succ k ih =>
    have hHead : ∀ X Y : List (List Q), matEqv X Y → (∀ r ∈ X, r.length = k + 1) → (∀ r ∈ Y, r.length = k + 1) →
        vecEqv (colHeads X) (colHeads Y) := by
      intro X
      induction X with
      | nil => intro Y hXY _ _; cases Y with | nil => trivial | cons _ _ => exact False.elim hXY
      | cons rb rsb ihb =>
        intro Y hXY hX hY
        cases Y with
        | nil => exact False.elim hXY
        | cons rc rsc =>
          cases rb with
          | nil => exact False.elim (Nat.noConfusion (hX [] (List.Mem.head rsb)))
          | cons b bs =>
            cases rc with
            | nil => exact False.elim (Nat.noConfusion (hY [] (List.Mem.head rsc)))
            | cons c cs => exact ⟨hXY.1.1, ihb rsc hXY.2 (fun r hm => hX r (List.Mem.tail _ hm)) (fun r hm => hY r (List.Mem.tail _ hm))⟩
    have hTailEq : ∀ X Y : List (List Q), matEqv X Y → (∀ r ∈ X, r.length = k + 1) → (∀ r ∈ Y, r.length = k + 1) →
        matEqv (colTails X) (colTails Y) := by
      intro X
      induction X with
      | nil => intro Y hXY _ _; cases Y with | nil => trivial | cons _ _ => exact False.elim hXY
      | cons rb rsb ihb =>
        intro Y hXY hX hY
        cases Y with
        | nil => exact False.elim hXY
        | cons rc rsc =>
          cases rb with
          | nil => exact False.elim (Nat.noConfusion (hX [] (List.Mem.head rsb)))
          | cons b bs =>
            cases rc with
            | nil => exact False.elim (Nat.noConfusion (hY [] (List.Mem.head rsc)))
            | cons c cs => exact ⟨hXY.1.2, ihb rsc hXY.2 (fun r hm => hX r (List.Mem.tail _ hm)) (fun r hm => hY r (List.Mem.tail _ hm))⟩
    exact ⟨hHead B C hBC hB hC, ih (colTails B) (colTails C) (hTailEq B C hBC hB hC)
      (colTails_row_length k B hB) (colTails_row_length k C hC)⟩

private theorem matEqv_congr_matMul_right (n : Nat) (A B C : List (List Q))
    (hBC : matEqv B C) (hB : ∀ r ∈ B, r.length = n) (hC : ∀ r ∈ C, r.length = n) :
    matEqv (matMul n A B) (matMul n A C) := by
  have hT := matEqv_congr_matTranspose n B C hBC hB hC
  unfold matMul
  induction A with
  | nil => trivial
  | cons r rs ih => exact ⟨matEqv_congr_matVec hT r, ih⟩

private theorem matEqv_congr_matMul_left (n : Nat) (A B C : List (List Q)) (hAB : matEqv A B) :
    matEqv (matMul n A C) (matMul n B C) := by
  unfold matMul
  induction A generalizing B with
  | nil => cases B with | nil => trivial | cons _ _ => exact False.elim hAB
  | cons ra rsa ih =>
    cases B with
    | nil => exact False.elim hAB
    | cons rb rsb => exact ⟨matVec_congr hAB.1, ih rsb hAB.2⟩

private theorem isOrthogonalMat_of_scaled (n : Nat) (c : Q) (M : List (List Q))
    (hM : isSquareMat n M)
    (hcSq : Q.eqv (Q.mul (Q.mul c c) (Q.ofNat n)) Q.one)
    (hMTM : matEqv (matMul n (matTranspose n M) M) (matScale (Q.ofNat n) (idMat n)))
    (hMMT : matEqv (matMul n M (matTranspose n M)) (matScale (Q.ofNat n) (idMat n))) :
    isOrthogonalMat n (matScale c M) := by
  have hSq : isSquareMat n (matScale c M) := matScale_isRectMat c n n M hM
  have hMT : isSquareMat n (matTranspose n M) := matTranspose_rect n n M hM
  have hScaleCongr : ∀ (k : Q) {X Y : List (List Q)}, matEqv X Y → matEqv (matScale k X) (matScale k Y) := by
    intro k X Y hXY
    induction X generalizing Y with
    | nil => cases Y with | nil => trivial | cons _ _ => exact False.elim hXY
    | cons rx rxs ihx =>
      cases Y with
      | nil => exact False.elim hXY
      | cons ry rys => exact ⟨vecScale_congr (q_eqv_refl k) hXY.1, ihx hXY.2⟩
  have hUTU : matEqv (matMul n (matTranspose n (matScale c M)) (matScale c M)) (idMat n) := by
    rw [matTranspose_matScale n c M hM.2]
    have hStep := matEqv_trans (matMul_matScale_left n c (matTranspose n M) (matScale c M))
      (hScaleCongr c (matMul_matScale_right n c (matTranspose n M) M hM.2))
    have hStep2 := matEqv_trans hStep (hScaleCongr c (hScaleCongr c hMTM))
    have hStep3 := matEqv_trans hStep2 (matScale_mul_eqv c c (matScale (Q.ofNat n) (idMat n)))
    have hStep4 := matEqv_trans hStep3 (matScale_mul_eqv (Q.mul c c) (Q.ofNat n) (idMat n))
    exact matEqv_trans hStep4 (matEqv_trans (matScale_congr_scalar hcSq (idMat n)) (matScale_one_eqv (idMat n)))
  have hUUT : matEqv (matMul n (matScale c M) (matTranspose n (matScale c M))) (idMat n) := by
    rw [matTranspose_matScale n c M hM.2]
    have hStep := matEqv_trans (matMul_matScale_left n c M (matScale c (matTranspose n M)))
      (hScaleCongr c (matMul_matScale_right n c M (matTranspose n M) hMT.2))
    have hStep2 := matEqv_trans hStep (hScaleCongr c (hScaleCongr c hMMT))
    have hStep3 := matEqv_trans hStep2 (matScale_mul_eqv c c (matScale (Q.ofNat n) (idMat n)))
    have hStep4 := matEqv_trans hStep3 (matScale_mul_eqv (Q.mul c c) (Q.ofNat n) (idMat n))
    exact matEqv_trans hStep4 (matEqv_trans (matScale_congr_scalar hcSq (idMat n)) (matScale_one_eqv (idMat n)))
  exact ⟨hSq, hUTU, hUUT⟩

private theorem matTranspose_matMul (m k q : Nat) (B C : List (List Q))
    (hB : isRectMat m k B) (hC : isRectMat k q C) :
    matEqv (matTranspose q (matMul q B C)) ((matTranspose q C).map (fun col => matVec B col)) := by
  rcases hB with ⟨hBl, hBr⟩
  rcases hC with ⟨hCl, hCr⟩
  induction q generalizing C with
  | zero => trivial
  | succ q' ih =>
    have hHead : vecEqv (colHeads (matMul (q' + 1) B C)) (matVec B (colHeads C)) :=
      colHeads_matMul q' k B C hBr hCl
    have hTailEq : colTails (matMul (q' + 1) B C) = matMul q' B (colTails C) :=
      colTails_matMul q' B C
    have ihTail := ih (colTails C) ((colTails_length C).trans hCl) (colTails_row_length q' C hCr)
    change matEqv (colHeads (matMul (q' + 1) B C) :: matTranspose q' (colTails (matMul (q' + 1) B C)))
                  (matVec B (colHeads C) :: (matTranspose q' (colTails C)).map (fun col => matVec B col))
    rw [hTailEq]
    exact ⟨hHead, ihTail⟩

private theorem matMul_assoc (m k n q : Nat) (A B C : List (List Q))
    (hA : isRectMat m k A) (hB : isRectMat k n B) (hC : isRectMat n q C) :
    matEqv (matMul q (matMul n A B) C) (matMul q A (matMul q B C)) := by
  have hT := matTranspose_matMul k n q B C hB hC
  have hBtRect := matTranspose_rect k n B hB
  have hCtRect := matTranspose_rect n q C hC
  have hRows : ∀ row : List Q, row.length = k →
      vecEqv (matVec (matTranspose q C) (matVec (matTranspose n B) row))
             (matVec (matTranspose q (matMul q B C)) row) := by
    intro row hrow
    have h1 : vecEqv (matVec (matTranspose q C) (matVec (matTranspose n B) row))
                     (matVec (matMul k (matTranspose q C) (matTranspose n B)) row) :=
      vecEqv_symm (matVec_matMul q n k (matTranspose q C) (matTranspose n B) hCtRect hBtRect row hrow)
    have h2 : vecEqv (matVec (matTranspose q (matMul q B C)) row)
                     (matVec ((matTranspose q C).map (fun col => matVec B col)) row) :=
      matEqv_congr_matVec hT row
    have h3 : vecEqv (matVec ((matTranspose q C).map (fun col => matVec B col)) row)
                     (matVec (matMul k (matTranspose q C) (matTranspose n B)) row) := by
      have h0 := matTranspose_invol n B hB.2
      rw [hB.1] at h0
      unfold matMul
      rw [h0]
      exact vecEqv_refl _
    exact vecEqv_trans h1 (vecEqv_symm (vecEqv_trans h2 h3))
  rcases hA with ⟨_, hAr⟩
  have hMapAux : ∀ rs : List (List Q), (∀ r ∈ rs, r.length = k) →
      matEqv (matMul q (matMul n rs B) C) (matMul q rs (matMul q B C)) := by
    intro rs hrs
    induction rs with
    | nil => trivial
    | cons row rest ih =>
      exact ⟨hRows row (hrs row (List.Mem.head rest)), ih (fun r hm => hrs r (List.Mem.tail row hm))⟩
  exact hMapAux A hAr

private theorem matTranspose_matSub (n : Nat) (A B : List (List Q))
    (hAB : A.length = B.length) (hA : ∀ r ∈ A, r.length = n) (hB : ∀ r ∈ B, r.length = n) :
    matEqv (matTranspose n (matSub A B)) (matSub (matTranspose n A) (matTranspose n B)) := by
  induction n generalizing A B with
  | zero => trivial
  | succ k ih =>
    have hHead : ∀ X Y : List (List Q), X.length = Y.length → (∀ r ∈ X, r.length = k + 1) → (∀ r ∈ Y, r.length = k + 1) →
        vecEqv (colHeads (matSub X Y)) (vecSub (colHeads X) (colHeads Y)) := by
      intro X
      induction X with
      | nil => intro Y hXY _ _; cases Y with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hXY)
      | cons ra rsa iha =>
        intro Y hXY hX hY
        cases Y with
        | nil => exact False.elim (Nat.noConfusion hXY)
        | cons rb rsb =>
          cases ra with
          | nil => exact False.elim (Nat.noConfusion (hX [] (List.Mem.head rsa)))
          | cons a as =>
            cases rb with
            | nil => exact False.elim (Nat.noConfusion (hY [] (List.Mem.head rsb)))
            | cons b bs =>
              exact ⟨q_eqv_refl _, iha rsb (Nat.succ.inj hXY) (fun r hm => hX r (List.Mem.tail _ hm)) (fun r hm => hY r (List.Mem.tail _ hm))⟩
    have hTail : ∀ X Y : List (List Q), X.length = Y.length → (∀ r ∈ X, r.length = k + 1) → (∀ r ∈ Y, r.length = k + 1) →
        matEqv (colTails (matSub X Y)) (matSub (colTails X) (colTails Y)) := by
      intro X
      induction X with
      | nil => intro Y hXY _ _; cases Y with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hXY)
      | cons ra rsa iha =>
        intro Y hXY hX hY
        cases Y with
        | nil => exact False.elim (Nat.noConfusion hXY)
        | cons rb rsb =>
          cases ra with
          | nil => exact False.elim (Nat.noConfusion (hX [] (List.Mem.head rsa)))
          | cons a as =>
            cases rb with
            | nil => exact False.elim (Nat.noConfusion (hY [] (List.Mem.head rsb)))
            | cons b bs =>
              exact ⟨vecEqv_refl _, iha rsb (Nat.succ.inj hXY) (fun r hm => hX r (List.Mem.tail _ hm)) (fun r hm => hY r (List.Mem.tail _ hm))⟩
    have hTailLen : (colTails A).length = (colTails B).length := by rw [colTails_length, colTails_length, hAB]
    have hSubRec := ih (colTails A) (colTails B) hTailLen (colTails_row_length k A hA) (colTails_row_length k B hB)
    have hCT1 : ∀ r ∈ colTails (matSub A B), r.length = k :=
      colTails_row_length k (matSub A B) (matSub_isRectMat A.length (k + 1) A B ⟨rfl, hA⟩ ⟨hAB.symm, hB⟩).2
    have hCT2 : ∀ r ∈ matSub (colTails A) (colTails B), r.length = k :=
      (matSub_isRectMat (colTails A).length k (colTails A) (colTails B) ⟨rfl, colTails_row_length k A hA⟩ ⟨hTailLen.symm, colTails_row_length k B hB⟩).2
    have h1 := matEqv_congr_matTranspose k (colTails (matSub A B)) (matSub (colTails A) (colTails B)) (hTail A B hAB hA hB) hCT1 hCT2
    exact ⟨hHead A B hAB hA hB, matEqv_trans h1 hSubRec⟩

private theorem matMul_matSub_right (n : Nat) (P A B : List (List Q))
    (hAB : A.length = B.length) (hA : ∀ r ∈ A, r.length = n) (hB : ∀ r ∈ B, r.length = n) :
    matEqv (matMul n P (matSub A B)) (matSub (matMul n P A) (matMul n P B)) := by
  have hT := matTranspose_matSub n A B hAB hA hB
  have hTA : ∀ r ∈ matTranspose n A, r.length = A.length := (matTranspose_rect A.length n A ⟨rfl, hA⟩).2
  have hTB : ∀ r ∈ matTranspose n B, r.length = A.length := by
    rw [hAB]; exact (matTranspose_rect B.length n B ⟨rfl, hB⟩).2
  unfold matMul
  induction P with
  | nil => trivial
  | cons p ps ih =>
    have h1 := matEqv_congr_matVec hT p
    have h2 := matVec_matSub (matTranspose n A) (matTranspose n B) p (by
      have h1r := (matTranspose_rect A.length n A ⟨rfl, hA⟩).1
      have h2r := (matTranspose_rect B.length n B ⟨rfl, hB⟩).1
      exact h1r.trans h2r.symm)
    have hSub : ∀ X Y : List (List Q), X.length = Y.length → (∀ r ∈ X, r.length = p.length) → (∀ r ∈ Y, r.length = p.length) →
        vecEqv (matVec (matSub X Y) p) (vecSub (matVec X p) (matVec Y p)) := fun X Y hXY hX hY => matVec_matSub X Y p hXY hX hY
    by_cases hLenP : p.length = A.length
    · have hMv := matVec_matSub (matTranspose n A) (matTranspose n B) p (by
        have ha1 := (matTranspose_rect A.length n A ⟨rfl, hA⟩).1
        have hb1 := (matTranspose_rect B.length n B ⟨rfl, hB⟩).1
        exact ha1.trans hb1.symm) (fun r hr => (hTA r hr).trans hLenP.symm) (fun r hr => (hTB r hr).trans hLenP.symm)
      exact ⟨vecEqv_trans h1 hMv, ih⟩
    · have hMvGen : ∀ k : Nat, ∀ X Y : List (List Q), X.length = Y.length →
          (∀ r ∈ X, r.length = k) → (∀ r ∈ Y, r.length = k) →
          vecEqv (matVec (matSub X Y) p) (vecSub (matVec X p) (matVec Y p)) := by
        intro k X Y hXY hX hY
        induction X generalizing Y with
        | nil => cases Y with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hXY)
        | cons rx rxs ihx =>
          cases Y with
          | nil => exact False.elim (Nat.noConfusion hXY)
          | cons ry rys =>
            have hDotSub : ∀ q p0 u v : List Q, u.length = v.length → Q.eqv (dotQ (vecSub u v) p0) (Q.sub (dotQ u p0) (dotQ v p0)) := by
              intro _ p0 u
              induction u generalizing p0 with
              | nil => intro v huv; cases v with | nil => exact q_eqv_refl Q.zero | cons _ _ => exact False.elim (Nat.noConfusion huv)
              | cons a us ihu =>
                intro v huv
                cases v with
                | nil => exact False.elim (Nat.noConfusion huv)
                | cons b vs =>
                  cases p0 with
                  | nil => exact q_eqv_refl Q.zero
                  | cons c ps' =>
                    have hT1 := ihu ps' vs (Nat.succ.inj huv)
                    have hD1 : Q.eqv (Q.mul (Q.sub a b) c) (Q.sub (Q.mul a c) (Q.mul b c)) := q_sub_mul a b c
                    have hAll : Q.eqv (Q.add (Q.sub (Q.mul a c) (Q.mul b c)) (Q.sub (dotQ us ps') (dotQ vs ps')))
                                     (Q.sub (Q.add (Q.mul a c) (dotQ us ps')) (Q.add (Q.mul b c) (dotQ vs ps'))) := by
                      unfold Q.sub
                      exact q_eqv_trans (q_add_4 _ (Q.neg (Q.mul b c)) _ (Q.neg _))
                        (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_neg_add _ _)))
                    exact q_eqv_trans (q_add_congr hD1 hT1) hAll
            exact ⟨hDotSub p p rx ry ((hX rx (List.Mem.head rxs)).trans (hY ry (List.Mem.head rys)).symm),
                   ihx rys (Nat.succ.inj hXY) (fun r hm => hX r (List.Mem.tail _ hm)) (fun r hm => hY r (List.Mem.tail _ hm))⟩
      exact ⟨vecEqv_trans h1 (hMvGen A.length (matTranspose n A) (matTranspose n B) (by
        have ha1 := (matTranspose_rect A.length n A ⟨rfl, hA⟩).1
        have hb1 := (matTranspose_rect B.length n B ⟨rfl, hB⟩).1
        exact ha1.trans hb1.symm) hTA hTB), ih⟩

private theorem matMul_idMat_left (n k : Nat) (A : List (List Q)) (hA : isRectMat n k A) :
    matEqv (matMul k (idMat n) A) A := by
  have hAux2 : ∀ m j : Nat, j + m = n →
      matEqv ((idMatAux n m j).map (fun r => matVec (matTranspose k A) r)) (listDropMat j A) := by
    intro m
    induction m with
    | zero =>
      intro j hjn
      change matEqv [] (listDropMat j A)
      have hl : (listDropMat j A).length = 0 := by
        rw [listDropMat_length j A (by rw [hA.1, ← hjn]; exact Nat.le_refl _), hA.1, ← hjn, Nat.add_zero, Nat.sub_self]
      cases hdl : listDropMat j A with
      | nil => trivial
      | cons _ _ => rw [hdl] at hl; exact False.elim (Nat.noConfusion hl)
    | succ m' ihm =>
      intro j hjn
      have hjlt : j < n := Nat.lt_of_lt_of_le (by rw [← hjn]; exact Nat.lt_of_succ_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m')) j)) (Nat.le_refl n)
      have hStep : ∀ d l : Nat, ∀ M : List (List Q), l < d → M.length = d → (∀ r ∈ M, r.length = k) →
          ∃ row rest, listDropMat l M = row :: rest ∧
            vecEqv (matVec (matTranspose k M) (idRowAux d l)) row ∧ rest = listDropMat (l + 1) M := by
        intro d l M
        induction d generalizing l M with
        | zero => intro hl _; exact False.elim (Nat.not_lt_zero l hl)
        | succ d' ihd =>
          intro hl hMl hMr
          cases M with
          | nil => exact False.elim (Nat.noConfusion hMl)
          | cons row rs =>
            cases l with
            | zero =>
              refine ⟨row, rs, rfl, ?_, rfl⟩
              have hGen : ∀ t : Nat, ∀ B1 : List Q, B1.length = t → ∀ rows : List (List Q), (∀ r ∈ rows, r.length = t) →
                  rows.length = d' → vecEqv (matVec (matTranspose t (B1 :: rows)) (Q.one :: vecZero d')) B1 := by
                intro t B1 hB1 rows hRows hRL
                induction t generalizing B1 rows with
                | zero => cases B1 with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hB1)
                | succ t' iht =>
                  cases B1 with
                  | nil => exact False.elim (Nat.noConfusion hB1)
                  | cons b bs =>
                    have hFirst : Q.eqv (dotQ (b :: colHeads rows) (Q.one :: vecZero d')) b := by
                      change Q.eqv (Q.add (Q.mul b Q.one) (dotQ (colHeads rows) (vecZero d'))) b
                      exact q_eqv_trans (q_add_congr (q_mul_one b) (dotQ_zero_right (colHeads rows) d')) (q_add_zero b)
                    have hRestV : vecEqv (matVec (matTranspose t' (bs :: colTails rows)) (Q.one :: vecZero d')) bs :=
                      iht bs (Nat.succ.inj hB1) (colTails rows) (colTails_row_length t' rows hRows) ((colTails_length rows).trans hRL)
                    exact ⟨hFirst, hRestV⟩
              exact hGen k row (hMr row (List.Mem.head rs)) rs (fun r hr => hMr r (List.Mem.tail row hr)) (Nat.succ.inj hMl)
            | succ l' =>
              have hSub := ihd l' rs (Nat.lt_of_succ_lt_succ hl) (Nat.succ.inj hMl) (fun r hr => hMr r (List.Mem.tail row hr))
              rcases hSub with ⟨row2, rest2, hD2, hMv2, hR2⟩
              refine ⟨row2, rest2, hD2, ?_, hR2⟩
              have hStep2 : ∀ t : Nat, ∀ r0 : List Q, r0.length = t → ∀ rows : List (List Q), (∀ r ∈ rows, r.length = t) →
                  vecEqv (matVec (matTranspose t (r0 :: rows)) (Q.zero :: idRowAux d' l'))
                         (matVec (matTranspose t rows) (idRowAux d' l')) := by
                intro t r0 hr0 rows hRows
                induction t generalizing r0 rows with
                | zero => cases r0 with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hr0)
                | succ t' iht =>
                  cases r0 with
                  | nil => exact False.elim (Nat.noConfusion hr0)
                  | cons a as =>
                    have hHd : Q.eqv (dotQ (a :: colHeads rows) (Q.zero :: idRowAux d' l'))
                                     (dotQ (colHeads rows) (idRowAux d' l')) :=
                      q_eqv_trans (q_add_congr (q_mul_zero a) (q_eqv_refl _)) (q_zero_add _)
                    have hTl := iht as (Nat.succ.inj hr0) (colTails rows) (colTails_row_length t' rows hRows)
                    exact ⟨hHd, hTl⟩
              exact vecEqv_trans (hStep2 k row (hMr row (List.Mem.head rs)) rs (fun r hr => hMr r (List.Mem.tail row hr))) hMv2
      rcases hStep n j A hjlt hA.1 hA.2 with ⟨row, rest, hDrp, hDotV, hRest⟩
      have ihNext := ihm (j + 1) (by rw [← hjn, Nat.add_assoc, Nat.add_comm 1 m'])
      change matEqv (matVec (matTranspose k A) (idRowAux n j) :: (idMatAux n m' (j + 1)).map (fun r => matVec (matTranspose k A) r)) (listDropMat j A)
      rw [hDrp]
      rw [← hRest] at ihNext
      exact ⟨hDotV, ihNext⟩
  exact hAux2 n 0 (Nat.zero_add n)

private theorem idRowAux_zero_append (k m : Nat) :
    vecZero k ++ (Q.one :: vecZero m) = idRowAux (k + (m + 1)) k := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k' ih =>
    have hSum : (k' + 1) + (m + 1) = (k' + (m + 1)) + 1 := Nat.succ_add k' (m + 1)
    rw [hSum]
    change Q.zero :: (vecZero k' ++ (Q.one :: vecZero m)) = Q.zero :: idRowAux (k' + (m + 1)) k'
    rw [ih]

private theorem idMatAux_shift_cols (d m i : Nat) :
    colHeads (idMatAux (d + 1) m (i + 1)) = vecZero m ∧
    colTails (idMatAux (d + 1) m (i + 1)) = idMatAux d m i := by
  induction m generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ m' ih =>
    have hSub := ih (i + 1)
    change colHeads ((Q.zero :: idRowAux d (i + 1 - 1)) :: idMatAux (d + 1) m' (i + 2)) = Q.zero :: vecZero m' ∧
           colTails ((Q.zero :: idRowAux d (i + 1 - 1)) :: idMatAux (d + 1) m' (i + 2)) = idRowAux d i :: idMatAux d m' (i + 1)
    change colHeads (idMatAux (d + 1) (m' + 1) (i + 1)) = vecZero (m' + 1) ∧
           colTails (idMatAux (d + 1) (m' + 1) (i + 1)) = idMatAux d (m' + 1) i
    exact ⟨congrArg (List.cons Q.zero) hSub.1, congrArg (List.cons (idRowAux d i)) hSub.2⟩

private theorem colHeads_append (A B : List (List Q)) :
    colHeads (A ++ B) = colHeads A ++ colHeads B := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => change Q.zero :: colHeads (rs ++ B) = Q.zero :: (colHeads rs ++ colHeads B); rw [ih]
    | cons a _ => change a :: colHeads (rs ++ B) = a :: (colHeads rs ++ colHeads B); rw [ih]

private theorem colTails_append (A B : List (List Q)) :
    colTails (A ++ B) = colTails A ++ colTails B := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => change [] :: colTails (rs ++ B) = [] :: (colTails rs ++ colTails B); rw [ih]
    | cons _ t => change t :: colTails (rs ++ B) = t :: (colTails rs ++ colTails B); rw [ih]

private theorem colHeads_replicate_zero (k m : Nat) :
    colHeads (List.replicate k (vecZero (m + 1))) = vecZero k := by
  induction k with
  | zero => rfl
  | succ k' ih => change Q.zero :: colHeads (List.replicate k' (vecZero (m + 1))) = Q.zero :: vecZero k'; rw [ih]

private theorem colTails_replicate_zero (k m : Nat) :
    colTails (List.replicate k (vecZero (m + 1))) = List.replicate k (vecZero m) := by
  induction k with
  | zero => rfl
  | succ k' ih => change vecZero m :: colTails (List.replicate k' (vecZero (m + 1))) = vecZero m :: List.replicate k' (vecZero m); rw [ih]

private theorem matTranspose_idMat_eq (n : Nat) : matTranspose n (idMat n) = idMat n := by
  have hGen : ∀ m k : Nat, matTranspose m (List.replicate k (vecZero m) ++ idMat m) = idMatAux (k + m) m k := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m' ih =>
      intro k
      have hShift := idMatAux_shift_cols m' m' 0
      have hCh : colHeads (List.replicate k (vecZero (m' + 1)) ++ idMat (m' + 1)) = idRowAux (k + (m' + 1)) k := by
        rw [colHeads_append, colHeads_replicate_zero]
        change vecZero k ++ (Q.one :: colHeads (idMatAux (m' + 1) m' 1)) = idRowAux (k + (m' + 1)) k
        rw [hShift.1, idRowAux_zero_append]
      have hCt : colTails (List.replicate k (vecZero (m' + 1)) ++ idMat (m' + 1)) = List.replicate (k + 1) (vecZero m') ++ idMat m' := by
        rw [colTails_append, colTails_replicate_zero]
        change List.replicate k (vecZero m') ++ (vecZero m' :: colTails (idMatAux (m' + 1) m' 1)) =
               List.replicate (k + 1) (vecZero m') ++ idMat m'
        rw [hShift.2]
        have hRep : ∀ t : Nat, ∀ a : List Q, ∀ rest : List (List Q),
            List.replicate t a ++ (a :: rest) = List.replicate (t + 1) a ++ rest := by
          intro t a rest
          induction t with
          | zero => rfl
          | succ t' iht => change a :: (List.replicate t' a ++ (a :: rest)) = a :: (List.replicate (t' + 1) a ++ rest); rw [iht]
        exact hRep k (vecZero m') (idMat m')
      change colHeads (List.replicate k (vecZero (m' + 1)) ++ idMat (m' + 1)) ::
             matTranspose m' (colTails (List.replicate k (vecZero (m' + 1)) ++ idMat (m' + 1))) =
             idRowAux (k + (m' + 1)) k :: idMatAux (k + (m' + 1)) m' (k + 1)
      rw [hCh, hCt, ih (k + 1), Nat.add_assoc k 1 m', Nat.add_comm 1 m', ← Nat.add_assoc]
  have h0 := hGen n 0
  rw [Nat.zero_add] at h0
  exact h0

private theorem matMul_idMat_right (m n : Nat) (A : List (List Q)) (hA : isRectMat m n A) :
    matEqv (matMul n A (idMat n)) A := by
  unfold matMul
  rw [matTranspose_idMat_eq n]
  have hAux : ∀ rs : List (List Q), (∀ r ∈ rs, r.length = n) →
      matEqv (rs.map (fun row => matVec (idMat n) row)) rs := by
    intro rs hrs
    induction rs with
    | nil => trivial
    | cons r rest ih => exact ⟨matVec_idMat_eqv n r (hrs r (List.Mem.head rest)), ih (fun x hx => hrs x (List.Mem.tail r hx))⟩
  exact hAux A hA.2

private theorem matSub_congr {A1 A2 B1 B2 : List (List Q)} (hA : matEqv A1 A2) (hB : matEqv B1 B2) :
    matEqv (matSub A1 B1) (matSub A2 B2) := by
  induction A1 generalizing A2 B1 B2 with
  | nil => cases A2 with | nil => trivial | cons _ _ => exact False.elim hA
  | cons ra1 rsa1 ih =>
    cases A2 with
    | nil => exact False.elim hA
    | cons ra2 rsa2 =>
      cases B1 with
      | nil => cases B2 with | nil => trivial | cons _ _ => exact False.elim hB
      | cons rb1 rsb1 =>
        cases B2 with
        | nil => exact False.elim hB
        | cons rb2 rsb2 => exact ⟨vecSub_congr hA.1 hB.1, ih hA.2 hB.2⟩

private theorem eckart_young_orthogonal_left_lower (n r : Nat) (U : List (List Q)) (d : List Q)
    (L R : List (List Q))
    (hU : isOrthogonalMat n U) (hd : d.length = n) (hr : r ≤ n) (hSorted : isSortedDescNonneg d)
    (hL : isRectMat n r L) (hR : isRectMat n r R) :
    Q.le (tailSumSq r d) (frobNormSq (matSub (matMul n U (diagMat d)) (matMulRightT L R))) := by
  have hUT := orthogonal_transpose_isOrthogonal n U hU
  have hDiag : isRectMat n n (diagMat d) := by rw [← hd]; exact diagMat_square d
  have hA : isRectMat n n (matMul n U (diagMat d)) := matMul_isRectMat n n n U (diagMat d) hU.1 hDiag
  have hM : isRectMat n n (matMulRightT L R) := matMulRightT_isRectMat n r n L R hL hR
  have hSubRect := matSub_isRectMat n n (matMul n U (diagMat d)) (matMulRightT L R) hA hM
  have hOrthPres := frobNormSq_left_orth n n (matTranspose n U) (matSub (matMul n U (diagMat d)) (matMulRightT L R)) hUT hSubRect
  have hDist := matMul_matSub_right n (matTranspose n U) (matMul n U (diagMat d)) (matMulRightT L R)
    (hA.1.trans hM.1.symm) hA.2 hM.2
  have hLeftInv : matEqv (matMul n (matTranspose n U) (matMul n U (diagMat d))) (diagMat d) := by
    have hAssoc := matEqv_symm (matMul_assoc n n n n (matTranspose n U) U (diagMat d) hUT.1 hU.1 hDiag)
    have hIdLeft := matEqv_congr_matMul_left n (matMul n (matTranspose n U) U) (idMat n) (diagMat d) hU.2.1
    have hIdD := matMul_idMat_left n n (diagMat d) hDiag
    exact matEqv_trans hAssoc (matEqv_trans hIdLeft hIdD)
  have hRightFactor : matEqv (matMul n (matTranspose n U) (matMulRightT L R))
                             (matMulRightT (matMul r (matTranspose n U) L) R) := by
    have hEqRT : matMulRightT L R = matMul n L (matTranspose r R) :=
      (matMul_matTranspose_eq_rightT n r L R hR.1 hR.2).symm
    have hRt := matTranspose_rect n r R hR
    have hAssoc := matEqv_symm (matMul_assoc n n r n (matTranspose n U) L (matTranspose r R) hUT.1 hL hRt)
    have hMulL : isRectMat n r (matMul r (matTranspose n U) L) := matMul_isRectMat n n r (matTranspose n U) L hUT.1 hL
    have hEqRT2 : matMul n (matMul r (matTranspose n U) L) (matTranspose r R) =
                  matMulRightT (matMul r (matTranspose n U) L) R :=
      matMul_matTranspose_eq_rightT n r (matMul r (matTranspose n U) L) R hR.1 hR.2
    rw [hEqRT]
    have hUnfold : matMul n (matMul r (matTranspose n U) L) (matTranspose r R) =
                   matMulRightT (matMul r (matTranspose n U) L) R := hEqRT2
    rw [← hUnfold]
    exact hAssoc
  have hSubEq := matEqv_trans hDist (matSub_congr hLeftInv hRightFactor)
  have hFrobEq := q_eqv_trans (q_eqv_symm hOrthPres) (frobNormSq_congr hSubEq)
  have hL' : isRectMat n r (matMul r (matTranspose n U) L) := matMul_isRectMat n n r (matTranspose n U) L hUT.1 hL
  have hLow := dca_eckart_young_diagonal_lower_bound_universal.2 n r d (matMul r (matTranspose n U) L) R hd hr hSorted hL' hR
  exact (q_le_congr (q_eqv_refl (tailSumSq r d)) (q_eqv_symm hFrobEq)).mp hLow

private theorem diagMat_replicate_scale_eqv (n : Nat) (c : Q) :
    matEqv (diagMat (List.replicate n c)) (matScale c (idMat n)) := by
  have hScale : ∀ d k : Nat, k + d ≤ n →
      matEqv (diagMatAux k (List.replicate d c)) (matScale c (idMatAux (k + d) d k)) := by
    intro d
    induction d with
    | zero => intro _ _; trivial
    | succ m ih =>
      intro k hle
      have hRow : vecEqv (prepZeros k (c :: vecZero m)) (vecScale c (idRowAux (k + (m + 1)) k)) := by
        clear ih
        have hZ : ∀ t : Nat, vecEqv (vecZero t) (vecScale c (vecZero t)) := by
          intro t
          induction t with
          | zero => trivial
          | succ t' iht => exact ⟨q_eqv_symm (q_mul_zero c), iht⟩
        induction k with
        | zero =>
          change vecEqv (c :: vecZero m) (vecScale c (Q.one :: vecZero (Nat.add 0 m)))
          have h0m : Nat.add 0 m = m := Nat.zero_add m
          rw [h0m]
          exact ⟨q_eqv_symm (q_mul_one c), hZ m⟩
        | succ k' ihk =>
          have hSubK : (k' + 1) + (m + 1) = (k' + (m + 1)) + 1 := Nat.succ_add k' (m + 1)
          rw [hSubK]
          have hLeK : k' + (m + 1) ≤ n := Nat.le_of_succ_le (by rw [hSubK] at hle; exact hle)
          exact ⟨q_eqv_symm (q_mul_zero c), ihk hLeK⟩
      have hTail := ih (k + 1) (by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hle)
      have hSubK2 : (k + 1) + m = k + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
      rw [hSubK2] at hTail
      change matEqv (prepZeros k (c :: vecZero (List.replicate m c).length) :: diagMatAux (k + 1) (List.replicate m c))
                    (vecScale c (idRowAux (k + (m + 1)) k) :: matScale c (idMatAux (k + (m + 1)) m (k + 1)))
      rw [list_length_replicate m c]
      exact ⟨hRow, hTail⟩
  have h0 := hScale n 0 (by rw [Nat.zero_add]; exact Nat.le_refl n)
  rw [Nat.zero_add] at h0
  exact h0

private theorem tailSumSq_replicate (n r : Nat) (c : Q) (hr : r ≤ n) :
    Q.eqv (tailSumSq r (List.replicate n c)) (Q.mul (Q.ofNat (n - r)) (Q.sq c)) := by
  have hDrop : ∀ k m : Nat, k ≤ m → listDrop k (List.replicate m c) = List.replicate (m - k) c := by
    intro k
    induction k with
    | zero => intro m _; rfl
    | succ k' ih =>
      intro m hkm
      cases m with
      | zero => exact False.elim (Nat.not_lt_zero k' hkm)
      | succ m' =>
        rw [Nat.succ_sub_succ m' k']
        exact ih m' (Nat.le_of_succ_le_succ hkm)
  have hSumSq : ∀ t : Nat, Q.eqv (sumSqVec (List.replicate t c)) (Q.mul (Q.ofNat t) (Q.sq c)) := by
    intro t
    induction t with
    | zero => exact q_eqv_symm (q_zero_mul (Q.sq c))
    | succ t' iht =>
      have h1 := q_add_congr (q_eqv_refl (Q.sq c)) iht
      have h2 : Q.eqv (Q.add (Q.sq c) (Q.mul (Q.ofNat t') (Q.sq c))) (Q.mul (Q.ofNat (t' + 1)) (Q.sq c)) :=
        q_eqv_trans (q_add_congr (q_eqv_symm (q_one_mul (Q.sq c))) (q_eqv_refl _))
          (q_eqv_trans (q_eqv_symm (q_add_mul Q.one (Q.ofNat t') (Q.sq c))) (q_mul_congr (q_one_add_ofNat t') (q_eqv_refl (Q.sq c))))
      exact q_eqv_trans h1 h2
  unfold tailSumSq
  rw [hDrop r n hr]
  exact hSumSq (n - r)

private theorem isSortedDescNonneg_replicate (n : Nat) (c : Q) (hc : Q.le Q.zero c) :
    isSortedDescNonneg (List.replicate n c) := by
  induction n with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact hc
    | succ k => exact ⟨q_le_refl c, ih⟩

private theorem eckart_young_orthogonal_unit_lower (n r : Nat) (U : List (List Q))
    (L R : List (List Q)) (hU : isOrthogonalMat n U) (hr : r ≤ n)
    (hL : isRectMat n r L) (hR : isRectMat n r R) :
    Q.le (Q.ofNat (n - r)) (frobNormSq (matSub U (matMulRightT L R))) := by
  have hLow := eckart_young_orthogonal_left_lower n r U (List.replicate n Q.one) L R hU
    (list_length_replicate n Q.one) hr (isSortedDescNonneg_replicate n Q.one (q_le_of_lt (by decide))) hL hR
  have hD1 : matEqv (diagMat (List.replicate n Q.one)) (idMat n) :=
    matEqv_trans (diagMat_replicate_scale_eqv n Q.one) (matScale_one_eqv (idMat n))
  have hUD : matEqv (matMul n U (diagMat (List.replicate n Q.one))) U :=
    matEqv_trans (matEqv_congr_matMul_right n U (diagMat (List.replicate n Q.one)) (idMat n) hD1
      (fun r hr => by have hs := (diagMat_square (List.replicate n Q.one)).2 r hr; rw [list_length_replicate] at hs; exact hs)
      (idMat_isSquare n).2)
      (matMul_idMat_right n n U hU.1)
  have hSubEq := frobNormSq_congr (matSub_congr hUD (matEqv_refl (matMulRightT L R)))
  have hTailEq : Q.eqv (tailSumSq r (List.replicate n Q.one)) (Q.ofNat (n - r)) :=
    q_eqv_trans (tailSumSq_replicate n r Q.one hr) (q_mul_one (Q.ofNat (n - r)))
  exact (q_le_congr hTailEq hSubEq).mp hLow

private theorem matEqvB_true_iff (A B : List (List Q)) (h : matEqvB A B = true) : matEqv A B := by
  induction A generalizing B with
  | nil => cases B with | nil => trivial | cons _ _ => cases h
  | cons r1 rs1 ih =>
    cases B with
    | nil => cases h
    | cons r2 rs2 =>
      unfold matEqvB at h
      cases hr : vecEqvB r1 r2 with
      | false => rw [hr] at h; cases h
      | true => rw [hr] at h; exact ⟨vecEqvB_true_iff r1 r2 hr, ih rs2 h⟩

private def hadamardDouble (H : List (List Q)) : List (List Q) :=
  H.map (fun r => r ++ r) ++ H.map (fun r => r ++ vecNeg r)

private def h1IntMat : List (List Q) := [[Q.one]]
private def h4IntMat : List (List Q) := hadamardDouble (hadamardDouble h1IntMat)
private def h16IntMat : List (List Q) := hadamardDouble (hadamardDouble h4IntMat)
private def h4NormMat : List (List Q) := matScale (Q.mkFrac 1 2) h4IntMat
private def h16NormMat : List (List Q) := matScale (Q.mkFrac 1 4) h16IntMat

private theorem h4IntMat_sq : isSquareMat 4 h4IntMat :=
  ⟨rfl, fun r hr => by
    cases hr with | head _ => rfl | tail _ h1 =>
    cases h1 with | head _ => rfl | tail _ h2 =>
    cases h2 with | head _ => rfl | tail _ h3 =>
    cases h3 with | head _ => rfl | tail _ h4 => cases h4⟩

private theorem h4Norm_isOrthogonal : isOrthogonalMat 4 h4NormMat :=
  isOrthogonalMat_of_scaled 4 (Q.mkFrac 1 2) h4IntMat h4IntMat_sq (by decide)
    (matEqvB_true_iff _ _ (by decide)) (matEqvB_true_iff _ _ (by decide))

private theorem h16IntMat_sq : isSquareMat 16 h16IntMat := by
  have hAux : ∀ k : Nat, ∀ M : List (List Q), isSquareMat k M → isSquareMat (2 * k) (hadamardDouble M) := by
    intro k M ⟨hMl, hMr⟩
    have hMap2 : ∀ f : List Q → List Q, (∀ r ∈ M, (f r).length = 2 * k) →
        (M.map f).length = k ∧ ∀ r ∈ M.map f, r.length = 2 * k := by
      intro f hf
      refine ⟨(list_length_map f M).trans hMl, ?_⟩
      intro r hr
      rcases mem_list_map_elim f M r hr with ⟨row, hrow, rfl⟩
      exact hf row hrow
    have hL1 := hMap2 (fun r => r ++ r) (fun r hr => by rw [list_length_append, hMr r hr]; exact (Nat.two_mul k).symm)
    have hL2 := hMap2 (fun r => r ++ vecNeg r) (fun r hr => by rw [list_length_append, vecNeg_length, hMr r hr]; exact (Nat.two_mul k).symm)
    refine ⟨?_, ?_⟩
    · unfold hadamardDouble; rw [list_length_append, hL1.1, hL2.1]; exact (Nat.two_mul k).symm
    · intro r hr
      unfold hadamardDouble at hr
      cases list_mem_append_elim hr with
      | inl hl => exact hL1.2 r hl
      | inr hr2 => exact hL2.2 r hr2
  have h1 : isSquareMat 1 h1IntMat := ⟨rfl, fun r hr => by cases hr with | head _ => rfl | tail _ h0 => cases h0⟩
  exact hAux 8 (hadamardDouble h4IntMat) (hAux 4 h4IntMat h4IntMat_sq)

private theorem h16Norm_isOrthogonal : isOrthogonalMat 16 h16NormMat :=
  isOrthogonalMat_of_scaled 16 (Q.mkFrac 1 4) h16IntMat h16IntMat_sq (by decide)
    (matEqvB_true_iff _ _ (by decide)) (matEqvB_true_iff _ _ (by decide))

-- Vandermonde V_4 on nodes [0, 1/2, 1, 2]
private def v4Nodes : List Q := [Q.zero, Q.mkFrac 1 2, Q.one, Q.ofNat 2]

private def v4Mat : List (List Q) :=
  [[Q.one, Q.zero, Q.zero, Q.zero],
   [Q.one, Q.mkFrac 1 2, Q.mkFrac 1 4, Q.mkFrac 1 8],
   [Q.one, Q.one, Q.one, Q.one],
   [Q.one, Q.ofNat 2, Q.ofNat 4, Q.ofNat 8]]

private def v4InvMat : List (List Q) :=
  [[Q.one, Q.zero, Q.zero, Q.zero],
   [Q.mkFrac (-7) 2, Q.mkFrac 16 3, Q.ofInt (-2), Q.mkFrac 1 6],
   [Q.mkFrac 7 2, Q.ofInt (-8), Q.ofNat 5, Q.mkFrac (-1) 2],
   [Q.ofInt (-1), Q.mkFrac 8 3, Q.ofInt (-2), Q.mkFrac 1 3]]

private theorem v4Mat_sq : isSquareMat 4 v4Mat :=
  ⟨rfl, fun r hr => by
    cases hr with | head _ => rfl | tail _ h1 =>
    cases h1 with | head _ => rfl | tail _ h2 =>
    cases h2 with | head _ => rfl | tail _ h3 =>
    cases h3 with | head _ => rfl | tail _ h4 => cases h4⟩

private theorem v4InvMat_sq : isSquareMat 4 v4InvMat :=
  ⟨rfl, fun r hr => by
    cases hr with | head _ => rfl | tail _ h1 =>
    cases h1 with | head _ => rfl | tail _ h2 =>
    cases h2 with | head _ => rfl | tail _ h3 =>
    cases h3 with | head _ => rfl | tail _ h4 => cases h4⟩

private theorem v4_inv_left : matEqv (matMul 4 v4InvMat v4Mat) (idMat 4) :=
  matEqvB_true_iff _ _ (by decide)

private theorem v4_rank_collapse_pos (r : Nat) (hr : r < 4) (L R : List (List Q))
    (hL : isRectMat 4 r L) (hR : isRectMat 4 r R) :
    Q.lt Q.zero (frobNormSq (matSub v4Mat (matMulRightT L R))) := by
  let RT := matTranspose r R
  have hRT : isRectMat r 4 RT := matTranspose_rect 4 r R hR
  let us := nullspaceBasis RT (idMat 4)
  have hNull := nullspaceBasis_spec 4 RT (idMat 4) [] hRT.2 (idMat_pairwiseOrtho 4)
    (fun e he => (idMat_isSquare 4).2 e he)
    (fun e he hz => by
      have h0 := q_eqv_trans (idMat_norms_one 4 e he).symm (q_eqv_trans (dotQ_congr hz hz) (dotQ_zero_left (vecZero 4) 4))
      cases h0)
    (fun _ hm => by cases hm)
  have hUsPos : 0 < us.length := by
    have h4 : 4 ≤ us.length + r := by
      have hId4 : (idMat 4).length = 4 := rfl
      rw [hId4] at hNull
      exact Nat.le_trans hNull.1 (Nat.add_le_add_left (hRT.1 ▸ Nat.le_refl _) _)
    cases hus : us with
    | nil =>
      rw [hus] at h4
      change 4 ≤ 0 + r at h4
      rw [Nat.zero_add] at h4
      exact False.elim (Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr h4))
    | cons _ _ => exact Nat.succ_pos _
  cases hus : us with
  | nil => rw [hus] at hUsPos; exact False.elim (Nat.lt_irrefl 0 hUsPos)
  | cons u usTail =>
    have huMem : u ∈ us := by rw [hus]; exact List.Mem.head usTail
    have huLen : u.length = 4 := (hNull.2.2.1 u huMem).1
    have huNz : ¬ vecEqv u (vecZero 4) := (hNull.2.2.1 u huMem).2
    let E := matSub v4Mat (matMulRightT L R)
    have hM : isRectMat 4 4 (matMulRightT L R) := matMulRightT_isRectMat 4 r 4 L R hL hR
    have hE : isRectMat 4 4 E := matSub_isRectMat 4 4 v4Mat (matMulRightT L R) v4Mat_sq hM
    have hBess := frobNormSq_bessel_lower 4 4 E [u] hE ⟨(fun _ hm => by cases hm), trivial⟩
      (fun q hq => by cases hq with | head _ => exact huLen | tail _ hm => cases hm)
      (fun q hq => by cases hq with | head _ => exact huNz | tail _ hm => cases hm)
    have hRTu0 : vecEqv (matVec RT u) (vecZero r) := by
      have hAux : ∀ rows : List (List Q), (∀ w ∈ rows, Q.eqv (dotQ w u) Q.zero) →
          vecEqv (matVec rows u) (vecZero rows.length) := by
        intro rows hrows
        induction rows with
        | nil => trivial
        | cons row rs ihr => exact ⟨hrows row (List.Mem.head rs), ihr (fun w hw => hrows w (List.Mem.tail row hw))⟩
      rw [← hRT.1]
      exact hAux RT (fun w hw => hNull.2.2.2.1 w hw u huMem)
    have hLRu0 : vecEqv (matVec (matMulRightT L R) u) (vecZero 4) := by
      have hEq := matMul_matTranspose_eq_rightT 4 r L R hR.1 hR.2
      rw [← hEq]
      have h1 := matVec_matMul 4 r 4 L RT hL hRT u huLen
      have h2 := vecEqv_trans h1 (matVec_congr (A := L) hRTu0)
      have h3 : vecEqv (matVec L (vecZero r)) (vecZero 4) := by
        have hAux : ∀ rows : List (List Q), vecEqv (matVec rows (vecZero r)) (vecZero rows.length) := by
          intro rows
          induction rows with
          | nil => trivial
          | cons row rs ihr => exact ⟨dotQ_zero_right row r, ihr⟩
        rw [← hL.1]; exact hAux L
      exact vecEqv_trans h2 h3
    have hEu : vecEqv (matVec E u) (matVec v4Mat u) := by
      have h1 := matVec_matSub v4Mat (matMulRightT L R) u (v4Mat_sq.1.trans hM.1.symm)
        (fun row hrw => (v4Mat_sq.2 row hrw).trans huLen.symm)
        (fun row hrw => (hM.2 row hrw).trans huLen.symm)
      have hSubZ : vecEqv (vecSub (matVec v4Mat u) (vecZero 4)) (matVec v4Mat u) := by
        have hAux : ∀ m : Nat, ∀ v : List Q, v.length = m → vecEqv (vecSub v (vecZero m)) v := by
          intro m v hv
          induction v generalizing m with
          | nil => cases hv; trivial
          | cons a vs ihv =>
            cases m with
            | zero => exact False.elim (Nat.noConfusion hv)
            | succ k => exact ⟨q_sub_zero a, ihv k (Nat.succ.inj hv)⟩
        exact hAux 4 (matVec v4Mat u) (by rw [matVec_length]; exact rfl)
      exact vecEqv_trans h1 (vecEqv_trans (vecSub_congr (vecEqv_refl _) hLRu0) hSubZ)
    have hV4uNz : ¬ vecEqv (matVec v4Mat u) (vecZero 4) := by
      intro hz
      have h1 := vecEqv_symm (matVec_matMul 4 4 4 v4InvMat v4Mat v4InvMat_sq v4Mat_sq u huLen)
      have h2 := vecEqv_trans h1 (vecEqv_trans (matEqv_congr_matVec v4_inv_left u) (matVec_idMat_eqv 4 u huLen))
      have hZ : vecEqv (matVec v4InvMat (vecZero 4)) (vecZero 4) := by
        have hAux : ∀ rows : List (List Q), vecEqv (matVec rows (vecZero 4)) (vecZero rows.length) := by
          intro rows
          induction rows with
          | nil => trivial
          | cons row rs ihr => exact ⟨dotQ_zero_right row 4, ihr⟩
        exact hAux v4InvMat
      have h3 := vecEqv_trans (matVec_congr (A := v4InvMat) hz) hZ
      exact huNz (vecEqv_trans (vecEqv_symm h2) h3)
    have hV4Pos : Q.lt Q.zero (normSqQ (matVec v4Mat u)) :=
      normSqQ_pos_of_nonZero (by rw [matVec_length, v4Mat_sq.1]; exact hV4uNz)
    have hUNormPos : Q.lt Q.zero (normSqQ u) :=
      normSqQ_pos_of_nonZero (by rw [huLen]; exact huNz)
    have hEuPos : Q.lt Q.zero (normSqQ (matVec E u)) :=
      (q_lt_congr (q_eqv_refl Q.zero) (dotQ_congr (vecEqv_symm hEu) (vecEqv_symm hEu))).mp hV4Pos
    have hTermPos : Q.lt Q.zero (Q.div (normSqQ (matVec E u)) (normSqQ u)) :=
      q_div_pos_of_pos hEuPos hUNormPos
    have hBess1 : Q.eqv (frobBesselSum E [u]) (Q.div (normSqQ (matVec E u)) (normSqQ u)) :=
      q_add_zero _
    exact q_lt_le_trans hTermPos ((q_le_congr hBess1 (q_eqv_refl _)).mp hBess)

private def matZeroLocal : Nat → Nat → List (List Q)
  | 0, _ => []
  | m + 1, n => vecZero n :: matZeroLocal m n

private def v4GramMat : List (List Q) := matMul 4 (matTranspose 4 v4Mat) v4Mat
private def v4GramInvMat : List (List Q) := matMul 4 v4InvMat (matTranspose 4 v4InvMat)

private theorem v4GramMat_sq : isSquareMat 4 v4GramMat :=
  matMul_isRectMat 4 4 4 (matTranspose 4 v4Mat) v4Mat (matTranspose_rect 4 4 v4Mat v4Mat_sq) v4Mat_sq

private theorem v4Gram_inv_left : matEqv (matMul 4 v4GramInvMat v4GramMat) (idMat 4) :=
  matEqvB_true_iff _ _ (by decide)

private theorem v4Gram_isSymSPD : isSymSPD 4 v4GramMat := by
  have hSym : isSymMat 4 v4GramMat := by
    refine ⟨v4GramMat_sq, ?_⟩
    intro x y hx hy
    have hV4x : (matVec v4Mat x).length = 4 := by rw [matVec_length, v4Mat_sq.1]
    have hV4y : (matVec v4Mat y).length = 4 := by rw [matVec_length, v4Mat_sq.1]
    have hT := matTranspose_rect 4 4 v4Mat v4Mat_sq
    have hMvX := matVec_matMul 4 4 4 (matTranspose 4 v4Mat) v4Mat hT v4Mat_sq x hx
    have hMvY := matVec_matMul 4 4 4 (matTranspose 4 v4Mat) v4Mat hT v4Mat_sq y hy
    have hDotX : Q.eqv (dotQ x (matVec v4GramMat y)) (dotQ (matVec v4Mat x) (matVec v4Mat y)) := by
      have h1 := dotQ_congr (vecEqv_refl x) hMvY
      have h3 := dotQ_comm x (matVec (matTranspose 4 v4Mat) (matVec v4Mat y))
      have h4 := dotQ_matVec_transpose 4 v4Mat v4Mat_sq.2 (matVec v4Mat y) x hV4y hx
      exact q_eqv_trans h1 (q_eqv_trans h3 (q_eqv_trans (q_eqv_symm h4) (dotQ_comm (matVec v4Mat y) (matVec v4Mat x))))
    have hDotY : Q.eqv (dotQ y (matVec v4GramMat x)) (dotQ (matVec v4Mat x) (matVec v4Mat y)) := by
      have h1 := dotQ_congr (vecEqv_refl y) hMvX
      have h3 := dotQ_comm y (matVec (matTranspose 4 v4Mat) (matVec v4Mat x))
      have h4 := dotQ_matVec_transpose 4 v4Mat v4Mat_sq.2 (matVec v4Mat x) y hV4x hy
      exact q_eqv_trans h1 (q_eqv_trans h3 (q_eqv_symm h4))
    exact q_eqv_trans hDotX (q_eqv_trans (q_eqv_symm hDotY) (dotQ_comm y (matVec v4GramMat x)))
  refine ⟨hSym, ?_⟩
  intro x hx hnz
  have hT := matTranspose_rect 4 4 v4Mat v4Mat_sq
  have hMv := matVec_matMul 4 4 4 (matTranspose 4 v4Mat) v4Mat hT v4Mat_sq x hx
  have hV4x : (matVec v4Mat x).length = 4 := by rw [matVec_length, v4Mat_sq.1]
  have hDot : Q.eqv (dotQ x (matVec v4GramMat x)) (normSqQ (matVec v4Mat x)) := by
    have h1 := dotQ_congr (vecEqv_refl x) hMv
    have h3 := dotQ_comm x (matVec (matTranspose 4 v4Mat) (matVec v4Mat x))
    have h4 := dotQ_matVec_transpose 4 v4Mat v4Mat_sq.2 (matVec v4Mat x) x hV4x hx
    exact q_eqv_trans h1 (q_eqv_trans h3 (q_eqv_symm h4))
  have hV4Nz : ¬ vecEqv (matVec v4Mat x) (vecZero 4) := by
    intro hz
    have h1 := matVec_matMul 4 4 4 v4InvMat v4Mat v4InvMat_sq v4Mat_sq x hx
    have h2 : vecEqv (matVec (matMul 4 v4InvMat v4Mat) x) x :=
      vecEqv_trans (matEqv_congr_matVec v4_inv_left x) (matVec_idMat_eqv 4 x hx)
    have h3 : vecEqv (matVec v4InvMat (matVec v4Mat x)) (vecZero 4) := by
      have hZ : vecEqv (matVec v4InvMat (vecZero 4)) (vecZero 4) := by
        have hAux : ∀ rows : List (List Q), vecEqv (matVec rows (vecZero 4)) (vecZero rows.length) := by
          intro rows; induction rows with | nil => trivial | cons r rs ih => exact ⟨dotQ_zero_right r 4, ih⟩
        rw [← v4InvMat_sq.1]; exact hAux v4InvMat
      exact vecEqv_trans (matVec_congr hz) hZ
    exact hnz (vecEqv_trans (vecEqv_symm h2) (vecEqv_trans h1 h3))
  exact (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hDot)).mp
    (normSqQ_pos_of_nonZero (by rw [hV4x]; exact hV4Nz))

private theorem v4Gram_rank_collapse_pos (r : Nat) (hr : r < 4) (L R : List (List Q))
    (hL : isRectMat 4 r L) (hR : isRectMat 4 r R) :
    Q.lt Q.zero (frobNormSq (matSub v4GramMat (matMulRightT L R))) := by
  let RT := matTranspose r R
  have hRT : isRectMat r 4 RT := matTranspose_rect 4 r R hR
  let us := nullspaceBasis RT (idMat 4)
  have hNull := nullspaceBasis_spec 4 RT (idMat 4) [] hRT.2 (idMat_pairwiseOrtho 4)
    (fun e he => (idMat_isSquare 4).2 e he)
    (fun e he hz => by
      have h0 := q_eqv_trans (idMat_norms_one 4 e he).symm (q_eqv_trans (dotQ_congr hz hz) (dotQ_zero_left (vecZero 4) 4))
      cases h0)
    (fun _ hm => by cases hm)
  have hUsPos : 0 < us.length := by
    have h4 : 4 ≤ us.length + r := by
      have hId4 : (idMat 4).length = 4 := rfl
      rw [hId4] at hNull
      exact Nat.le_trans hNull.1 (Nat.add_le_add_left (hRT.1 ▸ Nat.le_refl _) _)
    cases hus : us with
    | nil =>
      rw [hus] at h4
      change 4 ≤ 0 + r at h4
      rw [Nat.zero_add] at h4
      exact False.elim (Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr h4))
    | cons _ _ => exact Nat.succ_pos _
  cases hus : us with
  | nil => rw [hus] at hUsPos; exact False.elim (Nat.lt_irrefl 0 hUsPos)
  | cons u usTail =>
    have huMem : u ∈ us := by rw [hus]; exact List.Mem.head usTail
    have huLen : u.length = 4 := (hNull.2.2.1 u huMem).1
    have huNz : ¬ vecEqv u (vecZero 4) := (hNull.2.2.1 u huMem).2
    let E := matSub v4GramMat (matMulRightT L R)
    have hM : isRectMat 4 4 (matMulRightT L R) := matMulRightT_isRectMat 4 r 4 L R hL hR
    have hE : isRectMat 4 4 E := matSub_isRectMat 4 4 v4GramMat (matMulRightT L R) v4GramMat_sq hM
    have hBess := frobNormSq_bessel_lower 4 4 E [u] hE ⟨(fun _ hm => by cases hm), trivial⟩
      (fun q hq => by cases hq with | head _ => exact huLen | tail _ hm => cases hm)
      (fun q hq => by cases hq with | head _ => exact huNz | tail _ hm => cases hm)
    have hRTu0 : vecEqv (matVec RT u) (vecZero r) := by
      have hAux : ∀ rows : List (List Q), (∀ w ∈ rows, Q.eqv (dotQ w u) Q.zero) →
          vecEqv (matVec rows u) (vecZero rows.length) := by
        intro rows hrows
        induction rows with
        | nil => trivial
        | cons row rs ihr => exact ⟨hrows row (List.Mem.head rs), ihr (fun w hw => hrows w (List.Mem.tail row hw))⟩
      rw [← hRT.1]
      exact hAux RT (fun w hw => hNull.2.2.2.1 w hw u huMem)
    have hLRu0 : vecEqv (matVec (matMulRightT L R) u) (vecZero 4) := by
      have hEq : matMul 4 L RT = matMulRightT L R := matMul_matTranspose_eq_rightT 4 r L R hR.1 hR.2
      rw [← hEq]
      have h1 := matVec_matMul 4 r 4 L RT hL hRT u huLen
      have h2 := vecEqv_trans h1 (matVec_congr (A := L) hRTu0)
      have h3 : vecEqv (matVec L (vecZero r)) (vecZero 4) := by
        have hAux : ∀ rows : List (List Q), vecEqv (matVec rows (vecZero r)) (vecZero rows.length) := by
          intro rows; induction rows with | nil => trivial | cons row rs ihr => exact ⟨dotQ_zero_right row r, ihr⟩
        rw [← hL.1]; exact hAux L
      exact vecEqv_trans h2 h3
    have hEu : vecEqv (matVec E u) (matVec v4GramMat u) := by
      have hSub := matVec_matSub v4GramMat (matMulRightT L R) u (v4GramMat_sq.1.trans hM.1.symm)
        (fun row hr => (v4GramMat_sq.2 row hr).trans huLen.symm)
        (fun row hr => (hM.2 row hr).trans huLen.symm)
      have hSubR : vecEqv (vecSub (matVec v4GramMat u) (vecZero 4)) (matVec v4GramMat u) := by
        have hAux : ∀ m : Nat, ∀ v : List Q, v.length = m → vecEqv (vecSub v (vecZero m)) v := by
          intro m v hv
          induction v generalizing m with
          | nil => cases hv; trivial
          | cons a vs ihv =>
            cases m with
            | zero => exact False.elim (Nat.noConfusion hv)
            | succ k => exact ⟨q_sub_zero a, ihv k (Nat.succ.inj hv)⟩
        exact hAux 4 (matVec v4GramMat u) (by rw [matVec_length, v4GramMat_sq.1])
      exact vecEqv_trans hSub (vecEqv_trans (vecSub_congr (vecEqv_refl _) hLRu0) hSubR)
    have hVuPos : Q.lt Q.zero (dotQ u (matVec v4GramMat u)) := v4Gram_isSymSPD.2 u huLen huNz
    have hVuNz : ¬ vecEqv (matVec v4GramMat u) (vecZero 4) := by
      intro hz
      have h0 := q_eqv_trans (dotQ_congr (vecEqv_refl u) hz) (dotQ_zero_right u 4)
      exact q_ne_zero_of_pos hVuPos h0
    have hGramPos : Q.lt Q.zero (normSqQ (matVec v4GramMat u)) :=
      normSqQ_pos_of_nonZero (by rw [matVec_length, v4GramMat_sq.1]; exact hVuNz)
    have hUNormPos : Q.lt Q.zero (normSqQ u) :=
      normSqQ_pos_of_nonZero (by rw [huLen]; exact huNz)
    have hEuPos : Q.lt Q.zero (normSqQ (matVec E u)) :=
      (q_lt_congr (q_eqv_refl Q.zero) (dotQ_congr (vecEqv_symm hEu) (vecEqv_symm hEu))).mp hGramPos
    have hTermPos : Q.lt Q.zero (Q.div (normSqQ (matVec E u)) (normSqQ u)) :=
      q_div_pos_of_pos hEuPos hUNormPos
    have hBess1 : Q.eqv (frobBesselSum E [u]) (Q.div (normSqQ (matVec E u)) (normSqQ u)) :=
      q_add_zero _
    exact q_lt_le_trans hTermPos ((q_le_congr hBess1 (q_eqv_refl _)).mp hBess)

private def truncDiagCols : Nat → List Q → List (List Q)
  | _, [] => []
  | 0, _ :: ds => [] :: truncDiagCols 0 ds
  | r + 1, x :: xs => (x :: vecZero r) :: (truncDiagCols r xs).map (fun row => Q.zero :: row)

private theorem truncDiagCols_isRectMat (r : Nat) (d : List Q) :
    isRectMat d.length r (truncDiagCols r d) := by
  induction r generalizing d with
  | zero =>
    induction d with
    | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
    | cons _ ds ih =>
      refine ⟨congrArg Nat.succ ih.1, fun row hrow => ?_⟩
      cases hrow with
      | head _ => rfl
      | tail _ ht => exact ih.2 row ht
  | succ r' ih =>
    cases d with
    | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
    | cons x xs =>
      have ihXs := ih xs
      refine ⟨by change ((truncDiagCols r' xs).map (fun row => Q.zero :: row)).length + 1 = xs.length + 1; rw [list_length_map, ihXs.1], ?_⟩
      intro row hrow
      cases hrow with
      | head _ => change (vecZero r').length + 1 = r' + 1; rw [vecZero_length]
      | tail _ ht =>
        rcases mem_list_map_elim _ (truncDiagCols r' xs) row ht with ⟨orig, horig, rfl⟩
        change orig.length + 1 = r' + 1
        rw [ihXs.2 orig horig]

private def diagPrefix : Nat → List Q → List Q
  | 0, xs => xs.map (fun _ => Q.zero)
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: diagPrefix k xs

private theorem diagPrefix_length (r : Nat) (d : List Q) : (diagPrefix r d).length = d.length := by
  induction r generalizing d with
  | zero => exact list_length_map _ d
  | succ k ih => cases d with | nil => rfl | cons _ ds => change (diagPrefix k ds).length + 1 = ds.length + 1; rw [ih ds]

private theorem tailSumSq_zero_vecEqv_diagPrefix (r : Nat) (d : List Q)
    (hs : isSortedDescNonneg d) (hr : r ≤ d.length) (hz : Q.eqv (tailSumSq r d) Q.zero) :
    vecEqv d (diagPrefix r d) := by
  have hAllZ : ∀ xs : List Q, (∀ x ∈ xs, Q.le Q.zero x) → Q.eqv (sumSqVec xs) Q.zero →
      vecEqv xs (xs.map (fun _ => Q.zero)) := by
    intro xs hnn hsum
    induction xs with
    | nil => trivial
    | cons a as ih =>
      have ha0 : Q.le Q.zero a := hnn a (List.Mem.head as)
      have has0 : ∀ y ∈ as, Q.le Q.zero y := fun y hy => hnn y (List.Mem.tail a hy)
      have hSqGe : Q.le (Q.sq a) (Q.add (Q.sq a) (sumSqVec as)) := by
        have hSumNn : Q.le Q.zero (sumSqVec as) := by
          clear hsum ha0 hnn ih
          induction as with
          | nil => exact q_le_refl Q.zero
          | cons b bs ihb =>
            exact q_add_nonneg (q_sq_nonneg b) (ihb (fun z hz => has0 z (List.Mem.tail b hz)))
        exact (q_le_congr (q_add_zero (Q.sq a)) (q_eqv_refl _)).mp (q_add_le_add (q_le_refl (Q.sq a)) hSumNn)
      have hSqLe0 : Q.le (Q.sq a) Q.zero := q_le_trans hSqGe (q_le_of_eqv hsum)
      have haZ : Q.eqv a Q.zero := by
        cases hEq : Q.beq a Q.zero with
        | true => exact q_eqv_of_beq hEq
        | false =>
          exfalso
          exact q_not_lt_and_ge (q_sq_pos_of_ne_zero (q_neqv_of_beq_false hEq)) hSqLe0
      have hRestZ : Q.eqv (sumSqVec as) Q.zero := by
        have h1 : Q.eqv (Q.sq a) Q.zero := q_eqv_trans (q_mul_congr haZ haZ) (q_mul_zero Q.zero)
        have h2 : Q.eqv (Q.add (Q.sq a) (sumSqVec as)) (sumSqVec as) :=
          q_eqv_trans (q_add_congr h1 (q_eqv_refl _)) (q_zero_add _)
        exact q_eqv_trans (q_eqv_symm h2) hsum
      exact ⟨haZ, ih has0 hRestZ⟩
  rcases sortedDesc_pivot_bounds r d hs hr with ⟨_, _, _, hDropNn⟩
  have hDropZ := hAllZ (listDrop r d) (fun x hx => (hDropNn x hx).1) hz
  have hAux : ∀ k : Nat, ∀ xs : List Q, k ≤ xs.length →
      vecEqv (listDrop k xs) ((listDrop k xs).map (fun _ => Q.zero)) → vecEqv xs (diagPrefix k xs) := by
    intro k
    induction k with
    | zero => intro xs _ h0; exact h0
    | succ k' ih =>
      intro xs hle h0
      cases xs with
      | nil => exact False.elim (Nat.not_lt_zero k' hle)
      | cons a as => exact ⟨q_eqv_refl a, ih as (Nat.le_of_succ_le_succ hle) h0⟩
  exact hAux r d hr hDropZ

private theorem diagMatAux_congr_vecEqv (k : Nat) (d1 d2 : List Q) (hd : vecEqv d1 d2) :
    matEqv (diagMatAux k d1) (diagMatAux k d2) := by
  induction d1 generalizing d2 k with
  | nil => cases d2 with | nil => trivial | cons _ _ => exact False.elim hd
  | cons a1 as1 ih =>
    cases d2 with
    | nil => exact False.elim hd
    | cons a2 as2 =>
      have hPrep : ∀ m : Nat, ∀ u v : List Q, vecEqv u v → vecEqv (prepZeros m u) (prepZeros m v) := by
        intro m
        induction m with
        | zero => intro u v huv; exact huv
        | succ m' ihm => intro u v huv; exact ⟨q_eqv_refl Q.zero, ihm u v huv⟩
      have hLen : as1.length = as2.length := vecEqv_length hd.2
      have hRow : vecEqv (prepZeros k (a1 :: vecZero as1.length)) (prepZeros k (a2 :: vecZero as2.length)) := by
        rw [hLen]
        exact hPrep k (a1 :: vecZero as2.length) (a2 :: vecZero as2.length) ⟨hd.1, vecEqv_refl _⟩
      exact ⟨hRow, ih (k + 1) as2 hd.2⟩

private theorem matMulRightT_truncDiagCols (r : Nat) (d : List Q) :
    matEqv (matMulRightT (truncDiagCols r d) (truncDiagCols r (List.replicate d.length Q.one)))
           (diagMat (diagPrefix r d)) := by
  have hPrepShift : ∀ k : Nat, ∀ xs : List Q,
      matEqv (diagMatAux (k + 1) xs) ((diagMatAux k xs).map (fun row => Q.zero :: row)) := by
    intro k xs
    induction xs generalizing k with
    | nil => trivial
    | cons a as ih => exact ⟨vecEqv_refl _, ih (k + 1)⟩
  have hMain : ∀ r0 : Nat, ∀ ds1 : List Q,
      matEqv (matMulRightT (truncDiagCols r0 ds1) (truncDiagCols r0 (List.replicate ds1.length Q.one)))
             (diagMat (diagPrefix r0 ds1)) := by
    intro r0
    induction r0 with
    | zero =>
      intro ds1
      have hZeroDiag : ∀ k : Nat, ∀ xs : List Q,
          matEqv (matZeroLocal xs.length (k + xs.length)) (diagMatAux k (xs.map (fun _ => Q.zero))) := by
        intro k xs
        induction xs generalizing k with
        | nil => trivial
        | cons _ rest ihr =>
          have hRowZ : vecEqv (vecZero (k + (rest.length + 1))) (prepZeros k (Q.zero :: vecZero rest.length)) := by
            clear ihr
            induction k with
            | zero => rw [Nat.zero_add]; exact ⟨q_eqv_refl Q.zero, vecEqv_refl _⟩
            | succ k' ihk => rw [Nat.succ_add]; exact ⟨q_eqv_refl Q.zero, ihk⟩
          have hSub : matEqv (matZeroLocal rest.length (k + (rest.length + 1))) (diagMatAux (k + 1) (rest.map (fun _ => Q.zero))) := by
            have h1 := ihr (k + 1)
            rw [Nat.add_assoc k 1 rest.length, Nat.add_comm 1 rest.length, ← Nat.add_assoc] at h1
            exact h1
          show matEqv (vecZero (k + (rest.length + 1)) :: matZeroLocal rest.length (k + (rest.length + 1)))
                      (prepZeros k (Q.zero :: vecZero (rest.map (fun _ => Q.zero)).length) :: diagMatAux (k + 1) (rest.map (fun _ => Q.zero)))
          rw [list_length_map]
          exact ⟨hRowZ, hSub⟩
      have hMR : matEqv (matMulRightT (truncDiagCols 0 ds1) (truncDiagCols 0 (List.replicate ds1.length Q.one)))
                        (matZeroLocal ds1.length ds1.length) := by
        have hRow0 : ∀ m : Nat, vecEqv (matVec (truncDiagCols 0 (List.replicate m Q.one)) []) (vecZero m) := by
          intro m; induction m with | zero => trivial | succ m' ihm => exact ⟨q_eqv_refl Q.zero, ihm⟩
        have hAux : ∀ xs : List Q, matEqv (matMulRightT (truncDiagCols 0 xs) (truncDiagCols 0 (List.replicate ds1.length Q.one)))
                                          (matZeroLocal xs.length ds1.length) := by
          intro xs
          induction xs with
          | nil => trivial
          | cons _ rest ihx => exact ⟨hRow0 ds1.length, ihx⟩
        exact hAux ds1
      have hZ0 := hZeroDiag 0 ds1
      rw [Nat.zero_add] at hZ0
      exact matEqv_trans hMR hZ0
    | succ r' ih =>
      intro ds1
      cases ds1 with
      | nil => trivial
      | cons a as =>
        have hCol1 : ∀ row : List Q, row.length = r' →
            Q.eqv (dotQ (Q.zero :: row) (a :: vecZero r')) Q.zero := by
          intro row hrow
          have hZ : Q.eqv (dotQ row (vecZero r')) Q.zero := by rw [← hrow]; exact dotQ_zero_right row row.length
          exact q_eqv_trans (q_add_congr (q_zero_mul a) hZ) (q_zero_add Q.zero)
        have hRow0 : vecEqv (matVec (truncDiagCols (r' + 1) (Q.one :: List.replicate as.length Q.one)) (a :: vecZero r'))
                            (a :: vecZero (diagPrefix r' as).length) := by
          have h0 : Q.eqv (dotQ (Q.one :: vecZero r') (a :: vecZero r')) a := by
            have hDot : Q.eqv (dotQ (Q.one :: vecZero r') (a :: vecZero r')) (Q.add (Q.mul Q.one a) Q.zero) :=
              q_add_congr (q_eqv_refl _) (dotQ_zero_left (vecZero r') r')
            exact q_eqv_trans hDot (q_eqv_trans (q_add_zero _) (q_one_mul a))
          have hTail : vecEqv (matVec ((truncDiagCols r' (List.replicate as.length Q.one)).map (fun row => Q.zero :: row)) (a :: vecZero r'))
                              (vecZero as.length) := by
            have hLen1 := truncDiagCols_isRectMat r' (List.replicate as.length Q.one)
            have hAux : ∀ rs : List (List Q), (∀ row ∈ rs, row.length = r') →
                vecEqv (matVec (rs.map (fun row => Q.zero :: row)) (a :: vecZero r')) (vecZero rs.length) := by
              intro rs hrs
              induction rs with
              | nil => trivial
              | cons row rest ihr =>
                exact ⟨hCol1 row (hrs row (List.Mem.head rest)), ihr (fun w hw => hrs w (List.Mem.tail row hw))⟩
            have hR := hAux (truncDiagCols r' (List.replicate as.length Q.one)) hLen1.2
            rw [hLen1.1, list_length_replicate] at hR
            exact hR
          rw [diagPrefix_length r' as]
          exact ⟨h0, hTail⟩
        have hTailRows : matEqv (matMulRightT ((truncDiagCols r' as).map (fun row => Q.zero :: row))
            (truncDiagCols (r' + 1) (Q.one :: List.replicate as.length Q.one)))
            (diagMatAux 1 (diagPrefix r' as)) := by
          have hIh := ih as
          have hMapRow : ∀ row : List Q, row.length = r' →
              vecEqv (matVec (truncDiagCols (r' + 1) (Q.one :: List.replicate as.length Q.one)) (Q.zero :: row))
                     (Q.zero :: matVec (truncDiagCols r' (List.replicate as.length Q.one)) row) := by
            intro row hrow
            have hFirst : Q.eqv (dotQ (Q.one :: vecZero r') (Q.zero :: row)) Q.zero := by
              have hZ : Q.eqv (dotQ (vecZero r') row) Q.zero := by rw [← hrow]; exact dotQ_zero_left row row.length
              exact q_eqv_trans (q_add_congr (q_mul_zero Q.one) hZ) (q_zero_add Q.zero)
            have hRest : vecEqv (matVec ((truncDiagCols r' (List.replicate as.length Q.one)).map (fun col => Q.zero :: col)) (Q.zero :: row))
                                (matVec (truncDiagCols r' (List.replicate as.length Q.one)) row) := by
              have hAux : ∀ cols : List (List Q),
                  vecEqv (matVec (cols.map (fun col => Q.zero :: col)) (Q.zero :: row)) (matVec cols row) := by
                intro cols
                induction cols with
                | nil => trivial
                | cons c cs ihc =>
                  exact ⟨q_eqv_trans (q_add_congr (q_zero_mul Q.zero) (q_eqv_refl _)) (q_zero_add _), ihc⟩
              exact hAux (truncDiagCols r' (List.replicate as.length Q.one))
            exact ⟨hFirst, hRest⟩
          have hLenL := truncDiagCols_isRectMat r' as
          have hMapAll : ∀ rows : List (List Q), (∀ row ∈ rows, row.length = r') →
              matEqv (matMulRightT (rows.map (fun row => Q.zero :: row)) (truncDiagCols (r' + 1) (Q.one :: List.replicate as.length Q.one)))
                     ((matMulRightT rows (truncDiagCols r' (List.replicate as.length Q.one))).map (fun row => Q.zero :: row)) := by
            intro rows hrs
            induction rows with
            | nil => trivial
            | cons row rest ihr =>
              exact ⟨hMapRow row (hrs row (List.Mem.head rest)), ihr (fun w hw => hrs w (List.Mem.tail row hw))⟩
          have hM1 := hMapAll (truncDiagCols r' as) hLenL.2
          have hMapCongr : ∀ X Y : List (List Q), matEqv X Y → matEqv (X.map (fun row => Q.zero :: row)) (Y.map (fun row => Q.zero :: row)) := by
            intro X
            induction X with
            | nil => intro Y hXY; cases Y with | nil => trivial | cons _ _ => exact False.elim hXY
            | cons x xs ihx =>
              intro Y hXY
              cases Y with
              | nil => exact False.elim hXY
              | cons y ys => exact ⟨⟨q_eqv_refl Q.zero, hXY.1⟩, ihx ys hXY.2⟩
          have hM2 := hMapCongr _ _ hIh
          have hSh := hPrepShift 0 (diagPrefix r' as)
          exact matEqv_trans hM1 (matEqv_trans hM2 (matEqv_symm hSh))
        exact ⟨hRow0, hTailRows⟩
  exact hMain r d

private theorem matTranspose_matMul_rev (m k q : Nat) (B C : List (List Q))
    (hB : isRectMat m k B) (hC : isRectMat k q C) :
    matEqv (matTranspose q (matMul q B C)) (matMul m (matTranspose q C) (matTranspose k B)) := by
  have hT := matTranspose_matMul m k q B C hB hC
  have hInv := matTranspose_invol k B hB.2
  rw [hB.1] at hInv
  unfold matMul
  rw [hInv]
  exact hT

private def appendColMat : List (List Q) → List Q → List (List Q)
  | [], _ => []
  | m :: ms, col =>
    match col with
    | [] => []
    | c :: cs => (m ++ [c]) :: appendColMat ms cs

private theorem appendColMat_isRectMat (n r : Nat) (M : List (List Q)) (col : List Q)
    (hM : isRectMat n r M) (hcol : col.length = n) :
    isRectMat n (r + 1) (appendColMat M col) := by
  rcases hM with ⟨hMl, hMr⟩
  have hAux : ∀ ms : List (List Q), ∀ cs : List Q, ms.length = cs.length → (∀ m ∈ ms, m.length = r) →
      (appendColMat ms cs).length = ms.length ∧ ∀ row ∈ appendColMat ms cs, row.length = r + 1 := by
    intro ms
    induction ms with
    | nil => intro cs hcs _; cases cs with | nil => exact ⟨rfl, fun _ hm => by cases hm⟩ | cons _ _ => exact False.elim (Nat.noConfusion hcs)
    | cons m rest ih =>
      intro cs hcs hm
      cases cs with
      | nil => exact False.elim (Nat.noConfusion hcs)
      | cons c cs' =>
        have ihSub := ih cs' (Nat.succ.inj hcs) (fun x hx => hm x (List.Mem.tail m hx))
        refine ⟨congrArg Nat.succ ihSub.1, fun row hrow => ?_⟩
        cases hrow with
        | head _ => rw [list_length_append, hm m (List.Mem.head rest)]; rfl
        | tail _ ht => exact ihSub.2 row ht
  have hRes := hAux M col (hMl.trans hcol.symm) hMr
  exact ⟨hRes.1.trans hMl, hRes.2⟩

private theorem dotQ_append_singleton (u v : List Q) (a b : Q) (huv : u.length = v.length) :
    Q.eqv (dotQ (u ++ [a]) (v ++ [b])) (Q.add (dotQ u v) (Q.mul a b)) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact q_eqv_trans (q_add_zero (Q.mul a b)) (q_eqv_symm (q_zero_add (Q.mul a b)))
    | cons _ _ => exact False.elim (Nat.noConfusion huv)
  | cons x xs ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion huv)
    | cons y ys =>
      have hRec := ih ys (Nat.succ.inj huv)
      exact q_eqv_trans (q_add_congr (q_eqv_refl (Q.mul x y)) hRec) (q_eqv_symm (q_add_assoc (Q.mul x y) (dotQ xs ys) (Q.mul a b)))

private theorem matMulRightT_appendColMat (n r : Nat) (L R : List (List Q)) (u v : List Q)
    (hL : isRectMat n r L) (hR : isRectMat n r R) (hu : u.length = n) (hv : v.length = n) :
    matEqv (matMulRightT (appendColMat L u) (appendColMat R v)) (matAdd (matMulRightT L R) (outerMat u v)) := by
  have hVec : ∀ lRow : List Q, lRow.length = r → ∀ x : Q,
      vecEqv (matVec (appendColMat R v) (lRow ++ [x])) (vecAdd (matVec R lRow) (vecScale x v)) := by
    intro lRow hlRow x
    have hAux : ∀ rs : List (List Q), ∀ vs : List Q, rs.length = vs.length → (∀ rw ∈ rs, rw.length = r) →
        vecEqv (matVec (appendColMat rs vs) (lRow ++ [x])) (vecAdd (matVec rs lRow) (vecScale x vs)) := by
      intro rs
      induction rs with
      | nil => intro vs hvs _; cases vs with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hvs)
      | cons rw rest ihr =>
        intro vs hvs hrs
        cases vs with
        | nil => exact False.elim (Nat.noConfusion hvs)
        | cons y ys =>
          have hD := dotQ_append_singleton lRow rw x y (hlRow.trans (hrs rw (List.Mem.head rest)).symm)
          have hDotSym : Q.eqv (dotQ (rw ++ [y]) (lRow ++ [x])) (Q.add (dotQ rw lRow) (Q.mul x y)) := by
            have h1 := dotQ_comm (rw ++ [y]) (lRow ++ [x])
            have h2 := q_add_congr (dotQ_comm lRow rw) (q_eqv_refl (Q.mul x y))
            exact q_eqv_trans h1 (q_eqv_trans hD h2)
          exact ⟨hDotSym, ihr ys (Nat.succ.inj hvs) (fun w hw => hrs w (List.Mem.tail rw hw))⟩
    exact hAux R v (hR.1.trans hv.symm) hR.2
  have hAuxL : ∀ ls : List (List Q), ∀ us : List Q, ls.length = us.length → (∀ lw ∈ ls, lw.length = r) →
      matEqv (matMulRightT (appendColMat ls us) (appendColMat R v)) (matAdd (matMulRightT ls R) (outerMat us v)) := by
    intro ls
    induction ls with
    | nil => intro us hus _; cases us with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hus)
    | cons lw rest ihl =>
      intro us hus hls
      cases us with
      | nil => exact False.elim (Nat.noConfusion hus)
      | cons x xs =>
        exact ⟨hVec lw (hls lw (List.Mem.head rest)) x, ihl xs (Nat.succ.inj hus) (fun w hw => hls w (List.Mem.tail lw hw))⟩
  exact hAuxL L u (hL.1.trans hu.symm) hL.2

private theorem outerMat_vecNeg_left (u v : List Q) :
    matEqv (outerMat (vecNeg u) v) (matScale (Q.neg Q.one) (outerMat u v)) := by
  have hRow : ∀ x : Q, ∀ ws : List Q, vecEqv (vecScale (Q.neg x) ws) (vecScale (Q.neg Q.one) (vecScale x ws)) := by
    intro x ws
    induction ws with
    | nil => trivial
    | cons y ys ihy =>
      have hS : Q.eqv (Q.mul (Q.neg x) y) (Q.mul (Q.neg Q.one) (Q.mul x y)) :=
        q_eqv_trans (q_neg_mul x y)
          (q_eqv_symm (q_eqv_trans (q_neg_mul Q.one (Q.mul x y)) (q_neg_congr (q_one_mul (Q.mul x y)))))
      exact ⟨hS, ihy⟩
  induction u with
  | nil => trivial
  | cons x xs ih => exact ⟨hRow x v, ih⟩

private def rank1Col : List Q → List (List Q)
  | [] => []
  | x :: xs => [x] :: rank1Col xs

private theorem rank1Col_isRectMat (u : List Q) : isRectMat u.length 1 (rank1Col u) := by
  induction u with
  | nil => exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons _ xs ih =>
    refine ⟨congrArg Nat.succ ih.1, fun row hrow => ?_⟩
    cases hrow with
    | head _ => rfl
    | tail _ ht => exact ih.2 row ht

private theorem matMulRightT_rank1Col (u v : List Q) :
    matEqv (matMulRightT (rank1Col u) (rank1Col v)) (outerMat u v) := by
  have hRow : ∀ x : Q, ∀ vs : List Q, vecEqv (matVec (rank1Col vs) [x]) (vecScale x vs) := by
    intro x vs
    induction vs with
    | nil => trivial
    | cons y ys ih =>
      have h1 : Q.eqv (Q.add (Q.mul y x) Q.zero) (Q.mul x y) :=
        q_eqv_trans (q_add_zero _) (q_mul_comm y x)
      exact ⟨h1, ih⟩
  induction u with
  | nil => trivial
  | cons x xs ih => exact ⟨hRow x v, ih⟩

-- Theorem 13: Eckart-Young Rank Collapse Witnesses (c*I_n, H_4, H_16, V_4, V_4^T V_4) vs Non-Trivial Exact & GRN Regimes
theorem dca_eckart_young_rank_collapse_and_exact_regime :
    (∀ (n r : Nat) (c : Q) (L R : List (List Q)),
      r ≤ n → Q.le Q.zero c → isRectMat n r L → isRectMat n r R →
      Q.le (Q.mul (Q.ofNat (n - r)) (Q.sq c))
           (frobNormSq (matSub (matScale c (idMat n)) (matMulRightT L R)))) ∧
    (isOrthogonalMat 4 h4NormMat ∧
     ∀ (r : Nat) (L R : List (List Q)), r ≤ 4 → isRectMat 4 r L → isRectMat 4 r R →
       Q.le (Q.ofNat (4 - r)) (frobNormSq (matSub h4NormMat (matMulRightT L R)))) ∧
    (isOrthogonalMat 16 h16NormMat ∧
     ∀ (r : Nat) (L R : List (List Q)), r ≤ 16 → isRectMat 16 r L → isRectMat 16 r R →
       Q.le (Q.ofNat (16 - r)) (frobNormSq (matSub h16NormMat (matMulRightT L R)))) ∧
    (isSquareMat 4 v4Mat ∧ matEqv (matMul 4 v4InvMat v4Mat) (idMat 4) ∧
     (∀ (r : Nat) (L R : List (List Q)), r < 4 → isRectMat 4 r L → isRectMat 4 r R →
       Q.lt Q.zero (frobNormSq (matSub v4Mat (matMulRightT L R)))) ∧
     isSymSPD 4 v4GramMat ∧ matEqv (matMul 4 v4GramInvMat v4GramMat) (idMat 4) ∧
     ∀ (r : Nat) (L R : List (List Q)), r < 4 → isRectMat 4 r L → isRectMat 4 r R →
       Q.lt Q.zero (frobNormSq (matSub v4GramMat (matMulRightT L R)))) ∧
    (∀ (n r : Nat) (U V : List (List Q)) (d : List Q),
      isOrthogonalMat n U → isOrthogonalMat n V → d.length = n → r ≤ n →
      isSortedDescNonneg d → Q.eqv (tailSumSq r d) Q.zero →
      ∃ L' R' : List (List Q), isRectMat n r L' ∧ isRectMat n r R' ∧
        Q.eqv (frobNormSq (matSub (matMul n (matMul n U (diagMat d)) (matTranspose n V)) (matMulRightT L' R'))) Q.zero) ∧
    (∀ (n r : Nat) (c : Q) (u v : List Q) (L R : List (List Q)),
      u.length = n → v.length = n → r + 1 ≤ n → Q.le Q.zero c →
      isRectMat n r L → isRectMat n r R →
      let cId := matScale c (idMat n)
      let A := matAdd cId (outerMat u v)
      let residual := matSub A cId
      (∃ Lg Rg : List (List Q), isRectMat n 1 Lg ∧ isRectMat n 1 Rg ∧
        Q.eqv (frobNormSq (matSub residual (matMulRightT Lg Rg))) Q.zero) ∧
      Q.le (Q.mul (Q.ofNat (n - (r + 1))) (Q.sq c))
           (frobNormSq (matSub A (matMulRightT L R))) ∧
      (r + 1 < n → Q.lt Q.zero c → ∀ bx bm : Q, Q.le Q.zero bx → Q.le Q.zero bm →
        Q.lt (Q.mul (Q.ofNat (2 * n)) (Q.mul (Q.sq bx) (Q.sq bm)))
             (Q.add (Q.mul (Q.ofNat (2 * n)) (Q.mul (Q.sq bx) (Q.sq bm)))
                    (frobNormSq (matSub A (matMulRightT L R)))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r c L R hr hc hL hR
    have hLow := dca_eckart_young_diagonal_lower_bound_universal.2 n r (List.replicate n c) L R
      (list_length_replicate n c) hr (isSortedDescNonneg_replicate n c hc) hL hR
    have hD := diagMat_replicate_scale_eqv n c
    have hSubEq := frobNormSq_congr (matSub_congr hD (matEqv_refl (matMulRightT L R)))
    have hTail := tailSumSq_replicate n r c hr
    exact (q_le_congr hTail hSubEq).mp hLow
  · refine ⟨h4Norm_isOrthogonal, ?_⟩
    intro r L R hr hL hR
    exact eckart_young_orthogonal_unit_lower 4 r h4NormMat L R h4Norm_isOrthogonal hr hL hR
  · refine ⟨h16Norm_isOrthogonal, ?_⟩
    intro r L R hr hL hR
    exact eckart_young_orthogonal_unit_lower 16 r h16NormMat L R h16Norm_isOrthogonal hr hL hR
  · exact ⟨v4Mat_sq, v4_inv_left, fun r L R hr hL hR => v4_rank_collapse_pos r hr L R hL hR,
           v4Gram_isSymSPD, v4Gram_inv_left, fun r L R hr hL hR => v4Gram_rank_collapse_pos r hr L R hL hR⟩
  · intro n r U V d hU hV hd hr hSorted hTailZ
    let L0 := truncDiagCols r d
    let R0 := truncDiagCols r (List.replicate d.length Q.one)
    have hL0 : isRectMat n r L0 := by show isRectMat n r (truncDiagCols r d); rw [← hd]; exact truncDiagCols_isRectMat r d
    have hR0 : isRectMat n r R0 := by
      have ht := truncDiagCols_isRectMat r (List.replicate d.length Q.one)
      exact ⟨by rw [ht.1, list_length_replicate, hd], ht.2⟩
    let L' := matMul r U L0
    let R' := matMul r V R0
    have hL' : isRectMat n r L' := matMul_isRectMat n n r U L0 hU.1 hL0
    have hR' : isRectMat n r R' := matMul_isRectMat n n r V R0 hV.1 hR0
    refine ⟨L', R', hL', hR', ?_⟩
    have hPref := tailSumSq_zero_vecEqv_diagPrefix r d hSorted (hd ▸ hr) hTailZ
    have hDiagPref : matEqv (diagMat d) (diagMat (diagPrefix r d)) := diagMatAux_congr_vecEqv 0 d (diagPrefix r d) hPref
    have hLR0 : matEqv (matMulRightT L0 R0) (diagMat (diagPrefix r d)) := matMulRightT_truncDiagCols r d
    have hDiagEq : matEqv (diagMat d) (matMulRightT L0 R0) := matEqv_trans hDiagPref (matEqv_symm hLR0)
    have hDiagSq : isRectMat n n (diagMat d) := by rw [← hd]; exact diagMat_square d
    have hLR0Sq : isRectMat n n (matMulRightT L0 R0) := matMulRightT_isRectMat n r n L0 R0 hL0 hR0
    have hVT : isRectMat n n (matTranspose n V) := matTranspose_rect n n V hV.1
    have hR'T : isRectMat r n (matTranspose r R') := matTranspose_rect n r R' hR'
    have hR'Eq : matMul n L' (matTranspose r R') = matMulRightT L' R' := matMul_matTranspose_eq_rightT n r L' R' hR'.1 hR'.2
    have hTrR' : matEqv (matTranspose r R') (matMul n (matTranspose r R0) (matTranspose n V)) :=
      matTranspose_matMul_rev n n r V R0 hV.1 hR0
    have hR0T : isRectMat r n (matTranspose r R0) := matTranspose_rect n r R0 hR0
    have hMulR0T : isRectMat r n (matMul n (matTranspose r R0) (matTranspose n V)) :=
      matMul_isRectMat r n n (matTranspose r R0) (matTranspose n V) hR0T hVT
    have hStep1 : matEqv (matMulRightT L' R') (matMul n (matMul r U L0) (matMul n (matTranspose r R0) (matTranspose n V))) := by
      rw [← hR'Eq]
      exact matEqv_congr_matMul_right n L' (matTranspose r R') _ hTrR' hR'T.2 hMulR0T.2
    have hAssoc1 : matEqv (matMul n (matMul r U L0) (matMul n (matTranspose r R0) (matTranspose n V)))
                          (matMul n (matMul n (matMul r U L0) (matTranspose r R0)) (matTranspose n V)) :=
      matEqv_symm (matMul_assoc n r n n (matMul r U L0) (matTranspose r R0) (matTranspose n V) hL' hR0T hVT)
    have hAssoc2 : matEqv (matMul n (matMul r U L0) (matTranspose r R0)) (matMul n U (matMul n L0 (matTranspose r R0))) :=
      matMul_assoc n n r n U L0 (matTranspose r R0) hU.1 hL0 hR0T
    have hL0R0 : matMul n L0 (matTranspose r R0) = matMulRightT L0 R0 :=
      matMul_matTranspose_eq_rightT n r L0 R0 hR0.1 hR0.2
    have hUL0R0 : matEqv (matMul n (matMul r U L0) (matTranspose r R0)) (matMul n U (diagMat d)) := by
      refine matEqv_trans hAssoc2 ?_
      rw [hL0R0]
      exact matEqv_congr_matMul_right n U (matMulRightT L0 R0) (diagMat d) (matEqv_symm hDiagEq) hLR0Sq.2 hDiagSq.2
    have hFull : matEqv (matMulRightT L' R') (matMul n (matMul n U (diagMat d)) (matTranspose n V)) := by
      refine matEqv_trans hStep1 (matEqv_trans hAssoc1 ?_)
      exact matEqv_congr_matMul_left n _ _ (matTranspose n V) hUL0R0
    have hTargetSq : isRectMat n n (matMul n (matMul n U (diagMat d)) (matTranspose n V)) :=
      matMul_isRectMat n n n (matMul n U (diagMat d)) (matTranspose n V) (matMul_isRectMat n n n U (diagMat d) hU.1 hDiagSq) hVT
    have hL'R'Sq : isRectMat n n (matMulRightT L' R') := matMulRightT_isRectMat n r n L' R' hL' hR'
    exact frobNormSq_zero_of_matEqv_zero _ _ (matEqv_symm hFull)
      (hTargetSq.1.trans hL'R'Sq.1.symm) hTargetSq.2 hL'R'Sq.2
  · intro n r c u v L R hu hv hr1 hc hL hR cId A residual
    have hOuterRect : isRectMat n n (outerMat u v) := by
      have hRows : ∀ xs ys : List Q, ∀ row ∈ outerMat xs ys, row.length = ys.length := by
        intro xs ys row hrow
        induction xs with
        | nil => cases hrow
        | cons a as ih =>
          cases hrow with
          | head _ => exact vecScale_length a ys
          | tail _ ht => exact ih ht
      refine ⟨(outerMat_length u v).trans hu, fun row hrow => (hRows u v row hrow).trans hv⟩
    have hcSq : isRectMat n n cId := matScale_isRectMat c n n (idMat n) (idMat_isSquare n)
    have hA_sq : isRectMat n n A :=
      ⟨(matAdd_length cId (outerMat u v) (hcSq.1.trans hOuterRect.1.symm)).trans hcSq.1,
       matAdd_row_length cId (outerMat u v) n hcSq.2 hOuterRect.2⟩
    have hResSq : isRectMat n n residual := matSub_isRectMat n n A cId hA_sq hcSq
    have hLg : isRectMat n 1 (rank1Col u) := by rw [← hu]; exact rank1Col_isRectMat u
    have hRg : isRectMat n 1 (rank1Col v) := by rw [← hv]; exact rank1Col_isRectMat v
    have hLgRgSq : isRectMat n n (matMulRightT (rank1Col u) (rank1Col v)) := matMulRightT_isRectMat n 1 n _ _ hLg hRg
    have hDiffOuter : matEqv residual (outerMat u v) := by
      have hAux : ∀ X Y : List (List Q), X.length = Y.length → (∀ r ∈ X, r.length = n) → (∀ r ∈ Y, r.length = n) →
          matEqv (matSub (matAdd X Y) X) Y := by
        intro X Y hXY hX hY
        induction X generalizing Y with
        | nil => cases Y with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion hXY)
        | cons rx rxs ih =>
          cases Y with
          | nil => exact False.elim (Nat.noConfusion hXY)
          | cons ry rys =>
            have hV : vecEqv (vecSub (vecAdd rx ry) rx) ry := by
              have hLen : rx.length = ry.length := (hX rx (List.Mem.head rxs)).trans (hY ry (List.Mem.head rys)).symm
              have hCanc : ∀ u1 v1 : List Q, u1.length = v1.length → vecEqv (vecSub (vecAdd u1 v1) v1) u1 := by
                intro u1
                induction u1 with
                | nil => intro v1 h0; cases v1 with | nil => trivial | cons _ _ => exact False.elim (Nat.noConfusion h0)
                | cons a as iha =>
                  intro v1 h0
                  cases v1 with
                  | nil => exact False.elim (Nat.noConfusion h0)
                  | cons b bs =>
                    have hScalar : Q.eqv (Q.sub (Q.add a b) b) a := by
                      unfold Q.sub
                      exact q_eqv_trans (q_add_assoc a b (Q.neg b)) (q_eqv_trans (q_add_congr (q_eqv_refl a) (q_add_right_neg b)) (q_add_zero a))
                    exact ⟨hScalar, iha bs (Nat.succ.inj h0)⟩
              exact vecEqv_trans (vecSub_congr (vecAdd_comm rx ry hLen) (vecEqv_refl rx)) (hCanc ry rx hLen.symm)
            exact ⟨hV, ih rys (Nat.succ.inj hXY) (fun r hr => hX r (List.Mem.tail _ hr)) (fun r hr => hY r (List.Mem.tail _ hr))⟩
      exact hAux cId (outerMat u v) (hcSq.1.trans hOuterRect.1.symm) hcSq.2 hOuterRect.2
    have hRank1Err : Q.eqv (frobNormSq (matSub residual (matMulRightT (rank1Col u) (rank1Col v)))) Q.zero :=
      frobNormSq_zero_of_matEqv_zero residual _ (matEqv_trans hDiffOuter (matEqv_symm (matMulRightT_rank1Col u v)))
        (hResSq.1.trans hLgRgSq.1.symm) hResSq.2 hLgRgSq.2
    have hL' : isRectMat n (r + 1) (appendColMat L (vecNeg u)) :=
      appendColMat_isRectMat n r L (vecNeg u) hL ((vecNeg_length u).trans hu)
    have hR' : isRectMat n (r + 1) (appendColMat R v) :=
      appendColMat_isRectMat n r R v hR hv
    have hApp : matEqv (matMulRightT (appendColMat L (vecNeg u)) (appendColMat R v))
                       (matAdd (matMulRightT L R) (outerMat (vecNeg u) v)) :=
      matMulRightT_appendColMat n r L R (vecNeg u) v hL hR ((vecNeg_length u).trans hu) hv
    have hNegOut : matEqv (outerMat (vecNeg u) v) (matScale (Q.neg Q.one) (outerMat u v)) :=
      outerMat_vecNeg_left u v
    have hSubReorder : matEqv (matSub (matAdd cId (outerMat u v)) (matMulRightT L R))
                              (matSub cId (matAdd (matMulRightT L R) (outerMat (vecNeg u) v))) := by
      have hLR : isRectMat n n (matMulRightT L R) := matMulRightT_isRectMat n r n L R hL hR
      have hAux : ∀ X Y Z : List (List Q),
          X.length = Y.length → Y.length = Z.length →
          (∀ w ∈ X, w.length = n) → (∀ w ∈ Y, w.length = n) → (∀ w ∈ Z, w.length = n) →
          matEqv (matSub (matAdd X Y) Z) (matSub X (matAdd Z (matScale (Q.neg Q.one) Y))) := by
        intro X
        induction X with
        | nil =>
          intro Y Z hXY hYZ _ _ _
          cases Y with
          | nil =>
            cases Z with
            | nil => trivial
            | cons _ _ => exact False.elim (Nat.noConfusion hYZ)
          | cons _ _ => exact False.elim (Nat.noConfusion hXY)
        | cons rx rxs ihx =>
          intro Y Z hXY hYZ hX hY hZ
          cases Y with
          | nil => exact False.elim (Nat.noConfusion hXY)
          | cons ry rys =>
            cases Z with
            | nil => exact False.elim (Nat.noConfusion hYZ)
            | cons rz rzs =>
              have hVec : ∀ a b d : List Q, a.length = b.length → b.length = d.length →
                  vecEqv (vecSub (vecAdd a b) d) (vecSub a (vecAdd d (vecScale (Q.neg Q.one) b))) := by
                intro a
                induction a with
                | nil =>
                  intro b d hab hbd
                  cases b with
                  | nil =>
                    cases d with
                    | nil => trivial
                    | cons _ _ => exact False.elim (Nat.noConfusion hbd)
                  | cons _ _ => exact False.elim (Nat.noConfusion hab)
                | cons xa xas iha =>
                  intro b d hab hbd
                  cases b with
                  | nil => exact False.elim (Nat.noConfusion hab)
                  | cons xb xbs =>
                    cases d with
                    | nil => exact False.elim (Nat.noConfusion hbd)
                    | cons xd xds =>
                      have hSc : Q.eqv (Q.sub (Q.add xa xb) xd) (Q.sub xa (Q.add xd (Q.mul (Q.neg Q.one) xb))) := by
                        unfold Q.sub
                        have hNeg : Q.eqv (Q.neg (Q.mul (Q.neg Q.one) xb)) xb := by
                          have h1 := q_neg_congr (q_eqv_trans (q_neg_mul Q.one xb) (q_neg_congr (q_one_mul xb)))
                          exact q_eqv_trans h1 (q_neg_neg xb)
                        have hRhs : Q.eqv (Q.add xa (Q.neg (Q.add xd (Q.mul (Q.neg Q.one) xb))))
                                          (Q.add xa (Q.add (Q.neg xd) xb)) :=
                          q_add_congr (q_eqv_refl xa) (q_eqv_trans (q_neg_add xd _) (q_add_congr (q_eqv_refl (Q.neg xd)) hNeg))
                        have hSw : Q.eqv (Q.add (Q.add xa xb) (Q.neg xd)) (Q.add xa (Q.add (Q.neg xd) xb)) :=
                          q_eqv_trans (q_add_assoc xa xb (Q.neg xd)) (q_add_congr (q_eqv_refl xa) (q_add_comm xb (Q.neg xd)))
                        exact q_eqv_trans hSw (q_eqv_symm hRhs)
                      exact ⟨hSc, iha xbs xds (Nat.succ.inj hab) (Nat.succ.inj hbd)⟩
              have hv := hVec rx ry rz ((hX rx (List.Mem.head rxs)).trans (hY ry (List.Mem.head rys)).symm)
                ((hY ry (List.Mem.head rys)).trans (hZ rz (List.Mem.head rzs)).symm)
              exact ⟨hv, ihx rys rzs (Nat.succ.inj hXY) (Nat.succ.inj hYZ)
                (fun w hw => hX w (List.Mem.tail _ hw)) (fun w hw => hY w (List.Mem.tail _ hw)) (fun w hw => hZ w (List.Mem.tail _ hw))⟩
      have hMain := hAux cId (outerMat u v) (matMulRightT L R) (hcSq.1.trans hOuterRect.1.symm)
        (hOuterRect.1.trans hLR.1.symm) hcSq.2 hOuterRect.2 hLR.2
      have hMatAddCongr : ∀ P Q1 Q2 : List (List Q), matEqv Q1 Q2 → matEqv (matAdd P Q1) (matAdd P Q2) := by
        intro P
        induction P with
        | nil => intro Q1 Q2 _; trivial
        | cons rp rps ihp =>
          intro Q1 Q2 hQ
          cases Q1 with
          | nil => cases Q2 with | nil => trivial | cons _ _ => exact False.elim hQ
          | cons q1 q1s =>
            cases Q2 with
            | nil => exact False.elim hQ
            | cons q2 q2s => exact ⟨vecAdd_congr (vecEqv_refl rp) hQ.1, ihp q1s q2s hQ.2⟩
      exact matEqv_trans hMain (matSub_congr (matEqv_refl cId) (hMatAddCongr (matMulRightT L R) _ _ (matEqv_symm hNegOut)))
    have hLow0 := dca_eckart_young_diagonal_lower_bound_universal.2 n (r + 1) (List.replicate n c)
      (appendColMat L (vecNeg u)) (appendColMat R v) (list_length_replicate n c) hr1 (isSortedDescNonneg_replicate n c hc) hL' hR'
    have hD := diagMat_replicate_scale_eqv n c
    have hSubEq := frobNormSq_congr (matSub_congr hD hApp)
    have hTail := tailSumSq_replicate n (r + 1) c hr1
    have hCIdLow : Q.le (Q.mul (Q.ofNat (n - (r + 1))) (Q.sq c))
                        (frobNormSq (matSub cId (matAdd (matMulRightT L R) (outerMat (vecNeg u) v)))) :=
      (q_le_congr hTail hSubEq).mp hLow0
    have hCollapse : Q.le (Q.mul (Q.ofNat (n - (r + 1))) (Q.sq c)) (frobNormSq (matSub A (matMulRightT L R))) :=
      (q_le_congr (q_eqv_refl _) (frobNormSq_congr (matEqv_symm hSubReorder))).mp hCIdLow
    refine ⟨⟨rank1Col u, rank1Col v, hLg, hRg, hRank1Err⟩, hCollapse, ?_⟩
    intro hr1Lt hcPos bx bm _ _
    have hNSubPos : 0 < n - (r + 1) := by
      have hAux : ∀ a b : Nat, b < a → 0 < a - b := by
        intro a b hab
        induction b generalizing a with
        | zero => exact hab
        | succ k ih =>
          cases a with
          | zero => exact False.elim (Nat.not_lt_zero _ hab)
          | succ m => rw [Nat.succ_sub_succ]; exact ih m (Nat.lt_of_succ_lt_succ hab)
      exact hAux n (r + 1) hr1Lt
    have hNatPos : Q.lt Q.zero (Q.ofNat (n - (r + 1))) := by
      cases hm : n - (r + 1) with
      | zero => rw [hm] at hNSubPos; exact False.elim (Nat.lt_irrefl 0 hNSubPos)
      | succ k => unfold Q.lt Q.zero Q.ofNat Q.den; change 0 * 1 < Int.ofNat (k + 1) * 1; rw [int_zero_mul, int_mul_one]; exact int_lt_of_exists (k := k) (int_zero_add _).symm
    have hTermPos : Q.lt Q.zero (Q.mul (Q.ofNat (n - (r + 1))) (Q.sq c)) :=
      q_mul_pos hNatPos (q_sq_pos_of_ne_zero (q_ne_zero_of_pos hcPos))
    have hErrPos : Q.lt Q.zero (frobNormSq (matSub A (matMulRightT L R))) :=
      q_lt_le_trans hTermPos hCollapse
    let baseRiskSq := Q.mul (Q.ofNat (2 * n)) (Q.mul (Q.sq bx) (Q.sq bm))
    exact (q_lt_congr (q_add_zero baseRiskSq) (q_eqv_refl _)).mp (q_add_le_lt (q_le_refl baseRiskSq) hErrPos)

-- Section 6.4: GRN Excess Risk Compensation (Theorem 14)
private theorem two_dot_le_sum_normSq (u v : List Q) (huv : u.length = v.length) :
    Q.le (Q.mul (Q.ofNat 2) (dotQ u v)) (Q.add (normSqQ u) (normSqQ v)) := by
  have hDiff : Q.le Q.zero (normSqQ (vecSub u v)) := normSqQ_nonneg (vecSub u v)
  have hExp : Q.eqv (normSqQ (vecSub u v)) (Q.sub (Q.add (normSqQ u) (normSqQ v)) (Q.mul (Q.ofNat 2) (dotQ u v))) := by
    have h1 := dotQ_sub_left u v (vecSub u v) huv
    have h2a := dotQ_sub_right u u v huv
    have h2b := dotQ_sub_right v u v huv
    have hSub : Q.eqv (Q.sub (Q.sub (normSqQ u) (dotQ u v)) (Q.sub (dotQ v u) (normSqQ v)))
                      (Q.sub (Q.add (normSqQ u) (normSqQ v)) (Q.mul (Q.ofNat 2) (dotQ u v))) := by
      unfold Q.sub
      have hn := q_neg_add (dotQ v u) (Q.neg (normSqQ v))
      have hvu := dotQ_comm v u
      have hTwo : Q.eqv (Q.add (dotQ u v) (dotQ v u)) (Q.mul (Q.ofNat 2) (dotQ u v)) :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) hvu) (q_eqv_symm (q_two_mul (dotQ u v)))
      exact q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans hn (q_add_congr (q_eqv_refl _) (q_neg_neg _))))
        (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_comm (Q.neg (dotQ v u)) (normSqQ v)))
          (q_eqv_trans (q_add_4 (normSqQ u) (Q.neg (dotQ u v)) (normSqQ v) (Q.neg (dotQ v u)))
            (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_eqv_symm (q_neg_add (dotQ u v) (dotQ v u))) (q_neg_congr hTwo)))))
    exact q_eqv_trans h1 (q_eqv_trans (q_sub_congr h2a h2b) hSub)
  have hGe0 := (q_le_congr (q_eqv_refl Q.zero) hExp).mp hDiff
  have hAdd := q_add_le_add hGe0 (q_le_refl (Q.mul (Q.ofNat 2) (dotQ u v)))
  exact (q_le_congr (q_zero_add _) (q_sub_add_cancel _ _)).mp hAdd

-- Theorem 14: Cleared-Radical GRN-v1/v2/v3 Excess Risk Compensation & xi = 1/5 Uniform Bound
theorem dca_grn_excess_risk_compensation_universal :
    (∀ (u v : List Q), u.length = v.length →
      Q.le (normSqQ (vecAdd u v)) (Q.mul (Q.ofNat 2) (Q.add (normSqQ u) (normSqQ v)))) ∧
    (∀ (n r : Nat) (c bx bm : Q), r < n → Q.lt Q.zero c → Q.le Q.zero bx → Q.le Q.zero bm →
      let baseRiskSq := Q.mul (Q.ofNat (2 * n)) (Q.mul (Q.sq bx) (Q.sq bm))
      let tailFloor := Q.mul (Q.ofNat (n - r)) (Q.sq c)
      Q.lt baseRiskSq (Q.add baseRiskSq tailFloor)) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have h2dot := two_dot_le_sum_normSq u v huv
    have hExp : Q.eqv (normSqQ (vecAdd u v)) (Q.add (Q.add (normSqQ u) (normSqQ v)) (Q.mul (Q.ofNat 2) (dotQ u v))) := by
      have h1 := dotQ_add_left u v (vecAdd u v) huv
      have h2a := dotQ_add_right u u v huv
      have h2b := dotQ_add_right v u v huv
      have hTwo : Q.eqv (Q.add (dotQ u v) (dotQ v u)) (Q.mul (Q.ofNat 2) (dotQ u v)) :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) (dotQ_comm v u)) (q_eqv_symm (q_two_mul (dotQ u v)))
      have hSum := q_eqv_trans h1 (q_add_congr h2a h2b)
      have hSwap : Q.eqv (Q.add (Q.add (normSqQ u) (dotQ u v)) (Q.add (dotQ v u) (normSqQ v)))
                         (Q.add (Q.add (normSqQ u) (normSqQ v)) (Q.add (dotQ u v) (dotQ v u))) :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_comm (dotQ v u) (normSqQ v)))
          (q_add_4 (normSqQ u) (dotQ u v) (normSqQ v) (dotQ v u))
      exact q_eqv_trans (q_eqv_trans hSum hSwap) (q_add_congr (q_eqv_refl _) hTwo)
    have hLeSum := q_add_le_add (q_le_refl (Q.add (normSqQ u) (normSqQ v))) h2dot
    have hTwoSum := q_eqv_symm (q_two_mul (Q.add (normSqQ u) (normSqQ v)))
    exact (q_le_congr (q_eqv_symm hExp) hTwoSum).mp hLeSum
  · intro n r c _ _ hr hcPos _ _ baseRiskSq tailFloor
    have hSubPos : 0 < n - r := by
      have hAux : ∀ a b : Nat, b < a → 0 < a - b := by
        intro a b hab
        induction b generalizing a with
        | zero => exact hab
        | succ k ih =>
          cases a with
          | zero => exact False.elim (Nat.not_lt_zero (k + 1) hab)
          | succ m => rw [Nat.succ_sub_succ m k]; exact ih m (Nat.lt_of_succ_lt_succ hab)
      exact hAux n r hr
    have hNPos : Q.lt Q.zero (Q.ofNat (n - r)) := by
      cases hm : n - r with
      | zero => rw [hm] at hSubPos; exact False.elim (Nat.lt_irrefl 0 hSubPos)
      | succ k => unfold Q.lt Q.zero Q.ofNat Q.den; change 0 * 1 < Int.ofNat (k + 1) * 1; rw [int_zero_mul, int_mul_one]; exact int_lt_of_exists (k := k) (int_zero_add _).symm
    have hTailPos : Q.lt Q.zero tailFloor :=
      q_mul_pos hNPos (q_sq_pos_of_ne_zero (q_ne_zero_of_pos hcPos))
    exact (q_lt_congr (q_add_zero baseRiskSq) (q_eqv_refl _)).mp (q_add_le_lt (q_le_refl baseRiskSq) hTailPos)

-- Section 6.5: Lemma C.1 Iso-Parameter Rank Deficit Bounds (Theorem 15)
-- Theorem 15: Universal Exact Iso-Parameter Rank Deficit 2*d*r' + T'(T'-1)/2 = 2*d*r* => r' < r*
theorem dca_lemma_c1_iso_parameter_rank_bounds_universal :
    ∀ (d rStar TPrime : Nat) (rPrime : Q),
      0 < d → 2 ≤ TPrime →
      Q.eqv (Q.add (Q.mul (Q.ofNat (2 * d)) rPrime) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2)))
            (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) →
      Q.eqv rPrime (Q.sub (Q.ofNat rStar) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat (4 * d)))) ∧
      Q.lt rPrime (Q.ofNat rStar) ∧
      Q.lt (Q.mul (Q.ofNat (2 * d)) rPrime) (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) := by
  intro d rStar TPrime rPrime hd hT hIso
    have h2dPos : Q.lt Q.zero (Q.ofNat (2 * d)) := by
      have hm : 0 < 2 * d := Nat.mul_pos (by decide) hd
      cases h2 : 2 * d with
      | zero => rw [h2] at hm; exact False.elim (Nat.lt_irrefl 0 hm)
      | succ m => unfold Q.lt Q.zero Q.ofNat Q.den; change 0 * 1 < Int.ofNat (m + 1) * 1; rw [int_zero_mul, int_mul_one]; exact int_lt_of_exists (k := m) (int_zero_add _).symm
    have h2dNz : ¬ Q.eqv (Q.ofNat (2 * d)) Q.zero := q_ne_zero_of_pos h2dPos
    have hAttPos : Q.lt Q.zero (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2)) := by
      have hTPos : 0 < TPrime * (TPrime - 1) := by
        cases TPrime with
        | zero => exact False.elim (Nat.not_lt_zero 1 hT)
        | succ m =>
          cases m with
          | zero => exact False.elim (Nat.lt_irrefl 1 hT)
          | succ j => exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos j)
      have hNumPos : Q.lt Q.zero (Q.ofNat (TPrime * (TPrime - 1))) := by
        cases hp : TPrime * (TPrime - 1) with
        | zero => rw [hp] at hTPos; exact False.elim (Nat.lt_irrefl 0 hTPos)
        | succ m => unfold Q.lt Q.zero Q.ofNat Q.den; change 0 * 1 < Int.ofNat (m + 1) * 1; rw [int_zero_mul, int_mul_one]; exact int_lt_of_exists (k := m) (int_zero_add _).symm
      exact q_div_pos_of_pos hNumPos (by decide)
    have hStrictMul : Q.lt (Q.mul (Q.ofNat (2 * d)) rPrime) (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) := by
      have h1 := (q_lt_congr (q_add_zero _) (q_eqv_refl _)).mp (q_add_le_lt (q_le_refl (Q.mul (Q.ofNat (2 * d)) rPrime)) hAttPos)
      exact (q_lt_congr (q_eqv_refl _) hIso).mp h1
    have hStrictR : Q.lt rPrime (Q.ofNat rStar) := by
      have hMulInv := q_mul_lt_mul_of_pos_left (q_inv_pos_of_pos h2dPos) hStrictMul
      have hLeft : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) rPrime)) rPrime :=
        q_eqv_trans (q_eqv_symm (q_mul_assoc _ _ _))
          (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel h2dNz)) (q_eqv_refl _)) (q_one_mul _))
      have hRight : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar))) (Q.ofNat rStar) :=
        q_eqv_trans (q_eqv_symm (q_mul_assoc _ _ _))
          (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel h2dNz)) (q_eqv_refl _)) (q_one_mul _))
      exact (q_lt_congr hLeft hRight).mp hMulInv
    have hSolved : Q.eqv rPrime (Q.sub (Q.ofNat rStar) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat (4 * d)))) := by
      have hIsoDiff : Q.eqv (Q.mul (Q.ofNat (2 * d)) rPrime)
                            (Q.sub (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2))) :=
        q_eqv_trans (q_eqv_symm (q_add_zero _))
          (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_add_right_neg (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2)))))
            (q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _)) (q_sub_congr hIso (q_eqv_refl _))))
      have hDiv : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) rPrime))
                        (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.sub (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2)))) :=
        q_mul_congr (q_eqv_refl _) hIsoDiff
      have hLclean : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) rPrime)) rPrime :=
        q_eqv_trans (q_eqv_symm (q_mul_assoc _ _ _))
          (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel h2dNz)) (q_eqv_refl _)) (q_one_mul _))
      have hR1 := q_mul_sub (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar)) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2))
      have hR1a : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.mul (Q.ofNat (2 * d)) (Q.ofNat rStar))) (Q.ofNat rStar) :=
        q_eqv_trans (q_eqv_symm (q_mul_assoc _ _ _))
          (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel h2dNz)) (q_eqv_refl _)) (q_one_mul _))
      have h2_inv : Q.eqv (Q.mul (Q.ofNat (2 * d)) (Q.ofNat 2)) (Q.ofNat (4 * d)) := by
        unfold Q.eqv Q.mul Q.ofNat Q.den
        change (Int.ofNat (2 * d) * Int.ofNat 2) * 1 = Int.ofNat (4 * d) * 1
        rw [int_mul_one, int_mul_one]
        change Int.ofNat (2 * d * 2) = Int.ofNat (4 * d)
        exact congrArg Int.ofNat (nat_mul_right_comm 2 d 2)
      have h4dNz : ¬ Q.eqv (Q.ofNat (4 * d)) Q.zero := by
        intro h0
        unfold Q.eqv Q.ofNat Q.zero Q.den at h0
        cases h4 : 4 * d with
        | zero =>
          have : 0 < 4 * d := Nat.mul_pos (by decide) hd
          rw [h4] at this; exact Nat.lt_irrefl 0 this
        | succ k => rw [h4] at h0; cases h0
      have hInvMul : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2))) (Q.inv (Q.ofNat (4 * d))) := by
        have hEq1 : Q.eqv (Q.mul (Q.ofNat (4 * d)) (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2)))) Q.one :=
          q_eqv_trans (q_mul_congr (q_eqv_symm h2_inv) (q_eqv_refl _))
            (q_eqv_trans (q_mul_4 (Q.ofNat (2 * d)) (Q.ofNat 2) (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2)))
              (q_eqv_trans (q_mul_congr (q_mul_inv_cancel h2dNz) (q_mul_inv_cancel (by decide))) (q_one_mul Q.one)))
        have h2 : Q.eqv (Q.mul (Q.inv (Q.ofNat (4 * d))) (Q.mul (Q.ofNat (4 * d)) (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2)))))
                        (Q.mul (Q.inv (Q.ofNat (4 * d))) Q.one) :=
          q_mul_congr (q_eqv_refl (Q.inv (Q.ofNat (4 * d)))) hEq1
        have hLHS : Q.eqv (Q.mul (Q.inv (Q.ofNat (4 * d))) (Q.mul (Q.ofNat (4 * d)) (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2)))))
                          (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.inv (Q.ofNat 2))) :=
          q_eqv_trans (q_eqv_symm (q_mul_assoc _ _ _))
            (q_eqv_trans (q_mul_congr (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel h4dNz)) (q_eqv_refl _)) (q_one_mul _))
        exact q_eqv_trans (q_eqv_symm hLHS) (q_eqv_trans h2 (q_mul_one _))
      have hR1b : Q.eqv (Q.mul (Q.inv (Q.ofNat (2 * d))) (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat 2)))
                        (Q.div (Q.ofNat (TPrime * (TPrime - 1))) (Q.ofNat (4 * d))) := by
        unfold Q.div
        exact q_eqv_trans (q_mul_left_comm (Q.inv (Q.ofNat (2 * d))) (Q.ofNat (TPrime * (TPrime - 1))) (Q.inv (Q.ofNat 2)))
          (q_mul_congr (q_eqv_refl _) hInvMul)
      exact q_eqv_trans (q_eqv_symm hLclean) (q_eqv_trans hDiv (q_eqv_trans hR1 (q_sub_congr hR1a hR1b)))
    exact ⟨hSolved, hStrictR, hStrictMul⟩

-- Section 6.6: k-DCA Sliding Stack Compression (Theorem 4.3) & Prop 4.4 Bias-Variance Tradeoff (Theorem 16)
private def kdcaPush (cap : Nat) (st : List Q) (y : Q) : List Q :=
  listTake cap (y :: st)

private theorem listTake_length_le (k : Nat) (l : List Q) : (listTake k l).length ≤ k := by
  induction k generalizing l with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    cases l with
    | nil => exact Nat.zero_le (j + 1)
    | cons _ xs => exact Nat.succ_le_succ (ih xs)

private theorem kdcaPush_length_le (cap : Nat) (st : List Q) (y : Q) :
    (kdcaPush cap st y).length ≤ cap :=
  listTake_length_le cap (y :: st)

private def kdcaRun (cap : Nat) : List Q → List Q → List Q
  | st, [] => st
  | st, y :: ys => kdcaRun cap (kdcaPush cap st y) ys

private theorem kdcaRun_length_le (cap : Nat) (st ys : List Q) (h : st.length ≤ cap) :
    (kdcaRun cap st ys).length ≤ cap := by
  induction ys generalizing st with
  | nil => exact h
  | cons y rest ih => exact ih (kdcaPush cap st y) (kdcaPush_length_le cap st y)

private def revVec : List Q → List Q
  | [] => []
  | a :: xs => revVec xs ++ [a]

private theorem listTake_idem (k : Nat) (l : List Q) : listTake k (listTake k l) = listTake k l := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons a xs =>
      change a :: listTake j (listTake j xs) = a :: listTake j xs
      rw [ih xs]

private theorem listTake_append_listTake (k : Nat) (l1 l2 : List Q) :
    listTake k (l1 ++ listTake k l2) = listTake k (l1 ++ l2) := by
  induction k generalizing l1 l2 with
  | zero => rfl
  | succ j ih =>
    cases l1 with
    | nil => exact listTake_idem (j + 1) l2
    | cons a xs =>
      change a :: listTake j (xs ++ listTake (j + 1) l2) = a :: listTake j (xs ++ l2)
      have hSub : ∀ t m : Nat, t ≤ m → ∀ x1 x2 : List Q,
          listTake t (x1 ++ listTake m x2) = listTake t (x1 ++ x2) := by
        intro t
        induction t with
        | zero => intro _ _ _ _; rfl
        | succ t' iht' =>
          intro m htm x1 x2
          cases x1 with
          | nil =>
            cases m with
            | zero => exact False.elim (Nat.not_lt_zero t' htm)
            | succ m' =>
              cases x2 with
              | nil => rfl
              | cons b bs =>
                change b :: listTake t' (listTake m' bs) = b :: listTake t' bs
                have hOne := iht' m' (Nat.le_of_succ_le_succ htm) [] bs
                exact congrArg (List.cons b) hOne
          | cons b bs =>
            change b :: listTake t' (bs ++ listTake m x2) = b :: listTake t' (bs ++ x2)
            exact congrArg (List.cons b) (iht' m (Nat.le_trans (Nat.le_succ t') htm) bs x2)
      exact congrArg (List.cons a) (hSub j (j + 1) (Nat.le_succ j) xs l2)

private theorem kdcaRun_empty_eq_take_revVec (cap : Nat) (ys : List Q) :
    kdcaRun cap [] ys = listTake cap (revVec ys) := by
  have hInv : ∀ rest acc : List Q, acc.length ≤ cap →
      kdcaRun cap acc rest = listTake cap (revVec rest ++ acc) := by
    intro rest
    induction rest with
    | nil =>
      intro acc hacc
      have hId : ∀ k : Nat, ∀ l : List Q, l.length ≤ k → listTake k l = l := by
        intro k
        induction k with
        | zero => intro l hl; cases l with | nil => rfl | cons _ _ => exact False.elim (Nat.not_lt_zero _ hl)
        | succ j ih => intro l hl; cases l with | nil => rfl | cons a xs => change a :: listTake j xs = a :: xs; rw [ih xs (Nat.le_of_succ_le_succ hl)]
      change acc = listTake cap ([] ++ acc)
      exact (hId cap acc hacc).symm
    | cons y rest' ih =>
      intro acc _
      have hStep := ih (kdcaPush cap acc y) (kdcaPush_length_le cap acc y)
      change kdcaRun cap (kdcaPush cap acc y) rest' = listTake cap ((revVec rest' ++ [y]) ++ acc)
      rw [hStep]
      unfold kdcaPush
      rw [listTake_append_listTake]
      have hAssoc : revVec rest' ++ (y :: acc) = (revVec rest' ++ [y]) ++ acc := by
        induction (revVec rest') with
        | nil => rfl
        | cons z zs ihz => change z :: (zs ++ (y :: acc)) = z :: ((zs ++ [y]) ++ acc); rw [ihz]
      rw [hAssoc]
  have h0 := hInv ys [] (Nat.zero_le cap)
  have hAppNil : ∀ l : List Q, l ++ [] = l := by
    intro l; induction l with | nil => rfl | cons a xs ih => change a :: (xs ++ []) = a :: xs; rw [ih]
  rw [hAppNil] at h0
  exact h0

private def vecGetQ : List Q → Nat → Q
  | [], 0 => Q.zero
  | [], _ + 1 => Q.zero
  | a :: _, 0 => a
  | _ :: xs, k + 1 => vecGetQ xs k

private theorem listDrop_succ_eq_cons (r : Nat) (d : List Q) (hr : r < d.length) :
    Q.eqv (tailSumSq r d) (Q.add (Q.sq (vecGetQ d r)) (tailSumSq (r + 1) d)) := by
  have hAux : ∀ k : Nat, ∀ xs : List Q, k < xs.length →
      listDrop k xs = vecGetQ xs k :: listDrop (k + 1) xs := by
    intro k
    induction k with
    | zero =>
      intro xs hxs
      cases xs with
      | nil => exact False.elim (Nat.not_lt_zero 0 hxs)
      | cons a rest => rfl
    | succ j ih =>
      intro xs hxs
      cases xs with
      | nil => exact False.elim (Nat.not_lt_zero _ hxs)
      | cons _ rest => exact ih rest (Nat.lt_of_succ_lt_succ hxs)
  unfold tailSumSq sumSqVec
  rw [hAux r d hr]
  exact q_eqv_refl _

-- Theorem 16: Universal k-DCA Bounded-Stack Length Invariant & Prop 4.4 Bias-Variance Tradeoff
theorem dca_theorem_4_3_and_prop_4_4_tradeoff_universal :
    (∀ (k : Nat) (ys : List Q),
      (kdcaRun (k + 2) [] ys).length ≤ k + 2 ∧
      kdcaRun (k + 2) [] ys = listTake (k + 2) (revVec ys)) ∧
    (∀ (ys : List Q), (kdcaRun kdcaStackSlots [] ys).length ≤ kdcaStackSlots) ∧
    (∀ (n r : Nat) (d : List Q) (sigmaSq : Q),
      r < n → d.length = n →
      let riskR := Q.add (tailSumSq r d) (Q.mul (Q.ofNat r) sigmaSq)
      let riskSucc := Q.add (tailSumSq (r + 1) d) (Q.mul (Q.ofNat (r + 1)) sigmaSq)
      (Q.lt riskSucc riskR ↔ Q.lt sigmaSq (Q.sq (vecGetQ d r)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k ys
    exact ⟨kdcaRun_length_le (k + 2) [] ys (Nat.zero_le (k + 2)), kdcaRun_empty_eq_take_revVec (k + 2) ys⟩
  · intro ys
    exact kdcaRun_length_le kdcaStackSlots [] ys (Nat.zero_le kdcaStackSlots)
  · intro n r d sigmaSq hr hd riskR riskSucc
    have hDrop := listDrop_succ_eq_cons r d (hd ▸ hr)
    have hMul : Q.eqv (Q.mul (Q.ofNat (r + 1)) sigmaSq) (Q.add (Q.mul (Q.ofNat r) sigmaSq) sigmaSq) := by
      have h1 : Q.eqv (Q.ofNat (r + 1)) (Q.add (Q.ofNat r) Q.one) :=
        q_eqv_trans (q_eqv_symm (q_one_add_ofNat r)) (q_add_comm Q.one (Q.ofNat r))
      exact q_eqv_trans (q_mul_congr h1 (q_eqv_refl sigmaSq))
        (q_eqv_trans (q_add_mul (Q.ofNat r) Q.one sigmaSq) (q_add_congr (q_eqv_refl _) (q_one_mul sigmaSq)))
    have hRiskR : Q.eqv riskR (Q.add (Q.add (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq)) (Q.sq (vecGetQ d r))) := by
      have h1 := q_add_congr hDrop (q_eqv_refl (Q.mul (Q.ofNat r) sigmaSq))
      have h2 := q_eqv_trans h1 (q_add_assoc (Q.sq (vecGetQ d r)) (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq))
      have h3 := q_eqv_trans h2 (q_add_comm (Q.sq (vecGetQ d r)) (Q.add (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq)))
      exact h3
    have hRiskS : Q.eqv riskSucc (Q.add (Q.add (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq)) sigmaSq) :=
      q_eqv_trans (q_add_congr (q_eqv_refl _) hMul)
        (q_eqv_symm (q_add_assoc (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq) sigmaSq))
    have hCancel : ∀ (a b c : Q), (Q.lt (Q.add a b) (Q.add a c) ↔ Q.lt b c) := by
      intro a b c
      constructor
      · intro h
        have h1 := (@q_lt_sub_iff (Q.add a b) (Q.add a c)).mp h
        have hDiff : Q.eqv (Q.sub (Q.add a c) (Q.add a b)) (Q.sub c b) := by
          unfold Q.sub
          have hn := q_neg_add a b
          exact q_eqv_trans (q_add_congr (q_eqv_refl _) hn)
            (q_eqv_trans (q_add_4 a c (Q.neg a) (Q.neg b))
              (q_eqv_trans (q_add_congr (q_add_right_neg a) (q_eqv_refl _)) (q_zero_add (Q.add c (Q.neg b)))))
        exact (@q_lt_sub_iff b c).mpr ((q_lt_congr (q_eqv_refl Q.zero) hDiff).mp h1)
      · intro h
        have h1 := (@q_lt_sub_iff b c).mp h
        have hDiff : Q.eqv (Q.sub c b) (Q.sub (Q.add a c) (Q.add a b)) := by
          unfold Q.sub
          have hn := q_neg_add a b
          exact q_eqv_symm (q_eqv_trans (q_add_congr (q_eqv_refl _) hn)
            (q_eqv_trans (q_add_4 a c (Q.neg a) (Q.neg b))
              (q_eqv_trans (q_add_congr (q_add_right_neg a) (q_eqv_refl _)) (q_zero_add (Q.add c (Q.neg b))))))
        exact (@q_lt_sub_iff (Q.add a b) (Q.add a c)).mpr ((q_lt_congr (q_eqv_refl Q.zero) hDiff).mp h1)
    exact (q_lt_congr hRiskS hRiskR).trans (hCancel (Q.add (tailSumSq (r + 1) d) (Q.mul (Q.ofNat r) sigmaSq)) sigmaSq (Q.sq (vecGetQ d r)))

-- ===========================================================================
-- Section 7: Pillar 3 Cross-Pollination Bridges (Theorems 17 - 20)
-- ===========================================================================

-- Section 7.1: CUES Whitened Gram & 1/D-Floored ActGram-EF Equivalence (Theorem 17)
private theorem vecEqv_to_vecEqvB (u v : List Q) (h : vecEqv u v) : vecEqvB u v = true := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => exact False.elim h
  | cons a xs ih =>
    cases v with
    | nil => exact False.elim h
    | cons b ys =>
      unfold vecEqvB
      have hb : Q.beq a b = true := (dec_eq_true_iff _ _).mpr h.1
      rw [hb]
      exact ih ys h.2

private theorem q_lt_irrefl (a : Q) (h : Q.lt a a) : False :=
  q_not_lt_and_ge h (q_le_refl a)

private theorem isSymSPD_to_isSymPSD (n : Nat) (A : List (List Q)) (hA : isSymSPD n A) :
    isSymPSD n A := by
  refine ⟨hA.1, ?_⟩
  intro x hx
  cases hzB : vecEqvB x (vecZero n) with
  | true =>
    have hz : vecEqv x (vecZero n) := vecEqvB_true_iff x (vecZero n) hzB
    have h0 : Q.eqv (dotQ x (matVec A x)) Q.zero :=
      q_eqv_trans (dotQ_congr hz (vecEqv_refl _)) (dotQ_zero_left (matVec A x) n)
    exact q_le_of_eqv (q_eqv_symm h0)
  | false =>
    have hnz : ¬ vecEqv x (vecZero n) := by
      intro hze
      have hT : vecEqvB x (vecZero n) = true := vecEqv_to_vecEqvB x (vecZero n) hze
      rw [hT] at hzB
      cases hzB
    exact q_le_of_lt (hA.2 x hx hnz)

private theorem matAdd_psd_spd_isSymSPD (n : Nat) (A B : List (List Q))
    (hA : isSymPSD n A) (hB : isSymSPD n B) : isSymSPD n (matAdd A B) := by
  have hBpsd : isSymPSD n B := isSymSPD_to_isSymPSD n B hB
  have hSumPSD := matAdd_isSymPSD n A B hA hBpsd
  refine ⟨hSumPSD.1, ?_⟩
  intro x hx hnz
  have hlen : A.length = B.length := hA.1.1.1.trans hB.1.1.1.symm
  have hrA : ∀ r ∈ A, r.length = x.length := fun r hr => (hA.1.1.2 r hr).trans hx.symm
  have hrB : ∀ r ∈ B, r.length = x.length := fun r hr => (hB.1.1.2 r hr).trans hx.symm
  have hmvLen : (matVec A x).length = (matVec B x).length := by rw [matVec_length, matVec_length, hlen]
  have hL := q_eqv_trans (dotQ_congr (vecEqv_refl x) (matVec_matAdd A B x hlen hrA hrB))
                         (dotQ_add_right x (matVec A x) (matVec B x) hmvLen)
  exact (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm hL)).mp (q_add_le_lt (hA.2 x hx) (hB.2 x hx hnz))

private theorem matScale_isSymSPD (n : Nat) (c : Q) (A : List (List Q))
    (hc : Q.lt Q.zero c) (hA : isSymSPD n A) : isSymSPD n (matScale c A) := by
  have hPSD := matScale_isSymPSD n c A (q_le_of_lt hc) (isSymSPD_to_isSymPSD n A hA)
  refine ⟨hPSD.1, ?_⟩
  intro x hx hnz
  have h1 := q_eqv_trans (dotQ_congr (vecEqv_refl x) (matVec_matScale c A x))
                         (dotQ_scale_right c x (matVec A x))
  exact (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm h1)).mp (q_mul_pos hc (hA.2 x hx hnz))

private theorem isSymSPD_congr (n : Nat) (A B : List (List Q))
    (_hASq : isSquareMat n A) (hBSq : isSquareMat n B) (hAB : matEqv A B) (hA : isSymSPD n A) :
    isSymSPD n B := by
  refine ⟨⟨hBSq, ?_⟩, ?_⟩
  · intro x y hx hy
    have h1 := dotQ_congr (vecEqv_refl x) (vecEqv_symm (matEqv_congr_matVec hAB y))
    have h2 := dotQ_congr (matEqv_congr_matVec hAB x) (vecEqv_refl y)
    exact q_eqv_trans h1 (q_eqv_trans (hA.1.2 x y hx hy) h2)
  · intro x hx hnz
    have h1 := dotQ_congr (vecEqv_refl x) (matEqv_congr_matVec hAB x)
    exact (q_lt_congr (q_eqv_refl Q.zero) h1).mp (hA.2 x hx hnz)

private theorem isSymSPD_add_ridge (n : Nat) (H : List (List Q)) (lam : Q)
    (hH : isSymPSD n H) (hlam : Q.lt Q.zero lam) :
    isSymSPD n (matAdd H (matScale lam (idMat n))) := by
  have hPosGen : ∀ m : Nat, ∀ c ∈ List.replicate m lam, Q.lt Q.zero c := by
    intro m c hc
    induction m with
    | zero => cases hc
    | succ k ih =>
      cases hc with
      | head _ => exact hlam
      | tail _ ht => exact ih ht
  have hDiag : isSymSPD n (diagMat (List.replicate n lam)) := by
    have h0 := diagMat_isSymSPD (List.replicate n lam) (hPosGen n)
    rw [list_length_replicate] at h0
    exact h0
  have hDiagEqv : matEqv (diagMat (List.replicate n lam)) (matScale lam (idMat n)) :=
    diagMat_replicate_scale_eqv n lam
  have hDiagSq : isSquareMat n (diagMat (List.replicate n lam)) := by
    have hs := diagMat_square (List.replicate n lam)
    rw [list_length_replicate] at hs
    exact hs
  have hScaleIdSq : isSquareMat n (matScale lam (idMat n)) :=
    matScale_isRectMat lam n n (idMat n) (idMat_isSquare n)
  exact matAdd_psd_spd_isSymSPD n H (matScale lam (idMat n)) hH
    (isSymSPD_congr n (diagMat (List.replicate n lam)) (matScale lam (idMat n)) hDiagSq hScaleIdSq hDiagEqv hDiag)

private theorem vecAdd_zero_right (v : List Q) (n : Nat) (hv : v.length = n) :
    vecEqv (vecAdd v (vecZero n)) v := by
  induction v generalizing n with
  | nil => cases hv; trivial
  | cons a as ih =>
    cases n with
    | zero => exact False.elim (Nat.noConfusion hv)
    | succ k => exact ⟨q_add_zero a, ih k (Nat.succ.inj hv)⟩

private theorem vecSub_zero_right (v : List Q) (n : Nat) (hv : v.length = n) :
    vecEqv (vecSub v (vecZero n)) v := by
  induction v generalizing n with
  | nil => cases hv; trivial
  | cons a as ih =>
    cases n with
    | zero => exact False.elim (Nat.noConfusion hv)
    | succ k => exact ⟨q_add_zero a, ih k (Nat.succ.inj hv)⟩

private theorem vecScale_mul_assoc (c d : Q) (v : List Q) :
    vecEqv (vecScale c (vecScale d v)) (vecScale (Q.mul c d) v) := by
  induction v with
  | nil => trivial
  | cons a as ih => exact ⟨q_eqv_symm (q_mul_assoc c d a), ih⟩

private theorem vecEqv_of_forall_dotQ_eq (n : Nat) (u v : List Q) (hu : u.length = n) (hv : v.length = n)
    (hdot : ∀ x : List Q, x.length = n → Q.eqv (dotQ x u) (dotQ x v)) : vecEqv u v := by
  let d := vecSub u v
  have hdLen : d.length = n := by rw [vecSub_length u v (hu.trans hv.symm), hu]
  have hdd0 : Q.eqv (normSqQ d) Q.zero := by
    have h1 := dotQ_sub_right d u v (hu.trans hv.symm)
    have hSub : Q.eqv (Q.sub (dotQ d u) (dotQ d v)) Q.zero :=
      q_eqv_trans (q_sub_congr (hdot d hdLen) (q_eqv_refl (dotQ d v))) (q_add_right_neg (dotQ d v))
    exact q_eqv_trans h1 hSub
  cases hzb : vecEqvB d (vecZero d.length) with
  | true =>
    have hdz : vecEqv d (vecZero n) := by
      have h0 := vecEqvB_true_iff d (vecZero d.length) hzb
      rw [hdLen] at h0
      exact h0
    have h1 := vecEqv_trans (vecAdd_congr (vecEqv_refl v) hdz) (vecAdd_zero_right v n hv)
    have h2 := vecEqv_trans (vecAdd_comm d v (hdLen.trans hv.symm)) h1
    exact vecEqv_trans (vecEqv_symm (vecAdd_sub_cancel u v (hu.trans hv.symm))) h2
  | false =>
    have hnz : ¬ vecEqv d (vecZero d.length) := by
      intro hz
      have hT : vecEqvB d (vecZero d.length) = true := vecEqv_to_vecEqvB d (vecZero d.length) hz
      rw [hT] at hzb
      cases hzb
    have hpos := normSqQ_pos_of_nonZero hnz
    have h0lt0 := (q_lt_congr (q_eqv_refl Q.zero) hdd0).mp hpos
    exact False.elim (q_lt_irrefl Q.zero h0lt0)

private theorem matVec_transpose_sym (n : Nat) (S : List (List Q)) (hS : isSymMat n S)
    (w : List Q) (hw : w.length = n) :
    vecEqv (matVec (matTranspose n S) w) (matVec S w) := by
  have hSLen : S.length = n := hS.1.1
  have hTRect : isRectMat n n (matTranspose n S) := matTranspose_rect n n S hS.1
  have huLen : (matVec (matTranspose n S) w).length = n := by rw [matVec_length, hTRect.1]
  have hvLen : (matVec S w).length = n := by rw [matVec_length, hSLen]
  apply vecEqv_of_forall_dotQ_eq n (matVec (matTranspose n S) w) (matVec S w) huLen hvLen
  intro x hx
  have h1 := dotQ_comm x (matVec (matTranspose n S) w)
  have h2 := q_eqv_symm (dotQ_matVec_transpose n S hS.1.2 w x (hw.trans hSLen.symm) hx)
  have h3 := hS.2 w x hw hx
  have h4 := q_eqv_symm (dotQ_comm x (matVec S w))
  have h5 := dotQ_comm (matVec S w) x
  exact q_eqv_trans h1 (q_eqv_trans h2 (q_eqv_trans h3 (q_eqv_trans (dotQ_comm (matVec S w) x) (q_eqv_refl _))))

private theorem matMul_sym_eqv_rightT (m n : Nat) (W S : List (List Q))
    (hS : isSymMat n S) (hW : isRectMat m n W) :
    matEqv (matMul n W S) (matMulRightT W S) := by
  unfold matMul matMulRightT
  have hAux : ∀ rows : List (List Q), (∀ r ∈ rows, r.length = n) →
      matEqv (rows.map (fun row => matVec (matTranspose n S) row)) (rows.map (fun row => matVec S row)) := by
    intro rows hrows
    induction rows with
    | nil => trivial
    | cons r rs ih =>
      exact ⟨matVec_transpose_sym n S hS r (hrows r (List.Mem.head rs)), ih (fun x hx => hrows x (List.Mem.tail r hx))⟩
  exact hAux W hW.2

private def matQuadObjective (S : List (List Q)) : List (List Q) → List (List Q) → Q
  | [], [] => Q.zero
  | [], _ :: _ => Q.zero
  | _ :: _, [] => Q.zero
  | g :: gs, w :: ws => Q.add (phi2 S g w) (matQuadObjective S gs ws)

private theorem matQuadObjective_unique_min (m n : Nat) (S G WStar W : List (List Q))
    (hS : isSymSPD n S) (hG : isRectMat m n G) (hWStar : isRectMat m n WStar) (hW : isRectMat m n W)
    (hSol : matEqv (matMul n WStar S) G) :
    (matEqv (matMul n W S) G → matEqv W WStar) ∧
    Q.le (matQuadObjective S G WStar) (matQuadObjective S G W) ∧
    (¬ matEqv W WStar → Q.lt (matQuadObjective S G WStar) (matQuadObjective S G W)) := by
  have hSolRT : matEqv (matMulRightT WStar S) G :=
    matEqv_trans (matEqv_symm (matMul_sym_eqv_rightT m n WStar S hS.1 hWStar)) hSol
  have hAux : ∀ (gs wsStar ws : List (List Q)),
      gs.length = wsStar.length → ws.length = wsStar.length →
      (∀ r ∈ gs, r.length = n) → (∀ r ∈ wsStar, r.length = n) → (∀ r ∈ ws, r.length = n) →
      matEqv (matMulRightT wsStar S) gs →
      (matEqv (matMulRightT ws S) gs → matEqv ws wsStar) ∧
      Q.le (matQuadObjective S gs wsStar) (matQuadObjective S gs ws) ∧
      (¬ matEqv ws wsStar → Q.lt (matQuadObjective S gs wsStar) (matQuadObjective S gs ws)) := by
    intro gs
    induction gs with
    | nil =>
      intro wsStar ws h1 h2 _ _ _ _
      cases wsStar with
      | cons _ _ => exact False.elim (Nat.noConfusion h1)
      | nil =>
        cases ws with
        | cons _ _ => exact False.elim (Nat.noConfusion h2)
        | nil =>
          refine ⟨fun _ => trivial, q_le_refl Q.zero, fun hne => False.elim (hne trivial)⟩
    | cons g gsTail ih =>
      intro wsStar ws h1 h2 hgr hwsr hwr hsol
      cases wsStar with
      | nil => exact False.elim (Nat.noConfusion h1)
      | cons wStar wsStarTail =>
        cases ws with
        | nil => exact False.elim (Nat.noConfusion h2)
        | cons w wsTail =>
          have hgLen := hgr g (List.Mem.head gsTail)
          have hwStarLen := hwsr wStar (List.Mem.head wsStarTail)
          have hwLen := hwr w (List.Mem.head wsTail)
          have hRow3 := mesanet_spd_unique_solution_and_energy_min_universal n S g wStar w hS hgLen hwStarLen hwLen hsol.1
          have hRec := ih wsStarTail wsTail (Nat.succ.inj h1) (Nat.succ.inj h2)
            (fun r hr => hgr r (List.Mem.tail g hr))
            (fun r hr => hwsr r (List.Mem.tail wStar hr))
            (fun r hr => hwr r (List.Mem.tail w hr)) hsol.2
          have hPhiLe : Q.le (phi2 S g wStar) (phi2 S g w) := by
            cases hwb : vecEqvB w wStar with
            | true =>
              have hwe : vecEqv w wStar := vecEqvB_true_iff w wStar hwb
              have hAx : vecEqv (matVec S w) g := vecEqv_trans (matVec_congr hwe) hsol.1
              have hDiff0 : Q.eqv (Q.sub (phi2 S g w) (phi2 S g wStar)) Q.zero := by
                have hdx : vecEqv (vecSub w wStar) (vecZero n) := by
                  have hws := vecEqv_trans (vecSub_congr hwe (vecEqv_refl wStar)) (vecSub_self_eq_zero wStar)
                  rw [hwStarLen] at hws; exact hws
                exact q_eqv_trans hRow3.2.1 (q_eqv_trans (dotQ_congr hdx (vecEqv_refl _)) (dotQ_zero_left _ n))
              have hPhiEq : Q.eqv (phi2 S g wStar) (phi2 S g w) := by
                have hAdd0 := q_add_congr hDiff0 (q_eqv_refl (phi2 S g wStar))
                have h2 := q_eqv_trans (q_eqv_symm (q_sub_add_cancel (phi2 S g w) (phi2 S g wStar))) hAdd0
                exact q_eqv_symm (q_eqv_trans h2 (q_zero_add (phi2 S g wStar)))
              exact q_le_of_eqv hPhiEq
            | false =>
              have hwnz : ¬ vecEqv w wStar := by
                intro hwe
                have hT : vecEqvB w wStar = true := vecEqv_to_vecEqvB w wStar hwe
                rw [hT] at hwb; cases hwb
              exact q_le_of_lt (hRow3.2.2 hwnz)
          refine ⟨?_, q_add_le_add hPhiLe hRec.2.1, ?_⟩
          · intro hWS
            exact ⟨hRow3.1 hWS.1, hRec.1 hWS.2⟩
          · intro hNeq
            cases hwb : vecEqvB w wStar with
            | false =>
              have hwnz : ¬ vecEqv w wStar := by
                intro hwe
                have hT : vecEqvB w wStar = true := vecEqv_to_vecEqvB w wStar hwe
                rw [hT] at hwb; cases hwb
              exact q_add_lt_le (hRow3.2.2 hwnz) hRec.2.1
            | true =>
              have hwe : vecEqv w wStar := vecEqvB_true_iff w wStar hwb
              have hTailNeq : ¬ matEqv wsTail wsStarTail := fun ht => hNeq ⟨hwe, ht⟩
              exact q_add_le_lt hPhiLe (hRec.2.2 hTailNeq)
  have hRes := hAux G WStar W (hG.1.trans hWStar.1.symm) (hW.1.trans hWStar.1.symm) hG.2 hWStar.2 hW.2 hSolRT
  refine ⟨?_, hRes.2.1, hRes.2.2⟩
  intro hWS
  have hWSRT : matEqv (matMulRightT W S) G :=
    matEqv_trans (matEqv_symm (matMul_sym_eqv_rightT m n W S hS.1 hW)) hWS
  exact hRes.1 hWSRT

private def cuesHMat : List (List Q) := [[Q.mkFrac 3 2, Q.mkFrac 1 2], [Q.mkFrac 1 2, Q.mkFrac 3 2]]
private def cuesSMat : List (List Q) := matAdd cuesHMat (matScale (Q.mul (Q.mkFrac 3 2) (Q.mkFrac 1 cuesRidgeRelDen)) (idMat 2))
private def cuesWMat : List (List Q) := [[Q.one, Q.ofNat 2], [Q.ofInt (-1), Q.one]]
private def cuesGMat : List (List Q) := matMul 2 cuesWMat cuesSMat

-- Theorem 17: CUES Whitened Projection + ActGram-EF 1/D-Floor SPD Equivalence & Cochain Bridges
theorem bridge_cues_cochain_whitened_gram_equivalence_universal :
    (∀ (n : Nat) (H : List (List Q)) (alpha : Q) (d : List Q),
      d.length = n → isSymPSD n H → Q.lt Q.zero alpha → Q.le alpha Q.one →
      (∀ entry ∈ d, Q.lt Q.zero entry) →
      isSymSPD n (matAdd (matScale (Q.sub Q.one alpha) H) (matScale alpha (diagMat d)))) ∧
    (∀ (n : Nat) (H : List (List Q)) (lam : Q),
      isSymPSD n H → Q.lt Q.zero lam →
      isSymSPD n (matAdd H (matScale lam (idMat n)))) ∧
    (∀ (m n : Nat) (S G WStar W : List (List Q)),
      isSymSPD n S → isRectMat m n G → isRectMat m n WStar → isRectMat m n W →
      matEqv (matMul n WStar S) G →
      (matEqv (matMul n W S) G → matEqv W WStar) ∧
      Q.le (matQuadObjective S G WStar) (matQuadObjective S G W) ∧
      (¬ matEqv W WStar → Q.lt (matQuadObjective S G WStar) (matQuadObjective S G W))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n H alpha d hd hH hAlphaPos hAlphaLe1 hDPos
    have hOneSubNonneg : Q.le Q.zero (Q.sub Q.one alpha) := by
      have h0 : Q.eqv (Q.sub alpha alpha) Q.zero := q_add_right_neg alpha
      have h1 := q_add_le_add hAlphaLe1 (q_le_refl (Q.neg alpha))
      exact (q_le_congr h0 (q_eqv_refl (Q.sub Q.one alpha))).mp h1
    have hLeftPSD : isSymPSD n (matScale (Q.sub Q.one alpha) H) := matScale_isSymPSD n (Q.sub Q.one alpha) H hOneSubNonneg hH
    have hDSPD : isSymSPD n (diagMat d) := by
      have hs := diagMat_isSymSPD d hDPos
      rw [hd] at hs; exact hs
    have hRightSPD : isSymSPD n (matScale alpha (diagMat d)) := matScale_isSymSPD n alpha (diagMat d) hAlphaPos hDSPD
    exact matAdd_psd_spd_isSymSPD n (matScale (Q.sub Q.one alpha) H) (matScale alpha (diagMat d)) hLeftPSD hRightSPD
  · intro n H lam hH hlam
    exact isSymSPD_add_ridge n H lam hH hlam
  · intro m n S G WStar W hS hG hWStar hW hSol
    exact matQuadObjective_unique_min m n S G WStar W hS hG hWStar hW hSol

-- Section 7.2: HoloSphere S_fast vs Exact MesaNet Separation & CayleySU2 (Theorem 18)
private structure Quat where
  w : Q
  x : Q
  y : Q
  z : Q

private def quatEqv (a b : Quat) : Prop :=
  Q.eqv a.w b.w ∧ Q.eqv a.x b.x ∧ Q.eqv a.y b.y ∧ Q.eqv a.z b.z

private def quatConj (q : Quat) : Quat :=
  ⟨q.w, Q.neg q.x, Q.neg q.y, Q.neg q.z⟩

private def quatScale (c : Q) (q : Quat) : Quat :=
  ⟨Q.mul c q.w, Q.mul c q.x, Q.mul c q.y, Q.mul c q.z⟩

private def quatSub (a b : Quat) : Quat :=
  ⟨Q.sub a.w b.w, Q.sub a.x b.x, Q.sub a.y b.y, Q.sub a.z b.z⟩

private def quatNormSq (q : Quat) : Q :=
  Q.add (Q.sq q.w) (Q.add (Q.sq q.x) (Q.add (Q.sq q.y) (Q.sq q.z)))

private def quatToVec (q : Quat) : List Q := [q.w, q.x, q.y, q.z]

private def quatLeftMat (q : Quat) : List (List Q) :=
  [[q.w, Q.neg q.x, Q.neg q.y, Q.neg q.z],
   [q.x, q.w, Q.neg q.z, q.y],
   [q.y, q.z, q.w, Q.neg q.x],
   [q.z, Q.neg q.y, q.x, q.w]]

private def quatRightMat (q : Quat) : List (List Q) :=
  [[q.w, Q.neg q.x, Q.neg q.y, Q.neg q.z],
   [q.x, q.w, q.z, Q.neg q.y],
   [q.y, Q.neg q.z, q.w, q.x],
   [q.z, q.y, Q.neg q.x, q.w]]

private def quatMul (a b : Quat) : Quat :=
  ⟨dotQ [a.w, Q.neg a.x, Q.neg a.y, Q.neg a.z] (quatToVec b),
   dotQ [a.x, a.w, Q.neg a.z, a.y] (quatToVec b),
   dotQ [a.y, a.z, a.w, Q.neg a.x] (quatToVec b),
   dotQ [a.z, Q.neg a.y, a.x, a.w] (quatToVec b)⟩

private def cayleySU2 (w1 w2 w3 : Q) : Quat :=
  let n2 := Q.add (Q.sq w1) (Q.add (Q.sq w2) (Q.sq w3))
  let d := Q.add Q.one n2
  ⟨Q.div (Q.sub Q.one n2) d, Q.div (Q.mul (Q.ofNat 2) w1) d, Q.div (Q.mul (Q.ofNat 2) w2) d, Q.div (Q.mul (Q.ofNat 2) w3) d⟩

private theorem cayleySU2_unit (w1 w2 w3 : Q) :
    Q.eqv (quatNormSq (cayleySU2 w1 w2 w3)) Q.one := by
  let n2 := Q.add (Q.sq w1) (Q.add (Q.sq w2) (Q.sq w3))
  let d := Q.add Q.one n2
  have hn2Nonneg : Q.le Q.zero n2 :=
    q_add_nonneg (q_sq_nonneg w1) (q_add_nonneg (q_sq_nonneg w2) (q_sq_nonneg w3))
  have hdPos : Q.lt Q.zero d :=
    (q_lt_congr (q_add_zero Q.zero) (q_eqv_refl d)).mp (q_add_lt_le (by decide : Q.lt Q.zero Q.one) hn2Nonneg)
  have hdNz : ¬ Q.eqv d Q.zero := q_ne_zero_of_pos hdPos
  have hNumSq : ∀ a : Q, Q.eqv (Q.sq (Q.div a d)) (Q.mul (Q.sq a) (Q.sq (Q.inv d))) := fun a =>
    q_mul_4 a (Q.inv d) a (Q.inv d)
  have hSumFac : Q.eqv (quatNormSq (cayleySU2 w1 w2 w3))
      (Q.mul (Q.add (Q.sq (Q.sub Q.one n2)) (Q.add (Q.sq (Q.mul (Q.ofNat 2) w1))
        (Q.add (Q.sq (Q.mul (Q.ofNat 2) w2)) (Q.sq (Q.mul (Q.ofNat 2) w3))))) (Q.sq (Q.inv d))) := by
    unfold quatNormSq cayleySU2
    have hAll := q_add_congr (hNumSq (Q.sub Q.one n2))
      (q_add_congr (hNumSq (Q.mul (Q.ofNat 2) w1)) (q_add_congr (hNumSq (Q.mul (Q.ofNat 2) w2)) (hNumSq (Q.mul (Q.ofNat 2) w3))))
    have f1 := q_add_mul (Q.sq (Q.mul (Q.ofNat 2) w2)) (Q.sq (Q.mul (Q.ofNat 2) w3)) (Q.sq (Q.inv d))
    have f2 := q_add_mul (Q.sq (Q.mul (Q.ofNat 2) w1)) (Q.add (Q.sq (Q.mul (Q.ofNat 2) w2)) (Q.sq (Q.mul (Q.ofNat 2) w3))) (Q.sq (Q.inv d))
    have f3 := q_add_mul (Q.sq (Q.sub Q.one n2)) (Q.add (Q.sq (Q.mul (Q.ofNat 2) w1)) (Q.add (Q.sq (Q.mul (Q.ofNat 2) w2)) (Q.sq (Q.mul (Q.ofNat 2) w3)))) (Q.sq (Q.inv d))
    exact q_eqv_trans hAll (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_eqv_symm f1)))
      (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm f2)) (q_eqv_symm f3)))
  have hTwoSq : ∀ a : Q, Q.eqv (Q.sq (Q.mul (Q.ofNat 2) a)) (Q.mul (Q.ofNat 4) (Q.sq a)) := fun a =>
    q_eqv_trans (q_mul_4 (Q.ofNat 2) a (Q.ofNat 2) a) (q_mul_congr (by decide : Q.eqv (Q.mul (Q.ofNat 2) (Q.ofNat 2)) (Q.ofNat 4)) (q_eqv_refl _))
  have hFour : Q.eqv (Q.add (Q.sq (Q.mul (Q.ofNat 2) w1)) (Q.add (Q.sq (Q.mul (Q.ofNat 2) w2)) (Q.sq (Q.mul (Q.ofNat 2) w3))))
                     (Q.mul (Q.ofNat 4) n2) := by
    have ha := q_add_congr (hTwoSq w1) (q_add_congr (hTwoSq w2) (hTwoSq w3))
    have fb := q_mul_add (Q.ofNat 4) (Q.sq w2) (Q.sq w3)
    have fc := q_mul_add (Q.ofNat 4) (Q.sq w1) (Q.add (Q.sq w2) (Q.sq w3))
    exact q_eqv_trans ha (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_symm fb)) (q_eqv_symm fc))
  have hSubOneSq : Q.eqv (Q.add (Q.sq (Q.sub Q.one n2)) (Q.mul (Q.ofNat 4) n2)) (Q.sq d) := by
    have hL1 : Q.eqv (Q.sq (Q.sub Q.one n2)) (Q.add (Q.sub Q.one (Q.mul (Q.ofNat 2) n2)) (Q.sq n2)) := by
      have s1 := q_mul_sub (Q.sub Q.one n2) Q.one n2
      have s2 := q_eqv_trans (q_sub_mul Q.one n2 Q.one) (q_sub_congr (q_mul_one Q.one) (q_mul_one n2))
      have s3 := q_eqv_trans (q_sub_mul Q.one n2 n2) (q_sub_congr (q_one_mul n2) (q_eqv_refl (Q.sq n2)))
      have s4 : Q.eqv (Q.sub (Q.sub Q.one n2) (Q.sub n2 (Q.sq n2))) (Q.add (Q.sub Q.one (Q.mul (Q.ofNat 2) n2)) (Q.sq n2)) := by
        unfold Q.sub
        have hnn := q_neg_add n2 (Q.neg (Q.sq n2))
        have h2n := q_neg_congr (q_eqv_symm (q_two_mul n2))
        exact q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans hnn (q_add_congr (q_eqv_refl _) (q_neg_neg _))))
          (q_eqv_trans (q_eqv_symm (q_add_assoc (Q.add Q.one (Q.neg n2)) (Q.neg n2) (Q.sq n2)))
            (q_add_congr (q_eqv_trans (q_add_assoc Q.one (Q.neg n2) (Q.neg n2))
              (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_eqv_symm (q_neg_add n2 n2)) h2n))) (q_eqv_refl _)))
      exact q_eqv_trans s1 (q_eqv_trans (q_sub_congr s2 s3) s4)
    have hR1 : Q.eqv (Q.sq d) (Q.add (Q.add Q.one (Q.mul (Q.ofNat 2) n2)) (Q.sq n2)) := by
      have s1 := q_mul_add d Q.one n2
      have s2 := q_eqv_trans (q_add_mul Q.one n2 Q.one) (q_add_congr (q_mul_one Q.one) (q_mul_one n2))
      have s3 := q_eqv_trans (q_add_mul Q.one n2 n2) (q_add_congr (q_one_mul n2) (q_eqv_refl (Q.sq n2)))
      exact q_eqv_trans (q_eqv_trans s1 (q_add_congr s2 s3))
        (q_eqv_trans (q_eqv_symm (q_add_assoc (Q.add Q.one n2) n2 (Q.sq n2)))
          (q_add_congr (q_eqv_trans (q_add_assoc Q.one n2 n2) (q_add_congr (q_eqv_refl Q.one) (q_eqv_symm (q_two_mul n2)))) (q_eqv_refl (Q.sq n2))))
    have hFourTwo : Q.eqv (Q.add (Q.sub Q.one (Q.mul (Q.ofNat 2) n2)) (Q.mul (Q.ofNat 4) n2)) (Q.add Q.one (Q.mul (Q.ofNat 2) n2)) := by
      have h42 : Q.eqv (Q.add (Q.neg (Q.mul (Q.ofNat 2) n2)) (Q.mul (Q.ofNat 4) n2)) (Q.mul (Q.ofNat 2) n2) := by
        have h4eq : Q.eqv (Q.mul (Q.ofNat 4) n2) (Q.add (Q.mul (Q.ofNat 2) n2) (Q.mul (Q.ofNat 2) n2)) :=
          q_eqv_trans (q_mul_congr (by decide : Q.eqv (Q.ofNat 4) (Q.add (Q.ofNat 2) (Q.ofNat 2))) (q_eqv_refl _)) (q_add_mul _ _ _)
        exact q_eqv_trans (q_add_congr (q_eqv_refl _) h4eq)
          (q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _)) (q_eqv_trans (q_add_congr (q_add_left_neg _) (q_eqv_refl _)) (q_zero_add _)))
      exact q_eqv_trans (q_add_assoc Q.one _ _) (q_add_congr (q_eqv_refl Q.one) h42)
    have hSwap := q_add_right_comm (Q.sub Q.one (Q.mul (Q.ofNat 2) n2)) (Q.sq n2) (Q.mul (Q.ofNat 4) n2)
    exact q_eqv_trans (q_add_congr hL1 (q_eqv_refl _)) (q_eqv_trans hSwap (q_eqv_trans (q_add_congr hFourTwo (q_eqv_refl _)) (q_eqv_symm hR1)))
  have hNumTot := q_eqv_trans (q_add_congr (q_eqv_refl (Q.sq (Q.sub Q.one n2))) hFour) hSubOneSq
  have hFinal : Q.eqv (Q.mul (Q.sq d) (Q.sq (Q.inv d))) Q.one :=
    q_eqv_trans (q_mul_4 d d (Q.inv d) (Q.inv d)) (q_eqv_trans (q_mul_congr (q_mul_inv_cancel hdNz) (q_mul_inv_cancel hdNz)) (q_one_mul Q.one))
  exact q_eqv_trans hSumFac (q_eqv_trans (q_mul_congr hNumTot (q_eqv_refl _)) hFinal)

private def sfastStep (gamma eta : Q) (S : List (List Q)) (k y : List Q) : List (List Q) :=
  matAdd (matScale gamma S) (matScale eta (outerMat (vecSub y (matVec S k)) k))

private def matZero (m n : Nat) : List (List Q) :=
  List.replicate m (vecZero n)

private theorem matVec_matZero (m n : Nat) (x : List Q) :
    vecEqv (matVec (matZero m n) x) (vecZero m) := by
  unfold matZero
  induction m with
  | zero => trivial
  | succ k ih => exact ⟨dotQ_zero_left x n, ih⟩

private theorem matVec_outerMat (v k q : List Q) :
    vecEqv (matVec (outerMat v k) q) (vecScale (dotQ k q) v) := by
  induction v with
  | nil => trivial
  | cons a vs ih =>
    have hRow : Q.eqv (dotQ (vecScale a k) q) (Q.mul (dotQ k q) a) :=
      q_eqv_trans (dotQ_scale_left a k q) (q_mul_comm a (dotQ k q))
    exact ⟨hRow, ih⟩

private theorem matVec_sfastStep (m n : Nat) (gamma eta : Q) (S : List (List Q)) (k y q : List Q)
    (hS : isRectMat m n S) (hk : k.length = n) (hy : y.length = m) (hq : q.length = n) :
    vecEqv (matVec (sfastStep gamma eta S k y) q)
           (vecAdd (vecScale gamma (matVec S q)) (vecScale (Q.mul eta (dotQ k q)) (vecSub y (matVec S k)))) := by
  unfold sfastStep
  let d := vecSub y (matVec S k)
  have hSkLen : (matVec S k).length = m := by rw [matVec_length, hS.1]
  have hdLen : d.length = m := by rw [vecSub_length y (matVec S k) (hy.trans hSkLen.symm), hy]
  have hLenA : (matScale gamma S).length = m := by rw [matScale_length, hS.1]
  have hLenB : (matScale eta (outerMat d k)).length = m := by rw [matScale_length, outerMat_length, hdLen]
  have hrA : ∀ r ∈ matScale gamma S, r.length = q.length :=
    fun r hr => (matScale_row_length gamma S n hS.2 r hr).trans hq.symm
  have hrB : ∀ r ∈ matScale eta (outerMat d k), r.length = q.length :=
    fun r hr => (matScale_row_length eta (outerMat d k) n (outerMat_row_length d k n hk) r hr).trans hq.symm
  have h1 := matVec_matAdd (matScale gamma S) (matScale eta (outerMat d k)) q (hLenA.trans hLenB.symm) hrA hrB
  have hL : vecEqv (matVec (matScale gamma S) q) (vecScale gamma (matVec S q)) := matVec_matScale gamma S q
  have hR : vecEqv (matVec (matScale eta (outerMat d k)) q) (vecScale (Q.mul eta (dotQ k q)) d) :=
    vecEqv_trans (matVec_matScale eta (outerMat d k) q)
      (vecEqv_trans (vecScale_congr (q_eqv_refl eta) (matVec_outerMat d k q)) (vecScale_mul_assoc eta (dotQ k q) d))
  exact vecEqv_trans h1 (vecAdd_congr hL hR)

private theorem sfastStep_apply_ortho (m n : Nat) (gamma eta : Q) (S : List (List Q)) (k y q : List Q)
    (hS : isRectMat m n S) (hk : k.length = n) (hy : y.length = m) (hq : q.length = n)
    (hkq : Q.eqv (dotQ k q) Q.zero) :
    vecEqv (matVec (sfastStep gamma eta S k y) q) (vecScale gamma (matVec S q)) := by
  have hMv := matVec_sfastStep m n gamma eta S k y q hS hk hy hq
  have hCoeff : Q.eqv (Q.mul eta (dotQ k q)) Q.zero :=
    q_eqv_trans (q_mul_congr (q_eqv_refl eta) hkq) (q_mul_zero eta)
  have hdLen : (vecSub y (matVec S k)).length = m := by
    rw [vecSub_length y (matVec S k) (hy.trans (matVec_length S k ▸ hS.1).symm), hy]
  have hZeroR : vecEqv (vecScale (Q.mul eta (dotQ k q)) (vecSub y (matVec S k))) (vecZero m) := by
    have hZ : ∀ t : Nat, ∀ v : List Q, v.length = t → ∀ c : Q, Q.eqv c Q.zero → vecEqv (vecScale c v) (vecZero t) := by
      intro t v hv c hc
      induction v generalizing t with
      | nil => cases hv; trivial
      | cons a as ih =>
        cases t with
        | zero => exact False.elim (Nat.noConfusion hv)
        | succ t' => exact ⟨q_eqv_trans (q_mul_congr hc (q_eqv_refl a)) (q_zero_mul a), ih t' (Nat.succ.inj hv)⟩
    exact hZ m (vecSub y (matVec S k)) hdLen (Q.mul eta (dotQ k q)) hCoeff
  have hGSLen : (vecScale gamma (matVec S q)).length = m := by rw [vecScale_length, matVec_length, hS.1]
  exact vecEqv_trans hMv (vecEqv_trans (vecAdd_congr (vecEqv_refl _) hZeroR) (vecAdd_zero_right (vecScale gamma (matVec S q)) m hGSLen))

private theorem sfastStep_isRectMat (m n : Nat) (gamma eta : Q) (S : List (List Q)) (k y : List Q)
    (hS : isRectMat m n S) (hk : k.length = n) (hy : y.length = m) :
    isRectMat m n (sfastStep gamma eta S k y) := by
  unfold sfastStep
  have h1 := matScale_isRectMat gamma m n S hS
  have hdLen : (vecSub y (matVec S k)).length = m := by
    rw [vecSub_length y (matVec S k) (hy.trans (matVec_length S k ▸ hS.1).symm), hy]
  have h2 := matScale_isRectMat eta m n (outerMat (vecSub y (matVec S k)) k)
    ⟨by rw [outerMat_length, hdLen], outerMat_row_length (vecSub y (matVec S k)) k n hk⟩
  exact ⟨by rw [matAdd_length _ _ (h1.1.trans h2.1.symm), h1.1], matAdd_row_length _ _ n h1.2 h2.2⟩

private theorem sfastStep_two_collinear_unit (m n : Nat) (gamma eta : Q) (k y : List Q)
    (hk : k.length = n) (hy : y.length = m) (hkk : Q.eqv (dotQ k k) Q.one) :
    let S1 := sfastStep gamma eta (matZero m n) k y
    let S2 := sfastStep gamma eta S1 k y
    vecEqv (matVec S1 k) (vecScale eta y) ∧
    vecEqv (matVec S2 k) (vecScale (Q.add (Q.mul gamma eta) (Q.mul eta (Q.sub Q.one eta))) y) := by
  intro S1 S2
  have hS0 : isRectMat m n (matZero m n) :=
    ⟨list_length_replicate m (vecZero n), fun r hr => by
      have hAux : ∀ t : Nat, ∀ row ∈ List.replicate t (vecZero n), row.length = n := by
        intro t row hrow
        induction t with
        | zero => cases hrow
        | succ t' ih => cases hrow with | head _ => exact vecZero_length n | tail _ ht => exact ih ht
      exact hAux m r hr⟩
  have hS1Rect : isRectMat m n S1 := sfastStep_isRectMat m n gamma eta (matZero m n) k y hS0 hk hy
  have hMv1Raw := matVec_sfastStep m n gamma eta (matZero m n) k y k hS0 hk hy hk
  have hZeroS0 : vecEqv (matVec (matZero m n) k) (vecZero m) := matVec_matZero m n k
  have hScaleZ : vecEqv (vecScale gamma (matVec (matZero m n) k)) (vecZero m) := by
    have hAux : ∀ t : Nat, ∀ v : List Q, vecEqv v (vecZero t) → vecEqv (vecScale gamma v) (vecZero t) := by
      intro t v hv
      induction v generalizing t with
      | nil => cases t with | zero => trivial | succ _ => exact False.elim hv
      | cons a as ih =>
        cases t with
        | zero => exact False.elim hv
        | succ t' => exact ⟨q_eqv_trans (q_mul_congr (q_eqv_refl gamma) hv.1) (q_mul_zero gamma), ih t' hv.2⟩
    exact hAux m _ hZeroS0
  have hSubY : vecEqv (vecSub y (matVec (matZero m n) k)) y :=
    vecEqv_trans (vecSub_congr (vecEqv_refl y) hZeroS0) (vecSub_zero_right y m hy)
  have hCoeff1 : Q.eqv (Q.mul eta (dotQ k k)) eta := q_eqv_trans (q_mul_congr (q_eqv_refl eta) hkk) (q_mul_one eta)
  have hMv1 : vecEqv (matVec S1 k) (vecScale eta y) := by
    have hR := vecScale_congr hCoeff1 hSubY
    have hAdd1 := vecEqv_trans hMv1Raw (vecAdd_congr hScaleZ hR)
    have hZAdd : vecEqv (vecAdd (vecZero m) (vecScale eta y)) (vecScale eta y) := by
      have hAux : ∀ t : Nat, ∀ v : List Q, v.length = t → vecEqv (vecAdd (vecZero t) v) v := by
        intro t v hv
        induction v generalizing t with
        | nil => cases hv; trivial
        | cons a as ih =>
          cases t with
          | zero => exact False.elim (Nat.noConfusion hv)
          | succ t' => exact ⟨q_zero_add a, ih t' (Nat.succ.inj hv)⟩
      exact hAux m (vecScale eta y) (by rw [vecScale_length, hy])
    exact vecEqv_trans hAdd1 hZAdd
  have hMv2Raw := matVec_sfastStep m n gamma eta S1 k y k hS1Rect hk hy hk
  have hL2 : vecEqv (vecScale gamma (matVec S1 k)) (vecScale (Q.mul gamma eta) y) :=
    vecEqv_trans (vecScale_congr (q_eqv_refl gamma) hMv1) (vecScale_mul_assoc gamma eta y)
  have hSub2 : vecEqv (vecSub y (matVec S1 k)) (vecScale (Q.sub Q.one eta) y) := by
    have hOneY : vecEqv y (vecScale Q.one y) := by
      have hAux : ∀ v : List Q, vecEqv v (vecScale Q.one v) := by
        intro v; induction v with | nil => trivial | cons a as ih => exact ⟨q_eqv_symm (q_one_mul a), ih⟩
      exact hAux y
    have hDist : ∀ v : List Q, vecEqv (vecSub (vecScale Q.one v) (vecScale eta v)) (vecScale (Q.sub Q.one eta) v) := by
      intro v; induction v with | nil => trivial | cons a as ih => exact ⟨q_eqv_symm (q_sub_mul Q.one eta a), ih⟩
    exact vecEqv_trans (vecSub_congr hOneY hMv1) (hDist y)
  have hR2 : vecEqv (vecScale (Q.mul eta (dotQ k k)) (vecSub y (matVec S1 k)))
                    (vecScale (Q.mul eta (Q.sub Q.one eta)) y) :=
    vecEqv_trans (vecScale_congr hCoeff1 hSub2) (vecScale_mul_assoc eta (Q.sub Q.one eta) y)
  have hDistAdd : ∀ c1 c2 : Q, ∀ v : List Q,
      vecEqv (vecAdd (vecScale c1 v) (vecScale c2 v)) (vecScale (Q.add c1 c2) v) := by
    intro c1 c2 v; induction v with | nil => trivial | cons a as ih => exact ⟨q_eqv_symm (q_add_mul c1 c2 a), ih⟩
  have hMv2 : vecEqv (matVec S2 k) (vecScale (Q.add (Q.mul gamma eta) (Q.mul eta (Q.sub Q.one eta))) y) :=
    vecEqv_trans hMv2Raw (vecEqv_trans (vecAdd_congr hL2 hR2) (hDistAdd (Q.mul gamma eta) (Q.mul eta (Q.sub Q.one eta)) y))
  exact ⟨hMv1, hMv2⟩

-- Theorem 18: Universal HoloSphere S_fast vs Exact MesaNet Separation & Non-Abelian CayleySU2 Obstruction
theorem bridge_holosphere_sfast_vs_mesanet_exact_separation :
    (∀ (m n : Nat) (gamma eta : Q) (S : List (List Q)) (k y q : List Q),
      isRectMat m n S → k.length = n → y.length = m → q.length = n → Q.eqv (dotQ k q) Q.zero →
      vecEqv (matVec (sfastStep gamma eta S k y) q) (vecScale gamma (matVec S q))) ∧
    (∀ (m n : Nat) (gamma eta : Q) (k y : List Q),
      k.length = n → y.length = m → Q.eqv (dotQ k k) Q.one →
      let S1 := sfastStep gamma eta (matZero m n) k y
      let S2 := sfastStep gamma eta S1 k y
      vecEqv (matVec S1 k) (vecScale eta y) ∧
      vecEqv (matVec S2 k) (vecScale (Q.add (Q.mul gamma eta) (Q.mul eta (Q.sub Q.one eta))) y)) ∧
    (∀ w1 w2 w3 : Q, Q.eqv (quatNormSq (cayleySU2 w1 w2 w3)) Q.one) ∧
    (∀ (gamma eta lam : Q),
      Q.le Q.zero gamma → Q.le gamma Q.one →
      Q.le Q.zero eta → Q.le eta (Q.mkFrac 1 2) →
      Q.lt Q.zero lam → Q.le lam (Q.mkFrac 1 4) →
      let sfast2 := Q.add (Q.mul gamma eta) (Q.mul eta (Q.sub Q.one eta))
      let h2Gram := Q.add gamma Q.one
      let mesanet2 := Q.div h2Gram (Q.add h2Gram lam)
      Q.lt (Q.sub Q.one mesanet2) (Q.sub Q.one sfast2)) ∧
    (∀ (a b : Q), ¬ Q.eqv a Q.zero → ¬ Q.eqv b Q.zero →
      let u1 := cayleySU2 a Q.zero Q.zero
      let u2 := cayleySU2 Q.zero b Q.zero
      let comm := quatSub (quatMul u1 u2) (quatMul u2 u1)
      Q.lt Q.zero (quatNormSq comm)) := by
  refine ⟨?_, ?_, cayleySU2_unit, ?_, ?_⟩
  · intro m n gamma eta S k y q hS hk hy hq hkq
    exact sfastStep_apply_ortho m n gamma eta S k y q hS hk hy hq hkq
  · intro m n gamma eta k y hk hy hkk
    exact sfastStep_two_collinear_unit m n gamma eta k y hk hy hkk
  · intro gamma eta lam hG0 hG1 hE0 hEhalf hL0 hLq sfast2 h2Gram mesanet2
    have hDgt1 : Q.lt Q.one (Q.add h2Gram lam) := by
      have h1 : Q.le Q.one h2Gram :=
        (q_le_congr (q_zero_add Q.one) (q_eqv_refl h2Gram)).mp (q_add_le_add hG0 (q_le_refl Q.one))
      exact (q_lt_congr (q_add_zero Q.one) (q_eqv_refl (Q.add h2Gram lam))).mp (q_add_le_lt h1 hL0)
    have hDpos : Q.lt Q.zero (Q.add h2Gram lam) := q_lt_trans (by decide : Q.lt Q.zero Q.one) hDgt1
    have hDnz : ¬ Q.eqv (Q.add h2Gram lam) Q.zero := q_ne_zero_of_pos hDpos
    have hOneSubMesa : Q.eqv (Q.sub Q.one mesanet2) (Q.div lam (Q.add h2Gram lam)) := by
      have h1 : Q.eqv Q.one (Q.div (Q.add h2Gram lam) (Q.add h2Gram lam)) :=
        q_eqv_symm (q_mul_inv_cancel hDnz)
      have h2 : Q.eqv (Q.sub (Q.div (Q.add h2Gram lam) (Q.add h2Gram lam)) (Q.div h2Gram (Q.add h2Gram lam)))
                      (Q.div (Q.sub (Q.add h2Gram lam) h2Gram) (Q.add h2Gram lam)) := by
        unfold Q.div
        exact q_eqv_symm (q_sub_mul (Q.add h2Gram lam) h2Gram (Q.inv (Q.add h2Gram lam)))
      have h3 : Q.eqv (Q.sub (Q.add h2Gram lam) h2Gram) lam := by
        unfold Q.sub
        exact q_eqv_trans (q_add_congr (q_add_comm h2Gram lam) (q_eqv_refl _))
          (q_eqv_trans (q_add_assoc lam h2Gram (Q.neg h2Gram))
            (q_eqv_trans (q_add_congr (q_eqv_refl lam) (q_add_right_neg h2Gram)) (q_add_zero lam)))
      exact q_eqv_trans (q_sub_congr h1 (q_eqv_refl mesanet2))
        (q_eqv_trans h2 (q_mul_congr h3 (q_eqv_refl (Q.inv (Q.add h2Gram lam)))))
    have hMesaLtLam : Q.lt (Q.sub Q.one mesanet2) lam := by
      have hMul := q_mul_lt_mul_of_pos_left hL0 hDgt1
      have hInv := q_mul_lt_mul_of_pos_left (q_inv_pos_of_pos hDpos) hMul
      have hL : Q.eqv (Q.mul (Q.inv (Q.add h2Gram lam)) (Q.mul lam Q.one)) (Q.div lam (Q.add h2Gram lam)) :=
        q_eqv_trans (q_mul_comm _ _) (q_mul_congr (q_mul_one lam) (q_eqv_refl _))
      have hR : Q.eqv (Q.mul (Q.inv (Q.add h2Gram lam)) (Q.mul lam (Q.add h2Gram lam))) lam :=
        q_eqv_trans (q_mul_comm _ _)
          (q_eqv_trans (q_mul_assoc lam (Q.add h2Gram lam) (Q.inv (Q.add h2Gram lam)))
            (q_eqv_trans (q_mul_congr (q_eqv_refl lam) (q_mul_inv_cancel hDnz)) (q_mul_one lam)))
      exact (q_lt_congr (q_eqv_trans hL (q_eqv_symm hOneSubMesa)) hR).mp hInv
    have hMesaLtQ : Q.lt (Q.sub Q.one mesanet2) (Q.mkFrac 1 4) := q_lt_le_trans hMesaLtLam hLq
    have hSfastLe34 : Q.le sfast2 (Q.mkFrac 3 4) := by
      have hStep1 : Q.le sfast2 (Q.add eta (Q.mul eta (Q.sub Q.one eta))) := by
        have hg := q_mul_le_mul_of_nonneg_right hG1 hE0
        have hg' := (q_le_congr (q_eqv_refl _) (q_one_mul eta)).mp hg
        exact q_add_le_add hg' (q_le_refl _)
      have hHalfSub : Q.le Q.zero (Q.sub (Q.mkFrac 1 2) eta) := by
        have h1 := q_add_le_add hEhalf (q_le_refl (Q.neg eta))
        exact (q_le_congr (q_add_right_neg eta) (q_eqv_refl _)).mp h1
      have hThreeHalfSub : Q.le Q.zero (Q.sub (Q.mkFrac 3 2) eta) :=
        q_le_trans hHalfSub (q_add_le_add (by decide : Q.le (Q.mkFrac 1 2) (Q.mkFrac 3 2)) (q_le_refl (Q.neg eta)))
      have hProdNN : Q.le Q.zero (Q.mul (Q.sub (Q.mkFrac 1 2) eta) (Q.sub (Q.mkFrac 3 2) eta)) :=
        q_mul_nonneg hHalfSub hThreeHalfSub
      have hId : Q.eqv (Q.sub (Q.mkFrac 3 4) (Q.add eta (Q.mul eta (Q.sub Q.one eta))))
                       (Q.mul (Q.sub (Q.mkFrac 1 2) eta) (Q.sub (Q.mkFrac 3 2) eta)) := by
        have hLHS : Q.eqv (Q.add eta (Q.mul eta (Q.sub Q.one eta))) (Q.sub (Q.mul (Q.ofNat 2) eta) (Q.mul eta eta)) := by
          have h1 := q_mul_sub eta Q.one eta
          have h2 := q_add_congr (q_eqv_refl eta) (q_eqv_trans h1 (q_sub_congr (q_mul_one eta) (q_eqv_refl _)))
          unfold Q.sub
          exact q_eqv_trans h2 (q_eqv_trans (q_eqv_symm (q_add_assoc eta eta (Q.neg (Q.mul eta eta))))
            (q_add_congr (q_eqv_symm (q_two_mul eta)) (q_eqv_refl _)))
        have hRHS : Q.eqv (Q.mul (Q.sub (Q.mkFrac 1 2) eta) (Q.sub (Q.mkFrac 3 2) eta))
                          (Q.sub (Q.mkFrac 3 4) (Q.sub (Q.mul (Q.ofNat 2) eta) (Q.mul eta eta))) := by
          have h1 := q_sub_mul (Q.mkFrac 1 2) eta (Q.sub (Q.mkFrac 3 2) eta)
          have h2a := q_mul_sub (Q.mkFrac 1 2) (Q.mkFrac 3 2) eta
          have h2b := q_mul_sub eta (Q.mkFrac 3 2) eta
          have hProd34 : Q.eqv (Q.mul (Q.mkFrac 1 2) (Q.mkFrac 3 2)) (Q.mkFrac 3 4) := by decide
          have hHalfPlus32 : Q.eqv (Q.add (Q.mkFrac 1 2) (Q.mkFrac 3 2)) (Q.ofNat 2) := by decide
          have hSumE : Q.eqv (Q.add (Q.neg (Q.mul (Q.mkFrac 1 2) eta)) (Q.neg (Q.mul eta (Q.mkFrac 3 2))))
                             (Q.neg (Q.mul (Q.ofNat 2) eta)) := by
            have hc := q_neg_congr (q_mul_comm eta (Q.mkFrac 3 2))
            have ha := q_eqv_trans (q_add_congr (q_eqv_refl (Q.neg (Q.mul (Q.mkFrac 1 2) eta))) hc)
              (q_eqv_symm (q_neg_add (Q.mul (Q.mkFrac 1 2) eta) (Q.mul (Q.mkFrac 3 2) eta)))
            exact q_eqv_trans ha (q_neg_congr (q_eqv_trans (q_eqv_symm (q_add_mul (Q.mkFrac 1 2) (Q.mkFrac 3 2) eta))
              (q_mul_congr hHalfPlus32 (q_eqv_refl eta))))
          have hStep := q_eqv_trans h1 (q_sub_congr (q_eqv_trans h2a (q_sub_congr hProd34 (q_eqv_refl _))) h2b)
          unfold Q.sub
          have hNeg2 := q_eqv_trans (q_neg_add (Q.mul eta (Q.mkFrac 3 2)) (Q.neg (Q.mul eta eta)))
            (q_add_congr (q_eqv_refl _) (q_neg_neg (Q.mul eta eta)))
          have hStep' := q_eqv_trans hStep (q_add_congr (q_eqv_refl _) hNeg2)
          have hR_clean : Q.eqv (Q.add (Q.add (Q.mkFrac 3 4) (Q.neg (Q.mul (Q.mkFrac 1 2) eta)))
                                       (Q.add (Q.neg (Q.mul eta (Q.mkFrac 3 2))) (Q.mul eta eta)))
                                (Q.add (Q.mkFrac 3 4)
                                       (Q.add (Q.add (Q.neg (Q.mul (Q.mkFrac 1 2) eta)) (Q.neg (Q.mul eta (Q.mkFrac 3 2))))
                                              (Q.mul eta eta))) :=
            q_eqv_trans (q_add_assoc (Q.mkFrac 3 4) _ _)
              (q_add_congr (q_eqv_refl _) (q_eqv_symm (q_add_assoc _ _ _)))
          have hTgt : Q.eqv (Q.add (Q.mkFrac 3 4) (Q.neg (Q.add (Q.mul (Q.ofNat 2) eta) (Q.neg (Q.mul eta eta)))))
                            (Q.add (Q.mkFrac 3 4) (Q.add (Q.neg (Q.mul (Q.ofNat 2) eta)) (Q.mul eta eta))) :=
            q_add_congr (q_eqv_refl _) (q_eqv_trans (q_neg_add _ _) (q_add_congr (q_eqv_refl _) (q_neg_neg _)))
          exact q_eqv_trans (q_eqv_trans hStep' hR_clean)
            (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr hSumE (q_eqv_refl _))) (q_eqv_symm hTgt))
        exact q_eqv_trans (q_sub_congr (q_eqv_refl (Q.mkFrac 3 4)) hLHS) (q_eqv_symm hRHS)
      have hDiffNN : Q.le Q.zero (Q.sub (Q.mkFrac 3 4) (Q.add eta (Q.mul eta (Q.sub Q.one eta)))) :=
        (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm hId)).mp hProdNN
      have hStep2 : Q.le (Q.add eta (Q.mul eta (Q.sub Q.one eta))) (Q.mkFrac 3 4) := by
        have h1 := q_add_le_add hDiffNN (q_le_refl (Q.add eta (Q.mul eta (Q.sub Q.one eta))))
        exact (q_le_congr (q_zero_add _) (q_sub_add_cancel _ _)).mp h1
      exact q_le_trans hStep1 hStep2
    have hQLeOneSubSfast : Q.le (Q.mkFrac 1 4) (Q.sub Q.one sfast2) := by
      have h1 := q_add_le_add hSfastLe34 (q_le_refl (Q.neg sfast2))
      have h2 := q_add_le_add (q_le_refl (Q.mkFrac 1 4)) h1
      have hL : Q.eqv (Q.add (Q.mkFrac 1 4) (Q.add sfast2 (Q.neg sfast2))) (Q.mkFrac 1 4) :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_right_neg sfast2)) (q_add_zero _)
      have hR : Q.eqv (Q.add (Q.mkFrac 1 4) (Q.add (Q.mkFrac 3 4) (Q.neg sfast2))) (Q.sub Q.one sfast2) :=
        q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _))
          (q_add_congr (by decide : Q.eqv (Q.add (Q.mkFrac 1 4) (Q.mkFrac 3 4)) Q.one) (q_eqv_refl _))
      exact (q_le_congr hL hR).mp h2
    exact q_lt_le_trans hMesaLtQ hQLeOneSubSfast
  · intro a b ha hb u1 u2 comm
    have hDenPos : ∀ t : Q, Q.lt Q.zero (Q.add Q.one (Q.add (Q.sq t) (Q.add (Q.sq Q.zero) (Q.sq Q.zero)))) := by
      intro t
      have hnn : Q.le Q.zero (Q.add (Q.sq t) (Q.add (Q.sq Q.zero) (Q.sq Q.zero))) :=
        q_add_nonneg (q_sq_nonneg t) (q_add_nonneg (q_sq_nonneg Q.zero) (q_sq_nonneg Q.zero))
      exact (q_lt_congr (q_add_zero Q.zero) (q_eqv_refl _)).mp (q_add_lt_le (by decide : Q.lt Q.zero Q.one) hnn)
    have hDenPos2 : ∀ t : Q, Q.lt Q.zero (Q.add Q.one (Q.add (Q.sq Q.zero) (Q.add (Q.sq t) (Q.sq Q.zero)))) := by
      intro t
      have hnn : Q.le Q.zero (Q.add (Q.sq Q.zero) (Q.add (Q.sq t) (Q.sq Q.zero))) :=
        q_add_nonneg (q_sq_nonneg Q.zero) (q_add_nonneg (q_sq_nonneg t) (q_sq_nonneg Q.zero))
      exact (q_lt_congr (q_add_zero Q.zero) (q_eqv_refl _)).mp (q_add_lt_le (by decide : Q.lt Q.zero Q.one) hnn)
    have hDivZero : ∀ d : Q, Q.eqv (Q.div (Q.mul (Q.ofNat 2) Q.zero) d) Q.zero := by
      intro d; unfold Q.div
      exact q_eqv_trans (q_mul_congr (q_mul_zero (Q.ofNat 2)) (q_eqv_refl _)) (q_zero_mul _)
    have hu1y : Q.eqv u1.y Q.zero := hDivZero _
    have hu1z : Q.eqv u1.z Q.zero := hDivZero _
    have hu2x : Q.eqv u2.x Q.zero := hDivZero _
    have hu2z : Q.eqv u2.z Q.zero := hDivZero _
    have hProdNz : ∀ p q : Q, ¬ Q.eqv p Q.zero → ¬ Q.eqv q Q.zero → ¬ Q.eqv (Q.mul p q) Q.zero :=
      fun p q hp hq hpq => hq (q_mul_eq_zero_left hpq hp)
    have hu1xNz : ¬ Q.eqv u1.x Q.zero :=
      hProdNz _ _ (hProdNz (Q.ofNat 2) a (by decide) ha) (q_ne_zero_of_pos (q_inv_pos_of_pos (hDenPos a)))
    have hu2yNz : ¬ Q.eqv u2.y Q.zero :=
      hProdNz _ _ (hProdNz (Q.ofNat 2) b (by decide) hb) (q_ne_zero_of_pos (q_inv_pos_of_pos (hDenPos2 b)))
    have hz12 : Q.eqv (quatMul u1 u2).z (Q.mul u1.x u2.y) := by
      unfold quatMul quatToVec dotQ
      have ht1 : Q.eqv (Q.mul u1.z u2.w) Q.zero := q_eqv_trans (q_mul_congr hu1z (q_eqv_refl _)) (q_zero_mul _)
      have ht2 : Q.eqv (Q.mul (Q.neg u1.y) u2.x) Q.zero := q_eqv_trans (q_mul_congr (q_eqv_refl _) hu2x) (q_mul_zero _)
      have ht4 : Q.eqv (Q.mul u1.w u2.z) Q.zero := q_eqv_trans (q_mul_congr (q_eqv_refl _) hu2z) (q_mul_zero _)
      have htail : Q.eqv (Q.add (Q.mul u1.x u2.y) (Q.add (Q.mul u1.w u2.z) Q.zero)) (Q.mul u1.x u2.y) :=
        q_eqv_trans (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_add_zero _) ht4)) (q_add_zero _)
      exact q_eqv_trans (q_add_congr ht1 (q_add_congr ht2 htail))
        (q_eqv_trans (q_zero_add _) (q_zero_add _))
    have hz21 : Q.eqv (quatMul u2 u1).z (Q.neg (Q.mul u1.x u2.y)) := by
      unfold quatMul quatToVec dotQ
      have ht1 : Q.eqv (Q.mul u2.z u1.w) Q.zero := q_eqv_trans (q_mul_congr hu2z (q_eqv_refl _)) (q_zero_mul _)
      have ht3 : Q.eqv (Q.mul u2.x u1.y) Q.zero := q_eqv_trans (q_mul_congr hu2x (q_eqv_refl _)) (q_zero_mul _)
      have ht4 : Q.eqv (Q.mul u2.w u1.z) Q.zero := q_eqv_trans (q_mul_congr (q_eqv_refl _) hu1z) (q_mul_zero _)
      have htail : Q.eqv (Q.add (Q.mul u2.x u1.y) (Q.add (Q.mul u2.w u1.z) Q.zero)) Q.zero :=
        q_eqv_trans (q_add_congr ht3 (q_eqv_trans (q_add_zero _) ht4)) (q_add_zero _)
      have hmid : Q.eqv (Q.mul (Q.neg u2.y) u1.x) (Q.neg (Q.mul u1.x u2.y)) :=
        q_eqv_trans (q_neg_mul u2.y u1.x) (q_neg_congr (q_mul_comm u2.y u1.x))
      exact q_eqv_trans (q_add_congr ht1 (q_add_congr hmid htail))
        (q_eqv_trans (q_zero_add _) (q_add_zero _))
    have hcommZ : Q.eqv comm.z (Q.mul (Q.ofNat 2) (Q.mul u1.x u2.y)) := by
      unfold comm quatSub
      have h1 := q_sub_congr hz12 hz21
      unfold Q.sub at h1
      exact q_eqv_trans h1 (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_neg_neg _)) (q_eqv_symm (q_two_mul _)))
    have hcommZNz : ¬ Q.eqv comm.z Q.zero := by
      intro h0
      exact hProdNz (Q.ofNat 2) (Q.mul u1.x u2.y) (by decide) (hProdNz u1.x u2.y hu1xNz hu2yNz)
        (q_eqv_trans (q_eqv_symm hcommZ) h0)
    have hzSqPos : Q.lt Q.zero (Q.sq comm.z) := q_sq_pos_of_ne_zero hcommZNz
    unfold quatNormSq
    exact q_add_nonneg_pos (q_sq_nonneg comm.w) (q_add_nonneg_pos (q_sq_nonneg comm.x) (q_add_nonneg_pos (q_sq_nonneg comm.y) hzSqPos))

-- Section 7.3: BF16/FP32 Precision Floor Separation & U8U8 / Freivalds (Theorem 19)
private def natPow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * natPow2 k

private theorem natPow2_pos (k : Nat) : 0 < natPow2 k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ j ih => change 0 < 2 * natPow2 j; exact Nat.mul_pos (by decide) ih

private theorem natPow2_lt_succ (k : Nat) : natPow2 k < natPow2 (k + 1) := by
  have hp := natPow2_pos k
  change natPow2 k < 2 * natPow2 k
  have h2 : 2 * natPow2 k = natPow2 k + natPow2 k := by
    rw [Nat.two_mul]
  rw [h2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hp (natPow2 k)) (Nat.le_refl _)

private theorem natPow2_mono {a b : Nat} (hab : a < b) : natPow2 a < natPow2 b := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ m ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with
    | inl hlt => exact Nat.lt_trans (ih hlt) (natPow2_lt_succ m)
    | inr heq => rw [heq]; exact natPow2_lt_succ m

private def ulpFloorQ (bits : Nat) : Q :=
  Q.div Q.one (Q.ofNat (natPow2 bits))

private theorem q_ofNat_lt_ofNat {a b : Nat} (hab : a < b) : Q.lt (Q.ofNat a) (Q.ofNat b) := by
  unfold Q.lt Q.ofNat Q.den
  change Int.ofNat a * 1 < Int.ofNat b * 1
  rw [int_mul_one, int_mul_one]
  rcases nat_exists_add_of_le hab with ⟨k, hk⟩
  rw [hk]
  exact int_lt_of_exists (k := k) (by
    rw [Nat.succ_add a k]
    change Int.ofNat (a + (k + 1)) = Int.ofNat a + Int.ofNat (k + 1)
    rw [int_ofNat_add])

private theorem q_ofNat_pos_of_pos {n : Nat} (hn : 0 < n) : Q.lt Q.zero (Q.ofNat n) :=
  q_ofNat_lt_ofNat hn

private theorem ulpFloorQ_pos (bits : Nat) : Q.lt Q.zero (ulpFloorQ bits) := by
  unfold ulpFloorQ
  exact q_div_pos_of_pos (by decide) (q_ofNat_pos_of_pos (natPow2_pos bits))

private theorem q_inv_lt_inv_of_lt {a b : Q} (ha : Q.lt Q.zero a) (hab : Q.lt a b) :
    Q.lt (Q.inv b) (Q.inv a) := by
  have hb : Q.lt Q.zero b := q_lt_trans ha hab
  have haNz : ¬ Q.eqv a Q.zero := q_ne_zero_of_pos ha
  have hbNz : ¬ Q.eqv b Q.zero := q_ne_zero_of_pos hb
  have h1 := q_mul_lt_mul_of_pos_left (q_inv_pos_of_pos ha) hab
  have h2 := q_mul_lt_mul_of_pos_left (q_inv_pos_of_pos hb) h1
  have hL : Q.eqv (Q.mul (Q.inv b) (Q.mul (Q.inv a) a)) (Q.inv b) :=
    q_eqv_trans (q_mul_congr (q_eqv_refl _) (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel haNz))) (q_mul_one _)
  have hR : Q.eqv (Q.mul (Q.inv b) (Q.mul (Q.inv a) b)) (Q.inv a) :=
    q_eqv_trans (q_mul_left_comm (Q.inv b) (Q.inv a) b)
      (q_eqv_trans (q_mul_congr (q_eqv_refl _) (q_eqv_trans (q_mul_comm _ _) (q_mul_inv_cancel hbNz))) (q_mul_one _))
  exact (q_lt_congr hL hR).mp h2

private theorem ulpFloorQ_antimono {k1 k2 : Nat} (hk : k1 < k2) :
    Q.lt (ulpFloorQ k2) (ulpFloorQ k1) := by
  unfold ulpFloorQ Q.div
  have hInv := q_inv_lt_inv_of_lt (q_ofNat_pos_of_pos (natPow2_pos k1)) (q_ofNat_lt_ofNat (natPow2_mono hk))
  exact (q_lt_congr (q_eqv_symm (q_one_mul _)) (q_eqv_symm (q_one_mul _))).mp hInv

private def vecGetInt : List Int → Nat → Int
  | [], 0 => 0
  | [], _ + 1 => 0
  | a :: _, 0 => a
  | _ :: xs, k + 1 => vecGetInt xs k

private def dotInt : List Int → List Int → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

private def flipBitInt : Nat → List Int → List Int
  | _, [] => []
  | 0, b :: bs => (1 - b) :: bs
  | k + 1, b :: bs => b :: flipBitInt k bs

private def intDivides (p a : Int) : Prop := ∃ k : Int, a = p * k

private theorem dotInt_flipBitInt_diff (j : Nat) (d v : List Int)
    (hjd : j < d.length) (hdv : d.length = v.length) (hbin : ∀ x ∈ v, x = 0 ∨ x = 1) :
    dotInt d (flipBitInt j v) - dotInt d v = vecGetInt d j ∨
    dotInt d (flipBitInt j v) - dotInt d v = -(vecGetInt d j) := by
  induction j generalizing d v with
  | zero =>
    cases d with
    | nil => exact False.elim (Nat.not_lt_zero 0 hjd)
    | cons a as =>
      cases v with
      | nil => exact False.elim (Nat.noConfusion hdv)
      | cons b bs =>
        cases hbin b (List.Mem.head bs) with
        | inl hb0 =>
          left
          rw [hb0]
          change (a * (1 - 0) + dotInt as bs) - (a * 0 + dotInt as bs) = a
          rw [int_mul_zero, int_zero_add]
          have h10 : (1 - (0 : Int)) = 1 := rfl
          rw [h10, int_mul_one, int_sub_eq_add_neg, int_add_comm a (dotInt as bs),
              int_add_assoc (dotInt as bs) a (-(dotInt as bs)), int_add_comm a (-(dotInt as bs)),
              ← int_add_assoc (dotInt as bs) (-(dotInt as bs)) a, int_add_right_neg, int_zero_add]
        | inr hb1 =>
          right
          rw [hb1]
          change (a * (1 - 1) + dotInt as bs) - (a * 1 + dotInt as bs) = -a
          have h11 : (1 - (1 : Int)) = 0 := rfl
          rw [h11, int_mul_zero, int_zero_add, int_mul_one, int_sub_eq_add_neg, int_neg_add,
              int_add_comm (-a) (-(dotInt as bs)), ← int_add_assoc (dotInt as bs) (-(dotInt as bs)) (-a),
              int_add_right_neg, int_zero_add]
  | succ k ih =>
    cases d with
    | nil => exact False.elim (Nat.not_lt_zero _ hjd)
    | cons a as =>
      cases v with
      | nil => exact False.elim (Nat.noConfusion hdv)
      | cons b bs =>
        have hSub := ih as bs (Nat.lt_of_succ_lt_succ hjd) (Nat.succ.inj hdv) (fun x hx => hbin x (List.Mem.tail b hx))
        change (a * b + dotInt as (flipBitInt k bs)) - (a * b + dotInt as bs) = vecGetInt as k ∨
               (a * b + dotInt as (flipBitInt k bs)) - (a * b + dotInt as bs) = -(vecGetInt as k)
        have hCancel : (a * b + dotInt as (flipBitInt k bs)) - (a * b + dotInt as bs) =
                       dotInt as (flipBitInt k bs) - dotInt as bs := by
          rw [int_sub_eq_add_neg, int_neg_add, int_add_4 (a * b) (dotInt as (flipBitInt k bs)) (-(a * b)) (-(dotInt as bs)),
              int_add_right_neg, int_zero_add, int_sub_eq_add_neg]
        rw [hCancel]
        exact hSub

private theorem not_intDivides_of_pos_lt {p a : Int} (hp : 1 < p) (ha0 : 0 < a) (hap : a < p) :
    ¬ intDivides p a := by
  intro ⟨k, hk⟩
  have hp0 : 0 < p := int_lt_trans (by decide : (0 : Int) < 1) hp
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change a = p * 0 at hk
      rw [int_mul_zero] at hk
      rw [hk] at ha0
      exact int_not_lt_and_ge ha0 (int_le_refl 0)
    | succ j =>
      have hGe1 : (1 : Int) ≤ Int.ofNat (j + 1) := int_le_of_exists (k := j) (by rw [Nat.add_comm j 1]; rfl)
      have hMul := int_mul_le_mul_of_nonneg_left (int_le_of_lt hp0) hGe1
      rw [int_mul_one, ← hk] at hMul
      exact int_not_lt_and_ge hap hMul
  | negSucc m =>
    have hNeg : Int.negSucc m = -Int.ofNat (m + 1) := rfl
    have hkLe : Int.negSucc m ≤ 0 := by
      have hPos : (0 : Int) ≤ Int.ofNat (m + 1) := int_le_of_exists (k := m + 1) (int_zero_add _).symm
      rw [hNeg]
      have hn := int_neg_le_neg hPos
      exact hn
    have hMul := int_mul_le_mul_of_nonneg_left (int_le_of_lt hp0) hkLe
    rw [int_mul_zero, ← hk] at hMul
    exact int_not_lt_and_ge ha0 hMul

private theorem freivalds_bit_flip_detection (p : Int) (n j : Nat) (d v : List Int)
    (hjd : j < n) (hd : d.length = n) (hv : v.length = n)
    (hbin : ∀ x ∈ v, x = 0 ∨ x = 1) (hndiv : ¬ intDivides p (vecGetInt d j)) :
    ¬ (intDivides p (dotInt d v) ∧ intDivides p (dotInt d (flipBitInt j v))) := by
  intro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  have hDiff := dotInt_flipBitInt_diff j d v (hd ▸ hjd) (hd.trans hv.symm) hbin
  have hDiffMul : dotInt d (flipBitInt j v) - dotInt d v = p * (k2 - k1) := by
    rw [hk1, hk2, int_sub_eq_add_neg, int_sub_eq_add_neg k2 k1, int_mul_add, int_mul_neg]
  cases hDiff with
  | inl hEq =>
    rw [hEq] at hDiffMul
    exact hndiv ⟨k2 - k1, hDiffMul⟩
  | inr hNeg =>
    rw [hNeg] at hDiffMul
    have hPos : vecGetInt d j = p * (k1 - k2) := by
      have h1 := congrArg Neg.neg hDiffMul
      rw [int_neg_neg, ← int_mul_neg] at h1
      have hNegSub : -(k2 - k1) = k1 - k2 := by
        rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, int_sub_eq_add_neg]
      rw [hNegSub] at h1
      exact h1
    exact hndiv ⟨k1 - k2, hPos⟩

-- Theorem 19: BF16 vs FP32 Condition-Number Floor Separation, U8U8 INT32 Bound & Freivalds Z/pZ Detection
theorem bridge_bf16_fp32_precision_floor_and_freivalds_u8u8 :
    (∀ k1 k2 : Nat, k1 < k2 → Q.lt (ulpFloorQ k2) (ulpFloorQ k1) ∧ Q.lt Q.zero (ulpFloorQ k2)) ∧
    (∀ (kappa : Q) (k1 k2 : Nat), Q.lt Q.zero kappa → k1 < k2 →
      Q.lt (Q.mul kappa (ulpFloorQ k2)) (Q.mul kappa (ulpFloorQ k1))) ∧
    (∀ n a b : Nat, n ≤ u8u8MaxN → a ≤ 255 → b ≤ 255 → n * (a * b) ≤ natPow2 31 - 1) ∧
    (∀ (p : Int) (n j : Nat) (d v : List Int),
      j < n → d.length = n → v.length = n → (∀ x ∈ v, x = 0 ∨ x = 1) →
      ¬ intDivides p (vecGetInt d j) →
      ¬ (intDivides p (dotInt d v) ∧ intDivides p (dotInt d (flipBitInt j v)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k1 k2 hk
    exact ⟨ulpFloorQ_antimono hk, ulpFloorQ_pos k2⟩
  · intro kappa k1 k2 hkappa hk
    exact q_mul_lt_mul_of_pos_left hkappa (ulpFloorQ_antimono hk)
  · intro n a b hn ha hb
    have hab : a * b ≤ 255 * 255 := Nat.mul_le_mul ha hb
    have hnab : n * (a * b) ≤ u8u8MaxN * (255 * 255) := Nat.mul_le_mul hn hab
    exact Nat.le_trans hnab (by decide : u8u8MaxN * (255 * 255) ≤ natPow2 31 - 1)
  · intro p n j d v hjd hd hv hbin hndiv
    exact freivalds_bit_flip_detection p n j d v hjd hd hv hbin hndiv

-- Section 7.4: Weft Quaternion Rollback & Al-Kashi L=1/625 vs A2 CG Residual Spike (Theorem 20)
private theorem q_neg_mul_pair (a b : Q) :
    Q.eqv (Q.add (Q.mul a b) (Q.mul (Q.neg b) a)) Q.zero := by
  have h1 := q_eqv_trans (q_neg_mul b a) (q_neg_congr (q_mul_comm b a))
  exact q_eqv_trans (q_add_congr (q_eqv_refl _) h1) (q_add_right_neg (Q.mul a b))

private theorem q_mul_neg_pair (a b : Q) :
    Q.eqv (Q.add (Q.mul a b) (Q.mul b (Q.neg a))) Q.zero := by
  have h1 := q_eqv_trans (q_mul_neg b a) (q_neg_congr (q_mul_comm b a))
  exact q_eqv_trans (q_add_congr (q_eqv_refl _) h1) (q_add_right_neg (Q.mul a b))

private theorem q_neg_mul_neg (a : Q) : Q.eqv (Q.mul (Q.neg a) (Q.neg a)) (Q.sq a) :=
  q_eqv_trans (q_neg_mul a (Q.neg a)) (q_eqv_trans (q_neg_congr (q_mul_neg a a)) (q_neg_neg (Q.sq a)))

private theorem q_sum4_0123 (a0 a1 a2 a3 b0 b1 b2 b3 : Q)
    (h0 : Q.eqv a0 b0) (h1 : Q.eqv a1 b1) (h2 : Q.eqv a2 b2) (h3 : Q.eqv a3 b3) :
    Q.eqv (Q.add a0 (Q.add a1 (Q.add a2 (Q.add a3 Q.zero))))
          (Q.add b0 (Q.add b1 (Q.add b2 (Q.add b3 Q.zero)))) :=
  q_add_congr h0 (q_add_congr h1 (q_add_congr h2 (q_add_congr h3 (q_eqv_refl Q.zero))))

private theorem q_sum4_1032 (a0 a1 a2 a3 : Q) :
    Q.eqv (Q.add a0 (Q.add a1 (Q.add a2 (Q.add a3 Q.zero))))
          (Q.add a1 (Q.add a0 (Q.add a3 (Q.add a2 Q.zero)))) := by
  have h1 : Q.eqv (Q.add a2 (Q.add a3 Q.zero)) (Q.add a3 (Q.add a2 Q.zero)) :=
    q_eqv_trans (q_add_congr (q_eqv_refl a2) (q_add_zero a3))
      (q_eqv_trans (q_add_comm a2 a3) (q_add_congr (q_eqv_refl a3) (q_eqv_symm (q_add_zero a2))))
  have h2 : Q.eqv (Q.add a0 (Q.add a1 (Q.add a3 (Q.add a2 Q.zero))))
                  (Q.add a1 (Q.add a0 (Q.add a3 (Q.add a2 Q.zero)))) :=
    q_add_left_comm a0 a1 (Q.add a3 (Q.add a2 Q.zero))
  exact q_eqv_trans (q_add_congr (q_eqv_refl a0) (q_add_congr (q_eqv_refl a1) h1)) h2

private theorem q_sum4_2301 (a0 a1 a2 a3 : Q) :
    Q.eqv (Q.add a0 (Q.add a1 (Q.add a2 (Q.add a3 Q.zero))))
          (Q.add a2 (Q.add a3 (Q.add a0 (Q.add a1 Q.zero)))) := by
  have hL : Q.eqv (Q.add a0 (Q.add a1 (Q.add a2 (Q.add a3 Q.zero))))
                  (Q.add (Q.add a0 a1) (Q.add a2 (Q.add a3 Q.zero))) :=
    q_eqv_symm (q_add_assoc a0 a1 _)
  have hR : Q.eqv (Q.add (Q.add a2 (Q.add a3 Q.zero)) (Q.add a0 a1))
                  (Q.add a2 (Q.add a3 (Q.add a0 (Q.add a1 Q.zero)))) :=
    q_eqv_trans (q_add_assoc a2 (Q.add a3 Q.zero) (Q.add a0 a1))
      (q_add_congr (q_eqv_refl a2) (q_eqv_trans (q_add_assoc a3 Q.zero (Q.add a0 a1))
        (q_add_congr (q_eqv_refl a3) (q_eqv_trans (q_zero_add (Q.add a0 a1))
          (q_add_congr (q_eqv_refl a0) (q_eqv_symm (q_add_zero a1)))))))
  exact q_eqv_trans hL (q_eqv_trans (q_add_comm (Q.add a0 a1) _) hR)

private theorem q_sum4_3210 (a0 a1 a2 a3 : Q) :
    Q.eqv (Q.add a0 (Q.add a1 (Q.add a2 (Q.add a3 Q.zero))))
          (Q.add a3 (Q.add a2 (Q.add a1 (Q.add a0 Q.zero)))) := by
  have h1 := q_sum4_2301 a0 a1 a2 a3
  have h2 := q_sum4_1032 a2 a3 a0 a1
  exact q_eqv_trans h1 h2

private theorem q_dot4_diag_base (u0 u1 u2 u3 w x y z : Q)
    (h0 : Q.eqv u0 (Q.sq w)) (h1 : Q.eqv u1 (Q.sq x))
    (h2 : Q.eqv u2 (Q.sq y)) (h3 : Q.eqv u3 (Q.sq z)) :
    Q.eqv (Q.add u0 (Q.add u1 (Q.add u2 (Q.add u3 Q.zero))))
          (Q.mul (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) Q.one) := by
  have hS := q_sum4_0123 u0 u1 u2 u3 (Q.sq w) (Q.sq x) (Q.sq y) (Q.sq z) h0 h1 h2 h3
  have hT : Q.eqv (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.add (Q.sq z) Q.zero))))
                  (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) :=
    q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_zero _)))
  exact q_eqv_trans hS (q_eqv_trans hT (q_eqv_symm (q_mul_one _)))

private theorem q_dot4_diag_0123 (x0 x1 x2 x3 y0 y1 y2 y3 w x y z : Q)
    (h0 : Q.eqv (Q.mul x0 y0) (Q.sq w)) (h1 : Q.eqv (Q.mul x1 y1) (Q.sq x))
    (h2 : Q.eqv (Q.mul x2 y2) (Q.sq y)) (h3 : Q.eqv (Q.mul x3 y3) (Q.sq z)) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
          (Q.mul (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) Q.one) :=
  q_dot4_diag_base _ _ _ _ w x y z h0 h1 h2 h3

private theorem q_dot4_diag_1032 (x0 x1 x2 x3 y0 y1 y2 y3 w x y z : Q)
    (h0 : Q.eqv (Q.mul x0 y0) (Q.sq x)) (h1 : Q.eqv (Q.mul x1 y1) (Q.sq w))
    (h2 : Q.eqv (Q.mul x2 y2) (Q.sq z)) (h3 : Q.eqv (Q.mul x3 y3) (Q.sq y)) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
          (Q.mul (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) Q.one) :=
  q_eqv_trans (q_sum4_1032 (Q.mul x0 y0) (Q.mul x1 y1) (Q.mul x2 y2) (Q.mul x3 y3))
    (q_dot4_diag_base _ _ _ _ w x y z h1 h0 h3 h2)

private theorem q_dot4_diag_2301 (x0 x1 x2 x3 y0 y1 y2 y3 w x y z : Q)
    (h0 : Q.eqv (Q.mul x0 y0) (Q.sq y)) (h1 : Q.eqv (Q.mul x1 y1) (Q.sq z))
    (h2 : Q.eqv (Q.mul x2 y2) (Q.sq w)) (h3 : Q.eqv (Q.mul x3 y3) (Q.sq x)) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
          (Q.mul (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) Q.one) :=
  q_eqv_trans (q_sum4_2301 (Q.mul x0 y0) (Q.mul x1 y1) (Q.mul x2 y2) (Q.mul x3 y3))
    (q_dot4_diag_base _ _ _ _ w x y z h2 h3 h0 h1)

private theorem q_dot4_diag_3210 (x0 x1 x2 x3 y0 y1 y2 y3 w x y z : Q)
    (h0 : Q.eqv (Q.mul x0 y0) (Q.sq z)) (h1 : Q.eqv (Q.mul x1 y1) (Q.sq y))
    (h2 : Q.eqv (Q.mul x2 y2) (Q.sq x)) (h3 : Q.eqv (Q.mul x3 y3) (Q.sq w)) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
          (Q.mul (Q.add (Q.sq w) (Q.add (Q.sq x) (Q.add (Q.sq y) (Q.sq z)))) Q.one) :=
  q_eqv_trans (q_sum4_3210 (Q.mul x0 y0) (Q.mul x1 y1) (Q.mul x2 y2) (Q.mul x3 y3))
    (q_dot4_diag_base _ _ _ _ w x y z h3 h2 h1 h0)

private theorem q_dot4_pair_01_23 (x0 x1 x2 x3 y0 y1 y2 y3 : Q)
    (h01 : Q.eqv (Q.add (Q.mul x0 y0) (Q.mul x1 y1)) Q.zero)
    (h23 : Q.eqv (Q.add (Q.mul x2 y2) (Q.mul x3 y3)) Q.zero) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3]) Q.zero := by
  have h0 : Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
                  (Q.add (Q.add (Q.mul x0 y0) (Q.mul x1 y1)) (Q.add (Q.mul x2 y2) (Q.mul x3 y3))) :=
    q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_zero _))))
      (q_eqv_symm (q_add_assoc _ _ _))
  exact q_eqv_trans h0 (q_eqv_trans (q_add_congr h01 h23) (q_add_zero Q.zero))

private theorem q_dot4_pair_02_13 (x0 x1 x2 x3 y0 y1 y2 y3 : Q)
    (h02 : Q.eqv (Q.add (Q.mul x0 y0) (Q.mul x2 y2)) Q.zero)
    (h13 : Q.eqv (Q.add (Q.mul x1 y1) (Q.mul x3 y3)) Q.zero) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3]) Q.zero := by
  have h0 : Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
                  (Q.add (Q.add (Q.mul x0 y0) (Q.mul x2 y2)) (Q.add (Q.mul x1 y1) (Q.mul x3 y3))) :=
    q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_zero _))))
      (q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _)) (q_add_4 _ _ _ _))
  exact q_eqv_trans h0 (q_eqv_trans (q_add_congr h02 h13) (q_add_zero Q.zero))

private theorem q_dot4_pair_03_12 (x0 x1 x2 x3 y0 y1 y2 y3 : Q)
    (h03 : Q.eqv (Q.add (Q.mul x0 y0) (Q.mul x3 y3)) Q.zero)
    (h12 : Q.eqv (Q.add (Q.mul x1 y1) (Q.mul x2 y2)) Q.zero) :
    Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3]) Q.zero := by
  have h0 : Q.eqv (dotQ [x0, x1, x2, x3] [y0, y1, y2, y3])
                  (Q.add (Q.add (Q.mul x0 y0) (Q.mul x3 y3)) (Q.add (Q.mul x1 y1) (Q.mul x2 y2))) :=
    q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) (q_add_zero _))))
      (q_eqv_trans (q_eqv_symm (q_add_assoc _ _ _))
        (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_comm _ _)) (q_add_4 _ _ _ _)))
  exact q_eqv_trans h0 (q_eqv_trans (q_add_congr h03 h12) (q_add_zero Q.zero))

private theorem q_neg_neg_mul (a b : Q) : Q.eqv (Q.mul (Q.neg (Q.neg a)) b) (Q.mul a b) :=
  q_mul_congr (q_neg_neg a) (q_eqv_refl b)

private theorem q_mul_neg_neg_rhs (a b : Q) : Q.eqv (Q.mul a (Q.neg (Q.neg b))) (Q.mul a b) :=
  q_mul_congr (q_eqv_refl a) (q_neg_neg b)

private theorem q_mul_neg_symm (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.mul b (Q.neg a)) :=
  q_mul_comm (Q.neg a) b

private theorem qt_id (a b : Q) : Q.eqv (Q.mul a b) (Q.mul a b) := q_eqv_refl _
private theorem qt_id_sw (a b : Q) : Q.eqv (Q.mul a b) (Q.mul b a) := q_mul_comm a b
private theorem qt_nl (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.neg (Q.mul a b)) := q_neg_mul a b
private theorem qt_nl_sw (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.neg (Q.mul b a)) :=
  q_eqv_trans (q_neg_mul a b) (q_neg_congr (q_mul_comm a b))
private theorem qt_nr (a b : Q) : Q.eqv (Q.mul a (Q.neg b)) (Q.neg (Q.mul a b)) := q_mul_neg a b
private theorem qt_nr_sw (a b : Q) : Q.eqv (Q.mul a (Q.neg b)) (Q.neg (Q.mul b a)) :=
  q_eqv_trans (q_mul_neg a b) (q_neg_congr (q_mul_comm a b))
private theorem qt_nnl (a b : Q) : Q.eqv (Q.mul (Q.neg (Q.neg a)) b) (Q.mul a b) := q_neg_neg_mul a b
private theorem qt_nnl_sw (a b : Q) : Q.eqv (Q.mul (Q.neg (Q.neg a)) b) (Q.mul b a) :=
  q_eqv_trans (q_neg_neg_mul a b) (q_mul_comm a b)
private theorem qt_nnr (a b : Q) : Q.eqv (Q.mul a (Q.neg (Q.neg b))) (Q.mul a b) := q_mul_neg_neg_rhs a b
private theorem qt_nnr_sw (a b : Q) : Q.eqv (Q.mul a (Q.neg (Q.neg b))) (Q.mul b a) :=
  q_eqv_trans (q_mul_neg_neg_rhs a b) (q_mul_comm a b)
private theorem qt_nl_nr (a b : Q) : Q.eqv (Q.mul (Q.neg a) (Q.neg b)) (Q.mul a b) :=
  q_eqv_trans (q_neg_mul a (Q.neg b)) (q_eqv_trans (q_neg_congr (q_mul_neg a b)) (q_neg_neg (Q.mul a b)))
private theorem qt_nl_nr_sw (a b : Q) : Q.eqv (Q.mul (Q.neg a) (Q.neg b)) (Q.mul b a) :=
  q_eqv_trans (qt_nl_nr a b) (q_mul_comm a b)
private theorem qt_nnl_nr (a b : Q) : Q.eqv (Q.mul (Q.neg (Q.neg a)) (Q.neg b)) (Q.neg (Q.mul a b)) :=
  q_eqv_trans (q_mul_congr (q_neg_neg a) (q_eqv_refl (Q.neg b))) (q_mul_neg a b)
private theorem qt_nnl_nr_sw (a b : Q) : Q.eqv (Q.mul (Q.neg (Q.neg a)) (Q.neg b)) (Q.neg (Q.mul b a)) :=
  q_eqv_trans (qt_nnl_nr a b) (q_neg_congr (q_mul_comm a b))
private theorem qt_nl_nnr (a b : Q) : Q.eqv (Q.mul (Q.neg a) (Q.neg (Q.neg b))) (Q.neg (Q.mul a b)) :=
  q_eqv_trans (q_mul_congr (q_eqv_refl (Q.neg a)) (q_neg_neg b)) (q_neg_mul a b)
private theorem qt_nl_nnr_sw (a b : Q) : Q.eqv (Q.mul (Q.neg a) (Q.neg (Q.neg b))) (Q.neg (Q.mul b a)) :=
  q_eqv_trans (qt_nl_nnr a b) (q_neg_congr (q_mul_comm a b))
private theorem q_cancel_pos_neg {p1 p2 x : Q} (h1 : Q.eqv p1 x) (h2 : Q.eqv p2 (Q.neg x)) :
    Q.eqv (Q.add p1 p2) Q.zero :=
  q_eqv_trans (q_add_congr h1 h2) (q_add_right_neg x)
private theorem q_cancel_neg_pos {p1 p2 x : Q} (h1 : Q.eqv p1 (Q.neg x)) (h2 : Q.eqv p2 x) :
    Q.eqv (Q.add p1 p2) Q.zero :=
  q_eqv_trans (q_add_congr h1 h2) (q_add_left_neg x)

private theorem quatLeftMat_isRectMat (q : Quat) : isRectMat 4 4 (quatLeftMat q) :=
  ⟨rfl, fun r hr => by
    cases hr with | head _ => rfl | tail _ h1 =>
    cases h1 with | head _ => rfl | tail _ h2 =>
    cases h2 with | head _ => rfl | tail _ h3 =>
    cases h3 with | head _ => rfl | tail _ h4 => cases h4⟩

private theorem quatRightMat_isRectMat (q : Quat) : isRectMat 4 4 (quatRightMat q) :=
  ⟨rfl, fun r hr => by
    cases hr with | head _ => rfl | tail _ h1 =>
    cases h1 with | head _ => rfl | tail _ h2 =>
    cases h2 with | head _ => rfl | tail _ h3 =>
    cases h3 with | head _ => rfl | tail _ h4 => cases h4⟩

private theorem quatConj_mul_cancel_left (q s : Quat) :
    quatEqv (quatMul (quatConj q) (quatMul q s)) (quatScale (quatNormSq q) s) := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hLqSq : isRectMat 4 4 (quatLeftMat ⟨q0, q1, q2, q3⟩) := quatLeftMat_isRectMat _
  have hLcSq : isRectMat 4 4 (quatLeftMat (quatConj ⟨q0, q1, q2, q3⟩)) := quatLeftMat_isRectMat _
  have hMatProd : matEqv (matMul 4 (quatLeftMat (quatConj ⟨q0, q1, q2, q3⟩)) (quatLeftMat ⟨q0, q1, q2, q3⟩))
                         (matScale (quatNormSq ⟨q0, q1, q2, q3⟩) (idMat 4)) := by
    have z0 : ∀ x : Q, Q.eqv x Q.zero → Q.eqv x (Q.mul (quatNormSq ⟨q0, q1, q2, q3⟩) Q.zero) :=
      fun _ hx => q_eqv_trans hx (q_eqv_symm (q_mul_zero _))
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · exact ⟨(q_dot4_diag_0123 _ _ _ _ _ _ _ _ q0 q1 q2 q3 (q_eqv_refl _) (q_mul_neg_neg_rhs _ _) (q_mul_neg_neg_rhs _ _) (q_mul_neg_neg_rhs _ _)),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nl q1 q0) (qt_nnr_sw q0 q1)) (q_cancel_pos_neg (qt_nnr q3 q2) (qt_nl_nnr_sw q2 q3)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nl q2 q0) (qt_nnr_sw q0 q2)) (q_cancel_neg_pos (qt_nl_nnr q3 q1) (qt_nnr_sw q1 q3)))),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nl q3 q0) (qt_nnr_sw q0 q3)) (q_cancel_pos_neg (qt_nnr q2 q1) (qt_nl_nnr_sw q1 q2)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nr q0 q1) (qt_id_sw q1 q0)) (q_cancel_pos_neg (qt_nnr q2 q3) (qt_nr_sw q3 q2)))),
        (q_dot4_diag_1032 _ _ _ _ _ _ _ _ q0 q1 q2 q3 (q_neg_mul_neg _) (q_eqv_refl _) (q_mul_neg_neg_rhs _ _) (q_neg_mul_neg _)),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q2 q1) (qt_nr_sw q1 q2)) (q_cancel_neg_pos (qt_nl q3 q0) (qt_nnr_sw q0 q3)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q3 q1) (qt_nl_nnr_sw q1 q3)) (q_cancel_pos_neg (qt_id q2 q0) (qt_nr_sw q0 q2)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nr q0 q2) (qt_id_sw q2 q0)) (q_cancel_neg_pos (qt_nr q1 q3) (qt_nnr_sw q3 q1)))),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q1 q2) (qt_nl_nnr_sw q2 q1)) (q_cancel_neg_pos (qt_nr q0 q3) (qt_id_sw q3 q0)))),
        (q_dot4_diag_2301 _ _ _ _ _ _ _ _ q0 q1 q2 q3 (q_neg_mul_neg _) (q_neg_mul_neg _) (q_eqv_refl _) (q_mul_neg_neg_rhs _ _)),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q3 q2) (qt_nr_sw q2 q3)) (q_cancel_neg_pos (qt_nl q1 q0) (qt_nnr_sw q0 q1)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_neg_pos (qt_nr q0 q3) (qt_id_sw q3 q0)) (q_cancel_pos_neg (qt_nnr q1 q2) (qt_nr_sw q2 q1)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q1 q3) (qt_nr_sw q3 q1)) (q_cancel_pos_neg (qt_nnr q0 q2) (qt_nl_sw q2 q0)))),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nl_nr q2 q3) (qt_nl_nnr_sw q3 q2)) (q_cancel_neg_pos (qt_nr q0 q1) (qt_id_sw q1 q0)))),
        (q_dot4_diag_3210 _ _ _ _ _ _ _ _ q0 q1 q2 q3 (q_neg_mul_neg _) (q_mul_neg_neg_rhs _ _) (q_neg_mul_neg _) (q_eqv_refl _)), trivial⟩
  have h1 := matVec_matMul 4 4 4 (quatLeftMat (quatConj ⟨q0, q1, q2, q3⟩)) (quatLeftMat ⟨q0, q1, q2, q3⟩) hLcSq hLqSq (quatToVec s) rfl
  have h2 := vecEqv_trans (vecEqv_symm h1)
    (vecEqv_trans (matEqv_congr_matVec hMatProd (quatToVec s))
      (vecEqv_trans (matVec_matScale (quatNormSq ⟨q0, q1, q2, q3⟩) (idMat 4) (quatToVec s))
        (vecScale_congr (q_eqv_refl (quatNormSq ⟨q0, q1, q2, q3⟩)) (matVec_idMat_eqv 4 (quatToVec s) rfl))))
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩

private theorem q_mul_neg_neg_symm (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.mul (Q.neg b) a) :=
  q_eqv_trans (q_neg_mul a b) (q_eqv_trans (q_neg_congr (q_mul_comm a b)) (q_eqv_symm (q_neg_mul b a)))

private theorem quatMul_conj_right_cancel (a b : Quat) :
    quatEqv (quatMul (quatMul a (quatConj b)) b) (quatScale (quatNormSq b) a) := by
  rcases b with ⟨b0, b1, b2, b3⟩
  have hRbSq : isRectMat 4 4 (quatRightMat ⟨b0, b1, b2, b3⟩) := quatRightMat_isRectMat _
  have hRcSq : isRectMat 4 4 (quatRightMat (quatConj ⟨b0, b1, b2, b3⟩)) := quatRightMat_isRectMat _
  have hRightEqv : ∀ p r : Quat, vecEqv (quatToVec (quatMul p r)) (matVec (quatRightMat r) (quatToVec p)) := by
    intro p r
    unfold quatMul quatToVec quatRightMat dotQ
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · exact q_sum4_0123 _ _ _ _ _ _ _ _
        (q_mul_comm p.w r.w) (q_mul_neg_neg_symm p.x r.x) (q_mul_neg_neg_symm p.y r.y) (q_mul_neg_neg_symm p.z r.z)
    · exact q_eqv_trans (q_sum4_1032 (Q.mul p.x r.w) (Q.mul p.w r.x) (Q.mul (Q.neg p.z) r.y) (Q.mul p.y r.z))
        (q_sum4_0123 _ _ _ _ _ _ _ _
          (q_mul_comm p.w r.x) (q_mul_comm p.x r.w) (q_mul_comm p.y r.z) (q_mul_neg_neg_symm p.z r.y))
    · exact q_eqv_trans (q_sum4_2301 (Q.mul p.y r.w) (Q.mul p.z r.x) (Q.mul p.w r.y) (Q.mul (Q.neg p.x) r.z))
        (q_sum4_0123 _ _ _ _ _ _ _ _
          (q_mul_comm p.w r.y) (q_mul_neg_neg_symm p.x r.z) (q_mul_comm p.y r.w) (q_mul_comm p.z r.x))
    · exact q_eqv_trans (q_sum4_3210 (Q.mul p.z r.w) (Q.mul (Q.neg p.y) r.x) (Q.mul p.x r.y) (Q.mul p.w r.z))
        (q_sum4_0123 _ _ _ _ _ _ _ _
          (q_mul_comm p.w r.z) (q_mul_comm p.x r.y) (q_mul_neg_neg_symm p.y r.x) (q_mul_comm p.z r.w))
  have hMatProd : matEqv (matMul 4 (quatRightMat ⟨b0, b1, b2, b3⟩) (quatRightMat (quatConj ⟨b0, b1, b2, b3⟩)))
                         (matScale (quatNormSq ⟨b0, b1, b2, b3⟩) (idMat 4)) := by
    have z0 : ∀ x : Q, Q.eqv x Q.zero → Q.eqv x (Q.mul (quatNormSq ⟨b0, b1, b2, b3⟩) Q.zero) :=
      fun _ hx => q_eqv_trans hx (q_eqv_symm (q_mul_zero _))
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · exact ⟨(q_dot4_diag_0123 _ _ _ _ _ _ _ _ b0 b1 b2 b3 (q_eqv_refl _) (q_neg_mul_neg _) (q_neg_mul_neg _) (q_neg_mul_neg _)),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b1 b0) (qt_nr_sw b0 b1)) (q_cancel_neg_pos (qt_nnl_nr b3 b2) (qt_nl_nr_sw b2 b3)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b2 b0) (qt_nr_sw b0 b2)) (q_cancel_pos_neg (qt_nl_nr b3 b1) (qt_nnl_nr_sw b1 b3)))),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b3 b0) (qt_nr_sw b0 b3)) (q_cancel_neg_pos (qt_nnl_nr b2 b1) (qt_nl_nr_sw b1 b2)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_id b0 b1) (qt_nl_sw b1 b0)) (q_cancel_neg_pos (qt_nl b2 b3) (qt_nl_nr_sw b3 b2)))),
        (q_dot4_diag_1032 _ _ _ _ _ _ _ _ b0 b1 b2 b3 (q_neg_neg_mul _ _) (q_eqv_refl _) (q_neg_neg_mul _ _) (q_neg_mul_neg _)),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b2 b1) (qt_nnl_nr_sw b1 b2)) (q_cancel_neg_pos (qt_nl b3 b0) (qt_id_sw b0 b3)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b3 b1) (qt_nl_sw b1 b3)) (q_cancel_pos_neg (qt_nnl b2 b0) (qt_nr_sw b0 b2)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_id b0 b2) (qt_nl_sw b2 b0)) (q_cancel_pos_neg (qt_nl_nr b1 b3) (qt_nl_sw b3 b1)))),
        (z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b1 b2) (qt_nl_sw b2 b1)) (q_cancel_neg_pos (qt_nr b0 b3) (qt_nnl_sw b3 b0)))),
        (q_dot4_diag_2301 _ _ _ _ _ _ _ _ b0 b1 b2 b3 (q_neg_neg_mul _ _) (q_neg_mul_neg _) (q_eqv_refl _) (q_neg_neg_mul _ _)),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b3 b2) (qt_nnl_nr_sw b2 b3)) (q_cancel_neg_pos (qt_nl b1 b0) (qt_id_sw b0 b1)))), trivial⟩
    · exact ⟨(z0 _ (q_dot4_pair_03_12 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_id b0 b3) (qt_nl_sw b3 b0)) (q_cancel_neg_pos (qt_nl b1 b2) (qt_nl_nr_sw b2 b1)))),
        (z0 _ (q_dot4_pair_02_13 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b1 b3) (qt_nnl_nr_sw b3 b1)) (q_cancel_pos_neg (qt_id b0 b2) (qt_nl_sw b2 b0)))),
        (z0 _ (q_dot4_pair_01_23 _ _ _ _ _ _ _ _ (q_cancel_pos_neg (qt_nnl b2 b3) (qt_nl_sw b3 b2)) (q_cancel_neg_pos (qt_nr b0 b1) (qt_nnl_sw b1 b0)))),
        (q_dot4_diag_3210 _ _ _ _ _ _ _ _ b0 b1 b2 b3 (q_neg_neg_mul _ _) (q_neg_neg_mul _ _) (q_neg_mul_neg _) (q_eqv_refl _)), trivial⟩
  have hStep1 := hRightEqv (quatMul a (quatConj ⟨b0, b1, b2, b3⟩)) ⟨b0, b1, b2, b3⟩
  have hStep2 := matVec_congr (A := quatRightMat ⟨b0, b1, b2, b3⟩) (hRightEqv a (quatConj ⟨b0, b1, b2, b3⟩))
  have hStep3 := matVec_matMul 4 4 4 (quatRightMat ⟨b0, b1, b2, b3⟩) (quatRightMat (quatConj ⟨b0, b1, b2, b3⟩)) hRbSq hRcSq (quatToVec a) rfl
  have hChain := vecEqv_trans (vecEqv_trans hStep1 hStep2) (vecEqv_symm hStep3)
  have hRes := vecEqv_trans hChain
    (vecEqv_trans (matEqv_congr_matVec hMatProd (quatToVec a))
      (vecEqv_trans (matVec_matScale (quatNormSq ⟨b0, b1, b2, b3⟩) (idMat 4) (quatToVec a))
        (vecScale_congr (q_eqv_refl (quatNormSq ⟨b0, b1, b2, b3⟩)) (matVec_idMat_eqv 4 (quatToVec a) rfl))))
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.1⟩

private def iterQ : Nat → (Q → Q) → Q → Q
  | 0, _, x => x
  | k + 1, f, x => f (iterQ k f x)

private def qPow : Q → Nat → Q
  | _, 0 => Q.one
  | a, k + 1 => Q.mul a (qPow a k)

private theorem q_sq_lt_one_of_nonneg_lt_one {L : Q} (hL0 : Q.le Q.zero L) (hL1 : Q.lt L Q.one) :
    Q.lt (Q.sq L) Q.one := by
  have hLe : Q.le (Q.sq L) L := by
    have h1 := q_mul_le_mul_of_nonneg_left hL0 (q_le_of_lt hL1)
    exact (q_le_congr (q_eqv_refl (Q.sq L)) (q_mul_one L)).mp h1
  exact q_le_lt_trans hLe hL1

private theorem qPow_succ_lt_one {r : Q} (hr0 : Q.le Q.zero r) (hr1 : Q.lt r Q.one) (k : Nat) :
    Q.lt (qPow r (k + 1)) Q.one ∧ Q.le Q.zero (qPow r (k + 1)) := by
  induction k with
  | zero =>
    have h1 : Q.eqv (qPow r 1) r := q_mul_one r
    exact ⟨(q_lt_congr (q_eqv_symm h1) (q_eqv_refl Q.one)).mp hr1, (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm h1)).mp hr0⟩
  | succ m ih =>
    have hMulLe : Q.le (Q.mul r (qPow r (m + 1))) (qPow r (m + 1)) :=
      (q_le_congr (q_eqv_refl _) (q_one_mul (qPow r (m + 1)))).mp (q_mul_le_mul_of_nonneg_right (q_le_of_lt hr1) ih.2)
    have hLt : Q.lt (qPow r (m + 2)) Q.one := q_le_lt_trans hMulLe ih.1
    have hNn : Q.le Q.zero (qPow r (m + 2)) := q_mul_nonneg hr0 ih.2
    exact ⟨hLt, hNn⟩

private theorem kashi_contraction_iter_bound (T : Q → Q) (xStar L x0 : Q)
    (hFix : Q.eqv (T xStar) xStar)
    (hL0 : Q.le Q.zero L) (hL1 : Q.lt L Q.one)
    (hLip : ∀ x y : Q, Q.le (Q.sq (Q.sub (T x) (T y))) (Q.mul (Q.sq L) (Q.sq (Q.sub x y))))
    (k : Nat) :
    Q.le (Q.sq (Q.sub (iterQ k T x0) xStar)) (Q.mul (qPow (Q.sq L) k) (Q.sq (Q.sub x0 xStar))) ∧
    (0 < k → ¬ Q.eqv x0 xStar → Q.lt (Q.sq (Q.sub (iterQ k T x0) xStar)) (Q.sq (Q.sub x0 xStar))) := by
  have hBound : ∀ m : Nat,
      Q.le (Q.sq (Q.sub (iterQ m T x0) xStar)) (Q.mul (qPow (Q.sq L) m) (Q.sq (Q.sub x0 xStar))) := by
    intro m
    induction m with
    | zero => exact q_le_of_eqv (q_eqv_symm (q_one_mul (Q.sq (Q.sub x0 xStar))))
    | succ j ih =>
      have hStep0 := hLip (iterQ j T x0) xStar
      have hStep1 : Q.eqv (Q.sq (Q.sub (T (iterQ j T x0)) (T xStar))) (Q.sq (Q.sub (iterQ (j + 1) T x0) xStar)) :=
        q_mul_congr (q_sub_congr (q_eqv_refl _) hFix) (q_sub_congr (q_eqv_refl _) hFix)
      have hStep := (q_le_congr hStep1 (q_eqv_refl _)).mp hStep0
      have hMul := q_mul_le_mul_of_nonneg_left (q_sq_nonneg L) ih
      have hAssoc : Q.eqv (Q.mul (Q.sq L) (Q.mul (qPow (Q.sq L) j) (Q.sq (Q.sub x0 xStar))))
                          (Q.mul (qPow (Q.sq L) (j + 1)) (Q.sq (Q.sub x0 xStar))) :=
        q_eqv_symm (q_mul_assoc (Q.sq L) (qPow (Q.sq L) j) (Q.sq (Q.sub x0 xStar)))
      exact q_le_trans hStep ((q_le_congr (q_eqv_refl _) hAssoc).mp hMul)
  refine ⟨hBound k, ?_⟩
  intro hk hne
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m =>
    have hDiffNz : ¬ Q.eqv (Q.sub x0 xStar) Q.zero := by
      intro hz
      have h1 : Q.eqv x0 xStar := by
        have hAdd := q_add_congr hz (q_eqv_refl xStar)
        have hL := q_eqv_trans (q_eqv_symm (q_sub_add_cancel x0 xStar)) hAdd
        exact q_eqv_trans hL (q_zero_add xStar)
      exact hne h1
    have hSqPos : Q.lt Q.zero (Q.sq (Q.sub x0 xStar)) := q_sq_pos_of_ne_zero hDiffNz
    have hL2Lt1 : Q.lt (Q.sq L) Q.one := q_sq_lt_one_of_nonneg_lt_one hL0 hL1
    have hPowLt1 := (qPow_succ_lt_one (q_sq_nonneg L) hL2Lt1 m).1
    have hMulLt : Q.lt (Q.mul (qPow (Q.sq L) (m + 1)) (Q.sq (Q.sub x0 xStar))) (Q.sq (Q.sub x0 xStar)) := by
      have h1 := q_mul_lt_mul_of_pos_left hSqPos hPowLt1
      have hL : Q.eqv (Q.mul (Q.sq (Q.sub x0 xStar)) (qPow (Q.sq L) (m + 1)))
                      (Q.mul (qPow (Q.sq L) (m + 1)) (Q.sq (Q.sub x0 xStar))) := q_mul_comm _ _
      have hR : Q.eqv (Q.mul (Q.sq (Q.sub x0 xStar)) Q.one) (Q.sq (Q.sub x0 xStar)) := q_mul_one _
      exact (q_lt_congr hL hR).mp h1
    exact q_le_lt_trans (hBound (m + 1)) hMulLt

-- Theorem 20: Universal Weft Quaternion Rollback & Banach/Al-Kashi Contraction
theorem bridge_weft_rollback_and_al_kashi_contraction :
    (∀ q s : Quat,
      quatEqv (quatMul (quatConj q) (quatMul q s)) (quatScale (quatNormSq q) s) ∧
      (Q.eqv (quatNormSq q) Q.one → quatEqv (quatMul (quatConj q) (quatMul q s)) s)) ∧
    (∀ a b : Quat,
      quatEqv (quatMul (quatMul a (quatConj b)) b) (quatScale (quatNormSq b) a) ∧
      (Q.eqv (quatNormSq b) Q.one → quatEqv (quatMul (quatMul a (quatConj b)) b) a)) ∧
    (∀ (T : Q → Q) (xStar L x0 : Q) (k : Nat),
      Q.eqv (T xStar) xStar → Q.le Q.zero L → Q.lt L Q.one →
      (∀ x y : Q, Q.le (Q.sq (Q.sub (T x) (T y))) (Q.mul (Q.sq L) (Q.sq (Q.sub x y)))) →
      Q.le (Q.sq (Q.sub (iterQ k T x0) xStar)) (Q.mul (qPow (Q.sq L) k) (Q.sq (Q.sub x0 xStar))) ∧
      (0 < k → ¬ Q.eqv x0 xStar → Q.lt (Q.sq (Q.sub (iterQ k T x0) xStar)) (Q.sq (Q.sub x0 xStar)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q s
    have hL := quatConj_mul_cancel_left q s
    refine ⟨hL, ?_⟩
    intro hUnit
    exact ⟨q_eqv_trans hL.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl s.w)) (q_one_mul s.w)),
           q_eqv_trans hL.2.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl s.x)) (q_one_mul s.x)),
           q_eqv_trans hL.2.2.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl s.y)) (q_one_mul s.y)),
           q_eqv_trans hL.2.2.2 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl s.z)) (q_one_mul s.z))⟩
  · intro a b
    have hR := quatMul_conj_right_cancel a b
    refine ⟨hR, ?_⟩
    intro hUnit
    exact ⟨q_eqv_trans hR.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl a.w)) (q_one_mul a.w)),
           q_eqv_trans hR.2.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl a.x)) (q_one_mul a.x)),
           q_eqv_trans hR.2.2.1 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl a.y)) (q_one_mul a.y)),
           q_eqv_trans hR.2.2.2 (q_eqv_trans (q_mul_congr hUnit (q_eqv_refl a.z)) (q_one_mul a.z))⟩
  · intro T xStar L x0 k hFix hL0 hL1 hLip
    exact kashi_contraction_iter_bound T xStar L x0 hFix hL0 hL1 hLip k

end MesaNetAnd2DCA





