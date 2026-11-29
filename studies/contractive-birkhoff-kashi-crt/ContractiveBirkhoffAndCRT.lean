/-
Pure-`Init` Lean 4.36.0 Zero-Axiom Formalization of:
  1. `cmHC` Doubly-Stochastic Birkhoff Mixing (`l_inf`, `l_1` conservation & non-expansiveness,
     exact `gamma P + (1 - gamma) (1/n) J` barycenter polytope preservation, exact `1^perp`
     contraction by `gamma`, and multi-step geometric decay + `n=4, gamma=97/100` witness);
  2. Krasnosel'skii-Mann Damped Iteration (`eta = 3/8` damped spectrum, quantized
     `K=1` vs `K=2` loop error bounds), Al-Kashi `1/625` cubic Banach contraction
     (*Risala al-Watar wa-l-Jayb*, `ISMI /text/130763`), `1/625` iterated error decay with a
     satisfiable-hypothesis witness, combined `cmHC` / `KM_{3/8}` / `1/625` bounds (`391/625`),
     and Al-Kashi chord cancellation bit-loss wall (BF16 floor);
  3. `OS2-Xe` Pairwise-Coprime INT8 CRT (`{251, 253, 255}` product `16,193,265 > 2^23`,
     `{251, 253, 255, 256}` product `4,145,475,840 > 2^31`, `{127, 128, 255}` product `4,145,280`),
     exact `64x64` INT8 dot-product non-saturation vs `VPMADDUBSW`, 100% deterministic
     single-channel RRNS fault detection on `{251, 253, 255, 256}`, and `GF(2^61 - 1)` Freivalds
     checksum soundness.

Zero external imports (`0` Mathlib, `0` Std, pure `Init` only), zero `sorry`, zero `axiom`,
zero `Classical.choice`, zero `propext`, zero `Quot.sound`, zero `native_decide`, zero `bv_decide`.
-/

namespace ContractiveBirkhoffAndCRT

-- ============================================================================
-- Pinned Cross-Binding Constants (verified against study spec & Python)
-- ============================================================================

def cmhcGammaNum : Nat := 97
def cmhcGammaDen : Nat := 100
def cmhcDim : Nat := 4
def kmEtaNum : Nat := 3
def kmEtaDen : Nat := 8
def kashiDomainDen : Nat := 50
def kashiLipDen : Nat := 625
def os2Moduli3 : List Nat := [251, 253, 255]
def os2Moduli4 : List Nat := [251, 253, 255, 256]
def altModuli3 : List Nat := [127, 128, 255]
def m3Product : Nat := 16193265
def m4Product : Nat := 4145475840
def altProduct : Nat := 4145280
def freivaldsPrime : Nat := 2305843009213693951
def gemmDim : Nat := 64
def int8DotBound64 : Nat := 1048576

-- ============================================================================
-- Section 0: Pure-`Init` Zero-Axiom `Nat`, `Int`, Order, `intAbs`, `sumN`, `eucMod`
-- ============================================================================

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

private theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    change 0 + b = 0 + c at h
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    have hl : k + 1 + b = (k + b) + 1 := by
      rw [Nat.add_assoc k 1 b, Nat.add_comm 1 b, ← Nat.add_assoc]
    have hr : k + 1 + c = (k + c) + 1 := by
      rw [Nat.add_assoc k 1 c, Nat.add_comm 1 c, ← Nat.add_assoc]
    have h' : (k + b) + 1 = (k + c) + 1 := by
      rw [← hl, ← hr]
      exact h
    exact ih (Nat.succ.inj h')

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, congrArg Nat.succ hk⟩

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => cases ha
  | succ a' =>
    cases b with
    | zero => cases hb
    | succ b' =>
      change 0 < (a' + 1) * b' + (a' + 1)
      exact Nat.succ_pos _

private theorem nat_add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ k =>
    change (k + 1) + b = 0 at h
    rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc] at h
    exact False.elim (Nat.noConfusion h)

private def ofPair (p n : Nat) : Int := Int.subNatNat p n

private theorem ofPair_zero_right (p : Nat) : ofPair p 0 = Int.ofNat p := by
  unfold ofPair Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem ofPair_zero_left (n : Nat) : ofPair 0 (n + 1) = Int.negSucc n := rfl

private theorem ofPair_add_left (p n k : Nat) : ofPair (p + k) (n + k) = ofPair p n := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold ofPair Int.subNatNat at ih ⊢
    change (match (n + m + 1) - (p + m + 1) with | 0 => Int.ofNat ((p + m + 1) - (n + m + 1)) | k + 1 => Int.negSucc k) = _
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact ih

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

private theorem int_neg_sub (x y : Int) : -(x - y) = y - x := by
  rw [int_sub_eq_add_neg, int_neg_add, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_zero_sub (x : Int) : 0 - x = -x := by
  rw [int_sub_eq_add_neg, int_zero_add]

private theorem int_add_sub_cancel (a b : Int) : (a + b) - b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_sub_sub_add (a b c : Int) : (c - b) + (b - a) = c - a := by
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, ← int_add_assoc (-b) b (-a),
      int_add_left_neg, int_zero_add, ← int_sub_eq_add_neg]

private theorem int_add_sub_add (a b c d : Int) : (b + d) - (a + c) = (b - a) + (d - c) := by
  rw [int_sub_eq_add_neg, int_neg_add, int_add_4, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]

private theorem int_sub_eq_zero_iff (a b : Int) (h : b - a = 0) : a = b := by
  have h1 : (b - a) + a = 0 + a := congrArg (· + a) h
  rw [int_sub_add_cancel, int_zero_add] at h1
  exact h1.symm

-- Order helpers (zero-axiom via Int.NonNeg.mk)
private theorem int_le_of_sub_ofNat {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  change (b - a).NonNeg
  rw [h]
  exact Int.NonNeg.mk k

private theorem int_le_elim {a b : Int} (h : a ≤ b) : ∃ k : Nat, b - a = Int.ofNat k := by
  have hnn : (b - a).NonNeg := h
  match heq : b - a with
  | Int.ofNat k => exact ⟨k, rfl⟩
  | Int.negSucc _ => rw [heq] at hnn; cases hnn

private theorem int_le_refl (a : Int) : a ≤ a :=
  int_le_of_sub_ofNat (by rw [int_sub_self]; rfl)

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hbc with ⟨k2, hk2⟩
  apply int_le_of_sub_ofNat (k := k2 + k1)
  rw [← int_sub_sub_add a b c, hk2, hk1]
  rfl

private theorem int_le_antisymm {a b : Int} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hba with ⟨k2, hk2⟩
  have hsum : Int.ofNat (k1 + k2) = (0 : Int) := by
    calc Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
      _ = (b - a) + (a - b) := by rw [hk1, hk2]
      _ = b - b := int_sub_sub_add b a b
      _ = 0 := int_sub_self b
  have hk0 : k1 + k2 = 0 := Int.ofNat.inj hsum
  have hk1_0 : k1 = 0 := nat_add_eq_zero_left hk0
  rw [hk1_0] at hk1
  exact int_sub_eq_zero_iff a b hk1

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rcases int_le_elim hab with ⟨k1, hk1⟩
  rcases int_le_elim hcd with ⟨k2, hk2⟩
  apply int_le_of_sub_ofNat (k := k1 + k2)
  rw [int_add_sub_add, hk1, hk2]
  rfl

private theorem int_neg_le_neg {a b : Int} (hab : a ≤ b) : -b ≤ -a := by
  rcases int_le_elim hab with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg, hk]

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  rcases int_le_elim h with ⟨k, hk⟩
  exact int_le_of_sub_ofNat (k := k) (by rw [int_sub_zero, hk])

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases int_le_elim h with ⟨k, hk⟩
  rw [int_sub_zero] at hk
  exact int_le_of_sub_ofNat hk

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases int_le_elim ha with ⟨k1, hk1⟩
  rcases int_le_elim hb with ⟨k2, hk2⟩
  rw [int_sub_zero] at hk1 hk2
  apply int_le_of_sub_ofNat (k := k1 * k2)
  rw [int_sub_zero, hk1, hk2]
  rfl

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hdiff : 0 ≤ c * (b - a) := int_mul_nonneg hc (int_sub_nonneg_of_le hab)
  rw [int_mul_sub] at hdiff
  exact int_le_of_sub_nonneg hdiff

private theorem int_mul_le_mul_of_nonneg_right {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc hab

private theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a + 1 ≤ b := h
  have h0 : a ≤ a + 1 := int_le_of_sub_ofNat (k := 1) (by rw [int_add_comm a 1, int_add_sub_cancel]; rfl)
  exact int_le_trans h0 h1

private theorem int_lt_of_lt_of_le {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c :=
  int_le_trans hab hbc

private theorem int_lt_of_le_of_lt {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have ha1 : a + 1 ≤ b + 1 := int_add_le_add hab (int_le_refl 1)
  exact int_le_trans ha1 hbc

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  rcases int_le_elim h with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  change b - (a + 1) = Int.ofNat k
  change (b - a) - (0 + 1) = Int.ofNat k at hk
  rw [int_zero_add] at hk
  rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc]
  change (b - a) - 1 = Int.ofNat k
  exact hk

private theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases int_le_elim h with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  change (b - a) - (0 + 1) = Int.ofNat k
  change b - (a + 1) = Int.ofNat k at hk
  rw [int_zero_add]
  change (b + -a) + -1 = Int.ofNat k
  rw [int_add_assoc b (-a) (-1), int_add_comm (-a) (-1), ← int_neg_add 1 a, int_add_comm 1 a]
  change b - (a + 1) = Int.ofNat k
  exact hk

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha1 : (1 : Int) ≤ a := by
    have t : (0 : Int) + 1 ≤ a := ha
    rw [int_zero_add] at t
    exact t
  have hb1 : (1 : Int) ≤ b := by
    have t : (0 : Int) + 1 ≤ b := hb
    rw [int_zero_add] at t
    exact t
  have h0a : (0 : Int) ≤ a := int_le_of_lt ha
  have hm : a * 1 ≤ a * b := int_mul_le_mul_of_nonneg_left h0a hb1
  rw [int_mul_one] at hm
  change (0 : Int) + 1 ≤ a * b
  rw [int_zero_add]
  exact int_le_trans ha1 hm

private theorem int_mul_lt_mul_of_pos_left {c a b : Int} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hdiff : 0 < b - a := int_sub_pos_of_lt hab
  have hp : 0 < c * (b - a) := int_mul_pos hc hdiff
  rw [int_mul_sub] at hp
  exact int_lt_of_sub_pos hp

private theorem int_le_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  rcases ofPair_canonical (toPair (b - a)).1 (toPair (b - a)).2 with ⟨k, _, hk⟩ | ⟨k, _, hk⟩
  · rw [ofPair_toPair] at hk
    exact Or.inl (int_le_of_sub_ofNat hk)
  · rw [ofPair_toPair] at hk
    apply Or.inr
    apply int_le_of_sub_ofNat (k := k + 1)
    rw [← int_neg_sub b a, hk]
    rfl

private theorem int_eq_or_lt_of_le {a b : Int} (h : a ≤ b) : a = b ∨ a < b := by
  rcases int_le_elim h with ⟨k, hk⟩
  cases k with
  | zero => exact Or.inl (int_sub_eq_zero_iff a b hk)
  | succ m =>
    apply Or.inr
    apply int_lt_of_sub_pos
    apply int_le_of_sub_ofNat (k := m)
    change (b - a) - (0 + 1) = Int.ofNat m
    rw [int_zero_add, hk]
    change Int.ofNat m + 1 - 1 = Int.ofNat m
    exact int_add_sub_cancel (Int.ofNat m) 1

private theorem int_ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  apply int_le_of_sub_ofNat (k := k)
  have hsum : Int.ofNat n = Int.ofNat m + Int.ofNat k := congrArg Int.ofNat hk
  rw [hsum, int_add_comm (Int.ofNat m) (Int.ofNat k), int_add_sub_cancel]

private theorem int_ofNat_lt_ofNat {m n : Nat} (h : m < n) : Int.ofNat m < Int.ofNat n :=
  int_ofNat_le_ofNat h

def intAbs : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

private theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  cases x with
  | ofNat n => exact int_le_of_sub_ofNat (k := n) (int_sub_zero _)
  | negSucc n => exact int_le_of_sub_ofNat (k := n + 1) (int_sub_zero _)

private theorem intAbs_neg (x : Int) : intAbs (-x) = intAbs x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

private theorem intAbs_of_nonneg {x : Int} (hx : 0 ≤ x) : intAbs x = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    have hnn : (Int.negSucc n - 0).NonNeg := hx
    rw [int_sub_zero] at hnn
    cases hnn

private theorem intAbs_self_le (x : Int) : x ≤ intAbs x := by
  cases x with
  | ofNat n => exact int_le_refl _
  | negSucc n =>
    apply int_le_of_sub_ofNat (k := (n + 1) + (n + 1))
    rfl

private theorem intAbs_neg_le (x : Int) : -x ≤ intAbs x := by
  rw [← intAbs_neg x]
  exact intAbs_self_le (-x)

private theorem intAbs_le_of_bounds {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) : intAbs x ≤ B := by
  cases x with
  | ofNat n => exact hhi
  | negSucc n =>
    have hb : Int.ofNat (n + 1) ≤ B := by
      have h := int_neg_le_neg hlo
      rw [int_neg_neg] at h
      exact h
    exact hb

private theorem bounds_of_intAbs_le {x B : Int} (h : intAbs x ≤ B) : -B ≤ x ∧ x ≤ B := by
  have hhi : x ≤ B := int_le_trans (intAbs_self_le x) h
  have hneg : -x ≤ B := int_le_trans (intAbs_neg_le x) h
  have hlo : -B ≤ x := by
    have t := int_neg_le_neg hneg
    rw [int_neg_neg] at t
    exact t
  exact ⟨hlo, hhi⟩

private theorem intAbs_triangle (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  apply intAbs_le_of_bounds
  · rw [int_neg_add]
    have hx := bounds_of_intAbs_le (int_le_refl (intAbs x))
    have hy := bounds_of_intAbs_le (int_le_refl (intAbs y))
    exact int_add_le_add hx.1 hy.1
  · exact int_add_le_add (intAbs_self_le x) (intAbs_self_le y)

private theorem intAbs_mul (x y : Int) : intAbs (x * y) = intAbs x * intAbs y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b =>
      change intAbs (Int.negOfNat (a * (b + 1))) = Int.ofNat a * Int.ofNat (b + 1)
      cases a with
      | zero =>
        rw [Nat.zero_mul]
        have h0 : Int.negOfNat 0 = 0 := rfl
        rw [h0]
        change (0 : Int) = Int.ofNat 0 * Int.ofNat (b + 1)
        change Int.ofNat 0 = Int.ofNat (0 * (b + 1))
        rw [Nat.zero_mul]
      | succ a' =>
        have hpos : 0 < (a' + 1) * (b + 1) := Nat.succ_pos _
        cases hprod : (a' + 1) * (b + 1) with
        | zero => rw [hprod] at hpos; cases hpos
        | succ m =>
          have hn : Int.negOfNat (m + 1) = Int.negSucc m := rfl
          rw [hn]
          change Int.ofNat (m + 1) = Int.ofNat (a' + 1) * Int.ofNat (b + 1)
          rw [← hprod]
          rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change intAbs (Int.negOfNat ((a + 1) * b)) = Int.ofNat (a + 1) * Int.ofNat b
      cases b with
      | zero =>
        rw [Nat.mul_zero]
        have h0 : Int.negOfNat 0 = 0 := rfl
        rw [h0]
        rfl
      | succ b' =>
        have hpos : 0 < (a + 1) * (b' + 1) := nat_mul_pos (Nat.succ_pos a) (Nat.succ_pos b')
        cases hprod : (a + 1) * (b' + 1) with
        | zero => rw [hprod] at hpos; cases hpos
        | succ m =>
          have hn : Int.negOfNat (m + 1) = Int.negSucc m := rfl
          rw [hn]
          change Int.ofNat (m + 1) = Int.ofNat (a + 1) * Int.ofNat (b' + 1)
          rw [← hprod]
          rfl
    | negSucc b => rfl

-- Powers and geometric sums over Int
def powInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => powInt x k * x

private theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) (k : Nat) : 0 ≤ powInt x k := by
  induction k with
  | zero => exact int_le_of_sub_ofNat (k := 1) rfl
  | succ m ih => exact int_mul_nonneg ih hx

def geomSum (D rho : Int) : Nat → Int
  | 0 => 0
  | k + 1 => geomSum D rho k * rho + powInt D k

def iterStep {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => F (iterStep F k x)

-- Finite integer sums sumN n f = f 0 + ... + f (n - 1)
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

private theorem sumN_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i : Nat, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k f + f k = sumN k g + g k
    have h1 : sumN k f = sumN k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f k = g k := h k (Nat.lt_succ_self k)
    rw [h1, h2]

private theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k (fun _ => 0) + 0 = 0
    rw [ih, int_add_zero]

private theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k (fun i => f i + g i) + (f k + g k) = (sumN k f + f k) + (sumN k g + g k)
    rw [ih, int_add_4]

private theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumN k (fun i => f i - g i) + (f k - g k) = (sumN k f + f k) - (sumN k g + g k)
    rw [ih, int_add_sub_add]

private theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero =>
    change (0 : Int) = c * 0
    rw [int_mul_zero]
  | succ k ih =>
    change sumN k (fun i => c * f i) + c * f k = c * (sumN k f + f k)
    rw [ih, int_mul_add]

private theorem sumN_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero =>
    change (0 : Int) = 0 * c
    rw [int_zero_mul]
  | succ k ih =>
    change sumN k (fun i => f i * c) + f k * c = (sumN k f + f k) * c
    rw [ih, int_add_mul]

private theorem sumN_const (n : Nat) (c : Int) :
    sumN n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero =>
    change (0 : Int) = 0 * c
    rw [int_zero_mul]
  | succ k ih =>
    change sumN k (fun _ => c) + c = Int.ofNat (k + 1) * c
    rw [ih, int_ofNat_succ_mul]

private theorem sumN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) =
      sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = sumN n (fun _ => 0)
    rw [sumN_zero]
  | succ k ih =>
    change sumN k (fun i => sumN n (fun j => f i j)) + sumN n (fun j => f k j) =
      sumN n (fun j => sumN k (fun i => f i j) + f k j)
    rw [sumN_add n (fun j => sumN k (fun i => f i j)) (fun j => f k j), ih]

private theorem sumN_le_sumN {n : Nat} {f g : Nat → Int}
    (h : ∀ i : Nat, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact int_le_refl 0
  | succ k ih =>
    change sumN k f + f k ≤ sumN k g + g k
    exact int_add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem intAbs_sumN_le (n : Nat) (f : Nat → Int) :
    intAbs (sumN n f) ≤ sumN n (fun i => intAbs (f i)) := by
  induction n with
  | zero => exact int_le_refl 0
  | succ k ih =>
    change intAbs (sumN k f + f k) ≤ sumN k (fun i => intAbs (f i)) + intAbs (f k)
    exact int_le_trans (intAbs_triangle (sumN k f) (f k))
      (int_add_le_add ih (int_le_refl (intAbs (f k))))

-- Pure-`Init` Zero-Axiom Proof-Free Euclidean Division & Remainder
private def stepDiv (m : Nat) (qr : Nat × Nat) : Nat × Nat :=
  match Nat.decLt (qr.2 + 1) m with
  | isTrue _ => (qr.1, qr.2 + 1)
  | isFalse _ => (qr.1 + 1, 0)

def eucDivMod (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => stepDiv m (eucDivMod m n)

def eucDiv (m n : Nat) : Nat := (eucDivMod m n).1
def eucMod (m n : Nat) : Nat := (eucDivMod m n).2

private theorem eucMod_lt (m : Nat) (hm : 0 < m) (n : Nat) : eucMod m n < m := by
  induction n with
  | zero => exact hm
  | succ k _ =>
    change (stepDiv m (eucDivMod m k)).2 < m
    unfold stepDiv
    cases h : Nat.decLt ((eucDivMod m k).2 + 1) m with
    | isTrue hlt => exact hlt
    | isFalse _ => exact hm

private theorem stepDiv_eq (m : Nat) (_hm : 0 < m) (qr : Nat × Nat) (hqr : qr.2 < m) :
    m * (stepDiv m qr).1 + (stepDiv m qr).2 = (m * qr.1 + qr.2) + 1 := by
  unfold stepDiv
  cases h : Nat.decLt (qr.2 + 1) m with
  | isTrue _ =>
    change m * qr.1 + (qr.2 + 1) = m * qr.1 + qr.2 + 1
    exact (Nat.add_assoc _ _ _).symm
  | isFalse hnot =>
    have hge : m ≤ qr.2 + 1 := Nat.le_of_not_lt hnot
    have heq : qr.2 + 1 = m := Nat.le_antisymm hqr hge
    change m * (qr.1 + 1) + 0 = m * qr.1 + qr.2 + 1
    rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.add_assoc, heq]

private theorem eucDivMod_eq (m : Nat) (hm : 0 < m) (n : Nat) :
    n = m * eucDiv m n + eucMod m n := by
  induction n with
  | zero =>
    change 0 = m * 0 + 0
    rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    have hlt := eucMod_lt m hm k
    have hs := stepDiv_eq m hm (eucDivMod m k) hlt
    change k + 1 = m * (stepDiv m (eucDivMod m k)).1 + (stepDiv m (eucDivMod m k)).2
    rw [hs]
    change k + 1 = (m * eucDiv m k + eucMod m k) + 1
    rw [← ih]

private theorem euc_unique {m q1 r1 q2 r2 : Nat}
    (hr1 : r1 < m) (hr2 : r2 < m) (heq : m * q1 + r1 = m * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  rcases Nat.le_total q1 q2 with h12 | h21
  · rcases nat_exists_add_of_le h12 with ⟨d, hd⟩
    cases d with
    | zero =>
      rw [Nat.add_zero] at hd
      rw [← hd] at heq
      exact ⟨hd.symm, nat_add_left_cancel heq⟩
    | succ k =>
      rw [hd, Nat.mul_add, Nat.add_assoc] at heq
      have hr : r1 = m * (k + 1) + r2 := nat_add_left_cancel heq
      have hm_le : m ≤ m * (k + 1) + r2 := by
        have h0 : m ≤ m + (m * k + r2) := Nat.le_add_right m (m * k + r2)
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (m * k) m, Nat.add_assoc m (m * k) r2]
        exact h0
      rw [← hr] at hm_le
      exact False.elim (Nat.lt_irrefl m (Nat.lt_of_le_of_lt hm_le hr1))
  · rcases nat_exists_add_of_le h21 with ⟨d, hd⟩
    cases d with
    | zero =>
      rw [Nat.add_zero] at hd
      rw [← hd] at heq
      exact ⟨hd, nat_add_left_cancel heq⟩
    | succ k =>
      rw [hd, Nat.mul_add, Nat.add_assoc] at heq
      have hr : m * (k + 1) + r1 = r2 := nat_add_left_cancel heq
      have hm_le : m ≤ m * (k + 1) + r1 := by
        have h0 : m ≤ m + (m * k + r1) := Nat.le_add_right m (m * k + r1)
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (m * k) m, Nat.add_assoc m (m * k) r1]
        exact h0
      rw [hr] at hm_le
      exact False.elim (Nat.lt_irrefl m (Nat.lt_of_le_of_lt hm_le hr2))

private theorem eucMod_eq_of_decomp (m : Nat) (hm : 0 < m) (x q r : Nat)
    (hr : r < m) (hx : x = m * q + r) : eucMod m x = r := by
  have hx0 := eucDivMod_eq m hm x
  have hcomb : m * q + r = m * eucDiv m x + eucMod m x := by rw [← hx, ← hx0]
  exact (euc_unique hr (eucMod_lt m hm x) hcomb).2.symm

private theorem eucMod_of_lt (m : Nat) (hm : 0 < m) {x : Nat} (hx : x < m) :
    eucMod m x = x :=
  eucMod_eq_of_decomp m hm x 0 x hx (by rw [Nat.mul_zero, Nat.zero_add])

private theorem eucMod_mul_add (m : Nat) (hm : 0 < m) (q r : Nat) :
    eucMod m (m * q + r) = eucMod m r := by
  have hr := eucDivMod_eq m hm r
  have hx : m * q + r = m * (q + eucDiv m r) + eucMod m r := by
    rw [Nat.mul_add, Nat.add_assoc, ← hr]
  exact eucMod_eq_of_decomp m hm (m * q + r) (q + eucDiv m r) (eucMod m r) (eucMod_lt m hm r) hx

private theorem eucMod_add (m : Nat) (hm : 0 < m) (a b : Nat) :
    eucMod m (a + b) = eucMod m (eucMod m a + eucMod m b) := by
  have ha := eucDivMod_eq m hm a
  have hb := eucDivMod_eq m hm b
  have hs := eucDivMod_eq m hm (eucMod m a + eucMod m b)
  have hsum : a + b = m * (eucDiv m a + eucDiv m b + eucDiv m (eucMod m a + eucMod m b)) +
      eucMod m (eucMod m a + eucMod m b) := by
    calc a + b = (m * eucDiv m a + eucMod m a) + (m * eucDiv m b + eucMod m b) := by rw [← ha, ← hb]
      _ = (m * eucDiv m a + m * eucDiv m b) + (eucMod m a + eucMod m b) := nat_add_4 _ _ _ _
      _ = (m * eucDiv m a + m * eucDiv m b) + (m * eucDiv m (eucMod m a + eucMod m b) + eucMod m (eucMod m a + eucMod m b)) := by rw [← hs]
      _ = ((m * eucDiv m a + m * eucDiv m b) + m * eucDiv m (eucMod m a + eucMod m b)) + eucMod m (eucMod m a + eucMod m b) := (Nat.add_assoc _ _ _).symm
      _ = m * (eucDiv m a + eucDiv m b + eucDiv m (eucMod m a + eucMod m b)) + eucMod m (eucMod m a + eucMod m b) := by
          rw [Nat.mul_add, Nat.mul_add]
  exact eucMod_eq_of_decomp m hm (a + b) _ _ (eucMod_lt m hm _) hsum

private theorem eucMod_mul (m : Nat) (hm : 0 < m) (a b : Nat) :
    eucMod m (a * b) = eucMod m (eucMod m a * eucMod m b) := by
  have ha := eucDivMod_eq m hm a
  have hb := eucDivMod_eq m hm b
  have hp := eucDivMod_eq m hm (eucMod m a * eucMod m b)
  let qa := eucDiv m a
  let ra := eucMod m a
  let qb := eucDiv m b
  let rb := eucMod m b
  let qp := eucDiv m (ra * rb)
  let rp := eucMod m (ra * rb)
  have hprod : a * b = m * (m * qa * qb + qa * rb + qb * ra + qp) + rp := by
    have hmul_ab : a * b = (m * qa + ra) * (m * qb + rb) := by
      calc a * b = (m * qa + ra) * b := by rw [← ha]
        _ = (m * qa + ra) * (m * qb + rb) := by rw [← hb]
    rw [hmul_ab, nat_add_mul, Nat.mul_add, Nat.mul_add]
    have t1 : m * qa * (m * qb) = m * (m * qa * qb) := by
      rw [nat_mul_assoc m qa (m * qb), ← nat_mul_assoc qa m qb, Nat.mul_comm qa m]
    have t2 : m * qa * rb = m * (qa * rb) := nat_mul_assoc m qa rb
    have t3 : ra * (m * qb) = m * (qb * ra) := by
      rw [Nat.mul_comm ra (m * qb), nat_mul_assoc m qb ra]
    have t4 : ra * rb = m * qp + rp := hp
    rw [t1, t2, t3, t4]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [← Nat.add_assoc (m * (m * qa * qb) + m * (qa * rb)) (m * (qb * ra)) (m * qp + rp)]
    rw [← Nat.add_assoc (m * (m * qa * qb) + m * (qa * rb) + m * (qb * ra)) (m * qp) rp]
  exact eucMod_eq_of_decomp m hm (a * b) _ rp (eucMod_lt m hm (ra * rb)) hprod

private theorem eucMod_mod_mul_left (m1 m2 : Nat) (hm1 : 0 < m1) (hm2 : 0 < m2) (x : Nat) :
    eucMod m1 (eucMod (m1 * m2) x) = eucMod m1 x := by
  have hm12 : 0 < m1 * m2 := nat_mul_pos hm1 hm2
  have hx := eucDivMod_eq (m1 * m2) hm12 x
  have hre : x = m1 * (m2 * eucDiv (m1 * m2) x) + eucMod (m1 * m2) x := by
    rw [← nat_mul_assoc m1 m2 (eucDiv (m1 * m2) x)]
    exact hx
  calc eucMod m1 (eucMod (m1 * m2) x)
      = eucMod m1 (m1 * (m2 * eucDiv (m1 * m2) x) + eucMod (m1 * m2) x) := (eucMod_mul_add m1 hm1 _ _).symm
    _ = eucMod m1 x := by rw [← hre]

private theorem eucMod_mod_mul_right (m1 m2 : Nat) (hm1 : 0 < m1) (hm2 : 0 < m2) (x : Nat) :
    eucMod m2 (eucMod (m1 * m2) x) = eucMod m2 x := by
  have hm12 : 0 < m1 * m2 := nat_mul_pos hm1 hm2
  have hx := eucDivMod_eq (m1 * m2) hm12 x
  have hre : x = m2 * (m1 * eucDiv (m1 * m2) x) + eucMod (m1 * m2) x := by
    rw [← nat_mul_assoc m2 m1 (eucDiv (m1 * m2) x), Nat.mul_comm m2 m1]
    exact hx
  calc eucMod m2 (eucMod (m1 * m2) x)
      = eucMod m2 (m2 * (m1 * eucDiv (m1 * m2) x) + eucMod (m1 * m2) x) := (eucMod_mul_add m2 hm2 _ _).symm
    _ = eucMod m2 x := by rw [← hre]

private theorem eucMod_eq_iff_int_div (m : Nat) (hm : 0 < m) (a b : Nat)
    (h : eucMod m a = eucMod m b) :
    ∃ k : Int, (a : Int) - (b : Int) = Int.ofNat m * k := by
  have ha := eucDivMod_eq m hm a
  have hb := eucDivMod_eq m hm b
  refine ⟨Int.ofNat (eucDiv m a) - Int.ofNat (eucDiv m b), ?_⟩
  rw [int_mul_sub]
  have ha_i : (a : Int) = Int.ofNat m * Int.ofNat (eucDiv m a) + Int.ofNat (eucMod m a) :=
    congrArg Int.ofNat ha
  have hb_i : (b : Int) = Int.ofNat m * Int.ofNat (eucDiv m b) + Int.ofNat (eucMod m b) :=
    congrArg Int.ofNat hb
  rw [ha_i, hb_i, h, int_add_sub_add, int_sub_self, int_add_zero]

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i : Nat, i < n → f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumNat k f + f k = sumNat k g + g k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumNat k (fun _ => 0) + 0 = 0
    rw [ih, Nat.add_zero]

private theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumNat k (fun i => f i + g i) + (f k + g k) = (sumNat k f + f k) + (sumNat k g + g k)
    rw [ih, Nat.add_assoc (sumNat k f) (f k) (sumNat k g + g k),
        nat_add_left_comm (f k) (sumNat k g) (g k),
        ← Nat.add_assoc (sumNat k f) (sumNat k g) (f k + g k)]

private theorem sumNat_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero =>
    change 0 = c * 0
    rw [Nat.mul_zero]
  | succ k ih =>
    change sumNat k (fun i => c * f i) + c * f k = c * (sumNat k f + f k)
    rw [ih, Nat.mul_add]

private theorem sumNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero =>
    change 0 = 0 * c
    rw [Nat.zero_mul]
  | succ k ih =>
    change sumNat k (fun i => f i * c) + f k * c = (sumNat k f + f k) * c
    rw [ih, nat_add_mul]

private theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumNat n (fun _ => 0)
    rw [sumNat_zero]
  | succ k ih =>
    change sumNat k (fun i => sumNat n (fun j => f i j)) + sumNat n (fun j => f k j) =
      sumNat n (fun j => sumNat k (fun i => f i j) + f k j)
    rw [sumNat_add n (fun j => sumNat k (fun i => f i j)) (fun j => f k j), ih]

private theorem eucMod_sumNat (p : Nat) (hp : 0 < p) (n : Nat) (f : Nat → Nat) :
    eucMod p (sumNat n f) = eucMod p (sumNat n (fun i => eucMod p (f i))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change eucMod p (sumNat k f + f k) =
      eucMod p (sumNat k (fun i => eucMod p (f i)) + eucMod p (f k))
    rw [eucMod_add p hp (sumNat k f) (f k), ih]
    symm
    rw [eucMod_add p hp (sumNat k (fun i => eucMod p (f i))) (eucMod p (f k)),
        eucMod_of_lt p hp (eucMod_lt p hp (f k))]

private theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    have hs : (k + 1) + b = (k + b) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
    rw [hs, Nat.succ_sub_succ]
    exact ih

-- ============================================================================
-- Section 1: `cmHC` Doubly-Stochastic Birkhoff Mixing & Contraction (5 Theorems)
-- ============================================================================

/-- Theorem 1: Universal `l_inf` non-expansiveness of any `D`-scaled row-stochastic
matrix (`M i j >= 0`, `sum_j M i j = D`): `|x_j| <= B -> |(M x)_i| <= D * B`. -/
theorem birkhoff_linf_nonexpansive (n : Nat) (D B : Int)
    (M : Nat → Nat → Int) (x : Nat → Int)
    (_hD : 0 ≤ D)
    (hM_nonneg : ∀ i j : Nat, i < n → j < n → 0 ≤ M i j)
    (hM_row : ∀ i : Nat, i < n → sumN n (M i) = D)
    (hx : ∀ j : Nat, j < n → intAbs (x j) ≤ B) :
    ∀ i : Nat, i < n → intAbs (sumN n (fun j => M i j * x j)) ≤ D * B := by
  intro i hi
  have h1 : intAbs (sumN n (fun j => M i j * x j)) ≤
      sumN n (fun j => intAbs (M i j * x j)) :=
    intAbs_sumN_le n (fun j => M i j * x j)
  have h2 : sumN n (fun j => intAbs (M i j * x j)) ≤
      sumN n (fun j => M i j * B) := by
    apply sumN_le_sumN
    intro j hj
    have hmn := hM_nonneg i j hi hj
    rw [intAbs_mul, intAbs_of_nonneg hmn]
    exact int_mul_le_mul_of_nonneg_left hmn (hx j hj)
  have h3 : sumN n (fun j => M i j * B) = D * B := by
    rw [sumN_mul_right n (M i) B, hM_row i hi]
  rw [← h3]
  exact int_le_trans h1 h2

/-- Theorem 2: Universal `l_1` exact mass conservation (`1^T M x = D * (1^T x)`) and
`l_1` non-expansiveness (`||M x||_1 <= D * ||x||_1`) for any column-stochastic matrix. -/
theorem birkhoff_l1_conservation_and_nonexpansive (m n : Nat) (D : Int)
    (M : Nat → Nat → Int) (x absX : Nat → Int)
    (hM_nonneg : ∀ i j : Nat, i < m → j < n → 0 ≤ M i j)
    (hM_col : ∀ j : Nat, j < n → sumN m (fun i => M i j) = D)
    (hx : ∀ j : Nat, j < n → intAbs (x j) ≤ absX j) :
    (sumN m (fun i => sumN n (fun j => M i j * x j)) = D * sumN n x) ∧
    (sumN m (fun i => intAbs (sumN n (fun j => M i j * x j))) ≤ D * sumN n absX) := by
  have hcons : sumN m (fun i => sumN n (fun j => M i j * x j)) = D * sumN n x := by
    rw [sumN_swap m n (fun i j => M i j * x j)]
    have hcol_x : sumN n (fun j => sumN m (fun i => M i j * x j)) =
        sumN n (fun j => D * x j) := by
      apply sumN_congr
      intro j hj
      rw [sumN_mul_right m (fun i => M i j) (x j), hM_col j hj]
    rw [hcol_x, sumN_mul_left n D x]
  have hl1 : sumN m (fun i => intAbs (sumN n (fun j => M i j * x j))) ≤ D * sumN n absX := by
    have h1 : sumN m (fun i => intAbs (sumN n (fun j => M i j * x j))) ≤
        sumN m (fun i => sumN n (fun j => intAbs (M i j * x j))) :=
      sumN_le_sumN (fun i _ => intAbs_sumN_le n (fun j => M i j * x j))
    have h2 : sumN m (fun i => sumN n (fun j => intAbs (M i j * x j))) ≤
        sumN m (fun i => sumN n (fun j => M i j * absX j)) := by
      apply sumN_le_sumN
      intro i hi
      apply sumN_le_sumN
      intro j hj
      have hmn := hM_nonneg i j hi hj
      rw [intAbs_mul, intAbs_of_nonneg hmn]
      exact int_mul_le_mul_of_nonneg_left hmn (hx j hj)
    have h3 : sumN m (fun i => sumN n (fun j => M i j * absX j)) = D * sumN n absX := by
      rw [sumN_swap m n (fun i j => M i j * absX j)]
      have hcol_a : sumN n (fun j => sumN m (fun i => M i j * absX j)) =
          sumN n (fun j => D * absX j) := by
        apply sumN_congr
        intro j hj
        rw [sumN_mul_right m (fun i => M i j) (absX j), hM_col j hj]
      rw [hcol_a, sumN_mul_left n D absX]
    rw [← h3]
    exact int_le_trans h1 h2
  exact ⟨hcons, hl1⟩

def cmhcEntry (α D S : Int) (n : Nat) (P : Nat → Nat → Int) (i j : Nat) : Int :=
  α * (Int.ofNat n * P i j) + (D - α) * S

/-- Theorem 3: `cmHC` exact Sinkhorn-free Birkhoff barycenter mixture
`P_gamma = gamma P + (1 - gamma)(1/n) J` (cleared denominator `D * S * n`) preserves
entry non-negativity, exact row sums, and exact column sums (`0` `exp` calls). -/
theorem cmhc_barycenter_mixture_doubly_stochastic (n : Nat) (D α S : Int)
    (P : Nat → Nat → Int)
    (hα0 : 0 ≤ α) (hαD : α ≤ D) (hS0 : 0 ≤ S)
    (hP_nonneg : ∀ i j : Nat, i < n → j < n → 0 ≤ P i j)
    (hP_row : ∀ i : Nat, i < n → sumN n (P i) = S)
    (hP_col : ∀ j : Nat, j < n → sumN n (fun i => P i j) = S) :
    (∀ i j : Nat, i < n → j < n → 0 ≤ cmhcEntry α D S n P i j) ∧
    (∀ i : Nat, i < n → sumN n (cmhcEntry α D S n P i) = D * S * Int.ofNat n) ∧
    (∀ j : Nat, j < n → sumN n (fun i => cmhcEntry α D S n P i j) = D * S * Int.ofNat n) := by
  have hDα : 0 ≤ D - α := int_sub_nonneg_of_le hαD
  have hnn : ∀ i j : Nat, i < n → j < n → 0 ≤ cmhcEntry α D S n P i j := by
    intro i j hi hj
    unfold cmhcEntry
    have hn0 : (0 : Int) ≤ Int.ofNat n := int_le_of_sub_ofNat (k := n) (int_sub_zero _)
    have t1 : 0 ≤ α * (Int.ofNat n * P i j) :=
      int_mul_nonneg hα0 (int_mul_nonneg hn0 (hP_nonneg i j hi hj))
    have t2 : 0 ≤ (D - α) * S := int_mul_nonneg hDα hS0
    exact int_add_le_add t1 t2
  have hcomb : α * (Int.ofNat n * S) + Int.ofNat n * ((D - α) * S) = D * S * Int.ofNat n := by
    rw [int_mul_left_comm α (Int.ofNat n) S, int_mul_comm (Int.ofNat n) (α * S),
        int_mul_comm (Int.ofNat n) ((D - α) * S)]
    rw [← int_add_mul (α * S) ((D - α) * S) (Int.ofNat n),
        ← int_add_mul α (D - α) S, int_add_comm α (D - α), int_sub_add_cancel]
  have hrow : ∀ i : Nat, i < n → sumN n (cmhcEntry α D S n P i) = D * S * Int.ofNat n := by
    intro i hi
    unfold cmhcEntry
    rw [sumN_add n (fun j => α * (Int.ofNat n * P i j)) (fun _ => (D - α) * S)]
    rw [sumN_mul_left n α (fun j => Int.ofNat n * P i j)]
    rw [sumN_mul_left n (Int.ofNat n) (P i), hP_row i hi]
    rw [sumN_const n ((D - α) * S)]
    exact hcomb
  have hcol : ∀ j : Nat, j < n → sumN n (fun i => cmhcEntry α D S n P i j) = D * S * Int.ofNat n := by
    intro j hj
    unfold cmhcEntry
    rw [sumN_add n (fun i => α * (Int.ofNat n * P i j)) (fun _ => (D - α) * S)]
    rw [sumN_mul_left n α (fun i => Int.ofNat n * P i j)]
    rw [sumN_mul_left n (Int.ofNat n) (fun i => P i j), hP_col j hj]
    rw [sumN_const n ((D - α) * S)]
    exact hcomb
  exact ⟨hnn, hrow, hcol⟩

/-- Theorem 4: Exact `1^perp` zero-mean subspace contraction of `cmHC` by factor `gamma = alpha / D`,
paired with exact `1`-eigenspace invariance on constant vectors. -/
theorem cmhc_zero_mean_subspace_exact_contraction (n : Nat) (D α S B c : Int)
    (P : Nat → Nat → Int) (x : Nat → Int)
    (_hD : 0 < D) (hα0 : 0 ≤ α) (hαD : α ≤ D) (hS0 : 0 ≤ S)
    (hP_nonneg : ∀ i j : Nat, i < n → j < n → 0 ≤ P i j)
    (hP_row : ∀ i : Nat, i < n → sumN n (P i) = S)
    (hP_col : ∀ j : Nat, j < n → sumN n (fun i => P i j) = S)
    (hzero_mean : sumN n x = 0)
    (hx_bound : ∀ j : Nat, j < n → intAbs (x j) ≤ B) :
    (∀ i : Nat, sumN n (fun j => cmhcEntry α D S n P i j * x j) =
      (α * Int.ofNat n) * sumN n (fun j => P i j * x j)) ∧
    (∀ i : Nat, i < n →
      intAbs (sumN n (fun j => cmhcEntry α D S n P i j * x j)) ≤ α * (S * Int.ofNat n * B)) ∧
    (∀ i : Nat, i < n →
      sumN n (fun j => cmhcEntry α D S n P i j * c) = (D * S * Int.ofNat n) * c) := by
  have heq : ∀ i : Nat, sumN n (fun j => cmhcEntry α D S n P i j * x j) =
      (α * Int.ofNat n) * sumN n (fun j => P i j * x j) := by
    intro i
    have hsplit : sumN n (fun j => cmhcEntry α D S n P i j * x j) =
        sumN n (fun j => (α * Int.ofNat n) * (P i j * x j) + ((D - α) * S) * x j) := by
      apply sumN_congr
      intro j _
      unfold cmhcEntry
      rw [int_add_mul, ← int_mul_assoc α (Int.ofNat n) (P i j), int_mul_assoc (α * Int.ofNat n) (P i j) (x j)]
    rw [hsplit, sumN_add, sumN_mul_left n (α * Int.ofNat n) (fun j => P i j * x j)]
    rw [sumN_mul_left n ((D - α) * S) x, hzero_mean, int_mul_zero, int_add_zero]
  have hbound : ∀ i : Nat, i < n →
      intAbs (sumN n (fun j => cmhcEntry α D S n P i j * x j)) ≤ α * (S * Int.ofNat n * B) := by
    intro i hi
    rw [heq i, intAbs_mul]
    have hn0 : (0 : Int) ≤ Int.ofNat n := int_le_of_sub_ofNat (k := n) (int_sub_zero _)
    have han0 : 0 ≤ α * Int.ofNat n := int_mul_nonneg hα0 hn0
    rw [intAbs_of_nonneg han0]
    have hPx : intAbs (sumN n (fun j => P i j * x j)) ≤ S * B :=
      birkhoff_linf_nonexpansive n S B P x hS0 hP_nonneg hP_row hx_bound i hi
    have hm : (α * Int.ofNat n) * intAbs (sumN n (fun j => P i j * x j)) ≤
        (α * Int.ofNat n) * (S * B) :=
      int_mul_le_mul_of_nonneg_left han0 hPx
    have hrhs : (α * Int.ofNat n) * (S * B) = α * (S * Int.ofNat n * B) := by
      rw [int_mul_assoc α (Int.ofNat n) (S * B), int_mul_left_comm (Int.ofNat n) S B,
          ← int_mul_assoc S (Int.ofNat n) B]
    rw [← hrhs]
    exact hm
  have hconst : ∀ i : Nat, i < n →
      sumN n (fun j => cmhcEntry α D S n P i j * c) = (D * S * Int.ofNat n) * c := by
    intro i hi
    have hds := (cmhc_barycenter_mixture_doubly_stochastic n D α S P hα0 hαD hS0 hP_nonneg hP_row hP_col).2.1 i hi
    rw [sumN_mul_right n (cmhcEntry α D S n P i) c, hds]
  exact ⟨heq, hbound, hconst⟩

/-- Theorem 5: Universal `k`-step geometric contraction decay for `cmHC` (`D^k |e_k| <= alpha^k |e_0|`)
paired with the concrete `n = 4`, `gamma = 97/100` (`cmhc_gamma`) `4`-step witness instantiated from `hdec`. -/
theorem cmhc_multi_step_geometric_decay (α D : Int) (e : Nat → Int)
    (hα0 : 0 ≤ α) (hD0 : 0 < D)
    (hstep : ∀ t : Nat, D * intAbs (e (t + 1)) ≤ α * intAbs (e t)) :
    (∀ k : Nat, powInt D k * intAbs (e k) ≤ powInt α k * intAbs (e 0)) ∧
    (α = (cmhcGammaNum : Int) → D = (cmhcGammaDen : Int) →
      100000000 * intAbs (e 4) ≤ 88529281 * intAbs (e 0)) ∧
    (powInt (cmhcGammaNum : Int) 4 = 88529281 ∧
     powInt (cmhcGammaDen : Int) 4 = 100000000 ∧
     powInt (cmhcGammaNum : Int) 4 < powInt (cmhcGammaDen : Int) 4) := by
  have hdec : ∀ k : Nat, powInt D k * intAbs (e k) ≤ powInt α k * intAbs (e 0) := by
    intro k
    induction k with
    | zero =>
      change 1 * intAbs (e 0) ≤ 1 * intAbs (e 0)
      exact int_le_refl _
    | succ m ih =>
      change (powInt D m * D) * intAbs (e (m + 1)) ≤ (powInt α m * α) * intAbs (e 0)
      have hD_nn : 0 ≤ D := int_le_of_lt hD0
      have hDm : 0 ≤ powInt D m := powInt_nonneg hD_nn m
      have h1 : (powInt D m * D) * intAbs (e (m + 1)) ≤ powInt D m * (α * intAbs (e m)) := by
        rw [int_mul_assoc (powInt D m) D (intAbs (e (m + 1)))]
        exact int_mul_le_mul_of_nonneg_left hDm (hstep m)
      have h2 : powInt D m * (α * intAbs (e m)) ≤ α * (powInt α m * intAbs (e 0)) := by
        rw [int_mul_left_comm (powInt D m) α (intAbs (e m))]
        exact int_mul_le_mul_of_nonneg_left hα0 ih
      have hr : α * (powInt α m * intAbs (e 0)) = (powInt α m * α) * intAbs (e 0) := by
        rw [← int_mul_assoc α (powInt α m) (intAbs (e 0)), int_mul_comm α (powInt α m)]
      rw [← hr]
      exact int_le_trans h1 h2
  have hinst : α = (cmhcGammaNum : Int) → D = (cmhcGammaDen : Int) →
      100000000 * intAbs (e 4) ≤ 88529281 * intAbs (e 0) := by
    intro hα hD
    have h4 := hdec 4
    rw [hα, hD] at h4
    have hg4 : powInt (cmhcGammaNum : Int) 4 = 88529281 := by decide
    have hd4 : powInt (cmhcGammaDen : Int) 4 = 100000000 := by decide
    rw [hg4, hd4] at h4
    exact h4
  exact ⟨hdec, hinst, by decide⟩

-- ============================================================================
-- Section 2: Krasnosel'skii-Mann `eta = 3/8`, Quantized Loop Amplification,
--            & Al-Kashi `1/625` Contraction Isomorphism (8 Theorems)
-- ============================================================================

def kmStep (a b S : Int) (T : Int → Int) (z : Int) : Int :=
  (b - a) * S * z + a * T z

/-- Theorem 6: Universal Krasnosel'skii-Mann (`KM`) contraction bound for step `eta = a/b`
(`0 <= a <= b`, `0 < b`) on any `L = Ln/Ld`-Lipschitz operator `T`. -/
theorem km_contractive_step_bound (a b S Ln Ld : Int) (T : Int → Int)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hS0 : 0 < S) (hLd : 0 < Ld)
    (hLip : ∀ u v : Int, Ld * intAbs (T u - T v) ≤ S * Ln * intAbs (u - v)) :
    (∀ x y : Int,
      Ld * intAbs (kmStep a b S T x - kmStep a b S T y) ≤
        ((b - a) * Ld + a * Ln) * S * intAbs (x - y)) ∧
    (0 < a → Ln < Ld → (b - a) * Ld + a * Ln < b * Ld) := by
  have hS_nn : 0 ≤ S := int_le_of_lt hS0
  have hLd_nn : 0 ≤ Ld := int_le_of_lt hLd
  have hba_nn : 0 ≤ b - a := int_sub_nonneg_of_le hab
  have hstep : ∀ x y : Int,
      Ld * intAbs (kmStep a b S T x - kmStep a b S T y) ≤
        ((b - a) * Ld + a * Ln) * S * intAbs (x - y) := by
    intro x y
    have hdiff : kmStep a b S T x - kmStep a b S T y =
        (b - a) * S * (x - y) + a * (T x - T y) := by
      unfold kmStep
      rw [int_add_sub_add, ← int_mul_sub ((b - a) * S) x y, ← int_mul_sub a (T x) (T y)]
    rw [hdiff]
    have htri : Ld * intAbs ((b - a) * S * (x - y) + a * (T x - T y)) ≤
        Ld * (intAbs ((b - a) * S * (x - y)) + intAbs (a * (T x - T y))) :=
      int_mul_le_mul_of_nonneg_left hLd_nn (intAbs_triangle _ _)
    have hterm1 : intAbs ((b - a) * S * (x - y)) = (b - a) * S * intAbs (x - y) := by
      rw [intAbs_mul, intAbs_of_nonneg (int_mul_nonneg hba_nn hS_nn)]
    have hterm2 : Ld * intAbs (a * (T x - T y)) ≤ a * (S * Ln * intAbs (x - y)) := by
      rw [intAbs_mul, intAbs_of_nonneg ha0, int_mul_left_comm Ld a (intAbs (T x - T y))]
      exact int_mul_le_mul_of_nonneg_left ha0 (hLip x y)
    have hleft : Ld * ((b - a) * S * intAbs (x - y)) = (b - a) * Ld * S * intAbs (x - y) := by
      rw [← int_mul_assoc Ld ((b - a) * S) (intAbs (x - y)),
          ← int_mul_assoc Ld (b - a) S, int_mul_comm Ld (b - a)]
    have hright : a * (S * Ln * intAbs (x - y)) = a * Ln * S * intAbs (x - y) := by
      rw [int_mul_comm S Ln, ← int_mul_assoc a (Ln * S) (intAbs (x - y)), ← int_mul_assoc a Ln S]
    have hrhs : (b - a) * Ld * S * intAbs (x - y) + a * Ln * S * intAbs (x - y) =
        ((b - a) * Ld + a * Ln) * S * intAbs (x - y) := by
      rw [← int_add_mul ((b - a) * Ld * S) (a * Ln * S) (intAbs (x - y)),
          ← int_add_mul ((b - a) * Ld) (a * Ln) S]
    have hadd : Ld * intAbs ((b - a) * S * (x - y)) + Ld * intAbs (a * (T x - T y)) ≤
        ((b - a) * Ld + a * Ln) * S * intAbs (x - y) := by
      rw [hterm1, ← hrhs]
      have hsub := int_add_le_add (int_le_refl ((b - a) * Ld * S * intAbs (x - y))) hterm2
      rw [hright] at hsub
      rw [hleft]
      exact hsub
    rw [int_mul_add] at htri
    exact int_le_trans htri hadd
  have hstrict : 0 < a → Ln < Ld → (b - a) * Ld + a * Ln < b * Ld := by
    intro ha_pos hLnLd
    have hmul : a * Ln < a * Ld := int_mul_lt_mul_of_pos_left ha_pos hLnLd
    have hdiff : 0 < a * Ld - a * Ln := int_sub_pos_of_lt hmul
    have hcancel : b * Ld - ((b - a) * Ld + a * Ln) = a * Ld - a * Ln := by
      have hsplit : b * Ld = (b - a) * Ld + a * Ld := by
        rw [← int_add_mul (b - a) a Ld, int_sub_add_cancel b a]
      rw [hsplit, int_add_sub_add, int_sub_self, int_zero_add]
    apply int_lt_of_sub_pos
    rw [hcancel]
    exact hdiff
  exact ⟨hstep, hstrict⟩

/-- Theorem 7: Exact `eta = 3/8` (`eta* = 0.375`) KM eigenvalue contraction:
for `p / q in [-1, 1]` (`0 < q`), `|5q + 3p| <= 8q`; for `-q <= p <= 0`, `|5q + 3p| <= 5q`;
and at `p = -q` (`lambda = -1`), `|5q + 3(-q)| = 2q` (`1/4` contraction vs `1` undamped). -/
theorem km_eta_3_8_contraction_spectrum (p q x : Int)
    (hq : 0 < q) (hlo : -q ≤ p) (hhi : p ≤ q) :
    (kmStep 3 8 q (fun z => p * z) x = (5 * q + 3 * p) * x) ∧
    (intAbs (5 * q + 3 * p) ≤ 8 * q) ∧
    (p ≤ 0 → intAbs (5 * q + 3 * p) ≤ 5 * q) ∧
    (p = -q → intAbs (5 * q + 3 * p) = 2 * q) := by
  have heq : kmStep 3 8 q (fun z => p * z) x = (5 * q + 3 * p) * x := by
    unfold kmStep
    have h5 : (8 : Int) - 3 = 5 := rfl
    rw [h5, int_add_mul, int_mul_assoc 3 p x]
  have h3p_lo : -(3 * q) ≤ 3 * p := by
    have t := int_mul_le_mul_of_nonneg_left (c := (3 : Int)) (int_le_of_sub_ofNat (k := 3) (int_sub_zero _)) hlo
    rw [int_mul_neg] at t
    exact t
  have h3p_hi : 3 * p ≤ 3 * q :=
    int_mul_le_mul_of_nonneg_left (c := (3 : Int)) (int_le_of_sub_ofNat (k := 3) (int_sub_zero _)) hhi
  have h8_lo : -(8 * q) ≤ 5 * q + 3 * p := by
    have h2 : 2 * q ≤ 5 * q + 3 * p := by
      have t := int_add_le_add (int_le_refl (5 * q)) h3p_lo
      have hs : 5 * q + -(3 * q) = 2 * q := by rw [← int_sub_eq_add_neg, ← int_sub_mul]; rfl
      rw [hs] at t
      exact t
    have hneg8 : -(8 * q) ≤ 2 * q := by
      have h10 : 0 ≤ 10 * q := int_mul_nonneg (int_le_of_sub_ofNat (k := 10) (int_sub_zero _)) (int_le_of_lt hq)
      apply int_le_of_sub_nonneg
      rw [int_sub_eq_add_neg, int_neg_neg, ← int_add_mul]
      exact h10
    exact int_le_trans hneg8 h2
  have h8_hi : 5 * q + 3 * p ≤ 8 * q := by
    have t := int_add_le_add (int_le_refl (5 * q)) h3p_hi
    have hs : 5 * q + 3 * q = 8 * q := by rw [← int_add_mul]; rfl
    rw [hs] at t
    exact t
  have hband : intAbs (5 * q + 3 * p) ≤ 8 * q := intAbs_le_of_bounds h8_lo h8_hi
  have hneg_mode : p ≤ 0 → intAbs (5 * q + 3 * p) ≤ 5 * q := by
    intro hp0
    have h3p0 : 3 * p ≤ 0 := by
      have t := int_mul_le_mul_of_nonneg_left (c := (3 : Int)) (int_le_of_sub_ofNat (k := 3) (int_sub_zero _)) hp0
      rw [int_mul_zero] at t
      exact t
    have hhi5 : 5 * q + 3 * p ≤ 5 * q := by
      have t := int_add_le_add (int_le_refl (5 * q)) h3p0
      rw [int_add_zero] at t
      exact t
    have hlo5 : -(5 * q) ≤ 5 * q + 3 * p := by
      have h2 : 2 * q ≤ 5 * q + 3 * p := by
        have t := int_add_le_add (int_le_refl (5 * q)) h3p_lo
        have hs : 5 * q + -(3 * q) = 2 * q := by rw [← int_sub_eq_add_neg, ← int_sub_mul]; rfl
        rw [hs] at t
        exact t
      have hneg5 : -(5 * q) ≤ 2 * q := by
        have h7 : 0 ≤ 7 * q := int_mul_nonneg (int_le_of_sub_ofNat (k := 7) (int_sub_zero _)) (int_le_of_lt hq)
        apply int_le_of_sub_nonneg
        rw [int_sub_eq_add_neg, int_neg_neg, ← int_add_mul]
        exact h7
      exact int_le_trans hneg5 h2
    exact intAbs_le_of_bounds hlo5 hhi5
  have hanti : p = -q → intAbs (5 * q + 3 * p) = 2 * q := by
    intro hpeq
    rw [hpeq, int_mul_neg]
    have hs : 5 * q + -(3 * q) = 2 * q := by rw [← int_sub_eq_add_neg, ← int_sub_mul]; rfl
    rw [hs]
    exact intAbs_of_nonneg (int_mul_nonneg (int_le_of_sub_ofNat (k := 2) (int_sub_zero _)) (int_le_of_lt hq))
  exact ⟨heq, hband, hneg_mode, hanti⟩

/-- Theorem 8: Quantized-loop KM error-amplification bound (`K=1` benign vs `K=2` breach):
(a) 1-step KM quantization perturbation triangle inequality;
(b) `k`-step affine geometric recurrence `D^k |e_k| <= rho^k |e_0| + c * geomSum D rho k`;
(c) Concrete witness instantiated from `(b)` (`eta=3/8, eps=1/80, margin=1/100`):
`K=1` error `3/640 < 1/100`, uncanonicalized `L=9/4` (`rho=47/32`) breaches margin at `K=2`
(`237/20480 > 1/100`), canonicalized `L=1/4` (`rho=23/32`) stays safe (`165/20480 = 33/4096 < 1/100`). -/
theorem km_quantized_loop_error_amplification (a b S Ln Ld : Int) (T : Int → Int)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hS0 : 0 < S) (hLd : 0 < Ld)
    (hLip : ∀ u v : Int, Ld * intAbs (T u - T v) ≤ S * Ln * intAbs (u - v))
    (D rho c : Int) (hD : 0 < D) (hrho : 0 ≤ rho) (_hc : 0 ≤ c) (e : Nat → Int)
    (hrec : ∀ t : Nat, D * intAbs (e (t + 1)) ≤ rho * intAbs (e t) + c) :
    (∀ u v qErr : Int,
      Ld * intAbs ((kmStep a b S T u + a * S * qErr) - kmStep a b S T v) ≤
        ((b - a) * Ld + a * Ln) * S * intAbs (u - v) + a * Ld * S * intAbs qErr) ∧
    (∀ k : Nat, powInt D k * intAbs (e k) ≤ powInt rho k * intAbs (e 0) + c * geomSum D rho k) ∧
    (D = 32 → c = 3 → e 0 = 0 →
      (rho = 47 → 1024 * intAbs (e 2) ≤ 237) ∧
      (rho = 23 → 1024 * intAbs (e 2) ≤ 165)) ∧
    (3 * 100 < 640 ∧ 1 * 20480 < 237 * 100 ∧ 33 * 100 < 4096 ∧ 33 * 5 = 165 ∧ 4096 * 5 = 20480) := by
  have h1step : ∀ u v qErr : Int,
      Ld * intAbs ((kmStep a b S T u + a * S * qErr) - kmStep a b S T v) ≤
        ((b - a) * Ld + a * Ln) * S * intAbs (u - v) + a * Ld * S * intAbs qErr := by
    intro u v qErr
    have hLd_nn : 0 ≤ Ld := int_le_of_lt hLd
    have hre : (kmStep a b S T u + a * S * qErr) - kmStep a b S T v =
        (kmStep a b S T u - kmStep a b S T v) + a * S * qErr := by
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc,
          int_add_comm (a * S * qErr) (-kmStep a b S T v), ← int_add_assoc]
    rw [hre]
    have htri : Ld * intAbs ((kmStep a b S T u - kmStep a b S T v) + a * S * qErr) ≤
        Ld * intAbs (kmStep a b S T u - kmStep a b S T v) + Ld * intAbs (a * S * qErr) := by
      rw [← int_mul_add]
      exact int_mul_le_mul_of_nonneg_left hLd_nn (intAbs_triangle _ _)
    have hkm := (km_contractive_step_bound a b S Ln Ld T ha0 hab hS0 hLd hLip).1 u v
    have hq : Ld * intAbs (a * S * qErr) = a * Ld * S * intAbs qErr := by
      rw [intAbs_mul, intAbs_mul, intAbs_of_nonneg ha0, intAbs_of_nonneg (int_le_of_lt hS0)]
      rw [← int_mul_assoc Ld (a * S) (intAbs qErr), ← int_mul_assoc Ld a S, int_mul_comm Ld a]
    rw [hq] at htri
    exact int_le_trans htri (int_add_le_add hkm (int_le_refl _))
  have hmult : ∀ k : Nat, powInt D k * intAbs (e k) ≤ powInt rho k * intAbs (e 0) + c * geomSum D rho k := by
    intro k
    induction k with
    | zero =>
      change 1 * intAbs (e 0) ≤ 1 * intAbs (e 0) + c * 0
      rw [int_mul_zero, int_add_zero]
      exact int_le_refl _
    | succ m ih =>
      change (powInt D m * D) * intAbs (e (m + 1)) ≤
        (powInt rho m * rho) * intAbs (e 0) + c * (geomSum D rho m * rho + powInt D m)
      have hDm : 0 ≤ powInt D m := powInt_nonneg (int_le_of_lt hD) m
      have h1 : (powInt D m * D) * intAbs (e (m + 1)) ≤ powInt D m * (rho * intAbs (e m) + c) := by
        rw [int_mul_assoc (powInt D m) D (intAbs (e (m + 1)))]
        exact int_mul_le_mul_of_nonneg_left hDm (hrec m)
      have h2 : powInt D m * (rho * intAbs (e m) + c) ≤
          rho * (powInt rho m * intAbs (e 0) + c * geomSum D rho m) + c * powInt D m := by
        rw [int_mul_add, int_mul_left_comm (powInt D m) rho (intAbs (e m)), int_mul_comm (powInt D m) c]
        exact int_add_le_add (int_mul_le_mul_of_nonneg_left hrho ih) (int_le_refl _)
      have hr : rho * (powInt rho m * intAbs (e 0) + c * geomSum D rho m) + c * powInt D m =
          (powInt rho m * rho) * intAbs (e 0) + c * (geomSum D rho m * rho + powInt D m) := by
        rw [int_mul_add, ← int_mul_assoc rho (powInt rho m) (intAbs (e 0)), int_mul_comm rho (powInt rho m)]
        rw [int_mul_left_comm rho c (geomSum D rho m), int_mul_comm rho (geomSum D rho m)]
        rw [int_add_assoc, ← int_mul_add c (geomSum D rho m * rho) (powInt D m)]
      rw [← hr]
      exact int_le_trans h1 h2
  have hinst : D = 32 → c = 3 → e 0 = 0 →
      (rho = 47 → 1024 * intAbs (e 2) ≤ 237) ∧
      (rho = 23 → 1024 * intAbs (e 2) ≤ 165) := by
    intro hD32 hc3 he0
    have h2 := hmult 2
    rw [hD32, hc3, he0] at h2
    have hpow32 : powInt 32 2 = 1024 := rfl
    have habs0 : intAbs 0 = 0 := rfl
    rw [hpow32, habs0, int_mul_zero, int_zero_add] at h2
    refine ⟨?_, ?_⟩
    · intro hr47
      rw [hr47] at h2
      have hval : (3 : Int) * geomSum 32 47 2 = 237 := rfl
      rw [hval] at h2
      exact h2
    · intro hr23
      rw [hr23] at h2
      have hval : (3 : Int) * geomSum 32 23 2 = 165 := rfl
      rw [hval] at h2
      exact h2
  exact ⟨h1step, hmult, hinst, by decide⟩

private theorem int_diff_cubes (x y : Int) :
    y * y * y - x * x * x = (y - x) * (y * y + y * x + x * x) := by
  have h1 : (y - x) * (y * y + y * x + x * x) =
      (y * (y * y) + y * (y * x) + y * (x * x)) - (x * (y * y) + x * (y * x) + x * (x * x)) := by
    rw [int_sub_mul, int_mul_add, int_mul_add, int_mul_add, int_mul_add]
  have c1 : y * (y * y) = y * y * y := (int_mul_assoc y y y).symm
  have c2 : x * (x * x) = x * x * x := (int_mul_assoc x x x).symm
  have c3 : y * (y * x) = x * (y * y) := by rw [← int_mul_assoc y y x, int_mul_comm (y * y) x]
  have c4 : y * (x * x) = x * (y * x) := by rw [← int_mul_assoc y x x, int_mul_comm (y * x) x]
  rw [h1, c1, c2, c3, c4]
  rw [int_add_assoc (y * y * y) (x * (y * y)) (x * (y * x))]
  rw [int_add_comm (x * (y * y) + x * (y * x)) (x * x * x)]
  rw [int_add_sub_add (x * x * x) (y * y * y) (x * (y * y) + x * (y * x)) (x * (y * y) + x * (y * x))]
  rw [int_sub_self, int_add_zero]

/-- Theorem 9: Pure-`Init` zero-axiom universal Al-Kashi cubic Banach contraction:
for `0 <= x < y <= B` and `3 * B^2 < p`, `y^3 - x^3 < p * (y - x)`. -/
theorem kashi_cubic_banach_contraction_pure (p B x y : Int)
    (hx0 : 0 ≤ x) (hxB : x ≤ B) (_hy0 : 0 ≤ y) (hyB : y ≤ B) (hxy : x < y)
    (hp : 3 * (B * B) < p) :
    y * y * y - x * x * x < p * (y - x) := by
  have hdiff_cub := int_diff_cubes x y
  have hsq_le : ∀ z : Int, 0 ≤ z → z ≤ B → z * z ≤ B * B := by
    intro z hz0 hzB
    exact int_le_trans (int_mul_le_mul_of_nonneg_left hz0 hzB)
      (int_mul_le_mul_of_nonneg_right (int_le_trans hz0 hzB) hzB)
  have h1 : y * y ≤ B * B := hsq_le y (int_le_trans hx0 (int_le_of_lt hxy)) hyB
  have h2 : x * x ≤ B * B := hsq_le x hx0 hxB
  have h3 : y * x ≤ B * B :=
    int_le_trans (int_mul_le_mul_of_nonneg_right hx0 hyB)
      (int_mul_le_mul_of_nonneg_left (int_le_trans hx0 hxB) hxB)
  have hsum : y * y + y * x + x * x ≤ 3 * (B * B) := by
    have h3eq : 3 * (B * B) = B * B + B * B + B * B := by
      have h21 : (3 : Int) = 1 + 1 + 1 := rfl
      rw [h21, int_add_mul, int_add_mul, int_one_mul]
    rw [h3eq]
    exact int_add_le_add (int_add_le_add h1 h3) h2
  have hlt : y * y + y * x + x * x < p := int_lt_of_le_of_lt hsum hp
  have hpos : 0 < y - x := int_sub_pos_of_lt hxy
  have hmul : (y - x) * (y * y + y * x + x * x) < (y - x) * p :=
    int_mul_lt_mul_of_pos_left hpos hlt
  rw [← hdiff_cub, int_mul_comm (y - x) p] at hmul
  exact hmul

/-- Theorem 10: Pure-`Init` zero-axiom exact `1/625` contraction rate for Al-Kashi's `sin 1 deg`
recurrence on `[0, 1/50]`: `625 * (4 * (y^3 - x^3)) <= 3 * (2500 * M^2) * (y - x)`. -/
theorem kashi_sin1_contraction_factor_625_pure (M x y : Int)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) (hxy : x ≤ y) :
    (2500 * (y * y * y - x * x * x) ≤ 3 * (50 * M * (50 * M)) * (y - x)) ∧
    (625 * (4 * (y * y * y - x * x * x)) ≤ 3 * (2500 * (M * M)) * (y - x)) := by
  have hdiff_cub := int_diff_cubes x y
  have hsq_le : ∀ z : Int, 0 ≤ z → z ≤ M → z * z ≤ M * M := by
    intro z hz0 hzM
    exact int_le_trans (int_mul_le_mul_of_nonneg_left hz0 hzM)
      (int_mul_le_mul_of_nonneg_right (int_le_trans hz0 hzM) hzM)
  have h1 : y * y ≤ M * M := hsq_le y hy0 hyM
  have h2 : x * x ≤ M * M := hsq_le x hx0 hxM
  have h3 : y * x ≤ M * M :=
    int_le_trans (int_mul_le_mul_of_nonneg_right hx0 hyM)
      (int_mul_le_mul_of_nonneg_left (int_le_trans hx0 hxM) hxM)
  have hsum : y * y + y * x + x * x ≤ 3 * (M * M) := by
    have h3eq : 3 * (M * M) = M * M + M * M + M * M := by
      have t : (3 : Int) = 1 + 1 + 1 := rfl
      rw [t, int_add_mul, int_add_mul, int_one_mul]
    rw [h3eq]
    exact int_add_le_add (int_add_le_add h1 h3) h2
  have hdiff_nn : 0 ≤ y - x := int_sub_nonneg_of_le hxy
  have h2500_nn : (0 : Int) ≤ 2500 := int_le_of_sub_ofNat (k := 2500) (int_sub_zero _)
  have hmul : (2500 * (y - x)) * (y * y + y * x + x * x) ≤ (2500 * (y - x)) * (3 * (M * M)) :=
    int_mul_le_mul_of_nonneg_left (int_mul_nonneg h2500_nn hdiff_nn) hsum
  have hl : (2500 * (y - x)) * (y * y + y * x + x * x) = 2500 * (y * y * y - x * x * x) := by
    rw [int_mul_assoc, ← hdiff_cub]
  have h50 : 50 * M * (50 * M) = 2500 * (M * M) := by
    rw [int_mul_assoc 50 M (50 * M), int_mul_left_comm M 50 M, ← int_mul_assoc 50 50 (M * M)]
    rfl
  have hr : (2500 * (y - x)) * (3 * (M * M)) = 3 * (2500 * (M * M)) * (y - x) := by
    rw [int_mul_comm (2500 * (y - x)) (3 * (M * M)), int_mul_assoc 3 (M * M) (2500 * (y - x)),
        ← int_mul_assoc (M * M) 2500 (y - x), int_mul_comm (M * M) 2500,
        ← int_mul_assoc 3 (2500 * (M * M)) (y - x)]
  rw [hl, hr] at hmul
  have h625_4 : 625 * (4 * (y * y * y - x * x * x)) = 2500 * (y * y * y - x * x * x) := by
    rw [← int_mul_assoc 625 4 _]
    rfl
  rw [h50]
  have hmul2 : 625 * (4 * (y * y * y - x * x * x)) ≤ 3 * (2500 * (M * M)) * (y - x) := by
    rw [h625_4]
    exact hmul
  exact ⟨hmul, hmul2⟩

/-- Witness error sequence for Theorem 11: `625^4, 625^3, 625^2, 625, 1, 0, 0, ...`.
It meets the one-step `1/625` bound with equality for `t < 4`. -/
def kashiDecayWitness : Nat → Int
  | 0 => 152587890625
  | 1 => 244140625
  | 2 => 390625
  | 3 => 625
  | 4 => 1
  | _ + 5 => 0

/-- Theorem 11: Iterated `1/625` error decay. For any integer error sequence `e` with
`625 * |e (t+1)| <= |e t|` at every step, `625^k * |e k| <= |e 0|` (`625^4 = 152,587,890,625`).
`e t` stands for the scaled error `|x_t - x*|` of an iteration whose one-step rate is `1/625`,
which Theorem 10 gives for Al-Kashi's map on `[0, 1/50]`; this file does not construct the
real-valued Al-Kashi iterates. The last conjunct shows the hypothesis is satisfiable by the
non-constant `kashiDecayWitness`, which attains the bound at `k = 4`, so the rate `625` cannot
be raised to `626` there. -/
theorem kashi_sin1_iterated_625_decay (e : Nat → Int)
    (hstep : ∀ t : Nat, 625 * intAbs (e (t + 1)) ≤ intAbs (e t)) :
    (∀ k : Nat, powInt 625 k * intAbs (e k) ≤ intAbs (e 0)) ∧
    (powInt 625 4 = 152587890625) ∧
    ((∀ t : Nat, 625 * intAbs (kashiDecayWitness (t + 1)) ≤ intAbs (kashiDecayWitness t)) ∧
     kashiDecayWitness 0 ≠ kashiDecayWitness 1 ∧
     powInt 625 4 * intAbs (kashiDecayWitness 4) = intAbs (kashiDecayWitness 0) ∧
     ¬ (powInt 626 4 * intAbs (kashiDecayWitness 4) ≤ intAbs (kashiDecayWitness 0))) := by
  have hdec : ∀ k : Nat, powInt 625 k * intAbs (e k) ≤ intAbs (e 0) := by
    intro k
    induction k with
    | zero =>
      change 1 * intAbs (e 0) ≤ intAbs (e 0)
      rw [int_one_mul]
      exact int_le_refl _
    | succ m ih =>
      change (powInt 625 m * 625) * intAbs (e (m + 1)) ≤ intAbs (e 0)
      have h625_nn : (0 : Int) ≤ 625 := int_le_of_sub_ofNat (k := 625) (int_sub_zero _)
      have hpm : 0 ≤ powInt 625 m := powInt_nonneg h625_nn m
      have h1 : (powInt 625 m * 625) * intAbs (e (m + 1)) ≤ powInt 625 m * intAbs (e m) := by
        rw [int_mul_assoc (powInt 625 m) 625 _]
        exact int_mul_le_mul_of_nonneg_left hpm (hstep m)
      exact int_le_trans h1 ih
  have hwit : ∀ t : Nat, 625 * intAbs (kashiDecayWitness (t + 1)) ≤ intAbs (kashiDecayWitness t) := by
    intro t
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 =>
      change (625 : Int) * intAbs 0 ≤ intAbs 0
      decide
  exact ⟨hdec, by decide, hwit, by decide, by decide, by decide⟩

def cmhcKmStep (a b α D S : Int) (n : Nat) (P : Nat → Nat → Int) (u : Nat → Int) (i : Nat) : Int :=
  kmStep a b (D * S * Int.ofNat n) (fun _ => sumN n (fun j => cmhcEntry α D S n P i j * u j)) (u i)

/-- Theorem 12: Combined `cmHC` / KM (`eta = 3/8`) / `1/625` contraction bounds. The parts are
independent facts stated together, not an operator isomorphism:
- `KM_{3/8}` on any `cmHC` doubly-stochastic `1^perp` operator contracts by `(5*D + 3*alpha)/(8*D) < 1`
  (`791/800 < 1` at `gamma = 97/100`);
- for any map `g` on a grid of scale `Q > 0` with `625 * |g p - g q| <= Q * |p - q|`
  (real slope at most `1/625`), `625 * |KM_{3/8}(g)(x) - KM_{3/8}(g)(y)| <= (8 * 391) * Q * |x - y|`,
  i.e. the damped step has rate `(5 + 3/625)/8 = 391/625 < 1`;
- the hypothesis on `g` is satisfiable by a non-constant map: `g = id` at scale `Q = 625`. -/
theorem kashi_cmhc_km_unified_isomorphism
    (n : Nat) (D α S B : Int) (P : Nat → Nat → Int) (u v : Nat → Int)
    (hD : 0 < D) (hα0 : 0 ≤ α) (hαD : α ≤ D) (hS0 : 0 ≤ S)
    (hP_nonneg : ∀ i j : Nat, i < n → j < n → 0 ≤ P i j)
    (hP_row : ∀ i : Nat, i < n → sumN n (P i) = S)
    (hP_col : ∀ j : Nat, j < n → sumN n (fun i => P i j) = S)
    (huv_zero : sumN n (fun j => u j - v j) = 0)
    (huv_bound : ∀ j : Nat, j < n → intAbs (u j - v j) ≤ B)
    (g : Int → Int) (Q x y : Int) (hQ : 0 < Q)
    (hg : ∀ p q : Int, 625 * intAbs (g p - g q) ≤ Q * intAbs (p - q)) :
    (∀ i : Nat, i < n →
      intAbs (cmhcKmStep 3 8 α D S n P u i - cmhcKmStep 3 8 α D S n P v i) ≤
        (5 * D + 3 * α) * (S * Int.ofNat n * B)) ∧
    (α < D → 5 * D + 3 * α < 8 * D) ∧
    (5 * (cmhcGammaDen : Int) + 3 * (cmhcGammaNum : Int) = 791 ∧ (791 : Int) < 8 * (cmhcGammaDen : Int)) ∧
    (625 * intAbs (kmStep 3 8 Q g x - kmStep 3 8 Q g y) ≤ (8 * 391) * Q * intAbs (x - y)) ∧
    (5 * 625 + 3 * 1 = 8 * 391 ∧ (391 : Int) < 625) ∧
    ((∀ p q : Int, 625 * intAbs ((fun z : Int => z) p - (fun z : Int => z) q) ≤ 625 * intAbs (p - q)) ∧
     (fun z : Int => z) 0 ≠ (fun z : Int => z) 1) := by
  have hcmhc_sub := cmhc_zero_mean_subspace_exact_contraction n D α S B 0 P (fun j => u j - v j)
    hD hα0 hαD hS0 hP_nonneg hP_row hP_col huv_zero huv_bound
  have hcmhc_km : ∀ i : Nat, i < n →
      intAbs (cmhcKmStep 3 8 α D S n P u i - cmhcKmStep 3 8 α D S n P v i) ≤
        (5 * D + 3 * α) * (S * Int.ofNat n * B) := by
    intro i hi
    have hdiff : cmhcKmStep 3 8 α D S n P u i - cmhcKmStep 3 8 α D S n P v i =
        5 * (D * S * Int.ofNat n) * (u i - v i) +
          3 * sumN n (fun j => cmhcEntry α D S n P i j * (u j - v j)) := by
      unfold cmhcKmStep kmStep
      have h5 : (8 : Int) - 3 = 5 := rfl
      rw [h5, int_add_sub_add, ← int_mul_sub (5 * (D * S * Int.ofNat n)) (u i) (v i)]
      rw [← int_mul_sub 3 _ _, ← sumN_sub]
      have hcon : sumN n (fun j => cmhcEntry α D S n P i j * u j - cmhcEntry α D S n P i j * v j) =
          sumN n (fun j => cmhcEntry α D S n P i j * (u j - v j)) := by
        apply sumN_congr
        intro j _
        rw [← int_mul_sub]
      rw [hcon]
    rw [hdiff]
    have htri := intAbs_triangle (5 * (D * S * Int.ofNat n) * (u i - v i))
      (3 * sumN n (fun j => cmhcEntry α D S n P i j * (u j - v j)))
    have hn0 : (0 : Int) ≤ Int.ofNat n := int_le_of_sub_ofNat (k := n) (int_sub_zero _)
    have hscale_nn : 0 ≤ D * S * Int.ofNat n :=
      int_mul_nonneg (int_mul_nonneg (int_le_of_lt hD) hS0) hn0
    have h5_nn : (0 : Int) ≤ 5 := int_le_of_sub_ofNat (k := 5) (int_sub_zero _)
    have h3_nn : (0 : Int) ≤ 3 := int_le_of_sub_ofNat (k := 3) (int_sub_zero _)
    have ht1 : intAbs (5 * (D * S * Int.ofNat n) * (u i - v i)) ≤ (5 * D) * (S * Int.ofNat n * B) := by
      rw [intAbs_mul, intAbs_of_nonneg (int_mul_nonneg h5_nn hscale_nn)]
      have hm := int_mul_le_mul_of_nonneg_left (int_mul_nonneg h5_nn hscale_nn) (huv_bound i hi)
      have hassoc : 5 * (D * S * Int.ofNat n) * B = (5 * D) * (S * Int.ofNat n * B) := by
        rw [int_mul_assoc 5 (D * S * Int.ofNat n) B,
            int_mul_assoc (D * S) (Int.ofNat n) B,
            int_mul_assoc D S (Int.ofNat n * B),
            ← int_mul_assoc 5 D (S * (Int.ofNat n * B)),
            int_mul_assoc S (Int.ofNat n) B]
      rw [← hassoc]
      exact hm
    have ht2 : intAbs (3 * sumN n (fun j => cmhcEntry α D S n P i j * (u j - v j))) ≤
        (3 * α) * (S * Int.ofNat n * B) := by
      rw [intAbs_mul, intAbs_of_nonneg h3_nn, int_mul_assoc 3 α (S * Int.ofNat n * B)]
      exact int_mul_le_mul_of_nonneg_left h3_nn (hcmhc_sub.2.1 i hi)
    have hcomb : (5 * D) * (S * Int.ofNat n * B) + (3 * α) * (S * Int.ofNat n * B) =
        (5 * D + 3 * α) * (S * Int.ofNat n * B) :=
      (int_add_mul (5 * D) (3 * α) (S * Int.ofNat n * B)).symm
    rw [← hcomb]
    exact int_le_trans htri (int_add_le_add ht1 ht2)
  have hcmhc_strict : α < D → 5 * D + 3 * α < 8 * D := by
    intro hlt
    have h3pos : (0 : Int) < 3 := int_le_of_sub_ofNat (k := 2) rfl
    have h3lt : 3 * α < 3 * D := int_mul_lt_mul_of_pos_left h3pos hlt
    have hsum_lt : 5 * D + 3 * α < 5 * D + 3 * D := by
      apply int_lt_of_sub_pos
      rw [int_add_sub_add, int_sub_self, int_zero_add]
      exact int_sub_pos_of_lt h3lt
    have h8eq : 5 * D + 3 * D = 8 * D := by rw [← int_add_mul]; rfl
    rw [h8eq] at hsum_lt
    exact hsum_lt
  have hg1 : ∀ p q : Int, 625 * intAbs (g p - g q) ≤ Q * 1 * intAbs (p - q) := by
    intro p q
    rw [int_mul_one]
    exact hg p q
  have h1 := (km_contractive_step_bound 3 8 Q 1 625 g
    (int_le_of_sub_ofNat (k := 3) (int_sub_zero _))
    (int_le_of_sub_ofNat (k := 5) (by rfl))
    hQ
    (int_le_of_sub_ofNat (k := 624) (by rfl))
    hg1).1 x y
  have h1_eq : ((8 : Int) - 3) * 625 + 3 * 1 = 8 * 391 := rfl
  rw [h1_eq] at h1
  have h2 : 5 * 625 + 3 * 1 = 8 * 391 ∧ (391 : Int) < 625 := by decide
  have hcmhc_wit : 5 * (cmhcGammaDen : Int) + 3 * (cmhcGammaNum : Int) = 791 ∧
      (791 : Int) < 8 * (cmhcGammaDen : Int) := by decide
  have hid : ∀ p q : Int,
      625 * intAbs ((fun z : Int => z) p - (fun z : Int => z) q) ≤ 625 * intAbs (p - q) :=
    fun p q => int_le_refl _
  exact ⟨hcmhc_km, hcmhc_strict, hcmhc_wit, h1, h2, hid, by decide⟩

/-- Theorem 13: Zero-axiom Al-Kashi rationalized chord identity & bit-loss cancellation wall
explaining why 7-bit BF16 subtraction loses precision under rounding. -/
theorem kashi_cancellation_chord_wall_pure (D c s B : Int)
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hB : 0 < B)
    (hpyth : s * s + c * c = 4 * (D * D)) (hscale : c * B ≤ D) :
    ((2 * D - s) * (2 * D + s) = c * c) ∧
    (0 < 2 * D - s) ∧
    (4 * (B * B) * (2 * D - s) < 2 * D) := by
  have hrat : (2 * D - s) * (2 * D + s) = c * c := by
    have hexp : (2 * D - s) * (2 * D + s) = (2 * D) * (2 * D) - s * s := by
      rw [int_sub_mul, int_mul_add, int_mul_add, int_mul_comm s (2 * D)]
      rw [int_add_comm (2 * D * s) (s * s),
          int_add_sub_add (s * s) (2 * D * (2 * D)) (2 * D * s) (2 * D * s),
          int_sub_self, int_add_zero]
    have h4 : (2 * D) * (2 * D) = 4 * (D * D) := by
      rw [int_mul_assoc 2 D (2 * D), int_mul_left_comm D 2 D, ← int_mul_assoc 2 2 (D * D)]
      rfl
    rw [hexp, h4, ← hpyth, int_add_comm (s * s) (c * c), int_add_sub_cancel]
  have h2Ds_pos : 0 < 2 * D + s := by
    have h2D : 0 < 2 * D := int_mul_pos (int_le_of_sub_ofNat (k := 1) (by rfl)) hD
    have hle : 2 * D ≤ 2 * D + s := by
      have t := int_add_le_add (int_le_refl (2 * D)) (int_le_of_lt hs)
      rw [int_add_zero] at t
      exact t
    exact int_lt_of_lt_of_le h2D hle
  have hgap_clean : 0 < 2 * D - s := by
    rcases int_le_total 1 (2 * D - s) with hge | hle
    · change (0 : Int) + 1 ≤ 2 * D - s
      rw [int_zero_add]
      exact hge
    · rcases int_eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
        exact int_le_of_sub_ofNat (k := 0) rfl
      · have hnonpos : 2 * D - s ≤ 0 := by
          have t := int_add_le_add hlt (int_le_refl (-1))
          change (2 * D - s + 1) + -1 ≤ 1 + -1 at t
          rw [int_add_assoc, int_add_right_neg, int_add_zero] at t
          exact t
        have hneg_nn : 0 ≤ -(2 * D - s) := by
          have t := int_neg_le_neg hnonpos
          rw [int_neg_zero] at t
          exact t
        have hp : 0 ≤ -(2 * D - s) * (2 * D + s) := int_mul_nonneg hneg_nn (int_le_of_lt h2Ds_pos)
        rw [int_neg_mul, hrat] at hp
        have hcc_pos : 0 < c * c := int_mul_pos hc hc
        have hsum : (0 : Int) + 1 ≤ 0 := by
          have hadd := int_add_le_add hcc_pos hp
          change ((0 : Int) + 1) + 0 ≤ c * c + -(c * c) at hadd
          rw [int_add_zero, int_add_right_neg] at hadd
          exact hadd
        rcases int_le_elim hsum with ⟨k, hk⟩
        rw [int_zero_add, int_sub_eq_add_neg, int_zero_add] at hk
        cases hk
  have hlt1 : (2 * D - s) * (2 * D) < c * c := by
    have hdiff : 0 < (2 * D - s) * s := int_mul_pos hgap_clean hs
    have hexp : (2 * D - s) * (2 * D + s) = (2 * D - s) * (2 * D) + (2 * D - s) * s :=
      int_mul_add (2 * D - s) (2 * D) s
    rw [← hrat, hexp]
    apply int_lt_of_sub_pos
    rw [int_add_comm ((2 * D - s) * (2 * D)) ((2 * D - s) * s), int_add_sub_cancel]
    exact hdiff
  have hBB : 0 < B * B := int_mul_pos hB hB
  have hlt2 : (B * B) * ((2 * D - s) * (2 * D)) < (B * B) * (c * c) :=
    int_mul_lt_mul_of_pos_left hBB hlt1
  have hcb_eq : (B * B) * (c * c) = (c * B) * (c * B) := by
    rw [int_mul_assoc B B (c * c), int_mul_left_comm B c c, ← int_mul_assoc B c (B * c), int_mul_comm B c]
  have hcb_le : (c * B) * (c * B) ≤ D * D :=
    int_le_trans (int_mul_le_mul_of_nonneg_left (int_le_of_lt (int_mul_pos hc hB)) hscale)
      (int_mul_le_mul_of_nonneg_right (int_le_of_lt hD) hscale)
  have hlhs_eq : (B * B) * ((2 * D - s) * (2 * D)) = D * (2 * (B * B) * (2 * D - s)) := by
    rw [← int_mul_assoc (B * B) (2 * D - s) (2 * D),
        int_mul_comm ((B * B) * (2 * D - s)) (2 * D),
        int_mul_assoc 2 D ((B * B) * (2 * D - s)),
        int_mul_left_comm 2 D ((B * B) * (2 * D - s)),
        int_mul_assoc 2 (B * B) (2 * D - s)]
  have hDlt : D * (2 * (B * B) * (2 * D - s)) < D * D := by
    rw [← hlhs_eq]
    rw [hcb_eq] at hlt2
    exact int_lt_of_lt_of_le hlt2 hcb_le
  have hcancel : 2 * (B * B) * (2 * D - s) < D := by
    rcases int_le_total (2 * (B * B) * (2 * D - s)) D with hle | hge
    · rcases int_eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hDlt
        rcases int_le_elim hDlt with ⟨k, hk⟩
        rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add] at hk
        cases hk
      · exact hlt
    · have hm : D * D ≤ D * (2 * (B * B) * (2 * D - s)) :=
        int_mul_le_mul_of_nonneg_left (int_le_of_lt hD) hge
      have hbad := int_lt_of_lt_of_le hDlt hm
      rcases int_le_elim hbad with ⟨k, hk⟩
      rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add] at hk
      cases hk
  have h4eq : 4 * (B * B) * (2 * D - s) = 2 * (2 * (B * B) * (2 * D - s)) := by
    have h22 : (4 : Int) = 2 * 2 := rfl
    rw [h22, int_mul_assoc 2 2 (B * B), int_mul_assoc 2 (2 * (B * B)) (2 * D - s)]
  have h2lt : 2 * (2 * (B * B) * (2 * D - s)) < 2 * D :=
    int_mul_lt_mul_of_pos_left (int_le_of_sub_ofNat (k := 1) (by rfl)) hcancel
  rw [← h4eq] at h2lt
  exact ⟨hrat, hgap_clean, h2lt⟩

-- ============================================================================
-- Section 3: `OS2-Xe` Coprime INT8 CRT, Ring Homomorphism, & Fault Detection (7 Theorems)
-- ============================================================================

def phi2 (m1 m2 : Nat) (x : Nat) : Nat × Nat :=
  (eucMod m1 x, eucMod m2 x)

def psi2 (m1 m2 u v : Nat) (r : Nat × Nat) : Nat :=
  eucMod (m1 * m2) (r.1 * (u * m2) + r.2 * (v * m1))

private theorem nat_eq_of_int_sub_mul (M rA rB : Nat) (K : Int)
    (hM : 0 < M) (hrA : rA < M) (hrB : rB < M)
    (hMK : (rA : Int) - (rB : Int) = Int.ofNat M * K) : rA = rB := by
  have hzero_mul : ∀ D K' : Int, 0 ≤ D → D < Int.ofNat M → D = Int.ofNat M * K' → D = 0 := by
    intro D K' hD0 hDM hDMK
    rcases int_le_total 1 K' with hk1 | hk_le0
    · have hMpos : 0 < Int.ofNat M := int_ofNat_lt_ofNat hM
      have hge : Int.ofNat M ≤ Int.ofNat M * K' := by
        have t := int_mul_le_mul_of_nonneg_left (int_le_of_lt hMpos) hk1
        rw [int_mul_one] at t
        exact t
      rw [← hDMK] at hge
      have hbad := int_lt_of_le_of_lt hge hDM
      rcases int_le_elim hbad with ⟨d, hd2⟩
      rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add] at hd2
      cases hd2
    · rcases int_le_total K' 0 with hk_nonpos | hk_ge0
      · rcases int_eq_or_lt_of_le hk_nonpos with heq | hlt
        · rw [heq, int_mul_zero] at hDMK
          exact hDMK
        · have hkm1 : K' ≤ -1 := by
            have t := int_add_le_add hlt (int_le_refl (-1))
            change (K' + 1) + -1 ≤ 0 + -1 at t
            rw [int_add_assoc, int_add_right_neg, int_add_zero, int_zero_add] at t
            exact t
          have hMpos : 0 < Int.ofNat M := int_ofNat_lt_ofNat hM
          have hle_neg : Int.ofNat M * K' ≤ -Int.ofNat M := by
            have t := int_mul_le_mul_of_nonneg_left (int_le_of_lt hMpos) hkm1
            rw [int_mul_neg, int_mul_one] at t
            exact t
          rw [← hDMK] at hle_neg
          have hbad := int_lt_of_lt_of_le hMpos (int_add_le_add (int_le_refl (Int.ofNat M)) (int_le_trans hD0 hle_neg))
          rw [int_add_right_neg] at hbad
          rcases int_le_elim hbad with ⟨d, hd2⟩
          rw [int_sub_eq_add_neg, int_zero_add] at hd2
          cases hd2
      · have hk_lt1 : K' < 1 := by
          rcases int_eq_or_lt_of_le hk_le0 with heq | hlt
          · have hMeq : Int.ofNat M = D := by rw [hDMK, heq, int_mul_one]
            have hbad : Int.ofNat M < Int.ofNat M := by
              rw [hMeq]
              exact int_lt_of_lt_of_le hDM (int_le_of_sub_ofNat (k := 0) (by rw [hMeq, int_sub_self]; rfl))
            rcases int_le_elim hbad with ⟨d, hd2⟩
            rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add] at hd2
            cases hd2
          · exact hlt
        have hk_le0' : K' ≤ 0 := by
          have t := int_add_le_add hk_lt1 (int_le_refl (-1))
          change (K' + 1) + -1 ≤ 1 + -1 at t
          rw [int_add_assoc, int_add_right_neg, int_add_zero] at t
          exact t
        have hk0 : K' = 0 := int_le_antisymm hk_le0' hk_ge0
        rw [hk0, int_mul_zero] at hDMK
        exact hDMK
  rcases int_le_total (rB : Int) (rA : Int) with hBA | hAB
  · have hdiff_lt : (rA : Int) - (rB : Int) < Int.ofNat M := by
      have hrA_lt := int_ofNat_lt_ofNat hrA
      have hrB_nn : (0 : Int) ≤ (rB : Int) := int_le_of_sub_ofNat (k := rB) (int_sub_zero _)
      have hnegB : -(rB : Int) ≤ 0 := by rw [← int_neg_zero]; exact int_neg_le_neg hrB_nn
      have hle : (rA : Int) - (rB : Int) ≤ (rA : Int) := by
        rw [int_sub_eq_add_neg]
        have t := int_add_le_add (int_le_refl (rA : Int)) hnegB
        rw [int_add_zero] at t
        exact t
      exact int_lt_of_le_of_lt hle hrA_lt
    have hdiff0 := hzero_mul ((rA : Int) - (rB : Int)) K (int_sub_nonneg_of_le hBA) hdiff_lt hMK
    exact Int.ofNat.inj (int_sub_eq_zero_iff (rB : Int) (rA : Int) hdiff0).symm
  · have hdiff_lt : (rB : Int) - (rA : Int) < Int.ofNat M := by
      have hrB_lt := int_ofNat_lt_ofNat hrB
      have hrA_nn : (0 : Int) ≤ (rA : Int) := int_le_of_sub_ofNat (k := rA) (int_sub_zero _)
      have hnegA : -(rA : Int) ≤ 0 := by rw [← int_neg_zero]; exact int_neg_le_neg hrA_nn
      have hle : (rB : Int) - (rA : Int) ≤ (rB : Int) := by
        rw [int_sub_eq_add_neg]
        have t := int_add_le_add (int_le_refl (rB : Int)) hnegA
        rw [int_add_zero] at t
        exact t
      exact int_lt_of_le_of_lt hle hrB_lt
    have hr_neg : (rB : Int) - (rA : Int) = Int.ofNat M * (-K) := by
      rw [← int_neg_sub (rA : Int) (rB : Int), hMK, int_mul_neg]
    have hdiff0 := hzero_mul ((rB : Int) - (rA : Int)) (-K) (int_sub_nonneg_of_le hAB) hdiff_lt hr_neg
    exact Int.ofNat.inj (int_sub_eq_zero_iff (rA : Int) (rB : Int) hdiff0)

private theorem crt2_uniqueness (m1 m2 : Nat) (hm1 : 0 < m1) (hm2 : 0 < m2) (u s : Nat)
    (hbez : u * m2 = m1 * s + 1) (A B : Nat)
    (hA1 : eucMod m1 A = eucMod m1 B)
    (hA2 : eucMod m2 A = eucMod m2 B) :
    eucMod (m1 * m2) A = eucMod (m1 * m2) B := by
  have h1 := eucMod_eq_iff_int_div m1 hm1 A B hA1
  have h2 := eucMod_eq_iff_int_div m2 hm2 A B hA2
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  have hbez_i : Int.ofNat u * Int.ofNat m2 - Int.ofNat m1 * Int.ofNat s = 1 := by
    have h := congrArg Int.ofNat hbez
    change Int.ofNat u * Int.ofNat m2 = Int.ofNat m1 * Int.ofNat s + 1 at h
    rw [h, int_add_comm (Int.ofNat m1 * Int.ofNat s) 1, int_add_sub_cancel]
  have hd : (A : Int) - (B : Int) =
      Int.ofNat (m1 * m2) * (q1 * Int.ofNat u - q2 * Int.ofNat s) := by
    have hscale : ((A : Int) - (B : Int)) * 1 =
        ((A : Int) - (B : Int)) * (Int.ofNat u * Int.ofNat m2 - Int.ofNat m1 * Int.ofNat s) := by
      rw [hbez_i]
    rw [int_mul_one, int_mul_sub] at hscale
    have t1 : ((A : Int) - (B : Int)) * (Int.ofNat u * Int.ofNat m2) =
        Int.ofNat (m1 * m2) * (q1 * Int.ofNat u) := by
      rw [hq1]
      change (Int.ofNat m1 * q1) * (Int.ofNat u * Int.ofNat m2) =
        (Int.ofNat m1 * Int.ofNat m2) * (q1 * Int.ofNat u)
      rw [int_mul_assoc (Int.ofNat m1) q1 (Int.ofNat u * Int.ofNat m2)]
      rw [← int_mul_assoc q1 (Int.ofNat u) (Int.ofNat m2), int_mul_comm (q1 * Int.ofNat u) (Int.ofNat m2)]
      rw [← int_mul_assoc (Int.ofNat m1) (Int.ofNat m2) (q1 * Int.ofNat u)]
    have t2 : ((A : Int) - (B : Int)) * (Int.ofNat m1 * Int.ofNat s) =
        Int.ofNat (m1 * m2) * (q2 * Int.ofNat s) := by
      rw [hq2]
      change (Int.ofNat m2 * q2) * (Int.ofNat m1 * Int.ofNat s) =
        (Int.ofNat m1 * Int.ofNat m2) * (q2 * Int.ofNat s)
      rw [int_mul_assoc (Int.ofNat m2) q2 (Int.ofNat m1 * Int.ofNat s)]
      rw [← int_mul_assoc q2 (Int.ofNat m1) (Int.ofNat s), int_mul_comm q2 (Int.ofNat m1)]
      rw [int_mul_assoc (Int.ofNat m1) q2 (Int.ofNat s),
          ← int_mul_assoc (Int.ofNat m2) (Int.ofNat m1) (q2 * Int.ofNat s),
          int_mul_comm (Int.ofNat m2) (Int.ofNat m1)]
    rw [t1, t2, ← int_mul_sub] at hscale
    exact hscale
  have hm12 : 0 < m1 * m2 := nat_mul_pos hm1 hm2
  have hA := eucDivMod_eq (m1 * m2) hm12 A
  have hB := eucDivMod_eq (m1 * m2) hm12 B
  let rA := eucMod (m1 * m2) A
  let rB := eucMod (m1 * m2) B
  have hr_eq : (rA : Int) - (rB : Int) =
      Int.ofNat (m1 * m2) * ((q1 * Int.ofNat u - q2 * Int.ofNat s) -
        (Int.ofNat (eucDiv (m1 * m2) A) - Int.ofNat (eucDiv (m1 * m2) B))) := by
    have hA_i : (A : Int) = Int.ofNat (m1 * m2) * Int.ofNat (eucDiv (m1 * m2) A) + (rA : Int) :=
      congrArg Int.ofNat hA
    have hB_i : (B : Int) = Int.ofNat (m1 * m2) * Int.ofNat (eucDiv (m1 * m2) B) + (rB : Int) :=
      congrArg Int.ofNat hB
    have hdiff : (rA : Int) - (rB : Int) =
        ((A : Int) - (B : Int)) -
          Int.ofNat (m1 * m2) * (Int.ofNat (eucDiv (m1 * m2) A) - Int.ofNat (eucDiv (m1 * m2) B)) := by
      rw [hA_i, hB_i, int_mul_sub, int_add_sub_add]
      rw [int_add_comm (Int.ofNat (m1 * m2) * Int.ofNat (eucDiv (m1 * m2) A) -
            Int.ofNat (m1 * m2) * Int.ofNat (eucDiv (m1 * m2) B)) ((rA : Int) - (rB : Int))]
      rw [int_add_sub_cancel]
    rw [hdiff, hd, ← int_mul_sub]
  exact nat_eq_of_int_sub_mul (m1 * m2) rA rB _ hm12
    (eucMod_lt (m1 * m2) hm12 A) (eucMod_lt (m1 * m2) hm12 B) hr_eq

/-- Theorem 14: General pure-`Init` zero-axiom 2-modulus CRT bijection & ring homomorphism
over `Z/(m1*m2)Z <-> Z/m1Z x Z/m2Z` from explicit Bezout witnesses `u * m2 = m1 * s + 1` and
`v * m1 = m2 * t + 1`. -/
theorem crt2_general_bijection_and_hom (m1 m2 u v s t : Nat)
    (hm1 : 1 < m1) (hm2 : 1 < m2)
    (hu : u * m2 = m1 * s + 1) (hv : v * m1 = m2 * t + 1) :
    (∀ x : Nat, x < m1 * m2 → psi2 m1 m2 u v (phi2 m1 m2 x) = x) ∧
    (∀ r1 r2 : Nat, r1 < m1 → r2 < m2 →
      phi2 m1 m2 (psi2 m1 m2 u v (r1, r2)) = (r1, r2)) ∧
    (∀ a b : Nat,
      phi2 m1 m2 (eucMod (m1 * m2) (a + b)) =
        (eucMod m1 (eucMod m1 a + eucMod m1 b),
         eucMod m2 (eucMod m2 a + eucMod m2 b)) ∧
      phi2 m1 m2 (eucMod (m1 * m2) (a * b)) =
        (eucMod m1 (eucMod m1 a * eucMod m1 b),
         eucMod m2 (eucMod m2 a * eucMod m2 b))) := by
  have h1 : 0 < m1 := Nat.lt_trans (Nat.zero_lt_succ 0) hm1
  have h2 : 0 < m2 := Nat.lt_trans (Nat.zero_lt_succ 0) hm2
  have h12 : 0 < m1 * m2 := nat_mul_pos h1 h2
  have hright : ∀ r1 r2 : Nat, r1 < m1 → r2 < m2 →
      phi2 m1 m2 (psi2 m1 m2 u v (r1, r2)) = (r1, r2) := by
    intro r1 r2 hr1 hr2
    unfold phi2 psi2
    rw [eucMod_mod_mul_left m1 m2 h1 h2 _, eucMod_mod_mul_right m1 m2 h1 h2 _]
    have c1 : eucMod m1 (r1 * (u * m2) + r2 * (v * m1)) = r1 := by
      have hv_mul : r2 * (v * m1) = m1 * (r2 * v) := by
        rw [Nat.mul_comm r2 (v * m1), nat_mul_assoc v m1 r2, Nat.mul_comm v (m1 * r2),
            nat_mul_assoc m1 r2 v, Nat.mul_comm r2 v]
      rw [Nat.add_comm (r1 * (u * m2)) (r2 * (v * m1)), hv_mul, eucMod_mul_add m1 h1]
      rw [eucMod_mul m1 h1, hu, eucMod_mul_add m1 h1, eucMod_of_lt m1 h1 hm1,
          eucMod_of_lt m1 h1 hr1, Nat.mul_one]
      exact eucMod_of_lt m1 h1 hr1
    have c2 : eucMod m2 (r1 * (u * m2) + r2 * (v * m1)) = r2 := by
      have hu_mul : r1 * (u * m2) = m2 * (r1 * u) := by
        rw [← nat_mul_assoc r1 u m2, Nat.mul_comm (r1 * u) m2]
      rw [hu_mul, eucMod_mul_add m2 h2, eucMod_mul m2 h2, hv, eucMod_mul_add m2 h2,
          eucMod_of_lt m2 h2 hm2, eucMod_of_lt m2 h2 hr2, Nat.mul_one]
      exact eucMod_of_lt m2 h2 hr2
    exact Prod.ext c1 c2
  have hleft : ∀ x : Nat, x < m1 * m2 → psi2 m1 m2 u v (phi2 m1 m2 x) = x := by
    intro x hx
    let r := phi2 m1 m2 x
    have hr1 : r.1 < m1 := eucMod_lt m1 h1 x
    have hr2 : r.2 < m2 := eucMod_lt m2 h2 x
    have hphi := hright r.1 r.2 hr1 hr2
    have hmod1 : eucMod m1 (psi2 m1 m2 u v r) = eucMod m1 x := by
      have t := congrArg Prod.fst hphi
      exact t
    have hmod2 : eucMod m2 (psi2 m1 m2 u v r) = eucMod m2 x := by
      have t := congrArg Prod.snd hphi
      exact t
    have huniq := crt2_uniqueness m1 m2 h1 h2 u s hu (psi2 m1 m2 u v r) x hmod1 hmod2
    unfold psi2 at huniq ⊢
    have hmod_idem : eucMod (m1 * m2) (eucMod (m1 * m2) (r.1 * (u * m2) + r.2 * (v * m1))) =
        eucMod (m1 * m2) (r.1 * (u * m2) + r.2 * (v * m1)) :=
      eucMod_of_lt (m1 * m2) h12 (eucMod_lt (m1 * m2) h12 _)
    rw [hmod_idem, eucMod_of_lt (m1 * m2) h12 hx] at huniq
    exact huniq
  have hhom : ∀ a b : Nat,
      phi2 m1 m2 (eucMod (m1 * m2) (a + b)) =
        (eucMod m1 (eucMod m1 a + eucMod m1 b),
         eucMod m2 (eucMod m2 a + eucMod m2 b)) ∧
      phi2 m1 m2 (eucMod (m1 * m2) (a * b)) =
        (eucMod m1 (eucMod m1 a * eucMod m1 b),
         eucMod m2 (eucMod m2 a * eucMod m2 b)) := by
    intro a b
    unfold phi2
    rw [eucMod_mod_mul_left m1 m2 h1 h2, eucMod_mod_mul_right m1 m2 h1 h2]
    rw [eucMod_mod_mul_left m1 m2 h1 h2, eucMod_mod_mul_right m1 m2 h1 h2]
    exact ⟨Prod.ext (eucMod_add m1 h1 a b) (eucMod_add m2 h2 a b),
           Prod.ext (eucMod_mul m1 h1 a b) (eucMod_mul m2 h2 a b)⟩
  exact ⟨hleft, hright, hhom⟩

private theorem pos_251 : 0 < 251 := Nat.succ_pos 250
private theorem pos_253 : 0 < 253 := Nat.succ_pos 252
private theorem pos_255 : 0 < 255 := Nat.succ_pos 254
private theorem pos_256 : 0 < 256 := Nat.succ_pos 255
private theorem pos_127 : 0 < 127 := Nat.succ_pos 126
private theorem pos_128 : 0 < 128 := Nat.succ_pos 127
private theorem pos_63503 : 0 < 63503 := Nat.succ_pos 63502
private theorem pos_16193265 : 0 < 16193265 := Nat.succ_pos 16193264
private theorem pos_16256 : 0 < 16256 := Nat.succ_pos 16255

def phi3_os2 (x : Nat) : Nat × Nat × Nat :=
  (eucMod 251 x, eucMod 253 x, eucMod 255 x)

def psi3_os2 (r : Nat × Nat × Nat) : Nat :=
  let x12 := psi2 251 253 126 126 (r.1, r.2.1)
  psi2 63503 255 55534 32 (x12, r.2.2)

/-- Theorem 15: Exact `OS2-Xe` 3-modulus CRT over `{251, 253, 255}` (`M3 = 16,193,265 > 2^23`):
full bijection + ring homomorphism over `Z/16193265Z <-> Z/251Z x Z/253Z x Z/255Z`. -/
theorem os2_crt3_251_253_255_bijection_and_hom :
    (251 * 253 * 255 = m3Product ∧ 8388608 < m3Product) ∧
    (∀ x : Nat, x < m3Product → psi3_os2 (phi3_os2 x) = x) ∧
    (∀ r1 r2 r3 : Nat, r1 < 251 → r2 < 253 → r3 < 255 →
      phi3_os2 (psi3_os2 (r1, r2, r3)) = (r1, r2, r3)) ∧
    (∀ a b : Nat,
      phi3_os2 (eucMod m3Product (a + b)) =
        (eucMod 251 (eucMod 251 a + eucMod 251 b),
         eucMod 253 (eucMod 253 a + eucMod 253 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b)) ∧
      phi3_os2 (eucMod m3Product (a * b)) =
        (eucMod 251 (eucMod 251 a * eucMod 251 b),
         eucMod 253 (eucMod 253 a * eucMod 253 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b))) := by
  have c12 := crt2_general_bijection_and_hom 251 253 126 126 127 125
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl
  have c123 := crt2_general_bijection_and_hom 63503 255 55534 32 223 7969
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl
  have hleft : ∀ x : Nat, x < m3Product → psi3_os2 (phi3_os2 x) = x := by
    intro x hx
    unfold psi3_os2 phi3_os2
    have hphi12 : phi2 251 253 (eucMod 63503 x) = (eucMod 251 x, eucMod 253 x) := by
      unfold phi2
      rw [eucMod_mod_mul_left 251 253 pos_251 pos_253 x,
          eucMod_mod_mul_right 251 253 pos_251 pos_253 x]
    have hx_rec : psi2 251 253 126 126 (eucMod 251 x, eucMod 253 x) = eucMod 63503 x := by
      rw [← hphi12]
      exact c12.1 (eucMod 63503 x) (eucMod_lt 63503 pos_63503 x)
    rw [hx_rec]
    exact c123.1 x hx
  have hright : ∀ r1 r2 r3 : Nat, r1 < 251 → r2 < 253 → r3 < 255 →
      phi3_os2 (psi3_os2 (r1, r2, r3)) = (r1, r2, r3) := by
    intro r1 r2 r3 hr1 hr2 hr3
    unfold phi3_os2 psi3_os2
    let x12 := psi2 251 253 126 126 (r1, r2)
    have hx12_lt : x12 < 63503 := eucMod_lt 63503 pos_63503 _
    have h123 := c123.2.1 x12 r3 hx12_lt hr3
    have hx12_mod : eucMod 63503 (psi2 63503 255 55534 32 (x12, r3)) = x12 :=
      congrArg Prod.fst h123
    have hr3_mod : eucMod 255 (psi2 63503 255 55534 32 (x12, r3)) = r3 :=
      congrArg Prod.snd h123
    have h12_eq := c12.2.1 r1 r2 hr1 hr2
    have hr1_mod : eucMod 251 (psi2 63503 255 55534 32 (x12, r3)) = r1 := by
      rw [← eucMod_mod_mul_left 251 253 pos_251 pos_253 _, hx12_mod]
      exact congrArg Prod.fst h12_eq
    have hr2_mod : eucMod 253 (psi2 63503 255 55534 32 (x12, r3)) = r2 := by
      rw [← eucMod_mod_mul_right 251 253 pos_251 pos_253 _, hx12_mod]
      exact congrArg Prod.snd h12_eq
    exact Prod.ext hr1_mod (Prod.ext hr2_mod hr3_mod)
  have hhom : ∀ a b : Nat,
      phi3_os2 (eucMod m3Product (a + b)) =
        (eucMod 251 (eucMod 251 a + eucMod 251 b),
         eucMod 253 (eucMod 253 a + eucMod 253 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b)) ∧
      phi3_os2 (eucMod m3Product (a * b)) =
        (eucMod 251 (eucMod 251 a * eucMod 251 b),
         eucMod 253 (eucMod 253 a * eucMod 253 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b)) := by
    intro a b
    unfold phi3_os2
    have hmod_step : ∀ y : Nat,
        eucMod 251 (eucMod m3Product y) = eucMod 251 y ∧
        eucMod 253 (eucMod m3Product y) = eucMod 253 y ∧
        eucMod 255 (eucMod m3Product y) = eucMod 255 y := by
      intro y
      have h63503 : eucMod 63503 (eucMod m3Product y) = eucMod 63503 y :=
        eucMod_mod_mul_left 63503 255 pos_63503 pos_255 y
      have h251 : eucMod 251 (eucMod m3Product y) = eucMod 251 y := by
        rw [← eucMod_mod_mul_left 251 253 pos_251 pos_253 (eucMod m3Product y), h63503,
            eucMod_mod_mul_left 251 253 pos_251 pos_253 y]
      have h253 : eucMod 253 (eucMod m3Product y) = eucMod 253 y := by
        rw [← eucMod_mod_mul_right 251 253 pos_251 pos_253 (eucMod m3Product y), h63503,
            eucMod_mod_mul_right 251 253 pos_251 pos_253 y]
      have h255 : eucMod 255 (eucMod m3Product y) = eucMod 255 y :=
        eucMod_mod_mul_right 63503 255 pos_63503 pos_255 y
      exact ⟨h251, h253, h255⟩
    have ha := hmod_step (a + b)
    have hm := hmod_step (a * b)
    rw [ha.1, ha.2.1, ha.2.2, hm.1, hm.2.1, hm.2.2]
    exact ⟨Prod.ext (eucMod_add 251 pos_251 a b) (Prod.ext (eucMod_add 253 pos_253 a b) (eucMod_add 255 pos_255 a b)),
           Prod.ext (eucMod_mul 251 pos_251 a b) (Prod.ext (eucMod_mul 253 pos_253 a b) (eucMod_mul 255 pos_255 a b))⟩
  exact ⟨⟨rfl, Nat.le_of_ble_eq_true rfl⟩, hleft, hright, hhom⟩

def phi4_os2 (x : Nat) : Nat × Nat × Nat × Nat :=
  (eucMod 251 x, eucMod 253 x, eucMod 255 x, eucMod 256 x)

def psi4_os2 (r : Nat × Nat × Nat × Nat) : Nat :=
  let x123 := psi3_os2 (r.1, r.2.1, r.2.2.1)
  psi2 16193265 256 15117931 17 (x123, r.2.2.2)

/-- Theorem 16: Exact `OS2-Xe` 4-modulus CRT over `{251, 253, 255, 256}` (`M4 = 4,145,475,840 > 2^31`):
full bijection + ring homomorphism over `Z/4145475840Z <-> Z/251Z x Z/253Z x Z/255Z x Z/256Z`. -/
theorem os2_crt4_251_253_255_256_bijection_and_hom :
    (m3Product * 256 = m4Product ∧ 2147483648 < m4Product) ∧
    (∀ x : Nat, x < m4Product → psi4_os2 (phi4_os2 x) = x) ∧
    (∀ r1 r2 r3 r4 : Nat, r1 < 251 → r2 < 253 → r3 < 255 → r4 < 256 →
      phi4_os2 (psi4_os2 (r1, r2, r3, r4)) = (r1, r2, r3, r4)) ∧
    (∀ a b : Nat,
      phi4_os2 (eucMod m4Product (a + b)) =
        (eucMod 251 (eucMod 251 a + eucMod 251 b),
         eucMod 253 (eucMod 253 a + eucMod 253 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b),
         eucMod 256 (eucMod 256 a + eucMod 256 b)) ∧
      phi4_os2 (eucMod m4Product (a * b)) =
        (eucMod 251 (eucMod 251 a * eucMod 251 b),
         eucMod 253 (eucMod 253 a * eucMod 253 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b),
         eucMod 256 (eucMod 256 a * eucMod 256 b))) := by
  have c123 := os2_crt3_251_253_255_bijection_and_hom
  have c4 := crt2_general_bijection_and_hom 16193265 256 15117931 17 239 1075334
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl
  have hmod_step : ∀ y : Nat,
      eucMod 251 (eucMod m4Product y) = eucMod 251 y ∧
      eucMod 253 (eucMod m4Product y) = eucMod 253 y ∧
      eucMod 255 (eucMod m4Product y) = eucMod 255 y ∧
      eucMod 256 (eucMod m4Product y) = eucMod 256 y := by
    intro y
    have hm4_eq : 16193265 * 256 = m4Product := rfl
    have hm3_y : eucMod 16193265 (eucMod m4Product y) = eucMod 16193265 y := by
      rw [← hm4_eq]
      exact eucMod_mod_mul_left 16193265 256 pos_16193265 pos_256 y
    have h63503_eq : 63503 * 255 = 16193265 := rfl
    have h63503 : eucMod 63503 (eucMod m4Product y) = eucMod 63503 y := by
      rw [← eucMod_mod_mul_left 63503 255 pos_63503 pos_255 (eucMod m4Product y),
          h63503_eq, hm3_y, ← h63503_eq,
          eucMod_mod_mul_left 63503 255 pos_63503 pos_255 y]
    have h251 : eucMod 251 (eucMod m4Product y) = eucMod 251 y := by
      rw [← eucMod_mod_mul_left 251 253 pos_251 pos_253 (eucMod m4Product y), h63503,
          eucMod_mod_mul_left 251 253 pos_251 pos_253 y]
    have h253 : eucMod 253 (eucMod m4Product y) = eucMod 253 y := by
      rw [← eucMod_mod_mul_right 251 253 pos_251 pos_253 (eucMod m4Product y), h63503,
          eucMod_mod_mul_right 251 253 pos_251 pos_253 y]
    have h255 : eucMod 255 (eucMod m4Product y) = eucMod 255 y := by
      rw [← eucMod_mod_mul_right 63503 255 pos_63503 pos_255 (eucMod m4Product y),
          h63503_eq, hm3_y, ← h63503_eq,
          eucMod_mod_mul_right 63503 255 pos_63503 pos_255 y]
    have h256 : eucMod 256 (eucMod m4Product y) = eucMod 256 y := by
      rw [← hm4_eq]
      exact eucMod_mod_mul_right 16193265 256 pos_16193265 pos_256 y
    exact ⟨h251, h253, h255, h256⟩
  have hleft : ∀ x : Nat, x < m4Product → psi4_os2 (phi4_os2 x) = x := by
    intro x hx
    unfold psi4_os2 phi4_os2
    have hphi3 : phi3_os2 (eucMod m3Product x) =
        (eucMod 251 x, eucMod 253 x, eucMod 255 x) := by
      unfold phi3_os2
      have h63503 : eucMod 63503 (eucMod m3Product x) = eucMod 63503 x :=
        eucMod_mod_mul_left 63503 255 pos_63503 pos_255 x
      have h1 : eucMod 251 (eucMod m3Product x) = eucMod 251 x := by
        rw [← eucMod_mod_mul_left 251 253 pos_251 pos_253 (eucMod m3Product x), h63503,
            eucMod_mod_mul_left 251 253 pos_251 pos_253 x]
      have h2 : eucMod 253 (eucMod m3Product x) = eucMod 253 x := by
        rw [← eucMod_mod_mul_right 251 253 pos_251 pos_253 (eucMod m3Product x), h63503,
            eucMod_mod_mul_right 251 253 pos_251 pos_253 x]
      have h3 : eucMod 255 (eucMod m3Product x) = eucMod 255 x :=
        eucMod_mod_mul_right 63503 255 pos_63503 pos_255 x
      rw [h1, h2, h3]
    have hrec : psi3_os2 (eucMod 251 x, eucMod 253 x, eucMod 255 x) =
        eucMod m3Product x := by
      rw [← hphi3]
      exact c123.2.1 (eucMod m3Product x) (eucMod_lt m3Product pos_16193265 x)
    rw [hrec]
    exact c4.1 x hx
  have hright : ∀ r1 r2 r3 r4 : Nat, r1 < 251 → r2 < 253 → r3 < 255 → r4 < 256 →
      phi4_os2 (psi4_os2 (r1, r2, r3, r4)) = (r1, r2, r3, r4) := by
    intro r1 r2 r3 r4 hr1 hr2 hr3 hr4
    unfold phi4_os2 psi4_os2
    let x123 := psi3_os2 (r1, r2, r3)
    have hx123_lt : x123 < m3Product :=
      eucMod_lt m3Product pos_16193265 _
    have h4 := c4.2.1 x123 r4 hx123_lt hr4
    have hx123_mod : eucMod m3Product (psi2 16193265 256 15117931 17 (x123, r4)) = x123 :=
      congrArg Prod.fst h4
    have hr4_mod : eucMod 256 (psi2 16193265 256 15117931 17 (x123, r4)) = r4 :=
      congrArg Prod.snd h4
    have h123_eq := c123.2.2.1 r1 r2 r3 hr1 hr2 hr3
    let y := psi2 16193265 256 15117931 17 (x123, r4)
    have hm3 : 63503 * 255 = m3Product := rfl
    have hx123_mod' : eucMod (63503 * 255) y = x123 := by rw [hm3]; exact hx123_mod
    have h63503_y : eucMod 63503 y = eucMod 63503 x123 := by
      rw [← eucMod_mod_mul_left 63503 255 pos_63503 pos_255 y, hx123_mod']
    have hr1_mod : eucMod 251 y = r1 := by
      rw [← eucMod_mod_mul_left 251 253 pos_251 pos_253 y, h63503_y,
          eucMod_mod_mul_left 251 253 pos_251 pos_253 x123]
      exact congrArg Prod.fst h123_eq
    have hr2_mod : eucMod 253 y = r2 := by
      rw [← eucMod_mod_mul_right 251 253 pos_251 pos_253 y, h63503_y,
          eucMod_mod_mul_right 251 253 pos_251 pos_253 x123]
      exact congrArg (fun p => p.2.1) h123_eq
    have hr3_mod : eucMod 255 y = r3 := by
      rw [← eucMod_mod_mul_right 63503 255 pos_63503 pos_255 y, hx123_mod']
      exact congrArg (fun p => p.2.2) h123_eq
    exact Prod.ext hr1_mod (Prod.ext hr2_mod (Prod.ext hr3_mod hr4_mod))
  have hhom : ∀ a b : Nat,
      phi4_os2 (eucMod m4Product (a + b)) =
        (eucMod 251 (eucMod 251 a + eucMod 251 b),
         eucMod 253 (eucMod 253 a + eucMod 253 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b),
         eucMod 256 (eucMod 256 a + eucMod 256 b)) ∧
      phi4_os2 (eucMod m4Product (a * b)) =
        (eucMod 251 (eucMod 251 a * eucMod 251 b),
         eucMod 253 (eucMod 253 a * eucMod 253 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b),
         eucMod 256 (eucMod 256 a * eucMod 256 b)) := by
    intro a b
    unfold phi4_os2
    have ha := hmod_step (a + b)
    have hm := hmod_step (a * b)
    rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    exact ⟨Prod.ext (eucMod_add 251 pos_251 a b)
             (Prod.ext (eucMod_add 253 pos_253 a b)
               (Prod.ext (eucMod_add 255 pos_255 a b) (eucMod_add 256 pos_256 a b))),
           Prod.ext (eucMod_mul 251 pos_251 a b)
             (Prod.ext (eucMod_mul 253 pos_253 a b)
               (Prod.ext (eucMod_mul 255 pos_255 a b) (eucMod_mul 256 pos_256 a b)))⟩
  exact ⟨⟨rfl, Nat.le_of_ble_eq_true rfl⟩, hleft, hright, hhom⟩

def phi3_alt (x : Nat) : Nat × Nat × Nat :=
  (eucMod 127 x, eucMod 128 x, eucMod 255 x)

def psi3_alt (r : Nat × Nat × Nat) : Nat :=
  let x12 := psi2 127 128 1 127 (r.1, r.2.1)
  psi2 16256 255 255 251 (x12, r.2.2)

/-- Theorem 17: Exact 3-modulus CRT over `{127, 128, 255}` (`M_alt = 4,145,280`)
bijection + ring homomorphism covering `64x64` signed `INT8` dot products (`[-1048576, 1048576]`). -/
theorem os2_alt_127_128_255_bijection_and_hom :
    (127 * 128 * 255 = altProduct ∧ 2097152 < altProduct) ∧
    (∀ x : Nat, x < altProduct → psi3_alt (phi3_alt x) = x) ∧
    (∀ r1 r2 r3 : Nat, r1 < 127 → r2 < 128 → r3 < 255 →
      phi3_alt (psi3_alt (r1, r2, r3)) = (r1, r2, r3)) ∧
    (∀ a b : Nat,
      phi3_alt (eucMod altProduct (a + b)) =
        (eucMod 127 (eucMod 127 a + eucMod 127 b),
         eucMod 128 (eucMod 128 a + eucMod 128 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b)) ∧
      phi3_alt (eucMod altProduct (a * b)) =
        (eucMod 127 (eucMod 127 a * eucMod 127 b),
         eucMod 128 (eucMod 128 a * eucMod 128 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b))) := by
  have c12 := crt2_general_bijection_and_hom 127 128 1 127 1 126
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl
  have c123 := crt2_general_bijection_and_hom 16256 255 255 251 4 16001
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl
  have hleft : ∀ x : Nat, x < altProduct → psi3_alt (phi3_alt x) = x := by
    intro x hx
    unfold psi3_alt phi3_alt
    have hphi12 : phi2 127 128 (eucMod 16256 x) = (eucMod 127 x, eucMod 128 x) := by
      unfold phi2
      rw [eucMod_mod_mul_left 127 128 pos_127 pos_128 x,
          eucMod_mod_mul_right 127 128 pos_127 pos_128 x]
    have hx_rec : psi2 127 128 1 127 (eucMod 127 x, eucMod 128 x) = eucMod 16256 x := by
      rw [← hphi12]
      exact c12.1 (eucMod 16256 x) (eucMod_lt 16256 pos_16256 x)
    rw [hx_rec]
    exact c123.1 x hx
  have hright : ∀ r1 r2 r3 : Nat, r1 < 127 → r2 < 128 → r3 < 255 →
      phi3_alt (psi3_alt (r1, r2, r3)) = (r1, r2, r3) := by
    intro r1 r2 r3 hr1 hr2 hr3
    unfold phi3_alt psi3_alt
    let x12 := psi2 127 128 1 127 (r1, r2)
    have hx12_lt : x12 < 16256 := eucMod_lt 16256 pos_16256 _
    have h123 := c123.2.1 x12 r3 hx12_lt hr3
    have hx12_mod : eucMod 16256 (psi2 16256 255 255 251 (x12, r3)) = x12 :=
      congrArg Prod.fst h123
    have hr3_mod : eucMod 255 (psi2 16256 255 255 251 (x12, r3)) = r3 :=
      congrArg Prod.snd h123
    have h12_eq := c12.2.1 r1 r2 hr1 hr2
    have hr1_mod : eucMod 127 (psi2 16256 255 255 251 (x12, r3)) = r1 := by
      rw [← eucMod_mod_mul_left 127 128 pos_127 pos_128 _, hx12_mod]
      exact congrArg Prod.fst h12_eq
    have hr2_mod : eucMod 128 (psi2 16256 255 255 251 (x12, r3)) = r2 := by
      rw [← eucMod_mod_mul_right 127 128 pos_127 pos_128 _, hx12_mod]
      exact congrArg Prod.snd h12_eq
    exact Prod.ext hr1_mod (Prod.ext hr2_mod hr3_mod)
  have hhom : ∀ a b : Nat,
      phi3_alt (eucMod altProduct (a + b)) =
        (eucMod 127 (eucMod 127 a + eucMod 127 b),
         eucMod 128 (eucMod 128 a + eucMod 128 b),
         eucMod 255 (eucMod 255 a + eucMod 255 b)) ∧
      phi3_alt (eucMod altProduct (a * b)) =
        (eucMod 127 (eucMod 127 a * eucMod 127 b),
         eucMod 128 (eucMod 128 a * eucMod 128 b),
         eucMod 255 (eucMod 255 a * eucMod 255 b)) := by
    intro a b
    unfold phi3_alt
    have hmod_step : ∀ y : Nat,
        eucMod 127 (eucMod altProduct y) = eucMod 127 y ∧
        eucMod 128 (eucMod altProduct y) = eucMod 128 y ∧
        eucMod 255 (eucMod altProduct y) = eucMod 255 y := by
      intro y
      have halt_eq : 16256 * 255 = altProduct := rfl
      have h16256 : eucMod 16256 (eucMod altProduct y) = eucMod 16256 y := by
        rw [← halt_eq]
        exact eucMod_mod_mul_left 16256 255 pos_16256 pos_255 y
      have h127 : eucMod 127 (eucMod altProduct y) = eucMod 127 y := by
        rw [← eucMod_mod_mul_left 127 128 pos_127 pos_128 (eucMod altProduct y), h16256,
            eucMod_mod_mul_left 127 128 pos_127 pos_128 y]
      have h128 : eucMod 128 (eucMod altProduct y) = eucMod 128 y := by
        rw [← eucMod_mod_mul_right 127 128 pos_127 pos_128 (eucMod altProduct y), h16256,
            eucMod_mod_mul_right 127 128 pos_127 pos_128 y]
      have h255 : eucMod 255 (eucMod altProduct y) = eucMod 255 y := by
        rw [← halt_eq]
        exact eucMod_mod_mul_right 16256 255 pos_16256 pos_255 y
      exact ⟨h127, h128, h255⟩
    have ha := hmod_step (a + b)
    have hm := hmod_step (a * b)
    rw [ha.1, ha.2.1, ha.2.2, hm.1, hm.2.1, hm.2.2]
    exact ⟨Prod.ext (eucMod_add 127 pos_127 a b) (Prod.ext (eucMod_add 128 pos_128 a b) (eucMod_add 255 pos_255 a b)),
           Prod.ext (eucMod_mul 127 pos_127 a b) (Prod.ext (eucMod_mul 128 pos_128 a b) (eucMod_mul 255 pos_255 a b))⟩
  exact ⟨⟨rfl, Nat.le_of_ble_eq_true rfl⟩, hleft, hright, hhom⟩

/-- Theorem 18: Exact `64x64` `INT8 x INT8` dot-product range containment:
`K <= 64 -> |sum_{i<K} a_i b_i| <= 1,048,576`, fitting cleanly inside both
`{251,253,255}` and `{127,128,255}` with zero `VPMADDUBSW` saturation drift. -/
theorem os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat (K : Nat)
    (a b : Nat → Int)
    (hK : K ≤ gemmDim)
    (ha : ∀ i : Nat, i < K → intAbs (a i) ≤ 128)
    (hb : ∀ i : Nat, i < K → intAbs (b i) ≤ 128) :
    (intAbs (sumN K (fun i => a i * b i)) ≤ (int8DotBound64 : Int)) ∧
    (0 ≤ sumN K (fun i => a i * b i) + 8096632 ∧ sumN K (fun i => a i * b i) + 8096632 < (m3Product : Int)) ∧
    (0 ≤ sumN K (fun i => a i * b i) + 2072640 ∧ sumN K (fun i => a i * b i) + 2072640 < (altProduct : Int)) ∧
    (((-128 : Int) * 255 + (-128 : Int) * 255) = -65280 ∧ (-65280 : Int) < -32768) := by
  have h1 : intAbs (sumN K (fun i => a i * b i)) ≤ sumN K (fun i => intAbs (a i * b i)) :=
    intAbs_sumN_le K (fun i => a i * b i)
  have h2 : sumN K (fun i => intAbs (a i * b i)) ≤ sumN K (fun _ => (16384 : Int)) := by
    apply sumN_le_sumN
    intro i hi
    rw [intAbs_mul]
    have h128 : (0 : Int) ≤ 128 := int_le_of_sub_ofNat (k := 128) (int_sub_zero _)
    have hm1 : intAbs (a i) * intAbs (b i) ≤ 128 * intAbs (b i) :=
      int_mul_le_mul_of_nonneg_right (intAbs_nonneg (b i)) (ha i hi)
    have hm2 : 128 * intAbs (b i) ≤ 128 * 128 :=
      int_mul_le_mul_of_nonneg_left h128 (hb i hi)
    exact int_le_trans hm1 hm2
  have h3 : sumN K (fun _ => (16384 : Int)) = Int.ofNat K * 16384 := sumN_const K 16384
  have h4 : Int.ofNat K * 16384 ≤ (int8DotBound64 : Int) := by
    have hK_i : Int.ofNat K ≤ (gemmDim : Int) := int_ofNat_le_ofNat hK
    exact int_mul_le_mul_of_nonneg_right (int_le_of_sub_ofNat (k := 16384) (int_sub_zero _)) hK_i
  have hdot : intAbs (sumN K (fun i => a i * b i)) ≤ (int8DotBound64 : Int) :=
    int_le_trans h1 (int_le_trans h2 (by rw [h3]; exact h4))
  have hbounds := bounds_of_intAbs_le hdot
  have hm3 : 0 ≤ sumN K (fun i => a i * b i) + 8096632 ∧ sumN K (fun i => a i * b i) + 8096632 < (m3Product : Int) := by
    have hlo : (0 : Int) ≤ sumN K (fun i => a i * b i) + 8096632 :=
      int_le_trans (int_le_of_sub_ofNat (k := 7048056) (by rfl))
        (int_add_le_add hbounds.1 (int_le_refl 8096632))
    have hhi : sumN K (fun i => a i * b i) + 8096632 < (m3Product : Int) :=
      int_lt_of_le_of_lt (int_add_le_add hbounds.2 (int_le_refl 8096632))
        (int_ofNat_lt_ofNat (Nat.le_of_ble_eq_true rfl))
    exact ⟨hlo, hhi⟩
  have halt : 0 ≤ sumN K (fun i => a i * b i) + 2072640 ∧ sumN K (fun i => a i * b i) + 2072640 < (altProduct : Int) := by
    have hlo : (0 : Int) ≤ sumN K (fun i => a i * b i) + 2072640 :=
      int_le_trans (int_le_of_sub_ofNat (k := 1024064) (by rfl))
        (int_add_le_add hbounds.1 (int_le_refl 2072640))
    have hhi : sumN K (fun i => a i * b i) + 2072640 < (altProduct : Int) :=
      int_lt_of_le_of_lt (int_add_le_add hbounds.2 (int_le_refl 2072640))
        (int_ofNat_lt_ofNat (Nat.le_of_ble_eq_true rfl))
    exact ⟨hlo, hhi⟩
  exact ⟨hdot, hm3, halt, by decide⟩

-- Helper for RRNS fault detection
private theorem rrns_diff_mod256_ne_zero (Msub maxMod inv qbez : Nat)
    (hbez : inv * Msub = qbez * 256 + 1) (hmax : maxMod ≤ 255)
    (y y' q q' rem : Nat)
    (hy : y = Msub * q + rem) (hy' : y' = Msub * q' + rem)
    (hq : q < maxMod) (hq' : q' < maxMod) (hne : q ≠ q') :
    eucMod 256 y' ≠ eucMod 256 y := by
  intro heq
  have hd_i := eucMod_eq_iff_int_div 256 pos_256 y' y heq
  rcases hd_i with ⟨k, hk⟩
  have hinv_bez : Int.ofNat inv * Int.ofNat Msub - Int.ofNat qbez * 256 = 1 := by
    have h := congrArg Int.ofNat hbez
    change Int.ofNat inv * Int.ofNat Msub = Int.ofNat qbez * 256 + 1 at h
    rw [h, int_add_comm (Int.ofNat qbez * 256) 1, int_add_sub_cancel]
  have hdiff_y : (y' : Int) - (y : Int) = Int.ofNat Msub * ((q' : Int) - (q : Int)) := by
    have hy_i : (y : Int) = Int.ofNat Msub * (q : Int) + (rem : Int) := congrArg Int.ofNat hy
    have hy'_i : (y' : Int) = Int.ofNat Msub * (q' : Int) + (rem : Int) := congrArg Int.ofNat hy'
    rw [hy'_i, hy_i, int_add_sub_add, int_sub_self, int_add_zero, ← int_mul_sub]
  have hdiv_dq : ((q' : Int) - (q : Int)) = 256 * (Int.ofNat inv * k - Int.ofNat qbez * ((q' : Int) - (q : Int))) := by
    have hsc : ((q' : Int) - (q : Int)) * 1 =
        ((q' : Int) - (q : Int)) * (Int.ofNat inv * Int.ofNat Msub - Int.ofNat qbez * 256) := by
      rw [hinv_bez]
    rw [int_mul_one, int_mul_sub] at hsc
    have t1 : ((q' : Int) - (q : Int)) * (Int.ofNat inv * Int.ofNat Msub) =
        256 * (Int.ofNat inv * k) := by
      rw [← int_mul_assoc ((q' : Int) - (q : Int)) (Int.ofNat inv) (Int.ofNat Msub),
          int_mul_comm ((q' : Int) - (q : Int)) (Int.ofNat inv),
          int_mul_assoc (Int.ofNat inv) ((q' : Int) - (q : Int)) (Int.ofNat Msub),
          int_mul_comm ((q' : Int) - (q : Int)) (Int.ofNat Msub), ← hdiff_y]
      rw [hk]
      change Int.ofNat inv * (256 * k) = 256 * (Int.ofNat inv * k)
      rw [int_mul_left_comm (Int.ofNat inv) 256 k]
    have t2 : ((q' : Int) - (q : Int)) * (Int.ofNat qbez * 256) =
        256 * (Int.ofNat qbez * ((q' : Int) - (q : Int))) := by
      rw [int_mul_comm ((q' : Int) - (q : Int)) (Int.ofNat qbez * 256),
          int_mul_assoc (Int.ofNat qbez) 256 ((q' : Int) - (q : Int)),
          int_mul_left_comm (Int.ofNat qbez) 256 ((q' : Int) - (q : Int))]
    rw [t1, t2, ← int_mul_sub] at hsc
    exact hsc
  have hq_le255 : (q : Int) ≤ 255 :=
    int_ofNat_le_ofNat (Nat.le_trans (Nat.le_of_lt hq) hmax)
  have hq'_le255 : (q' : Int) ≤ 255 :=
    int_ofNat_le_ofNat (Nat.le_trans (Nat.le_of_lt hq') hmax)
  have hq_nn : (0 : Int) ≤ (q : Int) := int_le_of_sub_ofNat (k := q) (int_sub_zero _)
  have hq'_nn : (0 : Int) ≤ (q' : Int) := int_le_of_sub_ofNat (k := q') (int_sub_zero _)
  have habs_le : intAbs ((q' : Int) - (q : Int)) ≤ 255 := by
    apply intAbs_le_of_bounds
    · have h1 : (-255 : Int) ≤ -(q : Int) := int_neg_le_neg hq_le255
      have h2 := int_add_le_add hq'_nn h1
      rw [int_zero_add, ← int_sub_eq_add_neg] at h2
      exact h2
    · have hnegq : -(q : Int) ≤ 0 := by rw [← int_neg_zero]; exact int_neg_le_neg hq_nn
      have h2 := int_add_le_add hq'_le255 hnegq
      rw [int_add_zero, ← int_sub_eq_add_neg] at h2
      exact h2
  have habs_lt : intAbs ((q' : Int) - (q : Int)) < 256 :=
    int_lt_of_le_of_lt habs_le (int_le_of_sub_ofNat (k := 0) rfl)
  let m := Int.ofNat inv * k - Int.ofNat qbez * ((q' : Int) - (q : Int))
  have habs_div : intAbs ((q' : Int) - (q : Int)) = 256 * intAbs m := by
    rw [hdiv_dq, intAbs_mul]
    rfl
  have hm0 : intAbs m = 0 := by
    rcases int_le_total 1 (intAbs m) with hge1 | hlt1
    · have hge256 : (256 : Int) ≤ 256 * intAbs m := by
        have t := int_mul_le_mul_of_nonneg_left (int_le_of_sub_ofNat (k := 256) (int_sub_zero _)) hge1
        rw [int_mul_one] at t
        exact t
      rw [← habs_div] at hge256
      have hbad := int_lt_of_le_of_lt hge256 habs_lt
      rcases int_le_elim hbad with ⟨d, hd⟩
      rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, int_add_right_neg, int_zero_add] at hd
      cases hd
    · have hm_lt1 : intAbs m < 1 := by
        rcases int_eq_or_lt_of_le hlt1 with heq1 | hlt_1
        · rw [heq1, int_mul_one] at habs_div
          rw [habs_div] at habs_lt
          rcases int_le_elim habs_lt with ⟨d, hd⟩
          cases hd
        · exact hlt_1
      have hm_le0 : intAbs m ≤ 0 := by
        have t := int_add_le_add hm_lt1 (int_le_refl (-1))
        change (intAbs m + 1) + -1 ≤ 1 + -1 at t
        rw [int_add_assoc, int_add_right_neg, int_add_zero] at t
        exact t
      exact int_le_antisymm hm_le0 (intAbs_nonneg m)
  have hm_val0 : m = 0 := by
    cases hmv : m with
    | ofNat w =>
      rw [hmv] at hm0
      exact hm0
    | negSucc w =>
      rw [hmv] at hm0
      cases hm0
  have hdq0 : (q' : Int) - (q : Int) = 0 := by
    change (q' : Int) - (q : Int) = 256 * m at hdiv_dq
    rw [hm_val0, int_mul_zero] at hdiv_dq
    exact hdiv_dq
  exact hne (Int.ofNat.inj (int_sub_eq_zero_iff (q : Int) (q' : Int) hdq0))

def rrnsSignedParity256 (u : Nat) : Nat :=
  match Nat.decLe u 8096632 with
  | isTrue _ => eucMod 256 u
  | isFalse _ => eucMod 256 (u + 15)

def phi4_os2_signed_nat (u : Nat) : Nat × Nat × Nat × Nat :=
  (eucMod 251 u, eucMod 253 u, eucMod 255 u, rrnsSignedParity256 u)

private def signedToOff (w : Nat) : Nat :=
  match Nat.decLe w 8096632 with
  | isTrue _ => w + 8096632
  | isFalse _ => w - 8096633

private theorem lt_120_256 : 120 < 256 := by decide
private theorem lt_sum_half_m3 : 8096632 + 8096632 < m3Product := by decide
private theorem lt_half_m3 : 8096632 < m3Product := by decide

private theorem nat_lt_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b < a := by
  rcases Nat.le_total a b with hle | hge
  · exact False.elim (h hle)
  · cases Nat.decEq b a with
    | isTrue heq => rw [heq] at h; exact False.elim (h (Nat.le_refl a))
    | isFalse hne =>
      cases hge with
      | refl => exact False.elim (hne rfl)
      | step hlt => exact Nat.succ_le_succ hlt

private theorem eucMod_add_right_cancel (m : Nat) (hm : 0 < m) (a b c : Nat)
    (ha : a < m) (hb : b < m) (heq : eucMod m (a + c) = eucMod m (b + c)) : a = b := by
  have hc : eucMod m c < m := eucMod_lt m hm c
  rcases nat_exists_add_of_le (Nat.le_of_lt hc) with ⟨d, hd⟩
  have heq' : eucMod m (eucMod m (a + c) + d) = eucMod m (eucMod m (b + c) + d) := by
    rw [heq]
  have hred : ∀ x : Nat, x < m → eucMod m (eucMod m (x + c) + d) = x := by
    intro x hx
    have h1 : eucMod m (eucMod m (x + c) + d) = eucMod m ((x + c) + d) := by
      rw [eucMod_add m hm (eucMod m (x + c)) d,
          eucMod_of_lt m hm (eucMod_lt m hm (x + c)),
          ← eucMod_add m hm (x + c) d]
    have hc_d : eucMod m (c + d) = eucMod m (eucMod m c + d) := by
      rw [eucMod_add m hm c d,
          eucMod_add m hm (eucMod m c) d,
          eucMod_of_lt m hm (eucMod_lt m hm c)]
    have h2 : eucMod m ((x + c) + d) = eucMod m (x + (eucMod m c + d)) := by
      rw [Nat.add_assoc x c d, eucMod_add m hm x (c + d), hc_d, ← eucMod_add m hm x (eucMod m c + d)]
    rw [h1, h2, ← hd, Nat.add_comm x m]
    have hmul1 : m + x = m * 1 + x := by rw [Nat.mul_one]
    rw [hmul1, eucMod_mul_add m hm 1 x, eucMod_of_lt m hm hx]
  rw [hred a ha, hred b hb] at heq'
  exact heq'

private theorem signedToOff_lt {w : Nat} (hw : w < m3Product) : signedToOff w < m3Product := by
  unfold signedToOff
  cases h : Nat.decLe w 8096632 with
  | isTrue hle =>
    change w + 8096632 < m3Product
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 8096632) lt_sum_half_m3
  | isFalse hnot =>
    change w - 8096633 < m3Product
    have hgt : 8096633 ≤ w := nat_lt_of_not_le hnot
    rcases nat_exists_add_of_le hgt with ⟨k, hk⟩
    rw [hk, nat_add_sub_cancel_left]
    rw [hk] at hw
    have hw' : 8096633 + k < 8096633 + 8096632 := hw
    have hk_lt : k < 8096632 := Nat.lt_of_add_lt_add_left hw'
    exact Nat.lt_trans hk_lt lt_half_m3

private theorem phi4_os2_signedToOff (w : Nat) :
    eucMod 251 (signedToOff w) = eucMod 251 (w + 8096632) ∧
    eucMod 253 (signedToOff w) = eucMod 253 (w + 8096632) ∧
    eucMod 255 (signedToOff w) = eucMod 255 (w + 8096632) ∧
    eucMod 256 (signedToOff w) = eucMod 256 (rrnsSignedParity256 w + 120) := by
  unfold signedToOff rrnsSignedParity256
  cases h : Nat.decLe w 8096632 with
  | isTrue _ =>
    change eucMod 251 (w + 8096632) = eucMod 251 (w + 8096632) ∧
           eucMod 253 (w + 8096632) = eucMod 253 (w + 8096632) ∧
           eucMod 255 (w + 8096632) = eucMod 255 (w + 8096632) ∧
           eucMod 256 (w + 8096632) = eucMod 256 (eucMod 256 w + 120)
    have h256 : eucMod 256 (w + 8096632) = eucMod 256 (eucMod 256 w + 120) := by
      have hconst : (8096632 : Nat) = 256 * 31627 + 120 := rfl
      have h809 : w + 8096632 = 256 * 31627 + (w + 120) := by
        rw [hconst, ← Nat.add_assoc, Nat.add_comm w (256 * 31627), Nat.add_assoc]
      rw [h809, eucMod_mul_add 256 pos_256 31627 (w + 120),
          eucMod_add 256 pos_256 w 120,
          eucMod_of_lt 256 pos_256 lt_120_256]
    exact ⟨rfl, rfl, rfl, h256⟩
  | isFalse hnot =>
    change eucMod 251 (w - 8096633) = eucMod 251 (w + 8096632) ∧
           eucMod 253 (w - 8096633) = eucMod 253 (w + 8096632) ∧
           eucMod 255 (w - 8096633) = eucMod 255 (w + 8096632) ∧
           eucMod 256 (w - 8096633) = eucMod 256 (eucMod 256 (w + 15) + 120)
    have hgt : 8096633 ≤ w := nat_lt_of_not_le hnot
    rcases nat_exists_add_of_le hgt with ⟨k, hk⟩
    have hsub : w - 8096633 = k := by rw [hk, nat_add_sub_cancel_left]
    have hplus : w + 8096632 = 16193265 + k := by
      rw [hk, Nat.add_assoc, Nat.add_comm k 8096632, ← Nat.add_assoc]
    have h251 : eucMod 251 (w - 8096633) = eucMod 251 (w + 8096632) := by
      rw [hsub, hplus]
      have hm : (16193265 : Nat) = 251 * 64515 := rfl
      rw [hm, eucMod_mul_add 251 pos_251 64515 k]
    have h253 : eucMod 253 (w - 8096633) = eucMod 253 (w + 8096632) := by
      rw [hsub, hplus]
      have hm : (16193265 : Nat) = 253 * 64005 := rfl
      rw [hm, eucMod_mul_add 253 pos_253 64005 k]
    have h255 : eucMod 255 (w - 8096633) = eucMod 255 (w + 8096632) := by
      rw [hsub, hplus]
      have hm : (16193265 : Nat) = 255 * 63503 := rfl
      rw [hm, eucMod_mul_add 255 pos_255 63503 k]
    have h256 : eucMod 256 (w - 8096633) = eucMod 256 (eucMod 256 (w + 15) + 120) := by
      rw [hsub]
      have hk_eq : 256 * 31628 + k = (w + 15) + 120 := by
        rw [hk, Nat.add_assoc 8096633 k 15, Nat.add_comm k 15, ← Nat.add_assoc 8096633 15 k,
            Nat.add_assoc (8096633 + 15) k 120, Nat.add_comm k 120, ← Nat.add_assoc (8096633 + 15) 120 k]
      rw [← eucMod_mul_add 256 pos_256 31628 k, hk_eq,
          eucMod_add 256 pos_256 (w + 15) 120,
          eucMod_of_lt 256 pos_256 lt_120_256]
    exact ⟨h251, h253, h255, h256⟩

private theorem os2_rrns_unsigned_fault_detection (y r1' r2' r3' r4' : Nat)
    (hy : y < m3Product)
    (hr1 : r1' < 251) (hr2 : r2' < 253) (hr3 : r3' < 255) (_hr4 : r4' < 256)
    (h_at_most_one :
      (r2' = eucMod 253 y ∧ r3' = eucMod 255 y ∧ r4' = eucMod 256 y) ∨
      (r1' = eucMod 251 y ∧ r3' = eucMod 255 y ∧ r4' = eucMod 256 y) ∨
      (r1' = eucMod 251 y ∧ r2' = eucMod 253 y ∧ r4' = eucMod 256 y) ∨
      (r1' = eucMod 251 y ∧ r2' = eucMod 253 y ∧ r3' = eucMod 255 y)) :
    (eucMod 256 (psi3_os2 (r1', r2', r3')) = r4') ↔
      ((r1', r2', r3', r4') = phi4_os2 y) := by
  have c3 := os2_crt3_251_253_255_bijection_and_hom
  refine Iff.intro ?fwd ?bwd
  · intro hcheck
    let y' := psi3_os2 (r1', r2', r3')
    have hy'_lt : y' < m3Product := eucMod_lt m3Product pos_16193265 _
    have hphi3_y' : phi3_os2 y' = (r1', r2', r3') := c3.2.2.1 r1' r2' r3' hr1 hr2 hr3
    have hq_bound : ∀ Msub maxMod x : Nat, Msub * maxMod = m3Product → x < m3Product →
        eucMod Msub x < Msub → x = Msub * eucDiv Msub x + eucMod Msub x → eucDiv Msub x < maxMod := by
      intro Msub maxMod x hprod hx _ hdx
      cases hdec : Nat.decLt (eucDiv Msub x) maxMod with
      | isTrue hlt => exact hlt
      | isFalse hnot =>
        have hge : maxMod ≤ eucDiv Msub x := Nat.le_of_not_lt hnot
        have hm_le : Msub * maxMod ≤ Msub * eucDiv Msub x + eucMod Msub x := by
          rcases nat_exists_add_of_le hge with ⟨d, hd⟩
          rw [hd, Nat.mul_add, Nat.add_assoc]
          exact Nat.le_add_right _ _
        rw [hprod, ← hdx] at hm_le
        exact False.elim (Nat.lt_irrefl m3Product (Nat.lt_of_le_of_lt hm_le hx))
    rcases h_at_most_one with ⟨e2, e3, e4⟩ | ⟨e1, e3, e4⟩ | ⟨e1, e2, e4⟩ | ⟨e1, e2, e3⟩
    · -- Channel 1 (`251`) possibly corrupted; Msub = 253 * 255 = 64515
      cases Nat.decEq r1' (eucMod 251 y) with
      | isTrue e1 => rw [e1, e2, e3, e4]; rfl
      | isFalse hne1 =>
        have hy'2 : eucMod 253 y' = eucMod 253 y := by
          rw [← e2]; exact congrArg (fun p => p.2.1) hphi3_y'
        have hy'3 : eucMod 255 y' = eucMod 255 y := by
          rw [← e3]; exact congrArg (fun p => p.2.2) hphi3_y'
        have pos_64515 : 0 < 64515 := Nat.succ_pos 64514
        have hrem_eq : eucMod 64515 y' = eucMod 64515 y :=
          crt2_uniqueness 253 255 pos_253 pos_255 127 128 rfl y' y hy'2 hy'3
        have hdy := eucDivMod_eq 64515 pos_64515 y
        have hdy'0 := eucDivMod_eq 64515 pos_64515 y'
        have hdy' := hdy'0
        rw [hrem_eq] at hdy'
        have hq_lt : eucDiv 64515 y < 251 :=
          hq_bound 64515 251 y rfl hy (eucMod_lt 64515 pos_64515 y) hdy
        have hq'_lt : eucDiv 64515 y' < 251 :=
          hq_bound 64515 251 y' rfl hy'_lt (eucMod_lt 64515 pos_64515 y') hdy'0
        have hq_ne : eucDiv 64515 y ≠ eucDiv 64515 y' := by
          intro hqeq
          have hyy' : y = y' := by rw [hdy, hdy', hqeq]
          have h1eq : eucMod 251 y' = r1' := congrArg Prod.fst hphi3_y'
          rw [← hyy'] at h1eq
          exact hne1 h1eq.symm
        have hbad : eucMod 256 y' ≠ eucMod 256 y :=
          rrns_diff_mod256_ne_zero 64515 251 171 43094 rfl (Nat.le_of_ble_eq_true rfl)
            y y' (eucDiv 64515 y) (eucDiv 64515 y') (eucMod 64515 y)
            hdy hdy' hq_lt hq'_lt hq_ne
        rw [← e4] at hbad
        exact False.elim (hbad hcheck)
    · -- Channel 2 (`253`) possibly corrupted; Msub = 251 * 255 = 64005
      cases Nat.decEq r2' (eucMod 253 y) with
      | isTrue e2 => rw [e1, e2, e3, e4]; rfl
      | isFalse hne2 =>
        have hy'1 : eucMod 251 y' = eucMod 251 y := by
          rw [← e1]; exact congrArg Prod.fst hphi3_y'
        have hy'3 : eucMod 255 y' = eucMod 255 y := by
          rw [← e3]; exact congrArg (fun p => p.2.2) hphi3_y'
        have pos_64005 : 0 < 64005 := Nat.succ_pos 64004
        have hrem_eq : eucMod 64005 y' = eucMod 64005 y :=
          crt2_uniqueness 251 255 pos_251 pos_255 63 64 rfl y' y hy'1 hy'3
        have hdy := eucDivMod_eq 64005 pos_64005 y
        have hdy'0 := eucDivMod_eq 64005 pos_64005 y'
        have hdy' := hdy'0
        rw [hrem_eq] at hdy'
        have hq_lt : eucDiv 64005 y < 253 :=
          hq_bound 64005 253 y rfl hy (eucMod_lt 64005 pos_64005 y) hdy
        have hq'_lt : eucDiv 64005 y' < 253 :=
          hq_bound 64005 253 y' rfl hy'_lt (eucMod_lt 64005 pos_64005 y') hdy'0
        have hq_ne : eucDiv 64005 y ≠ eucDiv 64005 y' := by
          intro hqeq
          have hyy' : y = y' := by rw [hdy, hdy', hqeq]
          have h2eq : eucMod 253 y' = r2' := congrArg (fun p => p.2.1) hphi3_y'
          rw [← hyy'] at h2eq
          exact hne2 h2eq.symm
        have hbad : eucMod 256 y' ≠ eucMod 256 y :=
          rrns_diff_mod256_ne_zero 64005 253 205 51254 rfl (Nat.le_of_ble_eq_true rfl)
            y y' (eucDiv 64005 y) (eucDiv 64005 y') (eucMod 64005 y)
            hdy hdy' hq_lt hq'_lt hq_ne
        rw [← e4] at hbad
        exact False.elim (hbad hcheck)
    · -- Channel 3 (`255`) possibly corrupted; Msub = 251 * 253 = 63503
      cases Nat.decEq r3' (eucMod 255 y) with
      | isTrue e3 => rw [e1, e2, e3, e4]; rfl
      | isFalse hne3 =>
        have hy'1 : eucMod 251 y' = eucMod 251 y := by
          rw [← e1]; exact congrArg Prod.fst hphi3_y'
        have hy'2 : eucMod 253 y' = eucMod 253 y := by
          rw [← e2]; exact congrArg (fun p => p.2.1) hphi3_y'
        have hrem_eq : eucMod 63503 y' = eucMod 63503 y :=
          crt2_uniqueness 251 253 pos_251 pos_253 126 127 rfl y' y hy'1 hy'2
        have hdy := eucDivMod_eq 63503 pos_63503 y
        have hdy'0 := eucDivMod_eq 63503 pos_63503 y'
        have hdy' := hdy'0
        rw [hrem_eq] at hdy'
        have hq_lt : eucDiv 63503 y < 255 :=
          hq_bound 63503 255 y rfl hy (eucMod_lt 63503 pos_63503 y) hdy
        have hq'_lt : eucDiv 63503 y' < 255 :=
          hq_bound 63503 255 y' rfl hy'_lt (eucMod_lt 63503 pos_63503 y') hdy'0
        have hq_ne : eucDiv 63503 y ≠ eucDiv 63503 y' := by
          intro hqeq
          have hyy' : y = y' := by rw [hdy, hdy', hqeq]
          have h3eq : eucMod 255 y' = r3' := congrArg (fun p => p.2.2) hphi3_y'
          rw [← hyy'] at h3eq
          exact hne3 h3eq.symm
        have hbad : eucMod 256 y' ≠ eucMod 256 y :=
          rrns_diff_mod256_ne_zero 63503 255 239 59286 rfl (Nat.le_of_ble_eq_true rfl)
            y y' (eucDiv 63503 y) (eucDiv 63503 y') (eucMod 63503 y)
            hdy hdy' hq_lt hq'_lt hq_ne
        rw [← e4] at hbad
        exact False.elim (hbad hcheck)
    · -- Channel 4 (`256`) possibly corrupted; channels 1..3 intact -> psi3 recovers `y`
      have hy_rec : psi3_os2 (r1', r2', r3') = y := by
        rw [e1, e2, e3]
        exact c3.2.1 y hy
      rw [hy_rec] at hcheck
      rw [e1, e2, e3, ← hcheck]
      rfl
  · intro hclean
    have h1 := congrArg Prod.fst hclean
    have h2 := congrArg (fun p => p.2.1) hclean
    have h3 := congrArg (fun p => p.2.2.1) hclean
    have h4 := congrArg (fun p => p.2.2.2) hclean
    change r1' = eucMod 251 y at h1
    change r2' = eucMod 253 y at h2
    change r3' = eucMod 255 y at h3
    change r4' = eucMod 256 y at h4
    rw [h1, h2, h3, h4]
    have hy_rec : psi3_os2 (eucMod 251 y, eucMod 253 y, eucMod 255 y) = y := c3.2.1 y hy
    rw [hy_rec]

private theorem os2_rrns_signed_core (u r1' r2' r3' r4' y w r1s r2s r3s r4s : Nat)
    (_hu : u < m3Product)
    (hr1 : r1' < 251) (hr2 : r2' < 253) (hr3 : r3' < 255) (hr4 : r4' < 256)
    (hy_lt : y < m3Product)
    (hw_lt : w < m3Product)
    (hr1s_def : r1s = eucMod 251 (r1' + 8096632))
    (hr2s_def : r2s = eucMod 253 (r2' + 8096632))
    (hr3s_def : r3s = eucMod 255 (r3' + 8096632))
    (hr4s_def : r4s = eucMod 256 (r4' + 120))
    (hy1 : eucMod 251 y = eucMod 251 (u + 8096632))
    (hy2 : eucMod 253 y = eucMod 253 (u + 8096632))
    (hy3 : eucMod 255 y = eucMod 255 (u + 8096632))
    (hy4 : eucMod 256 y = eucMod 256 (rrnsSignedParity256 u + 120))
    (hw1 : eucMod 251 w = r1')
    (hw2 : eucMod 253 w = r2')
    (hw3 : eucMod 255 w = r3')
    (hwy1 : eucMod 251 (signedToOff w) = eucMod 251 (w + 8096632))
    (hwy2 : eucMod 253 (signedToOff w) = eucMod 253 (w + 8096632))
    (hwy3 : eucMod 255 (signedToOff w) = eucMod 255 (w + 8096632))
    (hw4 : eucMod 256 (signedToOff w) = eucMod 256 (rrnsSignedParity256 w + 120))
    (h_at_most_one :
      (r2' = eucMod 253 u ∧ r3' = eucMod 255 u ∧ r4' = rrnsSignedParity256 u) ∨
      (r1' = eucMod 251 u ∧ r3' = eucMod 255 u ∧ r4' = rrnsSignedParity256 u) ∨
      (r1' = eucMod 251 u ∧ r2' = eucMod 253 u ∧ r4' = rrnsSignedParity256 u) ∨
      (r1' = eucMod 251 u ∧ r2' = eucMod 253 u ∧ r3' = eucMod 255 u)) :
    (rrnsSignedParity256 w = r4') ↔
      ((r1', r2', r3', r4') = phi4_os2_signed_nat u) := by
  have c3 := os2_crt3_251_253_255_bijection_and_hom
  have hr1s : r1s < 251 := by rw [hr1s_def]; exact eucMod_lt 251 pos_251 _
  have hr2s : r2s < 253 := by rw [hr2s_def]; exact eucMod_lt 253 pos_253 _
  have hr3s : r3s < 255 := by rw [hr3s_def]; exact eucMod_lt 255 pos_255 _
  have hr4s : r4s < 256 := by rw [hr4s_def]; exact eucMod_lt 256 pos_256 _
  have hm_lift : ∀ m c : Nat, 0 < m → ∀ x z : Nat, x = eucMod m z →
      eucMod m (x + c) = eucMod m (z + c) := by
    intro m c hm x z hxz
    rw [hxz, eucMod_add m hm (eucMod m z) c, eucMod_of_lt m hm (eucMod_lt m hm z), ← eucMod_add m hm z c]
  have hs_one :
      (r2s = eucMod 253 y ∧ r3s = eucMod 255 y ∧ r4s = eucMod 256 y) ∨
      (r1s = eucMod 251 y ∧ r3s = eucMod 255 y ∧ r4s = eucMod 256 y) ∨
      (r1s = eucMod 251 y ∧ r2s = eucMod 253 y ∧ r4s = eucMod 256 y) ∨
      (r1s = eucMod 251 y ∧ r2s = eucMod 253 y ∧ r3s = eucMod 255 y) := by
    rcases h_at_most_one with ⟨e2, e3, e4⟩ | ⟨e1, e3, e4⟩ | ⟨e1, e2, e4⟩ | ⟨e1, e2, e3⟩
    · exact Or.inl ⟨hr2s_def.trans ((hm_lift 253 8096632 pos_253 r2' u e2).trans hy2.symm),
                    hr3s_def.trans ((hm_lift 255 8096632 pos_255 r3' u e3).trans hy3.symm),
                    by rw [hr4s_def, e4, hy4]⟩
    · exact Or.inr (Or.inl ⟨hr1s_def.trans ((hm_lift 251 8096632 pos_251 r1' u e1).trans hy1.symm),
                            hr3s_def.trans ((hm_lift 255 8096632 pos_255 r3' u e3).trans hy3.symm),
                            by rw [hr4s_def, e4, hy4]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr1s_def.trans ((hm_lift 251 8096632 pos_251 r1' u e1).trans hy1.symm),
                                    hr2s_def.trans ((hm_lift 253 8096632 pos_253 r2' u e2).trans hy2.symm),
                                    by rw [hr4s_def, e4, hy4]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr1s_def.trans ((hm_lift 251 8096632 pos_251 r1' u e1).trans hy1.symm),
                                    hr2s_def.trans ((hm_lift 253 8096632 pos_253 r2' u e2).trans hy2.symm),
                                    hr3s_def.trans ((hm_lift 255 8096632 pos_255 r3' u e3).trans hy3.symm)⟩))
  have huns := os2_rrns_unsigned_fault_detection y r1s r2s r3s r4s hy_lt hr1s hr2s hr3s hr4s hs_one
  have hpsi_eq : psi3_os2 (r1s, r2s, r3s) = signedToOff w := by
    have hphi3_off : phi3_os2 (signedToOff w) = (r1s, r2s, r3s) := by
      unfold phi3_os2
      have h1 : eucMod 251 (signedToOff w) = r1s := by
        rw [hwy1, hr1s_def]
        exact (hm_lift 251 8096632 pos_251 r1' w hw1.symm).symm
      have h2 : eucMod 253 (signedToOff w) = r2s := by
        rw [hwy2, hr2s_def]
        exact (hm_lift 253 8096632 pos_253 r2' w hw2.symm).symm
      have h3 : eucMod 255 (signedToOff w) = r3s := by
        rw [hwy3, hr3s_def]
        exact (hm_lift 255 8096632 pos_255 r3' w hw3.symm).symm
      exact Prod.ext h1 (Prod.ext h2 h3)
    rw [← hphi3_off]
    exact c3.2.1 (signedToOff w) (signedToOff_lt hw_lt)
  have hrrns_lt : rrnsSignedParity256 w < 256 := by
    unfold rrnsSignedParity256
    cases Nat.decLe w 8096632 with
    | isTrue _ => exact eucMod_lt 256 pos_256 w
    | isFalse _ => exact eucMod_lt 256 pos_256 (w + 15)
  have hu4_lt : rrnsSignedParity256 u < 256 := by
    unfold rrnsSignedParity256
    cases Nat.decLe u 8096632 with
    | isTrue _ => exact eucMod_lt 256 pos_256 u
    | isFalse _ => exact eucMod_lt 256 pos_256 (u + 15)
  refine Iff.intro ?sfwd ?sbwd
  · intro hs_chk
    have huns_chk : eucMod 256 (psi3_os2 (r1s, r2s, r3s)) = r4s := by
      rw [hpsi_eq, hw4, hs_chk, hr4s_def]
    have huns_clean := huns.mp huns_chk
    have h1 : r1' = eucMod 251 u := by
      have heq := congrArg Prod.fst huns_clean
      change r1s = eucMod 251 y at heq
      exact eucMod_add_right_cancel 251 pos_251 r1' (eucMod 251 u) 8096632 hr1 (eucMod_lt 251 pos_251 u)
        (by
          have h0 : eucMod 251 (r1' + 8096632) = eucMod 251 (u + 8096632) := by
            rw [← hr1s_def, heq, hy1]
          rw [h0]
          exact (hm_lift 251 8096632 pos_251 (eucMod 251 u) u rfl).symm)
    have h2 : r2' = eucMod 253 u := by
      have heq := congrArg (fun p => p.2.1) huns_clean
      change r2s = eucMod 253 y at heq
      exact eucMod_add_right_cancel 253 pos_253 r2' (eucMod 253 u) 8096632 hr2 (eucMod_lt 253 pos_253 u)
        (by
          have h0 : eucMod 253 (r2' + 8096632) = eucMod 253 (u + 8096632) := by
            rw [← hr2s_def, heq, hy2]
          rw [h0]
          exact (hm_lift 253 8096632 pos_253 (eucMod 253 u) u rfl).symm)
    have h3 : r3' = eucMod 255 u := by
      have heq := congrArg (fun p => p.2.2.1) huns_clean
      change r3s = eucMod 255 y at heq
      exact eucMod_add_right_cancel 255 pos_255 r3' (eucMod 255 u) 8096632 hr3 (eucMod_lt 255 pos_255 u)
        (by
          have h0 : eucMod 255 (r3' + 8096632) = eucMod 255 (u + 8096632) := by
            rw [← hr3s_def, heq, hy3]
          rw [h0]
          exact (hm_lift 255 8096632 pos_255 (eucMod 255 u) u rfl).symm)
    have h4 : r4' = rrnsSignedParity256 u := by
      have heq := congrArg (fun p => p.2.2.2) huns_clean
      change r4s = eucMod 256 y at heq
      exact eucMod_add_right_cancel 256 pos_256 r4' (rrnsSignedParity256 u) 120 hr4 hu4_lt
        (by rw [← hr4s_def, heq, hy4])
    unfold phi4_os2_signed_nat
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · intro hclean
    have h1 : r1' = eucMod 251 u := congrArg Prod.fst hclean
    have h2 : r2' = eucMod 253 u := congrArg (fun p => p.2.1) hclean
    have h3 : r3' = eucMod 255 u := congrArg (fun p => p.2.2.1) hclean
    have h4 : r4' = rrnsSignedParity256 u := congrArg (fun p => p.2.2.2) hclean
    have huns_clean : (r1s, r2s, r3s, r4s) = phi4_os2 y := by
      unfold phi4_os2
      have g1 : r1s = eucMod 251 y := by
        rw [hr1s_def, h1, hy1]
        exact hm_lift 251 8096632 pos_251 (eucMod 251 u) u rfl
      have g2 : r2s = eucMod 253 y := by
        rw [hr2s_def, h2, hy2]
        exact hm_lift 253 8096632 pos_253 (eucMod 253 u) u rfl
      have g3 : r3s = eucMod 255 y := by
        rw [hr3s_def, h3, hy3]
        exact hm_lift 255 8096632 pos_255 (eucMod 255 u) u rfl
      have g4 : r4s = eucMod 256 y := by
        rw [hr4s_def, h4, hy4]
      exact Prod.ext g1 (Prod.ext g2 (Prod.ext g3 g4))
    have huns_chk := huns.mpr huns_clean
    rw [hpsi_eq, hw4, hr4s_def] at huns_chk
    exact eucMod_add_right_cancel 256 pos_256 (rrnsSignedParity256 w) r4' 120 hrrns_lt hr4 huns_chk

/-- Theorem 19: 100% Deterministic Single-Channel RRNS Fault Detection over `{251, 253, 255, 256}`:
(a) Unsigned `[0, 16,193,265)`: `eucMod 256 (psi3_os2 (r1', r2', r3')) = r4'` iff zero corruption;
(b) Centered-signed `[-8,096,632, 8,096,632]` (`crt_signed_decode`): `rrnsSignedParity256 (psi3_os2 (r1', r2', r3')) = r4'` iff zero corruption. -/
theorem os2_rrns_251_253_255_256_fault_detection :
    (∀ y r1' r2' r3' r4' : Nat,
      y < m3Product → r1' < 251 → r2' < 253 → r3' < 255 → r4' < 256 →
      ((r2' = eucMod 253 y ∧ r3' = eucMod 255 y ∧ r4' = eucMod 256 y) ∨
       (r1' = eucMod 251 y ∧ r3' = eucMod 255 y ∧ r4' = eucMod 256 y) ∨
       (r1' = eucMod 251 y ∧ r2' = eucMod 253 y ∧ r4' = eucMod 256 y) ∨
       (r1' = eucMod 251 y ∧ r2' = eucMod 253 y ∧ r3' = eucMod 255 y)) →
      ((eucMod 256 (psi3_os2 (r1', r2', r3')) = r4') ↔ ((r1', r2', r3', r4') = phi4_os2 y))) ∧
    (∀ u r1' r2' r3' r4' : Nat,
      u < m3Product → r1' < 251 → r2' < 253 → r3' < 255 → r4' < 256 →
      ((r2' = eucMod 253 u ∧ r3' = eucMod 255 u ∧ r4' = rrnsSignedParity256 u) ∨
       (r1' = eucMod 251 u ∧ r3' = eucMod 255 u ∧ r4' = rrnsSignedParity256 u) ∨
       (r1' = eucMod 251 u ∧ r2' = eucMod 253 u ∧ r4' = rrnsSignedParity256 u) ∨
       (r1' = eucMod 251 u ∧ r2' = eucMod 253 u ∧ r3' = eucMod 255 u)) →
      ((rrnsSignedParity256 (psi3_os2 (r1', r2', r3')) = r4') ↔
        ((r1', r2', r3', r4') = phi4_os2_signed_nat u))) := by
  refine ⟨os2_rrns_unsigned_fault_detection, ?_⟩
  intro u r1' r2' r3' r4' hu hr1 hr2 hr3 hr4 h_at_most_one
  have c3 := os2_crt3_251_253_255_bijection_and_hom
  have hphi_y := phi4_os2_signedToOff u
  have hphi_w := phi4_os2_signedToOff (psi3_os2 (r1', r2', r3'))
  have hphi3_w : phi3_os2 (psi3_os2 (r1', r2', r3')) = (r1', r2', r3') :=
    c3.2.2.1 r1' r2' r3' hr1 hr2 hr3
  exact os2_rrns_signed_core u r1' r2' r3' r4' (signedToOff u) (psi3_os2 (r1', r2', r3'))
    (eucMod 251 (r1' + 8096632)) (eucMod 253 (r2' + 8096632))
    (eucMod 255 (r3' + 8096632)) (eucMod 256 (r4' + 120))
    hu hr1 hr2 hr3 hr4 (signedToOff_lt hu) (eucMod_lt m3Product pos_16193265 _)
    rfl rfl rfl rfl
    hphi_y.1 hphi_y.2.1 hphi_y.2.2.1 hphi_y.2.2.2
    (congrArg Prod.fst hphi3_w) (congrArg (fun p => p.2.1) hphi3_w)
    (congrArg (fun p => p.2.2) hphi3_w)
    hphi_w.1 hphi_w.2.1 hphi_w.2.2.1 hphi_w.2.2.2
    h_at_most_one

/-- Theorem 20: Row-wise completeness over `Int` and `Z/(2^61 - 1)Z` (`eucMod freivaldsPrime`),
plus deterministic invertible-discrepancy (`d * inv = p * q + 1`) collision uniqueness (`<= 1 / (2^61 - 1)` per round)
for `GF(2^61 - 1)` Freivalds GEMM verification (`freivaldsPrime = 2^61 - 1 = 2305843009213693951`). -/
theorem os2_freivalds_gf2p61_clean_complete (m k n : Nat)
    (A B C : Nat → Nat → Int) (r : Nat → Int)
    (hC : ∀ i j : Nat, i < m → j < n → C i j = sumN k (fun t => A i t * B t j))
    (ANat BNat CNat : Nat → Nat → Nat) (rNat : Nat → Nat)
    (hCNat : ∀ i j : Nat, i < m → j < n →
      eucMod freivaldsPrime (CNat i j) = eucMod freivaldsPrime (sumNat k (fun t => ANat i t * BNat t j))) :
    (∀ i : Nat, i < m →
      sumN n (fun j => C i j * r j) =
        sumN k (fun t => A i t * sumN n (fun j => B t j * r j))) ∧
    (∀ i : Nat, i < m →
      eucMod freivaldsPrime (sumNat n (fun j => CNat i j * rNat j)) =
        eucMod freivaldsPrime (sumNat k (fun t => ANat i t * sumNat n (fun j => BNat t j * rNat j)))) ∧
    (∀ d inv q r1 r2 rest : Nat,
      r1 < freivaldsPrime → r2 < freivaldsPrime → d * inv = freivaldsPrime * q + 1 →
      eucMod freivaldsPrime (d * r1 + rest) = eucMod freivaldsPrime (d * r2 + rest) → r1 = r2) ∧
    (2 ^ 61 - 1 = freivaldsPrime) := by
  have hrow_int : ∀ i : Nat, i < m →
      sumN n (fun j => C i j * r j) =
        sumN k (fun t => A i t * sumN n (fun j => B t j * r j)) := by
    intro i hi
    have hrow : sumN n (fun j => C i j * r j) =
        sumN n (fun j => sumN k (fun t => A i t * B t j) * r j) := by
      apply sumN_congr
      intro j hj
      rw [hC i j hi hj]
    rw [hrow]
    have hdist : sumN n (fun j => sumN k (fun t => A i t * B t j) * r j) =
        sumN n (fun j => sumN k (fun t => A i t * (B t j * r j))) := by
      apply sumN_congr
      intro j _
      have h1 : sumN k (fun t => A i t * B t j) * r j = sumN k (fun t => (A i t * B t j) * r j) :=
        (sumN_mul_right k (fun t => A i t * B t j) (r j)).symm
      rw [h1]
      apply sumN_congr
      intro t _
      rw [int_mul_assoc]
    rw [hdist, sumN_swap n k (fun j t => A i t * (B t j * r j))]
    apply sumN_congr
    intro t _
    rw [sumN_mul_left n (A i t) (fun j => B t j * r j)]
  have hp_pos : 0 < freivaldsPrime := Nat.succ_pos 2305843009213693950
  have hrow_mod : ∀ i : Nat, i < m →
      eucMod freivaldsPrime (sumNat n (fun j => CNat i j * rNat j)) =
        eucMod freivaldsPrime (sumNat k (fun t => ANat i t * sumNat n (fun j => BNat t j * rNat j))) := by
    intro i hi
    rw [eucMod_sumNat freivaldsPrime hp_pos n (fun j => CNat i j * rNat j)]
    have hcon1 : sumNat n (fun j => eucMod freivaldsPrime (CNat i j * rNat j)) =
        sumNat n (fun j => eucMod freivaldsPrime (sumNat k (fun t => ANat i t * BNat t j) * rNat j)) := by
      apply sumNat_congr
      intro j hj
      rw [eucMod_mul freivaldsPrime hp_pos (CNat i j) (rNat j), hCNat i j hi hj,
          ← eucMod_mul freivaldsPrime hp_pos (sumNat k (fun t => ANat i t * BNat t j)) (rNat j)]
    rw [hcon1, ← eucMod_sumNat freivaldsPrime hp_pos n (fun j => sumNat k (fun t => ANat i t * BNat t j) * rNat j)]
    have hdist : sumNat n (fun j => sumNat k (fun t => ANat i t * BNat t j) * rNat j) =
        sumNat n (fun j => sumNat k (fun t => ANat i t * (BNat t j * rNat j))) := by
      apply sumNat_congr
      intro j _
      rw [← sumNat_mul_right k (fun t => ANat i t * BNat t j) (rNat j)]
      apply sumNat_congr
      intro t _
      rw [nat_mul_assoc]
    rw [hdist, sumNat_swap n k (fun j t => ANat i t * (BNat t j * rNat j))]
    have hrhs : sumNat k (fun t => sumNat n (fun j => ANat i t * (BNat t j * rNat j))) =
        sumNat k (fun t => ANat i t * sumNat n (fun j => BNat t j * rNat j)) := by
      apply sumNat_congr
      intro t _
      rw [sumNat_mul_left n (ANat i t) (fun j => BNat t j * rNat j)]
    rw [hrhs]
  have huniq : ∀ d inv q r1 r2 rest : Nat,
      r1 < freivaldsPrime → r2 < freivaldsPrime → d * inv = freivaldsPrime * q + 1 →
      eucMod freivaldsPrime (d * r1 + rest) = eucMod freivaldsPrime (d * r2 + rest) → r1 = r2 := by
    intro d inv q r1 r2 rest hr1 hr2 hbez heq
    have hd_i := eucMod_eq_iff_int_div freivaldsPrime hp_pos (d * r1 + rest) (d * r2 + rest) heq
    rcases hd_i with ⟨k_i, hk_i⟩
    have hdiff_dr : (d : Int) * ((r1 : Int) - (r2 : Int)) = Int.ofNat freivaldsPrime * k_i := by
      have hsub_rest : ((d * r1 + rest : Nat) : Int) - ((d * r2 + rest : Nat) : Int) =
          (d : Int) * ((r1 : Int) - (r2 : Int)) := by
        have ha : ((d * r1 + rest : Nat) : Int) = (d : Int) * (r1 : Int) + (rest : Int) := rfl
        have hb : ((d * r2 + rest : Nat) : Int) = (d : Int) * (r2 : Int) + (rest : Int) := rfl
        rw [ha, hb, int_add_sub_add, int_sub_self, int_add_zero, ← int_mul_sub]
      rw [← hsub_rest]
      exact hk_i
    have hbez_i : (d : Int) * (inv : Int) - Int.ofNat freivaldsPrime * (q : Int) = 1 := by
      have h := congrArg Int.ofNat hbez
      change (d : Int) * (inv : Int) = Int.ofNat freivaldsPrime * (q : Int) + 1 at h
      rw [h, int_add_comm (Int.ofNat freivaldsPrime * (q : Int)) 1, int_add_sub_cancel]
    have hdiv_r : (r1 : Int) - (r2 : Int) =
        Int.ofNat freivaldsPrime * (k_i * (inv : Int) - (q : Int) * ((r1 : Int) - (r2 : Int))) := by
      have hsc : ((r1 : Int) - (r2 : Int)) * 1 =
          ((r1 : Int) - (r2 : Int)) * ((d : Int) * (inv : Int) - Int.ofNat freivaldsPrime * (q : Int)) := by
        rw [hbez_i]
      rw [int_mul_one, int_mul_sub] at hsc
      have t1 : ((r1 : Int) - (r2 : Int)) * ((d : Int) * (inv : Int)) =
          Int.ofNat freivaldsPrime * (k_i * (inv : Int)) := by
        rw [← int_mul_assoc ((r1 : Int) - (r2 : Int)) (d : Int) (inv : Int),
            int_mul_comm ((r1 : Int) - (r2 : Int)) (d : Int), hdiff_dr,
            int_mul_assoc (Int.ofNat freivaldsPrime) k_i (inv : Int)]
      have t2 : ((r1 : Int) - (r2 : Int)) * (Int.ofNat freivaldsPrime * (q : Int)) =
          Int.ofNat freivaldsPrime * ((q : Int) * ((r1 : Int) - (r2 : Int))) := by
        rw [int_mul_comm ((r1 : Int) - (r2 : Int)) (Int.ofNat freivaldsPrime * (q : Int)),
            int_mul_assoc (Int.ofNat freivaldsPrime) (q : Int) ((r1 : Int) - (r2 : Int))]
      rw [t1, t2, ← int_mul_sub] at hsc
      exact hsc
    exact nat_eq_of_int_sub_mul freivaldsPrime r1 r2 _ hp_pos hr1 hr2 hdiv_r
  exact ⟨hrow_int, hrow_mod, huniq, by decide⟩

end ContractiveBirkhoffAndCRT
