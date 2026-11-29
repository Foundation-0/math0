/-
Pure-`Init` Lean 4.36.0 Formalization of:
  1. Zero-axiom `Int` ring & mod-120 splitting (`Nat`/`Int`/`Bool`/`List`/`Fin`);
  2. Petersen graph `P_10 = KG(5,2)`: `10` vertices, `15` edges, `3`-regular, girth `5`,
     `120 | P(P_10, t)` for all `t : Int`, non-evaluation of `n = 7349018265530947712856`,
     exact primal (`6` perfect matchings, `chi'_f <= 3`) & structural dual (`chi'_f >= 3`),
     exhaustive `3`-edge-coloring impossibility (`chi' >= 4`) & explicit `4`-coloring (`4/3` gap);
  3. `Aquarius` ring isomorphism `Z/12Z ≅ Z/3Z × Z/4Z`, `tritUnify`, reversible 3-trit lift,
     conductance junction `NAND`/`NOR`, coboundary telescope, and `unit-dials` / `Sunzi` / `Qin Jiushao` CRT;
  4. `Winding` `W10` universal odd-degree monopole parity, global charge conservation,
     degree-3 `{-3,-1,+1,+3}` (`1:3:3:1`) spectrum, `W8` `D_12`, and `W9` `p=97` sign mirrors;
  5. `kenwu-lab` `Had.16.3` exact `-3/7` primal+dual LP minimax vs Sylvester `H_16` (`-1/3`)
     and `PR #27` Roller Coaster `n = 17` even-sum witness.

Zero external imports (`0` Mathlib, `0` Std), zero `sorry`, zero `axiom`, zero `Classical.choice`,
zero `propext`, zero `Quot.sound`, zero `native_decide`, zero `bv_decide`.
-/

namespace PetersenAndDials

-- ============================================================================
-- Section 0: Zero-Axiom `Nat` & `Int` Ring Helpers and Mod-120 Splitting
-- ============================================================================

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, congrArg Nat.succ hk⟩

private theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

private theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, Nat.mul_add]
  exact Nat.le_add_right (c * a) (c * k)

private theorem nat_beq_self (x : Nat) : (x == x) = true := by
  induction x with
  | zero => rfl
  | succ k ih =>
    change (Nat.succ k == Nat.succ k) = true
    exact ih

private theorem Bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.noConfusion h)

private theorem Bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact False.elim (Bool.noConfusion h)

private theorem Bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem Bool_or_true_left {a b : Bool} (ha : a = true) : (a || b) = true := by
  rw [ha]; rfl

private theorem Bool_or_true_right {a b : Bool} (hb : b = true) : (a || b) = true := by
  rw [hb]; cases a <;> rfl

private theorem nat_bne_true_of_ne {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  cases heq : (a == b)
  · change (!(a == b)) = true; rw [heq]; rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true heq))

private theorem nat_blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_lt_blt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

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

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

private theorem int_add_sub_cancel (a b : Int) : (a + b) - b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_comm b (-b), int_add_left_neg, int_add_zero]

private theorem int_le_add_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change 0 ≤ Int.ofNat (m + n)
      exact Int.natCast_nonneg (m + n)
    | negSucc n =>
      exact False.elim (by cases hb)
  | negSucc m =>
    exact False.elim (by cases ha)

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change 0 ≤ Int.ofNat (m * n)
      exact Int.natCast_nonneg (m * n)
    | negSucc n =>
      exact False.elim (by cases hb)
  | negSucc m =>
    exact False.elim (by cases ha)

private def stepDiv (m : Nat) (hm : 0 < m) (qr : Nat × Fin m) : Nat × Fin m :=
  match Nat.decLt (qr.2.val + 1) m with
  | isTrue h => (qr.1, ⟨qr.2.val + 1, h⟩)
  | isFalse _ => (qr.1 + 1, ⟨0, hm⟩)

private theorem stepDiv_eq (m : Nat) (hm : 0 < m) (qr : Nat × Fin m) :
    m * (stepDiv m hm qr).1 + (stepDiv m hm qr).2.val = (m * qr.1 + qr.2.val) + 1 := by
  unfold stepDiv
  cases h : Nat.decLt (qr.2.val + 1) m with
  | isTrue _ =>
    change m * qr.1 + (qr.2.val + 1) = m * qr.1 + qr.2.val + 1
    exact (Nat.add_assoc _ _ _).symm
  | isFalse hnot =>
    have hlt : qr.2.val < m := qr.2.isLt
    have hge : m ≤ qr.2.val + 1 := Nat.le_of_not_lt hnot
    have heq : qr.2.val + 1 = m := Nat.le_antisymm hlt hge
    change m * (qr.1 + 1) + 0 = m * qr.1 + qr.2.val + 1
    rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.add_assoc, heq]

def natDivMod (m : Nat) (hm : 0 < m) : Nat → Nat × Fin m
  | 0 => (0, ⟨0, hm⟩)
  | n + 1 => stepDiv m hm (natDivMod m hm n)

private theorem natDivMod_eq (m : Nat) (hm : 0 < m) (n : Nat) :
    n = m * (natDivMod m hm n).1 + (natDivMod m hm n).2.val := by
  induction n with
  | zero =>
    change 0 = m * 0 + 0
    rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    change k + 1 = m * (stepDiv m hm (natDivMod m hm k)).1 + (stepDiv m hm (natDivMod m hm k)).2.val
    rw [stepDiv_eq, ← ih]

private theorem int_split_mod (m : Nat) (hm : 0 < m) (t : Int) :
    ∃ (q : Int) (r : Fin m), t = Int.ofNat m * q + Int.ofNat r.val := by
  cases t with
  | ofNat n =>
    refine ⟨Int.ofNat (natDivMod m hm n).1, (natDivMod m hm n).2, ?_⟩
    have hn := natDivMod_eq m hm n
    change Int.ofNat n = Int.ofNat (m * (natDivMod m hm n).1) + Int.ofNat (natDivMod m hm n).2.val
    exact congrArg Int.ofNat hn
  | negSucc n =>
    let q := (natDivMod m hm (n + 1)).1
    let r := (natDivMod m hm (n + 1)).2
    have hn : n + 1 = m * q + r.val := natDivMod_eq m hm (n + 1)
    cases hr : r.val with
    | zero =>
      refine ⟨-(Int.ofNat q), ⟨0, hm⟩, ?_⟩
      change Int.negSucc n = Int.ofNat m * (-(Int.ofNat q)) + 0
      rw [int_add_zero, int_mul_neg]
      have hn0 : n + 1 = m * q := by rw [hn, hr, Nat.add_zero]
      change -(Int.ofNat (n + 1)) = -(Int.ofNat (m * q))
      rw [hn0]
    | succ k =>
      have hk_le : k + 1 ≤ m := by
        have hlt : r.val < m := r.isLt
        rw [hr] at hlt
        exact Nat.le_of_lt hlt
      have hm_sub : m - (k + 1) < m := Nat.sub_lt hm (Nat.succ_pos k)
      refine ⟨-(Int.ofNat q + 1), ⟨m - (k + 1), hm_sub⟩, ?_⟩
      have hsum : (k + 1) + (m - (k + 1)) = m := by
        rcases nat_exists_add_of_le hk_le with ⟨d, hd⟩
        rw [hd, Nat.add_comm (k + 1) d]
        have hsub : d + (k + 1) - (k + 1) = d := by
          clear hm_sub hk_le hr hn q r
          induction (k + 1) with
          | zero => rfl
          | succ s ih =>
            change (d + s + 1) - (s + 1) = d
            rw [Nat.succ_sub_succ]
            exact ih
        rw [hsub, Nat.add_comm]
      have hmain : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [hmain, hn, hr]
      have lhs_eq : -(Int.ofNat (m * q + (k + 1))) = -(Int.ofNat (m * q) + Int.ofNat (k + 1)) := rfl
      rw [lhs_eq, int_neg_add]
      rw [int_mul_neg, int_mul_add, int_mul_comm (Int.ofNat m) (Int.ofNat q)]
      have hmul1 : Int.ofNat q * Int.ofNat m = Int.ofNat (m * q) := by
        change Int.ofNat (q * m) = Int.ofNat (m * q); rw [Nat.mul_comm]
      have hmul2 : Int.ofNat m * (1 : Int) = Int.ofNat m := by
        change Int.ofNat (m * 1) = Int.ofNat m; rw [Nat.mul_one]
      have rhs_rw :
          -(Int.ofNat q * Int.ofNat m + Int.ofNat m * (1 : Int)) + Int.ofNat (m - (k + 1)) =
          -(Int.ofNat (m * q) + Int.ofNat m) + Int.ofNat (m - (k + 1)) := by
        rw [hmul1, hmul2]
      change -(Int.ofNat (m * q)) + -(Int.ofNat (k + 1)) =
        -(Int.ofNat q * Int.ofNat m + Int.ofNat m * (1 : Int)) + Int.ofNat (m - (k + 1))
      rw [rhs_rw, int_neg_add, int_add_assoc]
      apply congrArg (-(Int.ofNat (m * q)) + ·)
      have hsplit : Int.ofNat m = Int.ofNat (k + 1) + Int.ofNat (m - (k + 1)) :=
        congrArg Int.ofNat hsum.symm
      rw [hsplit, int_neg_add, int_add_assoc]
      have hcancel : -Int.ofNat (m - (k + 1)) + Int.ofNat (m - (k + 1)) = 0 := int_add_left_neg _
      rw [hcancel, int_add_zero]

def evalHorner : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalHorner cs x

private theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

private theorem rear_4 (c X Y Z E : Int) :
    c + (X + Y + (Z + E)) = (Y + Z + X) + (c + E) := by
  rw [int_add_comm (Y + Z + X) (c + E), int_add_assoc c E (Y + Z + X)]
  apply congrArg (c + ·)
  rw [int_add_assoc X Y (Z + E)]
  rw [int_add_comm E (Y + Z + X), int_add_assoc (Y + Z) X E, int_add_assoc Y Z (X + E)]
  rw [int_add_left_comm Z X E, int_add_left_comm Y X (Z + E)]

private theorem evalHorner_shift_120 (cs : List Int) (q a : Int) :
    ∃ m : Int, evalHorner cs (120 * q + a) = 120 * m + evalHorner cs a := by
  induction cs with
  | nil => exact ⟨0, by change (0 : Int) = 120 * 0 + 0; rw [int_mul_zero, int_zero_add]⟩
  | cons c rest ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨q * evalHorner rest a + a * m + 120 * q * m, ?_⟩
    change c + (120 * q + a) * evalHorner rest (120 * q + a) =
      120 * (q * evalHorner rest a + a * m + 120 * q * m) + (c + a * evalHorner rest a)
    rw [hm, int_add_mul, int_mul_add, int_mul_add, int_mul_add, int_mul_add]
    have h1 : (120 * q) * (120 * m) = 120 * (120 * q * m) := by
      rw [int_mul_assoc 120 q (120 * m), ← int_mul_assoc q 120 m, int_mul_comm q 120, ← int_mul_assoc 120 (120 * q) m]
    have h2 : (120 * q) * evalHorner rest a = 120 * (q * evalHorner rest a) :=
      int_mul_assoc 120 q (evalHorner rest a)
    have h3 : a * (120 * m) = 120 * (a * m) := by
      rw [← int_mul_assoc, int_mul_comm a 120, int_mul_assoc]
    rw [h1, h2, h3]
    exact rear_4 c (120 * (120 * q * m)) (120 * (q * evalHorner rest a)) (120 * (a * m)) (a * evalHorner rest a)

-- ============================================================================
-- Section 1: Petersen Graph `P_10 = KG(5, 2)`, `P(P_10, t)`, & `4/3` Snark Gap
-- ============================================================================

def p10Pair : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | _ => (3, 4)

def p10Adj (u v : Nat) : Bool :=
  let (a1, b1) := p10Pair u
  let (a2, b2) := p10Pair v
  Nat.blt u 10 && Nat.blt v 10 && a1 != a2 && a1 != b2 && b1 != a2 && b1 != b2

/-- Explicit `15` edges of `P_10`, ordered with vertex `0`'s `3` incident edges at `0, 1, 2`. -/
def p10Edge : Nat → Nat × Nat
  | 0  => (0, 7)
  | 1  => (0, 8)
  | 2  => (0, 9)
  | 3  => (1, 5)
  | 4  => (1, 6)
  | 5  => (1, 9)
  | 6  => (2, 4)
  | 7  => (2, 6)
  | 8  => (2, 8)
  | 9  => (3, 4)
  | 10 => (3, 5)
  | 11 => (3, 7)
  | 12 => (4, 9)
  | 13 => (5, 8)
  | _  => (6, 7)

def edgesShareVertex (e1 e2 : Nat) : Bool :=
  let (u1, v1) := p10Edge e1
  let (u2, v2) := p10Edge e2
  u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2

def vertexDeg (v : Nat) : Nat :=
  (List.range 10).foldl (fun acc u => if p10Adj v u then acc + 1 else acc) 0

def p10EdgeCountFromAdj : Nat :=
  (List.range 10).foldl (fun acc u =>
    acc + (List.range 10).foldl (fun a2 v => if Nat.blt u v && p10Adj u v then a2 + 1 else a2) 0
  ) 0

def p10EdgesValidAndDistinct : Bool :=
  (List.range 15).all fun e =>
    let (u, v) := p10Edge e
    Nat.blt u v && Nat.blt v 10 && p10Adj u v &&
    (List.range 15).all fun e2 => if e == e2 then true else p10Edge e != p10Edge e2

theorem p10_kg52_edges_and_regular :
    p10EdgeCountFromAdj = 15 ∧
    p10EdgesValidAndDistinct = true ∧
    (∀ v : Fin 10, vertexDeg v.val = 3) := by
  decide

def p10TriangleFree : Bool :=
  (List.range 10).all fun a =>
    (List.range 10).all fun b =>
      (List.range 10).all fun c =>
        !(Nat.blt a b && Nat.blt b c && p10Adj a b && p10Adj b c && p10Adj a c)

def p10FourCycleFree : Bool :=
  (List.range 10).all fun a =>
    (List.range 10).all fun b =>
      (List.range 10).all fun c =>
        (List.range 10).all fun d =>
          !(a != b && b != c && c != d && d != a && a != c && b != d &&
            p10Adj a b && p10Adj b c && p10Adj c d && p10Adj d a)

def isFiveCycle (a b c d e : Nat) : Bool :=
  a != b && a != c && a != d && a != e &&
  b != c && b != d && b != e &&
  c != d && c != e && d != e &&
  p10Adj a b && p10Adj b c && p10Adj c d && p10Adj d e && p10Adj e a

theorem p10_girth_five :
    p10TriangleFree = true ∧ p10FourCycleFree = true ∧ isFiveCycle 0 7 3 4 9 = true := by
  decide

def petersenCoeffs : List Int :=
  [0, -704, 2606, -4305, 4275, -2861, 1353, -455, 105, -15, 1]

def petersenFactoredEval (t : Int) : Int :=
  t * (t - 1) * (t - 2) *
    (t * (t * (t * (t * (t * (t * (t - 12) + 67) - 230) + 529) - 814) + 775) - 352)

def petersenPoly (t : Int) : Int := evalHorner petersenCoeffs t

private theorem int_add_4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc, int_add_left_comm b c d, ← int_add_assoc]

private theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1 * (n + 1)) = Int.negSucc n; rw [Nat.one_mul]; rfl

private theorem nat_sub_eq_of_add {a b c : Nat} (h : a + b = c) : c - b = a := by
  rw [← h]
  clear h
  induction b with
  | zero => rfl
  | succ m ihm => change (a + m + 1) - (m + 1) = a; rw [Nat.succ_sub_succ]; exact ihm

def polyAddZ : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => y :: ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: polyAddZ xs ys

def polyMulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => polyAddZ (bs.map (fun b => a * b)) ((0 : Int) :: polyMulZ as bs)

def polyNegZ : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: polyNegZ xs

def polySubZ : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: polySubZ [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: polySubZ xs ys

def polyMulTSub1 : List Int → List Int
  | [] => []
  | x :: xs => polySubZ (0 :: x :: xs) (x :: xs)

def monoT : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: monoT n

private theorem evalHorner_polyAddZ (p q : List Int) (t : Int) :
    evalHorner (polyAddZ p q) t = evalHorner p t + evalHorner q t := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y ys => change evalHorner (y :: ys) t = 0 + evalHorner (y :: ys) t; rw [int_zero_add]
  | cons x xs ih =>
    cases q with
    | nil => change evalHorner (x :: xs) t = evalHorner (x :: xs) t + 0; rw [int_add_zero]
    | cons y ys =>
      change (x + y) + t * evalHorner (polyAddZ xs ys) t = (x + t * evalHorner xs t) + (y + t * evalHorner ys t)
      rw [ih ys, int_mul_add, int_add_4]

private theorem evalHorner_polyNegZ (p : List Int) (t : Int) :
    evalHorner (polyNegZ p) t = -(evalHorner p t) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    change (-x) + t * evalHorner (polyNegZ xs) t = -(x + t * evalHorner xs t)
    rw [ih, int_mul_neg, int_neg_add]

private theorem polySubZ_nil (ys : List Int) : polySubZ [] ys = polyNegZ ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => change (-y) :: polySubZ [] ys = (-y) :: polyNegZ ys; rw [ih]

private theorem evalHorner_polySubZ (p q : List Int) (t : Int) :
    evalHorner (polySubZ p q) t = evalHorner p t - evalHorner q t := by
  induction p generalizing q with
  | nil =>
    rw [polySubZ_nil, evalHorner_polyNegZ]
    change -(evalHorner q t) = 0 - evalHorner q t
    rw [int_sub_eq_add_neg, int_zero_add]
  | cons x xs ih =>
    cases q with
    | nil =>
      change evalHorner (x :: xs) t = evalHorner (x :: xs) t - 0
      rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]
    | cons y ys =>
      change (x - y) + t * evalHorner (polySubZ xs ys) t =
        (x + t * evalHorner xs t) - (y + t * evalHorner ys t)
      rw [ih ys, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
      rw [int_mul_add, int_mul_neg, int_add_4]

private theorem evalHorner_polyMulTSub1 (p : List Int) (t : Int) :
    evalHorner (polyMulTSub1 p) t = (t - 1) * evalHorner p t := by
  cases p with
  | nil => change (0 : Int) = (t - 1) * 0; rw [int_mul_zero]
  | cons x xs =>
    change evalHorner (polySubZ (0 :: x :: xs) (x :: xs)) t = (t - 1) * evalHorner (x :: xs) t
    rw [evalHorner_polySubZ]
    change (0 + t * evalHorner (x :: xs) t) - evalHorner (x :: xs) t = (t - 1) * evalHorner (x :: xs) t
    rw [int_zero_add, int_sub_eq_add_neg]
    have hneg1 : (-1 : Int) * evalHorner (x :: xs) t = -(evalHorner (x :: xs) t) := by
      have ho : (-1 : Int) = -(1 : Int) := rfl
      rw [ho, int_neg_mul, int_one_mul]
    rw [int_sub_eq_add_neg t 1, int_add_mul, hneg1]

private theorem evalHorner_monoT (n k : Nat) :
    evalHorner (monoT n) (Int.ofNat k) = Int.ofNat (k ^ n) := by
  induction n with
  | zero => change 1 + Int.ofNat k * 0 = Int.ofNat (k ^ 0); rw [int_mul_zero, int_add_zero]; rfl
  | succ m ih =>
    change 0 + Int.ofNat k * evalHorner (monoT m) (Int.ofNat k) = Int.ofNat (k ^ (m + 1))
    rw [int_zero_add, ih]
    change Int.ofNat (k * k ^ m) = Int.ofNat (k ^ m * k)
    rw [Nat.mul_comm]

private theorem evalHorner_map_mul (a : Int) (bs : List Int) (t : Int) :
    evalHorner (bs.map (fun b => a * b)) t = a * evalHorner bs t := by
  induction bs with
  | nil => change 0 = a * 0; rw [int_mul_zero]
  | cons b bs ih =>
    change a * b + t * evalHorner (bs.map (fun b => a * b)) t = a * (b + t * evalHorner bs t)
    rw [ih, int_mul_add, int_mul_comm t (a * evalHorner bs t), int_mul_assoc a (evalHorner bs t) t, int_mul_comm (evalHorner bs t) t]

private theorem evalHorner_polyMulZ (p q : List Int) (t : Int) :
    evalHorner (polyMulZ p q) t = evalHorner p t * evalHorner q t := by
  induction p with
  | nil => change 0 = 0 * evalHorner q t; rw [int_zero_mul]
  | cons a as ih =>
    change evalHorner (polyAddZ (q.map (fun b => a * b)) (0 :: polyMulZ as q)) t = (a + t * evalHorner as t) * evalHorner q t
    rw [evalHorner_polyAddZ, evalHorner_map_mul]
    change a * evalHorner q t + (0 + t * evalHorner (polyMulZ as q) t) = _
    rw [int_zero_add, ih, int_add_mul, int_mul_assoc t (evalHorner as t) (evalHorner q t)]

def fallingPolyZ : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMulZ (fallingPolyZ k) [-Int.ofNat k, 1]

def stirlingCountsP10 : List Int :=
  [0, 0, 0, 20, 520, 2244, 2865, 1435, 315, 30, 1]

def petersenFromStirlingCoeffs : List Int :=
  let rec go (k : Nat) : List Int → List Int
    | [] => []
    | c :: cs =>
      polyAddZ ((fallingPolyZ k).map (fun x => c * x)) (go (k + 1) cs)
  go 0 stirlingCountsP10

def petersenFromFactoredCoeffs : List Int :=
  polyMulZ [0, 1] (polyMulZ [-1, 1] (polyMulZ [-2, 1] [-352, 775, -814, 529, -230, 67, -12, 1]))

-- Divide-and-conquer binary mask counter (depth 10 = 1024 masks, zero Bitwise/propext axioms)
def bitInMask (u mask : Nat) : Bool := (mask / (2 ^ u)) % 2 == 1

def adjMaskList : List Nat :=
  (List.range 10).map fun u =>
    (List.range 10).foldl (fun acc v => if p10Adj u v then acc + 2 ^ v else acc) 0

def hasEdgeInSubset (mask : Nat) : Bool :=
  (List.range 15).any fun e =>
    let (u, v) := p10Edge e
    bitInMask u mask && bitInMask v mask

def countBoolTree (f : Nat → Bool) : Nat → Nat → Nat
  | 0, base => if f base then 1 else 0
  | d + 1, base => countBoolTree f d base + countBoolTree f d (base + 2 ^ d)

-- Shared list / sum primitives and verified deletion-contraction over P_10 adjacency
def hasMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else hasMemNat x ys

def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !hasMemNat x xs && noDupNat xs

def eraseNatL (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseNatL x ys

def hasSelfLoop : List (Nat × Nat) → Bool
  | [] => false
  | (u, v) :: rest => (u == v) || hasSelfLoop rest

def edgeInsert (a b : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(a, b)]
  | (u, v) :: rest =>
    if a == u && b == v then (u, v) :: rest else (u, v) :: edgeInsert a b rest

def contractEdges (u v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: rest =>
    if Nat.blt (if a == v then u else a) (if b == v then u else b) then
      edgeInsert (if a == v then u else a) (if b == v then u else b) (contractEdges u v rest)
    else
      edgeInsert (if b == v then u else b) (if a == v then u else a) (contractEdges u v rest)

def hasVertex (v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest => (a == v || b == v) || hasVertex v rest

def findIso (es : List (Nat × Nat)) : List Nat → Option Nat
  | [] => none
  | v :: vs => if !hasVertex v es then some v else findIso es vs

def singleEdgeOf (v : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (a, b) :: rest =>
    if a == v || b == v then
      if hasVertex v rest then none
      else some ((if a == v then b else a), rest)
    else
      match singleEdgeOf v rest with
      | none => none
      | some (nbr, r) => some (nbr, (a, b) :: r)

def findLeaf (es : List (Nat × Nat)) : List Nat → Option (Nat × Nat × List (Nat × Nat))
  | [] => none
  | v :: vs =>
    match singleEdgeOf v es with
    | some (nbr, rest) => some (v, nbr, rest)
    | none => findLeaf es vs

def dcPolyOpt (fuel : Nat) (vs : List Nat) (es : List (Nat × Nat)) : Option (List Int) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    if hasSelfLoop es then some [0]
    else match es with
    | [] => some (monoT vs.length)
    | e :: rest =>
      match findIso (e :: rest) vs with
      | some w =>
        match dcPolyOpt f (eraseNatL w vs) (e :: rest) with
        | none => none
        | some p => some (0 :: p)
      | none =>
        match findLeaf (e :: rest) vs with
        | some (w, _, restLeaf) =>
          match dcPolyOpt f (eraseNatL w vs) restLeaf with
          | none => none
          | some p => some (polyMulTSub1 p)
        | none =>
          match dcPolyOpt f vs rest with
          | none => none
          | some p1 =>
            match dcPolyOpt f (eraseNatL e.2 vs) (contractEdges e.1 e.2 rest) with
            | none => none
            | some p2 => some (polySubZ p1 p2)

def edgesInVerts (vs : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => hasMemNat u vs && hasMemNat v vs && edgesInVerts vs rest

def setNat (c : Nat → Nat) (v col : Nat) : Nat → Nat :=
  fun x => if x == v then col else c x

def isProperEdges (es : List (Nat × Nat)) (c : Nat → Nat) : Bool :=
  match es with
  | [] => true
  | (u, v) :: rest => (c u != c v) && isProperEdges rest c

def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

def sumAssigns (k : Nat) : List Nat → ((Nat → Nat) → Nat) → (Nat → Nat) → Nat
  | [], f, c => f c
  | v :: vs, f, c => sumRangeNat k (fun col => sumAssigns k vs f (setNat c v col))

def countColoringsList (k : Nat) (vs : List Nat) (es : List (Nat × Nat)) : Nat :=
  sumAssigns k vs (fun c => if isProperEdges es c then 1 else 0) (fun _ => 0)

def edgesFromAdj10 : List (Nat × Nat) :=
  (List.range 10).flatMap fun u =>
    ((List.range 10).filter (fun v => Nat.blt u v && p10Adj u v)).map (fun v => (u, v))

private theorem sumRangeNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeNat k f + f k = sumRangeNat k g + g k
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

private theorem sumRangeNat_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change sumRangeNat k f + f k ≤ sumRangeNat k g + g k
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))) (h k (Nat.lt_succ_self k))

private theorem sumRangeNat_add (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeNat k (fun i => f i + g i) + (f k + g k) = (sumRangeNat k f + f k) + (sumRangeNat k g + g k)
    rw [ih, nat_add_4]

private theorem sumRangeNat_const (n c : Nat) :
    sumRangeNat n (fun _ => c) = n * c := by
  induction n with
  | zero => change 0 = 0 * c; rw [Nat.zero_mul]
  | succ k ih =>
    change sumRangeNat k (fun _ => c) + c = (k + 1) * c
    rw [ih, nat_add_mul, Nat.one_mul]

private theorem sumRangeNat_mul (n c : Nat) (f : Nat → Nat) :
    sumRangeNat n (fun i => c * f i) = c * sumRangeNat n f := by
  induction n with
  | zero => change 0 = c * 0; rw [Nat.mul_zero]
  | succ k ih =>
    change sumRangeNat k (fun i => c * f i) + c * f k = c * (sumRangeNat k f + f k)
    rw [ih, Nat.mul_add]

private theorem sumRangeNat_comm (m n : Nat) (f : Nat → Nat → Nat) :
    sumRangeNat m (fun i => sumRangeNat n (fun j => f i j)) =
    sumRangeNat n (fun j => sumRangeNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumRangeNat n (fun _ => 0)
    rw [sumRangeNat_const, Nat.mul_zero]
  | succ k ih =>
    change sumRangeNat k (fun i => sumRangeNat n (fun j => f i j)) + sumRangeNat n (fun j => f k j) =
      sumRangeNat n (fun j => sumRangeNat k (fun i => f i j) + f k j)
    rw [ih, sumRangeNat_add]

private theorem sumRangeNat_eq_one (n target : Nat) (ht : target < n) :
    sumRangeNat n (fun i => if target == i then 1 else 0) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero target ht)
  | succ k ih =>
    change sumRangeNat k (fun i => if target == i then 1 else 0) + (if target == k then 1 else 0) = 1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | heq
    · have hne : (target == k) = false := by
        cases h : (target == k)
        · rfl
        · exact False.elim (Nat.lt_irrefl k (by rw [Nat.eq_of_beq_eq_true h] at hlt; exact hlt))
      rw [ih hlt, hne]; rfl
    · have hzero : ∀ m, m ≤ target → sumRangeNat m (fun i => if target == i then 1 else 0) = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ s ihs =>
          have hs : s < target := hm
          have hne : (target == s) = false := by
            cases h : (target == s)
            · rfl
            · exact False.elim (Nat.lt_irrefl s (by rw [Nat.eq_of_beq_eq_true h] at hs; exact hs))
          change sumRangeNat s (fun i => if target == i then 1 else 0) + (if target == s then 1 else 0) = 0
          rw [ihs (Nat.le_of_lt hs), hne]; rfl
      rw [hzero k (by rw [heq]; exact Nat.le_refl k), heq, nat_beq_self k]; rfl

private theorem sumRangeNat_ne_one (n target : Nat) (ht : target < n) :
    sumRangeNat n (fun i => if target != i then 1 else 0) = n - 1 := by
  have hsum : sumRangeNat n (fun i => (if target != i then 1 else 0) + (if target == i then 1 else 0)) =
      sumRangeNat n (fun _ => 1) := by
    apply sumRangeNat_congr
    intro i _
    have hb : (target != i) = !(target == i) := rfl
    rw [hb]
    cases (target == i) <;> rfl
  rw [sumRangeNat_add, sumRangeNat_eq_one n target ht, sumRangeNat_const, Nat.mul_one] at hsum
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero target ht)
  | succ k =>
    change sumRangeNat (k + 1) (fun i => if target != i then 1 else 0) + 1 = k + 1 at hsum
    exact Nat.succ.inj hsum

private theorem hasMemNat_erase_of_ne {x w : Nat} (hne : x ≠ w) (vs : List Nat)
    (hx : hasMemNat x vs = true) : hasMemNat x (eraseNatL w vs) = true := by
  induction vs with
  | nil => exact hx
  | cons y ys ih =>
    change (if x == y then true else hasMemNat x ys) = true at hx
    change hasMemNat x (if w == y then ys else y :: eraseNatL w ys) = true
    cases hwy : (w == y)
    · change (if x == y then true else hasMemNat x (eraseNatL w ys)) = true
      cases hxy : (x == y)
      · rw [hxy] at hx; exact ih hx
      · rfl
    · rw [← Nat.eq_of_beq_eq_true hwy] at hx
      have hxw : (x == w) = false := by
        cases h : (x == w)
        · rfl
        · exact False.elim (hne (Nat.eq_of_beq_eq_true h))
      rw [hxw] at hx; exact hx

private theorem mem_of_mem_erase {x w : Nat} (vs : List Nat) (hx : hasMemNat x (eraseNatL w vs) = true) :
    hasMemNat x vs = true := by
  induction vs with
  | nil => exact hx
  | cons y ys ih =>
    change hasMemNat x (if w == y then ys else y :: eraseNatL w ys) = true at hx
    change (if x == y then true else hasMemNat x ys) = true
    cases hwy : (w == y)
    · rw [hwy] at hx
      change (if x == y then true else hasMemNat x (eraseNatL w ys)) = true at hx
      cases hxy : (x == y)
      · rw [hxy] at hx; exact ih hx
      · rfl
    · rw [hwy] at hx
      cases hxy : (x == y)
      · exact hx
      · rfl

private theorem noDupNat_erase (vs : List Nat) (hnd : noDupNat vs = true) {w : Nat} :
    noDupNat (eraseNatL w vs) = true := by
  induction vs with
  | nil => rfl
  | cons y ys ih =>
    have hny : (!hasMemNat y ys) = true := Bool_and_left hnd
    have hys : noDupNat ys = true := Bool_and_right hnd
    change noDupNat (if w == y then ys else y :: eraseNatL w ys) = true
    cases hwy : (w == y)
    · change (!hasMemNat y (eraseNatL w ys) && noDupNat (eraseNatL w ys)) = true
      have hsub : (!hasMemNat y (eraseNatL w ys)) = true := by
        cases hm : hasMemNat y (eraseNatL w ys)
        · rfl
        · have hm2 := mem_of_mem_erase ys hm
          rw [hm2] at hny; exact False.elim (Bool.noConfusion hny)
      rw [hsub, ih hys]; rfl
    · exact hys

private abbrev PtCongr (F : (Nat → Nat) → Nat) : Prop :=
  ∀ a1 a2, (∀ x, a1 x = a2 x) → F a1 = F a2

private abbrev ValidRel (k : Nat) (vs : List Nat) (c a : Nat → Nat) : Prop :=
  (∀ x, hasMemNat x vs = true → a x < k) ∧
  (∀ x, hasMemNat x vs = false → a x = c x)

private theorem validRel_set (k : Nat) (v col : Nat) (vs : List Nat) (c a : Nat → Nat)
    (hcol : col < k) (hnot : hasMemNat v vs = false)
    (ha : ValidRel k vs (setNat c v col) a) : ValidRel k (v :: vs) c a := by
  refine ⟨?_, ?_⟩
  · intro x hx
    change (if x == v then true else hasMemNat x vs) = true at hx
    cases hxv : (x == v)
    · rw [hxv] at hx; exact ha.1 x hx
    · have hxv2 : hasMemNat x vs = false := by rw [Nat.eq_of_beq_eq_true hxv]; exact hnot
      rw [ha.2 x hxv2]
      unfold setNat; rw [hxv]; exact hcol
  · intro x hx
    change (if x == v then true else hasMemNat x vs) = false at hx
    cases hxv : (x == v)
    · rw [hxv] at hx
      rw [ha.2 x hx]
      unfold setNat; rw [hxv]; rfl
    · rw [hxv] at hx; exact False.elim (Bool.noConfusion hx)

private theorem sumAssigns_congr_init (k : Nat) (vs : List Nat) (F : (Nat → Nat) → Nat)
    (hpt : PtCongr F) (c1 c2 : Nat → Nat) (hc : ∀ x, c1 x = c2 x) :
    sumAssigns k vs F c1 = sumAssigns k vs F c2 := by
  induction vs generalizing c1 c2 with
  | nil => exact hpt c1 c2 hc
  | cons v vs ih =>
    change sumRangeNat k (fun col => sumAssigns k vs F (setNat c1 v col)) =
      sumRangeNat k (fun col => sumAssigns k vs F (setNat c2 v col))
    apply sumRangeNat_congr
    intro col _
    apply ih
    intro x
    unfold setNat
    cases (x == v)
    · exact hc x
    · rfl

private theorem sumAssigns_congr_valid (k : Nat) (vs : List Nat) (hnd : noDupNat vs = true)
    (F G : (Nat → Nat) → Nat) (c : Nat → Nat)
    (hFG : ∀ a, ValidRel k vs c a → F a = G a) :
    sumAssigns k vs F c = sumAssigns k vs G c := by
  induction vs generalizing c with
  | nil =>
    exact hFG c ⟨fun x hx => False.elim (Bool.noConfusion hx), fun _ _ => rfl⟩
  | cons v vs ih =>
    have hnv : hasMemNat v vs = false := by
      have hb := Bool_and_left hnd
      cases hm : hasMemNat v vs
      · rfl
      · rw [hm] at hb; exact False.elim (Bool.noConfusion hb)
    have hnd2 := Bool_and_right hnd
    change sumRangeNat k (fun col => sumAssigns k vs F (setNat c v col)) =
      sumRangeNat k (fun col => sumAssigns k vs G (setNat c v col))
    apply sumRangeNat_congr
    intro col hcol
    apply ih hnd2 (setNat c v col)
    intro a ha
    exact hFG a (validRel_set k v col vs c a hcol hnv ha)

private theorem sumAssigns_add (k : Nat) (vs : List Nat) (F G : (Nat → Nat) → Nat) (c : Nat → Nat) :
    sumAssigns k vs (fun a => F a + G a) c = sumAssigns k vs F c + sumAssigns k vs G c := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    change sumRangeNat k (fun col => sumAssigns k vs (fun a => F a + G a) (setNat c v col)) =
      sumRangeNat k (fun col => sumAssigns k vs F (setNat c v col)) +
      sumRangeNat k (fun col => sumAssigns k vs G (setNat c v col))
    rw [← sumRangeNat_add]
    apply sumRangeNat_congr
    intro col _
    exact ih (setNat c v col)

private theorem sumAssigns_mul (k : Nat) (vs : List Nat) (m : Nat) (F : (Nat → Nat) → Nat) (c : Nat → Nat) :
    sumAssigns k vs (fun a => m * F a) c = m * sumAssigns k vs F c := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    change sumRangeNat k (fun col => sumAssigns k vs (fun a => m * F a) (setNat c v col)) =
      m * sumRangeNat k (fun col => sumAssigns k vs F (setNat c v col))
    rw [← sumRangeNat_mul]
    apply sumRangeNat_congr
    intro col _
    exact ih (setNat c v col)

private theorem sumAssigns_const_one (k : Nat) (vs : List Nat) (c : Nat → Nat) :
    sumAssigns k vs (fun _ => 1) c = k ^ vs.length := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    change sumRangeNat k (fun col => sumAssigns k vs (fun _ => 1) (setNat c v col)) = k ^ (vs.length + 1)
    have hcongr : sumRangeNat k (fun col => sumAssigns k vs (fun _ => 1) (setNat c v col)) =
        sumRangeNat k (fun _ => k ^ vs.length) := by
      apply sumRangeNat_congr
      intro col _
      exact ih (setNat c v col)
    rw [hcongr, sumRangeNat_const]
    change k * k ^ vs.length = k ^ vs.length * k
    rw [Nat.mul_comm]

private theorem sumAssigns_sumRangeNat (k : Nat) (vs : List Nat) (H : Nat → (Nat → Nat) → Nat) (c : Nat → Nat) :
    sumAssigns k vs (fun a => sumRangeNat k (fun col => H col a)) c =
    sumRangeNat k (fun col => sumAssigns k vs (H col) c) := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    change sumRangeNat k (fun cv => sumAssigns k vs (fun a => sumRangeNat k (fun col => H col a)) (setNat c v cv)) =
      sumRangeNat k (fun col => sumRangeNat k (fun cv => sumAssigns k vs (H col) (setNat c v cv)))
    have h1 : sumRangeNat k (fun cv => sumAssigns k vs (fun a => sumRangeNat k (fun col => H col a)) (setNat c v cv)) =
        sumRangeNat k (fun cv => sumRangeNat k (fun col => sumAssigns k vs (H col) (setNat c v cv))) := by
      apply sumRangeNat_congr
      intro cv _
      exact ih (setNat c v cv)
    rw [h1, sumRangeNat_comm]

private theorem sumAssigns_set_comm_aux (k w col : Nat) (vs : List Nat) (hnw : hasMemNat w vs = false)
    (F : (Nat → Nat) → Nat) (hpt : PtCongr F) (c : Nat → Nat) :
    sumAssigns k vs (fun a => F (setNat a w col)) c = sumAssigns k vs F (setNat c w col) := by
  induction vs generalizing c with
  | nil => rfl
  | cons u us ih =>
    have hwu : w ≠ u := by
      intro h
      have hb : hasMemNat w (u :: us) = true := by
        change (if w == u then true else hasMemNat w us) = true
        rw [h, nat_beq_self u]; rfl
      rw [hb] at hnw; exact Bool.noConfusion hnw
    have hnus : hasMemNat w us = false := by
      change (if w == u then true else hasMemNat w us) = false at hnw
      have hwu_b : (w == u) = false := by
        cases h : (w == u)
        · rfl
        · exact False.elim (hwu (Nat.eq_of_beq_eq_true h))
      rw [hwu_b] at hnw; exact hnw
    change sumRangeNat k (fun cu => sumAssigns k us (fun a => F (setNat a w col)) (setNat c u cu)) =
      sumRangeNat k (fun cu => sumAssigns k us F (setNat (setNat c w col) u cu))
    apply sumRangeNat_congr
    intro cu _
    rw [ih hnus (setNat c u cu)]
    apply sumAssigns_congr_init k us F hpt
    intro x
    unfold setNat
    cases hxw : (x == w) <;> cases hxu : (x == u)
    · rfl
    · rfl
    · rfl
    · exact False.elim (hwu (by rw [← Nat.eq_of_beq_eq_true hxw, Nat.eq_of_beq_eq_true hxu]))

private theorem sumAssigns_erase_last (k w : Nat) (vs : List Nat) (hnd : noDupNat vs = true)
    (hmem : hasMemNat w vs = true) (F : (Nat → Nat) → Nat) (hpt : PtCongr F) (c : Nat → Nat) :
    sumAssigns k vs F c = sumAssigns k (eraseNatL w vs) (fun a => sumRangeNat k (fun col => F (setNat a w col))) c := by
  induction vs generalizing c with
  | nil => exact False.elim (Bool.noConfusion hmem)
  | cons v vs ih =>
    have hnv : hasMemNat v vs = false := by
      have hb := Bool_and_left hnd
      cases hm : hasMemNat v vs
      · rfl
      · rw [hm] at hb; exact False.elim (Bool.noConfusion hb)
    have hnd2 := Bool_and_right hnd
    change (if w == v then true else hasMemNat w vs) = true at hmem
    change sumRangeNat k (fun cv => sumAssigns k vs F (setNat c v cv)) =
      sumAssigns k (if w == v then vs else v :: eraseNatL w vs) (fun a => sumRangeNat k (fun col => F (setNat a w col))) c
    cases hwv : (w == v)
    · rw [hwv] at hmem
      change sumRangeNat k (fun cv => sumAssigns k vs F (setNat c v cv)) =
        sumRangeNat k (fun cv => sumAssigns k (eraseNatL w vs) (fun a => sumRangeNat k (fun col => F (setNat a w col))) (setNat c v cv))
      apply sumRangeNat_congr
      intro cv _
      exact ih hnd2 hmem (setNat c v cv)
    · have hw_eq : w = v := Nat.eq_of_beq_eq_true hwv
      rw [hw_eq]
      change sumRangeNat k (fun cv => sumAssigns k vs F (setNat c v cv)) =
        sumAssigns k vs (fun a => sumRangeNat k (fun col => F (setNat a v col))) c
      rw [sumAssigns_sumRangeNat]
      apply sumRangeNat_congr
      intro col _
      exact (sumAssigns_set_comm_aux k v col vs hnv F hpt c).symm

private theorem isProperEdges_congr (es : List (Nat × Nat)) (a1 a2 : Nat → Nat) (h : ∀ x, a1 x = a2 x) :
    isProperEdges es a1 = isProperEdges es a2 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change ((a1 e.1 != a1 e.2) && isProperEdges rest a1) = ((a2 e.1 != a2 e.2) && isProperEdges rest a2)
    rw [h e.1, h e.2, ih]

private theorem ptCongr_isProper (es : List (Nat × Nat)) :
    PtCongr (fun c => if isProperEdges es c then 1 else 0) := by
  intro a1 a2 h
  change (if isProperEdges es a1 then 1 else 0) = (if isProperEdges es a2 then 1 else 0)
  rw [isProperEdges_congr es a1 a2 h]

private theorem isProperEdges_false_of_selfLoop (es : List (Nat × Nat))
    (h : hasSelfLoop es = true) (c : Nat → Nat) : isProperEdges es c = false := by
  induction es with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons e rest ih =>
    change (e.1 == e.2 || hasSelfLoop rest) = true at h
    change ((c e.1 != c e.2) && isProperEdges rest c) = false
    cases heq : (e.1 == e.2)
    · rw [heq] at h
      change hasSelfLoop rest = true at h
      rw [ih h]
      cases (c e.1 != c e.2) <;> rfl
    · have h12 : e.1 = e.2 := Nat.eq_of_beq_eq_true heq
      rw [h12]
      have hne : (c e.2 != c e.2) = false := by
        change (!(c e.2 == c e.2)) = false
        rw [nat_beq_self (c e.2)]; rfl
      rw [hne]; rfl

private theorem hasVertex_false_isProper (w : Nat) (es : List (Nat × Nat))
    (hv : hasVertex w es = false) (c : Nat → Nat) (col : Nat) :
    isProperEdges es (setNat c w col) = isProperEdges es c := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change ((e.1 == w || e.2 == w) || hasVertex w rest) = false at hv
    cases h1 : (e.1 == w) <;> cases h2 : (e.2 == w)
    · rw [h1, h2] at hv
      have hrest : hasVertex w rest = false := hv
      change ((setNat c w col e.1 != setNat c w col e.2) && isProperEdges rest (setNat c w col)) =
        ((c e.1 != c e.2) && isProperEdges rest c)
      have hs1 : setNat c w col e.1 = c e.1 := by unfold setNat; rw [h1]; rfl
      have hs2 : setNat c w col e.2 = c e.2 := by unfold setNat; rw [h2]; rfl
      rw [hs1, hs2, ih hrest]
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)

private theorem findIso_mem (es : List (Nat × Nat)) (vs : List Nat) (w : Nat)
    (h : findIso es vs = some w) : hasMemNat w vs = true ∧ hasVertex w es = false := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    change (if !hasVertex v es then some v else findIso es vs) = some w at h
    cases hv : hasVertex v es
    · rw [hv] at h
      have hvw : v = w := Option.some.inj h
      rw [← hvw]
      refine ⟨?_, hv⟩
      change (if v == v then true else hasMemNat v vs) = true
      rw [nat_beq_self v]; rfl
    · rw [hv] at h
      have hrec := ih h
      refine ⟨?_, hrec.2⟩
      change (if w == v then true else hasMemNat w vs) = true
      cases (w == v)
      · exact hrec.1
      · rfl

private theorem edgesInVerts_erase_iso (w : Nat) (vs : List Nat) (es : List (Nat × Nat))
    (hin : edgesInVerts vs es = true) (hv : hasVertex w es = false) :
    edgesInVerts (eraseNatL w vs) es = true := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := Bool_and_left hin
    have hrest := Bool_and_right hin
    have hu := Bool_and_left he
    have hvn := Bool_and_right he
    change ((e.1 == w || e.2 == w) || hasVertex w rest) = false at hv
    cases h1 : (e.1 == w) <;> cases h2 : (e.2 == w)
    · rw [h1, h2] at hv
      have hne1 : e.1 ≠ w := fun h => by
        have hb : (e.1 == w) = true := by rw [h]; exact nat_beq_self w
        rw [hb] at h1; exact Bool.noConfusion h1
      have hne2 : e.2 ≠ w := fun h => by
        have hb : (e.2 == w) = true := by rw [h]; exact nat_beq_self w
        rw [hb] at h2; exact Bool.noConfusion h2
      change hasMemNat e.1 (eraseNatL w vs) && hasMemNat e.2 (eraseNatL w vs) && edgesInVerts (eraseNatL w vs) rest = true
      rw [hasMemNat_erase_of_ne hne1 vs hu, hasMemNat_erase_of_ne hne2 vs hvn, ih hrest hv]
      rfl
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)
    · rw [h1, h2] at hv; exact False.elim (Bool.noConfusion hv)

private theorem singleEdgeOf_props (w : Nat) (es : List (Nat × Nat)) :
    ∀ (nbr : Nat) (restLeaf : List (Nat × Nat)),
      singleEdgeOf w es = some (nbr, restLeaf) →
      hasSelfLoop es = false →
      nbr ≠ w ∧
      hasVertex w restLeaf = false ∧
      (∀ vs, edgesInVerts vs es = true → hasMemNat nbr vs = true ∧ edgesInVerts vs restLeaf = true) ∧
      (∀ c, isProperEdges es c = ((c nbr != c w) && isProperEdges restLeaf c)) := by
  induction es with
  | nil => intro nbr restLeaf hs; cases hs
  | cons e rest ih =>
    intro nbr restLeaf hs hno
    have hself : (e.1 == e.2 || hasSelfLoop rest) = false := hno
    have he12 : (e.1 == e.2) = false := by
      cases h : (e.1 == e.2)
      · rfl
      · rw [h] at hself; exact False.elim (Bool.noConfusion hself)
    have hrest_no : hasSelfLoop rest = false := by
      change ((e.1 == e.2) || hasSelfLoop rest) = false at hself
      rw [he12] at hself; exact hself
    change (if e.1 == w || e.2 == w then
      if hasVertex w rest then none else some ((if e.1 == w then e.2 else e.1), rest)
      else match singleEdgeOf w rest with | none => none | some (nb, r) => some (nb, e :: r)) = some (nbr, restLeaf) at hs
    cases h1 : (e.1 == w) <;> cases h2 : (e.2 == w)
    · rw [h1, h2] at hs
      change (match singleEdgeOf w rest with | none => none | some (nb, r) => some (nb, e :: r)) = some (nbr, restLeaf) at hs
      cases hm : singleEdgeOf w rest with
      | none => rw [hm] at hs; cases hs
      | some p =>
        rw [hm] at hs
        cases p with | mk pnb pr =>
        have hnb_eq : pnb = nbr := by cases hs; rfl
        have hr_eq : e :: pr = restLeaf := by cases hs; rfl
        rw [← hnb_eq] at *
        have hrec := ih pnb pr hm hrest_no
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · rw [← hr_eq]
          change ((e.1 == w || e.2 == w) || hasVertex w pr) = false
          rw [h1, h2]; exact hrec.2.1
        · intro vs hin
          have hev := Bool_and_left hin
          have hrv := Bool_and_right hin
          have hrec_vs := hrec.2.2.1 vs hrv
          refine ⟨hrec_vs.1, ?_⟩
          rw [← hr_eq]
          change (hasMemNat e.1 vs && hasMemNat e.2 vs) && edgesInVerts vs pr = true
          rw [hev, hrec_vs.2]; rfl
        · intro c
          rw [← hr_eq]
          change ((c e.1 != c e.2) && isProperEdges rest c) = ((c pnb != c w) && ((c e.1 != c e.2) && isProperEdges pr c))
          rw [hrec.2.2.2 c]
          cases (c e.1 != c e.2) <;> cases (c pnb != c w) <;> cases (isProperEdges pr c) <;> rfl
    · rw [h1, h2] at hs
      cases hv : hasVertex w rest
      · rw [hv] at hs
        have hnbr : e.1 = nbr := by cases hs; rfl
        have hrest_eq : rest = restLeaf := by cases hs; rfl
        rw [← hnbr, ← hrest_eq]
        have hne : e.1 ≠ w := fun h => by
          have hb : (e.1 == w) = true := by rw [h]; exact nat_beq_self w
          rw [hb] at h1; exact Bool.noConfusion h1
        refine ⟨hne, hv, ?_, ?_⟩
        · intro vs hin
          have hev := Bool_and_left hin
          exact ⟨Bool_and_left hev, Bool_and_right hin⟩
        · intro c
          have hw_eq : e.2 = w := Nat.eq_of_beq_eq_true h2
          change ((c e.1 != c e.2) && isProperEdges rest c) = ((c e.1 != c w) && isProperEdges rest c)
          rw [hw_eq]
      · rw [hv] at hs; cases hs
    · rw [h1, h2] at hs
      cases hv : hasVertex w rest
      · rw [hv] at hs
        have hnbr : e.2 = nbr := by cases hs; rfl
        have hrest_eq : rest = restLeaf := by cases hs; rfl
        rw [← hnbr, ← hrest_eq]
        have hne : e.2 ≠ w := fun h => by
          have hb : (e.2 == w) = true := by rw [h]; exact nat_beq_self w
          rw [hb] at h2; exact Bool.noConfusion h2
        refine ⟨hne, hv, ?_, ?_⟩
        · intro vs hin
          have hev := Bool_and_left hin
          exact ⟨Bool_and_right hev, Bool_and_right hin⟩
        · intro c
          have hw_eq : e.1 = w := Nat.eq_of_beq_eq_true h1
          have hsym : (c e.1 != c e.2) = (c e.2 != c w) := by
            rw [hw_eq]
            cases hcw : (c w == c e.2)
            · have hcw2 : (c e.2 == c w) = false := by
                cases h : (c e.2 == c w)
                · rfl
                · have heq : c e.2 = c w := Nat.eq_of_beq_eq_true h
                  rw [heq, nat_beq_self (c w)] at hcw; exact Bool.noConfusion hcw
              change (!(c w == c e.2)) = (!(c e.2 == c w))
              rw [hcw, hcw2]
            · have heq : c w = c e.2 := Nat.eq_of_beq_eq_true hcw
              rw [heq]
          change ((c e.1 != c e.2) && isProperEdges rest c) = ((c e.2 != c w) && isProperEdges rest c)
          rw [hsym]
      · rw [hv] at hs; cases hs
    · rw [h1, h2] at hs
      cases hv : hasVertex w rest
      · rw [hv] at hs
        have heq12 : e.1 = e.2 := by rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
        have htrue : (e.1 == e.2) = true := by rw [heq12]; exact nat_beq_self e.2
        rw [htrue] at he12; exact False.elim (Bool.noConfusion he12)
      · rw [hv] at hs; cases hs

private theorem findLeaf_props (es : List (Nat × Nat)) (vs : List Nat) (w nbr : Nat) (restLeaf : List (Nat × Nat))
    (hf : findLeaf es vs = some (w, nbr, restLeaf)) (hno : hasSelfLoop es = false) :
    hasMemNat w vs = true ∧
    nbr ≠ w ∧
    hasVertex w restLeaf = false ∧
    (∀ vs0, edgesInVerts vs0 es = true → hasMemNat nbr vs0 = true ∧ edgesInVerts vs0 restLeaf = true) ∧
    (∀ c, isProperEdges es c = ((c nbr != c w) && isProperEdges restLeaf c)) := by
  induction vs with
  | nil => cases hf
  | cons v vs ih =>
    change (match singleEdgeOf v es with | some (nb, r) => some (v, nb, r) | none => findLeaf es vs) = some (w, nbr, restLeaf) at hf
    cases hs : singleEdgeOf v es with
    | none =>
      rw [hs] at hf
      have hrec := ih hf
      refine ⟨?_, hrec.2⟩
      change (if w == v then true else hasMemNat w vs) = true
      cases (w == v)
      · exact hrec.1
      · rfl
    | some p =>
      rw [hs] at hf
      cases p with | mk pnb pr =>
      have hvw : v = w := by cases hf; rfl
      have hnb : pnb = nbr := by cases hf; rfl
      have hrr : pr = restLeaf := by cases hf; rfl
      rw [← hvw, ← hnb, ← hrr]
      have hsp := singleEdgeOf_props v es pnb pr hs hno
      have hmemv : hasMemNat v (v :: vs) = true := by
        change (if v == v then true else hasMemNat v vs) = true
        rw [nat_beq_self v]; rfl
      exact ⟨hmemv, hsp⟩

private theorem isProperEdges_edgeInsert (a b : Nat) (es : List (Nat × Nat)) (c : Nat → Nat) :
    isProperEdges (edgeInsert a b es) c = ((c a != c b) && isProperEdges es c) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    change isProperEdges (if a == e.1 && b == e.2 then e :: rest else e :: edgeInsert a b rest) c =
      ((c a != c b) && ((c e.1 != c e.2) && isProperEdges rest c))
    cases h : (a == e.1 && b == e.2)
    · change ((c e.1 != c e.2) && isProperEdges (edgeInsert a b rest) c) =
        ((c a != c b) && ((c e.1 != c e.2) && isProperEdges rest c))
      rw [ih]
      cases (c a != c b) <;> cases (c e.1 != c e.2) <;> cases (isProperEdges rest c) <;> rfl
    · have ha : a = e.1 := Nat.eq_of_beq_eq_true (Bool_and_left h)
      have hb : b = e.2 := Nat.eq_of_beq_eq_true (Bool_and_right h)
      rw [ha, hb]
      change ((c e.1 != c e.2) && isProperEdges rest c) =
        ((c e.1 != c e.2) && ((c e.1 != c e.2) && isProperEdges rest c))
      cases (c e.1 != c e.2) <;> cases (isProperEdges rest c) <;> rfl

private theorem isProperEdges_contractEdges (u v : Nat) (es : List (Nat × Nat)) (c : Nat → Nat) :
    isProperEdges (contractEdges u v es) c = isProperEdges es (setNat c v (c u)) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hca : c (if e.1 == v then u else e.1) = setNat c v (c u) e.1 := by
      unfold setNat; cases (e.1 == v) <;> rfl
    have hcb : c (if e.2 == v then u else e.2) = setNat c v (c u) e.2 := by
      unfold setNat; cases (e.2 == v) <;> rfl
    have hne_sym : ∀ x y : Nat, (y != x) = (x != y) := fun x y => by
      cases hx : (x == y)
      · have hy : (y == x) = false := by
          cases h : (y == x)
          · rfl
          · rw [Nat.eq_of_beq_eq_true h, nat_beq_self x] at hx; exact Bool.noConfusion hx
        change (!(y == x)) = (!(x == y)); rw [hx, hy]
      · rw [Nat.eq_of_beq_eq_true hx]
    unfold contractEdges
    cases hblt : Nat.blt (if e.1 == v then u else e.1) (if e.2 == v then u else e.2)
    · change isProperEdges (edgeInsert (if e.2 == v then u else e.2) (if e.1 == v then u else e.1) (contractEdges u v rest)) c = _
      rw [isProperEdges_edgeInsert, ih, hne_sym, hca, hcb]; rfl
    · change isProperEdges (edgeInsert (if e.1 == v then u else e.1) (if e.2 == v then u else e.2) (contractEdges u v rest)) c = _
      rw [isProperEdges_edgeInsert, ih, hca, hcb]; rfl

private theorem edgesInVerts_edgeInsert (vs : List Nat) (a b : Nat) (es : List (Nat × Nat))
    (ha : hasMemNat a vs = true) (hb : hasMemNat b vs = true) (hes : edgesInVerts vs es = true) :
    edgesInVerts vs (edgeInsert a b es) = true := by
  induction es with
  | nil =>
    change hasMemNat a vs && hasMemNat b vs && true = true
    rw [ha, hb]; rfl
  | cons e rest ih =>
    have he := Bool_and_left hes
    have hrest := Bool_and_right hes
    change edgesInVerts vs (if a == e.1 && b == e.2 then e :: rest else e :: edgeInsert a b rest) = true
    cases (a == e.1 && b == e.2)
    · change (hasMemNat e.1 vs && hasMemNat e.2 vs) && edgesInVerts vs (edgeInsert a b rest) = true
      rw [he, ih hrest]; rfl
    · exact hes

private theorem edgesInVerts_contractEdges (u v : Nat) (hne : u ≠ v) (vs : List Nat) (es : List (Nat × Nat))
    (hin : edgesInVerts vs es = true) (hu : hasMemNat u vs = true) :
    edgesInVerts (eraseNatL v vs) (contractEdges u v es) = true := by
  have hu2 : hasMemNat u (eraseNatL v vs) = true := hasMemNat_erase_of_ne hne vs hu
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he := Bool_and_left hin
    have hrest := Bool_and_right hin
    have he1 := Bool_and_left he
    have he2 := Bool_and_right he
    have ha2 : hasMemNat (if e.1 == v then u else e.1) (eraseNatL v vs) = true := by
      cases h1 : (e.1 == v)
      · have hne1 : e.1 ≠ v := fun h => by
          have hb : (e.1 == v) = true := by rw [h]; exact nat_beq_self v
          rw [hb] at h1; exact Bool.noConfusion h1
        exact hasMemNat_erase_of_ne hne1 vs he1
      · exact hu2
    have hb2 : hasMemNat (if e.2 == v then u else e.2) (eraseNatL v vs) = true := by
      cases h2 : (e.2 == v)
      · have hne2 : e.2 ≠ v := fun h => by
          have hb : (e.2 == v) = true := by rw [h]; exact nat_beq_self v
          rw [hb] at h2; exact Bool.noConfusion h2
        exact hasMemNat_erase_of_ne hne2 vs he2
      · exact hu2
    unfold contractEdges
    cases Nat.blt (if e.1 == v then u else e.1) (if e.2 == v then u else e.2)
    · exact edgesInVerts_edgeInsert (eraseNatL v vs) _ _ _ hb2 ha2 (ih hrest)
    · exact edgesInVerts_edgeInsert (eraseNatL v vs) _ _ _ ha2 hb2 (ih hrest)

private theorem countColoringsList_zero_of_nonempty (v : Nat) (vs : List Nat) (es : List (Nat × Nat))
    (hmem : hasMemNat v vs = true) : countColoringsList 0 vs es = 0 := by
  cases vs with
  | nil => exact False.elim (Bool.noConfusion hmem)
  | cons _ _ => rfl

theorem dcPolyOpt_sound (fuel : Nat) :
    ∀ (vs : List Nat) (es : List (Nat × Nat)) (p : List Int) (k : Nat),
      dcPolyOpt fuel vs es = some p →
      noDupNat vs = true →
      edgesInVerts vs es = true →
      Int.ofNat (countColoringsList k vs es) = evalHorner p (Int.ofNat k) := by
  induction fuel with
  | zero => intro vs es p k h; cases h
  | succ f ih =>
    intro vs es p k hdc hnd hin
    unfold dcPolyOpt at hdc
    cases hloop : hasSelfLoop es
    · rw [hloop] at hdc
      cases es with
      | nil =>
        have hp : p = monoT vs.length := (Option.some.inj hdc).symm
        rw [hp, evalHorner_monoT]
        unfold countColoringsList
        have h1 : sumAssigns k vs (fun c => if isProperEdges [] c then 1 else 0) (fun _ => 0) =
            sumAssigns k vs (fun _ => 1) (fun _ => 0) := rfl
        rw [h1, sumAssigns_const_one]
      | cons e rest =>
        dsimp only at hdc
        cases hiso : findIso (e :: rest) vs with
        | some w =>
          rw [hiso] at hdc
          dsimp only at hdc
          cases hdc_sub : dcPolyOpt f (eraseNatL w vs) (e :: rest) with
          | none => rw [hdc_sub] at hdc; cases hdc
          | some p_sub =>
            rw [hdc_sub] at hdc
            have hp : p = 0 :: p_sub := (Option.some.inj hdc).symm
            rw [hp]
            change _ = 0 + Int.ofNat k * evalHorner p_sub (Int.ofNat k)
            rw [int_zero_add]
            have hfm := findIso_mem (e :: rest) vs w hiso
            have hnd_sub := noDupNat_erase vs hnd (w := w)
            have hin_sub := edgesInVerts_erase_iso w vs (e :: rest) hin hfm.2
            have ih_sub := ih (eraseNatL w vs) (e :: rest) p_sub k hdc_sub hnd_sub hin_sub
            rw [← ih_sub]
            unfold countColoringsList
            rw [sumAssigns_erase_last k w vs hnd hfm.1 _ (ptCongr_isProper (e :: rest))]
            have hcongr : sumAssigns k (eraseNatL w vs)
                (fun a => sumRangeNat k (fun col => if isProperEdges (e :: rest) (setNat a w col) then 1 else 0)) (fun _ => 0) =
                sumAssigns k (eraseNatL w vs)
                (fun a => k * (if isProperEdges (e :: rest) a then 1 else 0)) (fun _ => 0) := by
              apply sumAssigns_congr_valid k (eraseNatL w vs) hnd_sub
              intro a _
              have hsc : sumRangeNat k (fun col => if isProperEdges (e :: rest) (setNat a w col) then 1 else 0) =
                  sumRangeNat k (fun _ => if isProperEdges (e :: rest) a then 1 else 0) := by
                apply sumRangeNat_congr
                intro col _
                rw [hasVertex_false_isProper w (e :: rest) hfm.2 a col]
              rw [hsc, sumRangeNat_const]
            rw [hcongr, sumAssigns_mul]
            rfl
        | none =>
          rw [hiso] at hdc
          dsimp only at hdc
          cases hleaf : findLeaf (e :: rest) vs with
          | some q =>
            rcases q with ⟨w, nbr, restLeaf⟩
            rw [hleaf] at hdc
            dsimp only at hdc
            cases hdc_sub : dcPolyOpt f (eraseNatL w vs) restLeaf with
            | none => rw [hdc_sub] at hdc; cases hdc
            | some p_sub =>
              rw [hdc_sub] at hdc
              have hp : p = polyMulTSub1 p_sub := (Option.some.inj hdc).symm
              rw [hp, evalHorner_polyMulTSub1]
              have hfp := findLeaf_props (e :: rest) vs w nbr restLeaf hleaf hloop
              have hnd_sub := noDupNat_erase vs hnd (w := w)
              have hvs0 := hfp.2.2.2.1 vs hin
              have hnbr_sub : hasMemNat nbr (eraseNatL w vs) = true :=
                hasMemNat_erase_of_ne hfp.2.1 vs hvs0.1
              have hin_sub := edgesInVerts_erase_iso w vs restLeaf hvs0.2 hfp.2.2.1
              have ih_sub := ih (eraseNatL w vs) restLeaf p_sub k hdc_sub hnd_sub hin_sub
              rw [← ih_sub]
              unfold countColoringsList
              rw [sumAssigns_erase_last k w vs hnd hfp.1 _ (ptCongr_isProper (e :: rest))]
              have hcongr : sumAssigns k (eraseNatL w vs)
                  (fun a => sumRangeNat k (fun col => if isProperEdges (e :: rest) (setNat a w col) then 1 else 0)) (fun _ => 0) =
                  sumAssigns k (eraseNatL w vs)
                  (fun a => (k - 1) * (if isProperEdges restLeaf a then 1 else 0)) (fun _ => 0) := by
                apply sumAssigns_congr_valid k (eraseNatL w vs) hnd_sub
                intro a ha
                have hau : a nbr < k := ha.1 nbr hnbr_sub
                have hsc : sumRangeNat k (fun col => if isProperEdges (e :: rest) (setNat a w col) then 1 else 0) =
                    sumRangeNat k (fun col => if (a nbr != col) && isProperEdges restLeaf a then 1 else 0) := by
                  apply sumRangeNat_congr
                  intro col _
                  rw [hfp.2.2.2.2 (setNat a w col)]
                  have hsn : setNat a w col nbr = a nbr := by
                    unfold setNat
                    have hne : (nbr == w) = false := by
                      cases h : (nbr == w)
                      · rfl
                      · exact False.elim (hfp.2.1 (Nat.eq_of_beq_eq_true h))
                    rw [hne]; rfl
                  have hsw : setNat a w col w = col := by
                    unfold setNat; rw [nat_beq_self w]; rfl
                  rw [hsn, hsw, hasVertex_false_isProper w restLeaf hfp.2.2.1 a col]
                rw [hsc]
                cases hpr : isProperEdges restLeaf a
                · change _ = (k - 1) * 0
                  rw [Nat.mul_zero]
                  have hsc0 : sumRangeNat k (fun col => if (a nbr != col) && false then 1 else 0) =
                      sumRangeNat k (fun _ => 0) := by
                    apply sumRangeNat_congr; intro col _
                    cases (a nbr != col) <;> rfl
                  rw [hsc0, sumRangeNat_const, Nat.mul_zero]
                · change _ = (k - 1) * 1
                  rw [Nat.mul_one]
                  have hsc1 : sumRangeNat k (fun col => if (a nbr != col) && true then 1 else 0) =
                      sumRangeNat k (fun col => if a nbr != col then 1 else 0) := by
                    apply sumRangeNat_congr; intro col _
                    cases (a nbr != col) <;> rfl
                  rw [hsc1, sumRangeNat_ne_one k (a nbr) hau]
              rw [hcongr, sumAssigns_mul]
              cases k with
              | zero =>
                have hzero_sub : countColoringsList 0 (eraseNatL w vs) restLeaf = 0 :=
                  countColoringsList_zero_of_nonempty nbr (eraseNatL w vs) restLeaf hnbr_sub
                unfold countColoringsList at hzero_sub
                rw [hzero_sub, Nat.mul_zero]
                change (0 : Int) = (Int.ofNat 0 - 1) * 0
                rw [int_mul_zero]
              | succ m =>
                have hsub1 : (Int.ofNat (m + 1) - 1) = Int.ofNat m := by
                  change (Int.ofNat m + 1) - 1 = Int.ofNat m
                  exact int_add_sub_cancel (Int.ofNat m) 1
                rw [hsub1]
                change Int.ofNat (m * sumAssigns (m + 1) (eraseNatL w vs) (fun c => if isProperEdges restLeaf c then 1 else 0) (fun _ => 0)) =
                  Int.ofNat m * Int.ofNat (sumAssigns (m + 1) (eraseNatL w vs) (fun c => if isProperEdges restLeaf c then 1 else 0) (fun _ => 0))
                rfl
          | none =>
            rw [hleaf] at hdc
            cases hdc1 : dcPolyOpt f vs rest with
            | none => rw [hdc1] at hdc; cases hdc
            | some p1 =>
              rw [hdc1] at hdc
              cases hdc2 : dcPolyOpt f (eraseNatL e.2 vs) (contractEdges e.1 e.2 rest) with
              | none => rw [hdc2] at hdc; cases hdc
              | some p2 =>
                rw [hdc2] at hdc
                have hp : p = polySubZ p1 p2 := (Option.some.inj hdc).symm
                rw [hp, evalHorner_polySubZ]
                have he_in := Bool_and_left hin
                have hrest_in := Bool_and_right hin
                have he1_in := Bool_and_left he_in
                have he2_in := Bool_and_right he_in
                have he12_ne : e.1 ≠ e.2 := by
                  change (e.1 == e.2 || hasSelfLoop rest) = false at hloop
                  intro heq
                  have ht : (e.1 == e.2) = true := by rw [heq]; exact nat_beq_self e.2
                  rw [ht] at hloop; exact Bool.noConfusion hloop
                have hnd_con := noDupNat_erase vs hnd (w := e.2)
                have hin_con := edgesInVerts_contractEdges e.1 e.2 he12_ne vs rest hrest_in he1_in
                have ih1 := ih vs rest p1 k hdc1 hnd hrest_in
                have ih2 := ih (eraseNatL e.2 vs) (contractEdges e.1 e.2 rest) p2 k hdc2 hnd_con hin_con
                rw [← ih1, ← ih2]
                unfold countColoringsList
                have hsplit : sumAssigns k vs (fun c => if isProperEdges rest c then 1 else 0) (fun _ => 0) =
                    sumAssigns k vs (fun c => if isProperEdges (e :: rest) c then 1 else 0) (fun _ => 0) +
                    sumAssigns k vs (fun c => if (c e.1 == c e.2) && isProperEdges rest c then 1 else 0) (fun _ => 0) := by
                  rw [← sumAssigns_add]
                  apply sumAssigns_congr_valid k vs hnd
                  intro a _
                  change (if isProperEdges rest a then 1 else 0) =
                    (if ((a e.1 != a e.2) && isProperEdges rest a) then 1 else 0) +
                    (if ((a e.1 == a e.2) && isProperEdges rest a) then 1 else 0)
                  have hb : (a e.1 != a e.2) = !(a e.1 == a e.2) := rfl
                  rw [hb]
                  cases (a e.1 == a e.2) <;> cases (isProperEdges rest a) <;> rfl
                have hcon_pt : PtCongr (fun c => if (c e.1 == c e.2) && isProperEdges rest c then 1 else 0) := by
                  intro a1 a2 h
                  change (if (a1 e.1 == a1 e.2) && isProperEdges rest a1 then 1 else 0) =
                    (if (a2 e.1 == a2 e.2) && isProperEdges rest a2 then 1 else 0)
                  rw [h e.1, h e.2, isProperEdges_congr rest a1 a2 h]
                have he1_con : hasMemNat e.1 (eraseNatL e.2 vs) = true :=
                  hasMemNat_erase_of_ne he12_ne vs he1_in
                have hcon_eq : sumAssigns k vs (fun c => if (c e.1 == c e.2) && isProperEdges rest c then 1 else 0) (fun _ => 0) =
                    sumAssigns k (eraseNatL e.2 vs) (fun c => if isProperEdges (contractEdges e.1 e.2 rest) c then 1 else 0) (fun _ => 0) := by
                  rw [sumAssigns_erase_last k e.2 vs hnd he2_in _ hcon_pt]
                  apply sumAssigns_congr_valid k (eraseNatL e.2 vs) hnd_con
                  intro a ha
                  have hau : a e.1 < k := ha.1 e.1 he1_con
                  have hsc : sumRangeNat k (fun col => if ((setNat a e.2 col e.1 == setNat a e.2 col e.2) &&
                        isProperEdges rest (setNat a e.2 col)) then 1 else 0) =
                      sumRangeNat k (fun col => if (a e.1 == col) then (if isProperEdges (contractEdges e.1 e.2 rest) a then 1 else 0) else 0) := by
                    apply sumRangeNat_congr
                    intro col _
                    have hs1 : setNat a e.2 col e.1 = a e.1 := by
                      unfold setNat
                      have hne : (e.1 == e.2) = false := by
                        cases h : (e.1 == e.2)
                        · rfl
                        · exact False.elim (he12_ne (Nat.eq_of_beq_eq_true h))
                      rw [hne]; rfl
                    have hs2 : setNat a e.2 col e.2 = col := by unfold setNat; rw [nat_beq_self e.2]; rfl
                    rw [hs1, hs2]
                    cases hcol_eq : (a e.1 == col)
                    · change (if false && isProperEdges rest (setNat a e.2 col) then 1 else 0) = 0; rfl
                    · have hce : col = a e.1 := (Nat.eq_of_beq_eq_true hcol_eq).symm
                      rw [hce, isProperEdges_contractEdges]
                      rfl
                  rw [hsc]
                  cases hc_ok : isProperEdges (contractEdges e.1 e.2 rest) a
                  · change (sumRangeNat k fun col => if (a e.1 == col) = true then 0 else 0) = 0
                    have h0 : sumRangeNat k (fun col => if a e.1 == col then 0 else 0) =
                        sumRangeNat k (fun _ => 0) := by
                      apply sumRangeNat_congr; intro col _; cases (a e.1 == col) <;> rfl
                    rw [h0, sumRangeNat_const, Nat.mul_zero]
                  · exact sumRangeNat_eq_one k (a e.1) hau
                rw [hsplit, hcon_eq]
                have hsub_nat : ∀ x y : Nat, Int.ofNat x = Int.ofNat (x + y) - Int.ofNat y := fun x y => by
                  change Int.ofNat x = (Int.ofNat x + Int.ofNat y) - Int.ofNat y
                  exact (int_add_sub_cancel (Int.ofNat x) (Int.ofNat y)).symm
                exact hsub_nat _ _
    · rw [hloop] at hdc
      have hp : p = [0] := (Option.some.inj hdc).symm
      rw [hp]
      have hzero : countColoringsList k vs es = 0 := by
        unfold countColoringsList
        have hcongr : sumAssigns k vs (fun c => if isProperEdges es c then 1 else 0) (fun _ => 0) =
            sumAssigns k vs (fun _ => 0) (fun _ => 0) := by
          apply sumAssigns_congr_valid k vs hnd
          intro a _
          rw [isProperEdges_false_of_selfLoop es hloop a]; rfl
        have hz0 : sumAssigns k vs (fun _ => 0) (fun _ => 0) = sumAssigns k vs (fun _ => 0 * 1) (fun _ => 0) := rfl
        rw [hcongr, hz0, sumAssigns_mul, Nat.zero_mul]
      rw [hzero]
      change 0 = 0 + Int.ofNat k * 0
      rw [int_mul_zero, int_add_zero]

theorem p10_colorings_exact (k : Nat) :
    Int.ofNat (countColoringsList k (List.range 10) edgesFromAdj10) = petersenPoly (Int.ofNat k) :=
  dcPolyOpt_sound 50 (List.range 10) edgesFromAdj10 petersenCoeffs k rfl rfl rfl

private theorem petersenFactored_all (t : Int) :
    petersenPoly t = petersenFactoredEval t := by
  have heq : petersenCoeffs = petersenFromFactoredCoeffs := by decide
  unfold petersenPoly
  rw [heq]
  unfold petersenFromFactoredCoeffs
  rw [evalHorner_polyMulZ, evalHorner_polyMulZ, evalHorner_polyMulZ]
  have hf0 : evalHorner [0, 1] t = t := by
    change 0 + t * (1 + t * 0) = t
    rw [int_mul_zero, int_add_zero, int_mul_comm t 1, int_one_mul, int_zero_add]
  have hf1 : evalHorner [-1, 1] t = t - 1 := by
    change (-1) + t * (1 + t * 0) = t - 1
    rw [int_mul_zero, int_add_zero, int_mul_comm t 1, int_one_mul, int_add_comm, int_sub_eq_add_neg]
  have hf2 : evalHorner [-2, 1] t = t - 2 := by
    change (-2) + t * (1 + t * 0) = t - 2
    rw [int_mul_zero, int_add_zero, int_mul_comm t 1, int_one_mul, int_add_comm, int_sub_eq_add_neg]
  have htail : evalHorner [-352, 775, -814, 529, -230, 67, -12, 1] t =
      (t * (t * (t * (t * (t * (t * (t - 12) + 67) - 230) + 529) - 814) + 775) - 352) := by
    change (-352) + t * (775 + t * ((-814) + t * (529 + t * ((-230) + t * (67 + t * ((-12) + t * (1 + t * 0))))))) = _
    rw [int_mul_zero, int_add_zero, int_mul_comm t 1, int_one_mul]
    rw [int_add_comm (-12) t, ← int_sub_eq_add_neg]
    rw [int_add_comm (-230) _, ← int_sub_eq_add_neg]
    rw [int_add_comm (-814) _, ← int_sub_eq_add_neg]
    rw [int_add_comm (-352) _, ← int_sub_eq_add_neg]
    rw [int_add_comm 67 _, int_add_comm 529 _, int_add_comm 775 _]
  rw [hf0, hf1, hf2, htail]
  unfold petersenFactoredEval
  rw [int_mul_assoc, int_mul_assoc]

theorem p10_chrom_poly_algebraic_match :
    edgesFromAdj10 = (List.range 15).map p10Edge ∧
    countBoolTree (fun m => !hasEdgeInSubset m) 10 0 = 76 ∧
    petersenFromStirlingCoeffs = petersenCoeffs ∧
    petersenFromFactoredCoeffs = petersenCoeffs ∧
    (∀ t : Int, petersenPoly t = petersenFactoredEval t) ∧
    (∀ k : Nat, Int.ofNat (countColoringsList k (List.range 10) edgesFromAdj10) = petersenPoly (Int.ofNat k)) :=
  ⟨by decide, by decide, by decide, by decide, petersenFactored_all, p10_colorings_exact⟩

def targetN : Nat := 7349018265530947712856
def targetQ : Nat := 61241818879424564273

theorem p10_chrom_eval_witnesses :
    countColoringsList 0 (List.range 10) edgesFromAdj10 = 0 ∧
    countColoringsList 1 (List.range 10) edgesFromAdj10 = 0 ∧
    countColoringsList 2 (List.range 10) edgesFromAdj10 = 0 ∧
    countColoringsList 3 (List.range 10) edgesFromAdj10 = 120 ∧
    petersenPoly 3 = 120 ∧
    petersenPoly 4 = 12960 ∧
    petersenPoly 5 = 332880 ∧
    petersenPoly 6 = 3868080 ∧
    petersenPoly 155 < Int.ofNat targetN ∧
    Int.ofNat targetN < petersenPoly 156 ∧
    petersenPoly (-152) < Int.ofNat targetN ∧
    Int.ofNat targetN < petersenPoly (-153) := by
  refine ⟨Int.ofNat.inj (p10_colorings_exact 0), Int.ofNat.inj (p10_colorings_exact 1),
    Int.ofNat.inj (p10_colorings_exact 2), Int.ofNat.inj (p10_colorings_exact 3), ?_⟩
  decide

private def petersenQuot120 (r : Fin 120) : Int := petersenPoly (Int.ofNat r.val) / 120

private theorem petersen_mod120_fin120 :
    ∀ r : Fin 120, petersenPoly (Int.ofNat r.val) = 120 * petersenQuot120 r := by
  decide

theorem p10_chrom_div_120 (t : Int) : ∃ m : Int, petersenPoly t = 120 * m := by
  rcases int_split_mod 120 (by decide) t with ⟨q, r, ht⟩
  rcases evalHorner_shift_120 petersenCoeffs q (Int.ofNat r.val) with ⟨m, hm⟩
  refine ⟨m + petersenQuot120 r, ?_⟩
  change evalHorner petersenCoeffs t = _
  have h120 : (Int.ofNat 120 : Int) = 120 := rfl
  rw [h120] at ht
  have hmod : evalHorner petersenCoeffs (Int.ofNat r.val) = 120 * petersenQuot120 r :=
    petersen_mod120_fin120 r
  rw [ht, hm, hmod, int_mul_add]

theorem p10_target_n_mod120_and_impossible :
    targetN = 120 * targetQ + 96 ∧
    (∀ t : Int, petersenPoly t ≠ Int.ofNat targetN) := by
  refine ⟨by decide, ?_⟩
  intro t heq
  rcases p10_chrom_div_120 t with ⟨m, hm⟩
  rw [heq] at hm
  cases m with
  | ofNat k =>
    have hnat : targetN = 120 * k := Int.ofNat.inj hm
    rcases Nat.le_total k targetQ with hle | hge
    · have hmul : 120 * k ≤ 120 * targetQ := nat_mul_le_mul_left 120 hle
      have hlt : 120 * targetQ < targetN := by decide
      have hcontra : targetN < targetN := Nat.lt_of_le_of_lt (by rw [← hnat] at hmul; exact hmul) hlt
      exact Nat.lt_irrefl targetN hcontra
    · have hq_lt : targetQ < k ∨ targetQ = k := by
        rcases nat_exists_add_of_le hge with ⟨d, hd⟩
        cases d with
        | zero => exact Or.inr (by rw [hd, Nat.add_zero])
        | succ d' =>
          refine Or.inl ?_
          rw [hd]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self targetQ) (Nat.succ_le_succ (Nat.le_add_right targetQ d'))
      cases hq_lt with
      | inl hlt =>
        have hsucc : targetQ + 1 ≤ k := hlt
        have hmul : 120 * (targetQ + 1) ≤ 120 * k := nat_mul_le_mul_left 120 hsucc
        have hgt : targetN < 120 * (targetQ + 1) := by decide
        have hcontra : targetN < targetN := Nat.lt_of_lt_of_le hgt (by rw [hnat]; exact hmul)
        exact Nat.lt_irrefl targetN hcontra
      | inr heqQ =>
        have hfalse : targetN = 120 * targetQ := by rw [hnat, heqQ]
        have hne : targetN ≠ 120 * targetQ := by decide
        exact hne hfalse
  | negSucc k =>
    have hmul : Int.ofNat targetN = Int.negOfNat (120 * (k + 1)) := hm
    have hk : 120 * (k + 1) = (120 * k + 119) + 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [hk] at hmul
    exact Int.noConfusion hmul

-- Explicit 6 perfect matchings for primal chi'_f(P_10) <= 3
def perfectMatchingsP10 : List (List Nat) :=
  [ [0, 4, 8, 10, 12],
    [1, 3, 7, 11, 12],
    [0, 5, 7, 9, 13],
    [2, 4, 6, 11, 13],
    [2, 3, 8, 9, 14],
    [1, 5, 6, 10, 14] ]

def matchingVertices : List Nat → List Nat
  | [] => []
  | e :: es =>
    let (u, v) := p10Edge e
    u :: v :: matchingVertices es

def allLtNat (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt x n && allLtNat n xs

def isValidMatchingP10 (es : List Nat) : Bool :=
  allLtNat 15 es && noDupNat (matchingVertices es)

def edgeCoverCount (e : Nat) : Nat :=
  perfectMatchingsP10.foldl (fun acc pm => if hasMemNat e pm then acc + 1 else acc) 0

theorem p10_six_perfect_matchings_valid_and_cover_twice :
    perfectMatchingsP10.length = 6 ∧
    perfectMatchingsP10.all (fun pm => pm.length == 5 && isValidMatchingP10 pm) = true ∧
    (List.range 15).all (fun e => edgeCoverCount e == 2) = true := by
  decide

private def eraseFirstNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseFirstNat x ys

private theorem hasMemNat_eq_of_mem_erase {x z : Nat} (xs : List Nat)
    (hx : hasMemNat x (eraseFirstNat z xs) = true) : hasMemNat x xs = true := by
  induction xs with
  | nil => exact hx
  | cons y ys ih =>
    change hasMemNat x (if z == y then ys else y :: eraseFirstNat z ys) = true at hx
    cases hz : (z == y)
    · rw [hz] at hx
      change (if x == y then true else hasMemNat x (eraseFirstNat z ys)) = true at hx
      change (if x == y then true else hasMemNat x ys) = true
      cases hxy : (x == y)
      · exact ih (by rw [hxy] at hx; exact hx)
      · rfl
    · rw [hz] at hx
      change (if x == y then true else hasMemNat x ys) = true
      cases hxy : (x == y)
      · exact hx
      · rfl

private theorem noDupNat_eraseFirst {z : Nat} (xs : List Nat) (hnd : noDupNat xs = true) :
    noDupNat (eraseFirstNat z xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hny : (!hasMemNat y ys) = true := Bool_and_left hnd
    have hys : noDupNat ys = true := Bool_and_right hnd
    change noDupNat (if z == y then ys else y :: eraseFirstNat z ys) = true
    cases hz : (z == y)
    · change (!hasMemNat y (eraseFirstNat z ys) && noDupNat (eraseFirstNat z ys)) = true
      have hsub : (!hasMemNat y (eraseFirstNat z ys)) = true := by
        cases hm : hasMemNat y (eraseFirstNat z ys)
        · rfl
        · have hm2 := hasMemNat_eq_of_mem_erase ys hm
          rw [hm2] at hny
          exact False.elim (Bool.noConfusion hny)
      rw [hsub, ih hys]; rfl
    · exact hys

private theorem allLtNat_eraseFirst {n z : Nat} (xs : List Nat) (hlt : allLtNat n xs = true) :
    allLtNat n (eraseFirstNat z xs) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : Nat.blt y n = true := Bool_and_left hlt
    have hys : allLtNat n ys = true := Bool_and_right hlt
    change allLtNat n (if z == y then ys else y :: eraseFirstNat z ys) = true
    cases hz : (z == y)
    · change (Nat.blt y n && allLtNat n (eraseFirstNat z ys)) = true
      rw [hy, ih hys]; rfl
    · exact hys

private theorem length_le_eraseFirst_succ (x : Nat) (xs : List Nat) :
    xs.length ≤ (eraseFirstNat x xs).length + 1 := by
  induction xs with
  | nil => exact Nat.le_succ 0
  | cons y ys ih =>
    change ys.length + 1 ≤ (if x == y then ys else y :: eraseFirstNat x ys).length + 1
    cases hx : (x == y)
    · change ys.length + 1 ≤ (eraseFirstNat x ys).length + 1 + 1
      exact Nat.succ_le_succ ih
    · exact Nat.le_refl _

private theorem not_hasMem_eraseFirst_of_noDup {x : Nat} (xs : List Nat) (hnd : noDupNat xs = true) :
    hasMemNat x (eraseFirstNat x xs) = false := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hny : (!hasMemNat y ys) = true := Bool_and_left hnd
    have hys : noDupNat ys = true := Bool_and_right hnd
    change hasMemNat x (if x == y then ys else y :: eraseFirstNat x ys) = false
    cases hxy : (x == y)
    · change (if x == y then true else hasMemNat x (eraseFirstNat x ys)) = false
      rw [hxy]
      exact ih hys
    · have heq : x = y := Nat.eq_of_beq_eq_true hxy
      rw [heq]
      have hif : (if true = true then ys else y :: eraseFirstNat y ys) = ys := rfl
      rw [hif]
      cases hm : hasMemNat y ys
      · rfl
      · rw [hm] at hny; exact False.elim (Bool.noConfusion hny)

private theorem allLtNat_of_allLt_succ_not_mem {n : Nat} (xs : List Nat)
    (hlt : allLtNat (n + 1) xs = true) (hnm : hasMemNat n xs = false) :
    allLtNat n xs = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : Nat.blt y (n + 1) = true := Bool_and_left hlt
    have hys : allLtNat (n + 1) ys = true := Bool_and_right hlt
    change (if n == y then true else hasMemNat n ys) = false at hnm
    cases hny : (n == y)
    · rw [hny] at hnm
      have hlt_yn1 : y < n + 1 := nat_blt_lt hy
      have hne : n ≠ y := fun heq => by
        have hb : (n == y) = true := by rw [heq]; exact nat_beq_self y
        rw [hb] at hny
        exact Bool.noConfusion hny
      have hlt_yn : y < n := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt_yn1) with h1 | h2
        · exact h1
        · exact False.elim (hne h2.symm)
      change (Nat.blt y n && allLtNat n ys) = true
      rw [nat_lt_blt hlt_yn, ih hys hnm]; rfl
    · rw [hny] at hnm; exact False.elim (Bool.noConfusion hnm)

private theorem nat_pigeonhole_noDup (n : Nat) :
    ∀ xs : List Nat, noDupNat xs = true → allLtNat n xs = true → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons y _ =>
      have hy : Nat.blt y 0 = true := Bool_and_left hlt
      exact False.elim (Nat.not_lt_zero y (nat_blt_lt hy))
  | succ k ih =>
    intro xs hnd hlt
    let ys := eraseFirstNat k xs
    have hnd_y : noDupNat ys = true := noDupNat_eraseFirst xs hnd
    have hlt_y1 : allLtNat (k + 1) ys = true := allLtNat_eraseFirst xs hlt
    have hnm_y : hasMemNat k ys = false := not_hasMem_eraseFirst_of_noDup xs hnd
    have hlt_y : allLtNat k ys = true := allLtNat_of_allLt_succ_not_mem ys hlt_y1 hnm_y
    have hlen_y : ys.length ≤ k := ih ys hnd_y hlt_y
    exact Nat.le_trans (length_le_eraseFirst_succ k xs) (Nat.succ_le_succ hlen_y)

private theorem matchingVertices_length (es : List Nat) :
    (matchingVertices es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons _ rest ih =>
    change (matchingVertices rest).length + 2 = 2 * (rest.length + 1)
    rw [ih, Nat.mul_add, Nat.mul_one]

private theorem p10Edge_endpoints_lt_10 : ∀ e : Fin 15, (p10Edge e.val).1 < 10 ∧ (p10Edge e.val).2 < 10 := by
  decide

private theorem matchingVertices_allLt_10 (es : List Nat) (hes : allLtNat 15 es = true) :
    allLtNat 10 (matchingVertices es) = true := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he : Nat.blt e 15 = true := Bool_and_left hes
    have hrest : allLtNat 15 rest = true := Bool_and_right hes
    have hlt15 : e < 15 := nat_blt_lt he
    have huv := p10Edge_endpoints_lt_10 ⟨e, hlt15⟩
    change (Nat.blt (p10Edge e).1 10 && (Nat.blt (p10Edge e).2 10 && allLtNat 10 (matchingVertices rest))) = true
    rw [nat_lt_blt huv.1, nat_lt_blt huv.2, ih hrest]
    rfl

/-- Structural dual certificate: every valid matching on `P_10` has `<= 5` edges, so uniform `y_e = 1/5` is dual-feasible with sum `15/5 = 3`. -/
theorem p10_matching_size_le_five (es : List Nat) (hm : isValidMatchingP10 es = true) :
    es.length ≤ 5 := by
  have hes : allLtNat 15 es = true := Bool_and_left hm
  have hnd : noDupNat (matchingVertices es) = true := Bool_and_right hm
  have hlt10 : allLtNat 10 (matchingVertices es) = true := matchingVertices_allLt_10 es hes
  have hlen : (matchingVertices es).length ≤ 10 := nat_pigeonhole_noDup 10 (matchingVertices es) hnd hlt10
  rw [matchingVertices_length] at hlen
  cases Nat.le_total es.length 5 with
  | inl hle => exact hle
  | inr hge =>
    rcases nat_exists_add_of_le hge with ⟨d, hd⟩
    cases d with
    | zero => rw [hd, Nat.add_zero]; exact Nat.le_refl 5
    | succ d' =>
      have hbad : 10 + (2 * d' + 2) ≤ 10 := by
        have hlen2 := hlen
        rw [hd, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hlen2
        exact hlen2
      have hlt_bad : 10 < 10 + (2 * d' + 2) := by
        rw [← Nat.add_assoc 10 (2 * d') 2]
        change 10 < (10 + 2 * d' + 1) + 1
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 10)
          (Nat.succ_le_succ (Nat.le_add_right 10 (2 * d' + 1)))
      exact False.elim (Nat.lt_irrefl 10 (Nat.lt_of_lt_of_le hlt_bad hbad))

-- Exhaustive 3-edge-coloring impossibility + explicit 4-edge-coloring witness
def isProper3Prop (c : Nat → Nat) : Prop :=
  (∀ e : Nat, e < 15 → c e < 3) ∧
  (∀ e1 e2 : Nat, e1 < 15 → e2 < 15 → e1 < e2 → edgesShareVertex e1 e2 = true → c e1 ≠ c e2)

def invPerm3 (c0 c1 x : Nat) : Nat :=
  if x == c0 then 0 else if x == c1 then 1 else 2

private theorem invPerm3_lt (c0 c1 x : Nat) : invPerm3 c0 c1 x < 3 := by
  unfold invPerm3
  cases (x == c0) <;> cases (x == c1) <;> decide

private theorem invPerm3_inj :
    ∀ c0 c1 c2 : Nat, c0 < 3 → c1 < 3 → c2 < 3 →
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      ∀ x y : Nat, x < 3 → y < 3 → x ≠ y → invPerm3 c0 c1 x ≠ invPerm3 c0 c1 y := by
  intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 x y hx hy hxy
  have hfin : ∀ a0 a1 a2 ax ay : Fin 3,
      a0.val ≠ a1.val → a0.val ≠ a2.val → a1.val ≠ a2.val → ax.val ≠ ay.val →
      invPerm3 a0.val a1.val ax.val ≠ invPerm3 a0.val a1.val ay.val := by
    decide
  exact hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ ⟨c2, hc2⟩ ⟨x, hx⟩ ⟨y, hy⟩ h01 h02 h12 hxy

private theorem invPerm3_bases :
    ∀ c0 c1 c2 : Nat, c0 < 3 → c1 < 3 → c2 < 3 →
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      invPerm3 c0 c1 c0 = 0 ∧ invPerm3 c0 c1 c1 = 1 ∧ invPerm3 c0 c1 c2 = 2 := by
  intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12
  have hfin : ∀ a0 a1 a2 : Fin 3,
      a0.val ≠ a1.val → a0.val ≠ a2.val → a1.val ≠ a2.val →
      invPerm3 a0.val a1.val a0.val = 0 ∧
      invPerm3 a0.val a1.val a1.val = 1 ∧
      invPerm3 a0.val a1.val a2.val = 2 := by
    decide
  exact hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ ⟨c2, hc2⟩ h01 h02 h12

def canAssignStep (pos col : Nat) (assign : Nat → Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let okHere := if edgesShareVertex k pos then assign k != col else true
    okHere && canAssignStep pos col assign k

def canAssignEdge (pos col : Nat) (assign : Nat → Nat) : Bool :=
  canAssignStep pos col assign pos

def setEdge (pos col : Nat) (assign : Nat → Nat) : Nat → Nat :=
  fun e => if e == pos then col else assign e

def dfs3Fuel : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | fuel + 1, pos, assign =>
    (canAssignEdge pos 0 assign && dfs3Fuel fuel (pos + 1) (setEdge pos 0 assign)) ||
    (canAssignEdge pos 1 assign && dfs3Fuel fuel (pos + 1) (setEdge pos 1 assign)) ||
    (canAssignEdge pos 2 assign && dfs3Fuel fuel (pos + 1) (setEdge pos 2 assign))

def baseAssign3 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

private theorem dfs3_canon_false : dfs3Fuel 12 3 baseAssign3 = false := rfl

private theorem canAssignStep_of_agree (pos : Nat) (c assign : Nat → Nat)
    (hproper : isProper3Prop c) (hpos : pos < 15)
    (hagree : ∀ e : Nat, e < pos → assign e = c e) :
    ∀ k : Nat, k ≤ pos → canAssignStep pos (c pos) assign k = true := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_le : m ≤ pos := Nat.le_trans (Nat.le_succ m) hk
    have hm_lt : m < pos := hk
    have ih' := ih hm_le
    unfold canAssignStep
    apply Bool_and_true _ ih'
    cases hshare : edgesShareVertex m pos
    · change (if false = true then assign m != c pos else true) = true
      rfl
    · have hm15 : m < 15 := Nat.lt_trans hm_lt hpos
      have hne : c m ≠ c pos := hproper.2 m pos hm15 hpos hm_lt hshare
      have hassign : assign m = c m := hagree m hm_lt
      have hok : (assign m != c pos) = true := by
        rw [hassign]
        exact nat_bne_true_of_ne hne
      change (if true = true then assign m != c pos else true) = true
      rw [hok]
      rfl

private theorem setEdge_agree (pos col : Nat) (assign c : Nat → Nat)
    (hagree : ∀ e : Nat, e < pos → assign e = c e) (hcol : col = c pos) :
    ∀ e : Nat, e < pos + 1 → setEdge pos col assign e = c e := by
  intro e he
  unfold setEdge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hlt | heq
  · have hne : (e == pos) = false := by
      cases hbeq : (e == pos)
      · rfl
      · exact False.elim (Nat.lt_irrefl pos (by rw [Nat.eq_of_beq_eq_true hbeq] at hlt; exact hlt))
    change (if e == pos then col else assign e) = c e
    rw [hne]
    exact hagree e hlt
  · rw [heq, hcol]
    change (if pos == pos then c pos else assign pos) = c pos
    rw [nat_beq_self pos]
    rfl

private theorem dfs3Fuel_sound (c : Nat → Nat) (hproper : isProper3Prop c)
    (fuel pos : Nat) (hsum : fuel + pos = 15) (assign : Nat → Nat)
    (hagree : ∀ e : Nat, e < pos → assign e = c e) :
    dfs3Fuel fuel pos assign = true := by
  induction fuel generalizing pos assign with
  | zero => rfl
  | succ f ih =>
    have hpos : pos < 15 := by
      rw [← hsum, Nat.add_assoc f 1 pos, Nat.add_comm 1 pos, ← Nat.add_assoc f pos 1, Nat.add_comm f pos]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self pos) (Nat.succ_le_succ (Nat.le_add_right pos f))
    have hsum' : f + (pos + 1) = 15 := by
      rw [← hsum, Nat.add_assoc f 1 pos, Nat.add_comm 1 pos, ← Nat.add_assoc f pos 1]
    have hcan : canAssignEdge pos (c pos) assign = true :=
      canAssignStep_of_agree pos c assign hproper hpos hagree pos (Nat.le_refl pos)
    have hnext : dfs3Fuel f (pos + 1) (setEdge pos (c pos) assign) = true :=
      ih (pos + 1) hsum' (setEdge pos (c pos) assign) (setEdge_agree pos (c pos) assign c hagree rfl)
    have hbranch : (canAssignEdge pos (c pos) assign && dfs3Fuel f (pos + 1) (setEdge pos (c pos) assign)) = true :=
      Bool_and_true hcan hnext
    have hc_lt : c pos < 3 := hproper.1 pos hpos
    unfold dfs3Fuel
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc_lt) with hlt2 | hc2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | hc1
      · have hc0 : c pos = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hlt1)
        rw [hc0] at hbranch
        exact Bool_or_true_left (Bool_or_true_left hbranch)
      · rw [hc1] at hbranch
        exact Bool_or_true_left (Bool_or_true_right hbranch)
    · rw [hc2] at hbranch
      exact Bool_or_true_right hbranch

theorem p10_no_three_edge_coloring (c : Nat → Nat) : ¬ isProper3Prop c := by
  intro hproper
  have h0 : c 0 < 3 := hproper.1 0 (by decide)
  have h1 : c 1 < 3 := hproper.1 1 (by decide)
  have h2 : c 2 < 3 := hproper.1 2 (by decide)
  have h01 : c 0 ≠ c 1 := hproper.2 0 1 (by decide) (by decide) (by decide) (by decide)
  have h02 : c 0 ≠ c 2 := hproper.2 0 2 (by decide) (by decide) (by decide) (by decide)
  have h12 : c 1 ≠ c 2 := hproper.2 1 2 (by decide) (by decide) (by decide) (by decide)
  let c' : Nat → Nat := fun e => invPerm3 (c 0) (c 1) (c e)
  have hproper' : isProper3Prop c' := by
    refine ⟨fun e _ => invPerm3_lt (c 0) (c 1) (c e), ?_⟩
    intro e1 e2 he1 he2 hlt hsh
    exact invPerm3_inj (c 0) (c 1) (c 2) h0 h1 h2 h01 h02 h12
      (c e1) (c e2) (hproper.1 e1 he1) (hproper.1 e2 he2) (hproper.2 e1 e2 he1 he2 hlt hsh)
  have hbases := invPerm3_bases (c 0) (c 1) (c 2) h0 h1 h2 h01 h02 h12
  have hagree : ∀ e : Nat, e < 3 → baseAssign3 e = c' e := by
    intro e he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hlt2 | he2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | he1
      · have he0 : e = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hlt1)
        rw [he0]; exact hbases.1.symm
      · rw [he1]; exact hbases.2.1.symm
    · rw [he2]; exact hbases.2.2.symm
  have htrue : dfs3Fuel 12 3 baseAssign3 = true :=
    dfs3Fuel_sound c' hproper' 12 3 rfl baseAssign3 hagree
  rw [dfs3_canon_false] at htrue
  exact Bool.noConfusion htrue

def p10Witness4 : List Nat := [0, 1, 2, 0, 1, 3, 0, 2, 3, 2, 3, 1, 1, 2, 3]

def listGetNat : Nat → List Nat → Nat
  | _, [] => 99
  | 0, x :: _ => x
  | k + 1, _ :: xs => listGetNat k xs

def isProperEdgeColoring (k : Nat) (cols : List Nat) : Bool :=
  cols.length == 15 &&
  cols.all (fun c => Nat.blt c k) &&
  (List.range 15).all fun e1 =>
    (List.range 15).all fun e2 =>
      !(Nat.blt e1 e2 && edgesShareVertex e1 e2) || (listGetNat e1 cols != listGetNat e2 cols)

-- Arbitrary-graph 1-cochain cycle peeling invariance & P_10 C_5 blossom gap
def cyclePairSum (f : Nat → Nat → Int) (start : Nat) : List Nat → Int
  | [] => 0
  | [x] => f x start
  | x :: y :: rest => f x y + cyclePairSum f start (y :: rest)

def cycleSum (f : Nat → Nat → Int) : List Nat → Int
  | [] => 0
  | x :: rest => cyclePairSum f x (x :: rest)

def peelWeight (h : Nat → Int) (w : Nat → Nat → Int) (u v : Nat) : Int :=
  w u v - (h u - h v)

private theorem cyclePairSum_coboundary (h : Nat → Int) (start v : Nat) (vs : List Nat) :
    cyclePairSum (fun a b => h a - h b) start (v :: vs) = h v - h start := by
  induction vs generalizing v with
  | nil => rfl
  | cons y ys ih =>
    change (h v - h y) + cyclePairSum (fun a b => h a - h b) start (y :: ys) = h v - h start
    rw [ih y]
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    rw [int_add_assoc (h v) (-h y) (h y + -h start)]
    rw [← int_add_assoc (-h y) (h y) (-h start), int_add_left_neg (h y), int_zero_add]

private theorem cyclePairSum_sub (f g : Nat → Nat → Int) (start : Nat) (vs : List Nat) :
    cyclePairSum (fun u v => f u v - g u v) start vs =
      cyclePairSum f start vs - cyclePairSum g start vs := by
  induction vs with
  | nil => change 0 = 0 - 0; rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (f x y - g x y) + cyclePairSum (fun u v => f u v - g u v) start (y :: ys) =
        (f x y + cyclePairSum f start (y :: ys)) - (g x y + cyclePairSum g start (y :: ys))
      rw [ih]
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
      rw [int_add_assoc (f x y) (-g x y), int_add_left_comm (-g x y) (cyclePairSum f start (y :: ys)) (-cyclePairSum g start (y :: ys))]
      rw [← int_add_assoc (f x y) (cyclePairSum f start (y :: ys)) _]

private theorem cycleSum_peel_invariant (h : Nat → Int) (w : Nat → Nat → Int) (vs : List Nat) :
    cycleSum (peelWeight h w) vs = cycleSum w vs := by
  cases vs with
  | nil => rfl
  | cons x xs =>
    change cyclePairSum (fun u v => w u v - (h u - h v)) x (x :: xs) = cyclePairSum w x (x :: xs)
    rw [cyclePairSum_sub w (fun a b => h a - h b) x (x :: xs), cyclePairSum_coboundary]
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_comm (h x) (-h x), int_add_left_neg, int_neg_zero, int_add_zero]

def c5MatchingMaxLe2 : Bool :=
  (List.range 32).all fun mask =>
    let b0 := (mask / 1) % 2 == 1
    let b1 := (mask / 2) % 2 == 1
    let b2 := (mask / 4) % 2 == 1
    let b3 := (mask / 8) % 2 == 1
    let b4 := (mask / 16) % 2 == 1
    let ok := !(b0 && b1) && !(b1 && b2) && !(b2 && b3) && !(b3 && b4) && !(b4 && b0)
    let cnt := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0)
    !ok || (cnt ≤ 2)

theorem p10_cochain_peeling_cycle_invariant :
    (∀ (h : Nat → Int) (w : Nat → Nat → Int) (vs : List Nat),
      cycleSum (peelWeight h w) vs = cycleSum w vs) ∧
    (∀ (h : Nat → Int) (v0 v1 v2 v3 v4 : Nat),
      isFiveCycle v0 v1 v2 v3 v4 = true →
      cycleSum (peelWeight h (fun _ _ => 1)) [v0, v1, v2, v3, v4] = 5) ∧
    c5MatchingMaxLe2 = true := by
  refine ⟨cycleSum_peel_invariant, ?_, by decide⟩
  intro h v0 v1 v2 v3 v4 _
  rw [cycleSum_peel_invariant]
  rfl

-- Real primal/dual fractional edge-coloring LP duality on P_10 (chi'_f = 3 < 4 = chi')
private theorem nat_mul_lt_cancel_5 {a b : Nat} (h : 5 * a ≤ 5 * b) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    have hc : ¬ (b < a) := by
      intro hlt
      rcases nat_exists_add_of_le (Nat.succ_le_of_lt hlt) with ⟨d, hd⟩
      have hgt : 5 * b < 5 * a := by
        have hd2 : a = b + (1 + d) := by rw [hd, Nat.succ_eq_add_one, Nat.add_assoc]
        rw [hd2, Nat.mul_add, Nat.mul_add]
        have hpos : 0 < 5 * 1 + 5 * d := by
          have h1 : 5 * 1 = 5 := Nat.mul_one 5
          rw [h1]
          exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 (5 * d))
        exact Nat.lt_add_of_pos_right hpos
      exact Nat.not_le_of_lt hgt h
    exact Nat.le_of_not_lt hc

def edgeCoverWeightSum (ms : List (List Nat)) (w : List Nat) (e : Nat) : Nat :=
  match ms, w with
  | m :: ms', c :: ws' => (if hasMemNat e m then c else 0) + edgeCoverWeightSum ms' ws' e
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0

def allValidMatchings : List (List Nat) → Bool
  | [] => true
  | m :: ms => isValidMatchingP10 m && allValidMatchings ms

def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

private theorem sumRangeNat_eq_one_bound (x : Nat) : ∀ n : Nat,
    sumRangeNat n (fun e => if e == x then 1 else 0) = (if Nat.blt x n then 1 else 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeNat k (fun e => if e == x then 1 else 0) + (if k == x then 1 else 0) = if Nat.blt x (k + 1) then 1 else 0
    rw [ih]
    cases Nat.lt_trichotomy x k with
    | inl hlt =>
      have hk1 : Nat.blt x k = true := nat_lt_blt hlt
      have hk2 : Nat.blt x (k + 1) = true := nat_lt_blt (Nat.lt_trans hlt (Nat.lt_succ_self k))
      have hne : (k == x) = false := by
        cases h : (k == x)
        · rfl
        · rw [Nat.eq_of_beq_eq_true h] at hlt; exact False.elim (Nat.lt_irrefl x hlt)
      rw [hk1, hk2, hne]; rfl
    | inr hor =>
      cases hor with
      | inl heq =>
        have hk1 : Nat.blt x k = false := by
          rw [heq]; cases h : Nat.blt k k
          · rfl
          · exact False.elim (Nat.lt_irrefl k (nat_blt_lt h))
        have hk2 : Nat.blt x (k + 1) = true := by rw [heq]; exact nat_lt_blt (Nat.lt_succ_self k)
        have hkeq : (k == x) = true := by rw [heq]; exact nat_beq_self k
        rw [hk1, hk2, hkeq]; rfl
      | inr hgt =>
        have hk1 : Nat.blt x k = false := by
          cases h : Nat.blt x k
          · rfl
          · exact False.elim (Nat.lt_asymm hgt (nat_blt_lt h))
        have hlt2 : ¬ (x < k + 1) := fun h => Nat.not_lt_of_le (Nat.le_of_lt_succ h) hgt
        have hk2 : Nat.blt x (k + 1) = false := by
          cases h : Nat.blt x (k + 1)
          · rfl
          · exact False.elim (hlt2 (nat_blt_lt h))
        have hne : (k == x) = false := by
          cases h : (k == x)
          · rfl
          · rw [Nat.eq_of_beq_eq_true h] at hgt; exact False.elim (Nat.lt_irrefl x hgt)
        rw [hk1, hk2, hne]; rfl

private theorem sumRangeNat_one_hasMem_le (n : Nat) (m : List Nat) :
    sumRangeNat n (fun e => if hasMemNat e m then 1 else 0) ≤ m.length := by
  induction m with
  | nil =>
    have hz : sumRangeNat n (fun e => if hasMemNat e [] then 1 else 0) = 0 := by
      induction n with | zero => rfl | succ k ih => change sumRangeNat k _ + 0 = 0; rw [ih]
    rw [hz]; exact Nat.le_refl 0
  | cons x xs ih =>
    have hpt : ∀ e, e < n → (if hasMemNat e (x :: xs) then 1 else 0) ≤
        (if e == x then 1 else 0) + (if hasMemNat e xs then 1 else 0) := by
      intro e _
      change (if (if e == x then true else hasMemNat e xs) then 1 else 0) ≤
        (if e == x then 1 else 0) + (if hasMemNat e xs then 1 else 0)
      cases (e == x)
      · cases (hasMemNat e xs) <;> exact Nat.le_refl _
      · cases (hasMemNat e xs) <;> exact Nat.le_add_right _ _
    have hle1 : sumRangeNat n (fun e => if hasMemNat e (x :: xs) then 1 else 0) ≤
        sumRangeNat n (fun e => if e == x then 1 else 0) + sumRangeNat n (fun e => if hasMemNat e xs then 1 else 0) := by
      rw [← sumRangeNat_add]
      exact sumRangeNat_mono n _ _ hpt
    have hsingle : sumRangeNat n (fun e => if e == x then 1 else 0) ≤ 1 := by
      rw [sumRangeNat_eq_one_bound]
      cases (Nat.blt x n) <;> decide
    have hadd : sumRangeNat n (fun e => if e == x then 1 else 0) + sumRangeNat n (fun e => if hasMemNat e xs then 1 else 0) ≤ 1 + xs.length :=
      Nat.add_le_add hsingle ih
    have hlen : (x :: xs).length = 1 + xs.length := Nat.add_comm xs.length 1
    rw [hlen]
    exact Nat.le_trans hle1 hadd

private theorem edgeCoverWeightSum_upper (ms : List (List Nat)) (w : List Nat)
    (hvalid : allValidMatchings ms = true) :
    sumRangeNat 15 (fun e => edgeCoverWeightSum ms w e) ≤ 5 * sumListNat w := by
  induction ms generalizing w with
  | nil =>
    have hz : sumRangeNat 15 (fun e => edgeCoverWeightSum [] w e) = 0 := by
      have hc : sumRangeNat 15 (fun e => edgeCoverWeightSum [] w e) = sumRangeNat 15 (fun _ => 0) := by
        apply sumRangeNat_congr; intro e _; cases w <;> rfl
      rw [hc, sumRangeNat_const, Nat.mul_zero]
    rw [hz]; exact Nat.zero_le _
  | cons m ms' ih =>
    cases w with
    | nil =>
      have hz : sumRangeNat 15 (fun e => edgeCoverWeightSum (m :: ms') [] e) = 0 := by
        have hc : sumRangeNat 15 (fun e => edgeCoverWeightSum (m :: ms') [] e) = sumRangeNat 15 (fun _ => 0) := by
          apply sumRangeNat_congr; intro e _; rfl
        rw [hc, sumRangeNat_const, Nat.mul_zero]
      rw [hz]; exact Nat.zero_le _
    | cons c ws' =>
      change sumRangeNat 15 (fun e => (if hasMemNat e m then c else 0) + edgeCoverWeightSum ms' ws' e) ≤ 5 * (c + sumListNat ws')
      rw [sumRangeNat_add]
      have hm_valid : isValidMatchingP10 m = true := Bool_and_left hvalid
      have hms_valid : allValidMatchings ms' = true := Bool_and_right hvalid
      have hm_le5 : m.length ≤ 5 := p10_matching_size_le_five m hm_valid
      have hcov_m : sumRangeNat 15 (fun e => if hasMemNat e m then c else 0) =
          c * sumRangeNat 15 (fun e => if hasMemNat e m then 1 else 0) := by
        rw [← sumRangeNat_mul]
        apply sumRangeNat_congr
        intro e _
        cases (hasMemNat e m)
        · change 0 = c * 0; rw [Nat.mul_zero]
        · change c = c * 1; rw [Nat.mul_one]
      have h1 : sumRangeNat 15 (fun e => if hasMemNat e m then c else 0) ≤ 5 * c := by
        rw [hcov_m, Nat.mul_comm 5 c]
        exact nat_mul_le_mul_left c (Nat.le_trans (sumRangeNat_one_hasMem_le 15 m) hm_le5)
      have h2 := ih ws' hms_valid
      rw [Nat.mul_add]
      exact Nat.add_le_add h1 h2

private theorem p10_fractional_cover_dual_lb (ms : List (List Nat)) (w : List Nat) (B : Nat)
    (hvalid : allValidMatchings ms = true)
    (hcov : ∀ e : Nat, e < 15 → B ≤ edgeCoverWeightSum ms w e) :
    3 * B ≤ sumListNat w := by
  have h15 : 15 * B ≤ sumRangeNat 15 (fun e => edgeCoverWeightSum ms w e) := by
    rw [← sumRangeNat_const 15 B]
    exact sumRangeNat_mono 15 _ _ hcov
  have h5 : 5 * (3 * B) ≤ 5 * sumListNat w := by
    have hmul : 5 * (3 * B) = 15 * B := by rw [← nat_mul_assoc]
    rw [hmul]
    exact Nat.le_trans h15 (edgeCoverWeightSum_upper ms w hvalid)
  exact nat_mul_lt_cancel_5 h5

theorem p10_four_coloring_valid_and_gap :
    isProperEdgeColoring 4 p10Witness4 = true ∧
    (∀ c : Nat → Nat, ¬ isProper3Prop c) ∧
    (allValidMatchings perfectMatchingsP10 = true ∧
      sumListNat [1, 1, 1, 1, 1, 1] = 6 ∧
      (∀ e : Fin 15, edgeCoverWeightSum perfectMatchingsP10 [1, 1, 1, 1, 1, 1] e.val = 2)) ∧
    (∀ (ms : List (List Nat)) (w : List Nat) (B : Nat),
      allValidMatchings ms = true →
      (∀ e : Nat, e < 15 → B ≤ edgeCoverWeightSum ms w e) →
      3 * B ≤ sumListNat w) :=
  ⟨by decide, p10_no_three_edge_coloring, by decide, p10_fractional_cover_dual_lb⟩

-- ============================================================================
-- Section 2: `Aquarius` `Z/12Z ≅ Z/3Z × Z/4Z`, Trit, & `Unit-Dials` CRT
-- ============================================================================

def phi12 (x : Nat) : Nat × Nat := (x % 3, x % 4)
def psi12 (p : Nat × Nat) : Nat := (4 * p.1 + 9 * p.2) % 12

theorem aquarius_crt_bijection_12 :
    (∀ x : Fin 12, psi12 (phi12 x.val) = x.val) ∧
    (∀ (r3 : Fin 3) (r4 : Fin 4), phi12 (psi12 (r3.val, r4.val)) = (r3.val, r4.val)) := by
  decide

theorem aquarius_crt_ring_hom_12 :
    phi12 0 = (0, 0) ∧
    phi12 1 = (1, 1) ∧
    (∀ x y : Fin 12,
      phi12 ((x.val + y.val) % 12) = ((phi12 x.val).1 + (phi12 y.val).1 % 3 |> (· % 3), ((phi12 x.val).2 + (phi12 y.val).2) % 4) ∧
      phi12 ((x.val * y.val) % 12) = (((phi12 x.val).1 * (phi12 y.val).1) % 3, ((phi12 x.val).2 * (phi12 y.val).2) % 4) ∧
      phi12 ((12 - x.val) % 12) = ((3 - (phi12 x.val).1) % 3, (4 - (phi12 x.val).2) % 4)) := by
  decide

theorem aquarius_psi12_ring_hom :
    psi12 (0, 0) = 0 ∧
    psi12 (1, 1) = 1 ∧
    (∀ (a1 a2 : Fin 3) (b1 b2 : Fin 4),
      psi12 ((a1.val + a2.val) % 3, (b1.val + b2.val) % 4) = (psi12 (a1.val, b1.val) + psi12 (a2.val, b2.val)) % 12 ∧
      psi12 ((a1.val * a2.val) % 3, (b1.val * b2.val) % 4) = (psi12 (a1.val, b1.val) * psi12 (a2.val, b2.val)) % 12) := by
  decide

def tritUnify (x y : Nat) : Nat := if x == 1 then y else x

def tritLift (x y z : Nat) : Nat × Nat × Nat :=
  (x, y, (z + tritUnify x y) % 3)

def tritLiftInv (x y z : Nat) : Nat × Nat × Nat :=
  (x, y, (z + 3 - tritUnify x y) % 3)

theorem aquarius_unify_and_reversible_lift :
    (∀ x y z : Fin 3,
      tritUnify (tritUnify x.val y.val) z.val = tritUnify x.val (tritUnify y.val z.val) ∧
      tritUnify 1 x.val = x.val ∧
      tritUnify x.val 1 = x.val) ∧
    (∀ x y z : Fin 3,
      let fwd := tritLift x.val y.val z.val
      let rev := tritLiftInv fwd.1 fwd.2.1 fwd.2.2
      rev = (x.val, y.val, z.val)) := by
  decide

def junctionSum (a b : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 1 else 0)

def nandBool (a b : Bool) : Bool := !(a && b)
def norBool (a b : Bool) : Bool := !(a || b)

theorem aquarius_junction_nand_nor :
    (∀ (theta6 : Fin 7), (2 < theta6.val ∧ theta6.val ≤ 4) →
      ∀ a b : Bool, Nat.blt (2 * junctionSum a b) theta6.val = nandBool a b) ∧
    (∀ a b : Bool,
      (if nandBool a b then 2 * junctionSum a b + 1 ≤ 3 else 3 + 1 ≤ 2 * junctionSum a b)) ∧
    (∀ (theta6 : Fin 7), (0 < theta6.val ∧ theta6.val ≤ 2) →
      ∀ a b : Bool, Nat.blt (2 * junctionSum a b) theta6.val = norBool a b) ∧
    (∀ a b : Bool,
      let c := nandBool a b
      let d := nandBool a c
      let e := nandBool b c
      let y := nandBool d e
      let yn := if y then 1 else 0
      y = xor a b ∧ yn + 2 * (if a && b then 1 else 0) = junctionSum a b) := by
  decide

def iterStep {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep F k (F x)

private theorem iterStep_succ {α : Type} (F : α → α) (k : Nat) (x : α) :
    iterStep F (k + 1) x = F (iterStep F k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih => exact ih (F x)

def sumIntSeq (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumIntSeq f k + f k

theorem aquarius_coboundary_telescope {α : Type} (F : α → α) (C : α → Int) (x0 : α) (k : Nat) :
    sumIntSeq (fun i => C (iterStep F (i + 1) x0) - C (iterStep F i x0)) k =
      C (iterStep F k x0) - C x0 := by
  induction k with
  | zero =>
    change 0 = C x0 - C x0
    rw [int_sub_eq_add_neg, int_add_comm, int_add_left_neg]
  | succ m ih =>
    change sumIntSeq (fun i => C (iterStep F (i + 1) x0) - C (iterStep F i x0)) m +
      (C (iterStep F (m + 1) x0) - C (iterStep F m x0)) = C (iterStep F (m + 1) x0) - C x0
    rw [ih]
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    rw [int_add_comm (C (iterStep F m x0)) (-C x0)]
    rw [int_add_assoc (-C x0) (C (iterStep F m x0)) (C (iterStep F (m + 1) x0) + -C (iterStep F m x0))]
    rw [int_add_comm (C (iterStep F (m + 1) x0)) (-C (iterStep F m x0))]
    rw [← int_add_assoc (C (iterStep F m x0)) (-C (iterStep F m x0)) (C (iterStep F (m + 1) x0))]
    rw [int_add_comm (C (iterStep F m x0)) (-C (iterStep F m x0)), int_add_left_neg, int_zero_add]
    rw [int_add_comm]

def phi105 (x : Nat) : Nat × Nat × Nat := (x % 3, x % 5, x % 7)
def psi105 (p : Nat × Nat × Nat) : Nat := (70 * p.1 + 21 * p.2.1 + 15 * p.2.2) % 105

def phi20 (x : Nat) : Nat × Nat := (x % 4, x % 5)
def psi20 (p : Nat × Nat) : Nat := (5 * p.1 + 16 * p.2) % 20

def phi46 (x : Nat) : Nat × Nat := (x % 4, x % 6)
def psi46 (p : Nat × Nat) : Nat := (9 * p.1 + 4 * p.2) % 12

def allBoolTree (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | d + 1, base => allBoolTree f d base && allBoolTree f d (base + 2 ^ d)

private theorem allBoolTree_sound (f : Nat → Bool) (d base : Nat)
    (h : allBoolTree f d base = true) :
    ∀ x : Nat, base ≤ x → x < base + 2 ^ d → f x = true := by
  induction d generalizing base with
  | zero =>
    intro x hlo hhi
    have heq : x = base := by
      have h1 : x < base + 1 := hhi
      exact Nat.le_antisymm (Nat.le_of_lt_succ h1) hlo
    rw [heq]; exact h
  | succ k ih =>
    intro x hlo hhi
    change (allBoolTree f k base && allBoolTree f k (base + 2 ^ k)) = true at h
    have hL := Bool_and_left h
    have hR := Bool_and_right h
    cases Nat.lt_or_ge x (base + 2 ^ k) with
    | inl hlt => exact ih base hL x hlo hlt
    | inr hge =>
      have hhi2 : x < (base + 2 ^ k) + 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
        have hmul2 : 2 ^ k * 2 = 2 ^ k + 2 ^ k := by
          have h1 : 2 ^ k * 2 = 2 ^ k * (1 + 1) := rfl
          rw [h1, Nat.mul_add, Nat.mul_one]
        rw [hpow, hmul2, ← Nat.add_assoc] at hhi
        exact hhi
      exact ih (base + 2 ^ k) hR x hge hhi2

def checkPhi105Pair (x y : Nat) : Bool :=
  if Nat.blt x 105 && Nat.blt y 105 then
    let ax := phi105 x
    let ay := phi105 y
    let ap := phi105 ((x + y) % 105)
    let am := phi105 ((x * y) % 105)
    (ap.1 == (ax.1 + ay.1) % 3) && (ap.2.1 == (ax.2.1 + ay.2.1) % 5) && (ap.2.2 == (ax.2.2 + ay.2.2) % 7) &&
    (am.1 == (ax.1 * ay.1) % 3) && (am.2.1 == (ax.2.1 * ay.2.1) % 5) && (am.2.2 == (ax.2.2 * ay.2.2) % 7)
  else true

private theorem checkPhi105_tree :
    allBoolTree (fun x => allBoolTree (fun y => checkPhi105Pair x y) 7 0) 7 0 = true := by
  decide

private theorem phi105_ring_hom_fin105 (x y : Fin 105) :
    phi105 ((x.val + y.val) % 105) =
      (((phi105 x.val).1 + (phi105 y.val).1) % 3,
       ((phi105 x.val).2.1 + (phi105 y.val).2.1) % 5,
       ((phi105 x.val).2.2 + (phi105 y.val).2.2) % 7) ∧
    phi105 ((x.val * y.val) % 105) =
      (((phi105 x.val).1 * (phi105 y.val).1) % 3,
       ((phi105 x.val).2.1 * (phi105 y.val).2.1) % 5,
       ((phi105 x.val).2.2 * (phi105 y.val).2.2) % 7) := by
  have hx128 : x.val < 0 + 2 ^ 7 := Nat.lt_trans x.isLt (by decide)
  have hy128 : y.val < 0 + 2 ^ 7 := Nat.lt_trans y.isLt (by decide)
  have h1 := allBoolTree_sound _ 7 0 checkPhi105_tree x.val (Nat.zero_le _) hx128
  have h2 := allBoolTree_sound _ 7 0 h1 y.val (Nat.zero_le _) hy128
  unfold checkPhi105Pair at h2
  rw [nat_lt_blt x.isLt, nat_lt_blt y.isLt] at h2
  have hadd1 := Nat.eq_of_beq_eq_true (Bool_and_left (Bool_and_left (Bool_and_left (Bool_and_left (Bool_and_left h2)))))
  have hadd2 := Nat.eq_of_beq_eq_true (Bool_and_right (Bool_and_left (Bool_and_left (Bool_and_left (Bool_and_left h2)))))
  have hadd3 := Nat.eq_of_beq_eq_true (Bool_and_right (Bool_and_left (Bool_and_left (Bool_and_left h2))))
  have hmul1 := Nat.eq_of_beq_eq_true (Bool_and_right (Bool_and_left (Bool_and_left h2)))
  have hmul2 := Nat.eq_of_beq_eq_true (Bool_and_right (Bool_and_left h2))
  have hmul3 := Nat.eq_of_beq_eq_true (Bool_and_right h2)
  exact ⟨Prod.ext hadd1 (Prod.ext hadd2 hadd3), Prod.ext hmul1 (Prod.ext hmul2 hmul3)⟩

theorem unit_dials_sunzi_105_and_qin_20 :
    ((4 : Int) - 3 = 1 ∧ (70 : Int) + 21 + 15 - 105 = 1 ∧ (5 : Int) + 16 - 20 = 1) ∧
    (∀ x : Fin 105, psi105 (phi105 x.val) = x.val) ∧
    (∀ (r3 : Fin 3) (r5 : Fin 5) (r7 : Fin 7), phi105 (psi105 (r3.val, r5.val, r7.val)) = (r3.val, r5.val, r7.val)) ∧
    (∀ x y : Fin 105,
      phi105 ((x.val + y.val) % 105) =
        (((phi105 x.val).1 + (phi105 y.val).1) % 3,
         ((phi105 x.val).2.1 + (phi105 y.val).2.1) % 5,
         ((phi105 x.val).2.2 + (phi105 y.val).2.2) % 7) ∧
      phi105 ((x.val * y.val) % 105) =
        (((phi105 x.val).1 * (phi105 y.val).1) % 3,
         ((phi105 x.val).2.1 * (phi105 y.val).2.1) % 5,
         ((phi105 x.val).2.2 * (phi105 y.val).2.2) % 7)) ∧
    (∀ x : Fin 20, psi20 (phi20 x.val) = x.val) ∧
    (∀ (r4 : Fin 4) (r5 : Fin 5), phi20 (psi20 (r4.val, r5.val)) = (r4.val, r5.val)) ∧
    (∀ a b : Fin 20,
      phi20 ((a.val + b.val) % 20) = (((phi20 a.val).1 + (phi20 b.val).1) % 4, ((phi20 a.val).2 + (phi20 b.val).2) % 5) ∧
      phi20 ((a.val * b.val) % 20) = (((phi20 a.val).1 * (phi20 b.val).1) % 4, ((phi20 a.val).2 * (phi20 b.val).2) % 5)) ∧
    (∀ x : Fin 12, psi46 (phi46 x.val) = x.val) ∧
    (∀ (a : Fin 4) (b : Fin 6),
      (a.val % 2 = b.val % 2 → phi46 (psi46 (a.val, b.val)) = (a.val, b.val)) ∧
      (a.val % 2 ≠ b.val % 2 → ∀ x : Fin 24, phi46 x.val ≠ (a.val, b.val))) :=
  ⟨by decide, by decide, by decide, phi105_ring_hom_fin105, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- Section 3: `Winding` `W10` Monopole Parity, Global Zero, `W8`, `W9`
-- ============================================================================

def edgeCharge : List Bool → Int
  | [] => 0
  | true :: ds => edgeCharge ds + 1
  | false :: ds => edgeCharge ds - 1

def tailCount : List Bool → Nat
  | [] => 0
  | true :: ds => tailCount ds
  | false :: ds => tailCount ds + 1

theorem w10_charge_parity_identity (dirs : List Bool) :
    edgeCharge dirs + 2 * Int.ofNat (tailCount dirs) = Int.ofNat dirs.length := by
  induction dirs with
  | nil => rfl
  | cons b ds ih =>
    cases b
    · change (edgeCharge ds - 1) + 2 * Int.ofNat (tailCount ds + 1) = Int.ofNat (ds.length + 1)
      have h2t : (2 : Int) * Int.ofNat (tailCount ds + 1) = 2 * Int.ofNat (tailCount ds) + 2 := by
        have hs : Int.ofNat (tailCount ds + 1) = Int.ofNat (tailCount ds) + 1 := rfl
        rw [hs, int_mul_add]
        rfl
      rw [h2t, int_sub_eq_add_neg, int_add_assoc (edgeCharge ds) (-1) (2 * Int.ofNat (tailCount ds) + 2)]
      rw [int_add_left_comm (-1) (2 * Int.ofNat (tailCount ds)) 2]
      rw [← int_add_assoc (edgeCharge ds) (2 * Int.ofNat (tailCount ds)) (-1 + 2)]
      rw [ih]
      rfl
    · change (edgeCharge ds + 1) + 2 * Int.ofNat (tailCount ds) = Int.ofNat (ds.length + 1)
      rw [int_add_assoc (edgeCharge ds) 1 (2 * Int.ofNat (tailCount ds)),
          int_add_comm 1 (2 * Int.ofNat (tailCount ds)),
          ← int_add_assoc (edgeCharge ds) (2 * Int.ofNat (tailCount ds)) 1,
          ih]
      rfl

private theorem nat_two_mul_ne_succ (k q : Nat) : 2 * k ≠ 2 * q + 1 := by
  induction k generalizing q with
  | zero =>
    intro h
    have h0 : 0 = 2 * q + 1 := h
    exact Nat.noConfusion h0
  | succ k' ih =>
    intro h
    cases q with
    | zero =>
      have h1 : 2 * k' + 2 = 1 := by
        have hx := h
        rw [Nat.mul_add, Nat.mul_one] at hx
        exact hx
      have h2 : Nat.succ (2 * k' + 1) = 1 := h1
      have h3 : 2 * k' + 1 = 0 := Nat.succ.inj h2
      exact Nat.noConfusion h3
    | succ q' =>
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at h
      exact ih q' (Nat.succ.inj (Nat.succ.inj h))

def isOddNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddNat n

private theorem exists_two_mul_succ_of_isOdd : ∀ n : Nat, isOddNat n = true → ∃ q : Nat, n = 2 * q + 1
  | 0, h => False.elim (Bool.noConfusion h)
  | 1, _ => ⟨0, rfl⟩
  | n + 2, h => by
    rcases exists_two_mul_succ_of_isOdd n h with ⟨q, hq⟩
    refine ⟨q + 1, ?_⟩
    rw [hq, Nat.mul_add, Nat.mul_one]

theorem w10_odd_degree_never_neutral (dirs : List Bool) (hodd : isOddNat dirs.length = true) :
    edgeCharge dirs ≠ 0 := by
  intro hz
  have hid := w10_charge_parity_identity dirs
  rw [hz, int_zero_add] at hid
  have h2t : 2 * tailCount dirs = dirs.length := Int.ofNat.inj hid
  rcases exists_two_mul_succ_of_isOdd dirs.length hodd with ⟨q, hq⟩
  rw [hq] at h2t
  exact nat_two_mul_ne_succ (tailCount dirs) q h2t

def singleEdgeCharge (e : Nat × Nat) (v : Nat) : Int :=
  (if e.1 == v then (1 : Int) else 0) - (if e.2 == v then (1 : Int) else 0)

def vertexCharge (es : List (Nat × Nat)) (v : Nat) : Int :=
  match es with
  | [] => 0
  | e :: rest => singleEdgeCharge e v + vertexCharge rest v

def sumFinInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumFinInt f k + f k

private theorem sumFinInt_add (f g : Nat → Int) (n : Nat) :
    sumFinInt (fun v => f v + g v) n = sumFinInt f n + sumFinInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFinInt (fun v => f v + g v) k + (f k + g k) = (sumFinInt f k + f k) + (sumFinInt g k + g k)
    rw [ih]
    rw [int_add_assoc (sumFinInt f k) (f k) (sumFinInt g k + g k)]
    rw [int_add_assoc (sumFinInt f k) (sumFinInt g k) (f k + g k)]
    apply congrArg (sumFinInt f k + ·)
    rw [int_add_left_comm (f k) (sumFinInt g k) (g k)]

private theorem sumFinInt_sub_rw (f g : Nat → Int) (n : Nat) :
    sumFinInt (fun v => f v - g v) n = sumFinInt f n - sumFinInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFinInt (fun v => f v - g v) k + (f k - g k) = (sumFinInt f k + f k) - (sumFinInt g k + g k)
    rw [ih, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
    rw [int_add_assoc (sumFinInt f k) (-sumFinInt g k) (f k + -g k)]
    rw [int_add_assoc (sumFinInt f k) (f k) (-sumFinInt g k + -g k)]
    apply congrArg (sumFinInt f k + ·)
    rw [int_add_left_comm (-sumFinInt g k) (f k) (-g k)]

private theorem sumFinInt_indicator (x n : Nat) (hx : x < n) :
    sumFinInt (fun v => if x == v then (1 : Int) else 0) n = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ k ih =>
    change sumFinInt (fun v => if x == v then (1 : Int) else 0) k + (if x == k then (1 : Int) else 0) = 1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
    · have hne : (x == k) = false := by
        cases h : (x == k)
        · rfl
        · exact False.elim (Nat.lt_irrefl k (by rw [Nat.eq_of_beq_eq_true h] at hlt; exact hlt))
      rw [ih hlt]
      change (1 : Int) + (if x == k then (1 : Int) else 0) = 1
      rw [hne]
      rfl
    · have hzero : ∀ m : Nat, m ≤ x → sumFinInt (fun v => if x == v then (1 : Int) else 0) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ s ihs =>
          have hs_lt : s < x := hm
          have hne : (x == s) = false := by
            cases h : (x == s)
            · rfl
            · exact False.elim (Nat.lt_irrefl s (by rw [Nat.eq_of_beq_eq_true h] at hs_lt; exact hs_lt))
          change sumFinInt (fun v => if x == v then (1 : Int) else 0) s + (if x == s then (1 : Int) else 0) = 0
          rw [ihs (Nat.le_of_lt hs_lt), hne]
          rfl
      have hk : k ≤ x := by rw [heq]; exact Nat.le_refl k
      rw [hzero k hk, heq]
      change (0 : Int) + (if k == k then (1 : Int) else 0) = 1
      rw [nat_beq_self k]
      rfl

def allEdgesLt (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | e :: rest => Nat.blt e.1 n && Nat.blt e.2 n && allEdgesLt n rest

theorem w10_global_charge_conservation (n : Nat) (es : List (Nat × Nat))
    (hlt : allEdgesLt n es = true) :
    sumFinInt (vertexCharge es) n = 0 := by
  induction es with
  | nil =>
    have hz : ∀ m : Nat, sumFinInt (vertexCharge []) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ s ihs => change sumFinInt (vertexCharge []) s + 0 = 0; rw [ihs]; rfl
    exact hz n
  | cons e rest ih =>
    have he12 : (Nat.blt e.1 n && Nat.blt e.2 n) = true := Bool_and_left hlt
    have he1 : e.1 < n := nat_blt_lt (Bool_and_left he12)
    have he2 : e.2 < n := nat_blt_lt (Bool_and_right he12)
    have hrest : allEdgesLt n rest = true := Bool_and_right hlt
    change sumFinInt (fun v => singleEdgeCharge e v + vertexCharge rest v) n = 0
    rw [sumFinInt_add (singleEdgeCharge e) (vertexCharge rest) n, ih hrest, int_add_zero]
    unfold singleEdgeCharge
    rw [sumFinInt_sub_rw (fun v => if e.1 == v then (1 : Int) else 0) (fun v => if e.2 == v then (1 : Int) else 0) n]
    rw [sumFinInt_indicator e.1 n he1, sumFinInt_indicator e.2 n he2]
    rfl

def listGetInt : Nat → List Int → Int
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: xs => listGetInt k xs

def countEqInt (target : Int) : List Int → Nat
  | [] => 0
  | x :: rest => (if x = target then 1 else 0) + countEqInt target rest

def deg3ChargeList : List Int :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].map fun b2 => edgeCharge [b0, b1, b2]

theorem w10_degree3_monopole_spectrum :
    deg3ChargeList.length = 8 ∧
    (∀ i : Fin 8,
      (let c := listGetInt i.val deg3ChargeList
       c = -3 ∨ c = -1 ∨ c = 1 ∨ c = 3)) ∧
    countEqInt (-3) deg3ChargeList = 1 ∧
    countEqInt (-1) deg3ChargeList = 3 ∧
    countEqInt 1 deg3ChargeList = 3 ∧
    countEqInt 3 deg3ChargeList = 1 := by
  decide

def rot12 (x : Nat) : Nat := (x + 1) % 12
def refl12 (x : Nat) : Nat := (12 - x % 12) % 12

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterNat f k (f x)

def d12Action (a b x : Nat) : Nat := iterNat rot12 a (iterNat refl12 b x)

def d12AllDistinct : Bool :=
  (List.range 12).all fun a1 =>
    (List.range 2).all fun b1 =>
      (List.range 12).all fun a2 =>
        (List.range 2).all fun b2 =>
          if a1 == a2 && b1 == b2 then true
          else (List.range 12).any fun x => d12Action a1 b1 x != d12Action a2 b2 x

theorem w8_dihedral_d12_relations :
    (∀ x : Fin 12,
      iterNat rot12 12 x.val = x.val ∧
      iterNat refl12 2 x.val = x.val ∧
      refl12 (rot12 (refl12 x.val)) = iterNat rot12 11 x.val) ∧
    d12AllDistinct = true := by
  decide

private theorem nat_add_right_cancel_l {a b k : Nat} (h : a + k = b + k) : a = b := by
  induction k with
  | zero => exact h
  | succ m ihm => exact ihm (Nat.succ.inj h)

def negMod97 (x : Nat) : Nat := if x == 0 then 0 else 97 - x
def signMirror97 (sa sb : Bool) (a b : Nat) : Nat × Nat :=
  ((if sa then negMod97 a else a), (if sb then negMod97 b else b))
def canonMirror97 (a b : Nat) : Nat × Nat :=
  (min a (negMod97 a), min b (negMod97 b))

def insertPairUniq (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: qs => if p.1 == q.1 && p.2 == q.2 then q :: qs else q :: insertPairUniq p qs

def orbit97 (a b : Nat) : List (Nat × Nat) :=
  let o1 := insertPairUniq (signMirror97 false false a b) []
  let o2 := insertPairUniq (signMirror97 true false a b) o1
  let o3 := insertPairUniq (signMirror97 false true a b) o2
  insertPairUniq (signMirror97 true true a b) o3

def memPair (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | q :: qs => (p.1 == q.1 && p.2 == q.2) || memPair p qs

private theorem negMod97_1d : ∀ x : Fin 97,
    negMod97 (negMod97 x.val) = x.val ∧
    negMod97 x.val < 97 ∧
    (negMod97 x.val == x.val) = (x.val == 0) ∧
    min (negMod97 x.val) (negMod97 (negMod97 x.val)) = min x.val (negMod97 x.val) := by
  decide

private theorem min97_split : ∀ x : Fin 97,
    min x.val (negMod97 x.val) ≤ 48 ∧
    (x.val ≤ 48 → min x.val (negMod97 x.val) = x.val) ∧
    (48 < x.val → min x.val (negMod97 x.val) = 97 - x.val) ∧
    (0 < x.val → 1 ≤ min x.val (negMod97 x.val)) := by
  decide

private theorem min97_eq_symm (x y : Nat) (hx : x < 97) (hy : y < 97)
    (h : min x (negMod97 x) = min y (negMod97 y)) :
    y = x ∨ y = negMod97 x := by
  have h1 := min97_split ⟨x, hx⟩
  have h2 := min97_split ⟨y, hy⟩
  cases Nat.le_total x 48 with
  | inl hxle =>
    have hmx : min x (negMod97 x) = x := h1.2.1 hxle
    cases Nat.le_total y 48 with
    | inl hyle =>
      have hmy : min y (negMod97 y) = y := h2.2.1 hyle
      rw [hmx, hmy] at h; exact Or.inl h.symm
    | inr hyle =>
      rcases nat_exists_add_of_le hyle with ⟨d, hd⟩
      cases d with
      | zero =>
        have hy48 : y = 48 := by rw [hd, Nat.add_zero]
        have hmy : min y (negMod97 y) = y := by
          have hs : min 48 (negMod97 48) = 48 := (min97_split ⟨48, by decide⟩).2.1 (Nat.le_refl 48)
          rw [hy48]; exact hs
        rw [hmx, hmy] at h; exact Or.inl h.symm
      | succ d' =>
        have hylt : 48 < y := by rw [hd]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 48) (Nat.succ_le_succ (Nat.le_add_right 48 d'))
        have hmy : min y (negMod97 y) = 97 - y := h2.2.2.1 hylt
        rw [hmx, hmy] at h
        cases hx0 : (x == 0)
        · have hnegx : negMod97 x = 97 - x := by unfold negMod97; rw [hx0]; rfl
          rcases nat_exists_add_of_le (Nat.le_of_lt hy) with ⟨k, hk⟩
          have hk2 : 97 - y = k := nat_sub_eq_of_add (by rw [Nat.add_comm]; exact hk.symm)
          rw [hk2] at h
          have hyk : y = 97 - k := (nat_sub_eq_of_add hk.symm).symm
          exact Or.inr (by rw [hnegx, hyk, h])
        · have hx_zero : x = 0 := Nat.eq_of_beq_eq_true hx0
          rw [hx_zero] at h
          rcases nat_exists_add_of_le (Nat.le_of_lt hy) with ⟨k, hk⟩
          cases k with
          | zero => rw [Nat.add_zero] at hk; rw [← hk] at hy; exact False.elim (Nat.lt_irrefl 97 hy)
          | succ s =>
            have hdiff : 97 - y = s + 1 := nat_sub_eq_of_add (by rw [Nat.add_comm]; exact hk.symm)
            rw [hdiff] at h; exact False.elim (Nat.noConfusion h)
  | inr hxge =>
    rcases nat_exists_add_of_le hxge with ⟨dx, hdx⟩
    cases dx with
    | zero =>
      have hx48 : x = 48 := by rw [hdx, Nat.add_zero]
      have hmx : min x (negMod97 x) = x := by
        have hs : min 48 (negMod97 48) = 48 := (min97_split ⟨48, by decide⟩).2.1 (Nat.le_refl 48)
        rw [hx48]; exact hs
      cases Nat.le_total y 48 with
      | inl hyle =>
        have hmy : min y (negMod97 y) = y := h2.2.1 hyle
        rw [hmx, hmy] at h; exact Or.inl h.symm
      | inr hyle =>
        rcases nat_exists_add_of_le hyle with ⟨dy, hdy⟩
        cases dy with
        | zero =>
          have hy48 : y = 48 := by rw [hdy, Nat.add_zero]
          have hmy : min y (negMod97 y) = y := by
            have hs : min 48 (negMod97 48) = 48 := (min97_split ⟨48, by decide⟩).2.1 (Nat.le_refl 48)
            rw [hy48]; exact hs
          rw [hmx, hmy] at h; exact Or.inl h.symm
        | succ d' =>
          have hylt : 48 < y := by rw [hdy]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 48) (Nat.succ_le_succ (Nat.le_add_right 48 d'))
          have hmy : min y (negMod97 y) = 97 - y := h2.2.2.1 hylt
          rw [hmx, hmy] at h
          rcases nat_exists_add_of_le (Nat.le_of_lt hy) with ⟨ky, hky⟩
          have hky2 : 97 - y = ky := nat_sub_eq_of_add (by rw [Nat.add_comm]; exact hky.symm)
          rw [hky2, hx48] at h
          rw [← h] at hky
          have hsum : y + 48 = 49 + 48 := hky.symm
          have hy49 : y = 49 := nat_add_right_cancel_l hsum
          exact Or.inr (by rw [hy49, hx48]; rfl)
    | succ dx' =>
      have hx48 : 48 < x := by rw [hdx]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 48) (Nat.succ_le_succ (Nat.le_add_right 48 dx'))
      have hmx : min x (negMod97 x) = 97 - x := h1.2.2.1 hx48
      have hxne : x ≠ 0 := fun hz => by rw [hz] at hx48; exact Nat.not_lt_zero 48 hx48
      have hx0 : (x == 0) = false := by
        cases h0 : (x == 0)
        · rfl
        · exact False.elim (hxne (Nat.eq_of_beq_eq_true h0))
      have hnegx : negMod97 x = 97 - x := by unfold negMod97; rw [hx0]; rfl
      cases Nat.le_total y 48 with
      | inl hyle =>
        have hmy : min y (negMod97 y) = y := h2.2.1 hyle
        rw [hmx, hmy] at h
        exact Or.inr (by rw [hnegx, h])
      | inr hyle =>
        rcases nat_exists_add_of_le hyle with ⟨dy, hdy⟩
        cases dy with
        | zero =>
          have hy48 : y = 48 := by rw [hdy, Nat.add_zero]
          have hmy : min y (negMod97 y) = y := by
            have hs : min 48 (negMod97 48) = 48 := (min97_split ⟨48, by decide⟩).2.1 (Nat.le_refl 48)
            rw [hy48]; exact hs
          rw [hmx, hmy] at h
          exact Or.inr (by rw [hnegx, h])
        | succ dy' =>
          have hylt : 48 < y := by rw [hdy]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 48) (Nat.succ_le_succ (Nat.le_add_right 48 dy'))
          have hmy : min y (negMod97 y) = 97 - y := h2.2.2.1 hylt
          rw [hmx, hmy] at h
          rcases nat_exists_add_of_le (Nat.le_of_lt hx) with ⟨kx, hkx⟩
          rcases nat_exists_add_of_le (Nat.le_of_lt hy) with ⟨ky, hky⟩
          have hkx2 : 97 - x = kx := nat_sub_eq_of_add (by rw [Nat.add_comm]; exact hkx.symm)
          have hky2 : 97 - y = ky := nat_sub_eq_of_add (by rw [Nat.add_comm]; exact hky.symm)
          rw [hkx2, hky2] at h
          have heq_sum : x + kx = y + kx := by rw [← hkx, h, ← hky]
          exact Or.inl (nat_add_right_cancel_l heq_sum).symm

private theorem orbit97_size_and_mem (a b : Nat) (ha : a < 97) (hb0 : 0 < b) (hb : b < 97) :
    (orbit97 a b).length = (if a == 0 then 2 else 4) ∧
    (∀ sa sb : Bool, memPair (signMirror97 sa sb a b) (orbit97 a b) = true) ∧
    (∀ a2 b2 : Nat, a2 < 97 → 0 < b2 → b2 < 97 →
      (canonMirror97 a b = canonMirror97 a2 b2 ↔ memPair (a2, b2) (orbit97 a b) = true)) := by
  have ha1d := negMod97_1d ⟨a, ha⟩
  have hb1d := negMod97_1d ⟨b, hb⟩
  have hbne0 : b ≠ 0 := fun hz => by rw [hz] at hb0; exact Nat.not_lt_zero 0 hb0
  have hb0_f : (b == 0) = false := by
    cases h : (b == 0)
    · rfl
    · exact False.elim (hbne0 (Nat.eq_of_beq_eq_true h))
  have hnb_ne : (negMod97 b == b) = false := by
    change (negMod97 (⟨b, hb⟩ : Fin 97).val == (⟨b, hb⟩ : Fin 97).val) = false
    rw [hb1d.2.2.1, hb0_f]
  have hnb_ne_sym : (b == negMod97 b) = false := by
    cases h : (b == negMod97 b)
    · rfl
    · have heq : b = negMod97 b := Nat.eq_of_beq_eq_true h
      have hself : (negMod97 b == b) = true := by rw [← heq]; exact nat_beq_self b
      rw [hself] at hnb_ne; exact Bool.noConfusion hnb_ne
  have hmem_ins : ∀ (p q : Nat × Nat) (l : List (Nat × Nat)),
      memPair p (insertPairUniq q l) = ((p.1 == q.1 && p.2 == q.2) || memPair p l) := by
    intro p q l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      change memPair p (if q.1 == r.1 && q.2 == r.2 then r :: rs else r :: insertPairUniq q rs) =
        ((p.1 == q.1 && p.2 == q.2) || ((p.1 == r.1 && p.2 == r.2) || memPair p rs))
      cases hqr : (q.1 == r.1 && q.2 == r.2)
      · change ((p.1 == r.1 && p.2 == r.2) || memPair p (insertPairUniq q rs)) = _
        rw [ih]
        cases (p.1 == r.1 && p.2 == r.2) <;> cases (p.1 == q.1 && p.2 == q.2) <;> cases (memPair p rs) <;> rfl
      · have hq1 : q.1 = r.1 := Nat.eq_of_beq_eq_true (Bool_and_left hqr)
        have hq2 : q.2 = r.2 := Nat.eq_of_beq_eq_true (Bool_and_right hqr)
        change ((p.1 == r.1 && p.2 == r.2) || memPair p rs) =
          ((p.1 == q.1 && p.2 == q.2) || ((p.1 == r.1 && p.2 == r.2) || memPair p rs))
        rw [hq1, hq2]
        cases (p.1 == r.1 && p.2 == r.2) <;> cases (memPair p rs) <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · cases ha0 : (a == 0)
    · have hna_ne : (negMod97 a == a) = false := by
        change (negMod97 (⟨a, ha⟩ : Fin 97).val == (⟨a, ha⟩ : Fin 97).val) = false
        rw [ha1d.2.2.1, ha0]
      have hna_ne_sym : (a == negMod97 a) = false := by
        cases h : (a == negMod97 a)
        · rfl
        · have heq : a = negMod97 a := Nat.eq_of_beq_eq_true h
          have hself : (negMod97 a == a) = true := by rw [← heq]; exact nat_beq_self a
          rw [hself] at hna_ne; exact Bool.noConfusion hna_ne
      change (insertPairUniq (negMod97 a, negMod97 b)
        (insertPairUniq (a, negMod97 b)
          (insertPairUniq (negMod97 a, b) [(a, b)]))).length = 4
      change (insertPairUniq (negMod97 a, negMod97 b)
        (insertPairUniq (a, negMod97 b)
          (if negMod97 a == a && b == b then [(a, b)] else [(a, b), (negMod97 a, b)]))).length = 4
      rw [hna_ne, nat_beq_self b]
      change (insertPairUniq (negMod97 a, negMod97 b)
        (insertPairUniq (a, negMod97 b) [(a, b), (negMod97 a, b)])).length = 4
      change (insertPairUniq (negMod97 a, negMod97 b)
        (if a == a && negMod97 b == b then [(a, b), (negMod97 a, b)]
         else (a, b) :: insertPairUniq (a, negMod97 b) [(negMod97 a, b)])).length = 4
      rw [nat_beq_self a, hnb_ne]
      change (insertPairUniq (negMod97 a, negMod97 b)
        ((a, b) :: (if a == negMod97 a && negMod97 b == b then [(negMod97 a, b)]
         else [(negMod97 a, b), (a, negMod97 b)]))).length = 4
      rw [hna_ne_sym, hnb_ne]
      change (if negMod97 a == a && negMod97 b == b then [(a, b), (negMod97 a, b), (a, negMod97 b)]
        else (a, b) :: (if negMod97 a == negMod97 a && negMod97 b == b then [(negMod97 a, b), (a, negMod97 b)]
        else (negMod97 a, b) :: (if negMod97 a == a && negMod97 b == negMod97 b then [(a, negMod97 b)]
        else [(a, negMod97 b), (negMod97 a, negMod97 b)]))).length = 4
      rw [hna_ne, hnb_ne, nat_beq_self (negMod97 a), nat_beq_self (negMod97 b)]
      rfl
    · have ha_zero : a = 0 := Nat.eq_of_beq_eq_true ha0
      rw [ha_zero]
      change (insertPairUniq (0, negMod97 b)
        (insertPairUniq (0, negMod97 b)
          (insertPairUniq (0, b) [(0, b)]))).length = 2
      change (insertPairUniq (0, negMod97 b)
        (insertPairUniq (0, negMod97 b)
          (if 0 == 0 && b == b then [(0, b)] else [(0, b), (0, b)]))).length = 2
      rw [nat_beq_self 0, nat_beq_self b]
      change (insertPairUniq (0, negMod97 b)
        (insertPairUniq (0, negMod97 b) [(0, b)])).length = 2
      change (insertPairUniq (0, negMod97 b)
        (if 0 == 0 && negMod97 b == b then [(0, b)] else [(0, b), (0, negMod97 b)])).length = 2
      rw [nat_beq_self 0, hnb_ne]
      change (if 0 == 0 && negMod97 b == b then [(0, b), (0, negMod97 b)]
        else (0, b) :: (if 0 == 0 && negMod97 b == negMod97 b then [(0, negMod97 b)]
        else [(0, negMod97 b), (0, negMod97 b)])).length = 2
      rw [nat_beq_self 0, hnb_ne, nat_beq_self (negMod97 b)]
      rfl
  · intro sa sb
    unfold orbit97
    rw [hmem_ins, hmem_ins, hmem_ins, hmem_ins]
    have hb_self : ∀ p : Nat × Nat, (p.1 == p.1 && p.2 == p.2) = true := fun p => by
      rw [nat_beq_self p.1, nat_beq_self p.2]; rfl
    cases sa <;> cases sb
    · exact Bool_or_true_right (Bool_or_true_right (Bool_or_true_right (Bool_or_true_left (hb_self _))))
    · exact Bool_or_true_right (Bool_or_true_left (hb_self _))
    · exact Bool_or_true_right (Bool_or_true_right (Bool_or_true_left (hb_self _)))
    · exact Bool_or_true_left (hb_self _)
  · intro a2 b2 ha2 _ hb2
    constructor
    · intro hcan
      have h1 : min a (negMod97 a) = min a2 (negMod97 a2) := congrArg Prod.fst hcan
      have h2 : min b (negMod97 b) = min b2 (negMod97 b2) := congrArg Prod.snd hcan
      have ha_eq := min97_eq_symm a a2 ha ha2 h1
      have hb_eq := min97_eq_symm b b2 hb hb2 h2
      unfold orbit97
      rw [hmem_ins, hmem_ins, hmem_ins, hmem_ins]
      change ((a2 == negMod97 a && b2 == negMod97 b) || ((a2 == a && b2 == negMod97 b) ||
        ((a2 == negMod97 a && b2 == b) || ((a2 == a && b2 == b) || false)))) = true
      rcases ha_eq with hae | hae <;> rcases hb_eq with hbe | hbe
      · rw [hae, hbe, nat_beq_self a, nat_beq_self b]; exact Bool_or_true_right (Bool_or_true_right (Bool_or_true_right rfl))
      · rw [hae, hbe, nat_beq_self a, nat_beq_self (negMod97 b)]; exact Bool_or_true_right (Bool_or_true_left rfl)
      · rw [hae, hbe, nat_beq_self (negMod97 a), nat_beq_self b]; exact Bool_or_true_right (Bool_or_true_right (Bool_or_true_left rfl))
      · rw [hae, hbe, nat_beq_self (negMod97 a), nat_beq_self (negMod97 b)]; exact Bool_or_true_left rfl
    · intro hm
      unfold orbit97 at hm
      rw [hmem_ins, hmem_ins, hmem_ins, hmem_ins] at hm
      change ((a2 == negMod97 a && b2 == negMod97 b) || ((a2 == a && b2 == negMod97 b) ||
        ((a2 == negMod97 a && b2 == b) || ((a2 == a && b2 == b) || false)))) = true at hm
      have hca : min a (negMod97 a) = min (negMod97 a) (negMod97 (negMod97 a)) := ha1d.2.2.2.symm
      have hcb : min b (negMod97 b) = min (negMod97 b) (negMod97 (negMod97 b)) := hb1d.2.2.2.symm
      cases h4 : (a2 == negMod97 a && b2 == negMod97 b)
      · rw [h4] at hm
        cases h3 : (a2 == a && b2 == negMod97 b)
        · rw [h3] at hm
          cases h2 : (a2 == negMod97 a && b2 == b)
          · rw [h2] at hm
            cases h1 : (a2 == a && b2 == b)
            · rw [h1] at hm; exact False.elim (Bool.noConfusion hm)
            · have ea := Nat.eq_of_beq_eq_true (Bool_and_left h1)
              have eb := Nat.eq_of_beq_eq_true (Bool_and_right h1)
              rw [ea, eb]
          · have ea := Nat.eq_of_beq_eq_true (Bool_and_left h2)
            have eb := Nat.eq_of_beq_eq_true (Bool_and_right h2)
            rw [ea, eb]; unfold canonMirror97; rw [← hca]
        · have ea := Nat.eq_of_beq_eq_true (Bool_and_left h3)
          have eb := Nat.eq_of_beq_eq_true (Bool_and_right h3)
          rw [ea, eb]; unfold canonMirror97; rw [← hcb]
      · have ea := Nat.eq_of_beq_eq_true (Bool_and_left h4)
        have eb := Nat.eq_of_beq_eq_true (Bool_and_right h4)
        rw [ea, eb]; unfold canonMirror97; rw [← hca, ← hcb]

private theorem canonMirror97_bounds (a b : Nat) (ha : a < 97) (hb0 : 0 < b) (hb : b < 97) :
    (canonMirror97 a b).1 ≤ 48 ∧ 1 ≤ (canonMirror97 a b).2 ∧ (canonMirror97 a b).2 ≤ 48 :=
  ⟨(min97_split ⟨a, ha⟩).1, (min97_split ⟨b, hb⟩).2.2.2 hb0, (min97_split ⟨b, hb⟩).1⟩

private theorem sum_orbit97_pos :
    sumRangeNat 48 (fun i => sumRangeNat 48 (fun j => (orbit97 (i + 1) (j + 1)).length)) = 2304 * 4 := by
  have h1 : sumRangeNat 48 (fun i => sumRangeNat 48 (fun j => (orbit97 (i + 1) (j + 1)).length)) =
      sumRangeNat 48 (fun _ => sumRangeNat 48 (fun _ => 4)) := by
    apply sumRangeNat_congr
    intro i hi
    apply sumRangeNat_congr
    intro j hj
    have hi97 : i + 1 < 97 := Nat.lt_trans (Nat.succ_lt_succ hi) (by decide)
    have hj0 : 0 < j + 1 := Nat.succ_pos j
    have hj97 : j + 1 < 97 := Nat.lt_trans (Nat.succ_lt_succ hj) (by decide)
    have hlen := (orbit97_size_and_mem (i + 1) (j + 1) hi97 hj0 hj97).1
    have hne : (i + 1 == 0) = false := rfl
    rw [hne] at hlen
    exact hlen
  rw [h1, sumRangeNat_const, sumRangeNat_const]


theorem w9_sign_mirror_p97_counts :
    (∀ a b : Nat, a < 97 → 0 < b → b < 97 →
      (orbit97 a b).length = (if a == 0 then 2 else 4) ∧
      (∀ sa sb : Bool, memPair (signMirror97 sa sb a b) (orbit97 a b) = true) ∧
      (∀ a2 b2 : Nat, a2 < 97 → 0 < b2 → b2 < 97 →
        (canonMirror97 a b = canonMirror97 a2 b2 ↔ memPair (a2, b2) (orbit97 a b) = true)) ∧
      ((canonMirror97 a b).1 ≤ 48 ∧ 1 ≤ (canonMirror97 a b).2 ∧ (canonMirror97 a b).2 ≤ 48)) ∧
    sumRangeNat 48 (fun _ => (List.range 48).length) = 2304 ∧
    (List.range 48).length = 48 ∧
    sumRangeNat 48 (fun _ => (List.range 48).length) + (List.range 48).length = 2352 ∧
    sumRangeNat 48 (fun i => sumRangeNat 48 (fun j => (orbit97 (i + 1) (j + 1)).length)) = 2304 * 4 ∧
    sumRangeNat 48 (fun j => (orbit97 0 (j + 1)).length) = 48 * 2 ∧
    sumRangeNat 48 (fun i => sumRangeNat 48 (fun j => (orbit97 (i + 1) (j + 1)).length)) +
      sumRangeNat 48 (fun j => (orbit97 0 (j + 1)).length) = 9312 := by
  refine ⟨fun a b ha hb0 hb => ?_, by decide, by decide, by decide, sum_orbit97_pos, by decide, ?_⟩
  · have h1 := orbit97_size_and_mem a b ha hb0 hb
    exact ⟨h1.1, h1.2.1, h1.2.2, canonMirror97_bounds a b ha hb0 hb⟩
  · rw [sum_orbit97_pos]
    decide

-- ============================================================================
-- Section 4: `kenwu-lab` `Had.16.3 -3/7` Minimax Bound vs Sylvester `H_16` (`-1/3`)
-- ============================================================================

def had16_3RowList : Nat → List Int
  | 0  => [ 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1  => [ 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1]
  | 2  => [ 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1]
  | 3  => [ 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1]
  | 4  => [ 1, 1, 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1]
  | 5  => [ 1,-1, 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1]
  | 6  => [ 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1, 1, 1]
  | 7  => [ 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1, 1,-1]
  | 8  => [ 1, 1, 1, 1, 1, 1, 1, 1,-1,-1,-1,-1,-1,-1,-1,-1]
  | 9  => [ 1, 1, 1,-1, 1,-1,-1,-1,-1,-1,-1, 1,-1, 1, 1, 1]
  | 10 => [ 1, 1,-1, 1,-1,-1,-1, 1,-1,-1, 1,-1, 1, 1, 1,-1]
  | 11 => [ 1, 1,-1,-1,-1, 1, 1,-1,-1,-1, 1, 1, 1,-1,-1, 1]
  | 12 => [ 1,-1, 1, 1,-1, 1,-1,-1,-1, 1,-1,-1, 1,-1, 1, 1]
  | 13 => [ 1,-1, 1,-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1,-1,-1]
  | 14 => [ 1,-1,-1, 1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1,-1, 1]
  | _  => [ 1,-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1,-1,-1, 1,-1]

def had16_3 (r c : Nat) : Int :=
  listGetInt c (had16_3RowList r)

def bitDotParity : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    ((a % 2) * (b % 2) + bitDotParity k (a / 2) (b / 2)) % 2

def sylvester16 (r c : Nat) : Int :=
  if bitDotParity 4 r c == 0 then 1 else -1

def sumRowH (H : Nat → Nat → Int) (r : Nat) : Int :=
  (List.range 16).foldl (fun acc c => acc + H r c) 0

def dotRowsH (H : Nat → Nat → Int) (i j : Nat) : Int :=
  (List.range 16).foldl (fun acc k => acc + H i k * H j k) 0

def dotColsH (H : Nat → Nat → Int) (i j : Nat) : Int :=
  (List.range 16).foldl (fun acc k => acc + H k i * H k j) 0

abbrev isNormalizedHadamard16Prop (H : Nat → Nat → Int) : Prop :=
  (∀ r c : Fin 16, H r.val c.val = 1 ∨ H r.val c.val = -1) ∧
  (∀ c : Fin 16, H 0 c.val = 1) ∧
  (∀ r : Fin 15, sumRowH H (r.val + 1) = 0) ∧
  (∀ i j : Fin 16,
    (let target : Int := if i.val = j.val then 16 else 0
     dotRowsH H i.val j.val = target ∧ dotColsH H i.val j.val = target))

theorem had16_3_and_sylvester_orthogonal :
    isNormalizedHadamard16Prop had16_3 ∧
    isNormalizedHadamard16Prop sylvester16 := by
  decide

def hadS0Cols : List Nat := [0, 1, 2, 4, 8, 15]

def linComb6 (a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 : Int) : Int :=
  a0 * w0 + a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 + a5 * w5

def evalU6Row (H : Nat → Nat → Int) (r : Nat) (w0 w1 w2 w3 w4 w5 : Int) : Int :=
  linComb6 (H r 0) (H r 1) (H r 2) (H r 4) (H r 8) (H r 15) w0 w1 w2 w3 w4 w5

private theorem int_add_pair6 (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Int) :
    (x0 + x1 + x2 + x3 + x4 + x5) + (y0 + y1 + y2 + y3 + y4 + y5) =
    (x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) := by
  have swap2 : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
    rw [int_add_assoc, int_add_left_comm b c d, ← int_add_assoc]
  rw [int_add_assoc (x0 + x1 + x2 + x3) x4 x5, int_add_assoc (y0 + y1 + y2 + y3) y4 y5,
      swap2 _ (x4 + x5) _ (y4 + y5), swap2 x4 x5 y4 y5]
  rw [int_add_assoc (x0 + x1 + x2) x3 (y0 + y1 + y2 + y3)]
  rw [← int_add_assoc (x0 + x1 + x2) x3 _, swap2 (x0 + x1 + x2) x3 (y0 + y1 + y2) y3]
  rw [swap2 (x0 + x1) x2 (y0 + y1) y2, swap2 x0 x1 y0 y1]
  rw [← int_add_assoc ((x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3)) (x4 + y4) (x5 + y5)]

private theorem linComb6_add (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 w0 w1 w2 w3 w4 w5 : Int) :
    linComb6 a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 +
    linComb6 b0 b1 b2 b3 b4 b5 w0 w1 w2 w3 w4 w5 =
    linComb6 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) w0 w1 w2 w3 w4 w5 := by
  unfold linComb6
  rw [int_add_pair6, int_add_mul, int_add_mul, int_add_mul, int_add_mul, int_add_mul, int_add_mul]

private theorem linComb6_scale (k a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 : Int) :
    k * linComb6 a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 =
    linComb6 (k * a0) (k * a1) (k * a2) (k * a3) (k * a4) (k * a5) w0 w1 w2 w3 w4 w5 := by
  unfold linComb6
  rw [int_mul_add, int_mul_add, int_mul_add, int_mul_add, int_mul_add,
      int_mul_assoc, int_mul_assoc, int_mul_assoc, int_mul_assoc, int_mul_assoc, int_mul_assoc]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem linComb6_neg (a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 : Int) :
    -linComb6 a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5 =
    linComb6 (-a0) (-a1) (-a2) (-a3) (-a4) (-a5) w0 w1 w2 w3 w4 w5 := by
  have h1 : ∀ x : Int, -x = (-1) * x := fun x => by
    have ho : (-1 : Int) = -(1 : Int) := rfl
    rw [ho, int_neg_mul, int_one_mul]
  rw [h1 (linComb6 a0 a1 a2 a3 a4 a5 w0 w1 w2 w3 w4 w5), linComb6_scale]
  rw [← h1 a0, ← h1 a1, ← h1 a2, ← h1 a3, ← h1 a4, ← h1 a5]

theorem had16_3_s0_primal_minus_3_7 :
    ((1 : Int) + 1 + 1 + 1 + 2 + 1 = 7) ∧
    (∀ r : Fin 15,
      (let v := evalU6Row had16_3 (r.val + 1) 1 1 1 1 2 1; -3 ≤ v ∧ v ≤ 3)) ∧
    evalU6Row had16_3 1 1 1 1 1 2 1 = 3 := by
  decide

theorem had16_3_s0_dual_certificate_exact :
    ((1 : Int) + 1 + 1 + 2 + 2 = 7) ∧
    (∀ c : Fin 6,
      (let col := listGetNat c.val hadS0Cols
       1 * had16_3 1 col + 1 * had16_3 2 col + 1 * had16_3 3 col +
         2 * had16_3 9 col + (-2) * had16_3 15 col = 3)) := by
  decide

private theorem int_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  have hsub : Int.NonNeg (b - a) := h
  change Int.NonNeg ((b - a) - 0)
  rw [int_sub_eq_add_neg]
  change Int.NonNeg ((b - a) + 0)
  rw [int_add_zero]
  exact hsub

private theorem int_le_of_nonneg_sub {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  rw [int_sub_eq_add_neg] at h
  change Int.NonNeg ((b - a) + 0) at h
  rw [int_add_zero] at h
  exact h

private theorem int_add_le_add_zero {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hsum : 0 ≤ (b - a) + (d - c) := int_le_add_of_nonneg (int_nonneg_of_le h1) (int_nonneg_of_le h2)
  have heq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
    rw [int_add_assoc b (-a) (d + -c), int_add_left_comm (-a) d (-c), ← int_add_assoc b d (-a + -c)]
  rw [heq] at hsum
  exact int_le_of_nonneg_sub hsum

private theorem int_neg_le_neg_zero {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have hsub := int_nonneg_of_le h
  have heq : b - a = -a - -b := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_neg b, int_add_comm]
  rw [heq] at hsub
  exact int_le_of_nonneg_sub hsub

private theorem int_mul_le_mul_nonneg_left {k a b : Int} (hk : 0 ≤ k) (h : a ≤ b) : k * a ≤ k * b := by
  have hmul : 0 ≤ k * (b - a) := int_mul_nonneg hk (int_nonneg_of_le h)
  have heq : k * (b - a) = k * b - k * a := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_mul_add, int_mul_neg]
  rw [heq] at hmul
  exact int_le_of_nonneg_sub hmul

private theorem int_mul_7_le_of {M : Int} (h : 3 * 7 ≤ 7 * M) : 3 ≤ M := by
  have hsub : 0 ≤ 7 * M - 3 * 7 := int_nonneg_of_le h
  have hfac : 7 * M - 3 * 7 = 7 * (M - 3) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_mul_add, int_mul_neg, int_mul_comm 3 7]
  rw [hfac] at hsub
  cases hdm : (M - 3) with
  | ofNat k => exact int_le_of_nonneg_sub (by rw [hdm]; exact Int.NonNeg.mk k)
  | negSucc k =>
    rw [hdm] at hsub
    have hm : (7 : Int) * Int.negSucc k = -(Int.ofNat (7 * (k + 1))) := rfl
    have hs : 7 * (k + 1) = (7 * k + 6) + 1 := by rw [Nat.mul_add, Nat.mul_one]
    have hneg : (7 : Int) * Int.negSucc k = Int.negSucc (7 * k + 6) := by rw [hm, hs]; rfl
    rw [hneg] at hsub
    cases hsub

theorem had16_3_s0_dual_simplex_lower_bound
    (w0 w1 w2 w3 w4 w5 M : Int)
    (_hw_nonneg : 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧ 0 ≤ w5)
    (hrows : ∀ r : Fin 15,
      (let v := evalU6Row had16_3 (r.val + 1) w0 w1 w2 w3 w4 w5;
       -M ≤ v ∧ v ≤ M)) :
    3 * (w0 + w1 + w2 + w3 + w4 + w5) ≤ 7 * M ∧
    (w0 + w1 + w2 + w3 + w4 + w5 = 7 → 3 ≤ M) := by
  have hb1  : evalU6Row had16_3 1  w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨0, by decide⟩).2
  have hb2  : evalU6Row had16_3 2  w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨1, by decide⟩).2
  have hb3  : evalU6Row had16_3 3  w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨2, by decide⟩).2
  have hb9  : evalU6Row had16_3 9  w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨8, by decide⟩).2
  have hb15 : -M ≤ evalU6Row had16_3 15 w0 w1 w2 w3 w4 w5 := (hrows ⟨14, by decide⟩).1
  have h15_le : -evalU6Row had16_3 15 w0 w1 w2 w3 w4 w5 ≤ M := by
    have hneg := int_neg_le_neg_zero hb15
    rw [int_neg_neg] at hneg
    exact hneg
  have h2_9 : 2 * evalU6Row had16_3 9 w0 w1 w2 w3 w4 w5 ≤ 2 * M :=
    int_mul_le_mul_nonneg_left (by decide) hb9
  have h2_15 : 2 * (-evalU6Row had16_3 15 w0 w1 w2 w3 w4 w5) ≤ 2 * M :=
    int_mul_le_mul_nonneg_left (by decide) h15_le
  have hsum_le :
      evalU6Row had16_3 1 w0 w1 w2 w3 w4 w5 +
      evalU6Row had16_3 2 w0 w1 w2 w3 w4 w5 +
      evalU6Row had16_3 3 w0 w1 w2 w3 w4 w5 +
      2 * evalU6Row had16_3 9 w0 w1 w2 w3 w4 w5 +
      2 * (-evalU6Row had16_3 15 w0 w1 w2 w3 w4 w5) ≤
      M + M + M + 2 * M + 2 * M :=
    int_add_le_add_zero
      (int_add_le_add_zero (int_add_le_add_zero (int_add_le_add_zero hb1 hb2) hb3) h2_9) h2_15
  have hlhs :
      evalU6Row had16_3 1 w0 w1 w2 w3 w4 w5 +
      evalU6Row had16_3 2 w0 w1 w2 w3 w4 w5 +
      evalU6Row had16_3 3 w0 w1 w2 w3 w4 w5 +
      2 * evalU6Row had16_3 9 w0 w1 w2 w3 w4 w5 +
      2 * (-evalU6Row had16_3 15 w0 w1 w2 w3 w4 w5) =
      3 * (w0 + w1 + w2 + w3 + w4 + w5) := by
    unfold evalU6Row
    rw [linComb6_neg, linComb6_scale, linComb6_scale,
        linComb6_add, linComb6_add, linComb6_add, linComb6_add]
    have h3 : linComb6 3 3 3 3 3 3 w0 w1 w2 w3 w4 w5 = 3 * (w0 + w1 + w2 + w3 + w4 + w5) := by
      unfold linComb6
      rw [int_mul_add, int_mul_add, int_mul_add, int_mul_add, int_mul_add]
    exact h3
  have hrhs : M + M + M + 2 * M + 2 * M = 7 * M := by
    have h1 : M + M + M + 2 * M + 2 * M = (1 * M + 1 * M + 1 * M) + 2 * M + 2 * M := by
      rw [int_one_mul M]
    rw [h1, ← int_add_mul 1 1 M, ← int_add_mul (1 + 1) 1 M, ← int_add_mul (1 + 1 + 1) 2 M, ← int_add_mul (1 + 1 + 1 + 2) 2 M]
    rfl
  rw [hlhs, hrhs] at hsum_le
  refine ⟨hsum_le, ?_⟩
  intro hs
  rw [hs] at hsum_le
  exact int_mul_7_le_of hsum_le

theorem sylvester_s0_dual_certificate_exact :
    ((1 : Int) + 1 + 1 = 3) ∧
    (∀ c : Fin 6,
      (let col := listGetNat c.val hadS0Cols
       1 * sylvester16 5 col + 1 * sylvester16 10 col + (-1) * sylvester16 15 col = 1)) := by
  decide

theorem sylvester_s0_dual_simplex_lower_bound
    (w0 w1 w2 w3 w4 w5 M : Int)
    (_hw_nonneg : 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧ 0 ≤ w5)
    (hrows : ∀ r : Fin 15,
      (let v := evalU6Row sylvester16 (r.val + 1) w0 w1 w2 w3 w4 w5;
       -M ≤ v ∧ v ≤ M)) :
    (w0 + w1 + w2 + w3 + w4 + w5) ≤ 3 * M := by
  have hb5  : evalU6Row sylvester16 5  w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨4, by decide⟩).2
  have hb10 : evalU6Row sylvester16 10 w0 w1 w2 w3 w4 w5 ≤ M := (hrows ⟨9, by decide⟩).2
  have hb15 : -M ≤ evalU6Row sylvester16 15 w0 w1 w2 w3 w4 w5 := (hrows ⟨14, by decide⟩).1
  have h15_le : -evalU6Row sylvester16 15 w0 w1 w2 w3 w4 w5 ≤ M := by
    have hneg := int_neg_le_neg_zero hb15
    rw [int_neg_neg] at hneg
    exact hneg
  have hsum_le :
      evalU6Row sylvester16 5 w0 w1 w2 w3 w4 w5 +
      evalU6Row sylvester16 10 w0 w1 w2 w3 w4 w5 +
      (-evalU6Row sylvester16 15 w0 w1 w2 w3 w4 w5) ≤
      M + M + M :=
    int_add_le_add_zero (int_add_le_add_zero hb5 hb10) h15_le
  have hlhs :
      evalU6Row sylvester16 5 w0 w1 w2 w3 w4 w5 +
      evalU6Row sylvester16 10 w0 w1 w2 w3 w4 w5 +
      (-evalU6Row sylvester16 15 w0 w1 w2 w3 w4 w5) =
      w0 + w1 + w2 + w3 + w4 + w5 := by
    unfold evalU6Row
    rw [linComb6_neg, linComb6_add, linComb6_add]
    have h1 : linComb6 1 1 1 1 1 1 w0 w1 w2 w3 w4 w5 = w0 + w1 + w2 + w3 + w4 + w5 := by
      unfold linComb6
      rw [int_one_mul, int_one_mul, int_one_mul, int_one_mul, int_one_mul, int_one_mul]
    exact h1
  have hrhs : M + M + M = 3 * M := by
    have h1 : M + M + M = 1 * M + 1 * M + 1 * M := by rw [int_one_mul M]
    rw [h1, ← int_add_mul 1 1 M, ← int_add_mul (1 + 1) 1 M]
    rfl
  rw [hlhs, hrhs] at hsum_le
  exact hsum_le

theorem had16_3_beats_sylvester_t6 :
    ((1 : Int) + 1 + 1 + 1 + 1 + 1 = 6) ∧
    (∀ r : Fin 15,
      (let v := evalU6Row sylvester16 (r.val + 1) 1 1 1 1 1 1; -2 ≤ v ∧ v ≤ 2)) ∧
    evalU6Row sylvester16 1 1 1 1 1 1 1 = 2 ∧
    ((-3 : Int) * 3 < (-1 : Int) * 7) := by
  decide

def kenwuPr27Witness17 : List Nat :=
  [8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9]

def isPerm1ToN (n : Nat) (xs : List Nat) : Bool :=
  xs.length == n &&
  (List.range n).all fun k => hasMemNat (k + 1) xs

-- PR #27 Roller-Coaster rule:
-- For a permutation xs of {1..n}, sum_{S ⊆ xs, |S| ≥ 3} altRuns(S), where
-- altRuns(S) counts maximal monotone runs (1 + number of direction reversals
-- between adjacent elements of S), evaluated in O(n^3) via s2Fast - C(n, 2)
-- and verified equal to the 2^n subsequence specification by tFast_eq_sumAltRunsGe3.
def countRunsAux (prev : Nat) (dir : Option Bool) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let d := Nat.blt prev x
    let inc := match dir with | none => 1 | some pd => if d == pd then 0 else 1
    inc + countRunsAux x (some d) xs

def altRuns : List Nat → Nat
  | [] => 0
  | x :: xs => countRunsAux x none xs

def allSubseqs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => allSubseqs xs ++ (allSubseqs xs).map (x :: ·)

def sumAltRunsGe2 : List (List Nat) → Nat
  | [] => 0
  | s :: rest => (if Nat.blt 1 s.length then altRuns s else 0) + sumAltRunsGe2 rest

def sumAltRunsGe3 : List (List Nat) → Nat
  | [] => 0
  | s :: rest => (if Nat.blt 2 s.length then altRuns s else 0) + sumAltRunsGe3 rest

def countLen0 : List (List Nat) → Nat
  | [] => 0
  | s :: rest => (if s.length == 0 then 1 else 0) + countLen0 rest

def countLen1 : List (List Nat) → Nat
  | [] => 0
  | s :: rest => (if s.length == 1 then 1 else 0) + countLen1 rest

def countLen2 : List (List Nat) → Nat
  | [] => 0
  | s :: rest => (if s.length == 2 then 1 else 0) + countLen2 rest

def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + n

def pairContribGo (x y : Nat) : List Nat → Nat
  | [] => 0
  | z :: zs => (if Nat.blt x y == Nat.blt y z then 0 else 2 ^ zs.length) + pairContribGo x y zs

def pairContrib (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => pairContribGo x y ys + pairContrib x ys

def s2Fast : List Nat → Nat
  | [] => 0
  | x :: xs => 2 * s2Fast xs + xs.length + pairContrib x xs

def tFast (xs : List Nat) : Nat := s2Fast xs - choose2 xs.length

def sumHeadExtremum (x : Nat) : List (List Nat) → Nat
  | [] => 0
  | s :: rest =>
    (match s with
     | [] => 0
     | [_] => 0
     | y :: z :: _ => if Nat.blt x y == Nat.blt y z then 0 else 1) + sumHeadExtremum x rest

def sumHeadPair (x y : Nat) : List (List Nat) → Nat
  | [] => 0
  | s :: rest =>
    (match s with
     | [] => 0
     | z :: _ => if Nat.blt x y == Nat.blt y z then 0 else 1) + sumHeadPair x y rest

private theorem nat_pow_succ_l (b n : Nat) : b ^ (n + 1) = b ^ n * b := rfl
private theorem nat_mul_two_l (a : Nat) : a * 2 = a + a := by
  have h : a * 2 = a * (1 + 1) := rfl; rw [h, Nat.mul_add, Nat.mul_one]
private theorem nat_two_mul_l (a : Nat) : 2 * a = a + a := by rw [Nat.mul_comm, nat_mul_two_l]

private theorem list_len_append (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

private theorem list_len_map (f : α → β) (xs : List α) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (xs.map f).length + 1 = xs.length + 1; rw [ih]

private theorem allSubseqs_length (xs : List Nat) : (allSubseqs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (allSubseqs xs ++ (allSubseqs xs).map (x :: ·)).length = 2 ^ (xs.length + 1)
    rw [list_len_append, list_len_map, ih, nat_pow_succ_l, nat_mul_two_l]

private theorem sumAltRunsGe2_append (a b : List (List Nat)) :
    sumAltRunsGe2 (a ++ b) = sumAltRunsGe2 a + sumAltRunsGe2 b := by
  induction a with
  | nil => change sumAltRunsGe2 b = 0 + sumAltRunsGe2 b; rw [Nat.zero_add]
  | cons s rest ih =>
    change (if Nat.blt 1 s.length then altRuns s else 0) + sumAltRunsGe2 (rest ++ b) =
      ((if Nat.blt 1 s.length then altRuns s else 0) + sumAltRunsGe2 rest) + sumAltRunsGe2 b
    rw [ih, ← Nat.add_assoc]

private theorem sumHeadExtremum_append (x : Nat) (a b : List (List Nat)) :
    sumHeadExtremum x (a ++ b) = sumHeadExtremum x a + sumHeadExtremum x b := by
  induction a with
  | nil => change sumHeadExtremum x b = 0 + sumHeadExtremum x b; rw [Nat.zero_add]
  | cons s rest ih =>
    change _ + sumHeadExtremum x (rest ++ b) = (_ + sumHeadExtremum x rest) + sumHeadExtremum x b
    rw [ih, ← Nat.add_assoc]

private theorem countLen0_append (a b : List (List Nat)) : countLen0 (a ++ b) = countLen0 a + countLen0 b := by
  induction a with
  | nil => change countLen0 b = 0 + countLen0 b; rw [Nat.zero_add]
  | cons s rest ih =>
    change (if s.length == 0 then 1 else 0) + countLen0 (rest ++ b) = ((if s.length == 0 then 1 else 0) + countLen0 rest) + countLen0 b
    rw [ih, ← Nat.add_assoc]

private theorem countLen1_append (a b : List (List Nat)) : countLen1 (a ++ b) = countLen1 a + countLen1 b := by
  induction a with
  | nil => change countLen1 b = 0 + countLen1 b; rw [Nat.zero_add]
  | cons s rest ih =>
    change (if s.length == 1 then 1 else 0) + countLen1 (rest ++ b) = ((if s.length == 1 then 1 else 0) + countLen1 rest) + countLen1 b
    rw [ih, ← Nat.add_assoc]

private theorem countLen2_append (a b : List (List Nat)) : countLen2 (a ++ b) = countLen2 a + countLen2 b := by
  induction a with
  | nil => change countLen2 b = 0 + countLen2 b; rw [Nat.zero_add]
  | cons s rest ih =>
    change (if s.length == 2 then 1 else 0) + countLen2 (rest ++ b) = ((if s.length == 2 then 1 else 0) + countLen2 rest) + countLen2 b
    rw [ih, ← Nat.add_assoc]

private theorem countLen0_map_cons (x : Nat) (ls : List (List Nat)) : countLen0 (ls.map (x :: ·)) = 0 := by
  induction ls with
  | nil => rfl
  | cons s rest ih => change (if (s.length + 1) == 0 then 1 else 0) + countLen0 (rest.map (x :: ·)) = 0; rw [ih]; rfl

private theorem countLen0_allSubseqs (xs : List Nat) : countLen0 (allSubseqs xs) = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change countLen0 (allSubseqs xs ++ (allSubseqs xs).map (x :: ·)) = 1
    rw [countLen0_append, countLen0_map_cons, ih]

private theorem countLen1_map_cons_eq (x : Nat) (ls : List (List Nat)) : countLen1 (ls.map (x :: ·)) = countLen0 ls := by
  induction ls with
  | nil => rfl
  | cons s rest ih =>
    change (if (s.length + 1) == 1 then 1 else 0) + countLen1 (rest.map (x :: ·)) = (if s.length == 0 then 1 else 0) + countLen0 rest
    have hb : ((s.length + 1) == 1) = (s.length == 0) := by cases s.length <;> rfl
    rw [hb, ih]

private theorem countLen2_map_cons_eq (x : Nat) (ls : List (List Nat)) : countLen2 (ls.map (x :: ·)) = countLen1 ls := by
  induction ls with
  | nil => rfl
  | cons s rest ih =>
    change (if (s.length + 1) == 2 then 1 else 0) + countLen2 (rest.map (x :: ·)) = (if s.length == 1 then 1 else 0) + countLen1 rest
    have hb : ((s.length + 1) == 2) = (s.length == 1) := by cases s.length with | zero => rfl | succ m => cases m <;> rfl
    rw [hb, ih]

private theorem countLen1_allSubseqs (xs : List Nat) : countLen1 (allSubseqs xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change countLen1 (allSubseqs xs ++ (allSubseqs xs).map (x :: ·)) = xs.length + 1
    rw [countLen1_append, countLen1_map_cons_eq, ih, countLen0_allSubseqs]

private theorem countLen2_allSubseqs (xs : List Nat) : countLen2 (allSubseqs xs) = choose2 xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change countLen2 (allSubseqs xs ++ (allSubseqs xs).map (x :: ·)) = choose2 xs.length + xs.length
    rw [countLen2_append, countLen2_map_cons_eq, ih, countLen1_allSubseqs]

private theorem sumHeadPair_append (x y : Nat) (a b : List (List Nat)) :
    sumHeadPair x y (a ++ b) = sumHeadPair x y a + sumHeadPair x y b := by
  induction a with
  | nil => change sumHeadPair x y b = 0 + sumHeadPair x y b; rw [Nat.zero_add]
  | cons s rest ih =>
    change _ + sumHeadPair x y (rest ++ b) = (_ + sumHeadPair x y rest) + sumHeadPair x y b
    rw [ih, ← Nat.add_assoc]

private theorem sumHeadExtremum_map_cons (x y : Nat) (ls : List (List Nat)) :
    sumHeadExtremum x (ls.map (y :: ·)) = sumHeadPair x y ls := by
  induction ls with
  | nil => rfl
  | cons s rest ih =>
    change (match y :: s with | [] => 0 | [_] => 0 | y' :: z :: _ => if Nat.blt x y' == Nat.blt y' z then 0 else 1) +
        sumHeadExtremum x (rest.map (y :: ·)) = _
    rw [ih]; cases s <;> rfl

private theorem sumHeadPair_map_cons_const (x y z : Nat) (ls : List (List Nat)) :
    sumHeadPair x y (ls.map (z :: ·)) = (if Nat.blt x y == Nat.blt y z then 0 else 1) * ls.length := by
  induction ls with
  | nil => change 0 = _ * 0; rw [Nat.mul_zero]
  | cons s rest ih =>
    change (if Nat.blt x y == Nat.blt y z then 0 else 1) + sumHeadPair x y (rest.map (z :: ·)) =
      (if Nat.blt x y == Nat.blt y z then 0 else 1) * (rest.length + 1)
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sumHeadPair_allSubseqs (x y : Nat) (xs : List Nat) :
    sumHeadPair x y (allSubseqs xs) = pairContribGo x y xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    change sumHeadPair x y (allSubseqs zs ++ (allSubseqs zs).map (z :: ·)) =
      (if Nat.blt x y == Nat.blt y z then 0 else 2 ^ zs.length) + pairContribGo x y zs
    rw [sumHeadPair_append, ih, sumHeadPair_map_cons_const, allSubseqs_length, Nat.add_comm]
    cases (Nat.blt x y == Nat.blt y z)
    · change 1 * 2 ^ zs.length + pairContribGo x y zs = 2 ^ zs.length + pairContribGo x y zs; rw [Nat.one_mul]
    · change 0 * 2 ^ zs.length + pairContribGo x y zs = 0 + pairContribGo x y zs; rw [Nat.zero_mul]

private theorem sumHeadExtremum_allSubseqs (x : Nat) (xs : List Nat) :
    sumHeadExtremum x (allSubseqs xs) = pairContrib x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change sumHeadExtremum x (allSubseqs ys ++ (allSubseqs ys).map (y :: ·)) = pairContribGo x y ys + pairContrib x ys
    rw [sumHeadExtremum_append, ih, sumHeadExtremum_map_cons, sumHeadPair_allSubseqs, Nat.add_comm]

private theorem sumAltRunsGe2_map_cons (x : Nat) (ls : List (List Nat)) :
    sumAltRunsGe2 (ls.map (x :: ·)) = sumAltRunsGe2 ls + countLen1 ls + sumHeadExtremum x ls := by
  induction ls with
  | nil => rfl
  | cons s rest ih =>
    change (if Nat.blt 1 (s.length + 1) then altRuns (x :: s) else 0) + sumAltRunsGe2 (rest.map (x :: ·)) =
      (((if Nat.blt 1 s.length then altRuns s else 0) + sumAltRunsGe2 rest) + ((if s.length == 1 then 1 else 0) + countLen1 rest)) +
      ((match s with | [] => 0 | [_] => 0 | y :: z :: _ => if Nat.blt x y == Nat.blt y z then 0 else 1) + sumHeadExtremum x rest)
    rw [ih]
    cases s with
    | nil =>
      change 0 + (sumAltRunsGe2 rest + countLen1 rest + sumHeadExtremum x rest) =
        ((0 + sumAltRunsGe2 rest) + (0 + countLen1 rest)) + (0 + sumHeadExtremum x rest)
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    | cons y ys =>
      cases ys with
      | nil =>
        change 1 + (sumAltRunsGe2 rest + countLen1 rest + sumHeadExtremum x rest) =
          ((0 + sumAltRunsGe2 rest) + (1 + countLen1 rest)) + (0 + sumHeadExtremum x rest)
        rw [Nat.zero_add, Nat.zero_add, ← Nat.add_assoc 1 (sumAltRunsGe2 rest + countLen1 rest) (sumHeadExtremum x rest)]
        apply congrArg (· + sumHeadExtremum x rest)
        rw [← Nat.add_assoc 1 (sumAltRunsGe2 rest) (countLen1 rest), Nat.add_comm 1 (sumAltRunsGe2 rest), Nat.add_assoc (sumAltRunsGe2 rest) 1 (countLen1 rest)]
      | cons z zs =>
        have hrun : altRuns (x :: y :: z :: zs) = altRuns (y :: z :: zs) + (if Nat.blt x y == Nat.blt y z then 0 else 1) := by
          change 1 + ((if Nat.blt y z == Nat.blt x y then 0 else 1) + countRunsAux z (some (Nat.blt y z)) zs) =
            (1 + countRunsAux z (some (Nat.blt y z)) zs) + (if Nat.blt x y == Nat.blt y z then 0 else 1)
          have hsym : (Nat.blt y z == Nat.blt x y) = (Nat.blt x y == Nat.blt y z) := by cases Nat.blt x y <;> cases Nat.blt y z <;> rfl
          rw [hsym, Nat.add_comm (if Nat.blt x y == Nat.blt y z then 0 else 1) (countRunsAux z (some (Nat.blt y z)) zs), Nat.add_assoc]
        have hlen1 : Nat.blt 1 (y :: z :: zs).length = true := nat_lt_blt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 2 zs.length))
        have hlen2 : Nat.blt 1 ((y :: z :: zs).length + 1) = true := nat_lt_blt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 zs.length))
        have hlen_eq : ((y :: z :: zs).length == 1) = false := rfl
        rw [hlen1, hlen2, hlen_eq]
        change (altRuns (x :: y :: z :: zs) + (sumAltRunsGe2 rest + countLen1 rest + sumHeadExtremum x rest)) =
          ((altRuns (y :: z :: zs) + sumAltRunsGe2 rest) + (0 + countLen1 rest)) + ((if Nat.blt x y == Nat.blt y z then 0 else 1) + sumHeadExtremum x rest)
        rw [hrun, Nat.zero_add]
        rw [Nat.add_assoc (altRuns (y :: z :: zs)) _ _]
        rw [Nat.add_assoc (altRuns (y :: z :: zs)) (sumAltRunsGe2 rest) (countLen1 rest)]
        rw [Nat.add_assoc (altRuns (y :: z :: zs)) (sumAltRunsGe2 rest + countLen1 rest) _]
        apply congrArg (altRuns (y :: z :: zs) + ·)
        rw [← Nat.add_assoc (if Nat.blt x y == Nat.blt y z then 0 else 1) (sumAltRunsGe2 rest + countLen1 rest) (sumHeadExtremum x rest)]
        rw [Nat.add_comm (if Nat.blt x y == Nat.blt y z then 0 else 1) (sumAltRunsGe2 rest + countLen1 rest)]
        rw [Nat.add_assoc (sumAltRunsGe2 rest + countLen1 rest) (if Nat.blt x y == Nat.blt y z then 0 else 1) (sumHeadExtremum x rest)]

private theorem s2Fast_eq_sumAltRunsGe2 (xs : List Nat) : sumAltRunsGe2 (allSubseqs xs) = s2Fast xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumAltRunsGe2 (allSubseqs xs ++ (allSubseqs xs).map (x :: ·)) = 2 * s2Fast xs + xs.length + pairContrib x xs
    rw [sumAltRunsGe2_append, sumAltRunsGe2_map_cons, ih, countLen1_allSubseqs, sumHeadExtremum_allSubseqs, nat_two_mul_l]
    rw [← Nat.add_assoc (s2Fast xs) (s2Fast xs + xs.length) (pairContrib x xs)]
    rw [← Nat.add_assoc (s2Fast xs) (s2Fast xs) xs.length]

private theorem sumAltRunsGe2_eq_ge3_plus_len2 (ls : List (List Nat)) : sumAltRunsGe2 ls = sumAltRunsGe3 ls + countLen2 ls := by
  induction ls with
  | nil => rfl
  | cons s rest ih =>
    change (if Nat.blt 1 s.length then altRuns s else 0) + sumAltRunsGe2 rest =
      ((if Nat.blt 2 s.length then altRuns s else 0) + sumAltRunsGe3 rest) + ((if s.length == 2 then 1 else 0) + countLen2 rest)
    rw [ih]
    cases s with
    | nil => change 0 + (sumAltRunsGe3 rest + countLen2 rest) = (0 + sumAltRunsGe3 rest) + (0 + countLen2 rest); rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    | cons a as =>
      cases as with
      | nil => change 0 + (sumAltRunsGe3 rest + countLen2 rest) = (0 + sumAltRunsGe3 rest) + (0 + countLen2 rest); rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
      | cons b bs =>
        cases bs with
        | nil => change 1 + (sumAltRunsGe3 rest + countLen2 rest) = (0 + sumAltRunsGe3 rest) + (1 + countLen2 rest); rw [Nat.zero_add, nat_add_left_comm 1 (sumAltRunsGe3 rest) (countLen2 rest)]
        | cons c cs =>
          have h1 : Nat.blt 1 (a :: b :: c :: cs).length = true := nat_lt_blt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 cs.length))
          have h2 : Nat.blt 2 (a :: b :: c :: cs).length = true := nat_lt_blt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 cs.length))
          have h3 : ((a :: b :: c :: cs).length == 2) = false := rfl
          rw [h1, h2, h3]
          change altRuns (a :: b :: c :: cs) + (sumAltRunsGe3 rest + countLen2 rest) = (altRuns (a :: b :: c :: cs) + sumAltRunsGe3 rest) + (0 + countLen2 rest)
          rw [Nat.zero_add, Nat.add_assoc]

theorem tFast_eq_sumAltRunsGe3 (xs : List Nat) : sumAltRunsGe3 (allSubseqs xs) = tFast xs := by
  have h1 := s2Fast_eq_sumAltRunsGe2 xs
  rw [sumAltRunsGe2_eq_ge3_plus_len2, countLen2_allSubseqs] at h1
  unfold tFast
  exact (nat_sub_eq_of_add h1).symm

theorem kenwu_pr27_roller_coaster_n17_witness :
    isPerm1ToN 17 kenwuPr27Witness17 = true ∧
    (∀ i : Fin 8,
      let s := listGetNat i.val kenwuPr27Witness17 + listGetNat (16 - i.val) kenwuPr27Witness17
      if i.val == 3 || i.val == 5 then s = 26 else s % 2 = 1) ∧
    listGetNat 8 kenwuPr27Witness17 = 7 ∧
    sumAltRunsGe3 (allSubseqs kenwuPr27Witness17) = 798783 := by
  rw [tFast_eq_sumAltRunsGe3]
  decide

end PetersenAndDials

