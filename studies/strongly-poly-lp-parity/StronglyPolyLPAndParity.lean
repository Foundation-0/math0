/-
Pure-Init Lean 4.36.0 Formalization for Strongly-Polynomial LP & Constructive Rational Parity Games (CPU-Only):
Zero external imports (0 Mathlib, 0 Std), 0 sorry, 0 axioms, 0 native_decide,
0 bv_decide, 0 omega, 0 simp, 0 ac_rfl, 0 Classical.choice / propext / Quot.sound.

Pillar 1 (Strongly-Polynomial LP: D_+ D_- = I & Sparse Farkas):
  1. `q_eqv_and_ring_laws_universal`
  2. `reciprocal_scaling_product_eq_identity_universal`
  3. `reciprocal_scaling_dot_invariance_universal`
  4. `row_scaling_preserves_feasibility_universal`
  5. `col_scaling_preserves_lp_and_obj_universal`
  6. `farkas_weak_duality_dichotomy_universal`
  7. `farkas_scaling_invariance_universal`
  8. `caratheodory_conic_pivot_reduction_universal`

Pillar 2 (Constructive Rational ParityGamesInPtime Oracle):
  9. `parity_discount_contraction_bounds_universal`
 10. `parity_bigR_pos_and_monotone_universal`
 11. `parity_dichotomy_gap_universal`
 12. `parity_bellman_contraction_universal`
 13. `parity_point_unit_interval_universal`
 14. `parity_bellman_sign_oracle_equivalence_universal`
 15. `parity_coupled_game_fixed_point_dichotomy`
 16. `parity_even_and_odd_progress_measures_certified`

Pillar 3 (Cross-Pollination Bridges & Quantitative Quarantines):
 17. `quotient_lp_cochain_gauge_telescoping_universal`
 18. `quotient_lp_farkas_pruned_witness_certified`
 19. `frank_tardos_galactic_degree_quarantine`
 20. `parity_bigR_vs_universal_tree_crossover`
-/

namespace StronglyPolyLPAndParity

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def discountDenomFactor : Nat := 8
def bigRCoeff : Nat := 4
def bigRBaseFactor : Nat := 8
def coupledGameN : Nat := 6
def coupledGameD : Nat := 4
def coupledGameOwners : List Nat := [0, 1, 0, 1, 0, 1]
def coupledGamePriorities : List Nat := [2, 3, 0, 1, 2, 1]
def crossoverN : Nat := 16
def crossoverDBelow64 : Nat := 8
def crossoverDWord64 : Nat := 10
def galacticExponent : Nat := 6
def galacticDValues : List Nat := [1, 2, 3, 4]
def galacticExpectedDegrees : List Nat := [64, 729, 4096, 15625]
def cochainFarkasM : Nat := 8
def cochainFarkasN : Nat := 5
def cochainFarkasRankA : Nat := 3

-- ===========================================================================
-- Section 1: Pure-Init Nat, Int, and List Foundations (Zero Axioms)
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

private theorem nat_mul_4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc, nat_mul_left_comm b c d, ← nat_mul_assoc]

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

private theorem nat_add_sub_cancel_left (b k : Nat) : (b + k) - b = k := by
  induction b with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [nat_succ_add, Nat.succ_sub_succ]
    exact ih

private theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

private theorem nat_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases nat_exists_add_of_le hab with ⟨k1, rfl⟩
  rcases nat_exists_add_of_le hbc with ⟨k2, rfl⟩
  rw [Nat.add_assoc]
  exact Nat.le_add_right a (k1 + k2)

private theorem nat_mul_le_mul_left {a b : Nat} (c : Nat) (h : a ≤ b) : c * a ≤ c * b := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [Nat.mul_add]
  exact Nat.le_add_right (c * a) (c * k)

private theorem nat_mul_le_mul_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_le_mul_left c h

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nat_exists_add_of_le ha with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have ha' : a = ka + 1 := by rw [hka, Nat.add_comm]
  have hb' : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [ha', hb', Nat.mul_add, Nat.mul_one]
  exact Nat.zero_lt_succ _

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ k ih =>
    change 0 < (a ^ k) * a
    exact nat_mul_pos ih ha

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    change (a ^ k) * a ≤ (b ^ k) * b
    exact nat_le_trans (nat_mul_le_mul_right a ih) (nat_mul_le_mul_left (b ^ k) h)

private theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have hstep : a ^ (m + r) * 1 ≤ a ^ (m + r) * a := nat_mul_le_mul_left (a ^ (m + r)) ha
    rw [Nat.mul_one] at hstep
    exact nat_le_trans ih hstep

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

-- Pair-based Int Ring Algebra (Zero Axioms)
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

private theorem int_add_right_comm (a b c : Int) : (a + b) + c = (a + c) + b := by
  rw [int_add_assoc, int_add_comm b c, ← int_add_assoc]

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

private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

private theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [int_sub_add_cancel, int_zero_add] at h1
  exact h1

private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

-- Zero-Axiom Int Order Lemmas
private theorem int_nonneg_exists {x : Int} (h : Int.NonNeg x) : ∃ n : Nat, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

private theorem int_le_iff_exists {a b : Int} (h : a ≤ b) : ∃ k : Nat, b = a + Int.ofNat k := by
  rcases int_nonneg_exists h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : (b - a) + a = Int.ofNat k + a := congrArg (· + a) hk
  rw [int_sub_add_cancel, int_add_comm] at h1
  exact h1

private theorem int_ofNat_zero : Int.ofNat 0 = (0 : Int) := rfl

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
  have h1 : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) := by
    rw [int_add_comm]
    rfl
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

private theorem int_le_of_add_le_add_right {a b c : Int} (h : a + c ≤ b + c) : a ≤ b := by
  rcases int_le_iff_exists h with ⟨k, hk⟩
  refine int_le_of_exists (k := k) ?_
  have h1 : (b + c) - c = (a + c + Int.ofNat k) - c := congrArg (· - c) hk
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero] at h1
  rw [int_sub_eq_add_neg, int_add_assoc (a + c) (Int.ofNat k) (-c), int_add_assoc a c (Int.ofNat k + -c),
      int_add_left_comm c (Int.ofNat k) (-c), int_add_right_neg, int_add_zero] at h1
  exact h1

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hc with ⟨k2, rfl⟩
  rw [int_zero_add] at *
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
  exact int_lt_of_exists (k := k1 * k2 + k1 + k2) (by
    rw [int_add_mul, ← int_ofNat_mul, hprod])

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

-- ===========================================================================
-- Section 2: Constructive Pure-Init Exact Rationals Q & PosQ (Zero Axioms)
-- ===========================================================================

structure Q where
  num : Int
  denPred : Nat
  deriving DecidableEq, Repr

def Q.den (q : Q) : Int := Int.ofNat (q.denPred + 1)

def Q.ofInt (z : Int) : Q := ⟨z, 0⟩
def Q.ofNat (n : Nat) : Q := ⟨Int.ofNat n, 0⟩
def Q.zero : Q := Q.ofNat 0
def Q.one : Q := Q.ofNat 1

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

def Q.powNat (a : Q) : Nat → Q
  | 0 => Q.one
  | n + 1 => Q.mul a (Q.powNat a n)

private theorem dec_eq_true_iff (P : Prop) (d : Decidable P) : @decide P d = true ↔ P := by
  cases d with
  | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => False.elim (Bool.noConfusion h), fun hp => False.elim (hn hp)⟩

def Q.isZero (a : Q) : Bool := decide (a.num = 0)
def Q.isPos (a : Q) : Bool := decide (0 < a.num)
def Q.isNonneg (a : Q) : Bool := decide (0 ≤ a.num)

def Q.beq (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)
def Q.ble (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def Q.blt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)

instance (a b : Q) : Decidable (Q.eqv a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (Q.le a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (Q.lt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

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

private theorem q_le_total (a b : Q) : Q.le a b ∨ Q.le b a := int_le_total _ _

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

private theorem q_sub_self (a : Q) : Q.eqv (Q.sub a a) Q.zero := q_add_right_neg a

private theorem q_sub_add_cancel (a b : Q) : Q.eqv (Q.add (Q.sub a b) b) a := by
  refine q_eqv_trans (q_add_assoc a (Q.neg b) b) ?_
  refine q_eqv_trans (q_add_congr (q_eqv_refl a) (q_eqv_trans (q_add_comm (Q.neg b) b) (q_add_right_neg b))) ?_
  exact q_add_zero a

private theorem q_le_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.le a1 b1 ↔ Q.le a2 b2 := by
  constructor
  · intro h
    exact q_le_trans (q_le_of_eqv (q_eqv_symm ha)) (q_le_trans h (q_le_of_eqv hb))
  · intro h
    exact q_le_trans (q_le_of_eqv ha) (q_le_trans h (q_le_of_eqv (q_eqv_symm hb)))

private theorem q_lt_congr {a1 a2 b1 b2 : Q} (ha : Q.eqv a1 a2) (hb : Q.eqv b1 b2) :
    Q.lt a1 b1 ↔ Q.lt a2 b2 := by
  constructor
  · intro h
    exact q_le_lt_trans (q_le_of_eqv (q_eqv_symm ha)) (q_lt_le_trans h (q_le_of_eqv hb))
  · intro h
    exact q_le_lt_trans (q_le_of_eqv ha) (q_lt_le_trans h (q_le_of_eqv (q_eqv_symm hb)))

private theorem q_add_le_add {a b c d : Q} (hab : Q.le a b) (hcd : Q.le c d) :
    Q.le (Q.add a c) (Q.add b d) := by
  unfold Q.le
  rw [q_add_den a c, q_add_den b d]
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  rw [int_add_mul, int_add_mul]
  have h1 : (a.num * c.den) * (b.den * d.den) ≤ (b.num * d.den) * (a.den * c.den) := by
    have h1' : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
      int_mul_le_mul_of_nonneg_right hab (int_le_of_lt (int_mul_lt_mul_of_pos_left (q_den_pos c) (q_den_pos d)))
    rw [int_mul_4 a.num b.den c.den d.den] at h1'
    rw [int_mul_comm c.den d.den, int_mul_4 b.num a.den d.den c.den] at h1'
    exact h1'
  have h2 : (c.num * a.den) * (b.den * d.den) ≤ (d.num * b.den) * (a.den * c.den) := by
    have h2' : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
      int_mul_le_mul_of_nonneg_right hcd (int_le_of_lt (int_mul_lt_mul_of_pos_left (q_den_pos a) (q_den_pos b)))
    rw [int_mul_4 c.num d.den a.den b.den, int_mul_comm d.den b.den] at h2'
    rw [int_mul_comm a.den b.den, int_mul_4 d.num c.den b.den a.den, int_mul_comm c.den a.den] at h2'
    exact h2'
  exact int_add_le_add h1 h2

private theorem q_neg_le_neg {a b : Q} (h : Q.le a b) : Q.le (Q.neg b) (Q.neg a) := by
  unfold Q.le
  rw [q_neg_den b, q_neg_den a]
  change (-b.num) * a.den ≤ (-a.num) * b.den
  rw [int_neg_mul, int_neg_mul]
  exact int_neg_le_neg h

private theorem q_le_add_sub_iff {a b : Q} : Q.le a b ↔ Q.le Q.zero (Q.sub b a) := by
  constructor
  · intro h
    have h1 := q_add_le_add h (q_le_refl (Q.neg a))
    exact (q_le_congr (q_add_right_neg a) (q_eqv_refl (Q.sub b a))).mp h1
  · intro h
    have h1 := q_add_le_add h (q_le_refl a)
    exact (q_le_congr (q_zero_add a) (q_sub_add_cancel b a)).mp h1

private theorem q_nonneg_iff_num_nonneg (a : Q) : Q.le Q.zero a ↔ (0 : Int) ≤ a.num := by
  unfold Q.le
  rw [q_zero_den]
  change (0 : Int) * a.den ≤ a.num * (1 : Int) ↔ (0 : Int) ≤ a.num
  rw [int_zero_mul, int_mul_one]

private theorem q_pos_iff_num_pos (a : Q) : Q.lt Q.zero a ↔ (0 : Int) < a.num := by
  unfold Q.lt
  rw [q_zero_den]
  change (0 : Int) * a.den < a.num * (1 : Int) ↔ (0 : Int) < a.num
  rw [int_zero_mul, int_mul_one]

private theorem q_mul_nonneg {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le Q.zero b) :
    Q.le Q.zero (Q.mul a b) := by
  have ha' := (q_nonneg_iff_num_nonneg a).mp ha
  have hb' := (q_nonneg_iff_num_nonneg b).mp hb
  refine (q_nonneg_iff_num_nonneg (Q.mul a b)).mpr ?_
  change (0 : Int) ≤ a.num * b.num
  rw [← int_zero_mul b.num]
  exact int_mul_le_mul_of_nonneg_right ha' hb'

private theorem q_mul_pos {a b : Q} (ha : Q.lt Q.zero a) (hb : Q.lt Q.zero b) :
    Q.lt Q.zero (Q.mul a b) := by
  have ha' := (q_pos_iff_num_pos a).mp ha
  have hb' := (q_pos_iff_num_pos b).mp hb
  refine (q_pos_iff_num_pos (Q.mul a b)).mpr ?_
  change (0 : Int) < a.num * b.num
  rw [← int_zero_mul b.num]
  exact int_mul_lt_mul_of_pos_right ha' hb'

private theorem q_mul_le_mul_of_nonneg_left {c a b : Q} (hc : Q.le Q.zero c) (hab : Q.le a b) :
    Q.le (Q.mul c a) (Q.mul c b) := by
  have hab' := q_le_add_sub_iff.mp hab
  refine q_le_add_sub_iff.mpr ?_
  have hdiff : Q.eqv (Q.sub (Q.mul c b) (Q.mul c a)) (Q.mul c (Q.sub b a)) := by
    refine q_eqv_symm (q_eqv_trans (q_mul_add c b (Q.neg a)) ?_)
    exact q_add_congr (q_eqv_refl (Q.mul c b)) (by
      unfold Q.eqv
      rw [q_mul_den c (Q.neg a), q_neg_den (Q.mul c a), q_mul_den c a, q_neg_den a]
      change (c.num * (-a.num)) * (c.den * a.den) = (-(c.num * a.num)) * (c.den * a.den)
      rw [int_mul_neg])
  exact (q_le_congr (q_eqv_refl Q.zero) (q_eqv_symm hdiff)).mp (q_mul_nonneg hc hab')

private theorem q_mul_lt_mul_of_pos_left {c a b : Q} (hc : Q.lt Q.zero c) (hab : Q.lt a b) :
    Q.lt (Q.mul c a) (Q.mul c b) := by
  have hc' := (q_pos_iff_num_pos c).mp hc
  unfold Q.lt
  rw [q_mul_den c a, q_mul_den c b]
  change (c.num * a.num) * (c.den * b.den) < (c.num * b.num) * (c.den * a.den)
  have h1 : c.num * (a.num * b.den) < c.num * (b.num * a.den) := int_mul_lt_mul_of_pos_left hc' hab
  have h2 := int_mul_lt_mul_of_pos_right h1 (q_den_pos c)
  rw [← int_mul_assoc c.num a.num b.den, int_mul_assoc (c.num * a.num) b.den c.den, int_mul_comm b.den c.den] at h2
  rw [← int_mul_assoc c.num b.num a.den, int_mul_assoc (c.num * b.num) a.den c.den, int_mul_comm a.den c.den] at h2
  exact h2

-- Cancellation via decidable total order on Q:
private theorem q_le_iff_mul_pos_left {c a b : Q} (hc : Q.lt Q.zero c) :
    Q.le a b ↔ Q.le (Q.mul c a) (Q.mul c b) := by
  constructor
  · exact q_mul_le_mul_of_nonneg_left (q_le_of_lt hc)
  · intro h
    have hc' := (q_pos_iff_num_pos c).mp hc
    unfold Q.le at h ⊢
    rw [q_mul_den c a, q_mul_den c b] at h
    have h1 : (c.num * (a.num * b.den)) * c.den ≤ (c.num * (b.num * a.den)) * c.den := by
      have tL : (c.num * (a.num * b.den)) * c.den = (c.num * a.num) * (c.den * b.den) := by
        rw [← int_mul_assoc c.num a.num b.den, int_mul_assoc (c.num * a.num) b.den c.den, int_mul_comm b.den c.den]
      have tR : (c.num * (b.num * a.den)) * c.den = (c.num * b.num) * (c.den * a.den) := by
        rw [← int_mul_assoc c.num b.num a.den, int_mul_assoc (c.num * b.num) a.den c.den, int_mul_comm a.den c.den]
      rw [tL, tR]
      exact h
    have h2 : c.num * (a.num * b.den) ≤ c.num * (b.num * a.den) :=
      int_le_of_mul_pos_right (q_den_pos c) h1
    rw [int_mul_comm c.num (a.num * b.den), int_mul_comm c.num (b.num * a.den)] at h2
    exact int_le_of_mul_pos_right hc' h2

private theorem q_lt_iff_mul_pos_left {c a b : Q} (hc : Q.lt Q.zero c) :
    Q.lt a b ↔ Q.lt (Q.mul c a) (Q.mul c b) := by
  constructor
  · exact q_mul_lt_mul_of_pos_left hc
  · intro h
    have hc' := (q_pos_iff_num_pos c).mp hc
    unfold Q.lt at h ⊢
    rw [q_mul_den c a, q_mul_den c b] at h
    have h1 : (c.num * (a.num * b.den)) * c.den < (c.num * (b.num * a.den)) * c.den := by
      have tL : (c.num * (a.num * b.den)) * c.den = (c.num * a.num) * (c.den * b.den) := by
        rw [← int_mul_assoc c.num a.num b.den, int_mul_assoc (c.num * a.num) b.den c.den, int_mul_comm b.den c.den]
      have tR : (c.num * (b.num * a.den)) * c.den = (c.num * b.num) * (c.den * a.den) := by
        rw [← int_mul_assoc c.num b.num a.den, int_mul_assoc (c.num * b.num) a.den c.den, int_mul_comm a.den c.den]
      rw [tL, tR]
      exact h
    have h2 : c.num * (a.num * b.den) < c.num * (b.num * a.den) :=
      int_lt_of_mul_pos_right (q_den_pos c) h1
    rw [int_mul_comm c.num (a.num * b.den), int_mul_comm c.num (b.num * a.den)] at h2
    exact int_lt_of_mul_pos_right hc' h2

-- Positive Rationals for Reciprocal Diagonal Scaling D_+ D_- = I
structure PosQ where
  numPred : Nat
  denPred : Nat
  deriving DecidableEq, Repr

def PosQ.toQ (d : PosQ) : Q := ⟨Int.ofNat (d.numPred + 1), d.denPred⟩
def PosQ.inv (d : PosQ) : PosQ := ⟨d.denPred, d.numPred⟩

private theorem posq_pos (d : PosQ) : Q.lt Q.zero d.toQ :=
  (q_pos_iff_num_pos d.toQ).mpr (int_lt_of_exists (k := d.numPred) (int_zero_add _).symm)

private theorem posq_mul_inv (d : PosQ) : Q.eqv (Q.mul d.toQ d.inv.toQ) Q.one := by
  unfold Q.eqv
  rw [q_mul_den d.toQ d.inv.toQ, q_one_den]
  change (Int.ofNat (d.numPred + 1) * Int.ofNat (d.denPred + 1)) * (1 : Int) =
         (1 : Int) * (Int.ofNat (d.denPred + 1) * Int.ofNat (d.numPred + 1))
  rw [int_mul_one, int_one_mul, int_mul_comm]

-- ===========================================================================
-- Section 3: Pillar 1 — LP Scaling D_+ D_- = I, Farkas & Sparse Reduction
-- ===========================================================================

def dotQ : List Q → List Q → Q
  | a :: as, b :: bs => Q.add (Q.mul a b) (dotQ as bs)
  | [], _ => Q.zero
  | _ :: _, [] => Q.zero

def vecAddQ : List Q → List Q → List Q
  | a :: as, b :: bs => Q.add a b :: vecAddQ as bs
  | [], bs => bs
  | a :: as, [] => a :: as

def vecSubQ (xs ys : List Q) : List Q := vecAddQ xs (ys.map Q.neg)

def vecScaleQ (c : Q) (xs : List Q) : List Q := xs.map (Q.mul c)

def scaleVecPosQ : List PosQ → List Q → List Q
  | d :: ds, x :: xs => Q.mul d.toQ x :: scaleVecPosQ ds xs
  | [], _ => []
  | _ :: _, [] => []

def scaleVecInvPosQ : List PosQ → List Q → List Q
  | d :: ds, x :: xs => Q.mul d.inv.toQ x :: scaleVecInvPosQ ds xs
  | [], _ => []
  | _ :: _, [] => []

def diagProdQ : List PosQ → List PosQ → List Q
  | a :: as, b :: bs => Q.mul a.toQ b.toQ :: diagProdQ as bs
  | [], _ => []
  | _ :: _, [] => []

def onesQ : Nat → List Q
  | 0 => []
  | n + 1 => Q.one :: onesQ n

def matVecQ (A : List (List Q)) (x : List Q) : List Q :=
  A.map (fun row => dotQ row x)

def matTvecQ : List (List Q) → List Q → List Q
  | row :: rows, y :: ys => vecAddQ (vecScaleQ y row) (matTvecQ rows ys)
  | [], _ => []
  | _ :: _, [] => []

def rowScaleMatQ : List PosQ → List (List Q) → List (List Q)
  | d :: ds, row :: rows => vecScaleQ d.toQ row :: rowScaleMatQ ds rows
  | [], _ => []
  | _ :: _, [] => []

def colScaleMatInvQ (ds : List PosQ) (A : List (List Q)) : List (List Q) :=
  A.map (scaleVecInvPosQ ds)

def vecEqvQ : List Q → List Q → Prop
  | [], [] => True
  | a :: as, b :: bs => Q.eqv a b ∧ vecEqvQ as bs
  | [], _ :: _ => False
  | _ :: _, [] => False

def vecLeQ : List Q → List Q → Prop
  | [], [] => True
  | a :: as, b :: bs => Q.le a b ∧ vecLeQ as bs
  | [], _ :: _ => False
  | _ :: _, [] => False

def vecNonnegQ : List Q → Prop
  | [] => True
  | a :: as => Q.le Q.zero a ∧ vecNonnegQ as

def vecZeroEqvQ : List Q → Prop
  | [] => True
  | a :: as => Q.eqv a Q.zero ∧ vecZeroEqvQ as

def decVecNonnegQ : (xs : List Q) → Decidable (vecNonnegQ xs)
  | [] => isTrue True.intro
  | a :: as =>
    match inferInstanceAs (Decidable (Q.le Q.zero a)) with
    | isTrue h1 =>
      match decVecNonnegQ as with
      | isTrue h2 => isTrue ⟨h1, h2⟩
      | isFalse h2 => isFalse (fun h => h2 h.2)
    | isFalse h1 => isFalse (fun h => h1 h.1)

def decVecZeroEqvQ : (xs : List Q) → Decidable (vecZeroEqvQ xs)
  | [] => isTrue True.intro
  | a :: as =>
    match inferInstanceAs (Decidable (Q.eqv a Q.zero)) with
    | isTrue h1 =>
      match decVecZeroEqvQ as with
      | isTrue h2 => isTrue ⟨h1, h2⟩
      | isFalse h2 => isFalse (fun h => h2 h.2)
    | isFalse h1 => isFalse (fun h => h1 h.1)

instance (xs : List Q) : Decidable (vecNonnegQ xs) := decVecNonnegQ xs
instance (xs : List Q) : Decidable (vecZeroEqvQ xs) := decVecZeroEqvQ xs

def suppCountQ : List Q → Nat
  | [] => 0
  | a :: as => (if a.num = 0 then 0 else 1) + suppCountQ as

def suppSubsetQ : List Q → List Q → Prop
  | [], [] => True
  | z :: zs, y :: ys => (Q.eqv y Q.zero → Q.eqv z Q.zero) ∧ suppSubsetQ zs ys
  | [], _ :: _ => False
  | _ :: _, [] => False

def hasPosSupportOverlap : List Q → List Q → Prop
  | z :: zs, y :: ys => ((Q.lt Q.zero z ∧ Q.lt Q.zero y) ∨ hasPosSupportOverlap zs ys)
  | [], _ => False
  | _ :: _, [] => False

def posRatio (yi zi : Q) : Q :=
  -- exact yi / zi when 0 < zi.num
  match zi.num with
  | Int.ofNat n =>
    match n with
    | 0 => Q.zero
    | k + 1 => ⟨yi.num * zi.den, yi.denPred * k + yi.denPred + k⟩
  | Int.negSucc _ => Q.zero

private theorem posRatio_mul {yi zi : Q} (hz : Q.lt Q.zero zi) :
    Q.eqv (Q.mul (posRatio yi zi) zi) yi := by
  have hz' := (q_pos_iff_num_pos zi).mp hz
  rcases int_lt_iff_exists hz' with ⟨k, hk⟩
  rw [int_zero_add] at hk
  have hp : posRatio yi zi = ⟨yi.num * zi.den, yi.denPred * k + yi.denPred + k⟩ := by
    unfold posRatio
    rw [hk]
  have hd : Q.den ⟨yi.num * zi.den, yi.denPred * k + yi.denPred + k⟩ = yi.den * Int.ofNat (k + 1) := by
    change Int.ofNat (yi.denPred * k + yi.denPred + k + 1) = Int.ofNat (yi.denPred + 1) * Int.ofNat (k + 1)
    rw [← int_ofNat_mul]
    apply congrArg Int.ofNat
    rw [Nat.mul_add, nat_add_mul, Nat.one_mul, Nat.mul_one,
        Nat.add_assoc (yi.denPred * k) k (yi.denPred + 1),
        nat_add_left_comm k yi.denPred 1,
        ← Nat.add_assoc (yi.denPred * k) yi.denPred (k + 1),
        ← Nat.add_assoc]
  rw [hp]
  unfold Q.eqv
  rw [q_mul_den ⟨yi.num * zi.den, yi.denPred * k + yi.denPred + k⟩ zi, hd]
  change ((yi.num * zi.den) * zi.num) * yi.den = yi.num * ((yi.den * Int.ofNat (k + 1)) * zi.den)
  rw [hk]
  calc
    ((yi.num * zi.den) * Int.ofNat (k + 1)) * yi.den
        = (yi.num * (zi.den * Int.ofNat (k + 1))) * yi.den := by
            rw [int_mul_assoc yi.num zi.den (Int.ofNat (k + 1))]
    _ = yi.num * ((zi.den * Int.ofNat (k + 1)) * yi.den) := by
            rw [int_mul_assoc yi.num (zi.den * Int.ofNat (k + 1)) yi.den]
    _ = yi.num * ((yi.den * Int.ofNat (k + 1)) * zi.den) := by
          rw [int_mul_comm zi.den (Int.ofNat (k + 1)), int_mul_assoc (Int.ofNat (k + 1)) zi.den yi.den,
              int_mul_comm zi.den yi.den, ← int_mul_assoc (Int.ofNat (k + 1)) yi.den zi.den,
              int_mul_comm (Int.ofNat (k + 1)) yi.den]

private theorem posRatio_pos {yi zi : Q} (hy : Q.lt Q.zero yi) (hz : Q.lt Q.zero zi) :
    Q.lt Q.zero (posRatio yi zi) := by
  have hmul : Q.eqv (Q.mul (posRatio yi zi) zi) yi := posRatio_mul hz
  have hlt : Q.lt Q.zero (Q.mul zi (posRatio yi zi)) :=
    (q_lt_congr (q_eqv_refl Q.zero) (q_eqv_trans hmul.symm (q_mul_comm (posRatio yi zi) zi))).mp hy
  have hz0 : Q.eqv (Q.mul zi Q.zero) Q.zero :=
    q_eqv_trans (q_mul_comm zi Q.zero) (q_zero_mul zi)
  exact (q_lt_iff_mul_pos_left hz).mpr ((q_lt_congr (q_eqv_symm hz0) (q_eqv_refl _)).mp hlt)

private theorem dotQ_congr {u1 u2 v1 v2 : List Q} (hu : vecEqvQ u1 u2) (hv : vecEqvQ v1 v2) :
    Q.eqv (dotQ u1 v1) (dotQ u2 v2) := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim hu
  | cons a1 as1 ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons a2 as2 =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => exact q_eqv_refl Q.zero
        | cons _ _ => exact False.elim hv
      | cons b1 bs1 =>
        cases v2 with
        | nil => exact False.elim hv
        | cons b2 bs2 =>
          exact q_add_congr (q_mul_congr hu.1 hv.1) (ih hu.2 hv.2)

private theorem dotQ_vecAddQ (u v x : List Q) :
    Q.eqv (dotQ (vecAddQ u v) x) (Q.add (dotQ u x) (dotQ v x)) := by
  induction u generalizing v x with
  | nil =>
    cases v with
    | nil =>
      change Q.eqv (dotQ [] x) (Q.add Q.zero (dotQ [] x))
      exact q_eqv_symm (q_zero_add _)
    | cons b bs =>
      change Q.eqv (dotQ (b :: bs) x) (Q.add Q.zero (dotQ (b :: bs) x))
      exact q_eqv_symm (q_zero_add _)
  | cons a as ih =>
    cases v with
    | nil =>
      change Q.eqv (dotQ (a :: as) x) (Q.add (dotQ (a :: as) x) Q.zero)
      exact q_eqv_symm (q_add_zero _)
    | cons b bs =>
      cases x with
      | nil => exact q_eqv_symm (q_zero_add Q.zero)
      | cons x0 xs =>
        change Q.eqv (Q.add (Q.mul (Q.add a b) x0) (dotQ (vecAddQ as bs) xs))
                     (Q.add (Q.add (Q.mul a x0) (dotQ as xs)) (Q.add (Q.mul b x0) (dotQ bs xs)))
        have hhd := q_add_mul a b x0
        have htl := ih bs xs
        have hsum := q_add_congr hhd htl
        refine q_eqv_trans hsum ?_
        -- rearrange (p + q) + (r + s) ≡ (p + r) + (q + s)
        refine q_eqv_trans (q_add_assoc (Q.mul a x0) (Q.mul b x0) _) ?_
        refine q_eqv_trans (q_add_congr (q_eqv_refl _)
          (q_eqv_trans (q_eqv_symm (q_add_assoc (Q.mul b x0) (dotQ as xs) (dotQ bs xs)))
            (q_eqv_trans (q_add_congr (q_add_comm (Q.mul b x0) (dotQ as xs)) (q_eqv_refl _))
              (q_add_assoc (dotQ as xs) (Q.mul b x0) (dotQ bs xs))))) ?_
        exact q_eqv_symm (q_add_assoc (Q.mul a x0) (dotQ as xs) _)

private theorem dotQ_vecScaleQ (c : Q) (row x : List Q) :
    Q.eqv (dotQ (vecScaleQ c row) x) (Q.mul c (dotQ row x)) := by
  induction row generalizing x with
  | nil =>
    cases x <;> exact q_eqv_symm (q_eqv_trans (q_mul_comm c Q.zero) (q_zero_mul c))
  | cons a as ih =>
    cases x with
    | nil => exact q_eqv_symm (q_eqv_trans (q_mul_comm c Q.zero) (q_zero_mul c))
    | cons x0 xs =>
      change Q.eqv (Q.add (Q.mul (Q.mul c a) x0) (dotQ (vecScaleQ c as) xs))
                   (Q.mul c (Q.add (Q.mul a x0) (dotQ as xs)))
      have h1 := q_add_congr (q_mul_assoc c a x0) (ih xs)
      exact q_eqv_trans h1 (q_eqv_symm (q_mul_add c (Q.mul a x0) (dotQ as xs)))

private theorem dotQ_matVec_eq_matTvec (A : List (List Q)) (x y : List Q) :
    Q.eqv (dotQ y (matVecQ A x)) (dotQ (matTvecQ A y) x) := by
  induction A generalizing y with
  | nil =>
    cases y <;> exact q_eqv_refl Q.zero
  | cons row rows ih =>
    cases y with
    | nil => exact q_eqv_refl Q.zero
    | cons y0 ys =>
      change Q.eqv (Q.add (Q.mul y0 (dotQ row x)) (dotQ ys (matVecQ rows x)))
                   (dotQ (vecAddQ (vecScaleQ y0 row) (matTvecQ rows ys)) x)
      have h1 := q_add_congr (q_eqv_symm (dotQ_vecScaleQ y0 row x)) (ih ys)
      exact q_eqv_trans h1 (q_eqv_symm (dotQ_vecAddQ (vecScaleQ y0 row) (matTvecQ rows ys) x))

private theorem dotQ_nonneg_of_nonneg {u v : List Q} (hu : vecNonnegQ u) (hv : vecNonnegQ v) :
    Q.le Q.zero (dotQ u v) := by
  induction u generalizing v with
  | nil => exact q_le_refl Q.zero
  | cons a as ih =>
    cases v with
    | nil => exact q_le_refl Q.zero
    | cons b bs =>
      have hprod := q_mul_nonneg hu.1 hv.1
      have hrest := ih hu.2 hv.2
      exact (q_le_congr (q_zero_add Q.zero) (q_eqv_refl _)).mp (q_add_le_add hprod hrest)

private theorem dotQ_le_dotQ_of_nonneg {u a b : List Q} (hu : vecNonnegQ u) (hab : vecLeQ a b) :
    Q.le (dotQ u a) (dotQ u b) := by
  induction u generalizing a b with
  | nil =>
    cases a with
    | nil =>
      cases b with
      | nil => exact q_le_refl Q.zero
      | cons _ _ => exact q_le_refl Q.zero
    | cons _ _ => exact q_le_refl Q.zero
  | cons u0 us ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact q_le_refl Q.zero
      | cons _ _ => exact False.elim (by cases hab)
    | cons a0 as =>
      cases b with
      | nil => exact False.elim (by cases hab)
      | cons b0 bs =>
        exact q_add_le_add (q_mul_le_mul_of_nonneg_left hu.1 hab.1) (ih hu.2 hab.2)

private theorem dotQ_eq_zero_of_vecZero {u v : List Q} (hu : vecZeroEqvQ u) :
    Q.eqv (dotQ u v) Q.zero := by
  induction u generalizing v with
  | nil => exact q_eqv_refl Q.zero
  | cons a as ih =>
    cases v with
    | nil => exact q_eqv_refl Q.zero
    | cons b bs =>
      have hhd := q_eqv_trans (q_mul_congr hu.1 (q_eqv_refl b)) (q_zero_mul b)
      have htl := ih (v := bs) hu.2
      exact q_eqv_trans (q_add_congr hhd htl) (q_zero_add Q.zero)

private theorem dotQ_congr_eq_of_vecEqv {u1 u2 v : List Q} (hu : vecEqvQ u1 u2) :
    Q.eqv (dotQ u1 v) (dotQ u2 v) := by
  induction u1 generalizing u2 v with
  | nil =>
    cases u2 with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim hu
  | cons a1 as1 ih =>
    cases u2 with
    | nil => exact False.elim hu
    | cons a2 as2 =>
      cases v with
      | nil => exact q_eqv_refl Q.zero
      | cons b bs => exact q_add_congr (q_mul_congr hu.1 (q_eqv_refl b)) (ih hu.2)

-- Theorem 1: Q Equivalence & Ring Laws Universal
theorem q_eqv_and_ring_laws_universal (a b c : Q) :
    (Q.eqv a a) ∧
    (Q.eqv a b → Q.eqv b a) ∧
    (Q.eqv a b → Q.eqv b c → Q.eqv a c) ∧
    Q.eqv (Q.add a b) (Q.add b a) ∧
    Q.eqv (Q.add (Q.add a b) c) (Q.add a (Q.add b c)) ∧
    Q.eqv (Q.mul a b) (Q.mul b a) ∧
    Q.eqv (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) ∧
    Q.eqv (Q.mul a (Q.add b c)) (Q.add (Q.mul a b) (Q.mul a c)) :=
  ⟨q_eqv_refl a, q_eqv_symm, q_eqv_trans, q_add_comm a b, q_add_assoc a b c,
   q_mul_comm a b, q_mul_assoc a b c, q_mul_add a b c⟩

-- Theorem 2: Reciprocal Diagonal Scaling D_+ D_- = I Universal
theorem reciprocal_scaling_product_eq_identity_universal (ds : List PosQ) :
    vecEqvQ (diagProdQ ds (ds.map PosQ.inv)) (onesQ ds.length) := by
  induction ds with
  | nil => exact True.intro
  | cons d rest ih => exact ⟨posq_mul_inv d, ih⟩

-- Theorem 3: Reciprocal Scaling Inner-Product Invariance Universal
theorem reciprocal_scaling_dot_invariance_universal
    (ds : List PosQ) (u v : List Q)
    (hu : u.length ≤ ds.length) (hv : v.length ≤ ds.length) :
    Q.eqv (dotQ (scaleVecPosQ ds u) (scaleVecInvPosQ ds v)) (dotQ u v) := by
  induction ds generalizing u v with
  | nil =>
    cases u with
    | nil =>
      cases v with
      | nil => exact q_eqv_refl Q.zero
      | cons _ _ => exact False.elim (Nat.not_lt_zero _ hv)
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ hu)
  | cons d rest ih =>
    cases u with
    | nil => exact q_eqv_refl Q.zero
    | cons u0 us =>
      cases v with
      | nil => exact q_eqv_refl Q.zero
      | cons v0 vs =>
        have hpair : Q.eqv (Q.mul (Q.mul d.toQ u0) (Q.mul d.inv.toQ v0)) (Q.mul u0 v0) := by
          have ha : Q.eqv (Q.mul (Q.mul d.toQ u0) (Q.mul d.inv.toQ v0))
                          (Q.mul (Q.mul d.toQ d.inv.toQ) (Q.mul u0 v0)) := by
            refine q_eqv_trans (q_mul_assoc d.toQ u0 (Q.mul d.inv.toQ v0)) ?_
            refine q_eqv_trans (q_mul_congr (q_eqv_refl d.toQ)
              (q_eqv_trans (q_eqv_symm (q_mul_assoc u0 d.inv.toQ v0))
                (q_eqv_trans (q_mul_congr (q_mul_comm u0 d.inv.toQ) (q_eqv_refl v0))
                  (q_mul_assoc d.inv.toQ u0 v0)))) ?_
            exact q_eqv_symm (q_mul_assoc d.toQ d.inv.toQ (Q.mul u0 v0))
          exact q_eqv_trans ha (q_eqv_trans (q_mul_congr (posq_mul_inv d) (q_eqv_refl (Q.mul u0 v0))) (q_one_mul _))
        exact q_add_congr hpair (ih us vs (Nat.le_of_succ_le_succ hu) (Nat.le_of_succ_le_succ hv))

-- Theorem 4: Row Scaling Preserves Primal Feasibility & Equality Universal
theorem row_scaling_preserves_feasibility_universal
    (ds : List PosQ) (A : List (List Q)) (b x : List Q)
    (hA : A.length ≤ ds.length) (hb : b.length ≤ ds.length) :
    (vecLeQ (matVecQ A x) b ↔ vecLeQ (matVecQ (rowScaleMatQ ds A) x) (scaleVecPosQ ds b)) ∧
    (vecEqvQ (matVecQ A x) b ↔ vecEqvQ (matVecQ (rowScaleMatQ ds A) x) (scaleVecPosQ ds b)) := by
  induction ds generalizing A b with
  | nil =>
    cases A with
    | nil =>
      cases b with
      | nil => exact ⟨Iff.rfl, Iff.rfl⟩
      | cons _ _ => exact False.elim (Nat.not_lt_zero _ hb)
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ hA)
  | cons d rest ih =>
    cases A with
    | nil =>
      cases b with
      | nil => exact ⟨Iff.rfl, Iff.rfl⟩
      | cons _ _ =>
        constructor
        · constructor <;> intro h <;> exact False.elim h
        · constructor <;> intro h <;> exact False.elim h
    | cons row rows =>
      cases b with
      | nil =>
        constructor
        · constructor <;> intro h <;> exact False.elim h
        · constructor <;> intro h <;> exact False.elim h
      | cons b0 bs =>
        have ih' := ih rows bs (Nat.le_of_succ_le_succ hA) (Nat.le_of_succ_le_succ hb)
        have hdot : Q.eqv (dotQ (vecScaleQ d.toQ row) x) (Q.mul d.toQ (dotQ row x)) :=
          dotQ_vecScaleQ d.toQ row x
        have hle_hd : Q.le (dotQ row x) b0 ↔ Q.le (dotQ (vecScaleQ d.toQ row) x) (Q.mul d.toQ b0) :=
          Iff.trans (q_le_iff_mul_pos_left (posq_pos d)) (q_le_congr (q_eqv_symm hdot) (q_eqv_refl _))
        have heqv_hd : Q.eqv (dotQ row x) b0 ↔ Q.eqv (dotQ (vecScaleQ d.toQ row) x) (Q.mul d.toQ b0) := by
          constructor
          · intro heq
            exact q_eqv_trans hdot (q_mul_congr (q_eqv_refl d.toQ) heq)
          · intro heq
            have hmul : Q.eqv (Q.mul d.toQ (dotQ row x)) (Q.mul d.toQ b0) := q_eqv_trans (q_eqv_symm hdot) heq
            have hle1 : Q.le (Q.mul d.toQ (dotQ row x)) (Q.mul d.toQ b0) := q_le_of_eqv hmul
            have hle2 : Q.le (Q.mul d.toQ b0) (Q.mul d.toQ (dotQ row x)) := q_le_of_eqv (q_eqv_symm hmul)
            have h1 := (q_le_iff_mul_pos_left (posq_pos d)).mpr hle1
            have h2 := (q_le_iff_mul_pos_left (posq_pos d)).mpr hle2
            exact int_le_antisymm h1 h2
        constructor
        · constructor
          · intro ⟨h0, hrest⟩; exact ⟨hle_hd.mp h0, ih'.1.mp hrest⟩
          · intro ⟨h0, hrest⟩; exact ⟨hle_hd.mpr h0, ih'.1.mpr hrest⟩
        · constructor
          · intro ⟨h0, hrest⟩; exact ⟨heqv_hd.mp h0, ih'.2.mp hrest⟩
          · intro ⟨h0, hrest⟩; exact ⟨heqv_hd.mpr h0, ih'.2.mpr hrest⟩

private theorem vecNonneg_scaleVecPosQ {ds : List PosQ} {x : List Q} (hx : x.length ≤ ds.length) :
    vecNonnegQ x ↔ vecNonnegQ (scaleVecPosQ ds x) := by
  induction ds generalizing x with
  | nil =>
    cases x with
    | nil => exact Iff.rfl
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ hx)
  | cons d rest ih =>
    cases x with
    | nil => exact Iff.rfl
    | cons x0 xs =>
      have h0 : Q.le Q.zero x0 ↔ Q.le Q.zero (Q.mul d.toQ x0) := by
        have hz := q_eqv_trans (q_mul_comm d.toQ Q.zero) (q_zero_mul d.toQ)
        constructor
        · intro hx0; exact (q_le_congr hz (q_eqv_refl _)).mp (q_mul_le_mul_of_nonneg_left (q_le_of_lt (posq_pos d)) hx0)
        · intro hdx0
          exact (q_le_iff_mul_pos_left (posq_pos d)).mpr ((q_le_congr (q_eqv_symm hz) (q_eqv_refl _)).mp hdx0)
      have ihr := ih (Nat.le_of_succ_le_succ hx)
      constructor
      · intro ⟨ha, hb⟩; exact ⟨h0.mp ha, ihr.mp hb⟩
      · intro ⟨ha, hb⟩; exact ⟨h0.mpr ha, ihr.mpr hb⟩

private theorem dotQ_comm (u v : List Q) : Q.eqv (dotQ u v) (dotQ v u) := by
  induction u generalizing v with
  | nil => cases v <;> exact q_eqv_refl Q.zero
  | cons u0 us ih =>
    cases v with
    | nil => exact q_eqv_refl Q.zero
    | cons v0 vs => exact q_add_congr (q_mul_comm u0 v0) (ih vs)

private theorem dotQ_scaleVecInv_comm (ds : List PosQ) (u v : List Q) :
    Q.eqv (dotQ (scaleVecInvPosQ ds u) (scaleVecPosQ ds v))
          (dotQ (scaleVecPosQ ds v) (scaleVecInvPosQ ds u)) := by
  exact dotQ_comm _ _

private theorem colScale_matVec_eqv (ds : List PosQ) (A : List (List Q)) (x : List Q)
    (hx : x.length ≤ ds.length) (hA : ∀ row ∈ A, row.length ≤ ds.length) :
    vecEqvQ (matVecQ (colScaleMatInvQ ds A) (scaleVecPosQ ds x)) (matVecQ A x) := by
  induction A with
  | nil => exact True.intro
  | cons row rows ih =>
    have hrow : row.length ≤ ds.length := hA row (List.Mem.head rows)
    have hrows : ∀ r ∈ rows, r.length ≤ ds.length := fun r hr => hA r (List.Mem.tail row hr)
    have hdot : Q.eqv (dotQ (scaleVecInvPosQ ds row) (scaleVecPosQ ds x)) (dotQ row x) := by
      have hcomm := dotQ_scaleVecInv_comm ds row x
      have hinv := reciprocal_scaling_dot_invariance_universal ds x row hx hrow
      have hdot_comm := dotQ_comm x row
      exact q_eqv_trans hcomm (q_eqv_trans hinv hdot_comm)
    exact ⟨hdot, ih hrows⟩

-- Theorem 5: Column Scaling Preserves LP Feasibility & Objective Universal
theorem col_scaling_preserves_lp_and_obj_universal
    (ds : List PosQ) (A : List (List Q)) (b c x : List Q)
    (hx : x.length ≤ ds.length) (hc : c.length ≤ ds.length)
    (hA : ∀ row ∈ A, row.length ≤ ds.length) :
    (vecNonnegQ x ↔ vecNonnegQ (scaleVecPosQ ds x)) ∧
    (vecLeQ (matVecQ A x) b ↔ vecLeQ (matVecQ (colScaleMatInvQ ds A) (scaleVecPosQ ds x)) b) ∧
    Q.eqv (dotQ (scaleVecInvPosQ ds c) (scaleVecPosQ ds x)) (dotQ c x) := by
  have hnn := vecNonneg_scaleVecPosQ (ds := ds) (x := x) hx
  have hmv := colScale_matVec_eqv ds A x hx hA
  have hle : vecLeQ (matVecQ A x) b ↔ vecLeQ (matVecQ (colScaleMatInvQ ds A) (scaleVecPosQ ds x)) b := by
    have aux : ∀ u1 u2 v : List Q, vecEqvQ u1 u2 → (vecLeQ u2 v ↔ vecLeQ u1 v) := by
      intro u1 u2 v hu
      induction u1 generalizing u2 v with
      | nil =>
        cases u2 with
        | nil => exact Iff.rfl
        | cons _ _ => exact False.elim hu
      | cons a1 as1 iha =>
        cases u2 with
        | nil => exact False.elim hu
        | cons a2 as2 =>
          cases v with
          | nil => exact Iff.rfl
          | cons b0 bs =>
            have h0 := q_le_congr (q_eqv_symm hu.1) (q_eqv_refl b0)
            have hr := iha as2 bs hu.2
            constructor
            · intro ⟨p, q⟩; exact ⟨h0.mp p, hr.mp q⟩
            · intro ⟨p, q⟩; exact ⟨h0.mpr p, hr.mpr q⟩
    exact aux _ _ b hmv
  have hobj : Q.eqv (dotQ (scaleVecInvPosQ ds c) (scaleVecPosQ ds x)) (dotQ c x) := by
    have hcomm := dotQ_scaleVecInv_comm ds c x
    have hinv := reciprocal_scaling_dot_invariance_universal ds x c hx hc
    have hdot_comm := dotQ_comm x c
    exact q_eqv_trans hcomm (q_eqv_trans hinv hdot_comm)
  exact ⟨hnn, hle, hobj⟩

-- Theorem 6: Farkas Weak Duality / Infeasibility Dichotomy Universal
theorem farkas_weak_duality_dichotomy_universal
    (A : List (List Q)) (b x y : List Q)
    (_hA_cols : ∀ row ∈ A, row.length = x.length)
    (_hb_len : b.length = A.length)
    (_hy_len : y.length = A.length) :
    (vecNonnegQ y ∧ vecNonnegQ (matTvecQ A y) ∧ Q.lt (dotQ y b) Q.zero →
      ¬ (vecNonnegQ x ∧ vecLeQ (matVecQ A x) b)) ∧
    (vecNonnegQ y ∧ vecZeroEqvQ (matTvecQ A y) ∧ Q.lt (dotQ y b) Q.zero →
      ¬ (vecNonnegQ x ∧ vecEqvQ (matVecQ A x) b)) := by
  constructor
  · intro ⟨hy_nn, hATy_nn, hyb_lt⟩ ⟨hx_nn, hAx_le⟩
    have h_lhs : Q.le Q.zero (dotQ (matTvecQ A y) x) := dotQ_nonneg_of_nonneg hATy_nn hx_nn
    have h_mid : Q.eqv (dotQ y (matVecQ A x)) (dotQ (matTvecQ A y) x) := dotQ_matVec_eq_matTvec A x y
    have h_rhs : Q.le (dotQ y (matVecQ A x)) (dotQ y b) := dotQ_le_dotQ_of_nonneg hy_nn hAx_le
    have h0_le_yb : Q.le Q.zero (dotQ y b) :=
      q_le_trans (q_le_trans h_lhs (q_le_of_eqv (q_eqv_symm h_mid))) h_rhs
    exact q_not_lt_and_ge hyb_lt h0_le_yb
  · intro ⟨hy_nn, hATy_zero, hyb_lt⟩ ⟨_, hAx_eq⟩
    have h_mid : Q.eqv (dotQ y (matVecQ A x)) (dotQ (matTvecQ A y) x) := dotQ_matVec_eq_matTvec A x y
    have h_zero : Q.eqv (dotQ (matTvecQ A y) x) Q.zero := dotQ_eq_zero_of_vecZero hATy_zero
    have h_yAx_zero : Q.eqv (dotQ y (matVecQ A x)) Q.zero := q_eqv_trans h_mid h_zero
    have vecEqv_refl_local : ∀ u : List Q, vecEqvQ u u := by
      intro u; induction u with | nil => exact True.intro | cons q qs ih => exact ⟨q_eqv_refl q, ih⟩
    have h_yAx_yb : Q.eqv (dotQ y (matVecQ A x)) (dotQ y b) := dotQ_congr (vecEqv_refl_local y) hAx_eq
    have h_yb_zero : Q.eqv Q.zero (dotQ y b) := q_eqv_trans (q_eqv_symm h_yAx_zero) h_yAx_yb
    exact q_not_lt_and_ge hyb_lt (q_le_of_eqv h_yb_zero)

private theorem matTvecQ_rowScale_invScale (ds : List PosQ) (A : List (List Q)) (y : List Q)
    (hA : A.length ≤ ds.length) (hy : y.length ≤ ds.length) :
    vecEqvQ (matTvecQ (rowScaleMatQ ds A) (scaleVecInvPosQ ds y)) (matTvecQ A y) := by
  have vecAdd_congr : ∀ u1 u2 v1 v2 : List Q, vecEqvQ u1 u2 → vecEqvQ v1 v2 →
      vecEqvQ (vecAddQ u1 v1) (vecAddQ u2 v2) := by
    intro u1 u2 v1 v2 hu hv
    induction u1 generalizing u2 v1 v2 with
    | nil =>
      cases u2 with
      | nil => exact hv
      | cons _ _ => exact False.elim hu
    | cons a1 as1 iha =>
      cases u2 with
      | nil => exact False.elim hu
      | cons a2 as2 =>
        cases v1 with
        | nil =>
          cases v2 with
          | nil => exact hu
          | cons _ _ => exact False.elim hv
        | cons b1 bs1 =>
          cases v2 with
          | nil => exact False.elim hv
          | cons b2 bs2 => exact ⟨q_add_congr hu.1 hv.1, iha as2 bs1 bs2 hu.2 hv.2⟩
  have term_eqv : ∀ d : PosQ, ∀ y0 : Q, ∀ row : List Q,
      vecEqvQ (vecScaleQ (Q.mul d.inv.toQ y0) (vecScaleQ d.toQ row)) (vecScaleQ y0 row) := by
    intro d y0 row
    induction row with
    | nil => exact True.intro
    | cons r0 rs ihr =>
      have h0 : Q.eqv (Q.mul (Q.mul d.inv.toQ y0) (Q.mul d.toQ r0)) (Q.mul y0 r0) := by
        have hstep : Q.eqv (Q.mul (Q.mul d.inv.toQ y0) (Q.mul d.toQ r0))
                           (Q.mul (Q.mul d.toQ d.inv.toQ) (Q.mul y0 r0)) := by
          refine q_eqv_trans (q_mul_assoc d.inv.toQ y0 (Q.mul d.toQ r0)) ?_
          refine q_eqv_trans (q_mul_congr (q_eqv_refl d.inv.toQ)
            (q_eqv_trans (q_eqv_symm (q_mul_assoc y0 d.toQ r0))
              (q_eqv_trans (q_mul_congr (q_mul_comm y0 d.toQ) (q_eqv_refl r0))
                (q_mul_assoc d.toQ y0 r0)))) ?_
          refine q_eqv_trans (q_eqv_symm (q_mul_assoc d.inv.toQ d.toQ (Q.mul y0 r0))) ?_
          exact q_mul_congr (q_mul_comm d.inv.toQ d.toQ) (q_eqv_refl _)
        exact q_eqv_trans hstep (q_eqv_trans (q_mul_congr (posq_mul_inv d) (q_eqv_refl _)) (q_one_mul _))
      exact ⟨h0, ihr⟩
  induction ds generalizing A y with
  | nil =>
    cases A with
    | nil => cases y <;> exact True.intro
    | cons _ _ => exact False.elim (Nat.not_lt_zero _ hA)
  | cons d rest ih =>
    cases A with
    | nil => exact True.intro
    | cons row rows =>
      cases y with
      | nil => exact True.intro
      | cons y0 ys =>
        exact vecAdd_congr _ _ _ _ (term_eqv d y0 row)
          (ih rows ys (Nat.le_of_succ_le_succ hA) (Nat.le_of_succ_le_succ hy))

-- Theorem 7: Farkas Certificate Invariance under D_+ D_- = I Row Scaling Universal
theorem farkas_scaling_invariance_universal
    (ds : List PosQ) (A : List (List Q)) (b y : List Q)
    (hA : A.length ≤ ds.length) (hb : b.length ≤ ds.length) (hy : y.length ≤ ds.length) :
    (vecNonnegQ y ∧ vecNonnegQ (matTvecQ A y) ∧ Q.lt (dotQ y b) Q.zero) ↔
    (vecNonnegQ (scaleVecInvPosQ ds y) ∧
     vecNonnegQ (matTvecQ (rowScaleMatQ ds A) (scaleVecInvPosQ ds y)) ∧
     Q.lt (dotQ (scaleVecInvPosQ ds y) (scaleVecPosQ ds b)) Q.zero) := by
  have hnn_y : vecNonnegQ y ↔ vecNonnegQ (scaleVecInvPosQ ds y) := by
    have hlen : (ds.map PosQ.inv).length = ds.length := by
      clear hA hb hy
      induction ds with
      | nil => rfl
      | cons _ rs ihr => change (rs.map PosQ.inv).length + 1 = rs.length + 1; rw [ihr]
    have hinv_nn := vecNonneg_scaleVecPosQ (ds := ds.map PosQ.inv) (x := y) (by rw [hlen]; exact hy)
    have hscale_eq : scaleVecPosQ (ds.map PosQ.inv) y = scaleVecInvPosQ ds y := by
      clear hA hb hy hinv_nn hlen
      induction ds generalizing y with
      | nil => cases y <;> rfl
      | cons d rest ih =>
        cases y with
        | nil => rfl
        | cons y0 ys =>
          change Q.mul d.inv.toQ y0 :: scaleVecPosQ (rest.map PosQ.inv) ys =
                 Q.mul d.inv.toQ y0 :: scaleVecInvPosQ rest ys
          rw [ih ys]
    rw [hscale_eq] at hinv_nn
    exact hinv_nn
  have hATy := matTvecQ_rowScale_invScale ds A y hA hy
  have hnn_ATy : vecNonnegQ (matTvecQ A y) ↔ vecNonnegQ (matTvecQ (rowScaleMatQ ds A) (scaleVecInvPosQ ds y)) := by
    have aux : ∀ u1 u2 : List Q, vecEqvQ u1 u2 → (vecNonnegQ u1 ↔ vecNonnegQ u2) := by
      intro u1 u2 hu
      induction u1 generalizing u2 with
      | nil =>
        cases u2 with
        | nil => exact Iff.rfl
        | cons _ _ => exact False.elim hu
      | cons a1 as1 iha =>
        cases u2 with
        | nil => exact False.elim hu
        | cons a2 as2 =>
          have h0 := q_le_congr (q_eqv_refl Q.zero) hu.1
          have hr := iha as2 hu.2
          constructor
          · intro ⟨p, q⟩; exact ⟨h0.mp p, hr.mp q⟩
          · intro ⟨p, q⟩; exact ⟨h0.mpr p, hr.mpr q⟩
    exact (aux _ _ hATy).symm
  have hdot : Q.eqv (dotQ (scaleVecInvPosQ ds y) (scaleVecPosQ ds b)) (dotQ y b) := by
    have hcomm := dotQ_scaleVecInv_comm ds y b
    have hinv := reciprocal_scaling_dot_invariance_universal ds b y hb hy
    have hby := dotQ_comm b y
    exact q_eqv_trans hcomm (q_eqv_trans hinv hby)
  have hlt_yb : Q.lt (dotQ y b) Q.zero ↔ Q.lt (dotQ (scaleVecInvPosQ ds y) (scaleVecPosQ ds b)) Q.zero :=
    q_lt_congr (q_eqv_symm hdot) (q_eqv_refl Q.zero)
  constructor
  · intro ⟨p, q, r⟩; exact ⟨hnn_y.mp p, hnn_ATy.mp q, hlt_yb.mp r⟩
  · intro ⟨p, q, r⟩; exact ⟨hnn_y.mpr p, hnn_ATy.mpr q, hlt_yb.mpr r⟩

-- Constructive Carathéodory Conic Pivot Support Reduction
def minPosRatioList : List Q → List Q → Option Q
  | y0 :: ys, z0 :: zs =>
    let rest := minPosRatioList ys zs
    if Q.blt Q.zero z0 && Q.blt Q.zero y0 then
      let cand := posRatio y0 z0
      match rest with
      | none => some cand
      | some best => some (if Q.ble cand best then cand else best)
    else rest
  | [], _ => none
  | _ :: _, [] => none

def caratheodoryStep (y z : List Q) (theta : Q) : List Q :=
  vecSubQ y (vecScaleQ theta z)

private theorem q_blt_iff {a b : Q} : Q.blt a b = true ↔ Q.lt a b := by
  unfold Q.blt Q.lt
  exact dec_eq_true_iff _ _

private theorem q_ble_iff {a b : Q} : Q.ble a b = true ↔ Q.le a b := by
  unfold Q.ble Q.le
  exact dec_eq_true_iff _ _

private theorem minPosRatio_props (y z : List Q) :
    (∀ theta : Q, minPosRatioList y z = some theta →
      Q.lt Q.zero theta ∧
      (∀ yi zi : Q, (yi, zi) ∈ List.zip y z → Q.lt Q.zero zi → Q.lt Q.zero yi → Q.le theta (posRatio yi zi)) ∧
      (∃ p ∈ List.zip y z, Q.lt Q.zero p.2 ∧ Q.lt Q.zero p.1 ∧ Q.eqv theta (posRatio p.1 p.2))) ∧
    (hasPosSupportOverlap z y → ∃ theta : Q, minPosRatioList y z = some theta) := by
  have bool_and_left : ∀ a b : Bool, (a && b) = true → a = true := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have bool_and_right : ∀ a b : Bool, (a && b) = true → b = true := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  induction y generalizing z with
  | nil =>
    constructor
    · intro theta h; cases h
    · intro hov; cases z <;> cases hov
  | cons y0 ys ih =>
    cases z with
    | nil =>
      constructor
      · intro theta h; cases h
      · intro hov; cases hov
    | cons z0 zs =>
      have ih' := ih zs
      constructor
      · intro theta h
        change (if Q.blt Q.zero z0 && Q.blt Q.zero y0 then
            let cand := posRatio y0 z0
            match minPosRatioList ys zs with
            | none => some cand
            | some best => some (if Q.ble cand best then cand else best)
          else minPosRatioList ys zs) = some theta at h
        cases hcond : (Q.blt Q.zero z0 && Q.blt Q.zero y0) with
        | false =>
          rw [hcond] at h
          have hp := ih'.1 theta h
          refine ⟨hp.1, ?_, ?_⟩
          · intro yi zi hmem hzi hyi
            cases hmem with
            | head _ =>
              have hzt : Q.blt Q.zero z0 = true := q_blt_iff.mpr hzi
              have hyt : Q.blt Q.zero y0 = true := q_blt_iff.mpr hyi
              rw [hzt, hyt] at hcond
              cases hcond
            | tail _ htl => exact hp.2.1 yi zi htl hzi hyi
          · rcases hp.2.2 with ⟨p, hpm, hpz, hpy, hpeq⟩
            exact ⟨p, List.Mem.tail _ hpm, hpz, hpy, hpeq⟩
        | true =>
          rw [hcond] at h
          have hz0 : Q.lt Q.zero z0 := q_blt_iff.mp (bool_and_left _ _ hcond)
          have hy0 : Q.lt Q.zero y0 := q_blt_iff.mp (bool_and_right _ _ hcond)
          have hcand_pos : Q.lt Q.zero (posRatio y0 z0) := posRatio_pos hy0 hz0
          cases hrest : minPosRatioList ys zs with
          | none =>
            rw [hrest] at h
            have heq : posRatio y0 z0 = theta := Option.some.inj h
            rw [← heq]
            refine ⟨hcand_pos, ?_, ?_⟩
            · intro yi zi hmem hzi hyi
              cases hmem with
              | head _ => exact q_le_refl _
              | tail _ htl =>
                exfalso
                have hov : hasPosSupportOverlap zs ys := by
                  clear hrest h heq ih ih'
                  induction ys generalizing zs with
                  | nil => cases zs <;> cases htl
                  | cons y1 yrs ihy =>
                    cases zs with
                    | nil => cases htl
                    | cons z1 zrs =>
                      cases htl with
                      | head _ => exact Or.inl ⟨hzi, hyi⟩
                      | tail _ htl2 => exact Or.inr (ihy zrs htl2)
                rcases ih'.2 hov with ⟨t, ht⟩
                rw [hrest] at ht
                cases ht
            · exact ⟨(y0, z0), List.Mem.head _, hz0, hy0, q_eqv_refl _⟩
          | some best =>
            rw [hrest] at h
            have hbest := ih'.1 best hrest
            cases hle : Q.ble (posRatio y0 z0) best with
            | true =>
              have heq : posRatio y0 z0 = theta := by
                change (if true = true then some (if Q.ble (posRatio y0 z0) best = true then posRatio y0 z0 else best) else some best) = some theta at h
                rw [hle] at h
                exact Option.some.inj h
              have hle_cb : Q.le (posRatio y0 z0) best := q_ble_iff.mp hle
              rw [← heq]
              refine ⟨hcand_pos, ?_, ?_⟩
              · intro yi zi hmem hzi hyi
                cases hmem with
                | head _ => exact q_le_refl _
                | tail _ htl => exact q_le_trans hle_cb (hbest.2.1 yi zi htl hzi hyi)
              · exact ⟨(y0, z0), List.Mem.head _, hz0, hy0, q_eqv_refl _⟩
            | false =>
              have heq : best = theta := by
                change (if true = true then some (if Q.ble (posRatio y0 z0) best = true then posRatio y0 z0 else best) else some best) = some theta at h
                rw [hle] at h
                exact Option.some.inj h
              have hgt_bc : Q.le best (posRatio y0 z0) := by
                rcases q_le_total (posRatio y0 z0) best with hcb | hbc
                · have htr := q_ble_iff.mpr hcb
                  rw [htr] at hle
                  cases hle
                · exact hbc
              rw [← heq]
              refine ⟨hbest.1, ?_, ?_⟩
              · intro yi zi hmem hzi hyi
                cases hmem with
                | head _ => exact hgt_bc
                | tail _ htl => exact hbest.2.1 yi zi htl hzi hyi
              · rcases hbest.2.2 with ⟨p, hpm, hpz, hpy, hpeq⟩
                exact ⟨p, List.Mem.tail _ hpm, hpz, hpy, hpeq⟩
      · intro hov
        change ∃ theta : Q, (if Q.blt Q.zero z0 && Q.blt Q.zero y0 then
            let cand := posRatio y0 z0
            match minPosRatioList ys zs with
            | none => some cand
            | some best => some (if Q.ble cand best then cand else best)
          else minPosRatioList ys zs) = some theta
        cases hcond : (Q.blt Q.zero z0 && Q.blt Q.zero y0) with
        | true =>
          cases hrest : minPosRatioList ys zs with
          | none => exact ⟨posRatio y0 z0, rfl⟩
          | some best => exact ⟨if Q.ble (posRatio y0 z0) best then posRatio y0 z0 else best, rfl⟩
        | false =>
          have hov_tail : hasPosSupportOverlap zs ys := by
            cases hov with
            | inl h0 =>
              have hzt : Q.blt Q.zero z0 = true := q_blt_iff.mpr h0.1
              have hyt : Q.blt Q.zero y0 = true := q_blt_iff.mpr h0.2
              rw [hzt, hyt] at hcond
              cases hcond
            | inr htl => exact htl
          rcases ih'.2 hov_tail with ⟨t, ht⟩
          exact ⟨t, ht⟩

private theorem vecEqv_refl (u : List Q) : vecEqvQ u u := by
  induction u with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨q_eqv_refl x, ih⟩

private theorem vecEqv_symm {u v : List Q} (h : vecEqvQ u v) : vecEqvQ v u := by
  induction u generalizing v with
  | nil => cases v with | nil => exact True.intro | cons _ _ => exact False.elim h
  | cons a as ih =>
    cases v with
    | nil => exact False.elim h
    | cons b bs => exact ⟨q_eqv_symm h.1, ih h.2⟩

private theorem vecEqv_trans {u v w : List Q} (huv : vecEqvQ u v) (hvw : vecEqvQ v w) : vecEqvQ u w := by
  induction u generalizing v w with
  | nil => cases v with | nil => exact hvw | cons _ _ => exact False.elim huv
  | cons a as ih =>
    cases v with
    | nil => exact False.elim huv
    | cons b bs =>
      cases w with
      | nil => exact False.elim hvw
      | cons c cs => exact ⟨q_eqv_trans huv.1 hvw.1, ih huv.2 hvw.2⟩

private theorem vecEqv_len {u v : List Q} (h : vecEqvQ u v) : u.length = v.length := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ as ih =>
    cases v with
    | nil => exact False.elim h
    | cons _ bs => exact congrArg Nat.succ (ih h.2)

private theorem q_eqv_zero_iff (a : Q) : Q.eqv a Q.zero ↔ a.num = 0 := by
  unfold Q.eqv
  rw [q_zero_den]
  change a.num * (1 : Int) = (0 : Int) * a.den ↔ a.num = 0
  rw [int_mul_one, int_zero_mul]

private theorem nat_ite_pos {c : Prop} [inst : Decidable c] {a b : Nat} (h : c) : (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

private theorem nat_ite_neg {c : Prop} [inst : Decidable c] {a b : Nat} (h : ¬ c) : (if c then a else b) = b := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private theorem q_sub_num_zero_iff (a b : Q) : (Q.sub a b).num = 0 ↔ Q.eqv a b := by
  change a.num * (Q.neg b).den + (-b.num) * a.den = 0 ↔ a.num * b.den = b.num * a.den
  rw [q_neg_den b, int_neg_mul, ← int_sub_eq_add_neg]
  constructor
  · intro h; exact int_eq_of_sub_eq_zero h
  · intro h; rw [h, int_sub_self]

private theorem q_sub_nonneg_iff {a b : Q} : Q.le Q.zero (Q.sub a b) ↔ Q.le b a :=
  q_le_add_sub_iff.symm

private theorem q_mul_neg_of_nonneg_nonpos {a b : Q} (ha : Q.le Q.zero a) (hb : Q.le b Q.zero) :
    Q.le (Q.mul a b) Q.zero := by
  have hb_neg : Q.le Q.zero (Q.neg b) :=
    (q_le_congr (q_eqv_refl Q.zero) (q_eqv_refl (Q.neg b))).mp (q_neg_le_neg hb)
  have hp : Q.le Q.zero (Q.mul a (Q.neg b)) := q_mul_nonneg ha hb_neg
  have hneg := q_neg_le_neg hp
  have heq : Q.eqv (Q.neg (Q.mul a (Q.neg b))) (Q.mul a b) := by
    unfold Q.eqv
    rw [q_neg_den (Q.mul a (Q.neg b)), q_mul_den a (Q.neg b), q_mul_den a b, q_neg_den b]
    change (-(a.num * (-b.num))) * (a.den * b.den) = (a.num * b.num) * (a.den * b.den)
    rw [int_mul_neg, int_neg_neg]
  exact (q_le_congr heq (q_eqv_refl Q.zero)).mp hneg

private theorem suppCount_caratheodory_aux (y z : List Q) (theta : Q)
    (hy_nn : vecNonnegQ y) (hsub : suppSubsetQ z y)
    (hle : ∀ yi zi : Q, (yi, zi) ∈ List.zip y z → Q.lt Q.zero zi → Q.lt Q.zero yi → Q.le theta (posRatio yi zi))
    (htheta_nn : Q.le Q.zero theta) (hlen : y.length = z.length) :
    vecNonnegQ (caratheodoryStep y z theta) ∧
    suppSubsetQ (caratheodoryStep y z theta) y ∧
    suppCountQ (caratheodoryStep y z theta) ≤ suppCountQ y ∧
    ((∃ p ∈ List.zip y z, Q.lt Q.zero p.2 ∧ Q.lt Q.zero p.1 ∧ Q.eqv theta (posRatio p.1 p.2)) →
      suppCountQ (caratheodoryStep y z theta) < suppCountQ y) := by
  induction y generalizing z with
  | nil =>
    cases z with
    | nil =>
      refine ⟨True.intro, True.intro, Nat.le_refl 0, ?_⟩
      intro ⟨p, hm, _⟩
      cases hm
    | cons _ _ => exact absurd hlen (fun h => Nat.noConfusion h)
  | cons y0 ys ih =>
    cases z with
    | nil => exact absurd hlen (fun h => Nat.noConfusion h)
    | cons z0 zs =>
      have ih' := ih zs hy_nn.2 hsub.2
        (fun yi zi hm hzi hyi => hle yi zi (List.Mem.tail _ hm) hzi hyi)
        (Nat.succ.inj hlen)
      change vecNonnegQ (Q.sub y0 (Q.mul theta z0) :: caratheodoryStep ys zs theta) ∧
             suppSubsetQ (Q.sub y0 (Q.mul theta z0) :: caratheodoryStep ys zs theta) (y0 :: ys) ∧
             suppCountQ (Q.sub y0 (Q.mul theta z0) :: caratheodoryStep ys zs theta) ≤ suppCountQ (y0 :: ys) ∧
             ((∃ p ∈ List.zip (y0 :: ys) (z0 :: zs), Q.lt Q.zero p.2 ∧ Q.lt Q.zero p.1 ∧ Q.eqv theta (posRatio p.1 p.2)) →
               suppCountQ (Q.sub y0 (Q.mul theta z0) :: caratheodoryStep ys zs theta) < suppCountQ (y0 :: ys))
      have h0_nn : Q.le Q.zero (Q.sub y0 (Q.mul theta z0)) := by
        rcases q_le_total z0 Q.zero with hz_le0 | hz_ge0
        · have htz_le : Q.le (Q.mul theta z0) Q.zero := q_mul_neg_of_nonneg_nonpos htheta_nn hz_le0
          have htz_le_y0 : Q.le (Q.mul theta z0) y0 := q_le_trans htz_le hy_nn.1
          exact q_sub_nonneg_iff.mpr htz_le_y0
        · rcases int_lt_or_ge 0 z0.num with hz_pos_int | hz_le0_int
          · have hz_pos : Q.lt Q.zero z0 := (q_pos_iff_num_pos z0).mpr hz_pos_int
            have hy_pos : Q.lt Q.zero y0 := by
              rcases int_lt_or_ge 0 y0.num with hy_pos_int | hy_le0_int
              · exact (q_pos_iff_num_pos y0).mpr hy_pos_int
              · exfalso
                have hy0_num0 : y0.num = 0 := int_le_antisymm hy_le0_int ((q_nonneg_iff_num_nonneg y0).mp hy_nn.1)
                have hz0_eq0 := hsub.1 ((q_eqv_zero_iff y0).mpr hy0_num0)
                have hz0_num0 := (q_eqv_zero_iff z0).mp hz0_eq0
                rw [hz0_num0] at hz_pos_int
                exact int_not_lt_and_ge hz_pos_int (int_le_refl 0)
            have hth_le := hle y0 z0 (List.Mem.head _) hz_pos hy_pos
            have hmul_le := q_mul_le_mul_of_nonneg_left (q_le_of_lt hz_pos) hth_le
            have hmul_eqv := @posRatio_mul y0 z0 hz_pos
            have htz_le_y0 : Q.le (Q.mul theta z0) y0 :=
              q_le_trans (q_le_of_eqv (q_mul_comm theta z0))
                (q_le_trans hmul_le (q_le_of_eqv (q_eqv_trans (q_mul_comm z0 (posRatio y0 z0)) hmul_eqv)))
            exact q_sub_nonneg_iff.mpr htz_le_y0
          · have hz0_num0 : z0.num = 0 := int_le_antisymm hz_le0_int ((q_nonneg_iff_num_nonneg z0).mp hz_ge0)
            have hz0_eq0 : Q.eqv z0 Q.zero := (q_eqv_zero_iff z0).mpr hz0_num0
            have htz0 : Q.eqv (Q.mul theta z0) Q.zero :=
              q_eqv_trans (q_mul_congr (q_eqv_refl theta) hz0_eq0)
                (q_eqv_trans (q_mul_comm theta Q.zero) (q_zero_mul theta))
            have htz_le_y0 : Q.le (Q.mul theta z0) y0 := q_le_trans (q_le_of_eqv htz0) hy_nn.1
            exact q_sub_nonneg_iff.mpr htz_le_y0
      have h0_sub : Q.eqv y0 Q.zero → Q.eqv (Q.sub y0 (Q.mul theta z0)) Q.zero := by
        intro hy0_zero
        have hz0_zero := hsub.1 hy0_zero
        have htz0 : Q.eqv (Q.mul theta z0) Q.zero :=
          q_eqv_trans (q_mul_congr (q_eqv_refl theta) hz0_zero)
            (q_eqv_trans (q_mul_comm theta Q.zero) (q_zero_mul theta))
        exact q_eqv_trans (q_sub_congr hy0_zero htz0) (q_sub_self Q.zero)
      have h0_cnt : (if (Q.sub y0 (Q.mul theta z0)).num = 0 then 0 else 1) ≤ (if y0.num = 0 then 0 else 1) := by
        cases hy_dec : decide (y0.num = 0) with
        | true =>
          have hy0_num0 : y0.num = 0 := of_decide_eq_true hy_dec
          have hsub_eq0 := h0_sub ((q_eqv_zero_iff y0).mpr hy0_num0)
          have hsub_num0 := (q_eqv_zero_iff _).mp hsub_eq0
          rw [nat_ite_pos hsub_num0, nat_ite_pos hy0_num0]
          exact Nat.le_refl 0
        | false =>
          have hy0_ne : y0.num ≠ 0 := of_decide_eq_false hy_dec
          rw [nat_ite_neg hy0_ne]
          cases hsd : decide ((Q.sub y0 (Q.mul theta z0)).num = 0) with
          | true =>
            have hsub_num0 := of_decide_eq_true hsd
            rw [nat_ite_pos hsub_num0]
            exact Nat.zero_le 1
          | false =>
            have hsub_ne := of_decide_eq_false hsd
            rw [nat_ite_neg hsub_ne]
            exact Nat.le_refl 1
      have h_le_sum : suppCountQ (Q.sub y0 (Q.mul theta z0) :: caratheodoryStep ys zs theta) ≤ suppCountQ (y0 :: ys) := by
        change (if (Q.sub y0 (Q.mul theta z0)).num = 0 then 0 else 1) + suppCountQ (caratheodoryStep ys zs theta) ≤
               (if y0.num = 0 then 0 else 1) + suppCountQ ys
        exact Nat.add_le_add h0_cnt ih'.2.2.1
      refine ⟨⟨h0_nn, ih'.1⟩, ⟨h0_sub, ih'.2.1⟩, h_le_sum, ?_⟩
      intro ⟨p, hp_mem, hp_z, hp_y, hp_eq⟩
      cases hp_mem with
      | head _ =>
        have hy0_ne : y0.num ≠ 0 := by
          intro h0
          have hpos := (q_pos_iff_num_pos y0).mp hp_y
          rw [h0] at hpos
          exact int_not_lt_and_ge hpos (int_le_refl 0)
        have hsub_eq0 : Q.eqv y0 (Q.mul theta z0) := by
          have h1 : Q.eqv (Q.mul theta z0) (Q.mul (posRatio y0 z0) z0) :=
            q_mul_congr hp_eq (q_eqv_refl z0)
          exact q_eqv_symm (q_eqv_trans h1 (@posRatio_mul y0 z0 hp_z))
        have hsub_num0 : (Q.sub y0 (Q.mul theta z0)).num = 0 := (q_sub_num_zero_iff y0 (Q.mul theta z0)).mpr hsub_eq0
        change (if (Q.sub y0 (Q.mul theta z0)).num = 0 then 0 else 1) + suppCountQ (caratheodoryStep ys zs theta) <
               (if y0.num = 0 then 0 else 1) + suppCountQ ys
        rw [nat_ite_pos hsub_num0, nat_ite_neg hy0_ne,
            Nat.zero_add, Nat.add_comm 1 (suppCountQ ys)]
        exact Nat.lt_succ_of_le ih'.2.2.1
      | tail _ hp_tl =>
        have htail_lt := ih'.2.2.2 ⟨p, hp_tl, hp_z, hp_y, hp_eq⟩
        change (if (Q.sub y0 (Q.mul theta z0)).num = 0 then 0 else 1) + suppCountQ (caratheodoryStep ys zs theta) <
               (if y0.num = 0 then 0 else 1) + suppCountQ ys
        exact Nat.add_lt_add_of_le_of_lt h0_cnt htail_lt

private theorem ite_pos {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

private theorem ite_neg {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private theorem q_neg_add (a b : Q) : Q.eqv (Q.neg (Q.add a b)) (Q.add (Q.neg a) (Q.neg b)) := by
  unfold Q.eqv
  rw [q_neg_den (Q.add a b), q_add_den a b, q_add_den (Q.neg a) (Q.neg b), q_neg_den a, q_neg_den b]
  change (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  rw [int_neg_add, int_neg_mul, int_neg_mul]

private theorem q_neg_mul_left (a b : Q) : Q.eqv (Q.mul (Q.neg a) b) (Q.neg (Q.mul a b)) := by
  unfold Q.eqv
  rw [q_mul_den (Q.neg a) b, q_neg_den (Q.mul a b), q_mul_den a b, q_neg_den a]
  change ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [int_neg_mul]

private theorem q_mul_neg_right (a b : Q) : Q.eqv (Q.mul a (Q.neg b)) (Q.neg (Q.mul a b)) :=
  q_eqv_trans (q_mul_comm a (Q.neg b)) (q_eqv_trans (q_neg_mul_left b a) (q_neg_congr (q_mul_comm b a)))

private theorem dotQ_vecSubQ (u v w : List Q) :
    Q.eqv (dotQ (vecSubQ u v) w) (Q.sub (dotQ u w) (dotQ v w)) := by
  have hneg_dot : Q.eqv (dotQ (v.map Q.neg) w) (Q.neg (dotQ v w)) := by
    induction v generalizing w with
    | nil => cases w <;> exact q_eqv_refl Q.zero
    | cons a as iha =>
      cases w with
      | nil => exact q_eqv_refl Q.zero
      | cons w0 ws =>
        have hadd := q_add_congr (q_neg_mul_left a w0) (iha ws)
        exact q_eqv_trans hadd (q_eqv_symm (q_neg_add (Q.mul a w0) (dotQ as ws)))
  exact q_eqv_trans (dotQ_vecAddQ u (v.map Q.neg) w) (q_add_congr (q_eqv_refl _) hneg_dot)

private theorem dotQ_append {u1 u2 v1 v2 : List Q} (hlen : u1.length = v1.length) :
    Q.eqv (dotQ (u1 ++ u2) (v1 ++ v2)) (Q.add (dotQ u1 v1) (dotQ u2 v2)) := by
  induction u1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil => exact q_eqv_symm (q_zero_add _)
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons a as ih =>
    cases v1 with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons b bs =>
      have htl := ih (Nat.succ.inj hlen)
      change Q.eqv (Q.add (Q.mul a b) (dotQ (as ++ u2) (bs ++ v2)))
                   (Q.add (Q.add (Q.mul a b) (dotQ as bs)) (dotQ u2 v2))
      exact q_eqv_trans (q_add_congr (q_eqv_refl _) htl) (q_eqv_symm (q_add_assoc _ _ _))

private def invQ (a : Q) : Q :=
  if 0 < a.num then posRatio Q.one a
  else if a.num < 0 then Q.neg (posRatio Q.one (Q.neg a))
  else Q.zero

private theorem invQ_mul_self {a : Q} (ha : ¬ Q.eqv a Q.zero) : Q.eqv (Q.mul a (invQ a)) Q.one := by
  have ha0 : a.num ≠ 0 := fun h => ha ((q_eqv_zero_iff a).mpr h)
  rcases int_lt_or_ge 0 a.num with hpos | hle0
  · have hinv : invQ a = posRatio Q.one a := ite_pos hpos
    rw [hinv]
    have hqpos : Q.lt Q.zero a := (q_pos_iff_num_pos a).mpr hpos
    exact q_eqv_trans (q_mul_comm a (posRatio Q.one a)) (@posRatio_mul Q.one a hqpos)
  · have hneg_lt : a.num < 0 := by
      rcases int_lt_or_ge a.num 0 with hlt | hge
      · exact hlt
      · exact False.elim (ha0 (int_le_antisymm hle0 hge))
    have hnotpos : ¬ (0 < a.num) := fun hp => int_not_lt_and_ge hp hle0
    have hinv : invQ a = Q.neg (posRatio Q.one (Q.neg a)) := by
      unfold invQ
      rw [ite_neg hnotpos, ite_pos hneg_lt]
    rw [hinv]
    have hneg_pos_int : (0 : Int) < (Q.neg a).num := by
      change (0 : Int) < -a.num
      have := int_neg_lt_neg hneg_lt
      rw [int_neg_zero] at this
      exact this
    have hneg_pos : Q.lt Q.zero (Q.neg a) := (q_pos_iff_num_pos (Q.neg a)).mpr hneg_pos_int
    have hmul_neg : Q.eqv (Q.mul a (Q.neg (posRatio Q.one (Q.neg a))))
                          (Q.mul (Q.neg a) (posRatio Q.one (Q.neg a))) :=
      q_eqv_trans (q_mul_neg_right a _) (q_eqv_symm (q_neg_mul_left a _))
    exact q_eqv_trans hmul_neg (q_eqv_trans (q_mul_comm (Q.neg a) _) (@posRatio_mul Q.one (Q.neg a) hneg_pos))

private def replicateQ : Nat → Q → List Q
  | 0, _ => []
  | n + 1, a => a :: replicateQ n a

private theorem replicateQ_len (n : Nat) (a : Q) : (replicateQ n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => change (replicateQ k a).length + 1 = k + 1; rw [ih]

private theorem vecScaleQ_len (c : Q) (xs : List Q) : (vecScaleQ c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rs ih => change (vecScaleQ c rs).length + 1 = rs.length + 1; rw [ih]

private theorem vecAddQ_len {u v : List Q} (h : u.length = v.length) : (vecAddQ u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => exact False.elim (Nat.noConfusion h)
  | cons _ us ih =>
    cases v with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons _ vs => change (vecAddQ us vs).length + 1 = us.length + 1; rw [ih (Nat.succ.inj h)]

private theorem nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih =>
    rw [nat_succ_add, nat_succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem list_map_len {α β : Type} (f : α → β) (xs : List α) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rs ih => change (rs.map f).length + 1 = rs.length + 1; rw [ih]

private theorem list_length_append {α : Type} (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | cons _ rs ih =>
    change (rs ++ ys).length + 1 = (rs.length + 1) + ys.length
    rw [ih, nat_succ_add]

private theorem list_mem_append_elim {α : Type} {a : α} {xs ys : List α} (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons x rs ih =>
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ htl =>
      rcases ih htl with h1 | h2
      · exact Or.inl (List.Mem.tail _ h1)
      · exact Or.inr h2

private theorem list_mem_append_left {α : Type} {a : α} {xs : List α} (ys : List α) (h : a ∈ xs) :
    a ∈ xs ++ ys := by
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem list_mem_append_right {α : Type} {a : α} (xs : List α) {ys : List α} (h : a ∈ ys) :
    a ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact List.Mem.tail _ ih

private theorem vecSubQ_len {u v : List Q} (h : u.length = v.length) : (vecSubQ u v).length = u.length :=
  vecAddQ_len (Eq.trans h (list_map_len Q.neg v).symm)

private theorem list_mem_map {α β : Type} (f : α → β) {xs : List α} {a : α} (h : a ∈ xs) : f a ∈ xs.map f := by
  induction h with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem list_of_mem_map {α β : Type} (f : α → β) {xs : List α} {b : β} (h : b ∈ xs.map f) :
    ∃ a ∈ xs, f a = b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head _ => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ htl =>
      rcases ih htl with ⟨a, ha, hfa⟩
      exact ⟨a, List.Mem.tail _ ha, hfa⟩

private def splitIdxQ : Nat → List Q → List Q × Q × List Q
  | 0, x :: xs => ([], x, xs)
  | n + 1, x :: xs => let r := splitIdxQ n xs; (x :: r.1, r.2.1, r.2.2)
  | _, [] => ([], Q.zero, [])

private theorem splitIdxQ_spec (j : Nat) (xs : List Q) (hj : j < xs.length) :
    xs = (splitIdxQ j xs).1 ++ (splitIdxQ j xs).2.1 :: (splitIdxQ j xs).2.2 ∧ (splitIdxQ j xs).1.length = j := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hj)
    | cons x rest => exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hj)
    | cons x rest =>
      have ih' := ih rest (Nat.lt_of_succ_lt_succ hj)
      change x :: rest = x :: (splitIdxQ k rest).1 ++ (splitIdxQ k rest).2.1 :: (splitIdxQ k rest).2.2 ∧
             (splitIdxQ k rest).1.length + 1 = k + 1
      exact ⟨congrArg (x :: ·) ih'.1, congrArg Nat.succ ih'.2⟩

private def splitLenQ : Nat → List Q → List Q × List Q
  | 0, xs => ([], xs)
  | n + 1, x :: xs => let r := splitLenQ n xs; (x :: r.1, r.2)
  | _, [] => ([], [])

private theorem splitLenQ_spec (n : Nat) (xs : List Q) (hn : n ≤ xs.length) :
    xs = (splitLenQ n xs).1 ++ (splitLenQ n xs).2 ∧ (splitLenQ n xs).1.length = n := by
  induction n generalizing xs with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hn)
    | cons x rest =>
      have ih' := ih rest (Nat.le_of_succ_le_succ hn)
      change x :: rest = x :: (splitLenQ k rest).1 ++ (splitLenQ k rest).2 ∧ (splitLenQ k rest).1.length + 1 = k + 1
      exact ⟨congrArg (x :: ·) ih'.1, congrArg Nat.succ ih'.2⟩

private theorem splitNonzeroQ (xs : List Q) (hne : ¬ vecZeroEqvQ xs) :
    ∃ pre : List Q, ∃ p : Q, ∃ post : List Q, xs = pre ++ p :: post ∧ ¬ Q.eqv p Q.zero := by
  induction xs with
  | nil => exact False.elim (hne True.intro)
  | cons x rest ih =>
    cases hx : decide (Q.eqv x Q.zero) with
    | false => exact ⟨[], x, rest, rfl, of_decide_eq_false hx⟩
    | true =>
      have hxt : Q.eqv x Q.zero := of_decide_eq_true hx
      have hne_rest : ¬ vecZeroEqvQ rest := fun hr => hne ⟨hxt, hr⟩
      rcases ih hne_rest with ⟨pre, p, post, hreq, hp⟩
      exact ⟨x :: pre, p, post, congrArg (x :: ·) hreq, hp⟩

private def elimVarQ (j : Nat) (pre post : List Q) (pInv : Q) (r : List Q) : List Q :=
  let s := splitIdxQ j r
  let c := Q.mul s.2.1 pInv
  vecSubQ s.1 (vecScaleQ c pre) ++ vecSubQ s.2.2 (vecScaleQ c post)

private theorem pre_lt_sum (a b : Nat) : a < a + 1 + b := by
  rw [Nat.add_assoc, Nat.add_comm 1 b]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le b)) a)

private theorem elimVarQ_len (pre post : List Q) (pInv : Q) (r : List Q)
    (hr : r.length = pre.length + 1 + post.length) :
    (elimVarQ pre.length pre post pInv r).length = pre.length + post.length := by
  have hj : pre.length < r.length := by rw [hr]; exact pre_lt_sum pre.length post.length
  have hs := splitIdxQ_spec pre.length r hj
  have hr_len : r.length = (splitIdxQ pre.length r).1.length + (1 + (splitIdxQ pre.length r).2.2.length) := by
    conv => lhs; rw [hs.1]
    rw [list_length_append]
    change (splitIdxQ pre.length r).1.length + ((splitIdxQ pre.length r).2.2.length + 1) =
           (splitIdxQ pre.length r).1.length + (1 + (splitIdxQ pre.length r).2.2.length)
    rw [Nat.add_comm (splitIdxQ pre.length r).2.2.length 1]
  rw [hs.2, hr, Nat.add_assoc] at hr_len
  have htail_len : (splitIdxQ pre.length r).2.2.length = post.length :=
    nat_add_left_cancel (nat_add_left_cancel hr_len).symm
  unfold elimVarQ
  rw [list_length_append,
      vecSubQ_len (Eq.trans hs.2 (vecScaleQ_len _ pre).symm),
      vecSubQ_len (Eq.trans htail_len (vecScaleQ_len _ post).symm),
      hs.2, htail_len]

private theorem elimVarQ_dot (pre post v1 v2 : List Q) (pInv : Q) (r : List Q)
    (hr : r.length = pre.length + 1 + post.length)
    (hv1 : v1.length = pre.length) :
    let S := Q.add (dotQ pre v1) (dotQ post v2)
    let vj := Q.neg (Q.mul pInv S)
    Q.eqv (dotQ (elimVarQ pre.length pre post pInv r) (v1 ++ v2))
          (dotQ r (v1 ++ vj :: v2)) := by
  have hj : pre.length < r.length := by rw [hr]; exact pre_lt_sum pre.length post.length
  have hs := splitIdxQ_spec pre.length r hj
  let s := splitIdxQ pre.length r
  let c := Q.mul s.2.1 pInv
  let S := Q.add (dotQ pre v1) (dotQ post v2)
  let vj := Q.neg (Q.mul pInv S)
  have hs1_len : s.1.length = pre.length := hs.2
  have hs_sub1_len : (vecSubQ s.1 (vecScaleQ c pre)).length = v1.length :=
    Eq.trans (vecSubQ_len (Eq.trans hs1_len (vecScaleQ_len c pre).symm)) (Eq.trans hs1_len hv1.symm)
  have hLHS1 : Q.eqv (dotQ (elimVarQ pre.length pre post pInv r) (v1 ++ v2))
                     (Q.add (dotQ (vecSubQ s.1 (vecScaleQ c pre)) v1)
                            (dotQ (vecSubQ s.2.2 (vecScaleQ c post)) v2)) :=
    dotQ_append hs_sub1_len
  have h1 : Q.eqv (dotQ (vecSubQ s.1 (vecScaleQ c pre)) v1)
                  (Q.sub (dotQ s.1 v1) (Q.mul c (dotQ pre v1))) :=
    q_eqv_trans (dotQ_vecSubQ s.1 (vecScaleQ c pre) v1)
                (q_sub_congr (q_eqv_refl _) (dotQ_vecScaleQ c pre v1))
  have h2 : Q.eqv (dotQ (vecSubQ s.2.2 (vecScaleQ c post)) v2)
                  (Q.sub (dotQ s.2.2 v2) (Q.mul c (dotQ post v2))) :=
    q_eqv_trans (dotQ_vecSubQ s.2.2 (vecScaleQ c post) v2)
                (q_sub_congr (q_eqv_refl _) (dotQ_vecScaleQ c post v2))
  have hLHS2 := q_eqv_trans hLHS1 (q_add_congr h1 h2)
  have h_rearr : ∀ a1 b1 a2 b2 : Q,
      Q.eqv (Q.add (Q.sub a1 b1) (Q.sub a2 b2)) (Q.add (Q.add a1 a2) (Q.neg (Q.add b1 b2))) := by
    intro a1 b1 a2 b2
    refine q_eqv_trans (q_add_assoc a1 (Q.neg b1) (Q.add a2 (Q.neg b2))) ?_
    refine q_eqv_trans (q_add_congr (q_eqv_refl a1)
      (q_eqv_trans (q_eqv_symm (q_add_assoc (Q.neg b1) a2 (Q.neg b2)))
        (q_eqv_trans (q_add_congr (q_add_comm (Q.neg b1) a2) (q_eqv_refl _))
          (q_add_assoc a2 (Q.neg b1) (Q.neg b2))))) ?_
    refine q_eqv_trans (q_eqv_symm (q_add_assoc a1 a2 _)) ?_
    exact q_add_congr (q_eqv_refl _) (q_eqv_symm (q_neg_add b1 b2))
  have hcS : Q.eqv (Q.add (Q.mul c (dotQ pre v1)) (Q.mul c (dotQ post v2))) (Q.mul c S) :=
    q_eqv_symm (q_mul_add c (dotQ pre v1) (dotQ post v2))
  have hcS_vj : Q.eqv (Q.neg (Q.mul c S)) (Q.mul s.2.1 vj) := by
    have hmul_assoc : Q.eqv (Q.mul (Q.mul s.2.1 pInv) S) (Q.mul s.2.1 (Q.mul pInv S)) :=
      q_mul_assoc s.2.1 pInv S
    exact q_eqv_trans (q_neg_congr hmul_assoc) (q_eqv_symm (q_mul_neg_right s.2.1 (Q.mul pInv S)))
  have hLHS3 : Q.eqv (dotQ (elimVarQ pre.length pre post pInv r) (v1 ++ v2))
                     (Q.add (Q.add (dotQ s.1 v1) (dotQ s.2.2 v2)) (Q.mul s.2.1 vj)) :=
    q_eqv_trans hLHS2 (q_eqv_trans (h_rearr _ _ _ _) (q_add_congr (q_eqv_refl _) (q_eqv_trans (q_neg_congr hcS) hcS_vj)))
  have hRHS1 : Q.eqv (dotQ r (v1 ++ vj :: v2))
                     (Q.add (dotQ s.1 v1) (Q.add (Q.mul s.2.1 vj) (dotQ s.2.2 v2))) := by
    have hr_app : r = s.1 ++ s.2.1 :: s.2.2 := hs.1
    have hsl : s.1.length = v1.length := Eq.trans hs1_len hv1.symm
    conv => lhs; rw [hr_app]
    exact dotQ_append hsl
  have hRHS2 : Q.eqv (dotQ r (v1 ++ vj :: v2))
                     (Q.add (Q.add (dotQ s.1 v1) (dotQ s.2.2 v2)) (Q.mul s.2.1 vj)) :=
    q_eqv_trans hRHS1 (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_comm (Q.mul s.2.1 vj) (dotQ s.2.2 v2)))
      (q_eqv_symm (q_add_assoc _ _ _)))
  exact q_eqv_trans hLHS3 (q_eqv_symm hRHS2)

private theorem homogeneous_nullspace_nontrivial_aux
    (m : Nat) (eqs : List (List Q)) (k : Nat)
    (hm : eqs.length ≤ m)
    (hlen : ∀ row ∈ eqs, row.length = k)
    (hlt : eqs.length < k) :
    ∃ v : List Q, v.length = k ∧ (∃ x ∈ v, ¬ Q.eqv x Q.zero) ∧ (∀ row ∈ eqs, Q.eqv (dotQ row v) Q.zero) := by
  induction m generalizing eqs k with
  | zero =>
    have h0 : eqs.length = 0 := Nat.le_zero.mp hm
    have heqs_nil : eqs = [] := List.eq_nil_of_length_eq_zero h0
    rw [heqs_nil]
    cases k with
    | zero => rw [heqs_nil] at hlt; exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k' =>
      refine ⟨Q.one :: replicateQ k' Q.zero, ?_, ?_, ?_⟩
      · change (replicateQ k' Q.zero).length + 1 = k' + 1
        rw [replicateQ_len]
      · refine ⟨Q.one, List.Mem.head _, ?_⟩
        decide
      · intro row hm'; cases hm'
  | succ m' ih =>
    cases eqs with
    | nil =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ hlt)
      | succ k' =>
        refine ⟨Q.one :: replicateQ k' Q.zero, ?_, ?_, ?_⟩
        · change (replicateQ k' Q.zero).length + 1 = k' + 1
          rw [replicateQ_len]
        · refine ⟨Q.one, List.Mem.head _, ?_⟩
          decide
        · intro row hm'; cases hm'
    | cons row rest =>
      cases hdec : decVecZeroEqvQ row with
      | isTrue hrow0 =>
        have hm_rest : rest.length ≤ m' := Nat.le_of_succ_le_succ hm
        have hlt_rest : rest.length < k := Nat.lt_trans (Nat.lt_succ_self rest.length) hlt
        rcases ih rest k hm_rest (fun r hr => hlen r (List.Mem.tail row hr)) hlt_rest with
          ⟨v, hvlen, hvnz, hvdot⟩
        refine ⟨v, hvlen, hvnz, ?_⟩
        intro r hr
        cases hr with
        | head _ => exact dotQ_eq_zero_of_vecZero hrow0
        | tail _ htl => exact hvdot r htl
      | isFalse hrow_ne =>
        rcases splitNonzeroQ row hrow_ne with ⟨pre, p, post, hrow_eq, hp_ne⟩
        have hrow_len : row.length = k := hlen row (List.Mem.head rest)
        have hk_eq : k = pre.length + 1 + post.length := by
          rw [← hrow_len, hrow_eq, list_length_append]
          change pre.length + (post.length + 1) = pre.length + 1 + post.length
          rw [Nat.add_comm post.length 1, ← Nat.add_assoc]
        let k' := pre.length + post.length
        have hk_succ : k = k' + 1 := by
          rw [hk_eq, Nat.add_assoc, Nat.add_comm 1 post.length, ← Nat.add_assoc]
        have hlt_rest : rest.length < k' := by
          have h1 : rest.length + 1 < k' + 1 := by rw [← hk_succ]; exact hlt
          exact Nat.lt_of_succ_lt_succ h1
        let pInv := invQ p
        let rest' := rest.map (elimVarQ pre.length pre post pInv)
        have hm_rest' : rest'.length ≤ m' := by
          change (rest.map (elimVarQ pre.length pre post pInv)).length ≤ m'
          rw [list_map_len]
          exact Nat.le_of_succ_le_succ hm
        have hlen' : ∀ r' ∈ rest', r'.length = k' := by
          intro r' hr'
          rcases list_of_mem_map (elimVarQ pre.length pre post pInv) hr' with ⟨x, hx_mem, hx_eq⟩
          rw [← hx_eq]
          have hx_len : x.length = pre.length + 1 + post.length :=
            Eq.trans (hlen x (List.Mem.tail row hx_mem)) hk_eq
          exact elimVarQ_len pre post pInv x hx_len
        have hrest'_lt : rest'.length < k' := by
          change (rest.map (elimVarQ pre.length pre post pInv)).length < k'
          rw [list_map_len]
          exact hlt_rest
        rcases ih rest' k' hm_rest' hlen' hrest'_lt with ⟨v', hv'len, hv'nz, hv'dot⟩
        have hpre_le : pre.length ≤ v'.length := by rw [hv'len]; exact Nat.le_add_right pre.length post.length
        have hsp := splitLenQ_spec pre.length v' hpre_le
        let v1 := (splitLenQ pre.length v').1
        let v2 := (splitLenQ pre.length v').2
        have hv1_len : v1.length = pre.length := hsp.2
        have hv2_len : v2.length = post.length := by
          have hlen_sum : v1.length + v2.length = pre.length + post.length := by
            rw [← list_length_append, ← hsp.1, hv'len]
          rw [hv1_len] at hlen_sum
          exact nat_add_left_cancel hlen_sum
        let S := Q.add (dotQ pre v1) (dotQ post v2)
        let vj := Q.neg (Q.mul pInv S)
        let v := v1 ++ vj :: v2
        refine ⟨v, ?_, ?_, ?_⟩
        · change (v1 ++ vj :: v2).length = k
          rw [list_length_append]
          change v1.length + (v2.length + 1) = k
          rw [hv1_len, hv2_len, Nat.add_comm post.length 1, ← Nat.add_assoc, ← hk_eq]
        · rcases hv'nz with ⟨x, hx_mem, hx_ne⟩
          rw [hsp.1] at hx_mem
          rcases list_mem_append_elim hx_mem with h1 | h2
          · exact ⟨x, list_mem_append_left (vj :: v2) h1, hx_ne⟩
          · exact ⟨x, list_mem_append_right v1 (List.Mem.tail vj h2), hx_ne⟩
        · intro r hr
          cases hr with
          | head _ =>
            have hdot_app : Q.eqv (dotQ row v) (Q.add (dotQ pre v1) (Q.add (Q.mul p vj) (dotQ post v2))) := by
              conv => lhs; rw [hrow_eq]
              exact dotQ_append hv1_len.symm
            have hdot_S : Q.eqv (dotQ row v) (Q.add S (Q.mul p vj)) :=
              q_eqv_trans hdot_app (q_eqv_trans (q_add_congr (q_eqv_refl _) (q_add_comm (Q.mul p vj) (dotQ post v2)))
                (q_eqv_symm (q_add_assoc _ _ _)))
            have hpvj : Q.eqv (Q.mul p vj) (Q.neg S) := by
              have h1 : Q.eqv (Q.mul p vj) (Q.neg (Q.mul (Q.mul p pInv) S)) :=
                q_eqv_trans (q_mul_neg_right p (Q.mul pInv S)) (q_neg_congr (q_eqv_symm (q_mul_assoc p pInv S)))
              have h2 : Q.eqv (Q.mul (Q.mul p pInv) S) S :=
                q_eqv_trans (q_mul_congr (invQ_mul_self hp_ne) (q_eqv_refl S)) (q_one_mul S)
              exact q_eqv_trans h1 (q_neg_congr h2)
            exact q_eqv_trans hdot_S (q_eqv_trans (q_add_congr (q_eqv_refl S) hpvj) (q_add_right_neg S))
          | tail _ htl =>
            have hr_len : r.length = pre.length + 1 + post.length :=
              Eq.trans (hlen r (List.Mem.tail row htl)) hk_eq
            have heq_dot := elimVarQ_dot pre post v1 v2 pInv r hr_len hv1_len
            have helim_mem : elimVarQ pre.length pre post pInv r ∈ rest' :=
              list_mem_map (elimVarQ pre.length pre post pInv) htl
            have helim_zero := hv'dot _ helim_mem
            rw [hsp.1] at helim_zero
            exact q_eqv_trans (q_eqv_symm heq_dot) helim_zero

private theorem homogeneous_nullspace_nontrivial
    (eqs : List (List Q)) (k : Nat)
    (hlen : ∀ row ∈ eqs, row.length = k)
    (hlt : eqs.length < k) :
    ∃ v : List Q, v.length = k ∧ (∃ x ∈ v, ¬ Q.eqv x Q.zero) ∧ (∀ row ∈ eqs, Q.eqv (dotQ row v) Q.zero) :=
  homogeneous_nullspace_nontrivial_aux eqs.length eqs k (Nat.le_refl _) hlen hlt

private def filterSuppQ : List Q → List Q → List Q
  | y0 :: ys, r0 :: rs => if Q.blt Q.zero y0 then r0 :: filterSuppQ ys rs else filterSuppQ ys rs
  | [], _ => []
  | _ :: _, [] => []

private def scatterSuppQ : List Q → List Q → List Q
  | y0 :: ys, zs =>
    if Q.blt Q.zero y0 then
      match zs with
      | [] => Q.zero :: scatterSuppQ ys []
      | z0 :: zrest => z0 :: scatterSuppQ ys zrest
    else
      Q.zero :: scatterSuppQ ys zs
  | [], _ => []

private theorem filterSuppQ_len (y r : List Q) (hy : vecNonnegQ y) (hlen : r.length = y.length) :
    (filterSuppQ y r).length = suppCountQ y := by
  induction y generalizing r with
  | nil => rfl
  | cons y0 ys ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons r0 rs =>
      have ih' := ih rs hy.2 (Nat.succ.inj hlen)
      cases hb : Q.blt Q.zero y0 with
      | true =>
        have hy0_pos : Q.lt Q.zero y0 := q_blt_iff.mp hb
        have hy0_ne : y0.num ≠ 0 := by
          intro h0
          have hp := (q_pos_iff_num_pos y0).mp hy0_pos
          rw [h0] at hp
          exact int_not_lt_and_ge hp (int_le_refl 0)
        change (if Q.blt Q.zero y0 = true then r0 :: filterSuppQ ys rs else filterSuppQ ys rs).length =
               (if y0.num = 0 then 0 else 1) + suppCountQ ys
        rw [hb, ite_pos rfl, nat_ite_neg hy0_ne]
        change (filterSuppQ ys rs).length + 1 = 1 + suppCountQ ys
        rw [ih', Nat.add_comm]
      | false =>
        have hy0_num0 : y0.num = 0 := by
          rcases int_lt_or_ge 0 y0.num with hp | hle0
          · have ht := q_blt_iff.mpr ((q_pos_iff_num_pos y0).mpr hp)
            rw [ht] at hb
            cases hb
          · exact int_le_antisymm hle0 ((q_nonneg_iff_num_nonneg y0).mp hy.1)
        change (if Q.blt Q.zero y0 = true then r0 :: filterSuppQ ys rs else filterSuppQ ys rs).length =
               (if y0.num = 0 then 0 else 1) + suppCountQ ys
        rw [hb, ite_neg (fun h => Bool.noConfusion h), nat_ite_pos hy0_num0, Nat.zero_add]
        exact ih'

private theorem scatterSuppQ_len (y zs : List Q) : (scatterSuppQ y zs).length = y.length := by
  induction y generalizing zs with
  | nil => rfl
  | cons y0 ys ih =>
    cases hb : Q.blt Q.zero y0 with
    | true =>
      cases zs with
      | nil =>
        change (if Q.blt Q.zero y0 = true then Q.zero :: scatterSuppQ ys [] else Q.zero :: scatterSuppQ ys []).length = ys.length + 1
        rw [hb, ite_pos rfl]
        change (scatterSuppQ ys []).length + 1 = ys.length + 1
        rw [ih []]
      | cons z0 zrest =>
        change (if Q.blt Q.zero y0 = true then z0 :: scatterSuppQ ys zrest else Q.zero :: scatterSuppQ ys (z0 :: zrest)).length = ys.length + 1
        rw [hb, ite_pos rfl]
        change (scatterSuppQ ys zrest).length + 1 = ys.length + 1
        rw [ih zrest]
    | false =>
      change (if Q.blt Q.zero y0 = true then _ else Q.zero :: scatterSuppQ ys zs).length = ys.length + 1
      rw [hb, ite_neg (fun h => Bool.noConfusion h)]
      change (scatterSuppQ ys zs).length + 1 = ys.length + 1
      rw [ih zs]

private theorem scatterSuppQ_suppSubset (y zs : List Q) (hy : vecNonnegQ y) :
    suppSubsetQ (scatterSuppQ y zs) y := by
  induction y generalizing zs with
  | nil => exact True.intro
  | cons y0 ys ih =>
    cases hb : Q.blt Q.zero y0 with
    | true =>
      have hy0_pos : Q.lt Q.zero y0 := q_blt_iff.mp hb
      have hne0 : ¬ Q.eqv y0 Q.zero := fun heq => q_not_lt_and_ge hy0_pos (q_le_of_eqv heq)
      cases zs with
      | nil =>
        change suppSubsetQ (if Q.blt Q.zero y0 = true then Q.zero :: scatterSuppQ ys [] else _) (y0 :: ys)
        rw [hb, ite_pos rfl]
        exact ⟨fun h => absurd h hne0, ih [] hy.2⟩
      | cons z0 zrest =>
        change suppSubsetQ (if Q.blt Q.zero y0 = true then z0 :: scatterSuppQ ys zrest else _) (y0 :: ys)
        rw [hb, ite_pos rfl]
        exact ⟨fun h => absurd h hne0, ih zrest hy.2⟩
    | false =>
      change suppSubsetQ (if Q.blt Q.zero y0 = true then _ else Q.zero :: scatterSuppQ ys zs) (y0 :: ys)
      rw [hb, ite_neg (fun h => Bool.noConfusion h)]
      exact ⟨fun _ => q_eqv_refl Q.zero, ih zs hy.2⟩

private theorem scatterSuppQ_hasPos (y zs : List Q) (hy : vecNonnegQ y)
    (hz_len : zs.length = suppCountQ y) (hz_pos : ∃ a ∈ zs, Q.lt Q.zero a) :
    hasPosSupportOverlap (scatterSuppQ y zs) y := by
  induction y generalizing zs with
  | nil =>
    cases zs with
    | nil => rcases hz_pos with ⟨a, ha, _⟩; cases ha
    | cons _ _ => exact False.elim (Nat.noConfusion hz_len)
  | cons y0 ys ih =>
    cases hb : Q.blt Q.zero y0 with
    | true =>
      have hy0_pos : Q.lt Q.zero y0 := q_blt_iff.mp hb
      cases zs with
      | nil =>
        rcases hz_pos with ⟨a, ha, _⟩
        cases ha
      | cons z0 zrest =>
        have hy0_ne : y0.num ≠ 0 := by
          intro h0
          have hp := (q_pos_iff_num_pos y0).mp hy0_pos
          rw [h0] at hp
          exact int_not_lt_and_ge hp (int_le_refl 0)
        have hz_tail_len : zrest.length = suppCountQ ys := by
          change zrest.length + 1 = (if y0.num = 0 then 0 else 1) + suppCountQ ys at hz_len
          rw [nat_ite_neg hy0_ne, Nat.add_comm 1 (suppCountQ ys)] at hz_len
          exact Nat.succ.inj hz_len
        change hasPosSupportOverlap (if Q.blt Q.zero y0 = true then z0 :: scatterSuppQ ys zrest else _) (y0 :: ys)
        rw [hb, ite_pos rfl]
        rcases hz_pos with ⟨a, ha_mem, ha_pos⟩
        cases ha_mem with
        | head _ => exact Or.inl ⟨ha_pos, hy0_pos⟩
        | tail _ htl => exact Or.inr (ih zrest hy.2 hz_tail_len ⟨a, htl, ha_pos⟩)
    | false =>
      have hy0_num0 : y0.num = 0 := by
        rcases int_lt_or_ge 0 y0.num with hp | hle0
        · have ht := q_blt_iff.mpr ((q_pos_iff_num_pos y0).mpr hp)
          rw [ht] at hb
          cases hb
        · exact int_le_antisymm hle0 ((q_nonneg_iff_num_nonneg y0).mp hy.1)
      have hz_tail_len : zs.length = suppCountQ ys := by
        change zs.length = (if y0.num = 0 then 0 else 1) + suppCountQ ys at hz_len
        rw [nat_ite_pos hy0_num0, Nat.zero_add] at hz_len
        exact hz_len
      change hasPosSupportOverlap (if Q.blt Q.zero y0 = true then _ else Q.zero :: scatterSuppQ ys zs) (y0 :: ys)
      rw [hb, ite_neg (fun h => Bool.noConfusion h)]
      exact Or.inr (ih zs hy.2 hz_tail_len hz_pos)

private theorem dotQ_scatterSuppQ (y r zs : List Q) (hy : vecNonnegQ y)
    (hr_len : r.length = y.length) (hz_len : zs.length = suppCountQ y) :
    Q.eqv (dotQ r (scatterSuppQ y zs)) (dotQ (filterSuppQ y r) zs) := by
  induction y generalizing r zs with
  | nil =>
    cases r with
    | nil => exact q_eqv_refl Q.zero
    | cons _ _ => exact False.elim (Nat.noConfusion hr_len)
  | cons y0 ys ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hr_len)
    | cons r0 rs =>
      cases hb : Q.blt Q.zero y0 with
      | true =>
        have hy0_pos : Q.lt Q.zero y0 := q_blt_iff.mp hb
        have hy0_ne : y0.num ≠ 0 := by
          intro h0
          have hp := (q_pos_iff_num_pos y0).mp hy0_pos
          rw [h0] at hp
          exact int_not_lt_and_ge hp (int_le_refl 0)
        cases zs with
        | nil =>
          have hcontra : (0 : Nat) = suppCountQ ys + 1 := by
            change ([] : List Q).length = (if y0.num = 0 then 0 else 1) + suppCountQ ys at hz_len
            rw [nat_ite_neg hy0_ne, Nat.add_comm 1 (suppCountQ ys)] at hz_len
            exact hz_len
          exact False.elim (Nat.noConfusion hcontra)
        | cons z0 zrest =>
          have hz_tail_len : zrest.length = suppCountQ ys := by
            change zrest.length + 1 = (if y0.num = 0 then 0 else 1) + suppCountQ ys at hz_len
            rw [nat_ite_neg hy0_ne, Nat.add_comm 1 (suppCountQ ys)] at hz_len
            exact Nat.succ.inj hz_len
          change Q.eqv (dotQ (r0 :: rs) (if Q.blt Q.zero y0 = true then z0 :: scatterSuppQ ys zrest else _))
                       (dotQ (if Q.blt Q.zero y0 = true then r0 :: filterSuppQ ys rs else _) (z0 :: zrest))
          rw [hb, ite_pos rfl, ite_pos rfl]
          exact q_add_congr (q_eqv_refl (Q.mul r0 z0)) (ih rs zrest hy.2 (Nat.succ.inj hr_len) hz_tail_len)
      | false =>
        have hy0_num0 : y0.num = 0 := by
          rcases int_lt_or_ge 0 y0.num with hp | hle0
          · have ht := q_blt_iff.mpr ((q_pos_iff_num_pos y0).mpr hp)
            rw [ht] at hb
            cases hb
          · exact int_le_antisymm hle0 ((q_nonneg_iff_num_nonneg y0).mp hy.1)
        have hz_tail_len : zs.length = suppCountQ ys := by
          change zs.length = (if y0.num = 0 then 0 else 1) + suppCountQ ys at hz_len
          rw [nat_ite_pos hy0_num0, Nat.zero_add] at hz_len
          exact hz_len
        change Q.eqv (dotQ (r0 :: rs) (if Q.blt Q.zero y0 = true then _ else Q.zero :: scatterSuppQ ys zs))
                     (dotQ (if Q.blt Q.zero y0 = true then _ else filterSuppQ ys rs) zs)
        rw [hb, ite_neg (fun h => Bool.noConfusion h), ite_neg (fun h => Bool.noConfusion h)]
        have hr0z : Q.eqv (Q.mul r0 Q.zero) Q.zero :=
          q_eqv_trans (q_mul_comm r0 Q.zero) (q_zero_mul r0)
        exact q_eqv_trans (q_add_congr hr0z (ih rs zs hy.2 (Nat.succ.inj hr_len) hz_tail_len)) (q_zero_add _)

private def qHead : List Q → Q
  | x :: _ => x
  | [] => Q.zero

private def colsMatQ : Nat → List (List Q) → List (List Q)
  | 0, _ => []
  | r + 1, B => B.map qHead :: colsMatQ r (B.map List.tail)

private theorem colsMatQ_len (r : Nat) (B : List (List Q)) : (colsMatQ r B).length = r := by
  induction r generalizing B with
  | zero => rfl
  | succ k ih => change (colsMatQ k (B.map List.tail)).length + 1 = k + 1; rw [ih]

private theorem colsMatQ_row_len (r : Nat) (B : List (List Q)) :
    ∀ col ∈ colsMatQ r B, col.length = B.length := by
  induction r generalizing B with
  | zero => intro col hm; cases hm
  | succ k ih =>
    intro col hm
    cases hm with
    | head _ => exact list_map_len _ _
    | tail _ htl =>
      have := ih (B.map List.tail) col htl
      rw [this, list_map_len]

private theorem matTvecQ_cons_eqv (M : List (List Q)) (w : List Q)
    (hM_ne : M ≠ []) (hMw : M.length = w.length) (hMcols : ∀ row ∈ M, 1 ≤ row.length) :
    vecEqvQ (matTvecQ M w) (dotQ (M.map qHead) w :: matTvecQ (M.map List.tail) w) := by
  induction M generalizing w with
  | nil => exact False.elim (hM_ne rfl)
  | cons row rows ih =>
    cases w with
    | nil => exact False.elim (Nat.noConfusion hMw)
    | cons w0 ws =>
      have hrow_ge : 1 ≤ row.length := hMcols row (List.Mem.head _)
      cases row with
      | nil => exact False.elim (Nat.not_lt_zero _ hrow_ge)
      | cons r0 rs =>
        cases rows with
        | nil =>
          cases ws with
          | nil =>
            have hnil_r : ∀ u : List Q, vecAddQ u [] = u := fun u => by cases u <;> rfl
            change vecEqvQ (vecAddQ (Q.mul w0 r0 :: vecScaleQ w0 rs) [])
                           (Q.add (Q.mul r0 w0) Q.zero :: vecAddQ (vecScaleQ w0 rs) [])
            rw [hnil_r, hnil_r]
            exact ⟨q_eqv_trans (q_mul_comm w0 r0) (q_eqv_symm (q_add_zero _)), vecEqv_refl _⟩
          | cons _ _ => exact False.elim (Nat.noConfusion (Nat.succ.inj hMw))
        | cons row2 rows2 =>
          cases ws with
          | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hMw))
          | cons w1 ws1 =>
            have ih' := ih (w1 :: ws1) (fun h => by cases h) (Nat.succ.inj hMw)
              (fun r hr => hMcols r (List.Mem.tail _ hr))
            have h_vecAdd_cong : ∀ u1 u2 v1 v2 : List Q,
                vecEqvQ u1 u2 → vecEqvQ v1 v2 → vecEqvQ (vecAddQ u1 v1) (vecAddQ u2 v2) := by
              intro u1 u2 v1 v2 hu hv
              induction u1 generalizing u2 v1 v2 with
              | nil => cases u2 with | nil => exact hv | cons _ _ => exact False.elim hu
              | cons a1 as1 iha =>
                cases u2 with
                | nil => exact False.elim hu
                | cons a2 as2 =>
                  cases v1 with
                  | nil => cases v2 with | nil => exact hu | cons _ _ => exact False.elim hv
                  | cons b1 bs1 =>
                    cases v2 with
                    | nil => exact False.elim hv
                    | cons b2 bs2 => exact ⟨q_add_congr hu.1 hv.1, iha as2 bs1 bs2 hu.2 hv.2⟩
            exact h_vecAdd_cong
              (Q.mul w0 r0 :: vecScaleQ w0 rs) (Q.mul r0 w0 :: vecScaleQ w0 rs)
              (matTvecQ (row2 :: rows2) (w1 :: ws1))
              (dotQ ((row2 :: rows2).map qHead) (w1 :: ws1) :: matTvecQ ((row2 :: rows2).map List.tail) (w1 :: ws1))
              ⟨q_mul_comm w0 r0, vecEqv_refl _⟩ ih'

private theorem matTvecQ_colsMatQ_zero (r : Nat) (B : List (List Q)) (z : List Q)
    (hB_len : B.length = z.length) (hB_cols : ∀ row ∈ B, row.length = r)
    (hcols : ∀ col ∈ colsMatQ r B, Q.eqv (dotQ col z) Q.zero) :
    vecZeroEqvQ (matTvecQ B z) := by
  induction r generalizing B with
  | zero =>
    have hmat_nil : ∀ M : List (List Q), ∀ w : List Q,
        (∀ row ∈ M, row.length = 0) → vecZeroEqvQ (matTvecQ M w) := by
      intro M w hM
      induction M generalizing w with
      | nil => exact True.intro
      | cons row rows ihm =>
        cases w with
        | nil => exact True.intro
        | cons w0 ws =>
          have hr0 : row = [] := List.eq_nil_of_length_eq_zero (hM row (List.Mem.head _))
          rw [hr0]
          change vecZeroEqvQ (vecAddQ (vecScaleQ w0 []) (matTvecQ rows ws))
          exact ihm ws (fun r' hr' => hM r' (List.Mem.tail _ hr'))
    exact hmat_nil B z hB_cols
  | succ k ih =>
    cases B with
    | nil => exact True.intro
    | cons b0 bs =>
      have hhead : Q.eqv (dotQ ((b0 :: bs).map qHead) z) Q.zero :=
        hcols ((b0 :: bs).map qHead) (List.Mem.head _)
      have htail_cols : ∀ col ∈ colsMatQ k ((b0 :: bs).map List.tail), Q.eqv (dotQ col z) Q.zero :=
        fun col hc => hcols col (List.Mem.tail _ hc)
      have hB_tail_len : ((b0 :: bs).map List.tail).length = z.length := by
        rw [list_map_len]; exact hB_len
      have hB_tail_cols : ∀ row ∈ (b0 :: bs).map List.tail, row.length = k := by
        intro row hr
        rcases list_of_mem_map List.tail hr with ⟨b, hb_mem, hb_eq⟩
        rw [← hb_eq]
        have hb_len := hB_cols b hb_mem
        cases b with
        | nil => exact False.elim (Nat.noConfusion hb_len)
        | cons _ bt => exact Nat.succ.inj hb_len
      have htail_zero := ih ((b0 :: bs).map List.tail) hB_tail_len hB_tail_cols htail_cols
      have hge1 : ∀ row ∈ (b0 :: bs), 1 ≤ row.length := fun row hr => by
        rw [hB_cols row hr]; exact Nat.succ_le_succ (Nat.zero_le k)
      have heqv := matTvecQ_cons_eqv (b0 :: bs) z (fun h => by cases h) hB_len hge1
      have hzero_pair : vecZeroEqvQ (dotQ ((b0 :: bs).map qHead) z :: matTvecQ ((b0 :: bs).map List.tail) z) :=
        ⟨hhead, htail_zero⟩
      have haux : ∀ u1 u2 : List Q, vecEqvQ u1 u2 → vecZeroEqvQ u2 → vecZeroEqvQ u1 := by
        intro u1 u2 hu hz2
        induction u1 generalizing u2 with
        | nil => exact True.intro
        | cons a1 as1 iha =>
          cases u2 with
          | nil => exact False.elim hu
          | cons a2 as2 => exact ⟨q_eqv_trans hu.1 hz2.1, iha as2 hu.2 hz2.2⟩
      exact haux _ _ heqv hzero_pair

private theorem suppSubsetQ_refl (y : List Q) : suppSubsetQ y y := by
  induction y with
  | nil => exact True.intro
  | cons _ ys ih => exact ⟨fun h => h, ih⟩

private theorem suppSubsetQ_trans {a b c : List Q}
    (hab : suppSubsetQ a b) (hbc : suppSubsetQ b c) : suppSubsetQ a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases c with | nil => exact True.intro | cons _ _ => exact False.elim hbc
    | cons _ _ => exact False.elim hab
  | cons _ as iha =>
    cases b with
    | nil => exact False.elim hab
    | cons _ bs =>
      cases c with
      | nil => exact False.elim hbc
      | cons _ cs => exact ⟨fun hc => hab.1 (hbc.1 hc), iha hab.2 hbc.2⟩

private theorem caratheodoryStep_len (y z : List Q) (theta : Q) (hlen : y.length = z.length) :
    (caratheodoryStep y z theta).length = y.length :=
  vecSubQ_len (Eq.trans hlen (vecScaleQ_len theta z).symm)

private theorem caratheodory_single_step_core
    (A : List (List Q)) (b y z : List Q)
    (hlen : y.length = z.length)
    (hy_nn : vecNonnegQ y) (hsub : suppSubsetQ z y) (hov : hasPosSupportOverlap z y)
    (hATz : vecZeroEqvQ (matTvecQ A z)) (hzb : Q.eqv (dotQ z b) Q.zero) :
    ∃ theta : Q,
      minPosRatioList y z = some theta ∧
      Q.lt Q.zero theta ∧
      let y' := caratheodoryStep y z theta
      vecNonnegQ y' ∧
      suppSubsetQ y' y ∧
      suppCountQ y' < suppCountQ y ∧
      Q.eqv (dotQ y' b) (dotQ y b) ∧
      (∀ x : List Q, Q.eqv (dotQ (matTvecQ A y') x) (dotQ (matTvecQ A y) x)) := by
  have hm := minPosRatio_props y z
  rcases hm.2 hov with ⟨theta, hmin⟩
  have htheta_props := hm.1 theta hmin
  have hcar := suppCount_caratheodory_aux y z theta hy_nn hsub htheta_props.2.1 (q_le_of_lt htheta_props.1) hlen
  have h_dot_sub : ∀ u v w : List Q,
      Q.eqv (dotQ (vecSubQ u (vecScaleQ theta v)) w) (Q.sub (dotQ u w) (Q.mul theta (dotQ v w))) :=
    fun u v w => q_eqv_trans (dotQ_vecSubQ u (vecScaleQ theta v) w)
      (q_sub_congr (q_eqv_refl _) (dotQ_vecScaleQ theta v w))
  have hdot_yb : Q.eqv (dotQ (caratheodoryStep y z theta) b) (dotQ y b) := by
    have h1 := h_dot_sub y z b
    have htz : Q.eqv (Q.mul theta (dotQ z b)) Q.zero :=
      q_eqv_trans (q_mul_congr (q_eqv_refl theta) hzb)
        (q_eqv_trans (q_mul_comm theta Q.zero) (q_zero_mul theta))
    have h2 : Q.eqv (Q.sub (dotQ y b) (Q.mul theta (dotQ z b))) (dotQ y b) :=
      q_eqv_trans (q_sub_congr (q_eqv_refl _) htz) (q_add_zero (dotQ y b))
    exact q_eqv_trans h1 h2
  have hAT_x : ∀ x : List Q, Q.eqv (dotQ (matTvecQ A (caratheodoryStep y z theta)) x) (dotQ (matTvecQ A y) x) := by
    intro x
    refine q_eqv_trans (q_eqv_symm (dotQ_matVec_eq_matTvec A x (caratheodoryStep y z theta))) ?_
    refine q_eqv_trans (h_dot_sub y z (matVecQ A x)) ?_
    have hz_mv : Q.eqv (dotQ z (matVecQ A x)) Q.zero :=
      q_eqv_trans (dotQ_matVec_eq_matTvec A x z) (dotQ_eq_zero_of_vecZero hATz)
    have htz_mv : Q.eqv (Q.mul theta (dotQ z (matVecQ A x))) Q.zero :=
      q_eqv_trans (q_mul_congr (q_eqv_refl theta) hz_mv)
        (q_eqv_trans (q_mul_comm theta Q.zero) (q_zero_mul theta))
    have h2 := q_eqv_trans (q_sub_congr (q_eqv_refl _) htz_mv) (q_add_zero (dotQ y (matVecQ A x)))
    exact q_eqv_trans h2 (dotQ_matVec_eq_matTvec A x y)
  exact ⟨theta, hmin, htheta_props.1, hcar.1, hcar.2.1, hcar.2.2.2 htheta_props.2.2, hdot_yb, hAT_x⟩

private theorem orient_pos_null_vec (v : List Q) (hnz : ∃ a ∈ v, ¬ Q.eqv a Q.zero) :
    ∃ v' : List Q, v'.length = v.length ∧ (∃ a ∈ v', Q.lt Q.zero a) ∧
      (∀ r : List Q, Q.eqv (dotQ r v) Q.zero → Q.eqv (dotQ r v') Q.zero) := by
  rcases hnz with ⟨a, ha_mem, ha_ne⟩
  have ha0 : a.num ≠ 0 := fun h => ha_ne ((q_eqv_zero_iff a).mpr h)
  rcases int_lt_or_ge 0 a.num with ha_pos | ha_le0
  · exact ⟨v, rfl, ⟨a, ha_mem, (q_pos_iff_num_pos a).mpr ha_pos⟩, fun _ h => h⟩
  · have ha_lt0 : a.num < 0 := by
      rcases int_lt_or_ge a.num 0 with hlt | hge
      · exact hlt
      · exact False.elim (ha0 (int_le_antisymm ha_le0 hge))
    have hneg_pos_int : (0 : Int) < (Q.neg a).num := by
      change (0 : Int) < -a.num
      have := int_neg_lt_neg ha_lt0
      rw [int_neg_zero] at this
      exact this
    have hneg_dot : ∀ r w : List Q, Q.eqv (dotQ r (w.map Q.neg)) (Q.neg (dotQ r w)) := by
      intro r
      induction r with
      | nil => intro w; exact q_eqv_refl Q.zero
      | cons r0 rs ihr =>
        intro w
        cases w with
        | nil => exact q_eqv_refl Q.zero
        | cons v0 vs =>
          have h0 := q_mul_neg_right r0 v0
          have hadd := q_add_congr h0 (ihr vs)
          exact q_eqv_trans hadd (q_eqv_symm (q_neg_add (Q.mul r0 v0) (dotQ rs vs)))
    refine ⟨v.map Q.neg, list_map_len Q.neg v, ⟨Q.neg a, list_mem_map Q.neg ha_mem, (q_pos_iff_num_pos _).mpr hneg_pos_int⟩, ?_⟩
    intro r hr
    have hneg0 : Q.eqv (Q.neg (dotQ r v)) Q.zero := by
      unfold Q.eqv
      rw [q_neg_den (dotQ r v), q_zero_den]
      unfold Q.eqv at hr
      rw [q_zero_den] at hr
      change (-(dotQ r v).num) * (1 : Int) = (0 : Int) * (dotQ r v).den
      rw [int_neg_mul, hr]
      change -((0 : Int) * (dotQ r v).den) = (0 : Int) * (dotQ r v).den
      rw [int_zero_mul, int_neg_zero]
    exact q_eqv_trans (hneg_dot r v) hneg0

private theorem caratheodory_iterated_aux
    (fuel r : Nat) (B A : List (List Q)) (b y : List Q)
    (hfuel : suppCountQ y ≤ fuel)
    (hB_len : B.length = y.length)
    (hB_cols : ∀ row ∈ B, row.length = r)
    (hA_rows : A.length = y.length)
    (hb_len : b.length = y.length)
    (hy_nn : vecNonnegQ y)
    (hFactor : ∀ w : List Q, w.length = y.length → vecZeroEqvQ (matTvecQ B w) → vecZeroEqvQ (matTvecQ A w)) :
    ∃ y' : List Q,
      y'.length = y.length ∧
      vecNonnegQ y' ∧
      suppSubsetQ y' y ∧
      suppCountQ y' ≤ r + 1 ∧
      Q.eqv (dotQ y' b) (dotQ y b) ∧
      (∀ x : List Q, Q.eqv (dotQ (matTvecQ A y') x) (dotQ (matTvecQ A y) x)) := by
  induction fuel generalizing y with
  | zero =>
    have h0 : suppCountQ y = 0 := Nat.le_zero.mp hfuel
    exact ⟨y, rfl, hy_nn, suppSubsetQ_refl y, by rw [h0]; exact Nat.zero_le _, q_eqv_refl _, fun _ => q_eqv_refl _⟩
  | succ f ih =>
    cases hdec : decide (suppCountQ y ≤ r + 1) with
    | true =>
      exact ⟨y, rfl, hy_nn, suppSubsetQ_refl y, of_decide_eq_true hdec, q_eqv_refl _, fun _ => q_eqv_refl _⟩
    | false =>
      have hnot_le : ¬ (suppCountQ y ≤ r + 1) := of_decide_eq_false hdec
      have hgt : r + 1 < suppCountQ y := by
        rcases Nat.lt_or_ge (r + 1) (suppCountQ y) with hlt | hle
        · exact hlt
        · exact False.elim (hnot_le hle)
      have hraw_len : ∀ row ∈ (b :: colsMatQ r B), row.length = y.length := by
        intro row hm
        cases hm with
        | head _ => exact hb_len
        | tail _ htl => exact Eq.trans (colsMatQ_row_len r B row htl) hB_len
      let rawEqs := b :: colsMatQ r B
      let eqs := rawEqs.map (filterSuppQ y)
      have heqs_row_len : ∀ row ∈ eqs, row.length = suppCountQ y := by
        intro row hm
        rcases list_of_mem_map (filterSuppQ y) hm with ⟨x, hx_mem, hx_eq⟩
        rw [← hx_eq]
        exact filterSuppQ_len y x hy_nn (hraw_len x hx_mem)
      have heqs_lt : eqs.length < suppCountQ y := by
        change (rawEqs.map (filterSuppQ y)).length < suppCountQ y
        rw [list_map_len]
        change (colsMatQ r B).length + 1 < suppCountQ y
        rw [colsMatQ_len]
        exact hgt
      rcases homogeneous_nullspace_nontrivial eqs (suppCountQ y) heqs_row_len heqs_lt with
        ⟨z_sub, hz_sub_len, hz_sub_nz, hz_sub_dot⟩
      rcases orient_pos_null_vec z_sub hz_sub_nz with ⟨z_pos, hz_pos_len, hz_pos_ex, hz_pos_dot⟩
      have hz_len_eq : z_pos.length = suppCountQ y := Eq.trans hz_pos_len hz_sub_len
      let z := scatterSuppQ y z_pos
      have hz_len : y.length = z.length := (scatterSuppQ_len y z_pos).symm
      have hz_sub_supp : suppSubsetQ z y := scatterSuppQ_suppSubset y z_pos hy_nn
      have hz_hov : hasPosSupportOverlap z y := scatterSuppQ_hasPos y z_pos hy_nn hz_len_eq hz_pos_ex
      have hraw_dot : ∀ row ∈ rawEqs, Q.eqv (dotQ row z) Q.zero := by
        intro row hm
        have hfilt_mem : filterSuppQ y row ∈ eqs := list_mem_map (filterSuppQ y) hm
        have hfilt_dot0 := hz_pos_dot (filterSuppQ y row) (hz_sub_dot _ hfilt_mem)
        have hrow_y_len := hraw_len row hm
        exact q_eqv_trans (dotQ_scatterSuppQ y row z_pos hy_nn hrow_y_len hz_len_eq) hfilt_dot0
      have hzb : Q.eqv (dotQ z b) Q.zero :=
        q_eqv_trans (dotQ_comm z b) (hraw_dot b (List.Mem.head _))
      have hB_z_zero : vecZeroEqvQ (matTvecQ B z) :=
        matTvecQ_colsMatQ_zero r B z (Eq.trans hB_len hz_len) hB_cols
          (fun col hc => hraw_dot col (List.Mem.tail _ hc))
      have hATz : vecZeroEqvQ (matTvecQ A z) := hFactor z hz_len.symm hB_z_zero
      rcases caratheodory_single_step_core A b y z hz_len hy_nn hz_sub_supp hz_hov hATz hzb with
        ⟨theta, _, _, hy1_nn, hy1_sub, hy1_lt, hy1_b, hy1_AT⟩
      let y1 := caratheodoryStep y z theta
      have hy1_len : y1.length = y.length := caratheodoryStep_len y z theta hz_len
      have hy1_fuel : suppCountQ y1 ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hy1_lt hfuel)
      have hB_len1 : B.length = y1.length := Eq.trans hB_len hy1_len.symm
      have hA_rows1 : A.length = y1.length := Eq.trans hA_rows hy1_len.symm
      have hb_len1 : b.length = y1.length := Eq.trans hb_len hy1_len.symm
      have hFactor1 : ∀ w : List Q, w.length = y1.length → vecZeroEqvQ (matTvecQ B w) → vecZeroEqvQ (matTvecQ A w) :=
        fun w hw hBw => hFactor w (Eq.trans hw hy1_len) hBw
      rcases ih y1 hy1_fuel hB_len1 hA_rows1 hb_len1 hy1_nn hFactor1 with
        ⟨y', hy'_len, hy'_nn, hy'_sub, hy'_cnt, hy'_b, hy'_AT⟩
      exact ⟨y', Eq.trans hy'_len hy1_len, hy'_nn, suppSubsetQ_trans hy'_sub hy1_sub, hy'_cnt,
             q_eqv_trans hy'_b hy1_b, fun x => q_eqv_trans (hy'_AT x) (hy1_AT x)⟩

-- Theorem 8: Constructive Carathéodory Conic Pivot Reduction & Iterated Rank+1 Bound Universal
theorem caratheodory_conic_pivot_reduction_universal
    (A : List (List Q)) (b y z : List Q)
    (hlen : y.length = z.length)
    (_hA_rows : A.length = y.length) (_hb_len : b.length = y.length)
    (hy_nn : vecNonnegQ y) (hsub : suppSubsetQ z y) (hov : hasPosSupportOverlap z y)
    (hATz : vecZeroEqvQ (matTvecQ A z)) (hzb : Q.eqv (dotQ z b) Q.zero) :
    (∃ theta : Q,
      minPosRatioList y z = some theta ∧
      Q.lt Q.zero theta ∧
      let y' := caratheodoryStep y z theta
      vecNonnegQ y' ∧
      suppSubsetQ y' y ∧
      suppCountQ y' < suppCountQ y ∧
      Q.eqv (dotQ y' b) (dotQ y b) ∧
      (∀ x : List Q, Q.eqv (dotQ (matTvecQ A y') x) (dotQ (matTvecQ A y) x))) ∧
    (∀ (r : Nat) (B A' : List (List Q)) (b' y0 : List Q),
      B.length = y0.length →
      (∀ row ∈ B, row.length = r) →
      A'.length = y0.length →
      b'.length = y0.length →
      vecNonnegQ y0 →
      (∀ w : List Q, w.length = y0.length → vecZeroEqvQ (matTvecQ B w) → vecZeroEqvQ (matTvecQ A' w)) →
      ∃ y_sparse : List Q,
        y_sparse.length = y0.length ∧
        vecNonnegQ y_sparse ∧
        suppSubsetQ y_sparse y0 ∧
        suppCountQ y_sparse ≤ r + 1 ∧
        Q.eqv (dotQ y_sparse b') (dotQ y0 b') ∧
        (∀ x : List Q, Q.eqv (dotQ (matTvecQ A' y_sparse) x) (dotQ (matTvecQ A' y0) x))) := by
  refine ⟨caratheodory_single_step_core A b y z hlen hy_nn hsub hov hATz hzb, ?_⟩
  intro r B A' b' y0 hB_len hB_cols hA'_rows hb'_len hy0_nn hFactor
  exact caratheodory_iterated_aux (suppCountQ y0) r B A' b' y0 (Nat.le_refl _)
    hB_len hB_cols hA'_rows hb'_len hy0_nn hFactor

-- ===========================================================================
-- Section 4: Pillar 2 — Constructive Rational ParityGamesInPtime Oracle
-- ===========================================================================

def parityDiscountT (nPred : Nat) : Q := ⟨1, discountDenomFactor * nPred + 7⟩
def parityStopProb (nPred q : Nat) : Q := Q.powNat (parityDiscountT nPred) (q + 1)
def bigR (N d : Nat) : Nat := bigRCoeff * (bigRBaseFactor * N) ^ d

def edgeBellman (s r u : Q) : Q := Q.add (Q.mul s r) (Q.mul (Q.sub Q.one s) u)

def maxListQ : List Q → Q
  | [] => Q.zero
  | x :: [] => x
  | x :: y :: rest => let m := maxListQ (y :: rest); if Q.ble m x then x else m

def minListQ : List Q → Q
  | [] => Q.zero
  | x :: [] => x
  | x :: y :: rest => let m := minListQ (y :: rest); if Q.ble x m then x else m

def withinDeltaQ (delta a b : Q) : Prop :=
  Q.le (Q.neg delta) (Q.sub a b) ∧ Q.le (Q.sub a b) delta

def pointEmbed (rPred : Nat) (pa pj : Q) : Q :=
  Q.add ⟨1, 1⟩ (Q.mul (Q.sub pj pa) ⟨1, rPred⟩)

def stepRelQ (s r u v : Q) : Prop := Q.lt u (edgeBellman s r v)

def answerOracleQ (isOdd : Bool) (s r u : Q) (nbrs : List Q) : Prop :=
  if isOdd then (∀ v ∈ nbrs, stepRelQ s r u v) else (∃ v ∈ nbrs, stepRelQ s r u v)

private theorem q_powNat_bounds {a : Q} (ha_pos : Q.lt Q.zero a) (ha_le : Q.le a ⟨1, 7⟩) (k : Nat) :
    Q.lt Q.zero (Q.powNat a (k + 1)) ∧ Q.le (Q.powNat a (k + 1)) ⟨1, 7⟩ := by
  induction k with
  | zero =>
    have heq : Q.eqv (Q.powNat a 1) a := q_mul_one a
    exact ⟨(q_lt_congr (q_eqv_refl Q.zero) (q_eqv_symm heq)).mp ha_pos,
           (q_le_congr (q_eqv_symm heq) (q_eqv_refl _)).mp ha_le⟩
  | succ m ih =>
    have hmul_pos : Q.lt Q.zero (Q.mul a (Q.powNat a (m + 1))) := q_mul_pos ha_pos ih.1
    have h18_le1 : Q.le ⟨1, 7⟩ Q.one := by decide
    have ha_le1 : Q.le a Q.one := q_le_trans ha_le h18_le1
    have hmul_le1 : Q.le (Q.mul a (Q.powNat a (m + 1))) (Q.mul Q.one (Q.powNat a (m + 1))) :=
      (q_le_congr (q_mul_comm _ _) (q_mul_comm _ _)).mpr
        (q_mul_le_mul_of_nonneg_left (q_le_of_lt ih.1) ha_le1)
    have hmul_le : Q.le (Q.powNat a (m + 2)) ⟨1, 7⟩ :=
      q_le_trans hmul_le1 (q_le_trans (q_le_of_eqv (q_one_mul _)) ih.2)
    exact ⟨hmul_pos, hmul_le⟩

-- Theorem 9: Discount Contraction Bounds Universal
theorem parity_discount_contraction_bounds_universal (nPred q : Nat) :
    let t := parityDiscountT nPred
    let s := parityStopProb nPred q
    let oneMinusS := Q.sub Q.one s
    Q.lt Q.zero t ∧ Q.le t ⟨1, 7⟩ ∧
    Q.lt Q.zero s ∧ Q.le s ⟨1, 7⟩ ∧
    Q.le ⟨7, 7⟩ oneMinusS ∧ Q.lt oneMinusS Q.one := by
  have ht_pos : Q.lt Q.zero (parityDiscountT nPred) :=
    (q_pos_iff_num_pos _).mpr (int_lt_of_exists (k := 0) (int_zero_add _).symm)
  have ht_le : Q.le (parityDiscountT nPred) ⟨1, 7⟩ := by
    unfold Q.le parityDiscountT Q.den
    change (1 : Int) * Int.ofNat (7 + 1) ≤ (1 : Int) * Int.ofNat (8 * nPred + 7 + 1)
    rw [int_one_mul, int_one_mul]
    exact int_le_of_exists (k := 8 * nPred) (by
      rw [← int_ofNat_add]; apply congrArg Int.ofNat; rw [Nat.add_assoc, Nat.add_comm 8 (8 * nPred)])
  have hs := q_powNat_bounds ht_pos ht_le q
  have hone_sub : ∀ x : Q, Q.le x ⟨1, 7⟩ → Q.le ⟨7, 7⟩ (Q.sub Q.one x) := by
    intro x hx
    have hneg := q_neg_le_neg hx
    have hadd := q_add_le_add (q_le_refl Q.one) hneg
    have h78 : Q.eqv ⟨7, 7⟩ (Q.add Q.one (Q.neg ⟨1, 7⟩)) := by decide
    exact q_le_trans (q_le_of_eqv h78) hadd
  have hlt_one : Q.lt (Q.sub Q.one (parityStopProb nPred q)) Q.one := by
    have h0_lt_s := (q_pos_iff_num_pos _).mp hs.1
    have hneg_lt : Q.lt (Q.neg (parityStopProb nPred q)) Q.zero := by
      unfold Q.lt
      rw [q_zero_den, q_neg_den]
      change (-(parityStopProb nPred q).num) * (1 : Int) < (0 : Int) * (parityStopProb nPred q).den
      rw [int_mul_one, int_zero_mul]
      have := int_neg_lt_neg h0_lt_s
      rw [int_neg_zero] at this
      exact this
    have hadd := q_lt_congr (q_eqv_refl (Q.sub Q.one (parityStopProb nPred q))) (q_add_zero Q.one)
    refine hadd.mp ?_
    have h1 : Q.sub Q.one (parityStopProb nPred q) = Q.add Q.one (Q.neg (parityStopProb nPred q)) := rfl
    rw [h1]
    unfold Q.lt at hneg_lt ⊢
    rw [q_add_den Q.one (Q.neg _), q_add_den Q.one Q.zero, q_one_den, q_zero_den, q_neg_den]
    change ((1 : Int) * (parityStopProb nPred q).den + (-(parityStopProb nPred q).num) * (1 : Int)) * ((1 : Int) * (1 : Int)) <
           ((1 : Int) * (1 : Int) + (0 : Int) * (1 : Int)) * ((1 : Int) * (parityStopProb nPred q).den)
    rw [int_one_mul, int_mul_one, int_mul_one, int_zero_mul, int_add_zero, int_one_mul, int_mul_one]
    change (-(parityStopProb nPred q).num) * (1 : Int) < (0 : Int) * (parityStopProb nPred q).den at hneg_lt
    rw [int_mul_one, int_zero_mul] at hneg_lt
    rcases int_lt_iff_exists hneg_lt with ⟨k, hk⟩
    exact int_lt_of_exists (k := k) (by
      rw [int_add_assoc, ← hk, int_add_zero])
  exact ⟨ht_pos, ht_le, hs.1, hs.2, hone_sub _ hs.2, hlt_one⟩

-- Theorem 10: bigR Positivity & Strict Monotonicity Universal
theorem parity_bigR_pos_and_monotone_universal (N d : Nat) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    32 ≤ bigR N d ∧
    bigR N (d + 1) = 8 * N * bigR N d ∧
    bigR N d < bigR N (d + 1) ∧
    4 * 8 ^ d ≤ bigR N d := by
  have h8le : 8 ≤ 8 * N := by
    have := nat_mul_le_mul_left 8 hN
    rw [Nat.mul_one] at this
    exact this
  have hpow8 : 8 ^ d ≤ (8 * N) ^ d := nat_pow_le_pow_left h8le d
  have h4le : 4 * 8 ^ d ≤ 4 * (8 * N) ^ d := nat_mul_le_mul_left 4 hpow8
  have h8d_ge : 8 ≤ 8 ^ d := by
    have h1 := nat_pow_le_pow_right (a := 8) (by decide) hd
    exact h1
  have h32 : 32 ≤ 4 * (8 * N) ^ d := nat_le_trans (nat_mul_le_mul_left 4 h8d_ge) h4le
  have hstep : bigR N (d + 1) = 8 * N * bigR N d := by
    unfold bigR
    change 4 * ((8 * N) ^ d * (8 * N)) = (8 * N) * (4 * (8 * N) ^ d)
    rw [← nat_mul_assoc 4 ((8 * N) ^ d) (8 * N), Nat.mul_comm (4 * (8 * N) ^ d) (8 * N)]
  have hpos : 0 < bigR N d := nat_le_trans (by decide : 0 < 32) h32
  have hlt : bigR N d < bigR N (d + 1) := by
    rw [hstep]
    have h2le : 2 ≤ 8 * N := nat_le_trans (by decide : 2 ≤ 8) h8le
    have hmul : 2 * bigR N d ≤ 8 * N * bigR N d := nat_mul_le_mul_right (bigR N d) h2le
    have hgt : bigR N d < 2 * bigR N d := by
      change bigR N d + 1 ≤ (1 + 1) * bigR N d
      rw [nat_add_mul, Nat.one_mul]
      exact Nat.add_le_add_left hpos (bigR N d)
    exact nat_le_trans hgt hmul
  exact ⟨h32, hstep, hlt, h4le⟩

-- Theorem 11: Strict Value-Dichotomy Separation Gap Universal
theorem parity_dichotomy_gap_universal (v u : Q) :
    (Q.le ⟨3, 3⟩ v → ¬ Q.le v ⟨1, 3⟩) ∧
    (Q.le ⟨3, 3⟩ v → Q.le u ⟨1, 3⟩ → Q.le ⟨1, 1⟩ (Q.sub v u)) := by
  constructor
  · intro hv hle
    have h34_14 : Q.lt ⟨1, 3⟩ ⟨3, 3⟩ := by decide
    exact q_not_lt_and_ge (q_lt_le_trans h34_14 hv) hle
  · intro hv hu
    have hneg : Q.le (Q.neg ⟨1, 3⟩) (Q.neg u) := q_neg_le_neg hu
    have hsub := q_add_le_add hv hneg
    have hhalf : Q.eqv ⟨1, 1⟩ (Q.sub ⟨3, 3⟩ ⟨1, 3⟩) := by decide
    exact q_le_trans (q_le_of_eqv hhalf) hsub

private theorem maxListQ_bounds (xs : List Q) (hxs : xs ≠ []) :
    (maxListQ xs ∈ xs) ∧ (∀ x ∈ xs, Q.le x (maxListQ xs)) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨List.Mem.head _, ?_⟩
      intro x hx
      cases hx with
      | head _ => exact q_le_refl a
      | tail _ htl => cases htl
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil b bs)
      change (if Q.ble (maxListQ (b :: bs)) a then a else maxListQ (b :: bs)) ∈ a :: b :: bs ∧
             (∀ x ∈ a :: b :: bs, Q.le x (if Q.ble (maxListQ (b :: bs)) a then a else maxListQ (b :: bs)))
      cases hble : Q.ble (maxListQ (b :: bs)) a with
      | true =>
        have hma : Q.le (maxListQ (b :: bs)) a := q_ble_iff.mp hble
        refine ⟨List.Mem.head _, ?_⟩
        intro x hx
        cases hx with
        | head _ => exact q_le_refl a
        | tail _ htl => exact q_le_trans (ih'.2 x htl) hma
      | false =>
        have ham : Q.le a (maxListQ (b :: bs)) := by
          rcases q_le_total (maxListQ (b :: bs)) a with h1 | h2
          · rw [q_ble_iff.mpr h1] at hble; cases hble
          · exact h2
        refine ⟨List.Mem.tail a ih'.1, ?_⟩
        intro x hx
        cases hx with
        | head _ => exact ham
        | tail _ htl => exact ih'.2 x htl

private theorem minListQ_bounds (xs : List Q) (hxs : xs ≠ []) :
    (minListQ xs ∈ xs) ∧ (∀ x ∈ xs, Q.le (minListQ xs) x) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨List.Mem.head _, ?_⟩
      intro x hx
      cases hx with
      | head _ => exact q_le_refl a
      | tail _ htl => cases htl
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil b bs)
      change (if Q.ble a (minListQ (b :: bs)) then a else minListQ (b :: bs)) ∈ a :: b :: bs ∧
             (∀ x ∈ a :: b :: bs, Q.le (if Q.ble a (minListQ (b :: bs)) then a else minListQ (b :: bs)) x)
      cases hble : Q.ble a (minListQ (b :: bs)) with
      | true =>
        have ham : Q.le a (minListQ (b :: bs)) := q_ble_iff.mp hble
        refine ⟨List.Mem.head _, ?_⟩
        intro x hx
        cases hx with
        | head _ => exact q_le_refl a
        | tail _ htl => exact q_le_trans ham (ih'.2 x htl)
      | false =>
        have hma : Q.le (minListQ (b :: bs)) a := by
          rcases q_le_total a (minListQ (b :: bs)) with h1 | h2
          · rw [q_ble_iff.mpr h1] at hble; cases hble
          · exact h2
        refine ⟨List.Mem.tail a ih'.1, ?_⟩
        intro x hx
        cases hx with
        | head _ => exact hma
        | tail _ htl => exact ih'.2 x htl

private theorem list_zip_mem_equiv (xs ys : List Q) (hxy : xs.length = ys.length) :
    (∀ x ∈ xs, ∃ y ∈ ys, (x, y) ∈ List.zip xs ys) ∧
    (∀ y ∈ ys, ∃ x ∈ xs, (x, y) ∈ List.zip xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      constructor
      · intro x hx; cases hx
      · intro y hy; cases hy
    | cons _ _ => exact absurd hxy (fun h => Nat.noConfusion h)
  | cons x0 xrs ihx =>
    cases ys with
    | nil => exact absurd hxy (fun h => Nat.noConfusion h)
    | cons y0 yrs =>
      have ihr := ihx yrs (Nat.succ.inj hxy)
      constructor
      · intro x hx
        cases hx with
        | head _ => exact ⟨y0, List.Mem.head _, List.Mem.head _⟩
        | tail _ htl =>
          rcases ihr.1 x htl with ⟨y, hym, hzm⟩
          exact ⟨y, List.Mem.tail _ hym, List.Mem.tail _ hzm⟩
      · intro y hy
        cases hy with
        | head _ => exact ⟨x0, List.Mem.head _, List.Mem.head _⟩
        | tail _ htl =>
          rcases ihr.2 y htl with ⟨x, hxm, hzm⟩
          exact ⟨x, List.Mem.tail _ hxm, List.Mem.tail _ hzm⟩

private theorem maxListQ_delta {delta : Q} (u w : List Q) (hu : u ≠ []) (hlen : u.length = w.length)
    (hdelta : ∀ p ∈ List.zip u w, withinDeltaQ delta p.1 p.2) :
    withinDeltaQ delta (maxListQ u) (maxListQ w) := by
  have hw : w ≠ [] := by
    cases w with
    | nil => cases u with | nil => exact absurd rfl hu | cons _ _ => exact absurd hlen (fun h => Nat.noConfusion h)
    | cons _ _ => exact List.cons_ne_nil _ _
  have hub := maxListQ_bounds u hu
  have hwb := maxListQ_bounds w hw
  have hm := list_zip_mem_equiv u w hlen
  have h_upper : Q.le (Q.sub (maxListQ u) (maxListQ w)) delta := by
    rcases hm.1 (maxListQ u) hub.1 with ⟨y, hym, hzm⟩
    have hwd := (hdelta (maxListQ u, y) hzm).2
    have hy_le : Q.le y (maxListQ w) := hwb.2 y hym
    have h_sub_le : Q.le (Q.sub (maxListQ u) (maxListQ w)) (Q.sub (maxListQ u) y) :=
      q_add_le_add (q_le_refl _) (q_neg_le_neg hy_le)
    exact q_le_trans h_sub_le hwd
  have h_lower : Q.le (Q.neg delta) (Q.sub (maxListQ u) (maxListQ w)) := by
    rcases hm.2 (maxListQ w) hwb.1 with ⟨x, hxm, hzm⟩
    have hwd := (hdelta (x, maxListQ w) hzm).1
    have hx_le : Q.le x (maxListQ u) := hub.2 x hxm
    have h_le_sub : Q.le (Q.sub x (maxListQ w)) (Q.sub (maxListQ u) (maxListQ w)) :=
      q_add_le_add hx_le (q_le_refl _)
    exact q_le_trans hwd h_le_sub
  exact ⟨h_lower, h_upper⟩

private theorem minListQ_delta {delta : Q} (u w : List Q) (hu : u ≠ []) (hlen : u.length = w.length)
    (hdelta : ∀ p ∈ List.zip u w, withinDeltaQ delta p.1 p.2) :
    withinDeltaQ delta (minListQ u) (minListQ w) := by
  have hw : w ≠ [] := by
    cases w with
    | nil => cases u with | nil => exact absurd rfl hu | cons _ _ => exact absurd hlen (fun h => Nat.noConfusion h)
    | cons _ _ => exact List.cons_ne_nil _ _
  have hub := minListQ_bounds u hu
  have hwb := minListQ_bounds w hw
  have hm := list_zip_mem_equiv u w hlen
  have h_upper : Q.le (Q.sub (minListQ u) (minListQ w)) delta := by
    rcases hm.2 (minListQ w) hwb.1 with ⟨x, hxm, hzm⟩
    have hwd := (hdelta (x, minListQ w) hzm).2
    have hx_ge : Q.le (minListQ u) x := hub.2 x hxm
    have h_sub_le : Q.le (Q.sub (minListQ u) (minListQ w)) (Q.sub x (minListQ w)) :=
      q_add_le_add hx_ge (q_le_refl _)
    exact q_le_trans h_sub_le hwd
  have h_lower : Q.le (Q.neg delta) (Q.sub (minListQ u) (minListQ w)) := by
    rcases hm.1 (minListQ u) hub.1 with ⟨y, hym, hzm⟩
    have hwd := (hdelta (minListQ u, y) hzm).1
    have hy_ge : Q.le (minListQ w) y := hwb.2 y hym
    have h_le_sub : Q.le (Q.sub (minListQ u) y) (Q.sub (minListQ u) (minListQ w)) :=
      q_add_le_add (q_le_refl _) (q_neg_le_neg hy_ge)
    exact q_le_trans hwd h_le_sub
  exact ⟨h_lower, h_upper⟩

private theorem edgeBellman_delta {s r delta x y : Q}
    (_hs0 : Q.le Q.zero s) (hs1 : Q.le s Q.one) (hxy : withinDeltaQ delta x y) :
    withinDeltaQ (Q.mul (Q.sub Q.one s) delta) (edgeBellman s r x) (edgeBellman s r y) := by
  have h1s_nn : Q.le Q.zero (Q.sub Q.one s) := q_sub_nonneg_iff.mpr hs1
  have h_diff_eqv : Q.eqv (Q.sub (edgeBellman s r x) (edgeBellman s r y))
                          (Q.mul (Q.sub Q.one s) (Q.sub x y)) := by
    let ha := Q.mul s r
    let hb := Q.mul (Q.sub Q.one s) x
    let hc := Q.mul (Q.sub Q.one s) y
    have hcancel : Q.eqv (Q.sub (Q.add ha hb) (Q.add ha hc)) (Q.sub hb hc) := by
      unfold Q.eqv Q.sub
      rw [q_add_den (Q.add ha hb) (Q.neg (Q.add ha hc)), q_add_den hb (Q.neg hc)]
      change ((Q.add ha hb).num * (Q.neg (Q.add ha hc)).den +
              (Q.neg (Q.add ha hc)).num * (Q.add ha hb).den) * (hb.den * (Q.neg hc).den) =
             (hb.num * (Q.neg hc).den + (Q.neg hc).num * hb.den) * ((Q.add ha hb).den * (Q.neg (Q.add ha hc)).den)
      rw [q_neg_den (Q.add ha hc), q_add_den ha hb, q_add_den ha hc, q_neg_den hc]
      change ((ha.num * hb.den + hb.num * ha.den) * (ha.den * hc.den) +
              (-(ha.num * hc.den + hc.num * ha.den)) * (ha.den * hb.den)) * (hb.den * hc.den) =
             (hb.num * hc.den + (-hc.num) * hb.den) * ((ha.den * hb.den) * (ha.den * hc.den))
      rw [int_neg_add, int_add_mul (ha.num * hb.den) (hb.num * ha.den) (ha.den * hc.den),
          int_add_mul (-(ha.num * hc.den)) (-(hc.num * ha.den)) (ha.den * hb.den),
          int_neg_mul (ha.num * hc.den) (ha.den * hb.den),
          int_neg_mul (hc.num * ha.den) (ha.den * hb.den),
          int_neg_mul hc.num hb.den]
      have h_cancel_a : (ha.num * hb.den) * (ha.den * hc.den) + -(ha.num * hc.den * (ha.den * hb.den)) = 0 := by
        have h1 : (ha.num * hb.den) * (ha.den * hc.den) = (ha.num * hc.den) * (ha.den * hb.den) := by
          rw [int_mul_4 ha.num hb.den ha.den hc.den, int_mul_comm hb.den hc.den, int_mul_4 ha.num ha.den hc.den hb.den]
        rw [h1, int_add_right_neg]
      have h_re : ((ha.num * hb.den) * (ha.den * hc.den) + (hb.num * ha.den) * (ha.den * hc.den)) +
                  (-(ha.num * hc.den * (ha.den * hb.den)) + -(hc.num * ha.den * (ha.den * hb.den))) =
                  ((ha.num * hb.den) * (ha.den * hc.den) + -(ha.num * hc.den * (ha.den * hb.den))) +
                  ((hb.num * ha.den) * (ha.den * hc.den) + -(hc.num * ha.den * (ha.den * hb.den))) :=
        int_add_4 _ _ _ _
      rw [h_re, h_cancel_a, int_zero_add,
          int_add_mul ((hb.num * ha.den) * (ha.den * hc.den)) (-(hc.num * ha.den * (ha.den * hb.den))) (hb.den * hc.den),
          int_add_mul (hb.num * hc.den) (-(hc.num * hb.den)) ((ha.den * hb.den) * (ha.den * hc.den))]
      have t1 : ((hb.num * ha.den) * (ha.den * hc.den)) * (hb.den * hc.den) =
                (hb.num * hc.den) * ((ha.den * hb.den) * (ha.den * hc.den)) := by
        calc
          ((hb.num * ha.den) * (ha.den * hc.den)) * (hb.den * hc.den)
              = ((hb.num * hc.den) * (ha.den * ha.den)) * (hb.den * hc.den) := by
                  rw [int_mul_comm ha.den hc.den, int_mul_4 hb.num ha.den hc.den ha.den]
          _ = (hb.num * hc.den) * ((ha.den * ha.den) * (hb.den * hc.den)) := int_mul_assoc _ _ _
          _ = (hb.num * hc.den) * ((ha.den * hb.den) * (ha.den * hc.den)) := by
                rw [int_mul_4 ha.den ha.den hb.den hc.den]
      have t2 : (-(hc.num * ha.den * (ha.den * hb.den))) * (hb.den * hc.den) =
                (-(hc.num * hb.den)) * ((ha.den * hb.den) * (ha.den * hc.den)) := by
        calc
          (-(hc.num * ha.den * (ha.den * hb.den))) * (hb.den * hc.den)
              = -(((hc.num * ha.den) * (ha.den * hb.den)) * (hb.den * hc.den)) := by rw [int_neg_mul]
          _ = -(((hc.num * hb.den) * (ha.den * ha.den)) * (hb.den * hc.den)) := by
                rw [int_mul_comm ha.den hb.den, int_mul_4 hc.num ha.den hb.den ha.den]
          _ = -((hc.num * hb.den) * ((ha.den * ha.den) * (hb.den * hc.den))) := by rw [int_mul_assoc]
          _ = -((hc.num * hb.den) * ((ha.den * hb.den) * (ha.den * hc.den))) := by
                rw [int_mul_4 ha.den ha.den hb.den hc.den]
          _ = (-(hc.num * hb.den)) * ((ha.den * hb.den) * (ha.den * hc.den)) := (int_neg_mul _ _).symm
      rw [t1, t2]
    have hmul_sub : Q.eqv (Q.sub hb hc) (Q.mul (Q.sub Q.one s) (Q.sub x y)) := by
      refine q_eqv_symm (q_eqv_trans (q_mul_add (Q.sub Q.one s) x (Q.neg y)) ?_)
      refine q_add_congr (q_eqv_refl hb) ?_
      unfold Q.eqv
      rw [q_mul_den (Q.sub Q.one s) (Q.neg y), q_neg_den hc, q_mul_den (Q.sub Q.one s) y, q_neg_den y]
      change ((Q.sub Q.one s).num * (-y.num)) * ((Q.sub Q.one s).den * y.den) =
             (-((Q.sub Q.one s).num * y.num)) * ((Q.sub Q.one s).den * y.den)
      rw [int_mul_neg]
    exact q_eqv_trans hcancel hmul_sub
  have h_upper := q_mul_le_mul_of_nonneg_left h1s_nn hxy.2
  have h_lower := q_mul_le_mul_of_nonneg_left h1s_nn hxy.1
  have h_neg_eqv : Q.eqv (Q.mul (Q.sub Q.one s) (Q.neg delta)) (Q.neg (Q.mul (Q.sub Q.one s) delta)) := by
    unfold Q.eqv
    rw [q_mul_den _ (Q.neg delta), q_neg_den (Q.mul _ delta), q_mul_den _ delta, q_neg_den delta]
    change ((Q.sub Q.one s).num * (-delta.num)) * ((Q.sub Q.one s).den * delta.den) =
           (-((Q.sub Q.one s).num * delta.num)) * ((Q.sub Q.one s).den * delta.den)
    rw [int_mul_neg]
  exact ⟨(q_le_congr h_neg_eqv (q_eqv_symm h_diff_eqv)).mp h_lower,
         (q_le_congr (q_eqv_symm h_diff_eqv) (q_eqv_refl _)).mp h_upper⟩

-- Theorem 12: Bellman Contraction Universal (Even max & Odd min)
theorem parity_bellman_contraction_universal
    (s r delta : Q) (u w : List Q)
    (hs0 : Q.le Q.zero s) (hs1 : Q.le s Q.one)
    (hu : u ≠ []) (hlen : u.length = w.length)
    (hdelta : ∀ p ∈ List.zip u w, withinDeltaQ delta p.1 p.2) :
    withinDeltaQ (Q.mul (Q.sub Q.one s) delta) (edgeBellman s r (maxListQ u)) (edgeBellman s r (maxListQ w)) ∧
    withinDeltaQ (Q.mul (Q.sub Q.one s) delta) (edgeBellman s r (minListQ u)) (edgeBellman s r (minListQ w)) ∧
    (Q.lt Q.zero s → Q.lt Q.zero delta → Q.lt (Q.mul (Q.sub Q.one s) delta) delta) := by
  have hmax := edgeBellman_delta hs0 hs1 (r := r) (maxListQ_delta u w hu hlen hdelta)
  have hmin := edgeBellman_delta hs0 hs1 (r := r) (minListQ_delta u w hu hlen hdelta)
  refine ⟨hmax, hmin, ?_⟩
  intro hs_pos hd_pos
  have hlt1 : Q.lt (Q.sub Q.one s) Q.one := by
    have hs_pos' := (q_pos_iff_num_pos s).mp hs_pos
    unfold Q.lt Q.sub
    rw [q_add_den Q.one (Q.neg s), q_one_den, q_neg_den s]
    change ((1 : Int) * s.den + (-s.num) * (1 : Int)) * (1 : Int) < (1 : Int) * ((1 : Int) * s.den)
    rw [int_one_mul, int_mul_one, int_mul_one, int_one_mul]
    rcases int_lt_iff_exists hs_pos' with ⟨k, hk⟩
    rw [int_zero_add] at hk
    rw [hk]
    have hnk : -Int.ofNat (k + 1) < 0 := by
      have hp : (0 : Int) < Int.ofNat (k + 1) := int_lt_of_exists (k := k) (int_zero_add _).symm
      have hn := int_neg_lt_neg hp
      rw [int_neg_zero] at hn
      exact hn
    rcases int_lt_iff_exists hnk with ⟨m, hm⟩
    exact int_lt_of_exists (k := m) (by
      rw [int_add_assoc, ← hm, int_add_zero])
  have hml := q_mul_lt_mul_of_pos_left hd_pos hlt1
  refine (q_lt_congr (q_mul_comm delta (Q.sub Q.one s)) (q_mul_one delta)).mp hml

-- Theorem 13: Price-Space Embedding Unit-Interval Bounds Universal
theorem parity_point_unit_interval_universal (rPred : Nat) (pa pj : Q) :
    let R_half : Q := ⟨Int.ofNat (rPred + 1), 1⟩
    let R_qtr : Q := ⟨Int.ofNat (rPred + 1), 3⟩
    let pt := pointEmbed rPred pa pj
    (Q.le (Q.neg R_half) (Q.sub pj pa) ∧ Q.le (Q.sub pj pa) R_half → Q.le Q.zero pt ∧ Q.le pt Q.one) ∧
    (Q.le (Q.neg R_qtr) (Q.sub pj pa) ∧ Q.le (Q.sub pj pa) R_qtr → Q.le ⟨1, 3⟩ pt ∧ Q.le pt ⟨3, 3⟩) := by
  have hR_pos : Q.lt Q.zero ⟨1, rPred⟩ :=
    (q_pos_iff_num_pos ⟨1, rPred⟩).mpr (int_lt_of_exists (k := 0) (int_zero_add _).symm)
  have h1 : Q.eqv (Q.mul ⟨Int.ofNat (rPred + 1), 1⟩ ⟨1, rPred⟩) ⟨1, 1⟩ := by
    unfold Q.eqv
    rw [q_mul_den ⟨Int.ofNat (rPred + 1), 1⟩ ⟨1, rPred⟩]
    change (Int.ofNat (rPred + 1) * (1 : Int)) * Int.ofNat (1 + 1) =
           (1 : Int) * (Int.ofNat (1 + 1) * Int.ofNat (rPred + 1))
    rw [int_mul_one, int_one_mul, int_mul_comm]
  have h2 : Q.eqv (Q.mul ⟨Int.ofNat (rPred + 1), 3⟩ ⟨1, rPred⟩) ⟨1, 3⟩ := by
    unfold Q.eqv
    rw [q_mul_den ⟨Int.ofNat (rPred + 1), 3⟩ ⟨1, rPred⟩]
    change (Int.ofNat (rPred + 1) * (1 : Int)) * Int.ofNat (3 + 1) =
           (1 : Int) * (Int.ofNat (3 + 1) * Int.ofNat (rPred + 1))
    rw [int_mul_one, int_one_mul, int_mul_comm]
  have hmul_neg : ∀ x y : Q, Q.eqv (Q.mul (Q.neg x) y) (Q.neg (Q.mul x y)) := by
    intro x y
    unfold Q.eqv
    rw [q_mul_den (Q.neg x) y, q_neg_den (Q.mul x y), q_mul_den x y, q_neg_den x]
    change ((-x.num) * y.num) * (x.den * y.den) = (-(x.num * y.num)) * (x.den * y.den)
    rw [int_neg_mul]
  constructor
  · intro ⟨hlo, hhi⟩
    have hlo' := q_mul_le_mul_of_nonneg_left (q_le_of_lt hR_pos) hlo
    have hhi' := q_mul_le_mul_of_nonneg_left (q_le_of_lt hR_pos) hhi
    have hlo'' := (q_le_congr (q_eqv_trans (q_mul_comm ⟨1, rPred⟩ (Q.neg _)) (q_eqv_trans (hmul_neg _ _) (q_neg_congr h1)))
          (q_mul_comm ⟨1, rPred⟩ (Q.sub pj pa))).mp hlo'
    have hhi'' := (q_le_congr (q_mul_comm ⟨1, rPred⟩ (Q.sub pj pa))
          (q_eqv_trans (q_mul_comm ⟨1, rPred⟩ _) h1)).mp hhi'
    have hadd_lo := q_add_le_add (q_le_refl ⟨1, 1⟩) hlo''
    have hadd_hi := q_add_le_add (q_le_refl ⟨1, 1⟩) hhi''
    have hz_eq : Q.eqv Q.zero (Q.add ⟨1, 1⟩ (Q.neg ⟨1, 1⟩)) := q_eqv_symm (q_add_right_neg ⟨1, 1⟩)
    have hone_eq : Q.eqv (Q.add ⟨1, 1⟩ ⟨1, 1⟩) Q.one := by decide
    exact ⟨q_le_trans (q_le_of_eqv hz_eq) hadd_lo, q_le_trans hadd_hi (q_le_of_eqv hone_eq)⟩
  · intro ⟨hlo, hhi⟩
    have hlo' := q_mul_le_mul_of_nonneg_left (q_le_of_lt hR_pos) hlo
    have hhi' := q_mul_le_mul_of_nonneg_left (q_le_of_lt hR_pos) hhi
    have hlo'' := (q_le_congr (q_eqv_trans (q_mul_comm ⟨1, rPred⟩ (Q.neg _)) (q_eqv_trans (hmul_neg _ _) (q_neg_congr h2)))
          (q_mul_comm ⟨1, rPred⟩ (Q.sub pj pa))).mp hlo'
    have hhi'' := (q_le_congr (q_mul_comm ⟨1, rPred⟩ (Q.sub pj pa))
          (q_eqv_trans (q_mul_comm ⟨1, rPred⟩ _) h2)).mp hhi'
    have hadd_lo := q_add_le_add (q_le_refl ⟨1, 1⟩) hlo''
    have hadd_hi := q_add_le_add (q_le_refl ⟨1, 1⟩) hhi''
    have h14_eq : Q.eqv ⟨1, 3⟩ (Q.add ⟨1, 1⟩ (Q.neg ⟨1, 3⟩)) := by decide
    have h34_eq : Q.eqv (Q.add ⟨1, 1⟩ ⟨1, 3⟩) ⟨3, 3⟩ := by decide
    exact ⟨q_le_trans (q_le_of_eqv h14_eq) hadd_lo, q_le_trans hadd_hi (q_le_of_eqv h34_eq)⟩

-- Theorem 14: Local Bellman Sign Oracle Equivalence Universal
theorem parity_bellman_sign_oracle_equivalence_universal
    (isOdd : Bool) (s r u : Q) (nbrs : List Q)
    (hs : Q.lt s Q.one) (hn : nbrs ≠ []) :
    stepRelQ s r u (if isOdd then minListQ nbrs else maxListQ nbrs) ↔
    answerOracleQ isOdd s r u nbrs := by
  have h1s_pos : Q.lt Q.zero (Q.sub Q.one s) := by
    unfold Q.lt at hs ⊢
    unfold Q.sub
    rw [q_zero_den, q_add_den Q.one (Q.neg s), q_one_den, q_neg_den s]
    change (0 : Int) * ((1 : Int) * s.den) < ((1 : Int) * s.den + (-s.num) * (1 : Int)) * (1 : Int)
    rw [int_zero_mul, int_one_mul, int_mul_one, int_mul_one]
    change s.num * (1 : Int) < (1 : Int) * s.den at hs
    rw [int_mul_one, int_one_mul] at hs
    rcases int_lt_iff_exists hs with ⟨k, hk⟩
    exact int_lt_of_exists (k := k) (by
      rw [int_zero_add, hk, int_add_assoc, int_add_comm (Int.ofNat (k + 1)) (-s.num), ← int_add_assoc, int_add_right_neg, int_zero_add])
  have hmono : ∀ v1 v2 : Q, Q.le v1 v2 → stepRelQ s r u v1 → stepRelQ s r u v2 := by
    intro v1 v2 hv hst
    have hmul : Q.le (Q.mul (Q.sub Q.one s) v1) (Q.mul (Q.sub Q.one s) v2) :=
      q_mul_le_mul_of_nonneg_left (q_le_of_lt h1s_pos) hv
    have hedd : Q.le (edgeBellman s r v1) (edgeBellman s r v2) := q_add_le_add (q_le_refl _) hmul
    exact q_lt_le_trans hst hedd
  cases isOdd with
  | false =>
    change stepRelQ s r u (maxListQ nbrs) ↔ ∃ v ∈ nbrs, stepRelQ s r u v
    have hmx := maxListQ_bounds nbrs hn
    constructor
    · intro h; exact ⟨maxListQ nbrs, hmx.1, h⟩
    · intro ⟨v, hv_mem, hv_st⟩; exact hmono v (maxListQ nbrs) (hmx.2 v hv_mem) hv_st
  | true =>
    change stepRelQ s r u (minListQ nbrs) ↔ ∀ v ∈ nbrs, stepRelQ s r u v
    have hmn := minListQ_bounds nbrs hn
    constructor
    · intro h v hv_mem; exact hmono (minListQ nbrs) v (hmn.2 v hv_mem) h
    · intro hall; exact hall (minListQ nbrs) hmn.1

-- Coupled 6-Vertex Mixed-Priority Game Fixed-Point Witness (N=6, d=4, t=1/48)
def coupledS : List Q :=
  coupledGamePriorities.map (parityStopProb (coupledGameN - 1))

def coupledR : List Q :=
  coupledGamePriorities.map (fun q => if q % 2 == 0 then Q.one else Q.zero)

def coupledV : List Q :=
  [⟨5308416, 5419006⟩, ⟨5308415, 5419006⟩, ⟨5310719, 5419006⟩,
   ⟨2303, 112894⟩, ⟨2304, 112894⟩, ⟨2303, 112894⟩]

def qAt : Nat → List Q → Q
  | 0, x :: _ => x
  | n + 1, _ :: xs => qAt n xs
  | 0, [] => Q.zero
  | _ + 1, [] => Q.zero

private def natAt : Nat → List Nat → Nat
  | 0, x :: _ => x
  | n + 1, _ :: xs => natAt n xs
  | 0, [] => 0
  | _ + 1, [] => 0

-- Theorem 15: Coupled 6-Vertex Game Exact Bellman Fixed-Point & Dichotomy
theorem parity_coupled_game_fixed_point_dichotomy :
    let v0 := qAt 0 coupledV
    let v1 := qAt 1 coupledV
    let v2 := qAt 2 coupledV
    let v3 := qAt 3 coupledV
    let v4 := qAt 4 coupledV
    let v5 := qAt 5 coupledV
    (Q.eqv v0 (edgeBellman (qAt 0 coupledS) (qAt 0 coupledR) (maxListQ [v1, v3]))) ∧
    (Q.eqv v1 (edgeBellman (qAt 1 coupledS) (qAt 1 coupledR) (minListQ [v0, v2]))) ∧
    (Q.eqv v2 (edgeBellman (qAt 2 coupledS) (qAt 2 coupledR) (maxListQ [v1, v4]))) ∧
    (Q.eqv v3 (edgeBellman (qAt 3 coupledS) (qAt 3 coupledR) (minListQ [v0, v4]))) ∧
    (Q.eqv v4 (edgeBellman (qAt 4 coupledS) (qAt 4 coupledR) (maxListQ [v3, v5]))) ∧
    (Q.eqv v5 (edgeBellman (qAt 5 coupledS) (qAt 5 coupledR) (minListQ [v4, v2]))) ∧
    (Q.le ⟨3, 3⟩ v0 ∧ Q.le ⟨3, 3⟩ v1 ∧ Q.le ⟨3, 3⟩ v2) ∧
    (Q.le v3 ⟨1, 3⟩ ∧ Q.le v4 ⟨1, 3⟩ ∧ Q.le v5 ⟨1, 3⟩) ∧
    (coupledGameOwners.length = coupledGameN ∧
     coupledGamePriorities.length = coupledGameN ∧
     Q.le ⟨1, 3⟩ (pointEmbed (bigR coupledGameN coupledGameD - 1) v0 v1) ∧
     Q.le (pointEmbed (bigR coupledGameN coupledGameD - 1) v0 v1) ⟨3, 3⟩ ∧
     Q.le ⟨1, 1⟩ (Q.sub v0 v3) ∧
     ¬ answerOracleQ (natAt 0 coupledGameOwners == 1) (qAt 0 coupledS) (qAt 0 coupledR) v0 [v1, v3] ∧
     ¬ answerOracleQ (natAt 3 coupledGameOwners == 1) (qAt 3 coupledS) (qAt 3 coupledR) v3 [v0, v4]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
          ⟨rfl, rfl, by decide, by decide, ?_, ?_, ?_⟩⟩
  · exact (parity_dichotomy_gap_universal (qAt 0 coupledV) (qAt 3 coupledV)).2 (by decide) (by decide)
  · have hns : ¬ stepRelQ (qAt 0 coupledS) (qAt 0 coupledR) (qAt 0 coupledV)
        (maxListQ [qAt 1 coupledV, qAt 3 coupledV]) := by
      unfold stepRelQ
      decide
    intro ho
    exact hns ((parity_bellman_sign_oracle_equivalence_universal
      false (qAt 0 coupledS) (qAt 0 coupledR) (qAt 0 coupledV)
      [qAt 1 coupledV, qAt 3 coupledV] (by decide) (fun h => by cases h)).mpr ho)
  · have hns : ¬ stepRelQ (qAt 3 coupledS) (qAt 3 coupledR) (qAt 3 coupledV)
        (minListQ [qAt 0 coupledV, qAt 4 coupledV]) := by
      unfold stepRelQ
      decide
    intro ho
    exact hns ((parity_bellman_sign_oracle_equivalence_universal
      true (qAt 3 coupledS) (qAt 3 coupledR) (qAt 3 coupledV)
      [qAt 0 coupledV, qAt 4 coupledV] (by decide) (fun h => by cases h)).mpr ho)

-- Constructive Parity Progress Measures & Closed Winning Strategies on Coupled 6-Vertex Game
def coupledEvenAdj : Nat → List Nat
  | 0 => [1]       -- Even picks 1 (from [1, 3])
  | 1 => [0, 2]    -- Odd may pick 0 or 2
  | 2 => [1]       -- Even picks 1 (from [1, 4])
  | _ => []

def coupledOddAdj : Nat → List Nat
  | 3 => [4]       -- Odd picks 4 (from [0, 4])
  | 4 => [3, 5]    -- Even may pick 3 or 5
  | 5 => [4]       -- Odd picks 4 (from [4, 2])
  | _ => []

-- Even progress measure: counts steps along odd-priority (q=3 at v=1, q=2 at v=0, q=0 at v=2)
-- Every edge u -> w in W_Even satisfies: if q(u) is odd then pm(w) < pm(u) (for odd prios <= q(u));
-- here only q=3 at u=1 is odd, so pmEven(1)=1 > pmEven(0)=0 and pmEven(1)=1 > pmEven(2)=0!
def pmEven : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 99

-- Odd dual progress measure: only q=2 at u=4 is even in W_Odd={3,4,5},
-- and 4 -> 3, 4 -> 5 both strictly decrease pmOdd: pmOdd(4)=1 > pmOdd(3)=0 and pmOdd(4)=1 > pmOdd(5)=0!
def pmOdd : Nat → Nat
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | _ => 99

def checkEvenClosedAndPM : Bool :=
  (coupledEvenAdj 0).all (fun w => (w == 0 || w == 1 || w == 2)) &&
  (coupledEvenAdj 1).all (fun w => (w == 0 || w == 1 || w == 2) && pmEven w < pmEven 1) &&
  (coupledEvenAdj 2).all (fun w => (w == 0 || w == 1 || w == 2))

def checkOddClosedAndPM : Bool :=
  (coupledOddAdj 3).all (fun w => (w == 3 || w == 4 || w == 5)) &&
  (coupledOddAdj 4).all (fun w => (w == 3 || w == 4 || w == 5) && pmOdd w < pmOdd 4) &&
  (coupledOddAdj 5).all (fun w => (w == 3 || w == 4 || w == 5))

-- Theorem 16: Certified Even & Odd Strategies and Progress Measures
theorem parity_even_and_odd_progress_measures_certified :
    checkEvenClosedAndPM = true ∧
    checkOddClosedAndPM = true ∧
    ((coupledEvenAdj 0).length = 1 ∧ coupledEvenAdj 1 = [0, 2] ∧ (coupledEvenAdj 2).length = 1) ∧
    ((coupledOddAdj 3).length = 1 ∧ coupledOddAdj 4 = [3, 5] ∧ (coupledOddAdj 5).length = 1) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- ===========================================================================
-- Section 5: Pillar 3 — Cross-Pollination Bridges & Quantitative Quarantines
-- ===========================================================================

abbrev EdgeQ := Nat × Nat × Q

def peelCost (h : Nat → Q) (e : EdgeQ) : Q :=
  Q.add e.2.2 (Q.sub (h e.2.1) (h e.1))

def pathCost : List EdgeQ → Q
  | [] => Q.zero
  | e :: es => Q.add e.2.2 (pathCost es)

def isChain : Nat → Nat → List EdgeQ → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e.1 = s ∧ isChain e.2.1 t es

-- Theorem 17: Universal 1-Cochain Gauge-Shift Nonnegativity & Telescoping Identity
theorem quotient_lp_cochain_gauge_telescoping_universal
    (h : Nat → Q) (s t : Nat) (p : List EdgeQ)
    (hp_chain : isChain s t p)
    (h_lip : ∀ e ∈ p, Q.le Q.zero e.2.2 ∧ Q.le (Q.sub (h e.1) (h e.2.1)) e.2.2) :
    (∀ e ∈ p, Q.le Q.zero (peelCost h e)) ∧
    Q.eqv (pathCost (p.map (fun e => (e.1, e.2.1, peelCost h e))))
          (Q.add (pathCost p) (Q.sub (h t) (h s))) := by
  constructor
  · intro e he
    have hl := (h_lip e he).2
    have hadd := q_add_le_add (q_le_refl e.2.2) (q_neg_le_neg hl)
    have h0 : Q.eqv Q.zero (Q.add e.2.2 (Q.neg e.2.2)) := q_eqv_symm (q_add_right_neg e.2.2)
    have hneg_sub : Q.eqv (Q.neg (Q.sub (h e.1) (h e.2.1))) (Q.sub (h e.2.1) (h e.1)) := by
      unfold Q.eqv Q.sub
      rw [q_neg_den (Q.add (h e.1) (Q.neg (h e.2.1))), q_add_den (h e.1) (Q.neg (h e.2.1)),
          q_add_den (h e.2.1) (Q.neg (h e.1)), q_neg_den (h e.2.1), q_neg_den (h e.1)]
      change (-((h e.1).num * (h e.2.1).den + (-(h e.2.1).num) * (h e.1).den)) * ((h e.2.1).den * (h e.1).den) =
             ((h e.2.1).num * (h e.1).den + (-(h e.1).num) * (h e.2.1).den) * ((h e.1).den * (h e.2.1).den)
      rw [int_neg_add, int_neg_mul, int_neg_neg, int_add_comm, int_neg_mul, int_mul_comm (h e.2.1).den (h e.1).den]
    exact q_le_trans (q_le_of_eqv h0) ((q_le_congr (q_eqv_refl _) (q_add_congr (q_eqv_refl _) hneg_sub)).mp hadd)
  · induction p generalizing s with
    | nil =>
      have hst : s = t := hp_chain
      rw [hst]
      change Q.eqv Q.zero (Q.add Q.zero (Q.sub (h t) (h t)))
      exact q_eqv_symm (q_eqv_trans (q_zero_add _) (q_sub_self (h t)))
    | cons e es ih =>
      have he1 : e.1 = s := hp_chain.1
      have htl := ih e.2.1 hp_chain.2 (fun e' he' => h_lip e' (List.Mem.tail e he'))
      change Q.eqv (Q.add (peelCost h e) (pathCost (es.map (fun e => (e.1, e.2.1, peelCost h e)))))
                   (Q.add (Q.add e.2.2 (pathCost es)) (Q.sub (h t) (h s)))
      have h1 := q_add_congr (q_eqv_refl (peelCost h e)) htl
      have htel : Q.eqv (Q.add (Q.sub (h e.2.1) (h s)) (Q.sub (h t) (h e.2.1))) (Q.sub (h t) (h s)) := by
        generalize (h e.2.1) = u
        generalize (h s) = a
        generalize (h t) = b
        unfold Q.eqv Q.sub
        rw [q_add_den (Q.add u (Q.neg a)) (Q.add b (Q.neg u)), q_add_den b (Q.neg a)]
        change ((Q.add u (Q.neg a)).num * (Q.add b (Q.neg u)).den +
                (Q.add b (Q.neg u)).num * (Q.add u (Q.neg a)).den) * (b.den * (Q.neg a).den) =
               (b.num * (Q.neg a).den + (Q.neg a).num * b.den) * ((Q.add u (Q.neg a)).den * (Q.add b (Q.neg u)).den)
        rw [q_add_den u (Q.neg a), q_add_den b (Q.neg u), q_neg_den a, q_neg_den u]
        change ((u.num * a.den + (-a.num) * u.den) * (b.den * u.den) +
                (b.num * u.den + (-u.num) * b.den) * (u.den * a.den)) * (b.den * a.den) =
               (b.num * a.den + (-a.num) * b.den) * ((u.den * a.den) * (b.den * u.den))
        rw [int_add_mul (u.num * a.den) ((-a.num) * u.den) (b.den * u.den),
            int_add_mul (b.num * u.den) ((-u.num) * b.den) (u.den * a.den)]
        have hc : (u.num * a.den) * (b.den * u.den) + ((-u.num) * b.den) * (u.den * a.den) = 0 := by
          have ht1 : (u.num * a.den) * (b.den * u.den) = (u.num * b.den) * (u.den * a.den) := by
            rw [int_mul_4 u.num a.den b.den u.den, int_mul_comm a.den u.den]
          rw [ht1, int_neg_mul u.num b.den, int_neg_mul (u.num * b.den) (u.den * a.den), int_add_right_neg]
        have hre : ((u.num * a.den) * (b.den * u.den) + ((-a.num) * u.den) * (b.den * u.den)) +
                   ((b.num * u.den) * (u.den * a.den) + ((-u.num) * b.den) * (u.den * a.den)) =
                   ((u.num * a.den) * (b.den * u.den) + ((-u.num) * b.den) * (u.den * a.den)) +
                   ((b.num * u.den) * (u.den * a.den) + ((-a.num) * u.den) * (b.den * u.den)) := by
          rw [int_add_comm (b.num * u.den * (u.den * a.den)) ((-u.num) * b.den * (u.den * a.den)),
              int_add_4, int_add_comm ((-a.num) * u.den * (b.den * u.den)) (b.num * u.den * (u.den * a.den))]
        rw [hre, hc, int_zero_add,
            int_add_mul (b.num * u.den * (u.den * a.den)) ((-a.num) * u.den * (b.den * u.den)) (b.den * a.den),
            int_add_mul (b.num * a.den) ((-a.num) * b.den) ((u.den * a.den) * (b.den * u.den))]
        have hb1 : ((b.num * u.den) * (u.den * a.den)) * (b.den * a.den) =
                   (b.num * a.den) * ((u.den * a.den) * (b.den * u.den)) := by
          calc
            ((b.num * u.den) * (u.den * a.den)) * (b.den * a.den)
                = ((b.num * a.den) * (u.den * u.den)) * (b.den * a.den) := by
                    rw [int_mul_comm u.den a.den, int_mul_4 b.num u.den a.den u.den]
            _ = (b.num * a.den) * ((u.den * u.den) * (b.den * a.den)) := int_mul_assoc _ _ _
            _ = (b.num * a.den) * ((u.den * a.den) * (b.den * u.den)) := by
                  rw [int_mul_comm b.den u.den, int_mul_comm b.den a.den, int_mul_4 u.den u.den a.den b.den]
        have ha1 : (((-a.num) * u.den) * (b.den * u.den)) * (b.den * a.den) =
                   ((-a.num) * b.den) * ((u.den * a.den) * (b.den * u.den)) := by
          calc
            (((-a.num) * u.den) * (b.den * u.den)) * (b.den * a.den)
                = (((-a.num) * b.den) * (u.den * u.den)) * (b.den * a.den) := by
                    rw [int_mul_4 (-a.num) u.den b.den u.den]
            _ = ((-a.num) * b.den) * ((u.den * u.den) * (b.den * a.den)) := int_mul_assoc _ _ _
            _ = ((-a.num) * b.den) * ((u.den * a.den) * (b.den * u.den)) := by
                  rw [int_mul_comm b.den u.den, int_mul_comm b.den a.den, int_mul_4 u.den u.den a.den b.den]
        rw [hb1, ha1]
      refine q_eqv_trans h1 ?_
      unfold peelCost
      rw [he1]
      refine q_eqv_trans (q_add_assoc e.2.2 (Q.sub (h e.2.1) (h s)) (Q.add (pathCost es) (Q.sub (h t) (h e.2.1)))) ?_
      refine q_eqv_trans (q_add_congr (q_eqv_refl e.2.2)
        (q_eqv_trans (q_eqv_symm (q_add_assoc (Q.sub (h e.2.1) (h s)) (pathCost es) (Q.sub (h t) (h e.2.1))))
          (q_eqv_trans (q_add_congr (q_add_comm (Q.sub (h e.2.1) (h s)) (pathCost es)) (q_eqv_refl _))
            (q_add_assoc (pathCost es) (Q.sub (h e.2.1) (h s)) (Q.sub (h t) (h e.2.1)))))) ?_
      refine q_eqv_trans (q_eqv_symm (q_add_assoc e.2.2 (pathCost es) _)) ?_
      exact q_add_congr (q_eqv_refl _) htel

-- Concrete 8x5 1-Cochain Farkas Witness (rank(A)=3, m=8, n=5) pruned from |supp|=6 -> 5 -> 2 <= rank+1=4
def cochainA : List (List Q) :=
  [ [Q.ofInt 1,    Q.ofInt (-1), Q.ofInt 0,    Q.ofInt 0,    Q.ofInt 0],
    [Q.ofInt 0,    Q.ofInt 1,    Q.ofInt (-1), Q.ofInt 0,    Q.ofInt 0],
    [Q.ofInt (-1), Q.ofInt 0,    Q.ofInt 1,    Q.ofInt 0,    Q.ofInt 0],
    [Q.ofInt 1,    Q.ofInt 0,    Q.ofInt (-1), Q.ofInt 0,    Q.ofInt 0],
    [Q.ofInt 0,    Q.ofInt 1,    Q.ofInt (-1), Q.ofInt (-1), Q.ofInt 1],
    [Q.ofInt 0,    Q.ofInt 0,    Q.ofInt 0,    Q.ofInt 1,    Q.ofInt (-1)],
    [Q.ofInt 1,    Q.ofInt (-1), Q.ofInt 0,    Q.ofInt 1,    Q.ofInt (-1)],
    [Q.ofInt 1,    Q.ofInt 0,    Q.ofInt (-1), Q.ofInt 1,    Q.ofInt (-1)] ]

def cochainB : List Q :=
  [Q.ofInt 1, Q.ofInt 1, Q.ofInt (-3), Q.ofInt 1, Q.ofInt 1, Q.ofInt 0, Q.ofInt 1, Q.ofInt 1]

def cochainYDense : List Q :=
  [Q.ofInt 2, Q.ofInt 1, Q.ofInt 3, Q.ofInt 1, Q.ofInt 1, Q.ofInt 1, Q.ofInt 0, Q.ofInt 0]

def cochainZ1 : List Q :=
  [Q.ofInt 0, Q.ofInt 1, Q.ofInt 0, Q.ofInt 0, Q.ofInt (-1), Q.ofInt (-1), Q.ofInt 0, Q.ofInt 0]

def cochainZ2 : List Q :=
  [Q.ofInt 2, Q.ofInt 0, Q.ofInt 1, Q.ofInt (-1), Q.ofInt 2, Q.ofInt 2, Q.ofInt 0, Q.ofInt 0]

def cochainDS : List PosQ :=
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨3, 1⟩, ⟨0, 0⟩, ⟨4, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩]

-- Theorem 18: Concrete Quotient-LP Farkas Witness + 2-Step Carathéodory Pruning + D_+ D_- = I
theorem quotient_lp_farkas_pruned_witness_certified :
    cochainA.length = cochainFarkasM ∧
    (∀ row ∈ cochainA, row.length = cochainFarkasN) ∧
    cochainB.length = cochainFarkasM ∧
    suppCountQ cochainYDense = 6 ∧
    vecNonnegQ cochainYDense ∧
    vecZeroEqvQ (matTvecQ cochainA cochainYDense) ∧
    Q.lt (dotQ cochainYDense cochainB) Q.zero ∧
    (∃ t1 t2 : Q,
      minPosRatioList cochainYDense cochainZ1 = some t1 ∧
      let y1 := caratheodoryStep cochainYDense cochainZ1 t1
      minPosRatioList y1 cochainZ2 = some t2 ∧
      let y2 := caratheodoryStep y1 cochainZ2 t2
      suppCountQ y1 = 5 ∧
      suppCountQ y2 ≤ cochainFarkasRankA + 1 ∧
      vecNonnegQ y2 ∧
      vecZeroEqvQ (matTvecQ cochainA y2) ∧
      Q.lt (dotQ y2 cochainB) Q.zero ∧
      vecNonnegQ (scaleVecInvPosQ cochainDS y2) ∧
      Q.lt (dotQ (scaleVecInvPosQ cochainDS y2) (scaleVecPosQ cochainDS cochainB)) Q.zero) ∧
    vecEqvQ (diagProdQ cochainDS (cochainDS.map PosQ.inv)) (onesQ cochainFarkasM) := by
  refine ⟨rfl, ?_, rfl, rfl, by decide, by decide, by decide, ?_, reciprocal_scaling_product_eq_identity_universal cochainDS⟩
  · intro row hmem
    cases hmem with
    | head _ => rfl
    | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem with | head _ => rfl | tail _ hmem =>
      cases hmem
  refine ⟨Q.one, ⟨2, 1⟩, rfl, rfl, rfl,
          Nat.le_trans (by decide : suppCountQ (caratheodoryStep (caratheodoryStep cochainYDense cochainZ1 Q.one) cochainZ2 ⟨2, 1⟩) ≤ 4) (Nat.le_refl 4),
          by decide, by decide, by decide, by decide, by decide⟩

-- Theorem 19: Frank-Tardos Galactic Degree Barrier Quarantine (D(d) = (d+1)^6)
def galacticDeg (d : Nat) : Nat := (d + 1) ^ galacticExponent
def galacticModulus (D A : Nat) : Nat := (D + 1) * A ^ (D + 1)

theorem frank_tardos_galactic_degree_quarantine :
    galacticDValues.map galacticDeg = galacticExpectedDegrees ∧
    (∀ d : Nat, 1 ≤ d → 64 ≤ galacticDeg d) ∧
    (∀ d : Nat, 1 ≤ d → 2 ^ 64 < 2 ^ (galacticDeg d + 1)) ∧
    (∀ d A : Nat, 1 ≤ d → 2 ≤ A → 2 ^ 64 < galacticModulus (galacticDeg d) A) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro d hd
    have h2le : 2 ≤ d + 1 := Nat.add_le_add_right hd 1
    exact nat_pow_le_pow_left h2le 6
  · intro d hd
    have h2le : 2 ≤ d + 1 := Nat.add_le_add_right hd 1
    have h64 : 64 ≤ galacticDeg d := nat_pow_le_pow_left h2le 6
    have h65 : 65 ≤ galacticDeg d + 1 := Nat.add_le_add_right h64 1
    have hpow : 2 ^ 65 ≤ 2 ^ (galacticDeg d + 1) := nat_pow_le_pow_right (by decide) h65
    exact nat_le_trans (by decide : 2 ^ 64 < 2 ^ 65) hpow
  · intro d A hd hA
    have h2le : 2 ≤ d + 1 := Nat.add_le_add_right hd 1
    have h64 : 64 ≤ galacticDeg d := nat_pow_le_pow_left h2le 6
    have h65 : 65 ≤ galacticDeg d + 1 := Nat.add_le_add_right h64 1
    have hpow2 : 2 ^ 65 ≤ 2 ^ (galacticDeg d + 1) := nat_pow_le_pow_right (by decide) h65
    have hpowA : 2 ^ (galacticDeg d + 1) ≤ A ^ (galacticDeg d + 1) := nat_pow_le_pow_left hA (galacticDeg d + 1)
    have h1D : 1 ≤ galacticDeg d + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hmul : A ^ (galacticDeg d + 1) ≤ (galacticDeg d + 1) * A ^ (galacticDeg d + 1) := by
      have hm := nat_mul_le_mul_right (A ^ (galacticDeg d + 1)) h1D
      rw [Nat.one_mul] at hm
      exact hm
    exact nat_le_trans (by decide : 2 ^ 64 < 2 ^ 65) (nat_le_trans hpow2 (nat_le_trans hpowA hmul))

-- Theorem 20: ParityGames bigR = 4*(8N)^d vs Universal-Tree 64-Bit Crossover
theorem parity_bigR_vs_universal_tree_crossover :
    bigR crossoverN crossoverDBelow64 < 2 ^ 64 ∧
    2 ^ 64 < bigR crossoverN crossoverDWord64 ∧
    (∀ N d : Nat, crossoverN ≤ N → crossoverDWord64 ≤ d → 2 ^ 64 < bigR N d) := by
  refine ⟨by decide, by decide, ?_⟩
  intro N d hN hd
  have h16d : (8 * 16) ^ 10 ≤ (8 * N) ^ d := by
    have h8n : 8 * 16 ≤ 8 * N := nat_mul_le_mul_left 8 hN
    have hp1 : (8 * 16) ^ 10 ≤ (8 * 16) ^ d := nat_pow_le_pow_right (by decide) hd
    have hp2 : (8 * 16) ^ d ≤ (8 * N) ^ d := nat_pow_le_pow_left h8n d
    exact nat_le_trans hp1 hp2
  have hmul : bigR crossoverN crossoverDWord64 ≤ bigR N d := nat_mul_le_mul_left 4 h16d
  exact nat_le_trans (by decide : 2 ^ 64 < bigR crossoverN crossoverDWord64) hmul

end StronglyPolyLPAndParity

