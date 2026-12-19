/-
Pure-Init Lean 4.36.0 Formalization: Sidon/Singer, C1a, OQP #23, Discrete Diameter/Heisenberg Cores, & Classical Heritage:
Zero external imports (`0` Mathlib, `0` Std), zero `sorry`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, zero `omega`, zero `simp`, zero `ac_rfl`,
zero `Classical.choice`/`propext`/`Quot.sound`.

Part 1 (`formal-conjectures` / `erdosproblems` / `OQP #23`):
  1. `sidon_difference_counting_bound_universal` (universal `List Nat` Sidon counting `k(k-1) <= 2N`)
  2. `singer_q2_mod7_exact_sidon` (`[0, 1, 3]` mod `7`)
  3. `singer_q3_mod13_exact_sidon` (`[0, 1, 3, 9]` mod `13`)
  4. `singer_q4_mod21_exact_sidon` (`[0, 1, 4, 14, 16]` mod `21`)
  5. `non_sidon_collision_and_erdos_turan_sharpness`
  6. `c1a_autoconv_sum_and_step_bound` (`OptimizationConstants/1a.lean` bridge)
  7. `oqp23_welch_etf_d2_sic_gramian_exact` (`OpenQuantumProblems/23.lean` Bloch tetrahedral ETF)

Part 2 (`LuminaBench +4` 2026-11-28 constructive cores):
  8. `unit_diameter_elim_budget_universal` (`unit-diameter-v2`)
  9. `unit_diameter_n36_vs_a136184_counterexample` (`unit-diameter-v2`: `1260 < 1434`)
 10. `consecutive_cycle_step_and_formula_bounds` (`consecutive-cycle-diameter-v2`)
 11. `consecutive_cycle_0_to_j_path_universal` (`consecutive-cycle-diameter-v2` universal path)
 12. `heisenberg_group_assoc_and_word_sandwich` (`heisenberg-distance-clt`: `S <= D <= S + 2M`)
 13. `heisenberg_pair_variance_cleared_universal` (`heisenberg-distance-clt`: `6*Var = M^2 - 1`)
 14. `rank_two_sharp_lower_bound_universal` (`rank-two-prime-power`: `4q - 4` lower bound)
 15. `rank_two_q5_extension_witness` (`rank-two-prime-power`: `q=5` threshold `17`)

Part 3 (`ISMI`/`OpenITI` Classical Algebraic Heritage):
 16. `al_karaji_sum_cubes_eq_sum_sq` (`ISMI /person/76981`, `/text/97990`)
 17. `al_karaji_sum_cubes_cleared_universal` (`4 * sumCubes n = (n * (n + 1))^2`)
 18. `al_samawal_laurent_monomial_index_law` (`ISMI /person/24831`, `/text/102132`)
 19. `al_samawal_laurent_table_mul_exact` (`al-Bahir` Laurent table convolution)
 20. `ibn_al_haytham_cube_to_fourth_identity` (`ISMI /person/74095`, `OpenITI 0430IbnHaytham`)
 21. `ibn_al_haytham_sum_fourth_powers_universal` (`30 * sumFourth n = n(n+1)(2n+1)(3n^2+3n-1)`)
-/

namespace ConjecturesAndHeritage

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def singerQ2Mod : Nat := 7
def singerQ2Set : List Nat := [0, 1, 3]
def singerQ3Mod : Nat := 13
def singerQ3Set : List Nat := [0, 1, 3, 9]
def singerQ4Mod : Nat := 21
def singerQ4Set : List Nat := [0, 1, 4, 14, 16]
def erdosN11SidonSet : List Nat := [0, 1, 4, 9, 11]

def c1aCompactWeights : List Nat :=
  [5, 6, 5, 5, 6, 6, 7, 6, 4, 1, 1, 3, 1, 2, 9, 3, 2, 0, 3, 1, 0, 1, 0, 13]
def c1aLeanUpperNum : Nat := 165
def c1aLeanUpperDen : Nat := 100
def oqp23Dim : Nat := 2

def unitDiamN36 : Nat := 36
def unitDiamBound36 : Nat := 1260
def liedahlA136184At36 : Nat := 1434
def conj18SampleN : Nat := 10
def conj18SampleK : Nat := 5
def conj18SampleDiam : Nat := 3
def heisRankD14 : Nat := 14
def heisMod2 : Nat := 2
def heisDiam29 : Nat := 28
def heisRankD7 : Nat := 7
def heisMod4 : Nat := 4
def heisDiam42 : Nat := 42
def rankTwoQ5 : Nat := 5
def rankTwoThresholdQ5 : Nat := 17

def ibnHaythamScaleDenom : Nat := 30

-- ===========================================================================
-- Pure-Init Arithmetic, AC Helpers & Int Utilities (Zero Axioms)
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

private theorem nat_add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k := by
  induction m with
  | zero => exact h
  | succ r ih => exact ih (Nat.succ.inj h)

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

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

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [nat_add_sub_cancel_left, Nat.add_comm]

private theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, nat_succ_add, Nat.add_assoc, nat_add_sub_cancel_left]
  exact Nat.zero_lt_succ k

private theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => change ys.length = 0 + ys.length; rw [Nat.zero_add]
  | cons _ xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

private theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => change (xs.map f).length + 1 = xs.length + 1; rw [ih]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_mul_right_comm (a b c : Nat) : (a * b) * c = (a * c) * b := by
  rw [nat_mul_assoc, Nat.mul_comm b c, ← nat_mul_assoc]

private theorem nat_mul_4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc, nat_mul_left_comm b c d, ← nat_mul_assoc]

-- Zero-axiom pure-Init Int ring algebra (via Nat pair canonicalization)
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

private theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

private theorem int_sub_self (x : Int) : x - x = 0 := by
  rw [int_sub_eq_add_neg, int_add_right_neg]

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [int_sub_add_cancel, int_zero_add] at h1
  exact h1

private theorem int_eq_sub_of_add_eq {a b c : Int} (h : a + b = c) : a = c - b := by
  rw [← h, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]

private theorem int_eq_add_of_sub_eq {a b c : Int} (h : a - b = c) : a = c + b := by
  rw [← h, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

private theorem nat_sub_add_cancel_add {a b c d : Nat}
    (h1 : a < b) (h2 : c < d) (heq : b - a = d - c) : b + c = d + a := by
  have h1' : (b - a) + a = b := nat_sub_add_cancel (Nat.le_of_lt h1)
  have h2' : (d - c) + c = d := nat_sub_add_cancel (Nat.le_of_lt h2)
  calc
    b + c = ((b - a) + a) + c := by rw [h1']
    _ = ((d - c) + a) + c := by rw [heq]
    _ = ((d - c) + c) + a := by rw [Nat.add_assoc, Nat.add_comm a c, ← Nat.add_assoc]
    _ = d + a := by rw [h2']

private theorem mem_append_elim {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons z zs ih =>
    cases h with
    | head _ => exact Or.inl (List.Mem.head zs)
    | tail _ htail =>
      cases ih htail with
      | inl h1 => exact Or.inl (List.Mem.tail z h1)
      | inr h2 => exact Or.inr h2

-- Pure-Init Int equality & Euclidean mod without `propext`/`Quot.sound`
def intBeq (a b : Int) : Bool :=
  match a with
  | Int.ofNat m =>
    match b with
    | Int.ofNat n => m == n
    | Int.negSucc _ => false
  | Int.negSucc m =>
    match b with
    | Int.ofNat _ => false
    | Int.negSucc n => m == n

def intModPos (x : Int) (m : Nat) : Nat :=
  match x with
  | Int.ofNat k => k % m
  | Int.negSucc k => (m - (k + 1) % m) % m

private def stepDiv (m : Nat) (qr : Nat × Nat) : Nat × Nat :=
  match Nat.decLt (qr.2 + 1) m with
  | isTrue _ => (qr.1, qr.2 + 1)
  | isFalse _ => (qr.1 + 1, 0)

def eucDivMod (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => stepDiv m (eucDivMod m n)

def eucDiv (m n : Nat) : Nat := (eucDivMod m n).1
def eucMod (m n : Nat) : Nat := (eucDivMod m n).2

def intModEuc (x : Int) (m : Nat) : Nat :=
  match x with
  | Int.ofNat k => eucMod m k
  | Int.negSucc k => eucMod m (m - eucMod m (k + 1))

def intDvdBool (m : Nat) (x : Int) : Bool :=
  intModEuc x m == 0

private theorem nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ k ih =>
    cases b with
    | zero => cases h
    | succ m =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_sub_le_sub_left {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  cases Nat.lt_or_ge c (a + k) with
  | inl hlt =>
    rw [nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)]
    exact Nat.zero_le _
  | inr hge =>
    rcases nat_exists_add_of_le hge with ⟨d, rfl⟩
    rw [nat_add_sub_cancel_left]
    have h2 : (a + k + d) - a = k + d := by rw [Nat.add_assoc]; exact nat_add_sub_cancel_left a (k + d)
    rw [h2]
    exact Nat.le_add_left d k

private theorem nat_add_left_cancel {m a b : Nat} (h : m + a = m + b) : a = b := by
  rw [Nat.add_comm m a, Nat.add_comm m b] at h
  exact nat_add_right_cancel h

private theorem eucMod_lt (m : Nat) (hm : 0 < m) (n : Nat) : eucMod m n < m := by
  induction n with
  | zero => exact hm
  | succ k _ =>
    change (stepDiv m (eucDivMod m k)).2 < m
    unfold stepDiv
    cases h : Nat.decLt ((eucDivMod m k).2 + 1) m with
    | isTrue hlt => exact hlt
    | isFalse _ => exact hm

private theorem stepDiv_eq (m : Nat) (qr : Nat × Nat) (hqr : qr.2 < m) :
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
    have hs := stepDiv_eq m (eucDivMod m k) hlt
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

private theorem eucMod_self (m : Nat) (hm : 0 < m) : eucMod m m = 0 :=
  eucMod_eq_of_decomp m hm m 1 0 hm (by rw [Nat.mul_one, Nat.add_zero])

private theorem eucMod_le (m : Nat) (hm : 0 < m) (n : Nat) : eucMod m n ≤ n := by
  have h := eucDivMod_eq m hm n
  have hle : eucMod m n ≤ m * eucDiv m n + eucMod m n := Nat.le_add_left _ _
  rw [← h] at hle
  exact hle

private theorem eucMod_add (m : Nat) (hm : 0 < m) (a b : Nat) :
    eucMod m (a + b) = eucMod m (eucMod m a + eucMod m b) := by
  have ha := eucDivMod_eq m hm a
  have hb := eucDivMod_eq m hm b
  have hs := eucDivMod_eq m hm (eucMod m a + eucMod m b)
  have hsum : a + b = m * (eucDiv m a + eucDiv m b + eucDiv m (eucMod m a + eucMod m b)) +
      eucMod m (eucMod m a + eucMod m b) := by
    calc a + b = (m * eucDiv m a + eucMod m a) + b := congrArg (· + b) ha
      _ = (m * eucDiv m a + eucMod m a) + (m * eucDiv m b + eucMod m b) := congrArg ((m * eucDiv m a + eucMod m a) + ·) hb
      _ = (m * eucDiv m a + m * eucDiv m b) + (eucMod m a + eucMod m b) := nat_add_4 _ _ _ _
      _ = (m * eucDiv m a + m * eucDiv m b) + (m * eucDiv m (eucMod m a + eucMod m b) + eucMod m (eucMod m a + eucMod m b)) := congrArg ((m * eucDiv m a + m * eucDiv m b) + ·) hs
      _ = ((m * eucDiv m a + m * eucDiv m b) + m * eucDiv m (eucMod m a + eucMod m b)) + eucMod m (eucMod m a + eucMod m b) := (Nat.add_assoc _ _ _).symm
      _ = m * (eucDiv m a + eucDiv m b + eucDiv m (eucMod m a + eucMod m b)) + eucMod m (eucMod m a + eucMod m b) := by
            rw [Nat.mul_add, Nat.mul_add]
  exact eucMod_eq_of_decomp m hm (a + b) _ _ (eucMod_lt m hm _) hsum

private theorem eucMod_add_left_mod (m : Nat) (hm : 0 < m) (a b : Nat) :
    eucMod m (eucMod m a + b) = eucMod m (a + b) := by
  have h1 := eucMod_add m hm (eucMod m a) b
  have h2 := eucMod_add m hm a b
  have hmm : eucMod m (eucMod m a) = eucMod m a := eucMod_of_lt m hm (eucMod_lt m hm a)
  rw [hmm] at h1
  rw [h1, h2]

private theorem eucMod_add_right (m : Nat) (hm : 0 < m) (a : Nat) :
    eucMod m (a + m) = eucMod m a := by
  have h1 := eucMod_add m hm a m
  rw [eucMod_self m hm, Nat.add_zero, eucMod_of_lt m hm (eucMod_lt m hm a)] at h1
  exact h1

private theorem intBeq_refl (a : Int) : intBeq a a = true := by
  cases a with
  | ofNat m => exact nat_beq_refl m
  | negSucc m => exact nat_beq_refl m

private theorem int_eq_of_intBeq_true {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (m == n) = true at h
      rw [Nat.eq_of_beq_eq_true h]
    | negSucc n =>
      change false = true at h
      exact Bool.noConfusion h
  | negSucc m =>
    cases b with
    | ofNat n =>
      change false = true at h
      exact Bool.noConfusion h
    | negSucc n =>
      change (m == n) = true at h
      rw [Nat.eq_of_beq_eq_true h]

-- ===========================================================================
-- Section 1: Sidon / B_2[1], Singer Difference Sets, C1a, & OQP #23 (7 Thms)
-- ===========================================================================

def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ StrictlyInc (y :: xs)

def NoDupList : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupList xs

def IsSidonList (A : List Nat) : Prop :=
  ∀ a b c d : Nat, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def posDiffs : List Nat → List Nat
  | [] => []
  | a :: xs => xs.map (fun b => b - a) ++ posDiffs xs

private theorem strictlyInc_tail {a : Nat} {xs : List Nat} (h : StrictlyInc (a :: xs)) :
    StrictlyInc xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem strictlyInc_skip {a y : Nat} {ys : List Nat}
    (h : StrictlyInc (a :: y :: ys)) : StrictlyInc (a :: ys) := by
  cases ys with
  | nil => trivial
  | cons _ _ =>
    exact ⟨Nat.lt_trans h.1 h.2.1, h.2.2⟩

private theorem strictlyInc_head_lt_mem {a : Nat} {xs : List Nat}
    (h : StrictlyInc (a :: xs)) : ∀ b : Nat, b ∈ xs → a < b := by
  induction xs generalizing a with
  | nil =>
    intro b hb
    cases hb
  | cons y ys ih =>
    intro b hb
    have hay : a < y := h.1
    have hy : StrictlyInc (y :: ys) := h.2
    cases hb with
    | head _ => exact hay
    | tail _ hmem => exact Nat.lt_trans hay (ih hy b hmem)

private theorem isSidonList_tail {a : Nat} {xs : List Nat} (h : IsSidonList (a :: xs)) :
    IsSidonList xs := by
  intro x y z w hx hy hz hw heq
  exact h x y z w (List.Mem.tail a hx) (List.Mem.tail a hy) (List.Mem.tail a hz) (List.Mem.tail a hw) heq

private theorem mem_map_sub_elim {a d : Nat} {xs : List Nat}
    (h : d ∈ xs.map (fun b => b - a)) : ∃ b : Nat, b ∈ xs ∧ b - a = d := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head _ => exact ⟨y, List.Mem.head ys, rfl⟩
    | tail _ htail =>
      rcases ih htail with ⟨b, hb, hbeq⟩
      exact ⟨b, List.Mem.tail y hb, hbeq⟩

private theorem mem_posDiffs_elim {A : List Nat} {d : Nat}
    (hinc : StrictlyInc A) (h : d ∈ posDiffs A) :
    ∃ a b : Nat, a ∈ A ∧ b ∈ A ∧ a < b ∧ b - a = d := by
  induction A with
  | nil => cases h
  | cons x xs ih =>
    cases mem_append_elim h with
    | inl hmap =>
      rcases mem_map_sub_elim hmap with ⟨b, hb, hbeq⟩
      exact ⟨x, b, List.Mem.head xs, List.Mem.tail x hb, strictlyInc_head_lt_mem hinc b hb, hbeq⟩
    | inr htail =>
      rcases ih (strictlyInc_tail hinc) htail with ⟨a, b, ha, hb, hlt, hbeq⟩
      exact ⟨a, b, List.Mem.tail x ha, List.Mem.tail x hb, hlt, hbeq⟩

private theorem map_sub_nodup {a : Nat} {xs : List Nat}
    (hinc : StrictlyInc (a :: xs)) : NoDupList (xs.map (fun b => b - a)) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    refine ⟨?_, ih (strictlyInc_skip hinc)⟩
    intro hmem
    rcases mem_map_sub_elim hmem with ⟨b, hb, hbeq⟩
    have hay : a < y := hinc.1
    have hyb : y < b := strictlyInc_head_lt_mem hinc.2 b hb
    have hab : a < b := Nat.lt_trans hay hyb
    have h1 : (b - a) + a = b := nat_sub_add_cancel (Nat.le_of_lt hab)
    have h2 : (y - a) + a = y := nat_sub_add_cancel (Nat.le_of_lt hay)
    have hby : b = y := by
      calc
        b = (b - a) + a := h1.symm
        _ = (y - a) + a := by rw [hbeq]
        _ = y := h2
    exact Nat.lt_irrefl y (by rw [hby] at hyb; exact hyb)

private theorem noDupList_append {L1 L2 : List Nat}
    (h1 : NoDupList L1) (h2 : NoDupList L2) (hd : ∀ x : Nat, x ∈ L1 → x ∉ L2) :
    NoDupList (L1 ++ L2) := by
  induction L1 with
  | nil => exact h2
  | cons z zs ih =>
    refine ⟨?_, ih h1.2 (fun w hw => hd w (List.Mem.tail z hw))⟩
    intro hmem
    cases mem_append_elim hmem with
    | inl hzs => exact h1.1 hzs
    | inr hl2 => exact hd z (List.Mem.head zs) hl2

private theorem posDiffs_nodup {A : List Nat}
    (hinc : StrictlyInc A) (hsid : IsSidonList A) : NoDupList (posDiffs A) := by
  induction A with
  | nil => trivial
  | cons a xs ih =>
    refine noDupList_append (map_sub_nodup hinc) (ih (strictlyInc_tail hinc) (isSidonList_tail hsid)) ?_
    intro d hd1 hd2
    rcases mem_map_sub_elim hd1 with ⟨b1, hb1, hb1eq⟩
    rcases mem_posDiffs_elim (strictlyInc_tail hinc) hd2 with ⟨a2, b2, ha2, hb2, ha2b2, hb2eq⟩
    have hab1 : a < b1 := strictlyInc_head_lt_mem hinc b1 hb1
    have haa2 : a < a2 := strictlyInc_head_lt_mem hinc a2 ha2
    have hsum : b1 + a2 = b2 + a :=
      nat_sub_add_cancel_add hab1 ha2b2 (by rw [hb1eq, hb2eq])
    have hcases := hsid b1 a2 b2 a (List.Mem.tail a hb1) (List.Mem.tail a ha2) (List.Mem.tail a hb2) (List.Mem.head xs) hsum
    cases hcases with
    | inl heq =>
      have ha2a : a2 = a := heq.2
      rw [ha2a] at haa2
      exact Nat.lt_irrefl a haa2
    | inr heq =>
      have hb1a : b1 = a := heq.1
      rw [hb1a] at hab1
      exact Nat.lt_irrefl a hab1

private theorem posDiffs_two_mul_length (A : List Nat) :
    2 * (posDiffs A).length = A.length * (A.length - 1) := by
  induction A with
  | nil => rfl
  | cons _ xs ih =>
    change 2 * (xs.map (fun b => b - _) ++ posDiffs xs).length = (xs.length + 1) * (xs.length + 1 - 1)
    rw [list_length_append, list_length_map, Nat.mul_add, ih]
    cases xs with
    | nil => rfl
    | cons _ ys =>
      change 2 * (ys.length + 1) + (ys.length + 1) * ys.length = (ys.length + 1 + 1) * (ys.length + 1)
      have hd1 : (ys.length + 1 + 1) * (ys.length + 1) =
          2 * (ys.length + 1) + (ys.length + 1) * ys.length := by
        calc
          (ys.length + 1 + 1) * (ys.length + 1)
            = ((ys.length + 1) * (ys.length + 1)) + 1 * (ys.length + 1) := nat_add_mul (ys.length + 1) 1 (ys.length + 1)
          _ = ((ys.length + 1) * ys.length + (ys.length + 1) * 1) + (ys.length + 1) := by
            rw [Nat.mul_add (ys.length + 1) ys.length 1, Nat.one_mul]
          _ = (ys.length + 1) * ys.length + ((ys.length + 1) + (ys.length + 1)) := by
            rw [Nat.mul_one, Nat.add_assoc]
          _ = 2 * (ys.length + 1) + (ys.length + 1) * ys.length := by
            rw [Nat.add_comm ((ys.length + 1) * ys.length), Nat.two_mul]
      exact hd1.symm

private def memB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memB x ys

private theorem mem_of_memB_true {x : Nat} {L : List Nat} (h : memB x L = true) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    change (if x == y then true else memB x ys) = true at h
    cases hxy : (x == y) with
    | true =>
      rw [Nat.eq_of_beq_eq_true hxy]
      exact List.Mem.head ys
    | false =>
      rw [hxy] at h
      exact List.Mem.tail y (ih h)

private theorem not_mem_of_memB_false {x : Nat} {L : List Nat} (h : memB x L = false) : x ∉ L := by
  induction L with
  | nil =>
    intro hm
    cases hm
  | cons y ys ih =>
    intro hm
    change (if x == y then true else memB x ys) = false at h
    cases hxy : (x == y) with
    | true =>
      rw [hxy] at h
      cases h
    | false =>
      rw [hxy] at h
      cases hm with
      | head _ =>
        have htr : (x == x) = true := nat_beq_refl x
        rw [htr] at hxy
        cases hxy
      | tail _ htl => exact ih h htl

private def eraseFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseFirst x ys

private theorem eraseFirst_length_of_mem {x : Nat} {L : List Nat} (h : x ∈ L) :
    (eraseFirst x L).length + 1 = L.length := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    change (if x == y then ys else y :: eraseFirst x ys).length + 1 = ys.length + 1
    cases hxy : (x == y) with
    | true =>
      change ys.length + 1 = ys.length + 1
      rfl
    | false =>
      cases h with
      | head _ =>
        have htr : (x == x) = true := nat_beq_refl x
        rw [htr] at hxy
        cases hxy
      | tail _ htl =>
        change (y :: eraseFirst x ys).length + 1 = ys.length + 1
        change (eraseFirst x ys).length + 1 + 1 = ys.length + 1
        rw [ih htl]

private theorem mem_of_mem_eraseFirst {x z : Nat} {L : List Nat}
    (hz : z ∈ eraseFirst x L) : z ∈ L := by
  induction L with
  | nil => cases hz
  | cons y ys ih =>
    change z ∈ (if x == y then ys else y :: eraseFirst x ys) at hz
    cases hxy : (x == y) with
    | true =>
      rw [hxy] at hz
      exact List.Mem.tail y hz
    | false =>
      rw [hxy] at hz
      cases hz with
      | head _ => exact List.Mem.head ys
      | tail _ htl => exact List.Mem.tail y (ih htl)

private theorem ne_of_mem_eraseFirst {x z : Nat} {L : List Nat}
    (hnd : NoDupList L) (hz : z ∈ eraseFirst x L) : z ≠ x := by
  induction L with
  | nil => cases hz
  | cons y ys ih =>
    change z ∈ (if x == y then ys else y :: eraseFirst x ys) at hz
    cases hxy : (x == y) with
    | true =>
      rw [hxy] at hz
      have heq : x = y := Nat.eq_of_beq_eq_true hxy
      intro hzx
      rw [hzx, heq] at hz
      exact hnd.1 hz
    | false =>
      rw [hxy] at hz
      cases hz with
      | head _ =>
        intro hzx
        rw [hzx] at hxy
        have htr : (x == x) = true := nat_beq_refl x
        rw [htr] at hxy
        cases hxy
      | tail _ htl => exact ih hnd.2 htl

private theorem noDupList_eraseFirst {x : Nat} {L : List Nat}
    (hnd : NoDupList L) : NoDupList (eraseFirst x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    change NoDupList (if x == y then ys else y :: eraseFirst x ys)
    cases hxy : (x == y) with
    | true => exact hnd.2
    | false =>
      refine ⟨?_, ih hnd.2⟩
      intro hm
      exact hnd.1 (mem_of_mem_eraseFirst hm)

private theorem nodup_icc_length_le :
    ∀ (N : Nat) (L : List Nat), NoDupList L → (∀ d : Nat, d ∈ L → 1 ≤ d ∧ d ≤ N) → L.length ≤ N := by
  intro N
  induction N with
  | zero =>
    intro L _ hbd
    cases L with
    | nil => exact Nat.le_refl 0
    | cons d _ =>
      have hd := hbd d (List.Mem.head _)
      exact False.elim (Nat.not_lt_of_le hd.2 hd.1)
  | succ k ih =>
    intro L hnd hbd
    cases hm : memB (k + 1) L with
    | false =>
      have hnot : (k + 1) ∉ L := not_mem_of_memB_false hm
      have hbd' : ∀ d : Nat, d ∈ L → 1 ≤ d ∧ d ≤ k := by
        intro d hd
        have h1 := hbd d hd
        refine ⟨h1.1, ?_⟩
        cases Nat.eq_or_lt_of_le h1.2 with
        | inl heq =>
          rw [heq] at hd
          exact False.elim (hnot hd)
        | inr hlt => exact Nat.lt_succ_iff.mp hlt
      exact Nat.le_trans (ih L hnd hbd') (Nat.le_succ k)
    | true =>
      have hmem : (k + 1) ∈ L := mem_of_memB_true hm
      let L' := eraseFirst (k + 1) L
      have hnd' : NoDupList L' := noDupList_eraseFirst hnd
      have hbd' : ∀ d : Nat, d ∈ L' → 1 ≤ d ∧ d ≤ k := by
        intro d hd
        have hdL : d ∈ L := mem_of_mem_eraseFirst hd
        have hne : d ≠ k + 1 := ne_of_mem_eraseFirst hnd hd
        have h1 := hbd d hdL
        refine ⟨h1.1, ?_⟩
        cases Nat.eq_or_lt_of_le h1.2 with
        | inl heq => exact False.elim (hne heq)
        | inr hlt => exact Nat.lt_succ_iff.mp hlt
      have hlen : L'.length + 1 = L.length := eraseFirst_length_of_mem hmem
      have hle : L'.length ≤ k := ih L' hnd' hbd'
      rw [← hlen]
      exact Nat.succ_le_succ hle

theorem sidon_difference_counting_bound_universal (A : List Nat) (N : Nat)
    (hinc : StrictlyInc A) (hsid : IsSidonList A) (hbd : ∀ x : Nat, x ∈ A → x ≤ N) :
    A.length * (A.length - 1) ≤ 2 * N := by
  have hnd : NoDupList (posDiffs A) := posDiffs_nodup hinc hsid
  have hpbd : ∀ d : Nat, d ∈ posDiffs A → 1 ≤ d ∧ d ≤ N := by
    intro d hd
    rcases mem_posDiffs_elim hinc hd with ⟨a, b, _, hb, hab, rfl⟩
    have hbN : b ≤ N := hbd b hb
    have hpos : 0 < b - a := nat_sub_pos_of_lt hab
    have hle : b - a ≤ N := Nat.le_trans (Nat.sub_le b a) hbN
    exact ⟨hpos, hle⟩
  have hlen : (posDiffs A).length ≤ N := nodup_icc_length_le N (posDiffs A) hnd hpbd
  have h2 := posDiffs_two_mul_length A
  rw [← h2]
  exact Nat.mul_le_mul_left 2 hlen

def allLT (m : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < m) && allLT m xs

def listNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(memB x xs) && listNodupB xs

def allNonzeroDiffsMod (m : Nat) (D : List Nat) : List Nat :=
  D.foldr (fun a acc =>
    D.foldr (fun b acc2 =>
      if a == b then acc2 else ((a + m - b % m) % m) :: acc2) acc) []

def countOccurrences (r : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == r then 1 else 0) + countOccurrences r xs

def allNonzeroHitOnce (m : Nat) (diffs : List Nat) : Bool :=
  (List.range m).all (fun r => if r == 0 then countOccurrences 0 diffs == 0 else countOccurrences r diffs == 1)

def isExactSingerDiffSet (m : Nat) (D : List Nat) : Bool :=
  (0 < m) &&
  (D.length * (D.length - 1) + 1 == m) &&
  allLT m D &&
  listNodupB D &&
  allNonzeroHitOnce m (allNonzeroDiffsMod m D)

def isSidonListB (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => A.all (fun c => A.all (fun d =>
    if a + b == c + d then (a == c && b == d) || (a == d && b == c) else true))))

theorem singer_q2_mod7_exact_sidon :
    isExactSingerDiffSet singerQ2Mod singerQ2Set = true := by
  decide

theorem singer_q3_mod13_exact_sidon :
    isExactSingerDiffSet singerQ3Mod singerQ3Set = true := by
  decide

theorem singer_q4_mod21_exact_sidon :
    isExactSingerDiffSet singerQ4Mod singerQ4Set = true := by
  decide

theorem non_sidon_collision_and_erdos_turan_sharpness :
    isSidonListB [0, 1, 2, 4] = false ∧
    (0 + 2 = 1 + 1) ∧
    isExactSingerDiffSet 13 [0, 1, 3, 7] = false ∧
    ((7 + 7) % 13 = (1 + 0) % 13) ∧
    isSidonListB erdosN11SidonSet = true ∧
    (erdosN11SidonSet.length * (erdosN11SidonSet.length - 1) ≤ 2 * 11) ∧
    (6 * 5 > 2 * 11) := by
  decide

-- C1a Step-Function Autoconvolution (OptimizationConstants/1a.lean)
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

def polyAdd (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => ys
  | x :: xs' =>
    match ys with
    | [] => x :: xs'
    | y :: ys' => (x + y) :: polyAdd xs' ys'

def polyMul (xs ys : List Nat) : List Nat :=
  match xs with
  | [] => []
  | a :: as => polyAdd (ys.map (a * ·)) (0 :: polyMul as ys)

private theorem listSum_polyAdd (xs ys : List Nat) :
    listSum (polyAdd xs ys) = listSum xs + listSum ys := by
  induction xs generalizing ys with
  | nil =>
    change listSum ys = 0 + listSum ys
    rw [Nat.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change listSum (x :: xs) = listSum (x :: xs) + 0
      rw [Nat.add_zero]
    | cons y ys =>
      change (x + y) + listSum (polyAdd xs ys) = (x + listSum xs) + (y + listSum ys)
      rw [ih ys, nat_add_4]

private theorem listSum_map_mul (a : Nat) (bs : List Nat) :
    listSum (bs.map (a * ·)) = a * listSum bs := by
  induction bs with
  | nil =>
    change 0 = a * 0
    rw [Nat.mul_zero]
  | cons b bs ih =>
    change a * b + listSum (bs.map (a * ·)) = a * (b + listSum bs)
    rw [ih, Nat.mul_add]

theorem c1a_autoconv_sum_and_step_bound :
    (∀ as bs : List Nat, listSum (polyMul as bs) = listSum as * listSum bs) ∧
    (2 * c1aCompactWeights.length * listMax (polyMul c1aCompactWeights c1aCompactWeights) * c1aLeanUpperDen ≤
      c1aLeanUpperNum * (listSum c1aCompactWeights) * (listSum c1aCompactWeights)) := by
  constructor
  · intro as bs
    induction as with
    | nil =>
      change 0 = 0 * listSum bs
      rw [Nat.zero_mul]
    | cons a as ih =>
      change listSum (polyAdd (bs.map (a * ·)) (0 :: polyMul as bs)) = (a + listSum as) * listSum bs
      rw [listSum_polyAdd, listSum_map_mul]
      change a * listSum bs + (0 + listSum (polyMul as bs)) = (a + listSum as) * listSum bs
      rw [Nat.zero_add, ih, nat_add_mul]
  · decide

-- OQP #23: d=2 SIC-POVM Bloch Tetrahedron Gramian & Welch Bound Equality
def blochTet : List (Int × Int × Int) :=
  [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

def dot3 (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def oqpOverlapNum (u v : Int × Int × Int) : Int :=
  3 + dot3 u v

def oqpFrameSumCleared (pts : List (Int × Int × Int)) : Int :=
  pts.foldl (fun acc u => acc + pts.foldl (fun acc2 v => acc2 + oqpOverlapNum u v) 0) 0

def oqpFrameSqSumCleared (pts : List (Int × Int × Int)) : Int :=
  pts.foldl (fun acc u => acc + pts.foldl (fun acc2 v =>
    let ov := oqpOverlapNum u v
    acc2 + ov * ov) 0) 0

def getVec3At : List (Int × Int × Int) → Nat → Int × Int × Int
  | [], _ => (0, 0, 0)
  | v :: _, 0 => v
  | _ :: vs, k + 1 => getVec3At vs k

def oqpAllPairsGramianExact (pts : List (Int × Int × Int)) (diagVal offVal : Int) : Bool :=
  let n := pts.length
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      let ov := oqpOverlapNum (getVec3At pts i) (getVec3At pts j)
      if i == j then intBeq ov diagVal else intBeq ov offVal))

def oqpOffDiagCount (pts : List (Int × Int × Int)) (offVal : Int) : Nat :=
  let n := pts.length
  (List.range n).foldl (fun acc i =>
    acc + (List.range n).foldl (fun acc2 j =>
      if !(i == j) && intBeq (oqpOverlapNum (getVec3At pts i) (getVec3At pts j)) offVal
      then acc2 + 1 else acc2) 0) 0

theorem oqp23_welch_etf_d2_sic_gramian_exact :
    (blochTet.length = oqp23Dim * oqp23Dim) ∧
    (blochTet.all (fun u => intBeq (dot3 u u) 3)) = true ∧
    (oqpAllPairsGramianExact blochTet 6 2 = true) ∧
    (oqpOffDiagCount blochTet 2 = (oqp23Dim * oqp23Dim) * (oqp23Dim * oqp23Dim - 1)) ∧
    (2 * Int.ofNat (oqp23Dim * (blochTet.length - 1)) = 6 * Int.ofNat (blochTet.length - oqp23Dim)) ∧
    (oqpFrameSumCleared blochTet = 6 * Int.ofNat ((oqp23Dim * oqp23Dim) * (oqp23Dim * oqp23Dim) / oqp23Dim)) ∧
    (oqpFrameSqSumCleared blochTet = 192) := by
  decide

-- ===========================================================================
-- Section 2: LuminaBench +4 (2026-11-28) Constructive Cores (8 Thms)
-- ===========================================================================

-- 2.1 unit-diameter-v2 (arXiv:2509.19162v2 Conj 9)
def sumFirst : Nat → Nat
  | 0 => 0
  | n + 1 => sumFirst n + (n + 1)

private theorem two_mul_sumFirst (m : Nat) : 2 * sumFirst m = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumFirst k + (k + 1)) = (k + 2) * (k + 1)
    rw [Nat.mul_add, ih]
    calc
      (k + 1) * k + 2 * (k + 1)
        = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_comm 2 (k + 1)]
      _ = (k + 1) * (k + 2) := (Nat.mul_add (k + 1) k 2).symm
      _ = (k + 2) * (k + 1) := Nat.mul_comm (k + 1) (k + 2)

def xorRow (r1 r2 : List Bool) : List Bool :=
  List.zipWith (fun a b => a != b) r1 r2

def rowStepB (idx : Nat) : List (List Bool) → List (List Bool)
  | [] => []
  | [r] => [r]
  | r0 :: r1 :: rest =>
    if idx == 0 then xorRow r0 r1 :: r1 :: rest
    else r0 :: rowStepB (idx - 1) (r1 :: rest)

def applyRowSteps (steps : List Nat) (M : List (List Bool)) : List (List Bool) :=
  steps.foldl (fun cur i => rowStepB i cur) M

def u3Dense : List (List Bool) :=
  [[true, true, true], [false, true, true], [false, false, true]]

def u3Ident : List (List Bool) :=
  [[true, false, false], [false, true, false], [false, false, true]]

def getBoolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, c + 1 => getBoolAt bs c

def getRowAt : List (List Bool) → Nat → List Bool
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => getRowAt rs i

def matEntry (M : List (List Bool)) (r c : Nat) : Bool :=
  getBoolAt (getRowAt M r) c

def identRowAux (r c : Nat) : Nat → List Bool
  | 0 => []
  | len + 1 => (r == c) :: identRowAux r (c + 1) len

def identMatAux (n r : Nat) : Nat → List (List Bool)
  | 0 => []
  | len + 1 => identRowAux r 0 n :: identMatAux n (r + 1) len

def identMat (n : Nat) : List (List Bool) :=
  identMatAux n 0 n

def IsRectMat (n : Nat) (M : List (List Bool)) : Prop :=
  M.length = n ∧ ∀ r : Nat, r < n → (getRowAt M r).length = n

def IsUnitUpperTri (n : Nat) (M : List (List Bool)) : Prop :=
  IsRectMat n M ∧
  ∀ r c : Nat, r < n → c < n →
    (c < r → matEntry M r c = false) ∧
    (c = r → matEntry M r c = true)

def IsReducedFrom (n k : Nat) (M : List (List Bool)) : Prop :=
  IsUnitUpperTri n M ∧
  ∀ r c : Nat, r < n → c < n → k < c → r < c → matEntry M r c = false

def elimPrepPass (j : Nat) : Nat → List (List Bool) → List (List Bool) × List Nat
  | 0, M => (M, [])
  | m + 1, M =>
    let cond := matEntry M m j
    let M' := if cond then M else rowStepB m M
    let step := if cond then [] else [m]
    let (M'', rest) := elimPrepPass j m M'
    (M'', step ++ rest)

def elimClearPass (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: elimClearPass (start + 1) len

def elimColPass (j : Nat) (M : List (List Bool)) : List (List Bool) × List Nat :=
  let (M1, s1) := elimPrepPass j j M
  let s2 := elimClearPass 0 j
  (applyRowSteps s2 M1, s1 ++ s2)

def elimPassesFrom : Nat → List (List Bool) → List (List Bool) × List Nat
  | 0, M => (M, [])
  | k + 1, M =>
    let (M1, s1) := elimColPass (k + 1) M
    let (M2, s2) := elimPassesFrom k M1
    (M2, s1 ++ s2)

def unitUpperElimSteps (M : List (List Bool)) : List Nat :=
  (elimPassesFrom (M.length - 1) M).2

private theorem applyRowSteps_append (s1 s2 : List Nat) (M : List (List Bool)) :
    applyRowSteps (s1 ++ s2) M = applyRowSteps s2 (applyRowSteps s1 M) := by
  induction s1 generalizing M with
  | nil => rfl
  | cons x xs ih =>
    change applyRowSteps (xs ++ s2) (rowStepB x M) = applyRowSteps s2 (applyRowSteps xs (rowStepB x M))
    exact ih (rowStepB x M)

private theorem list_ext_bool {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hidx : ∀ i : Nat, i < xs.length → getBoolAt xs i = getBoolAt ys i) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have h0 : x = y := hidx 0 (Nat.zero_lt_succ xs.length)
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have hrest : xs = ys := ih hlen' (fun i hi => hidx (i + 1) (Nat.succ_lt_succ hi))
      rw [h0, hrest]

private theorem list_ext_rows {A B : List (List Bool)} (hlen : A.length = B.length)
    (hidx : ∀ i : Nat, i < A.length → getRowAt A i = getRowAt B i) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons r A ih =>
    cases B with
    | nil => cases hlen
    | cons s B =>
      have h0 : r = s := hidx 0 (Nat.zero_lt_succ A.length)
      have hlen' : A.length = B.length := Nat.succ.inj hlen
      have hrest : A = B := ih hlen' (fun i hi => hidx (i + 1) (Nat.succ_lt_succ hi))
      rw [h0, hrest]

private theorem identRowAux_length (r c len : Nat) : (identRowAux r c len).length = len := by
  induction len generalizing c with
  | zero => rfl
  | succ k ih =>
    change (identRowAux r (c + 1) k).length + 1 = k + 1
    rw [ih]

private theorem getBoolAt_identRowAux (r c len j : Nat) (hj : j < len) :
    getBoolAt (identRowAux r c len) j = (r == c + j) := by
  induction len generalizing c j with
  | zero => cases hj
  | succ k ih =>
    cases j with
    | zero =>
      change (r == c) = (r == c + 0)
      rw [Nat.add_zero]
    | succ j' =>
      change getBoolAt (identRowAux r (c + 1) k) j' = (r == c + (j' + 1))
      rw [ih (c + 1) j' (Nat.lt_of_succ_lt_succ hj), Nat.add_assoc, Nat.add_comm 1 j']

private theorem identMatAux_length (n r len : Nat) : (identMatAux n r len).length = len := by
  induction len generalizing r with
  | zero => rfl
  | succ k ih =>
    change (identMatAux n (r + 1) k).length + 1 = k + 1
    rw [ih]

private theorem getRowAt_identMatAux (n r len i : Nat) (hi : i < len) :
    getRowAt (identMatAux n r len) i = identRowAux (r + i) 0 n := by
  induction len generalizing r i with
  | zero => cases hi
  | succ k ih =>
    cases i with
    | zero =>
      change identRowAux r 0 n = identRowAux (r + 0) 0 n
      rw [Nat.add_zero]
    | succ i' =>
      change getRowAt (identMatAux n (r + 1) k) i' = identRowAux (r + (i' + 1)) 0 n
      rw [ih (r + 1) i' (Nat.lt_of_succ_lt_succ hi), Nat.add_assoc, Nat.add_comm 1 i']

private theorem xorRow_length (r1 r2 : List Bool) (h : r1.length = r2.length) :
    (xorRow r1 r2).length = r1.length := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    cases r2 with
    | nil => cases h
    | cons b bs =>
      change (xorRow as bs).length + 1 = as.length + 1
      rw [ih bs (Nat.succ.inj h)]

private theorem getBoolAt_xorRow (r1 r2 : List Bool) (c : Nat)
    (h : r1.length = r2.length) (hc : c < r1.length) :
    getBoolAt (xorRow r1 r2) c = (getBoolAt r1 c != getBoolAt r2 c) := by
  induction r1 generalizing r2 c with
  | nil => cases hc
  | cons a as ih =>
    cases r2 with
    | nil => cases h
    | cons b bs =>
      cases c with
      | zero => rfl
      | succ c' =>
        change getBoolAt (xorRow as bs) c' = (getBoolAt as c' != getBoolAt bs c')
        exact ih bs c' (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hc)

private theorem rowStepB_length (idx : Nat) (M : List (List Bool)) :
    (rowStepB idx M).length = M.length := by
  induction M generalizing idx with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs =>
      cases idx with
      | zero => rfl
      | succ idx' =>
        change (r0 :: rowStepB idx' (r1 :: rs)).length = (r0 :: r1 :: rs).length
        change (rowStepB idx' (r1 :: rs)).length + 1 = (r1 :: rs).length + 1
        rw [ih idx']

private theorem if_bool_true {α : Type} (a b : α) : (if true then a else b) = a := rfl
private theorem if_bool_false {α : Type} (a b : α) : (if false then a else b) = b := rfl

private theorem nat_ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro heq
  rw [heq, nat_beq_refl] at h
  cases h

private theorem rowStepB_of_ge (idx : Nat) (M : List (List Bool)) (h : M.length ≤ idx + 1) :
    rowStepB idx M = M := by
  induction M generalizing idx with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs =>
      cases idx with
      | zero =>
        change (r0 :: r1 :: rs).length ≤ 1 at h
        change rs.length + 2 ≤ 1 at h
        exact False.elim (Nat.not_lt_of_le h (Nat.succ_lt_succ (Nat.zero_lt_succ rs.length)))
      | succ idx' =>
        change r0 :: rowStepB idx' (r1 :: rs) = r0 :: r1 :: rs
        rw [ih idx' (Nat.le_of_succ_le_succ h)]

private theorem getRowAt_rowStepB_of_ne (idx r : Nat) (M : List (List Bool)) (hne : r ≠ idx) :
    getRowAt (rowStepB idx M) r = getRowAt M r := by
  induction M generalizing idx r with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs =>
      cases idx with
      | zero =>
        cases r with
        | zero => exact False.elim (hne rfl)
        | succ r' => rfl
      | succ idx' =>
        cases r with
        | zero => rfl
        | succ r' =>
          change getRowAt (rowStepB idx' (r1 :: rs)) r' = getRowAt (r1 :: rs) r'
          exact ih idx' r' (fun h => hne (congrArg Nat.succ h))

private theorem getRowAt_rowStepB_eq (idx : Nat) (M : List (List Bool))
    (hidx : idx + 1 < M.length) :
    getRowAt (rowStepB idx M) idx = xorRow (getRowAt M idx) (getRowAt M (idx + 1)) := by
  induction M generalizing idx with
  | nil => cases hidx
  | cons r0 rest ih =>
    cases rest with
    | nil =>
      change idx + 1 < 1 at hidx
      exact False.elim (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le idx)) hidx)
    | cons r1 rs =>
      cases idx with
      | zero => rfl
      | succ idx' =>
        change getRowAt (rowStepB idx' (r1 :: rs)) idx' =
          xorRow (getRowAt (r1 :: rs) idx') (getRowAt (r1 :: rs) (idx' + 1))
        exact ih idx' (Nat.lt_of_succ_lt_succ hidx)

private theorem getRowAt_rowStepB_length (n idx r : Nat) (M : List (List Bool))
    (hrect : IsRectMat n M) (hr : r < M.length) :
    (getRowAt (rowStepB idx M) r).length = n := by
  cases hri : (r == idx) with
  | false =>
    rw [getRowAt_rowStepB_of_ne idx r M (nat_ne_of_beq_false hri)]
    exact hrect.2 r (by rw [← hrect.1]; exact hr)
  | true =>
    have hreq : r = idx := Nat.eq_of_beq_eq_true hri
    rw [hreq]
    cases Nat.lt_or_ge (idx + 1) M.length with
    | inl hlt =>
      rw [getRowAt_rowStepB_eq idx M hlt]
      have h0 : (getRowAt M idx).length = n := hrect.2 idx (by rw [← hrect.1, ← hreq]; exact hr)
      have h1 : (getRowAt M (idx + 1)).length = n := hrect.2 (idx + 1) (by rw [← hrect.1]; exact hlt)
      rw [xorRow_length _ _ (by rw [h0, h1]), h0]
    | inr hge =>
      rw [rowStepB_of_ge idx M hge]
      exact hrect.2 idx (by rw [← hrect.1, ← hreq]; exact hr)

private theorem matEntry_rowStepB_ne (idx r c : Nat) (M : List (List Bool)) (hne : r ≠ idx) :
    matEntry (rowStepB idx M) r c = matEntry M r c := by
  change getBoolAt (getRowAt (rowStepB idx M) r) c = getBoolAt (getRowAt M r) c
  rw [getRowAt_rowStepB_of_ne idx r M hne]

private theorem matEntry_rowStepB_eq {n idx c : Nat} {M : List (List Bool)}
    (hrect : IsRectMat n M) (hidx : idx + 1 < n) (hc : c < n) :
    matEntry (rowStepB idx M) idx c = (matEntry M idx c != matEntry M (idx + 1) c) := by
  have hM : M.length = n := hrect.1
  have hidxM : idx + 1 < M.length := by rw [hM]; exact hidx
  have h0 : (getRowAt M idx).length = n := hrect.2 idx (Nat.lt_trans (Nat.lt_succ_self idx) hidx)
  have h1 : (getRowAt M (idx + 1)).length = n := hrect.2 (idx + 1) hidx
  change getBoolAt (getRowAt (rowStepB idx M) idx) c =
    (getBoolAt (getRowAt M idx) c != getBoolAt (getRowAt M (idx + 1)) c)
  rw [getRowAt_rowStepB_eq idx M hidxM]
  exact getBoolAt_xorRow (getRowAt M idx) (getRowAt M (idx + 1)) c (by rw [h0, h1]) (by rw [h0]; exact hc)

private theorem isReducedFrom_rowStepB {n k idx : Nat} {M : List (List Bool)}
    (hred : IsReducedFrom n k M) (hk : k < n) (hidx : idx < k) :
    IsReducedFrom n k (rowStepB idx M) := by
  have hunit := hred.1
  have hrect := hunit.1
  have hidx1 : idx + 1 < n := Nat.lt_of_le_of_lt hidx hk
  have hrect' : IsRectMat n (rowStepB idx M) := by
    refine ⟨?_, ?_⟩
    · rw [rowStepB_length, hrect.1]
    · intro r hr
      exact getRowAt_rowStepB_length n idx r M hrect (by rw [hrect.1]; exact hr)
  refine ⟨⟨hrect', ?_⟩, ?_⟩
  · intro r c hr hc
    cases hri : (r == idx) with
    | true =>
      have hreq : r = idx := Nat.eq_of_beq_eq_true hri
      rw [hreq]
      have hidx_lt : idx < n := Nat.lt_trans (Nat.lt_succ_self idx) hidx1
      refine ⟨?_, ?_⟩
      · intro hcr
        rw [matEntry_rowStepB_eq hrect hidx1 hc]
        have hm1 : matEntry M idx c = false := (hunit.2 idx c hidx_lt hc).1 hcr
        have hm2 : matEntry M (idx + 1) c = false :=
          (hunit.2 (idx + 1) c hidx1 hc).1 (Nat.lt_trans hcr (Nat.lt_succ_self idx))
        rw [hm1, hm2]; rfl
      · intro hcr
        rw [matEntry_rowStepB_eq hrect hidx1 hc]
        have hm1 : matEntry M idx c = true := (hunit.2 idx c hidx_lt hc).2 hcr
        have hlt : c < idx + 1 := by rw [hcr]; exact Nat.lt_succ_self idx
        have hm2 : matEntry M (idx + 1) c = false := (hunit.2 (idx + 1) c hidx1 hc).1 hlt
        rw [hm1, hm2]; rfl
    | false =>
      have hne := nat_ne_of_beq_false hri
      rw [matEntry_rowStepB_ne idx r c M hne]
      exact hunit.2 r c hr hc
  · intro r c hr hc hkc hrc
    cases hri : (r == idx) with
    | true =>
      have hreq : r = idx := Nat.eq_of_beq_eq_true hri
      rw [hreq, matEntry_rowStepB_eq hrect hidx1 hc]
      have hidx_lt : idx < n := Nat.lt_trans (Nat.lt_succ_self idx) hidx1
      have hidx_c : idx < c := by rw [← hreq]; exact hrc
      have hm1 : matEntry M idx c = false := hred.2 idx c hidx_lt hc hkc hidx_c
      have hlt2 : idx + 1 < c := Nat.lt_of_le_of_lt hidx hkc
      have hm2 : matEntry M (idx + 1) c = false := hred.2 (idx + 1) c hidx1 hc hkc hlt2
      rw [hm1, hm2]; rfl
    | false =>
      have hne := nat_ne_of_beq_false hri
      rw [matEntry_rowStepB_ne idx r c M hne]
      exact hred.2 r c hr hc hkc hrc

private theorem elimPrepPass_spec (n j m : Nat) (M : List (List Bool))
    (hj : j < n) (hm : m ≤ j) (hred : IsReducedFrom n j M)
    (htop : ∀ r : Nat, m ≤ r → r ≤ j → matEntry M r j = true) :
    (elimPrepPass j m M).1 = applyRowSteps (elimPrepPass j m M).2 M ∧
    (elimPrepPass j m M).2.length ≤ m ∧
    IsReducedFrom n j (elimPrepPass j m M).1 ∧
    (∀ r : Nat, r ≤ j → matEntry (elimPrepPass j m M).1 r j = true) := by
  induction m generalizing M with
  | zero =>
    refine ⟨rfl, Nat.le_refl 0, hred, ?_⟩
    intro r hr
    exact htop r (Nat.zero_le r) hr
  | succ m' ih =>
    have hm' : m' ≤ j := Nat.le_trans (Nat.le_succ m') hm
    have hm'_lt_j : m' < j := hm
    cases hcond : matEntry M m' j with
    | true =>
      have htop' : ∀ r : Nat, m' ≤ r → r ≤ j → matEntry M r j = true := by
        intro r hmr hrj
        cases Nat.eq_or_lt_of_le hmr with
        | inl heq => rw [← heq]; exact hcond
        | inr hlt => exact htop r hlt hrj
      have his := ih M hm' hred htop'
      change (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 =
          applyRowSteps ((if matEntry M m' j then [] else [m']) ++
            (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).2) M ∧
        ((if matEntry M m' j then [] else [m']) ++
          (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).2).length ≤ m' + 1 ∧
        IsReducedFrom n j (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 ∧
        (∀ r : Nat, r ≤ j → matEntry (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 r j = true)
      rw [hcond, if_bool_true, if_bool_true]
      exact ⟨his.1, Nat.le_trans his.2.1 (Nat.le_succ m'), his.2.2.1, his.2.2.2⟩
    | false =>
      have hred' : IsReducedFrom n j (rowStepB m' M) := isReducedFrom_rowStepB hred hj hm'_lt_j
      have hm1_true : matEntry M (m' + 1) j = true := htop (m' + 1) (Nat.le_refl (m' + 1)) hm
      have htop' : ∀ r : Nat, m' ≤ r → r ≤ j → matEntry (rowStepB m' M) r j = true := by
        intro r hmr hrj
        cases Nat.eq_or_lt_of_le hmr with
        | inl heq =>
          rw [← heq, matEntry_rowStepB_eq hred.1.1 (Nat.lt_of_le_of_lt hm hj) hj]
          rw [hcond, hm1_true]; rfl
        | inr hlt =>
          have hne : r ≠ m' := fun h => Nat.lt_irrefl r (by rw [← h] at hlt; exact hlt)
          rw [matEntry_rowStepB_ne m' r j M hne]
          exact htop r hlt hrj
      have his := ih (rowStepB m' M) hm' hred' htop'
      change (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 =
          applyRowSteps ((if matEntry M m' j then [] else [m']) ++
            (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).2) M ∧
        ((if matEntry M m' j then [] else [m']) ++
          (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).2).length ≤ m' + 1 ∧
        IsReducedFrom n j (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 ∧
        (∀ r : Nat, r ≤ j → matEntry (elimPrepPass j m' (if matEntry M m' j then M else rowStepB m' M)).1 r j = true)
      rw [hcond, if_bool_false, if_bool_false]
      refine ⟨?_, ?_, his.2.2.1, his.2.2.2⟩
      · exact his.1
      · rw [list_length_append]
        change 1 + (elimPrepPass j m' (rowStepB m' M)).2.length ≤ m' + 1
        rw [Nat.add_comm]
        exact Nat.succ_le_succ his.2.1

private theorem elimClearPass_length (s len : Nat) : (elimClearPass s len).length = len := by
  induction len generalizing s with
  | zero => rfl
  | succ k ih =>
    change (elimClearPass (s + 1) k).length + 1 = k + 1
    rw [ih (s + 1)]

private theorem mem_elimClearPass_ge (s len idx : Nat) (h : idx ∈ elimClearPass s len) : s ≤ idx := by
  induction len generalizing s with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head _ => exact Nat.le_refl _
    | tail _ htl => exact Nat.le_trans (Nat.le_succ s) (ih (s + 1) htl)

private theorem applyRowSteps_preserves_lt_row (steps : List Nat) (M : List (List Bool))
    (bound r c : Nat) (hge : ∀ idx : Nat, idx ∈ steps → bound ≤ idx) (hr : r < bound) :
    matEntry (applyRowSteps steps M) r c = matEntry M r c := by
  induction steps generalizing M with
  | nil => rfl
  | cons s ss ih =>
    have hs : bound ≤ s := hge s (List.Mem.head ss)
    have hne : r ≠ s := fun h => Nat.not_lt_of_le hs (by rw [← h]; exact hr)
    have hrest : ∀ idx : Nat, idx ∈ ss → bound ≤ idx := fun idx hi => hge idx (List.Mem.tail s hi)
    change matEntry (applyRowSteps ss (rowStepB s M)) r c = matEntry M r c
    rw [ih (rowStepB s M) hrest, matEntry_rowStepB_ne s r c M hne]

private theorem elimClearPass_spec (n j s len : Nat) (M : List (List Bool))
    (hj : j < n) (hlen : s + len ≤ j) (hred : IsReducedFrom n j M)
    (hall : ∀ r : Nat, s ≤ r → r ≤ j → matEntry M r j = true) :
    IsReducedFrom n j (applyRowSteps (elimClearPass s len) M) ∧
    (∀ r : Nat, s ≤ r → r < s + len → matEntry (applyRowSteps (elimClearPass s len) M) r j = false) := by
  induction len generalizing s M with
  | zero =>
    refine ⟨hred, ?_⟩
    intro r hsr hrs
    exact False.elim (Nat.not_lt_of_le hsr hrs)
  | succ len' ih =>
    have hs_lt_j2 : s < j := by
      have h1 : s + 1 ≤ s + (len' + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le len')) s
      exact Nat.le_trans h1 hlen
    have hred1 : IsReducedFrom n j (rowStepB s M) := isReducedFrom_rowStepB hred hj hs_lt_j2
    have hms : matEntry M s j = true := hall s (Nat.le_refl s) (Nat.le_of_lt hs_lt_j2)
    have hms1 : matEntry M (s + 1) j = true := hall (s + 1) (Nat.le_succ s) hs_lt_j2
    have hm1s : matEntry (rowStepB s M) s j = false := by
      rw [matEntry_rowStepB_eq hred.1.1 (Nat.lt_of_le_of_lt hs_lt_j2 hj) hj, hms, hms1]; rfl
    have hall1 : ∀ r : Nat, s + 1 ≤ r → r ≤ j → matEntry (rowStepB s M) r j = true := by
      intro r hr1 hrj
      have hne : r ≠ s := fun h => Nat.lt_irrefl s (by rw [h] at hr1; exact hr1)
      rw [matEntry_rowStepB_ne s r j M hne]
      exact hall r (Nat.le_trans (Nat.le_succ s) hr1) hrj
    have hlen' : (s + 1) + len' ≤ j := by
      rw [Nat.add_assoc, Nat.add_comm 1 len', ← Nat.add_assoc]
      exact hlen
    have his := ih (s + 1) (rowStepB s M) hlen' hred1 hall1
    change IsReducedFrom n j (applyRowSteps (elimClearPass (s + 1) len') (rowStepB s M)) ∧
      (∀ r : Nat, s ≤ r → r < s + (len' + 1) →
        matEntry (applyRowSteps (elimClearPass (s + 1) len') (rowStepB s M)) r j = false)
    refine ⟨his.1, ?_⟩
    intro r hsr hrs
    cases Nat.eq_or_lt_of_le hsr with
    | inl heq =>
      rw [← heq]
      rw [applyRowSteps_preserves_lt_row (elimClearPass (s + 1) len') (rowStepB s M) (s + 1) s j
        (fun idx hi => mem_elimClearPass_ge (s + 1) len' idx hi) (Nat.lt_succ_self s)]
      exact hm1s
    | inr hlt =>
      have hrs' : r < (s + 1) + len' := by
        rw [Nat.add_assoc, Nat.add_comm 1 len', ← Nat.add_assoc]
        exact hrs
      exact his.2 r hlt hrs'

private theorem elimPassesFrom_spec (n k : Nat) (M : List (List Bool))
    (hk : k < n) (hred : IsReducedFrom n k M) :
    (elimPassesFrom k M).1 = applyRowSteps (elimPassesFrom k M).2 M ∧
    (elimPassesFrom k M).2.length ≤ 2 * sumFirst k ∧
    IsReducedFrom n 0 (elimPassesFrom k M).1 := by
  induction k generalizing M with
  | zero =>
    refine ⟨rfl, Nat.le_refl 0, hred⟩
  | succ k' ih =>
    have hk' : k' < n := Nat.lt_trans (Nat.lt_succ_self k') hk
    have hprep := elimPrepPass_spec n (k' + 1) (k' + 1) M hk (Nat.le_refl (k' + 1)) hred
      (fun r hr1 hr2 => by
        have heq : r = k' + 1 := Nat.le_antisymm hr2 hr1
        rw [heq]
        exact (hred.1.2 (k' + 1) (k' + 1) hk hk).2 rfl)
    have hclr := elimClearPass_spec n (k' + 1) 0 (k' + 1) (elimPrepPass (k' + 1) (k' + 1) M).1
      hk (by rw [Nat.zero_add]; exact Nat.le_refl (k' + 1)) hprep.2.2.1
      (fun r _ hr2 => hprep.2.2.2 r hr2)
    have hred_k' : IsReducedFrom n k' (elimColPass (k' + 1) M).1 := by
      refine ⟨hclr.1.1, ?_⟩
      intro r c hr hc hkc hrc
      cases Nat.eq_or_lt_of_le hkc with
      | inl heq =>
        have hck : c = k' + 1 := heq.symm
        rw [hck]
        rw [hck] at hrc
        exact hclr.2 r (Nat.zero_le r) (by rw [Nat.zero_add]; exact hrc)
      | inr hlt =>
        exact hclr.1.2 r c hr hc hlt hrc
    have his := ih (elimColPass (k' + 1) M).1 hk' hred_k'
    have hcol_eq : (elimColPass (k' + 1) M).1 = applyRowSteps (elimColPass (k' + 1) M).2 M := by
      change applyRowSteps (elimClearPass 0 (k' + 1)) (elimPrepPass (k' + 1) (k' + 1) M).1 =
        applyRowSteps ((elimPrepPass (k' + 1) (k' + 1) M).2 ++ elimClearPass 0 (k' + 1)) M
      rw [applyRowSteps_append, ← hprep.1]
    have hcol_len : (elimColPass (k' + 1) M).2.length ≤ 2 * (k' + 1) := by
      change ((elimPrepPass (k' + 1) (k' + 1) M).2 ++ elimClearPass 0 (k' + 1)).length ≤ 2 * (k' + 1)
      rw [list_length_append, elimClearPass_length, Nat.two_mul]
      exact Nat.add_le_add hprep.2.1 (Nat.le_refl (k' + 1))
    change (elimPassesFrom k' (elimColPass (k' + 1) M).1).1 =
        applyRowSteps ((elimColPass (k' + 1) M).2 ++ (elimPassesFrom k' (elimColPass (k' + 1) M).1).2) M ∧
      ((elimColPass (k' + 1) M).2 ++ (elimPassesFrom k' (elimColPass (k' + 1) M).1).2).length ≤ 2 * sumFirst (k' + 1) ∧
      IsReducedFrom n 0 (elimPassesFrom k' (elimColPass (k' + 1) M).1).1
    refine ⟨?_, ?_, his.2.2⟩
    · rw [applyRowSteps_append, ← hcol_eq, his.1]
    · rw [list_length_append]
      change (elimColPass (k' + 1) M).2.length + (elimPassesFrom k' (elimColPass (k' + 1) M).1).2.length ≤
        2 * (sumFirst k' + (k' + 1))
      rw [Nat.mul_add, Nat.add_comm (2 * sumFirst k') (2 * (k' + 1))]
      exact Nat.add_le_add hcol_len his.2.1

private theorem isReducedFrom_zero_eq_identMat (n : Nat) (M : List (List Bool))
    (hred : IsReducedFrom n 0 M) : M = identMat n := by
  have hrect := hred.1.1
  refine list_ext_rows (by rw [hrect.1]; exact (identMatAux_length n 0 n).symm) ?_
  intro r hr
  rw [hrect.1] at hr
  have hrM : (getRowAt M r).length = n := hrect.2 r hr
  have hrI : getRowAt (identMat n) r = identRowAux (0 + r) 0 n := getRowAt_identMatAux n 0 n r hr
  rw [hrI, Nat.zero_add]
  refine list_ext_bool (by rw [hrM, identRowAux_length]) ?_
  intro c hc
  rw [hrM] at hc
  rw [getBoolAt_identRowAux r 0 n c hc, Nat.zero_add]
  change matEntry M r c = (r == c)
  cases Nat.lt_trichotomy c r with
  | inl hcr =>
    have hf : matEntry M r c = false := (hred.1.2 r c hr hc).1 hcr
    have hne : (r == c) = false := by
      cases hrc : (r == c) with
      | false => rfl
      | true =>
        have heq := Nat.eq_of_beq_eq_true hrc
        rw [heq] at hcr
        exact False.elim (Nat.lt_irrefl c hcr)
    rw [hf, hne]
  | inr hrest =>
    cases hrest with
    | inl hcr =>
      have ht : matEntry M r c = true := (hred.1.2 r c hr hc).2 hcr
      have heq : (r == c) = true := by rw [← hcr]; exact nat_beq_refl c
      rw [ht, heq]
    | inr hrc =>
      have h0c : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le r) hrc
      have hf : matEntry M r c = false := hred.2 r c hr hc h0c hrc
      have hne : (r == c) = false := by
        cases hrb : (r == c) with
        | false => rfl
        | true =>
          have heq := Nat.eq_of_beq_eq_true hrb
          rw [heq] at hrc
          exact False.elim (Nat.lt_irrefl c hrc)
      rw [hf, hne]

theorem unit_diameter_elim_budget_universal :
    (∀ n : Nat, 1 ≤ n → 2 * sumFirst (n - 1) = n * (n - 1)) ∧
    (∀ (n : Nat) (M : List (List Bool)), IsUnitUpperTri n M →
      applyRowSteps (unitUpperElimSteps M) M = identMat n ∧
      (unitUpperElimSteps M).length ≤ n * (n - 1)) ∧
    (applyRowSteps [0, 1] u3Dense = u3Ident) := by
  refine ⟨?_, ?_, by decide⟩
  · intro n hn
    have hsub : (n - 1) + 1 = n := nat_sub_add_cancel hn
    rw [two_mul_sumFirst (n - 1), hsub]
  · intro n M hunit
    cases n with
    | zero =>
      cases M with
      | nil => exact ⟨rfl, Nat.le_refl 0⟩
      | cons _ _ => cases hunit.1.1
    | succ m =>
      have hk : m < m + 1 := Nat.lt_succ_self m
      have hred0 : IsReducedFrom (m + 1) m M := by
        refine ⟨hunit, ?_⟩
        intro r c _ hc hmc _
        exact False.elim (Nat.not_lt_of_le (Nat.lt_succ_iff.mp hc) hmc)
      have hMlen : M.length - 1 = m := by rw [hunit.1.1]; rfl
      have hspec := elimPassesFrom_spec (m + 1) m M hk hred0
      have heq_id : (elimPassesFrom m M).1 = identMat (m + 1) :=
        isReducedFrom_zero_eq_identMat (m + 1) (elimPassesFrom m M).1 hspec.2.2
      have hsteps_eq : unitUpperElimSteps M = (elimPassesFrom m M).2 := by
        change (elimPassesFrom (M.length - 1) M).2 = (elimPassesFrom m M).2
        rw [hMlen]
      rw [hsteps_eq, ← hspec.1, heq_id]
      refine ⟨rfl, ?_⟩
      have h2m : 2 * sumFirst m = (m + 1) * m := two_mul_sumFirst m
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub, ← h2m]
      exact hspec.2.1

-- Liedahl OEIS A136184 rational GF verification
def addIntList (xs ys : List Int) : List Int :=
  match xs with
  | [] => ys
  | x :: xs' =>
    match ys with
    | [] => x :: xs'
    | y :: ys' => (x + y) :: addIntList xs' ys'

def polyMulInt (xs ys : List Int) : List Int :=
  match xs with
  | [] => []
  | a :: as => addIntList (ys.map (a * ·)) (0 :: polyMulInt as ys)

def liedahlDen : List Int :=
  [1, -1, -2, 1, 2, 1, -2, -1, 1]

def liedahlNumCoeff : Nat → Int
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 7 => -1
  | 9 => 1
  | 10 => -1
  | 11 => -1
  | _ => 0

def getIntAt (xs : List Int) (i : Nat) : Int :=
  match xs with
  | [] => 0
  | x :: rest =>
    match i with
    | 0 => x
    | k + 1 => getIntAt rest k

def liedahlA136184Table : List Int :=
  [0, 1, 2, 4, 8, 12, 19, 26, 37, 48, 63, 78, 98, 117, 142, 166, 196, 225, 261,
   295, 337, 377, 425, 471, 526, 578, 640, 699, 768, 834, 911, 984, 1069, 1150,
   1243, 1332, 1434]

def checkLiedahlWindow (tbl : List Int) (i : Nat) : Bool :=
  let lhs := (List.range 9).foldl (fun acc j =>
    if j ≤ i then acc + getIntAt liedahlDen j * getIntAt tbl (i - j) else acc) 0
  intBeq lhs (liedahlNumCoeff i)

theorem unit_diameter_n36_vs_a136184_counterexample :
    ([[1, -1], [1, -1], [1, -1], [1, -1], [1, 1], [1, 1], [1, 1, 1]].foldl polyMulInt [1] = liedahlDen) ∧
    ((List.range 37).all (checkLiedahlWindow liedahlA136184Table) = true) ∧
    (getIntAt liedahlA136184Table 3 = 4) ∧
    (getIntAt liedahlA136184Table unitDiamN36 = (liedahlA136184At36 : Int)) ∧
    (unitDiamBound36 = unitDiamN36 * (unitDiamN36 - 1)) ∧
    (unitDiamBound36 < liedahlA136184At36) := by
  decide

-- 2.2 consecutive-cycle-diameter-v2 (arXiv:2603.22195v1 Conj 18)
def markerStep (n k i j : Nat) : Prop :=
  ∃ first last : Nat,
    last + 1 = first + k ∧ last < n ∧
    first ≤ i ∧ i ≤ last ∧ first ≤ j ∧ j ≤ last ∧
    (j = i + 1 ∨ i = j + 1 ∨ (i = first ∧ j = last) ∨ (j = first ∧ i = last))

def conj18Diam (n k : Nat) : Nat :=
  let q := k - 1
  (2 * n + k * k - 4 * k) / (2 * q) + 1 -
    (if k % 2 == 1 && 2 ≤ n % q && n % q ≤ q / 2 then 1 else 0)

def validMarkerChain (n k : Nat) : List Nat → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => markerStep n k a b ∧ validMarkerChain n k (b :: rest)

private theorem markerStep_plus1_of_block (n k f i : Nat)
    (hk : 2 ≤ k) (hfn : f + (k - 1) < n) (hfi : f ≤ i) (hil : i + 1 ≤ f + (k - 1)) :
    markerStep n k i (i + 1) := by
  refine ⟨f, f + (k - 1), ?_, hfn, hfi, Nat.le_trans (Nat.le_succ i) hil,
    Nat.le_trans hfi (Nat.le_succ i), hil, Or.inl rfl⟩
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [Nat.add_assoc, nat_sub_add_cancel hk1]

private theorem markerStep_minus1_of_block (n k f i : Nat)
    (hk : 2 ≤ k) (hfn : f + (k - 1) < n) (hfi : f ≤ i) (hil : i + 1 ≤ f + (k - 1)) :
    markerStep n k (i + 1) i := by
  refine ⟨f, f + (k - 1), ?_, hfn, Nat.le_trans hfi (Nat.le_succ i), hil,
    hfi, Nat.le_trans (Nat.le_succ i) hil, Or.inr (Or.inl rfl)⟩
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [Nat.add_assoc, nat_sub_add_cancel hk1]

private theorem markerStep_jump_fwd (n k f : Nat)
    (hk : 2 ≤ k) (hfn : f + (k - 1) < n) :
    markerStep n k f (f + (k - 1)) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  refine ⟨f, f + (k - 1), ?_, hfn, Nat.le_refl f, Nat.le_add_right f (k - 1),
    Nat.le_add_right f (k - 1), Nat.le_refl _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  rw [Nat.add_assoc, nat_sub_add_cancel hk1]

def markerStepB (n k i j : Nat) : Bool :=
  (List.range n).any (fun first =>
    let last := first + k - 1
    (last + 1 == first + k) && (last < n) &&
    (first ≤ i) && (i ≤ last) && (first ≤ j) && (j ≤ last) &&
    ((j == i + 1) || (i == j + 1) || (i == first && j == last) || (j == first && i == last)))

def validChainB (n k : Nat) : List Nat → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => markerStepB n k a b && validChainB n k (b :: rest)

theorem consecutive_cycle_step_and_formula_bounds :
    (∀ n k f i : Nat, 2 ≤ k → f + (k - 1) < n → f ≤ i → i + 1 ≤ f + (k - 1) →
      markerStep n k i (i + 1) ∧ markerStep n k (i + 1) i) ∧
    (conj18Diam conj18SampleN conj18SampleK = conj18SampleDiam) ∧
    (conj18Diam 9 4 = 4) ∧
    (validChainB 10 5 [0, 4, 8, 9] = true) ∧
    (validChainB 10 5 [0, 4, 3, 7] = true) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro n k f i hk hfn hfi hil
  exact ⟨markerStep_plus1_of_block n k f i hk hfn hfi hil,
         markerStep_minus1_of_block n k f i hk hfn hfi hil⟩

def jumpSeq (q start : Nat) : Nat → List Nat
  | 0 => [start]
  | c + 1 => start :: jumpSeq q (start + q) c

private theorem validMarkerChain_jumpSeq (n k start count : Nat)
    (hk : 2 ≤ k) (hbound : start + count * (k - 1) < n) :
    validMarkerChain n k (jumpSeq (k - 1) start count) := by
  induction count generalizing start with
  | zero =>
    change True
    trivial
  | succ c ih =>
    cases c with
    | zero =>
      change markerStep n k start (start + (k - 1)) ∧ True
      have h1 : start + (k - 1) < n := by
        rw [Nat.one_mul] at hbound
        exact hbound
      exact ⟨markerStep_jump_fwd n k start hk h1, trivial⟩
    | succ c' =>
      have hstep1 : start + (k - 1) < n := by
        have hle : 1 * (k - 1) ≤ (c' + 2) * (k - 1) :=
          Nat.mul_le_mul_right (k - 1) (Nat.succ_le_succ (Nat.zero_le (c' + 1)))
        rw [Nat.one_mul] at hle
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle start) hbound
      have hm : (c' + 2) * (k - 1) = (k - 1) + (c' + 1) * (k - 1) := by
        rw [Nat.succ_mul, Nat.add_comm]
      have hrest : (start + (k - 1)) + (c' + 1) * (k - 1) < n := by
        rw [Nat.add_assoc, ← hm]
        exact hbound
      have hsub := ih (start + (k - 1)) hrest
      change markerStep n k start (start + (k - 1)) ∧
        validMarkerChain n k (jumpSeq (k - 1) (start + (k - 1)) (c' + 1))
      exact ⟨markerStep_jump_fwd n k start hk hstep1, hsub⟩

private theorem jumpSeq_length (q start count : Nat) :
    (jumpSeq q start count).length = count + 1 := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih =>
    change (jumpSeq q (start + q) c).length + 1 = c + 2
    rw [ih (start + q)]

theorem consecutive_cycle_0_to_j_path_universal (n k b : Nat)
    (hk : 2 ≤ k) (hbound : b * (k - 1) < n) :
    validMarkerChain n k (jumpSeq (k - 1) 0 b) ∧
    (jumpSeq (k - 1) 0 b).length = b + 1 := by
  have hb : 0 + b * (k - 1) < n := by rw [Nat.zero_add]; exact hbound
  exact ⟨validMarkerChain_jumpSeq n k 0 b hk hb, jumpSeq_length (k - 1) 0 b⟩

-- 2.3 heisenberg-distance-clt (arXiv:2509.19162v2 Conjecture 10)
def repList {α : Type} : Nat → α → List α
  | 0, _ => []
  | k + 1, x => x :: repList k x

private theorem repList_length {α : Type} (k : Nat) (x : α) : (repList k x).length = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (repList m x).length + 1 = m + 1
    rw [ih]

def heisMul (x y : Int × Int × Int) : Int × Int × Int :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)

def heisDist (M S T z : Nat) : Nat :=
  if z ≤ T then S else if 0 < S then S + M else 2 * M

def heisModState (M : Nat) (st : Int × Int × Int) : Nat × Nat × Nat :=
  (intModEuc st.1 M, intModEuc st.2.1 M, intModEuc st.2.2 M)

def heisStepMul (M : Nat) (st : Nat × Nat × Nat) (isX : Bool) : Nat × Nat × Nat :=
  let g : Int × Int × Int := if isX then (1, 0, 0) else (0, 1, 0)
  heisModState M (heisMul (Int.ofNat st.1, Int.ofNat st.2.1, Int.ofNat st.2.2) g)

def heisEvalFrom (M : Nat) (st : Nat × Nat × Nat) (w : List Bool) : Nat × Nat × Nat :=
  w.foldl (heisStepMul M) st

def heisEvalWord (M : Nat) (w : List Bool) : Nat × Nat × Nat :=
  heisEvalFrom M (0, 0, 0) w

def countBool (flag : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b == flag then 1 else 0) + countBool flag bs

def heisWitnessWord (M a b z : Nat) : List Bool :=
  if z ≤ a * b then
    if a == 0 then
      repList b false
    else
      let q := eucDiv a z
      let r := eucMod a z
      if q == b then
        repList a true ++ repList b false
      else
        repList (b - 1 - q) false ++ repList r true ++ [false] ++
          repList (a - r) true ++ repList q false
  else
    if 0 < a + b then
      if 0 < a then
        repList (b + (M - z)) false ++ [true] ++ repList z false ++ repList (a - 1) true
      else
        repList (b - 1) false ++ repList z true ++ [false] ++ repList (M - z) true
    else
      repList z true ++ [false] ++ repList (M - z) true ++ repList (M - 1) false

private theorem countBool_sum (w : List Bool) :
    countBool true w + countBool false w = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true =>
      change (1 + countBool true bs) + (0 + countBool false bs) = bs.length + 1
      rw [Nat.zero_add, Nat.add_assoc, Nat.add_comm (countBool true bs) (countBool false bs), ← ih, Nat.add_comm 1, Nat.add_comm (countBool true bs)]
    | false =>
      change (0 + countBool true bs) + (1 + countBool false bs) = bs.length + 1
      rw [Nat.zero_add, Nat.add_comm 1 (countBool false bs), ← Nat.add_assoc, ih]

private theorem heisStepMul_true (M a b z : Nat) :
    heisStepMul M (a, b, z) true = (eucMod M (a + 1), eucMod M b, eucMod M z) := rfl

private theorem heisStepMul_false (M a b z : Nat) :
    heisStepMul M (a, b, z) false = (eucMod M a, eucMod M (b + 1), eucMod M (z + a)) := by
  change (intModEuc (Int.ofNat a + 0) M,
    intModEuc (Int.ofNat b + 1) M,
    intModEuc (Int.ofNat z + 0 + Int.ofNat a * 1) M) =
    (eucMod M a, eucMod M (b + 1), eucMod M (z + a))
  have hz : Int.ofNat z + 0 + Int.ofNat a * 1 = Int.ofNat (z + a) := by
    rw [int_add_zero, int_mul_one]; rfl
  have ha : Int.ofNat a + 0 = Int.ofNat a := int_add_zero (Int.ofNat a)
  have hb : Int.ofNat b + 1 = Int.ofNat (b + 1) := rfl
  rw [ha, hb, hz]
  rfl

private theorem heisEvalFrom_append (M : Nat) (st : Nat × Nat × Nat) (w1 w2 : List Bool) :
    heisEvalFrom M st (w1 ++ w2) = heisEvalFrom M (heisEvalFrom M st w1) w2 := by
  induction w1 generalizing st with
  | nil => rfl
  | cons g gs ih =>
    change heisEvalFrom M (heisStepMul M st g) (gs ++ w2) =
      heisEvalFrom M (heisEvalFrom M (heisStepMul M st g) gs) w2
    exact ih (heisStepMul M st g)

private theorem heisEvalFrom_counts (M : Nat) (hm : 0 < M) (st : Nat × Nat × Nat) (w : List Bool) :
    eucMod M (heisEvalFrom M st w).1 = eucMod M (st.1 + countBool true w) ∧
    eucMod M (heisEvalFrom M st w).2.1 = eucMod M (st.2.1 + countBool false w) := by
  induction w generalizing st with
  | nil =>
    change eucMod M st.1 = eucMod M (st.1 + 0) ∧ eucMod M st.2.1 = eucMod M (st.2.1 + 0)
    rw [Nat.add_zero, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    rcases st with ⟨a, b, z⟩
    cases g with
    | true =>
      have hsub := ih (heisStepMul M (a, b, z) true)
      rw [heisStepMul_true] at hsub
      change eucMod M (heisEvalFrom M (heisStepMul M (a, b, z) true) gs).1 = eucMod M (a + (1 + countBool true gs)) ∧
        eucMod M (heisEvalFrom M (heisStepMul M (a, b, z) true) gs).2.1 = eucMod M (b + (0 + countBool false gs))
      rw [heisStepMul_true]
      refine ⟨?_, ?_⟩
      · rw [hsub.1, eucMod_add_left_mod M hm, Nat.add_assoc]
      · rw [hsub.2, eucMod_add_left_mod M hm, Nat.zero_add]
    | false =>
      have hsub := ih (heisStepMul M (a, b, z) false)
      rw [heisStepMul_false] at hsub
      change eucMod M (heisEvalFrom M (heisStepMul M (a, b, z) false) gs).1 = eucMod M (a + (0 + countBool true gs)) ∧
        eucMod M (heisEvalFrom M (heisStepMul M (a, b, z) false) gs).2.1 = eucMod M (b + (1 + countBool false gs))
      rw [heisStepMul_false]
      refine ⟨?_, ?_⟩
      · rw [hsub.1, eucMod_add_left_mod M hm, Nat.zero_add]
      · rw [hsub.2, eucMod_add_left_mod M hm, Nat.add_assoc]

private theorem heisEvalFrom_repTrue_mod (M a0 b0 z0 k : Nat)
    (ha : a0 < M) (hb : b0 < M) (hz : z0 < M) :
    heisEvalFrom M (a0, b0, z0) (repList k true) = (eucMod M (a0 + k), b0, z0) := by
  induction k generalizing a0 with
  | zero =>
    have hm : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha
    rw [Nat.add_zero, eucMod_of_lt M hm ha]
    rfl
  | succ k' ih =>
    have hm : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha
    change heisEvalFrom M (heisStepMul M (a0, b0, z0) true) (repList k' true) = (eucMod M (a0 + (k' + 1)), b0, z0)
    rw [heisStepMul_true, eucMod_of_lt M hm hb, eucMod_of_lt M hm hz]
    rw [ih (eucMod M (a0 + 1)) (eucMod_lt M hm _)]
    rw [eucMod_add_left_mod M hm, Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]

private theorem heisEvalFrom_repFalse_mod (M a0 b0 z0 k : Nat)
    (ha : a0 < M) (hb : b0 < M) (hz : z0 < M) :
    heisEvalFrom M (a0, b0, z0) (repList k false) = (a0, eucMod M (b0 + k), eucMod M (z0 + k * a0)) := by
  induction k generalizing b0 z0 with
  | zero =>
    have hm : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, eucMod_of_lt M hm hb, eucMod_of_lt M hm hz]
    rfl
  | succ k' ih =>
    have hm : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha
    change heisEvalFrom M (heisStepMul M (a0, b0, z0) false) (repList k' false) =
      (a0, eucMod M (b0 + (k' + 1)), eucMod M (z0 + (k' + 1) * a0))
    rw [heisStepMul_false, eucMod_of_lt M hm ha]
    rw [ih (eucMod M (b0 + 1)) (eucMod M (z0 + a0)) (eucMod_lt M hm _) (eucMod_lt M hm _)]
    have hb_eq : eucMod M (eucMod M (b0 + 1) + k') = eucMod M (b0 + (k' + 1)) := by
      rw [eucMod_add_left_mod M hm, Nat.add_assoc, Nat.add_comm 1 k', ← Nat.add_assoc]
    have hz_eq : eucMod M (eucMod M (z0 + a0) + k' * a0) = eucMod M (z0 + (k' + 1) * a0) := by
      rw [eucMod_add_left_mod M hm, Nat.add_assoc, Nat.succ_mul, Nat.add_comm (k' * a0) a0]
    rw [hb_eq, hz_eq]

private theorem heisDist_sandwich (M S T z : Nat) :
    S ≤ heisDist M S T z ∧ heisDist M S T z ≤ S + 2 * M := by
  change S ≤ (if z ≤ T then S else if 0 < S then S + M else 2 * M) ∧
    (if z ≤ T then S else if 0 < S then S + M else 2 * M) ≤ S + 2 * M
  by_cases h1 : z ≤ T
  · rw [ite_eq_left h1]
    exact ⟨Nat.le_refl S, Nat.le_add_right S (2 * M)⟩
  · rw [ite_eq_right h1]
    by_cases h2 : 0 < S
    · rw [ite_eq_left h2]
      have hm : M ≤ 2 * M := by
        rw [Nat.two_mul]
        exact Nat.le_add_left M M
      exact ⟨Nat.le_add_right S M, Nat.add_le_add_left hm S⟩
    · rw [ite_eq_right h2]
      have hs0 : S = 0 := by
        cases S with
        | zero => rfl
        | succ s => exact False.elim (h2 (Nat.succ_pos s))
      rw [hs0, Nat.zero_add]
      exact ⟨Nat.zero_le (2 * M), Nat.le_refl (2 * M)⟩

private theorem heisWitnessWord_spec (M a b z : Nat)
    (hm : 0 < M) (ha : a < M) (hb : b < M) (hz : z < M) :
    heisEvalWord M (heisWitnessWord M a b z) = (a, b, z) ∧
    (heisWitnessWord M a b z).length = heisDist M (a + b) (a * b) z := by
  unfold heisWitnessWord heisDist
  by_cases hzt : z ≤ a * b
  · rw [ite_eq_left hzt, ite_eq_left hzt]
    cases a with
    | zero =>
      have h00 : (0 == 0) = true := rfl
      rw [h00, if_bool_true]
      have hz0 : z = 0 := Nat.le_zero.mp (by rw [Nat.zero_mul] at hzt; exact hzt)
      rw [hz0]
      refine ⟨?_, ?_⟩
      · change heisEvalFrom M (0, 0, 0) (repList b false) = (0, b, 0)
        rw [heisEvalFrom_repFalse_mod M 0 0 0 b hm hm hm, Nat.zero_add, Nat.mul_zero, Nat.add_zero, eucMod_of_lt M hm hb, eucMod_of_lt M hm hm]
      · rw [repList_length, Nat.zero_add]
    | succ a' =>
      let av := a' + 1
      have ha_pos : 0 < av := Nat.zero_lt_succ a'
      have hne0 : (av == 0) = false := rfl
      rw [hne0, if_bool_false]
      let q := eucDiv av z
      let r := eucMod av z
      have hr_lt : r < av := eucMod_lt av ha_pos z
      have hqr : av * q + r = z := (eucDivMod_eq av ha_pos z).symm
      have hq_le : q ≤ b := by
        have haq_le : av * q ≤ av * b := Nat.le_trans (Nat.le_add_right (av * q) r) (by rw [hqr]; exact hzt)
        exact Nat.le_of_mul_le_mul_left haq_le ha_pos
      by_cases hqb : q = b
      · have hz_eq : z = av * b := by
          have hr_le0 : av * b + r ≤ av * b := by
            calc
              av * b + r = av * q + r := by rw [hqb]
              _ = z := hqr
              _ ≤ av * b := hzt
          have hr0 : r = 0 := by
            cases Nat.eq_zero_or_pos r with
            | inl heq => exact heq
            | inr hpos => exact False.elim (Nat.not_lt_of_le hr_le0 (Nat.lt_add_of_pos_right hpos))
          rw [← hqr, hqb, hr0, Nat.add_zero]
        have hqb_t : (eucDiv (a' + 1) z == b) = true := by
          change (q == b) = true
          rw [hqb]; exact nat_beq_refl b
        rw [ite_eq_left hqb_t]
        refine ⟨?_, ?_⟩
        · change heisEvalFrom M (0, 0, 0) (repList av true ++ repList b false) = (av, b, z)
          rw [heisEvalFrom_append, heisEvalFrom_repTrue_mod M 0 0 0 av hm hm hm, Nat.zero_add, eucMod_of_lt M hm ha]
          rw [heisEvalFrom_repFalse_mod M av 0 0 b ha hm hm, Nat.zero_add, Nat.zero_add, eucMod_of_lt M hm hb, Nat.mul_comm b av, ← hz_eq, eucMod_of_lt M hm hz]
        · rw [list_length_append, repList_length, repList_length]
      · have hq_lt : q < b := Nat.lt_of_le_of_ne hq_le hqb
        have hqb1 : b - 1 - q + 1 + q = b := by
          have h1 : b - 1 - q + q = b - 1 := nat_sub_add_cancel (Nat.le_pred_of_lt hq_lt)
          have h2 : (b - 1) + 1 = b := nat_sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le q) hq_lt)
          rw [Nat.add_assoc, Nat.add_comm 1 q, ← Nat.add_assoc, h1, h2]
        have hbmq_lt : b - 1 - q < M := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hb
        have hbq_lt : b - 1 - q + 1 < M := by
          have h1 : b - 1 - q + 1 ≤ b - q := by
            have hsub1 : (b - 1 - q) + 1 + q = b := hqb1
            have hsub2 : (b - q) + q = b := nat_sub_add_cancel (Nat.le_of_lt hq_lt)
            exact Nat.le_of_eq (nat_add_right_cancel (by rw [hsub1, hsub2]))
          exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.sub_le b q) hb)
        have hra_eq : r + (av - r) = av := by rw [Nat.add_comm]; exact nat_sub_add_cancel (Nat.le_of_lt hr_lt)
        have hr_ltM : r < M := Nat.lt_trans hr_lt ha
        have hbq_eq : b - 1 - q + 1 + q = b := hqb1
        have hqb_f : (eucDiv (a' + 1) z == b) ≠ true := by
          intro ht
          exact hqb (Nat.eq_of_beq_eq_true ht)
        rw [ite_eq_right hqb_f]
        refine ⟨?_, ?_⟩
        · change heisEvalFrom M (0, 0, 0) (repList (b - 1 - q) false ++ repList r true ++ [false] ++ repList (av - r) true ++ repList q false) = (av, b, z)
          rw [heisEvalFrom_append, heisEvalFrom_append, heisEvalFrom_append, heisEvalFrom_append]
          rw [heisEvalFrom_repFalse_mod M 0 0 0 (b - 1 - q) hm hm hm, Nat.zero_add, Nat.mul_zero, Nat.add_zero, eucMod_of_lt M hm hbmq_lt, eucMod_of_lt M hm hm]
          rw [heisEvalFrom_repTrue_mod M 0 (b - 1 - q) 0 r hm hbmq_lt hm, Nat.zero_add, eucMod_of_lt M hm hr_ltM]
          have hstep1 : heisEvalFrom M (r, b - 1 - q, 0) [false] = (r, b - 1 - q + 1, r) := by
            change heisStepMul M (r, b - 1 - q, 0) false = (r, b - 1 - q + 1, r)
            rw [heisStepMul_false, Nat.zero_add, eucMod_of_lt M hm hr_ltM, eucMod_of_lt M hm hbq_lt]
          rw [hstep1]
          rw [heisEvalFrom_repTrue_mod M r (b - 1 - q + 1) r (av - r) hr_ltM hbq_lt hr_ltM, hra_eq, eucMod_of_lt M hm ha]
          rw [heisEvalFrom_repFalse_mod M av (b - 1 - q + 1) r q ha hbq_lt hr_ltM, hbq_eq, eucMod_of_lt M hm hb]
          have hrz : r + q * av = z := by rw [Nat.add_comm, Nat.mul_comm q av, hqr]
          rw [hrz, eucMod_of_lt M hm hz]
        · rw [list_length_append, list_length_append, list_length_append, list_length_append]
          rw [repList_length, repList_length, repList_length, repList_length]
          change (b - 1 - q) + r + 1 + (av - r) + q = av + b
          calc
            (b - 1 - q) + r + 1 + (av - r) + q
              = ((b - 1 - q) + 1 + q) + (r + (av - r)) := by
                  rw [Nat.add_assoc (b - 1 - q) r 1, Nat.add_comm r 1, ← Nat.add_assoc (b - 1 - q) 1 r]
                  rw [Nat.add_assoc ((b - 1 - q) + 1) r (av - r)]
                  rw [Nat.add_assoc ((b - 1 - q) + 1) (r + (av - r)) q, Nat.add_comm (r + (av - r)) q, ← Nat.add_assoc]
            _ = b + av := by rw [hqb1, hra_eq]
            _ = av + b := Nat.add_comm b av
  · rw [ite_eq_right hzt, ite_eq_right hzt]
    have hz_pos : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le (a * b)) (Nat.lt_of_not_ge hzt)
    have hM2 : 1 < M := Nat.lt_of_le_of_lt hz_pos hz
    have hm1_lt : 1 < M := hM2
    have hmz_add : M - z + z = M := nat_sub_add_cancel (Nat.le_of_lt hz)
    have hzmz : z + (M - z) = M := by rw [Nat.add_comm, hmz_add]
    by_cases hsum : 0 < a + b
    · rw [ite_eq_left hsum, ite_eq_left hsum]
      by_cases ha_pos : 0 < a
      · rw [ite_eq_left ha_pos]
        have ha1 : 1 + (a - 1) = a := by rw [Nat.add_comm]; exact nat_sub_add_cancel ha_pos
        refine ⟨?_, ?_⟩
        · change heisEvalFrom M (0, 0, 0) (repList (b + (M - z)) false ++ [true] ++ repList z false ++ repList (a - 1) true) = (a, b, z)
          rw [heisEvalFrom_append, heisEvalFrom_append, heisEvalFrom_append]
          rw [heisEvalFrom_repFalse_mod M 0 0 0 (b + (M - z)) hm hm hm, Nat.zero_add, Nat.mul_zero, Nat.add_zero, eucMod_of_lt M hm hm]
          have hstep1 : heisEvalFrom M (0, eucMod M (b + (M - z)), 0) [true] = (1, eucMod M (b + (M - z)), 0) := by
            change heisStepMul M (0, eucMod M (b + (M - z)), 0) true = (1, eucMod M (b + (M - z)), 0)
            rw [heisStepMul_true, Nat.zero_add, eucMod_of_lt M hm hm1_lt, eucMod_of_lt M hm (eucMod_lt M hm _), eucMod_of_lt M hm hm]
          rw [hstep1]
          rw [heisEvalFrom_repFalse_mod M 1 (eucMod M (b + (M - z))) 0 z hm1_lt (eucMod_lt M hm _) hm]
          rw [eucMod_add_left_mod M hm, Nat.add_assoc b (M - z) z, hmz_add, eucMod_add_right M hm b, eucMod_of_lt M hm hb]
          rw [Nat.zero_add, Nat.mul_one, eucMod_of_lt M hm hz]
          rw [heisEvalFrom_repTrue_mod M 1 b z (a - 1) hm1_lt hb hz, ha1, eucMod_of_lt M hm ha]
        · rw [list_length_append, list_length_append, list_length_append, repList_length, repList_length, repList_length]
          change b + (M - z) + 1 + z + (a - 1) = a + b + M
          calc
            b + (M - z) + 1 + z + (a - 1)
              = ((a - 1) + 1) + b + ((M - z) + z) := by
                  rw [Nat.add_assoc b (M - z) 1, Nat.add_comm (M - z) 1, ← Nat.add_assoc b 1 (M - z)]
                  rw [Nat.add_assoc (b + 1) (M - z) z, hmz_add]
                  rw [Nat.add_assoc (b + 1) M (a - 1), Nat.add_comm M (a - 1), ← Nat.add_assoc (b + 1) (a - 1) M]
                  rw [Nat.add_assoc b 1 (a - 1), Nat.add_comm 1 (a - 1), Nat.add_comm b ((a - 1) + 1)]
            _ = a + b + M := by rw [nat_sub_add_cancel ha_pos, hmz_add]
      · rw [ite_eq_right ha_pos]
        have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha_pos
        have hb_pos : 0 < b := by rw [ha0, Nat.zero_add] at hsum; exact hsum
        have hb1_lt : b - 1 < M := Nat.lt_of_le_of_lt (Nat.sub_le b 1) hb
        have hb1 : (b - 1) + 1 = b := nat_sub_add_cancel hb_pos
        refine ⟨?_, ?_⟩
        · change heisEvalFrom M (0, 0, 0) (repList (b - 1) false ++ repList z true ++ [false] ++ repList (M - z) true) = (a, b, z)
          rw [heisEvalFrom_append, heisEvalFrom_append, heisEvalFrom_append]
          rw [heisEvalFrom_repFalse_mod M 0 0 0 (b - 1) hm hm hm, Nat.zero_add, Nat.mul_zero, Nat.add_zero, eucMod_of_lt M hm hb1_lt, eucMod_of_lt M hm hm]
          rw [heisEvalFrom_repTrue_mod M 0 (b - 1) 0 z hm hb1_lt hm, Nat.zero_add, eucMod_of_lt M hm hz]
          have hstep1 : heisEvalFrom M (z, b - 1, 0) [false] = (z, b, z) := by
            change heisStepMul M (z, b - 1, 0) false = (z, b, z)
            rw [heisStepMul_false, Nat.zero_add, hb1, eucMod_of_lt M hm hz, eucMod_of_lt M hm hb]
          rw [hstep1]
          rw [heisEvalFrom_repTrue_mod M z b z (M - z) hz hb hz, hzmz, eucMod_self M hm, ha0]
        · rw [list_length_append, list_length_append, list_length_append, repList_length, repList_length, repList_length]
          change (b - 1) + z + 1 + (M - z) = a + b + M
          rw [ha0, Nat.zero_add]
          calc
            (b - 1) + z + 1 + (M - z)
              = ((b - 1) + 1) + (z + (M - z)) := by
                  rw [Nat.add_assoc (b - 1) z 1, Nat.add_comm z 1, ← Nat.add_assoc (b - 1) 1 z, Nat.add_assoc]
            _ = b + M := by rw [hb1, hzmz]
    · rw [ite_eq_right hsum, ite_eq_right hsum]
      have ha0 : a = 0 := by
        cases a with
        | zero => rfl
        | succ k => exact False.elim (hsum (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.le_add_right (k + 1) b)))
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ _ =>
          rw [ha0, Nat.zero_add] at hsum
          exact False.elim (hsum (Nat.zero_lt_succ _))
      have hm1 : 1 < M := hM2
      have hm_eq : (M - 1) + 1 = M := nat_sub_add_cancel hm
      refine ⟨?_, ?_⟩
      · change heisEvalFrom M (0, 0, 0) (repList z true ++ [false] ++ repList (M - z) true ++ repList (M - 1) false) = (a, b, z)
        rw [heisEvalFrom_append, heisEvalFrom_append, heisEvalFrom_append]
        rw [heisEvalFrom_repTrue_mod M 0 0 0 z hm hm hm, Nat.zero_add, eucMod_of_lt M hm hz]
        have hstep1 : heisEvalFrom M (z, 0, 0) [false] = (z, 1, z) := by
          change heisStepMul M (z, 0, 0) false = (z, 1, z)
          rw [heisStepMul_false, Nat.zero_add, Nat.zero_add, eucMod_of_lt M hm hz, eucMod_of_lt M hm hm1]
        rw [hstep1]
        rw [heisEvalFrom_repTrue_mod M z 1 z (M - z) hz hm1 hz, hzmz, eucMod_self M hm]
        rw [heisEvalFrom_repFalse_mod M 0 1 z (M - 1) hm hm1 hz, Nat.add_comm 1 (M - 1), hm_eq, eucMod_self M hm, Nat.mul_zero, Nat.add_zero, eucMod_of_lt M hm hz, ha0, hb0]
      · rw [list_length_append, list_length_append, list_length_append, repList_length, repList_length, repList_length]
        change z + 1 + (M - z) + (M - 1) = 2 * M
        calc
          z + 1 + (M - z) + (M - 1)
            = (z + (M - z)) + ((M - 1) + 1) := by
                rw [Nat.add_assoc z 1 (M - z), Nat.add_comm 1 (M - z), ← Nat.add_assoc z (M - z) 1]
                rw [Nat.add_assoc (z + (M - z)) 1 (M - 1), Nat.add_comm 1 (M - 1)]
          _ = M + M := by rw [hzmz, hm_eq]
          _ = 2 * M := (Nat.two_mul M).symm

theorem heisenberg_group_assoc_and_word_sandwich :
    (∀ x y z : Int × Int × Int, heisMul (heisMul x y) z = heisMul x (heisMul y z)) ∧
    (∀ M S T z : Nat, S ≤ heisDist M S T z ∧ heisDist M S T z ≤ S + 2 * M) ∧
    (∀ (M a b z : Nat) (w : List Bool), 0 < M → a < M → b < M →
      heisEvalWord M w = (a, b, z) → a + b ≤ w.length) ∧
    (∀ M a b z : Nat, 0 < M → a < M → b < M → z < M →
      heisEvalWord M (heisWitnessWord M a b z) = (a, b, z) ∧
      (heisWitnessWord M a b z).length = heisDist M (a + b) (a * b) z ∧
      a + b ≤ (heisWitnessWord M a b z).length ∧
      (heisWitnessWord M a b z).length ≤ a + b + 2 * M) := by
  refine ⟨?_, heisDist_sandwich, ?_, ?_⟩
  · intro x y z
    change ((x.1 + y.1) + z.1, (x.2.1 + y.2.1) + z.2.1,
        (x.2.2 + y.2.2 + x.1 * y.2.1) + z.2.2 + (x.1 + y.1) * z.2.1) =
      (x.1 + (y.1 + z.1), x.2.1 + (y.2.1 + z.2.1),
        x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1))
    have h1 : (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1) := int_add_assoc x.1 y.1 z.1
    have h2 : (x.2.1 + y.2.1) + z.2.1 = x.2.1 + (y.2.1 + z.2.1) := int_add_assoc x.2.1 y.2.1 z.2.1
    have h3 : (x.2.2 + y.2.2 + x.1 * y.2.1) + z.2.2 + (x.1 + y.1) * z.2.1 =
        x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1) := by
      rw [int_add_mul, int_mul_add]
      calc
        x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 * z.2.1 + y.1 * z.2.1)
          = x.2.2 + (y.2.2 + (x.1 * y.2.1 + z.2.2)) + (x.1 * z.2.1 + y.1 * z.2.1) := by
              rw [int_add_assoc x.2.2 y.2.2 (x.1 * y.2.1), int_add_assoc x.2.2 (y.2.2 + x.1 * y.2.1) z.2.2,
                  int_add_assoc y.2.2 (x.1 * y.2.1) z.2.2]
        _ = x.2.2 + (y.2.2 + (z.2.2 + x.1 * y.2.1)) + (y.1 * z.2.1 + x.1 * z.2.1) := by
              rw [int_add_comm (x.1 * y.2.1) z.2.2, int_add_comm (x.1 * z.2.1) (y.1 * z.2.1)]
        _ = (x.2.2 + (y.2.2 + z.2.2)) + (x.1 * y.2.1 + (y.1 * z.2.1 + x.1 * z.2.1)) := by
              rw [← int_add_assoc y.2.2 z.2.2 (x.1 * y.2.1), ← int_add_assoc x.2.2 (y.2.2 + z.2.2) (x.1 * y.2.1),
                  int_add_assoc (x.2.2 + (y.2.2 + z.2.2)) (x.1 * y.2.1) (y.1 * z.2.1 + x.1 * z.2.1)]
        _ = (x.2.2 + (y.2.2 + z.2.2)) + (y.1 * z.2.1 + (x.1 * y.2.1 + x.1 * z.2.1)) := by
              rw [int_add_left_comm (x.1 * y.2.1) (y.1 * z.2.1) (x.1 * z.2.1)]
        _ = x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + (x.1 * y.2.1 + x.1 * z.2.1) := by
              rw [← int_add_assoc (x.2.2 + (y.2.2 + z.2.2)) (y.1 * z.2.1), int_add_assoc x.2.2 (y.2.2 + z.2.2) (y.1 * z.2.1)]
    rw [h1, h2, h3]
  · intro M a b z w hm ha hb hev
    have hcnt := heisEvalFrom_counts M hm (0, 0, 0) w
    change eucMod M (heisEvalWord M w).1 = eucMod M (0 + countBool true w) ∧
      eucMod M (heisEvalWord M w).2.1 = eucMod M (0 + countBool false w) at hcnt
    rw [hev, Nat.zero_add, Nat.zero_add, eucMod_of_lt M hm ha, eucMod_of_lt M hm hb] at hcnt
    have h1 : a ≤ countBool true w := by rw [hcnt.1]; exact eucMod_le M hm _
    have h2 : b ≤ countBool false w := by rw [hcnt.2]; exact eucMod_le M hm _
    rw [← countBool_sum w]
    exact Nat.add_le_add h1 h2
  · intro M a b z hm ha hb hz
    have hspec := heisWitnessWord_spec M a b z hm ha hb hz
    have hs := heisDist_sandwich M (a + b) (a * b) z
    rw [← hspec.2] at hs
    exact ⟨hspec.1, hspec.2, hs.1, hs.2⟩

def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

def sumOddSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * n + 1) * (2 * n + 1)

private theorem sumOdd_eq_sq_clean (m : Nat) : sumOdd m = m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change sumOdd k + (2 * k + 1) = (k + 1) * (k + 1)
    rw [ih]
    calc
      k * k + (2 * k + 1)
        = k * k + (k + k + 1) := by rw [Nat.two_mul]
      _ = (k * k + k) + (k + 1) := by rw [Nat.add_assoc k k 1, ← Nat.add_assoc (k * k) k (k + 1)]
      _ = k * (k + 1) + 1 * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
      _ = (k + 1) * (k + 1) := (nat_add_mul k 1 (k + 1)).symm

private theorem three_mul_sumOddSq_cleared (m : Nat) :
    3 * sumOddSq m + m = 4 * m * m * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change 3 * (sumOddSq k + (2 * k + 1) * (2 * k + 1)) + (k + 1) = 4 * (k + 1) * (k + 1) * (k + 1)
    rw [Nat.mul_add]
    have hL : 3 * sumOddSq k + 3 * ((2 * k + 1) * (2 * k + 1)) + (k + 1) =
        (3 * sumOddSq k + k) + (3 * ((2 * k + 1) * (2 * k + 1)) + 1) := by
      rw [Nat.add_assoc (3 * sumOddSq k), nat_add_left_comm (3 * ((2 * k + 1) * (2 * k + 1))) k 1]
      rw [← Nat.add_assoc (3 * sumOddSq k) k]
    rw [hL, ih]
    have hsq : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
      rw [nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have t1 : (2 * k) * (2 * k) = 4 * (k * k) := by
        rw [nat_mul_assoc 2 k (2 * k), nat_mul_left_comm k 2 k, ← nat_mul_assoc 2 2 (k * k)]
      have t2 : 2 * k + 2 * k = 4 * k := by
        have h4 : 4 = 2 + 2 := rfl
        rw [h4, nat_add_mul]
      rw [t1, Nat.add_assoc (4 * (k * k)) (2 * k) (2 * k + 1), ← Nat.add_assoc (2 * k) (2 * k) 1, t2]
      rw [← Nat.add_assoc (4 * (k * k)) (4 * k) 1]
    have hc : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
      have hsq2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        rw [Nat.add_assoc (k * k) k (k + 1), ← Nat.add_assoc k k 1, ← Nat.two_mul, ← Nat.add_assoc]
      rw [hsq2, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      rw [Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.mul_one]
      have h2k2 : 2 * k * k = 2 * (k * k) := nat_mul_assoc 2 k k
      have h3k2 : k * k + 2 * (k * k) = 3 * (k * k) := by
        have h3 : 3 = 1 + 2 := rfl
        rw [h3, nat_add_mul, Nat.one_mul]
      have h3k : 2 * k + k = 3 * k := by
        have h3 : 3 = 2 + 1 := rfl
        rw [h3, nat_add_mul, Nat.one_mul]
      rw [h2k2]
      calc
        ((k * k * k + k * k) + (2 * (k * k) + 2 * k)) + (k + 1)
          = k * k * k + (k * k + 2 * (k * k)) + (2 * k + k) + 1 := by
              rw [Nat.add_assoc (k * k * k) (k * k) (2 * (k * k) + 2 * k)]
              rw [← Nat.add_assoc (k * k) (2 * (k * k)) (2 * k)]
              rw [← Nat.add_assoc (k * k * k) ((k * k) + 2 * (k * k)) (2 * k)]
              rw [Nat.add_assoc _ (2 * k) (k + 1), ← Nat.add_assoc (2 * k) k 1, ← Nat.add_assoc]
        _ = k * k * k + 3 * (k * k) + 3 * k + 1 := by rw [h3k2, h3k]
    have hrhs : 4 * (k + 1) * (k + 1) * (k + 1) =
        4 * k * k * k + (12 * (k * k) + 12 * k + 4) := by
      rw [nat_mul_assoc 4 (k + 1) (k + 1), nat_mul_assoc 4 ((k + 1) * (k + 1)) (k + 1)]
      rw [hc, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have m4 : 4 * (k * k * k) = 4 * k * k * k := by
        rw [nat_mul_assoc 4 k k, nat_mul_assoc 4 (k * k) k]
      have m12a : 4 * (3 * (k * k)) = 12 * (k * k) := by rw [← nat_mul_assoc]
      have m12b : 4 * (3 * k) = 12 * k := by rw [← nat_mul_assoc]
      rw [m4, m12a, m12b, Nat.add_assoc (4 * k * k * k), Nat.add_assoc (12 * (k * k))]
      rw [Nat.add_assoc (4 * k * k * k) (12 * (k * k) + 12 * k) 4, Nat.add_assoc (12 * (k * k)) (12 * k) 4]
    have hlhs : 3 * (4 * (k * k) + 4 * k + 1) + 1 = 12 * (k * k) + 12 * k + 4 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have m12a : 3 * (4 * (k * k)) = 12 * (k * k) := by rw [← nat_mul_assoc]
      have m12b : 3 * (4 * k) = 12 * k := by rw [← nat_mul_assoc]
      rw [m12a, m12b, Nat.add_assoc (12 * (k * k) + 12 * k) 3 1]
    rw [hsq, hlhs, hrhs]

def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

def heisPairLinearSum (M : Nat) : Nat :=
  sumRangeNat M (fun a => sumRangeNat M (fun b => a + b))

def heisPairDevSqSum (M : Nat) : Int :=
  sumRangeInt M (fun a => sumRangeInt M (fun b =>
    let d : Int := Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M
    d * d))

def oddCenter (M a : Nat) : Int :=
  Int.ofNat (2 * a + 1) - Int.ofNat M

private theorem sumRangeNat_add (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun k => f k + g k) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (sumRangeNat k (fun i => f i + g i) + (f k + g k)) =
      (sumRangeNat k f + f k) + (sumRangeNat k g + g k)
    rw [ih, nat_add_4]

private theorem sumRangeNat_const (n c : Nat) : sumRangeNat n (fun _ => c) = n * c := by
  induction n with
  | zero =>
    change 0 = 0 * c
    rw [Nat.zero_mul]
  | succ k ih =>
    change sumRangeNat k (fun _ => c) + c = (k + 1) * c
    rw [ih, nat_add_mul, Nat.one_mul]

private theorem sumRangeNat_id_two_mul (M : Nat) :
    2 * sumRangeNat M (fun k => k) = M * (M - 1) := by
  induction M with
  | zero => rfl
  | succ k ih =>
    change 2 * (sumRangeNat k (fun i => i) + k) = (k + 1) * (k + 1 - 1)
    have hsub : k + 1 - 1 = k := rfl
    rw [hsub, Nat.mul_add]
    cases k with
    | zero => rfl
    | succ k' =>
      have hk : k' + 1 - 1 = k' := rfl
      rw [ih, hk, Nat.two_mul (k' + 1)]
      calc
        (k' + 1) * k' + ((k' + 1) + (k' + 1))
          = ((k' + 1) * k' + (k' + 1)) + (k' + 1) := (Nat.add_assoc ((k' + 1) * k') (k' + 1) (k' + 1)).symm
        _ = ((k' + 1) * k' + (k' + 1) * 1) + (k' + 1) := by rw [Nat.mul_one]
        _ = (k' + 1) * (k' + 1) + 1 * (k' + 1) := by rw [← Nat.mul_add, Nat.one_mul]
        _ = (k' + 1 + 1) * (k' + 1) := (nat_add_mul (k' + 1) 1 (k' + 1)).symm

private theorem heisPairLinearSum_eq (M : Nat) :
    heisPairLinearSum M = M * M * (M - 1) := by
  unfold heisPairLinearSum
  have hinner : ∀ a : Nat, sumRangeNat M (fun b => a + b) = M * a + sumRangeNat M (fun b => b) := by
    intro a
    rw [sumRangeNat_add, sumRangeNat_const]
  have hcongr : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, f i = g i) → sumRangeNat n f = sumRangeNat n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ m ihm =>
      change sumRangeNat m f + f m = sumRangeNat m g + g m
      rw [ihm, hfg m]
  have hmul : ∀ (n c : Nat) (f : Nat → Nat), sumRangeNat n (fun i => c * f i) = c * sumRangeNat n f := by
    intro n c f
    induction n with
    | zero =>
      change 0 = c * 0
      rw [Nat.mul_zero]
    | succ m ihm =>
      change sumRangeNat m (fun i => c * f i) + c * f m = c * (sumRangeNat m f + f m)
      rw [ihm, Nat.mul_add]
  rw [hcongr M _ _ hinner, sumRangeNat_add, hmul, sumRangeNat_const]
  rw [← Nat.mul_add, ← Nat.two_mul (sumRangeNat M (fun a => a)), sumRangeNat_id_two_mul]
  rw [nat_mul_assoc]

private theorem sumRangeNat_odd (M : Nat) : sumRangeNat M (fun k => 2 * k + 1) = sumOdd M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    change sumRangeNat k (fun i => 2 * i + 1) + (2 * k + 1) = sumOdd k + (2 * k + 1)
    rw [ih]

private theorem sumRangeNat_oddSq (M : Nat) : sumRangeNat M (fun k => (2 * k + 1) * (2 * k + 1)) = sumOddSq M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    change sumRangeNat k (fun i => (2 * i + 1) * (2 * i + 1)) + (2 * k + 1) * (2 * k + 1) =
      sumOddSq k + (2 * k + 1) * (2 * k + 1)
    rw [ih]

private theorem sumRangeInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i : Nat, f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeInt k f + f k = sumRangeInt k g + g k
    rw [ih, h k]

private theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k + g k) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeInt k (fun i => f i + g i) + (f k + g k) = (sumRangeInt k f + f k) + (sumRangeInt k g + g k)
    rw [ih, int_add_4]

private theorem sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun k => f k - g k) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeInt k (fun i => f i - g i) + (f k - g k) = (sumRangeInt k f + f k) - (sumRangeInt k g + g k)
    rw [ih, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]

private theorem sumRangeInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun k => c * f k) = c * sumRangeInt n f := by
  induction n with
  | zero =>
    change 0 = c * 0
    rw [Int.mul_zero]
  | succ k ih =>
    change sumRangeInt k (fun i => c * f i) + c * f k = c * (sumRangeInt k f + f k)
    rw [ih, int_mul_add]

private theorem sumRangeInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRangeInt n (fun k => f k * c) = sumRangeInt n f * c := by
  rw [sumRangeInt_congr n _ (fun k => c * f k) (fun k => int_mul_comm (f k) c)]
  rw [sumRangeInt_mul_left, int_mul_comm]

private theorem sumRangeInt_const (n : Nat) (c : Int) :
    sumRangeInt n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero =>
    change 0 = (0 : Int) * c
    rw [int_zero_mul]
  | succ k ih =>
    change sumRangeInt k (fun _ => c) + c = Int.ofNat (k + 1) * c
    rw [ih, int_ofNat_succ_mul]

private theorem sumRangeInt_ofNat (n : Nat) (f : Nat → Nat) :
    sumRangeInt n (fun k => Int.ofNat (f k)) = Int.ofNat (sumRangeNat n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumRangeInt k (fun i => Int.ofNat (f i)) + Int.ofNat (f k) = Int.ofNat (sumRangeNat k f + f k)
    rw [ih]; rfl

private theorem int_two_mul_cancel {x y : Int} (h : 2 * x = 2 * y) : x = y := by
  have hz : (2 : Int) * (x - y) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  have hd : x - y = 0 := by
    cases hxy : x - y with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ m' =>
        rw [hxy] at hz
        change Int.ofNat (2 * (m' + 1)) = 0 at hz
        have h0 : 2 * (m' + 1) = 0 := Int.ofNat.inj hz
        rw [Nat.mul_add, Nat.mul_one] at h0
        cases h0
    | negSucc m' =>
      rw [hxy] at hz
      have hneg : Int.negSucc m' = -Int.ofNat (m' + 1) := rfl
      rw [hneg, int_mul_neg] at hz
      change -Int.ofNat (2 * (m' + 1)) = 0 at hz
      have hpos : Int.ofNat (2 * (m' + 1)) = 0 := by
        calc
          Int.ofNat (2 * (m' + 1)) = -(-Int.ofNat (2 * (m' + 1))) := rfl
          _ = -(0 : Int) := by rw [hz]
          _ = 0 := rfl
      have h0 : 2 * (m' + 1) = 0 := Int.ofNat.inj hpos
      rw [Nat.mul_add, Nat.mul_one] at h0
      cases h0
  exact int_eq_of_sub_eq_zero hd

private theorem sumRangeInt_oddCenter_zero (M : Nat) : sumRangeInt M (oddCenter M) = 0 := by
  have h1 : sumRangeInt M (oddCenter M) =
      sumRangeInt M (fun a => Int.ofNat (2 * a + 1)) - sumRangeInt M (fun _ => Int.ofNat M) :=
    sumRangeInt_sub M (fun a => Int.ofNat (2 * a + 1)) (fun _ => Int.ofNat M)
  rw [h1, sumRangeInt_ofNat, sumRangeNat_odd, sumOdd_eq_sq_clean, sumRangeInt_const]
  exact int_sub_self (Int.ofNat (M * M))

private theorem sumRangeInt_oddCenter_sq (M : Nat) :
    3 * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) = Int.ofNat (M * M * M) - Int.ofNat M := by
  have hsq : ∀ a : Nat, oddCenter M a * oddCenter M a =
      Int.ofNat ((2 * a + 1) * (2 * a + 1)) - 2 * Int.ofNat M * Int.ofNat (2 * a + 1) + Int.ofNat (M * M) := by
    intro a
    unfold oddCenter
    let u : Int := Int.ofNat (2 * a + 1)
    let v : Int := Int.ofNat M
    change (u - v) * (u - v) = u * u - 2 * v * u + v * v
    rw [int_sub_eq_add_neg, int_add_mul, int_mul_add, int_mul_add, int_neg_mul, int_mul_neg, int_neg_mul, int_mul_neg]
    have hneg_neg : -(-(v * v)) = v * v := by
      have hp : -(v * v) + v * v = 0 := int_add_left_neg (v * v)
      have hm : -(v * v) + -(-(v * v)) = 0 := int_add_right_neg (-(v * v))
      have := int_eq_sub_of_add_eq hp
      -- simpler: v * v is Int.ofNat (M * M)
      cases (v * v) with
      | ofNat n => cases n <;> rfl
      | negSucc _ => rfl
    rw [hneg_neg, int_mul_comm u v]
    have h2 : -(v * u) + -(v * u) = -(2 * v * u) := by
      have htwo : (2 : Int) * v * u = v * u + v * u := by
        have h21 : (2 : Int) = 1 + 1 := rfl
        rw [h21, int_add_mul, Int.one_mul, int_add_mul]
      rw [htwo, int_neg_add]
    rw [int_add_assoc (u * u) (-(v * u)) (-(v * u) + v * v), ← int_add_assoc (-(v * u)) (-(v * u)) (v * v), h2]
    rw [← int_add_assoc (u * u) (-(2 * v * u)) (v * v), ← int_sub_eq_add_neg]
  rw [sumRangeInt_congr M _ _ hsq, sumRangeInt_add, sumRangeInt_sub]
  rw [sumRangeInt_ofNat, sumRangeNat_oddSq, sumRangeInt_mul_left, sumRangeInt_ofNat, sumRangeNat_odd]
  rw [sumRangeInt_const]
  have hm3 : Int.ofNat M * Int.ofNat (M * M) = Int.ofNat (M * M * M) := by
    change Int.ofNat (M * (M * M)) = Int.ofNat (M * M * M)
    rw [nat_mul_assoc]
  rw [hm3]
  -- now matches original Theorem 13 RHS directly!
  rw [int_mul_add, int_mul_sub]
  have h3 : 3 * sumOddSq M + M = 4 * M * M * M := three_mul_sumOddSq_cleared M
  have h3a : 3 * sumOddSq M + M = 4 * (M * M * M) := by
    rw [h3, nat_mul_assoc 4 M M, nat_mul_assoc 4 (M * M) M, nat_mul_assoc M M M]
  have h3i : 3 * Int.ofNat (sumOddSq M) + Int.ofNat M = 4 * Int.ofNat (M * M * M) :=
    congrArg Int.ofNat h3a
  rw [sumOdd_eq_sq_clean M]
  have h6r : 3 * (2 * Int.ofNat M * Int.ofNat (M * M)) = 6 * Int.ofNat (M * M * M) := by
    have h32 : (3 : Int) * 2 = 6 := rfl
    rw [← int_mul_assoc 3 (2 * Int.ofNat M) (Int.ofNat (M * M)), ← int_mul_assoc 3 2 (Int.ofNat M), h32]
    rw [int_mul_assoc 6 (Int.ofNat M) (Int.ofNat (M * M)), hm3]
  rw [h6r]
  have hsub : 3 * Int.ofNat (sumOddSq M) = 4 * Int.ofNat (M * M * M) - Int.ofNat M :=
    int_eq_sub_of_add_eq h3i
  have h4eq : 4 * Int.ofNat (M * M * M) = Int.ofNat (M * M * M) + 3 * Int.ofNat (M * M * M) := by
    have h4 : (4 : Int) = 1 + 3 := rfl
    rw [h4, int_add_mul, Int.one_mul]
  have h6eq : 6 * Int.ofNat (M * M * M) = 3 * Int.ofNat (M * M * M) + 3 * Int.ofNat (M * M * M) := by
    have h6 : (6 : Int) = 3 + 3 := rfl
    rw [h6, int_add_mul]
  rw [hsub, h4eq, h6eq, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
  let X : Int := Int.ofNat (M * M * M)
  let T : Int := 3 * X
  change (X + T + -Int.ofNat M + (-T + -T)) + T = X + -Int.ofNat M
  rw [int_add_assoc (X + T + -Int.ofNat M) (-T + -T) T]
  rw [int_add_assoc (-T) (-T) T, int_add_left_neg, int_add_zero]
  rw [int_add_assoc (X + T) (-Int.ofNat M) (-T), int_add_comm (-Int.ofNat M) (-T)]
  rw [← int_add_assoc (X + T) (-T) (-Int.ofNat M)]
  rw [int_add_assoc X T (-T), int_add_right_neg, int_add_zero]

private theorem heisPairDevSqSum_exact (M : Nat) :
    6 * heisPairDevSqSum M = Int.ofNat (M * M) * (Int.ofNat (M * M) - 1) := by
  have hd : ∀ a b : Nat, 4 * ((Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M) *
      (Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M)) =
      oddCenter M a * oddCenter M a + 2 * oddCenter M a * oddCenter M b + oddCenter M b * oddCenter M b := by
    intro a b
    let d : Int := Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M
    have h2d : 2 * d = oddCenter M a + oddCenter M b := by
      unfold oddCenter
      have h2a : 2 * Int.ofNat a = Int.ofNat (2 * a) := rfl
      have h2b : 2 * Int.ofNat b = Int.ofNat (2 * b) := rfl
      change 2 * (Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M) =
        (Int.ofNat (2 * a + 1) - Int.ofNat M) + (Int.ofNat (2 * b + 1) - Int.ofNat M)
      rw [int_mul_sub, int_mul_add, int_mul_add, int_mul_one]
      have h21 : (2 : Int) * Int.ofNat M = Int.ofNat M + Int.ofNat M := by
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, int_add_mul, Int.one_mul]
      rw [h2a, h2b, h21, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
      have h2a1 : Int.ofNat (2 * a + 1) = Int.ofNat (2 * a) + 1 := rfl
      have h2b1 : Int.ofNat (2 * b + 1) = Int.ofNat (2 * b) + 1 := rfl
      rw [h2a1, h2b1]
      have h2_11 : (2 : Int) = 1 + 1 := rfl
      rw [h2_11]
      rw [int_add_4 (Int.ofNat (2 * a) + 1) (-Int.ofNat M) (Int.ofNat (2 * b) + 1) (-Int.ofNat M)]
      rw [int_add_4 (Int.ofNat (2 * a)) 1 (Int.ofNat (2 * b)) 1]
    have h4 : 4 * (d * d) = (2 * d) * (2 * d) := by
      have hx : (2 * d) * (2 * d) = (2 * 2) * (d * d) := by
        rw [int_mul_assoc 2 d (2 * d), int_mul_left_comm d 2 d, ← int_mul_assoc 2 2 (d * d)]
      exact hx.symm
    rw [h4, h2d]
    let x := oddCenter M a
    let y := oddCenter M b
    change (x + y) * (x + y) = x * x + 2 * x * y + y * y
    rw [int_add_mul, int_mul_add, int_mul_add, int_mul_comm y x]
    have h2xy : 2 * x * y = x * y + x * y := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, int_add_mul, Int.one_mul, int_add_mul]
    rw [h2xy, int_add_assoc (x * x) (x * y) (x * y + y * y), ← int_add_assoc (x * y) (x * y) (y * y), ← int_add_assoc (x * x) (x * y + x * y) (y * y)]
  have h4sum : 4 * heisPairDevSqSum M =
      2 * Int.ofNat M * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) := by
    unfold heisPairDevSqSum
    rw [← sumRangeInt_mul_left]
    have hinner : ∀ a : Nat,
        4 * sumRangeInt M (fun b => (Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M) *
          (Int.ofNat a + Int.ofNat b + 1 - Int.ofNat M)) =
        Int.ofNat M * (oddCenter M a * oddCenter M a) +
          sumRangeInt M (fun b => oddCenter M b * oddCenter M b) := by
      intro a
      rw [← sumRangeInt_mul_left]
      rw [sumRangeInt_congr M _ _ (hd a)]
      rw [sumRangeInt_add, sumRangeInt_add, sumRangeInt_const, sumRangeInt_mul_left]
      rw [sumRangeInt_oddCenter_zero M, Int.mul_zero, int_add_zero]
    rw [sumRangeInt_congr M _ _ hinner, sumRangeInt_add, sumRangeInt_mul_left, sumRangeInt_const]
    have h2m : 2 * Int.ofNat M * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) =
        Int.ofNat M * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) +
        Int.ofNat M * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, int_add_mul, Int.one_mul, int_add_mul]
    rw [h2m]
  have h12 : 12 * heisPairDevSqSum M = 2 * (Int.ofNat (M * M) * (Int.ofNat (M * M) - 1)) := by
    have h34 : (12 : Int) * heisPairDevSqSum M = 3 * (4 * heisPairDevSqSum M) := by
      have h12_eq : (12 : Int) = 3 * 4 := rfl
      rw [h12_eq, int_mul_assoc]
    rw [h34, h4sum]
    have hre : 3 * (2 * Int.ofNat M * sumRangeInt M (fun a => oddCenter M a * oddCenter M a)) =
        2 * (Int.ofNat M * (3 * sumRangeInt M (fun a => oddCenter M a * oddCenter M a))) := by
      let S := sumRangeInt M (fun a => oddCenter M a * oddCenter M a)
      have h32 : (3 : Int) * 2 = 2 * 3 := rfl
      calc
        3 * (2 * Int.ofNat M * S)
          = (3 * 2) * (Int.ofNat M * S) := by rw [← int_mul_assoc 3 (2 * Int.ofNat M) S, ← int_mul_assoc 3 2 (Int.ofNat M), int_mul_assoc (3 * 2) (Int.ofNat M) S]
        _ = 2 * (3 * (Int.ofNat M * S)) := by rw [h32, int_mul_assoc]
        _ = 2 * (Int.ofNat M * (3 * S)) := by rw [int_mul_left_comm 3 (Int.ofNat M) S]
    rw [hre, sumRangeInt_oddCenter_sq M]
    apply congrArg (2 * ·)
    rw [int_mul_sub, int_mul_sub, int_mul_one]
    have hm1 : Int.ofNat M * Int.ofNat (M * M * M) = Int.ofNat (M * M) * Int.ofNat (M * M) := by
      change Int.ofNat (M * (M * M * M)) = Int.ofNat ((M * M) * (M * M))
      rw [nat_mul_assoc M M M, ← nat_mul_assoc M M (M * M)]
    have hm2 : Int.ofNat M * Int.ofNat M = Int.ofNat (M * M) := rfl
    rw [hm1, hm2]
  have h26 : 12 * heisPairDevSqSum M = 2 * (6 * heisPairDevSqSum M) := by
    have h12_eq : (12 : Int) = 2 * 6 := rfl
    rw [h12_eq, int_mul_assoc]
  rw [h26] at h12
  exact int_two_mul_cancel h12

theorem heisenberg_pair_variance_cleared_universal :
    (∀ M : Nat,
      (1 ≤ M → heisPairLinearSum M = M * M * (M - 1)) ∧
      (6 * heisPairDevSqSum M = Int.ofNat (M * M) * (Int.ofNat (M * M) - 1)) ∧
      (sumRangeInt M (oddCenter M) = 0) ∧
      (3 * sumRangeInt M (fun a => oddCenter M a * oddCenter M a) = Int.ofNat (M * M * M) - Int.ofNat M)) ∧
    (heisDiam29 = heisDist heisMod2 (2 * heisRankD14 * (heisMod2 - 1)) (heisRankD14 * (heisMod2 - 1) * (heisMod2 - 1)) (heisMod2 - 1)) ∧
    (heisDiam42 = heisDist heisMod4 (2 * heisRankD7 * (heisMod4 - 1)) (heisRankD7 * (heisMod4 - 1) * (heisMod4 - 1)) (heisMod4 - 1)) := by
  refine ⟨?_, by decide, by decide⟩
  intro M
  exact ⟨fun _ => heisPairLinearSum_eq M, heisPairDevSqSum_exact M,
    sumRangeInt_oddCenter_zero M, sumRangeInt_oddCenter_sq M⟩

-- 2.4 rank-two-prime-power (arXiv:2606.18234v5 Conjecture 1.1(ii))
inductive IsSubseq {α : Type} : List α → List α → Prop where
  | nil : IsSubseq [] []
  | skip (x : α) {xs ys : List α} : IsSubseq xs ys → IsSubseq xs (x :: ys)
  | take (x : α) {xs ys : List α} : IsSubseq xs ys → IsSubseq (x :: xs) (x :: ys)

def pairSum : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | (x, y) :: rest =>
    let r := pairSum rest
    (x + r.1, y + r.2)

def IsLiftedZeroSum (q : Nat) (sub : List (Int × Int)) : Prop :=
  sub ≠ [] ∧
  (q : Int) ∣ (pairSum sub).1 ∧
  (q : Int) ∣ (pairSum sub).2 ∧
  ¬ ((q : Int) * (q : Int) ∣ (pairSum sub).1 ∧ (q : Int) * (q : Int) ∣ (pairSum sub).2)

def rankTwoTightSeq (q : Nat) : List (Int × Int) :=
  repList (q - 1) (1, 0) ++ repList (q - 1) (-1, 0) ++
  repList (q - 1) (0, 1) ++ repList (q - 1) (0, -1)

private theorem nat_diff_div_lt_eq {q a b : Nat} (ha : a < q) (hb : b < q)
    (hdvd : (q : Int) ∣ (Int.ofNat a - Int.ofNat b)) : a = b := by
  rcases hdvd with ⟨k, hk⟩
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change Int.ofNat a - Int.ofNat b = Int.ofNat q * 0 at hk
      rw [Int.mul_zero] at hk
      exact Int.ofNat.inj (int_eq_of_sub_eq_zero hk)
    | succ m' =>
      have hge : q ≤ q * (m' + 1) := by
        have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
        have := Nat.mul_le_mul_left q hm1
        rw [Nat.mul_one] at this
        exact this
      have hab : Int.ofNat a = Int.ofNat b + Int.ofNat q * Int.ofNat (m' + 1) := by
        have hk' : Int.ofNat a - Int.ofNat b = Int.ofNat q * Int.ofNat (m' + 1) := hk
        have h1 := int_eq_add_of_sub_eq hk'
        rw [h1, int_add_comm]
      have hab_nat : a = b + q * (m' + 1) := by
        have hcast : Int.ofNat a = Int.ofNat (b + q * (m' + 1)) := hab
        exact Int.ofNat.inj hcast
      have hqa : q ≤ a := by
        rw [hab_nat]
        exact Nat.le_trans hge (Nat.le_add_left (q * (m' + 1)) b)
      exact False.elim (Nat.not_lt_of_le hqa ha)
  | negSucc m' =>
    have hge : q ≤ q * (m' + 1) := by
      have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      have := Nat.mul_le_mul_left q hm1
      rw [Nat.mul_one] at this
      exact this
    have hneg : Int.negSucc m' = -Int.ofNat (m' + 1) := rfl
    rw [hneg, int_mul_neg] at hk
    have h1 : Int.ofNat a - Int.ofNat b = -Int.ofNat (q * (m' + 1)) := hk
    have h2 : Int.ofNat a = -Int.ofNat (q * (m' + 1)) + Int.ofNat b :=
      int_eq_add_of_sub_eq h1
    have h3 : Int.ofNat a + Int.ofNat (q * (m' + 1)) = Int.ofNat b := by
      calc
        Int.ofNat a + Int.ofNat (q * (m' + 1))
          = (-Int.ofNat (q * (m' + 1)) + Int.ofNat b) + Int.ofNat (q * (m' + 1)) := by rw [h2]
        _ = Int.ofNat b + (-Int.ofNat (q * (m' + 1)) + Int.ofNat (q * (m' + 1))) := by
            rw [int_add_comm (-Int.ofNat (q * (m' + 1))) (Int.ofNat b), int_add_assoc]
        _ = Int.ofNat b := by rw [int_add_left_neg, int_add_zero]
    have hba_nat : b = a + q * (m' + 1) :=
      (Int.ofNat.inj (h3 : Int.ofNat (a + q * (m' + 1)) = Int.ofNat b)).symm
    have hqb : q ≤ b := by
      rw [hba_nat]
      exact Nat.le_trans hge (Nat.le_add_left (q * (m' + 1)) a)
    exact False.elim (Nat.not_lt_of_le hqb hb)

private theorem isSubseq_nil_left {α : Type} (ys : List α) : IsSubseq [] ys := by
  induction ys with
  | nil => exact IsSubseq.nil
  | cons y ys ih => exact IsSubseq.skip y ih

private theorem isSubseq_append {α : Type} {s1 l1 s2 l2 : List α}
    (h1 : IsSubseq s1 l1) (h2 : IsSubseq s2 l2) : IsSubseq (s1 ++ s2) (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | skip x _ ih => exact IsSubseq.skip x ih
  | take x _ ih => exact IsSubseq.take x ih

private theorem isSubseq_append_elim {α : Type} {sub l1 l2 : List α} (h : IsSubseq sub (l1 ++ l2)) :
    ∃ s1 s2 : List α, IsSubseq s1 l1 ∧ IsSubseq s2 l2 ∧ sub = s1 ++ s2 := by
  induction l1 generalizing sub with
  | nil =>
    exact ⟨[], sub, IsSubseq.nil, h, rfl⟩
  | cons x xs ih =>
    cases h with
    | skip _ hrest =>
      rcases ih hrest with ⟨s1, s2, hs1, hs2, hsub⟩
      exact ⟨s1, s2, IsSubseq.skip x hs1, hs2, hsub⟩
    | take _ hrest =>
      rcases ih hrest with ⟨s1, s2, hs1, hs2, hsub⟩
      exact ⟨x :: s1, s2, IsSubseq.take x hs1, hs2, by rw [hsub]; rfl⟩

private theorem pairSum_append (l1 l2 : List (Int × Int)) :
    pairSum (l1 ++ l2) = ((pairSum l1).1 + (pairSum l2).1, (pairSum l1).2 + (pairSum l2).2) := by
  induction l1 with
  | nil =>
    change pairSum l2 = (0 + (pairSum l2).1, 0 + (pairSum l2).2)
    rw [int_zero_add, int_zero_add]
  | cons p ps ih =>
    change (p.1 + (pairSum (ps ++ l2)).1, p.2 + (pairSum (ps ++ l2)).2) =
      ((p.1 + (pairSum ps).1) + (pairSum l2).1, (p.2 + (pairSum ps).2) + (pairSum l2).2)
    rw [ih, int_add_assoc, int_add_assoc]

private theorem pairSum_repList (k : Nat) (p : Int × Int) :
    pairSum (repList k p) = (Int.ofNat k * p.1, Int.ofNat k * p.2) := by
  induction k with
  | zero =>
    change (0, 0) = ((0 : Int) * p.1, (0 : Int) * p.2)
    rw [int_zero_mul, int_zero_mul]
  | succ m ih =>
    change (p.1 + (pairSum (repList m p)).1, p.2 + (pairSum (repList m p)).2) =
      (Int.ofNat (m + 1) * p.1, Int.ofNat (m + 1) * p.2)
    rw [ih, int_ofNat_succ_mul, int_ofNat_succ_mul, int_add_comm p.1, int_add_comm p.2]

private theorem isSubseq_repList_take {α : Type} (c k : Nat) (x : α) (hc : c ≤ k) :
    IsSubseq (repList c x) (repList k x) := by
  induction k generalizing c with
  | zero =>
    rw [Nat.le_zero.mp hc]
    exact IsSubseq.nil
  | succ m ih =>
    cases c with
    | zero => exact isSubseq_nil_left (repList (m + 1) x)
    | succ c' => exact IsSubseq.take x (ih c' (Nat.le_of_succ_le_succ hc))

private theorem isSubseq_repList_elim (k : Nat) (p : Int × Int) (sub : List (Int × Int))
    (h : IsSubseq sub (repList k p)) :
    ∃ c : Nat, c ≤ k ∧ pairSum sub = (Int.ofNat c * p.1, Int.ofNat c * p.2) := by
  induction k generalizing sub with
  | zero =>
    cases h
    exact ⟨0, Nat.le_refl 0, by change (0, 0) = ((0 : Int) * p.1, (0 : Int) * p.2); rw [int_zero_mul, int_zero_mul]⟩
  | succ m ih =>
    cases h with
    | skip _ hrest =>
      rcases ih sub hrest with ⟨c, hc, hp⟩
      exact ⟨c, Nat.le_trans hc (Nat.le_succ m), hp⟩
    | take _ hrest =>
      rcases ih _ hrest with ⟨c, hc, hp⟩
      refine ⟨c + 1, Nat.succ_le_succ hc, ?_⟩
      change (p.1 + (pairSum _).1, p.2 + (pairSum _).2) = (Int.ofNat (c + 1) * p.1, Int.ofNat (c + 1) * p.2)
      rw [hp, int_ofNat_succ_mul, int_ofNat_succ_mul, int_add_comm p.1, int_add_comm p.2]

private theorem int_sub_zero (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg, int_neg_zero, int_add_zero]

private theorem int_dvd_sub {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) : d ∣ (a - b) := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  refine ⟨ka - kb, ?_⟩
  rw [hka, hkb, int_mul_sub]

private theorem intModEuc_lt (x : Int) {m : Nat} (hm : 0 < m) : intModEuc x m < m := by
  cases x with
  | ofNat k => exact eucMod_lt m hm k
  | negSucc k => exact eucMod_lt m hm _

private theorem intModEuc_dvd_sub (x : Int) {m : Nat} (hm : 0 < m) :
    (m : Int) ∣ (x - Int.ofNat (intModEuc x m)) := by
  cases x with
  | ofNat k =>
    refine ⟨Int.ofNat (eucDiv m k), ?_⟩
    have hdiv : m * eucDiv m k + eucMod m k = k := (eucDivMod_eq m hm k).symm
    change Int.ofNat k - Int.ofNat (eucMod m k) = Int.ofNat (m * eucDiv m k)
    have hcast : Int.ofNat (m * eucDiv m k) + Int.ofNat (eucMod m k) = Int.ofNat k := by
      change Int.ofNat (m * eucDiv m k + eucMod m k) = Int.ofNat k
      rw [hdiv]
    exact (int_eq_sub_of_add_eq hcast).symm
  | negSucc k =>
    let t := eucMod m (k + 1)
    have ht_lt : t < m := eucMod_lt m hm (k + 1)
    have hdiv : m * eucDiv m (k + 1) + t = k + 1 := (eucDivMod_eq m hm (k + 1)).symm
    cases ht0 : (t == 0) with
    | true =>
      have ht_eq : t = 0 := Nat.eq_of_beq_eq_true ht0
      have hmod : intModEuc (Int.negSucc k) m = 0 := by
        change eucMod m (m - t) = 0
        rw [ht_eq, Nat.sub_zero, eucMod_self m hm]
      rw [hmod]
      refine ⟨-Int.ofNat (eucDiv m (k + 1)), ?_⟩
      have hk1 : m * eucDiv m (k + 1) = k + 1 := by
        calc
          m * eucDiv m (k + 1) = m * eucDiv m (k + 1) + 0 := (Nat.add_zero _).symm
          _ = m * eucDiv m (k + 1) + t := by rw [ht_eq]
          _ = k + 1 := hdiv
      have hneg : Int.negSucc k = -Int.ofNat (k + 1) := rfl
      change Int.negSucc k - 0 = Int.ofNat m * -Int.ofNat (eucDiv m (k + 1))
      rw [int_sub_zero, hneg, int_mul_neg]
      change -Int.ofNat (k + 1) = -Int.ofNat (m * eucDiv m (k + 1))
      rw [hk1]
    | false =>
      have ht_ne : t ≠ 0 := nat_ne_of_beq_false ht0
      have ht_pos : 0 < t := Nat.zero_lt_of_ne_zero ht_ne
      have hmt_lt : m - t < m := Nat.sub_lt hm ht_pos
      have hmod : intModEuc (Int.negSucc k) m = m - t := by
        change eucMod m (m - t) = m - t
        exact eucMod_of_lt m hm hmt_lt
      rw [hmod]
      refine ⟨-Int.ofNat (eucDiv m (k + 1) + 1), ?_⟩
      have hneg : Int.negSucc k = -Int.ofNat (k + 1) := rfl
      have hsum : (k + 1) + (m - t) = m * (eucDiv m (k + 1) + 1) := by
        calc
          (k + 1) + (m - t) = (m * eucDiv m (k + 1) + t) + (m - t) := congrArg (· + (m - t)) hdiv.symm
          _ = m * eucDiv m (k + 1) + (t + (m - t)) := Nat.add_assoc _ _ _
          _ = m * eucDiv m (k + 1) + m := by rw [Nat.add_comm t (m - t), nat_sub_add_cancel (Nat.le_of_lt ht_lt)]
          _ = m * (eucDiv m (k + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [hneg, int_sub_eq_add_neg, ← int_neg_add, int_mul_neg]
      have hcast : Int.ofNat (k + 1) + Int.ofNat (m - t) = Int.ofNat (m * (eucDiv m (k + 1) + 1)) := by
        change Int.ofNat ((k + 1) + (m - t)) = Int.ofNat (m * (eucDiv m (k + 1) + 1))
        rw [hsum]
      rw [hcast]; rfl

private theorem intModEuc_dvd_add (x : Int) {m : Nat} (hm : 0 < m) :
    (m : Int) ∣ (x + Int.ofNat (m - intModEuc x m)) := by
  rcases intModEuc_dvd_sub x hm with ⟨k, hk⟩
  refine ⟨k + 1, ?_⟩
  have hr : intModEuc x m < m := intModEuc_lt x hm
  have h1 : x = Int.ofNat m * k + Int.ofNat (intModEuc x m) := int_eq_add_of_sub_eq hk
  have hr_eq : Int.ofNat (intModEuc x m) + Int.ofNat (m - intModEuc x m) = Int.ofNat m := by
    change Int.ofNat (intModEuc x m + (m - intModEuc x m)) = Int.ofNat m
    rw [Nat.add_comm (intModEuc x m), nat_sub_add_cancel (Nat.le_of_lt hr)]
  calc
    x + Int.ofNat (m - intModEuc x m)
      = (Int.ofNat m * k + Int.ofNat (intModEuc x m)) + Int.ofNat (m - intModEuc x m) := congrArg (· + Int.ofNat (m - intModEuc x m)) h1
    _ = Int.ofNat m * k + (Int.ofNat (intModEuc x m) + Int.ofNat (m - intModEuc x m)) := int_add_assoc _ _ _
    _ = Int.ofNat m * k + Int.ofNat m := by rw [hr_eq]
    _ = Int.ofNat m * (k + 1) := by rw [int_mul_add, int_mul_one]

private theorem intDvdBool_true {m : Nat} {x : Int} (hm : 0 < m) (h : intDvdBool m x = true) :
    (m : Int) ∣ x := by
  have heq : intModEuc x m = 0 := Nat.eq_of_beq_eq_true h
  have hd := intModEuc_dvd_sub x hm
  rw [heq] at hd
  change (m : Int) ∣ (x - 0) at hd
  rw [int_sub_zero] at hd
  exact hd

private theorem intDvdBool_false {m : Nat} {x : Int} (hm : 0 < m) (h : intDvdBool m x = false) :
    ¬ ((m : Int) ∣ x) := by
  intro hdvd
  have hsub := intModEuc_dvd_sub x hm
  have hr_dvd : (m : Int) ∣ (x - (x - Int.ofNat (intModEuc x m))) := int_dvd_sub hdvd hsub
  have hdiff : x - (x - Int.ofNat (intModEuc x m)) = Int.ofNat (intModEuc x m) - Int.ofNat 0 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
    have hneg_neg : -(-Int.ofNat (intModEuc x m)) = Int.ofNat (intModEuc x m) := by
      cases intModEuc x m <;> rfl
    rw [hneg_neg, int_add_left_comm x (-x), ← int_add_assoc, int_add_left_neg, int_zero_add]
    change Int.ofNat (intModEuc x m) = Int.ofNat (intModEuc x m) - 0
    rw [int_sub_zero]
  rw [hdiff] at hr_dvd
  have hr0 : intModEuc x m = 0 := nat_diff_div_lt_eq (intModEuc_lt x hm) hm hr_dvd
  have htrue : intDvdBool m x = true := by
    change (intModEuc x m == 0) = true
    rw [hr0]; rfl
  rw [htrue] at h
  cases h

private theorem not_qsq_dvd_q (q : Nat) (hq : 2 ≤ q) : ¬ ((q : Int) * (q : Int) ∣ (q : Int)) := by
  intro ⟨k, hk⟩
  cases k with
  | ofNat m =>
    cases m with
    | zero =>
      change (q : Int) = Int.ofNat (q * q) * 0 at hk
      rw [Int.mul_zero] at hk
      have hq0 : q = 0 := Int.ofNat.inj hk
      rw [hq0] at hq
      cases hq
    | succ m' =>
      have hq_eq : q = (q * q) * (m' + 1) := Int.ofNat.inj hk
      have hle : q * q ≤ (q * q) * (m' + 1) := by
        have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
        have := Nat.mul_le_mul_left (q * q) hm1
        rw [Nat.mul_one] at this
        exact this
      have hqq : q * q ≤ q := by
        calc
          q * q ≤ (q * q) * (m' + 1) := hle
          _ = q := hq_eq.symm
      have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      have h2q_le : 2 * q ≤ q := Nat.le_trans h2q hqq
      rw [Nat.two_mul] at h2q_le
      have hq0 : q = 0 := by
        have := Nat.sub_le_sub_right h2q_le q
        rw [nat_add_sub_cancel_left, Nat.sub_self] at this
        exact Nat.le_zero.mp this
      rw [hq0] at hq
      cases hq
  | negSucc m' =>
    have hneg : Int.negSucc m' = -Int.ofNat (m' + 1) := rfl
    rw [hneg, int_mul_neg] at hk
    change Int.ofNat q = -Int.ofNat ((q * q) * (m' + 1)) at hk
    have hpos : Int.ofNat q + Int.ofNat ((q * q) * (m' + 1)) = 0 := by
      rw [hk, int_add_left_neg]
    have h0 : q + (q * q) * (m' + 1) = 0 := Int.ofNat.inj hpos
    have hq0 : q = 0 := Nat.le_zero.mp (Nat.le_trans (Nat.le_add_right q _) (Nat.le_of_eq h0))
    rw [hq0] at hq
    cases hq

private theorem rankTwoTightSeq_no_lifted (q : Nat) (hq : 1 ≤ q)
    (sub : List (Int × Int)) (hsub : IsSubseq sub (rankTwoTightSeq q)) :
    ¬ IsLiftedZeroSum q sub := by
  unfold rankTwoTightSeq at hsub
  rcases isSubseq_append_elim hsub with ⟨s123, s4, h123, hs4, heq1⟩
  rcases isSubseq_append_elim h123 with ⟨s12, s3, h12, hs3, heq2⟩
  rcases isSubseq_append_elim h12 with ⟨s1, s2, hs1, hs2, heq3⟩
  rcases isSubseq_repList_elim (q - 1) (1, 0) s1 hs1 with ⟨c1, hc1, hp1⟩
  rcases isSubseq_repList_elim (q - 1) (-1, 0) s2 hs2 with ⟨c2, hc2, hp2⟩
  rcases isSubseq_repList_elim (q - 1) (0, 1) s3 hs3 with ⟨d1, hd1, hp3⟩
  rcases isSubseq_repList_elim (q - 1) (0, -1) s4 hs4 with ⟨d2, hd2, hp4⟩
  have hp1' : pairSum s1 = (Int.ofNat c1, 0) := by
    rw [hp1]
    change (Int.ofNat c1 * 1, Int.ofNat c1 * 0) = (Int.ofNat c1, 0)
    rw [int_mul_one, Int.mul_zero]
  have hp2' : pairSum s2 = (-Int.ofNat c2, 0) := by
    rw [hp2]
    change (Int.ofNat c2 * (-1), Int.ofNat c2 * 0) = (-Int.ofNat c2, 0)
    rw [int_mul_neg, int_mul_one, Int.mul_zero]
  have hp3' : pairSum s3 = (0, Int.ofNat d1) := by
    rw [hp3]
    change (Int.ofNat d1 * 0, Int.ofNat d1 * 1) = (0, Int.ofNat d1)
    rw [Int.mul_zero, int_mul_one]
  have hp4' : pairSum s4 = (0, -Int.ofNat d2) := by
    rw [hp4]
    change (Int.ofNat d2 * 0, Int.ofNat d2 * (-1)) = (0, -Int.ofNat d2)
    rw [Int.mul_zero, int_mul_neg, int_mul_one]
  have hsum : pairSum sub = (Int.ofNat c1 - Int.ofNat c2, Int.ofNat d1 - Int.ofNat d2) := by
    rw [heq1, heq2, heq3, pairSum_append, pairSum_append, pairSum_append, hp1', hp2', hp3', hp4']
    change (((Int.ofNat c1 + -Int.ofNat c2) + 0) + 0, ((0 + 0) + Int.ofNat d1) + -Int.ofNat d2) =
      (Int.ofNat c1 - Int.ofNat c2, Int.ofNat d1 - Int.ofNat d2)
    rw [int_add_zero, int_add_zero, int_zero_add, int_zero_add, ← int_sub_eq_add_neg, ← int_sub_eq_add_neg]
  intro hlift
  rcases hlift with ⟨_, hqx, hqy, hnot⟩
  rw [hsum] at hqx hqy hnot
  have hc1_lt : c1 < q := Nat.lt_of_le_of_lt hc1 (Nat.sub_lt hq (Nat.zero_lt_succ 0))
  have hc2_lt : c2 < q := Nat.lt_of_le_of_lt hc2 (Nat.sub_lt hq (Nat.zero_lt_succ 0))
  have hd1_lt : d1 < q := Nat.lt_of_le_of_lt hd1 (Nat.sub_lt hq (Nat.zero_lt_succ 0))
  have hd2_lt : d2 < q := Nat.lt_of_le_of_lt hd2 (Nat.sub_lt hq (Nat.zero_lt_succ 0))
  have hceq : c1 = c2 := nat_diff_div_lt_eq hc1_lt hc2_lt hqx
  have hdeq : d1 = d2 := nat_diff_div_lt_eq hd1_lt hd2_lt hqy
  apply hnot
  rw [hceq, hdeq, int_sub_self, int_sub_self]
  exact ⟨⟨0, (Int.mul_zero ((q : Int) * (q : Int))).symm⟩, ⟨0, (Int.mul_zero ((q : Int) * (q : Int))).symm⟩⟩

private theorem build_rankTwo_ext_witness (q : Nat) (c1 c2 d1 d2 : Nat)
    (hc1 : c1 ≤ q - 1) (hc2 : c2 ≤ q - 1) (hd1 : d1 ≤ q - 1) (hd2 : d2 ≤ q - 1)
    (v : Int × Int) :
    let sub := repList c1 (1, 0) ++ repList c2 (-1, 0) ++ repList d1 (0, 1) ++ repList d2 (0, -1) ++ [v]
    IsSubseq sub (rankTwoTightSeq q ++ [v]) ∧
    sub ≠ [] ∧
    pairSum sub = (v.1 + Int.ofNat c1 - Int.ofNat c2, v.2 + Int.ofNat d1 - Int.ofNat d2) := by
  intro sub
  refine ⟨?_, ?_, ?_⟩
  · apply isSubseq_append
    · unfold rankTwoTightSeq
      apply isSubseq_append
      · apply isSubseq_append
        · apply isSubseq_append
          · exact isSubseq_repList_take c1 (q - 1) (1, 0) hc1
          · exact isSubseq_repList_take c2 (q - 1) (-1, 0) hc2
        · exact isSubseq_repList_take d1 (q - 1) (0, 1) hd1
      · exact isSubseq_repList_take d2 (q - 1) (0, -1) hd2
    · exact IsSubseq.take v IsSubseq.nil
  · intro hnil
    have hlen : sub.length = 0 := by rw [hnil]; rfl
    change (repList c1 (1, 0) ++ repList c2 (-1, 0) ++ repList d1 (0, 1) ++ repList d2 (0, -1) ++ [v]).length = 0 at hlen
    rw [list_length_append] at hlen
    change _ + 1 = 0 at hlen
    cases hlen
  · change pairSum (repList c1 (1, 0) ++ repList c2 (-1, 0) ++ repList d1 (0, 1) ++ repList d2 (0, -1) ++ [v]) =
      (v.1 + Int.ofNat c1 - Int.ofNat c2, v.2 + Int.ofNat d1 - Int.ofNat d2)
    rw [pairSum_append, pairSum_append, pairSum_append, pairSum_append]
    rw [pairSum_repList, pairSum_repList, pairSum_repList, pairSum_repList]
    have hpv : pairSum [v] = (v.1 + 0, v.2 + 0) := rfl
    rw [hpv, int_add_zero, int_add_zero]
    have hx : ((Int.ofNat c1 * 1 + Int.ofNat c2 * (-1)) + Int.ofNat d1 * 0) + Int.ofNat d2 * 0 + v.1 =
        v.1 + Int.ofNat c1 - Int.ofNat c2 := by
      rw [Int.mul_zero, Int.mul_zero, int_add_zero, int_add_zero, int_mul_one, int_mul_neg, int_mul_one]
      rw [int_add_comm (Int.ofNat c1 + -Int.ofNat c2) v.1, ← int_add_assoc, ← int_sub_eq_add_neg]
    have hy : ((Int.ofNat c1 * 0 + Int.ofNat c2 * 0) + Int.ofNat d1 * 1) + Int.ofNat d2 * (-1) + v.2 =
        v.2 + Int.ofNat d1 - Int.ofNat d2 := by
      rw [Int.mul_zero, Int.mul_zero, int_add_zero, int_zero_add, int_mul_one, int_mul_neg, int_mul_one]
      rw [int_add_comm (Int.ofNat d1 + -Int.ofNat d2) v.2, ← int_add_assoc, ← int_sub_eq_add_neg]
    rw [hx, hy]

theorem rank_two_sharp_lower_bound_universal (q : Nat) (hq : 2 ≤ q) :
    ((rankTwoTightSeq q).length = 4 * q - 4) ∧
    (∀ sub : List (Int × Int), IsSubseq sub (rankTwoTightSeq q) → ¬ IsLiftedZeroSum q sub) ∧
    (∀ v : Int × Int, ¬ ((q : Int) * (q : Int) ∣ v.1 ∧ (q : Int) * (q : Int) ∣ v.2) →
      ∃ sub : List (Int × Int), IsSubseq sub (rankTwoTightSeq q ++ [v]) ∧ IsLiftedZeroSum q sub) := by
  have hq1 : 1 ≤ q := Nat.le_trans (by decide : 1 ≤ 2) hq
  have hq0 : 0 < q := hq1
  have hqq0 : 0 < q * q := Nat.mul_pos hq0 hq0
  refine ⟨?_, rankTwoTightSeq_no_lifted q hq1, ?_⟩
  · unfold rankTwoTightSeq
    rw [list_length_append, list_length_append, list_length_append, repList_length, repList_length, repList_length, repList_length]
    have h4 : (q - 1) + (q - 1) + (q - 1) + (q - 1) = 4 * (q - 1) := by
      have h22 : 4 = 2 + 2 := rfl
      rw [h22, nat_add_mul, Nat.two_mul, Nat.add_assoc]
    have hq_succ : q = (q - 1) + 1 := (nat_sub_add_cancel hq1).symm
    calc
      (q - 1) + (q - 1) + (q - 1) + (q - 1) = 4 * (q - 1) := h4
      _ = (4 + 4 * (q - 1)) - 4 := (nat_add_sub_cancel_left 4 (4 * (q - 1))).symm
      _ = (4 * (q - 1) + 4) - 4 := by rw [Nat.add_comm 4 (4 * (q - 1))]
      _ = 4 * ((q - 1) + 1) - 4 := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * q - 4 := by rw [← hq_succ]
  · intro v hnv
    let rx := intModEuc v.1 q
    let ry := intModEuc v.2 q
    have hrx_lt : rx < q := intModEuc_lt v.1 hq0
    have hry_lt : ry < q := intModEuc_lt v.2 hq0
    have hrx_le : rx ≤ q - 1 := Nat.le_pred_of_lt hrx_lt
    have hry_le : ry ≤ q - 1 := Nat.le_pred_of_lt hry_lt
    have hqr_x_sub : (q : Int) ∣ (v.1 - Int.ofNat rx) := intModEuc_dvd_sub v.1 hq0
    have hqr_x_add : (q : Int) ∣ (v.1 + Int.ofNat (q - rx)) := intModEuc_dvd_add v.1 hq0
    have hqr_y_sub : (q : Int) ∣ (v.2 - Int.ofNat ry) := intModEuc_dvd_sub v.2 hq0
    have hqr_y_add : (q : Int) ∣ (v.2 + Int.ofNat (q - ry)) := intModEuc_dvd_add v.2 hq0
    have h0 : Int.ofNat 0 = (0 : Int) := rfl
    by_cases hrx0 : rx = 0
    · by_cases hry0 : ry = 0
      · have hw := build_rankTwo_ext_witness q 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) v
        refine ⟨_, hw.1, hw.2.1, ?_⟩
        rw [hw.2.2]
        change (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) ∣ (v.2 + 0 - 0) ∧
          ¬ ((q : Int) * (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) * (q : Int) ∣ (v.2 + 0 - 0))
        rw [int_add_zero, int_sub_zero, int_add_zero, int_sub_zero]
        rw [hrx0, h0, int_sub_zero] at hqr_x_sub
        rw [hry0, h0, int_sub_zero] at hqr_y_sub
        exact ⟨hqr_x_sub, hqr_y_sub, hnv⟩
      · have hry_pos : 0 < ry := Nat.zero_lt_of_ne_zero hry0
        have hqry_le : q - ry ≤ q - 1 := nat_sub_le_sub_left hry_pos q
        cases hdivB : intDvdBool (q * q) (v.2 + Int.ofNat (q - ry)) with
        | true =>
          have hdiv : (q : Int) * (q : Int) ∣ (v.2 + Int.ofNat (q - ry)) :=
            intDvdBool_true hqq0 hdivB
          have hnot2 : ¬ ((q : Int) * (q : Int) ∣ (v.2 - Int.ofNat ry)) := by
            intro hdiv2
            have hd := int_dvd_sub hdiv hdiv2
            have hdiff : (v.2 + Int.ofNat (q - ry)) - (v.2 - Int.ofNat ry) = Int.ofNat q := by
              rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
              have hneg_neg : -(-Int.ofNat ry) = Int.ofNat ry := by
                cases ry <;> rfl
              rw [hneg_neg, int_add_4 v.2 (Int.ofNat (q - ry)) (-v.2) (Int.ofNat ry)]
              rw [int_add_right_neg, int_zero_add]
              change Int.ofNat ((q - ry) + ry) = Int.ofNat q
              rw [nat_sub_add_cancel (Nat.le_of_lt hry_lt)]
            rw [hdiff] at hd
            exact not_qsq_dvd_q q hq hd
          have hw := build_rankTwo_ext_witness q 0 0 0 ry (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hry_le v
          refine ⟨_, hw.1, hw.2.1, ?_⟩
          rw [hw.2.2]
          change (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) ∣ (v.2 + 0 - Int.ofNat ry) ∧
            ¬ ((q : Int) * (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) * (q : Int) ∣ (v.2 + 0 - Int.ofNat ry))
          rw [int_add_zero, int_sub_zero, int_add_zero]
          rw [hrx0, h0, int_sub_zero] at hqr_x_sub
          exact ⟨hqr_x_sub, hqr_y_sub, fun h => hnot2 h.2⟩
        | false =>
          have hnot : ¬ ((q : Int) * (q : Int) ∣ (v.2 + Int.ofNat (q - ry))) :=
            intDvdBool_false hqq0 hdivB
          have hw := build_rankTwo_ext_witness q 0 0 (q - ry) 0 (Nat.zero_le _) (Nat.zero_le _) hqry_le (Nat.zero_le _) v
          refine ⟨_, hw.1, hw.2.1, ?_⟩
          rw [hw.2.2]
          change (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) ∣ (v.2 + Int.ofNat (q - ry) - 0) ∧
            ¬ ((q : Int) * (q : Int) ∣ (v.1 + 0 - 0) ∧ (q : Int) * (q : Int) ∣ (v.2 + Int.ofNat (q - ry) - 0))
          rw [int_add_zero, int_sub_zero, int_sub_zero]
          rw [hrx0, h0, int_sub_zero] at hqr_x_sub
          exact ⟨hqr_x_sub, hqr_y_add, fun h => hnot h.2⟩
    · have hrx_pos : 0 < rx := Nat.zero_lt_of_ne_zero hrx0
      have hqrx_le : q - rx ≤ q - 1 := nat_sub_le_sub_left hrx_pos q
      cases hdivB : intDvdBool (q * q) (v.1 + Int.ofNat (q - rx)) with
      | true =>
        have hdiv : (q : Int) * (q : Int) ∣ (v.1 + Int.ofNat (q - rx)) :=
          intDvdBool_true hqq0 hdivB
        have hnot2 : ¬ ((q : Int) * (q : Int) ∣ (v.1 - Int.ofNat rx)) := by
          intro hdiv2
          have hd := int_dvd_sub hdiv hdiv2
          have hdiff : (v.1 + Int.ofNat (q - rx)) - (v.1 - Int.ofNat rx) = Int.ofNat q := by
            rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add]
            have hneg_neg : -(-Int.ofNat rx) = Int.ofNat rx := by
              cases rx <;> rfl
            rw [hneg_neg, int_add_4 v.1 (Int.ofNat (q - rx)) (-v.1) (Int.ofNat rx)]
            rw [int_add_right_neg, int_zero_add]
            change Int.ofNat ((q - rx) + rx) = Int.ofNat q
            rw [nat_sub_add_cancel (Nat.le_of_lt hrx_lt)]
          rw [hdiff] at hd
          exact not_qsq_dvd_q q hq hd
        have hw := build_rankTwo_ext_witness q 0 rx 0 ry (Nat.zero_le _) hrx_le (Nat.zero_le _) hry_le v
        refine ⟨_, hw.1, hw.2.1, ?_⟩
        rw [hw.2.2]
        change (q : Int) ∣ (v.1 + 0 - Int.ofNat rx) ∧ (q : Int) ∣ (v.2 + 0 - Int.ofNat ry) ∧
          ¬ ((q : Int) * (q : Int) ∣ (v.1 + 0 - Int.ofNat rx) ∧ (q : Int) * (q : Int) ∣ (v.2 + 0 - Int.ofNat ry))
        rw [int_add_zero, int_add_zero]
        exact ⟨hqr_x_sub, hqr_y_sub, fun h => hnot2 h.1⟩
      | false =>
        have hnot : ¬ ((q : Int) * (q : Int) ∣ (v.1 + Int.ofNat (q - rx))) :=
          intDvdBool_false hqq0 hdivB
        have hw := build_rankTwo_ext_witness q (q - rx) 0 0 ry hqrx_le (Nat.zero_le _) (Nat.zero_le _) hry_le v
        refine ⟨_, hw.1, hw.2.1, ?_⟩
        rw [hw.2.2]
        change (q : Int) ∣ (v.1 + Int.ofNat (q - rx) - 0) ∧ (q : Int) ∣ (v.2 + 0 - Int.ofNat ry) ∧
          ¬ ((q : Int) * (q : Int) ∣ (v.1 + Int.ofNat (q - rx) - 0) ∧ (q : Int) * (q : Int) ∣ (v.2 + 0 - Int.ofNat ry))
        rw [int_sub_zero, int_add_zero]
        exact ⟨hqr_x_add, hqr_y_sub, fun h => hnot h.1⟩

def rankTwoQ5TightHasLiftedZeroSum : Bool :=
  (List.range 5).any (fun s1 =>
    (List.range 5).any (fun s2 =>
      (List.range 5).any (fun t1 =>
        (List.range 5).any (fun t2 =>
          (0 < s1 + s2 + t1 + t2) &&
          (intModPos (Int.ofNat s1 - Int.ofNat s2) 5 == 0) &&
          (intModPos (Int.ofNat t1 - Int.ofNat t2) 5 == 0) &&
          ((intModPos (Int.ofNat s1 - Int.ofNat s2) 25 != 0) ||
           (intModPos (Int.ofNat t1 - Int.ofNat t2) 25 != 0))))))

def q5ExtraSucceeds (dx dy : Int) : Bool :=
  (List.range 5).any (fun s1 =>
    (List.range 5).any (fun s2 =>
      (List.range 5).any (fun t1 =>
        (List.range 5).any (fun t2 =>
          let x := Int.ofNat s1 - Int.ofNat s2 + dx
          let y := Int.ofNat t1 - Int.ofNat t2 + dy
          (intModPos x 5 == 0) && (intModPos y 5 == 0) &&
          ((intModPos x 25 != 0) || (intModPos y 25 != 0))))))

theorem rank_two_q5_extension_witness :
    (rankTwoThresholdQ5 = 4 * rankTwoQ5 - 3) ∧
    (rankTwoQ5TightHasLiftedZeroSum = false) ∧
    ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (4, -6)].all
      (fun p => q5ExtraSucceeds p.1 p.2)) = true := by
  decide

-- ===========================================================================
-- Section 3: ISMI / OpenITI Classical Algebraic Heritage (6 Theorems)
-- ===========================================================================

def sumLinear : Nat → Nat
  | 0 => 0
  | n + 1 => sumLinear n + (n + 1)

private theorem sumLinear_eq_sumFirst (n : Nat) : sumLinear n = sumFirst n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumLinear k + (k + 1) = sumFirst k + (k + 1)
    rw [ih]

def sumCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubes n + (n + 1) * (n + 1) * (n + 1)

def sumFourth : Nat → Nat
  | 0 => 0
  | n + 1 => sumFourth n + (n + 1) * (n + 1) * (n + 1) * (n + 1)

def sumPrefixCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumPrefixCubes n + sumCubes (n + 1)

theorem al_karaji_sum_cubes_eq_sum_sq (n : Nat) :
    sumCubes n = sumLinear n * sumLinear n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumCubes k + (k + 1) * (k + 1) * (k + 1) = (sumLinear k + (k + 1)) * (sumLinear k + (k + 1))
    rw [ih]
    have hlin : 2 * sumLinear k = (k + 1) * k := by
      rw [sumLinear_eq_sumFirst]
      exact two_mul_sumFirst k
    have hexp : (sumLinear k + (k + 1)) * (sumLinear k + (k + 1)) =
        sumLinear k * sumLinear k + (2 * sumLinear k * (k + 1) + (k + 1) * (k + 1)) := by
      rw [nat_add_mul (sumLinear k) (k + 1) (sumLinear k + (k + 1))]
      rw [Nat.mul_add (sumLinear k) (sumLinear k) (k + 1), Nat.mul_add (k + 1) (sumLinear k) (k + 1)]
      rw [Nat.mul_comm (k + 1) (sumLinear k)]
      rw [Nat.add_assoc (sumLinear k * sumLinear k) (sumLinear k * (k + 1)) (sumLinear k * (k + 1) + (k + 1) * (k + 1))]
      rw [← Nat.add_assoc (sumLinear k * (k + 1)) (sumLinear k * (k + 1)) ((k + 1) * (k + 1))]
      rw [← Nat.two_mul (sumLinear k * (k + 1)), nat_mul_assoc 2 (sumLinear k) (k + 1)]
    rw [hexp, hlin]
    have hk3 : (k + 1) * k * (k + 1) + (k + 1) * (k + 1) = (k + 1) * (k + 1) * (k + 1) := by
      have hm1 : (k + 1) * k * (k + 1) = (k + 1) * (k + 1) * k :=
        nat_mul_right_comm (k + 1) k (k + 1)
      rw [hm1]
      calc
        (k + 1) * (k + 1) * k + (k + 1) * (k + 1)
          = (k + 1) * (k + 1) * k + (k + 1) * (k + 1) * 1 := by rw [Nat.mul_one]
        _ = (k + 1) * (k + 1) * (k + 1) := (Nat.mul_add ((k + 1) * (k + 1)) k 1).symm
    rw [hk3]

theorem al_karaji_sum_cubes_cleared_universal (n : Nat) :
    4 * sumCubes n = n * n * (n + 1) * (n + 1) := by
  rw [al_karaji_sum_cubes_eq_sum_sq]
  have hlin : 2 * sumLinear n = (n + 1) * n := by
    rw [sumLinear_eq_sumFirst]
    exact two_mul_sumFirst n
  have h4s : 4 * (sumLinear n * sumLinear n) = (2 * sumLinear n) * (2 * sumLinear n) := by
    have h22 : 4 = 2 * 2 := rfl
    rw [h22, nat_mul_4]
  have hnn : ((n + 1) * n) * ((n + 1) * n) = n * n * (n + 1) * (n + 1) := by
    rw [Nat.mul_comm (n + 1) n, nat_mul_4, nat_mul_assoc (n * n) (n + 1) (n + 1)]
  rw [h4s, hlin, hnn]

-- Al-Samaw'al Laurent polynomial multiplication over Z-indexed tables
def laurentMonoMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1, x.2 + y.2)

theorem al_samawal_laurent_monomial_index_law :
    (∀ x y z : Int × Int, laurentMonoMul (laurentMonoMul x y) z = laurentMonoMul x (laurentMonoMul y z)) ∧
    (∀ x y : Int × Int, laurentMonoMul x y = laurentMonoMul y x) ∧
    (∀ x : Int × Int, laurentMonoMul x (1, 0) = x) ∧
    (∀ m : Int, laurentMonoMul (1, m) (1, -m) = (1, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    change (x.1 * y.1 * z.1, x.2 + y.2 + z.2) = (x.1 * (y.1 * z.1), x.2 + (y.2 + z.2))
    rw [int_mul_assoc, int_add_assoc]
  · intro x y
    change (x.1 * y.1, x.2 + y.2) = (y.1 * x.1, y.2 + x.2)
    rw [int_mul_comm, int_add_comm]
  · intro x
    change (x.1 * 1, x.2 + 0) = x
    rw [int_mul_one, int_add_zero]
  · intro m
    change (1 * 1, m + -m) = (1, 0)
    rw [int_mul_one, int_add_right_neg]

def laurentEval (p : List (Int × Int)) (k : Int) : Int :=
  match p with
  | [] => 0
  | (c, e) :: rest => (if intBeq e k then c else 0) + laurentEval rest k

def laurentMulRow (a : Int) (m : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (b, n) :: rest => (a * b, m + n) :: laurentMulRow a m rest

def laurentTableMul : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | (a, m) :: rest, q => laurentMulRow a m q ++ laurentTableMul rest q

def laurentConvCoeff (p q : List (Int × Int)) (k : Int) : Int :=
  match p with
  | [] => 0
  | (a, m) :: rest =>
    a * laurentEval q (k - m) + laurentConvCoeff rest q k

private theorem laurentEval_append (p q : List (Int × Int)) (k : Int) :
    laurentEval (p ++ q) k = laurentEval p k + laurentEval q k := by
  induction p with
  | nil =>
    change laurentEval q k = 0 + laurentEval q k
    rw [int_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    change (if intBeq e k then c else 0) + laurentEval (tl ++ q) k =
      ((if intBeq e k then c else 0) + laurentEval tl k) + laurentEval q k
    rw [ih, int_add_assoc]

private theorem intBeq_shift (m n k : Int) : intBeq (m + n) k = intBeq n (k - m) := by
  cases h1 : intBeq (m + n) k with
  | true =>
    have hk : m + n = k := int_eq_of_intBeq_true h1
    have hkm : n = k - m := int_eq_sub_of_add_eq (by rw [int_add_comm]; exact hk)
    rw [hkm]
    exact (intBeq_refl (k - m)).symm
  | false =>
    cases h2 : intBeq n (k - m) with
    | true =>
      have hn : n = k - m := int_eq_of_intBeq_true h2
      have hmk : m + n = k := by
        rw [hn, int_add_comm, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]
      rw [hmk] at h1
      have htr : intBeq k k = true := intBeq_refl k
      rw [htr] at h1
      cases h1
    | false => rfl

private theorem laurentEval_mulRow (a m : Int) (q : List (Int × Int)) (k : Int) :
    laurentEval (laurentMulRow a m q) k = a * laurentEval q (k - m) := by
  induction q with
  | nil =>
    change 0 = a * 0
    rw [Int.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b, n⟩
    change (if intBeq (m + n) k then a * b else 0) + laurentEval (laurentMulRow a m tl) k =
      a * ((if intBeq n (k - m) then b else 0) + laurentEval tl (k - m))
    rw [ih, int_mul_add, intBeq_shift]
    cases hcond : intBeq n (k - m) with
    | true =>
      change a * b + a * laurentEval tl (k - m) = a * b + a * laurentEval tl (k - m)
      rfl
    | false =>
      change 0 + a * laurentEval tl (k - m) = a * 0 + a * laurentEval tl (k - m)
      rw [Int.mul_zero]

theorem al_samawal_laurent_table_mul_exact :
    (∀ (p q : List (Int × Int)) (k : Int),
      laurentEval (laurentTableMul p q) k = laurentConvCoeff p q k) ∧
    (let P : List (Int × Int) := [(2, 2), (3, 1), (4, -1)]
     let Q : List (Int × Int) := [(5, 1), (-1, -2)]
     let prod := laurentTableMul P Q
     laurentEval prod 3 = 10 ∧
     laurentEval prod 2 = 15 ∧
     laurentEval prod 0 = 18 ∧
     laurentEval prod (-1) = -3 ∧
     laurentEval prod (-3) = -4) := by
  constructor
  · intro p q k
    induction p with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, m⟩
      change laurentEval (laurentMulRow a m q ++ laurentTableMul tl q) k =
        a * laurentEval q (k - m) + laurentConvCoeff tl q k
      rw [laurentEval_append, laurentEval_mulRow, ih]
  · decide

-- Ibn al-Haytham summation-by-parts & exact sum of fourth powers (denom = 30)
theorem ibn_al_haytham_cube_to_fourth_identity (n : Nat) :
    (n + 1) * sumCubes n = sumFourth n + sumPrefixCubes n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (k + 2) * (sumCubes k + (k + 1) * (k + 1) * (k + 1)) =
      (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
      (sumPrefixCubes k + (sumCubes k + (k + 1) * (k + 1) * (k + 1)))
    have hk4 : (k + 1) * ((k + 1) * (k + 1) * (k + 1)) = (k + 1) * (k + 1) * (k + 1) * (k + 1) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc]
    calc
      (k + 2) * (sumCubes k + (k + 1) * (k + 1) * (k + 1))
        = (k + 2) * sumCubes k + (k + 2) * ((k + 1) * (k + 1) * (k + 1)) := Nat.mul_add _ _ _
      _ = ((k + 1) * sumCubes k + sumCubes k) +
          ((k + 1) * ((k + 1) * (k + 1) * (k + 1)) + (k + 1) * (k + 1) * (k + 1)) := by
            rw [nat_add_mul (k + 1) 1 (sumCubes k), Nat.one_mul]
            rw [nat_add_mul (k + 1) 1 _, Nat.one_mul]
      _ = (sumFourth k + sumPrefixCubes k) + sumCubes k +
          ((k + 1) * (k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) * (k + 1)) := by
            rw [ih, hk4]
      _ = (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
          (sumPrefixCubes k + (sumCubes k + (k + 1) * (k + 1) * (k + 1))) := by
            rw [Nat.add_assoc (sumFourth k) (sumPrefixCubes k) (sumCubes k)]
            rw [nat_add_4 (sumFourth k) (sumPrefixCubes k + sumCubes k)
              ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ((k + 1) * (k + 1) * (k + 1))]
            rw [Nat.add_assoc (sumPrefixCubes k) (sumCubes k)]

private theorem poly4_add (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 k : Nat) :
    (a4 * (k * k * k * k) + a3 * (k * k * k) + a2 * (k * k) + a1 * k + a0) +
      (b4 * (k * k * k * k) + b3 * (k * k * k) + b2 * (k * k) + b1 * k + b0) =
    (a4 + b4) * (k * k * k * k) + (a3 + b3) * (k * k * k) + (a2 + b2) * (k * k) +
      (a1 + b1) * k + (a0 + b0) := by
  let qd := k * k * k * k
  let cb := k * k * k
  let sq := k * k
  change ((((a4 * qd + a3 * cb) + a2 * sq) + a1 * k) + a0) +
      ((((b4 * qd + b3 * cb) + b2 * sq) + b1 * k) + b0) =
    ((((a4 + b4) * qd + (a3 + b3) * cb) + (a2 + b2) * sq) + (a1 + b1) * k) + (a0 + b0)
  rw [nat_add_4 _ a0 _ b0]
  rw [nat_add_4 _ (a1 * k) _ (b1 * k)]
  rw [nat_add_4 _ (a2 * sq) _ (b2 * sq)]
  rw [nat_add_4 (a4 * qd) (a3 * cb) (b4 * qd) (b3 * cb)]
  rw [← nat_add_mul a4 b4 qd, ← nat_add_mul a3 b3 cb, ← nat_add_mul a2 b2 sq, ← nat_add_mul a1 b1 k]

private theorem ibn_al_haytham_nat_cleared (n : Nat) :
    30 * sumFourth n + n * (n + 1) * (2 * n + 1) =
      3 * n * (n + 1) * (2 * n + 1) * n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 30 * (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) =
      3 * (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1)
    apply nat_add_right_cancel (m := k * (k + 1) * (2 * k + 1))
    have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hk1 : k + 1 + 1 = k + 2 := rfl
    have hL1 : (30 * (sumFourth k + (k + 1) * (k + 1) * (k + 1) * (k + 1)) +
        (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)) + k * (k + 1) * (2 * k + 1) =
        (30 * sumFourth k + k * (k + 1) * (2 * k + 1)) +
        (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) := by
      rw [h2k, hk1, Nat.mul_add 30]
      have h30 : 30 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) =
          (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))) := by
        rw [Nat.mul_comm ((k + 1) * (k + 1) * (k + 1)) (k + 1), nat_mul_left_comm 30 (k + 1)]
      have h23 : (k + 1) * (k + 2) * (2 * k + 3) = (k + 1) * ((k + 2) * (2 * k + 3)) :=
        nat_mul_assoc (k + 1) (k + 2) (2 * k + 3)
      rw [h30, h23]
      rw [nat_add_right_comm (30 * sumFourth k + (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))))
        ((k + 1) * ((k + 2) * (2 * k + 3))) (k * (k + 1) * (2 * k + 1))]
      rw [nat_add_right_comm (30 * sumFourth k) ((k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1))))
        (k * (k + 1) * (2 * k + 1))]
      rw [Nat.add_assoc (30 * sumFourth k + k * (k + 1) * (2 * k + 1))]
      rw [← Nat.mul_add (k + 1)]
    have hR1 : 3 * (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) * (k + 1) * (k + 1 + 1) +
        k * (k + 1) * (2 * k + 1) =
        (k + 1) * (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) + k * (2 * k + 1)) := by
      rw [h2k, hk1]
      have hterm1 : 3 * (k + 1) * (k + 2) * (2 * k + 3) * (k + 1) * (k + 2) =
          (k + 1) * (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3)) := by
        rw [nat_mul_right_comm (3 * (k + 1) * (k + 2) * (2 * k + 3)) (k + 1) (k + 2)]
        rw [nat_mul_right_comm (3 * (k + 1) * (k + 2)) (2 * k + 3) (k + 2)]
        rw [Nat.mul_comm (3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3)) (k + 1)]
      have hterm2 : k * (k + 1) * (2 * k + 1) = (k + 1) * (k * (2 * k + 1)) := by
        rw [Nat.mul_comm k (k + 1), nat_mul_assoc]
      rw [hterm1, hterm2, ← Nat.mul_add (k + 1)]
    rw [hL1, hR1, ih]
    have hL2 : 3 * k * (k + 1) * (2 * k + 1) * k * (k + 1) +
        (k + 1) * (30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) =
        (k + 1) * (3 * k * k * (k + 1) * (2 * k + 1) +
          30 * ((k + 1) * (k + 1) * (k + 1)) + (k + 2) * (2 * k + 3)) := by
      have h1 : 3 * k * (k + 1) * (2 * k + 1) * k * (k + 1) =
          (k + 1) * (3 * k * k * (k + 1) * (2 * k + 1)) := by
        rw [Nat.mul_comm (3 * k * (k + 1) * (2 * k + 1) * k) (k + 1)]
        apply congrArg (fun x => (k + 1) * x)
        rw [nat_mul_assoc (3 * k) (k + 1) (2 * k + 1), nat_mul_right_comm (3 * k) ((k + 1) * (2 * k + 1)) k]
        rw [nat_mul_assoc (3 * k * k) (k + 1) (2 * k + 1)]
      rw [h1, ← Nat.mul_add (k + 1), Nat.add_assoc (3 * k * k * (k + 1) * (2 * k + 1))]
    rw [hL2]
    apply congrArg (fun x => (k + 1) * x)
    have p1 : 3 * k * k * (k + 1) * (2 * k + 1) =
        6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) + 0 * k + 0 := by
      have hp : k * k * (k + 1) * (2 * k + 1) = 2 * (k * k * k * k) + 3 * (k * k * k) + k * k := by
        rw [Nat.mul_add (k * k) k 1, Nat.mul_one]
        rw [nat_add_mul (k * k * k) (k * k) (2 * k + 1)]
        rw [Nat.mul_add (k * k * k) (2 * k) 1, Nat.mul_one]
        rw [Nat.mul_add (k * k) (2 * k) 1, Nat.mul_one]
        have t1 : (k * k * k) * (2 * k) = 2 * (k * k * k * k) := by
          rw [nat_mul_left_comm (k * k * k) 2 k, nat_mul_assoc k k k]
        have t2 : (k * k) * (2 * k) = 2 * (k * k * k) := by
          rw [nat_mul_left_comm (k * k) 2 k]
        have h3 : 3 = 1 + 2 := rfl
        rw [t1, t2, h3, nat_add_mul, Nat.one_mul]
        rw [nat_add_right_comm (2 * (k * k * k * k)) (k * k * k) (2 * (k * k * k) + k * k)]
        rw [Nat.add_assoc (2 * (k * k * k * k)) (2 * (k * k * k) + k * k) (k * k * k)]
        rw [nat_add_right_comm (2 * (k * k * k)) (k * k) (k * k * k)]
        rw [Nat.add_comm (2 * (k * k * k)) (k * k * k), ← Nat.add_assoc (2 * (k * k * k * k))]
      have hre : 3 * k * k * (k + 1) * (2 * k + 1) = 3 * (k * k * (k + 1) * (2 * k + 1)) := by
        rw [nat_mul_assoc 3 k k, nat_mul_assoc 3 (k * k) (k + 1), nat_mul_assoc 3 (k * k * (k + 1)) (2 * k + 1)]
      rw [hre, hp, Nat.mul_add, Nat.mul_add]
      have m6 : 3 * (2 * (k * k * k * k)) = 6 * (k * k * k * k) := by rw [← nat_mul_assoc]
      have m9 : 3 * (3 * (k * k * k)) = 9 * (k * k * k) := by rw [← nat_mul_assoc]
      rw [m6, m9]
      change 6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) =
        6 * (k * k * k * k) + 9 * (k * k * k) + 3 * (k * k) + 0 * k + 0
      rw [Nat.zero_mul, Nat.add_zero]
    have p2 : 30 * ((k + 1) * (k + 1) * (k + 1)) =
        0 * (k * k * k * k) + 30 * (k * k * k) + 90 * (k * k) + 90 * k + 30 := by
      have hc : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
        have hsq2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          rw [Nat.add_assoc (k * k) k (k + 1), ← Nat.add_assoc k k 1, ← Nat.two_mul, ← Nat.add_assoc]
        rw [hsq2, nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        rw [Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.mul_one]
        have h2k2 : 2 * k * k = 2 * (k * k) := nat_mul_assoc 2 k k
        have h3k2 : k * k + 2 * (k * k) = 3 * (k * k) := by
          have h3 : 3 = 1 + 2 := rfl
          rw [h3, nat_add_mul, Nat.one_mul]
        have h3k : 2 * k + k = 3 * k := by
          have h3 : 3 = 2 + 1 := rfl
          rw [h3, nat_add_mul, Nat.one_mul]
        rw [h2k2]
        calc
          ((k * k * k + k * k) + (2 * (k * k) + 2 * k)) + (k + 1)
            = k * k * k + (k * k + 2 * (k * k)) + (2 * k + k) + 1 := by
                rw [Nat.add_assoc (k * k * k) (k * k) (2 * (k * k) + 2 * k)]
                rw [← Nat.add_assoc (k * k) (2 * (k * k)) (2 * k)]
                rw [← Nat.add_assoc (k * k * k) ((k * k) + 2 * (k * k)) (2 * k)]
                rw [Nat.add_assoc _ (2 * k) (k + 1), ← Nat.add_assoc (2 * k) k 1, ← Nat.add_assoc]
          _ = k * k * k + 3 * (k * k) + 3 * k + 1 := by rw [h3k2, h3k]
      rw [hc, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      have h90 : 30 * (3 * (k * k)) = 90 * (k * k) := by rw [← nat_mul_assoc]
      have h90k : 30 * (3 * k) = 90 * k := by rw [← nat_mul_assoc]
      rw [h90, h90k]
    have p3 : (k + 2) * (2 * k + 3) =
        0 * (k * k * k * k) + 0 * (k * k * k) + 2 * (k * k) + 7 * k + 6 := by
      change (k + 2) * (2 * k + 3) = ((0 * (k * k * k * k) + 0 * (k * k * k)) + 2 * (k * k)) + 7 * k + 6
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
      rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
      have t1 : k * (2 * k) = 2 * (k * k) := nat_mul_left_comm k 2 k
      have t2 : k * 3 = 3 * k := Nat.mul_comm k 3
      have t3 : 2 * (2 * k) = 4 * k := by rw [← nat_mul_assoc]
      have t4 : 2 * 3 = 6 := rfl
      have h7 : 7 = 3 + 4 := rfl
      rw [t1, t2, t3, t4, h7, nat_add_mul]
      rw [Nat.add_assoc (2 * (k * k)) (3 * k) (4 * k + 6), ← Nat.add_assoc (3 * k) (4 * k) 6]
      rw [← Nat.add_assoc (2 * (k * k)) (3 * k + 4 * k) 6]
    have p4 : 3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) =
        6 * (k * k * k * k) + 39 * (k * k * k) + 93 * (k * k) + 96 * k + 36 := by
      have ha : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
        have hk2 : k * 2 = 2 * k := Nat.mul_comm k 2
        have h22 : 2 * 2 = 4 := rfl
        have h4 : 4 = 2 + 2 := rfl
        rw [hk2, h22, Nat.add_assoc (k * k) (2 * k) (2 * k + 4), ← Nat.add_assoc (2 * k) (2 * k) 4]
        rw [← nat_add_mul 2 2 k, ← h4, ← Nat.add_assoc]
      have hb : (k + 1) * (2 * k + 3) = 2 * (k * k) + 5 * k + 3 := by
        rw [nat_add_mul, Nat.mul_add, Nat.one_mul]
        have t1 : k * (2 * k) = 2 * (k * k) := nat_mul_left_comm k 2 k
        have t2 : k * 3 = 3 * k := Nat.mul_comm k 3
        have h5 : 5 = 3 + 2 := rfl
        rw [t1, t2, h5, nat_add_mul, Nat.add_assoc (2 * (k * k)) (3 * k) (2 * k + 3)]
        rw [← Nat.add_assoc (3 * k) (2 * k) 3, ← Nat.add_assoc (2 * (k * k))]
      have hre : 3 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) =
          3 * (((k + 1) * (2 * k + 3)) * ((k + 2) * (k + 2))) := by
        rw [nat_mul_assoc 3 (k + 1) (k + 2), nat_mul_assoc (3 * ((k + 1) * (k + 2))) (k + 2) (2 * k + 3)]
        rw [nat_mul_assoc 3 ((k + 1) * (k + 2)) ((k + 2) * (2 * k + 3))]
        apply congrArg (fun x => 3 * x)
        rw [nat_mul_assoc (k + 1) (k + 2) ((k + 2) * (2 * k + 3))]
        rw [Nat.mul_comm (k + 2) ((k + 2) * (2 * k + 3))]
        rw [nat_mul_assoc (k + 2) (2 * k + 3) (k + 2)]
        rw [nat_mul_left_comm (k + 2) (2 * k + 3) (k + 2)]
        rw [← nat_mul_assoc (k + 1) (2 * k + 3) ((k + 2) * (k + 2))]
      rw [hre, ha, hb]
      rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have m1 : 3 * (2 * (k * k) * (k * k)) = 6 * (k * k * k * k) := by
        rw [nat_mul_assoc 2 (k * k) (k * k), ← nat_mul_assoc 3 2 ((k * k) * (k * k))]
        rw [← nat_mul_assoc (k * k) k k]
      have m2 : 3 * (2 * (k * k) * (4 * k)) = 24 * (k * k * k) := by
        rw [nat_mul_assoc 2 (k * k) (4 * k), Nat.mul_comm (k * k) (4 * k)]
        rw [nat_mul_assoc 4 k (k * k), ← nat_mul_assoc 2 4 (k * (k * k))]
        rw [← nat_mul_assoc 3 (2 * 4) (k * (k * k)), ← nat_mul_assoc k k k]
      have m3 : 3 * (2 * (k * k) * 4) = 24 * (k * k) := by
        rw [Nat.mul_comm (2 * (k * k)) 4, ← nat_mul_assoc 4 2 (k * k), ← nat_mul_assoc 3 (4 * 2) (k * k)]
      have m4 : 3 * (5 * k * (k * k)) = 15 * (k * k * k) := by
        rw [nat_mul_assoc 5 k (k * k), ← nat_mul_assoc 3 5 (k * (k * k)), ← nat_mul_assoc k k k]
      have m5 : 3 * (5 * k * (4 * k)) = 60 * (k * k) := by
        rw [nat_mul_assoc 5 k (4 * k), nat_mul_left_comm k 4 k]
        rw [← nat_mul_assoc 5 4 (k * k), ← nat_mul_assoc 3 (5 * 4) (k * k)]
      have m6 : 3 * (5 * k * 4) = 60 * k := by
        rw [Nat.mul_comm (5 * k) 4, ← nat_mul_assoc 4 5 k, ← nat_mul_assoc 3 (4 * 5) k]
      have m7 : 3 * (3 * (k * k)) = 9 * (k * k) := by rw [← nat_mul_assoc]
      have m8 : 3 * (3 * (4 * k)) = 36 * k := by
        rw [← nat_mul_assoc 3 4 k, ← nat_mul_assoc 3 (3 * 4) k]
      have m9 : 3 * (3 * 4) = 36 := rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8, m9]
      let qd := k * k * k * k
      let cb := k * k * k
      let sq := k * k
      have c39 : 39 = 15 + 24 := rfl
      have c93 : 93 = 24 + 60 + 9 := rfl
      have c96 : 96 = 60 + 36 := rfl
      change ((6 * qd + 24 * cb + 24 * sq) + (15 * cb + 60 * sq + 60 * k)) + (9 * sq + 36 * k + 36) =
        6 * qd + 39 * cb + 93 * sq + 96 * k + 36
      rw [nat_add_4 (6 * qd + 24 * cb) (24 * sq) (15 * cb + 60 * sq) (60 * k)]
      rw [Nat.add_assoc (6 * qd) (24 * cb) (15 * cb + 60 * sq)]
      rw [← Nat.add_assoc (24 * cb) (15 * cb) (60 * sq)]
      rw [Nat.add_comm (24 * cb) (15 * cb), ← nat_add_mul 15 24 cb, ← c39]
      rw [← Nat.add_assoc (6 * qd) (39 * cb) (60 * sq)]
      rw [Nat.add_assoc (6 * qd + 39 * cb) (60 * sq) (24 * sq + 60 * k)]
      rw [← Nat.add_assoc (60 * sq) (24 * sq) (60 * k)]
      rw [Nat.add_comm (60 * sq) (24 * sq), ← nat_add_mul 24 60 sq]
      rw [← Nat.add_assoc (6 * qd + 39 * cb) ((24 + 60) * sq) (60 * k)]
      rw [Nat.add_assoc (6 * qd + 39 * cb + (24 + 60) * sq) (60 * k) (9 * sq + 36 * k + 36)]
      rw [Nat.add_assoc (9 * sq) (36 * k) 36]
      rw [nat_add_left_comm (60 * k) (9 * sq) (36 * k + 36)]
      rw [← Nat.add_assoc (6 * qd + 39 * cb + (24 + 60) * sq) (9 * sq) (60 * k + (36 * k + 36))]
      rw [Nat.add_assoc (6 * qd + 39 * cb) ((24 + 60) * sq) (9 * sq)]
      rw [← nat_add_mul (24 + 60) 9 sq, ← c93]
      rw [← Nat.add_assoc (60 * k) (36 * k) 36, ← nat_add_mul 60 36 k, ← c96]
      rw [← Nat.add_assoc (6 * qd + 39 * cb + 93 * sq) (96 * k) 36]
    have p5 : k * (2 * k + 1) =
        0 * (k * k * k * k) + 0 * (k * k * k) + 2 * (k * k) + 1 * k + 0 := by
      change k * (2 * k + 1) = ((0 * (k * k * k * k) + 0 * (k * k * k)) + 2 * (k * k)) + 1 * k + 0
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
      rw [Nat.mul_add, Nat.mul_one, Nat.one_mul, nat_mul_left_comm k 2 k, Nat.add_zero]
    rw [p1, p2, p3, p4, p5]
    rw [poly4_add 6 9 3 0 0 0 30 90 90 30 k]
    rw [poly4_add (6 + 0) (9 + 30) (3 + 90) (0 + 90) (0 + 30) 0 0 2 7 6 k]
    rw [poly4_add 6 39 93 96 36 0 0 2 1 0 k]

theorem ibn_al_haytham_sum_fourth_powers_universal (n : Nat) :
    (ibnHaythamScaleDenom * sumFourth n + n * (n + 1) * (2 * n + 1) =
      3 * n * (n + 1) * (2 * n + 1) * n * (n + 1)) ∧
    (30 * Int.ofNat (sumFourth n) =
      Int.ofNat n * Int.ofNat (n + 1) * Int.ofNat (2 * n + 1) *
        (3 * Int.ofNat n * Int.ofNat n + 3 * Int.ofNat n - 1)) := by
  have hnat := ibn_al_haytham_nat_cleared n
  refine ⟨hnat, ?_⟩
  have hcast : Int.ofNat (30 * sumFourth n + n * (n + 1) * (2 * n + 1)) =
      Int.ofNat (3 * n * (n + 1) * (2 * n + 1) * n * (n + 1)) := by rw [hnat]
  have hcast2 : 30 * Int.ofNat (sumFourth n) + Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) =
      3 * Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) * Int.ofNat n * (Int.ofNat n + 1) := hcast
  have hsub := int_eq_sub_of_add_eq hcast2
  change 30 * Int.ofNat (sumFourth n) =
      Int.ofNat n * (Int.ofNat n + 1) * (2 * Int.ofNat n + 1) *
        (3 * Int.ofNat n * Int.ofNat n + 3 * Int.ofNat n - 1)
  rw [hsub]
  generalize Int.ofNat n = x
  have hmul : (3 : Int) * x * (x + 1) * (2 * x + 1) * x * (x + 1) - x * (x + 1) * (2 * x + 1) =
      x * (x + 1) * (2 * x + 1) * (3 * x * (x + 1) - 1) := by
    rw [int_mul_sub, int_mul_one]
    have hre : x * (x + 1) * (2 * x + 1) * (3 * x * (x + 1)) =
        3 * x * (x + 1) * (2 * x + 1) * x * (x + 1) := by
      let P : Int := x * (x + 1) * (2 * x + 1)
      rw [int_mul_assoc 3 x (x + 1), int_mul_assoc 3 (x * (x + 1)) (2 * x + 1)]
      change P * (3 * (x * (x + 1))) = 3 * P * x * (x + 1)
      rw [int_mul_comm P (3 * (x * (x + 1)))]
      rw [int_mul_assoc 3 (x * (x + 1)) P, int_mul_comm (x * (x + 1)) P]
      rw [← int_mul_assoc 3 P (x * (x + 1)), ← int_mul_assoc (3 * P) x (x + 1)]
    rw [hre]
  have h3x : (3 : Int) * x * (x + 1) = 3 * x * x + 3 * x := by
    rw [int_mul_add, int_mul_one]
  rw [hmul, h3x]

end ConjecturesAndHeritage
