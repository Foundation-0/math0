/-
Pure-Init Lean 4.36.0 Formalization (CPU-Only):
Zero external imports (0 Mathlib, 0 Std), 0 sorry, 0 axioms, 0 native_decide,
0 bv_decide, 0 omega, 0 simp, 0 ac_rfl, 0 Classical.choice / propext / Quot.sound.

Family 1 (Differential Dataflow / DDlog Z-Set Algebra, 10 theorems):
  1. `zset_abelian_group_laws_universal`
  2. `zset_retraction_inverse_exact`
  3. `zset_equijoin_bilinear_delta_universal`
  4. `zset_relational_join_sum_bilinear_universal`
  5. `zset_filter_and_projection_linear_universal`
  6. `zset_distinct_nonlinearity_and_ddlog_neg_bug`
  7. `zset_distinct_incremental_delta_retraction_safe`
  8. `ddlog_i64_overflow_vs_pr1081_unbounded`
  9. `ddlog_unstratified_negative_cycle_oscillation`
 10. `ddlog_stratified_dag_exact_convergence`

Family 2 (0hq/mean CoC Kernel, PR#1, & Exact Rational/Welford Invariants, 9 theorems):
 11. `mean_partition_sum_splitting_and_assoc_exact`
 12. `variance_shift_invariant_decomposition_exact`
 13. `variance_nonneg_and_cancellation_wall_witness`
 14. `welford_chan_parallel_merge_exact`
 15. `mean_pr1_truncating_div_vs_carry_conservation`
 16. `mean_coc_two_sort_no_type_in_type`
 17. `mean_coc_open_scopes_zero_axiom_isolation`
 18. `mean_coc_debruijn_shift_zero_and_scope_bound`
 19. `mean_pr1_checked_int_overflow_soundness`

Family 3 (Historical Corpus & Relational/Algebraic Bridges, 5 theorems):
 20. `khwarizmi_al_jabr_muqabala_group_completion_iff`
 21. `kashi_sexagesimal_positional_carry_exact`
 22. `kashi_fixed_radix_truncation_remainder_wall`
 23. `auto_ontology_fk_containment_and_dense_id_trap`
 24. `zset_filter_join_incremental_commutes`
-/

namespace ZSetIncrementalAndCoC

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def expectedTheoremCount : Nat := 24
def distinctCounterExA : List Int := [1]
def distinctCounterExB : List Int := [1]
def distinctNegWeightWitness : Int := -1
def i64MaxBound : Int := 9223372036854775807
def i64MinBound : Int := -9223372036854775808
def negCyclePeriod : Nat := 2
def stratifiedDagNodes : Nat := 4
def shiftCancelBaseK : Int := 100000000
def f64ExactIntLimit : Int := 9007199254740992
def fkContainmentNum : Nat := 9
def fkContainmentDen : Nat := 10
def kashiSin1Digits : List Nat := [1, 2, 49, 43, 11, 14]
def kashiSin1ScaledNum : Nat := 814259474
def kashiSexaBase : Nat := 60

-- ===========================================================================
-- Section 1: Pure-Init Nat, Int Ring/Order, and Rational Q Foundations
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

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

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

private theorem nat_add_sub_cancel_left (a k : Nat) : (a + k) - a = k := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [nat_succ_add, Nat.succ_sub_succ]
    exact ih

private theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, nat_add_sub_cancel_left]

private theorem nat_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases nat_exists_add_of_le hab with ⟨k1, rfl⟩
  rcases nat_exists_add_of_le hbc with ⟨k2, rfl⟩
  rw [Nat.add_assoc]
  exact Nat.le_add_right a (k1 + k2)

private theorem nat_not_succ_le_self (k : Nat) : ¬ (k + 1 ≤ k) := by
  induction k with
  | zero =>
    intro h
    exact Nat.not_lt_zero 0 h
  | succ k ih =>
    intro h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nat_exists_add_of_le ha with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have ha' : a = ka + 1 := by rw [hka, Nat.add_comm]
  have hb' : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [ha', hb', Nat.mul_add, Nat.mul_one]
  exact Nat.zero_lt_succ _

private theorem nat_lt_of_not_le {a b : Nat} (h : ¬ (b ≤ a)) : a < b := by
  rcases Nat.le_total b a with hba | hab
  · exact absurd hba h
  · cases hab with
    | refl => exact absurd (Nat.le_refl a) h
    | step hle => exact Nat.succ_le_succ hle

private theorem nat_sub_lt_of_pos_le {a b : Nat} (hb : 0 < b) (hba : b ≤ a) : a - b < a := by
  rcases nat_exists_add_of_le hba with ⟨k, hk⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have hb1 : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [hk, nat_add_sub_cancel_left, hb1]
  change k + 1 ≤ (kb + 1) + k
  rw [Nat.add_comm (kb + 1) k, ← Nat.add_assoc]
  exact Nat.succ_le_succ (Nat.le_add_right k kb)

-- Pair-based Int Ring Algebra (Zero Axioms)
def ofPair (a b : Nat) : Int := Int.subNatNat a b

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

private theorem ofPair_cross_of_eq {a b c d : Nat} (h : ofPair a b = ofPair c d) : a + d = c + b := by
  rcases ofPair_canonical a b with ⟨k1, hk1, heq1⟩ | ⟨k1, hk1, heq1⟩ <;>
  rcases ofPair_canonical c d with ⟨k2, hk2, heq2⟩ | ⟨k2, hk2, heq2⟩
  · rw [heq1, heq2] at h
    have hk : k1 = k2 := Int.ofNat.inj h
    rw [hk1, hk2, hk, Nat.add_comm b k2, Nat.add_assoc k2 b d, Nat.add_comm b d, ← Nat.add_assoc k2 d b, Nat.add_comm k2 d]
  · rw [heq1, heq2] at h
    exact Int.noConfusion h
  · rw [heq1, heq2] at h
    exact Int.noConfusion h
  · rw [heq1, heq2] at h
    have hk : k1 = k2 := Int.negSucc.inj h
    rw [hk1, hk2, hk]
    exact nat_add_left_comm a c (k2 + 1)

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

private theorem int_mul_eq_zero_elim {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => exact Or.inl rfl
    | succ m' =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => exact Or.inr rfl
        | succ n' =>
          exfalso
          change Int.ofNat ((m' + 1) * (n' + 1)) = 0 at h
          have hp : 0 < (m' + 1) * (n' + 1) := nat_mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n')
          have h0 : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
          rw [h0] at hp
          exact Nat.not_lt_zero 0 hp
      | negSucc n =>
        exfalso
        change Int.negOfNat ((m' + 1) * (n + 1)) = 0 at h
        have hp : 0 < (m' + 1) * (n + 1) := nat_mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n)
        rcases nat_exists_add_of_le hp with ⟨r, hr⟩
        have hr1 : (m' + 1) * (n + 1) = r + 1 := by rw [hr, Nat.add_comm]
        rw [hr1] at h
        cases h
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        exfalso
        change Int.negOfNat ((m + 1) * (n' + 1)) = 0 at h
        have hp : 0 < (m + 1) * (n' + 1) := nat_mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ n')
        rcases nat_exists_add_of_le hp with ⟨r, hr⟩
        have hr1 : (m + 1) * (n' + 1) = r + 1 := by rw [hr, Nat.add_comm]
        rw [hr1] at h
        cases h
    | negSucc n =>
      exfalso
      change Int.ofNat ((m + 1) * (n + 1)) = 0 at h
      have hp : 0 < (m + 1) * (n + 1) := nat_mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ n)
      have h0 : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
      rw [h0] at hp
      exact Nat.not_lt_zero 0 hp

private theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [int_sub_mul, h, int_sub_self]
  rcases int_mul_eq_zero_elim hsub with hz | hzc
  · exact int_eq_of_sub_eq_zero hz
  · exact absurd hzc hc

private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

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

private theorem int_le_refl (a : Int) : a ≤ a :=
  int_le_of_exists (k := 0) (int_add_zero a).symm

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rcases int_le_iff_exists hab with ⟨k1, rfl⟩
  rcases int_le_iff_exists hcd with ⟨k2, rfl⟩
  exact int_le_of_exists (k := k1 + k2) (by rw [int_add_4, int_ofNat_add])

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    change Int.NonNeg (Int.ofNat (n * n) - 0)
    rw [int_sub_zero]
    exact Int.NonNeg.mk (n * n)
  | negSucc n =>
    change Int.NonNeg (Int.ofNat ((n + 1) * (n + 1)) - 0)
    rw [int_sub_zero]
    exact Int.NonNeg.mk ((n + 1) * (n + 1))

private theorem int_pos_mul_nonneg_right {k : Nat} {v : Int} (hk : 0 < k) (h : (0 : Int) ≤ Int.ofNat k * v) :
    (0 : Int) ≤ v := by
  cases hv : v with
  | ofNat m =>
    change Int.NonNeg (Int.ofNat m - 0)
    rw [int_sub_zero]
    exact Int.NonNeg.mk m
  | negSucc m =>
    exfalso
    rw [hv] at h
    have hneg : Int.ofNat k * Int.negSucc m = Int.negOfNat (k * (m + 1)) := rfl
    have hpos : 0 < k * (m + 1) := nat_mul_pos hk (Nat.zero_lt_succ m)
    rcases nat_exists_add_of_le hpos with ⟨r, hr⟩
    have hr1 : k * (m + 1) = r + 1 := by rw [hr, Nat.add_comm]
    rw [hneg, hr1] at h
    change Int.NonNeg (Int.negSucc r - 0) at h
    rw [int_sub_zero] at h
    cases h

-- Exact Rational Q (Zero Axioms)
structure Q where
  num : Int
  denPred : Nat

def Q.den (q : Q) : Int := Int.ofNat (q.denPred + 1)
def Q.eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def Q.add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, (a.denPred + 1) * (b.denPred + 1) - 1⟩
def Q.mul (a b : Q) : Q := ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

private theorem q_den_ne_zero (q : Q) : q.den ≠ 0 := by
  intro h
  have h0 : q.denPred + 1 = 0 := Int.ofNat.inj h
  exact Nat.noConfusion h0

private theorem q_mul_den (a b : Q) :
    Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1) = a.den * b.den := by
  have hp : 0 < (a.denPred + 1) * (b.denPred + 1) :=
    nat_mul_pos (Nat.zero_lt_succ a.denPred) (Nat.zero_lt_succ b.denPred)
  have hsub : 1 + ((a.denPred + 1) * (b.denPred + 1) - 1) = (a.denPred + 1) * (b.denPred + 1) :=
    nat_add_sub_of_le hp
  have hadd1 : (a.denPred + 1) * (b.denPred + 1) - 1 + 1 = (a.denPred + 1) * (b.denPred + 1) := by
    rw [Nat.add_comm, hsub]
  rw [hadd1]
  rfl

private theorem q_eqv_trans {a b c : Q} (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  apply int_mul_cancel_right (q_den_ne_zero b)
  calc
    (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm a.num c.den b.den
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm b.num a.den c.den
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm c.num b.den a.den

private theorem q_add_congr {a a' b b' : Q} (ha : Q.eqv a a') (hb : Q.eqv b b') :
    Q.eqv (Q.add a b) (Q.add a' b') := by
  unfold Q.eqv at *
  change (a.num * b.den + b.num * a.den) * (Q.add a' b').den =
    (a'.num * b'.den + b'.num * a'.den) * (Q.add a b).den
  have hd1 : (Q.add a b).den = a.den * b.den := q_mul_den a b
  have hd2 : (Q.add a' b').den = a'.den * b'.den := q_mul_den a' b'
  rw [hd1, hd2, int_add_mul, int_add_mul]
  have t1 : (a.num * b.den) * (a'.den * b'.den) = (a'.num * b'.den) * (a.den * b.den) := by
    calc
      (a.num * b.den) * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := int_mul_4 a.num b.den a'.den b'.den
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = (a'.num * a.den) * (b'.den * b.den) := by rw [int_mul_comm b.den b'.den]
      _ = (a'.num * b'.den) * (a.den * b.den) := int_mul_4 a'.num a.den b'.den b.den
  have t2 : (b.num * a.den) * (a'.den * b'.den) = (b'.num * a'.den) * (a.den * b.den) := by
    calc
      (b.num * a.den) * (a'.den * b'.den) = (b.num * a.den) * (b'.den * a'.den) := by rw [int_mul_comm a'.den b'.den]
      _ = (b.num * b'.den) * (a.den * a'.den) := int_mul_4 b.num a.den b'.den a'.den
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = (b'.num * b.den) * (a'.den * a.den) := by rw [int_mul_comm a.den a'.den]
      _ = (b'.num * a'.den) * (b.den * a.den) := int_mul_4 b'.num b.den a'.den a.den
      _ = (b'.num * a'.den) * (a.den * b.den) := by rw [int_mul_comm b.den a.den]
  rw [t1, t2]

private theorem q_mul_congr {a a' b b' : Q} (ha : Q.eqv a a') (hb : Q.eqv b b') :
    Q.eqv (Q.mul a b) (Q.mul a' b') := by
  unfold Q.eqv at *
  change (a.num * b.num) * Int.ofNat ((a'.denPred + 1) * (b'.denPred + 1) - 1 + 1) =
    (a'.num * b'.num) * Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1)
  rw [q_mul_den a b, q_mul_den a' b']
  calc
    (a.num * b.num) * (a'.den * b'.den) = (a.num * a'.den) * (b.num * b'.den) := int_mul_4 a.num b.num a'.den b'.den
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := int_mul_4 a'.num a.den b'.num b.den

-- ===========================================================================
-- Section 2: DDlog / DBSP Z-Set Algebra (Theorems 1..10)
-- ===========================================================================

def zAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => zAt xs k

def zadd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zadd xs ys

def zneg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: zneg xs

def zsub (xs ys : List Int) : List Int := zadd xs (zneg ys)

def zzero : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zzero n

def zCanon : List Int → List Int
  | [] => []
  | x :: xs =>
    let r := zCanon xs
    match r with
    | [] => match decide (x = 0) with | true => [] | false => [x]
    | y :: ys => x :: y :: ys

def zmul : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x * y) :: zmul xs ys

def zfilterFrom (idx : Nat) (p : Nat → Bool) : List Int → List Int
  | [] => []
  | x :: xs => (match p idx with | true => x | false => 0) :: zfilterFrom (idx + 1) p xs

def zfilter (p : Nat → Bool) (xs : List Int) : List Int := zfilterFrom 0 p xs

def zprojFrom (idx : Nat) (bucket : Nat → Nat) (target : Nat) : List Int → Int
  | [] => 0
  | x :: xs =>
    (match decide (bucket idx = target) with | true => x | false => 0) + zprojFrom (idx + 1) bucket target xs

def zproj (bucket : Nat → Nat) (target : Nat) (xs : List Int) : Int := zprojFrom 0 bucket target xs

def zdistinct : List Int → List Int
  | [] => []
  | x :: xs => (match decide (0 < x) with | true => (1 : Int) | false => 0) :: zdistinct xs

def deltaDistinct (r dr : List Int) : List Int := zsub (zdistinct (zadd r dr)) (zdistinct r)

def ddlogNaiveDistinctWeight (w : Int) : Int :=
  match decide (w = 0) with | true => 0 | false => 1

private theorem zadd_nil_right (xs : List Int) : zadd xs [] = xs := by
  cases xs <;> rfl

private theorem zadd_comm_thm (xs ys : List Int) : zadd xs ys = zadd ys xs := by
  induction xs generalizing ys with
  | nil => rw [zadd_nil_right]; rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change (x + y) :: zadd xs ys = (y + x) :: zadd ys xs
      rw [int_add_comm x y, ih ys]

private theorem zadd_assoc_thm (xs ys zs : List Int) : zadd (zadd xs ys) zs = zadd xs (zadd ys zs) := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases zs with
      | nil => rw [zadd_nil_right, zadd_nil_right]
      | cons z zs =>
        change ((x + y) + z) :: zadd (zadd xs ys) zs = (x + (y + z)) :: zadd xs (zadd ys zs)
        rw [int_add_assoc x y z, ih ys zs]

private theorem zAt_zadd (xs ys : List Int) (k : Nat) : zAt (zadd xs ys) k = zAt xs k + zAt ys k := by
  induction xs generalizing ys k with
  | nil =>
    change zAt ys k = 0 + zAt ys k
    rw [int_zero_add]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change zAt (x :: xs) k = zAt (x :: xs) k + 0
      rw [int_add_zero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

private theorem zAt_zneg (xs : List Int) (k : Nat) : zAt (zneg xs) k = -(zAt xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem zAt_zzero (n k : Nat) : zAt (zzero n) k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem zadd_zneg_eq_zzero (xs : List Int) : zadd xs (zneg xs) = zzero xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x + -x) :: zadd xs (zneg xs) = 0 :: zzero xs.length
    rw [int_add_right_neg, ih]

private theorem zCanon_zzero (n : Nat) : zCanon (zzero n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold zzero zCanon
    rw [ih]
    rfl

private theorem zCanon_zadd_zzero (xs : List Int) (n : Nat) : zCanon (zadd xs (zzero n)) = zCanon xs := by
  induction xs generalizing n with
  | nil => exact zCanon_zzero n
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      unfold zzero zadd zCanon
      rw [int_add_zero, ih n']

-- Theorem 1: Z-set Abelian Group Laws
theorem zset_abelian_group_laws_universal (a b c : List Int) :
    zadd a b = zadd b a ∧
    zadd (zadd a b) c = zadd a (zadd b c) ∧
    zadd [] a = a ∧
    zadd a [] = a ∧
    zCanon (zadd a (zneg a)) = [] ∧
    (∀ k : Nat, zAt (zadd a (zneg a)) k = 0) := by
  refine ⟨zadd_comm_thm a b, zadd_assoc_thm a b c, rfl, zadd_nil_right a, ?_, ?_⟩
  · rw [zadd_zneg_eq_zzero, zCanon_zzero]
  · intro k
    rw [zAt_zadd, zAt_zneg, int_add_right_neg]

-- Theorem 2: Exact Retraction Inverse Identity
theorem zset_retraction_inverse_exact (r dr : List Int) :
    zCanon (zadd (zadd r dr) (zneg dr)) = zCanon r ∧
    (∀ k : Nat, zAt (zadd (zadd r dr) (zneg dr)) k = zAt r k) := by
  refine ⟨?_, ?_⟩
  · rw [zadd_assoc_thm r dr (zneg dr), zadd_zneg_eq_zzero, zCanon_zadd_zzero]
  · intro k
    rw [zAt_zadd, zAt_zadd, zAt_zneg, int_add_assoc, int_add_right_neg, int_add_zero]

private theorem zAt_zmul (xs ys : List Int) (k : Nat) : zAt (zmul xs ys) k = zAt xs k * zAt ys k := by
  induction xs generalizing ys k with
  | nil =>
    change (0 : Int) = 0 * zAt ys k
    rw [int_zero_mul]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change (0 : Int) = zAt (x :: xs) k * 0
      rw [int_mul_zero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

-- Theorem 3: Bilinear Equijoin Delta Identity
theorem zset_equijoin_bilinear_delta_universal (r dr s ds : List Int) (k : Nat) :
    zAt (zmul (zadd r dr) (zadd s ds)) k =
    zAt (zmul r s) k + zAt (zadd (zmul dr s) (zadd (zmul r ds) (zmul dr ds))) k := by
  rw [zAt_zmul, zAt_zadd, zAt_zadd, zAt_zmul, zAt_zadd, zAt_zmul, zAt_zadd, zAt_zmul, zAt_zmul]
  rw [int_add_mul, int_mul_add, int_mul_add, int_add_assoc]
  rw [int_add_left_comm (zAt r k * zAt ds k) (zAt dr k * zAt s k) (zAt dr k * zAt ds k)]

-- Relational Summed Join over Key Bound K
def relAdd (r1 r2 : Nat → Nat → Int) : Nat → Nat → Int := fun a b => r1 a b + r2 a b

def relJoinAux (r s : Nat → Nat → Int) (a b : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => relJoinAux r s a b k + r a k * s k b

def relJoin (K : Nat) (r s : Nat → Nat → Int) (a b : Nat) : Int := relJoinAux r s a b K

-- Theorem 4: Bilinear Relational Summed Join Identity
theorem zset_relational_join_sum_bilinear_universal
    (K a b : Nat) (r dr s ds : Nat → Nat → Int) :
    relJoin K (relAdd r dr) (relAdd s ds) a b =
    relJoin K r s a b +
    (relJoin K dr s a b + relJoin K r ds a b + relJoin K dr ds a b) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    unfold relJoin at ih
    change relJoinAux (relAdd r dr) (relAdd s ds) a b k + (r a k + dr a k) * (s k b + ds k b) =
      (relJoinAux r s a b k + r a k * s k b) +
      ((relJoinAux dr s a b k + dr a k * s k b) + (relJoinAux r ds a b k + r a k * ds k b) +
       (relJoinAux dr ds a b k + dr a k * ds k b))
    rw [ih]
    have hbilin : (r a k + dr a k) * (s k b + ds k b) =
        r a k * s k b + (dr a k * s k b + r a k * ds k b + dr a k * ds k b) := by
      rw [int_add_mul, int_mul_add, int_mul_add, int_add_assoc, int_add_assoc]
      rw [int_add_left_comm (r a k * ds k b) (dr a k * s k b) (dr a k * ds k b), ← int_add_assoc]
    rw [hbilin]
    rw [int_add_4 (relJoinAux r s a b k)
                  ((relJoinAux dr s a b k + relJoinAux r ds a b k) + relJoinAux dr ds a b k)
                  (r a k * s k b)
                  ((dr a k * s k b + r a k * ds k b) + dr a k * ds k b)]
    apply congrArg (relJoinAux r s a b k + r a k * s k b + ·)
    rw [int_add_4 (relJoinAux dr s a b k + relJoinAux r ds a b k) (relJoinAux dr ds a b k)
                  (dr a k * s k b + r a k * ds k b) (dr a k * ds k b)]
    apply congrArg (· + (relJoinAux dr ds a b k + dr a k * ds k b))
    exact int_add_4 (relJoinAux dr s a b k) (relJoinAux r ds a b k) (dr a k * s k b) (r a k * ds k b)

private theorem zfilterFrom_linear (idx : Nat) (p : Nat → Bool) (r dr : List Int) :
    zfilterFrom idx p (zadd r dr) = zadd (zfilterFrom idx p r) (zfilterFrom idx p dr) := by
  induction r generalizing idx dr with
  | nil => rfl
  | cons x xs ih =>
    cases dr with
    | nil =>
      change zfilterFrom idx p (x :: xs) = zadd (zfilterFrom idx p (x :: xs)) []
      rw [zadd_nil_right]
    | cons y ys =>
      change (match p idx with | true => x + y | false => 0) :: zfilterFrom (idx + 1) p (zadd xs ys) =
        ((match p idx with | true => x | false => 0) + (match p idx with | true => y | false => 0)) ::
          zadd (zfilterFrom (idx + 1) p xs) (zfilterFrom (idx + 1) p ys)
      rw [ih (idx + 1) ys]
      cases p idx <;> rfl

private theorem zprojFrom_linear (idx : Nat) (b : Nat → Nat) (t : Nat) (r dr : List Int) :
    zprojFrom idx b t (zadd r dr) = zprojFrom idx b t r + zprojFrom idx b t dr := by
  induction r generalizing idx dr with
  | nil =>
    change zprojFrom idx b t dr = 0 + zprojFrom idx b t dr
    rw [int_zero_add]
  | cons x xs ih =>
    cases dr with
    | nil =>
      change zprojFrom idx b t (x :: xs) = zprojFrom idx b t (x :: xs) + 0
      rw [int_add_zero]
    | cons y ys =>
      change (match decide (b idx = t) with | true => x + y | false => 0) + zprojFrom (idx + 1) b t (zadd xs ys) =
        ((match decide (b idx = t) with | true => x | false => 0) + zprojFrom (idx + 1) b t xs) +
        ((match decide (b idx = t) with | true => y | false => 0) + zprojFrom (idx + 1) b t ys)
      rw [ih (idx + 1) ys]
      cases decide (b idx = t)
      · change 0 + (zprojFrom (idx + 1) b t xs + zprojFrom (idx + 1) b t ys) =
          (0 + zprojFrom (idx + 1) b t xs) + (0 + zprojFrom (idx + 1) b t ys)
        rw [int_zero_add, int_zero_add, int_zero_add]
      · exact (int_add_4 x (zprojFrom (idx + 1) b t xs) y (zprojFrom (idx + 1) b t ys)).symm

private theorem zprojFrom_neg (idx : Nat) (b : Nat → Nat) (t : Nat) (r : List Int) :
    zprojFrom idx b t (zneg r) = -(zprojFrom idx b t r) := by
  induction r generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    change (match decide (b idx = t) with | true => -x | false => 0) + zprojFrom (idx + 1) b t (zneg xs) =
      -((match decide (b idx = t) with | true => x | false => 0) + zprojFrom (idx + 1) b t xs)
    rw [ih (idx + 1), int_neg_add]
    cases decide (b idx = t) <;> rfl

-- Theorem 5: Exact Linearity of Filter/Selection and Projection
theorem zset_filter_and_projection_linear_universal
    (p : Nat → Bool) (bucket : Nat → Nat) (target : Nat) (r dr : List Int) :
    zfilter p (zadd r dr) = zadd (zfilter p r) (zfilter p dr) ∧
    zproj bucket target (zadd r dr) = zproj bucket target r + zproj bucket target dr ∧
    zproj bucket target (zneg r) = -(zproj bucket target r) :=
  ⟨zfilterFrom_linear 0 p r dr, zprojFrom_linear 0 bucket target r dr, zprojFrom_neg 0 bucket target r⟩

-- Theorem 6: Nonlinearity of Distinct and DDlog distinct.rs Negative-Weight Bug Witness
theorem zset_distinct_nonlinearity_and_ddlog_neg_bug :
    zdistinct (zadd distinctCounterExA distinctCounterExB) ≠
      zadd (zdistinct distinctCounterExA) (zdistinct distinctCounterExB) ∧
    zdistinct (zadd [1] [-1]) ≠ zadd (zdistinct [1]) (zdistinct [-1]) ∧
    (ddlogNaiveDistinctWeight distinctNegWeightWitness = 1 ∧
     ddlogNaiveDistinctWeight 0 = 0 ∧
     zdistinct [distinctNegWeightWitness] = [0]) := by
  decide

private theorem zdistinct_zzero (n : Nat) : zdistinct (zzero n) = zzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (match decide ((0 : Int) < 0) with | true => (1 : Int) | false => 0) :: zdistinct (zzero n) = 0 :: zzero n
    rw [ih]
    rfl

private theorem zdistinct_length (xs : List Int) : (zdistinct xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    change (zdistinct xs).length + 1 = xs.length + 1
    rw [ih]

private theorem zadd_zzero_left_same_len (xs : List Int) : zadd (zzero xs.length) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (0 + x) :: zadd (zzero xs.length) xs = x :: xs
    rw [int_zero_add, ih]

private theorem zneg_length (xs : List Int) : (zneg xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    change (zneg xs).length + 1 = xs.length + 1
    rw [ih]

-- Theorem 7: Incremental Distinct Delta Formula Restores Exact Retraction Safety
theorem zset_distinct_incremental_delta_retraction_safe (r dr : List Int) (k : Nat) :
    zAt (zadd (zdistinct r) (deltaDistinct r dr)) k = zAt (zdistinct (zadd r dr)) k ∧
    zAt (zadd (zdistinct r) (deltaDistinct r (zneg r))) k = 0 ∧
    zCanon (zadd (zdistinct r) (deltaDistinct r (zneg r))) = [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaDistinct, zsub, zAt_zadd, zAt_zadd, zAt_zneg, int_add_left_comm, int_add_right_neg, int_add_zero]
  · rw [deltaDistinct, zsub, zadd_zneg_eq_zzero, zdistinct_zzero, ← zdistinct_length r,
        ← zneg_length (zdistinct r), zadd_zzero_left_same_len, zadd_zneg_eq_zzero, zAt_zzero]
  · rw [deltaDistinct, zsub, zadd_zneg_eq_zzero, zdistinct_zzero, ← zdistinct_length r,
        ← zneg_length (zdistinct r), zadd_zzero_left_same_len, zadd_zneg_eq_zzero, zCanon_zzero]

-- Theorem 8: Fixed i64 Overflow vs PR #1081 Unbounded Int Weights
def i64AddWrap (a b : Int) : Int :=
  let s := a + b
  match decide (i64MaxBound < s) with
  | true => s - 18446744073709551616
  | false =>
    match decide (s < i64MinBound) with
    | true => s + 18446744073709551616
    | false => s

theorem ddlog_i64_overflow_vs_pr1081_unbounded (w : Int) :
    i64AddWrap i64MaxBound 1 = i64MinBound ∧
    i64AddWrap i64MaxBound 1 < 0 ∧
    0 < i64MaxBound + 1 ∧
    (i64MaxBound + 1) + (-(i64MaxBound + 1)) = 0 ∧
    w + (-w) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_, int_add_right_neg w⟩
  · decide
  · decide
  · exact int_add_right_neg (i64MaxBound + 1)

-- Theorem 9: Unstratified Negative-Cycle Oscillation (No Fixed Point)
def negCycleStep (x : Int) : Int := 1 - x

def iterNegCycle : Nat → Int → Int
  | 0, x => x
  | n + 1, x => negCycleStep (iterNegCycle n x)

theorem ddlog_unstratified_negative_cycle_oscillation :
    (∀ x : Int, negCycleStep x ≠ x) ∧
    negCycleStep 0 = 1 ∧
    negCycleStep 1 = 0 ∧
    0 < negCyclePeriod ∧
    iterNegCycle negCyclePeriod 0 = 0 ∧
    (∀ m : Nat, 0 < m → m < negCyclePeriod → iterNegCycle m 0 ≠ 0) := by
  refine ⟨?_, rfl, rfl, Nat.zero_lt_succ 1, rfl, ?_⟩
  · intro x h
    cases x with
    | ofNat n =>
      cases n with
      | zero => cases h
      | succ m =>
        cases m with
        | zero => cases h
        | succ k => cases h
    | negSucc n => cases h
  · intro m hm0 hm2
    cases m with
    | zero => exact absurd hm0 (Nat.not_lt_zero _)
    | succ m' =>
      cases m' with
      | zero => decide
      | succ k =>
        unfold negCyclePeriod at hm2
        have hge : 2 ≤ k + 2 := Nat.le_add_left 2 k
        exact absurd (nat_le_trans (Nat.succ_le_succ hge) hm2) (nat_not_succ_le_self 2)

-- Theorem 10: Stratified Acyclic DAG Exact Finite-Step Convergence & PR #725 Lineage
def sumDagPreds (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (f : Nat → Int) (k : Nat) : Nat → Int
  | 0 => 0
  | u + 1 => sumDagPreds adj w f k u + (match adj u k with | true => w u k * f u | false => 0)

def dagState (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (base : Nat → Int) : Nat → Nat → Int
  | 0, k => base k
  | t + 1, k => base k + sumDagPreds adj w (dagState adj w base t) k k

def anyActivePredAt (recFn : Nat → Bool) (adj : Nat → Nat → Bool) (k : Nat) : Nat → Bool
  | 0 => false
  | u + 1 => anyActivePredAt recFn adj k u || (adj u k && recFn u)

def ancActiveAt (adj : Nat → Nat → Bool) (base : Nat → Int) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, k => !decide (base k = 0) || anyActivePredAt (ancActiveAt adj base f) adj k k

private theorem sumDagPreds_congr
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (f g : Nat → Int) (k m : Nat)
    (hfg : ∀ u : Nat, u < m → f u = g u) :
    sumDagPreds adj w f k m = sumDagPreds adj w g k m := by
  induction m with
  | zero => rfl
  | succ u ih =>
    change sumDagPreds adj w f k u + (match adj u k with | true => w u k * f u | false => 0) =
      sumDagPreds adj w g k u + (match adj u k with | true => w u k * g u | false => 0)
    have ih' : sumDagPreds adj w f k u = sumDagPreds adj w g k u :=
      ih (fun v hv => hfg v (Nat.le_succ_of_le hv))
    have hu : f u = g u := hfg u (Nat.le_refl (u + 1))
    rw [ih', hu]

private theorem sumDagPreds_eq_all_of_dag
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (f : Nat → Int) (k N : Nat)
    (hkN : k ≤ N) (hDag : ∀ u v : Nat, adj u v = true → u < v) :
    sumDagPreds adj w f k N = sumDagPreds adj w f k k := by
  rcases nat_exists_add_of_le hkN with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    change sumDagPreds adj w f k (k + d) + (match adj (k + d) k with | true => w (k + d) k * f (k + d) | false => 0) =
      sumDagPreds adj w f k k
    rw [ih (Nat.le_add_right k d)]
    cases hEdge : adj (k + d) k with
    | false => exact int_add_zero _
    | true =>
      exfalso
      have hlt : k + d < k := hDag (k + d) k hEdge
      have hge : k + 1 ≤ k + d + 1 := Nat.succ_le_succ (Nat.le_add_right k d)
      exact nat_not_succ_le_self k (nat_le_trans hge hlt)

private theorem dag_stable_bound
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (base : Nat → Int) :
    ∀ bound k t : Nat, k ≤ bound → k ≤ t →
      dagState adj w base t k = dagState adj w base k k := by
  intro bound
  induction bound with
  | zero =>
    intro k t hk0 _
    cases k with
    | zero =>
      cases t with
      | zero => rfl
      | succ t' =>
        change base 0 + 0 = base 0
        exact int_add_zero (base 0)
    | succ k' => exact absurd hk0 (Nat.not_lt_zero _)
  | succ b ih =>
    intro k t hkb hkt
    rcases Nat.eq_or_lt_of_le hkb with rfl | hlt
    · rcases Nat.eq_or_lt_of_le hkt with rfl | hlt_t
      · rfl
      · cases t with
        | zero => exact absurd hlt_t (Nat.not_lt_zero _)
        | succ t' =>
          have hbt' : b ≤ t' := Nat.le_of_succ_le_succ hkt
          change base (b + 1) + sumDagPreds adj w (dagState adj w base t') (b + 1) (b + 1) =
            base (b + 1) + sumDagPreds adj w (dagState adj w base b) (b + 1) (b + 1)
          apply congrArg (base (b + 1) + ·)
          apply sumDagPreds_congr
          intro u hu
          have hub : u ≤ b := Nat.le_of_succ_le_succ hu
          have hut' : u ≤ t' := nat_le_trans hub hbt'
          have h1 : dagState adj w base t' u = dagState adj w base u u := ih u t' hub hut'
          have h2 : dagState adj w base b u = dagState adj w base u u := ih u b hub hub
          rw [h1, h2]
    · exact ih k t (Nat.le_of_succ_le_succ hlt) hkt

private theorem anyActivePredAt_false_elim
    (recFn : Nat → Bool) (adj : Nat → Nat → Bool) (k m : Nat)
    (h : anyActivePredAt recFn adj k m = false) :
    ∀ u : Nat, u < m → adj u k = false ∨ recFn u = false := by
  induction m with
  | zero =>
    intro u hu
    exact absurd hu (Nat.not_lt_zero _)
  | succ m ih =>
    unfold anyActivePredAt at h
    have hboth : anyActivePredAt recFn adj k m = false ∧ (adj m k && recFn m) = false := by
      cases h1 : anyActivePredAt recFn adj k m <;> cases h2 : (adj m k && recFn m) <;> rw [h1, h2] at h <;> cases h
      exact ⟨rfl, rfl⟩
    intro u hu
    rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hu) with rfl | hlt
    · cases ha : adj u k <;> cases hr : recFn u
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have htrue : (adj u k && recFn u) = true := by rw [ha, hr]; rfl
        rw [htrue] at hboth
        cases hboth.2
    · exact ih hboth.1 u hlt

private theorem sumDagPreds_zero_of_all
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (f : Nat → Int) (k m : Nat)
    (hz : ∀ u : Nat, u < m → adj u k = false ∨ f u = 0) :
    sumDagPreds adj w f k m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumDagPreds adj w f k m + (match adj m k with | true => w m k * f m | false => 0) = 0
    have ih' : sumDagPreds adj w f k m = 0 := ih (fun u hu => hz u (Nat.le_succ_of_le hu))
    rw [ih', int_zero_add]
    rcases hz m (Nat.le_refl (m + 1)) with ha | hf
    · rw [ha]
    · rw [hf, int_mul_zero]
      cases adj m k <;> rfl

private theorem ancActiveAt_false_base_zero
    (adj : Nat → Nat → Bool) (base : Nat → Int) (f k : Nat)
    (h : ancActiveAt adj base (f + 1) k = false) :
    base k = 0 ∧ (∀ u : Nat, u < k → adj u k = false ∨ ancActiveAt adj base f u = false) := by
  unfold ancActiveAt at h
  cases hdec : decide (base k = 0) <;> rw [hdec] at h
  · cases h
  · exact ⟨of_decide_eq_true hdec, anyActivePredAt_false_elim (ancActiveAt adj base f) adj k k h⟩

private theorem dagState_zero_of_no_active_anc
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (base : Nat → Int) :
    ∀ t f k : Nat, k < f → ancActiveAt adj base f k = false → dagState adj w base t k = 0 := by
  intro t
  induction t with
  | zero =>
    intro f k hkf hanc
    cases f with
    | zero => exact absurd hkf (Nat.not_lt_zero _)
    | succ f' => exact (ancActiveAt_false_base_zero adj base f' k hanc).1
  | succ t ih =>
    intro f k hkf hanc
    cases f with
    | zero => exact absurd hkf (Nat.not_lt_zero _)
    | succ f' =>
      have hpair := ancActiveAt_false_base_zero adj base f' k hanc
      change base k + sumDagPreds adj w (dagState adj w base t) k k = 0
      rw [hpair.1, int_zero_add]
      apply sumDagPreds_zero_of_all
      intro u huk
      rcases hpair.2 u huk with ha | hancu
      · exact Or.inl ha
      · right
        have huf' : u < f' := nat_le_trans huk (Nat.le_of_succ_le_succ hkf)
        exact ih f' u huf' hancu

def dag4ChainAdj (u v : Nat) : Bool :=
  decide (u + 1 = v ∧ v < stratifiedDagNodes)

theorem ddlog_stratified_dag_exact_convergence
    (adj : Nat → Nat → Bool) (w : Nat → Nat → Int) (base : Nat → Int)
    (N k t : Nat) (hkN : k ≤ N) (hkt : k ≤ t)
    (hDag : ∀ u v : Nat, adj u v = true → u < v) :
    dagState adj w base t k = dagState adj w base k k ∧
    sumDagPreds adj w (dagState adj w base t) k N = sumDagPreds adj w (dagState adj w base t) k k ∧
    (ancActiveAt adj base (k + 1) k = false → dagState adj w base t k = 0) ∧
    (∀ k4 t4 : Nat, k4 < stratifiedDagNodes → stratifiedDagNodes ≤ t4 →
      dagState adj w base t4 k4 = dagState adj w base k4 k4) ∧
    (dagState dag4ChainAdj (fun _ _ => 1) (fun i => match i with | 0 => 1 | _ => 0) stratifiedDagNodes 3 = 1 ∧
     dagState dag4ChainAdj (fun _ _ => 1) (fun i => match i with | 0 => 1 | _ => 0) stratifiedDagNodes 4 = 0 ∧
     dagState dag4ChainAdj (fun _ _ => 1) (fun i => match i with | 0 => 1 | _ => 0) 2 3 = 0) :=
  ⟨dag_stable_bound adj w base k k t (Nat.le_refl k) hkt,
   sumDagPreds_eq_all_of_dag adj w (dagState adj w base t) k N hkN hDag,
   fun hanc => dagState_zero_of_no_active_anc adj w base t (k + 1) k (Nat.le_refl (k + 1)) hanc,
   fun k4 t4 hk4 ht4 => dag_stable_bound adj w base k4 k4 t4 (Nat.le_refl k4) (nat_le_trans (Nat.le_succ k4) (nat_le_trans hk4 ht4)),
   ⟨rfl, rfl, rfl⟩⟩

-- ===========================================================================
-- Section 3: 0hq/mean CoC Kernel, PR#1 & Rational/Welford Invariants (Theorems 11..19)
-- ===========================================================================

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def lenInt (xs : List Int) : Int := Int.ofNat xs.length

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumSqShift (xs : List Int) (c : Int) : Int :=
  match xs with
  | [] => 0
  | x :: xs => (x - c) * (x - c) + sumSqShift xs c

def sumSqScaled (xs : List Int) (m s : Int) : Int :=
  match xs with
  | [] => 0
  | x :: xs => (m * x - s) * (m * x - s) + sumSqScaled xs m s

def scaledVar (xs : List Int) : Int :=
  lenInt xs * sumSq xs - sumList xs * sumList xs

private theorem sumList_append (xs ys : List Int) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil =>
    change sumList ys = 0 + sumList ys
    rw [int_zero_add]
  | cons x xs ih =>
    change x + sumList (xs ++ ys) = (x + sumList xs) + sumList ys
    rw [ih, int_add_assoc]

private theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    change ys.length = 0 + ys.length
    rw [Nat.zero_add]
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, nat_succ_add]

private theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    change (xs.map f).length + 1 = xs.length + 1
    rw [ih]

private theorem lenInt_append (xs ys : List Int) : lenInt (xs ++ ys) = lenInt xs + lenInt ys := by
  unfold lenInt
  rw [list_length_append xs ys, int_ofNat_add]

private theorem sumSq_append (xs ys : List Int) : sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil =>
    change sumSq ys = 0 + sumSq ys
    rw [int_zero_add]
  | cons x xs ih =>
    change x * x + sumSq (xs ++ ys) = (x * x + sumSq xs) + sumSq ys
    rw [ih, int_add_assoc]

def streamMeanQ (countPred : Nat) (sum : Int) : Q := ⟨sum, countPred⟩

def weightedMeanQ (cA : Nat) (mA : Q) (cB : Nat) (mB : Q) : Q :=
  let wA : Q := ⟨Int.ofNat (cA + 1), cA + cB + 1⟩
  let wB : Q := ⟨Int.ofNat (cB + 1), cA + cB + 1⟩
  Q.add (Q.mul wA mA) (Q.mul wB mB)

private theorem weightedMeanQ_congr {cA cB : Nat} {mA mA' mB mB' : Q}
    (ha : Q.eqv mA mA') (hb : Q.eqv mB mB') :
    Q.eqv (weightedMeanQ cA mA cB mB) (weightedMeanQ cA mA' cB mB') := by
  unfold weightedMeanQ
  apply q_add_congr
  · exact q_mul_congr rfl ha
  · exact q_mul_congr rfl hb

private theorem weightedMeanQ_eqv_sum (cA cB : Nat) (sA sB : Int) :
    Q.eqv (weightedMeanQ cA (streamMeanQ cA sA) cB (streamMeanQ cB sB))
          (streamMeanQ (cA + cB + 1) (sA + sB)) := by
  unfold weightedMeanQ streamMeanQ Q.eqv
  let wA : Q := ⟨Int.ofNat (cA + 1), cA + cB + 1⟩
  let wB : Q := ⟨Int.ofNat (cB + 1), cA + cB + 1⟩
  let mA : Q := ⟨sA, cA⟩
  let mB : Q := ⟨sB, cB⟩
  let rhs : Q := ⟨sA + sB, cA + cB + 1⟩
  change (Q.add (Q.mul wA mA) (Q.mul wB mB)).num * rhs.den =
    rhs.num * (Q.add (Q.mul wA mA) (Q.mul wB mB)).den
  have hd1 : (Q.mul wA mA).den = wA.den * mA.den := q_mul_den wA mA
  have hd2 : (Q.mul wB mB).den = wB.den * mB.den := q_mul_den wB mB
  have hden_add : (Q.add (Q.mul wA mA) (Q.mul wB mB)).den = (Q.mul wA mA).den * (Q.mul wB mB).den :=
    q_mul_den (Q.mul wA mA) (Q.mul wB mB)
  have hrhs_den : rhs.den = wA.den := rfl
  have hwB_den : wB.den = wA.den := rfl
  have hmA_den : mA.den = wA.num := rfl
  have hmB_den : mB.den = wB.num := rfl
  rw [hden_add, hd1, hd2]
  change ((wA.num * sA) * (wB.den * mB.den) + (wB.num * sB) * (wA.den * mA.den)) * rhs.den =
    (sA + sB) * ((wA.den * mA.den) * (wB.den * mB.den))
  rw [hrhs_den, hwB_den, hmA_den, hmB_den]
  have h1 : (wA.num * sA) * (wA.den * wB.num) * wA.den =
      sA * ((wA.den * wA.num) * (wA.den * wB.num)) := by
    calc
      (wA.num * sA) * (wA.den * wB.num) * wA.den
          = (sA * wA.num) * ((wA.den * wB.num) * wA.den) := by rw [int_mul_comm wA.num sA, int_mul_assoc]
      _ = sA * (wA.num * (wA.den * (wB.num * wA.den))) := by rw [int_mul_assoc, int_mul_assoc]
      _ = sA * ((wA.num * wA.den) * (wB.num * wA.den)) := by rw [int_mul_assoc wA.num wA.den]
      _ = sA * ((wA.den * wA.num) * (wA.den * wB.num)) := by rw [int_mul_comm wA.num wA.den, int_mul_comm wB.num wA.den]
  have h2 : (wB.num * sB) * (wA.den * wA.num) * wA.den =
      sB * ((wA.den * wA.num) * (wA.den * wB.num)) := by
    calc
      (wB.num * sB) * (wA.den * wA.num) * wA.den
          = (sB * wB.num) * ((wA.den * wA.num) * wA.den) := by rw [int_mul_comm wB.num sB, int_mul_assoc]
      _ = sB * (wB.num * ((wA.den * wA.num) * wA.den)) := by rw [int_mul_assoc]
      _ = sB * ((wA.den * wA.num) * (wB.num * wA.den)) := by rw [int_mul_left_comm wB.num (wA.den * wA.num) wA.den]
      _ = sB * ((wA.den * wA.num) * (wA.den * wB.num)) := by rw [int_mul_comm wB.num wA.den]
  rw [int_add_mul, h1, h2, ← int_add_mul]

-- Theorem 11: Exact Integer/Rational Sum-Splitting & Weighted Mean Associativity
theorem mean_partition_sum_splitting_and_assoc_exact
    (x y : Int) (xs ys : List Int) (cA cB cC : Nat) (sA sB sC : Int) :
    sumList (xs ++ ys) = sumList xs + sumList ys ∧
    lenInt (xs ++ ys) = lenInt xs + lenInt ys ∧
    Q.eqv (weightedMeanQ cA (streamMeanQ cA sA) cB (streamMeanQ cB sB))
          (streamMeanQ (cA + cB + 1) (sA + sB)) ∧
    Q.eqv (weightedMeanQ xs.length (streamMeanQ xs.length (sumList (x :: xs)))
                         ys.length (streamMeanQ ys.length (sumList (y :: ys))))
          (streamMeanQ (xs.length + ys.length + 1) (sumList ((x :: xs) ++ (y :: ys)))) ∧
    Q.eqv (weightedMeanQ (cA + cB + 1) (weightedMeanQ cA (streamMeanQ cA sA) cB (streamMeanQ cB sB)) cC (streamMeanQ cC sC))
          (weightedMeanQ cA (streamMeanQ cA sA) (cB + cC + 1) (weightedMeanQ cB (streamMeanQ cB sB) cC (streamMeanQ cC sC))) := by
  refine ⟨sumList_append xs ys, lenInt_append xs ys, weightedMeanQ_eqv_sum cA cB sA sB, ?_, ?_⟩
  · rw [sumList_append]
    exact weightedMeanQ_eqv_sum xs.length ys.length (sumList (x :: xs)) (sumList (y :: ys))
  · have hL1 : Q.eqv
        (weightedMeanQ (cA + cB + 1) (weightedMeanQ cA (streamMeanQ cA sA) cB (streamMeanQ cB sB)) cC (streamMeanQ cC sC))
        (weightedMeanQ (cA + cB + 1) (streamMeanQ (cA + cB + 1) (sA + sB)) cC (streamMeanQ cC sC)) :=
      weightedMeanQ_congr (weightedMeanQ_eqv_sum cA cB sA sB) rfl
    have hL2 : Q.eqv
        (weightedMeanQ (cA + cB + 1) (streamMeanQ (cA + cB + 1) (sA + sB)) cC (streamMeanQ cC sC))
        (streamMeanQ ((cA + cB + 1) + cC + 1) ((sA + sB) + sC)) :=
      weightedMeanQ_eqv_sum (cA + cB + 1) cC (sA + sB) sC
    have hL : Q.eqv
        (weightedMeanQ (cA + cB + 1) (weightedMeanQ cA (streamMeanQ cA sA) cB (streamMeanQ cB sB)) cC (streamMeanQ cC sC))
        (streamMeanQ ((cA + cB + 1) + cC + 1) ((sA + sB) + sC)) :=
      q_eqv_trans hL1 hL2
    have hR1 : Q.eqv
        (weightedMeanQ cA (streamMeanQ cA sA) (cB + cC + 1) (weightedMeanQ cB (streamMeanQ cB sB) cC (streamMeanQ cC sC)))
        (weightedMeanQ cA (streamMeanQ cA sA) (cB + cC + 1) (streamMeanQ (cB + cC + 1) (sB + sC))) :=
      weightedMeanQ_congr rfl (weightedMeanQ_eqv_sum cB cC sB sC)
    have hR2 : Q.eqv
        (weightedMeanQ cA (streamMeanQ cA sA) (cB + cC + 1) (streamMeanQ (cB + cC + 1) (sB + sC)))
        (streamMeanQ (cA + (cB + cC + 1) + 1) (sA + (sB + sC))) :=
      weightedMeanQ_eqv_sum cA (cB + cC + 1) sA (sB + sC)
    have hR : Q.eqv
        (weightedMeanQ cA (streamMeanQ cA sA) (cB + cC + 1) (weightedMeanQ cB (streamMeanQ cB sB) cC (streamMeanQ cC sC)))
        (streamMeanQ (cA + (cB + cC + 1) + 1) (sA + (sB + sC))) :=
      q_eqv_trans hR1 hR2
    have hAssocEq : streamMeanQ ((cA + cB + 1) + cC + 1) ((sA + sB) + sC) =
        streamMeanQ (cA + (cB + cC + 1) + 1) (sA + (sB + sC)) := by
      unfold streamMeanQ
      rw [int_add_assoc sA sB sC]
      have hden : (cA + cB + 1) + cC + 1 = cA + (cB + cC + 1) + 1 := by
        rw [Nat.add_assoc (cA + cB) 1 cC, Nat.add_comm 1 cC, ← Nat.add_assoc (cA + cB) cC 1,
            Nat.add_assoc cA cB cC, Nat.add_assoc cA (cB + cC) 1]
      rw [hden]
    rw [hAssocEq] at hL
    exact q_eqv_trans hL (by unfold Q.eqv at *; exact hR.symm)

private theorem sq_sub_expand (a b : Int) : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [int_sub_mul, int_mul_sub, int_mul_sub]
  have h2 : a * b + b * a = 2 * a * b := by
    have htwo : (2 : Int) = 1 + 1 := rfl
    rw [int_mul_comm b a, htwo, int_add_mul, int_one_mul, int_add_mul]
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
      int_add_assoc, ← int_add_assoc (-(a * b)) (-(b * a)) (b * b), ← int_neg_add (a * b) (b * a), h2,
      ← int_add_assoc (a * a) (-(2 * a * b)) (b * b)]
  rfl

private theorem sumSqShift_expand (xs : List Int) (c : Int) :
    sumSqShift xs c = sumSq xs - 2 * c * sumList xs + lenInt xs * (c * c) := by
  induction xs with
  | nil =>
    unfold sumSqShift sumSq sumList lenInt
    change (0 : Int) = 0 - 2 * c * 0 + (0 : Int) * (c * c)
    rw [int_mul_zero, int_zero_mul, int_sub_zero, int_add_zero]
  | cons x xs ih =>
    change (x - c) * (x - c) + sumSqShift xs c =
      (x * x + sumSq xs) - 2 * c * (x + sumList xs) + Int.ofNat (xs.length + 1) * (c * c)
    rw [ih, sq_sub_expand x c, int_mul_add (2 * c) x (sumList xs), int_ofNat_succ_mul xs.length (c * c)]
    have hxc : 2 * x * c = 2 * c * x := int_mul_right_comm 2 x c
    rw [hxc]
    rw [int_sub_eq_add_neg (x * x) (2 * c * x),
        int_sub_eq_add_neg (sumSq xs) (2 * c * sumList xs),
        int_sub_eq_add_neg (x * x + sumSq xs) (2 * c * x + 2 * c * sumList xs),
        int_neg_add (2 * c * x) (2 * c * sumList xs)]
    calc
      (x * x + -(2 * c * x) + c * c) + (sumSq xs + -(2 * c * sumList xs) + lenInt xs * (c * c))
          = ((x * x + -(2 * c * x)) + (sumSq xs + -(2 * c * sumList xs))) + (c * c + lenInt xs * (c * c)) :=
            int_add_4 _ _ _ _
      _ = ((x * x + sumSq xs) + (-(2 * c * x) + -(2 * c * sumList xs))) + (lenInt xs * (c * c) + c * c) := by
            rw [int_add_4 (x * x) (-(2 * c * x)) (sumSq xs) (-(2 * c * sumList xs)),
                int_add_comm (c * c) (lenInt xs * (c * c))]
      _ = (x * x + sumSq xs) + (-(2 * c * x) + -(2 * c * sumList xs)) + (lenInt xs * (c * c) + c * c) := rfl

private theorem sumSqScaled_expand (xs : List Int) (m s : Int) :
    sumSqScaled xs m s = m * m * sumSq xs - 2 * m * s * sumList xs + lenInt xs * (s * s) := by
  induction xs with
  | nil =>
    unfold sumSqScaled sumSq sumList lenInt
    change (0 : Int) = m * m * 0 - 2 * m * s * 0 + (0 : Int) * (s * s)
    rw [int_mul_zero, int_mul_zero, int_zero_mul, int_sub_zero, int_add_zero]
  | cons x xs ih =>
    change (m * x - s) * (m * x - s) + sumSqScaled xs m s =
      m * m * (x * x + sumSq xs) - 2 * m * s * (x + sumList xs) + Int.ofNat (xs.length + 1) * (s * s)
    rw [ih, sq_sub_expand (m * x) s, int_mul_add (m * m) (x * x) (sumSq xs),
        int_mul_add (2 * m * s) x (sumList xs), int_ofNat_succ_mul xs.length (s * s)]
    have hmm : (m * x) * (m * x) = m * m * (x * x) := int_mul_4 m x m x
    have h2ms : 2 * (m * x) * s = 2 * m * s * x := by
      rw [← int_mul_assoc 2 m x, int_mul_assoc (2 * m) x s, int_mul_comm x s, ← int_mul_assoc (2 * m) s x]
    rw [hmm, h2ms,
        int_sub_eq_add_neg (m * m * (x * x)) (2 * m * s * x),
        int_sub_eq_add_neg (m * m * sumSq xs) (2 * m * s * sumList xs),
        int_sub_eq_add_neg (m * m * (x * x) + m * m * sumSq xs) (2 * m * s * x + 2 * m * s * sumList xs),
        int_neg_add (2 * m * s * x) (2 * m * s * sumList xs)]
    calc
      (m * m * (x * x) + -(2 * m * s * x) + s * s) + (m * m * sumSq xs + -(2 * m * s * sumList xs) + lenInt xs * (s * s))
          = ((m * m * (x * x) + -(2 * m * s * x)) + (m * m * sumSq xs + -(2 * m * s * sumList xs))) +
            (s * s + lenInt xs * (s * s)) := int_add_4 _ _ _ _
      _ = ((m * m * (x * x) + m * m * sumSq xs) + (-(2 * m * s * x) + -(2 * m * s * sumList xs))) +
          (lenInt xs * (s * s) + s * s) := by
            rw [int_add_4 (m * m * (x * x)) (-(2 * m * s * x)) (m * m * sumSq xs) (-(2 * m * s * sumList xs)),
                int_add_comm (s * s) (lenInt xs * (s * s))]
      _ = (m * m * (x * x) + m * m * sumSq xs) + (-(2 * m * s * x) + -(2 * m * s * sumList xs)) +
          (lenInt xs * (s * s) + s * s) := rfl

private theorem sumSqScaled_self (xs : List Int) :
    sumSqScaled xs (lenInt xs) (sumList xs) = lenInt xs * scaledVar xs := by
  rw [sumSqScaled_expand]
  unfold scaledVar
  let n := lenInt xs
  let s := sumList xs
  let q := sumSq xs
  change n * n * q - 2 * n * s * s + n * (s * s) = n * (n * q - s * s)
  have htwo : 2 * n * s * s = n * (s * s) + n * (s * s) := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, int_add_mul, int_one_mul, int_add_mul, int_add_mul, int_mul_assoc]
  rw [htwo, int_mul_sub, int_mul_assoc n n q]
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add,
      int_add_assoc (n * (n * q)) (-(n * (s * s)) + -(n * (s * s))) (n * (s * s)),
      int_add_assoc (-(n * (s * s))) (-(n * (s * s))) (n * (s * s)),
      int_add_left_neg (n * (s * s)), int_add_zero]

private theorem sumList_map_sub (xs : List Int) (c : Int) :
    sumList (xs.map (fun x => x - c)) = sumList xs - lenInt xs * c := by
  induction xs with
  | nil =>
    unfold sumList lenInt
    change (0 : Int) = 0 - (0 : Int) * c
    rw [int_zero_mul, int_sub_zero]
  | cons x xs ih =>
    change (x - c) + sumList (xs.map (fun y => y - c)) = (x + sumList xs) - Int.ofNat (xs.length + 1) * c
    rw [ih, int_ofNat_succ_mul xs.length c]
    rw [int_sub_eq_add_neg x c, int_sub_eq_add_neg (sumList xs) (lenInt xs * c),
        int_sub_eq_add_neg (x + sumList xs) (Int.ofNat xs.length * c + c),
        int_neg_add (Int.ofNat xs.length * c) c, int_add_comm (-(Int.ofNat xs.length * c)) (-c)]
    exact int_add_4 x (-c) (sumList xs) (-(Int.ofNat xs.length * c))

private theorem sumSq_map_sub (xs : List Int) (c : Int) :
    sumSq (xs.map (fun x => x - c)) = sumSqShift xs c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x - c) * (x - c) + sumSq (xs.map (fun y => y - c)) = (x - c) * (x - c) + sumSqShift xs c
    rw [ih]

private theorem lenInt_map_sub (xs : List Int) (c : Int) :
    lenInt (xs.map (fun x => x - c)) = lenInt xs := by
  unfold lenInt
  rw [list_length_map]

private theorem variance_shift_main (xs : List Int) (c : Int) :
    lenInt xs * sumSqShift xs c =
      scaledVar xs + (sumList xs - lenInt xs * c) * (sumList xs - lenInt xs * c) := by
  rw [sumSqShift_expand, int_mul_add, int_mul_sub]
  unfold scaledVar
  let n := lenInt xs
  let s := sumList xs
  let q := sumSq xs
  change (n * q - n * (2 * c * s)) + n * (n * (c * c)) = (n * q - s * s) + (s - n * c) * (s - n * c)
  rw [sq_sub_expand s (n * c)]
  have hnc2 : (n * c) * (n * c) = n * (n * (c * c)) := by
    rw [int_mul_4 n c n c, int_mul_assoc n n (c * c)]
  have h2ncs : 2 * s * (n * c) = n * (2 * c * s) := by
    calc
      2 * s * (n * c) = (2 * s * n) * c := (int_mul_assoc (2 * s) n c).symm
      _ = (n * (2 * s)) * c := by rw [int_mul_comm (2 * s) n]
      _ = n * (2 * s * c) := int_mul_assoc n (2 * s) c
      _ = n * (2 * c * s) := by rw [int_mul_assoc 2 s c, int_mul_comm s c, ← int_mul_assoc 2 c s]
  rw [hnc2, h2ncs, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
  rw [← int_add_assoc (n * q + -(s * s)) (s * s + -(n * (2 * c * s))) (n * (n * (c * c)))]
  apply congrArg (· + n * (n * (c * c)))
  rw [int_add_assoc (n * q) (-(s * s)) (s * s + -(n * (2 * c * s))),
      ← int_add_assoc (-(s * s)) (s * s) (-(n * (2 * c * s))),
      int_add_left_neg (s * s), int_zero_add]

-- Theorem 12: Exact Shift-Invariant Variance Decomposition in Z
theorem variance_shift_invariant_decomposition_exact (xs : List Int) (c : Int) :
    lenInt xs * sumSqShift xs c =
      scaledVar xs + (sumList xs - lenInt xs * c) * (sumList xs - lenInt xs * c) ∧
    lenInt xs * (lenInt xs * sumSqShift xs c) =
      sumSqScaled xs (lenInt xs) (sumList xs) +
      lenInt xs * ((sumList xs - lenInt xs * c) * (sumList xs - lenInt xs * c)) ∧
    scaledVar (xs.map (fun x => x - c)) = scaledVar xs := by
  refine ⟨variance_shift_main xs c, ?_, ?_⟩
  · rw [variance_shift_main xs c, int_mul_add, sumSqScaled_self]
  · change lenInt (xs.map (fun x => x - c)) * sumSq (xs.map (fun x => x - c)) -
        sumList (xs.map (fun x => x - c)) * sumList (xs.map (fun x => x - c)) = scaledVar xs
    rw [lenInt_map_sub, sumSq_map_sub, sumList_map_sub, variance_shift_main xs c,
        int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]

private theorem sumSqScaled_nonneg (xs : List Int) (m s : Int) : (0 : Int) ≤ sumSqScaled xs m s := by
  induction xs with
  | nil => exact int_le_refl 0
  | cons x xs ih =>
    change (0 : Int) ≤ (m * x - s) * (m * x - s) + sumSqScaled xs m s
    have h0 : (0 : Int) = 0 + 0 := rfl
    rw [h0]
    exact int_add_le_add (int_sq_nonneg (m * x - s)) ih

private theorem scaledVar_nonneg (xs : List Int) : (0 : Int) ≤ scaledVar xs := by
  cases xs with
  | nil => exact int_le_refl 0
  | cons x xs =>
    have hmul : (0 : Int) ≤ lenInt (x :: xs) * scaledVar (x :: xs) := by
      rw [← sumSqScaled_self (x :: xs)]
      exact sumSqScaled_nonneg (x :: xs) (lenInt (x :: xs)) (sumList (x :: xs))
    exact int_pos_mul_nonneg_right (Nat.zero_lt_succ xs.length) hmul

-- Theorem 13: Variance Nonnegativity (Lagrange/Cauchy-Schwarz) & Catastrophic Cancellation Witness
theorem variance_nonneg_and_cancellation_wall_witness :
    (∀ xs : List Int, (0 : Int) ≤ scaledVar xs) ∧
    let xs := [shiftCancelBaseK, shiftCancelBaseK + 1, shiftCancelBaseK + 2]
    f64ExactIntLimit < sumSq xs ∧
    sumSqShift xs shiftCancelBaseK = 5 ∧
    sumSqShift xs shiftCancelBaseK < f64ExactIntLimit ∧
    scaledVar xs = 6 := by
  refine ⟨scaledVar_nonneg, ?_⟩
  decide

-- Theorem 14: Exact Chan / Welford Parallel Stream Variance Merge Identity
theorem welford_chan_parallel_merge_exact (xs ys : List Int) :
    lenInt xs * lenInt ys * scaledVar (xs ++ ys) =
      lenInt ys * (lenInt xs + lenInt ys) * scaledVar xs +
      lenInt xs * (lenInt xs + lenInt ys) * scaledVar ys +
      (lenInt ys * sumList xs - lenInt xs * sumList ys) *
      (lenInt ys * sumList xs - lenInt xs * sumList ys) := by
  unfold scaledVar
  rw [lenInt_append, sumSq_append, sumList_append]
  let na := lenInt xs
  let nb := lenInt ys
  let sa := sumList xs
  let sb := sumList ys
  let qa := sumSq xs
  let qb := sumSq ys
  change na * nb * ((na + nb) * (qa + qb) - (sa + sb) * (sa + sb)) =
    nb * (na + nb) * (na * qa - sa * sa) +
    na * (na + nb) * (nb * qb - sb * sb) +
    (nb * sa - na * sb) * (nb * sa - na * sb)
  -- Clear products term-by-term with pure ring algebra
  rw [int_add_mul na nb (qa + qb), int_mul_add na qa qb, int_mul_add nb qa qb,
      int_add_mul sa sb (sa + sb), int_mul_add sa sa sb, int_mul_add sb sa sb]
  rw [int_mul_sub, int_mul_sub (nb * (na + nb)), int_mul_sub (na * (na + nb))]
  rw [sq_sub_expand (nb * sa) (na * sb)]
  have h_nab : (na + nb) * qa = na * qa + nb * qa := int_add_mul na nb qa
  -- Expand LHS:
  have hl1 : na * nb * (na * qa + na * qb + (nb * qa + nb * qb)) =
      na * nb * (na * qa) + na * nb * (nb * qb) + na * na * (nb * qb) + nb * nb * (na * qa) := by
    rw [int_mul_add (na * nb), int_mul_add (na * nb), int_mul_add (na * nb)]
    have c1 : na * nb * (na * qb) = na * na * (nb * qb) := int_mul_4 na nb na qb
    have c2 : na * nb * (nb * qa) = nb * nb * (na * qa) := by
      calc
        na * nb * (nb * qa) = na * nb * (qa * nb) := by rw [int_mul_comm nb qa]
        _ = (na * qa) * (nb * nb) := int_mul_4 na nb qa nb
        _ = nb * nb * (na * qa) := int_mul_comm (na * qa) (nb * nb)
    rw [c1, c2, int_add_4 (na * nb * (na * qa)) (na * na * (nb * qb)) (nb * nb * (na * qa)) (na * nb * (nb * qb))]
    rw [int_add_comm (na * na * (nb * qb)) (na * nb * (nb * qb)),
        int_add_4 (na * nb * (na * qa)) (nb * nb * (na * qa)) (na * nb * (nb * qb)) (na * na * (nb * qb)),
        int_add_comm (nb * nb * (na * qa)) (na * na * (nb * qb)),
        ← int_add_assoc (na * nb * (na * qa) + na * nb * (nb * qb)) (na * na * (nb * qb)) (nb * nb * (na * qa))]
  have hl2 : na * nb * (sa * sa + sa * sb + (sb * sa + sb * sb)) =
      na * nb * (sa * sa) + na * nb * (sb * sb) + 2 * (nb * sa) * (na * sb) := by
    rw [int_mul_add (na * nb), int_mul_add (na * nb), int_mul_add (na * nb)]
    have hcross : sa * sb = sb * sa := int_mul_comm sa sb
    have h2 : na * nb * (sa * sb) + na * nb * (sb * sa) = 2 * (nb * sa) * (na * sb) := by
      have htwo : (2 : Int) = 1 + 1 := rfl
      rw [htwo, int_add_mul, int_one_mul, int_add_mul]
      have p1 : na * nb * (sa * sb) = (nb * sa) * (na * sb) := by
        calc
          na * nb * (sa * sb) = na * nb * (sb * sa) := by rw [hcross]
          _ = (na * sb) * (nb * sa) := int_mul_4 na nb sb sa
          _ = (nb * sa) * (na * sb) := int_mul_comm _ _
      have p2 : na * nb * (sb * sa) = (nb * sa) * (na * sb) := by
        rw [← hcross, p1]
      rw [p1, p2]
    rw [int_add_assoc (na * nb * (sa * sa)) (na * nb * (sa * sb)) _,
        ← int_add_assoc (na * nb * (sa * sb)) (na * nb * (sb * sa)) (na * nb * (sb * sb)),
        h2, int_add_comm (2 * (nb * sa) * (na * sb)) (na * nb * (sb * sb)),
        ← int_add_assoc (na * nb * (sa * sa)) (na * nb * (sb * sb)) (2 * (nb * sa) * (na * sb))]
  -- Expand RHS positive terms and negative terms:
  have hr_a : nb * (na + nb) * (na * qa) = na * nb * (na * qa) + nb * nb * (na * qa) := by
    rw [int_mul_add nb na nb, int_add_mul, int_mul_comm nb na]
  have hr_b : na * (na + nb) * (nb * qb) = na * na * (nb * qb) + na * nb * (nb * qb) := by
    rw [int_mul_add na na nb, int_add_mul]
  have hr_sa : nb * (na + nb) * (sa * sa) = na * nb * (sa * sa) + nb * nb * (sa * sa) := by
    rw [int_mul_add nb na nb, int_add_mul, int_mul_comm nb na]
  have hr_sb : na * (na + nb) * (sb * sb) = na * na * (sb * sb) + na * nb * (sb * sb) := by
    rw [int_mul_add na na nb, int_add_mul]
  have hsq1 : (nb * sa) * (nb * sa) = nb * nb * (sa * sa) := int_mul_4 nb sa nb sa
  have hsq2 : (na * sb) * (na * sb) = na * na * (sb * sb) := int_mul_4 na sb na sb
  rw [hl1, hl2, hr_a, hr_b, hr_sa, hr_sb, hsq1, hsq2]
  -- Cancel nb^2*sa^2 and na^2*sb^2 cleanly in pure ring algebra
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_neg_add (na * nb * (sa * sa)) (nb * nb * (sa * sa)),
      int_neg_add (na * na * (sb * sb)) (na * nb * (sb * sb)),
      int_neg_add (na * nb * (sa * sa) + na * nb * (sb * sb)) (2 * (nb * sa) * (na * sb)),
      int_neg_add (na * nb * (sa * sa)) (na * nb * (sb * sb))]
  -- Normalize both sides into canonical sum of the same 7 atoms
  let Q1 := na * nb * (na * qa)
  let Q2 := na * nb * (nb * qb)
  let Q3 := na * na * (nb * qb)
  let Q4 := nb * nb * (na * qa)
  let N1 := -(na * nb * (sa * sa))
  let N2 := -(na * nb * (sb * sb))
  let N3 := -(2 * (nb * sa) * (na * sb))
  let C1 := nb * nb * (sa * sa)
  let C2 := na * na * (sb * sb)
  change (Q1 + Q2 + Q3 + Q4) + (N1 + N2 + N3) =
    ((Q1 + Q4) + (N1 + -C1)) + ((Q3 + Q2) + (-C2 + N2)) + ((C1 + N3) + C2)
  have hC1 : -C1 + C1 = 0 := int_add_left_neg C1
  have hC2 : -C2 + C2 = 0 := int_add_left_neg C2
  calc
    (Q1 + Q2 + Q3 + Q4) + (N1 + N2 + N3)
        = (Q1 + Q4 + (Q3 + Q2)) + (N1 + N2 + N3) := by
          rw [int_add_assoc Q1 Q2 Q3, int_add_comm Q2 Q3, ← int_add_assoc Q1 Q3 Q2,
              int_add_right_comm (Q1 + Q3) Q2 Q4, int_add_right_comm Q1 Q3 Q4,
              int_add_assoc (Q1 + Q4) Q3 Q2]
    _ = ((Q1 + Q4) + N1) + ((Q3 + Q2) + N2) + N3 := by
          rw [← int_add_assoc (Q1 + Q4 + (Q3 + Q2)) (N1 + N2) N3,
              int_add_4 (Q1 + Q4) (Q3 + Q2) N1 N2]
    _ = ((Q1 + Q4) + (N1 + -C1)) + ((Q3 + Q2) + (-C2 + N2)) + ((C1 + N3) + C2) := by
          have step_c1 : (Q1 + Q4) + N1 = ((Q1 + Q4) + (N1 + -C1)) + C1 := by
            rw [int_add_assoc (Q1 + Q4) (N1 + -C1) C1, int_add_assoc N1 (-C1) C1, hC1, int_add_zero N1]
          have step_c2 : (Q3 + Q2) + N2 = ((Q3 + Q2) + (-C2 + N2)) + C2 := by
            rw [int_add_assoc (Q3 + Q2) (-C2 + N2) C2, int_add_assoc (-C2) N2 C2, int_add_comm N2 C2,
                ← int_add_assoc (-C2) C2 N2, hC2, int_zero_add N2]
          rw [step_c1, step_c2]
          let A := (Q1 + Q4) + (N1 + -C1)
          let B := (Q3 + Q2) + (-C2 + N2)
          rw [int_add_4 A C1 B C2, int_add_assoc (A + B) (C1 + C2) N3,
              int_add_right_comm C1 C2 N3]

-- Pure-Init Euclidean DivMod (Zero Axioms)
def natDivModAux : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, a, _, q => (q, a)
  | f + 1, a, b, q =>
    match decide (b ≤ a) with
    | true => natDivModAux f (a - b) b (q + 1)
    | false => (q, a)

def natDivMod (a b : Nat) : Nat × Nat := natDivModAux (a + 1) a b 0

private theorem natDivModAux_spec :
    ∀ f a b q : Nat, 0 < b → a < f →
      let qr := natDivModAux f a b q
      qr.1 * b + qr.2 = q * b + a ∧ qr.2 < b := by
  intro f
  induction f with
  | zero =>
    intro a _ _ _ haf
    exact absurd haf (Nat.not_lt_zero _)
  | succ f ih =>
    intro a b q hb haf
    unfold natDivModAux
    cases hdec : decide (b ≤ a)
    · have hnot : ¬ (b ≤ a) := fun hle => by
        have ht : decide (b ≤ a) = true := decide_eq_true hle
        rw [ht] at hdec
        cases hdec
      exact ⟨rfl, nat_lt_of_not_le hnot⟩
    · have hle : b ≤ a := of_decide_eq_true hdec
      have hlt_sub : a - b < a := nat_sub_lt_of_pos_le hb hle
      have hlt_f : a - b < f := nat_le_trans hlt_sub (Nat.le_of_succ_le_succ haf)
      have hrec := ih (a - b) b (q + 1) hb hlt_f
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, nat_add_mul q 1 b, Nat.one_mul, Nat.add_assoc, nat_add_sub_of_le hle]

-- Theorem 15: Truncating Integer Division Obstruction vs Exact Carry Conservation
theorem mean_pr1_truncating_div_vs_carry_conservation
    (s1 s2 n : Nat) (hn : 0 < n) :
    Int.tdiv 3 2 + Int.tdiv 3 2 ≠ Int.tdiv (3 + 3) 2 ∧
    Int.tdiv 1 2 + Int.tdiv 1 2 ≠ Int.tdiv (1 + 1) 2 ∧
    (∀ a b : Nat, 0 < b → (natDivMod a b).1 * b + (natDivMod a b).2 = a ∧ (natDivMod a b).2 < b) ∧
    (let qr1 := natDivMod s1 n
     let qr2 := natDivMod s2 n
     let qrc := natDivMod (qr1.2 + qr2.2) n
     (qr1.1 + qr2.1 + qrc.1) * n + qrc.2 = s1 + s2 ∧ qrc.2 < n) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro a b hb
    have h := natDivModAux_spec (a + 1) a b 0 hb (Nat.le_refl (a + 1))
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h
  · have h1 := natDivModAux_spec (s1 + 1) s1 n 0 hn (Nat.le_refl (s1 + 1))
    have h2 := natDivModAux_spec (s2 + 1) s2 n 0 hn (Nat.le_refl (s2 + 1))
    have hc := natDivModAux_spec ((natDivMod s1 n).2 + (natDivMod s2 n).2 + 1)
      ((natDivMod s1 n).2 + (natDivMod s2 n).2) n 0 hn
      (Nat.le_refl ((natDivMod s1 n).2 + (natDivMod s2 n).2 + 1))
    rw [Nat.zero_mul, Nat.zero_add] at h1 h2 hc
    change (natDivMod s1 n).1 * n + (natDivMod s1 n).2 = s1 ∧ (natDivMod s1 n).2 < n at h1
    change (natDivMod s2 n).1 * n + (natDivMod s2 n).2 = s2 ∧ (natDivMod s2 n).2 < n at h2
    change (natDivMod ((natDivMod s1 n).2 + (natDivMod s2 n).2) n).1 * n +
      (natDivMod ((natDivMod s1 n).2 + (natDivMod s2 n).2) n).2 = (natDivMod s1 n).2 + (natDivMod s2 n).2 ∧
      (natDivMod ((natDivMod s1 n).2 + (natDivMod s2 n).2) n).2 < n at hc
    refine ⟨?_, hc.2⟩
    change ((natDivMod s1 n).1 + (natDivMod s2 n).1 + (natDivMod ((natDivMod s1 n).2 + (natDivMod s2 n).2) n).1) * n +
      (natDivMod ((natDivMod s1 n).2 + (natDivMod s2 n).2) n).2 = s1 + s2
    rw [nat_add_mul, nat_add_mul, Nat.add_assoc,
        Nat.add_assoc ((natDivMod s1 n).1 * n) ((natDivMod s2 n).1 * n) _,
        hc.1, ← Nat.add_assoc ((natDivMod s1 n).1 * n) ((natDivMod s2 n).1 * n) _,
        nat_add_4 ((natDivMod s1 n).1 * n) ((natDivMod s2 n).1 * n) (natDivMod s1 n).2 (natDivMod s2 n).2,
        h1.1, h2.1]

-- Theorems 16..18: 0hq/mean CoC Two-Sort Kernel (Full Rules, No Type : Type), Open Scopes = 0 Isolation, & de Bruijn Shift
inductive CoCTerm where
  | prop : CoCTerm
  | type : CoCTerm
  | var  : Nat → CoCTerm
  | app  : CoCTerm → CoCTerm → CoCTerm
  | lam  : CoCTerm → CoCTerm → CoCTerm
  | pi   : CoCTerm → CoCTerm → CoCTerm

def cocShift (t : CoCTerm) (amount cutoff : Nat) : CoCTerm :=
  match t with
  | CoCTerm.prop => CoCTerm.prop
  | CoCTerm.type => CoCTerm.type
  | CoCTerm.var i => match decide (cutoff ≤ i) with | true => CoCTerm.var (i + amount) | false => CoCTerm.var i
  | CoCTerm.app f a => CoCTerm.app (cocShift f amount cutoff) (cocShift a amount cutoff)
  | CoCTerm.lam a b => CoCTerm.lam (cocShift a amount cutoff) (cocShift b amount (cutoff + 1))
  | CoCTerm.pi a b => CoCTerm.pi (cocShift a amount cutoff) (cocShift b amount (cutoff + 1))

def cocSubst (t value : CoCTerm) (level : Nat) : CoCTerm :=
  match t with
  | CoCTerm.prop => CoCTerm.prop
  | CoCTerm.type => CoCTerm.type
  | CoCTerm.var i =>
    match decide (i = level) with
    | true => cocShift value level 0
    | false =>
      match decide (level < i) with
      | true => CoCTerm.var (i - 1)
      | false => CoCTerm.var i
  | CoCTerm.app f a => CoCTerm.app (cocSubst f value level) (cocSubst a value level)
  | CoCTerm.lam a b => CoCTerm.lam (cocSubst a value level) (cocSubst b value (level + 1))
  | CoCTerm.pi a b => CoCTerm.pi (cocSubst a value level) (cocSubst b value (level + 1))

def ctxLookup? : List CoCTerm → Nat → Option CoCTerm
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: rest, i + 1 => ctxLookup? rest i

inductive CoCRed1 : CoCTerm → CoCTerm → Prop where
  | beta (a b arg : CoCTerm) : CoCRed1 (CoCTerm.app (CoCTerm.lam a b) arg) (cocSubst b arg 0)
  | app_l (f f' a : CoCTerm) : CoCRed1 f f' → CoCRed1 (CoCTerm.app f a) (CoCTerm.app f' a)
  | app_r (f a a' : CoCTerm) : CoCRed1 a a' → CoCRed1 (CoCTerm.app f a) (CoCTerm.app f a')
  | lam_l (a a' b : CoCTerm) : CoCRed1 a a' → CoCRed1 (CoCTerm.lam a b) (CoCTerm.lam a' b)
  | lam_r (a b b' : CoCTerm) : CoCRed1 b b' → CoCRed1 (CoCTerm.lam a b) (CoCTerm.lam a b')
  | pi_l (a a' b : CoCTerm) : CoCRed1 a a' → CoCRed1 (CoCTerm.pi a b) (CoCTerm.pi a' b)
  | pi_r (a b b' : CoCTerm) : CoCRed1 b b' → CoCRed1 (CoCTerm.pi a b) (CoCTerm.pi a b')

inductive CoCConv : CoCTerm → CoCTerm → Prop where
  | refl (t : CoCTerm) : CoCConv t t
  | step {a b : CoCTerm} : CoCRed1 a b → CoCConv a b
  | symm {a b : CoCTerm} : CoCConv a b → CoCConv b a
  | trans {a b c : CoCTerm} : CoCConv a b → CoCConv b c → CoCConv a c

def cocIsSort (s : CoCTerm) : Prop := s = CoCTerm.prop ∨ s = CoCTerm.type

-- Two-sort CoC typing judgment (prop_type, var, lam_pi, pi_prop, pi_type, app, conv);
-- computational WHNF/budgeted checking runs in the Python CoCKernel oracle.
inductive CoCHasSort : List CoCTerm → CoCTerm → CoCTerm → Prop where
  | prop_type (ctx : List CoCTerm) : CoCHasSort ctx CoCTerm.prop CoCTerm.type
  | var (ctx : List CoCTerm) (i : Nat) (ty : CoCTerm) :
      ctxLookup? ctx i = some ty →
      CoCHasSort ctx (CoCTerm.var i) (cocShift ty (i + 1) 0)
  | lam_pi (ctx : List CoCTerm) (a b t s : CoCTerm) :
      cocIsSort s →
      CoCHasSort ctx (CoCTerm.pi a t) s →
      CoCHasSort (a :: ctx) b t →
      CoCHasSort ctx (CoCTerm.lam a b) (CoCTerm.pi a t)
  | pi_prop (ctx : List CoCTerm) (a b s1 : CoCTerm) :
      cocIsSort s1 →
      CoCHasSort ctx a s1 →
      CoCHasSort (a :: ctx) b CoCTerm.prop →
      CoCHasSort ctx (CoCTerm.pi a b) CoCTerm.prop
  | pi_type (ctx : List CoCTerm) (a b s1 : CoCTerm) :
      cocIsSort s1 →
      CoCHasSort ctx a s1 →
      CoCHasSort (a :: ctx) b CoCTerm.type →
      CoCHasSort ctx (CoCTerm.pi a b) CoCTerm.type
  | app (ctx : List CoCTerm) (f a dom cod : CoCTerm) :
      CoCHasSort ctx f (CoCTerm.pi dom cod) →
      CoCHasSort ctx a dom →
      CoCHasSort ctx (CoCTerm.app f a) (cocSubst cod a 0)
  | conv (ctx : List CoCTerm) (e t1 t2 s : CoCTerm) :
      cocIsSort s →
      CoCHasSort ctx e t1 →
      CoCHasSort ctx t2 s →
      CoCConv t1 t2 →
      CoCHasSort ctx e t2

private theorem coc_no_type_aux {ctx : List CoCTerm} {t s : CoCTerm} (h : CoCHasSort ctx t s) :
    t ≠ CoCTerm.type := by
  induction h with
  | prop_type _ => intro h; cases h
  | var _ _ _ _ => intro h; cases h
  | lam_pi _ _ _ _ _ _ _ _ => intro h; cases h
  | pi_prop _ _ _ _ _ _ _ => intro h; cases h
  | pi_type _ _ _ _ _ _ _ => intro h; cases h
  | app _ _ _ _ _ _ _ => intro h; cases h
  | conv _ _ _ _ _ _ _ _ _ ih _ => exact ih

-- Theorem 16: Two-Sort Prop : Type without Type : Type (Girard's Paradox Barrier)
theorem mean_coc_two_sort_no_type_in_type :
    CoCHasSort [] CoCTerm.prop CoCTerm.type ∧
    CoCHasSort []
      (CoCTerm.lam CoCTerm.prop (CoCTerm.lam (CoCTerm.var 0) (CoCTerm.var 0)))
      (CoCTerm.pi CoCTerm.prop (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1))) ∧
    (∀ ctx : List CoCTerm, ∀ s : CoCTerm, ¬ CoCHasSort ctx CoCTerm.type s) := by
  refine ⟨CoCHasSort.prop_type [], ?_, ?_⟩
  · have hA_ty : CoCHasSort [CoCTerm.prop] (CoCTerm.var 0) CoCTerm.prop :=
      CoCHasSort.var [CoCTerm.prop] 0 CoCTerm.prop rfl
    have hA_in : CoCHasSort [CoCTerm.var 0, CoCTerm.prop] (CoCTerm.var 1) CoCTerm.prop :=
      CoCHasSort.var [CoCTerm.var 0, CoCTerm.prop] 1 CoCTerm.prop rfl
    have hx : CoCHasSort [CoCTerm.var 0, CoCTerm.prop] (CoCTerm.var 0) (CoCTerm.var 1) :=
      CoCHasSort.var [CoCTerm.var 0, CoCTerm.prop] 0 (CoCTerm.var 0) rfl
    have h_inner_pi : CoCHasSort [CoCTerm.prop] (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1)) CoCTerm.prop :=
      CoCHasSort.pi_prop [CoCTerm.prop] (CoCTerm.var 0) (CoCTerm.var 1) CoCTerm.prop (Or.inl rfl) hA_ty hA_in
    have h_inner_lam : CoCHasSort [CoCTerm.prop]
        (CoCTerm.lam (CoCTerm.var 0) (CoCTerm.var 0))
        (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1)) :=
      CoCHasSort.lam_pi [CoCTerm.prop] (CoCTerm.var 0) (CoCTerm.var 0) (CoCTerm.var 1) CoCTerm.prop
        (Or.inl rfl) h_inner_pi hx
    have h_outer_pi : CoCHasSort []
        (CoCTerm.pi CoCTerm.prop (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1))) CoCTerm.prop :=
      CoCHasSort.pi_prop [] CoCTerm.prop (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1)) CoCTerm.type
        (Or.inr rfl) (CoCHasSort.prop_type []) h_inner_pi
    exact CoCHasSort.lam_pi [] CoCTerm.prop
      (CoCTerm.lam (CoCTerm.var 0) (CoCTerm.var 0))
      (CoCTerm.pi (CoCTerm.var 0) (CoCTerm.var 1))
      CoCTerm.prop (Or.inl rfl) h_outer_pi h_inner_lam
  · intro ctx s h
    exact coc_no_type_aux h rfl

inductive MeanOp where
  | plus | minus | left | right | dot | comma | openBr | closeBr

structure CoCBuildState where
  tape   : List CoCTerm
  stack  : List CoCTerm
  frames : List (List CoCTerm × CoCTerm)
  head   : Int

def stepMeanOp (st : CoCBuildState) : MeanOp → CoCBuildState
  | MeanOp.plus => { st with stack := st.stack ++ [CoCTerm.prop] }
  | MeanOp.right => { st with head := st.head + 1 }
  | MeanOp.left => { st with head := st.head - 1 }
  | MeanOp.dot => { st with stack := st.stack }
  | MeanOp.minus =>
    match st.stack.reverse with
    | [] => st
    | top :: revRest =>
      match top with
      | CoCTerm.lam a b => { st with stack := (CoCTerm.pi a b :: revRest).reverse }
      | CoCTerm.prop => st
      | CoCTerm.type => st
      | CoCTerm.var _ => st
      | CoCTerm.app _ _ => st
      | CoCTerm.pi _ _ => st
  | MeanOp.comma =>
    match st.stack.reverse with
    | [] => st
    | a :: revRest =>
      match revRest with
      | [] => st
      | f :: rest => { st with stack := (CoCTerm.app f a :: rest).reverse }
  | MeanOp.openBr =>
    match st.stack.reverse with
    | [] => st
    | a :: revRest =>
      { tape := st.tape ++ [a]
      , stack := []
      , frames := st.frames ++ [(revRest.reverse, a)]
      , head := st.head }
  | MeanOp.closeBr =>
    match st.frames.reverse with
    | [] => st
    | p :: revFrames =>
      match st.tape.reverse with
      | [] => st
      | _ :: revTape =>
        let body := match st.stack.reverse with | b :: _ => b | [] => CoCTerm.var 0
        { tape := revTape.reverse
        , stack := p.1 ++ [CoCTerm.lam p.2 body]
        , frames := revFrames.reverse
        , head := st.head }

def runMeanOps (initCtx : List CoCTerm) (ops : List MeanOp) : CoCBuildState :=
  ops.foldl stepMeanOp { tape := initCtx, stack := [], frames := [], head := 0 }

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change x :: (xs ++ []) = x :: xs; rw [ih]

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change x :: ((xs ++ ys) ++ zs) = x :: (xs ++ (ys ++ zs)); rw [ih]

private theorem list_reverseAux_eq {α : Type} (xs acc : List α) :
    List.reverseAux xs acc = List.reverseAux xs [] ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change List.reverseAux xs (x :: acc) = List.reverseAux xs [x] ++ acc
    rw [ih (x :: acc), ih [x], list_append_assoc]
    rfl

private theorem list_reverse_cons {α : Type} (a : α) (xs : List α) :
    (a :: xs).reverse = xs.reverse ++ [a] := by
  unfold List.reverse
  exact list_reverseAux_eq xs [a]

private theorem list_reverse_append {α : Type} (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  induction xs with
  | nil => exact (list_append_nil ys.reverse).symm
  | cons x xs ih =>
    change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
    rw [list_reverse_cons, ih, list_reverse_cons, list_append_assoc]

private theorem list_reverse_reverse {α : Type} (xs : List α) : xs.reverse.reverse = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [list_reverse_cons, list_reverse_append, ih]
    rfl

private theorem reverse_snoc_inv {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).reverse = x :: xs.reverse := by
  rw [list_reverse_append]
  rfl

private theorem list_reverse_eq_cons_inv {α : Type} {xs : List α} {a : α} {rest : List α}
    (h : xs.reverse = a :: rest) : xs = rest.reverse ++ [a] := by
  have hr : xs.reverse.reverse = (a :: rest).reverse := congrArg List.reverse h
  rw [list_reverse_reverse, list_reverse_cons] at hr
  exact hr

private theorem frames_append_map_snd (fs : List (List CoCTerm × CoCTerm)) (p : List CoCTerm × CoCTerm) :
    (fs ++ [p]).map Prod.snd = fs.map Prod.snd ++ [p.2] := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    change x.2 :: (xs ++ [p]).map Prod.snd = x.2 :: (xs.map Prod.snd ++ [p.2])
    rw [ih]

private theorem stepMeanOp_preserves_tape_inv (initCtx : List CoCTerm) (st : CoCBuildState) (op : MeanOp)
    (hinv : st.tape = initCtx ++ st.frames.map Prod.snd) :
    (stepMeanOp st op).tape = initCtx ++ (stepMeanOp st op).frames.map Prod.snd := by
  cases op
  · exact hinv
  · unfold stepMeanOp
    cases st.stack.reverse with
    | nil => exact hinv
    | cons top rest => cases top <;> exact hinv
  · exact hinv
  · exact hinv
  · exact hinv
  · unfold stepMeanOp
    cases st.stack.reverse with
    | nil => exact hinv
    | cons a rest => cases rest <;> exact hinv
  · unfold stepMeanOp
    cases st.stack.reverse with
    | nil => exact hinv
    | cons a revRest =>
      change st.tape ++ [a] = initCtx ++ (st.frames ++ [(revRest.reverse, a)]).map Prod.snd
      rw [hinv, frames_append_map_snd, list_append_assoc]
  · unfold stepMeanOp
    cases hf : st.frames.reverse with
    | nil => exact hinv
    | cons p revFrames =>
      cases p with
      | mk savedStack a =>
        have hfs : st.frames = revFrames.reverse ++ [(savedStack, a)] := list_reverse_eq_cons_inv hf
        have ht_eq : st.tape = (initCtx ++ revFrames.reverse.map Prod.snd) ++ [a] := by
          rw [hinv, hfs, frames_append_map_snd, list_append_assoc]
        have ht_rev : st.tape.reverse = a :: (initCtx ++ revFrames.reverse.map Prod.snd).reverse := by
          rw [ht_eq, reverse_snoc_inv]
        rw [ht_rev]
        change (initCtx ++ revFrames.reverse.map Prod.snd).reverse.reverse =
          initCtx ++ revFrames.reverse.map Prod.snd
        exact list_reverse_reverse _

private theorem foldl_stepMeanOp_inv (initCtx : List CoCTerm) (ops : List MeanOp) (st : CoCBuildState)
    (hinv : st.tape = initCtx ++ st.frames.map Prod.snd) :
    (ops.foldl stepMeanOp st).tape = initCtx ++ (ops.foldl stepMeanOp st).frames.map Prod.snd := by
  induction ops generalizing st with
  | nil => exact hinv
  | cons op ops ih =>
    exact ih (stepMeanOp st op) (stepMeanOp_preserves_tape_inv initCtx st op hinv)

-- Theorem 17: Open-Scopes == 0 Axiom Isolation Invariant of 0hq/mean 8-Op Builder
theorem mean_coc_open_scopes_zero_axiom_isolation (initCtx : List CoCTerm) (ops : List MeanOp) :
    (runMeanOps initCtx ops).tape = initCtx ++ (runMeanOps initCtx ops).frames.map Prod.snd ∧
    ((runMeanOps initCtx ops).frames.length = 0 → (runMeanOps initCtx ops).tape = initCtx) := by
  have hinv := foldl_stepMeanOp_inv initCtx ops { tape := initCtx, stack := [], frames := [], head := 0 }
    (list_append_nil initCtx).symm
  exact ⟨hinv, fun h0 => by
    cases hfr : (runMeanOps initCtx ops).frames with
    | nil =>
      have hinv' : (runMeanOps initCtx ops).tape = initCtx ++ (runMeanOps initCtx ops).frames.map Prod.snd := hinv
      rw [hinv', hfr]
      exact list_append_nil initCtx
    | cons _ _ => rw [hfr] at h0; exact absurd h0 (Nat.noConfusion)⟩

-- Theorem 18: de Bruijn Shift Identity (amount = 0) and Scope Bound Preservation
def cocClosedAt (k : Nat) : CoCTerm → Prop
  | CoCTerm.prop => True
  | CoCTerm.type => True
  | CoCTerm.var i => i < k
  | CoCTerm.app f a => cocClosedAt k f ∧ cocClosedAt k a
  | CoCTerm.lam a b => cocClosedAt k a ∧ cocClosedAt (k + 1) b
  | CoCTerm.pi a b => cocClosedAt k a ∧ cocClosedAt (k + 1) b

private theorem cocShift_zero_aux (t : CoCTerm) : ∀ cutoff : Nat, cocShift t 0 cutoff = t := by
  induction t with
  | prop => intro _; rfl
  | type => intro _; rfl
  | var i =>
    intro cutoff
    unfold cocShift
    cases decide (cutoff ≤ i) <;> rfl
  | app f a ihf iha =>
    intro cutoff
    change CoCTerm.app (cocShift f 0 cutoff) (cocShift a 0 cutoff) = CoCTerm.app f a
    rw [ihf cutoff, iha cutoff]
  | lam a b iha ihb =>
    intro cutoff
    change CoCTerm.lam (cocShift a 0 cutoff) (cocShift b 0 (cutoff + 1)) = CoCTerm.lam a b
    rw [iha cutoff, ihb (cutoff + 1)]
  | pi a b iha ihb =>
    intro cutoff
    change CoCTerm.pi (cocShift a 0 cutoff) (cocShift b 0 (cutoff + 1)) = CoCTerm.pi a b
    rw [iha cutoff, ihb (cutoff + 1)]

private theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (d : Nat) : a + d < b + d := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  have h1 : b + d = (a + d) + 1 + k := by
    rw [hk]
    change (a + 1) + k + d = a + d + 1 + k
    rw [Nat.add_assoc (a + 1) k d, Nat.add_assoc a 1 (k + d), Nat.add_comm 1 (k + d),
        Nat.add_comm k d, ← Nat.add_assoc a (d + k) 1, ← Nat.add_assoc a d k,
        Nat.add_assoc (a + d) k 1, Nat.add_comm k 1, ← Nat.add_assoc (a + d) 1 k]
  rw [h1]
  exact Nat.le_add_right ((a + d) + 1) k

private theorem cocShift_closed_aux (t : CoCTerm) :
    ∀ k d c : Nat, cocClosedAt k t → cocClosedAt (k + d) (cocShift t d c) := by
  induction t with
  | prop => intro _ _ _ _; exact True.intro
  | type => intro _ _ _ _; exact True.intro
  | var i =>
    intro k d c hik
    unfold cocShift
    cases decide (c ≤ i)
    · exact nat_le_trans hik (Nat.le_add_right k d)
    · exact nat_add_lt_add_right hik d
  | app f a ihf iha =>
    intro k d c hfa
    exact ⟨ihf k d c hfa.1, iha k d c hfa.2⟩
  | lam a b iha ihb =>
    intro k d c hab
    refine ⟨iha k d c hab.1, ?_⟩
    have hsucc : (k + d) + 1 = (k + 1) + d := (nat_succ_add k d).symm
    rw [hsucc]
    exact ihb (k + 1) d (c + 1) hab.2
  | pi a b iha ihb =>
    intro k d c hab
    refine ⟨iha k d c hab.1, ?_⟩
    have hsucc : (k + d) + 1 = (k + 1) + d := (nat_succ_add k d).symm
    rw [hsucc]
    exact ihb (k + 1) d (c + 1) hab.2

theorem mean_coc_debruijn_shift_zero_and_scope_bound (t : CoCTerm) (k d c : Nat) :
    cocShift t 0 c = t ∧ (cocClosedAt k t → cocClosedAt (k + d) (cocShift t d c)) :=
  ⟨cocShift_zero_aux t c, cocShift_closed_aux t k d c⟩

-- Theorem 19: 0hq/mean PR#1 Checked 64-bit Arithmetic Soundness
def inI64Range (x : Int) : Prop := i64MinBound ≤ x ∧ x ≤ i64MaxBound

def inI64Bool (x : Int) : Bool := decide (i64MinBound ≤ x) && decide (x ≤ i64MaxBound)

def addChecked64 (a b : Int) : Option Int :=
  match inI64Bool (a + b) with
  | true => some (a + b)
  | false => none

theorem mean_pr1_checked_int_overflow_soundness (a b c : Int) :
    (addChecked64 a b = some c → c = a + b ∧ inI64Range c) ∧
    addChecked64 i64MaxBound 1 = none ∧
    addChecked64 i64MinBound (-1) = none := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  unfold addChecked64 at h
  cases hb : inI64Bool (a + b)
  · rw [hb] at h; cases h
  · rw [hb] at h
    have hc : a + b = c := Option.some.inj h
    rw [hc] at hb
    unfold inI64Bool at hb
    have hboth : decide (i64MinBound ≤ c) = true ∧ decide (c ≤ i64MaxBound) = true := by
      cases h1 : decide (i64MinBound ≤ c) <;> cases h2 : decide (c ≤ i64MaxBound) <;>
        rw [h1, h2] at hb <;> cases hb
      exact ⟨rfl, rfl⟩
    exact ⟨hc.symm, ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩⟩

-- ===========================================================================
-- Section 4: Historical Corpus & Relational/Algebraic Bridges (Theorems 20..24)
-- ===========================================================================

-- Theorem 20: Al-Khwarizmi al-Jabr wa-l-Muqabala Group-Completion Equivalence
theorem khwarizmi_al_jabr_muqabala_group_completion_iff
    (a b c d : Nat) (rp rn sp sn : List Int) :
    (ofPair a b = ofPair c d ↔ a + d = c + b) ∧
    ((∀ k : Nat, zAt (zsub rp rn) k = zAt (zsub sp sn) k) ↔
     (∀ k : Nat, zAt (zadd rp sn) k = zAt (zadd sp rn) k)) := by
  refine ⟨⟨ofPair_cross_of_eq, ofPair_eq_of_cross⟩, ?_⟩
  constructor
  · intro h k
    have hk := h k
    rw [zsub, zsub, zAt_zadd, zAt_zadd, zAt_zneg, zAt_zneg] at hk
    have hadd : (zAt rp k + -(zAt rn k)) + (zAt rn k + zAt sn k) =
        (zAt sp k + -(zAt sn k)) + (zAt rn k + zAt sn k) := congrArg (· + (zAt rn k + zAt sn k)) hk
    rw [int_add_assoc (zAt rp k) (-(zAt rn k)) (zAt rn k + zAt sn k),
        ← int_add_assoc (-(zAt rn k)) (zAt rn k) (zAt sn k),
        int_add_left_neg (zAt rn k), int_zero_add] at hadd
    rw [int_add_comm (zAt rn k) (zAt sn k),
        int_add_assoc (zAt sp k) (-(zAt sn k)) (zAt sn k + zAt rn k),
        ← int_add_assoc (-(zAt sn k)) (zAt sn k) (zAt rn k),
        int_add_left_neg (zAt sn k), int_zero_add] at hadd
    rw [zAt_zadd, zAt_zadd]
    exact hadd
  · intro h k
    have hk := h k
    rw [zAt_zadd, zAt_zadd] at hk
    have hL : (zAt rp k + zAt sn k) + (-(zAt rn k) + -(zAt sn k)) = zAt rp k + -(zAt rn k) := by
      rw [int_add_comm (-(zAt rn k)) (-(zAt sn k)),
          int_add_assoc (zAt rp k) (zAt sn k) (-(zAt sn k) + -(zAt rn k)),
          ← int_add_assoc (zAt sn k) (-(zAt sn k)) (-(zAt rn k)),
          int_add_right_neg (zAt sn k), int_zero_add]
    have hR : (zAt sp k + zAt rn k) + (-(zAt rn k) + -(zAt sn k)) = zAt sp k + -(zAt sn k) := by
      rw [int_add_assoc (zAt sp k) (zAt rn k) (-(zAt rn k) + -(zAt sn k)),
          ← int_add_assoc (zAt rn k) (-(zAt rn k)) (-(zAt sn k)),
          int_add_right_neg (zAt rn k), int_zero_add]
    have hadd : (zAt rp k + zAt sn k) + (-(zAt rn k) + -(zAt sn k)) =
        (zAt sp k + zAt rn k) + (-(zAt rn k) + -(zAt sn k)) :=
      congrArg (· + (-(zAt rn k) + -(zAt sn k))) hk
    rw [hL, hR] at hadd
    rw [zsub, zsub, zAt_zadd, zAt_zadd, zAt_zneg, zAt_zneg]
    exact hadd

-- Theorem 21: Jamshid al-Kashi Sexagesimal Positional Carry Exactness
def sexaEvalLSB : List Nat → Nat
  | [] => 0
  | d :: ds => d + kashiSexaBase * sexaEvalLSB ds

def sexaEvalMSB (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => kashiSexaBase * acc + d) 0

def natToSexaAux : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | f + 1, c + 1 =>
    let qr := natDivMod (c + 1) kashiSexaBase
    qr.2 :: natToSexaAux f qr.1

def normSexaAux (c : Nat) : List Nat → List Nat
  | [] => natToSexaAux (c + 1) c
  | d :: ds =>
    let qr := natDivMod (d + c) kashiSexaBase
    qr.2 :: normSexaAux qr.1 ds

def normSexa (ds : List Nat) : List Nat := normSexaAux 0 ds

def allDigitsLt60 : List Nat → Bool
  | [] => true
  | d :: ds => decide (d < kashiSexaBase) && allDigitsLt60 ds

private theorem natDivMod_lt_of_ge2 (c : Nat) : (natDivMod (c + 1) kashiSexaBase).1 < c + 1 := by
  unfold kashiSexaBase
  have hspec := natDivModAux_spec (c + 2) (c + 1) 60 0 (Nat.zero_lt_succ 59) (Nat.le_refl (c + 2))
  rw [Nat.zero_mul, Nat.zero_add] at hspec
  let q := (natDivMod (c + 1) 60).1
  let r := (natDivMod (c + 1) 60).2
  change q < c + 1
  change q * 60 + r = c + 1 ∧ r < 60 at hspec
  cases hq : q with
  | zero => exact Nat.zero_lt_succ c
  | succ q' =>
    have hq_le : q ≤ q * 60 := by
      have h60 : 60 = 1 + 59 := rfl
      rw [h60, Nat.mul_add, Nat.mul_one]
      exact Nat.le_add_right q (q * 59)
    have hq_succ_le : q + 1 ≤ q * 60 := by
      rw [hq]
      change (q' + 1) + 1 ≤ (q' + 1) * 60
      have h2 : q' + 1 + 1 ≤ (q' + 1) * 2 := by
        have ht : 2 = 1 + 1 := rfl
        rw [ht, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_add_left 1 q') (q' + 1)
      have h60 : (q' + 1) * 2 ≤ (q' + 1) * 60 := by
        have hdiff : (q' + 1) * 60 = (q' + 1) * 2 + (q' + 1) * 58 := by rw [← Nat.mul_add]
        rw [hdiff]
        exact Nat.le_add_right _ _
      exact nat_le_trans h2 h60
    have h60_le : q * 60 ≤ c + 1 := by
      rw [← hspec.1]
      exact Nat.le_add_right (q * 60) r
    rw [hq] at hq_succ_le h60_le
    change (q' + 1) + 1 ≤ c + 1
    exact nat_le_trans hq_succ_le h60_le

private theorem natToSexaAux_spec :
    ∀ f c : Nat, c < f →
      sexaEvalLSB (natToSexaAux f c) = c ∧ allDigitsLt60 (natToSexaAux f c) = true := by
  intro f
  induction f with
  | zero =>
    intro c hcf
    exact absurd hcf (Nat.not_lt_zero _)
  | succ f ih =>
    intro c hcf
    cases c with
    | zero => exact ⟨rfl, rfl⟩
    | succ c' =>
      change (let qr := natDivMod (c' + 1) kashiSexaBase;
        sexaEvalLSB (qr.2 :: natToSexaAux f qr.1) = c' + 1 ∧
        allDigitsLt60 (qr.2 :: natToSexaAux f qr.1) = true)
      have hdiv : (natDivMod (c' + 1) kashiSexaBase).1 * kashiSexaBase + (natDivMod (c' + 1) kashiSexaBase).2 = c' + 1 ∧
          (natDivMod (c' + 1) kashiSexaBase).2 < kashiSexaBase := by
        have h0 := natDivModAux_spec (c' + 2) (c' + 1) kashiSexaBase 0 (Nat.zero_lt_succ 59) (Nat.le_refl (c' + 2))
        rw [Nat.zero_mul, Nat.zero_add] at h0
        exact h0
      have hlt_c : (natDivMod (c' + 1) kashiSexaBase).1 < c' + 1 := natDivMod_lt_of_ge2 c'
      have hlt_f : (natDivMod (c' + 1) kashiSexaBase).1 < f := nat_le_trans hlt_c (Nat.le_of_succ_le_succ hcf)
      have hrec := ih (natDivMod (c' + 1) kashiSexaBase).1 hlt_f
      refine ⟨?_, ?_⟩
      · change (natDivMod (c' + 1) kashiSexaBase).2 + kashiSexaBase * sexaEvalLSB (natToSexaAux f (natDivMod (c' + 1) kashiSexaBase).1) = c' + 1
        rw [hrec.1, Nat.mul_comm kashiSexaBase _, Nat.add_comm _ ((natDivMod (c' + 1) kashiSexaBase).1 * kashiSexaBase)]
        exact hdiv.1
      · change (decide ((natDivMod (c' + 1) kashiSexaBase).2 < kashiSexaBase) && allDigitsLt60 (natToSexaAux f (natDivMod (c' + 1) kashiSexaBase).1)) = true
        rw [decide_eq_true hdiv.2, hrec.2]
        rfl

private theorem normSexaAux_spec (ds : List Nat) :
    ∀ c : Nat, sexaEvalLSB (normSexaAux c ds) = c + sexaEvalLSB ds ∧ allDigitsLt60 (normSexaAux c ds) = true := by
  induction ds with
  | nil =>
    intro c
    have hs := natToSexaAux_spec (c + 1) c (Nat.le_refl (c + 1))
    rw [← Nat.add_zero c] at hs
    exact hs
  | cons d ds ih =>
    intro c
    change (let qr := natDivMod (d + c) kashiSexaBase;
      sexaEvalLSB (qr.2 :: normSexaAux qr.1 ds) = c + (d + kashiSexaBase * sexaEvalLSB ds) ∧
      allDigitsLt60 (qr.2 :: normSexaAux qr.1 ds) = true)
    have hdiv : (natDivMod (d + c) kashiSexaBase).1 * kashiSexaBase + (natDivMod (d + c) kashiSexaBase).2 = d + c ∧
        (natDivMod (d + c) kashiSexaBase).2 < kashiSexaBase := by
      have h0 := natDivModAux_spec (d + c + 1) (d + c) kashiSexaBase 0 (Nat.zero_lt_succ 59) (Nat.le_refl (d + c + 1))
      rw [Nat.zero_mul, Nat.zero_add] at h0
      exact h0
    have hrec := ih (natDivMod (d + c) kashiSexaBase).1
    refine ⟨?_, ?_⟩
    · change (natDivMod (d + c) kashiSexaBase).2 + kashiSexaBase * sexaEvalLSB (normSexaAux (natDivMod (d + c) kashiSexaBase).1 ds) =
        c + (d + kashiSexaBase * sexaEvalLSB ds)
      rw [hrec.1, Nat.mul_add, Nat.mul_comm kashiSexaBase (natDivMod (d + c) kashiSexaBase).1,
          ← Nat.add_assoc, Nat.add_comm (natDivMod (d + c) kashiSexaBase).2 ((natDivMod (d + c) kashiSexaBase).1 * kashiSexaBase),
          hdiv.1, Nat.add_comm d c, Nat.add_assoc c d (kashiSexaBase * sexaEvalLSB ds)]
    · change (decide ((natDivMod (d + c) kashiSexaBase).2 < kashiSexaBase) && allDigitsLt60 (normSexaAux (natDivMod (d + c) kashiSexaBase).1 ds)) = true
      rw [decide_eq_true hdiv.2, hrec.2]
      rfl

theorem kashi_sexagesimal_positional_carry_exact (ds : List Nat) :
    sexaEvalLSB (normSexa ds) = sexaEvalLSB ds ∧
    allDigitsLt60 (normSexa ds) = true ∧
    sexaEvalMSB kashiSin1Digits = kashiSin1ScaledNum ∧
    normSexa [125, 59] = [5, 1, 1] := by
  have hs := normSexaAux_spec ds 0
  rw [Nat.zero_add] at hs
  exact ⟨hs.1, hs.2, rfl, rfl⟩

-- Theorem 22: Al-Kashi Fixed-Radix Truncation Remainder Wall
private theorem nat_pow_pos_pure {b : Nat} (hb : 0 < b) (k : Nat) : 0 < b ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_succ 0
  | succ k ih =>
    change 0 < (b ^ k) * b
    exact nat_mul_pos ih hb

theorem kashi_fixed_radix_truncation_remainder_wall (val base k : Nat) (hb : 0 < base) :
    let qr1 := natDivMod val base
    let qrk := natDivMod val (base ^ k)
    (qr1.1 * base + qr1.2 = val ∧ qr1.2 < base) ∧
    (qrk.1 * (base ^ k) + qrk.2 = val ∧ qrk.2 < base ^ k) := by
  have h1 := natDivModAux_spec (val + 1) val base 0 hb (Nat.le_refl (val + 1))
  rw [Nat.zero_mul, Nat.zero_add] at h1
  have hkpos : 0 < base ^ k := nat_pow_pos_pure hb k
  have hk := natDivModAux_spec (val + 1) val (base ^ k) 0 hkpos (Nat.le_refl (val + 1))
  rw [Nat.zero_mul, Nat.zero_add] at hk
  exact ⟨h1, hk⟩

-- Theorem 23: NVIDIA/auto-ontology Exact Fraction FK Containment & Dense-ID Ambiguity Trap
def fkContainmentPasses (hits total : Nat) : Bool :=
  decide (0 < total) && decide (fkContainmentNum * total ≤ fkContainmentDen * hits)

def allShortValues (lens : List Nat) : Bool :=
  lens.all (fun len => decide (len < 3))

def denseRange1ToAux : Nat → List Nat
  | 0 => []
  | n + 1 => denseRange1ToAux n ++ [n + 1]

def listContainsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || listContainsNat x ys

def countHitsNat (fks pks : List Nat) : Nat :=
  match fks with
  | [] => 0
  | x :: xs => (match listContainsNat x pks with | true => 1 | false => 0) + countHitsNat xs pks

def fkContainmentListPasses (fks pks : List Nat) : Bool :=
  fkContainmentPasses (countHitsNat fks pks) fks.length

def natDecLenAux : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, x =>
    match decide (x < 10) with
    | true => 1
    | false => 1 + natDecLenAux f (natDivMod x 10).1

def natDecLen (x : Nat) : Nat := natDecLenAux (x + 1) x

private theorem denseRange1ToAux_length (n : Nat) : (denseRange1ToAux n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold denseRange1ToAux
    rw [list_length_append, ih]
    rfl

private theorem listContainsNat_append (x : Nat) (xs ys : List Nat) :
    listContainsNat x (xs ++ ys) = (listContainsNat x xs || listContainsNat x ys) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    change (decide (x = y) || listContainsNat x (xs ++ ys)) = ((decide (x = y) || listContainsNat x xs) || listContainsNat x ys)
    rw [ih]
    cases decide (x = y) <;> rfl

private theorem mem_denseRange1ToAux (n x : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    listContainsNat x (denseRange1ToAux n) = true := by
  induction n with
  | zero => exact absurd (nat_le_trans hx1 hxn) (Nat.not_lt_zero _)
  | succ n ih =>
    unfold denseRange1ToAux
    rw [listContainsNat_append]
    rcases Nat.eq_or_lt_of_le hxn with rfl | hlt
    · have hR : listContainsNat (n + 1) [n + 1] = true := by
        change (decide (n + 1 = n + 1) || false) = true
        rw [decide_eq_true rfl]
        rfl
      rw [hR]
      cases listContainsNat (n + 1) (denseRange1ToAux n) <;> rfl
    · rw [ih (Nat.le_of_succ_le_succ hlt)]
      rfl

private theorem mem_denseRange1ToAux_bounds (m x : Nat) :
    listContainsNat x (denseRange1ToAux m) = true → 1 ≤ x ∧ x ≤ m := by
  induction m with
  | zero =>
    intro h
    cases h
  | succ m ih =>
    intro h
    unfold denseRange1ToAux at h
    rw [listContainsNat_append] at h
    cases hL : listContainsNat x (denseRange1ToAux m)
    · rw [hL] at h
      unfold listContainsNat at h
      cases hd : decide (x = m + 1) <;> rw [hd] at h
      · cases h
      · rw [of_decide_eq_true hd]
        exact ⟨Nat.zero_lt_succ m, Nat.le_refl (m + 1)⟩
    · have hb := ih hL
      exact ⟨hb.1, Nat.le_succ_of_le hb.2⟩

private theorem countHitsNat_eq_length (xs pks : List Nat)
    (h : ∀ x : Nat, listContainsNat x xs = true → listContainsNat x pks = true) :
    countHitsNat xs pks = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy_in : listContainsNat y (y :: ys) = true := by
      unfold listContainsNat
      rw [decide_eq_true rfl]
      rfl
    have hy : listContainsNat y pks = true := h y hy_in
    have ih' : countHitsNat ys pks = ys.length := ih (fun x hx => by
      apply h x
      unfold listContainsNat
      rw [hx]
      cases decide (x = y) <;> rfl)
    unfold countHitsNat
    rw [hy, ih', Nat.add_comm 1 ys.length]
    rfl

private theorem natDivMod_10_lt_10 (x : Nat) (hx : x < 100) : (natDivMod x 10).1 < 10 := by
  have hspec := natDivModAux_spec (x + 1) x 10 0 (Nat.zero_lt_succ 9) (Nat.le_refl (x + 1))
  rw [Nat.zero_mul, Nat.zero_add] at hspec
  exact nat_lt_of_not_le (fun hge => by
    have h100 : 100 ≤ (natDivMod x 10).1 * 10 := by
      rcases nat_exists_add_of_le hge with ⟨k, hk⟩
      rw [hk, nat_add_mul]
      exact Nat.le_add_right (10 * 10) (k * 10)
    have hle : 100 ≤ x := by
      rw [← hspec.1]
      exact nat_le_trans h100 (Nat.le_add_right _ _)
    exact nat_not_succ_le_self 100 (nat_le_trans (Nat.succ_le_succ hle) hx))

private theorem natDecLen_lt_3 (x : Nat) (hx : x < 100) : natDecLen x < 3 := by
  cases x with
  | zero => decide
  | succ x' =>
    unfold natDecLen natDecLenAux
    cases h10 : decide (x' + 1 < 10)
    · change 1 + (match decide ((natDivMod (x' + 1) 10).1 < 10) with
        | true => 1 | false => 1 + natDecLenAux x' (natDivMod (natDivMod (x' + 1) 10).1 10).1) < 3
      rw [decide_eq_true (natDivMod_10_lt_10 (x' + 1) hx)]
      exact Nat.le_refl 3
    · exact Nat.le_succ 2

private theorem allShortValues_map_natDecLen (xs : List Nat)
    (h : ∀ x : Nat, listContainsNat x xs = true → x < 100) :
    allShortValues (xs.map natDecLen) = true := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy_in : listContainsNat y (y :: ys) = true := by
      unfold listContainsNat
      rw [decide_eq_true rfl]
      rfl
    have hy : natDecLen y < 3 := natDecLen_lt_3 y (h y hy_in)
    have ih' : allShortValues (ys.map natDecLen) = true := ih (fun x hx => by
      apply h x
      unfold listContainsNat
      rw [hx]
      cases decide (x = y) <;> rfl)
    change (decide (natDecLen y < 3) && allShortValues (ys.map natDecLen)) = true
    rw [decide_eq_true hy, ih']
    rfl

theorem auto_ontology_fk_containment_and_dense_id_trap :
    (∀ hits total : Nat, fkContainmentPasses hits total = true ↔ (0 < total ∧ 9 * total ≤ 10 * hits)) ∧
    fkContainmentPasses 9 10 = true ∧
    fkContainmentPasses 8 10 = false ∧
    (∀ m n : Nat, 0 < m → m ≤ n →
      countHitsNat (denseRange1ToAux m) (denseRange1ToAux n) = m ∧
      fkContainmentListPasses (denseRange1ToAux m) (denseRange1ToAux n) = true) ∧
    (∀ m : Nat, m < 100 → allShortValues ((denseRange1ToAux m).map natDecLen) = true) ∧
    fkContainmentListPasses (denseRange1ToAux 3) (denseRange1ToAux 50) = true ∧
    allShortValues ((denseRange1ToAux 3).map natDecLen) = true := by
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · intro hits total
    unfold fkContainmentPasses fkContainmentNum fkContainmentDen
    constructor
    · intro h
      cases h1 : decide (0 < total) <;> cases h2 : decide (9 * total ≤ 10 * hits)
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
      · exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    · intro ⟨hpos, hle⟩
      rw [decide_eq_true hpos, decide_eq_true hle]
      rfl
  · intro m n hm hmn
    have hcount : countHitsNat (denseRange1ToAux m) (denseRange1ToAux n) = m := by
      have h1 := countHitsNat_eq_length (denseRange1ToAux m) (denseRange1ToAux n) (fun x hx => by
        have hb := mem_denseRange1ToAux_bounds m x hx
        exact mem_denseRange1ToAux n x hb.1 (nat_le_trans hb.2 hmn))
      rw [h1, denseRange1ToAux_length]
    refine ⟨hcount, ?_⟩
    unfold fkContainmentListPasses fkContainmentPasses fkContainmentNum fkContainmentDen
    rw [hcount, denseRange1ToAux_length, decide_eq_true hm]
    have hle : 9 * m ≤ 10 * m := by
      have h10 : 10 * m = 9 * m + 1 * m := by
        have h91 : 10 = 9 + 1 := rfl
        rw [h91, nat_add_mul]
      rw [h10]
      exact Nat.le_add_right (9 * m) (1 * m)
    rw [decide_eq_true hle]
    rfl
  · intro m hm
    exact allShortValues_map_natDecLen (denseRange1ToAux m) (fun x hx => by
      have hb := mem_denseRange1ToAux_bounds m x hx
      exact nat_le_trans (Nat.succ_le_succ hb.2) hm)

-- Theorem 24: Compositional Filter + Join Incremental Delta Commutativity
private theorem zAt_zfilterFrom (idx : Nat) (p : Nat → Bool) (xs : List Int) (k : Nat) :
    zAt (zfilterFrom idx p xs) k = match p (idx + k) with | true => zAt xs k | false => 0 := by
  induction xs generalizing idx k with
  | nil =>
    cases p (idx + k) <;> rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [Nat.add_zero]
      unfold zfilterFrom
      cases hp : p idx <;> rfl
    | succ k' =>
      change zAt (zfilterFrom (idx + 1) p xs) k' = match p (idx + (k' + 1)) with | true => zAt xs k' | false => 0
      rw [ih (idx + 1) k', nat_succ_add idx k', Nat.add_assoc idx k' 1]

theorem zset_filter_join_incremental_commutes
    (p : Nat → Bool) (r dr s ds : List Int) (k : Nat) :
    zAt (zfilter p (zmul (zadd r dr) (zadd s ds))) k =
    zAt (zfilter p (zmul r s)) k +
    zAt (zfilter p (zadd (zmul dr s) (zadd (zmul r ds) (zmul dr ds)))) k := by
  unfold zfilter
  rw [zAt_zfilterFrom, zAt_zfilterFrom, zAt_zfilterFrom]
  rw [Nat.zero_add]
  cases p k
  · exact (int_zero_add 0).symm
  · exact zset_equijoin_bilinear_delta_universal r dr s ds k

end ZSetIncrementalAndCoC

