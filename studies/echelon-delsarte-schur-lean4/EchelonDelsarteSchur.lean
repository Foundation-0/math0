/-
Pure-Init Lean 4.36.0 Formalization (CPU-Only):
Zero external imports (0 Mathlib, 0 Std), 0 sorry, 0 axioms, 0 native_decide,
0 bv_decide, 0 omega, 0 simp, 0 dsimp, 0 ac_rfl, 0 Classical.choice / propext / Quot.sound.

Family 1 (hexagonmath 2611.00174v1 & 2611.00175v1 Exact Rational & Q(sqrt(3)) Certificates, 12 Theorems):
  1. `eighth_turn_r4_neg_id_and_r8_id`
  2. `eighth_turn_preserves_inner_product_and_norm`
  3. `zsqrt3_ring_norm_multiplicative_and_hagedorn_unit`
  4. `hawking_page_hagedorn_single_letter_exact`
  5. `pt13_schur_elimination_and_scheme_invariance`
  6. `app_g_table4_row8_and_hex_shell_bounds`
  7. `cutoff_counterterm_four_thirds_exact_cancellation`
  8. `cutoff_discrete_uv_sum_telescoping_and_omission_obstruction`
  9. `delsarte_zonal_p2_psd_and_cross_polytope_bound`
 10. `delsarte_e8_and_s3_v120_rational_certificates`
 11. `gauss_sum_legendre_orthogonality_p7_and_p11`
 12. `paley_conference_orthogonality_p7_p11_and_kronecker`

Family 2 (evolving-machines-lab/echelon-lean Pure-Init Reconstruction, 9 Theorems):
 13. `echelon_headtail_tail_perp_universal`
 14. `echelon_headtail_gram_split_universal`
 15. `echelon_headtail_frob_tail_and_align_universal`
 16. `echelon_cost_ht_le_and_ns5_speedup_universal`
 17. `echelon_row_swap_preserves_solutions_and_det`
 18. `echelon_row_scale_preserves_solutions_and_det`
 19. `echelon_row_elim_and_bareiss_condensation_exact`
 20. `echelon_bareiss_op_count_mnr_bound`
 21. `echelon_rank_deficiency_and_adjugate_singularity`

Family 3 (Historical-Corpus Interposition: Al-Samaw'al & Al-Kashi, 3 Theorems):
 22. `samawal_poly_table_algebra_and_ruffini_division`
 23. `kashi_horner_table_and_cubic_polish_contraction`
 24. `samawal_pyramidal_sum_and_triangular_backsub_unique`
-/

namespace EchelonDelsarteSchur

-- ===========================================================================
-- Cross-Bound Specification Constants
-- ===========================================================================

def expectedTheoremCount : Nat := 24
def hagedornYA : Int := 2
def hagedornYB : Int := -1
def hagedornXA : Int := 7
def hagedornXB : Int := -4
def appGRow8TargetNum : Int := 3476
def appGRow8TargetDen : Int := 1000
def cutoffCountertermNum : Int := -4
def cutoffCountertermDen : Int := 3
def delsarteE8Bound : Nat := 240
def delsarteS3V120SNum : Int := 17
def delsarteS3V120SDen : Int := 21
def delsarteS3V120Floor : Nat := 132
def delsarteS3V720Card : Nat := 720
def paleyP7 : Int := 7
def paleyP11 : Int := 11
def costHtConst : Nat := 48
def costNs5Const : Nat := 20
def bareissOpConst : Nat := 3

-- ===========================================================================
-- Section 1: Pure-Init Zero-Axiom Nat, Int Ring/Order, Reflective Poly & sumFin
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
    have hsucc : (m + 1) + k = (m + k) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hsucc, Nat.succ_sub_succ]
    exact ih

private theorem nat_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases nat_exists_add_of_le hab with ⟨k1, rfl⟩
  rcases nat_exists_add_of_le hbc with ⟨k2, rfl⟩
  rw [Nat.add_assoc]
  exact Nat.le_add_right a (k1 + k2)

private theorem nat_mul_left_cancel {c a b : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  rcases Nat.le_total a b with hab | hba
  · rcases nat_exists_add_of_le hab with ⟨k, rfl⟩
    rw [Nat.mul_add] at h
    have h0 : c * a + 0 = c * a + c * k := by rw [Nat.add_zero]; exact h
    have hck : 0 = c * k := Nat.add_left_cancel h0
    cases k with
    | zero => rw [Nat.add_zero]
    | succ m =>
      have hpos : 0 < c * (m + 1) := by
        rcases nat_exists_add_of_le hc with ⟨c', hc'⟩
        have hc1 : c = c' + 1 := by rw [hc', Nat.add_comm]
        rw [hc1, Nat.mul_add, Nat.mul_one]
        exact Nat.zero_lt_succ _
      rw [← hck] at hpos
      exact absurd hpos (Nat.not_lt_zero 0)
  · rcases nat_exists_add_of_le hba with ⟨k, rfl⟩
    rw [Nat.mul_add] at h
    have h0 : c * b + c * k = c * b + 0 := by rw [Nat.add_zero]; exact h
    have hck : c * k = 0 := Nat.add_left_cancel h0
    cases k with
    | zero => rw [Nat.add_zero]
    | succ m =>
      have hpos : 0 < c * (m + 1) := by
        rcases nat_exists_add_of_le hc with ⟨c', hc'⟩
        have hc1 : c = c' + 1 := by rw [hc', Nat.add_comm]
        rw [hc1, Nat.mul_add, Nat.mul_one]
        exact Nat.zero_lt_succ _
      rw [hck] at hpos
      exact absurd hpos (Nat.not_lt_zero 0)

-- Pair-based Zero-Axiom Int Ring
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

private theorem int_add_left_cancel {a b c : Int} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun t => -a + t) h
  rw [← int_add_assoc, ← int_add_assoc, int_add_left_neg, int_zero_add, int_zero_add] at h1
  exact h1

private theorem int_eq_zero_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun t => t + b) h
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_zero_add] at h1
  exact h1

private theorem int_mul_eq_zero_or {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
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
          have hnz : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
          have hpos : 0 < (m' + 1) * (n' + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            exact Nat.zero_lt_succ _
          rw [hnz] at hpos
          exact absurd hpos (Nat.not_lt_zero 0)
      | negSucc n' =>
        have h1 : Int.negOfNat ((m' + 1) * (n' + 1)) = 0 := h
        have hpos : 0 < (m' + 1) * (n' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.zero_lt_succ _
        rcases nat_exists_add_of_le hpos with ⟨k, hk⟩
        have hk1 : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hk1] at h1
        exact Int.noConfusion h1
  | negSucc m' =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        have h1 : Int.negOfNat ((m' + 1) * (n' + 1)) = 0 := h
        have hpos : 0 < (m' + 1) * (n' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.zero_lt_succ _
        rcases nat_exists_add_of_le hpos with ⟨k, hk⟩
        have hk1 : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hk1] at h1
        exact Int.noConfusion h1
    | negSucc n' =>
      have hnz : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (m' + 1) * (n' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.zero_lt_succ _
      rw [hnz] at hpos
      exact absurd hpos (Nat.not_lt_zero 0)

private theorem int_mul_left_cancel {c a b : Int} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  rcases int_mul_eq_zero_or hsub with hc0 | hab0
  · exact absurd hc0 hc
  · exact int_eq_zero_of_sub_eq_zero hab0

-- Zero-Axiom Int Order
private theorem int_le_of_nonneg_sub {a b : Int} (h : Int.NonNeg (b - a)) : a ≤ b := h

private theorem int_nonneg_of_le_zero {a : Int} (h : (0 : Int) ≤ a) : Int.NonNeg a := by
  have h1 : Int.NonNeg (a - 0) := h
  rw [int_sub_zero] at h1
  exact h1

private theorem int_le_zero_of_nonneg {a : Int} (h : Int.NonNeg a) : (0 : Int) ≤ a := by
  apply int_le_of_nonneg_sub
  rw [int_sub_zero]
  exact h

private theorem int_nonneg_of_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  int_le_zero_of_nonneg (Int.NonNeg.mk n)

private theorem int_le_refl (x : Int) : x ≤ x := by
  apply int_le_of_nonneg_sub
  rw [int_sub_self]
  exact Int.NonNeg.mk 0

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n => exact int_nonneg_of_ofNat (n * n)
  | negSucc n => exact int_nonneg_of_ofNat ((n + 1) * (n + 1))

private theorem int_add_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a + b := by
  have ha' : Int.NonNeg a := int_nonneg_of_le_zero ha
  have hb' : Int.NonNeg b := int_nonneg_of_le_zero hb
  cases ha' with
  | mk m =>
    cases hb' with
    | mk n => exact int_nonneg_of_ofNat (m + n)

private theorem int_mul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a * b := by
  have ha' : Int.NonNeg a := int_nonneg_of_le_zero ha
  have hb' : Int.NonNeg b := int_nonneg_of_le_zero hb
  cases ha' with
  | mk m =>
    cases hb' with
    | mk n => exact int_nonneg_of_ofNat (m * n)

private theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply int_le_of_nonneg_sub
  have heq : c - a = (c - b) + (b - a) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    rw [int_add_assoc, ← int_add_assoc (-b) b (-a), int_add_left_neg, int_zero_add]
  rw [heq]
  have h1 : (0 : Int) ≤ c - b := int_le_zero_of_nonneg hbc
  have h2 : (0 : Int) ≤ b - a := int_le_zero_of_nonneg hab
  exact int_nonneg_of_le_zero (int_add_nonneg h1 h2)

private theorem int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b :=
  int_nonneg_of_le_zero h

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a :=
  int_le_zero_of_nonneg h

private theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  apply int_le_of_sub_nonneg
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]
  rw [heq]
  exact int_add_nonneg (int_sub_nonneg_of_le hab) (int_sub_nonneg_of_le hcd)

private theorem int_mul_nonpos_of_nonneg_nonpos {a b : Int} (ha : (0 : Int) ≤ a) (hb : b ≤ (0 : Int)) :
    a * b ≤ (0 : Int) := by
  have hb' : (0 : Int) ≤ -b := by
    have h := int_sub_nonneg_of_le hb
    rw [int_sub_eq_add_neg, int_zero_add] at h
    exact h
  have hmul := int_mul_nonneg ha hb'
  apply int_le_of_sub_nonneg
  rw [int_sub_eq_add_neg, int_zero_add, ← int_mul_neg]
  exact hmul

private theorem int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : (0 : Int) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  apply int_le_of_sub_nonneg
  rw [← int_mul_sub]
  exact int_mul_nonneg hc (int_sub_nonneg_of_le hab)

private theorem int_exists_ofNat_of_nonneg {z : Int} (h : Int.NonNeg z) : ∃ k : Nat, z = Int.ofNat k := by
  cases h with
  | mk k => exact ⟨k, rfl⟩

private theorem int_ofNat_le_ofNat_iff {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) : m ≤ n := by
  rcases int_exists_ofNat_of_nonneg h with ⟨k, hk⟩
  have heq : Int.ofNat n = Int.ofNat m + Int.ofNat k := by
    have h2 := congrArg (fun t => t + Int.ofNat m) hk
    rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero, int_add_comm] at h2
    exact h2
  have hnat : n = m + k := Int.ofNat.inj heq
  rw [hnat]
  exact Nat.le_add_right m k

-- ===========================================================================
-- Reflective Zero-Axiom Multivariate Int Polynomial Normalizer (PE)
-- ===========================================================================

private inductive PE where
  | c : Int → PE
  | v : Nat → PE
  | add : PE → PE → PE
  | neg : PE → PE
  | mul : PE → PE → PE

private def peSub (a b : PE) : PE := PE.add a (PE.neg b)

private def peEval (env : Nat → Int) : PE → Int
  | PE.c k => k
  | PE.v i => env i
  | PE.add a b => peEval env a + peEval env b
  | PE.neg a => -(peEval env a)
  | PE.mul a b => peEval env a * peEval env b

private def monEval (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => env i * monEval env is

private def nfEval (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * monEval env m + nfEval env rest

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => natCmp a b

private theorem natCmp_eq_imp {a b : Nat} (h : natCmp a b = Ordering.eq) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => exact Ordering.noConfusion h
  | succ a' ih =>
    cases b with
    | zero => exact Ordering.noConfusion h
    | succ b' => exact congrArg Nat.succ (ih h)

private def monIns (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js =>
    match natLeBool i j with
    | true => i :: j :: js
    | false => j :: monIns i js

private def monMul : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => monIns x (monMul xs ys)

private def monCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | Ordering.lt => Ordering.lt
    | Ordering.gt => Ordering.gt
    | Ordering.eq => monCmp xs ys

private def isZ : Int → Bool
  | Int.ofNat n =>
    match n with
    | 0 => true
    | _ + 1 => false
  | Int.negSucc _ => false

private theorem eq_zero_of_isZ {c : Int} (h : isZ c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => exact Bool.noConfusion h
  | negSucc _ => exact Bool.noConfusion h

private def nfAddTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] =>
    match isZ c with
    | true => []
    | false => [(m, c)]
  | (m', c') :: rest =>
    match monCmp m m' with
    | Ordering.lt =>
      match isZ c with
      | true => (m', c') :: rest
      | false => (m, c) :: (m', c') :: rest
    | Ordering.gt => (m', c') :: nfAddTerm m c rest
    | Ordering.eq =>
      match isZ (c + c') with
      | true => rest
      | false => (m', c + c') :: rest

private def nfAddTermOrd (ord : Ordering) (m : List Nat) (c : Int)
    (m' : List Nat) (c' : Int) (rest : List (List Nat × Int)) : List (List Nat × Int) :=
  match ord with
  | Ordering.lt =>
    match isZ c with
    | true => (m', c') :: rest
    | false => (m, c) :: (m', c') :: rest
  | Ordering.gt => (m', c') :: nfAddTerm m c rest
  | Ordering.eq =>
    match isZ (c + c') with
    | true => rest
    | false => (m', c + c') :: rest

private def nfAdd : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], ys => ys
  | (m, c) :: xs, ys => nfAddTerm m c (nfAdd xs ys)

private def nfNeg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: xs => (m, -c) :: nfNeg xs

private def nfScaleTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: xs => nfAddTerm (monMul m m') (c * c') (nfScaleTerm m c xs)

private def nfMul : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: xs, ys => nfAdd (nfScaleTerm m c ys) (nfMul xs ys)

private def peNorm : PE → List (List Nat × Int)
  | PE.c k =>
    match isZ k with
    | true => []
    | false => [([], k)]
  | PE.v i => [([i], 1)]
  | PE.add a b => nfAdd (peNorm a) (peNorm b)
  | PE.neg a => nfNeg (peNorm a)
  | PE.mul a b => nfMul (peNorm a) (peNorm b)

private theorem monEval_ins (env : Nat → Int) (i : Nat) (m : List Nat) :
    monEval env (monIns i m) = env i * monEval env m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    unfold monIns
    cases natLeBool i j
    · change env j * monEval env (monIns i js) = env i * (env j * monEval env js)
      rw [ih, int_mul_left_comm]
    · rfl

private theorem monEval_mul (env : Nat → Int) (m1 m2 : List Nat) :
    monEval env (monMul m1 m2) = monEval env m1 * monEval env m2 := by
  induction m1 with
  | nil =>
    change monEval env m2 = (1 : Int) * monEval env m2
    rw [int_one_mul]
  | cons x xs ih =>
    change monEval env (monIns x (monMul xs m2)) = (env x * monEval env xs) * monEval env m2
    rw [monEval_ins, ih, int_mul_assoc]

private theorem monCmp_eq_imp {m1 m2 : List Nat} (h : monCmp m1 m2 = Ordering.eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases m2 with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      unfold monCmp at h
      cases hxy : natCmp x y with
      | lt => rw [hxy] at h; exact Ordering.noConfusion h
      | gt => rw [hxy] at h; exact Ordering.noConfusion h
      | eq =>
        rw [hxy] at h
        rw [natCmp_eq_imp hxy, ih h]

private theorem nfEval_addTerm_match (env : Nat → Int) (m : List Nat) (c : Int)
    (m' : List Nat) (c' : Int) (tl : List (List Nat × Int))
    (ih : nfEval env (nfAddTerm m c tl) = c * monEval env m + nfEval env tl)
    (ord : Ordering) (hord : monCmp m m' = ord) :
    nfEval env (nfAddTermOrd ord m c m' c' tl) =
      c * monEval env m + (c' * monEval env m' + nfEval env tl) := by
  cases ord with
  | lt =>
    unfold nfAddTermOrd
    cases h0 : isZ c
    · rfl
    · have hc : c = 0 := eq_zero_of_isZ h0
      change c' * monEval env m' + nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hc, int_zero_mul, int_zero_add]
  | eq =>
    unfold nfAddTermOrd
    have hmeq : m = m' := monCmp_eq_imp hord
    cases h0 : isZ (c + c')
    · change (c + c') * monEval env m' + nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hmeq, int_add_mul, int_add_assoc]
    · have hs : c + c' = 0 := eq_zero_of_isZ h0
      change nfEval env tl = c * monEval env m + (c' * monEval env m' + nfEval env tl)
      rw [hmeq, ← int_add_assoc, ← int_add_mul, hs, int_zero_mul, int_zero_add]
  | gt =>
    unfold nfAddTermOrd
    change c' * monEval env m' + nfEval env (nfAddTerm m c tl) =
      c * monEval env m + (c' * monEval env m' + nfEval env tl)
    rw [ih, int_add_left_comm]

private theorem nfEval_addTerm (env : Nat → Int) (m : List Nat) (c : Int) (xs : List (List Nat × Int)) :
    nfEval env (nfAddTerm m c xs) = c * monEval env m + nfEval env xs := by
  induction xs with
  | nil =>
    unfold nfAddTerm
    cases h : isZ c
    · rfl
    · have hc : c = 0 := eq_zero_of_isZ h
      change (0 : Int) = c * monEval env m + 0
      rw [hc, int_zero_mul, int_add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    exact nfEval_addTerm_match env m c m' c' tl ih (monCmp m m') rfl

private theorem nfEval_add (env : Nat → Int) (xs ys : List (List Nat × Int)) :
    nfEval env (nfAdd xs ys) = nfEval env xs + nfEval env ys := by
  induction xs with
  | nil =>
    change nfEval env ys = 0 + nfEval env ys
    rw [int_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change nfEval env (nfAddTerm m c (nfAdd tl ys)) = (c * monEval env m + nfEval env tl) + nfEval env ys
    rw [nfEval_addTerm, ih, int_add_assoc]

private theorem nfEval_neg (env : Nat → Int) (xs : List (List Nat × Int)) :
    nfEval env (nfNeg xs) = -(nfEval env xs) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * monEval env m + nfEval env (nfNeg tl) = -(c * monEval env m + nfEval env tl)
    rw [ih, int_neg_mul, int_neg_add]

private theorem nfEval_scaleTerm (env : Nat → Int) (m : List Nat) (c : Int) (ys : List (List Nat × Int)) :
    nfEval env (nfScaleTerm m c ys) = (c * monEval env m) * nfEval env ys := by
  induction ys with
  | nil =>
    change (0 : Int) = (c * monEval env m) * 0
    rw [int_mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    change nfEval env (nfAddTerm (monMul m m') (c * c') (nfScaleTerm m c tl)) =
      (c * monEval env m) * (c' * monEval env m' + nfEval env tl)
    rw [nfEval_addTerm, ih, monEval_mul, int_mul_add]
    apply congrArg (· + (c * monEval env m) * nfEval env tl)
    rw [int_mul_assoc, int_mul_assoc]
    apply congrArg (c * ·)
    rw [← int_mul_assoc c', int_mul_comm c' (monEval env m), int_mul_assoc]

private theorem nfEval_mul (env : Nat → Int) (xs ys : List (List Nat × Int)) :
    nfEval env (nfMul xs ys) = nfEval env xs * nfEval env ys := by
  induction xs with
  | nil =>
    change (0 : Int) = 0 * nfEval env ys
    rw [int_zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change nfEval env (nfAdd (nfScaleTerm m c ys) (nfMul tl ys)) =
      (c * monEval env m + nfEval env tl) * nfEval env ys
    rw [nfEval_add, nfEval_scaleTerm, ih, int_add_mul]

private theorem nfEval_peNorm (env : Nat → Int) (e : PE) :
    nfEval env (peNorm e) = peEval env e := by
  induction e with
  | c k =>
    unfold peNorm
    cases h0 : isZ k
    · change k * 1 + 0 = k
      rw [int_mul_one, int_add_zero]
    · have hk : k = 0 := eq_zero_of_isZ h0
      change (0 : Int) = k
      exact hk.symm
  | v i =>
    change (1 : Int) * (env i * 1) + 0 = env i
    rw [int_one_mul, int_mul_one, int_add_zero]
  | add a b iha ihb =>
    change nfEval env (nfAdd (peNorm a) (peNorm b)) = peEval env a + peEval env b
    rw [nfEval_add, iha, ihb]
  | neg a iha =>
    change nfEval env (nfNeg (peNorm a)) = -(peEval env a)
    rw [nfEval_neg, iha]
  | mul a b iha ihb =>
    change nfEval env (nfMul (peNorm a) (peNorm b)) = peEval env a * peEval env b
    rw [nfEval_mul, iha, ihb]

private theorem pe_eq_of_norm (env : Nat → Int) (a b : PE) (h : peNorm a = peNorm b) :
    peEval env a = peEval env b := by
  rw [← nfEval_peNorm env a, ← nfEval_peNorm env b, h]

-- ===========================================================================
-- Finite-Sum Algebra (`sumFin`) — Zero Axioms, Zero `funext`
-- ===========================================================================

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

private theorem sumFin_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFin k f + f k = sumFin k g + g k
    have hk : k < k + 1 := Nat.le_refl (k + 1)
    have ih' := ih (fun i hi => h i (nat_le_trans hi (Nat.le_succ k)))
    rw [ih', h k hk]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFin k (fun _ => 0) + 0 = 0
    rw [ih, int_add_zero]

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFin k (fun i => f i + g i) + (f k + g k) = (sumFin k f + f k) + (sumFin k g + g k)
    rw [ih, int_add_4]

private theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumFin k (fun i => f i - g i) + (f k - g k) = (sumFin k f + f k) - (sumFin k g + g k)
    rw [ih, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero =>
    change (0 : Int) = c * 0
    rw [int_mul_zero]
  | succ k ih =>
    change sumFin k (fun i => c * f i) + c * f k = c * (sumFin k f + f k)
    rw [ih, int_mul_add]

private theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero =>
    change (0 : Int) = 0 * c
    rw [int_zero_mul]
  | succ k ih =>
    change sumFin k (fun i => f i * c) + f k * c = (sumFin k f + f k) * c
    rw [ih, int_add_mul]

private theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : Int) = sumFin n (fun _ => 0)
    exact (sumFin_zero n).symm
  | succ k ih =>
    change sumFin k (fun i => sumFin n (fun j => f i j)) + sumFin n (fun j => f k j) =
      sumFin n (fun j => sumFin k (fun i => f i j) + f k j)
    rw [ih, sumFin_add]

private theorem sumFin_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumFin n f := by
  induction n with
  | zero => exact int_nonneg_of_ofNat 0
  | succ k ih =>
    change (0 : Int) ≤ sumFin k f + f k
    exact int_add_nonneg (ih (fun i hi => h i (nat_le_trans hi (Nat.le_succ k)))) (h k (Nat.le_refl (k + 1)))

private theorem sumFin_le_sumFin {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact int_nonneg_of_ofNat 0
  | succ k ih =>
    change sumFin k f + f k ≤ sumFin k g + g k
    exact int_add_le_add (ih (fun i hi => h i (nat_le_trans hi (Nat.le_succ k)))) (h k (Nat.le_refl (k + 1)))

private theorem sumFin_const (n : Nat) (c : Int) : sumFin n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) * c
    rw [int_zero_mul]
  | succ k ih =>
    change sumFin k (fun _ => c) + c = Int.ofNat (k + 1) * c
    rw [ih, int_ofNat_succ_mul]

private def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

private theorem natEq_refl (a : Nat) : natEq a a = true := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih

private theorem natEq_eq {a b : Nat} (h : natEq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => exact Bool.noConfusion h
  | succ a' ih =>
    cases b with
    | zero => exact Bool.noConfusion h
    | succ b' => exact congrArg Nat.succ (ih h)

private theorem natEq_symm (a b : Nat) : natEq a b = natEq b a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => rfl
  | succ a' ih =>
    cases b with
    | zero => rfl
    | succ b' => exact ih b'

private theorem nat_lt_succ_or {i k : Nat} (hi : i < k + 1) : i = k ∨ i < k := by
  rcases nat_exists_add_of_le hi with ⟨d, hd⟩
  cases d with
  | zero =>
    have h0 : k + 1 = i + 1 := by rw [Nat.add_zero] at hd; exact hd
    exact Or.inl (Nat.succ.inj h0).symm
  | succ d' =>
    refine Or.inr ?_
    have h1 : k = (i + 1) + d' := Nat.succ.inj hd
    rw [h1]
    exact Nat.le_add_right (i + 1) d'

private def delta (i j : Nat) : Int :=
  match natEq i j with
  | true => 1
  | false => 0

private theorem delta_symm (a b : Nat) : delta a b = delta b a := by
  unfold delta
  rw [natEq_symm]

private theorem sumFin_delta_left (n j : Nat) (hj : j < n) (f : Nat → Int) :
    sumFin n (fun i => delta i j * f i) = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    change sumFin k (fun i => delta i j * f i) + delta k j * f k = f j
    cases hkj : natEq k j
    · have hne : k ≠ j := fun heq => by
        rw [heq, natEq_refl] at hkj
        exact Bool.noConfusion hkj
      have hjlt : j < k := by
        rcases nat_lt_succ_or hj with heq | hlt
        · exact absurd heq.symm hne
        · exact hlt
      have hdk : delta k j = 0 := by unfold delta; rw [hkj]
      rw [hdk, int_zero_mul, int_add_zero, ih hjlt]
    · have heq : k = j := natEq_eq hkj
      rw [heq]
      have hdk : delta j j = 1 := by unfold delta; rw [natEq_refl]
      have hz : sumFin j (fun i => delta i j * f i) = 0 := by
        rw [sumFin_congr (g := fun _ => (0 : Int)) (fun i hi => by
          have hne : natEq i j = false := by
            cases h : natEq i j
            · rfl
            · have hij : i = j := natEq_eq h
              rw [hij] at hi
              exact absurd hi (Nat.lt_irrefl j)
          unfold delta
          rw [hne, int_zero_mul])]
        exact sumFin_zero j
      rw [hz, hdk, int_one_mul, int_zero_add]

-- ===========================================================================
-- Section 2: Family 1 — hexagonmath.org 2611.00174v1 & 2611.00175v1 (12 Theorems)
-- ===========================================================================

-- 2.1 Eighth-Turn R Symmetry (174v1 Sec. 8) in Z^{4x4} and Z[sqrt(2)]
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4

def dot4 (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def normSq4 (u : Vec4) : Int := dot4 u u

def mat4Vec (A : Mat4) (v : Vec4) : Vec4 :=
  { x0 := dot4 A.r0 v
    x1 := dot4 A.r1 v
    x2 := dot4 A.r2 v
    x3 := dot4 A.r3 v }

def mat4Transpose (A : Mat4) : Mat4 :=
  { r0 := { x0 := A.r0.x0, x1 := A.r1.x0, x2 := A.r2.x0, x3 := A.r3.x0 }
    r1 := { x0 := A.r0.x1, x1 := A.r1.x1, x2 := A.r2.x1, x3 := A.r3.x1 }
    r2 := { x0 := A.r0.x2, x1 := A.r1.x2, x2 := A.r2.x2, x3 := A.r3.x2 }
    r3 := { x0 := A.r0.x3, x1 := A.r1.x3, x2 := A.r2.x3, x3 := A.r3.x3 } }

def mat4Mul (A B : Mat4) : Mat4 :=
  let Bt := mat4Transpose B
  { r0 := { x0 := dot4 A.r0 Bt.r0, x1 := dot4 A.r0 Bt.r1, x2 := dot4 A.r0 Bt.r2, x3 := dot4 A.r0 Bt.r3 }
    r1 := { x0 := dot4 A.r1 Bt.r0, x1 := dot4 A.r1 Bt.r1, x2 := dot4 A.r1 Bt.r2, x3 := dot4 A.r1 Bt.r3 }
    r2 := { x0 := dot4 A.r2 Bt.r0, x1 := dot4 A.r2 Bt.r1, x2 := dot4 A.r2 Bt.r2, x3 := dot4 A.r2 Bt.r3 }
    r3 := { x0 := dot4 A.r3 Bt.r0, x1 := dot4 A.r3 Bt.r1, x2 := dot4 A.r3 Bt.r2, x3 := dot4 A.r3 Bt.r3 } }

def mat4Id : Mat4 :=
  { r0 := { x0 := 1, x1 := 0, x2 := 0, x3 := 0 }
    r1 := { x0 := 0, x1 := 1, x2 := 0, x3 := 0 }
    r2 := { x0 := 0, x1 := 0, x2 := 1, x3 := 0 }
    r3 := { x0 := 0, x1 := 0, x2 := 0, x3 := 1 } }

def mat4NegId : Mat4 :=
  { r0 := { x0 := -1, x1 := 0, x2 := 0, x3 := 0 }
    r1 := { x0 := 0, x1 := -1, x2 := 0, x3 := 0 }
    r2 := { x0 := 0, x1 := 0, x2 := -1, x3 := 0 }
    r3 := { x0 := 0, x1 := 0, x2 := 0, x3 := -1 } }

-- Cyclotomic companion matrix of Phi_8(x) = x^4 + 1 (exact eighth-turn in Z^{4x4})
def r8Mat : Mat4 :=
  { r0 := { x0 := 0, x1 := 0, x2 := 0, x3 := -1 }
    r1 := { x0 := 1, x1 := 0, x2 := 0, x3 := 0 }
    r2 := { x0 := 0, x1 := 1, x2 := 0, x3 := 0 }
    r3 := { x0 := 0, x1 := 0, x2 := 1, x3 := 0 } }

def mat4Pow (A : Mat4) : Nat → Mat4
  | 0 => mat4Id
  | k + 1 => mat4Mul A (mat4Pow A k)

structure ZSqrt2 where
  a : Int
  b : Int

def z2Add (u v : ZSqrt2) : ZSqrt2 := { a := u.a + v.a, b := u.b + v.b }
def z2Sub (u v : ZSqrt2) : ZSqrt2 := { a := u.a - v.a, b := u.b - v.b }
def z2Mul (u v : ZSqrt2) : ZSqrt2 :=
  { a := u.a * v.a + 2 * (u.b * v.b), b := u.a * v.b + u.b * v.a }
def z2Scale (c : Int) (u : ZSqrt2) : ZSqrt2 := { a := c * u.a, b := c * u.b }

structure Mat2Z2 where
  m00 : ZSqrt2
  m01 : ZSqrt2
  m10 : ZSqrt2
  m11 : ZSqrt2

def mat2Z2Mul (A B : Mat2Z2) : Mat2Z2 :=
  { m00 := z2Add (z2Mul A.m00 B.m00) (z2Mul A.m01 B.m10)
    m01 := z2Add (z2Mul A.m00 B.m01) (z2Mul A.m01 B.m11)
    m10 := z2Add (z2Mul A.m10 B.m00) (z2Mul A.m11 B.m10)
    m11 := z2Add (z2Mul A.m10 B.m01) (z2Mul A.m11 B.m11) }

-- Scaled 2D eighth-turn matrix 2 * R_{pi/4} = [[sqrt 2, -sqrt 2], [sqrt 2, sqrt 2]]
def rPi4Scaled2 : Mat2Z2 :=
  { m00 := { a := 0, b := 1 }
    m01 := { a := 0, b := -1 }
    m10 := { a := 0, b := 1 }
    m11 := { a := 0, b := 1 } }

def mat2Z2Scalar (c : Int) : Mat2Z2 :=
  { m00 := { a := c, b := 0 }
    m01 := { a := 0, b := 0 }
    m10 := { a := 0, b := 0 }
    m11 := { a := c, b := 0 } }

-- Theorem 1
theorem eighth_turn_r4_neg_id_and_r8_id (k : Nat) :
    mat4Pow r8Mat 4 = mat4NegId ∧
    mat4Pow r8Mat 8 = mat4Id ∧
    mat4Mul (mat4Transpose r8Mat) r8Mat = mat4Id ∧
    mat4Pow r8Mat (k + 4) = mat4Mul (mat4Pow r8Mat k) mat4NegId ∧
    mat4Pow r8Mat (k + 8) = mat4Pow r8Mat k ∧
    (let r2 := mat2Z2Mul rPi4Scaled2 rPi4Scaled2
     let r4 := mat2Z2Mul r2 r2
     let r8 := mat2Z2Mul r4 r4
     r4 = mat2Z2Scalar (-16) ∧ r8 = mat2Z2Scalar 256) := by
  have hmul_r8_neg : ∀ M : Mat4, mat4Mul r8Mat (mat4Mul M mat4NegId) = mat4Mul (mat4Mul r8Mat M) mat4NegId := by
    have hv : ∀ (a b c d : Int),
        (a * -1 + b * 0 + c * 0 + d * 0 = -a) ∧
        (a * 0 + b * -1 + c * 0 + d * 0 = -b) ∧
        (a * 0 + b * 0 + c * -1 + d * 0 = -c) ∧
        (a * 0 + b * 0 + c * 0 + d * -1 = -d) ∧
        (0 * a + 0 * b + 0 * c + -1 * d = -d) ∧
        (1 * a + 0 * b + 0 * c + 0 * d = a) ∧
        (0 * a + 1 * b + 0 * c + 0 * d = b) ∧
        (0 * a + 0 * b + 1 * c + 0 * d = c) := by
      intro a b c d
      let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.v 0) (PE.c (-1))) (PE.mul (PE.v 1) (PE.c 0))) (PE.mul (PE.v 2) (PE.c 0))) (PE.mul (PE.v 3) (PE.c 0))) (PE.neg (PE.v 0)) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.v 0) (PE.c 0)) (PE.mul (PE.v 1) (PE.c (-1)))) (PE.mul (PE.v 2) (PE.c 0))) (PE.mul (PE.v 3) (PE.c 0))) (PE.neg (PE.v 1)) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.v 0) (PE.c 0)) (PE.mul (PE.v 1) (PE.c 0))) (PE.mul (PE.v 2) (PE.c (-1)))) (PE.mul (PE.v 3) (PE.c 0))) (PE.neg (PE.v 2)) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.v 0) (PE.c 0)) (PE.mul (PE.v 1) (PE.c 0))) (PE.mul (PE.v 2) (PE.c 0))) (PE.mul (PE.v 3) (PE.c (-1)))) (PE.neg (PE.v 3)) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.c 0) (PE.v 0)) (PE.mul (PE.c 0) (PE.v 1))) (PE.mul (PE.c 0) (PE.v 2))) (PE.mul (PE.c (-1)) (PE.v 3))) (PE.neg (PE.v 3)) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.c 1) (PE.v 0)) (PE.mul (PE.c 0) (PE.v 1))) (PE.mul (PE.c 0) (PE.v 2))) (PE.mul (PE.c 0) (PE.v 3))) (PE.v 0) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.c 0) (PE.v 0)) (PE.mul (PE.c 1) (PE.v 1))) (PE.mul (PE.c 0) (PE.v 2))) (PE.mul (PE.c 0) (PE.v 3))) (PE.v 1) rfl
      · exact pe_eq_of_norm env (PE.add (PE.add (PE.add (PE.mul (PE.c 0) (PE.v 0)) (PE.mul (PE.c 0) (PE.v 1))) (PE.mul (PE.c 1) (PE.v 2))) (PE.mul (PE.c 0) (PE.v 3))) (PE.v 2) rfl
    have hvec : ∀ (u0 u1 u2 u3 v0 v1 v2 v3 : Int), u0 = v0 → u1 = v1 → u2 = v2 → u3 = v3 →
        ({ x0 := u0, x1 := u1, x2 := u2, x3 := u3 } : Vec4) = { x0 := v0, x1 := v1, x2 := v2, x3 := v3 } := by
      intro u0 u1 u2 u3 v0 v1 v2 v3 h0 h1 h2 h3; rw [h0, h1, h2, h3]
    have hmat : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : Vec4), a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
        ({ r0 := a0, r1 := a1, r2 := a2, r3 := a3 } : Mat4) = { r0 := b0, r1 := b1, r2 := b2, r3 := b3 } := by
      intro a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3; rw [h0, h1, h2, h3]
    have hneg_row : ∀ r : Vec4,
        ({ x0 := dot4 r { x0 := -1, x1 := 0, x2 := 0, x3 := 0 },
           x1 := dot4 r { x0 := 0, x1 := -1, x2 := 0, x3 := 0 },
           x2 := dot4 r { x0 := 0, x1 := 0, x2 := -1, x3 := 0 },
           x3 := dot4 r { x0 := 0, x1 := 0, x2 := 0, x3 := -1 } } : Vec4) =
        { x0 := -r.x0, x1 := -r.x1, x2 := -r.x2, x3 := -r.x3 } := by
      intro r
      rcases hv r.x0 r.x1 r.x2 r.x3 with ⟨h0, h1, h2, h3, _, _, _, _⟩
      exact hvec _ _ _ _ _ _ _ _ h0 h1 h2 h3
    have hmul_neg : ∀ M : Mat4, mat4Mul M mat4NegId =
        { r0 := { x0 := -M.r0.x0, x1 := -M.r0.x1, x2 := -M.r0.x2, x3 := -M.r0.x3 },
          r1 := { x0 := -M.r1.x0, x1 := -M.r1.x1, x2 := -M.r1.x2, x3 := -M.r1.x3 },
          r2 := { x0 := -M.r2.x0, x1 := -M.r2.x1, x2 := -M.r2.x2, x3 := -M.r2.x3 },
          r3 := { x0 := -M.r3.x0, x1 := -M.r3.x1, x2 := -M.r3.x2, x3 := -M.r3.x3 } } := by
      intro M
      exact hmat _ _ _ _ _ _ _ _ (hneg_row M.r0) (hneg_row M.r1) (hneg_row M.r2) (hneg_row M.r3)
    have hmul_r8 : ∀ M : Mat4, mat4Mul r8Mat M =
        { r0 := { x0 := -M.r3.x0, x1 := -M.r3.x1, x2 := -M.r3.x2, x3 := -M.r3.x3 },
          r1 := M.r0, r2 := M.r1, r3 := M.r2 } := by
      intro M
      exact hmat _ _ _ _ _ _ _ _
        (hvec _ _ _ _ _ _ _ _
          (hv M.r0.x0 M.r1.x0 M.r2.x0 M.r3.x0).2.2.2.2.1
          (hv M.r0.x1 M.r1.x1 M.r2.x1 M.r3.x1).2.2.2.2.1
          (hv M.r0.x2 M.r1.x2 M.r2.x2 M.r3.x2).2.2.2.2.1
          (hv M.r0.x3 M.r1.x3 M.r2.x3 M.r3.x3).2.2.2.2.1)
        (hvec _ _ _ _ _ _ _ _
          (hv M.r0.x0 M.r1.x0 M.r2.x0 M.r3.x0).2.2.2.2.2.1
          (hv M.r0.x1 M.r1.x1 M.r2.x1 M.r3.x1).2.2.2.2.2.1
          (hv M.r0.x2 M.r1.x2 M.r2.x2 M.r3.x2).2.2.2.2.2.1
          (hv M.r0.x3 M.r1.x3 M.r2.x3 M.r3.x3).2.2.2.2.2.1)
        (hvec _ _ _ _ _ _ _ _
          (hv M.r0.x0 M.r1.x0 M.r2.x0 M.r3.x0).2.2.2.2.2.2.1
          (hv M.r0.x1 M.r1.x1 M.r2.x1 M.r3.x1).2.2.2.2.2.2.1
          (hv M.r0.x2 M.r1.x2 M.r2.x2 M.r3.x2).2.2.2.2.2.2.1
          (hv M.r0.x3 M.r1.x3 M.r2.x3 M.r3.x3).2.2.2.2.2.2.1)
        (hvec _ _ _ _ _ _ _ _
          (hv M.r0.x0 M.r1.x0 M.r2.x0 M.r3.x0).2.2.2.2.2.2.2
          (hv M.r0.x1 M.r1.x1 M.r2.x1 M.r3.x1).2.2.2.2.2.2.2
          (hv M.r0.x2 M.r1.x2 M.r2.x2 M.r3.x2).2.2.2.2.2.2.2
          (hv M.r0.x3 M.r1.x3 M.r2.x3 M.r3.x3).2.2.2.2.2.2.2)
    intro M
    rw [hmul_neg, hmul_r8, hmul_r8, hmul_neg]
  have hpow4 : ∀ n : Nat, mat4Pow r8Mat (n + 4) = mat4Mul (mat4Pow r8Mat n) mat4NegId := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      have hstep : (m + 1) + 4 = (m + 4) + 1 := by
        rw [Nat.add_assoc m 1 4, Nat.add_comm 1 4, ← Nat.add_assoc m 4 1]
      rw [hstep]
      change mat4Mul r8Mat (mat4Pow r8Mat (m + 4)) = mat4Mul (mat4Mul r8Mat (mat4Pow r8Mat m)) mat4NegId
      rw [ih, hmul_r8_neg]
  have hpow8 : ∀ n : Nat, mat4Pow r8Mat (n + 8) = mat4Pow r8Mat n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      have hstep : (m + 1) + 8 = (m + 8) + 1 := by
        rw [Nat.add_assoc m 1 8, Nat.add_comm 1 8, ← Nat.add_assoc m 8 1]
      rw [hstep]
      change mat4Mul r8Mat (mat4Pow r8Mat (m + 8)) = mat4Mul r8Mat (mat4Pow r8Mat m)
      rw [ih]
  exact ⟨rfl, rfl, rfl, hpow4 k, hpow8 k, ⟨rfl, rfl⟩⟩

private def peZ2NormALhs : PE :=
  let a1 := PE.v 0; let b1 := PE.v 1; let a2 := PE.v 2; let b2 := PE.v 3
  let rxa := peSub (PE.mul (PE.c 2) b1) (PE.mul (PE.c 2) b2)
  let rxb := peSub a1 a2
  let rya := PE.add (PE.mul (PE.c 2) b1) (PE.mul (PE.c 2) b2)
  let ryb := PE.add a1 a2
  PE.add (PE.add (PE.mul rxa rxa) (PE.mul (PE.c 2) (PE.mul rxb rxb)))
         (PE.add (PE.mul rya rya) (PE.mul (PE.c 2) (PE.mul ryb ryb)))

private def peZ2NormARhs : PE :=
  let a1 := PE.v 0; let b1 := PE.v 1; let a2 := PE.v 2; let b2 := PE.v 3
  PE.mul (PE.c 4) (PE.add (PE.add (PE.mul a1 a1) (PE.mul (PE.c 2) (PE.mul b1 b1)))
                          (PE.add (PE.mul a2 a2) (PE.mul (PE.c 2) (PE.mul b2 b2))))

private def peZ2NormBLhs : PE :=
  let a1 := PE.v 0; let b1 := PE.v 1; let a2 := PE.v 2; let b2 := PE.v 3
  let rxa := peSub (PE.mul (PE.c 2) b1) (PE.mul (PE.c 2) b2)
  let rxb := peSub a1 a2
  let rya := PE.add (PE.mul (PE.c 2) b1) (PE.mul (PE.c 2) b2)
  let ryb := PE.add a1 a2
  PE.add (PE.add (PE.mul rxa rxb) (PE.mul rxb rxa))
         (PE.add (PE.mul rya ryb) (PE.mul ryb rya))

private def peZ2NormBRhs : PE :=
  let a1 := PE.v 0; let b1 := PE.v 1; let a2 := PE.v 2; let b2 := PE.v 3
  PE.mul (PE.c 4) (PE.add (PE.add (PE.mul a1 b1) (PE.mul b1 a1))
                          (PE.add (PE.mul a2 b2) (PE.mul b2 a2)))

private theorem peZ2NormA_ok : peNorm peZ2NormALhs = peNorm peZ2NormARhs := rfl
private theorem peZ2NormB_ok : peNorm peZ2NormBLhs = peNorm peZ2NormBRhs := rfl

-- Theorem 2
theorem eighth_turn_preserves_inner_product_and_norm (u v : Vec4) (wx wy : ZSqrt2) :
    dot4 (mat4Vec r8Mat u) (mat4Vec r8Mat v) = dot4 u v ∧
    normSq4 (mat4Vec r8Mat u) = normSq4 u ∧
    (let rx := z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := -1 } wy)
     let ry := z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := 1 } wy)
     z2Add (z2Mul rx rx) (z2Mul ry ry) = z2Scale 4 (z2Add (z2Mul wx wx) (z2Mul wy wy))) := by
  have hr8 : ∀ w : Vec4, mat4Vec r8Mat w = { x0 := -w.x3, x1 := w.x0, x2 := w.x1, x3 := w.x2 } := by
    intro w
    unfold mat4Vec r8Mat dot4
    have h0 : 0 * w.x0 + 0 * w.x1 + 0 * w.x2 + (-1) * w.x3 = -w.x3 := by
      rw [int_zero_mul, int_zero_mul, int_zero_mul, int_add_zero, int_add_zero, int_zero_add, int_neg_mul, int_one_mul]
    have h1 : 1 * w.x0 + 0 * w.x1 + 0 * w.x2 + 0 * w.x3 = w.x0 := by
      rw [int_one_mul, int_zero_mul, int_zero_mul, int_zero_mul, int_add_zero, int_add_zero, int_add_zero]
    have h2 : 0 * w.x0 + 1 * w.x1 + 0 * w.x2 + 0 * w.x3 = w.x1 := by
      rw [int_zero_mul, int_one_mul, int_zero_mul, int_zero_mul, int_zero_add, int_add_zero, int_add_zero]
    have h3 : 0 * w.x0 + 0 * w.x1 + 1 * w.x2 + 0 * w.x3 = w.x2 := by
      rw [int_zero_mul, int_zero_mul, int_one_mul, int_zero_mul, int_add_zero, int_zero_add, int_zero_add]
    exact congr (congr (congr (congrArg Vec4.mk h0) h1) h2) h3
  have hdot : dot4 (mat4Vec r8Mat u) (mat4Vec r8Mat v) = dot4 u v := by
    rw [hr8 u, hr8 v]
    unfold dot4
    have hnn : (-u.x3) * (-v.x3) = u.x3 * v.x3 := by
      rw [int_neg_mul, int_mul_neg, int_neg_neg]
    rw [hnn, int_add_assoc (u.x3 * v.x3), int_add_assoc (u.x3 * v.x3), int_add_comm (u.x3 * v.x3)]
  have hnorm : normSq4 (mat4Vec r8Mat u) = normSq4 u := by
    unfold normSq4
    rw [hr8 u]
    unfold dot4
    have hnn : (-u.x3) * (-u.x3) = u.x3 * u.x3 := by
      rw [int_neg_mul, int_mul_neg, int_neg_neg]
    rw [hnn, int_add_assoc (u.x3 * u.x3), int_add_assoc (u.x3 * u.x3), int_add_comm (u.x3 * u.x3)]
  have hz2 :
      (let rx := z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := -1 } wy)
       let ry := z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := 1 } wy)
       z2Add (z2Mul rx rx) (z2Mul ry ry) = z2Scale 4 (z2Add (z2Mul wx wx) (z2Mul wy wy))) := by
    have hrx : z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := -1 } wy) =
               { a := 2 * wx.b - 2 * wy.b, b := wx.a - wy.a } := by
      unfold z2Add z2Mul
      have ha : (0 * wx.a + 2 * (1 * wx.b)) + (0 * wy.a + 2 * (-1 * wy.b)) = 2 * wx.b - 2 * wy.b := by
        rw [int_zero_mul, int_zero_mul, int_one_mul, int_neg_mul, int_one_mul, int_zero_add, int_zero_add, int_mul_neg, ← int_sub_eq_add_neg]
      have hb : (0 * wx.b + 1 * wx.a) + (0 * wy.b + -1 * wy.a) = wx.a - wy.a := by
        rw [int_zero_mul, int_zero_mul, int_one_mul, int_neg_mul, int_one_mul, int_zero_add, int_zero_add, ← int_sub_eq_add_neg]
      exact congr (congrArg ZSqrt2.mk ha) hb
    have hry : z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := 1 } wy) =
               { a := 2 * wx.b + 2 * wy.b, b := wx.a + wy.a } := by
      unfold z2Add z2Mul
      have ha : (0 * wx.a + 2 * (1 * wx.b)) + (0 * wy.a + 2 * (1 * wy.b)) = 2 * wx.b + 2 * wy.b := by
        rw [int_zero_mul, int_zero_mul, int_one_mul, int_one_mul, int_zero_add, int_zero_add]
      have hb : (0 * wx.b + 1 * wx.a) + (0 * wy.b + 1 * wy.a) = wx.a + wy.a := by
        rw [int_zero_mul, int_zero_mul, int_one_mul, int_one_mul, int_zero_add, int_zero_add]
      exact congr (congrArg ZSqrt2.mk ha) hb
    change z2Add (z2Mul (z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := -1 } wy))
                        (z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := -1 } wy)))
                 (z2Mul (z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := 1 } wy))
                        (z2Add (z2Mul { a := 0, b := 1 } wx) (z2Mul { a := 0, b := 1 } wy))) =
           z2Scale 4 (z2Add (z2Mul wx wx) (z2Mul wy wy))
    rw [hrx, hry]
    unfold z2Add z2Mul z2Scale
    let env : Nat → Int := fun i =>
      match i with | 0 => wx.a | 1 => wx.b | 2 => wy.a | _ => wy.b
    have ha :
        ((2 * wx.b - 2 * wy.b) * (2 * wx.b - 2 * wy.b) + 2 * ((wx.a - wy.a) * (wx.a - wy.a))) +
        ((2 * wx.b + 2 * wy.b) * (2 * wx.b + 2 * wy.b) + 2 * ((wx.a + wy.a) * (wx.a + wy.a))) =
        4 * ((wx.a * wx.a + 2 * (wx.b * wx.b)) + (wy.a * wy.a + 2 * (wy.b * wy.b))) := by
      repeat rw [int_sub_eq_add_neg]
      exact pe_eq_of_norm env peZ2NormALhs peZ2NormARhs peZ2NormA_ok
    have hb :
        ((2 * wx.b - 2 * wy.b) * (wx.a - wy.a) + (wx.a - wy.a) * (2 * wx.b - 2 * wy.b)) +
        ((2 * wx.b + 2 * wy.b) * (wx.a + wy.a) + (wx.a + wy.a) * (2 * wx.b + 2 * wy.b)) =
        4 * ((wx.a * wx.b + wx.b * wx.a) + (wy.a * wy.b + wy.b * wy.a)) := by
      repeat rw [int_sub_eq_add_neg]
      exact pe_eq_of_norm env peZ2NormBLhs peZ2NormBRhs peZ2NormB_ok
    exact congr (congrArg ZSqrt2.mk ha) hb
  exact ⟨hdot, hnorm, hz2⟩

-- 2.2 Z[sqrt(3)] Exact Ring Arithmetic & 2611.00175v1 Hawking-Page Hagedorn Root
structure ZSqrt3 where
  a : Int
  b : Int

def z3OfInt (k : Int) : ZSqrt3 := { a := k, b := 0 }
def z3One : ZSqrt3 := { a := 1, b := 0 }
def z3Add (u v : ZSqrt3) : ZSqrt3 := { a := u.a + v.a, b := u.b + v.b }
def z3Sub (u v : ZSqrt3) : ZSqrt3 := { a := u.a - v.a, b := u.b - v.b }
def z3Mul (u v : ZSqrt3) : ZSqrt3 :=
  { a := u.a * v.a + 3 * (u.b * v.b), b := u.a * v.b + u.b * v.a }
def z3Scale (c : Int) (u : ZSqrt3) : ZSqrt3 := { a := c * u.a, b := c * u.b }
def z3Norm (u : ZSqrt3) : Int := u.a * u.a - 3 * (u.b * u.b)
def z3Pow3 (u : ZSqrt3) : ZSqrt3 := z3Mul u (z3Mul u u)

def yHagedorn : ZSqrt3 := { a := hagedornYA, b := hagedornYB }
def yHagedornInv : ZSqrt3 := { a := 2, b := 1 }
def xHagedorn : ZSqrt3 := { a := hagedornXA, b := hagedornXB }
def xHagedornInv : ZSqrt3 := { a := 7, b := 4 }

-- Theorem 3
theorem zsqrt3_ring_norm_multiplicative_and_hagedorn_unit (u v : ZSqrt3) :
    z3Norm (z3Mul u v) = z3Norm u * z3Norm v ∧
    z3Mul yHagedorn yHagedorn = xHagedorn ∧
    z3Norm yHagedorn = 1 ∧
    z3Mul yHagedorn yHagedornInv = z3One ∧
    z3Mul xHagedorn xHagedornInv = z3One := by
  have hmult : z3Norm (z3Mul u v) = z3Norm u * z3Norm v := by
    unfold z3Norm z3Mul
    let env : Nat → Int := fun i =>
      match i with
      | 0 => u.a | 1 => u.b | 2 => v.a | _ => v.b
    let a1 := PE.v 0; let b1 := PE.v 1; let a2 := PE.v 2; let b2 := PE.v 3
    let c3 := PE.c 3
    let ra := PE.add (PE.mul a1 a2) (PE.mul c3 (PE.mul b1 b2))
    let rb := PE.add (PE.mul a1 b2) (PE.mul b1 a2)
    let lhs := peSub (PE.mul ra ra) (PE.mul c3 (PE.mul rb rb))
    let rhs := PE.mul (peSub (PE.mul a1 a1) (PE.mul c3 (PE.mul b1 b1)))
                      (peSub (PE.mul a2 a2) (PE.mul c3 (PE.mul b2 b2)))
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  exact ⟨hmult, rfl, rfl, rfl, rfl⟩

-- Theorem 4: Universal Z[sqrt(3)] factorization & unique-root classification for the Hawking-Page Hagedorn single-letter equations
theorem hawking_page_hagedorn_single_letter_exact (y : ZSqrt3) :
    let qPoly := z3Add (z3Sub (z3Mul y y) (z3Scale 4 y)) z3One
    let yPlus1 := z3Add y z3One
    let yPlus1Sq := z3Mul yPlus1 yPlus1
    let x := z3Mul y y
    z3Sub (z3Pow3 (z3Sub z3One y)) (z3Mul (z3Scale 2 (z3Mul y y)) (z3Sub (z3OfInt 3) y)) =
      z3Mul yPlus1 qPoly ∧
    z3Sub (z3Pow3 (z3Sub z3One x))
          (z3Add
            (z3Sub (z3Add (z3Scale 6 x) (z3Scale 12 (z3Mul x x)))
                   (z3Scale 2 (z3Pow3 x)))
            (z3Scale 16 (z3Mul x y))) =
      z3Mul (z3Mul yPlus1Sq yPlus1Sq) qPoly ∧
    (qPoly = { a := 0, b := 0 } ↔ (y = yHagedorn ∨ y = yHagedornInv)) ∧
    (qPoly = { a := 0, b := 0 } →
      z3Mul (z3Scale 2 (z3Mul y y)) (z3Sub (z3OfInt 3) y) = z3Pow3 (z3Sub z3One y) ∧
      z3Add
        (z3Sub (z3Add (z3Scale 6 x) (z3Scale 12 (z3Mul x x)))
               (z3Scale 2 (z3Pow3 x)))
        (z3Scale 16 (z3Mul x y)) =
        z3Pow3 (z3Sub z3One x)) := by
  have hz3_mul_comm : ∀ u v : ZSqrt3, z3Mul u v = z3Mul v u := by
    intro u v; unfold z3Mul
    let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | _ => v.b
    exact congr (congrArg ZSqrt3.mk
      (pe_eq_of_norm env (PE.add (PE.mul (PE.v 0) (PE.v 2)) (PE.mul (PE.c 3) (PE.mul (PE.v 1) (PE.v 3))))
                         (PE.add (PE.mul (PE.v 2) (PE.v 0)) (PE.mul (PE.c 3) (PE.mul (PE.v 3) (PE.v 1)))) rfl))
      (pe_eq_of_norm env (PE.add (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.v 1) (PE.v 2)))
                         (PE.add (PE.mul (PE.v 2) (PE.v 1)) (PE.mul (PE.v 3) (PE.v 0))) rfl)
  have hz3_mul_assoc : ∀ u v w : ZSqrt3, z3Mul (z3Mul u v) w = z3Mul u (z3Mul v w) := by
    intro u v w; unfold z3Mul
    let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | 3 => v.b | 4 => w.a | _ => w.b
    let pMul (p q : PE × PE) : PE × PE :=
      (PE.add (PE.mul p.1 q.1) (PE.mul (PE.c 3) (PE.mul p.2 q.2)),
       PE.add (PE.mul p.1 q.2) (PE.mul p.2 q.1))
    let pL := pMul (pMul (PE.v 0, PE.v 1) (PE.v 2, PE.v 3)) (PE.v 4, PE.v 5)
    let pR := pMul (PE.v 0, PE.v 1) (pMul (PE.v 2, PE.v 3) (PE.v 4, PE.v 5))
    exact congr (congrArg ZSqrt3.mk (pe_eq_of_norm env pL.1 pR.1 rfl)) (pe_eq_of_norm env pL.2 pR.2 rfl)
  have hz3_mul_add : ∀ u v w : ZSqrt3, z3Mul u (z3Add v w) = z3Add (z3Mul u v) (z3Mul u w) := by
    intro u v w; unfold z3Mul z3Add
    let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | 3 => v.b | 4 => w.a | _ => w.b
    exact congr (congrArg ZSqrt3.mk
      (pe_eq_of_norm env
        (PE.add (PE.mul (PE.v 0) (PE.add (PE.v 2) (PE.v 4))) (PE.mul (PE.c 3) (PE.mul (PE.v 1) (PE.add (PE.v 3) (PE.v 5)))))
        (PE.add (PE.add (PE.mul (PE.v 0) (PE.v 2)) (PE.mul (PE.c 3) (PE.mul (PE.v 1) (PE.v 3))))
                (PE.add (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.c 3) (PE.mul (PE.v 1) (PE.v 5))))) rfl))
      (pe_eq_of_norm env
        (PE.add (PE.mul (PE.v 0) (PE.add (PE.v 3) (PE.v 5))) (PE.mul (PE.v 1) (PE.add (PE.v 2) (PE.v 4))))
        (PE.add (PE.add (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.v 1) (PE.v 2)))
                (PE.add (PE.mul (PE.v 0) (PE.v 5)) (PE.mul (PE.v 1) (PE.v 4)))) rfl)
  have hz3_add_mul : ∀ u v w : ZSqrt3, z3Mul (z3Add u v) w = z3Add (z3Mul u w) (z3Mul v w) := by
    intro u v w; rw [hz3_mul_comm, hz3_mul_add, hz3_mul_comm w u, hz3_mul_comm w v]
  have hz3_sub_mul : ∀ u v w : ZSqrt3, z3Mul (z3Sub u v) w = z3Sub (z3Mul u w) (z3Mul v w) := by
    intro u v w; unfold z3Mul z3Sub
    let env : Nat → Int := fun | 0 => u.a | 1 => u.b | 2 => v.a | 3 => v.b | 4 => w.a | _ => w.b
    repeat rw [int_sub_eq_add_neg]
    exact congr (congrArg ZSqrt3.mk
      (pe_eq_of_norm env
        (PE.add (PE.mul (peSub (PE.v 0) (PE.v 2)) (PE.v 4)) (PE.mul (PE.c 3) (PE.mul (peSub (PE.v 1) (PE.v 3)) (PE.v 5))))
        (peSub (PE.add (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.c 3) (PE.mul (PE.v 1) (PE.v 5))))
               (PE.add (PE.mul (PE.v 2) (PE.v 4)) (PE.mul (PE.c 3) (PE.mul (PE.v 3) (PE.v 5))))) rfl))
      (pe_eq_of_norm env
        (PE.add (PE.mul (peSub (PE.v 0) (PE.v 2)) (PE.v 5)) (PE.mul (peSub (PE.v 1) (PE.v 3)) (PE.v 4)))
        (peSub (PE.add (PE.mul (PE.v 0) (PE.v 5)) (PE.mul (PE.v 1) (PE.v 4)))
               (PE.add (PE.mul (PE.v 2) (PE.v 5)) (PE.mul (PE.v 3) (PE.v 4)))) rfl)
  have hz3_mul_sub : ∀ u v w : ZSqrt3, z3Mul u (z3Sub v w) = z3Sub (z3Mul u v) (z3Mul u w) := by
    intro u v w; rw [hz3_mul_comm, hz3_sub_mul, hz3_mul_comm v u, hz3_mul_comm w u]
  have hz3_mul_one : ∀ u : ZSqrt3, z3Mul u z3One = u := by
    intro u; unfold z3Mul z3One
    change { a := u.a * 1 + 3 * (u.b * 0), b := u.a * 0 + u.b * 1 } = u
    rw [int_mul_one, int_mul_zero, int_mul_zero, int_mul_one, int_mul_zero, int_add_zero, int_zero_add]
  have hz3_one_mul : ∀ u : ZSqrt3, z3Mul z3One u = u := by
    intro u; rw [hz3_mul_comm, hz3_mul_one]
  have hz3_scale_scale : ∀ (c d : Int) (u : ZSqrt3), z3Scale c (z3Scale d u) = z3Scale (c * d) u := by
    intro c d u; unfold z3Scale
    exact congr (congrArg ZSqrt3.mk (int_mul_assoc c d u.a).symm) (int_mul_assoc c d u.b).symm
  have hz3_mul_ofInt : ∀ (u : ZSqrt3) (c : Int), z3Mul u (z3OfInt c) = z3Scale c u := by
    intro u c; unfold z3Mul z3OfInt z3Scale
    rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_zero_add, int_mul_comm u.a c, int_mul_comm u.b c]
  have hz3_scale_mul_l : ∀ (c : Int) (u v : ZSqrt3), z3Mul (z3Scale c u) v = z3Scale c (z3Mul u v) := by
    intro c u v; unfold z3Mul z3Scale
    let env : Nat → Int := fun | 0 => c | 1 => u.a | 2 => u.b | 3 => v.a | _ => v.b
    exact congr (congrArg ZSqrt3.mk
      (pe_eq_of_norm env
        (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 1)) (PE.v 3)) (PE.mul (PE.c 3) (PE.mul (PE.mul (PE.v 0) (PE.v 2)) (PE.v 4))))
        (PE.mul (PE.v 0) (PE.add (PE.mul (PE.v 1) (PE.v 3)) (PE.mul (PE.c 3) (PE.mul (PE.v 2) (PE.v 4))))) rfl))
      (pe_eq_of_norm env
        (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 1)) (PE.v 4)) (PE.mul (PE.mul (PE.v 0) (PE.v 2)) (PE.v 3)))
        (PE.mul (PE.v 0) (PE.add (PE.mul (PE.v 1) (PE.v 4)) (PE.mul (PE.v 2) (PE.v 3)))) rfl)
  have hz3_scale_mul_r : ∀ (c : Int) (u v : ZSqrt3), z3Mul u (z3Scale c v) = z3Scale c (z3Mul u v) := by
    intro c u v; rw [hz3_mul_comm, hz3_scale_mul_l, hz3_mul_comm]
  have h1m_pow3 : ∀ u : ZSqrt3, z3Pow3 (z3Sub z3One u) =
      z3Sub (z3Add (z3Sub z3One (z3Scale 3 u)) (z3Scale 3 (z3Mul u u))) (z3Mul u (z3Mul u u)) := by
    intro u
    unfold z3Pow3
    repeat rw [hz3_sub_mul]
    repeat rw [hz3_mul_sub]
    repeat rw [hz3_one_mul]
    repeat rw [hz3_mul_one]
    unfold z3Add z3Sub z3Scale
    have hcomb : ∀ o a b c : Int,
        ((o - a) - (a - b)) - ((a - b) - (b - c)) = (((o - 3 * a) + 3 * b) - c) := by
      intro o a b c
      repeat rw [int_sub_eq_add_neg]
      exact pe_eq_of_norm (fun | 0 => o | 1 => a | 2 => b | _ => c)
        (peSub (peSub (peSub (PE.v 0) (PE.v 1)) (peSub (PE.v 1) (PE.v 2)))
               (peSub (peSub (PE.v 1) (PE.v 2)) (peSub (PE.v 2) (PE.v 3))))
        (peSub (PE.add (peSub (PE.v 0) (PE.mul (PE.c 3) (PE.v 1))) (PE.mul (PE.c 3) (PE.v 2))) (PE.v 3)) rfl
    exact congr (congrArg ZSqrt3.mk (hcomb z3One.a u.a (z3Mul u u).a (z3Mul u (z3Mul u u)).a))
                (hcomb z3One.b u.b (z3Mul u u).b (z3Mul u (z3Mul u u)).b)
  have hfac1 :
      z3Sub (z3Pow3 (z3Sub z3One y)) (z3Mul (z3Scale 2 (z3Mul y y)) (z3Sub (z3OfInt 3) y)) =
        z3Mul (z3Add y z3One) (z3Add (z3Sub (z3Mul y y) (z3Scale 4 y)) z3One) := by
    rw [h1m_pow3 y, hz3_scale_mul_l, hz3_mul_sub, hz3_mul_ofInt, hz3_mul_comm (z3Mul y y) y,
        hz3_add_mul, hz3_mul_add, hz3_mul_sub, hz3_mul_one, hz3_one_mul, hz3_scale_mul_r]
    unfold z3Add z3Sub z3Scale
    have hcomb : ∀ o a b c : Int,
        (((o - 3 * a) + 3 * b) - c) - 2 * (3 * b - c) =
        ((c - 4 * b) + a) + ((b - 4 * a) + o) := by
      intro o a b c
      repeat rw [int_sub_eq_add_neg]
      exact pe_eq_of_norm (fun | 0 => o | 1 => a | 2 => b | _ => c)
        (peSub (peSub (PE.add (peSub (PE.v 0) (PE.mul (PE.c 3) (PE.v 1))) (PE.mul (PE.c 3) (PE.v 2))) (PE.v 3))
               (PE.mul (PE.c 2) (peSub (PE.mul (PE.c 3) (PE.v 2)) (PE.v 3))))
        (PE.add (PE.add (peSub (PE.v 3) (PE.mul (PE.c 4) (PE.v 2))) (PE.v 1))
                (PE.add (peSub (PE.v 2) (PE.mul (PE.c 4) (PE.v 1))) (PE.v 0))) rfl
    exact congr (congrArg ZSqrt3.mk (hcomb z3One.a y.a (z3Mul y y).a (z3Mul y (z3Mul y y)).a))
                (hcomb z3One.b y.b (z3Mul y y).b (z3Mul y (z3Mul y y)).b)
  have hfac2 :
      z3Sub (z3Pow3 (z3Sub z3One (z3Mul y y)))
            (z3Add
              (z3Sub (z3Add (z3Scale 6 (z3Mul y y)) (z3Scale 12 (z3Mul (z3Mul y y) (z3Mul y y))))
                     (z3Scale 2 (z3Pow3 (z3Mul y y))))
              (z3Scale 16 (z3Mul (z3Mul y y) y))) =
        z3Mul (z3Mul (z3Mul (z3Add y z3One) (z3Add y z3One)) (z3Mul (z3Add y z3One) (z3Add y z3One)))
              (z3Add (z3Sub (z3Mul y y) (z3Scale 4 y)) z3One) := by
    let x := z3Mul y y
    let x2 := z3Mul x x
    let x3 := z3Mul x x2
    let xy := z3Mul x y
    have hy2_eq : z3Mul (z3Add y z3One) (z3Add y z3One) = z3Add (z3Add x (z3Scale 2 y)) z3One := by
      rw [hz3_add_mul, hz3_mul_add, hz3_mul_add, hz3_mul_one, hz3_one_mul]
      unfold z3Add z3Scale
      have ha : (x.a + y.a) + (y.a + z3One.a) = (x.a + 2 * y.a) + z3One.a :=
        pe_eq_of_norm (fun | 0 => x.a | 1 => y.a | _ => z3One.a)
          (PE.add (PE.add (PE.v 0) (PE.v 1)) (PE.add (PE.v 1) (PE.v 2)))
          (PE.add (PE.add (PE.v 0) (PE.mul (PE.c 2) (PE.v 1))) (PE.v 2)) rfl
      have hb : (x.b + y.b) + (y.b + z3One.b) = (x.b + 2 * y.b) + z3One.b :=
        pe_eq_of_norm (fun | 0 => x.b | 1 => y.b | _ => z3One.b)
          (PE.add (PE.add (PE.v 0) (PE.v 1)) (PE.add (PE.v 1) (PE.v 2)))
          (PE.add (PE.add (PE.v 0) (PE.mul (PE.c 2) (PE.v 1))) (PE.v 2)) rfl
      exact congr (congrArg ZSqrt3.mk ha) hb
    have hy4_eq : z3Mul (z3Add (z3Add x (z3Scale 2 y)) z3One) (z3Add (z3Add x (z3Scale 2 y)) z3One) =
        z3Add (z3Add (z3Add (z3Add x2 (z3Scale 4 xy)) (z3Scale 6 x)) (z3Scale 4 y)) z3One := by
      repeat rw [hz3_add_mul]
      repeat rw [hz3_mul_add]
      repeat rw [hz3_mul_one]
      repeat rw [hz3_one_mul]
      repeat rw [hz3_scale_mul_l]
      repeat rw [hz3_scale_mul_r]
      repeat rw [hz3_scale_scale]
      rw [hz3_mul_comm y x]
      unfold z3Add z3Scale
      have hcomb : ∀ a b c d e : Int,
          (((a + 2 * b) + c) + ((2 * b + (2 * 2) * c) + 2 * d)) + ((c + 2 * d) + e) =
          (((a + 4 * b) + 6 * c) + 4 * d) + e := by
        intro a b c d e
        exact pe_eq_of_norm (fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e)
          (PE.add (PE.add (PE.add (PE.add (PE.v 0) (PE.mul (PE.c 2) (PE.v 1))) (PE.v 2))
                          (PE.add (PE.add (PE.mul (PE.c 2) (PE.v 1)) (PE.mul (PE.mul (PE.c 2) (PE.c 2)) (PE.v 2))) (PE.mul (PE.c 2) (PE.v 3))))
                  (PE.add (PE.add (PE.v 2) (PE.mul (PE.c 2) (PE.v 3))) (PE.v 4)))
          (PE.add (PE.add (PE.add (PE.add (PE.v 0) (PE.mul (PE.c 4) (PE.v 1))) (PE.mul (PE.c 6) (PE.v 2))) (PE.mul (PE.c 4) (PE.v 3))) (PE.v 4)) rfl
      exact congr (congrArg ZSqrt3.mk (hcomb x2.a xy.a x.a y.a z3One.a))
                  (hcomb x2.b xy.b x.b y.b z3One.b)
    have hrhs_exp :
        z3Mul (z3Add (z3Add (z3Add (z3Add x2 (z3Scale 4 xy)) (z3Scale 6 x)) (z3Scale 4 y)) z3One)
              (z3Add (z3Sub x (z3Scale 4 y)) z3One) =
        z3Sub (z3Add (z3Sub (z3Sub x3 (z3Scale 9 x2)) (z3Scale 9 x)) z3One) (z3Scale 16 xy) := by
      have hx2_x : z3Mul x2 x = x3 := hz3_mul_comm x2 x
      have hxy_x : z3Mul xy x = z3Mul x2 y := by
        change z3Mul (z3Mul x y) x = z3Mul (z3Mul x x) y
        rw [hz3_mul_comm (z3Mul x y) x, ← hz3_mul_assoc]
      have hxy_y : z3Mul xy y = x2 := by
        change z3Mul (z3Mul x y) y = z3Mul x x
        rw [hz3_mul_assoc]
      rw [hz3_mul_add, hz3_mul_sub, hz3_mul_one, hz3_scale_mul_r]
      repeat rw [hz3_add_mul]
      repeat rw [hz3_scale_mul_l]
      rw [hx2_x, hxy_x, hxy_y, hz3_mul_comm y x, hz3_one_mul]
      have hyy : z3Mul y y = x := rfl
      rw [hyy]
      have hmul_o : z3Mul z3One y = y := hz3_one_mul y
      rw [hmul_o]
      unfold z3Add z3Sub z3Scale
      have hcomb : ∀ a b c d e f g : Int,
          (((((a + 4 * b) + 6 * c) + 4 * d) + e) -
           4 * ((((b + 4 * c) + 6 * d) + 4 * e) + f)) +
          ((((c + 4 * d) + 6 * e) + 4 * f) + g) =
          (((a - 9 * c) - 9 * e) + g) - 16 * d := by
        intro a b c d e f g
        repeat rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm (fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g)
          (PE.add (peSub (PE.add (PE.add (PE.add (PE.add (PE.v 0) (PE.mul (PE.c 4) (PE.v 1))) (PE.mul (PE.c 6) (PE.v 2))) (PE.mul (PE.c 4) (PE.v 3))) (PE.v 4))
                         (PE.mul (PE.c 4) (PE.add (PE.add (PE.add (PE.add (PE.v 1) (PE.mul (PE.c 4) (PE.v 2))) (PE.mul (PE.c 6) (PE.v 3))) (PE.mul (PE.c 4) (PE.v 4))) (PE.v 5))))
                  (PE.add (PE.add (PE.add (PE.add (PE.v 2) (PE.mul (PE.c 4) (PE.v 3))) (PE.mul (PE.c 6) (PE.v 4))) (PE.mul (PE.c 4) (PE.v 5))) (PE.v 6)))
          (peSub (PE.add (peSub (peSub (PE.v 0) (PE.mul (PE.c 9) (PE.v 2))) (PE.mul (PE.c 9) (PE.v 4))) (PE.v 6))
                 (PE.mul (PE.c 16) (PE.v 3))) rfl
      exact congr (congrArg ZSqrt3.mk (hcomb x3.a (z3Mul x2 y).a x2.a xy.a x.a y.a z3One.a))
                  (hcomb x3.b (z3Mul x2 y).b x2.b xy.b x.b y.b z3One.b)
    have hlhs_exp :
        z3Sub (z3Pow3 (z3Sub z3One x))
              (z3Add
                (z3Sub (z3Add (z3Scale 6 x) (z3Scale 12 x2))
                       (z3Scale 2 x3))
                (z3Scale 16 xy)) =
        z3Sub (z3Add (z3Sub (z3Sub x3 (z3Scale 9 x2)) (z3Scale 9 x)) z3One) (z3Scale 16 xy) := by
      rw [h1m_pow3 x]
      unfold z3Add z3Sub z3Scale
      have hcomb : ∀ o a b c d : Int,
          ((((o - 3 * a) + 3 * b) - c) - (((6 * a + 12 * b) - 2 * c) + 16 * d)) =
          ((((c - 9 * b) - 9 * a) + o) - 16 * d) := by
        intro o a b c d
        repeat rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm (fun | 0 => o | 1 => a | 2 => b | 3 => c | _ => d)
          (peSub (peSub (PE.add (peSub (PE.v 0) (PE.mul (PE.c 3) (PE.v 1))) (PE.mul (PE.c 3) (PE.v 2))) (PE.v 3))
                 (PE.add (peSub (PE.add (PE.mul (PE.c 6) (PE.v 1)) (PE.mul (PE.c 12) (PE.v 2))) (PE.mul (PE.c 2) (PE.v 3)))
                         (PE.mul (PE.c 16) (PE.v 4))))
          (peSub (PE.add (peSub (peSub (PE.v 3) (PE.mul (PE.c 9) (PE.v 2))) (PE.mul (PE.c 9) (PE.v 1))) (PE.v 0))
                 (PE.mul (PE.c 16) (PE.v 4))) rfl
      exact congr (congrArg ZSqrt3.mk (hcomb z3One.a x.a x2.a x3.a xy.a))
                  (hcomb z3One.b x.b x2.b x3.b xy.b)
    rw [hy2_eq, hy4_eq, hrhs_exp]
    exact hlhs_exp
  have hroots : z3Add (z3Sub (z3Mul y y) (z3Scale 4 y)) z3One = { a := 0, b := 0 } ↔
      (y = yHagedorn ∨ y = yHagedornInv) := by
    constructor
    · intro hq
      have hqa : (y.a * y.a + 3 * (y.b * y.b) - 4 * y.a) + 1 = 0 := congrArg ZSqrt3.a hq
      have hqb : (y.a * y.b + y.b * y.a - 4 * y.b) + 0 = 0 := congrArg ZSqrt3.b hq
      have hqb_fac : 2 * (y.b * (y.a - 2)) = 0 := by
        have heq : 2 * (y.b * (y.a - 2)) = (y.a * y.b + y.b * y.a - 4 * y.b) + 0 := by
          let env : Nat → Int := fun i => match i with | 0 => y.a | _ => y.b
          repeat rw [int_sub_eq_add_neg]
          exact pe_eq_of_norm env
            (PE.mul (PE.c 2) (PE.mul (PE.v 1) (peSub (PE.v 0) (PE.c 2))))
            (PE.add (peSub (PE.add (PE.mul (PE.v 0) (PE.v 1)) (PE.mul (PE.v 1) (PE.v 0))) (PE.mul (PE.c 4) (PE.v 1))) (PE.c 0)) rfl
        rw [heq]; exact hqb
      have h2ne : (2 : Int) ≠ 0 := fun h => by cases h
      have hba0 : y.b * (y.a - 2) = 0 := by
        rcases int_mul_eq_zero_or hqb_fac with h2 | hrest
        · exact absurd h2 h2ne
        · exact hrest
      rcases int_mul_eq_zero_or hba0 with hb0 | ha2
      · exfalso
        rw [hb0] at hqa
        have hsq3 : (y.a - 2) * (y.a - 2) = 3 := by
          have hdiff : (y.a - 2) * (y.a - 2) - 3 = (y.a * y.a + 3 * (0 * 0) - 4 * y.a) + 1 := by
            let env : Nat → Int := fun _ => y.a
            repeat rw [int_sub_eq_add_neg]
            exact pe_eq_of_norm env
              (peSub (PE.mul (peSub (PE.v 0) (PE.c 2)) (peSub (PE.v 0) (PE.c 2))) (PE.c 3))
              (PE.add (peSub (PE.add (PE.mul (PE.v 0) (PE.v 0)) (PE.mul (PE.c 3) (PE.mul (PE.c 0) (PE.c 0)))) (PE.mul (PE.c 4) (PE.v 0))) (PE.c 1)) rfl
          apply int_eq_zero_of_sub_eq_zero
          rw [hdiff]; exact hqa
        have hno_sq3 : ∀ n2 : Nat, (n2 + 2) * (n2 + 2) ≠ 3 := by
          intro n2 hnat
          have hge4 : 4 ≤ (n2 + 2) * (n2 + 2) := by
            have h1 : (n2 + 2) * (n2 + 2) = 4 + (n2 * n2 + n2 * 2 + 2 * n2) := by
              rw [Nat.mul_add, nat_add_mul, nat_add_mul]
              change (n2 * n2 + 2 * n2) + (n2 * 2 + 4) = 4 + (n2 * n2 + n2 * 2 + 2 * n2)
              rw [Nat.add_comm (n2 * 2) 4, Nat.add_comm (n2 * n2 + 2 * n2), ← Nat.add_assoc,
                  Nat.add_assoc 4 (n2 * 2), Nat.add_comm (n2 * 2) (n2 * n2), Nat.add_assoc]
            rw [h1]
            exact Nat.le_add_right 4 _
          rw [hnat] at hge4
          exact Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge4)))
        cases hm : y.a - 2 with
        | ofNat n =>
          rw [hm] at hsq3
          cases n with
          | zero => exact Nat.noConfusion (Int.ofNat.inj hsq3)
          | succ n1 =>
            cases n1 with
            | zero => exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj hsq3))
            | succ n2 => exact hno_sq3 n2 (Int.ofNat.inj hsq3)
        | negSucc n =>
          rw [hm] at hsq3
          cases n with
          | zero => exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj hsq3))
          | succ n2 => exact hno_sq3 n2 (Int.ofNat.inj hsq3)
      · have hya : y.a = 2 := int_eq_zero_of_sub_eq_zero ha2
        rw [hya] at hqa
        have hb2 : 3 * ((y.b - 1) * (y.b + 1)) = 0 := by
          have heq : 3 * ((y.b - 1) * (y.b + 1)) = (2 * 2 + 3 * (y.b * y.b) - 4 * 2) + 1 := by
            let env : Nat → Int := fun _ => y.b
            repeat rw [int_sub_eq_add_neg]
            exact pe_eq_of_norm env
              (PE.mul (PE.c 3) (PE.mul (peSub (PE.v 0) (PE.c 1)) (PE.add (PE.v 0) (PE.c 1))))
              (PE.add (peSub (PE.add (PE.mul (PE.c 2) (PE.c 2)) (PE.mul (PE.c 3) (PE.mul (PE.v 0) (PE.v 0)))) (PE.mul (PE.c 4) (PE.c 2))) (PE.c 1)) rfl
          rw [heq]; exact hqa
        have h3ne : (3 : Int) ≠ 0 := fun h => by cases h
        have hbp : (y.b - 1) * (y.b + 1) = 0 := by
          rcases int_mul_eq_zero_or hb2 with h3 | hr
          · exact absurd h3 h3ne
          · exact hr
        rcases int_mul_eq_zero_or hbp with hbm1 | hbp1
        · have hyb : y.b = 1 := int_eq_zero_of_sub_eq_zero hbm1
          exact Or.inr (by cases y; exact congr (congrArg ZSqrt3.mk hya) hyb)
        · have hyb : y.b = -1 := by
            apply int_eq_zero_of_sub_eq_zero
            have heq : y.b - (-1) = y.b + 1 := by
              rw [int_sub_eq_add_neg, int_neg_neg]
            rw [heq]; exact hbp1
          exact Or.inl (by cases y; exact congr (congrArg ZSqrt3.mk hya) hyb)
    · rintro (rfl | rfl) <;> rfl
  have himp : z3Add (z3Sub (z3Mul y y) (z3Scale 4 y)) z3One = { a := 0, b := 0 } →
      z3Mul (z3Scale 2 (z3Mul y y)) (z3Sub (z3OfInt 3) y) = z3Pow3 (z3Sub z3One y) ∧
      z3Add
        (z3Sub (z3Add (z3Scale 6 (z3Mul y y)) (z3Scale 12 (z3Mul (z3Mul y y) (z3Mul y y))))
               (z3Scale 2 (z3Pow3 (z3Mul y y))))
        (z3Scale 16 (z3Mul (z3Mul y y) y)) =
        z3Pow3 (z3Sub z3One (z3Mul y y)) := by
    intro hq
    have hmul0 : ∀ u : ZSqrt3, z3Mul u { a := 0, b := 0 } = { a := 0, b := 0 } := by
      intro u
      unfold z3Mul
      rw [int_mul_zero, int_mul_zero, int_mul_zero]
      rfl
    have hsub0 : ∀ u v : ZSqrt3, z3Sub u v = { a := 0, b := 0 } → v = u := by
      intro u v h
      have ha : u.a - v.a = 0 := congrArg ZSqrt3.a h
      have hb : u.b - v.b = 0 := congrArg ZSqrt3.b h
      cases u; cases v
      exact congr (congrArg ZSqrt3.mk (int_eq_zero_of_sub_eq_zero ha).symm) (int_eq_zero_of_sub_eq_zero hb).symm
    have h1 := hfac1
    rw [hq, hmul0] at h1
    have h2 := hfac2
    rw [hq, hmul0] at h2
    exact ⟨hsub0 _ _ h1, hsub0 _ _ h2⟩
  exact ⟨hfac1, hfac2, hroots, himp⟩

-- 2.3 PT-13 Schur Complement Elimination & Scheme Invariance (175v1 Sec. 4-5)
-- Theorem 5
theorem pt13_schur_elimination_and_scheme_invariance
    (m2sq kappa bTilde u1 u2 a2 q4 c3 d : Int) :
    m2sq * (m2sq * (u2 * u2) + 2 * kappa * (u1 * u1) * u2 + bTilde * ((u1 * u1) * (u1 * u1))) =
      (m2sq * u2 + kappa * (u1 * u1)) * (m2sq * u2 + kappa * (u1 * u1)) +
      (m2sq * bTilde - kappa * kappa) * ((u1 * u1) * (u1 * u1)) ∧
    (a2 * q4 - 4 * d * (2 * c3 + d)) + 4 * ((c3 + d) * (c3 + d)) =
      a2 * q4 + 4 * (c3 * c3) := by
  have hschur :
      m2sq * (m2sq * (u2 * u2) + 2 * kappa * (u1 * u1) * u2 + bTilde * ((u1 * u1) * (u1 * u1))) =
        (m2sq * u2 + kappa * (u1 * u1)) * (m2sq * u2 + kappa * (u1 * u1)) +
        (m2sq * bTilde - kappa * kappa) * ((u1 * u1) * (u1 * u1)) := by
    let env : Nat → Int := fun i =>
      match i with
      | 0 => m2sq | 1 => kappa | 2 => bTilde | 3 => u1 | _ => u2
    let m := PE.v 0; let k := PE.v 1; let bt := PE.v 2; let x1 := PE.v 3; let x2 := PE.v 4
    let x1sq := PE.mul x1 x1
    let x1q := PE.mul x1sq x1sq
    let lhs := PE.mul m (PE.add (PE.add (PE.mul m (PE.mul x2 x2))
                                        (PE.mul (PE.mul (PE.mul (PE.c 2) k) x1sq) x2))
                                (PE.mul bt x1q))
    let term1 := PE.add (PE.mul m x2) (PE.mul k x1sq)
    let rhs := PE.add (PE.mul term1 term1) (PE.mul (peSub (PE.mul m bt) (PE.mul k k)) x1q)
    rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  have hscheme :
      (a2 * q4 - 4 * d * (2 * c3 + d)) + 4 * ((c3 + d) * (c3 + d)) =
        a2 * q4 + 4 * (c3 * c3) := by
    let env : Nat → Int := fun i =>
      match i with
      | 0 => a2 | 1 => q4 | 2 => c3 | _ => d
    let va := PE.v 0; let vq := PE.v 1; let vc := PE.v 2; let vd := PE.v 3
    let lhs := PE.add (peSub (PE.mul va vq) (PE.mul (PE.mul (PE.c 4) vd) (PE.add (PE.mul (PE.c 2) vc) vd)))
                      (PE.mul (PE.c 4) (PE.mul (PE.add vc vd) (PE.add vc vd)))
    let rhs := PE.add (PE.mul va vq) (PE.mul (PE.c 4) (PE.mul vc vc))
    rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  exact ⟨hschur, hscheme⟩

-- 2.4 App. G Table 4 Row 8 Pure-Q Enclosure & Hexagonal A2 Eisenstein Lattice Norm
def hexNorm (m n : Int) : Int := m * m + m * n + n * n

structure HexZ where
  m : Int
  n : Int

-- Eisenstein ring Z[omega], omega^2 + omega + 1 = 0, norm(m - n*omega) = m^2 + m*n + n^2
def hexMul (u v : HexZ) : HexZ :=
  { m := u.m * v.m - u.n * v.n
    n := u.m * v.n + u.n * v.m + u.n * v.n }

def hexZNorm (u : HexZ) : Int := hexNorm u.m u.n

def row8L2Num : Int := 53056
def row8L2Den : Int := 76545
def row8U3Num : Int := 25337363
def row8U3Den : Int := 23063040

def hexShellRowCount (m bound target : Int) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let n : Int := Int.ofNat j - bound
    (if isZ (hexNorm m n - target) then 1 else 0) + hexShellRowCount m bound target j

def hexShellColCount (bound target : Int) (cols : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let m : Int := Int.ofNat i - bound
    hexShellRowCount m bound target cols + hexShellColCount bound target cols i

def hexShellCount5 (target : Int) : Nat :=
  hexShellColCount 5 target 11 11

private def peHexMultLhs : PE :=
  let m1 := PE.v 0; let n1 := PE.v 1; let m2 := PE.v 2; let n2 := PE.v 3
  let rm := peSub (PE.mul m1 m2) (PE.mul n1 n2)
  let rn := PE.add (PE.add (PE.mul m1 n2) (PE.mul n1 m2)) (PE.mul n1 n2)
  PE.add (PE.add (PE.mul rm rm) (PE.mul rm rn)) (PE.mul rn rn)

private def peHexMultRhs : PE :=
  let m1 := PE.v 0; let n1 := PE.v 1; let m2 := PE.v 2; let n2 := PE.v 3
  PE.mul (PE.add (PE.add (PE.mul m1 m1) (PE.mul m1 n1)) (PE.mul n1 n1))
         (PE.add (PE.add (PE.mul m2 m2) (PE.mul m2 n2)) (PE.mul n2 n2))

private theorem peHexMult_ok : peNorm peHexMultLhs = peNorm peHexMultRhs := rfl

-- Theorem 6
theorem app_g_table4_row8_and_hex_shell_bounds (u v : HexZ) :
    (4 * row8L2Den * row8U3Den + 4 * row8L2Num * row8U3Den - 3 * row8U3Num * row8L2Den) * appGRow8TargetDen >
      appGRow8TargetNum * (row8L2Den * row8U3Den) ∧
    4 * hexNorm u.m u.n = (2 * u.m + u.n) * (2 * u.m + u.n) + 3 * (u.n * u.n) ∧
    (0 : Int) ≤ 4 * hexNorm u.m u.n ∧
    hexZNorm (hexMul u v) = hexZNorm u * hexZNorm v ∧
    (hexNorm u.m u.n ≤ 7 →
      3 * (u.n * u.n) ≤ 28 ∧ (2 * u.m + u.n) * (2 * u.m + u.n) ≤ 28) ∧
    (hexShellCount5 1 = 6 ∧ hexShellCount5 3 = 6 ∧ hexShellCount5 4 = 6 ∧ hexShellCount5 7 = 12) := by
  have hrow8 :
      (4 * row8L2Den * row8U3Den + 4 * row8L2Num * row8U3Den - 3 * row8U3Num * row8L2Den) * appGRow8TargetDen >
        appGRow8TargetNum * (row8L2Den * row8U3Den) := by
    decide
  have hhex4 : 4 * hexNorm u.m u.n = (2 * u.m + u.n) * (2 * u.m + u.n) + 3 * (u.n * u.n) := by
    unfold hexNorm
    let env : Nat → Int := fun i => match i with | 0 => u.m | _ => u.n
    let vm := PE.v 0; let vn := PE.v 1
    let lhs := PE.mul (PE.c 4) (PE.add (PE.add (PE.mul vm vm) (PE.mul vm vn)) (PE.mul vn vn))
    let t := PE.add (PE.mul (PE.c 2) vm) vn
    let rhs := PE.add (PE.mul t t) (PE.mul (PE.c 3) (PE.mul vn vn))
    exact pe_eq_of_norm env lhs rhs rfl
  have hhexnn : (0 : Int) ≤ 4 * hexNorm u.m u.n := by
    rw [hhex4]
    exact int_add_nonneg (int_sq_nonneg _) (int_mul_nonneg (int_nonneg_of_ofNat 3) (int_sq_nonneg _))
  have hmult : hexZNorm (hexMul u v) = hexZNorm u * hexZNorm v := by
    unfold hexZNorm hexNorm hexMul
    let env : Nat → Int := fun i =>
      match i with | 0 => u.m | 1 => u.n | 2 => v.m | _ => v.n
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peHexMultLhs peHexMultRhs peHexMult_ok
  have hbox : hexNorm u.m u.n ≤ 7 →
      3 * (u.n * u.n) ≤ 28 ∧ (2 * u.m + u.n) * (2 * u.m + u.n) ≤ 28 := by
    intro hle
    have h4 : 4 * hexNorm u.m u.n ≤ 28 :=
      int_mul_le_mul_of_nonneg_left (int_nonneg_of_ofNat 4) hle
    rw [hhex4] at h4
    have hsq1 : (0 : Int) ≤ (2 * u.m + u.n) * (2 * u.m + u.n) := int_sq_nonneg _
    have hsq2 : (0 : Int) ≤ 3 * (u.n * u.n) :=
      int_mul_nonneg (int_nonneg_of_ofNat 3) (int_sq_nonneg _)
    have hn : 3 * (u.n * u.n) ≤ 28 := by
      have hsub1 : (0 : Int) ≤ 28 - 3 * (u.n * u.n) := by
        have hdiff : 28 - 3 * (u.n * u.n) =
            (28 - ((2 * u.m + u.n) * (2 * u.m + u.n) + 3 * (u.n * u.n))) +
              (2 * u.m + u.n) * (2 * u.m + u.n) := by
          let env : Nat → Int := fun i =>
            match i with | 0 => (2 * u.m + u.n) * (2 * u.m + u.n) | _ => 3 * (u.n * u.n)
          rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
          exact pe_eq_of_norm env
            (peSub (PE.c 28) (PE.v 1))
            (PE.add (peSub (PE.c 28) (PE.add (PE.v 0) (PE.v 1))) (PE.v 0)) rfl
        rw [hdiff]
        exact int_add_nonneg (int_sub_nonneg_of_le h4) hsq1
      exact int_le_of_sub_nonneg hsub1
    have hm : (2 * u.m + u.n) * (2 * u.m + u.n) ≤ 28 := by
      have hsub2 : (0 : Int) ≤ 28 - (2 * u.m + u.n) * (2 * u.m + u.n) := by
        have hdiff : 28 - (2 * u.m + u.n) * (2 * u.m + u.n) =
            (28 - ((2 * u.m + u.n) * (2 * u.m + u.n) + 3 * (u.n * u.n))) +
              3 * (u.n * u.n) := by
          let env : Nat → Int := fun i =>
            match i with | 0 => (2 * u.m + u.n) * (2 * u.m + u.n) | _ => 3 * (u.n * u.n)
          rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
          exact pe_eq_of_norm env
            (peSub (PE.c 28) (PE.v 0))
            (peSub (PE.c 28) (PE.add (PE.v 0) (PE.v 1)) |>.add (PE.v 1)) rfl
        rw [hdiff]
        exact int_add_nonneg (int_sub_nonneg_of_le h4) hsq2
      exact int_le_of_sub_nonneg hsub2
    exact ⟨hn, hm⟩
  have hshells :
      hexShellCount5 1 = 6 ∧ hexShellCount5 3 = 6 ∧ hexShellCount5 4 = 6 ∧ hexShellCount5 7 = 12 := by
    decide
  exact ⟨hrow8, hhex4, hhexnn, hmult, hbox, hshells⟩

-- 2.5 Cutoff Counterterm Uniqueness (k = -c iff O(g^4)/O(g^2) cancellation) & -4/3 U-4 Witness (175v1 Sec. 9 U-4)
-- Theorem 7
theorem cutoff_counterterm_four_thirds_exact_cancellation (d c k h2 h4 g : Int) :
    ((∀ t : Int, (d * h2 * (t * t) + (d * h4 + c * h2) * ((t * t) * (t * t))) +
          k * h2 * ((t * t) * (t * t)) =
        d * h2 * (t * t) + d * h4 * ((t * t) * (t * t))) ↔ (h2 = 0 ∨ k = -c)) ∧
    (d ≠ 0 →
      ((∀ t : Int, (d + c * (t * t)) * (d + k * (t * t)) =
          d * d + (c * k) * ((t * t) * (t * t))) ↔ k = -c)) ∧
    ((cutoffCountertermDen * h2 * (g * g) +
      (cutoffCountertermDen * h4 + 4 * h2) * ((g * g) * (g * g))) +
      (cutoffCountertermNum * h2 * ((g * g) * (g * g))) =
      cutoffCountertermDen * h2 * (g * g) + cutoffCountertermDen * h4 * ((g * g) * (g * g))) ∧
    ((∀ t : Int, (cutoffCountertermDen + 4 * (t * t)) * (cutoffCountertermDen + k * (t * t)) =
        9 + (4 * k) * ((t * t) * (t * t))) ↔ k = cutoffCountertermNum) := by
  have hadd_iff :
      (∀ t : Int, (d * h2 * (t * t) + (d * h4 + c * h2) * ((t * t) * (t * t))) +
            k * h2 * ((t * t) * (t * t)) =
          d * h2 * (t * t) + d * h4 * ((t * t) * (t * t))) ↔ (h2 = 0 ∨ k = -c) := by
    constructor
    · intro hall
      have h1 := hall 1
      have hdiff : (c + k) * h2 =
          ((d * h2 * (1 * 1) + (d * h4 + c * h2) * ((1 * 1) * (1 * 1))) + k * h2 * ((1 * 1) * (1 * 1))) -
          (d * h2 * (1 * 1) + d * h4 * ((1 * 1) * (1 * 1))) := by
        let env : Nat → Int := fun | 0 => d | 1 => c | 2 => k | 3 => h2 | _ => h4
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env
          (PE.mul (PE.add (PE.v 1) (PE.v 2)) (PE.v 3))
          (peSub
            (PE.add (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.c 1) (PE.c 1)))
                            (PE.mul (PE.add (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.v 1) (PE.v 3)))
                                    (PE.mul (PE.mul (PE.c 1) (PE.c 1)) (PE.mul (PE.c 1) (PE.c 1)))))
                    (PE.mul (PE.mul (PE.v 2) (PE.v 3)) (PE.mul (PE.mul (PE.c 1) (PE.c 1)) (PE.mul (PE.c 1) (PE.c 1)))))
            (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.c 1) (PE.c 1)))
                    (PE.mul (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.mul (PE.c 1) (PE.c 1)) (PE.mul (PE.c 1) (PE.c 1)))))) rfl
      rw [h1, int_sub_self] at hdiff
      rcases int_mul_eq_zero_or hdiff with hck | hh2
      · refine Or.inr ?_
        apply int_eq_zero_of_sub_eq_zero
        have heq : k - (-c) = c + k := by
          rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm]
        rw [heq]; exact hck
      · exact Or.inl hh2
    · rintro (hh2 | hk) t
      · rw [hh2]
        let env : Nat → Int := fun | 0 => d | 1 => c | 2 => k | 3 => h4 | _ => t
        let t2 := PE.mul (PE.v 4) (PE.v 4); let t4 := PE.mul t2 t2
        exact pe_eq_of_norm env
          (PE.add (PE.add (PE.mul (PE.mul (PE.v 0) (PE.c 0)) t2)
                          (PE.mul (PE.add (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.v 1) (PE.c 0))) t4))
                  (PE.mul (PE.mul (PE.v 2) (PE.c 0)) t4))
          (PE.add (PE.mul (PE.mul (PE.v 0) (PE.c 0)) t2) (PE.mul (PE.mul (PE.v 0) (PE.v 3)) t4)) rfl
      · rw [hk]
        let env : Nat → Int := fun | 0 => d | 1 => c | 2 => h2 | 3 => h4 | _ => t
        let t2 := PE.mul (PE.v 4) (PE.v 4); let t4 := PE.mul t2 t2
        exact pe_eq_of_norm env
          (PE.add (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 2)) t2)
                          (PE.mul (PE.add (PE.mul (PE.v 0) (PE.v 3)) (PE.mul (PE.v 1) (PE.v 2))) t4))
                  (PE.mul (PE.mul (PE.neg (PE.v 1)) (PE.v 2)) t4))
          (PE.add (PE.mul (PE.mul (PE.v 0) (PE.v 2)) t2) (PE.mul (PE.mul (PE.v 0) (PE.v 3)) t4)) rfl
  have hmul_iff : d ≠ 0 →
      ((∀ t : Int, (d + c * (t * t)) * (d + k * (t * t)) =
          d * d + (c * k) * ((t * t) * (t * t))) ↔ k = -c) := by
    intro hd
    constructor
    · intro hall
      have h1 := hall 1
      have hdiff : d * (c + k) =
          ((d + c * (1 * 1)) * (d + k * (1 * 1))) - (d * d + (c * k) * ((1 * 1) * (1 * 1))) := by
        let env : Nat → Int := fun | 0 => d | 1 => c | _ => k
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env
          (PE.mul (PE.v 0) (PE.add (PE.v 1) (PE.v 2)))
          (peSub
            (PE.mul (PE.add (PE.v 0) (PE.mul (PE.v 1) (PE.mul (PE.c 1) (PE.c 1))))
                    (PE.add (PE.v 0) (PE.mul (PE.v 2) (PE.mul (PE.c 1) (PE.c 1)))))
            (PE.add (PE.mul (PE.v 0) (PE.v 0))
                    (PE.mul (PE.mul (PE.v 1) (PE.v 2)) (PE.mul (PE.mul (PE.c 1) (PE.c 1)) (PE.mul (PE.c 1) (PE.c 1)))))) rfl
      rw [h1, int_sub_self] at hdiff
      rcases int_mul_eq_zero_or hdiff with hd0 | hck
      · exact absurd hd0 hd
      · apply int_eq_zero_of_sub_eq_zero
        have heq : k - (-c) = c + k := by
          rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm]
        rw [heq]; exact hck
    · intro hk t
      rw [hk]
      let env : Nat → Int := fun | 0 => d | 1 => c | _ => t
      let t2 := PE.mul (PE.v 2) (PE.v 2); let t4 := PE.mul t2 t2
      exact pe_eq_of_norm env
        (PE.mul (PE.add (PE.v 0) (PE.mul (PE.v 1) t2)) (PE.add (PE.v 0) (PE.mul (PE.neg (PE.v 1)) t2)))
        (PE.add (PE.mul (PE.v 0) (PE.v 0)) (PE.mul (PE.mul (PE.v 1) (PE.neg (PE.v 1))) t4)) rfl
  have hwit_add :
      (cutoffCountertermDen * h2 * (g * g) +
        (cutoffCountertermDen * h4 + 4 * h2) * ((g * g) * (g * g))) +
        (cutoffCountertermNum * h2 * ((g * g) * (g * g))) =
        cutoffCountertermDen * h2 * (g * g) + cutoffCountertermDen * h4 * ((g * g) * (g * g)) := by
    unfold cutoffCountertermDen cutoffCountertermNum
    let env : Nat → Int := fun i => match i with | 0 => h2 | 1 => h4 | _ => g
    let v2 := PE.v 0; let v4 := PE.v 1; let vg := PE.v 2
    let g2 := PE.mul vg vg; let g4 := PE.mul g2 g2
    let lhs := PE.add
      (PE.add (PE.mul (PE.mul (PE.c 3) v2) g2)
              (PE.mul (PE.add (PE.mul (PE.c 3) v4) (PE.mul (PE.c 4) v2)) g4))
      (PE.mul (PE.mul (PE.c (-4)) v2) g4)
    let rhs := PE.add (PE.mul (PE.mul (PE.c 3) v2) g2) (PE.mul (PE.mul (PE.c 3) v4) g4)
    exact pe_eq_of_norm env lhs rhs rfl
  have hwit_uniq :
      (∀ t : Int, (cutoffCountertermDen + 4 * (t * t)) * (cutoffCountertermDen + k * (t * t)) =
          9 + (4 * k) * ((t * t) * (t * t))) ↔ k = cutoffCountertermNum := by
    unfold cutoffCountertermDen cutoffCountertermNum
    constructor
    · intro hall
      have h1 := hall 1
      have hdiff : 3 * (4 + k) =
          ((3 + 4 * (1 * 1)) * (3 + k * (1 * 1))) - (9 + (4 * k) * ((1 * 1) * (1 * 1))) := by
        let env : Nat → Int := fun _ => k
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env
          (PE.mul (PE.c 3) (PE.add (PE.c 4) (PE.v 0)))
          (peSub
            (PE.mul (PE.add (PE.c 3) (PE.mul (PE.c 4) (PE.mul (PE.c 1) (PE.c 1))))
                    (PE.add (PE.c 3) (PE.mul (PE.v 0) (PE.mul (PE.c 1) (PE.c 1)))))
            (PE.add (PE.c 9) (PE.mul (PE.mul (PE.c 4) (PE.v 0)) (PE.mul (PE.mul (PE.c 1) (PE.c 1)) (PE.mul (PE.c 1) (PE.c 1)))))) rfl
      rw [h1, int_sub_self] at hdiff
      have h3ne : (3 : Int) ≠ 0 := fun h => by cases h
      rcases int_mul_eq_zero_or hdiff with h30 | h4k
      · exact absurd h30 h3ne
      · apply int_eq_zero_of_sub_eq_zero
        have heq : k - (-4) = 4 + k := by
          rw [int_sub_eq_add_neg, int_neg_neg, int_add_comm]
        rw [heq]; exact h4k
    · intro hk t
      rw [hk]
      let env : Nat → Int := fun _ => t
      let t2 := PE.mul (PE.v 0) (PE.v 0); let t4 := PE.mul t2 t2
      exact pe_eq_of_norm env
        (PE.mul (PE.add (PE.c 3) (PE.mul (PE.c 4) t2)) (PE.add (PE.c 3) (PE.mul (PE.c (-4)) t2)))
        (PE.add (PE.c 9) (PE.mul (PE.mul (PE.c 4) (PE.c (-4))) t4)) rfl
  exact ⟨hadd_iff, hmul_iff, hwit_add, hwit_uniq⟩

structure RatPair where
  num : Int
  den : Int

def ratAdd (a b : RatPair) : RatPair :=
  { num := a.num * b.den + b.num * a.den, den := a.den * b.den }

-- Exact discrete UV shell sum: sum_{j=0}^{J-1} 4 / (3 * (j + 1) * (j + 2)) = (4 * J) / (3 * (J + 1))
def uvDiscreteSum : Nat → RatPair
  | 0 => { num := 0, den := 1 }
  | k + 1 =>
    ratAdd (uvDiscreteSum k)
           { num := 4, den := 3 * Int.ofNat (k + 1) * Int.ofNat (k + 2) }

private theorem uvDiscreteSum_closed (J : Nat) :
    3 * Int.ofNat (J + 1) * (uvDiscreteSum J).num = 4 * Int.ofNat J * (uvDiscreteSum J).den ∧
    (1 : Int) ≤ (uvDiscreteSum J).den := by
  induction J with
  | zero =>
    exact ⟨rfl, int_nonneg_of_ofNat 0⟩
  | succ k ih =>
    rcases ih with ⟨ihEq, ihDen⟩
    unfold uvDiscreteSum ratAdd
    let s := uvDiscreteSum k
    let dstep : Int := 3 * Int.ofNat (k + 1) * Int.ofNat (k + 2)
    have hstepDen : (1 : Int) ≤ dstep := by
      change (1 : Int) ≤ Int.ofNat (3 * (k + 1) * (k + 2))
      apply int_le_of_nonneg_sub
      have hge : 1 ≤ 3 * (k + 1) * (k + 2) := by
        have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have h2 : 1 ≤ k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
        have h3 : 1 ≤ 3 := by decide
        have h12 : 1 * 1 ≤ 3 * (k + 1) := Nat.mul_le_mul h3 h1
        exact Nat.mul_le_mul h12 h2
      rcases nat_exists_add_of_le hge with ⟨r, hr⟩
      rw [hr]
      have hsub : Int.ofNat (1 + r) - 1 = Int.ofNat r := by
        rw [int_sub_eq_add_neg]
        change Int.ofNat 1 + Int.ofNat r + -(Int.ofNat 1) = Int.ofNat r
        rw [int_add_comm (Int.ofNat 1) (Int.ofNat r), int_add_assoc, int_add_right_neg, int_add_zero]
      rw [hsub]
      exact Int.NonNeg.mk r
    have hdenProd : (1 : Int) ≤ s.den * dstep := by
      have h0s : (0 : Int) ≤ s.den := int_le_trans (int_nonneg_of_ofNat 1) ihDen
      have h1 : (1 : Int) * 1 ≤ s.den * dstep := by
        have ha : (1 : Int) * 1 ≤ s.den * 1 := by
          rw [int_mul_one, int_mul_one]
          exact ihDen
        have hb : s.den * 1 ≤ s.den * dstep := int_mul_le_mul_of_nonneg_left h0s hstepDen
        exact int_le_trans ha hb
      exact h1
    have hnumEq :
        3 * Int.ofNat (k + 2) * (s.num * dstep + 4 * s.den) =
          4 * Int.ofNat (k + 1) * (s.den * dstep) := by
      have hK1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      have hK2 : Int.ofNat (k + 2) = Int.ofNat k + 2 := rfl
      have hstep :
          3 * Int.ofNat (k + 2) * (s.num * (3 * Int.ofNat (k + 1) * Int.ofNat (k + 2)) + 4 * s.den) =
            3 * Int.ofNat (k + 2) * Int.ofNat (k + 2) * (3 * Int.ofNat (k + 1) * s.num) +
            12 * Int.ofNat (k + 2) * s.den := by
        let env : Nat → Int := fun i =>
          match i with | 0 => Int.ofNat (k + 1) | 1 => Int.ofNat (k + 2) | 2 => s.num | _ => s.den
        let k1 := PE.v 0; let k2 := PE.v 1; let sn := PE.v 2; let sd := PE.v 3
        let lhs := PE.mul (PE.mul (PE.c 3) k2)
                          (PE.add (PE.mul sn (PE.mul (PE.mul (PE.c 3) k1) k2)) (PE.mul (PE.c 4) sd))
        let rhs := PE.add (PE.mul (PE.mul (PE.mul (PE.c 3) k2) k2) (PE.mul (PE.mul (PE.c 3) k1) sn))
                          (PE.mul (PE.mul (PE.c 12) k2) sd)
        exact pe_eq_of_norm env lhs rhs rfl
      change 3 * Int.ofNat (k + 2) * (s.num * (3 * Int.ofNat (k + 1) * Int.ofNat (k + 2)) + 4 * s.den) =
        4 * Int.ofNat (k + 1) * (s.den * (3 * Int.ofNat (k + 1) * Int.ofNat (k + 2)))
      rw [hstep, ihEq, hK1, hK2]
      let env : Nat → Int := fun i => match i with | 0 => Int.ofNat k | _ => s.den
      let vk := PE.v 0; let sd := PE.v 1
      let k1 := PE.add vk (PE.c 1); let k2 := PE.add vk (PE.c 2)
      let lhs := PE.add (PE.mul (PE.mul (PE.mul (PE.c 3) k2) k2) (PE.mul (PE.mul (PE.c 4) vk) sd))
                        (PE.mul (PE.mul (PE.c 12) k2) sd)
      let rhs := PE.mul (PE.mul (PE.c 4) k1) (PE.mul sd (PE.mul (PE.mul (PE.c 3) k1) k2))
      exact pe_eq_of_norm env lhs rhs rfl
    exact ⟨hnumEq, hdenProd⟩

-- Theorem 8
theorem cutoff_discrete_uv_sum_telescoping_and_omission_obstruction (J : Nat) (hJ : 1 ≤ J) :
    let s := uvDiscreteSum J
    let res := ratAdd s { num := cutoffCountertermNum, den := cutoffCountertermDen }
    3 * Int.ofNat (J + 1) * s.num = 4 * Int.ofNat J * s.den ∧
    3 * Int.ofNat (J + 1) * res.num = cutoffCountertermNum * res.den ∧
    2 * s.den ≤ 3 * s.num ∧
    s.num ≠ 0 := by
  rcases uvDiscreteSum_closed J with ⟨hclosed, hden⟩
  have hres :
      3 * Int.ofNat (J + 1) * (ratAdd (uvDiscreteSum J) { num := cutoffCountertermNum, den := cutoffCountertermDen }).num =
        cutoffCountertermNum * (ratAdd (uvDiscreteSum J) { num := cutoffCountertermNum, den := cutoffCountertermDen }).den := by
    unfold ratAdd cutoffCountertermNum cutoffCountertermDen
    have hrearr :
        3 * Int.ofNat (J + 1) * ((uvDiscreteSum J).num * 3 + (-4) * (uvDiscreteSum J).den) =
          3 * (3 * Int.ofNat (J + 1) * (uvDiscreteSum J).num) + (-12) * Int.ofNat (J + 1) * (uvDiscreteSum J).den := by
      let env : Nat → Int := fun i =>
        match i with | 0 => Int.ofNat (J + 1) | 1 => (uvDiscreteSum J).num | _ => (uvDiscreteSum J).den
      let vj := PE.v 0; let sn := PE.v 1; let sd := PE.v 2
      let lhs := PE.mul (PE.mul (PE.c 3) vj) (PE.add (PE.mul sn (PE.c 3)) (PE.mul (PE.c (-4)) sd))
      let rhs := PE.add (PE.mul (PE.c 3) (PE.mul (PE.mul (PE.c 3) vj) sn))
                        (PE.mul (PE.mul (PE.c (-12)) vj) sd)
      exact pe_eq_of_norm env lhs rhs rfl
    rw [hrearr, hclosed]
    have hJ1 : Int.ofNat (J + 1) = Int.ofNat J + 1 := rfl
    rw [hJ1]
    let env : Nat → Int := fun i => match i with | 0 => Int.ofNat J | _ => (uvDiscreteSum J).den
    let vj := PE.v 0; let sd := PE.v 1
    let lhs := PE.add (PE.mul (PE.c 3) (PE.mul (PE.mul (PE.c 4) vj) sd))
                      (PE.mul (PE.mul (PE.c (-12)) (PE.add vj (PE.c 1))) sd)
    let rhs := PE.mul (PE.c (-4)) (PE.mul sd (PE.c 3))
    exact pe_eq_of_norm env lhs rhs rfl
  have hge23 : 2 * (uvDiscreteSum J).den ≤ 3 * (uvDiscreteSum J).num := by
    have hJpos : (1 : Int) ≤ Int.ofNat J := by
      rcases nat_exists_add_of_le hJ with ⟨r, hr⟩
      rw [hr]
      apply int_le_of_nonneg_sub
      have hsub : Int.ofNat (1 + r) - 1 = Int.ofNat r := by
        rw [int_sub_eq_add_neg]
        change Int.ofNat 1 + Int.ofNat r + -(Int.ofNat 1) = Int.ofNat r
        rw [int_add_comm (Int.ofNat 1) (Int.ofNat r), int_add_assoc, int_add_right_neg, int_add_zero]
      rw [hsub]
      exact Int.NonNeg.mk r
    have h2J : 2 * Int.ofNat (J + 1) ≤ 4 * Int.ofNat J := by
      have hJ1 : Int.ofNat (J + 1) = Int.ofNat J + 1 := rfl
      rw [hJ1]
      apply int_le_of_sub_nonneg
      have hdiff : 4 * Int.ofNat J - 2 * (Int.ofNat J + 1) = 2 * (Int.ofNat J - 1) := by
        let env : Nat → Int := fun _ => Int.ofNat J
        let vj := PE.v 0
        let lhs := peSub (PE.mul (PE.c 4) vj) (PE.mul (PE.c 2) (PE.add vj (PE.c 1)))
        let rhs := PE.mul (PE.c 2) (peSub vj (PE.c 1))
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env lhs rhs rfl
      rw [hdiff]
      exact int_mul_nonneg (int_nonneg_of_ofNat 2) (int_sub_nonneg_of_le hJpos)
    have hden0 : (0 : Int) ≤ (uvDiscreteSum J).den := int_le_trans (int_nonneg_of_ofNat 1) hden
    have hmul : 2 * Int.ofNat (J + 1) * (uvDiscreteSum J).den ≤ 4 * Int.ofNat J * (uvDiscreteSum J).den := by
      rw [int_mul_comm (2 * Int.ofNat (J + 1)), int_mul_comm (4 * Int.ofNat J)]
      exact int_mul_le_mul_of_nonneg_left hden0 h2J
    rw [← hclosed] at hmul
    have hfac : Int.ofNat (J + 1) * (2 * (uvDiscreteSum J).den) ≤ Int.ofNat (J + 1) * (3 * (uvDiscreteSum J).num) := by
      have hl : Int.ofNat (J + 1) * (2 * (uvDiscreteSum J).den) = 2 * Int.ofNat (J + 1) * (uvDiscreteSum J).den := by
        rw [int_mul_left_comm, int_mul_assoc]
      have hr : Int.ofNat (J + 1) * (3 * (uvDiscreteSum J).num) = 3 * Int.ofNat (J + 1) * (uvDiscreteSum J).num := by
        rw [int_mul_left_comm, int_mul_assoc]
      rw [hl, hr]
      exact hmul
    have hsub := int_sub_nonneg_of_le hfac
    rw [← int_mul_sub] at hsub
    have hsub' : Int.NonNeg (Int.ofNat (J + 1) * (3 * (uvDiscreteSum J).num - 2 * (uvDiscreteSum J).den)) :=
      int_nonneg_of_le_zero hsub
    apply int_le_of_nonneg_sub
    cases hdiff : (3 * (uvDiscreteSum J).num - 2 * (uvDiscreteSum J).den) with
    | ofNat m => exact Int.NonNeg.mk m
    | negSucc m =>
      rw [hdiff] at hsub'
      change Int.NonNeg (Int.negOfNat ((J + 1) * (m + 1))) at hsub'
      have hpos : 0 < (J + 1) * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.zero_lt_succ _
      rcases nat_exists_add_of_le hpos with ⟨q, hq⟩
      have hq1 : (J + 1) * (m + 1) = q + 1 := by rw [hq, Nat.add_comm]
      rw [hq1] at hsub'
      cases hsub'
  have hnz : (uvDiscreteSum J).num ≠ 0 := by
    intro h0
    rw [h0, int_mul_zero] at hge23
    have h1 : (2 : Int) ≤ 0 := by
      have h2d : (2 : Int) ≤ 2 * (uvDiscreteSum J).den := by
        have h := int_mul_le_mul_of_nonneg_left (int_nonneg_of_ofNat 2) hden
        rw [int_mul_one] at h
        exact h
      exact int_le_trans h2d hge23
    cases h1
  exact ⟨hclosed, hres, hge23, hnz⟩

-- 2.6 Delsarte / Mellin LP Positivity Certificates (U-2: End-to-End 2d, E8=240, S3 V120<=132<720)
def vecDot (d : Nat) (u v : Nat → Int) : Int := sumFin d (fun a => u a * v a)

private theorem lagrange_int_sq_ineq (d : Nat) (x : Nat → Int) :
    sumFin d x * sumFin d x ≤ Int.ofNat d * sumFin d (fun a => x a * x a) := by
  have hident :
      sumFin d (fun a => sumFin d (fun b => (x a - x b) * (x a - x b))) =
        2 * (Int.ofNat d * sumFin d (fun a => x a * x a) - sumFin d x * sumFin d x) := by
    have hinner : ∀ a : Nat,
        sumFin d (fun b => (x a - x b) * (x a - x b)) =
          Int.ofNat d * (x a * x a) - 2 * x a * sumFin d x + sumFin d (fun b => x b * x b) := by
      intro a
      have hexp : ∀ b : Nat, (x a - x b) * (x a - x b) = x a * x a - 2 * x a * x b + x b * x b := by
        intro b
        let env : Nat → Int := fun i => match i with | 0 => x a | _ => x b
        let va := PE.v 0; let vb := PE.v 1
        let lhs := PE.mul (peSub va vb) (peSub va vb)
        let rhs := PE.add (peSub (PE.mul va va) (PE.mul (PE.mul (PE.c 2) va) vb)) (PE.mul vb vb)
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env lhs rhs rfl
      rw [sumFin_congr (fun b _ => hexp b), sumFin_add, sumFin_sub, sumFin_const, sumFin_mul_left]
    rw [sumFin_congr (fun a _ => hinner a), sumFin_add, sumFin_sub, sumFin_const]
    rw [sumFin_mul_left]
    have hmid : sumFin d (fun a => 2 * x a * sumFin d x) = 2 * (sumFin d x * sumFin d x) := by
      rw [sumFin_mul_right, sumFin_mul_left, int_mul_assoc]
    rw [hmid]
    let env : Nat → Int := fun i =>
      match i with
      | 0 => Int.ofNat d
      | 1 => sumFin d (fun a => x a * x a)
      | _ => sumFin d x
    let vd := PE.v 0; let vsq := PE.v 1; let vs := PE.v 2
    let lhs := PE.add (peSub (PE.mul vd vsq) (PE.mul (PE.c 2) (PE.mul vs vs))) (PE.mul vd vsq)
    let rhs := PE.mul (PE.c 2) (peSub (PE.mul vd vsq) (PE.mul vs vs))
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  have hnn : (0 : Int) ≤ 2 * (Int.ofNat d * sumFin d (fun a => x a * x a) - sumFin d x * sumFin d x) := by
    rw [← hident]
    exact sumFin_nonneg (fun a _ => sumFin_nonneg (fun b _ => int_sq_nonneg _))
  have hnn' : Int.NonNeg (2 * (Int.ofNat d * sumFin d (fun a => x a * x a) - sumFin d x * sumFin d x)) :=
    int_nonneg_of_le_zero hnn
  apply int_le_of_nonneg_sub
  cases hdiff : (Int.ofNat d * sumFin d (fun a => x a * x a) - sumFin d x * sumFin d x) with
  | ofNat m => exact Int.NonNeg.mk m
  | negSucc m =>
    rw [hdiff] at hnn'
    change Int.NonNeg (Int.negOfNat (2 * (m + 1))) at hnn'
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h2m] at hnn'
    cases hnn'

-- Theorem 9: End-to-End Zero-Axiom Delsarte Degree-2 LP Cardinality Bound N <= 2d
theorem delsarte_zonal_p2_psd_and_cross_polytope_bound
    (d N : Nat) (R2 : Int) (hR2 : (1 : Int) ≤ R2) (V : Nat → Nat → Int)
    (hSphere : ∀ i, i < N → vecDot d (V i) (V i) = R2)
    (hNeg : ∀ i, i < N → ∀ j, j < N → i ≠ j → vecDot d (V i) (V j) ≤ 0)
    (hLow : ∀ i, i < N → ∀ j, j < N → i ≠ j → -R2 ≤ vecDot d (V i) (V j)) :
    N ≤ 2 * d := by
  -- Degree-1 PSD: sum_{i,j} <V_i, V_j> = sum_a (sum_i V_{i,a})^2 >= 0
  have hP1 : (0 : Int) ≤ sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j))) := by
    have hrew :
        sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j))) =
          sumFin d (fun a => sumFin N (fun i => V i a) * sumFin N (fun j => V j a)) := by
      unfold vecDot
      have h1 : ∀ i, sumFin N (fun j => sumFin d (fun a => V i a * V j a)) =
                     sumFin d (fun a => V i a * sumFin N (fun j => V j a)) := by
        intro i
        rw [sumFin_swap]
        exact sumFin_congr (fun a _ => sumFin_mul_left N (V i a) (fun j => V j a))
      rw [sumFin_congr (fun i _ => h1 i), sumFin_swap]
      exact sumFin_congr (fun a _ => sumFin_mul_right N (fun i => V i a) (sumFin N (fun j => V j a)))
    rw [hrew]
    exact sumFin_nonneg (fun a _ => int_sq_nonneg _)
  -- Degree-2 PSD: d * sum_{i,j} <V_i, V_j>^2 >= (N * R2)^2
  have hP2 :
      (Int.ofNat N * R2) * (Int.ofNat N * R2) ≤
        Int.ofNat d * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j) * vecDot d (V i) (V j))) := by
    let S : Nat → Nat → Int := fun a b => sumFin N (fun i => V i a * V i b)
    have hGram :
        sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j) * vecDot d (V i) (V j))) =
          sumFin d (fun a => sumFin d (fun b => S a b * S a b)) := by
      have hexp : ∀ i j,
          vecDot d (V i) (V j) * vecDot d (V i) (V j) =
            sumFin d (fun a => sumFin d (fun b => (V i a * V i b) * (V j a * V j b))) := by
        intro i j
        unfold vecDot
        rw [← sumFin_mul_right]
        refine sumFin_congr (fun a _ => ?_)
        rw [← sumFin_mul_left]
        refine sumFin_congr (fun b _ => ?_)
        let env : Nat → Int := fun k =>
          match k with | 0 => V i a | 1 => V j a | 2 => V i b | _ => V j b
        exact pe_eq_of_norm env (PE.mul (PE.mul (PE.v 0) (PE.v 1)) (PE.mul (PE.v 2) (PE.v 3)))
                                (PE.mul (PE.mul (PE.v 0) (PE.v 2)) (PE.mul (PE.v 1) (PE.v 3))) rfl
      rw [sumFin_congr (fun i _ => sumFin_congr (fun j _ => hexp i j))]
      have hstep1 : ∀ i,
          sumFin N (fun j => sumFin d (fun a => sumFin d (fun b => (V i a * V i b) * (V j a * V j b)))) =
            sumFin d (fun a => sumFin d (fun b => (V i a * V i b) * S a b)) := by
        intro i
        rw [sumFin_swap]
        refine sumFin_congr (fun a _ => ?_)
        rw [sumFin_swap]
        exact sumFin_congr (fun b _ => sumFin_mul_left N (V i a * V i b) (fun j => V j a * V j b))
      rw [sumFin_congr (fun i _ => hstep1 i), sumFin_swap]
      refine sumFin_congr (fun a _ => ?_)
      rw [sumFin_swap]
      exact sumFin_congr (fun b _ => sumFin_mul_right N (fun i => V i a * V i b) (S a b))
    have hdiag :
        sumFin d (fun a => S a a * S a a) ≤ sumFin d (fun a => sumFin d (fun b => S a b * S a b)) := by
      refine sumFin_le_sumFin (fun a ha => ?_)
      have hsplit :
          S a a * S a a = sumFin d (fun b => delta b a * (S a b * S a b)) :=
        (sumFin_delta_left d a ha (fun b => S a b * S a b)).symm
      rw [hsplit]
      refine sumFin_le_sumFin (fun b _ => ?_)
      unfold delta
      cases natEq b a
      · rw [int_zero_mul]; exact int_sq_nonneg _
      · rw [int_one_mul]; exact int_le_refl _
    have htrace : sumFin d (fun a => S a a) = Int.ofNat N * R2 := by
      show sumFin d (fun a => sumFin N (fun i => V i a * V i a)) = Int.ofNat N * R2
      rw [sumFin_swap]
      rw [sumFin_congr (fun i hi => by
        have hs := hSphere i hi
        unfold vecDot at hs
        exact hs), sumFin_const]
    rw [hGram]
    have hlag := lagrange_int_sq_ineq d (fun a => S a a)
    rw [htrace] at hlag
    exact int_le_trans hlag (int_mul_le_mul_of_nonneg_left (int_nonneg_of_ofNat d) hdiag)
  -- Combine with upper bound on f(t) = d * t^2 + d * R2 * t
  have hR2nn : (0 : Int) ≤ R2 := int_le_trans (int_nonneg_of_ofNat 1) hR2
  have hUpper :
      sumFin N (fun i => sumFin N (fun j =>
        Int.ofNat d * (vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
        Int.ofNat d * R2 * vecDot d (V i) (V j))) ≤
        Int.ofNat N * (2 * Int.ofNat d * (R2 * R2)) := by
    rw [← sumFin_const N (2 * Int.ofNat d * (R2 * R2))]
    refine sumFin_le_sumFin (fun i hi => ?_)
    have hdiagEq :
        2 * Int.ofNat d * (R2 * R2) =
          sumFin N (fun j => delta j i * (2 * Int.ofNat d * (R2 * R2))) :=
      (sumFin_delta_left N i hi (fun _ => 2 * Int.ofNat d * (R2 * R2))).symm
    rw [hdiagEq]
    refine sumFin_le_sumFin (fun j hj => ?_)
    unfold delta
    cases hji : natEq j i
    · rw [int_zero_mul]
      have hne : i ≠ j := fun heq => by
        rw [heq, natEq_refl] at hji
        exact Bool.noConfusion hji
      have hneg := hNeg i hi j hj hne
      have hlow := hLow i hi j hj hne
      have htR : (0 : Int) ≤ vecDot d (V i) (V j) + R2 := by
        have h := int_sub_nonneg_of_le hlow
        rw [int_sub_eq_add_neg, int_neg_neg] at h
        exact h
      have hfac :
          Int.ofNat d * (vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
            Int.ofNat d * R2 * vecDot d (V i) (V j) =
          (Int.ofNat d * (vecDot d (V i) (V j) + R2)) * vecDot d (V i) (V j) := by
        let env : Nat → Int := fun k =>
          match k with | 0 => Int.ofNat d | 1 => R2 | _ => vecDot d (V i) (V j)
        let vd := PE.v 0; let vr := PE.v 1; let vt := PE.v 2
        exact pe_eq_of_norm env
          (PE.add (PE.mul vd (PE.mul vt vt)) (PE.mul (PE.mul vd vr) vt))
          (PE.mul (PE.mul vd (PE.add vt vr)) vt) rfl
      rw [hfac]
      exact int_mul_nonpos_of_nonneg_nonpos (int_mul_nonneg (int_nonneg_of_ofNat d) htR) hneg
    · have heq : j = i := natEq_eq hji
      rw [heq, int_one_mul, hSphere i hi]
      let env : Nat → Int := fun k => match k with | 0 => Int.ofNat d | _ => R2
      let vd := PE.v 0; let vr := PE.v 1
      have hdiagId : Int.ofNat d * (R2 * R2) + Int.ofNat d * R2 * R2 = 2 * Int.ofNat d * (R2 * R2) :=
        pe_eq_of_norm env
          (PE.add (PE.mul vd (PE.mul vr vr)) (PE.mul (PE.mul vd vr) vr))
          (PE.mul (PE.mul (PE.c 2) vd) (PE.mul vr vr)) rfl
      rw [hdiagId]
      exact int_le_refl _
  have hLower :
      (Int.ofNat N * R2) * (Int.ofNat N * R2) ≤
        sumFin N (fun i => sumFin N (fun j =>
          Int.ofNat d * (vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
          Int.ofNat d * R2 * vecDot d (V i) (V j))) := by
    have hsplit :
        sumFin N (fun i => sumFin N (fun j =>
          Int.ofNat d * (vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
          Int.ofNat d * R2 * vecDot d (V i) (V j))) =
        Int.ofNat d * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j) * vecDot d (V i) (V j))) +
        Int.ofNat d * R2 * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j))) := by
      have h1 : ∀ i,
          sumFin N (fun j =>
            Int.ofNat d * (vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
            Int.ofNat d * R2 * vecDot d (V i) (V j)) =
          Int.ofNat d * sumFin N (fun j => vecDot d (V i) (V j) * vecDot d (V i) (V j)) +
          Int.ofNat d * R2 * sumFin N (fun j => vecDot d (V i) (V j)) := by
        intro i
        rw [sumFin_add, sumFin_mul_left, sumFin_mul_left]
      rw [sumFin_congr (fun i _ => h1 i), sumFin_add, sumFin_mul_left, sumFin_mul_left]
    rw [hsplit]
    have hterm2 : (0 : Int) ≤ Int.ofNat d * R2 * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j))) :=
      int_mul_nonneg (int_mul_nonneg (int_nonneg_of_ofNat d) hR2nn) hP1
    have h0 : (Int.ofNat N * R2) * (Int.ofNat N * R2) + 0 ≤
        Int.ofNat d * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j) * vecDot d (V i) (V j))) +
        Int.ofNat d * R2 * sumFin N (fun i => sumFin N (fun j => vecDot d (V i) (V j))) :=
      int_add_le_add hP2 hterm2
    rw [int_add_zero] at h0
    exact h0
  have hComb := int_le_trans hLower hUpper
  cases N with
  | zero => exact Nat.zero_le (2 * d)
  | succ k =>
    have hR2pos : ∃ r : Nat, R2 = Int.ofNat (r + 1) := by
      rcases int_exists_ofNat_of_nonneg hR2 with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have h2 := congrArg (fun t => t + 1) hr
      rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero] at h2
      exact h2
    rcases hR2pos with ⟨r, hr⟩
    rw [hr] at hComb
    have hNatLe : ((k + 1) * (r + 1)) * ((k + 1) * (r + 1)) ≤ (k + 1) * (2 * d * ((r + 1) * (r + 1))) :=
      int_ofNat_le_ofNat_iff hComb
    have hrewL : ((k + 1) * (r + 1)) * ((k + 1) * (r + 1)) = ((k + 1) * ((r + 1) * (r + 1))) * (k + 1) := by
      apply Int.ofNat.inj
      let env : Nat → Int := fun i => match i with | 0 => Int.ofNat (k + 1) | _ => Int.ofNat (r + 1)
      let vk := PE.v 0; let vr := PE.v 1
      exact pe_eq_of_norm env (PE.mul (PE.mul vk vr) (PE.mul vk vr))
                              (PE.mul (PE.mul vk (PE.mul vr vr)) vk) rfl
    have hrewR : (k + 1) * (2 * d * ((r + 1) * (r + 1))) = ((k + 1) * ((r + 1) * (r + 1))) * (2 * d) := by
      apply Int.ofNat.inj
      let env : Nat → Int := fun i =>
        match i with | 0 => Int.ofNat (k + 1) | 1 => Int.ofNat d | _ => Int.ofNat (r + 1)
      let vk := PE.v 0; let vd := PE.v 1; let vr := PE.v 2
      exact pe_eq_of_norm env (PE.mul vk (PE.mul (PE.mul (PE.c 2) vd) (PE.mul vr vr)))
                              (PE.mul (PE.mul vk (PE.mul vr vr)) (PE.mul (PE.c 2) vd)) rfl
    rw [hrewL, hrewR] at hNatLe
    have hfacPos : 0 < (k + 1) * ((r + 1) * (r + 1)) := by
      have h1 : 0 < (r + 1) * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.zero_lt_succ _
      rcases nat_exists_add_of_le h1 with ⟨q, hq⟩
      have hq1 : (r + 1) * (r + 1) = q + 1 := by rw [hq, Nat.add_comm]
      rw [hq1, Nat.mul_add, Nat.mul_one]
      exact Nat.zero_lt_succ _
    exact Nat.le_of_mul_le_mul_left hNatLe hfacPos

-- Polynomial Arithmetic over List Int (LSB-first: [a0, a1, ..., ad])
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyEval : List Int → Int → Int
  | [], _ => 0
  | a :: as, x => a + x * polyEval as x

def polyTrim : List Int → List Int
  | [] => []
  | a :: as =>
    match polyTrim as with
    | [] =>
      match isZ a with
      | true => []
      | false => [a]
    | b :: bs => a :: b :: bs

-- Chebyshev-2 polynomials U_k(t) = (k+1) * P_k^(4)(t) in Z[t]
def chebU : Nat → List Int
  | 0 => [1]
  | 1 => [0, 2]
  | k + 2 => polyAdd (polyMul [0, 2] (chebU (k + 1))) (polyScale (-1) (chebU k))

def e8Geg : Nat → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | 2 => [-1, 0, 8]
  | 3 => [0, -3, 0, 10]
  | 4 => [1, 0, -20, 0, 40]
  | 5 => [0, 5, 0, -40, 0, 56]
  | _ => [-5, 0, 180, 0, -840, 0, 896]

def e8Denom : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | 3 => 7
  | 4 => 21
  | 5 => 21
  | _ => 231

def e8CertWeights : List Int := [462, 3696, 1650, 3432, 1463, 1320, 55]
def s3V120CertWeights : List Int := [217, 430, 583, 694, 724, 700, 602, 478, 339, 214, 116, 50, 21]

def allIntPos : List Int → Bool
  | [] => true
  | w :: ws => decide ((0 : Int) < w) && allIntPos ws

def listAllPos : List Int → Prop
  | [] => True
  | w :: ws => (0 : Int) < w ∧ listAllPos ws

private theorem listAllPos_of_allIntPos : ∀ ws : List Int, allIntPos ws = true → listAllPos ws
  | [], _ => trivial
  | w :: ws, h => by
    unfold allIntPos at h
    cases hw : decide ((0 : Int) < w) with
    | false =>
      rw [hw] at h
      exact Bool.noConfusion h
    | true =>
      rw [hw] at h
      exact ⟨of_decide_eq_true hw, listAllPos_of_allIntPos ws h⟩

def weightedEvalAt1 (basis : Nat → List Int) (weights : List Int) (k : Nat) : Int :=
  match weights with
  | [] => 0
  | w :: ws => w * polyEval (basis k) 1 + weightedEvalAt1 basis ws (k + 1)

def e8GegRecurrenceStepOk (j : Nat) : Bool :=
  let k := j + 1
  let dkMinus1 := e8Denom j
  let dk := e8Denom k
  let dkPlus1 := e8Denom (k + 1)
  let lhs := polyScale (dkMinus1 * dk * Int.ofNat (k + 6)) (e8Geg (k + 1))
  let rhs1 := polyScale (dkPlus1 * dkMinus1 * Int.ofNat (2 * k + 6)) (polyMul [0, 1] (e8Geg k))
  let rhs2 := polyScale (-(dkPlus1 * dk * Int.ofNat k)) (e8Geg j)
  decide (polyTrim lhs = polyTrim (polyAdd rhs1 rhs2))

def e8GegNormAt1Ok (k : Nat) : Bool :=
  decide (polyEval (e8Geg k) 1 = e8Denom k)

def linCombPoly (basis : Nat → List Int) (weights : List Int) (k : Nat) : List Int :=
  match weights with
  | [] => []
  | w :: ws => polyAdd (polyScale w (basis k)) (linCombPoly basis ws (k + 1))

-- Exact factored polynomials in Z[t]
def e8FactoredPoly : List Int :=
  polyScale 6160
    (polyMul [1, 1]
      (polyMul [1, 2] (polyMul [1, 2]
        (polyMul [0, 1] (polyMul [0, 1] [-1, 2])))))

def s3V120FactoredPoly : List Int :=
  polyScale 16
    (polyMul [1, 1]
      (polyMul [-1, 2, 4] (polyMul [-1, 2, 4]
        (polyMul [1, 2] (polyMul [1, 2]
          (polyMul [0, 1] (polyMul [0, 1]
            (polyMul [-1, 2] (polyMul [-1, 2] [-17, 21])))))))))

-- Theorem 10: Pure-Q E8 (N<=240 sharp) & S^3 V120 (s=17/21 > (1+sqrt5)/4, N<=132 < V720) Certificates
theorem delsarte_e8_and_s3_v120_rational_certificates (p q : Int) :
    polyTrim e8FactoredPoly = polyTrim (linCombPoly e8Geg e8CertWeights 0) ∧
    polyEval e8FactoredPoly 1 = Int.ofNat delsarteE8Bound * 462 ∧
    (0 < q → -q ≤ p → 2 * p ≤ q →
      6160 * (p + q) * ((2 * p + q) * (2 * p + q)) * (p * p) * (2 * p - q) ≤ 0) ∧
    polyTrim s3V120FactoredPoly = polyTrim (linCombPoly chebU s3V120CertWeights 0) ∧
    polyEval s3V120FactoredPoly 1 = 28800 ∧
    (28800 < (delsarteS3V120Floor + 1) * 217 ∧ delsarteS3V120Floor < delsarteS3V720Card) ∧
    (5 * (delsarteS3V120SDen * delsarteS3V120SDen) < (4 * delsarteS3V120SNum - delsarteS3V120SDen) * (4 * delsarteS3V120SNum - delsarteS3V120SDen)) ∧
    (0 < q → -q ≤ p → delsarteS3V120SDen * p ≤ delsarteS3V120SNum * q →
      16 * (p + q) * ((4 * p * p + 2 * p * q - q * q) * (4 * p * p + 2 * p * q - q * q)) *
        ((2 * p + q) * (2 * p + q)) * (p * p) * ((2 * p - q) * (2 * p - q)) *
        (delsarteS3V120SDen * p - delsarteS3V120SNum * q) ≤ 0) ∧
    (allIntPos e8CertWeights = true ∧ listAllPos e8CertWeights) ∧
    (allIntPos s3V120CertWeights = true ∧ listAllPos s3V120CertWeights) ∧
    (e8GegRecurrenceStepOk 0 = true ∧ e8GegRecurrenceStepOk 1 = true ∧ e8GegRecurrenceStepOk 2 = true ∧
      e8GegRecurrenceStepOk 3 = true ∧ e8GegRecurrenceStepOk 4 = true) ∧
    (e8GegNormAt1Ok 0 = true ∧ e8GegNormAt1Ok 1 = true ∧ e8GegNormAt1Ok 2 = true ∧
      e8GegNormAt1Ok 3 = true ∧ e8GegNormAt1Ok 4 = true ∧ e8GegNormAt1Ok 5 = true ∧
      e8GegNormAt1Ok 6 = true) ∧
    weightedEvalAt1 e8Geg e8CertWeights 0 = polyEval e8FactoredPoly 1 ∧
    weightedEvalAt1 chebU s3V120CertWeights 0 = polyEval s3V120FactoredPoly 1 ∧
    (∀ N : Nat, Int.ofNat N * 462 ≤ polyEval e8FactoredPoly 1 → N ≤ delsarteE8Bound) ∧
    (∀ N : Nat, Int.ofNat N * 217 ≤ polyEval s3V120FactoredPoly 1 → N ≤ delsarteS3V120Floor) := by
  have he8Poly : polyTrim e8FactoredPoly = polyTrim (linCombPoly e8Geg e8CertWeights 0) := by decide
  have he8Val : polyEval e8FactoredPoly 1 = Int.ofNat delsarteE8Bound * 462 := by decide
  have he8Sign :
      0 < q → -q ≤ p → 2 * p ≤ q →
        6160 * (p + q) * ((2 * p + q) * (2 * p + q)) * (p * p) * (2 * p - q) ≤ 0 := by
    intro _ hlow hhi
    have hpq : (0 : Int) ≤ p + q := by
      have h := int_sub_nonneg_of_le hlow
      rw [int_sub_eq_add_neg, int_neg_neg] at h
      exact h
    have hlast : 2 * p - q ≤ 0 := by
      apply int_le_of_sub_nonneg
      have heq : 0 - (2 * p - q) = q - 2 * p := by
        let env : Nat → Int := fun i => match i with | 0 => p | _ => q
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.c 0) (peSub (PE.mul (PE.c 2) (PE.v 0)) (PE.v 1)))
                                (peSub (PE.v 1) (PE.mul (PE.c 2) (PE.v 0))) rfl
      rw [heq]
      exact int_sub_nonneg_of_le hhi
    have hpos : (0 : Int) ≤ 6160 * (p + q) * ((2 * p + q) * (2 * p + q)) * (p * p) :=
      int_mul_nonneg
        (int_mul_nonneg (int_mul_nonneg (int_nonneg_of_ofNat 6160) hpq) (int_sq_nonneg _))
        (int_sq_nonneg _)
    exact int_mul_nonpos_of_nonneg_nonpos hpos hlast
  have hs3Poly : polyTrim s3V120FactoredPoly = polyTrim (linCombPoly chebU s3V120CertWeights 0) := by decide
  have hs3Val : polyEval s3V120FactoredPoly 1 = 28800 := by decide
  have hs3Sep : 28800 < (delsarteS3V120Floor + 1) * 217 ∧ delsarteS3V120Floor < delsarteS3V720Card := by decide
  have hphi :
      5 * (delsarteS3V120SDen * delsarteS3V120SDen) <
        (4 * delsarteS3V120SNum - delsarteS3V120SDen) * (4 * delsarteS3V120SNum - delsarteS3V120SDen) := by
    decide
  have hs3Sign :
      0 < q → -q ≤ p → delsarteS3V120SDen * p ≤ delsarteS3V120SNum * q →
        16 * (p + q) * ((4 * p * p + 2 * p * q - q * q) * (4 * p * p + 2 * p * q - q * q)) *
          ((2 * p + q) * (2 * p + q)) * (p * p) * ((2 * p - q) * (2 * p - q)) *
          (delsarteS3V120SDen * p - delsarteS3V120SNum * q) ≤ 0 := by
    intro _ hlow hhi
    have hpq : (0 : Int) ≤ p + q := by
      have h := int_sub_nonneg_of_le hlow
      rw [int_sub_eq_add_neg, int_neg_neg] at h
      exact h
    have hlast : delsarteS3V120SDen * p - delsarteS3V120SNum * q ≤ 0 := by
      apply int_le_of_sub_nonneg
      have heq : 0 - (delsarteS3V120SDen * p - delsarteS3V120SNum * q) =
                 delsarteS3V120SNum * q - delsarteS3V120SDen * p := by
        let env : Nat → Int := fun i => match i with | 0 => delsarteS3V120SDen * p | _ => delsarteS3V120SNum * q
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.c 0) (peSub (PE.v 0) (PE.v 1))) (peSub (PE.v 1) (PE.v 0)) rfl
      rw [heq]
      exact int_sub_nonneg_of_le hhi
    have hpos :
        (0 : Int) ≤ 16 * (p + q) *
          ((4 * p * p + 2 * p * q - q * q) * (4 * p * p + 2 * p * q - q * q)) *
          ((2 * p + q) * (2 * p + q)) * (p * p) * ((2 * p - q) * (2 * p - q)) :=
      int_mul_nonneg
        (int_mul_nonneg
          (int_mul_nonneg
            (int_mul_nonneg
              (int_mul_nonneg (int_nonneg_of_ofNat 16) hpq)
              (int_sq_nonneg _))
            (int_sq_nonneg _))
          (int_sq_nonneg _))
        (int_sq_nonneg _)
    exact int_mul_nonpos_of_nonneg_nonpos hpos hlast
  have he8PosB : allIntPos e8CertWeights = true := by decide
  have he8PosP : listAllPos e8CertWeights := listAllPos_of_allIntPos e8CertWeights he8PosB
  have hs3PosB : allIntPos s3V120CertWeights = true := by decide
  have hs3PosP : listAllPos s3V120CertWeights := listAllPos_of_allIntPos s3V120CertWeights hs3PosB
  have hrec :
      e8GegRecurrenceStepOk 0 = true ∧ e8GegRecurrenceStepOk 1 = true ∧ e8GegRecurrenceStepOk 2 = true ∧
      e8GegRecurrenceStepOk 3 = true ∧ e8GegRecurrenceStepOk 4 = true := by
    decide
  have hnorm1 :
      e8GegNormAt1Ok 0 = true ∧ e8GegNormAt1Ok 1 = true ∧ e8GegNormAt1Ok 2 = true ∧
      e8GegNormAt1Ok 3 = true ∧ e8GegNormAt1Ok 4 = true ∧ e8GegNormAt1Ok 5 = true ∧
      e8GegNormAt1Ok 6 = true := by
    decide
  have he8Sum1 : weightedEvalAt1 e8Geg e8CertWeights 0 = polyEval e8FactoredPoly 1 := by decide
  have hs3Sum1 : weightedEvalAt1 chebU s3V120CertWeights 0 = polyEval s3V120FactoredPoly 1 := by decide
  have he8Dual : ∀ N : Nat, Int.ofNat N * 462 ≤ polyEval e8FactoredPoly 1 → N ≤ delsarteE8Bound := by
    intro N hN
    have hval : polyEval e8FactoredPoly 1 = Int.ofNat (462 * delsarteE8Bound) := rfl
    rw [hval] at hN
    have hnat : N * 462 ≤ 462 * delsarteE8Bound :=
      int_ofNat_le_ofNat_iff hN
    rw [Nat.mul_comm N 462] at hnat
    exact Nat.le_of_mul_le_mul_left hnat (Nat.zero_lt_succ 461)
  have hs3Dual : ∀ N : Nat, Int.ofNat N * 217 ≤ polyEval s3V120FactoredPoly 1 → N ≤ delsarteS3V120Floor := by
    intro N hN
    have hval : polyEval s3V120FactoredPoly 1 = Int.ofNat 28800 := rfl
    rw [hval] at hN
    have hnat : N * 217 ≤ 28800 := int_ofNat_le_ofNat_iff hN
    have hup : 28800 < 217 * (delsarteS3V120Floor + 1) := by decide
    have hlt : N * 217 < (delsarteS3V120Floor + 1) * 217 := by
      rw [Nat.mul_comm (delsarteS3V120Floor + 1) 217]
      exact Nat.lt_of_le_of_lt hnat hup
    cases Nat.lt_or_ge delsarteS3V120Floor N with
    | inl hgt =>
      have hge : (delsarteS3V120Floor + 1) * 217 ≤ N * 217 :=
        Nat.mul_le_mul_right 217 hgt
      exact absurd hge (Nat.not_le_of_gt hlt)
    | inr hle => exact hle
  exact ⟨he8Poly, he8Val, he8Sign, hs3Poly, hs3Val, hs3Sep, hphi, hs3Sign,
         ⟨he8PosB, he8PosP⟩, ⟨hs3PosB, hs3PosP⟩, hrec, hnorm1, he8Sum1, hs3Sum1, he8Dual, hs3Dual⟩

-- 2.7 Gauss-Sum / Legendre Symbol Orthogonality & Paley-Conference Orthogonality (p = 7, 11)
def leg7 (x : Nat) : Int :=
  match x % 7 with
  | 0 => 0
  | 1 | 2 | 4 => 1
  | _ => -1

def leg11 (x : Nat) : Int :=
  match x % 11 with
  | 0 => 0
  | 1 | 3 | 4 | 5 | 9 => 1
  | _ => -1

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 =>
    match p k with
    | true => allNat k p
    | false => false

private theorem allNat_true_iff (n : Nat) (p : Nat → Bool) (h : allNat n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    have hstep : (match p k with | true => allNat k p | false => false) = true := h
    cases hpk : p k with
    | false =>
      rw [hpk] at hstep
      exact Bool.noConfusion hstep
    | true =>
      rw [hpk] at hstep
      intro i hi
      rcases nat_lt_succ_or hi with heq | hlt
      · rw [heq]; exact hpk
      · exact ih hstep i hlt

-- Theorem 11
theorem gauss_sum_legendre_orthogonality_p7_and_p11 :
    sumFin 7 leg7 = 0 ∧
    sumFin 11 leg11 = 0 ∧
    (∀ a, a < 7 → ∀ b, b < 7 → leg7 ((a * b) % 7) = leg7 a * leg7 b) ∧
    (∀ a, a < 7 → leg7 ((7 - a) % 7) = -(leg7 a)) ∧
    (∀ h, h < 7 → sumFin 7 (fun x => leg7 x * leg7 ((x + h) % 7)) = if h == 0 then paleyP7 - 1 else -1) ∧
    (∀ a, a < 11 → ∀ b, b < 11 → leg11 ((a * b) % 11) = leg11 a * leg11 b) ∧
    (∀ a, a < 11 → leg11 ((11 - a) % 11) = -(leg11 a)) ∧
    (∀ h, h < 11 → sumFin 11 (fun x => leg11 x * leg11 ((x + h) % 11)) = if h == 0 then paleyP11 - 1 else -1) := by
  have hb7 : sumFin 7 leg7 = 0 := by decide
  have hb11 : sumFin 11 leg11 = 0 := by decide
  have hm7 : ∀ a, a < 7 → ∀ b, b < 7 → leg7 ((a * b) % 7) = leg7 a * leg7 b := by
    have hcheck : allNat 7 (fun a => allNat 7 (fun b => decide (leg7 ((a * b) % 7) = leg7 a * leg7 b))) = true := by decide
    intro a ha b hb
    exact of_decide_eq_true (allNat_true_iff 7 _ (allNat_true_iff 7 _ hcheck a ha) b hb)
  have hs7 : ∀ a, a < 7 → leg7 ((7 - a) % 7) = -(leg7 a) := by
    have hcheck : allNat 7 (fun a => decide (leg7 ((7 - a) % 7) = -(leg7 a))) = true := by decide
    intro a ha
    exact of_decide_eq_true (allNat_true_iff 7 _ hcheck a ha)
  have hj7 : ∀ h, h < 7 → sumFin 7 (fun x => leg7 x * leg7 ((x + h) % 7)) = if h == 0 then paleyP7 - 1 else -1 := by
    have hcheck : allNat 7 (fun h => decide (sumFin 7 (fun x => leg7 x * leg7 ((x + h) % 7)) = if h == 0 then paleyP7 - 1 else -1)) = true := by decide
    intro h hh
    exact of_decide_eq_true (allNat_true_iff 7 _ hcheck h hh)
  have hm11 : ∀ a, a < 11 → ∀ b, b < 11 → leg11 ((a * b) % 11) = leg11 a * leg11 b := by
    have hcheck : allNat 11 (fun a => allNat 11 (fun b => decide (leg11 ((a * b) % 11) = leg11 a * leg11 b))) = true := by decide
    intro a ha b hb
    exact of_decide_eq_true (allNat_true_iff 11 _ (allNat_true_iff 11 _ hcheck a ha) b hb)
  have hs11 : ∀ a, a < 11 → leg11 ((11 - a) % 11) = -(leg11 a) := by
    have hcheck : allNat 11 (fun a => decide (leg11 ((11 - a) % 11) = -(leg11 a))) = true := by decide
    intro a ha
    exact of_decide_eq_true (allNat_true_iff 11 _ hcheck a ha)
  have hj11 : ∀ h, h < 11 → sumFin 11 (fun x => leg11 x * leg11 ((x + h) % 11)) = if h == 0 then paleyP11 - 1 else -1 := by
    have hcheck : allNat 11 (fun h => decide (sumFin 11 (fun x => leg11 x * leg11 ((x + h) % 11)) = if h == 0 then paleyP11 - 1 else -1)) = true := by decide
    intro h hh
    exact of_decide_eq_true (allNat_true_iff 11 _ hcheck h hh)
  exact ⟨hb7, hb11, hm7, hs7, hj7, hm11, hs11, hj11⟩

def paleyConf (p : Nat) (leg : Nat → Int) (i j : Nat) : Int :=
  if i == 0 then (if j == 0 then 0 else 1)
  else if j == 0 then -1
  else leg ((i + p - j) % p)

def paleyHad (p : Nat) (leg : Nat → Int) (i j : Nat) : Int :=
  delta i j + paleyConf p leg i j

def matMulEntry (k : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumFin k (fun t => A i t * B t j)

def matT (A : Nat → Nat → Int) (i j : Nat) : Int := A j i

def kronMat (A B : Nat → Nat → Int) (u v : Nat × Nat) : Int :=
  A u.1 v.1 * B u.2 v.2

def kronGramEntry (m n : Nat) (A B : Nat → Nat → Int) (u v : Nat × Nat) : Int :=
  sumFin m (fun a => sumFin n (fun b => kronMat A B (a, b) u * kronMat A B (a, b) v))

-- Theorem 12: Paley Conference Orthogonality (p=7, p=11) & Universal Kronecker Orthogonality
theorem paley_conference_orthogonality_p7_p11_and_kronecker
    (m n : Nat) (c d : Int) (A B : Nat → Nat → Int)
    (hA : ∀ i, i < m → ∀ j, j < m → matMulEntry m (matT A) A i j = c * delta i j)
    (hB : ∀ p, p < n → ∀ q, q < n → matMulEntry n (matT B) B p q = d * delta p q) :
    (∀ i, i < 8 → ∀ j, j < 8 → matMulEntry 8 (matT (paleyConf 7 leg7)) (paleyConf 7 leg7) i j = paleyP7 * delta i j) ∧
    (∀ i, i < 8 → ∀ j, j < 8 → matMulEntry 8 (matT (paleyHad 7 leg7)) (paleyHad 7 leg7) i j = 8 * delta i j) ∧
    (∀ i, i < 12 → ∀ j, j < 12 → matMulEntry 12 (matT (paleyConf 11 leg11)) (paleyConf 11 leg11) i j = paleyP11 * delta i j) ∧
    (∀ i, i < 12 → ∀ j, j < 12 → matMulEntry 12 (matT (paleyHad 11 leg11)) (paleyHad 11 leg11) i j = 12 * delta i j) ∧
    (∀ u1, u1 < m → ∀ u2, u2 < n → ∀ v1, v1 < m → ∀ v2, v2 < n →
      kronGramEntry m n A B (u1, u2) (v1, v2) = (c * d) * (delta u1 v1 * delta u2 v2)) := by
  have hc7 : ∀ i, i < 8 → ∀ j, j < 8 → matMulEntry 8 (matT (paleyConf 7 leg7)) (paleyConf 7 leg7) i j = paleyP7 * delta i j := by
    have hchk : allNat 8 (fun i => allNat 8 (fun j => decide (matMulEntry 8 (matT (paleyConf 7 leg7)) (paleyConf 7 leg7) i j = paleyP7 * delta i j))) = true := by decide
    intro i hi j hj
    exact of_decide_eq_true (allNat_true_iff 8 _ (allNat_true_iff 8 _ hchk i hi) j hj)
  have hh8 : ∀ i, i < 8 → ∀ j, j < 8 → matMulEntry 8 (matT (paleyHad 7 leg7)) (paleyHad 7 leg7) i j = 8 * delta i j := by
    have hchk : allNat 8 (fun i => allNat 8 (fun j => decide (matMulEntry 8 (matT (paleyHad 7 leg7)) (paleyHad 7 leg7) i j = 8 * delta i j))) = true := by decide
    intro i hi j hj
    exact of_decide_eq_true (allNat_true_iff 8 _ (allNat_true_iff 8 _ hchk i hi) j hj)
  have hc11 : ∀ i, i < 12 → ∀ j, j < 12 → matMulEntry 12 (matT (paleyConf 11 leg11)) (paleyConf 11 leg11) i j = paleyP11 * delta i j := by
    have hchk : allNat 12 (fun i => allNat 12 (fun j => decide (matMulEntry 12 (matT (paleyConf 11 leg11)) (paleyConf 11 leg11) i j = paleyP11 * delta i j))) = true := by decide
    intro i hi j hj
    exact of_decide_eq_true (allNat_true_iff 12 _ (allNat_true_iff 12 _ hchk i hi) j hj)
  have hh12 : ∀ i, i < 12 → ∀ j, j < 12 → matMulEntry 12 (matT (paleyHad 11 leg11)) (paleyHad 11 leg11) i j = 12 * delta i j := by
    have hchk : allNat 12 (fun i => allNat 12 (fun j => decide (matMulEntry 12 (matT (paleyHad 11 leg11)) (paleyHad 11 leg11) i j = 12 * delta i j))) = true := by decide
    intro i hi j hj
    exact of_decide_eq_true (allNat_true_iff 12 _ (allNat_true_iff 12 _ hchk i hi) j hj)
  have hkron : ∀ u1, u1 < m → ∀ u2, u2 < n → ∀ v1, v1 < m → ∀ v2, v2 < n →
      kronGramEntry m n A B (u1, u2) (v1, v2) = (c * d) * (delta u1 v1 * delta u2 v2) := by
    intro u1 hu1 u2 hu2 v1 hv1 v2 hv2
    unfold kronGramEntry kronMat
    have hinner : ∀ a,
        sumFin n (fun b => (A a u1 * B b u2) * (A a v1 * B b v2)) =
          (A a u1 * A a v1) * sumFin n (fun b => B b u2 * B b v2) := by
      intro a
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun b _ => by
        let env : Nat → Int := fun k =>
          match k with | 0 => A a u1 | 1 => B b u2 | 2 => A a v1 | _ => B b v2
        exact pe_eq_of_norm env
          (PE.mul (PE.mul (PE.v 0) (PE.v 1)) (PE.mul (PE.v 2) (PE.v 3)))
          (PE.mul (PE.mul (PE.v 0) (PE.v 2)) (PE.mul (PE.v 1) (PE.v 3))) rfl)
    rw [sumFin_congr (fun a _ => hinner a), sumFin_mul_right]
    have hB' : sumFin n (fun b => B b u2 * B b v2) = d * delta u2 v2 := hB u2 hu2 v2 hv2
    have hA' : sumFin m (fun a => A a u1 * A a v1) = c * delta u1 v1 := hA u1 hu1 v1 hv1
    rw [hA', hB']
    let env : Nat → Int := fun k =>
      match k with | 0 => c | 1 => delta u1 v1 | 2 => d | _ => delta u2 v2
    exact pe_eq_of_norm env
      (PE.mul (PE.mul (PE.v 0) (PE.v 1)) (PE.mul (PE.v 2) (PE.v 3)))
      (PE.mul (PE.mul (PE.v 0) (PE.v 2)) (PE.mul (PE.v 1) (PE.v 3))) rfl
  exact ⟨hc7, hh8, hc11, hh12, hkron⟩

-- ===========================================================================
-- Section 3: Family 2 — evolving-machines-lab/echelon-lean Pure-Init (9 Theorems)
-- ===========================================================================

-- 3.1 Pure-Init HeadTail Oracle Identities (Universal for all s, r, l : Nat)
def htTail (s r : Nat) (U X : Nat → Nat → Int) (i j : Nat) : Int :=
  X i j - matMulEntry r U (matMulEntry s (matT U) X) i j

def htDirScaled (s r : Nat) (U P : Nat → Nat → Int) (tau : Int) (X : Nat → Nat → Int) (i j : Nat) : Int :=
  tau * matMulEntry r U P i j + htTail s r U X i j

def frobPair (s l : Nat) (A B : Nat → Nat → Int) : Int :=
  sumFin s (fun i => sumFin l (fun j => A i j * B i j))

private theorem matMulEntry_assoc (s r : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matMulEntry s A (matMulEntry r B C) i j = matMulEntry r (matMulEntry s A B) C i j := by
  unfold matMulEntry
  have h1 : ∀ t, A i t * sumFin r (fun k => B t k * C k j) = sumFin r (fun k => (A i t * B t k) * C k j) := by
    intro t
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun k _ => (int_mul_assoc (A i t) (B t k) (C k j)).symm)
  rw [sumFin_congr (fun t _ => h1 t), sumFin_swap]
  exact sumFin_congr (fun k _ => sumFin_mul_right s (fun t => A i t * B t k) (C k j))

private theorem matMulEntry_T_swap (k : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    matMulEntry k (matT A) B i j = matMulEntry k (matT B) A j i := by
  unfold matMulEntry matT
  exact sumFin_congr (fun t _ => int_mul_comm (A t i) (B t j))

-- Theorem 13: Universal Pure-Init FastMuon.HeadTail.tail_perp & tail_perp'
theorem echelon_headtail_tail_perp_universal
    (s r l : Nat) (U X : Nat → Nat → Int)
    (hU : ∀ a, a < r → ∀ b, b < r → matMulEntry s (matT U) U a b = delta a b) :
    (∀ a, a < r → ∀ j, j < l → matMulEntry s (matT U) (htTail s r U X) a j = 0) ∧
    (∀ j, j < l → ∀ a, a < r → matMulEntry s (matT (htTail s r U X)) U j a = 0) := by
  have hperp : ∀ a, a < r → ∀ j, j < l → matMulEntry s (matT U) (htTail s r U X) a j = 0 := by
    intro a ha j _
    unfold matMulEntry htTail
    have hexp : ∀ t, matT U a t * (X t j - matMulEntry r U (matMulEntry s (matT U) X) t j) =
        matT U a t * X t j - matT U a t * matMulEntry r U (matMulEntry s (matT U) X) t j :=
      fun t => int_mul_sub _ _ _
    rw [sumFin_congr (fun t _ => hexp t), sumFin_sub]
    have hassoc :
        sumFin s (fun t => matT U a t * matMulEntry r U (matMulEntry s (matT U) X) t j) =
          matMulEntry r (matMulEntry s (matT U) U) (matMulEntry s (matT U) X) a j :=
      matMulEntry_assoc s r (matT U) U (matMulEntry s (matT U) X) a j
    rw [hassoc]
    change sumFin s (fun t => matT U a t * X t j) -
           sumFin r (fun b => matMulEntry s (matT U) U a b * sumFin s (fun t => matT U b t * X t j)) = 0
    rw [sumFin_congr (fun b hb => congrArg (· * sumFin s (fun t => matT U b t * X t j)) (hU a ha b hb))]
    rw [sumFin_congr (fun b _ => congrArg (· * sumFin s (fun t => matT U b t * X t j)) (delta_symm a b))]
    rw [sumFin_delta_left r a ha (fun b => sumFin s (fun t => matT U b t * X t j))]
    exact int_sub_self _
  have hperp' : ∀ j, j < l → ∀ a, a < r → matMulEntry s (matT (htTail s r U X)) U j a = 0 := by
    intro j hj a ha
    rw [matMulEntry_T_swap]
    exact hperp a ha j hj
  exact ⟨hperp, hperp'⟩

-- Theorem 14: Universal Pure-Init FastMuon.HeadTail.gram_split (zero cross terms)
theorem echelon_headtail_gram_split_universal
    (s r l : Nat) (U P X : Nat → Nat → Int) (tau : Int)
    (hU : ∀ a, a < r → ∀ b, b < r → matMulEntry s (matT U) U a b = delta a b) :
    ∀ i, i < l → ∀ j, j < l →
      matMulEntry s (matT (htDirScaled s r U P tau X)) (htDirScaled s r U P tau X) i j =
        (tau * tau) * matMulEntry r (matT P) P i j +
        matMulEntry s (matT (htTail s r U X)) (htTail s r U X) i j := by
  rcases echelon_headtail_tail_perp_universal s r l U X hU with ⟨hperp, hperp'⟩
  intro i hi j hj
  let H : Nat → Nat → Int := matMulEntry r U P
  let T : Nat → Nat → Int := htTail s r U X
  show sumFin s (fun t => (tau * H t i + T t i) * (tau * H t j + T t j)) =
       (tau * tau) * matMulEntry r (matT P) P i j + matMulEntry s (matT T) T i j
  have hexp : ∀ t,
      (tau * H t i + T t i) * (tau * H t j + T t j) =
        ((tau * tau) * (H t i * H t j) + tau * (H t i * T t j)) +
        (tau * (T t i * H t j) + T t i * T t j) := by
    intro t
    let env : Nat → Int := fun k =>
      match k with | 0 => tau | 1 => H t i | 2 => T t i | 3 => H t j | _ => T t j
    let vt := PE.v 0; let vhi := PE.v 1; let vti := PE.v 2; let vhj := PE.v 3; let vtj := PE.v 4
    exact pe_eq_of_norm env
      (PE.mul (PE.add (PE.mul vt vhi) vti) (PE.add (PE.mul vt vhj) vtj))
      (PE.add (PE.add (PE.mul (PE.mul vt vt) (PE.mul vhi vhj)) (PE.mul vt (PE.mul vhi vtj)))
              (PE.add (PE.mul vt (PE.mul vti vhj)) (PE.mul vti vtj))) rfl
  rw [sumFin_congr (fun t _ => hexp t), sumFin_add, sumFin_add, sumFin_add,
      sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  -- Cross term 1: H^T T = P^T (U^T T) = 0
  have hcross1 : sumFin s (fun t => H t i * T t j) = 0 := by
    have ha : sumFin s (fun t => H t i * T t j) = matMulEntry s (matT (matMulEntry r U P)) T i j := rfl
    rw [ha]
    have h1 : matMulEntry s (matT (matMulEntry r U P)) T i j =
              matMulEntry r (matT P) (matMulEntry s (matT U) T) i j := by
      unfold matMulEntry matT
      have hs1 : ∀ t, sumFin r (fun a => U t a * P a i) * T t j =
                      sumFin r (fun a => P a i * (U t a * T t j)) := by
        intro t
        rw [← sumFin_mul_right]
        exact sumFin_congr (fun a _ => by
          rw [int_mul_comm (U t a) (P a i), int_mul_assoc])
      rw [sumFin_congr (fun t _ => hs1 t), sumFin_swap]
      exact sumFin_congr (fun a _ => sumFin_mul_left s (P a i) (fun t => U t a * T t j))
    rw [h1]
    unfold matMulEntry
    rw [sumFin_congr (fun a ha => by
      have hp : sumFin s (fun t => matT U a t * T t j) = 0 := hperp a ha j hj
      rw [hp, int_mul_zero])]
    exact sumFin_zero r
  -- Cross term 2: T^T H = (T^T U) P = 0
  have hcross2 : sumFin s (fun t => T t i * H t j) = 0 := by
    have ha : sumFin s (fun t => T t i * H t j) = matMulEntry s (matT T) (matMulEntry r U P) i j := rfl
    rw [ha, matMulEntry_assoc s r (matT T) U P i j]
    unfold matMulEntry
    rw [sumFin_congr (fun a ha => by
      have hp : sumFin s (fun t => matT T i t * U t a) = 0 := hperp' i hi a ha
      rw [hp, int_zero_mul])]
    exact sumFin_zero r
  -- Head term: H^T H = P^T (U^T U) P = P^T P
  have hhead : sumFin s (fun t => H t i * H t j) = matMulEntry r (matT P) P i j := by
    have h1 : sumFin s (fun t => H t i * H t j) =
              matMulEntry r (matT P) (matMulEntry s (matT U) (matMulEntry r U P)) i j := by
      unfold H matMulEntry matT
      have hs1 : ∀ t, sumFin r (fun a => U t a * P a i) * sumFin r (fun b => U t b * P b j) =
                      sumFin r (fun a => P a i * (U t a * sumFin r (fun b => U t b * P b j))) := by
        intro t
        rw [← sumFin_mul_right]
        exact sumFin_congr (fun a _ => by rw [int_mul_comm (U t a) (P a i), int_mul_assoc])
      rw [sumFin_congr (fun t _ => hs1 t), sumFin_swap]
      exact sumFin_congr (fun a _ => sumFin_mul_left s (P a i) (fun t => U t a * sumFin r (fun b => U t b * P b j)))
    rw [h1]
    have h2 : ∀ a, a < r → matMulEntry s (matT U) (matMulEntry r U P) a j = P a j := by
      intro a ha
      rw [matMulEntry_assoc s r (matT U) U P a j]
      change sumFin r (fun b => matMulEntry s (matT U) U a b * P b j) = P a j
      rw [sumFin_congr (fun b hb => congrArg (· * P b j) (hU a ha b hb))]
      rw [sumFin_congr (fun b _ => congrArg (· * P b j) (delta_symm a b))]
      exact sumFin_delta_left r a ha (fun b => P b j)
    unfold matMulEntry
    exact sumFin_congr (fun a ha => congrArg (matT P i a * ·) (h2 a ha))
  rw [hhead, hcross1, hcross2, int_mul_zero, int_add_zero, int_zero_add]
  rfl

-- Theorem 15: Universal Pure-Init frob_tail, frob_self_nonneg & align
theorem echelon_headtail_frob_tail_and_align_universal
    (s r l : Nat) (U P X : Nat → Nat → Int) (tau : Int)
    (hU : ∀ a, a < r → ∀ b, b < r → matMulEntry s (matT U) U a b = delta a b) :
    frobPair s l X (htTail s r U X) = frobPair s l (htTail s r U X) (htTail s r U X) ∧
    (0 : Int) ≤ frobPair s l (htTail s r U X) (htTail s r U X) ∧
    frobPair s l X (htDirScaled s r U P tau X) =
      tau * frobPair r l (matMulEntry s (matT U) X) P +
      frobPair s l (htTail s r U X) (htTail s r U X) := by
  rcases echelon_headtail_tail_perp_universal s r l U X hU with ⟨hperp, _⟩
  let T : Nat → Nat → Int := htTail s r U X
  let Ux : Nat → Nat → Int := matMulEntry s (matT U) X
  have hfrobTail : frobPair s l X T = frobPair s l T T := by
    unfold frobPair
    rw [sumFin_swap s l, sumFin_swap s l]
    refine sumFin_congr (fun j hj => ?_)
    have hsplit : ∀ i, T i j * T i j = X i j * T i j - matMulEntry r U Ux i j * T i j := by
      intro i
      unfold T htTail
      exact int_sub_mul _ _ _
    rw [sumFin_congr (fun i _ => hsplit i), sumFin_sub]
    have hzero : sumFin s (fun i => matMulEntry r U Ux i j * T i j) = 0 := by
      have h1 : ∀ i, matMulEntry r U Ux i j * T i j = sumFin r (fun a => Ux a j * (U i a * T i j)) := by
        intro i
        unfold matMulEntry
        rw [← sumFin_mul_right]
        exact sumFin_congr (fun a _ => by rw [int_mul_comm (U i a) (Ux a j), int_mul_assoc])
      rw [sumFin_congr (fun i _ => h1 i), sumFin_swap]
      rw [sumFin_congr (fun a ha => by
        have hmul : sumFin s (fun i => Ux a j * (U i a * T i j)) = Ux a j * sumFin s (fun i => U i a * T i j) :=
          sumFin_mul_left s (Ux a j) (fun i => U i a * T i j)
        have hp : sumFin s (fun i => U i a * T i j) = 0 := hperp a ha j hj
        rw [hmul, hp, int_mul_zero])]
      exact sumFin_zero r
    rw [hzero, int_sub_zero]
  have hfrobNN : (0 : Int) ≤ frobPair s l T T :=
    sumFin_nonneg (fun i _ => sumFin_nonneg (fun j _ => int_sq_nonneg _))
  have halign :
      frobPair s l X (htDirScaled s r U P tau X) =
        tau * frobPair r l Ux P + frobPair s l T T := by
    unfold frobPair htDirScaled
    have hlin : ∀ i,
        sumFin l (fun j => X i j * (tau * matMulEntry r U P i j + T i j)) =
          tau * sumFin l (fun j => X i j * matMulEntry r U P i j) + sumFin l (fun j => X i j * T i j) := by
      intro i
      have hexp : ∀ j, X i j * (tau * matMulEntry r U P i j + T i j) =
                       tau * (X i j * matMulEntry r U P i j) + X i j * T i j := by
        intro j
        rw [int_mul_add, int_mul_left_comm]
      rw [sumFin_congr (fun j _ => hexp j), sumFin_add, sumFin_mul_left]
    rw [sumFin_congr (fun i _ => hlin i), sumFin_add, sumFin_mul_left]
    have hheadEq :
        sumFin s (fun i => sumFin l (fun j => X i j * matMulEntry r U P i j)) =
          sumFin r (fun a => sumFin l (fun j => Ux a j * P a j)) := by
      have h1 : ∀ i,
          sumFin l (fun j => X i j * matMulEntry r U P i j) =
            sumFin r (fun a => sumFin l (fun j => (U i a * X i j) * P a j)) := by
        intro i
        have h2 : ∀ j, X i j * matMulEntry r U P i j = sumFin r (fun a => (U i a * X i j) * P a j) := by
          intro j
          unfold matMulEntry
          rw [← sumFin_mul_left]
          exact sumFin_congr (fun a _ => by rw [← int_mul_assoc, int_mul_comm (X i j) (U i a)])
        rw [sumFin_congr (fun j _ => h2 j), sumFin_swap]
      rw [sumFin_congr (fun i _ => h1 i), sumFin_swap]
      refine sumFin_congr (fun a _ => ?_)
      rw [sumFin_swap]
      refine sumFin_congr (fun j _ => ?_)
      rw [sumFin_mul_right]
      rfl
    rw [hheadEq]
    exact congrArg (tau * sumFin r (fun a => sumFin l (fun j => Ux a j * P a j)) + ·) hfrobTail
  exact ⟨hfrobTail, hfrobNN, halign⟩

-- 3.2 Pure-Init Port of FastMuon.Cost (O(slr) vs NS-5 O(s^2 l))
def nsCost (s l k : Nat) : Nat := k * (4 * s * s * l + 2 * s * s * s)
def htCost (s l r : Nat) : Nat := 6 * s * l * r + 6 * (s + l) * r * r + 20 * r * r * r + 10 * s * l

-- Theorem 16
theorem echelon_cost_ht_le_and_ns5_speedup_universal
    (K s l r : Nat) (hr : 1 ≤ r) (hrs : r ≤ s) (hsl : s ≤ l) :
    htCost s l r ≤ costHtConst * s * l * r ∧
    costNs5Const * s * s * l ≤ nsCost s l 5 ∧
    5 * s * htCost s l r ≤ 12 * r * nsCost s l 5 ∧
    (3 * K * r ≤ s → K * htCost s l r ≤ nsCost s l 5) ∧
    1000 * htCost 4096 4096 16 ≤ nsCost 4096 4096 5 ∧
    400 * htCost 4096 16384 32 ≤ nsCost 4096 16384 5 := by
  have hrl : r ≤ l := nat_le_trans hrs hsl
  have hterm2 : (s + l) * r * r ≤ 2 * s * l * r := by
    have hsl2 : s + l ≤ 2 * l := by
      have h2l : 2 * l = l + l := by
        change (1 + 1) * l = l + l
        rw [nat_add_mul, Nat.one_mul]
      rw [h2l]
      exact Nat.add_le_add hsl (Nat.le_refl l)
    have h1 : (s + l) * r ≤ (2 * l) * s := Nat.mul_le_mul hsl2 hrs
    have h2 : ((s + l) * r) * r ≤ ((2 * l) * s) * r := Nat.mul_le_mul h1 (Nat.le_refl r)
    have hrew : ((2 * l) * s) * r = 2 * s * l * r := by
      rw [nat_mul_right_comm 2 l s]
    rw [hrew] at h2
    exact h2
  have hterm3 : r * r * r ≤ s * l * r := by
    have hrr : r * r ≤ s * l := Nat.mul_le_mul hrs hrl
    exact Nat.mul_le_mul hrr (Nat.le_refl r)
  have hterm4 : s * l ≤ s * l * r := by
    have h := Nat.mul_le_mul (Nat.le_refl (s * l)) hr
    rw [Nat.mul_one] at h
    exact h
  have hht : htCost s l r ≤ costHtConst * s * l * r := by
    unfold htCost costHtConst
    have ha : 6 * (s + l) * r * r ≤ 12 * s * l * r := by
      have h1 : 6 * ((s + l) * r * r) ≤ 6 * (2 * s * l * r) := Nat.mul_le_mul (Nat.le_refl 6) hterm2
      have hl : 6 * ((s + l) * r * r) = 6 * (s + l) * r * r := by
        rw [← nat_mul_assoc, ← nat_mul_assoc]
      have hrr : 6 * (2 * s * l * r) = 12 * s * l * r := by
        rw [← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc]
      rw [hl, hrr] at h1
      exact h1
    have hb : 20 * r * r * r ≤ 20 * s * l * r := by
      have h1 : 20 * (r * r * r) ≤ 20 * (s * l * r) := Nat.mul_le_mul (Nat.le_refl 20) hterm3
      have hl : 20 * (r * r * r) = 20 * r * r * r := by rw [← nat_mul_assoc, ← nat_mul_assoc]
      have hrr : 20 * (s * l * r) = 20 * s * l * r := by rw [← nat_mul_assoc, ← nat_mul_assoc]
      rw [hl, hrr] at h1
      exact h1
    have hc : 10 * s * l ≤ 10 * s * l * r := by
      have h1 : 10 * (s * l) ≤ 10 * (s * l * r) := Nat.mul_le_mul (Nat.le_refl 10) hterm4
      have hl : 10 * (s * l) = 10 * s * l := by rw [← nat_mul_assoc]
      have hrr : 10 * (s * l * r) = 10 * s * l * r := by rw [← nat_mul_assoc, ← nat_mul_assoc]
      rw [hl, hrr] at h1
      exact h1
    have hsum1 : 6 * s * l * r + 6 * (s + l) * r * r ≤ 6 * s * l * r + 12 * s * l * r :=
      Nat.add_le_add (Nat.le_refl _) ha
    have hsum2 := Nat.add_le_add hsum1 hb
    have hsum3 := Nat.add_le_add hsum2 hc
    have h48 :
        6 * s * l * r + 12 * s * l * r + 20 * s * l * r + 10 * s * l * r = 48 * s * l * r := by
      apply Int.ofNat.inj
      let env : Nat → Int := fun k => match k with | 0 => Int.ofNat s | 1 => Int.ofNat l | _ => Int.ofNat r
      let vs := PE.v 0; let vl := PE.v 1; let vr := PE.v 2
      let slr := fun c => PE.mul (PE.mul (PE.mul (PE.c c) vs) vl) vr
      exact pe_eq_of_norm env (PE.add (PE.add (PE.add (slr 6) (slr 12)) (slr 20)) (slr 10)) (slr 48) rfl
    rw [h48] at hsum3
    exact hsum3
  have hns : costNs5Const * s * s * l ≤ nsCost s l 5 := by
    unfold nsCost costNs5Const
    rw [Nat.mul_add]
    have h20 : 20 * s * s * l = 5 * (4 * s * s * l) := by
      rw [← nat_mul_assoc, ← nat_mul_assoc, ← nat_mul_assoc]
    rw [h20]
    exact Nat.le_add_right _ _
  have hspd : 5 * s * htCost s l r ≤ 12 * r * nsCost s l 5 := by
    have h1 := Nat.mul_le_mul (Nat.le_refl (5 * s)) hht
    have h2 := Nat.mul_le_mul (Nat.le_refl (12 * r)) hns
    have hmid : 5 * s * (costHtConst * s * l * r) = 12 * r * (costNs5Const * s * s * l) := by
      unfold costHtConst costNs5Const
      apply Int.ofNat.inj
      let env : Nat → Int := fun k => match k with | 0 => Int.ofNat s | 1 => Int.ofNat l | _ => Int.ofNat r
      let vs := PE.v 0; let vl := PE.v 1; let vr := PE.v 2
      exact pe_eq_of_norm env
        (PE.mul (PE.mul (PE.c 5) vs) (PE.mul (PE.mul (PE.mul (PE.c 48) vs) vl) vr))
        (PE.mul (PE.mul (PE.c 12) vr) (PE.mul (PE.mul (PE.mul (PE.c 20) vs) vs) vl)) rfl
    rw [hmid] at h1
    exact nat_le_trans h1 h2
  have hunb : 3 * K * r ≤ s → K * htCost s l r ≤ nsCost s l 5 := by
    intro hK
    have hspos : 0 < s := nat_le_trans hr hrs
    have h5spos : 0 < 5 * s := by
      rcases nat_exists_add_of_le hspos with ⟨s', hs'⟩
      have hs1 : s = s' + 1 := by rw [hs', Nat.add_comm]
      rw [hs1, Nat.mul_add, Nat.mul_one]
      exact Nat.zero_lt_succ _
    have h1 : 5 * s * (K * htCost s l r) ≤ 5 * s * nsCost s l 5 := by
      have ha : 5 * s * (K * htCost s l r) = K * (5 * s * htCost s l r) := by
        rw [nat_mul_left_comm]
      have hb : K * (5 * s * htCost s l r) ≤ K * (12 * r * nsCost s l 5) :=
        Nat.mul_le_mul (Nat.le_refl K) hspd
      have hc : K * (12 * r * nsCost s l 5) = 4 * (3 * K * r) * nsCost s l 5 := by
        apply Int.ofNat.inj
        let env : Nat → Int := fun k =>
          match k with | 0 => Int.ofNat K | 1 => Int.ofNat r | _ => Int.ofNat (nsCost s l 5)
        let vK := PE.v 0; let vr := PE.v 1; let vns := PE.v 2
        exact pe_eq_of_norm env
          (PE.mul vK (PE.mul (PE.mul (PE.c 12) vr) vns))
          (PE.mul (PE.mul (PE.c 4) (PE.mul (PE.mul (PE.c 3) vK) vr)) vns) rfl
      have hd : 4 * (3 * K * r) * nsCost s l 5 ≤ 4 * s * nsCost s l 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) hK) (Nat.le_refl _)
      have he : 4 * s * nsCost s l 5 ≤ 5 * s * nsCost s l 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 4 ≤ 5) (Nat.le_refl s)) (Nat.le_refl _)
      rw [ha]
      exact nat_le_trans hb (by rw [hc]; exact nat_le_trans hd he)
    exact Nat.le_of_mul_le_mul_left h1 h5spos
  have hc1 : 1000 * htCost 4096 4096 16 ≤ nsCost 4096 4096 5 := by decide
  have hc2 : 400 * htCost 4096 16384 32 ≤ nsCost 4096 16384 5 := by decide
  exact ⟨hht, hns, hspd, hunb, hc1, hc2⟩

-- 3.3 Exact Zero-Axiom Row-Echelon & Fraction-Free Bareiss Elimination over Z
def rowDot (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumFin n (fun j => A i j * x j)

def swapIdx (p q i : Nat) : Nat :=
  match natEq i p with
  | true => q
  | false =>
    match natEq i q with
    | true => p
    | false => i

def swapRows (A : Nat → Nat → Int) (p q i j : Nat) : Int := A (swapIdx p q i) j
def swapVec (b : Nat → Int) (p q i : Nat) : Int := b (swapIdx p q i)

def scaleRow (A : Nat → Nat → Int) (p : Nat) (c : Int) (i j : Nat) : Int :=
  match natEq i p with
  | true => c * A i j
  | false => A i j

def scaleVec (b : Nat → Int) (p : Nat) (c : Int) (i : Nat) : Int :=
  match natEq i p with
  | true => c * b i
  | false => b i

def addRow (A : Nat → Nat → Int) (p q : Nat) (k : Int) (i j : Nat) : Int :=
  match natEq i q with
  | true => A q j + k * A p j
  | false => A i j

def addVec (b : Nat → Int) (p q : Nat) (k : Int) (i : Nat) : Int :=
  match natEq i q with
  | true => b q + k * b p
  | false => b i

def bareissRow (A : Nat → Nat → Int) (p q : Nat) (piv fac : Int) (i j : Nat) : Int :=
  match natEq i q with
  | true => piv * A q j - fac * A p j
  | false => A i j

def bareissVec (b : Nat → Int) (p q : Nat) (piv fac : Int) (i : Nat) : Int :=
  match natEq i q with
  | true => piv * b q - fac * b p
  | false => b i

structure Vec3 where
  v0 : Int
  v1 : Int
  v2 : Int

structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int

def vec3Zero : Vec3 := { v0 := 0, v1 := 0, v2 := 0 }
def scaleVec3 (c : Int) (v : Vec3) : Vec3 := { v0 := c * v.v0, v1 := c * v.v1, v2 := c * v.v2 }

def mat3Vec (A : Mat3) (v : Vec3) : Vec3 :=
  { v0 := A.a00 * v.v0 + A.a01 * v.v1 + A.a02 * v.v2
    v1 := A.a10 * v.v0 + A.a11 * v.v1 + A.a12 * v.v2
    v2 := A.a20 * v.v0 + A.a21 * v.v1 + A.a22 * v.v2 }

def det3 (A : Mat3) : Int :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) -
  A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
  A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

def swapRow3_01 (A : Mat3) : Mat3 :=
  { a00 := A.a10, a01 := A.a11, a02 := A.a12
    a10 := A.a00, a11 := A.a01, a12 := A.a02
    a20 := A.a20, a21 := A.a21, a22 := A.a22 }

def swapRow3_02 (A : Mat3) : Mat3 :=
  { a00 := A.a20, a01 := A.a21, a02 := A.a22
    a10 := A.a10, a11 := A.a11, a12 := A.a12
    a20 := A.a00, a21 := A.a01, a22 := A.a02 }

def swapRow3_12 (A : Mat3) : Mat3 :=
  { a00 := A.a00, a01 := A.a01, a02 := A.a02
    a10 := A.a20, a11 := A.a21, a12 := A.a22
    a20 := A.a10, a21 := A.a11, a22 := A.a12 }

def scaleRow3_0 (A : Mat3) (c : Int) : Mat3 :=
  { a00 := c * A.a00, a01 := c * A.a01, a02 := c * A.a02
    a10 := A.a10, a11 := A.a11, a12 := A.a12
    a20 := A.a20, a21 := A.a21, a22 := A.a22 }

def scaleRow3_1 (A : Mat3) (c : Int) : Mat3 :=
  { a00 := A.a00, a01 := A.a01, a02 := A.a02
    a10 := c * A.a10, a11 := c * A.a11, a12 := c * A.a12
    a20 := A.a20, a21 := A.a21, a22 := A.a22 }

def scaleRow3_2 (A : Mat3) (c : Int) : Mat3 :=
  { a00 := A.a00, a01 := A.a01, a02 := A.a02
    a10 := A.a10, a11 := A.a11, a12 := A.a12
    a20 := c * A.a20, a21 := c * A.a21, a22 := c * A.a22 }

def addRow3_0to1 (A : Mat3) (k : Int) : Mat3 :=
  { a00 := A.a00, a01 := A.a01, a02 := A.a02
    a10 := A.a10 + k * A.a00, a11 := A.a11 + k * A.a01, a12 := A.a12 + k * A.a02
    a20 := A.a20, a21 := A.a21, a22 := A.a22 }

private def mat3Env (A : Mat3) (k : Nat) : Int :=
  match k with
  | 0 => A.a00 | 1 => A.a01 | 2 => A.a02
  | 3 => A.a10 | 4 => A.a11 | 5 => A.a12
  | 6 => A.a20 | 7 => A.a21 | _ => A.a22

private def peDet3 (r00 r01 r02 r10 r11 r12 r20 r21 r22 : PE) : PE :=
  PE.add
    (peSub (PE.mul r00 (peSub (PE.mul r11 r22) (PE.mul r12 r21)))
           (PE.mul r01 (peSub (PE.mul r10 r22) (PE.mul r12 r20))))
    (PE.mul r02 (peSub (PE.mul r10 r21) (PE.mul r11 r20)))

private theorem swapIdx_lt {m p q i : Nat} (hp : p < m) (hq : q < m) (hi : i < m) :
    swapIdx p q i < m := by
  unfold swapIdx
  cases natEq i p
  · cases natEq i q
    · exact hi
    · exact hp
  · exact hq

private theorem swapIdx_invol (p q i : Nat) : swapIdx p q (swapIdx p q i) = i := by
  unfold swapIdx
  cases hip : natEq i p
  · cases hiq : natEq i q
    · rw [hip, hiq]
    · have hq : i = q := natEq_eq hiq
      rw [natEq_refl, hq]
  · have hp : i = p := natEq_eq hip
    cases hqp : natEq q p
    · rw [natEq_refl, hp]
    · have hqp' : q = p := natEq_eq hqp
      rw [hqp', hp]

private def peDet3Base : PE :=
  peDet3 (PE.v 0) (PE.v 1) (PE.v 2) (PE.v 3) (PE.v 4) (PE.v 5) (PE.v 6) (PE.v 7) (PE.v 8)

private def peDet3Swap01 : PE :=
  peDet3 (PE.v 3) (PE.v 4) (PE.v 5) (PE.v 0) (PE.v 1) (PE.v 2) (PE.v 6) (PE.v 7) (PE.v 8)
private def peDet3Swap02 : PE :=
  peDet3 (PE.v 6) (PE.v 7) (PE.v 8) (PE.v 3) (PE.v 4) (PE.v 5) (PE.v 0) (PE.v 1) (PE.v 2)
private def peDet3Swap12 : PE :=
  peDet3 (PE.v 0) (PE.v 1) (PE.v 2) (PE.v 6) (PE.v 7) (PE.v 8) (PE.v 3) (PE.v 4) (PE.v 5)
private theorem peDet3Swap01_ok : peNorm peDet3Swap01 = peNorm (PE.neg peDet3Base) := rfl
private theorem peDet3Swap02_ok : peNorm peDet3Swap02 = peNorm (PE.neg peDet3Base) := rfl
private theorem peDet3Swap12_ok : peNorm peDet3Swap12 = peNorm (PE.neg peDet3Base) := rfl

private def peDet3Scale0 : PE :=
  peDet3 (PE.mul (PE.v 9) (PE.v 0)) (PE.mul (PE.v 9) (PE.v 1)) (PE.mul (PE.v 9) (PE.v 2))
         (PE.v 3) (PE.v 4) (PE.v 5) (PE.v 6) (PE.v 7) (PE.v 8)
private def peDet3Scale1 : PE :=
  peDet3 (PE.v 0) (PE.v 1) (PE.v 2)
         (PE.mul (PE.v 9) (PE.v 3)) (PE.mul (PE.v 9) (PE.v 4)) (PE.mul (PE.v 9) (PE.v 5))
         (PE.v 6) (PE.v 7) (PE.v 8)
private def peDet3Scale2 : PE :=
  peDet3 (PE.v 0) (PE.v 1) (PE.v 2) (PE.v 3) (PE.v 4) (PE.v 5)
         (PE.mul (PE.v 9) (PE.v 6)) (PE.mul (PE.v 9) (PE.v 7)) (PE.mul (PE.v 9) (PE.v 8))
private theorem peDet3Scale0_ok : peNorm peDet3Scale0 = peNorm (PE.mul (PE.v 9) peDet3Base) := rfl
private theorem peDet3Scale1_ok : peNorm peDet3Scale1 = peNorm (PE.mul (PE.v 9) peDet3Base) := rfl
private theorem peDet3Scale2_ok : peNorm peDet3Scale2 = peNorm (PE.mul (PE.v 9) peDet3Base) := rfl

private def peDet3Add01 : PE :=
  peDet3 (PE.v 0) (PE.v 1) (PE.v 2)
         (PE.add (PE.v 3) (PE.mul (PE.v 9) (PE.v 0)))
         (PE.add (PE.v 4) (PE.mul (PE.v 9) (PE.v 1)))
         (PE.add (PE.v 5) (PE.mul (PE.v 9) (PE.v 2)))
         (PE.v 6) (PE.v 7) (PE.v 8)
private theorem peDet3Add01_ok : peNorm peDet3Add01 = peNorm peDet3Base := rfl

private def peBareissCondLhs : PE := PE.mul (PE.v 0) peDet3Base
private def peBareissCondRhs : PE :=
  let b11 := peSub (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.v 3) (PE.v 1))
  let b22 := peSub (PE.mul (PE.v 0) (PE.v 8)) (PE.mul (PE.v 6) (PE.v 2))
  let b12 := peSub (PE.mul (PE.v 0) (PE.v 5)) (PE.mul (PE.v 3) (PE.v 2))
  let b21 := peSub (PE.mul (PE.v 0) (PE.v 7)) (PE.mul (PE.v 6) (PE.v 1))
  peSub (PE.mul b11 b22) (PE.mul b12 b21)
private theorem peBareissCond_ok : peNorm peBareissCondLhs = peNorm peBareissCondRhs := rfl

private def peAdjY0 : PE := PE.add (PE.add (PE.mul (PE.v 0) (PE.v 9)) (PE.mul (PE.v 1) (PE.v 10))) (PE.mul (PE.v 2) (PE.v 11))
private def peAdjY1 : PE := PE.add (PE.add (PE.mul (PE.v 3) (PE.v 9)) (PE.mul (PE.v 4) (PE.v 10))) (PE.mul (PE.v 5) (PE.v 11))
private def peAdjY2 : PE := PE.add (PE.add (PE.mul (PE.v 6) (PE.v 9)) (PE.mul (PE.v 7) (PE.v 10))) (PE.mul (PE.v 8) (PE.v 11))

private def peAdj0Lhs : PE :=
  PE.add (PE.add (PE.mul (peSub (PE.mul (PE.v 4) (PE.v 8)) (PE.mul (PE.v 5) (PE.v 7))) peAdjY0)
                 (PE.mul (PE.neg (peSub (PE.mul (PE.v 1) (PE.v 8)) (PE.mul (PE.v 2) (PE.v 7)))) peAdjY1))
         (PE.mul (peSub (PE.mul (PE.v 1) (PE.v 5)) (PE.mul (PE.v 2) (PE.v 4))) peAdjY2)
private def peAdj1Lhs : PE :=
  PE.add (PE.add (PE.mul (PE.neg (peSub (PE.mul (PE.v 3) (PE.v 8)) (PE.mul (PE.v 5) (PE.v 6)))) peAdjY0)
                 (PE.mul (peSub (PE.mul (PE.v 0) (PE.v 8)) (PE.mul (PE.v 2) (PE.v 6))) peAdjY1))
         (PE.mul (PE.neg (peSub (PE.mul (PE.v 0) (PE.v 5)) (PE.mul (PE.v 2) (PE.v 3)))) peAdjY2)
private def peAdj2Lhs : PE :=
  PE.add (PE.add (PE.mul (peSub (PE.mul (PE.v 3) (PE.v 7)) (PE.mul (PE.v 4) (PE.v 6))) peAdjY0)
                 (PE.mul (PE.neg (peSub (PE.mul (PE.v 0) (PE.v 7)) (PE.mul (PE.v 1) (PE.v 6)))) peAdjY1))
         (PE.mul (peSub (PE.mul (PE.v 0) (PE.v 4)) (PE.mul (PE.v 1) (PE.v 3))) peAdjY2)
private theorem peAdj0_ok : peNorm peAdj0Lhs = peNorm (PE.mul peDet3Base (PE.v 9)) := rfl
private theorem peAdj1_ok : peNorm peAdj1Lhs = peNorm (PE.mul peDet3Base (PE.v 10)) := rfl
private theorem peAdj2_ok : peNorm peAdj2Lhs = peNorm (PE.mul peDet3Base (PE.v 11)) := rfl

-- Theorem 17: Universal Row-Swap Solution-Set Equivalence & 3x3 Det Sign Flip
theorem echelon_row_swap_preserves_solutions_and_det
    (m n p q : Nat) (hp : p < m) (hq : q < m)
    (A : Nat → Nat → Int) (b x : Nat → Int) (M : Mat3) :
    ((∀ i, i < m → rowDot n A x i = b i) ↔
     (∀ i, i < m → rowDot n (swapRows A p q) x i = swapVec b p q i)) ∧
    det3 (swapRow3_01 M) = -(det3 M) ∧
    det3 (swapRow3_02 M) = -(det3 M) ∧
    det3 (swapRow3_12 M) = -(det3 M) := by
  have hiff :
      (∀ i, i < m → rowDot n A x i = b i) ↔
      (∀ i, i < m → rowDot n (swapRows A p q) x i = swapVec b p q i) := by
    constructor
    · intro h i hi
      exact h (swapIdx p q i) (swapIdx_lt hp hq hi)
    · intro h i hi
      have hs := h (swapIdx p q i) (swapIdx_lt hp hq hi)
      unfold rowDot swapRows swapVec at hs
      rw [swapIdx_invol p q i] at hs
      exact hs
  let env := mat3Env M
  have hd01 : det3 (swapRow3_01 M) = -(det3 M) := by
    unfold det3 swapRow3_01
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Swap01 (PE.neg peDet3Base) peDet3Swap01_ok
  have hd02 : det3 (swapRow3_02 M) = -(det3 M) := by
    unfold det3 swapRow3_02
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Swap02 (PE.neg peDet3Base) peDet3Swap02_ok
  have hd12 : det3 (swapRow3_12 M) = -(det3 M) := by
    unfold det3 swapRow3_12
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Swap12 (PE.neg peDet3Base) peDet3Swap12_ok
  exact ⟨hiff, hd01, hd02, hd12⟩

-- Theorem 18: Universal Nonzero Row-Scale Solution-Set Equivalence & 3x3 Det Scaling
theorem echelon_row_scale_preserves_solutions_and_det
    (m n p : Nat) (c : Int) (hc : c ≠ 0)
    (A : Nat → Nat → Int) (b x : Nat → Int) (M : Mat3) :
    ((∀ i, i < m → rowDot n A x i = b i) ↔
     (∀ i, i < m → rowDot n (scaleRow A p c) x i = scaleVec b p c i)) ∧
    det3 (scaleRow3_0 M c) = c * det3 M ∧
    det3 (scaleRow3_1 M c) = c * det3 M ∧
    det3 (scaleRow3_2 M c) = c * det3 M := by
  have hiff :
      (∀ i, i < m → rowDot n A x i = b i) ↔
      (∀ i, i < m → rowDot n (scaleRow A p c) x i = scaleVec b p c i) := by
    constructor
    · intro h i hi
      unfold rowDot scaleRow scaleVec
      cases hip : natEq i p
      · exact h i hi
      · rw [sumFin_congr (fun j _ => int_mul_assoc c (A i j) (x j)), sumFin_mul_left]
        exact congrArg (c * ·) (h i hi)
    · intro h i hi
      have h' := h i hi
      unfold rowDot scaleRow scaleVec at h'
      cases hip : natEq i p
      · rw [hip] at h'; exact h'
      · rw [hip] at h'
        rw [sumFin_congr (fun j _ => int_mul_assoc c (A i j) (x j)), sumFin_mul_left] at h'
        exact int_mul_left_cancel hc h'
  let env : Nat → Int := fun k => match k with | 9 => c | _ => mat3Env M k
  have hd0 : det3 (scaleRow3_0 M c) = c * det3 M := by
    unfold det3 scaleRow3_0
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Scale0 (PE.mul (PE.v 9) peDet3Base) peDet3Scale0_ok
  have hd1 : det3 (scaleRow3_1 M c) = c * det3 M := by
    unfold det3 scaleRow3_1
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Scale1 (PE.mul (PE.v 9) peDet3Base) peDet3Scale1_ok
  have hd2 : det3 (scaleRow3_2 M c) = c * det3 M := by
    unfold det3 scaleRow3_2
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm env peDet3Scale2 (PE.mul (PE.v 9) peDet3Base) peDet3Scale2_ok
  exact ⟨hiff, hd0, hd1, hd2⟩

-- Theorem 19: Row-Elimination, Bareiss Fraction-Free Pivot Step & Bareiss-Dodgson Condensation
theorem echelon_row_elim_and_bareiss_condensation_exact
    (m n p q col : Nat) (hp : p < m) (hpq : p ≠ q)
    (k piv fac : Int) (hpiv : piv ≠ 0)
    (A : Nat → Nat → Int) (b x : Nat → Int) (M : Mat3) :
    ((∀ i, i < m → rowDot n A x i = b i) ↔
     (∀ i, i < m → rowDot n (addRow A p q k) x i = addVec b p q k i)) ∧
    ((∀ i, i < m → rowDot n A x i = b i) ↔
     (∀ i, i < m → rowDot n (bareissRow A p q piv fac) x i = bareissVec b p q piv fac i)) ∧
    bareissRow A p q (A p col) (A q col) q col = 0 ∧
    det3 (addRow3_0to1 M k) = det3 M ∧
    M.a00 * det3 M =
      (M.a00 * M.a11 - M.a10 * M.a01) * (M.a00 * M.a22 - M.a20 * M.a02) -
      (M.a00 * M.a12 - M.a10 * M.a02) * (M.a00 * M.a21 - M.a20 * M.a01) := by
  have hpne : natEq p q = false := by
    cases h : natEq p q
    · rfl
    · exact absurd (natEq_eq h) hpq
  have haddIff :
      (∀ i, i < m → rowDot n A x i = b i) ↔
      (∀ i, i < m → rowDot n (addRow A p q k) x i = addVec b p q k i) := by
    constructor
    · intro h i hi
      unfold rowDot addRow addVec
      cases hiq : natEq i q
      · exact h i hi
      · have heq : i = q := natEq_eq hiq
        rw [heq]
        rw [sumFin_congr (fun j _ => by rw [int_add_mul, int_mul_assoc]), sumFin_add, sumFin_mul_left]
        change rowDot n A x q + k * rowDot n A x p = b q + k * b p
        rw [h q (heq ▸ hi), h p hp]
    · intro h i hi
      have hp' := h p hp
      unfold rowDot addRow addVec at hp'
      rw [hpne] at hp'
      have hi' := h i hi
      unfold rowDot addRow addVec at hi'
      cases hiq : natEq i q
      · rw [hiq] at hi'; exact hi'
      · rw [hiq] at hi'
        have heq : i = q := natEq_eq hiq
        rw [heq]
        rw [sumFin_congr (fun j _ => by rw [int_add_mul, int_mul_assoc]), sumFin_add, sumFin_mul_left] at hi'
        rw [hp'] at hi'
        have h' : k * b p + rowDot n A x q = k * b p + b q := by
          rw [int_add_comm, int_add_comm (k * b p) (b q)]
          exact hi'
        exact int_add_left_cancel h'
  have hbarIff :
      (∀ i, i < m → rowDot n A x i = b i) ↔
      (∀ i, i < m → rowDot n (bareissRow A p q piv fac) x i = bareissVec b p q piv fac i) := by
    constructor
    · intro h i hi
      unfold rowDot bareissRow bareissVec
      cases hiq : natEq i q
      · exact h i hi
      · have heq : i = q := natEq_eq hiq
        rw [heq]
        rw [sumFin_congr (fun j _ => by rw [int_sub_mul, int_mul_assoc, int_mul_assoc]),
            sumFin_sub, sumFin_mul_left, sumFin_mul_left]
        change piv * rowDot n A x q - fac * rowDot n A x p = piv * b q - fac * b p
        rw [h q (heq ▸ hi), h p hp]
    · intro h i hi
      have hp' := h p hp
      unfold rowDot bareissRow bareissVec at hp'
      rw [hpne] at hp'
      have hi' := h i hi
      unfold rowDot bareissRow bareissVec at hi'
      cases hiq : natEq i q
      · rw [hiq] at hi'; exact hi'
      · rw [hiq] at hi'
        have heq : i = q := natEq_eq hiq
        rw [heq]
        rw [sumFin_congr (fun j _ => by rw [int_sub_mul, int_mul_assoc, int_mul_assoc]),
            sumFin_sub, sumFin_mul_left, sumFin_mul_left] at hi'
        rw [hp'] at hi'
        have hadd := congrArg (fun t => t + fac * b p) hi'
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg,
            int_add_assoc, int_add_left_neg, int_add_zero,
            int_add_assoc, int_add_left_neg, int_add_zero] at hadd
        exact int_mul_left_cancel hpiv hadd
  have hann : bareissRow A p q (A p col) (A q col) q col = 0 := by
    unfold bareissRow
    rw [natEq_refl, int_mul_comm (A q col) (A p col), int_sub_self]
  let envK : Nat → Int := fun idx => match idx with | 9 => k | _ => mat3Env M idx
  have hdetAdd : det3 (addRow3_0to1 M k) = det3 M := by
    unfold det3 addRow3_0to1
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm envK peDet3Add01 peDet3Base peDet3Add01_ok
  have hcond :
      M.a00 * det3 M =
        (M.a00 * M.a11 - M.a10 * M.a01) * (M.a00 * M.a22 - M.a20 * M.a02) -
        (M.a00 * M.a12 - M.a10 * M.a02) * (M.a00 * M.a21 - M.a20 * M.a01) := by
    unfold det3
    repeat rw [int_sub_eq_add_neg]
    exact pe_eq_of_norm (mat3Env M) peBareissCondLhs peBareissCondRhs peBareissCond_ok
  exact ⟨haddIff, hbarIff, hann, hdetAdd, hcond⟩

-- 3.4 Constructive O(m n r) Bareiss / Row-Echelon Operation Count Bound
def bareissOpsSum (m n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bareissOpsSum m n k + bareissOpConst * (m - k) * (n - k)

-- Theorem 20
theorem echelon_bareiss_op_count_mnr_bound (m n r : Nat) :
    bareissOpsSum m n r ≤ bareissOpConst * m * n * r := by
  induction r with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold bareissOpsSum
    have hstep : bareissOpConst * (m - k) * (n - k) ≤ bareissOpConst * m * n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl bareissOpConst) (Nat.sub_le m k)) (Nat.sub_le n k)
    have hsum := Nat.add_le_add ih hstep
    have hrew : bareissOpConst * m * n * k + bareissOpConst * m * n =
                bareissOpConst * m * n * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hrew] at hsum
    exact hsum

-- 3.5 Universal Adjugate Singularity Theorem & Explicit Rank-2 Obstruction Witness
def adj3 (A : Mat3) : Mat3 :=
  { a00 := A.a11 * A.a22 - A.a12 * A.a21
    a01 := -(A.a01 * A.a22 - A.a02 * A.a21)
    a02 := A.a01 * A.a12 - A.a02 * A.a11
    a10 := -(A.a10 * A.a22 - A.a12 * A.a20)
    a11 := A.a00 * A.a22 - A.a02 * A.a20
    a12 := -(A.a00 * A.a12 - A.a02 * A.a10)
    a20 := A.a10 * A.a21 - A.a11 * A.a20
    a21 := -(A.a00 * A.a21 - A.a01 * A.a20)
    a22 := A.a00 * A.a11 - A.a01 * A.a10 }

def singularMat3 : Mat3 :=
  { a00 := 2, a01 := 4, a02 := 6
    a10 := 1, a11 := 3, a12 := 5
    a20 := 3, a21 := 7, a22 := 11 }

def singularNullVec : Vec3 := { v0 := 1, v1 := -2, v2 := 1 }

-- Bareiss second-elimination reduced last row entry for a 3x3 matrix
def bareissStage2Row2 (A : Mat3) : Vec3 :=
  let b11 := A.a00 * A.a11 - A.a10 * A.a01
  let b12 := A.a00 * A.a12 - A.a10 * A.a02
  let b21 := A.a00 * A.a21 - A.a20 * A.a01
  let b22 := A.a00 * A.a22 - A.a20 * A.a02
  { v0 := 0, v1 := 0, v2 := b11 * b22 - b12 * b21 }

def boolOr : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

def intNzBool : Int → Bool
  | Int.ofNat n =>
    match n with
    | 0 => false
    | _ + 1 => true
  | Int.negSucc _ => true

def hasNonzero2x2Minor (A : Mat3) : Bool :=
  boolOr (intNzBool (A.a00 * A.a11 - A.a01 * A.a10))
  (boolOr (intNzBool (A.a00 * A.a12 - A.a02 * A.a10))
  (boolOr (intNzBool (A.a01 * A.a12 - A.a02 * A.a11))
  (boolOr (intNzBool (A.a00 * A.a21 - A.a01 * A.a20))
  (boolOr (intNzBool (A.a00 * A.a22 - A.a02 * A.a20))
  (boolOr (intNzBool (A.a01 * A.a22 - A.a02 * A.a21))
  (boolOr (intNzBool (A.a10 * A.a21 - A.a11 * A.a20))
  (boolOr (intNzBool (A.a10 * A.a22 - A.a12 * A.a20))
          (intNzBool (A.a11 * A.a22 - A.a12 * A.a21)))))))))

def mat3Rank (A : Mat3) : Nat :=
  match intNzBool (det3 A) with
  | true => 3
  | false =>
    match hasNonzero2x2Minor A with
    | true => 2
    | false =>
      match boolOr (intNzBool A.a00) (boolOr (intNzBool A.a01) (boolOr (intNzBool A.a02)
            (boolOr (intNzBool A.a10) (boolOr (intNzBool A.a11) (boolOr (intNzBool A.a12)
            (boolOr (intNzBool A.a20) (boolOr (intNzBool A.a21) (intNzBool A.a22)))))))) with
      | true => 1
      | false => 0

-- Theorem 21
theorem echelon_rank_deficiency_and_adjugate_singularity (A : Mat3) (v : Vec3) :
    mat3Vec (adj3 A) (mat3Vec A v) = scaleVec3 (det3 A) v ∧
    (v ≠ vec3Zero → mat3Vec A v = vec3Zero → det3 A = 0) ∧
    det3 singularMat3 = 0 ∧
    singularNullVec ≠ vec3Zero ∧
    mat3Vec singularMat3 singularNullVec = vec3Zero ∧
    bareissStage2Row2 singularMat3 = vec3Zero ∧
    singularMat3.a00 * singularMat3.a11 - singularMat3.a01 * singularMat3.a10 ≠ 0 ∧
    mat3Rank singularMat3 = 2 := by
  have hadj : mat3Vec (adj3 A) (mat3Vec A v) = scaleVec3 (det3 A) v := by
    unfold mat3Vec adj3 scaleVec3 det3
    let env : Nat → Int := fun k =>
      match k with
      | 0 => A.a00 | 1 => A.a01 | 2 => A.a02
      | 3 => A.a10 | 4 => A.a11 | 5 => A.a12
      | 6 => A.a20 | 7 => A.a21 | 8 => A.a22
      | 9 => v.v0 | 10 => v.v1 | _ => v.v2
    have h0 : peEval env peAdj0Lhs = peEval env (PE.mul peDet3Base (PE.v 9)) :=
      pe_eq_of_norm env peAdj0Lhs (PE.mul peDet3Base (PE.v 9)) peAdj0_ok
    have h1 : peEval env peAdj1Lhs = peEval env (PE.mul peDet3Base (PE.v 10)) :=
      pe_eq_of_norm env peAdj1Lhs (PE.mul peDet3Base (PE.v 10)) peAdj1_ok
    have h2 : peEval env peAdj2Lhs = peEval env (PE.mul peDet3Base (PE.v 11)) :=
      pe_eq_of_norm env peAdj2Lhs (PE.mul peDet3Base (PE.v 11)) peAdj2_ok
    have he0 : (A.a11 * A.a22 - A.a12 * A.a21) * (A.a00 * v.v0 + A.a01 * v.v1 + A.a02 * v.v2) +
               -(A.a01 * A.a22 - A.a02 * A.a21) * (A.a10 * v.v0 + A.a11 * v.v1 + A.a12 * v.v2) +
               (A.a01 * A.a12 - A.a02 * A.a11) * (A.a20 * v.v0 + A.a21 * v.v1 + A.a22 * v.v2) =
               (A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
                A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)) * v.v0 := by
      repeat rw [int_sub_eq_add_neg]
      exact h0
    have he1 : -(A.a10 * A.a22 - A.a12 * A.a20) * (A.a00 * v.v0 + A.a01 * v.v1 + A.a02 * v.v2) +
               (A.a00 * A.a22 - A.a02 * A.a20) * (A.a10 * v.v0 + A.a11 * v.v1 + A.a12 * v.v2) +
               -(A.a00 * A.a12 - A.a02 * A.a10) * (A.a20 * v.v0 + A.a21 * v.v1 + A.a22 * v.v2) =
               (A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
                A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)) * v.v1 := by
      repeat rw [int_sub_eq_add_neg]
      exact h1
    have he2 : (A.a10 * A.a21 - A.a11 * A.a20) * (A.a00 * v.v0 + A.a01 * v.v1 + A.a02 * v.v2) +
               -(A.a00 * A.a21 - A.a01 * A.a20) * (A.a10 * v.v0 + A.a11 * v.v1 + A.a12 * v.v2) +
               (A.a00 * A.a11 - A.a01 * A.a10) * (A.a20 * v.v0 + A.a21 * v.v1 + A.a22 * v.v2) =
               (A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
                A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)) * v.v2 := by
      repeat rw [int_sub_eq_add_neg]
      exact h2
    exact congr (congr (congrArg Vec3.mk he0) he1) he2
  have hsing : v ≠ vec3Zero → mat3Vec A v = vec3Zero → det3 A = 0 := by
    intro hvnz hAv
    have hsc := hadj
    rw [hAv] at hsc
    have hzero : mat3Vec (adj3 A) vec3Zero = vec3Zero := by
      unfold mat3Vec vec3Zero
      rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]
      rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]
      rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_add_zero]
    rw [hzero] at hsc
    have hv0 : det3 A * v.v0 = 0 := (congrArg Vec3.v0 hsc).symm
    have hv1 : det3 A * v.v1 = 0 := (congrArg Vec3.v1 hsc).symm
    have hv2 : det3 A * v.v2 = 0 := (congrArg Vec3.v2 hsc).symm
    rcases int_mul_eq_zero_or hv0 with hd | hz0
    · exact hd
    · rcases int_mul_eq_zero_or hv1 with hd | hz1
      · exact hd
      · rcases int_mul_eq_zero_or hv2 with hd | hz2
        · exact hd
        · have hvz : v = vec3Zero := by
            cases v with
            | mk x0 x1 x2 =>
              exact congr (congr (congrArg Vec3.mk hz0) hz1) hz2
          exact absurd hvz hvnz
  have hwnz : singularNullVec ≠ vec3Zero := by
    intro h
    have h0 : (1 : Int) = 0 := congrArg Vec3.v0 h
    exact Nat.noConfusion (Int.ofNat.inj h0)
  have hminor : singularMat3.a00 * singularMat3.a11 - singularMat3.a01 * singularMat3.a10 ≠ 0 := by
    intro h
    have h0 : (2 : Int) = 0 := h
    exact Nat.noConfusion (Int.ofNat.inj h0)
  exact ⟨hadj, hsing, rfl, hwnz, rfl, rfl, hminor, rfl⟩

-- ===========================================================================
-- Section 4: Family 3 — Historical-Corpus Interposition (3 Theorems)
-- ===========================================================================

-- 4.1 Al-Samaw'al Polynomial Table Algebra & Synthetic Ruffini Division over Z
def ruffiniQuot : List Int → Int → List Int
  | [], _ => []
  | _ :: [], _ => []
  | _ :: a :: as, r =>
    let q := ruffiniQuot (a :: as) r
    polyEval (a :: as) r :: q

private theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil =>
    change polyEval q x = 0 + polyEval q x
    rw [int_zero_add]
  | cons a as ih =>
    cases q with
    | nil =>
      change a + x * polyEval as x = (a + x * polyEval as x) + 0
      rw [int_add_zero]
    | cons b bs =>
      change (a + b) + x * polyEval (polyAdd as bs) x =
             (a + x * polyEval as x) + (b + x * polyEval bs x)
      rw [ih bs, int_mul_add, int_add_4]

private theorem polyEval_scale (c : Int) (p : List Int) (x : Int) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil =>
    change (0 : Int) = c * 0
    rw [int_mul_zero]
  | cons a as ih =>
    change c * a + x * polyEval (polyScale c as) x = c * (a + x * polyEval as x)
    rw [ih, int_mul_add, int_mul_left_comm x c]

private theorem polyEval_mul (p q : List Int) (x : Int) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil =>
    change (0 : Int) = 0 * polyEval q x
    rw [int_zero_mul]
  | cons a as ih =>
    change polyEval (polyAdd (polyScale a q) (0 :: polyMul as q)) x =
           (a + x * polyEval as x) * polyEval q x
    rw [polyEval_add, polyEval_scale]
    change a * polyEval q x + (0 + x * polyEval (polyMul as q) x) =
           (a + x * polyEval as x) * polyEval q x
    rw [int_zero_add, ih, int_add_mul, int_mul_assoc]

-- Theorem 22: Al-Samaw'al Polynomial Table Homomorphism & Exact Ruffini Division
theorem samawal_poly_table_algebra_and_ruffini_division (p q : List Int) (c x r : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x ∧
    polyEval (polyScale c p) x = c * polyEval p x ∧
    polyEval (polyMul p q) x = polyEval p x * polyEval q x ∧
    polyEval p x = (x - r) * polyEval (ruffiniQuot p r) x + polyEval p r ∧
    -- Concrete al-Bahir exact quotient check: (x - 2)*(3*x^2 + 5*x + 7) + 11 = 3*x^3 - x^2 - 3*x - 3
    (ruffiniQuot [-3, -3, -1, 3] 2 = [7, 5, 3] ∧ polyEval [-3, -3, -1, 3] 2 = 11) := by
  have hruf : polyEval p x = (x - r) * polyEval (ruffiniQuot p r) x + polyEval p r := by
    induction p with
    | nil =>
      change (0 : Int) = (x - r) * 0 + 0
      rw [int_mul_zero, int_add_zero]
    | cons a as ih =>
      cases as with
      | nil =>
        change a + x * 0 = (x - r) * 0 + (a + r * 0)
        rw [int_mul_zero, int_mul_zero, int_mul_zero, int_add_zero, int_zero_add]
      | cons b bs =>
        change a + x * polyEval (b :: bs) x =
               (x - r) * (polyEval (b :: bs) r + x * polyEval (ruffiniQuot (b :: bs) r) x) +
               (a + r * polyEval (b :: bs) r)
        rw [ih]
        let env : Nat → Int := fun k =>
          match k with
          | 0 => a | 1 => x | 2 => r
          | 3 => polyEval (ruffiniQuot (b :: bs) r) x
          | _ => polyEval (b :: bs) r
        let va := PE.v 0; let vx := PE.v 1; let vr := PE.v 2; let vq := PE.v 3; let vp := PE.v 4
        let lhs := PE.add va (PE.mul vx (PE.add (PE.mul (peSub vx vr) vq) vp))
        let rhs := PE.add (PE.mul (peSub vx vr) (PE.add vp (PE.mul vx vq)))
                          (PE.add va (PE.mul vr vp))
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env lhs rhs rfl
  exact ⟨polyEval_add p q x, polyEval_scale c p x, polyEval_mul p q x, hruf, ⟨rfl, rfl⟩⟩

-- 4.2 Al-Kashi Horner Table Equivalence & Cubic Banach / Echelon Polish Contraction
def listRevAcc : List Int → List Int → List Int
  | [], acc => acc
  | a :: as, acc => listRevAcc as (a :: acc)

def listRev (xs : List Int) : List Int := listRevAcc xs []

def hornerEval (acc : Int) : List Int → Int → Int
  | [], _ => acc
  | a :: as, x => hornerEval (acc * x + a) as x

private theorem hornerEval_append (xs ys : List Int) (acc x : Int) :
    hornerEval acc (xs ++ ys) x = hornerEval (hornerEval acc xs x) ys x := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih =>
    change hornerEval (acc * x + a) (as ++ ys) x = hornerEval (hornerEval (acc * x + a) as x) ys x
    exact ih (acc * x + a)

private theorem list_append_assoc (xs ys zs : List Int) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons a) ih

private theorem listRevAcc_eq (xs acc : List Int) :
    listRevAcc xs acc = listRevAcc xs [] ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a as ih =>
    change listRevAcc as (a :: acc) = listRevAcc as [a] ++ acc
    rw [ih (a :: acc), ih [a], list_append_assoc]
    rfl

def z2Zero : ZSqrt2 := { a := 0, b := 0 }
def z2One : ZSqrt2 := { a := 1, b := 0 }
def z2Sqrt2 : ZSqrt2 := { a := 0, b := 1 }
def z2Neg (u : ZSqrt2) : ZSqrt2 := { a := -u.a, b := -u.b }

def kashiNumZ2 (dz uz : ZSqrt2) : ZSqrt2 :=
  let d2 := z2Mul dz dz
  z2Sub (z2Scale 3 (z2Mul d2 uz)) (z2Mul (z2Mul uz uz) uz)

def kashiDenZ2 (dz : ZSqrt2) : ZSqrt2 :=
  z2Scale 2 (z2Mul (z2Mul dz dz) dz)

def z2Pos (z : ZSqrt2) : Prop :=
  (0 < z.a ∧ 0 ≤ z.b) ∨
  (0 ≤ z.a ∧ 0 < z.b) ∨
  (0 < z.a ∧ z.b < 0 ∧ 2 * (z.b * z.b) < z.a * z.a) ∨
  (z.a < 0 ∧ 0 < z.b ∧ z.a * z.a < 2 * (z.b * z.b))

private theorem z2_add_comm (x y : ZSqrt2) : z2Add x y = z2Add y x := by
  unfold z2Add
  rw [int_add_comm x.a y.a, int_add_comm x.b y.b]

private theorem z2_add_assoc (x y z : ZSqrt2) : z2Add (z2Add x y) z = z2Add x (z2Add y z) := by
  unfold z2Add
  rw [int_add_assoc x.a y.a z.a, int_add_assoc x.b y.b z.b]

private theorem z2_add_left_comm (x y z : ZSqrt2) : z2Add x (z2Add y z) = z2Add y (z2Add x z) := by
  rw [← z2_add_assoc, z2_add_comm x y, z2_add_assoc]

private theorem z2_add_4 (a b c d : ZSqrt2) : z2Add (z2Add a b) (z2Add c d) = z2Add (z2Add a c) (z2Add b d) := by
  rw [z2_add_assoc, z2_add_left_comm b c d, ← z2_add_assoc]

private theorem z2_sub_eq_add_neg (x y : ZSqrt2) : z2Sub x y = z2Add x (z2Neg y) := by
  unfold z2Sub z2Add z2Neg
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg]

private theorem z2_neg_add (x y : ZSqrt2) : z2Neg (z2Add x y) = z2Add (z2Neg x) (z2Neg y) := by
  unfold z2Neg z2Add
  rw [int_neg_add, int_neg_add]

private theorem z2_neg_neg (x : ZSqrt2) : z2Neg (z2Neg x) = x := by
  cases x with
  | mk xa xb =>
    unfold z2Neg
    rw [int_neg_neg, int_neg_neg]

private theorem z2_add_right_neg (x : ZSqrt2) : z2Add x (z2Neg x) = z2Zero := by
  unfold z2Add z2Neg z2Zero
  rw [int_add_right_neg, int_add_right_neg]

private theorem z2_add_zero (x : ZSqrt2) : z2Add x z2Zero = x := by
  cases x with
  | mk xa xb =>
    unfold z2Add z2Zero
    rw [int_add_zero, int_add_zero]

private theorem z2_mul_comm (x y : ZSqrt2) : z2Mul x y = z2Mul y x := by
  unfold z2Mul
  have ha : x.a * y.a + 2 * (x.b * y.b) = y.a * x.a + 2 * (y.b * x.b) := by
    rw [int_mul_comm x.a y.a, int_mul_comm x.b y.b]
  have hb : x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a := by
    rw [int_mul_comm x.a y.b, int_mul_comm x.b y.a, int_add_comm]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_add (x y z : ZSqrt2) : z2Mul x (z2Add y z) = z2Add (z2Mul x y) (z2Mul x z) := by
  unfold z2Mul z2Add
  have ha :
      x.a * (y.a + z.a) + 2 * (x.b * (y.b + z.b)) =
      (x.a * y.a + 2 * (x.b * y.b)) + (x.a * z.a + 2 * (x.b * z.b)) := by
    rw [int_mul_add, int_mul_add, int_mul_add, int_add_4]
  have hb :
      x.a * (y.b + z.b) + x.b * (y.a + z.a) =
      (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a) := by
    rw [int_mul_add, int_mul_add, int_add_4]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_add_mul (x y z : ZSqrt2) : z2Mul (z2Add x y) z = z2Add (z2Mul x z) (z2Mul y z) := by
  rw [z2_mul_comm, z2_mul_add, z2_mul_comm z x, z2_mul_comm z y]

private theorem z2_neg_mul (x y : ZSqrt2) : z2Mul (z2Neg x) y = z2Neg (z2Mul x y) := by
  unfold z2Mul z2Neg
  have ha : (-x.a) * y.a + 2 * ((-x.b) * y.b) = -(x.a * y.a + 2 * (x.b * y.b)) := by
    rw [int_neg_mul, int_neg_mul, int_mul_neg, int_neg_add]
  have hb : (-x.a) * y.b + (-x.b) * y.a = -(x.a * y.b + x.b * y.a) := by
    rw [int_neg_mul, int_neg_mul, int_neg_add]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_neg (x y : ZSqrt2) : z2Mul x (z2Neg y) = z2Neg (z2Mul x y) := by
  rw [z2_mul_comm, z2_neg_mul, z2_mul_comm]

private theorem z2_add_sub_cancel (x y : ZSqrt2) : z2Sub (z2Add x y) y = x := by
  rw [z2_sub_eq_add_neg, z2_add_assoc, z2_add_right_neg, z2_add_zero]

private theorem z2_mul_assoc (x y z : ZSqrt2) : z2Mul (z2Mul x y) z = z2Mul x (z2Mul y z) := by
  unfold z2Mul
  have ha :
      (x.a * y.a + 2 * (x.b * y.b)) * z.a + 2 * ((x.a * y.b + x.b * y.a) * z.b) =
      x.a * (y.a * z.a + 2 * (y.b * z.b)) + 2 * (x.b * (y.a * z.b + y.b * z.a)) := by
    rw [int_add_mul, int_add_mul, int_mul_add, int_mul_add, int_mul_add, int_mul_add]
    repeat rw [int_mul_assoc]
    rw [int_mul_left_comm x.a 2 (y.b * z.b)]
    rw [int_add_4, int_add_comm (2 * (x.b * (y.b * z.a))) (2 * (x.b * (y.a * z.b)))]
  have hb :
      (x.a * y.a + 2 * (x.b * y.b)) * z.b + (x.a * y.b + x.b * y.a) * z.a =
      x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + 2 * (y.b * z.b)) := by
    rw [int_add_mul, int_add_mul, int_mul_add, int_mul_add]
    repeat rw [int_mul_assoc]
    rw [int_mul_left_comm x.b 2 (y.b * z.b)]
    rw [int_add_4, int_add_comm (2 * (x.b * (y.b * z.b))) (x.b * (y.a * z.a))]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_scale_mul (c : Int) (x y : ZSqrt2) :
    z2Mul (z2Scale c x) y = z2Scale c (z2Mul x y) := by
  unfold z2Scale z2Mul
  have ha : (c * x.a) * y.a + 2 * ((c * x.b) * y.b) = c * (x.a * y.a + 2 * (x.b * y.b)) := by
    rw [int_mul_add, int_mul_assoc, int_mul_assoc c x.b y.b, int_mul_left_comm 2 c (x.b * y.b)]
  have hb : (c * x.a) * y.b + (c * x.b) * y.a = c * (x.a * y.b + x.b * y.a) := by
    rw [int_mul_add, int_mul_assoc, int_mul_assoc]
  exact congr (congrArg ZSqrt2.mk ha) hb

private theorem z2_mul_scale (c : Int) (x y : ZSqrt2) :
    z2Mul x (z2Scale c y) = z2Scale c (z2Mul x y) := by
  rw [z2_mul_comm, z2_scale_mul, z2_mul_comm]

private theorem z2_scale_add (c : Int) (x y : ZSqrt2) :
    z2Scale c (z2Add x y) = z2Add (z2Scale c x) (z2Scale c y) := by
  unfold z2Scale z2Add
  rw [int_mul_add, int_mul_add]

private theorem z2_scale_neg (c : Int) (x : ZSqrt2) :
    z2Scale c (z2Neg x) = z2Neg (z2Scale c x) := by
  unfold z2Scale z2Neg
  rw [int_mul_neg, int_mul_neg]

private theorem z2_scale_sub (c : Int) (x y : ZSqrt2) :
    z2Scale c (z2Sub x y) = z2Sub (z2Scale c x) (z2Scale c y) := by
  rw [z2_sub_eq_add_neg, z2_scale_add, z2_scale_neg, ← z2_sub_eq_add_neg]

private theorem z2_scale_add_coeff (c1 c2 : Int) (x : ZSqrt2) :
    z2Scale (c1 + c2) x = z2Add (z2Scale c1 x) (z2Scale c2 x) := by
  unfold z2Scale z2Add
  rw [int_add_mul, int_add_mul]

private theorem z2_scale_one (x : ZSqrt2) : z2Scale 1 x = x := by
  cases x with
  | mk xa xb =>
    unfold z2Scale
    rw [int_one_mul, int_one_mul]

private theorem z2_scale_two (x : ZSqrt2) : z2Scale 2 x = z2Add x x := by
  have h : (2 : Int) = 1 + 1 := rfl
  rw [h, z2_scale_add_coeff, z2_scale_one]

private theorem z2_scale_three (x : ZSqrt2) : z2Scale 3 x = z2Add (z2Add x x) x := by
  have h : (3 : Int) = 2 + 1 := rfl
  rw [h, z2_scale_add_coeff, z2_scale_two, z2_scale_one]

private theorem z2_sub_add_cancel (x y : ZSqrt2) : z2Add (z2Sub x y) y = x := by
  rw [z2_sub_eq_add_neg, z2_add_assoc, z2_add_comm (z2Neg y) y, z2_add_right_neg, z2_add_zero]

private theorem int_mul_pos {x y : Int} (hx : (0 : Int) < x) (hy : (0 : Int) < y) :
    (0 : Int) < x * y := by
  have hx1 : (1 : Int) ≤ x := hx
  have hy1 : (1 : Int) ≤ y := hy
  have hdiff : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by
    let env : Nat → Int := fun i => match i with | 0 => x | _ => y
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact pe_eq_of_norm env
      (peSub (PE.mul (PE.v 0) (PE.v 1)) (PE.c 1))
      (PE.add (PE.add (PE.mul (peSub (PE.v 0) (PE.c 1)) (peSub (PE.v 1) (PE.c 1)))
                      (peSub (PE.v 0) (PE.c 1)))
              (peSub (PE.v 1) (PE.c 1))) rfl
  have hnn : (0 : Int) ≤ x * y - 1 := by
    rw [hdiff]
    exact int_add_nonneg
      (int_add_nonneg
        (int_mul_nonneg (int_sub_nonneg_of_le hx1) (int_sub_nonneg_of_le hy1))
        (int_sub_nonneg_of_le hx1))
      (int_sub_nonneg_of_le hy1)
  exact int_le_of_sub_nonneg hnn

private theorem int_neg_lt_zero_of_pos {x : Int} (hx : (0 : Int) < x) : -x < (0 : Int) := by
  have hx1 : (1 : Int) ≤ x := hx
  have hnn : (0 : Int) ≤ 0 - (-x + 1) := by
    have heq : 0 - (-x + 1) = x - 1 := by
      let env : Nat → Int := fun _ => x
      rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
      exact pe_eq_of_norm env
        (peSub (PE.c 0) (PE.add (PE.neg (PE.v 0)) (PE.c 1)))
        (peSub (PE.v 0) (PE.c 1)) rfl
    rw [heq]
    exact int_sub_nonneg_of_le hx1
  exact int_le_of_sub_nonneg hnn

-- Theorem 23: Al-Kashi Horner Table Equivalence & Non-Vacuous Z[sqrt(2)] Cubic Polish Contraction
theorem kashi_horner_table_and_cubic_polish_contraction
    (p : List Int) (x d u : Int) (dz uz : ZSqrt2) :
    hornerEval 0 (listRev p) x = polyEval p x ∧
    2 * (d * d * d) - (3 * (d * d) * u - u * u * u) = (d - u) * (d - u) * (2 * d + u) ∧
    ((0 : Int) ≤ d → (0 : Int) ≤ u → 3 * (d * d) * u - u * u * u ≤ 2 * (d * d * d)) ∧
    (z2Sqrt2 ≠ z2Zero ∧ z2One ≠ z2Zero ∧ z2Mul z2Sqrt2 z2Sqrt2 = z2Scale 2 (z2Mul z2One z2One)) ∧
    z2Sub (kashiDenZ2 dz) (kashiNumZ2 dz uz) =
      z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) ∧
    (z2Mul uz uz = z2Scale 2 (z2Mul dz dz) →
      kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz ∧
      z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) = z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz)) ∧
    z2Mul { a := 0, b := d } { a := 0, b := d } = z2Scale 2 (z2Mul { a := d, b := 0 } { a := d, b := 0 }) ∧
    ((0 : Int) < d →
      { a := 0, b := d } ≠ z2Zero ∧
      z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) ∧
      z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }))) ∧
    ((1414213 : Int) * 1414213 ≤ 2 * 1000000000000 ∧
      2 * (1000000000000 : Int) < 1414214 * 1414214 ∧
      7 * (2 * (1000000000000000000 : Int)) <
        10 * (3 * 1000000000000 * 1414213 - 1414213 * 1414213 * 1414213) ∧
      100 * (3 * (1000000000000 : Int) * 1414213 - 1414213 * 1414213 * 1414213) <
        71 * (2 * 1000000000000000000)) := by
  have hhorner : hornerEval 0 (listRev p) x = polyEval p x := by
    induction p with
    | nil => rfl
    | cons a as ih =>
      unfold listRev
      change hornerEval 0 (listRevAcc as [a]) x = a + x * polyEval as x
      rw [listRevAcc_eq as [a], hornerEval_append]
      change hornerEval 0 (listRev as) x * x + a = a + x * polyEval as x
      rw [ih, int_add_comm, int_mul_comm]
  have hfac :
      2 * (d * d * d) - (3 * (d * d) * u - u * u * u) = (d - u) * (d - u) * (2 * d + u) := by
    let env : Nat → Int := fun k => match k with | 0 => d | _ => u
    let vd := PE.v 0; let vu := PE.v 1
    let d2 := PE.mul vd vd; let d3 := PE.mul d2 vd; let u3 := PE.mul (PE.mul vu vu) vu
    let lhs := peSub (PE.mul (PE.c 2) d3) (peSub (PE.mul (PE.mul (PE.c 3) d2) vu) u3)
    let rhs := PE.mul (PE.mul (peSub vd vu) (peSub vd vu)) (PE.add (PE.mul (PE.c 2) vd) vu)
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg]
    exact pe_eq_of_norm env lhs rhs rfl
  have hbound : (0 : Int) ≤ d → (0 : Int) ≤ u → 3 * (d * d) * u - u * u * u ≤ 2 * (d * d * d) := by
    intro hd hu
    apply int_le_of_sub_nonneg
    rw [hfac]
    exact int_mul_nonneg (int_sq_nonneg _)
      (int_add_nonneg (int_mul_nonneg (int_nonneg_of_ofNat 2) hd) hu)
  have hwit0 : z2Sqrt2 ≠ z2Zero ∧ z2One ≠ z2Zero ∧ z2Mul z2Sqrt2 z2Sqrt2 = z2Scale 2 (z2Mul z2One z2One) := by
    refine ⟨?_, ?_, rfl⟩
    · intro h
      have hb : (1 : Int) = 0 := congrArg ZSqrt2.b h
      exact Nat.noConfusion (Int.ofNat.inj hb)
    · intro h
      have ha : (1 : Int) = 0 := congrArg ZSqrt2.a h
      exact Nat.noConfusion (Int.ofNat.inj ha)
  have hfacZ2 :
      z2Sub (kashiDenZ2 dz) (kashiNumZ2 dz uz) =
        z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) := by
    have hdiff : ∀ x y : ZSqrt2,
        z2Sub (z2Scale 2 (z2Mul (z2Mul x x) x))
              (z2Sub (z2Scale 3 (z2Mul (z2Mul x x) y)) (z2Mul (z2Mul y y) y)) =
        z2Add (z2Sub (z2Scale 2 (z2Mul (z2Mul x x) x)) (z2Scale 3 (z2Mul (z2Mul x x) y)))
              (z2Mul (z2Mul y y) y) := by
      intro x y
      rw [z2_sub_eq_add_neg, z2_sub_eq_add_neg, z2_neg_add, z2_neg_neg, ← z2_add_assoc, ← z2_sub_eq_add_neg]
    unfold kashiDenZ2 kashiNumZ2
    have hrhs :
        z2Mul (z2Mul (z2Sub dz uz) (z2Sub dz uz)) (z2Add (z2Scale 2 dz) uz) =
          z2Add (z2Sub (z2Scale 2 (z2Mul (z2Mul dz dz) dz)) (z2Scale 3 (z2Mul (z2Mul dz dz) uz)))
                (z2Mul (z2Mul uz uz) uz) := by
      have hsq_du :
          z2Mul (z2Sub dz uz) (z2Sub dz uz) =
            z2Add (z2Add (z2Mul dz dz) (z2Neg (z2Mul dz uz)))
                  (z2Add (z2Neg (z2Mul uz dz)) (z2Mul uz uz)) := by
        rw [z2_sub_eq_add_neg, z2_add_mul]
        repeat rw [z2_mul_add]
        repeat rw [z2_neg_mul]
        repeat rw [z2_mul_neg]
        rw [z2_neg_neg]
      have hdd : z2Mul (z2Add (z2Mul dz dz) (z2Neg (z2Mul dz uz)))
                       (z2Add (z2Scale 2 dz) uz) =
                 z2Add (z2Add (z2Scale 2 (z2Mul (z2Mul dz dz) dz)) (z2Mul (z2Mul dz dz) uz))
                       (z2Add (z2Neg (z2Scale 2 (z2Mul (z2Mul dz uz) dz))) (z2Neg (z2Mul (z2Mul dz uz) uz))) := by
        rw [z2_add_mul, z2_mul_add, z2_mul_add, z2_mul_scale, z2_neg_mul, z2_neg_mul, z2_mul_scale]
      have hdu : z2Mul (z2Add (z2Neg (z2Mul uz dz)) (z2Mul uz uz))
                       (z2Add (z2Scale 2 dz) uz) =
                 z2Add (z2Add (z2Neg (z2Scale 2 (z2Mul (z2Mul uz dz) dz))) (z2Neg (z2Mul (z2Mul uz dz) uz)))
                       (z2Add (z2Scale 2 (z2Mul (z2Mul uz uz) dz)) (z2Mul (z2Mul uz uz) uz)) := by
        rw [z2_add_mul, z2_mul_add, z2_mul_add, z2_neg_mul, z2_neg_mul, z2_mul_scale, z2_mul_scale]
      rw [hsq_du, z2_add_mul, hdd, hdu]
      have h1 : z2Mul (z2Mul dz uz) dz = z2Mul (z2Mul dz dz) uz := by
        rw [z2_mul_assoc, z2_mul_comm uz dz, ← z2_mul_assoc]
      have h2 : z2Mul (z2Mul uz dz) dz = z2Mul (z2Mul dz dz) uz := by
        rw [z2_mul_comm uz dz, h1]
      have h3 : z2Mul (z2Mul dz uz) uz = z2Mul (z2Mul uz uz) dz := by
        rw [z2_mul_assoc, z2_mul_comm dz (z2Mul uz uz)]
      have h4 : z2Mul (z2Mul uz dz) uz = z2Mul (z2Mul uz uz) dz := by
        rw [z2_mul_comm uz dz, h3]
      rw [h1, h2, h3, h4]
      let A := z2Mul (z2Mul dz dz) dz
      let B := z2Mul (z2Mul dz dz) uz
      let C := z2Mul (z2Mul uz uz) dz
      let D := z2Mul (z2Mul uz uz) uz
      change z2Add (z2Add (z2Add (z2Scale 2 A) B) (z2Add (z2Neg (z2Scale 2 B)) (z2Neg C)))
                   (z2Add (z2Add (z2Neg (z2Scale 2 B)) (z2Neg C)) (z2Add (z2Scale 2 C) D)) =
             z2Add (z2Sub (z2Scale 2 A) (z2Scale 3 B)) D
      rw [z2_scale_two B, z2_scale_two C, z2_scale_three B, z2_sub_eq_add_neg]
      repeat rw [z2_neg_add]
      have hc1 : ∀ X Y Z W : ZSqrt2,
          z2Add (z2Add (z2Add (z2Scale 2 X) Y) (z2Add (z2Add (z2Neg Y) (z2Neg Y)) (z2Neg Z)))
                (z2Add (z2Add (z2Add (z2Neg Y) (z2Neg Y)) (z2Neg Z)) (z2Add (z2Add Z Z) W)) =
          z2Add (z2Add (z2Scale 2 X) (z2Add (z2Neg Y) (z2Add (z2Neg Y) (z2Neg Y)))) W := by
        intro X Y Z W
        unfold z2Add z2Neg z2Scale
        let lhsP := PE.add (PE.add (PE.add (PE.mul (PE.c 2) (PE.v 0)) (PE.v 1))
                                   (PE.add (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1))) (PE.neg (PE.v 2))))
                           (PE.add (PE.add (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1))) (PE.neg (PE.v 2)))
                                   (PE.add (PE.add (PE.v 2) (PE.v 2)) (PE.v 3)))
        let rhsP := PE.add (PE.add (PE.mul (PE.c 2) (PE.v 0))
                                   (PE.add (PE.neg (PE.v 1)) (PE.add (PE.neg (PE.v 1)) (PE.neg (PE.v 1)))))
                           (PE.v 3)
        let envA : Nat → Int := fun k => match k with | 0 => X.a | 1 => Y.a | 2 => Z.a | _ => W.a
        let envB : Nat → Int := fun k => match k with | 0 => X.b | 1 => Y.b | 2 => Z.b | _ => W.b
        exact congr (congrArg ZSqrt2.mk (pe_eq_of_norm envA lhsP rhsP rfl))
                    (pe_eq_of_norm envB lhsP rhsP rfl)
      rw [hc1 A B C D]
      rw [z2_add_assoc (z2Neg B) (z2Neg B) (z2Neg B), z2_add_comm (z2Neg B) (z2Add (z2Neg B) (z2Neg B))]
    rw [hdiff, hrhs]
  have hsqrt2Z2 :
      z2Mul uz uz = z2Scale 2 (z2Mul dz dz) →
        kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz ∧
        z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) = z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz) := by
    intro hu2
    have hlin : kashiNumZ2 dz uz = z2Mul (z2Mul dz dz) uz := by
      unfold kashiNumZ2
      change z2Sub (z2Scale 3 (z2Mul (z2Mul dz dz) uz)) (z2Mul (z2Mul uz uz) uz) = z2Mul (z2Mul dz dz) uz
      rw [hu2, z2_scale_mul, z2_scale_three, z2_scale_two, z2_add_assoc, z2_add_sub_cancel]
    have hsq : z2Scale 2 (z2Mul (kashiNumZ2 dz uz) (kashiNumZ2 dz uz)) =
               z2Mul (kashiDenZ2 dz) (kashiDenZ2 dz) := by
      rw [hlin]
      have hzAssoc : ∀ x y : ZSqrt2, z2Mul (z2Mul x y) (z2Mul x y) = z2Mul (z2Mul x x) (z2Mul y y) := by
        intro x y
        rw [z2_mul_assoc, ← z2_mul_assoc y x y, z2_mul_comm y x, z2_mul_assoc x y y, ← z2_mul_assoc]
      rw [hzAssoc (z2Mul dz dz) uz, hu2, z2_mul_scale]
      unfold kashiDenZ2
      rw [z2_scale_mul, z2_mul_scale, hzAssoc (z2Mul dz dz) dz]
    exact ⟨hlin, hsq⟩
  have hfamEq :
      z2Mul { a := 0, b := d } { a := 0, b := d } =
        z2Scale 2 (z2Mul { a := d, b := 0 } { a := d, b := 0 }) := by
    unfold z2Mul z2Scale
    let env : Nat → Int := fun _ => d
    let vd := PE.v 0
    have ha : 0 * 0 + 2 * (d * d) = 2 * (d * d + 2 * (0 * 0)) :=
      pe_eq_of_norm env
        (PE.add (PE.mul (PE.c 0) (PE.c 0)) (PE.mul (PE.c 2) (PE.mul vd vd)))
        (PE.mul (PE.c 2) (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))))) rfl
    have hb : 0 * d + d * 0 = 2 * (d * 0 + 0 * d) :=
      pe_eq_of_norm env
        (PE.add (PE.mul (PE.c 0) vd) (PE.mul vd (PE.c 0)))
        (PE.mul (PE.c 2) (PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))) rfl
    exact congr (congrArg ZSqrt2.mk ha) hb
  have hfamPos :
      (0 : Int) < d →
        { a := 0, b := d } ≠ z2Zero ∧
        z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) ∧
        z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d })) := by
    intro hd
    have hnz : ({ a := 0, b := d } : ZSqrt2) ≠ z2Zero := by
      intro hz
      have hdb : d = 0 := congrArg ZSqrt2.b hz
      rw [hdb] at hd
      exact absurd (int_ofNat_le_ofNat_iff hd) (Nat.not_le_of_gt (Nat.zero_lt_succ 0))
    have hd2 : (0 : Int) < d * d := int_mul_pos hd hd
    have hd3 : (0 : Int) < d * d * d := int_mul_pos hd2 hd
    have hnum_eq : kashiNumZ2 { a := d, b := 0 } { a := 0, b := d } = { a := 0, b := d * d * d } := by
      unfold kashiNumZ2 z2Sub z2Mul z2Scale
      let env : Nat → Int := fun _ => d
      let vd := PE.v 0
      let d2 := (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))),
                 PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))
      let d2u := (PE.add (PE.mul d2.1 (PE.c 0)) (PE.mul (PE.c 2) (PE.mul d2.2 vd)),
                  PE.add (PE.mul d2.1 vd) (PE.mul d2.2 (PE.c 0)))
      let u2 := (PE.add (PE.mul (PE.c 0) (PE.c 0)) (PE.mul (PE.c 2) (PE.mul vd vd)),
                 PE.add (PE.mul (PE.c 0) vd) (PE.mul vd (PE.c 0)))
      let u3 := (PE.add (PE.mul u2.1 (PE.c 0)) (PE.mul (PE.c 2) (PE.mul u2.2 vd)),
                 PE.add (PE.mul u2.1 vd) (PE.mul u2.2 (PE.c 0)))
      have ha :
          3 * ((d * d + 2 * (0 * 0)) * 0 + 2 * ((d * 0 + 0 * d) * d)) -
            ((0 * 0 + 2 * (d * d)) * 0 + 2 * ((0 * d + d * 0) * d)) = 0 := by
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.mul (PE.c 3) d2u.1) u3.1) (PE.c 0) rfl
      have hb :
          3 * ((d * d + 2 * (0 * 0)) * d + (d * 0 + 0 * d) * 0) -
            ((0 * 0 + 2 * (d * d)) * d + (0 * d + d * 0) * 0) = d * d * d := by
        rw [int_sub_eq_add_neg]
        exact pe_eq_of_norm env (peSub (PE.mul (PE.c 3) d2u.2) u3.2) (PE.mul (PE.mul vd vd) vd) rfl
      exact congr (congrArg ZSqrt2.mk ha) hb
    have hden_eq : kashiDenZ2 { a := d, b := 0 } = { a := 2 * (d * d * d), b := 0 } := by
      unfold kashiDenZ2 z2Mul z2Scale
      let env : Nat → Int := fun _ => d
      let vd := PE.v 0
      let d2 := (PE.add (PE.mul vd vd) (PE.mul (PE.c 2) (PE.mul (PE.c 0) (PE.c 0))),
                 PE.add (PE.mul vd (PE.c 0)) (PE.mul (PE.c 0) vd))
      let d3 := (PE.add (PE.mul d2.1 vd) (PE.mul (PE.c 2) (PE.mul d2.2 (PE.c 0))),
                 PE.add (PE.mul d2.1 (PE.c 0)) (PE.mul d2.2 vd))
      have ha : 2 * ((d * d + 2 * (0 * 0)) * d + 2 * ((d * 0 + 0 * d) * 0)) = 2 * (d * d * d) :=
        pe_eq_of_norm env (PE.mul (PE.c 2) d3.1) (PE.mul (PE.c 2) (PE.mul (PE.mul vd vd) vd)) rfl
      have hb : 2 * ((d * d + 2 * (0 * 0)) * 0 + (d * 0 + 0 * d) * d) = 0 :=
        pe_eq_of_norm env (PE.mul (PE.c 2) d3.2) (PE.c 0) rfl
      exact congr (congrArg ZSqrt2.mk ha) hb
    have hnumPos : z2Pos (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) := by
      rw [hnum_eq]
      exact Or.inr (Or.inl ⟨int_le_refl 0, hd3⟩)
    have hdiff_eq :
        z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d }) =
          { a := 2 * (d * d * d), b := -(d * d * d) } := by
      rw [hden_eq, hnum_eq]
      unfold z2Sub
      rw [int_sub_zero]
      have h0 : (0 : Int) - d * d * d = -(d * d * d) := by
        rw [int_sub_eq_add_neg, int_zero_add]
      rw [h0]
    have hdiffPos :
        z2Pos (z2Sub (kashiDenZ2 { a := d, b := 0 }) (kashiNumZ2 { a := d, b := 0 } { a := 0, b := d })) := by
      rw [hdiff_eq]
      refine Or.inr (Or.inr (Or.inl ⟨int_mul_pos (by decide) hd3, int_neg_lt_zero_of_pos hd3, ?_⟩))
      have hgap :
          (2 * (d * d * d)) * (2 * (d * d * d)) -
            (2 * (-(d * d * d) * -(d * d * d)) + 1) =
          2 * ((d * d * d) * (d * d * d)) - 1 := by
        let env : Nat → Int := fun _ => d * d * d
        let vz := PE.v 0
        rw [int_sub_eq_add_neg, int_sub_eq_add_neg]
        exact pe_eq_of_norm env
          (peSub (PE.mul (PE.mul (PE.c 2) vz) (PE.mul (PE.c 2) vz))
                 (PE.add (PE.mul (PE.c 2) (PE.mul (PE.neg vz) (PE.neg vz))) (PE.c 1)))
          (peSub (PE.mul (PE.c 2) (PE.mul vz vz)) (PE.c 1)) rfl
      have h1 : (1 : Int) ≤ 2 * ((d * d * d) * (d * d * d)) :=
        int_mul_pos (by decide) (int_mul_pos hd3 hd3)
      apply int_le_of_sub_nonneg
      rw [hgap]
      exact int_sub_nonneg_of_le h1
    exact ⟨hnz, hnumPos, hdiffPos⟩
  have hbr :
      (1414213 : Int) * 1414213 ≤ 2 * 1000000000000 ∧
      2 * (1000000000000 : Int) < 1414214 * 1414214 ∧
      7 * (2 * (1000000000000000000 : Int)) <
        10 * (3 * 1000000000000 * 1414213 - 1414213 * 1414213 * 1414213) ∧
      100 * (3 * (1000000000000 : Int) * 1414213 - 1414213 * 1414213 * 1414213) <
        71 * (2 * 1000000000000000000) := by
    decide
  exact ⟨hhorner, hfac, hbound, hwit0, hfacZ2, hsqrt2Z2, hfamEq, hfamPos, hbr⟩

-- 4.3 Al-Samaw'al Pyramidal Sum-of-Squares & Upper-Triangular Back-Substitution Uniqueness
def sumSq : Nat → Nat
  | 0 => 0
  | k + 1 => sumSq k + (k + 1) * (k + 1)

def upperTri3Vec (u00 u01 u02 u11 u12 u22 : Int) (v : Vec3) : Vec3 :=
  { v0 := u00 * v.v0 + u01 * v.v1 + u02 * v.v2
    v1 := u11 * v.v1 + u12 * v.v2
    v2 := u22 * v.v2 }

-- Theorem 24
theorem samawal_pyramidal_sum_and_triangular_backsub_unique
    (n : Nat) (u00 u01 u02 u11 u12 u22 : Int) (x y : Vec3) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) ∧
    sumSq 10 = 385 ∧
    (u00 ≠ 0 → u11 ≠ 0 → u22 ≠ 0 →
      upperTri3Vec u00 u01 u02 u11 u12 u22 x = upperTri3Vec u00 u01 u02 u11 u12 u22 y →
      x = y) := by
  have hpyr : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold sumSq
      rw [Nat.mul_add, ih]
      have h1 : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
                (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
        rw [Nat.mul_comm k (k + 1), nat_mul_assoc (k + 1) k (2 * k + 1),
            nat_mul_left_comm 6 (k + 1) (k + 1), ← Nat.mul_add]
      have h2 : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * (k + 1) + 1) := by
        have hInt :
            Int.ofNat (k * (2 * k + 1) + 6 * (k + 1)) =
              Int.ofNat ((k + 2) * (2 * (k + 1) + 1)) := by
          let env : Nat → Int := fun _ => Int.ofNat k
          let vk := PE.v 0
          let lhs := PE.add (PE.mul vk (PE.add (PE.mul (PE.c 2) vk) (PE.c 1)))
                            (PE.mul (PE.c 6) (PE.add vk (PE.c 1)))
          let rhs := PE.mul (PE.add vk (PE.c 2))
                            (PE.add (PE.mul (PE.c 2) (PE.add vk (PE.c 1))) (PE.c 1))
          exact pe_eq_of_norm env lhs rhs rfl
        exact Int.ofNat.inj hInt
      rw [h1, h2, ← nat_mul_assoc]
  have huniq :
      u00 ≠ 0 → u11 ≠ 0 → u22 ≠ 0 →
        upperTri3Vec u00 u01 u02 u11 u12 u22 x = upperTri3Vec u00 u01 u02 u11 u12 u22 y →
        x = y := by
    intro h0 h1 h2 heq
    have hv2 : u22 * x.v2 = u22 * y.v2 := congrArg Vec3.v2 heq
    have hx2 : x.v2 = y.v2 := int_mul_left_cancel h2 hv2
    have hv1 : u11 * x.v1 + u12 * x.v2 = u11 * y.v1 + u12 * y.v2 := congrArg Vec3.v1 heq
    rw [hx2] at hv1
    have hv1' : u11 * x.v1 = u11 * y.v1 := by
      have hcomm : u12 * y.v2 + u11 * x.v1 = u12 * y.v2 + u11 * y.v1 := by
        rw [int_add_comm, int_add_comm (u12 * y.v2) (u11 * y.v1)]; exact hv1
      exact int_add_left_cancel hcomm
    have hx1 : x.v1 = y.v1 := int_mul_left_cancel h1 hv1'
    have hv0 : u00 * x.v0 + u01 * x.v1 + u02 * x.v2 = u00 * y.v0 + u01 * y.v1 + u02 * y.v2 :=
      congrArg Vec3.v0 heq
    rw [hx1, hx2] at hv0
    have hv0' : u00 * x.v0 + u01 * y.v1 = u00 * y.v0 + u01 * y.v1 := by
      have hcomm : u02 * y.v2 + (u00 * x.v0 + u01 * y.v1) = u02 * y.v2 + (u00 * y.v0 + u01 * y.v1) := by
        rw [int_add_comm, int_add_comm (u02 * y.v2) (u00 * y.v0 + u01 * y.v1)]; exact hv0
      exact int_add_left_cancel hcomm
    have hv0'' : u00 * x.v0 = u00 * y.v0 := by
      have hcomm : u01 * y.v1 + u00 * x.v0 = u01 * y.v1 + u00 * y.v0 := by
        rw [int_add_comm, int_add_comm (u01 * y.v1) (u00 * y.v0)]; exact hv0'
      exact int_add_left_cancel hcomm
    have hx0 : x.v0 = y.v0 := int_mul_left_cancel h0 hv0''
    cases x with
    | mk a0 a1 a2 =>
      cases y with
      | mk b0 b1 b2 =>
        exact congr (congr (congrArg Vec3.mk hx0) hx1) hx2
  exact ⟨hpyr, rfl, huniq⟩

end EchelonDelsarteSchur
