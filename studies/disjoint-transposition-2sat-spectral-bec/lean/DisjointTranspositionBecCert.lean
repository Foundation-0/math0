prelude
import Init.Core
import Init.NotationExtra
import Init.BinderPredicates
import Init.Tactics
import Init.RCases
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.Notation

/-
  DisjointTranspositionBecCert

  Pure `Init` Lean 4.36.0 development (`prelude` + targeted `Init.*`
  submodules only: no Mathlib, no Std, no Batteries), zero `sorry`, zero
  `axiom`, zero `native_decide`, zero `omega`, zero `grind`, zero `simp`,
  and zero axiom dependencies on every theorem (`#print axioms` reports
  `[]` — not even `propext`, `Quot.sound`, or `Classical.choice`).

  Contents (all computations and proofs are exact over `Nat`, `Int`, `Bool`):
  1. Disjoint-transposition 2-SAT dichotomy & implication certificates:
     - `evalLit_neg`, `clauseHolds_swap`, `clause_force`
     - `implPath_truth`, `unsat_of_impl_cycle_universal`, `unsat_of_impl_cycle`
     - `collision_sound_complete_universal` (for all `k : Nat` and `a : List Bool`),
       plus concrete `collision3_sound_complete`, `collision4_sound_complete`
     - `odd_cycle_paths`, `odd_cycle_unsat_cert`, `c8_anchor_unsat`, `c8_anchor_sat`
  2. Hall deletion threshold on K_{d,2d} vs sharp boundary at q = 2d - 1:
     - `hall_threshold`, `hall_of_big_rows`, `hall_campaign_complete` (for all `d`, `dele`)
     - `boundary_witness_valid_universal` and `boundary_hall_fails_universal` (for all `d ≥ 1`)
     - concrete `boundary_hall_fails_d1..d4`, `boundary_conditions`,
       `campaign_pattern_counts`, `hall_campaign_all_patterns`,
       `hall_campaign_d1_exhaustive`, `hall_campaign_d2_exhaustive`
  3. Irreducible 3-way conflicts via Schaefer/Post majority closure:
     - `twocnf_maj3_closed` and `no_2cnf_of_maj3_violation` (for all 2-CNF `cls`)
     - `even_proj_full`, `even_maj_violation`, `even_no_2cnf`
     - `onehot_maj_violation`, `onehot_no_2cnf`
     - `six_proj_full`, `six_maj_violation`, `six_no_2cnf`
  4. Centered adjacency, trace identity, Paley(13) universal SOS spectral bound,
     and full invertible eigenbases:
     - `trace_centered_identity`, `centered_rowsum_zero` (universal)
     - `trace_paley13`, `trace_circ12`, `trace_circ8`, `trace_lift8`, `trace_lift12`, `trace_circ11`
     - `paley13_matrix_minpoly` (`M^2 + 13 M = 507 I - 39 J`), `paley_minpoly_cert`, `paley_zero_eigen`
     - `paley13_sos_identity`, `paley13_spectral_criterion_universal`
       (universally `3 * ||M v||^2 ≤ 16 * 169 * ||v||^2` and `< 25 * 169 * ||v||^2` on `1^⊥`),
       `paley13_rayleigh_lower_witness` (`||M u||^2 / (169 ||u||^2) > 53/10`)
     - `linear_indep_of_right_inv`, `lift8_eigen_basis_complete`, `lift12_eigen_basis_complete`
  5. BEC hosts and universal clique-lift obstructions:
     - `hosts_valid_and_bec_boundaries` (actual matrix simple/symmetric/regular + BEC checks)
     - `lift_obstruction` (`∀ b ≥ 2, (b - 1)^2 < b^2`)
     - `clique_lift_eigen_obstruction_universal` (`∀ m ≥ 2, b ≥ 2`, exact eigenvalue `b` on `1^⊥`)
     - `clique_lift_discrepancy_tight_universal` (`∀ m ≥ 2, b ≥ 1`, exact EML equality on clique 0)
     - `lift8_top_eigenvalue`, `lift12_top_eigenvalue`,
       `disc_eq_lift8_same_clique`, `disc_eq_lift8_cross_clique`
-/

namespace DTBEC

-- ============================================================================
-- Section 0: Pure-Init Zero-Axiom Nat, Int, Bool, and List Foundations
-- ============================================================================

private theorem ite_pos {α : Sort u} {c : Prop} [d : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hc => exact absurd h hc

private theorem ite_neg {α : Sort u} {c : Prop} [d : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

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
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b,
        ← Nat.add_assoc (a * k) a (b * k + b)]

private theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc, Nat.mul_comm a b, nat_mul_assoc]

private theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih => change ((a + 1) + k) + 1 = ((a + k) + 1) + 1; rw [ih]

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
    rw [nat_succ_add, Nat.succ_sub_succ]
    exact ih

private theorem nat_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm a b, nat_add_sub_cancel_left]

private theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  rw [hk, nat_add_sub_cancel_left]

private theorem nat_sub_add_of_le {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  rw [Nat.add_comm, nat_add_sub_of_le h]

private theorem nat_le_trans {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases nat_exists_add_of_le hab with ⟨k1, rfl⟩
  rcases nat_exists_add_of_le hbc with ⟨k2, rfl⟩
  rw [Nat.add_assoc]
  exact Nat.le_add_right a (k1 + k2)

private theorem nat_not_succ_le_self (k : Nat) : ¬ (k + 1 ≤ k) := by
  induction k with
  | zero => intro h; exact Nat.not_lt_zero 0 h
  | succ k ih => intro h; exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_not_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ (a < b) := by
  intro hlt
  exact nat_not_succ_le_self a (nat_le_trans hlt h)

private theorem nat_lt_of_not_le {a b : Nat} (h : ¬ (b ≤ a)) : a < b := by
  rcases Nat.le_total b a with hba | hab
  · exact absurd hba h
  · cases hab with
    | refl => exact absurd (Nat.le_refl a) h
    | step hle => exact Nat.succ_le_succ hle

private theorem nat_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  nat_le_trans (Nat.le_add_right a 1) h

private theorem nat_lt_of_le_of_lt {a b c : Nat} (hab : a ≤ b) (hbc : b < c) : a < c :=
  nat_le_trans (Nat.succ_le_succ hab) hbc

private theorem nat_lt_of_lt_of_le {a b c : Nat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  nat_le_trans hab hbc

private theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [Nat.add_assoc, Nat.add_comm k c, ← Nat.add_assoc]
  exact Nat.le_add_right (a + c) k

private theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_le_add_right h c

private theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

private theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  change a + c + 1 ≤ b + c
  rw [← nat_succ_add]
  exact nat_add_le_add_right h c

private theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_lt_add_right h c

private theorem nat_le_sub_of_add_le {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c := by
  have h1 : a + c ≤ (b - c) + c := by
    have hcb : c ≤ b := nat_le_trans (by rw [Nat.add_comm]; exact Nat.le_add_right c a) h
    rw [nat_sub_add_of_le hcb]
    exact h
  exact nat_le_of_add_le_add_right h1

private theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [nat_add_mul]
  exact Nat.le_add_right (a * c) (k * c)

private theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nat_mul_le_mul_right h c

private theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nat_exists_add_of_le ha with ⟨ka, hka⟩
  rcases nat_exists_add_of_le hb with ⟨kb, hkb⟩
  have ha' : a = ka + 1 := by rw [hka, Nat.add_comm]
  have hb' : b = kb + 1 := by rw [hkb, Nat.add_comm]
  rw [ha', hb', Nat.mul_add, Nat.mul_one]
  exact Nat.zero_lt_succ _

private theorem nat_eq_of_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases nat_exists_add_of_le h1 with ⟨k1, hk1⟩
  rcases nat_exists_add_of_le h2 with ⟨k2, hk2⟩
  cases k1 with
  | zero => exact hk1.symm
  | succ m =>
    exfalso
    have h3 : b + 1 ≤ b := by
      have : a + (m + 1) ≤ a + 0 := by rw [← hk1]; exact h2
      have : m + 1 ≤ 0 := by
        rw [Nat.add_comm a (m + 1), Nat.add_comm a 0] at this
        exact nat_le_of_add_le_add_right this
      exact Nat.not_lt_zero m this |> False.elim
    exact nat_not_succ_le_self b h3

private theorem nat_lt_or_eq_or_gt (a b : Nat) : a < b ∨ a = b ∨ b < a := by
  rcases Nat.le_total a b with hab | hba
  · cases hab with
    | refl => exact Or.inr (Or.inl rfl)
    | step h => exact Or.inl (Nat.succ_le_succ h)
  · cases hba with
    | refl => exact Or.inr (Or.inl rfl)
    | step h => exact Or.inr (Or.inr (Nat.succ_le_succ h))

private theorem nat_lt_succ_elim {a b : Nat} (h : a < b + 1) : a = b ∨ a < b := by
  rcases nat_lt_or_eq_or_gt a b with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact absurd (nat_le_trans (Nat.succ_le_succ hgt) h) (nat_not_succ_le_self (b + 1))

private theorem nat_le_of_not_lt {a b : Nat} (h : ¬ (a < b)) : b ≤ a := by
  rcases nat_lt_or_eq_or_gt a b with hlt | heq | hgt
  · exact absurd hlt h
  · rw [heq]; exact Nat.le_refl b
  · exact nat_le_of_lt hgt

private theorem nat_min_self (a : Nat) : min a a = a := by
  change (if a ≤ a then a else a) = a
  exact ite_pos (Nat.le_refl a)

private theorem nat_min_succ_succ (a b : Nat) : min (a + 1) (b + 1) = min a b + 1 := by
  change (if a + 1 ≤ b + 1 then a + 1 else b + 1) = (if a ≤ b then a else b) + 1
  rcases nat_lt_or_eq_or_gt a b with hlt | heq | hgt
  · have hab := nat_le_of_lt hlt
    rw [ite_pos (Nat.succ_le_succ hab), ite_pos hab]
  · rw [heq, ite_pos (Nat.le_refl _), ite_pos (Nat.le_refl _)]
  · have hnab : ¬ (a ≤ b) := fun h => nat_not_succ_le_self b (nat_le_trans hgt h)
    have hnsab : ¬ (a + 1 ≤ b + 1) := fun h => hnab (Nat.le_of_succ_le_succ h)
    rw [ite_neg hnsab, ite_neg hnab]

-- Pair-based Int Ring & Order Algebra (Zero Axioms)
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
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), nat_add_left_comm 1 k2 1,
      Nat.add_assoc, Nat.add_assoc]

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
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_add,
      Nat.add_comm, Nat.add_comm (toPair x).2]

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
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg,
      ofPair_neg, ofPair_neg, ofPair_add]

private theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

private theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = ofPair 0 n := by
  cases n <;> rfl

private theorem int_neg_ofNat (n : Nat) : -(Int.ofNat n) = ofPair 0 n := by
  rw [← ofPair_zero_right n, ofPair_neg]

private theorem int_neg_zero : -(0 : Int) = (0 : Int) := rfl

private theorem int_zero_mul (x : Int) : (0 : Int) * x = (0 : Int) := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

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

private theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := by
  rw [int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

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
          have heq : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
          rw [heq] at hp
          exact Nat.not_lt_zero 0 hp
      | negSucc n' =>
        exfalso
        change Int.negOfNat ((m' + 1) * (n' + 1)) = 0 at h
        have hp : 0 < (m' + 1) * (n' + 1) := nat_mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n')
        rcases nat_exists_add_of_le hp with ⟨k, hk⟩
        have hpos : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hpos] at h
        exact Int.noConfusion h
  | negSucc m' =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n' =>
        exfalso
        change Int.negOfNat ((m' + 1) * (n' + 1)) = 0 at h
        have hp : 0 < (m' + 1) * (n' + 1) := nat_mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n')
        rcases nat_exists_add_of_le hp with ⟨k, hk⟩
        have hpos : (m' + 1) * (n' + 1) = k + 1 := by rw [hk, Nat.add_comm]
        rw [hpos] at h
        exact Int.noConfusion h
    | negSucc n' =>
      exfalso
      change Int.ofNat ((m' + 1) * (n' + 1)) = 0 at h
      have hp : 0 < (m' + 1) * (n' + 1) := nat_mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n')
      have heq : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj h
      rw [heq] at hp
      exact Nat.not_lt_zero 0 hp

-- Int Order (Zero Axioms)
private theorem int_nonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  change Int.NonNeg (Int.ofNat n - 0)
  rw [int_sub_zero]
  exact Int.NonNeg.mk n

private theorem int_nonneg_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  change Int.NonNeg (a - 0) at ha
  change Int.NonNeg (b - 0) at hb
  rw [int_sub_zero] at ha hb
  cases ha with
  | mk na =>
    cases hb with
    | mk nb =>
      change Int.NonNeg (Int.ofNat na + Int.ofNat nb - 0)
      rw [int_sub_zero]
      exact Int.NonNeg.mk (na + nb)

private theorem int_nonneg_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  change Int.NonNeg (a - 0) at ha
  change Int.NonNeg (b - 0) at hb
  rw [int_sub_zero] at ha hb
  cases ha with
  | mk na =>
    cases hb with
    | mk nb =>
      change Int.NonNeg (Int.ofNat na * Int.ofNat nb - 0)
      rw [int_sub_zero]
      exact Int.NonNeg.mk (na * nb)

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n => exact int_nonneg_ofNat (n * n)
  | negSucc n => exact int_nonneg_ofNat ((n + 1) * (n + 1))

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  rw [int_sub_zero] at h
  exact h

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  rw [int_sub_zero]
  exact h

private theorem int_le_of_add_nonneg {a b c : Int} (heq : a + c = b) (hc : 0 ≤ c) : a ≤ b := by
  apply int_le_of_sub_nonneg
  rw [← heq, int_sub_eq_add_neg, int_add_comm a c, int_add_assoc, int_add_right_neg, int_add_zero]
  exact hc

private theorem int_nonneg_elim {x : Int} (h : Int.NonNeg x) : ∃ n : Nat, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

private theorem int_ofNat_succ_sub_one (k : Nat) : Int.ofNat (k + 1) - (0 + 1) = Int.ofNat k := by
  change Int.subNatNat (k + 1) 1 = Int.ofNat k
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.zero_sub]
  rfl

private theorem int_zero_lt_ofNat_succ (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  change Int.NonNeg (Int.ofNat (k + 1) - (0 + 1))
  rw [int_ofNat_succ_sub_one]
  exact Int.NonNeg.mk k

private theorem int_pos_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases int_nonneg_elim ha with ⟨na, hna⟩
  rcases int_nonneg_elim hb with ⟨nb, hnb⟩
  have ha' : a = Int.ofNat (na + 1) := by
    have := congrArg (· + 1) hna
    rw [int_zero_add, int_sub_add_cancel] at this
    exact this
  have hb' : b = Int.ofNat (nb + 1) := by
    have := congrArg (· + 1) hnb
    rw [int_zero_add, int_sub_add_cancel] at this
    exact this
  rw [ha', hb']
  have hmul : Int.ofNat (na + 1) * Int.ofNat (nb + 1) = Int.ofNat ((na + 1) * (nb + 1)) := rfl
  rw [hmul]
  have hp : 0 < (na + 1) * (nb + 1) := nat_mul_pos (Nat.zero_lt_succ na) (Nat.zero_lt_succ nb)
  rcases nat_exists_add_of_le hp with ⟨t, ht⟩
  have ht' : (na + 1) * (nb + 1) = t + 1 := by rw [ht, Nat.add_comm]
  rw [ht']
  exact int_zero_lt_ofNat_succ t

private theorem int_pos_of_nonneg_add_pos {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  change Int.NonNeg (a - (0 + 1)) at ha
  change Int.NonNeg (b - 0) at hb
  rw [int_sub_zero] at hb
  rcases int_nonneg_elim ha with ⟨na, hna⟩
  rcases int_nonneg_elim hb with ⟨nb, hnb⟩
  change Int.NonNeg ((a + b) - (0 + 1))
  have h1 : (a + b) - (0 + 1) = (a - (0 + 1)) + b := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_assoc, int_add_comm b _, ← int_add_assoc]
  rw [h1, hna, hnb]
  exact Int.NonNeg.mk (na + nb)

private theorem int_lt_of_add_pos {a b c : Int} (heq : a + c = b) (hc : 0 < c) : a < b := by
  change Int.NonNeg (b - (a + 1))
  have h1 : b - (a + 1) = c - (0 + 1) := by
    rw [← heq, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_zero_add]
    rw [int_add_comm a c, int_add_assoc c a _, ← int_add_assoc a (-a) (-1),
        int_add_right_neg, int_zero_add]
  rw [h1]
  exact hc

private theorem int_lt_of_mul_pos_lt {k a b : Int} (hk : 0 < k) (h : k * a < k * b) : a < b := by
  change Int.NonNeg (k * b - (k * a + 1)) at h
  change Int.NonNeg (k - (0 + 1)) at hk
  cases hba : b - a with
  | ofNat n =>
    cases n with
    | zero =>
      exfalso
      have h0 : k * (b - a) = 0 := by rw [hba]; exact int_mul_zero k
      rw [int_mul_sub] at h0
      have hsub0 : k * b + -(k * a) = 0 := by rw [← int_sub_eq_add_neg]; exact h0
      have h1 : k * b - (k * a + 1) = -1 := by
        rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, hsub0, int_zero_add]
      rw [h1] at h
      rcases int_nonneg_elim h with ⟨m, hm⟩
      exact Int.noConfusion hm
    | succ m =>
      change Int.NonNeg (b - (a + 1))
      have h1 : b - (a + 1) = (b - a) - 1 := by
        rw [int_sub_eq_add_neg, int_neg_add, ← int_add_assoc, ← int_sub_eq_add_neg,
            ← int_sub_eq_add_neg]
      rw [h1, hba]
      change Int.NonNeg (Int.ofNat (m + 1) - (0 + 1))
      rw [int_ofNat_succ_sub_one]
      exact Int.NonNeg.mk m
  | negSucc m =>
    exfalso
    rcases int_nonneg_elim hk with ⟨nk, hnk⟩
    have hkpos : k = Int.ofNat (nk + 1) := by
      have := congrArg (· + 1) hnk
      rw [int_zero_add, int_sub_add_cancel] at this
      exact this
    have hneg : k * (b - a) = Int.negOfNat ((nk + 1) * (m + 1)) := by
      rw [hkpos, hba]; rfl
    have h2 : k * b - (k * a + 1) = k * (b - a) + -1 := by
      rw [int_mul_sub, int_sub_eq_add_neg (k * b) (k * a + 1), int_neg_add (k * a) 1,
          ← int_add_assoc, ← int_sub_eq_add_neg (k * b) (k * a)]
    rw [h2, hneg] at h
    have hp : 0 < (nk + 1) * (m + 1) := nat_mul_pos (Nat.zero_lt_succ nk) (Nat.zero_lt_succ m)
    rcases nat_exists_add_of_le hp with ⟨t, ht⟩
    have hpos : (nk + 1) * (m + 1) = t + 1 := by rw [ht, Nat.add_comm]
    rw [hpos] at h
    rcases int_nonneg_elim h with ⟨z, hz⟩
    exact Int.noConfusion hz

private theorem int_ofNat_add (a b : Nat) :
    Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_sub_of_le {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  rcases nat_exists_add_of_le h with ⟨k, rfl⟩
  rw [nat_add_sub_cancel_left, int_ofNat_add, int_sub_eq_add_neg,
      int_add_comm (Int.ofNat b) (Int.ofNat k), int_add_assoc,
      int_add_right_neg, int_add_zero]

-- Zero-axiom Bool & Decidable helpers
private theorem dec_elim {p : Prop} [d : Decidable p] (h : decide p = true) : p := by
  cases d with
  | isTrue hp => exact hp
  | isFalse _ => cases h

private theorem dec_intro {p : Prop} [d : Decidable p] (hp : p) : decide p = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem dec_false_intro {p : Prop} [d : Decidable p] (hnp : ¬ p) : decide p = false := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
    cases b with
    | true => exact Or.inr rfl
    | false => cases h

private theorem bool_or_intro_left {a b : Bool} (ha : a = true) : (a || b) = true := by
  rw [ha]; rfl

private theorem bool_or_intro_right {a b : Bool} (hb : b = true) : (a || b) = true := by
  rw [hb]; cases a <;> rfl

private theorem bool_not_not (b : Bool) : (!(!b)) = b := by
  cases b <;> rfl

private theorem bool_not_eq_true_elim {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem bool_eq_true_of_not_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

private theorem nat_beq_elim {a b : Nat} (h : (a == b) = true) : a = b :=
  dec_elim h

private theorem nat_beq_intro {a b : Nat} (h : a = b) : (a == b) = true := by
  rw [h]; exact dec_intro rfl

private theorem nat_beq_false_intro {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  dec_false_intro h

def getAt {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: r, n + 1, d => getAt r n d

def eqI (a b : Int) : Bool :=
  match a with
  | Int.ofNat m =>
    match b with
    | Int.ofNat n => Nat.beq m n
    | Int.negSucc _ => false
  | Int.negSucc m =>
    match b with
    | Int.ofNat _ => false
    | Int.negSucc n => Nat.beq m n

private theorem eqI_refl (a : Int) : eqI a a = true := by
  cases a with
  | ofNat _ => exact nat_beq_intro rfl
  | negSucc _ => exact nat_beq_intro rfl

private theorem eqI_elim {a b : Int} (h : eqI a b = true) : a = b := by
  cases a with
  | ofNat _ =>
    cases b with
    | ofNat _ => exact congrArg Int.ofNat (nat_beq_elim h)
    | negSucc _ => cases h
  | negSucc _ =>
    cases b with
    | ofNat _ => cases h
    | negSucc _ => exact congrArg Int.negSucc (nat_beq_elim h)

def eqLI : List Int → List Int → Bool
  | [] => fun s =>
    match s with
    | [] => true
    | _ :: _ => false
  | a :: r => fun s =>
    match s with
    | [] => false
    | b :: s' => eqI a b && eqLI r s'

private theorem eqLI_refl (l : List Int) : eqLI l l = true := by
  induction l with
  | nil => rfl
  | cons a r ih => exact bool_and_intro (eqI_refl a) ih

def eqLLI : List (List Int) → List (List Int) → Bool
  | [] => fun s =>
    match s with
    | [] => true
    | _ :: _ => false
  | a :: r => fun s =>
    match s with
    | [] => false
    | b :: s' => eqLI a b && eqLLI r s'

private theorem eqLI_elim {l s : List Int} (h : eqLI l s = true) : l = s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons _ _ => cases h
  | cons a r ih =>
    cases s with
    | nil => cases h
    | cons b s' =>
      have ⟨hab, hrs⟩ := bool_and_elim h
      rw [eqI_elim hab, ih hrs]

private theorem eqLLI_elim {l s : List (List Int)} (h : eqLLI l s = true) : l = s := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons _ _ => cases h
  | cons a r ih =>
    cases s with
    | nil => cases h
    | cons b s' =>
      have ⟨hab, hrs⟩ := bool_and_elim h
      rw [eqLI_elim hab, ih hrs]

def eqB (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => !b

def eqB2 (a b : Bool × Bool) : Bool := eqB a.1 b.1 && eqB a.2 b.2

def memBy {α : Type} (eq : α → α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys => eq x y || memBy eq x ys

-- Zero-axiom List helpers
private theorem list_append_nil {α : Type} (l : List α) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg (a :: ·) ih

private theorem list_append_assoc {α : Type} (l₁ l₂ l₃ : List α) :
    (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons a r ih => exact congrArg (a :: ·) ih

private theorem list_map_append {α β : Type} (f : α → β) (l₁ l₂ : List α) :
    (l₁ ++ l₂).map f = l₁.map f ++ l₂.map f := by
  induction l₁ with
  | nil => rfl
  | cons a r ih => exact congrArg (f a :: ·) ih

private theorem list_map_map {α β γ : Type} (g : β → γ) (f : α → β) (l : List α) :
    (l.map f).map g = l.map (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg (g (f a) :: ·) ih

private theorem list_map_id {α : Type} (l : List α) : l.map (fun x => x) = l := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg (a :: ·) ih

private theorem list_map_congr {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have ha : f a = g a := h a (List.Mem.head r)
    have hr : r.map f = r.map g := ih (fun x hx => h x (List.Mem.tail a hx))
    change f a :: r.map f = g a :: r.map g
    rw [ha, hr]

private theorem list_length_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem list_length_append {α : Type} (l₁ l₂ : List α) :
    (l₁ ++ l₂).length = l₁.length + l₂.length := by
  induction l₁ with
  | nil => change l₂.length = 0 + l₂.length; rw [Nat.zero_add]
  | cons _ r ih =>
    change (r ++ l₂).length + 1 = (r.length + 1) + l₂.length
    rw [ih, nat_succ_add]

private theorem list_length_replicate {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem list_getD_replicate_of_lt {α : Type} (n j : Nat) (x d : α) (h : j < n) :
    (getAt (List.replicate n x) j d) = x := by
  induction n generalizing j with
  | zero => exact absurd h (Nat.not_lt_zero j)
  | succ t iht =>
    cases j with
    | zero => rfl
    | succ j' => exact iht j' (Nat.le_of_succ_le_succ h)

private theorem list_length_zip {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁.zip l₂).length = min l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    change 0 = (if 0 ≤ l₂.length then 0 else l₂.length)
    cases (inferInstance : Decidable (0 ≤ l₂.length)) with
    | isTrue _ => rfl
    | isFalse h => exact absurd (Nat.zero_le _) h
  | cons a r ih =>
    cases l₂ with
    | nil =>
      change 0 = (if r.length + 1 ≤ 0 then r.length + 1 else 0)
      cases (inferInstance : Decidable (r.length + 1 ≤ 0)) with
      | isTrue h => exact absurd h (Nat.not_lt_zero _)
      | isFalse _ => rfl
    | cons b s =>
      change (r.zip s).length + 1 = min (r.length + 1) (s.length + 1)
      rw [ih s, nat_min_succ_succ]

private theorem list_length_zipWith {α β γ : Type} (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) :
    (l₁.zipWith f l₂).length = min l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    change 0 = (if 0 ≤ l₂.length then 0 else l₂.length)
    cases (inferInstance : Decidable (0 ≤ l₂.length)) with
    | isTrue _ => rfl
    | isFalse h => exact absurd (Nat.zero_le _) h
  | cons a r ih =>
    cases l₂ with
    | nil =>
      change 0 = (if r.length + 1 ≤ 0 then r.length + 1 else 0)
      cases (inferInstance : Decidable (r.length + 1 ≤ 0)) with
      | isTrue h => exact absurd h (Nat.not_lt_zero _)
      | isFalse _ => rfl
    | cons b s =>
      change (r.zipWith f s).length + 1 = min (r.length + 1) (s.length + 1)
      rw [ih s, nat_min_succ_succ]

private theorem list_zipWith_self {α β : Type} (l : List α) (f : α → α → β) :
    l.zipWith f l = l.map (fun x => f x x) := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg (f a a :: ·) ih

private theorem list_zip_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map (fun x => (f x, g x)) := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg ((f a, g a) :: ·) ih

private theorem list_mem_map_intro {α β : Type} (f : α → β) {l : List α} {x : α}
    (hx : x ∈ l) : f x ∈ l.map f := by
  induction hx with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem list_mem_map_elim {α β : Type} {f : α → β} {l : List α} {y : β}
    (hy : y ∈ l.map f) : ∃ x, x ∈ l ∧ f x = y := by
  induction l with
  | nil => cases hy
  | cons a r ih =>
    cases hy with
    | head => exact ⟨a, List.Mem.head r, rfl⟩
    | tail _ hm =>
      rcases ih hm with ⟨x, hx, hfx⟩
      exact ⟨x, List.Mem.tail a hx, hfx⟩

private theorem list_mem_append_left {α : Type} {l₁ : List α} (l₂ : List α) {x : α}
    (hx : x ∈ l₁) : x ∈ l₁ ++ l₂ := by
  induction hx with
  | head _ => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem list_mem_append_right {α : Type} (l₁ : List α) {l₂ : List α} {x : α}
    (hx : x ∈ l₂) : x ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => exact hx
  | cons a _ ih => exact List.Mem.tail a ih

private theorem list_mem_append_elim {α : Type} {l₁ l₂ : List α} {x : α}
    (hx : x ∈ l₁ ++ l₂) : x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => exact Or.inr hx
  | cons a r ih =>
    cases hx with
    | head => exact Or.inl (List.Mem.head r)
    | tail _ hm =>
      cases ih hm with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h2 => exact Or.inr h2

def flatMapL {α β : Type} : List α → (α → List β) → List β
  | [], _ => []
  | a :: r, f => f a ++ flatMapL r f

private theorem list_mem_flatMap_intro {α β : Type} {f : α → List β} {l : List α}
    {a : α} {b : β} (ha : a ∈ l) (hb : b ∈ f a) : b ∈ flatMapL l f := by
  induction ha with
  | head r => exact list_mem_append_left (flatMapL r f) hb
  | tail x _ ih => exact list_mem_append_right (f x) ih

private theorem list_mem_flatMap_elim {α β : Type} {f : α → List β} {l : List α} {b : β}
    (hb : b ∈ flatMapL l f) : ∃ a, a ∈ l ∧ b ∈ f a := by
  induction l with
  | nil => cases hb
  | cons a r ih =>
    cases list_mem_append_elim hb with
    | inl hfa => exact ⟨a, List.Mem.head r, hfa⟩
    | inr hrest =>
      rcases ih hrest with ⟨x, hx, hfx⟩
      exact ⟨x, List.Mem.tail a hx, hfx⟩

private theorem list_all_true_elim {α : Type} {p : α → Bool} {l : List α}
    (h : l.all p = true) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a r ih =>
    have h' := bool_and_elim h
    intro x hx
    cases hx with
    | head => exact h'.1
    | tail _ hm => exact ih h'.2 x hm

private theorem list_all_true_intro {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.all p = true := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    exact bool_and_intro (h a (List.Mem.head r)) (ih (fun x hx => h x (List.Mem.tail a hx)))

private theorem list_all_false_of_witness {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hpx : p x = false) : l.all p = false := by
  cases h : l.all p with
  | false => rfl
  | true =>
    have ht : p x = true := list_all_true_elim h x hx
    rw [hpx] at ht
    cases ht

private theorem list_any_true_elim {α : Type} {p : α → Bool} {l : List α}
    (h : l.any p = true) : ∃ x, x ∈ l ∧ p x = true := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    cases bool_or_elim h with
    | inl ha => exact ⟨a, List.Mem.head r, ha⟩
    | inr hr =>
      rcases ih hr with ⟨x, hx, hpx⟩
      exact ⟨x, List.Mem.tail a hx, hpx⟩

private theorem list_any_true_intro {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hpx : p x = true) : l.any p = true := by
  induction hx with
  | head _ => exact bool_or_intro_left hpx
  | tail _ _ ih => exact bool_or_intro_right ih

private theorem list_mem_filter_elim {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.filter p) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => cases hx
  | cons a r ih =>
    cases hpa : p a with
    | true =>
      change x ∈ (match p a with | true => a :: r.filter p | false => r.filter p) at hx
      rw [hpa] at hx
      cases hx with
      | head => exact ⟨List.Mem.head r, hpa⟩
      | tail _ hm =>
        rcases ih hm with ⟨hr, hpx⟩
        exact ⟨List.Mem.tail a hr, hpx⟩
    | false =>
      change x ∈ (match p a with | true => a :: r.filter p | false => r.filter p) at hx
      rw [hpa] at hx
      rcases ih hx with ⟨hr, hpx⟩
      exact ⟨List.Mem.tail a hr, hpx⟩

private theorem list_mem_filter_intro {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hpx : p x = true) : x ∈ l.filter p := by
  induction l with
  | nil => cases hx
  | cons a r ih =>
    cases hx with
    | head =>
      change x ∈ (match p x with | true => x :: r.filter p | false => r.filter p)
      rw [hpx]
      exact List.Mem.head _
    | tail _ hm =>
      change x ∈ (match p a with | true => a :: r.filter p | false => r.filter p)
      cases p a with
      | true => exact List.Mem.tail a (ih hm)
      | false => exact ih hm

private theorem list_filter_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a r ih => exact congrArg (a :: ·) ih

private theorem list_filter_nil_of {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have hpa : p a = false := h a (List.Mem.head r)
    change (match p a with | true => a :: r.filter p | false => r.filter p) = []
    rw [hpa]
    exact ih (fun x hx => h x (List.Mem.tail a hx))

private theorem list_filter_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).filter p = l₁.filter p ++ l₂.filter p := by
  induction l₁ with
  | nil => rfl
  | cons a r ih =>
    change (match p a with | true => a :: (r ++ l₂).filter p | false => (r ++ l₂).filter p) =
           (match p a with | true => a :: r.filter p | false => r.filter p) ++ l₂.filter p
    cases p a with
    | true => exact congrArg (a :: ·) ih
    | false => exact ih

private theorem list_filter_congr {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have ha : p a = q a := h a (List.Mem.head r)
    have hr : r.filter p = r.filter q := ih (fun x hx => h x (List.Mem.tail a hx))
    change (match p a with | true => a :: r.filter p | false => r.filter p) =
           (match q a with | true => a :: r.filter q | false => r.filter q)
    rw [ha, hr]

private theorem list_length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    change (match p a with | true => a :: r.filter p | false => r.filter p).length ≤ r.length + 1
    cases p a with
    | true => exact Nat.succ_le_succ ih
    | false => exact nat_le_trans ih (Nat.le_add_right _ 1)

private theorem list_length_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change (match p a with | true => a :: r.filter p | false => r.filter p).length +
           (match !p a with | true => a :: r.filter (fun x => !p x) | false => r.filter (fun x => !p x)).length =
           r.length + 1
    cases p a with
    | true =>
      change ((r.filter p).length + 1) + (r.filter (fun x => !p x)).length = r.length + 1
      rw [nat_succ_add, ih]
    | false =>
      change (r.filter p).length + ((r.filter (fun x => !p x)).length + 1) = r.length + 1
      rw [← Nat.add_assoc, ih]

private theorem list_getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (j : Nat)
    (d : α) (db : β) (h : j < l.length) :
    (getAt (l.map f) j db) = f ((getAt l j d)) := by
  induction l generalizing j with
  | nil => exact absurd h (Nat.not_lt_zero j)
  | cons a r ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih j' (Nat.le_of_succ_le_succ h)

private theorem list_getD_append_left {α : Type} (l₁ l₂ : List α) (j : Nat) (d : α)
    (h : j < l₁.length) : (getAt (l₁ ++ l₂) j d) = (getAt l₁ j d) := by
  induction l₁ generalizing j with
  | nil => exact absurd h (Nat.not_lt_zero j)
  | cons a r ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih j' (Nat.le_of_succ_le_succ h)

private theorem list_getD_append_right {α : Type} (l₁ l₂ : List α) (j : Nat) (d : α)
    (h : l₁.length ≤ j) : (getAt (l₁ ++ l₂) j d) = (getAt l₂ (j - l₁.length) d) := by
  induction l₁ generalizing j with
  | nil => rfl
  | cons a r ih =>
    cases j with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ j' =>
      change (getAt (r ++ l₂) j' d) = (getAt l₂ ((j' + 1) - (r.length + 1)) d)
      rw [Nat.succ_sub_succ]
      exact ih j' (Nat.le_of_succ_le_succ h)

private theorem list_ext_getD {α : Type} {l₁ l₂ : List α} (d : α)
    (hlen : l₁.length = l₂.length)
    (hget : ∀ j, j < l₁.length → (getAt l₁ j d) = (getAt l₂ j d)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a r ih =>
    cases l₂ with
    | nil => cases hlen
    | cons b s =>
      have hab : a = b := hget 0 (Nat.zero_lt_succ r.length)
      have hlen' : r.length = s.length := Nat.succ.inj hlen
      have hrs : r = s := ih hlen' (fun j hj => hget (j + 1) (Nat.succ_le_succ hj))
      rw [hab, hrs]

-- Zero-axiom List.range foundations
private theorem range_loop_append (n : Nat) (acc : List Nat) :
    List.range.loop n acc = List.range.loop n [] ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k :: acc) = List.range.loop k [k] ++ acc
    rw [ih (k :: acc), ih [k], list_append_assoc]
    rfl

private theorem list_range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] :=
  range_loop_append n [n]

private theorem list_length_range (n : Nat) : (List.range n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [list_range_succ, list_length_append, ih]; rfl

private theorem list_mem_range_lt {n x : Nat} (hx : x ∈ List.range n) : x < n := by
  induction n with
  | zero => cases hx
  | succ k ih =>
    rw [list_range_succ] at hx
    cases list_mem_append_elim hx with
    | inl h1 => exact nat_lt_of_lt_of_le (ih h1) (Nat.le_add_right k 1)
    | inr h2 =>
      cases h2 with
      | head => exact Nat.le_refl (x + 1)
      | tail _ hn => cases hn

private theorem list_lt_mem_range {n x : Nat} (hx : x < n) : x ∈ List.range n := by
  induction n with
  | zero => exact absurd hx (Nat.not_lt_zero x)
  | succ k ih =>
    rw [list_range_succ]
    rcases nat_lt_succ_elim hx with rfl | hle
    · exact list_mem_append_right (List.range x) (List.Mem.head [])
    · exact list_mem_append_left [k] (ih hle)

private theorem list_getD_range_of_lt {n j : Nat} (d : Nat) (h : j < n) :
    (getAt (List.range n) j d) = j := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero j)
  | succ k ih =>
    rw [list_range_succ]
    rcases nat_lt_succ_elim h with rfl | hle
    · rw [list_getD_append_right (List.range j) [j] j d (by rw [list_length_range]; exact Nat.le_refl j)]
      have hjj : j - j = 0 := by
        have h0 := nat_sub_add_right 0 0 j
        rw [Nat.zero_add] at h0
        exact h0
      rw [list_length_range, hjj]
      rfl
    · rw [list_getD_append_left (List.range k) [k] j d (by rw [list_length_range]; exact hle)]
      exact ih hle

-- ============================================================================
-- Section 0b: Integer Sums, Dot Products, Vectors & Matrices (Zero Axioms)
-- ============================================================================

def sumI (l : List Int) : Int := l.foldr (· + ·) 0

private theorem sumI_nil : sumI [] = 0 := rfl
private theorem sumI_cons (a : Int) (l : List Int) : sumI (a :: l) = a + sumI l := rfl

private theorem sumI_map_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumI (l.map f) = sumI (l.map g) :=
  congrArg sumI (list_map_congr h)

private theorem sumI_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumI (l.map (fun x => f x + g x)) = sumI (l.map f) + sumI (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change (f a + g a) + sumI (r.map (fun x => f x + g x)) =
           (f a + sumI (r.map f)) + (g a + sumI (r.map g))
    rw [ih, int_add_4]

private theorem sumI_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumI (l.map (fun x => f x - g x)) = sumI (l.map f) - sumI (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change (f a - g a) + sumI (r.map (fun x => f x - g x)) =
           (f a + sumI (r.map f)) - (g a + sumI (r.map g))
    rw [ih, int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]

private theorem sumI_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumI (l.map (fun x => c * f x)) = c * sumI (l.map f) := by
  induction l with
  | nil => exact (int_mul_zero c).symm
  | cons a r ih =>
    change c * f a + sumI (r.map (fun x => c * f x)) = c * (f a + sumI (r.map f))
    rw [ih, int_mul_add]

private theorem sumI_map_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumI (l.map (fun x => f x * c)) = sumI (l.map f) * c := by
  have h1 : sumI (l.map (fun x => f x * c)) = sumI (l.map (fun x => c * f x)) :=
    sumI_map_congr (fun x _ => int_mul_comm (f x) c)
  rw [h1, sumI_map_mul_left, int_mul_comm]

private theorem sumI_map_const {α : Type} (l : List α) (c : Int) :
    sumI (l.map (fun _ => c)) = Int.ofNat l.length * c := by
  induction l with
  | nil => exact (int_zero_mul c).symm
  | cons _ r ih =>
    change c + sumI (r.map (fun _ => c)) = Int.ofNat (r.length + 1) * c
    rw [ih, int_ofNat_succ_mul, int_add_comm]

private theorem sumI_append (l₁ l₂ : List Int) : sumI (l₁ ++ l₂) = sumI l₁ + sumI l₂ := by
  induction l₁ with
  | nil => exact (int_zero_add (sumI l₂)).symm
  | cons a r ih =>
    change a + sumI (r ++ l₂) = (a + sumI r) + sumI l₂
    rw [ih, int_add_assoc]

private theorem sumI_map_zero {α : Type} (l : List α) : sumI (l.map (fun _ => (0 : Int))) = 0 := by
  rw [sumI_map_const, int_mul_zero]

private theorem sumI_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumI (l₁.map (fun x => sumI (l₂.map (fun y => f x y)))) =
    sumI (l₂.map (fun y => sumI (l₁.map (fun x => f x y)))) := by
  induction l₁ with
  | nil =>
    change (0 : Int) = sumI (l₂.map (fun _ => (0 : Int)))
    exact (sumI_map_zero l₂).symm
  | cons a r ih =>
    change sumI (l₂.map (fun y => f a y)) + sumI (r.map (fun x => sumI (l₂.map (fun y => f x y)))) =
           sumI (l₂.map (fun y => f a y + sumI (r.map (fun x => f x y))))
    rw [ih, sumI_map_add]

private theorem sumI_nonneg {l : List Int} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumI l := by
  induction l with
  | nil => exact int_nonneg_ofNat 0
  | cons a r ih =>
    exact int_nonneg_add (h a (List.Mem.head r)) (ih (fun x hx => h x (List.Mem.tail a hx)))

private theorem sumI_eq_range_sum (l : List Int) :
    sumI l = sumI ((List.range l.length).map (fun i => (getAt l i 0))) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change a + sumI r = sumI ((List.range (r.length + 1)).map (fun i => (getAt (a :: r) i 0)))
    -- Prove directly via shifted range
    have hshift : ∀ k (f : Nat → Int),
        sumI ((List.range (k + 1)).map f) = f 0 + sumI ((List.range k).map (fun i => f (i + 1))) := by
      intro k
      induction k with
      | zero =>
        intro f
        change f 0 + 0 = f 0 + 0
        rfl
      | succ m ihm =>
        intro f
        rw [list_range_succ (m + 1), list_map_append, sumI_append]
        rw [ihm f]
        rw [list_range_succ m, list_map_append, sumI_append, int_add_assoc]
        rfl
    rw [hshift r.length (fun i => (getAt (a :: r) i 0))]
    exact congrArg (a + ·) ih

def dotI (u v : List Int) : Int := sumI (u.zipWith (· * ·) v)

def vecAdd (u v : List Int) : List Int := u.zipWith (· + ·) v

def vecSub (u v : List Int) : List Int := u.zipWith (· - ·) v

def vecScale (c : Int) (v : List Int) : List Int := v.map (fun x => c * x)

def matVec (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun r => dotI r v)

def transposeL : List (List Int) → List (List Int)
  | [] => []
  | r :: rs =>
    (List.range r.length).map (fun j => (r :: rs).map (fun row => (getAt row j 0)))

def matMul (M N : List (List Int)) : List (List Int) :=
  M.map (fun r => (transposeL N).map (fun c => dotI r c))

def idMat (n : Nat) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then (1 : Int) else 0))

def constMat (m n : Nat) (c : Int) : List (List Int) :=
  List.replicate m (List.replicate n c)

def matAdd (A B : List (List Int)) : List (List Int) := A.zipWith vecAdd B

def matSub (A B : List (List Int)) : List (List Int) := A.zipWith vecSub B

def matScale (c : Int) (A : List (List Int)) : List (List Int) := A.map (vecScale c)

private theorem dotI_comm (u v : List Int) : dotI u v = dotI v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a r ih =>
    cases v with
    | nil => rfl
    | cons b s =>
      change a * b + dotI r s = b * a + dotI s r
      rw [int_mul_comm a b, ih s]

private theorem dotI_nonneg (v : List Int) : (0 : Int) ≤ dotI v v := by
  induction v with
  | nil => exact int_nonneg_ofNat 0
  | cons a r ih => exact int_nonneg_add (int_sq_nonneg a) ih

private theorem dotI_vecAdd_left (u v w : List Int)
    (hu : u.length = w.length) (hv : v.length = w.length) :
    dotI (vecAdd u v) w = dotI u w + dotI v w := by
  induction w generalizing u v with
  | nil =>
    cases u <;> cases v <;> rfl
  | cons c t ih =>
    cases u with
    | nil => cases hu
    | cons a r =>
      cases v with
      | nil => cases hv
      | cons b s =>
        change (a + b) * c + dotI (vecAdd r s) t = (a * c + dotI r t) + (b * c + dotI s t)
        rw [ih r s (Nat.succ.inj hu) (Nat.succ.inj hv), int_add_mul, int_add_4]

private theorem dotI_vecAdd_right (u v w : List Int)
    (hv : v.length = u.length) (hw : w.length = u.length) :
    dotI u (vecAdd v w) = dotI u v + dotI u w := by
  rw [dotI_comm, dotI_vecAdd_left v w u hv hw, dotI_comm v u, dotI_comm w u]

private theorem dotI_vecSub_right (u v w : List Int)
    (hv : v.length = u.length) (hw : w.length = u.length) :
    dotI u (vecSub v w) = dotI u v - dotI u w := by
  induction u generalizing v w with
  | nil => cases v <;> cases w <;> rfl
  | cons a r ih =>
    cases v with
    | nil => cases hv
    | cons b s =>
      cases w with
      | nil => cases hw
      | cons c t =>
        change a * (b - c) + dotI r (vecSub s t) = (a * b + dotI r s) - (a * c + dotI r t)
        rw [ih s t (Nat.succ.inj hv) (Nat.succ.inj hw), int_mul_sub,
            int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_add_4]

private theorem dotI_vecScale_left (c : Int) (u v : List Int) :
    dotI (vecScale c u) v = c * dotI u v := by
  induction u generalizing v with
  | nil => exact (int_mul_zero c).symm
  | cons a r ih =>
    cases v with
    | nil => exact (int_mul_zero c).symm
    | cons b s =>
      change (c * a) * b + dotI (vecScale c r) s = c * (a * b + dotI r s)
      rw [ih s, int_mul_assoc, int_mul_add]

private theorem dotI_vecScale_right (c : Int) (u v : List Int) :
    dotI u (vecScale c v) = c * dotI u v := by
  rw [dotI_comm, dotI_vecScale_left, dotI_comm]

private theorem dotI_eq_range_sum (u v : List Int) (n : Nat)
    (hu : u.length = n) (hv : v.length = n) :
    dotI u v = sumI ((List.range n).map (fun i => (getAt u i 0) * (getAt v i 0))) := by
  have hlen : (u.zipWith (· * ·) v).length = n := by
    rw [list_length_zipWith, hu, hv, nat_min_self]
  have h1 := sumI_eq_range_sum (u.zipWith (· * ·) v)
  rw [hlen] at h1
  change sumI (u.zipWith (· * ·) v) = _
  rw [h1]
  apply sumI_map_congr
  intro i hi
  have hilt : i < n := list_mem_range_lt hi
  clear h1 hlen hi
  induction n generalizing u v i with
  | zero => exact absurd hilt (Nat.not_lt_zero i)
  | succ k ih =>
    cases u with
    | nil => cases hu
    | cons a r =>
      cases v with
      | nil => cases hv
      | cons b s =>
        cases i with
        | zero => rfl
        | succ i' => exact ih r s (Nat.succ.inj hu) (Nat.succ.inj hv) i' (Nat.le_of_succ_le_succ hilt)

private theorem dotI_matVec_transpose (M : List (List Int)) (u v : List Int) (m n : Nat)
    (hm : M.length = m) (hu : u.length = m) (hv : v.length = n)
    (hrows : ∀ r ∈ M, r.length = n) (hmpos : 0 < m) :
    dotI u (matVec M v) = dotI (matVec (transposeL M) u) v := by
  cases M with
  | nil => cases hm; exact absurd hmpos (Nat.not_lt_zero 0)
  | cons r₀ rs =>
    have hr₀ : r₀.length = n := hrows r₀ (List.Mem.head rs)
    have hMlen : (r₀ :: rs).length = m := hm
    have hmvLen : (matVec (r₀ :: rs) v).length = m := by
      change ((r₀ :: rs).map _).length = m
      rw [list_length_map, hMlen]
    have htrLen : (transposeL (r₀ :: rs)).length = n := by
      change ((List.range r₀.length).map _).length = n
      rw [list_length_map, list_length_range, hr₀]
    have htrMvLen : (matVec (transposeL (r₀ :: rs)) u).length = n := by
      change ((transposeL (r₀ :: rs)).map _).length = n
      rw [list_length_map, htrLen]
    rw [dotI_eq_range_sum u (matVec (r₀ :: rs) v) m hu hmvLen]
    rw [dotI_eq_range_sum (matVec (transposeL (r₀ :: rs)) u) v n htrMvLen hv]
    have hLHS :
        sumI ((List.range m).map (fun i => (getAt u i 0) * (getAt (matVec (r₀ :: rs) v) i 0))) =
        sumI ((List.range m).map (fun i =>
          sumI ((List.range n).map (fun j =>
            (getAt u i 0) * ((getAt ((getAt (r₀ :: rs) i [])) j 0) * (getAt v j 0)))))) := by
      apply sumI_map_congr
      intro i hi
      have hilt : i < (r₀ :: rs).length := by rw [hMlen]; exact list_mem_range_lt hi
      have hget : (getAt (matVec (r₀ :: rs) v) i 0) = dotI ((getAt (r₀ :: rs) i [])) v :=
        list_getD_map_of_lt (fun r => dotI r v) (r₀ :: rs) i [] 0 hilt
      rw [hget]
      have hrowMem : (getAt (r₀ :: rs) i []) ∈ (r₀ :: rs) := by
        clear hget hi
        generalize (r₀ :: rs) = L at hilt ⊢
        induction L generalizing i with
        | nil => exact absurd hilt (Nat.not_lt_zero i)
        | cons x xs ih =>
          cases i with
          | zero => exact List.Mem.head xs
          | succ i' => exact List.Mem.tail x (ih i' (Nat.le_of_succ_le_succ hilt))
      rw [dotI_eq_range_sum ((getAt (r₀ :: rs) i [])) v n (hrows _ hrowMem) hv, ← sumI_map_mul_left]
    have hRHS :
        sumI ((List.range n).map (fun j =>
          (getAt (matVec (transposeL (r₀ :: rs)) u) j 0) * (getAt v j 0))) =
        sumI ((List.range n).map (fun j =>
          sumI ((List.range m).map (fun i =>
            (getAt u i 0) * ((getAt ((getAt (r₀ :: rs) i [])) j 0) * (getAt v j 0)))))) := by
      apply sumI_map_congr
      intro j hj
      have hjlt : j < n := list_mem_range_lt hj
      have hjlt' : j < (transposeL (r₀ :: rs)).length := by rw [htrLen]; exact hjlt
      have hget1 : (getAt (matVec (transposeL (r₀ :: rs)) u) j 0) =
          dotI ((getAt (transposeL (r₀ :: rs)) j [])) u :=
        list_getD_map_of_lt (fun r => dotI r u) (transposeL (r₀ :: rs)) j [] 0 hjlt'
      have hjr₀ : j < (List.range r₀.length).length := by rw [list_length_range, hr₀]; exact hjlt
      have hget2 : (getAt (transposeL (r₀ :: rs)) j []) =
          (r₀ :: rs).map (fun row => (getAt row j 0)) := by
        change (getAt ((List.range r₀.length).map (fun k => (r₀ :: rs).map (fun row => (getAt row k 0)))) j []) = _
        rw [list_getD_map_of_lt _ (List.range r₀.length) j 0 [] hjr₀]
        rw [list_getD_range_of_lt 0 (by rw [hr₀]; exact hjlt)]
      rw [hget1, hget2]
      have hcolLen : ((r₀ :: rs).map (fun row => (getAt row j 0))).length = m := by
        rw [list_length_map, hMlen]
      rw [dotI_eq_range_sum _ u m hcolLen hu, ← sumI_map_mul_right]
      apply sumI_map_congr
      intro i hi
      have hilt : i < (r₀ :: rs).length := by rw [hMlen]; exact list_mem_range_lt hi
      rw [list_getD_map_of_lt (fun row => (getAt row j 0)) (r₀ :: rs) i [] 0 hilt]
      rw [int_mul_comm ((getAt ((getAt (r₀ :: rs) i [])) j 0)) ((getAt u i 0)), int_mul_assoc]
    rw [hLHS, hRHS, sumI_swap]

private theorem matVec_matMul (A B : List (List Int)) (v : List Int) (n : Nat)
    (hBlen : B.length = n) (hBrows : ∀ r ∈ B, r.length = n)
    (hArows : ∀ r ∈ A, r.length = n) (hv : v.length = n) (hn : 0 < n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  cases B with
  | nil => cases hBlen; exact absurd hn (Nat.not_lt_zero 0)
  | cons b₀ bs =>
    have hb₀ : b₀.length = n := hBrows b₀ (List.Mem.head bs)
    have htrLen : (transposeL (b₀ :: bs)).length = n := by
      change ((List.range b₀.length).map _).length = n
      rw [list_length_map, list_length_range, hb₀]
    change (A.map (fun r => (transposeL (b₀ :: bs)).map (fun c => dotI r c))).map (fun row => dotI row v) =
           A.map (fun r => dotI r (matVec (b₀ :: bs) v))
    rw [list_map_map]
    apply list_map_congr
    intro r hr
    have hrl : r.length = n := hArows r hr
    have h1 : dotI ((transposeL (b₀ :: bs)).map (fun c => dotI r c)) v =
              dotI (matVec (transposeL (b₀ :: bs)) r) v := by
      have hcomm : (transposeL (b₀ :: bs)).map (fun c => dotI r c) =
                   (transposeL (b₀ :: bs)).map (fun c => dotI c r) :=
        list_map_congr (fun c _ => dotI_comm r c)
      rw [hcomm]
      rfl
    rw [h1]
    exact (dotI_matVec_transpose (b₀ :: bs) r v n n hBlen hrl hv hBrows hn).symm

private theorem matVec_matAdd (A B : List (List Int)) (v : List Int)
    (hAB : A.length = B.length)
    (hA : ∀ r ∈ A, r.length = v.length) (hB : ∀ r ∈ B, r.length = v.length) :
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => cases hAB
  | cons a ra ih =>
    cases B with
    | nil => cases hAB
    | cons b rb =>
      have ha : a.length = v.length := hA a (List.Mem.head ra)
      have hb : b.length = v.length := hB b (List.Mem.head rb)
      change dotI (vecAdd a b) v :: matVec (matAdd ra rb) v =
             (dotI a v + dotI b v) :: vecAdd (matVec ra v) (matVec rb v)
      rw [dotI_vecAdd_left a b v ha hb]
      rw [ih rb (Nat.succ.inj hAB)
            (fun r hr => hA r (List.Mem.tail a hr))
            (fun r hr => hB r (List.Mem.tail b hr))]

private theorem matVec_matSub (A B : List (List Int)) (v : List Int)
    (hAB : A.length = B.length)
    (hA : ∀ r ∈ A, r.length = v.length) (hB : ∀ r ∈ B, r.length = v.length) :
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons _ _ => cases hAB
  | cons a ra ih =>
    cases B with
    | nil => cases hAB
    | cons b rb =>
      have ha : a.length = v.length := hA a (List.Mem.head ra)
      have hb : b.length = v.length := hB b (List.Mem.head rb)
      change dotI (vecSub a b) v :: matVec (matSub ra rb) v =
             (dotI a v - dotI b v) :: vecSub (matVec ra v) (matVec rb v)
      have hsub : dotI (vecSub a b) v = dotI a v - dotI b v := by
        rw [dotI_comm, dotI_vecSub_right v a b ha hb, dotI_comm v a, dotI_comm v b]
      rw [hsub]
      rw [ih rb (Nat.succ.inj hAB)
            (fun r hr => hA r (List.Mem.tail a hr))
            (fun r hr => hB r (List.Mem.tail b hr))]

private theorem matVec_matScale (c : Int) (A : List (List Int)) (v : List Int) :
    matVec (matScale c A) v = vecScale c (matVec A v) := by
  induction A with
  | nil => rfl
  | cons a ra ih =>
    change dotI (vecScale c a) v :: matVec (matScale c ra) v =
           (c * dotI a v) :: vecScale c (matVec ra v)
    rw [dotI_vecScale_left, ih]

private theorem sumI_kronecker (n i : Nat) (v : List Int) (hi : i < n) (hv : v.length = n) :
    sumI ((List.range n).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) =
    (getAt v i 0) := by
  induction n generalizing v with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    rw [list_range_succ, list_map_append, sumI_append]
    have hsplit : sumI ((List.range k).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) +
                  ((if i == k then (1 : Int) else 0) * (getAt v k 0) + 0) = (getAt v i 0) := by
      rcases nat_lt_succ_elim hi with rfl | hle
      · have hzero : sumI ((List.range i).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
          have hcongr : sumI ((List.range i).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) =
                        sumI ((List.range i).map (fun _ => (0 : Int))) := by
            apply sumI_map_congr
            intro j hj
            have hne : i ≠ j := by
              intro heq; rw [heq] at hj
              exact nat_not_lt_of_le (Nat.le_refl j) (list_mem_range_lt hj)
            rw [nat_beq_false_intro hne]
            exact int_zero_mul _
          rw [hcongr, sumI_map_zero]
        rw [hzero, int_zero_add, int_add_zero, nat_beq_intro rfl]
        exact int_one_mul _
      ·
        have hne : i ≠ k := by
          intro heq; rw [heq] at hle
          exact nat_not_lt_of_le (Nat.le_refl k) hle
        rw [nat_beq_false_intro hne]
        change sumI ((List.range k).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) +
               ((0 : Int) * (getAt v k 0) + 0) = (getAt v i 0)
        rw [int_zero_mul, int_add_zero, int_add_zero]
        -- Truncate v to first k elements using take, or apply ih to (List.range k).map (v (getAt) · 0)
        let v' := (List.range k).map (fun j => (getAt v j 0))
        have hv'len : v'.length = k := by rw [list_length_map, list_length_range]
        have hv'get : ∀ j, j < k → (getAt v' j 0) = (getAt v j 0) := by
          intro j hj
          rw [list_getD_map_of_lt _ (List.range k) j 0 0 (by rw [list_length_range]; exact hj)]
          rw [list_getD_range_of_lt 0 hj]
        have hcongr : sumI ((List.range k).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) =
                      sumI ((List.range k).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v' j 0))) := by
          apply sumI_map_congr
          intro j hj
          rw [hv'get j (list_mem_range_lt hj)]
        rw [hcongr, ih v' hle hv'len, hv'get i hle]
    exact hsplit

private theorem matVec_idMat (n : Nat) (v : List Int) (hv : v.length = n) :
    matVec (idMat n) v = v := by
  apply list_ext_getD 0
  · unfold matVec idMat
    rw [list_length_map, list_length_map, list_length_range, hv]
  · intro i hi
    have hlen : (matVec (idMat n) v).length = n := by
      unfold matVec idMat
      rw [list_length_map, list_length_map, list_length_range]
    have hilt : i < n := by rw [← hlen]; exact hi
    unfold matVec idMat
    rw [list_map_map]
    rw [list_getD_map_of_lt _ (List.range n) i 0 0 (by rw [list_length_range]; exact hilt)]
    rw [list_getD_range_of_lt 0 hilt]
    have hrowLen : ((List.range n).map (fun j => if i == j then (1 : Int) else 0)).length = n := by
      rw [list_length_map, list_length_range]
    rw [dotI_eq_range_sum _ v n hrowLen hv]
    have hcongr :
        sumI ((List.range n).map (fun j =>
          (getAt ((List.range n).map (fun k => if i == k then (1 : Int) else 0)) j 0) * (getAt v j 0))) =
        sumI ((List.range n).map (fun j => (if i == j then (1 : Int) else 0) * (getAt v j 0))) := by
      apply sumI_map_congr
      intro j hj
      have hjlt : j < n := list_mem_range_lt hj
      rw [list_getD_map_of_lt _ (List.range n) j 0 0 (by rw [list_length_range]; exact hjlt)]
      rw [list_getD_range_of_lt 0 hjlt]
    rw [hcongr]
    exact sumI_kronecker n i v hilt hv

private theorem dotI_replicate (n : Nat) (c : Int) (v : List Int) (hv : v.length = n) :
    dotI (List.replicate n c) v = c * sumI v := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => exact (int_mul_zero c).symm
    | cons _ _ => cases hv
  | succ k ih =>
    cases v with
    | nil => cases hv
    | cons a r =>
      change c * a + dotI (List.replicate k c) r = c * (a + sumI r)
      rw [ih r (Nat.succ.inj hv), int_mul_add]

private theorem matVec_constMat (m n : Nat) (c : Int) (v : List Int) (hv : v.length = n) :
    matVec (constMat m n c) v = List.replicate m (c * sumI v) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change dotI (List.replicate n c) v :: matVec (constMat k n c) v =
           (c * sumI v) :: List.replicate k (c * sumI v)
    rw [dotI_replicate n c v hv, ih]

private theorem vecSub_zero_right (v : List Int) (n : Nat) (hv : v.length = n) :
    vecSub v (List.replicate n 0) = v := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons _ _ => cases hv
  | succ k ih =>
    cases v with
    | nil => cases hv
    | cons a r =>
      change (a - 0) :: vecSub r (List.replicate k 0) = a :: r
      rw [int_sub_zero, ih r (Nat.succ.inj hv)]

private theorem vecScale_zero_cancel {k : Int} (hk : k ≠ 0) {v : List Int} (n : Nat)
    (hv : v.length = n) (h : vecScale k v = List.replicate n 0) :
    v = List.replicate n 0 := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons _ _ => cases hv
  | succ m ih =>
    cases v with
    | nil => cases hv
    | cons a r =>
      change (k * a) :: vecScale k r = (0 : Int) :: List.replicate m 0 at h
      have ha0 : k * a = 0 := List.cons.inj h |>.1
      have hr0 : vecScale k r = List.replicate m 0 := List.cons.inj h |>.2
      have ha : a = 0 := by
        cases int_mul_eq_zero_elim ha0 with
        | inl hk0 => exact absurd hk0 hk
        | inr ha' => exact ha'
      rw [ha, ih (Nat.succ.inj hv) hr0]
      rfl

private theorem dotI_zero_right (u : List Int) (n : Nat) :
    dotI u (List.replicate n 0) = 0 := by
  induction u generalizing n with
  | nil => rfl
  | cons a r ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change a * 0 + dotI r (List.replicate k 0) = 0
      rw [int_mul_zero, ih k, int_zero_add]

private theorem matVec_zero (M : List (List Int)) (n : Nat) :
    matVec M (List.replicate n 0) = List.replicate M.length 0 := by
  induction M with
  | nil => rfl
  | cons r rs ih =>
    change dotI r (List.replicate n 0) :: matVec rs (List.replicate n 0) =
           0 :: List.replicate rs.length 0
    rw [dotI_zero_right, ih]

-- ============================================================================
-- Section 1: Disjoint-Transposition 2-SAT & Implication Certificates
-- ============================================================================

def evalLit (a : List Bool) (l : Int) : Bool :=
  if 0 < l then (getAt a (Int.toNat l - 1) false)
  else !((getAt a (Int.toNat (-l) - 1) false))

theorem evalLit_neg (a : List Bool) (x : Int) (hx : x ≠ 0) :
    evalLit a (-x) = !(evalLit a x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      have hpos : (0 : Int) < Int.ofNat (k + 1) := int_zero_lt_ofNat_succ k
      have hnpos : ¬ ((0 : Int) < -(Int.ofNat (k + 1))) := by
        intro h
        change Int.NonNeg (Int.negSucc k - (0 + 1)) at h
        cases h
      have hnn : -(-(Int.ofNat (k + 1))) = Int.ofNat (k + 1) := int_neg_neg _
      unfold evalLit
      rw [ite_pos hpos, ite_neg hnpos, hnn]
  | negSucc k =>
    have hnpos : ¬ ((0 : Int) < Int.negSucc k) := by
      intro h
      change Int.NonNeg (Int.negSucc k - (0 + 1)) at h
      cases h
    have hpos : (0 : Int) < -(Int.negSucc k) := int_zero_lt_ofNat_succ k
    unfold evalLit
    rw [ite_neg hnpos, ite_pos hpos, bool_not_not]

def clauseHolds (a : List Bool) (c : Int × Int) : Bool :=
  evalLit a c.1 || evalLit a c.2

theorem clauseHolds_swap (a : List Bool) (x y : Int) :
    clauseHolds a (x, y) = clauseHolds a (y, x) := by
  unfold clauseHolds
  cases evalLit a x <;> cases evalLit a y <;> rfl

theorem clause_force (a : List Bool) (l₁ l₂ : Int)
    (h : clauseHolds a (l₁, l₂) = true) (h₁ : evalLit a l₁ = false) :
    evalLit a l₂ = true := by
  cases bool_or_elim h with
  | inl hl => rw [h₁] at hl; cases hl
  | inr hr => exact hr

def assigns : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (assigns n).map (fun a => false :: a) ++
             (assigns n).map (fun a => true :: a)

def satAssigns (n : Nat) (cls : List (Int × Int)) : List (List Bool) :=
  (assigns n).filter (fun a => cls.all (clauseHolds a))

def implStep (cls : List (Int × Int)) (u v : Int) : Bool :=
  cls.any (fun c => decide ((c.1 = -u ∧ c.2 = v) ∨ (c.1 = v ∧ c.2 = -u)))

def implPath (cls : List (Int × Int)) : List Int → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => implStep cls u v && implPath cls (v :: rest)

theorem implPath_truth (cls : List (Int × Int)) (a : List Bool) (p : List Int)
    (hsat : cls.all (clauseHolds a) = true) (hp : implPath cls p = true)
    (hnz : ∀ l ∈ p, l ≠ 0)
    (hfirst : evalLit a (p.headD 0) = true) :
    evalLit a (p.getLastD 0) = true := by
  induction p with
  | nil => exact hfirst
  | cons u rest ih =>
    cases rest with
    | nil => exact hfirst
    | cons v tail =>
      have hp' := bool_and_elim hp
      rcases list_any_true_elim hp'.1 with ⟨c, hc, hcv⟩
      have hcv' := dec_elim hcv
      have hcl : clauseHolds a (-u, v) = true := by
        cases hcv' with
        | inl h =>
          cases c with
          | mk c1 c2 =>
            have hc1 : c1 = -u := h.1
            have hc2 : c2 = v := h.2
            rw [hc1, hc2] at hc
            exact list_all_true_elim hsat (-u, v) hc
        | inr h =>
          cases c with
          | mk c1 c2 =>
            have hc1 : c1 = v := h.1
            have hc2 : c2 = -u := h.2
            rw [hc1, hc2] at hc
            have h1 := list_all_true_elim hsat (v, -u) hc
            rw [clauseHolds_swap] at h1
            exact h1
      change evalLit a u = true at hfirst
      have hnu : evalLit a (-u) = false := by
        rw [evalLit_neg a u (hnz u (List.Mem.head _)), hfirst]
        rfl
      have hv : evalLit a v = true := clause_force a (-u) v hcl hnu
      exact ih hp'.2 (fun l hl => hnz l (List.Mem.tail u hl)) hv

theorem unsat_of_impl_cycle_universal (cls : List (Int × Int)) (x : Int)
    (p q : List Int)
    (hp : implPath cls (x :: p) = true)
    (hpe : (x :: p).getLastD 0 = -x)
    (hq : implPath cls (-x :: q) = true)
    (hqe : (-x :: q).getLastD 0 = x)
    (hx : x ≠ 0)
    (hnzp : ∀ l ∈ x :: p, l ≠ 0) (hnzq : ∀ l ∈ -x :: q, l ≠ 0) :
    ∀ a : List Bool, cls.all (clauseHolds a) = false := by
  intro a
  cases hs : cls.all (clauseHolds a) with
  | false => rfl
  | true =>
    cases ht : evalLit a x with
    | true =>
      have h1 := implPath_truth cls a (x :: p) hs hp hnzp ht
      rw [hpe, evalLit_neg a x hx, ht] at h1
      cases h1
    | false =>
      have hnx : evalLit a (-x) = true := by
        rw [evalLit_neg a x hx, ht]; rfl
      have h2 := implPath_truth cls a (-x :: q) hs hq hnzq hnx
      rw [hqe, ht] at h2
      cases h2

theorem unsat_of_impl_cycle (n : Nat) (cls : List (Int × Int)) (x : Int)
    (p q : List Int)
    (hp : implPath cls (x :: p) = true)
    (hpe : (x :: p).getLastD 0 = -x)
    (hq : implPath cls (-x :: q) = true)
    (hqe : (-x :: q).getLastD 0 = x)
    (hx : x ≠ 0)
    (hnzp : ∀ l ∈ x :: p, l ≠ 0) (hnzq : ∀ l ∈ -x :: q, l ≠ 0) :
    satAssigns n cls = [] :=
  list_filter_nil_of (fun a _ => unsat_of_impl_cycle_universal cls x p q hp hpe hq hqe hx hnzp hnzq a)

/-! ## Disjoint-transposition collision encoding -/

def optEdge (k : Nat) (idx : Nat) : Nat × Nat :=
  let i := idx / 2
  let c := idx % 2
  let m := 2 * k
  if c = 0 then (2 * i % m, (2 * i + 1) % m)
  else ((2 * i + m - 1) % m, 2 * i % m)

def sharesVertex (e₁ e₂ : Nat × Nat) : Bool :=
  e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2

private theorem sharesVertex_symm (e₁ e₂ : Nat × Nat) :
    sharesVertex e₁ e₂ = sharesVertex e₂ e₁ := by
  unfold sharesVertex
  have h11 : (e₁.1 == e₂.1) = (e₂.1 == e₁.1) := by
    cases h : (e₁.1 == e₂.1) with
    | true => exact (nat_beq_intro (nat_beq_elim h).symm).symm
    | false =>
      cases h' : (e₂.1 == e₁.1) with
      | false => rfl
      | true => rw [nat_beq_intro (nat_beq_elim h').symm] at h; cases h
  have h12 : (e₁.1 == e₂.2) = (e₂.2 == e₁.1) := by
    cases h : (e₁.1 == e₂.2) with
    | true => exact (nat_beq_intro (nat_beq_elim h).symm).symm
    | false =>
      cases h' : (e₂.2 == e₁.1) with
      | false => rfl
      | true => rw [nat_beq_intro (nat_beq_elim h').symm] at h; cases h
  have h21 : (e₁.2 == e₂.1) = (e₂.1 == e₁.2) := by
    cases h : (e₁.2 == e₂.1) with
    | true => exact (nat_beq_intro (nat_beq_elim h).symm).symm
    | false =>
      cases h' : (e₂.1 == e₁.2) with
      | false => rfl
      | true => rw [nat_beq_intro (nat_beq_elim h').symm] at h; cases h
  have h22 : (e₁.2 == e₂.2) = (e₂.2 == e₁.2) := by
    cases h : (e₁.2 == e₂.2) with
    | true => exact (nat_beq_intro (nat_beq_elim h).symm).symm
    | false =>
      cases h' : (e₂.2 == e₁.2) with
      | false => rfl
      | true => rw [nat_beq_intro (nat_beq_elim h').symm] at h; cases h
  rw [h11, h12, h21, h22]
  cases (e₂.1 == e₁.1) <;> cases (e₂.2 == e₁.1) <;> cases (e₂.1 == e₁.2) <;> cases (e₂.2 == e₁.2) <;> rfl

def litOf (i c : Nat) : Int :=
  if c = 0 then Int.ofNat (i + 1) else -(Int.ofNat (i + 1))

private def choiceBit (a : List Bool) (i : Nat) : Nat :=
  if (getAt a i false) then 1 else 0

private theorem evalLit_litOf_zero (a : List Bool) (i : Nat) :
    evalLit a (litOf i 0) = (getAt a i false) := by
  have hpos : (0 : Int) < Int.ofNat (i + 1) := int_zero_lt_ofNat_succ i
  change (if 0 < Int.ofNat (i + 1) then (getAt a (Int.toNat (Int.ofNat (i + 1)) - 1) false)
          else !((getAt a (Int.toNat (-(Int.ofNat (i + 1))) - 1) false))) = (getAt a i false)
  rw [ite_pos hpos]
  rfl

private theorem evalLit_litOf_one (a : List Bool) (i : Nat) :
    evalLit a (litOf i 1) = !((getAt a i false)) := by
  have hnpos : ¬ ((0 : Int) < -(Int.ofNat (i + 1))) := by
    intro h
    change Int.NonNeg (Int.negSucc i - (0 + 1)) at h
    cases h
  have hnn : -(-(Int.ofNat (i + 1))) = Int.ofNat (i + 1) := int_neg_neg _
  change (if 0 < -(Int.ofNat (i + 1)) then (getAt a (Int.toNat (-(Int.ofNat (i + 1))) - 1) false)
          else !((getAt a (Int.toNat (-(-(Int.ofNat (i + 1)))) - 1) false))) = !((getAt a i false))
  rw [ite_neg hnpos, hnn]
  rfl

private theorem evalLit_litOf_choiceBit_false (a : List Bool) (i : Nat) :
    evalLit a (litOf i (choiceBit a i)) = false := by
  unfold choiceBit
  cases h : (getAt a i false) with
  | false =>
    change evalLit a (litOf i 0) = false
    rw [evalLit_litOf_zero, h]
  | true =>
    change evalLit a (litOf i 1) = false
    rw [evalLit_litOf_one, h]; rfl

private theorem evalLit_litOf_eq_false_elim (a : List Bool) (i c : Nat)
    (hc : c ∈ ([0, 1] : List Nat)) (hf : evalLit a (litOf i c) = false) :
    c = choiceBit a i := by
  unfold choiceBit
  cases hc with
  | head =>
    rw [evalLit_litOf_zero] at hf
    rw [hf]; rfl
  | tail _ hc2 =>
    cases hc2 with
    | head =>
      rw [evalLit_litOf_one] at hf
      cases h : (getAt a i false) with
      | false => rw [h] at hf; cases hf
      | true => rfl
    | tail _ hc3 => cases hc3

def collisionClauses (k : Nat) : List (Int × Int) :=
  let opts := (List.range (2 * k)).map (optEdge k)
  flatMapL (List.range k) fun i =>
  flatMapL ((List.range k).filter (fun j => decide (i < j))) fun j =>
  flatMapL ([0, 1] : List Nat) fun ci =>
  (([0, 1] : List Nat).filter (fun cj =>
      sharesVertex ((getAt opts (2 * i + ci) (0, 0)))
                   ((getAt opts (2 * j + cj) (0, 0))))).map fun cj =>
  (litOf i ci, litOf j cj)

def choicesDisjoint (k : Nat) (a : List Bool) : Bool :=
  let es := (List.range k).map fun i =>
    optEdge k (2 * i + if (getAt a i false) then 1 else 0)
  (List.range k).all fun i =>
  (List.range k).all fun j =>
    i == j || !(sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0))))

private theorem two_mul_add_lt {k i c : Nat} (hi : i < k) (hc : c < 2) : 2 * i + c < 2 * k := by
  have h1 : i + 1 ≤ k := hi
  have h2 : 2 * (i + 1) ≤ 2 * k := nat_mul_le_mul_left h1 2
  have h3 : 2 * i + c < 2 * i + 2 := nat_add_lt_add_left hc (2 * i)
  have h4 : 2 * (i + 1) = 2 * i + 2 := Nat.mul_add 2 i 1
  rw [h4] at h2
  exact nat_lt_of_lt_of_le h3 h2

theorem collision_sound_complete_universal (k : Nat) (a : List Bool) :
    (collisionClauses k).all (clauseHolds a) = choicesDisjoint k a := by
  let opts := (List.range (2 * k)).map (optEdge k)
  let es := (List.range k).map (fun i => optEdge k (2 * i + choiceBit a i))
  have hopts : ∀ i c, i < k → c < 2 → (getAt opts (2 * i + c) (0, 0)) = optEdge k (2 * i + c) := by
    intro i c hi hc
    have hlt : 2 * i + c < 2 * k := two_mul_add_lt hi hc
    rw [list_getD_map_of_lt (optEdge k) (List.range (2 * k)) (2 * i + c) 0 (0, 0)
          (by rw [list_length_range]; exact hlt)]
    rw [list_getD_range_of_lt 0 hlt]
  have hes : ∀ i, i < k → (getAt es i (0, 0)) = optEdge k (2 * i + choiceBit a i) := by
    intro i hi
    rw [list_getD_map_of_lt _ (List.range k) i 0 (0, 0) (by rw [list_length_range]; exact hi)]
    rw [list_getD_range_of_lt 0 hi]
  have hchoiceMem : ∀ i, choiceBit a i ∈ ([0, 1] : List Nat) := by
    intro i; unfold choiceBit
    cases (getAt a i false) with
    | false => exact List.Mem.head [1]
    | true => exact List.Mem.tail 0 (List.Mem.head [])
  have hchoiceLt : ∀ i, choiceBit a i < 2 := by
    intro i; unfold choiceBit
    cases (getAt a i false) with
    | false => exact Nat.succ_le_succ (Nat.zero_le 1)
    | true => exact Nat.le_refl 2
  have hmemLt2 : ∀ c, c ∈ ([0, 1] : List Nat) → c < 2 := by
    intro c hc
    cases hc with
    | head => exact Nat.succ_le_succ (Nat.zero_le 1)
    | tail _ hc2 =>
      cases hc2 with
      | head => exact Nat.le_refl 2
      | tail _ hc3 => cases hc3
  -- Prove equivalence by cases on both Booleans
  cases hL : (collisionClauses k).all (clauseHolds a) with
  | true =>
    symm
    change (List.range k).all (fun i => (List.range k).all (fun j =>
      i == j || !(sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0)))))) = true
    apply list_all_true_intro
    intro i hi
    apply list_all_true_intro
    intro j hj
    have hilt : i < k := list_mem_range_lt hi
    have hjlt : j < k := list_mem_range_lt hj
    rcases nat_lt_or_eq_or_gt i j with hij | hij | hji
    · apply bool_or_intro_right
      cases hsh : sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0))) with
      | false => rfl
      | true =>
        exfalso
        have hsh' : sharesVertex ((getAt opts (2 * i + choiceBit a i) (0, 0)))
                                 ((getAt opts (2 * j + choiceBit a j) (0, 0))) = true := by
          rw [hopts i (choiceBit a i) hilt (hchoiceLt i),
              hopts j (choiceBit a j) hjlt (hchoiceLt j),
              ← hes i hilt, ← hes j hjlt]
          exact hsh
        have hclMem : (litOf i (choiceBit a i), litOf j (choiceBit a j)) ∈ collisionClauses k := by
          unfold collisionClauses
          refine list_mem_flatMap_intro hi ?_
          refine list_mem_flatMap_intro (list_mem_filter_intro hj (dec_intro hij)) ?_
          refine list_mem_flatMap_intro (hchoiceMem i) ?_
          exact list_mem_map_intro _ (list_mem_filter_intro (hchoiceMem j) hsh')
        have hholds := list_all_true_elim hL _ hclMem
        unfold clauseHolds at hholds
        rw [evalLit_litOf_choiceBit_false a i, evalLit_litOf_choiceBit_false a j] at hholds
        cases hholds
    · exact bool_or_intro_left (nat_beq_intro hij)
    · apply bool_or_intro_right
      cases hsh : sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0))) with
      | false => rfl
      | true =>
        exfalso
        have hsh' : sharesVertex ((getAt opts (2 * j + choiceBit a j) (0, 0)))
                                 ((getAt opts (2 * i + choiceBit a i) (0, 0))) = true := by
          rw [hopts j (choiceBit a j) hjlt (hchoiceLt j),
              hopts i (choiceBit a i) hilt (hchoiceLt i),
              ← hes j hjlt, ← hes i hilt, sharesVertex_symm]
          exact hsh
        have hclMem : (litOf j (choiceBit a j), litOf i (choiceBit a i)) ∈ collisionClauses k := by
          unfold collisionClauses
          refine list_mem_flatMap_intro hj ?_
          refine list_mem_flatMap_intro (list_mem_filter_intro hi (dec_intro hji)) ?_
          refine list_mem_flatMap_intro (hchoiceMem j) ?_
          exact list_mem_map_intro _ (list_mem_filter_intro (hchoiceMem i) hsh')
        have hholds := list_all_true_elim hL _ hclMem
        unfold clauseHolds at hholds
        rw [evalLit_litOf_choiceBit_false a j, evalLit_litOf_choiceBit_false a i] at hholds
        cases hholds
  | false =>
    cases hR : choicesDisjoint k a with
    | false => rfl
    | true =>
      exfalso
      have hAllTrue : (collisionClauses k).all (clauseHolds a) = true := by
        apply list_all_true_intro
        intro cl hcl
        unfold collisionClauses at hcl
        rcases list_mem_flatMap_elim hcl with ⟨i, hi, hcl1⟩
        rcases list_mem_flatMap_elim hcl1 with ⟨j, hjf, hcl2⟩
        rcases list_mem_filter_elim hjf with ⟨hj, hijDec⟩
        rcases list_mem_flatMap_elim hcl2 with ⟨ci, hci, hcl3⟩
        rcases list_mem_map_elim hcl3 with ⟨cj, hcjf, hclEq⟩
        rcases list_mem_filter_elim hcjf with ⟨hcj, hsh⟩
        cases hclEq
        have hilt : i < k := list_mem_range_lt hi
        have hjlt : j < k := list_mem_range_lt hj
        have hij : i < j := dec_elim hijDec
        cases hcH : clauseHolds a (litOf i ci, litOf j cj) with
        | true => rfl
        | false =>
          exfalso
          have h1f : evalLit a (litOf i ci) = false := by
            cases h1 : evalLit a (litOf i ci) with
            | false => rfl
            | true => unfold clauseHolds at hcH; rw [h1] at hcH; cases hcH
          have h2f : evalLit a (litOf j cj) = false := by
            cases h2 : evalLit a (litOf j cj) with
            | false => rfl
            | true =>
              unfold clauseHolds at hcH
              rw [h1f, h2] at hcH; cases hcH
          have hciEq : ci = choiceBit a i := evalLit_litOf_eq_false_elim a i ci hci h1f
          have hcjEq : cj = choiceBit a j := evalLit_litOf_eq_false_elim a j cj hcj h2f
          have hshEs : sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0))) = true := by
            rw [hes i hilt, hes j hjlt, ← hciEq, ← hcjEq,
                ← hopts i ci hilt (hmemLt2 ci hci), ← hopts j cj hjlt (hmemLt2 cj hcj)]
            exact hsh
          have hdisj := list_all_true_elim (list_all_true_elim hR i hi) j hj
          have hne : i ≠ j := fun heq => nat_not_lt_of_le (Nat.le_refl j) (heq ▸ hij)
          cases bool_or_elim hdisj with
          | inl heqB => exact hne (nat_beq_elim heqB)
          | inr hnotSh =>
            change (!sharesVertex ((getAt es i (0, 0))) ((getAt es j (0, 0)))) = true at hnotSh
            rw [hshEs] at hnotSh; cases hnotSh
      rw [hAllTrue] at hL; cases hL

theorem collision3_sound_complete :
    (assigns 3).all (fun a =>
      (collisionClauses 3).all (clauseHolds a) == choicesDisjoint 3 a) = true := by
  rfl

theorem collision4_sound_complete :
    (assigns 4).all (fun a =>
      (collisionClauses 4).all (clauseHolds a) == choicesDisjoint 4 a) = true := by
  rfl

def oddCycleCls : List (Int × Int) :=
  [(-1, 2), (1, -2), (-2, 3), (2, -3), (-1, -3), (1, 3)]

theorem odd_cycle_paths :
    implPath oddCycleCls [1, 2, 3, -1] = true ∧
    implPath oddCycleCls [-1, -2, -3, 1] = true :=
  ⟨rfl, rfl⟩

theorem odd_cycle_unsat_cert : satAssigns 3 oddCycleCls = [] :=
  unsat_of_impl_cycle 3 oddCycleCls 1 [2, 3, -1] [-2, -3, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem c8_anchor_unsat :
    satAssigns 4 (collisionClauses 4 ++ [(1, 1), (-4, -4)]) = [] := by
  rfl

theorem c8_anchor_sat :
    (satAssigns 4 (collisionClauses 4 ++ [(1, 1), (4, 4)])).length > 0 := by
  decide

-- ============================================================================
-- Section 2: Hall Deletion Threshold on K_{d,2d} vs Sharp Boundary q = 2d - 1
-- ============================================================================

theorem hall_threshold (q d : Nat) (hq : 2 * d ≤ q) : d ≤ q - d := by
  have h1 : d + d ≤ q := by
    have h2 : 2 * d = d + d := by
      change (1 + 1) * d = d + d
      rw [nat_add_mul, Nat.one_mul]
    rw [← h2]; exact hq
  exact nat_le_sub_of_add_le h1

def hasN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else hasN x ys

private theorem hasN_true_elim {x : Nat} {l : List Nat} (h : hasN x l = true) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold hasN at h
    cases (inferInstance : Decidable (x = y)) with
    | isTrue hxy => rw [hxy]; exact List.Mem.head ys
    | isFalse hne =>
      rw [ite_neg hne] at h
      exact List.Mem.tail y (ih h)

private theorem hasN_true_intro {x : Nat} {l : List Nat} (hx : x ∈ l) : hasN x l = true := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    unfold hasN
    cases (inferInstance : Decidable (x = y)) with
    | isTrue hxy => rw [ite_pos hxy]
    | isFalse hne =>
      rw [ite_neg hne]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hm => exact ih hm

private theorem hasN_false_of_not_mem {x : Nat} {l : List Nat} (hx : x ∉ l) :
    hasN x l = false := by
  cases h : hasN x l with
  | false => rfl
  | true => exact absurd (hasN_true_elim h) hx

def insN (x : Nat) (l : List Nat) : List Nat := if hasN x l then l else x :: l

private theorem mem_insN_elim {x y : Nat} {l : List Nat} (h : x ∈ insN y l) :
    x = y ∨ x ∈ l := by
  unfold insN at h
  cases hy : hasN y l with
  | true => rw [hy] at h; exact Or.inr h
  | false =>
    rw [hy] at h
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => exact Or.inr hm

private theorem mem_insN_intro {x y : Nat} {l : List Nat} (h : x = y ∨ x ∈ l) :
    x ∈ insN y l := by
  unfold insN
  cases hy : hasN y l with
  | true =>
    cases h with
    | inl hxy => rw [hxy]; exact hasN_true_elim hy
    | inr hxl => exact hxl
  | false =>
    cases h with
    | inl hxy => rw [hxy]; exact List.Mem.head l
    | inr hxl => exact List.Mem.tail y hxl

inductive ND : List Nat → Prop
  | nil : ND []
  | cons {a : Nat} {l : List Nat} : a ∉ l → ND l → ND (a :: l)

private theorem nd_cons {a : Nat} {l : List Nat} (h : ND (a :: l)) : a ∉ l ∧ ND l := by
  cases h with
  | cons h1 h2 => exact ⟨h1, h2⟩

def eraseN (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseN x ys

private theorem mem_eraseN_of {x a : Nat} {l : List Nat} (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ eraseN a l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    unfold eraseN
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay =>
      rw [ite_pos hay]
      cases hx with
      | head => exact absurd hay.symm hne
      | tail _ hm => exact hm
    | isFalse hne' =>
      rw [ite_neg hne']
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail y (ih hm)

private theorem mem_eraseN_subset {x a : Nat} {l : List Nat} (hx : x ∈ eraseN a l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    unfold eraseN at hx
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay => rw [ite_pos hay] at hx; exact List.Mem.tail y hx
    | isFalse hne =>
      rw [ite_neg hne] at hx
      cases hx with
      | head => exact List.Mem.head ys
      | tail _ hm => exact List.Mem.tail y (ih hm)

private theorem mem_eraseN_ne {x a : Nat} {l : List Nat} (hnd : ND l) (hx : x ∈ eraseN a l) :
    x ≠ a := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    unfold eraseN at hx
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay =>
      rw [ite_pos hay] at hx
      intro hxa
      rw [hxa, hay] at hx
      exact (nd_cons hnd).1 hx
    | isFalse hne =>
      rw [ite_neg hne] at hx
      cases hx with
      | head => intro hya; exact hne hya.symm
      | tail _ hm => exact ih (nd_cons hnd).2 hm

private theorem length_eraseN_lt {a : Nat} {u : List Nat} (ha : a ∈ u) :
    (eraseN a u).length < u.length := by
  induction u with
  | nil => cases ha
  | cons y ys ih =>
    unfold eraseN
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay => rw [ite_pos hay]; exact Nat.le_refl (ys.length + 1)
    | isFalse hne =>
      rw [ite_neg hne]
      cases ha with
      | head => exact absurd rfl hne
      | tail _ hm => exact Nat.succ_le_succ (ih hm)

private theorem length_eraseN_of_mem_nd {a : Nat} {l : List Nat} (hnd : ND l) (ha : a ∈ l) :
    (eraseN a l).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    unfold eraseN
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay => rw [ite_pos hay]; rfl
    | isFalse hne =>
      rw [ite_neg hne]
      cases ha with
      | head => exact absurd rfl hne
      | tail _ hm =>
        change ((eraseN a ys).length + 1) + 1 = ys.length + 1
        rw [ih (nd_cons hnd).2 hm]

private theorem nd_eraseN {a : Nat} {l : List Nat} (h : ND l) : ND (eraseN a l) := by
  induction l with
  | nil => exact ND.nil
  | cons y ys ih =>
    unfold eraseN
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay => rw [ite_pos hay]; exact (nd_cons h).2
    | isFalse hne =>
      rw [ite_neg hne]
      exact ND.cons (fun hy => (nd_cons h).1 (mem_eraseN_subset hy)) (ih (nd_cons h).2)

private theorem hasN_eraseN {x a : Nat} {l : List Nat} (hne : x ≠ a) :
    hasN x (eraseN a l) = hasN x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold eraseN
    cases (inferInstance : Decidable (a = y)) with
    | isTrue hay =>
      rw [ite_pos hay]
      have hxy : x ≠ y := fun h => hne (h.trans hay.symm)
      change hasN x ys = (if x = y then true else hasN x ys)
      rw [ite_neg hxy]
    | isFalse hna =>
      rw [ite_neg hna]
      change (if x = y then true else hasN x (eraseN a ys)) = (if x = y then true else hasN x ys)
      rw [ih]

private theorem length_le_of_subset {r u : List Nat} (hr : ND r)
    (h : ∀ x ∈ r, x ∈ u) : r.length ≤ u.length := by
  induction r generalizing u with
  | nil => exact Nat.zero_le u.length
  | cons a r' ih =>
    have ha : a ∈ u := h a (List.Mem.head r')
    have hnc := nd_cons hr
    have hsub : ∀ x ∈ r', x ∈ eraseN a u := by
      intro x hx
      refine mem_eraseN_of (h x (List.Mem.tail a hx)) ?_
      intro heq; rw [heq] at hx; exact hnc.1 hx
    have h1 := ih (u := eraseN a u) hnc.2 hsub
    have h2 := length_eraseN_lt ha
    exact nat_le_trans (Nat.succ_le_succ h1) h2

def unionN : List (List Nat) → List Nat
  | [] => []
  | r :: rs => r.foldr insN (unionN rs)

private theorem mem_foldr_insN_elim {x : Nat} {r acc : List Nat}
    (h : x ∈ r.foldr insN acc) : x ∈ r ∨ x ∈ acc := by
  induction r with
  | nil => exact Or.inr h
  | cons a r' ih =>
    cases mem_insN_elim h with
    | inl hxa => rw [hxa]; exact Or.inl (List.Mem.head r')
    | inr hrest =>
      cases ih hrest with
      | inl hr => exact Or.inl (List.Mem.tail a hr)
      | inr ha => exact Or.inr ha

private theorem mem_foldr_insN_intro {x : Nat} {r acc : List Nat}
    (h : x ∈ r ∨ x ∈ acc) : x ∈ r.foldr insN acc := by
  induction r with
  | nil =>
    cases h with
    | inl h1 => cases h1
    | inr h2 => exact h2
  | cons a r' ih =>
    apply mem_insN_intro
    cases h with
    | inl hr =>
      cases hr with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr (ih (Or.inl hm))
    | inr ha => exact Or.inr (ih (Or.inr ha))

private theorem mem_unionN_elim {x : Nat} {rows : List (List Nat)}
    (h : x ∈ unionN rows) : ∃ r, r ∈ rows ∧ x ∈ r := by
  induction rows with
  | nil => cases h
  | cons r rs ih =>
    cases mem_foldr_insN_elim h with
    | inl hxr => exact ⟨r, List.Mem.head rs, hxr⟩
    | inr hxrs =>
      rcases ih hxrs with ⟨s, hs, hxs⟩
      exact ⟨s, List.Mem.tail r hs, hxs⟩

private theorem mem_unionN_intro {x : Nat} {rows : List (List Nat)} {r : List Nat}
    (hr : r ∈ rows) (hxr : x ∈ r) : x ∈ unionN rows := by
  induction rows with
  | nil => cases hr
  | cons r' rs ih =>
    cases hr with
    | head => exact mem_foldr_insN_intro (Or.inl hxr)
    | tail _ hm => exact mem_foldr_insN_intro (Or.inr (ih hm))

private theorem nd_insN {x : Nat} {l : List Nat} (h : ND l) : ND (insN x l) := by
  unfold insN
  cases hx : hasN x l with
  | true => exact h
  | false =>
    refine ND.cons ?_ h
    intro hmem
    have ht := hasN_true_intro hmem
    rw [hx] at ht; cases ht

private theorem nd_foldr_insN {r acc : List Nat} (h : ND acc) : ND (r.foldr insN acc) := by
  induction r with
  | nil => exact h
  | cons _ _ ih => exact nd_insN ih

private theorem nd_unionN (rows : List (List Nat)) : ND (unionN rows) := by
  induction rows with
  | nil => exact ND.nil
  | cons _ _ ih => exact nd_foldr_insN ih

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => let s := sublists as; s ++ s.map (a :: ·)

private theorem self_mem_sublists {α : Type} (l : List α) : l ∈ sublists l := by
  induction l with
  | nil => exact List.Mem.head []
  | cons a as ih =>
    exact list_mem_append_right (sublists as) (list_mem_map_intro (a :: ·) ih)

private theorem mem_sublists_members {α : Type} {rows t : List α}
    (ht : t ∈ sublists rows) : ∀ r ∈ t, r ∈ rows := by
  induction rows generalizing t with
  | nil =>
    cases ht with
    | head => intro r hr; cases hr
    | tail _ hn => cases hn
  | cons a as ih =>
    cases list_mem_append_elim ht with
    | inl h1 => intro r hr; exact List.Mem.tail a (ih h1 r hr)
    | inr h2 =>
      rcases list_mem_map_elim h2 with ⟨s, hs, heq⟩
      rw [← heq]
      intro r hr
      cases hr with
      | head => exact List.Mem.head as
      | tail _ hm => exact List.Mem.tail a (ih hs r hm)

private theorem length_sublists {α : Type} {rows t : List α}
    (ht : t ∈ sublists rows) : t.length ≤ rows.length := by
  induction rows generalizing t with
  | nil =>
    cases ht with
    | head => exact Nat.le_refl 0
    | tail _ hn => cases hn
  | cons a as ih =>
    cases list_mem_append_elim ht with
    | inl h1 => exact nat_le_trans (ih h1) (Nat.le_add_right as.length 1)
    | inr h2 =>
      rcases list_mem_map_elim h2 with ⟨s, hs, heq⟩
      rw [← heq]
      exact Nat.succ_le_succ (ih hs)

def hallOk (rows : List (List Nat)) : Bool :=
  (sublists rows).all (fun s => decide (s.length ≤ (unionN s).length))

theorem hall_of_big_rows {rows : List (List Nat)} {d : Nat}
    (hdeg : ∀ r ∈ rows, d ≤ r.length) (hnd : ∀ r ∈ rows, ND r)
    (hn : rows.length ≤ d) : hallOk rows = true := by
  unfold hallOk
  apply list_all_true_intro
  intro s hs
  apply dec_intro
  cases s with
  | nil => exact Nat.zero_le _
  | cons r s' =>
    have hr : r ∈ rows := mem_sublists_members hs r (List.Mem.head s')
    have hsub : ∀ x ∈ r, x ∈ unionN (r :: s') :=
      fun x hx => mem_unionN_intro (List.Mem.head s') hx
    have hle := length_le_of_subset (hnd r hr) hsub
    have hlen := length_sublists hs
    exact nat_le_trans (nat_le_trans hlen hn) (nat_le_trans (hdeg r hr) hle)

private theorem nd_append {l₁ l₂ : List Nat} (h₁ : ND l₁) (h₂ : ND l₂)
    (hdis : ∀ x ∈ l₁, x ∉ l₂) : ND (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons a r ih =>
    have hnc := nd_cons h₁
    refine ND.cons ?_ (ih hnc.2 (fun x hx => hdis x (List.Mem.tail a hx)))
    intro hx
    cases list_mem_append_elim hx with
    | inl hm => exact hnc.1 hm
    | inr hm => exact hdis a (List.Mem.head r) hm

private theorem nd_range (n : Nat) : ND (List.range n) := by
  induction n with
  | zero => exact ND.nil
  | succ k ih =>
    rw [list_range_succ]
    refine nd_append ih (ND.cons (fun h => by cases h) ND.nil) ?_
    intro x hx hx'
    cases hx' with
    | head => exact nat_not_lt_of_le (Nat.le_refl k) (list_mem_range_lt hx)
    | tail _ hn => cases hn

private theorem nd_filter {p : Nat → Bool} {l : List Nat} (h : ND l) : ND (l.filter p) := by
  induction l with
  | nil => exact ND.nil
  | cons a r ih =>
    have hnc := nd_cons h
    change ND (match p a with | true => a :: r.filter p | false => r.filter p)
    cases p a with
    | true =>
      exact ND.cons (fun hx => hnc.1 (list_mem_filter_elim hx).1) (ih hnc.2)
    | false => exact ih hnc.2

private theorem nd_map_add_const (c : Nat) (l : List Nat) (h : ND l) :
    ND (l.map (fun k => c + k)) := by
  induction l with
  | nil => exact ND.nil
  | cons a r ih =>
    have hnc := nd_cons h
    refine ND.cons ?_ (ih hnc.2)
    intro hm
    rcases list_mem_map_elim hm with ⟨k, hk, heq⟩
    have hka : k = a := by
      have h1 := congrArg (· - c) heq
      rw [nat_add_sub_cancel_left, nat_add_sub_cancel_left] at h1
      exact h1
    rw [hka] at hk
    exact hnc.1 hk

private theorem filter_hasN_length {full del : List Nat} (hnd : ND full) (hndd : ND del)
    (hsub : ∀ x ∈ del, x ∈ full) :
    (full.filter (fun x => hasN x del)).length = del.length := by
  induction full generalizing del with
  | nil =>
    cases del with
    | nil => rfl
    | cons x xs => cases hsub x (List.Mem.head xs)
  | cons a rest ih =>
    have hnc := nd_cons hnd
    change (match hasN a del with
            | true => a :: rest.filter (fun x => hasN x del)
            | false => rest.filter (fun x => hasN x del)).length = del.length
    cases ha : hasN a del with
    | true =>
      have had : a ∈ del := hasN_true_elim ha
      have hsub' : ∀ x ∈ eraseN a del, x ∈ rest := by
        intro x hx
        have hxd := mem_eraseN_subset hx
        cases hsub x hxd with
        | head => exact absurd rfl (mem_eraseN_ne hndd hx)
        | tail _ hm => exact hm
      have hcong : rest.filter (fun x => hasN x del) =
                   rest.filter (fun x => hasN x (eraseN a del)) := by
        apply list_filter_congr
        intro x hx
        exact (hasN_eraseN (fun hxa => hnc.1 (by rw [← hxa]; exact hx))).symm
      rw [hcong]
      change (rest.filter (fun x => hasN x (eraseN a del))).length + 1 = del.length
      rw [ih hnc.2 (nd_eraseN hndd) hsub', length_eraseN_of_mem_nd hndd had]
    | false =>
      have hsub' : ∀ x ∈ del, x ∈ rest := by
        intro x hx
        cases hsub x hx with
        | head =>
          have ht := hasN_true_intro hx
          rw [ha] at ht; cases ht
        | tail _ hm => exact hm
      exact ih hnc.2 hndd hsub'

private theorem filter_budget_degree {full del : List Nat} {d : Nat}
    (hnd : ND full) (hndd : ND del) (hsub : ∀ x ∈ del, x ∈ full)
    (hbud : del.length ≤ d) :
    full.length - d ≤ (full.filter (fun x => !hasN x del)).length := by
  have hp := list_length_filter_partition (fun x => hasN x del) full
  have hf := filter_hasN_length hnd hndd hsub
  rw [hf] at hp
  rcases Nat.le_total d full.length with hdf | hfd
  · apply nat_le_of_add_le_add_right (c := d)
    rw [nat_sub_add_of_le hdf, ← hp, Nat.add_comm del.length _]
    exact nat_add_le_add_left hbud _
  · have hsub0 : ∀ a b, a - (a + b) = 0 := by
      intro a b; induction a with
      | zero => rw [Nat.zero_add]; exact Nat.zero_sub b
      | succ m ihm => rw [nat_succ_add, Nat.succ_sub_succ]; exact ihm
    rcases nat_exists_add_of_le hfd with ⟨k, rfl⟩
    rw [hsub0 full.length k]
    exact Nat.zero_le _

def keepRows (d : Nat) (dele : List (List Nat)) : List (List Nat) :=
  ((List.replicate d (List.range (2 * d))).zip dele).map
    (fun (full, del) => full.filter (fun x => !hasN x del))

private theorem mem_zip_replicate {α β : Type} {x : α} {n : Nat} {dele : List β} {p : α × β}
    (h : p ∈ (List.replicate n x).zip dele) : p.1 = x ∧ p.2 ∈ dele := by
  induction n generalizing dele p with
  | zero => cases h
  | succ k ih =>
    cases dele with
    | nil => cases h
    | cons d ds =>
      cases h with
      | head => exact ⟨rfl, List.Mem.head ds⟩
      | tail _ hm =>
        rcases ih hm with ⟨h1, h2⟩
        exact ⟨h1, List.Mem.tail d h2⟩

theorem hall_campaign_complete (d : Nat) (dele : List (List Nat))
    (hlen : dele.length = d)
    (hbud : ∀ dl ∈ dele, dl.length ≤ d)
    (hsub : ∀ dl ∈ dele, ∀ x ∈ dl, x < 2 * d)
    (hnd : ∀ dl ∈ dele, ND dl) :
    hallOk (keepRows d dele) = true := by
  apply hall_of_big_rows (d := d)
  · intro r hr
    rcases list_mem_map_elim hr with ⟨p, hp, heq⟩
    rcases p with ⟨full, del⟩
    rw [← heq]
    rcases mem_zip_replicate hp with ⟨hp1, hp2⟩
    change full = List.range (2 * d) at hp1
    change del ∈ dele at hp2
    change d ≤ (full.filter (fun x => !hasN x del)).length
    rw [hp1]
    have hsub' : ∀ x ∈ del, x ∈ List.range (2 * d) :=
      fun x hx => list_lt_mem_range (hsub del hp2 x hx)
    have hdeg := filter_budget_degree (nd_range (2 * d)) (hnd del hp2) hsub' (hbud del hp2)
    rw [list_length_range] at hdeg
    have h2d : 2 * d - d = d := by
      have : 2 * d = d + d := by change (1 + 1) * d = d + d; rw [nat_add_mul, Nat.one_mul]
      rw [this, nat_add_sub_cancel_left]
    rw [h2d] at hdeg
    exact hdeg
  · intro r hr
    rcases list_mem_map_elim hr with ⟨p, hp, heq⟩
    rcases p with ⟨full, del⟩
    rw [← heq]
    rcases mem_zip_replicate hp with ⟨hp1, _⟩
    change full = List.range (2 * d) at hp1
    change ND (full.filter (fun x => !hasN x del))
    rw [hp1]
    exact nd_filter (nd_range (2 * d))
  · unfold keepRows
    rw [list_length_map, list_length_zip, list_length_replicate, hlen, nat_min_self]
    exact Nat.le_refl d

def boundaryFull (d : Nat) : List (List Nat) :=
  (List.range d).map fun u =>
    List.range (d - 1) ++ (List.range d).map (fun k => (d - 1) + u * d + k)

def boundaryDele (d : Nat) : List (List Nat) :=
  (List.range d).map fun u => (List.range d).map (fun k => (d - 1) + u * d + k)

def boundaryKept (d : Nat) : List (List Nat) :=
  ((boundaryFull d).zip (boundaryDele d)).map
    (fun (f, dl) => f.filter (fun x => !hasN x dl))

theorem boundary_witness_valid_universal (d : Nat) (hd : 1 ≤ d) :
    (boundaryFull d).length = d ∧
    (boundaryDele d).length = d ∧
    (∀ r ∈ boundaryFull d, r.length = 2 * d - 1 ∧ ND r) ∧
    (∀ dl ∈ boundaryDele d, dl.length = d ∧ ND dl) ∧
    (∀ x : Nat, ((boundaryFull d).filter (fun r => hasN x r)).length ≤ d) := by
  have h2d : (d - 1) + d = 2 * d - 1 := by
    rcases nat_exists_add_of_le hd with ⟨m, rfl⟩
    have hm1 : 1 + m - 1 = m := nat_add_sub_cancel_left 1 m
    have hm2 : 2 * (1 + m) - 1 = m + (1 + m) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h2m : 2 * m = m + m := by change (1 + 1) * m = m + m; rw [nat_add_mul, Nat.one_mul]
      rw [h2m]
      change (1 + 1 + (m + m)) - 1 = m + (1 + m)
      rw [Nat.add_assoc 1 1 (m + m), nat_add_sub_cancel_left]
      rw [Nat.add_comm 1 (m + m), Nat.add_assoc m m 1, Nat.add_comm m 1]
    rw [hm1, hm2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold boundaryFull; rw [list_length_map, list_length_range]
  · unfold boundaryDele; rw [list_length_map, list_length_range]
  · intro r hr
    rcases list_mem_map_elim hr with ⟨u, _, heq⟩
    rw [← heq]
    constructor
    · rw [list_length_append, list_length_range, list_length_map, list_length_range, h2d]
    · apply nd_append (nd_range (d - 1)) (nd_map_add_const ((d - 1) + u * d) (List.range d) (nd_range d))
      intro x hx1 hx2
      rcases list_mem_map_elim hx2 with ⟨k, _, hxk⟩
      have hlt : x < d - 1 := list_mem_range_lt hx1
      have hge : d - 1 ≤ x := by
        rw [← hxk, Nat.add_assoc]
        exact Nat.le_add_right (d - 1) (u * d + k)
      exact nat_not_lt_of_le hge hlt
  · intro dl hdl
    rcases list_mem_map_elim hdl with ⟨u, _, heq⟩
    rw [← heq]
    exact ⟨by rw [list_length_map, list_length_range],
           nd_map_add_const ((d - 1) + u * d) (List.range d) (nd_range d)⟩
  · intro x
    have h1 := list_length_filter_le (fun r => hasN x r) (boundaryFull d)
    have h2 : (boundaryFull d).length = d := by unfold boundaryFull; rw [list_length_map, list_length_range]
    rw [h2] at h1
    exact h1

theorem boundary_hall_fails_universal (d : Nat) (hd : 1 ≤ d) :
    hallOk (boundaryKept d) = false := by
  have hkept : boundaryKept d = (List.range d).map (fun _ => List.range (d - 1)) := by
    unfold boundaryKept boundaryFull boundaryDele
    rw [list_zip_map, list_map_map]
    apply list_map_congr
    intro u _
    change ((List.range (d - 1) ++ (List.range d).map (fun k => (d - 1) + u * d + k)).filter
            (fun x => !hasN x ((List.range d).map (fun k => (d - 1) + u * d + k)))) =
           List.range (d - 1)
    rw [list_filter_append]
    have hfirst : (List.range (d - 1)).filter
        (fun x => !hasN x ((List.range d).map (fun k => (d - 1) + u * d + k))) =
        List.range (d - 1) := by
      have hcongr : (List.range (d - 1)).filter
          (fun x => !hasN x ((List.range d).map (fun k => (d - 1) + u * d + k))) =
          (List.range (d - 1)).filter (fun _ => true) := by
        apply list_filter_congr
        intro x hx
        have hnm : x ∉ (List.range d).map (fun k => (d - 1) + u * d + k) := by
          intro hm
          rcases list_mem_map_elim hm with ⟨k, _, hxk⟩
          have hge : d - 1 ≤ x := by
            rw [← hxk, Nat.add_assoc]; exact Nat.le_add_right (d - 1) (u * d + k)
          exact nat_not_lt_of_le hge (list_mem_range_lt hx)
        rw [hasN_false_of_not_mem hnm]; rfl
      rw [hcongr, list_filter_true]
    have hsecond : ((List.range d).map (fun k => (d - 1) + u * d + k)).filter
        (fun x => !hasN x ((List.range d).map (fun k => (d - 1) + u * d + k))) = [] := by
      apply list_filter_nil_of
      intro x hx
      rw [hasN_true_intro hx]; rfl
    rw [hfirst, hsecond, list_append_nil]
  have hlen : (boundaryKept d).length = d := by
    rw [hkept, list_length_map, list_length_range]
  have hunionLe : (unionN (boundaryKept d)).length ≤ d - 1 := by
    have hsub : ∀ x ∈ unionN (boundaryKept d), x ∈ List.range (d - 1) := by
      intro x hx
      rcases mem_unionN_elim hx with ⟨r, hr, hxr⟩
      rw [hkept] at hr
      rcases list_mem_map_elim hr with ⟨_, _, hrEq⟩
      rw [← hrEq] at hxr
      exact hxr
    have hle := length_le_of_subset (nd_unionN (boundaryKept d)) hsub
    rw [list_length_range] at hle
    exact hle
  have hnotLe : ¬ ((boundaryKept d).length ≤ (unionN (boundaryKept d)).length) := by
    intro hle
    rw [hlen] at hle
    have h1 : d ≤ d - 1 := nat_le_trans hle hunionLe
    have h2 : (d - 1) + 1 ≤ d - 1 := by rw [nat_sub_add_of_le hd]; exact h1
    exact nat_not_succ_le_self (d - 1) h2
  unfold hallOk
  exact list_all_false_of_witness (self_mem_sublists (boundaryKept d)) (dec_false_intro hnotLe)

theorem boundary_hall_fails_d1 : hallOk (boundaryKept 1) = false :=
  boundary_hall_fails_universal 1 (Nat.le_refl 1)

theorem boundary_hall_fails_d2 : hallOk (boundaryKept 2) = false :=
  boundary_hall_fails_universal 2 (Nat.succ_le_succ (Nat.zero_le 1))

theorem boundary_hall_fails_d3 : hallOk (boundaryKept 3) = false :=
  boundary_hall_fails_universal 3 (Nat.succ_le_succ (Nat.zero_le 2))

theorem boundary_hall_fails_d4 : hallOk (boundaryKept 4) = false :=
  boundary_hall_fails_universal 4 (Nat.succ_le_succ (Nat.zero_le 3))

theorem boundary_conditions :
    ([1, 2, 3, 4] : List Nat).all (fun d =>
      (boundaryFull d).all (fun r => r.length == 2 * d - 1) &&
      (boundaryDele d).all (fun r => r.length == d) &&
      (List.range ((d - 1) + d * d)).all (fun x =>
        decide (((boundaryFull d).filter (fun r => hasN x r)).length ≤ d))) = true := by
  rfl

def deletionPatterns : List (List Nat) → Nat → List (List (List Nat))
  | [], _ => [[]]
  | r :: rs, d =>
    flatMapL (deletionPatterns rs d) fun rest =>
    ((sublists r).filter (fun s => decide (s.length ≤ d))).map (fun s => s :: rest)

theorem campaign_pattern_counts :
    (deletionPatterns (List.replicate 1 (List.range 2)) 1).length == 3 &&
    (deletionPatterns (List.replicate 2 (List.range 4)) 2).length == 121 := by
  rfl

private theorem nd_sublists {r s : List Nat} (hnd : ND r) (hs : s ∈ sublists r) : ND s := by
  induction r generalizing s with
  | nil =>
    cases hs with
    | head => exact ND.nil
    | tail _ hn => cases hn
  | cons a as ih =>
    have hnc := nd_cons hnd
    cases list_mem_append_elim hs with
    | inl h1 => exact ih hnc.2 h1
    | inr h2 =>
      rcases list_mem_map_elim h2 with ⟨t, ht, heq⟩
      rw [← heq]
      refine ND.cons ?_ (ih hnc.2 ht)
      intro ha
      exact hnc.1 (mem_sublists_members ht a ha)

private theorem deletionPatterns_mem_valid (rows : List (List Nat)) (d : Nat)
    (dele : List (List Nat))
    (hrows_sub : ∀ r ∈ rows, ∀ x ∈ r, x < 2 * d)
    (hrows_nd : ∀ r ∈ rows, ND r)
    (hmem : dele ∈ deletionPatterns rows d) :
    dele.length = rows.length ∧
    (∀ dl ∈ dele, dl.length ≤ d) ∧
    (∀ dl ∈ dele, ∀ x ∈ dl, x < 2 * d) ∧
    (∀ dl ∈ dele, ND dl) := by
  induction rows generalizing dele with
  | nil =>
    cases hmem with
    | head =>
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
    | tail _ hn => cases hn
  | cons r rs ih =>
    unfold deletionPatterns at hmem
    rcases list_mem_flatMap_elim hmem with ⟨rest, hrest, hs⟩
    rcases list_mem_map_elim hs with ⟨s, hsf, heq⟩
    have hsf' := list_mem_filter_elim hsf
    have hsSub : s ∈ sublists r := hsf'.1
    have hsLen : s.length ≤ d := dec_elim hsf'.2
    have hrestV := ih rest
      (fun r' hr' => hrows_sub r' (List.Mem.tail r hr'))
      (fun r' hr' => hrows_nd r' (List.Mem.tail r hr'))
      hrest
    rw [← heq]
    refine ⟨congrArg Nat.succ hrestV.1, ?_, ?_, ?_⟩
    · intro dl hdl
      cases hdl with
      | head => exact hsLen
      | tail _ hm => exact hrestV.2.1 dl hm
    · intro dl hdl x hx
      cases hdl with
      | head => exact hrows_sub r (List.Mem.head rs) x (mem_sublists_members hsSub x hx)
      | tail _ hm => exact hrestV.2.2.1 dl hm x hx
    · intro dl hdl
      cases hdl with
      | head => exact nd_sublists (hrows_nd r (List.Mem.head rs)) hsSub
      | tail _ hm => exact hrestV.2.2.2 dl hm

private theorem mem_replicate_eq {α : Type} {n : Nat} {x y : α}
    (h : y ∈ List.replicate n x) : y = x := by
  induction n with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head => rfl
    | tail _ hm => exact ih hm

theorem hall_campaign_all_patterns (d : Nat) :
    (deletionPatterns (List.replicate d (List.range (2 * d))) d).all
      (fun dele => hallOk (keepRows d dele)) = true := by
  apply list_all_true_intro
  intro dele hdele
  have hvalid := deletionPatterns_mem_valid (List.replicate d (List.range (2 * d))) d dele
    (fun r hr x hx => by rw [mem_replicate_eq hr] at hx; exact list_mem_range_lt hx)
    (fun r hr => by rw [mem_replicate_eq hr]; exact nd_range (2 * d))
    hdele
  rw [list_length_replicate] at hvalid
  exact hall_campaign_complete d dele hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2

theorem hall_campaign_d1_exhaustive :
    (deletionPatterns (List.replicate 1 (List.range 2)) 1).all
      (fun dele => hallOk (keepRows 1 dele)) = true :=
  hall_campaign_all_patterns 1

theorem hall_campaign_d2_exhaustive :
    (deletionPatterns (List.replicate 2 (List.range 4)) 2).all
      (fun dele => hallOk (keepRows 2 dele)) = true :=
  hall_campaign_all_patterns 2

-- ============================================================================
-- Section 3: Irreducible 3-Way Conflicts (Schaefer/Post Majority Closure)
-- ============================================================================

abbrev T3 := Bool × Bool × Bool

def evenRel : List T3 :=
  [(false, false, false), (false, true, true), (true, false, true), (true, true, false)]

def oneHotRel : List T3 :=
  [(true, false, false), (false, true, false), (false, false, true)]

def sixRel : List T3 :=
  [(false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false)]

def allT3 : List T3 :=
  (assigns 3).map (fun a => ((getAt a 0 false), (getAt a 1 false), (getAt a 2 false)))

def eqT3 (a b : T3) : Bool := eqB a.1 b.1 && eqB a.2.1 b.2.1 && eqB a.2.2 b.2.2

private theorem eqT3_elim {a b : T3} (h : eqT3 a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    first | rfl | cases h

private theorem eqT3_refl (a : T3) : eqT3 a a = true := by
  rcases a with ⟨a1, a2, a3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> rfl

private theorem mem_of_memBy_eqT3 {x : T3} {l : List T3} (h : memBy eqT3 x l = true) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    cases bool_or_elim h with
    | inl hxy => rw [eqT3_elim hxy]; exact List.Mem.head ys
    | inr hys => exact List.Mem.tail y (ih hys)

private theorem not_mem_of_memBy_eqT3_false {x : T3} {l : List T3}
    (h : memBy eqT3 x l = false) : x ∉ l := by
  intro hm
  induction l with
  | nil => cases hm
  | cons y ys ih =>
    cases hm with
    | head =>
      change (eqT3 x x || memBy eqT3 x ys) = false at h
      rw [eqT3_refl x] at h
      cases h
    | tail _ hys =>
      change (eqT3 x y || memBy eqT3 x ys) = false at h
      cases hxy : eqT3 x y with
      | true => rw [hxy] at h; cases h
      | false => rw [hxy] at h; exact ih h hys

def evalLit3 (t : T3) (l : Int) : Bool :=
  if eqI l 1 then t.1 else if eqI l (-1) then !t.1
  else if eqI l 2 then t.2.1 else if eqI l (-2) then !t.2.1
  else if eqI l 3 then t.2.2 else if eqI l (-3) then !t.2.2
  else false

def clauseHolds3 (t : T3) (c : Int × Int) : Bool := evalLit3 t c.1 || evalLit3 t c.2

def sols3 (cls : List (Int × Int)) : List T3 :=
  allT3.filter (fun t => cls.all (clauseHolds3 t))

def majBool (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

def maj3 (a b c : T3) : T3 :=
  (majBool a.1 b.1 c.1, majBool a.2.1 b.2.1 c.2.1, majBool a.2.2 b.2.2 c.2.2)

private theorem majBool_not (a b c : Bool) :
    majBool (!a) (!b) (!c) = !(majBool a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem majBool_or_preserve (x₁ y₁ x₂ y₂ x₃ y₃ : Bool)
    (h₁ : (x₁ || y₁) = true) (h₂ : (x₂ || y₂) = true) (h₃ : (x₃ || y₃) = true) :
    (majBool x₁ x₂ x₃ || majBool y₁ y₂ y₃) = true := by
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases x₃ <;> cases y₃ <;>
    first | rfl | exact Bool.noConfusion h₁ | exact Bool.noConfusion h₂ | exact Bool.noConfusion h₃

private theorem evalLit3_maj3 (a b c : T3) (l : Int) :
    evalLit3 (maj3 a b c) l = majBool (evalLit3 a l) (evalLit3 b l) (evalLit3 c l) := by
  unfold evalLit3 maj3
  cases (eqI l 1) with
  | true => rfl
  | false =>
    cases (eqI l (-1)) with
    | true => exact (majBool_not a.1 b.1 c.1).symm
    | false =>
      cases (eqI l 2) with
      | true => rfl
      | false =>
        cases (eqI l (-2)) with
        | true => exact (majBool_not a.2.1 b.2.1 c.2.1).symm
        | false =>
          cases (eqI l 3) with
          | true => rfl
          | false =>
            cases (eqI l (-3)) with
            | true => exact (majBool_not a.2.2 b.2.2 c.2.2).symm
            | false => rfl

theorem twocnf_maj3_closed (cls : List (Int × Int)) (a b c : T3)
    (ha : cls.all (clauseHolds3 a) = true)
    (hb : cls.all (clauseHolds3 b) = true)
    (hc : cls.all (clauseHolds3 c) = true) :
    cls.all (clauseHolds3 (maj3 a b c)) = true := by
  apply list_all_true_intro
  intro cl hcl
  unfold clauseHolds3
  rw [evalLit3_maj3 a b c cl.1, evalLit3_maj3 a b c cl.2]
  exact majBool_or_preserve _ _ _ _ _ _
    (list_all_true_elim ha cl hcl)
    (list_all_true_elim hb cl hcl)
    (list_all_true_elim hc cl hcl)

private theorem mem_allT3 (t : T3) : t ∈ allT3 := by
  rcases t with ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> exact mem_of_memBy_eqT3 rfl

theorem no_2cnf_of_maj3_violation (rel : List T3) (a b c : T3)
    (ha : a ∈ rel) (hb : b ∈ rel) (hc : c ∈ rel) (hnm : maj3 a b c ∉ rel) :
    ¬ ∃ cls : List (Int × Int), ∀ t : T3, t ∈ sols3 cls ↔ t ∈ rel := by
  intro h
  rcases h with ⟨cls, hcls⟩
  have h1 := (list_mem_filter_elim ((hcls a).mpr ha)).2
  have h2 := (list_mem_filter_elim ((hcls b).mpr hb)).2
  have h3 := (list_mem_filter_elim ((hcls c).mpr hc)).2
  have hmSat := twocnf_maj3_closed cls a b c h1 h2 h3
  have hmSols : maj3 a b c ∈ sols3 cls := list_mem_filter_intro (mem_allT3 (maj3 a b c)) hmSat
  exact hnm ((hcls (maj3 a b c)).mp hmSols)

def nubP : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | a :: r => let s := nubP r; if memBy eqB2 a s then s else a :: s

theorem even_proj_full :
    ((nubP (evenRel.map (fun t => (t.1, t.2.1)))).length == 4 &&
     (nubP (evenRel.map (fun t => (t.1, t.2.2)))).length == 4 &&
     (nubP (evenRel.map (fun t => (t.2.1, t.2.2)))).length == 4) = true := by
  rfl

theorem even_maj_violation :
    maj3 (true, true, false) (true, false, true) (false, true, true) =
      (true, true, true) ∧ (true, true, true) ∉ evenRel :=
  ⟨rfl, not_mem_of_memBy_eqT3_false rfl⟩

theorem even_no_2cnf :
    ¬ ∃ cls : List (Int × Int), ∀ t : T3, t ∈ sols3 cls ↔ t ∈ evenRel :=
  no_2cnf_of_maj3_violation evenRel
    (true, true, false) (true, false, true) (false, true, true)
    (mem_of_memBy_eqT3 rfl) (mem_of_memBy_eqT3 rfl)
    (mem_of_memBy_eqT3 rfl) (not_mem_of_memBy_eqT3_false rfl)

theorem onehot_maj_violation :
    maj3 (true, false, false) (false, true, false) (false, false, true) =
      (false, false, false) ∧ (false, false, false) ∉ oneHotRel :=
  ⟨rfl, not_mem_of_memBy_eqT3_false rfl⟩

theorem onehot_no_2cnf :
    ¬ ∃ cls : List (Int × Int), ∀ t : T3, t ∈ sols3 cls ↔ t ∈ oneHotRel :=
  no_2cnf_of_maj3_violation oneHotRel
    (true, false, false) (false, true, false) (false, false, true)
    (mem_of_memBy_eqT3 rfl) (mem_of_memBy_eqT3 rfl)
    (mem_of_memBy_eqT3 rfl) (not_mem_of_memBy_eqT3_false rfl)

theorem six_proj_full :
    ((nubP (sixRel.map (fun t => (t.1, t.2.1)))).length == 4 &&
     (nubP (sixRel.map (fun t => (t.1, t.2.2)))).length == 4 &&
     (nubP (sixRel.map (fun t => (t.2.1, t.2.2)))).length == 4) = true := by
  rfl

theorem six_maj_violation :
    maj3 (false, false, true) (false, true, false) (true, false, false) =
      (false, false, false) ∧ (false, false, false) ∉ sixRel :=
  ⟨rfl, not_mem_of_memBy_eqT3_false rfl⟩

theorem six_no_2cnf :
    ¬ ∃ cls : List (Int × Int), ∀ t : T3, t ∈ sols3 cls ↔ t ∈ sixRel :=
  no_2cnf_of_maj3_violation sixRel
    (false, false, true) (false, true, false) (true, false, false)
    (mem_of_memBy_eqT3 rfl) (mem_of_memBy_eqT3 rfl)
    (mem_of_memBy_eqT3 rfl) (not_mem_of_memBy_eqT3_false rfl)

-- ============================================================================
-- Section 4: Centered Adjacency, Trace Identity, Paley(13) SOS & Eigenbases
-- ============================================================================

def divNatAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a < b then 0
    else 1 + divNatAux fuel (a - b) b

def divNat (a b : Nat) : Nat :=
  if b = 0 then 0 else divNatAux (a + 1) a b

private theorem divNatAux_mul_add (q r k fuel : Nat) (hr : r < k) (hf : q < fuel) :
    divNatAux fuel (q * k + r) k = q := by
  induction q generalizing fuel with
  | zero =>
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero 0)
    | succ f =>
      unfold divNatAux
      rw [Nat.zero_mul, Nat.zero_add, ite_pos hr]
  | succ q' ih =>
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      unfold divNatAux
      have hge : k ≤ (q' + 1) * k + r := by
        rw [nat_add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm (q' * k) (k + r)]
        rw [Nat.add_assoc]
        exact Nat.le_add_right k (r + q' * k)
      rw [ite_neg (nat_not_lt_of_le hge)]
      have hsub : ((q' + 1) * k + r) - k = q' * k + r := by
        rw [nat_add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm k r, ← Nat.add_assoc]
        exact nat_add_sub_cancel_right (q' * k + r) k
      rw [hsub, ih f (Nat.le_of_succ_le_succ hf), Nat.add_comm 1 q']

private theorem divNat_mul_add (q r k : Nat) (hr : r < k) :
    divNat (q * k + r) k = q := by
  have hkpos : 0 < k := nat_lt_of_le_of_lt (Nat.zero_le r) hr
  have hkne : k ≠ 0 := fun h => by rw [h] at hkpos; exact Nat.not_lt_zero 0 hkpos
  unfold divNat
  rw [ite_neg hkne]
  have hle : q ≤ q * k + r := by
    have h1 : q * 1 ≤ q * k := nat_mul_le_mul_left hkpos q
    rw [Nat.mul_one] at h1
    exact nat_le_trans h1 (Nat.le_add_right (q * k) r)
  exact divNatAux_mul_add q r k (q * k + r + 1) hr (Nat.succ_le_succ hle)

private theorem divNat_lt_zero (a k : Nat) (ha : a < k) : divNat a k = 0 := by
  have h := divNat_mul_add 0 a k ha
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

private theorem divNat_eq_one {a k : Nat} (h1 : k ≤ a) (h2 : a < 2 * k) : divNat a k = 1 := by
  rcases nat_exists_add_of_le h1 with ⟨r, rfl⟩
  have hr : r < k := by
    have h2k : 2 * k = k + k := by change (1 + 1) * k = k + k; rw [nat_add_mul, Nat.one_mul]
    rw [h2k] at h2
    have : r + k < k + k := by rw [Nat.add_comm]; exact h2
    change r + k + 1 ≤ k + k at this
    rw [← nat_succ_add] at this
    exact nat_le_of_add_le_add_right this
  have h := divNat_mul_add 1 r k hr
  rw [Nat.one_mul] at h
  exact h

private theorem divNat_ge_two {a k : Nat} (hk : 0 < k) (h : 2 * k ≤ a) : 2 ≤ divNat a k := by
  rcases nat_exists_add_of_le h with ⟨t, rfl⟩
  have hne : k ≠ 0 := fun h0 => by rw [h0] at hk; exact Nat.not_lt_zero 0 hk
  unfold divNat
  rw [ite_neg hne]
  have h2k : 2 * k = k + k := by change (1 + 1) * k = k + k; rw [nat_add_mul, Nat.one_mul]
  have hstep1 : ¬ (2 * k + t < k) := nat_not_lt_of_le (by rw [h2k, Nat.add_assoc]; exact Nat.le_add_right k (k + t))
  have hsub1 : (2 * k + t) - k = k + t := by
    rw [h2k, Nat.add_assoc, nat_add_sub_cancel_left]
  have hstep2 : ¬ (k + t < k) := nat_not_lt_of_le (Nat.le_add_right k t)
  have hpos2 : 2 * k + t = (k + t) + k := by rw [h2k, Nat.add_assoc, Nat.add_comm k (k + t)]
  rcases nat_exists_add_of_le hk with ⟨k', hk'⟩
  have hk1 : k = k' + 1 := by rw [hk', Nat.add_comm]
  have hfuel : 2 * k + t = (k + t + k') + 1 := by
    rw [hpos2, hk1, ← Nat.add_assoc]
  change 2 ≤ divNatAux (2 * k + t + 1) (2 * k + t) k
  unfold divNatAux
  rw [ite_neg hstep1, hsub1]
  rw [hfuel]
  unfold divNatAux
  rw [ite_neg hstep2]
  rw [← Nat.add_assoc]
  exact Nat.le_add_right 2 _

def circ (n : Nat) (dists : List Nat) : List (List Int) :=
  (List.range n).map fun i =>
  (List.range n).map fun j =>
    let d1 := if Nat.ble j i then i - j else i + n - j
    let d2 := if Nat.ble i j then j - i else j + n - i
    if hasN d1 dists || hasN d2 dists then 1 else 0

def cliques (n k : Nat) : List (List Int) :=
  (List.range n).map fun i =>
  (List.range n).map fun j =>
    if i != j && divNat i k == divNat j k then 1 else 0

def paley13 : List (List Int) := circ 13 [1, 3, 4, 9, 10, 12]
def circ12 : List (List Int) := circ 12 [1, 6]
def circ8 : List (List Int) := circ 8 [1, 4]
def lift8 : List (List Int) := cliques 8 4
def lift12 : List (List Int) := cliques 12 4
def circ11 : List (List Int) := circ 11 [1, 2]

def matSum (M : List (List Int)) : Int := sumI (M.map sumI)

def centered (n b : Int) (M : List (List Int)) : List (List Int) :=
  M.map (fun r => r.map (fun a => n * a - b))

def traceMul (M : List (List Int)) : Int :=
  sumI (M.zipWith dotI (transposeL M))

private theorem transposeL_centered (n : Nat) (b : Int) (A : List (List Int))
    (hlen : ∀ r ∈ A, r.length = n) :
    transposeL (centered (Int.ofNat n) b A) = centered (Int.ofNat n) b (transposeL A) := by
  cases A with
  | nil => rfl
  | cons r rs =>
    have hr : r.length = n := hlen r (List.Mem.head rs)
    unfold centered transposeL
    change (List.range (r.map (fun a => Int.ofNat n * a - b)).length).map
             (fun j => ((r :: rs).map (fun row => row.map (fun a => Int.ofNat n * a - b))).map
               (fun row => (getAt row j 0))) =
           ((List.range r.length).map (fun j => (r :: rs).map (fun row => (getAt row j 0)))).map
             (fun col => col.map (fun a => Int.ofNat n * a - b))
    rw [list_length_map, list_map_map]
    apply list_map_congr
    intro j hj
    have hjlt : j < n := by rw [← hr]; exact list_mem_range_lt hj
    rw [list_map_map, list_map_map]
    apply list_map_congr
    intro row hrow
    exact list_getD_map_of_lt (fun a => Int.ofNat n * a - b) row j 0 0 (by rw [hlen row hrow]; exact hjlt)

private theorem traceMul_sym (M : List (List Int)) (h : transposeL M = M) :
    traceMul M = matSum (M.map (fun r => r.map (fun x => x * x))) := by
  unfold traceMul matSum
  rw [h, list_zipWith_self, list_map_map]
  apply sumI_map_congr
  intro r _
  unfold dotI
  rw [list_zipWith_self]

theorem trace_centered_identity (n : Nat) (b : Int) (A : List (List Int))
    (hn : A.length = n)
    (hlen : ∀ r ∈ A, r.length = n)
    (hsym : transposeL A = A)
    (hbin : ∀ r ∈ A, ∀ x ∈ r, x = 0 ∨ x = 1)
    (hreg : ∀ r ∈ A, sumI r = b) :
    traceMul (centered (Int.ofNat n) b A) =
      Int.ofNat n * Int.ofNat n * b * (Int.ofNat n - b) := by
  have hsym' : transposeL (centered (Int.ofNat n) b A) = centered (Int.ofNat n) b A := by
    rw [transposeL_centered n b A hlen, hsym]
  rw [traceMul_sym _ hsym']
  unfold centered matSum
  rw [list_map_map, list_map_map]
  have hrowSq : ∀ r ∈ A,
      sumI ((r.map (fun a => Int.ofNat n * a - b)).map (fun x => x * x)) =
      Int.ofNat n * Int.ofNat n * b - Int.ofNat n * (b * b) := by
    intro r hr
    rw [list_map_map]
    have hbinSq : ∀ a ∈ r,
        (Int.ofNat n * a - b) * (Int.ofNat n * a - b) =
        (Int.ofNat n * Int.ofNat n - 2 * Int.ofNat n * b) * a + b * b := by
      intro a ha
      cases hbin r hr a ha with
      | inl h0 =>
        rw [h0, int_mul_zero, int_mul_zero, int_zero_add]
        rw [int_sub_eq_add_neg, int_zero_add, int_neg_mul, int_mul_neg, int_neg_neg]
      | inr h1 =>
        rw [h1, int_mul_one, int_mul_one]
        -- (N - b)*(N - b) = (N*N - 2*N*b) + b*b
        let N : Int := Int.ofNat n
        have h2N : (2 : Int) * N * b = N * b + N * b := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [h2, int_add_mul, int_one_mul, int_add_mul]
        calc
          (N - b) * (N - b)
            = N * (N - b) - b * (N - b) := int_sub_mul N b (N - b)
          _ = (N * N - N * b) - (b * N - b * b) := by rw [int_mul_sub, int_mul_sub]
          _ = (N * N + -(N * b)) + (-(N * b) + b * b) := by
                rw [int_mul_comm b N, int_sub_eq_add_neg, int_sub_eq_add_neg,
                    int_sub_eq_add_neg, int_neg_add, int_neg_neg]
          _ = (N * N + (-(N * b) + -(N * b))) + b * b := by
                rw [int_add_assoc (N * N) (-(N * b)) _, ← int_add_assoc (-(N * b)) (-(N * b)) (b * b),
                    ← int_add_assoc (N * N) _ (b * b)]
          _ = (N * N - 2 * N * b) + b * b := by
                rw [← int_neg_add, ← h2N, ← int_sub_eq_add_neg]
    rw [sumI_map_congr hbinSq, sumI_map_add, sumI_map_mul_left, list_map_id,
        sumI_map_const, hreg r hr, hlen r hr]
    let N : Int := Int.ofNat n
    have h2Nb : (2 : Int) * N * b * b = N * (b * b) + N * (b * b) := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, int_add_mul, int_one_mul, int_add_mul, int_add_mul, int_mul_assoc]
    change (N * N - 2 * N * b) * b + N * (b * b) = N * N * b - N * (b * b)
    rw [int_sub_mul, h2Nb, int_sub_eq_add_neg, int_neg_add,
        int_add_assoc (N * N * b) _ (N * (b * b)),
        int_add_assoc (-(N * (b * b))) (-(N * (b * b))) (N * (b * b)),
        int_add_left_neg, int_add_zero, ← int_sub_eq_add_neg]
  rw [sumI_map_congr hrowSq, sumI_map_const, hn]
  let N : Int := Int.ofNat n
  calc
    N * (N * N * b - N * (b * b))
      = N * (N * N * b) - N * (N * (b * b)) := int_mul_sub _ _ _
    _ = N * N * b * N - N * N * b * b := by
          rw [int_mul_comm N (N * N * b), ← int_mul_assoc N N (b * b),
              ← int_mul_assoc (N * N) b b]
    _ = N * N * b * (N - b) := (int_mul_sub _ _ _).symm

theorem centered_rowsum_zero (n : Nat) (b : Int) (r : List Int)
    (hlen : r.length = n) (hreg : sumI r = b) :
    sumI (r.map (fun a => Int.ofNat n * a - b)) = 0 := by
  rw [sumI_map_sub, sumI_map_mul_left, list_map_id, sumI_map_const, hreg, hlen, int_sub_self]

private def paley13_lit : List (List Int) := [
    [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1],
    [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0],
    [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1],
    [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1],
    [1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0],
    [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0],
    [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0],
    [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1],
    [1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1],
    [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0],
    [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
    [1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0]
  ]
private def circ12_lit : List (List Int) := [
    [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
  ]
private def circ8_lit : List (List Int) := [
    [0, 1, 0, 0, 1, 0, 0, 1],
    [1, 0, 1, 0, 0, 1, 0, 0],
    [0, 1, 0, 1, 0, 0, 1, 0],
    [0, 0, 1, 0, 1, 0, 0, 1],
    [1, 0, 0, 1, 0, 1, 0, 0],
    [0, 1, 0, 0, 1, 0, 1, 0],
    [0, 0, 1, 0, 0, 1, 0, 1],
    [1, 0, 0, 1, 0, 0, 1, 0]
  ]
private def lift8_lit : List (List Int) := [
    [0, 1, 1, 1, 0, 0, 0, 0],
    [1, 0, 1, 1, 0, 0, 0, 0],
    [1, 1, 0, 1, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 0, 1],
    [0, 0, 0, 0, 1, 1, 1, 0]
  ]
private def lift12_lit : List (List Int) := [
    [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0]
  ]
private def circ11_lit : List (List Int) := [
    [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
    [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1],
    [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1],
    [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0]
  ]
private def paleyM_lit : List (List Int) := [
    [-6, 7, -6, 7, 7, -6, -6, -6, -6, 7, 7, -6, 7],
    [7, -6, 7, -6, 7, 7, -6, -6, -6, -6, 7, 7, -6],
    [-6, 7, -6, 7, -6, 7, 7, -6, -6, -6, -6, 7, 7],
    [7, -6, 7, -6, 7, -6, 7, 7, -6, -6, -6, -6, 7],
    [7, 7, -6, 7, -6, 7, -6, 7, 7, -6, -6, -6, -6],
    [-6, 7, 7, -6, 7, -6, 7, -6, 7, 7, -6, -6, -6],
    [-6, -6, 7, 7, -6, 7, -6, 7, -6, 7, 7, -6, -6],
    [-6, -6, -6, 7, 7, -6, 7, -6, 7, -6, 7, 7, -6],
    [-6, -6, -6, -6, 7, 7, -6, 7, -6, 7, -6, 7, 7],
    [7, -6, -6, -6, -6, 7, 7, -6, 7, -6, 7, -6, 7],
    [7, 7, -6, -6, -6, -6, 7, 7, -6, 7, -6, 7, -6],
    [-6, 7, 7, -6, -6, -6, -6, 7, 7, -6, 7, -6, 7],
    [7, -6, 7, 7, -6, -6, -6, -6, 7, 7, -6, 7, -6]
  ]

private theorem paley13_eq_lit : paley13 = paley13_lit := by rfl
private theorem circ12_eq_lit : circ12 = circ12_lit := by rfl
private theorem circ8_eq_lit : circ8 = circ8_lit := by rfl
private theorem lift8_eq_lit : lift8 = lift8_lit := by rfl
private theorem lift12_eq_lit : lift12 = lift12_lit := by rfl
private theorem circ11_eq_lit : circ11 = circ11_lit := by rfl

def getE (M : List (List Int)) (i j : Nat) : Int := (getAt ((getAt M i [])) j 0)

def edgeSumL (M : List (List Int)) (s t : List Nat) : Int :=
  sumI (s.map (fun i => sumI (t.map (fun j => getE M i j))))

def isSimpleRegularHost (n b : Nat) (A : List (List Int)) : Bool :=
  A.length == n &&
  A.all (fun r => r.length == n) &&
  eqLLI (transposeL A) A &&
  A.all (fun r => r.all (fun x => eqI x 0 || eqI x 1)) &&
  (List.range n).all (fun i => eqI (getE A i i) 0) &&
  A.all (fun r => eqI (sumI r) (Int.ofNat b))

private theorem trace_of_simple_regular (n b : Nat) (A : List (List Int))
    (h : isSimpleRegularHost n b A = true) :
    traceMul (centered (Int.ofNat n) (Int.ofNat b) A) =
      Int.ofNat n * Int.ofNat n * Int.ofNat b * (Int.ofNat n - Int.ofNat b) := by
  unfold isSimpleRegularHost at h
  have ⟨h1, hregB⟩ := bool_and_elim h
  have ⟨h2, _hdiag⟩ := bool_and_elim h1
  have ⟨h3, hbinB⟩ := bool_and_elim h2
  have ⟨h4, hsymB⟩ := bool_and_elim h3
  have ⟨hnB, hlenB⟩ := bool_and_elim h4
  exact trace_centered_identity n (Int.ofNat b) A
    (nat_beq_elim hnB)
    (fun r hr => nat_beq_elim (list_all_true_elim hlenB r hr))
    (eqLLI_elim hsymB)
    (fun r hr x hx =>
      match bool_or_elim (list_all_true_elim (list_all_true_elim hbinB r hr) x hx) with
      | Or.inl h0 => Or.inl (eqI_elim h0)
      | Or.inr h1 => Or.inr (eqI_elim h1))
    (fun r hr => eqI_elim (list_all_true_elim hregB r hr))

private theorem paley13_host_ok : isSimpleRegularHost 13 6 paley13_lit = true := by rfl
private theorem circ12_host_ok : isSimpleRegularHost 12 3 circ12_lit = true := by rfl
private theorem circ8_host_ok : isSimpleRegularHost 8 3 circ8_lit = true := by rfl
private theorem lift8_host_ok : isSimpleRegularHost 8 3 lift8_lit = true := by rfl
private theorem lift12_host_ok : isSimpleRegularHost 12 3 lift12_lit = true := by rfl
private theorem circ11_host_ok : isSimpleRegularHost 11 4 circ11_lit = true := by rfl

theorem trace_paley13 : traceMul (centered 13 6 paley13) = 7098 := by
  rw [paley13_eq_lit]; exact trace_of_simple_regular 13 6 paley13_lit paley13_host_ok
theorem trace_circ12 : traceMul (centered 12 3 circ12) = 3888 := by
  rw [circ12_eq_lit]; exact trace_of_simple_regular 12 3 circ12_lit circ12_host_ok
theorem trace_circ8 : traceMul (centered 8 3 circ8) = 960 := by
  rw [circ8_eq_lit]; exact trace_of_simple_regular 8 3 circ8_lit circ8_host_ok
theorem trace_lift8 : traceMul (centered 8 3 lift8) = 960 := by
  rw [lift8_eq_lit]; exact trace_of_simple_regular 8 3 lift8_lit lift8_host_ok
theorem trace_lift12 : traceMul (centered 12 3 lift12) = 3888 := by
  rw [lift12_eq_lit]; exact trace_of_simple_regular 12 3 lift12_lit lift12_host_ok
theorem trace_circ11 : traceMul (centered 11 4 circ11) = 3388 := by
  rw [circ11_eq_lit]; exact trace_of_simple_regular 11 4 circ11_lit circ11_host_ok

/-! ## Paley(13) Exact Minimal Polynomial & Universal SOS Spectral Bound -/

def paleyM : List (List Int) := centered 13 6 paley13

private theorem paleyM_eq_lit : paleyM = paleyM_lit := by
  unfold paleyM; rw [paley13_eq_lit]; rfl

theorem paleyM_sym : transposeL paleyM = paleyM := by
  rw [paleyM_eq_lit]; rfl

private theorem paleyM_lit_sym : transposeL paleyM_lit = paleyM_lit := by rfl

theorem paley13_matrix_minpoly :
    matAdd (matMul paleyM paleyM) (matScale 13 paleyM) =
      matSub (matScale 507 (idMat 13)) (constMat 13 13 39) := by
  rw [paleyM_eq_lit]
  unfold matMul
  rw [paleyM_lit_sym]
  rfl

def paleyW (k : Nat) : List Int :=
  (List.range 13).map (fun i => if i = k then 1 else if i = 0 then -1 else 0)

theorem paley_zero_eigen :
    matVec paleyM (List.replicate 13 1) = List.replicate 13 0 := by
  rw [paleyM_eq_lit]; rfl

private theorem paleyM_dims :
    paleyM.length = 13 ∧ (∀ r ∈ paleyM, r.length = 13) := by
  rw [paleyM_eq_lit]
  refine ⟨rfl, ?_⟩
  have hall : paleyM_lit.all (fun r => r.length == 13) = true := by rfl
  intro r hr
  exact nat_beq_elim (list_all_true_elim hall r hr)

private theorem paley13_vec_minpoly (v : List Int) (hv : v.length = 13) (hsum : sumI v = 0) :
    vecAdd (matVec paleyM (matVec paleyM v)) (vecScale 13 (matVec paleyM v)) = vecScale 507 v := by
  have hdims := paleyM_dims
  have hM2len : (matMul paleyM paleyM).length = 13 := by
    unfold matMul; rw [list_length_map, hdims.1]
  have hM2rows : ∀ r ∈ matMul paleyM paleyM, r.length = 13 := by
    intro r hr
    rcases list_mem_map_elim hr with ⟨_, _, heq⟩
    rw [← heq, list_length_map, paleyM_sym, hdims.1]
  have hScLen : (matScale 13 paleyM).length = 13 := by
    unfold matScale; rw [list_length_map, hdims.1]
  have hScRows : ∀ r ∈ matScale 13 paleyM, r.length = 13 := by
    intro r hr
    rcases list_mem_map_elim hr with ⟨row, hrow, heq⟩
    rw [← heq]; unfold vecScale; rw [list_length_map, hdims.2 row hrow]
  have hIdScLen : (matScale 507 (idMat 13)).length = 13 := by rfl
  have hIdScRows : ∀ r ∈ matScale 507 (idMat 13), r.length = 13 := by
    have hall : (matScale 507 (idMat 13)).all (fun r => r.length == 13) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  have hCLen : (constMat 13 13 39).length = 13 := rfl
  have hCRows : ∀ r ∈ constMat 13 13 39, r.length = 13 := by
    have hall : (constMat 13 13 39).all (fun r => r.length == 13) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  have hEq := congrArg (fun M => matVec M v) paley13_matrix_minpoly
  rw [matVec_matAdd _ _ v (hM2len.trans hScLen.symm)
        (fun r hr => (hM2rows r hr).trans hv.symm)
        (fun r hr => (hScRows r hr).trans hv.symm)] at hEq
  rw [matVec_matMul paleyM paleyM v 13 hdims.1 hdims.2 hdims.2 hv (Nat.zero_lt_succ 12)] at hEq
  rw [matVec_matScale] at hEq
  rw [matVec_matSub _ _ v (hIdScLen.trans hCLen.symm)
        (fun r hr => (hIdScRows r hr).trans hv.symm)
        (fun r hr => (hCRows r hr).trans hv.symm)] at hEq
  rw [matVec_matScale, matVec_idMat 13 v hv, matVec_constMat 13 13 39 v hv,
      hsum, int_mul_zero] at hEq
  rw [vecSub_zero_right (vecScale 507 v) 13 (by unfold vecScale; rw [list_length_map, hv])] at hEq
  exact hEq

theorem paley_minpoly_cert :
    let M2 := matMul paleyM paleyM
    (List.range 12).all (fun idx =>
      let w := paleyW (idx + 1)
      eqLI (vecAdd (matVec M2 w) (vecScale 13 (matVec paleyM w)))
        (vecScale 507 w)) = true := by
  have hdims := paleyM_dims
  have hwOk : (List.range 12).all (fun idx =>
      (paleyW (idx + 1)).length == 13 && eqI (sumI (paleyW (idx + 1))) 0) = true := by rfl
  apply list_all_true_intro
  intro idx hidx
  have hok := bool_and_elim (list_all_true_elim hwOk idx hidx)
  have hwLen : (paleyW (idx + 1)).length = 13 := nat_beq_elim hok.1
  have hwSum : sumI (paleyW (idx + 1)) = 0 := eqI_elim hok.2
  change eqLI (vecAdd (matVec (matMul paleyM paleyM) (paleyW (idx + 1)))
        (vecScale 13 (matVec paleyM (paleyW (idx + 1)))))
        (vecScale 507 (paleyW (idx + 1))) = true
  rw [matVec_matMul paleyM paleyM (paleyW (idx + 1)) 13 hdims.1 hdims.2 hdims.2 hwLen (Nat.zero_lt_succ 12)]
  rw [paley13_vec_minpoly (paleyW (idx + 1)) hwLen hwSum]
  exact eqLI_refl _

theorem paley13_sos_identity (v : List Int) (hv : v.length = 13) (hsum : sumI v = 0) :
    3 * dotI (matVec paleyM v) (matVec paleyM v) +
    dotI (vecAdd (matVec paleyM v) (vecScale 26 v))
         (vecAdd (matVec paleyM v) (vecScale 26 v)) =
    2704 * dotI v v := by
  let y := matVec paleyM v
  have hdims := paleyM_dims
  have hyLen : y.length = 13 := by
    change (paleyM.map _).length = 13
    rw [list_length_map, hdims.1]
  have hMyLen : (matVec paleyM y).length = 13 := by
    change (paleyM.map _).length = 13
    rw [list_length_map, hdims.1]
  have h13yLen : (vecScale 13 y).length = 13 := by
    unfold vecScale; rw [list_length_map, hyLen]
  have h26vLen : (vecScale 26 v).length = 13 := by
    unfold vecScale; rw [list_length_map, hv]
  have hAddLen : (vecAdd y (vecScale 26 v)).length = 13 := by
    unfold vecAdd; rw [list_length_zipWith, hyLen, h26vLen, nat_min_self]
  have hMinDot : dotI y y + 13 * dotI v y = 507 * dotI v v := by
    have hmp := congrArg (dotI v) (paley13_vec_minpoly v hv hsum)
    rw [dotI_vecAdd_right v (matVec paleyM y) (vecScale 13 y)
          (hMyLen.trans hv.symm) (h13yLen.trans hv.symm)] at hmp
    rw [dotI_vecScale_right, dotI_vecScale_right] at hmp
    have hsymDot : dotI v (matVec paleyM y) = dotI y y := by
      have h1 := dotI_matVec_transpose paleyM v y 13 13 hdims.1 hv hyLen hdims.2 (Nat.zero_lt_succ 12)
      rw [paleyM_sym] at h1
      exact h1
    rw [hsymDot] at hmp
    exact hmp
  have hExpand :
      dotI (vecAdd y (vecScale 26 v)) (vecAdd y (vecScale 26 v)) =
      dotI y y + 52 * dotI v y + 676 * dotI v v := by
    rw [dotI_vecAdd_left y (vecScale 26 v) (vecAdd y (vecScale 26 v))
          (hyLen.trans hAddLen.symm) (h26vLen.trans hAddLen.symm)]
    rw [dotI_vecAdd_right y y (vecScale 26 v) rfl (h26vLen.trans hyLen.symm)]
    rw [dotI_vecAdd_right (vecScale 26 v) y (vecScale 26 v)
          (hyLen.trans h26vLen.symm) rfl]
    rw [dotI_vecScale_right, dotI_vecScale_left, dotI_vecScale_left, dotI_vecScale_right]
    rw [dotI_comm y v, int_add_assoc, ← int_add_assoc (26 * dotI v y) (26 * dotI v y) _]
    have h52 : 26 * dotI v y + 26 * dotI v y = 52 * dotI v y := by
      rw [← int_add_mul]; rfl
    have h676 : 26 * (26 * dotI v v) = 676 * dotI v v := by
      rw [← int_mul_assoc]; rfl
    rw [h52, h676, ← int_add_assoc]
  change 3 * dotI y y + dotI (vecAdd y (vecScale 26 v)) (vecAdd y (vecScale 26 v)) = 2704 * dotI v v
  rw [hExpand, ← int_add_assoc, ← int_add_assoc]
  have h4y : 3 * dotI y y + dotI y y = 4 * dotI y y := by
    have : 3 * dotI y y + 1 * dotI y y = (3 + 1) * dotI y y := (int_add_mul 3 1 (dotI y y)).symm
    rw [int_one_mul] at this
    exact this
  have h4x13 : 52 * dotI v y = 4 * (13 * dotI v y) := by
    rw [← int_mul_assoc]; rfl
  rw [h4y, h4x13, ← int_mul_add, hMinDot, ← int_mul_assoc, ← int_add_mul]
  rfl

theorem paley13_spectral_criterion_universal (v : List Int) (hv : v.length = 13) (hsum : sumI v = 0) :
    3 * dotI (matVec paleyM v) (matVec paleyM v) ≤ 16 * 169 * dotI v v ∧
    (0 < dotI v v → dotI (matVec paleyM v) (matVec paleyM v) < 25 * 169 * dotI v v) := by
  have hsos := paley13_sos_identity v hv hsum
  have h16 : (16 : Int) * 169 = 2704 := rfl
  constructor
  · rw [h16]
    exact int_le_of_add_nonneg hsos (dotI_nonneg _)
  · intro hpos
    apply int_lt_of_mul_pos_lt (k := 3) (int_zero_lt_ofNat_succ 2)
    have hrem : 3 * dotI (matVec paleyM v) (matVec paleyM v) +
                (dotI (vecAdd (matVec paleyM v) (vecScale 26 v))
                      (vecAdd (matVec paleyM v) (vecScale 26 v)) +
                 9971 * dotI v v) =
                3 * (25 * 169 * dotI v v) := by
      rw [← int_add_assoc, hsos, ← int_add_mul, ← int_mul_assoc, ← int_mul_assoc]
      rfl
    apply int_lt_of_add_pos hrem
    have h9971 : 0 < 9971 * dotI v v :=
      int_pos_mul_pos (int_zero_lt_ofNat_succ 9970) hpos
    rw [int_add_comm]
    exact int_pos_of_nonneg_add_pos h9971 (dotI_nonneg _)

def paleyRayleighWitness : List Int :=
  [30, -30, 13, -13, 0, 13, 0, 0, 0, -13, 0, 13, -13]

theorem paley13_rayleigh_lower_witness :
    paleyRayleighWitness.length = 13 ∧
    sumI paleyRayleighWitness = 0 ∧
    0 < dotI paleyRayleighWitness paleyRayleighWitness ∧
    53 * 169 * dotI paleyRayleighWitness paleyRayleighWitness <
      10 * dotI (matVec paleyM paleyRayleighWitness) (matVec paleyM paleyRayleighWitness) := by
  rw [paleyM_eq_lit]
  decide

/-! ## Complete Invertible Eigenbases for Clique Lifts -/

theorem linear_indep_of_right_inv (B C : List (List Int)) (k : Int) (n : Nat)
    (hk : k ≠ 0) (hn : 0 < n)
    (hBlen : B.length = n) (hBrows : ∀ r ∈ B, r.length = n)
    (hClen : C.length = n) (hCrows : ∀ r ∈ C, r.length = n)
    (hInv : matMul B C = matScale k (idMat n)) :
    ∀ x : List Int, x.length = n →
      matVec (transposeL B) x = List.replicate n 0 →
      x = List.replicate n 0 := by
  intro x hx hBx
  have htrB : (transposeL B).length = n := by
    cases B with
    | nil => cases hBlen; exact absurd hn (Nat.not_lt_zero 0)
    | cons r rs =>
      change ((List.range r.length).map _).length = n
      rw [list_length_map, list_length_range, hBrows r (List.Mem.head rs)]
  have htrBrows : ∀ r ∈ transposeL B, r.length = n := by
    cases B with
    | nil => cases hBlen; exact absurd hn (Nat.not_lt_zero 0)
    | cons r₀ rs =>
      intro col hcol
      rcases list_mem_map_elim hcol with ⟨j, _, heq⟩
      rw [← heq, list_length_map, hBlen]
  have htrC : (transposeL C).length = n := by
    cases C with
    | nil => cases hClen; exact absurd hn (Nat.not_lt_zero 0)
    | cons r rs =>
      change ((List.range r.length).map _).length = n
      rw [list_length_map, list_length_range, hCrows r (List.Mem.head rs)]
  have htrCrows : ∀ r ∈ transposeL C, r.length = n := by
    cases C with
    | nil => cases hClen; exact absurd hn (Nat.not_lt_zero 0)
    | cons r₀ rs =>
      intro col hcol
      rcases list_mem_map_elim hcol with ⟨j, _, heq⟩
      rw [← heq, list_length_map, hClen]
  -- Prove dotI (matVec B v) x = 0 for every standard basis vector v = e_j,
  -- equivalently matVec (transposeL (matMul B C)) x = vecScale k x = 0!
  -- Actually: for any y of length n, dotI (matVec (matMul B C) y) x = dotI (matVec C y) (matVec (transposeL B) x) = 0.
  -- Taking y = x gives k * dotI x x = 0 -> dotI x x = 0 -> x = 0!
  -- Wait: even simpler! Take y = e_j (each standard basis vector), OR just prove dotI x x = 0 -> x = 0!
  have hdot0 : dotI x x = 0 := by
    have h1 : dotI x (matVec (matMul B C) x) = k * dotI x x := by
      rw [hInv, matVec_matScale, matVec_idMat n x hx, dotI_vecScale_right]
    have h2 : dotI x (matVec (matMul B C) x) =
              dotI (matVec (transposeL B) x) (matVec C x) := by
      rw [matVec_matMul B C x n hClen hCrows hBrows hx hn]
      have hCxLen : (matVec C x).length = n := by
        change (C.map _).length = n; rw [list_length_map, hClen]
      exact dotI_matVec_transpose B x (matVec C x) n n hBlen hx hCxLen hBrows hn
    rw [hBx] at h2
    rw [dotI_comm (List.replicate n 0) (matVec C x), dotI_zero_right] at h2
    have hkdot : k * dotI x x = 0 := h1.symm.trans h2
    cases int_mul_eq_zero_elim hkdot with
    | inl hk0 => exact absurd hk0 hk
    | inr hd0 => exact hd0
  clear hInv hBx htrB htrBrows htrC htrCrows hBlen hBrows hClen hCrows hk hn B C k
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons _ _ => cases hx
  | succ m ih =>
    cases x with
    | nil => cases hx
    | cons a r =>
      change a * a + dotI r r = 0 at hdot0
      have ha2 : a * a = 0 := by
        have h1 : 0 ≤ a * a := int_sq_nonneg a
        have h2 : 0 ≤ dotI r r := dotI_nonneg r
        change Int.NonNeg (a * a - 0) at h1
        change Int.NonNeg (dotI r r - 0) at h2
        rw [int_sub_zero] at h1 h2
        rcases int_nonneg_elim h1 with ⟨na, hna⟩
        rcases int_nonneg_elim h2 with ⟨nr, hnr⟩
        rw [hna, hnr] at hdot0
        have hsum0 : na + nr = 0 := Int.ofNat.inj hdot0
        cases na with
        | zero => exact hna
        | succ na' =>
          rw [nat_succ_add] at hsum0
          exact Nat.noConfusion hsum0
      have ha0 : a = 0 := by
        cases int_mul_eq_zero_elim ha2 with
        | inl h => exact h
        | inr h => exact h
      rw [ha2, int_zero_add] at hdot0
      rw [ha0, ih r (Nat.succ.inj hx) hdot0]
      rfl

def lift8Basis : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, -1, -1, -1, -1],
   [1, -1, 0, 0, 0, 0, 0, 0],
   [0, 1, -1, 0, 0, 0, 0, 0],
   [0, 0, 1, -1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, -1, 0, 0],
   [0, 0, 0, 0, 0, 1, -1, 0],
   [0, 0, 0, 0, 0, 0, 1, -1]]

def lift8InvScaled : List (List Int) :=
  [[1, 1, 6, 4, 2, 0, 0, 0],
   [1, 1, -2, 4, 2, 0, 0, 0],
   [1, 1, -2, -4, 2, 0, 0, 0],
   [1, 1, -2, -4, -6, 0, 0, 0],
   [1, -1, 0, 0, 0, 6, 4, 2],
   [1, -1, 0, 0, 0, -2, 4, 2],
   [1, -1, 0, 0, 0, -2, -4, 2],
   [1, -1, 0, 0, 0, -2, -4, -6]]

def lift8Lams : List Int := [0, 3, -1, -1, -1, -1, -1, -1]

private def lift8M_lit : List (List Int) := [
    [-3, 5, 5, 5, -3, -3, -3, -3],
    [5, -3, 5, 5, -3, -3, -3, -3],
    [5, 5, -3, 5, -3, -3, -3, -3],
    [5, 5, 5, -3, -3, -3, -3, -3],
    [-3, -3, -3, -3, -3, 5, 5, 5],
    [-3, -3, -3, -3, 5, -3, 5, 5],
    [-3, -3, -3, -3, 5, 5, -3, 5],
    [-3, -3, -3, -3, 5, 5, 5, -3]
  ]
private def lift8InvT_lit : List (List Int) := [
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, -1, -1, -1, -1],
    [6, -2, -2, -2, 0, 0, 0, 0],
    [4, 4, -4, -4, 0, 0, 0, 0],
    [2, 2, 2, -6, 0, 0, 0, 0],
    [0, 0, 0, 0, 6, -2, -2, -2],
    [0, 0, 0, 0, 4, 4, -4, -4],
    [0, 0, 0, 0, 2, 2, 2, -6]
  ]
private def id8_8_lit : List (List Int) := [
    [8, 0, 0, 0, 0, 0, 0, 0],
    [0, 8, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, 0, 0, 0, 0],
    [0, 0, 0, 0, 8, 0, 0, 0],
    [0, 0, 0, 0, 0, 8, 0, 0],
    [0, 0, 0, 0, 0, 0, 8, 0],
    [0, 0, 0, 0, 0, 0, 0, 8]
  ]

private theorem lift8M_eq_lit : centered 8 3 lift8 = lift8M_lit := by rw [lift8_eq_lit]; rfl
private theorem lift8InvT_eq_lit : transposeL lift8InvScaled = lift8InvT_lit := by rfl
private theorem id8_8_eq_lit : matScale 8 (idMat 8) = id8_8_lit := by rfl

private theorem lift8_inv_eq : matMul lift8Basis lift8InvScaled = matScale 8 (idMat 8) := by
  unfold matMul
  rw [lift8InvT_eq_lit, id8_8_eq_lit]
  rfl

theorem lift8_eigen_basis_complete :
    (lift8Basis.zip lift8Lams).all (fun (v, lam) =>
      eqLI (matVec (centered 8 3 lift8) v) (v.map (fun x => 8 * lam * x))) = true ∧
    matMul lift8Basis lift8InvScaled = matScale 8 (idMat 8) ∧
    (∀ x : List Int, x.length = 8 →
      matVec (transposeL lift8Basis) x = List.replicate 8 0 →
      x = List.replicate 8 0) := by
  have hEig : (lift8Basis.zip lift8Lams).all (fun (v, lam) =>
      eqLI (matVec (centered 8 3 lift8) v) (v.map (fun x => 8 * lam * x))) = true := by
    rw [lift8M_eq_lit]; rfl
  have hInv : matMul lift8Basis lift8InvScaled = matScale 8 (idMat 8) := lift8_inv_eq
  refine ⟨hEig, hInv, ?_⟩
  have hBrows : ∀ r ∈ lift8Basis, r.length = 8 := by
    have hall : lift8Basis.all (fun r => r.length == 8) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  have hCrows : ∀ r ∈ lift8InvScaled, r.length = 8 := by
    have hall : lift8InvScaled.all (fun r => r.length == 8) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  exact linear_indep_of_right_inv lift8Basis lift8InvScaled 8 8
    (fun h => by cases h) (Nat.zero_lt_succ 7) rfl hBrows rfl hCrows hInv

def lift12Basis : List (List Int) :=
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0],
   [1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, -1],
   [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]]

def lift12InvScaled : List (List Int) :=
  [[1, 1, 1, 9, 6, 3, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, -3, 6, 3, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, -3, -6, 3, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, -3, -6, -9, 0, 0, 0, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, 9, 6, 3, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, -3, 6, 3, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, -3, -6, 3, 0, 0, 0],
   [1, -2, 1, 0, 0, 0, -3, -6, -9, 0, 0, 0],
   [1, 1, -2, 0, 0, 0, 0, 0, 0, 9, 6, 3],
   [1, 1, -2, 0, 0, 0, 0, 0, 0, -3, 6, 3],
   [1, 1, -2, 0, 0, 0, 0, 0, 0, -3, -6, 3],
   [1, 1, -2, 0, 0, 0, 0, 0, 0, -3, -6, -9]]

def lift12Lams : List Int := [0, 3, 3, -1, -1, -1, -1, -1, -1, -1, -1, -1]

private def lift12M_lit : List (List Int) := [
    [-3, 9, 9, 9, -3, -3, -3, -3, -3, -3, -3, -3],
    [9, -3, 9, 9, -3, -3, -3, -3, -3, -3, -3, -3],
    [9, 9, -3, 9, -3, -3, -3, -3, -3, -3, -3, -3],
    [9, 9, 9, -3, -3, -3, -3, -3, -3, -3, -3, -3],
    [-3, -3, -3, -3, -3, 9, 9, 9, -3, -3, -3, -3],
    [-3, -3, -3, -3, 9, -3, 9, 9, -3, -3, -3, -3],
    [-3, -3, -3, -3, 9, 9, -3, 9, -3, -3, -3, -3],
    [-3, -3, -3, -3, 9, 9, 9, -3, -3, -3, -3, -3],
    [-3, -3, -3, -3, -3, -3, -3, -3, -3, 9, 9, 9],
    [-3, -3, -3, -3, -3, -3, -3, -3, 9, -3, 9, 9],
    [-3, -3, -3, -3, -3, -3, -3, -3, 9, 9, -3, 9],
    [-3, -3, -3, -3, -3, -3, -3, -3, 9, 9, 9, -3]
  ]
private def lift12InvT_lit : List (List Int) := [
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, -2, -2, -2, -2, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2],
    [9, -3, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 6, -6, -6, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 3, 3, -9, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 9, -3, -3, -3, 0, 0, 0, 0],
    [0, 0, 0, 0, 6, 6, -6, -6, 0, 0, 0, 0],
    [0, 0, 0, 0, 3, 3, 3, -9, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 9, -3, -3, -3],
    [0, 0, 0, 0, 0, 0, 0, 0, 6, 6, -6, -6],
    [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, -9]
  ]
private theorem lift12M_eq_lit : centered 12 3 lift12 = lift12M_lit := by rw [lift12_eq_lit]; rfl
private theorem lift12InvT_eq_lit : transposeL lift12InvScaled = lift12InvT_lit := by rfl

private theorem lift12_inv_eq : matMul lift12Basis lift12InvScaled = matScale 12 (idMat 12) := by
  unfold matMul
  rw [lift12InvT_eq_lit]
  rfl

theorem lift12_eigen_basis_complete :
    (lift12Basis.zip lift12Lams).all (fun (v, lam) =>
      eqLI (matVec (centered 12 3 lift12) v) (v.map (fun x => 12 * lam * x))) = true ∧
    matMul lift12Basis lift12InvScaled = matScale 12 (idMat 12) ∧
    (∀ x : List Int, x.length = 12 →
      matVec (transposeL lift12Basis) x = List.replicate 12 0 →
      x = List.replicate 12 0) := by
  have hEig : (lift12Basis.zip lift12Lams).all (fun (v, lam) =>
      eqLI (matVec (centered 12 3 lift12) v) (v.map (fun x => 12 * lam * x))) = true := by
    rw [lift12M_eq_lit]; rfl
  have hInv : matMul lift12Basis lift12InvScaled = matScale 12 (idMat 12) := lift12_inv_eq
  refine ⟨hEig, hInv, ?_⟩
  have hBrows : ∀ r ∈ lift12Basis, r.length = 12 := by
    have hall : lift12Basis.all (fun r => r.length == 12) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  have hCrows : ∀ r ∈ lift12InvScaled, r.length = 12 := by
    have hall : lift12InvScaled.all (fun r => r.length == 12) = true := by rfl
    intro r hr; exact nat_beq_elim (list_all_true_elim hall r hr)
  exact linear_indep_of_right_inv lift12Basis lift12InvScaled 12 12
    (fun h => by cases h) (Nat.zero_lt_succ 11) rfl hBrows rfl hCrows hInv

-- ============================================================================
-- Section 5: BEC Hosts & Universal Clique-Lift Obstructions
-- ============================================================================

theorem hosts_valid_and_bec_boundaries :
    isSimpleRegularHost 13 6 paley13 = true ∧
    isSimpleRegularHost 12 3 circ12 = true ∧
    isSimpleRegularHost 8 3 circ8 = true ∧
    isSimpleRegularHost 8 3 lift8 = true ∧
    isSimpleRegularHost 12 3 lift12 = true ∧
    isSimpleRegularHost 11 4 circ11 = true ∧
    (1 + 1) * (6 + 1) = paley13.length + 1 ∧
    (2 + 1) * (3 + 1) ≤ circ12.length + 1 ∧
    (1 + 1) * (3 + 1) ≤ circ8.length + 1 ∧
    (1 + 1) * (3 + 1) ≤ lift8.length + 1 ∧
    (2 + 1) * (3 + 1) ≤ lift12.length + 1 ∧
    (1 + 1) * (4 + 1) ≤ circ11.length + 1 := by
  rw [paley13_eq_lit, circ12_eq_lit, circ8_eq_lit, lift8_eq_lit, lift12_eq_lit, circ11_eq_lit]
  exact ⟨paley13_host_ok, circ12_host_ok, circ8_host_ok, lift8_host_ok, lift12_host_ok,
    circ11_host_ok, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem lift_obstruction (b : Int) (hb : 2 ≤ b) : (b - 1) * (b - 1) < b * b := by
  change Int.NonNeg (b - 2) at hb
  rcases int_nonneg_elim hb with ⟨m, hm⟩
  have hbm : b = Int.ofNat (m + 2) := by
    have := congrArg (· + 2) hm
    rw [int_sub_add_cancel] at this
    exact this
  rw [hbm]
  have hdiff : Int.ofNat (m + 2) * Int.ofNat (m + 2) -
               ((Int.ofNat (m + 2) - 1) * (Int.ofNat (m + 2) - 1) + 1) =
               Int.ofNat (2 * m + 2) := by
    have hm1 : Int.ofNat (m + 2) - 1 = Int.ofNat (m + 1) := by
      change Int.ofNat ((m + 1) + 1) - (0 + 1) = Int.ofNat (m + 1)
      rw [int_ofNat_succ_sub_one]
    rw [hm1, ← int_ofNat_mul, ← int_ofNat_mul]
    change Int.ofNat ((m + 2) * (m + 2)) - Int.ofNat ((m + 1) * (m + 1) + 1) = Int.ofNat (2 * m + 2)
    have hnat : (m + 2) * (m + 2) = ((m + 1) * (m + 1) + 1) + (2 * m + 2) := by
      have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add]
        have h2m : m * 2 + 2 * m = 4 * m := by
          rw [Nat.mul_comm m 2, ← nat_add_mul]
        rw [Nat.add_assoc (m * m) (m * 2) (2 * m + 4),
            ← Nat.add_assoc (m * 2) (2 * m) 4, h2m, ← Nat.add_assoc]
      have h2 : ((m + 1) * (m + 1) + 1) + (2 * m + 2) = m * m + 4 * m + 4 := by
        rw [nat_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have h2m : 2 * m = m + m := by change (1 + 1) * m = m + m; rw [nat_add_mul, Nat.one_mul]
        rw [h2m]
        have h4m : 4 * m = ((m + m) + m) + m := by
          change (((1 + 1) + 1) + 1) * m = ((m + m) + m) + m
          rw [nat_add_mul, nat_add_mul, nat_add_mul, Nat.one_mul]
        rw [h4m]
        calc
          (m * m + m + (m + 1) + 1) + (m + m + 2)
            = (m * m + m + m + (1 + 1)) + (m + m + 2) := by
                rw [← Nat.add_assoc (m * m + m) m 1, Nat.add_assoc (m * m + m + m) 1 1]
          _ = (m * m + m + m + (m + m)) + (2 + 2) := nat_add_4 _ 2 (m + m) 2
          _ = m * m + (((m + m) + m) + m) + 4 := by
                rw [Nat.add_assoc (m * m) m m, Nat.add_assoc (m * m) (m + m) (m + m),
                    ← Nat.add_assoc (m + m) m m]
      rw [h1, h2]
    rw [hnat, int_ofNat_add, int_sub_eq_add_neg, int_add_comm _ (Int.ofNat (2 * m + 2)),
        int_add_assoc, int_add_right_neg, int_add_zero]
  change Int.NonNeg (Int.ofNat (m + 2) * Int.ofNat (m + 2) -
                     ((Int.ofNat (m + 2) - 1) * (Int.ofNat (m + 2) - 1) + 1))
  rw [hdiff]
  exact Int.NonNeg.mk (2 * m + 2)

private theorem range_split_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero =>
    change List.range (a + 0) = List.range a ++ []
    rw [Nat.add_zero, list_append_nil]
  | succ k ih =>
    rw [← Nat.add_assoc, list_range_succ, ih, list_range_succ, list_map_append, list_append_assoc]
    rfl

private theorem sumI_range_indicator_neq (k i : Nat) (hi : i < k) :
    sumI ((List.range k).map (fun j => if i != j then (1 : Int) else 0)) = Int.ofNat (k - 1) := by
  have hle : i + 1 ≤ k := hi
  rcases nat_exists_add_of_le hle with ⟨r, hr⟩
  have hkr : k - 1 = i + r := by
    rw [hr, Nat.add_assoc i 1 r, Nat.add_comm 1 r, ← Nat.add_assoc i r 1]
    exact nat_add_sub_cancel_right (i + r) 1
  rw [hkr, hr]
  rw [range_split_add (i + 1) r, list_map_append, sumI_append]
  rw [list_range_succ i, list_map_append, sumI_append]
  have h1 : sumI ((List.range i).map (fun j => if i != j then (1 : Int) else 0)) = Int.ofNat i := by
    have hc : sumI ((List.range i).map (fun j => if i != j then (1 : Int) else 0)) =
              sumI ((List.range i).map (fun _ => (1 : Int))) := by
      apply sumI_map_congr
      intro j hj
      have hne : i ≠ j := fun h => by
        have hlt := list_mem_range_lt hj
        rw [h] at hlt
        exact nat_not_lt_of_le (Nat.le_refl j) hlt
      change (if (!(i == j)) then (1 : Int) else 0) = 1
      rw [nat_beq_false_intro hne]; rfl
    rw [hc, sumI_map_const, list_length_range, int_mul_one]
  have h2 : sumI ([i].map (fun j => if i != j then (1 : Int) else 0)) = 0 := by
    change (if (!(i == i)) then (1 : Int) else 0) + 0 = 0
    rw [nat_beq_intro rfl]; rfl
  have h3 : sumI (((List.range r).map (fun j => (i + 1) + j)).map
                  (fun j => if i != j then (1 : Int) else 0)) = Int.ofNat r := by
    rw [list_map_map]
    have hc : sumI ((List.range r).map (fun j => if i != ((i + 1) + j) then (1 : Int) else 0)) =
              sumI ((List.range r).map (fun _ => (1 : Int))) := by
      apply sumI_map_congr
      intro j _
      have hne : i ≠ (i + 1) + j := by
        intro h
        have hlt : i < (i + 1) + j := by
          rw [nat_succ_add]; exact Nat.succ_le_succ (Nat.le_add_right i j)
        rw [← h] at hlt
        exact nat_not_succ_le_self i hlt
      change (if (!(i == (i + 1) + j)) then (1 : Int) else 0) = 1
      rw [nat_beq_false_intro hne]; rfl
    rw [hc, sumI_map_const, list_length_range, int_mul_one]
  rw [h1, h2, h3, int_add_zero, int_ofNat_add]

def cliqueContrastVec (m b : Nat) : List Int :=
  let k := b + 1
  (List.range (m * k)).map (fun i => if i < k then (1 : Int) else if i < 2 * k then -1 else 0)

theorem clique_lift_eigen_obstruction_universal (m b : Nat) (hm : 2 ≤ m) (hb : 2 ≤ b) :
    let k := b + 1
    let n := m * k
    let v := cliqueContrastVec m b
    let M := centered (Int.ofNat n) (Int.ofNat b) (cliques n k)
    v.length = n ∧
    sumI v = 0 ∧
    dotI v v = 2 * Int.ofNat k ∧
    matVec M v = v.map (fun x => Int.ofNat n * Int.ofNat b * x) ∧
    (Int.ofNat b - 1) * (Int.ofNat b - 1) < Int.ofNat b * Int.ofNat b := by
  let k := b + 1
  let n := m * k
  let v := cliqueContrastVec m b
  let M := centered (Int.ofNat n) (Int.ofNat b) (cliques n k)
  have hkpos : 0 < k := Nat.zero_lt_succ b
  have h2k : 2 * k = k + k := by change (1 + 1) * k = k + k; rw [nat_add_mul, Nat.one_mul]
  rcases nat_exists_add_of_le hm with ⟨m', hm'⟩
  have hnSplit : n = (k + k) + m' * k := by
    change m * k = (k + k) + m' * k
    rw [hm', nat_add_mul, h2k]
  have hvLen : v.length = n := by
    unfold v cliqueContrastVec; rw [list_length_map, list_length_range]
  have hvVal : ∀ j, j < n →
      (getAt v j 0) = (if j < k then (1 : Int) else if j < 2 * k then -1 else 0) := by
    intro j hj
    unfold v cliqueContrastVec
    rw [list_getD_map_of_lt _ (List.range n) j 0 0 (by rw [list_length_range]; exact hj)]
    rw [list_getD_range_of_lt 0 hj]
  have hvSplit : v = List.replicate k (1 : Int) ++
                     List.replicate k (-1 : Int) ++
                     List.replicate (m' * k) (0 : Int) := by
    unfold v cliqueContrastVec
    change (List.range n).map (fun i => if i < k then (1 : Int) else if i < 2 * k then -1 else 0) = _
    rw [hnSplit, range_split_add (k + k) (m' * k), range_split_add k k]
    rw [list_map_append, list_map_append]
    have hp1 : (List.range k).map (fun i => if i < k then (1 : Int) else if i < 2 * k then -1 else 0) =
               List.replicate k (1 : Int) := by
      apply list_ext_getD 0
      · rw [list_length_map, list_length_range, list_length_replicate]
      · intro j hj
        have hjlt : j < k := by rw [list_length_map, list_length_range] at hj; exact hj
        rw [list_getD_map_of_lt _ (List.range k) j 0 0 (by rw [list_length_range]; exact hjlt)]
        rw [list_getD_range_of_lt 0 hjlt, ite_pos hjlt]
        exact (list_getD_replicate_of_lt k j (1 : Int) 0 hjlt).symm
    have hp2 : ((List.range k).map (fun j => k + j)).map
                 (fun i => if i < k then (1 : Int) else if i < 2 * k then -1 else 0) =
               List.replicate k (-1 : Int) := by
      rw [list_map_map]
      apply list_ext_getD 0
      · rw [list_length_map, list_length_range, list_length_replicate]
      · intro j hj
        have hjlt : j < k := by rw [list_length_map, list_length_range] at hj; exact hj
        rw [list_getD_map_of_lt _ (List.range k) j 0 0 (by rw [list_length_range]; exact hjlt)]
        rw [list_getD_range_of_lt 0 hjlt]
        have hnot1 : ¬ (k + j < k) := nat_not_lt_of_le (Nat.le_add_right k j)
        have hlt2 : k + j < 2 * k := by rw [h2k]; exact nat_add_lt_add_left hjlt k
        rw [ite_neg hnot1, ite_pos hlt2]
        exact (list_getD_replicate_of_lt k j (-1 : Int) 0 hjlt).symm
    have hp3 : ((List.range (m' * k)).map (fun j => (k + k) + j)).map
                 (fun i => if i < k then (1 : Int) else if i < 2 * k then -1 else 0) =
               List.replicate (m' * k) (0 : Int) := by
      rw [list_map_map]
      apply list_ext_getD 0
      · rw [list_length_map, list_length_range, list_length_replicate]
      · intro j hj
        have hjlt : j < m' * k := by rw [list_length_map, list_length_range] at hj; exact hj
        rw [list_getD_map_of_lt _ (List.range (m' * k)) j 0 0 (by rw [list_length_range]; exact hjlt)]
        rw [list_getD_range_of_lt 0 hjlt]
        have hnot1 : ¬ ((k + k) + j < k) :=
          nat_not_lt_of_le (by rw [Nat.add_assoc]; exact Nat.le_add_right k (k + j))
        have hnot2 : ¬ ((k + k) + j < 2 * k) := by
          rw [h2k]; exact nat_not_lt_of_le (Nat.le_add_right (k + k) j)
        rw [ite_neg hnot1, ite_neg hnot2]
        exact (list_getD_replicate_of_lt (m' * k) j (0 : Int) 0 hjlt).symm
    rw [hp1, hp2, hp3]
  have hsumRep : ∀ t (c : Int), sumI (List.replicate t c) = Int.ofNat t * c := by
    intro t c
    induction t with
    | zero => exact (int_zero_mul c).symm
    | succ s ihs =>
      change c + sumI (List.replicate s c) = Int.ofNat (s + 1) * c
      rw [ihs, int_ofNat_succ_mul, int_add_comm]
  have hvSum : sumI v = 0 := by
    rw [hvSplit, sumI_append, sumI_append, hsumRep, hsumRep, hsumRep,
        int_mul_one, int_mul_neg, int_mul_one, int_mul_zero, int_add_right_neg, int_add_zero]
  have hvDot : dotI v v = 2 * Int.ofNat k := by
    have hdotApp : ∀ (a b : List Int), dotI (a ++ b) (a ++ b) = dotI a a + dotI b b := by
      intro a b
      induction a with
      | nil => exact (int_zero_add _).symm
      | cons x xs ihx =>
        change x * x + dotI (xs ++ b) (xs ++ b) = (x * x + dotI xs xs) + dotI b b
        rw [ihx, int_add_assoc]
    have hdotRep : ∀ t (c : Int), dotI (List.replicate t c) (List.replicate t c) = Int.ofNat t * (c * c) := by
      intro t c
      induction t with
      | zero => exact (int_zero_mul _).symm
      | succ s ihs =>
        change c * c + dotI (List.replicate s c) (List.replicate s c) = Int.ofNat (s + 1) * (c * c)
        rw [ihs, int_ofNat_succ_mul, int_add_comm]
    rw [hvSplit, hdotApp, hdotApp, hdotRep, hdotRep, hdotRep]
    have h1 : (1 : Int) * 1 = 1 := rfl
    have hm1 : (-1 : Int) * (-1) = 1 := rfl
    have h0 : (0 : Int) * 0 = 0 := rfl
    rw [h1, hm1, h0, int_mul_one, int_mul_zero, int_add_zero]
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, int_add_mul, int_one_mul]
  have hEig : matVec M v = v.map (fun x => Int.ofNat n * Int.ofNat b * x) := by
    apply list_ext_getD 0
    · unfold matVec M centered cliques
      rw [list_length_map, list_length_map, list_length_map, list_length_range, list_length_map, hvLen]
    · intro i hi
      have hMlen : M.length = n := by
        unfold M centered cliques; rw [list_length_map, list_length_map, list_length_range]
      have hilt : i < n := by
        have : (matVec M v).length = n := by change (M.map _).length = n; rw [list_length_map, hMlen]
        rw [← this]; exact hi
      have hLHS : (getAt (matVec M v) i 0) =
          Int.ofNat n * sumI ((List.range n).map (fun j =>
            (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) := by
        unfold matVec M centered cliques
        rw [list_map_map, list_map_map]
        rw [list_getD_map_of_lt _ (List.range n) i 0 0 (by rw [list_length_range]; exact hilt)]
        rw [list_getD_range_of_lt 0 hilt, list_map_map]
        have hrowLen : ((List.range n).map (fun j =>
            Int.ofNat n * (if i != j && divNat i k == divNat j k then (1 : Int) else 0) - Int.ofNat b)).length = n := by
          rw [list_length_map, list_length_range]
        rw [dotI_eq_range_sum _ v n hrowLen hvLen]
        have hcongr :
            sumI ((List.range n).map (fun j =>
              (getAt ((List.range n).map (fun j' =>
                Int.ofNat n * (if i != j' && divNat i k == divNat j' k then (1 : Int) else 0) - Int.ofNat b)) j 0) *
              (getAt v j 0))) =
            sumI ((List.range n).map (fun j =>
              Int.ofNat n * ((if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0)) -
              Int.ofNat b * (getAt v j 0))) := by
          apply sumI_map_congr
          intro j hj
          have hjlt : j < n := list_mem_range_lt hj
          rw [list_getD_map_of_lt _ (List.range n) j 0 0 (by rw [list_length_range]; exact hjlt)]
          rw [list_getD_range_of_lt 0 hjlt, int_sub_mul, int_mul_assoc]
        rw [hcongr, sumI_map_sub, sumI_map_mul_left, sumI_map_mul_left]
        have hvRangeSum : sumI ((List.range n).map (fun j => (getAt v j 0))) = 0 := by
          rw [← hvLen, ← sumI_eq_range_sum, hvSum]
        rw [hvRangeSum, int_mul_zero, int_sub_zero]
      have hRHS : (getAt (v.map (fun x => Int.ofNat n * Int.ofNat b * x)) i 0) =
          Int.ofNat n * Int.ofNat b * (getAt v i 0) :=
        list_getD_map_of_lt _ v i 0 0 (by rw [hvLen]; exact hilt)
      rw [hLHS, hRHS, int_mul_assoc]
      apply congrArg (Int.ofNat n * ·)
      -- Split sum over n = (k + k) + m' * k
      rw [hnSplit, range_split_add (k + k) (m' * k), range_split_add k k]
      rw [list_map_append, list_map_append, sumI_append, sumI_append]
      -- Third block (j ≥ 2*k): v[j] = 0 so sum = 0
      have hTailZero :
          sumI (((List.range (m' * k)).map (fun j => (k + k) + j)).map (fun j =>
            (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
        rw [list_map_map]
        have hc :
            sumI ((List.range (m' * k)).map (fun j =>
              (if i != (k + k + j) && divNat i k == divNat (k + k + j) k then (1 : Int) else 0) *
              (getAt v (k + k + j) 0))) =
            sumI ((List.range (m' * k)).map (fun _ => (0 : Int))) := by
          apply sumI_map_congr
          intro j hj
          have hjlt : k + k + j < n := by
            rw [hnSplit]; exact nat_add_lt_add_left (list_mem_range_lt hj) (k + k)
          rw [hvVal (k + k + j) hjlt]
          have hnot1 : ¬ (k + k + j < k) :=
            nat_not_lt_of_le (by rw [Nat.add_assoc]; exact Nat.le_add_right k (k + j))
          have hnot2 : ¬ (k + k + j < 2 * k) := by
            rw [h2k]; exact nat_not_lt_of_le (Nat.le_add_right (k + k) j)
          rw [ite_neg hnot1, ite_neg hnot2, int_mul_zero]
        rw [hc, sumI_map_zero]
      rw [hTailZero, int_add_zero]
      -- Now split on i < k, k ≤ i < 2*k, or 2*k ≤ i
      rw [hvVal i hilt]
      cases (inferInstance : Decidable (i < k)) with
      | isTrue hi1 =>
        rw [ite_pos hi1, int_mul_one]
        have hdivI : divNat i k = 0 := divNat_lt_zero i k hi1
        have hBlock1 :
            sumI ((List.range k).map (fun j =>
              (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) =
            Int.ofNat b := by
          have hc :
              sumI ((List.range k).map (fun j =>
                (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) =
              sumI ((List.range k).map (fun j => if i != j then (1 : Int) else 0)) := by
            apply sumI_map_congr
            intro j hj
            have hjlt : j < k := list_mem_range_lt hj
            have hjltN : j < n := nat_lt_of_lt_of_le hjlt (by rw [hnSplit, Nat.add_assoc]; exact Nat.le_add_right k _)
            rw [hvVal j hjltN, ite_pos hjlt, int_mul_one, hdivI, divNat_lt_zero j k hjlt, nat_beq_intro rfl]
            cases (i != j) <;> rfl
          rw [hc, sumI_range_indicator_neq k i hi1]
          rfl
        have hBlock2 :
            sumI (((List.range k).map (fun j => k + j)).map (fun j =>
              (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
          rw [list_map_map]
          have hc :
              sumI ((List.range k).map (fun j =>
                (if i != (k + j) && divNat i k == divNat (k + j) k then (1 : Int) else 0) *
                (getAt v (k + j) 0))) =
              sumI ((List.range k).map (fun _ => (0 : Int))) := by
            apply sumI_map_congr
            intro j hj
            have hjlt : j < k := list_mem_range_lt hj
            have hdivJ : divNat (k + j) k = 1 :=
              divNat_eq_one (Nat.le_add_right k j) (by rw [h2k]; exact nat_add_lt_add_left hjlt k)
            rw [hdivI, hdivJ]
            have h01 : ((0 : Nat) == 1) = false := rfl
            rw [h01]
            cases (i != k + j) <;> exact int_zero_mul _
          rw [hc, sumI_map_zero]
        rw [hBlock1, hBlock2, int_add_zero]
      | isFalse hnoti1 =>
        rw [ite_neg hnoti1]
        have hge1 : k ≤ i := nat_le_of_not_lt hnoti1
        cases (inferInstance : Decidable (i < 2 * k)) with
        | isTrue hi2 =>
          rw [ite_pos hi2, int_mul_neg, int_mul_one]
          have hdivI : divNat i k = 1 := divNat_eq_one hge1 hi2
          have hBlock1 :
              sumI ((List.range k).map (fun j =>
                (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
            have hc :
                sumI ((List.range k).map (fun j =>
                  (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) =
                sumI ((List.range k).map (fun _ => (0 : Int))) := by
              apply sumI_map_congr
              intro j hj
              rw [hdivI, divNat_lt_zero j k (list_mem_range_lt hj)]
              have h10 : ((1 : Nat) == 0) = false := rfl
              rw [h10]
              cases (i != j) <;> exact int_zero_mul _
            rw [hc, sumI_map_zero]
          have hBlock2 :
              sumI (((List.range k).map (fun j => k + j)).map (fun j =>
                (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) =
              -(Int.ofNat b) := by
            rw [list_map_map]
            rcases nat_exists_add_of_le hge1 with ⟨i0, hi0⟩
            have hi0lt : i0 < k := by
              rw [hi0, h2k] at hi2
              change k + i0 + 1 ≤ k + k at hi2
              rw [Nat.add_comm k i0, ← nat_succ_add, Nat.add_comm k k] at hi2
              exact nat_le_of_add_le_add_right hi2
            have hc :
                sumI ((List.range k).map (fun j =>
                  (if i != (k + j) && divNat i k == divNat (k + j) k then (1 : Int) else 0) *
                  (getAt v (k + j) 0))) =
                sumI ((List.range k).map (fun j =>
                  (-1 : Int) * (if i0 != j then (1 : Int) else 0))) := by
              apply sumI_map_congr
              intro j hj
              have hjlt : j < k := list_mem_range_lt hj
              have hkjlt2 : k + j < 2 * k := by rw [h2k]; exact nat_add_lt_add_left hjlt k
              have hkjltN : k + j < n := nat_lt_of_lt_of_le hkjlt2 (by rw [hnSplit, h2k]; exact Nat.le_add_right (k + k) _)
              rw [hvVal (k + j) hkjltN, ite_neg (nat_not_lt_of_le (Nat.le_add_right k j)), ite_pos hkjlt2]
              rw [hdivI, divNat_eq_one (Nat.le_add_right k j) hkjlt2, nat_beq_intro rfl]
              have hneqEq : (i != k + j) = (i0 != j) := by
                rw [hi0]
                cases h1 : (k + i0 == k + j) with
                | true =>
                  have heq : i0 = j := by
                    have h' := congrArg (· - k) (nat_beq_elim h1)
                    rw [nat_add_sub_cancel_left, nat_add_sub_cancel_left] at h'
                    exact h'
                  change (!(k + i0 == k + j)) = (!(i0 == j))
                  rw [h1, nat_beq_intro heq]
                | false =>
                  have hne : i0 ≠ j := by
                    intro heq; rw [heq, nat_beq_intro rfl] at h1; cases h1
                  change (!(k + i0 == k + j)) = (!(i0 == j))
                  rw [h1, nat_beq_false_intro hne]
              have handT : ∀ x : Bool, (x && true) = x := by intro x; cases x <;> rfl
              rw [handT, hneqEq, int_mul_comm]
            rw [hc, sumI_map_mul_left, sumI_range_indicator_neq k i0 hi0lt, int_neg_mul, int_one_mul]
            rfl
          rw [hBlock1, hBlock2, int_zero_add]
        | isFalse hnoti2 =>
          rw [ite_neg hnoti2, int_mul_zero]
          have hge2 : 2 * k ≤ i := nat_le_of_not_lt hnoti2
          have hdivGe2 : 2 ≤ divNat i k := divNat_ge_two hkpos hge2
          have hBlock1 :
              sumI ((List.range k).map (fun j =>
                (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
            have hc :
                sumI ((List.range k).map (fun j =>
                  (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) =
                sumI ((List.range k).map (fun _ => (0 : Int))) := by
              apply sumI_map_congr
              intro j hj
              rw [divNat_lt_zero j k (list_mem_range_lt hj)]
              have hne : divNat i k ≠ 0 := by
                intro h0; rw [h0] at hdivGe2; exact Nat.not_lt_zero 1 hdivGe2
              rw [nat_beq_false_intro hne]
              cases (i != j) <;> exact int_zero_mul _
            rw [hc, sumI_map_zero]
          have hBlock2 :
              sumI (((List.range k).map (fun j => k + j)).map (fun j =>
                (if i != j && divNat i k == divNat j k then (1 : Int) else 0) * (getAt v j 0))) = 0 := by
            rw [list_map_map]
            have hc :
                sumI ((List.range k).map (fun j =>
                  (if i != (k + j) && divNat i k == divNat (k + j) k then (1 : Int) else 0) *
                  (getAt v (k + j) 0))) =
                sumI ((List.range k).map (fun _ => (0 : Int))) := by
              apply sumI_map_congr
              intro j hj
              have hjlt : j < k := list_mem_range_lt hj
              rw [divNat_eq_one (Nat.le_add_right k j) (by rw [h2k]; exact nat_add_lt_add_left hjlt k)]
              have hne : divNat i k ≠ 1 := by
                intro h1; rw [h1] at hdivGe2; exact nat_not_succ_le_self 1 hdivGe2
              rw [nat_beq_false_intro hne]
              cases (i != k + j) <;> exact int_zero_mul _
            rw [hc, sumI_map_zero]
          rw [hBlock1, hBlock2, int_add_zero]
  have hbInt : (2 : Int) ≤ Int.ofNat b := by
    rcases nat_exists_add_of_le hb with ⟨t, rfl⟩
    change Int.NonNeg (Int.ofNat (2 + t) - Int.ofNat 2)
    rw [← int_ofNat_sub_of_le (Nat.le_add_right 2 t), nat_add_sub_cancel_left]
    exact Int.NonNeg.mk t
  exact ⟨hvLen, hvSum, hvDot, hEig, lift_obstruction (Int.ofNat b) hbInt⟩

theorem clique_lift_discrepancy_tight_universal (m b : Nat) (hm : 2 ≤ m) :
    let k := b + 1
    let n := m * k
    let S := List.range k
    let e := edgeSumL (cliques n k) S S
    e = Int.ofNat k * Int.ofNat b ∧
    (Int.ofNat n * e - Int.ofNat b * Int.ofNat k * Int.ofNat k) *
    (Int.ofNat n * e - Int.ofNat b * Int.ofNat k * Int.ofNat k) =
    (Int.ofNat b * Int.ofNat b) *
      (Int.ofNat k * (Int.ofNat n - Int.ofNat k)) *
      (Int.ofNat k * (Int.ofNat n - Int.ofNat k)) := by
  let k := b + 1
  let n := m * k
  let S := List.range k
  have hkLeN : k ≤ n := by
    have h1 : 1 * k ≤ m * k := nat_mul_le_mul_right (nat_le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hm) k
    rw [Nat.one_mul] at h1
    exact h1
  have he : edgeSumL (cliques n k) S S = Int.ofNat k * Int.ofNat b := by
    unfold edgeSumL
    have houter :
        sumI (S.map (fun i => sumI (S.map (fun j => getE (cliques n k) i j)))) =
        sumI (S.map (fun _ => Int.ofNat b)) := by
      apply sumI_map_congr
      intro i hi
      have hilt : i < k := list_mem_range_lt hi
      have hiltN : i < n := nat_lt_of_lt_of_le hilt hkLeN
      have hinner :
          sumI (S.map (fun j => getE (cliques n k) i j)) =
          sumI (S.map (fun j => if i != j then (1 : Int) else 0)) := by
        apply sumI_map_congr
        intro j hj
        have hjlt : j < k := list_mem_range_lt hj
        have hjltN : j < n := nat_lt_of_lt_of_le hjlt hkLeN
        unfold getE cliques
        rw [list_getD_map_of_lt _ (List.range n) i 0 [] (by rw [list_length_range]; exact hiltN)]
        rw [list_getD_range_of_lt 0 hiltN]
        rw [list_getD_map_of_lt _ (List.range n) j 0 0 (by rw [list_length_range]; exact hjltN)]
        rw [list_getD_range_of_lt 0 hjltN]
        rw [divNat_lt_zero i k hilt, divNat_lt_zero j k hjlt, nat_beq_intro rfl]
        cases (i != j) <;> rfl
      rw [hinner, sumI_range_indicator_neq k i hilt]
      rfl
    rw [houter, sumI_map_const, list_length_range]
  refine ⟨he, ?_⟩
  rw [he]
  let N : Int := Int.ofNat n
  let B : Int := Int.ofNat b
  let K : Int := Int.ofNat k
  have hfac : N * (K * B) - B * K * K = B * (K * (N - K)) := by
    calc
      N * (K * B) - B * K * K
        = B * (K * N) - B * (K * K) := by
            rw [int_mul_comm K B, int_mul_left_comm N B K, int_mul_comm N K, int_mul_assoc B K K]
      _ = B * (K * N - K * K) := (int_mul_sub B (K * N) (K * K)).symm
      _ = B * (K * (N - K)) := by rw [← int_mul_sub K N K]
  rw [hfac]
  calc
    (B * (K * (N - K))) * (B * (K * (N - K)))
      = B * ((K * (N - K)) * (B * (K * (N - K)))) := int_mul_assoc _ _ _
    _ = B * (B * ((K * (N - K)) * (K * (N - K)))) := by rw [int_mul_left_comm (K * (N - K)) B _]
    _ = (B * B) * ((K * (N - K)) * (K * (N - K))) := (int_mul_assoc _ _ _).symm
    _ = (B * B) * (K * (N - K)) * (K * (N - K)) := (int_mul_assoc _ _ _).symm

theorem lift8_top_eigenvalue :
    matVec (centered 8 3 lift8) [1, 1, 1, 1, -1, -1, -1, -1] =
      [1, 1, 1, 1, -1, -1, -1, -1].map (fun x => 8 * 3 * x) := by
  rw [lift8_eq_lit]; rfl

theorem lift12_top_eigenvalue :
    matVec (centered 12 3 lift12) [1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0] =
      [1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0].map (fun x => 12 * 3 * x) := by
  rw [lift12_eq_lit]; rfl

theorem disc_eq_lift8_same_clique :
    let e := edgeSumL lift8 [0, 1, 2, 3] [0, 1, 2, 3]
    (8 * e - 3 * 4 * 4) * (8 * e - 3 * 4 * 4) = 9 * 4 * 4 * 4 * 4 := by
  dsimp only; rw [lift8_eq_lit]; rfl

theorem disc_eq_lift8_cross_clique :
    let e := edgeSumL lift8 [0, 1, 2, 3] [4, 5, 6, 7]
    (8 * e - 3 * 4 * 4) * (8 * e - 3 * 4 * 4) = 9 * 4 * 4 * 4 * 4 := by
  dsimp only; rw [lift8_eq_lit]; rfl

end DTBEC
