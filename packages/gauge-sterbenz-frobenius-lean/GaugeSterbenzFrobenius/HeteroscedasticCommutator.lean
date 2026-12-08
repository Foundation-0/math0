/-
SPDX-License-Identifier: Apache-2.0

Theorem 2: Heteroscedastic Commutator Obstruction [Q_4, D] != 0 and
Exact Pythagorean Variance Migration for Q_4 = (1/2) H_4.

Proves (with literal [] axioms, zero Mathlib, zero sorry):
  1. Exact symmetry and orthogonality of Q_4 = (1/2) H_4 (H_4 H_4^T = 4 I_4).
  2. Exact diagonal equalization: every diagonal entry of Q_4 D Q_4^T equals
     d_bar = (d_0 + d_1 + d_2 + d_3) / 4.
  3. Universal Pythagorean variance-migration identity (both in cleared-denominator
     integer form and exact rational RatZ form) for ALL d_0, d_1, d_2, d_3:
       ||offdiag(Q_4 D Q_4^T)||_F^2 = sum_{i=0}^3 (d_i - d_bar)^2.
  4. Universal commutator & off-diagonal equivalence:
       [H_4, D] = 0  <->  ||offdiag(Q_4 D Q_4^T)||_F^2 = 0  <->  d_0 = d_1 = d_2 = d_3.
     Hence any heteroscedastic diagonal variance (d_i != d_j) strictly breaks
     diagonal covariance under Q_4, whereas any orthogonal matrix Q preserves
     isotropic diagonal variance D = sigma * I (Q (sigma I) Q^T = sigma I).
  5. Universal O(2) Cayley retraction sphere-preservation identity, concrete
     (15/17, -8/17) / (8/17, 15/17) witness, and concrete heteroscedastic
     D = diag(100, 10, 2, 1) witness yielding d_bar = 113/4 and exact
     off-diagonal squared Frobenius norm 27651/4.
-/

import GaugeSterbenzFrobenius.ZeroAxiomArith

namespace GaugeSterbenzFrobenius
namespace HeteroscedasticCommutator

open RingExpr

private def env4 (a b c d : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

private def env6 (a b c d e f : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => 0

/-! ## Part 1: Walsh-Hadamard Matrix `H_4` and Orthogonality `Q_4 Q_4^T = I_4` -/

/-- Index type for 4-dimensional block coordinates (constructive, literal `[]` axioms). -/
inductive Idx4 where
  | i0 | i1 | i2 | i3

def idx4Eq : Idx4 → Idx4 → Bool
  | .i0, .i0 => true  | .i0, .i1 => false | .i0, .i2 => false | .i0, .i3 => false
  | .i1, .i0 => false | .i1, .i1 => true  | .i1, .i2 => false | .i1, .i3 => false
  | .i2, .i0 => false | .i2, .i1 => false | .i2, .i2 => true  | .i2, .i3 => false
  | .i3, .i0 => false | .i3, .i1 => false | .i3, .i2 => false | .i3, .i3 => true

/-- Entries of the 4x4 Walsh-Hadamard matrix `H_4` (`Q_4 = (1/2) H_4`). -/
def h4 : Idx4 → Idx4 → Int
  | .i0, .i0 =>  1 | .i0, .i1 =>  1 | .i0, .i2 =>  1 | .i0, .i3 =>  1
  | .i1, .i0 =>  1 | .i1, .i1 => -1 | .i1, .i2 =>  1 | .i1, .i3 => -1
  | .i2, .i0 =>  1 | .i2, .i1 =>  1 | .i2, .i2 => -1 | .i2, .i3 => -1
  | .i3, .i0 =>  1 | .i3, .i1 => -1 | .i3, .i2 => -1 | .i3, .i3 =>  1

/-- Sum over all 4 indices in `Idx4`. -/
def sum4 (f : Idx4 → Int) : Int :=
  f .i0 + f .i1 + f .i2 + f .i3

/-- Selector for a 4-element diagonal vector `(d0, d1, d2, d3)`. -/
def diag4 (d0 d1 d2 d3 : Int) : Idx4 → Int
  | .i0 => d0
  | .i1 => d1
  | .i2 => d2
  | .i3 => d3

theorem h4_symm : ∀ i j : Idx4, h4 i j = h4 j i
  | .i0, .i0 => rfl | .i0, .i1 => rfl | .i0, .i2 => rfl | .i0, .i3 => rfl
  | .i1, .i0 => rfl | .i1, .i1 => rfl | .i1, .i2 => rfl | .i1, .i3 => rfl
  | .i2, .i0 => rfl | .i2, .i1 => rfl | .i2, .i2 => rfl | .i2, .i3 => rfl
  | .i3, .i0 => rfl | .i3, .i1 => rfl | .i3, .i2 => rfl | .i3, .i3 => rfl

/-- Exact orthogonality `H_4 H_4^T = 4 I_4`, hence `Q_4 Q_4^T = I_4` for `Q_4 = (1/2) H_4`. -/
theorem h4_orth_scaled :
    ∀ i j : Idx4, sum4 (fun k => h4 i k * h4 j k) = (match idx4Eq i j with | true => 4 | false => 0)
  | .i0, .i0 => rfl | .i0, .i1 => rfl | .i0, .i2 => rfl | .i0, .i3 => rfl
  | .i1, .i0 => rfl | .i1, .i1 => rfl | .i1, .i2 => rfl | .i1, .i3 => rfl
  | .i2, .i0 => rfl | .i2, .i1 => rfl | .i2, .i2 => rfl | .i2, .i3 => rfl
  | .i3, .i0 => rfl | .i3, .i1 => rfl | .i3, .i2 => rfl | .i3, .i3 => rfl

/-! ## Part 2: Exact Conjugation `H_4 D H_4^T = 4 (Q_4 D Q_4^T)` and Variance Migration -/

/-- `(i, j)` entry of `H_4 D H_4^T = 4 * (Q_4 D Q_4^T)`. -/
def conjScaled (d0 d1 d2 d3 : Int) (i j : Idx4) : Int :=
  sum4 (fun k => h4 i k * diag4 d0 d1 d2 d3 k * h4 j k)

/-- Universal diagonal equalization: every diagonal entry of `H_4 D H_4^T` equals
    `d0 + d1 + d2 + d3`, so every diagonal entry of `Q_4 D Q_4^T` equals `d_bar`. -/
theorem conjScaled_diag_eq_sum (d0 d1 d2 d3 : Int) :
    ∀ i : Idx4, conjScaled d0 d1 d2 d3 i i = d0 + d1 + d2 + d3 := by
  intro i
  cases i <;>
    exact ring_eq (env4 d0 d1 d2 d3)
      (add (add (add
        (mul (mul (const _) (var 0)) (const _))
        (mul (mul (const _) (var 1)) (const _)))
        (mul (mul (const _) (var 2)) (const _)))
        (mul (mul (const _) (var 3)) (const _)))
      (add (add (add (var 0) (var 1)) (var 2)) (var 3))
      rfl

/-- Exact 16x-scaled off-diagonal squared Frobenius norm:
    `16 * ||offdiag(Q_4 D Q_4^T)||_F^2 = sum_{i != j} (H_4 D H_4^T)_{ij}^2`. -/
def offdiagFrobSqScaled (d0 d1 d2 d3 : Int) : Int :=
  sum4 (fun i =>
    sum4 (fun j =>
      match idx4Eq i j with
      | true => 0
      | false =>
        let entry := conjScaled d0 d1 d2 d3 i j
        entry * entry))

/-- Exact 16x-scaled diagonal variance spread:
    `16 * sum_{i=0}^3 (d_i - d_bar)^2 = sum_{i=0}^3 (4 d_i - (d0+d1+d2+d3))^2`. -/
def diagSpreadSqScaled (d0 d1 d2 d3 : Int) : Int :=
  let s := d0 + d1 + d2 + d3
  let r0 := 4 * d0 - s
  let r1 := 4 * d1 - s
  let r2 := 4 * d2 - s
  let r3 := 4 * d3 - s
  r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3

private def sqExpr (e : RingExpr) : RingExpr := mul e e

private def conjExpr (i j : Idx4) : RingExpr :=
  add (add (add
    (mul (mul (const (h4 i .i0)) (var 0)) (const (h4 j .i0)))
    (mul (mul (const (h4 i .i1)) (var 1)) (const (h4 j .i1))))
    (mul (mul (const (h4 i .i2)) (var 2)) (const (h4 j .i2))))
    (mul (mul (const (h4 i .i3)) (var 3)) (const (h4 j .i3)))

private def offdiagRowExpr (i : Idx4) : RingExpr :=
  let term (j : Idx4) : RingExpr :=
    match idx4Eq i j with
    | true => const 0
    | false => sqExpr (conjExpr i j)
  add (add (add (term .i0) (term .i1)) (term .i2)) (term .i3)

private def offdiagTotalExpr : RingExpr :=
  add (add (add (offdiagRowExpr .i0) (offdiagRowExpr .i1))
                (offdiagRowExpr .i2))
                (offdiagRowExpr .i3)

private def spreadTotalExpr : RingExpr :=
  let s := add (add (add (var 0) (var 1)) (var 2)) (var 3)
  let r0 := sub (mul (const 4) (var 0)) s
  let r1 := sub (mul (const 4) (var 1)) s
  let r2 := sub (mul (const 4) (var 2)) s
  let r3 := sub (mul (const 4) (var 3)) s
  add (add (add (sqExpr r0) (sqExpr r1)) (sqExpr r2)) (sqExpr r3)

/-- Universal exact Pythagorean variance-migration identity over `Int` (16x scaled):
    `sum_{i != j} (H_4 D H_4^T)_{ij}^2 = sum_{i=0}^3 (4 d_i - (d0 + d1 + d2 + d3))^2`
    for ALL `d0, d1, d2, d3 : Int`. -/
theorem q4_offdiag_frob_sq_eq_variance_spread_int (d0 d1 d2 d3 : Int) :
    offdiagFrobSqScaled d0 d1 d2 d3 = diagSpreadSqScaled d0 d1 d2 d3 :=
  ring_eq (env4 d0 d1 d2 d3) offdiagTotalExpr spreadTotalExpr rfl

/-- Exact rational `||offdiag(Q_4 D Q_4^T)||_F^2` as a `RatZ`. -/
def q4OffdiagFrobSqQ (d0 d1 d2 d3 : Int) : RatZ :=
  ⟨offdiagFrobSqScaled d0 d1 d2 d3, 16, by decide⟩

/-- Exact rational `sum_{i=0}^3 (d_i - d_bar)^2` as a `RatZ`. -/
def diagVarianceSpreadQ (d0 d1 d2 d3 : Int) : RatZ :=
  ⟨diagSpreadSqScaled d0 d1 d2 d3, 16, by decide⟩

/-- Universal exact rational Pythagorean variance-migration identity:
    `||offdiag(Q_4 D Q_4^T)||_F^2 = sum_{i=0}^3 (d_i - d_bar)^2`. -/
theorem q4_offdiag_frob_sq_eq_variance_spread_rat (d0 d1 d2 d3 : Int) :
    RatZ.eqv (q4OffdiagFrobSqQ d0 d1 d2 d3) (diagVarianceSpreadQ d0 d1 d2 d3) := by
  change offdiagFrobSqScaled d0 d1 d2 d3 * 16 = diagSpreadSqScaled d0 d1 d2 d3 * 16
  rw [q4_offdiag_frob_sq_eq_variance_spread_int]

/-! ## Part 3: Commutator `[H_4, D] = 0` iff Isotropic & Isotropic Preservation -/

/-- `(i, j)` entry of the commutator `[H_4, D] = H_4 D - D H_4`. -/
def h4Comm (d0 d1 d2 d3 : Int) (i j : Idx4) : Int :=
  h4 i j * (diag4 d0 d1 d2 d3 j - diag4 d0 d1 d2 d3 i)

/-- Universal commutator characterization: `[H_4, D] = 0` iff `D` is isotropic
    (`d0 = d1 = d2 = d3`). -/
theorem h4Comm_zero_iff_isotropic (d0 d1 d2 d3 : Int) :
    (∀ i j : Idx4, h4Comm d0 d1 d2 d3 i j = 0) ↔ (d0 = d1 ∧ d1 = d2 ∧ d2 = d3) := by
  refine Iff.intro ?_ ?_
  · intro h
    have h01 : 1 * (d1 - d0) = 0 := h .i0 .i1
    have h02 : 1 * (d2 - d0) = 0 := h .i0 .i2
    have h03 : 1 * (d3 - d0) = 0 := h .i0 .i3
    rw [ione_mul] at h01 h02 h03
    have e01 : d0 = d1 := (ieq_of_sub_eq_zero h01).symm
    have e02 : d0 = d2 := (ieq_of_sub_eq_zero h02).symm
    have e03 : d0 = d3 := (ieq_of_sub_eq_zero h03).symm
    exact ⟨e01, e01.symm.trans e02, e02.symm.trans e03⟩
  · intro ⟨e01, e12, e23⟩ i j
    have e02 : d0 = d2 := e01.trans e12
    have e03 : d0 = d3 := e02.trans e23
    rw [← e01, ← e02, ← e03]
    cases i <;> cases j <;>
      exact (by
        unfold h4Comm diag4
        rw [isub_self, imul_zero])

private theorem sum4_sq_eq_zero_iff (a b c d : Int) :
    a * a + b * b + c * c + d * d = 0 ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  refine Iff.intro ?_ ?_
  · intro h
    have ha : (0 : Int) ≤ a * a := isq_nonneg a
    have hb : (0 : Int) ≤ b * b := isq_nonneg b
    have hc : (0 : Int) ≤ c * c := isq_nonneg c
    have hd : (0 : Int) ≤ d * d := isq_nonneg d
    have hab : (0 : Int) ≤ a * a + b * b := by
      have k := iadd_le_add ha hb
      rw [izero_add] at k
      exact k
    have habc : (0 : Int) ≤ a * a + b * b + c * c := by
      have k := iadd_le_add hab hc
      rw [izero_add] at k
      exact k
    have hcd : (0 : Int) ≤ c * c + d * d := by
      have k := iadd_le_add hc hd
      rw [izero_add] at k
      exact k
    have hbcd : (0 : Int) ≤ b * b + (c * c + d * d) := by
      have k := iadd_le_add hb hcd
      rw [izero_add] at k
      exact k
    have ha0 : a = 0 := by
      match ilt_or_ge 0 (a * a) with
      | Or.inl hpos =>
        have hsum_pos : (0 : Int) < a * a + (b * b + (c * c + d * d)) := by
          have k := iadd_lt_add_of_lt_of_le hpos hbcd
          rw [izero_add] at k
          exact k
        have heq : a * a + b * b + c * c + d * d = a * a + (b * b + (c * c + d * d)) := by
          rw [iadd_assoc, iadd_assoc]
        rw [← heq, h] at hsum_pos
        exact False.elim (ilt_irrefl 0 hsum_pos)
      | Or.inr hle =>
        match ieq_zero_or_eq_zero_of_mul_eq_zero (ile_antisymm hle ha) with
        | Or.inl z => exact z
        | Or.inr z => exact z
    have hb0 : b = 0 := by
      rw [ha0, imul_zero, izero_add] at h
      match ilt_or_ge 0 (b * b) with
      | Or.inl hpos =>
        have hsum_pos : (0 : Int) < b * b + (c * c + d * d) := by
          have k := iadd_lt_add_of_lt_of_le hpos hcd
          rw [izero_add] at k
          exact k
        rw [← iadd_assoc, h] at hsum_pos
        exact False.elim (ilt_irrefl 0 hsum_pos)
      | Or.inr hle =>
        match ieq_zero_or_eq_zero_of_mul_eq_zero (ile_antisymm hle hb) with
        | Or.inl z => exact z
        | Or.inr z => exact z
    have hc0 : c = 0 := by
      rw [ha0, hb0, imul_zero, izero_add, izero_add] at h
      match ilt_or_ge 0 (c * c) with
      | Or.inl hpos =>
        have hsum_pos : (0 : Int) < c * c + d * d := by
          have k := iadd_lt_add_of_lt_of_le hpos hd
          rw [izero_add] at k
          exact k
        rw [h] at hsum_pos
        exact False.elim (ilt_irrefl 0 hsum_pos)
      | Or.inr hle =>
        match ieq_zero_or_eq_zero_of_mul_eq_zero (ile_antisymm hle hc) with
        | Or.inl z => exact z
        | Or.inr z => exact z
    have hd0 : d = 0 := by
      rw [ha0, hb0, hc0, imul_zero, izero_add, izero_add, izero_add] at h
      match ieq_zero_or_eq_zero_of_mul_eq_zero h with
      | Or.inl z => exact z
      | Or.inr z => exact z
    exact ⟨ha0, hb0, hc0, hd0⟩
  · intro ⟨ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd, imul_zero, iadd_zero, iadd_zero, iadd_zero]

/-- Off-diagonal variance leakage under `Q_4` vanishes IF AND ONLY IF `D` is isotropic. -/
theorem q4_offdiag_zero_iff_isotropic (d0 d1 d2 d3 : Int) :
    offdiagFrobSqScaled d0 d1 d2 d3 = 0 ↔ (d0 = d1 ∧ d1 = d2 ∧ d2 = d3) := by
  rw [q4_offdiag_frob_sq_eq_variance_spread_int]
  unfold diagSpreadSqScaled
  refine Iff.intro ?_ ?_
  · intro h
    match (sum4_sq_eq_zero_iff _ _ _ _).mp h with
    | ⟨r0, r1, r2, r3⟩ =>
      have e01 : 4 * d0 = 4 * d1 := (ieq_of_sub_eq_zero r0).trans (ieq_of_sub_eq_zero r1).symm
      have e12 : 4 * d1 = 4 * d2 := (ieq_of_sub_eq_zero r1).trans (ieq_of_sub_eq_zero r2).symm
      have e23 : 4 * d2 = 4 * d3 := (ieq_of_sub_eq_zero r2).trans (ieq_of_sub_eq_zero r3).symm
      have h4ne : (4 : Int) ≠ 0 := by intro h4; cases h4
      exact ⟨imul_left_cancel_of_ne_zero h4ne e01,
             imul_left_cancel_of_ne_zero h4ne e12,
             imul_left_cancel_of_ne_zero h4ne e23⟩
  · intro ⟨e01, e12, e23⟩
    have e02 : d0 = d2 := e01.trans e12
    have e03 : d0 = d3 := e02.trans e23
    rw [← e01, ← e02, ← e03]
    exact ring_eq (env4 d0 0 0 0)
      (let s := add (add (add (var 0) (var 0)) (var 0)) (var 0)
       let r := sub (mul (const 4) (var 0)) s
       add (add (add (sqExpr r) (sqExpr r)) (sqExpr r)) (sqExpr r))
      (const 0)
      rfl

/-- Strict obstruction: any heteroscedastic diagonal variance (`d0 != d1`, `d1 != d2`,
    or `d2 != d3`) forces strictly positive off-diagonal covariance under `Q_4`. -/
theorem q4_offdiag_pos_of_heteroscedastic (d0 d1 d2 d3 : Int)
    (hhet : ¬ (d0 = d1 ∧ d1 = d2 ∧ d2 = d3)) :
    (0 : Int) < offdiagFrobSqScaled d0 d1 d2 d3 := by
  have hnonneg : (0 : Int) ≤ offdiagFrobSqScaled d0 d1 d2 d3 := by
    rw [q4_offdiag_frob_sq_eq_variance_spread_int]
    unfold diagSpreadSqScaled
    dsimp only
    let s := d0 + d1 + d2 + d3
    have h1 := iadd_le_add (isq_nonneg (4 * d0 - s)) (isq_nonneg (4 * d1 - s))
    have h2 := iadd_le_add h1 (isq_nonneg (4 * d2 - s))
    have h3 := iadd_le_add h2 (isq_nonneg (4 * d3 - s))
    rw [izero_add, izero_add, izero_add] at h3
    exact h3
  match ilt_or_ge 0 (offdiagFrobSqScaled d0 d1 d2 d3) with
  | Or.inl hpos => exact hpos
  | Or.inr hle =>
    have hzero : offdiagFrobSqScaled d0 d1 d2 d3 = 0 := ile_antisymm hle hnonneg
    exact False.elim (hhet ((q4_offdiag_zero_iff_isotropic d0 d1 d2 d3).mp hzero))

/-- Universal isotropic preservation: for ANY 4x4 orthogonal matrix `Q` (represented at
    integer scale `s`, `Q Q^T = s^2 I_4`) and ANY isotropic diagonal variance `D = sigma I_4`,
    conjugation `Q D Q^T = s^2 * sigma * I_4` preserves diagonal structure with zero leakage. -/
theorem isotropic_orth_preserves_diag (Q : Idx4 → Idx4 → Int) (s sigma : Int)
    (horth : ∀ i j : Idx4,
      sum4 (fun k => Q i k * Q j k) = (match idx4Eq i j with | true => s * s | false => 0)) :
    ∀ i j : Idx4,
      sum4 (fun k => Q i k * sigma * Q j k) =
        (match idx4Eq i j with | true => sigma * (s * s) | false => 0) := by
  intro i j
  have hfactor :
      sum4 (fun k => Q i k * sigma * Q j k) = sigma * sum4 (fun k => Q i k * Q j k) := by
    unfold sum4
    exact ring_eq
      (fun
        | 0 => Q i .i0 | 1 => Q j .i0
        | 2 => Q i .i1 | 3 => Q j .i1
        | 4 => Q i .i2 | 5 => Q j .i2
        | 6 => Q i .i3 | 7 => Q j .i3
        | 8 => sigma   | _ => 0)
      (add (add (add
        (mul (mul (var 0) (var 8)) (var 1))
        (mul (mul (var 2) (var 8)) (var 3)))
        (mul (mul (var 4) (var 8)) (var 5)))
        (mul (mul (var 6) (var 8)) (var 7)))
      (mul (var 8) (add (add (add
        (mul (var 0) (var 1))
        (mul (var 2) (var 3)))
        (mul (var 4) (var 5)))
        (mul (var 6) (var 7))))
      rfl
  rw [hfactor, horth i j]
  cases idx4Eq i j with
  | true => rfl
  | false => exact imul_zero sigma

/-! ## Part 4: Universal `O(2)` Cayley Sphere Preservation & Concrete Witnesses -/

/-- Universal `O(2)` Cayley retraction norm preservation (cleared-denominator integer form):
    for any tangent step `v` orthogonal to `z` (`z0*v0 + z1*v1 = 0`) on the sphere
    `z0^2 + z1^2 = R2` with `denom = 4*R2 + eta^2*(v0^2 + v1^2)`,
    the Cayley update `z' = ((4*R2 - eta^2*||v||^2)*z - 4*R2*eta*v) / denom`
    satisfies `||z'||^2 = R2` identically (`num_z'^2 = R2 * denom^2`). -/
theorem cayley_retraction_preserves_sphere (z0 z1 v0 v1 eta R2 : Int)
    (hsphere : z0 * z0 + z1 * z1 = R2)
    (horth : z0 * v0 + z1 * v1 = 0) :
    let vSq := v0 * v0 + v1 * v1
    let a := 4 * R2 - eta * eta * vSq
    let b := 4 * R2 * eta
    let den := 4 * R2 + eta * eta * vSq
    let z0' := a * z0 - b * v0
    let z1' := a * z1 - b * v1
    z0' * z0' + z1' * z1' = R2 * (den * den) := by
  have hid :
      let vSq := v0 * v0 + v1 * v1
      let a := 4 * R2 - eta * eta * vSq
      let b := 4 * R2 * eta
      let den := 4 * R2 + eta * eta * vSq
      (a * z0 - b * v0) * (a * z0 - b * v0) + (a * z1 - b * v1) * (a * z1 - b * v1) =
        a * a * (z0 * z0 + z1 * z1) - 2 * a * b * (z0 * v0 + z1 * v1) + b * b * vSq :=
    ring_eq (env6 z0 z1 v0 v1 eta R2)
      (let vSq := add (sqExpr (var 2)) (sqExpr (var 3))
       let a := sub (mul (const 4) (var 5)) (mul (sqExpr (var 4)) vSq)
       let b := mul (mul (const 4) (var 5)) (var 4)
       add (sqExpr (sub (mul a (var 0)) (mul b (var 2))))
           (sqExpr (sub (mul a (var 1)) (mul b (var 3)))))
      (let vSq := add (sqExpr (var 2)) (sqExpr (var 3))
       let a := sub (mul (const 4) (var 5)) (mul (sqExpr (var 4)) vSq)
       let b := mul (mul (const 4) (var 5)) (var 4)
       add (sub (mul (sqExpr a) (add (sqExpr (var 0)) (sqExpr (var 1))))
                (mul (mul (mul (const 2) a) b) (add (mul (var 0) (var 2)) (mul (var 1) (var 3)))))
           (mul (sqExpr b) vSq))
      rfl
  dsimp only at hid ⊢
  rw [hid, hsphere, horth, imul_zero]
  have hsub0 : ∀ x : Int, x - 0 = x := fun x => iadd_zero x
  rw [hsub0]
  exact ring_eq (env6 z0 z1 v0 v1 eta R2)
    (let vSq := add (sqExpr (var 2)) (sqExpr (var 3))
     let a := sub (mul (const 4) (var 5)) (mul (sqExpr (var 4)) vSq)
     let b := mul (mul (const 4) (var 5)) (var 4)
     add (mul (sqExpr a) (var 5)) (mul (sqExpr b) vSq))
    (let vSq := add (sqExpr (var 2)) (sqExpr (var 3))
     let den := add (mul (const 4) (var 5)) (mul (sqExpr (var 4)) vSq)
     mul (var 5) (sqExpr den))
    rfl

/-- Concrete heteroscedastic variance witness `D = diag(100, 10, 2, 1)`:
    `d_bar = 113/4` and exact off-diagonal Frobenius norm squared `27651/4 > 0`. -/
theorem q4_witness_100_10_2_1 :
    RatZ.eqv ⟨100 + 10 + 2 + 1, 4, by decide⟩ ⟨113, 4, by decide⟩ ∧
    RatZ.eqv (q4OffdiagFrobSqQ 100 10 2 1) ⟨27651, 4, by decide⟩ ∧
    RatZ.eqv (diagVarianceSpreadQ 100 10 2 1) ⟨27651, 4, by decide⟩ ∧
    RatZ.lt RatZ.zero (q4OffdiagFrobSqQ 100 10 2 1) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Concrete `O(2)` Cayley retraction and parallel transport witness:
    `z = (1, 0), v = (0, 1), m = (0, 1), eta = 1/2, R^2 = 1` gives
    `z' = (15/17, -8/17)`, `m' = (8/17, 15/17)` with `||z'||^2 = ||m'||^2 = 1` and `<z', m'> = 0`. -/
theorem cayley_o2_witness_15_17 :
    let z0' : RatZ := ⟨15, 17, by decide⟩
    let z1' : RatZ := ⟨-8, 17, by decide⟩
    let m0' : RatZ := ⟨8, 17, by decide⟩
    let m1' : RatZ := ⟨15, 17, by decide⟩
    RatZ.eqv (RatZ.add (RatZ.mul z0' z0') (RatZ.mul z1' z1')) RatZ.one ∧
    RatZ.eqv (RatZ.add (RatZ.mul m0' m0') (RatZ.mul m1' m1')) RatZ.one ∧
    RatZ.eqv (RatZ.add (RatZ.mul z0' m0') (RatZ.mul z1' m1')) RatZ.zero :=
  ⟨by decide, by decide, by decide⟩

end HeteroscedasticCommutator
end GaugeSterbenzFrobenius
