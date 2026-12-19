/-
SPDX-License-Identifier: Apache-2.0

Theorem 4: Mixed-Failure Group-Relative Advantage Inversion and
Asymmetric-Clip Sign Preservation (Dr.GRPO / Zero-Pass Penalty Groups).

Proves (with literal [] axioms, zero Mathlib, zero sorry):
  1. Zero-sum conservation: raw group-relative advantages A_i = r_i - mean(R)
     sum identically to 0 for any finite reward group R.
  2. Universal mixed-failure advantage inversion (both integer-scaled and exact RatZ):
     whenever every rollout in a group fails (r_j <= 0 for all j) and at least one
     rollout receives a strict penalty (r_k < 0), the group mean is strictly negative,
     so EVERY wrong-proof rollout (r_i = 0) receives STRICTLY POSITIVE advantage A_i > 0.
  3. Concrete 0/8 group witness: seven tamper penalties (-1/2) and one wrong proof (0)
     yield mean -7/16 and exact positive advantage +7/16 > 0 on the wrong proof.
  4. Exhaustive 2^8 = 256 binary group theorem: exactly 254/256 groups in {-1/2, 0}^8
     exhibit strict advantage inversion, with exact maximum wrong-proof advantage +7/16.
  5. Universal asymmetric-clip sign-preservation theorem:
     defining A_safe(r, mean) = min(0, r - mean) for r <= 0 and (r - mean) for r > 0:
       (a) For ALL non-positive rewards r <= 0 and ALL group means, A_safe <= 0
           (zero sign inversions ever!).
       (b) For ANY strictly positive winning reward r > 0 in a mixed group where
           all rollouts satisfy x <= r and at least one satisfies x < r,
           A_safe(r, mean) > 0 strictly!
  6. Exhaustive 3^8 = 6,561 ternary group theorem over {-1/2, 0, 1}^8:
     0/6,561 violations of non-positive clamping or mixed-pass positivity.
-/

import GaugeSterbenzFrobenius.ZeroAxiomArith

namespace GaugeSterbenzFrobenius
namespace AdvantageSignPreservation

/-! ## Part 1: Exact Integer-Scaled Group-Relative Advantages -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Group-scaled unclipped advantage `G * (r - mean(rs)) = G * r - sum(rs)`. -/
def rawAdvScaled (r : Int) (rs : List Int) : Int :=
  Int.ofNat rs.length * r - sumInt rs

private theorem sumInt_map_linear (G S : Int) :
    ∀ xs : List Int,
      sumInt (xs.map (fun r => G * r - S)) = G * sumInt xs - Int.ofNat xs.length * S
  | [] => by
    change 0 = G * 0 - 0 * S
    rw [imul_zero, izero_mul, isub_self]
  | x :: xs => by
    change (G * x - S) + sumInt (xs.map (fun r => G * r - S)) =
      G * (x + sumInt xs) - Int.ofNat (xs.length + 1) * S
    rw [sumInt_map_linear G S xs, iofNat_add xs.length 1, iadd_mul, imul_add]
    have h1S : Int.ofNat 1 * S = S := ione_mul S
    rw [h1S]
    exact ring_eq
      (fun | 0 => G | 1 => x | 2 => S | 3 => sumInt xs | 4 => Int.ofNat xs.length | _ => 0)
      (RingExpr.add (RingExpr.sub (RingExpr.mul (RingExpr.var 0) (RingExpr.var 1)) (RingExpr.var 2))
                    (RingExpr.sub (RingExpr.mul (RingExpr.var 0) (RingExpr.var 3))
                                  (RingExpr.mul (RingExpr.var 4) (RingExpr.var 2))))
      (RingExpr.sub (RingExpr.add (RingExpr.mul (RingExpr.var 0) (RingExpr.var 1))
                                  (RingExpr.mul (RingExpr.var 0) (RingExpr.var 3)))
                    (RingExpr.add (RingExpr.mul (RingExpr.var 4) (RingExpr.var 2))
                                  (RingExpr.var 2)))
      rfl

/-- Exact zero-sum conservation of unclipped group-relative advantages for ANY group `rs`. -/
theorem rawAdvScaled_sum_zero (rs : List Int) :
    sumInt (rs.map (fun r => rawAdvScaled r rs)) = 0 := by
  unfold rawAdvScaled
  rw [sumInt_map_linear (Int.ofNat rs.length) (sumInt rs) rs, isub_self]

/-- Membership predicate on `List` (constructive inductive, literal `[]` axioms). -/
inductive InList {α : Type} (x : α) : List α → Prop where
  | head (xs : List α) : InList x (x :: xs)
  | tail (y : α) {xs : List α} : InList x xs → InList x (y :: xs)

theorem sumInt_nonpos_of_all_nonpos :
    ∀ xs : List Int, (∀ x : Int, InList x xs → x ≤ 0) → sumInt xs ≤ 0
  | [], _ => ile_refl 0
  | y :: ys, hall => by
    have hy : y ≤ 0 := hall y (InList.head ys)
    have hys : sumInt ys ≤ 0 :=
      sumInt_nonpos_of_all_nonpos ys (fun x hx => hall x (InList.tail y hx))
    have hsum := iadd_le_add hy hys
    rw [iadd_zero] at hsum
    exact hsum

theorem sumInt_neg_of_all_nonpos_ex_neg :
    ∀ xs : List Int,
      (∀ x : Int, InList x xs → x ≤ 0) →
      (∃ x : Int, InList x xs ∧ x < 0) →
      sumInt xs < 0
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | y :: ys, hall, ⟨x, hmem, hxlt⟩ => by
    cases hmem with
    | head _ =>
      have hys : sumInt ys ≤ 0 :=
        sumInt_nonpos_of_all_nonpos ys (fun z hz => hall z (InList.tail y hz))
      have hsum := iadd_lt_add_of_lt_of_le hxlt hys
      rw [iadd_zero] at hsum
      exact hsum
    | tail _ htail =>
      have hy : y ≤ 0 := hall y (InList.head ys)
      have hys : sumInt ys < 0 :=
        sumInt_neg_of_all_nonpos_ex_neg ys
          (fun z hz => hall z (InList.tail y hz))
          ⟨x, htail, hxlt⟩
      have hsum := iadd_lt_add_of_le_of_lt hy hys
      rw [iadd_zero] at hsum
      exact hsum

/-- Universal integer-scaled mixed-failure advantage inversion theorem:
    in ANY zero-pass group (`r_j <= 0` for all `j`) containing at least one penalized
    rollout (`r_k < 0`), every wrong-proof rollout (`r = 0`) receives strictly positive
    unclipped `Dr.GRPO` advantage `G * (0 - mean) > 0`. -/
theorem mixed_failure_advantage_inversion (rs : List Int)
    (hall : ∀ x : Int, InList x rs → x ≤ 0)
    (hex : ∃ x : Int, InList x rs ∧ x < 0) :
    (0 : Int) < rawAdvScaled 0 rs := by
  unfold rawAdvScaled
  rw [imul_zero, isub_eq, izero_add]
  exact ineg_pos_of_neg (sumInt_neg_of_all_nonpos_ex_neg rs hall hex)

/-! ## Part 2: Exact Rational (`RatZ`) Group Mean, Inversion & Asymmetric Clamping -/

def sumRatZ : List RatZ → RatZ
  | [] => RatZ.zero
  | x :: xs => RatZ.add x (sumRatZ xs)

/-- Exact rational group mean `(1 / G) * sum(rs)` for any nonempty list `rs`. -/
def groupMeanQ (rs : List RatZ) (hne : 0 < rs.length) : RatZ :=
  RatZ.divPos (sumRatZ rs) (RatZ.ofInt (Int.ofNat rs.length)) (iofNat_pos_of_pos hne)

/-- Unclipped rational `Dr.GRPO` advantage `r - mean(rs)`. -/
def rawAdvQ (r : RatZ) (rs : List RatZ) (hne : 0 < rs.length) : RatZ :=
  RatZ.sub r (groupMeanQ rs hne)

private theorem ratZ_add_nonpos {a b : RatZ} (ha : RatZ.le a RatZ.zero) (hb : RatZ.le b RatZ.zero) :
    RatZ.le (RatZ.add a b) RatZ.zero := by
  apply RatZ.le_zero_of_num_nonpos
  change a.num * b.den + b.num * a.den ≤ 0
  have ha' : a.num ≤ 0 := RatZ.num_nonpos_of_le_zero ha
  have hb' : b.num ≤ 0 := RatZ.num_nonpos_of_le_zero hb
  have h1 : a.num * b.den ≤ 0 * b.den := imul_le_mul_of_nonneg_right (ile_of_lt b.den_pos) ha'
  have h2 : b.num * a.den ≤ 0 * a.den := imul_le_mul_of_nonneg_right (ile_of_lt a.den_pos) hb'
  rw [izero_mul] at h1 h2
  have hsum := iadd_le_add h1 h2
  rw [iadd_zero] at hsum
  exact hsum

private theorem ratZ_add_neg_of_neg_nonpos {a b : RatZ}
    (ha : RatZ.lt a RatZ.zero) (hb : RatZ.le b RatZ.zero) :
    RatZ.lt (RatZ.add a b) RatZ.zero := by
  change (a.num * b.den + b.num * a.den) * 1 < 0 * (a.den * b.den)
  rw [imul_one, izero_mul]
  have ha' : a.num < 0 := by
    change a.num * 1 < 0 * a.den at ha
    rw [imul_one, izero_mul] at ha
    exact ha
  have hb' : b.num ≤ 0 := RatZ.num_nonpos_of_le_zero hb
  have h1 : a.num * b.den < 0 * b.den := imul_lt_mul_of_pos_right b.den_pos ha'
  have h2 : b.num * a.den ≤ 0 * a.den := imul_le_mul_of_nonneg_right (ile_of_lt a.den_pos) hb'
  rw [izero_mul] at h1 h2
  have hsum := iadd_lt_add_of_lt_of_le h1 h2
  rw [iadd_zero] at hsum
  exact hsum

private theorem ratZ_add_neg_of_nonpos_neg {a b : RatZ}
    (ha : RatZ.le a RatZ.zero) (hb : RatZ.lt b RatZ.zero) :
    RatZ.lt (RatZ.add a b) RatZ.zero := by
  change (a.num * b.den + b.num * a.den) * 1 < 0 * (a.den * b.den)
  rw [imul_one, izero_mul]
  have ha' : a.num ≤ 0 := RatZ.num_nonpos_of_le_zero ha
  have hb' : b.num < 0 := by
    change b.num * 1 < 0 * b.den at hb
    rw [imul_one, izero_mul] at hb
    exact hb
  have h1 : a.num * b.den ≤ 0 * b.den := imul_le_mul_of_nonneg_right (ile_of_lt b.den_pos) ha'
  have h2 : b.num * a.den < 0 * a.den := imul_lt_mul_of_pos_right a.den_pos hb'
  rw [izero_mul] at h1 h2
  have hsum := iadd_lt_add_of_le_of_lt h1 h2
  rw [iadd_zero] at hsum
  exact hsum

theorem sumRatZ_nonpos_of_all_nonpos :
    ∀ xs : List RatZ, (∀ x : RatZ, InList x xs → RatZ.le x RatZ.zero) →
      RatZ.le (sumRatZ xs) RatZ.zero
  | [], _ => RatZ.le_refl RatZ.zero
  | y :: ys, hall =>
    ratZ_add_nonpos
      (hall y (InList.head ys))
      (sumRatZ_nonpos_of_all_nonpos ys (fun x hx => hall x (InList.tail y hx)))

theorem sumRatZ_neg_of_all_nonpos_ex_neg :
    ∀ xs : List RatZ,
      (∀ x : RatZ, InList x xs → RatZ.le x RatZ.zero) →
      (∃ x : RatZ, InList x xs ∧ RatZ.lt x RatZ.zero) →
      RatZ.lt (sumRatZ xs) RatZ.zero
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | y :: ys, hall, ⟨x, hmem, hxlt⟩ => by
    cases hmem with
    | head _ =>
      exact ratZ_add_neg_of_neg_nonpos hxlt
        (sumRatZ_nonpos_of_all_nonpos ys (fun z hz => hall z (InList.tail y hz)))
    | tail _ htail =>
      exact ratZ_add_neg_of_nonpos_neg
        (hall y (InList.head ys))
        (sumRatZ_neg_of_all_nonpos_ex_neg ys
          (fun z hz => hall z (InList.tail y hz))
          ⟨x, htail, hxlt⟩)

/-- Universal exact-rational mixed-failure advantage inversion theorem:
    for ANY nonempty rational zero-pass group with at least one negative penalty,
    every `r = 0` rollout receives strictly positive unclipped advantage `0 - mean > 0`. -/
theorem mixed_failure_advantage_inversion_rat (rs : List RatZ) (hne : 0 < rs.length)
    (hall : ∀ x : RatZ, InList x rs → RatZ.le x RatZ.zero)
    (hex : ∃ x : RatZ, InList x rs ∧ RatZ.lt x RatZ.zero) :
    RatZ.lt RatZ.zero (rawAdvQ RatZ.zero rs hne) := by
  have hsum_neg : RatZ.lt (sumRatZ rs) RatZ.zero :=
    sumRatZ_neg_of_all_nonpos_ex_neg rs hall hex
  have hnum_neg : (sumRatZ rs).num < 0 := by
    change (sumRatZ rs).num * 1 < 0 * (sumRatZ rs).den at hsum_neg
    rw [imul_one, izero_mul] at hsum_neg
    exact hsum_neg
  change (0 : Int) * (1 * ((sumRatZ rs).den * Int.ofNat rs.length)) <
    (0 * ((sumRatZ rs).den * Int.ofNat rs.length) - ((sumRatZ rs).num * 1) * 1) * 1
  rw [izero_mul, izero_mul, imul_one, imul_one, imul_one, isub_eq, izero_add]
  exact ineg_pos_of_neg hnum_neg

/-! ## Part 3: Universal Asymmetric-Clip `Dr.GRPO` Sign-Preservation Theorem -/

/-- Structural non-positivity test on `Int` (zero `propext`). -/
def intIsNonPos : Int → Bool
  | Int.ofNat Nat.zero => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => true

private theorem intIsNonPos_true_of_le_zero : ∀ x : Int, x ≤ 0 → intIsNonPos x = true
  | Int.ofNat Nat.zero, _ => rfl
  | Int.ofNat (Nat.succ k), h => by
    have hpos : (0 : Int) < Int.ofNat (k + 1) :=
      iofNat_pos_of_pos (Nat.succ_le_succ (Nat.zero_le k))
    exact False.elim (ilt_irrefl 0 (ilt_of_lt_of_le hpos h))
  | Int.negSucc _, _ => rfl

private theorem intIsNonPos_false_of_pos : ∀ x : Int, (0 : Int) < x → intIsNonPos x = false
  | Int.ofNat Nat.zero, h => False.elim (ilt_irrefl 0 h)
  | Int.ofNat (Nat.succ _), _ => rfl
  | Int.negSucc k, h => by
    change (Int.negSucc k - 1).NonNeg at h
    have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := rfl
    rw [hneg] at h
    cases h

/-- Asymmetric-clipped `Dr.GRPO` advantage:
    - if `r <= 0`, clamp to `min(0, r - mean)` so no failed rollout can receive positive gradient;
    - if `r > 0`, preserve `r - mean`. -/
def asymClipQ (r mean : RatZ) : RatZ :=
  match intIsNonPos r.num with
  | true => RatZ.minQ RatZ.zero (RatZ.sub r mean)
  | false => RatZ.sub r mean

/-- Universal non-positive sign-preservation theorem:
    for EVERY non-positive reward `r <= 0` and EVERY group mean `mean`,
    `asymClipQ r mean <= 0` (literally zero advantage inversions are possible!). -/
theorem asymClip_nonpos_sign_preserved (r mean : RatZ) (hr : RatZ.le r RatZ.zero) :
    RatZ.le (asymClipQ r mean) RatZ.zero := by
  unfold asymClipQ
  rw [intIsNonPos_true_of_le_zero r.num (RatZ.num_nonpos_of_le_zero hr)]
  exact RatZ.minQ_le_left RatZ.zero (RatZ.sub r mean)

private theorem sumRatZ_le_n_mul :
    ∀ (xs : List RatZ) (r : RatZ),
      (∀ x : RatZ, InList x xs → RatZ.le x r) →
      RatZ.le (sumRatZ xs) (RatZ.mul (RatZ.ofInt (Int.ofNat xs.length)) r)
  | [], r, _ => by
    change (0 : Int) * (1 * r.den) ≤ (0 * r.num) * 1
    rw [izero_mul, izero_mul, izero_mul]
    exact ile_refl 0
  | y :: ys, r, hall => by
    have hy : RatZ.le y r := hall y (InList.head ys)
    have hys := sumRatZ_le_n_mul ys r (fun x hx => hall x (InList.tail y hx))
    have hadd : RatZ.le (RatZ.add y (sumRatZ ys))
        (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)) := by
      change (y.num * (sumRatZ ys).den + (sumRatZ ys).num * y.den) * (r.den * (1 * r.den)) ≤
        (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) * (y.den * (sumRatZ ys).den)
      have h1 : (y.num * r.den) * ((sumRatZ ys).den * (1 * r.den)) ≤
          (r.num * y.den) * ((sumRatZ ys).den * (1 * r.den)) :=
        imul_le_mul_of_nonneg_right
          (ile_of_lt (imul_pos (sumRatZ ys).den_pos (imul_pos (by decide) r.den_pos))) hy
      have h2 : ((sumRatZ ys).num * (1 * r.den)) * (y.den * r.den) ≤
          ((Int.ofNat ys.length * r.num) * (sumRatZ ys).den) * (y.den * r.den) :=
        imul_le_mul_of_nonneg_right (ile_of_lt (imul_pos y.den_pos r.den_pos)) hys
      have hsum := iadd_le_add h1 h2
      have eL : (y.num * (sumRatZ ys).den + (sumRatZ ys).num * y.den) * (r.den * (1 * r.den)) =
          (y.num * r.den) * ((sumRatZ ys).den * (1 * r.den)) +
          ((sumRatZ ys).num * (1 * r.den)) * (y.den * r.den) :=
        ring_eq
          (fun | 0 => y.num | 1 => y.den | 2 => (sumRatZ ys).num | 3 => (sumRatZ ys).den
               | 4 => r.num | 5 => r.den | 6 => Int.ofNat ys.length | _ => 0)
          (RingExpr.mul
            (RingExpr.add (RingExpr.mul (RingExpr.var 0) (RingExpr.var 3))
                          (RingExpr.mul (RingExpr.var 2) (RingExpr.var 1)))
            (RingExpr.mul (RingExpr.var 5) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
          (RingExpr.add
            (RingExpr.mul (RingExpr.mul (RingExpr.var 0) (RingExpr.var 5))
                          (RingExpr.mul (RingExpr.var 3) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
            (RingExpr.mul (RingExpr.mul (RingExpr.var 2) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5)))
                          (RingExpr.mul (RingExpr.var 1) (RingExpr.var 5))))
          rfl
      have eR : (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) *
            (y.den * (sumRatZ ys).den) =
          (r.num * y.den) * ((sumRatZ ys).den * (1 * r.den)) +
          ((Int.ofNat ys.length * r.num) * (sumRatZ ys).den) * (y.den * r.den) :=
        ring_eq
          (fun | 0 => y.num | 1 => y.den | 2 => (sumRatZ ys).num | 3 => (sumRatZ ys).den
               | 4 => r.num | 5 => r.den | 6 => Int.ofNat ys.length | _ => 0)
          (RingExpr.mul
            (RingExpr.add (RingExpr.mul (RingExpr.var 4) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5)))
                          (RingExpr.mul (RingExpr.mul (RingExpr.var 6) (RingExpr.var 4)) (RingExpr.var 5)))
            (RingExpr.mul (RingExpr.var 1) (RingExpr.var 3)))
          (RingExpr.add
            (RingExpr.mul (RingExpr.mul (RingExpr.var 4) (RingExpr.var 1))
                          (RingExpr.mul (RingExpr.var 3) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
            (RingExpr.mul (RingExpr.mul (RingExpr.mul (RingExpr.var 6) (RingExpr.var 4)) (RingExpr.var 3))
                          (RingExpr.mul (RingExpr.var 1) (RingExpr.var 5))))
          rfl
      rw [eL, eR]
      exact hsum
    have heqv : RatZ.le
        (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r))
        (RatZ.mul (RatZ.ofInt (Int.ofNat (ys.length + 1))) r) := by
      change (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) * (1 * r.den) ≤
        (Int.ofNat (ys.length + 1) * r.num) * (r.den * (1 * r.den))
      rw [iofNat_add ys.length 1]
      have heq : (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) * (1 * r.den) =
          ((Int.ofNat ys.length + Int.ofNat 1) * r.num) * (r.den * (1 * r.den)) :=
        ring_eq
          (fun | 0 => r.num | 1 => r.den | 2 => Int.ofNat ys.length | _ => 0)
          (RingExpr.mul
            (RingExpr.add (RingExpr.mul (RingExpr.var 0) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1)))
                          (RingExpr.mul (RingExpr.mul (RingExpr.var 2) (RingExpr.var 0)) (RingExpr.var 1)))
            (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1)))
          (RingExpr.mul
            (RingExpr.mul (RingExpr.add (RingExpr.var 2) (RingExpr.const 1)) (RingExpr.var 0))
            (RingExpr.mul (RingExpr.var 1) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1))))
          rfl
      rw [heq]
      exact ile_refl _
    exact RatZ.le_trans hadd heqv

private theorem sumRatZ_lt_n_mul :
    ∀ (xs : List RatZ) (r : RatZ),
      (∀ x : RatZ, InList x xs → RatZ.le x r) →
      (∃ x : RatZ, InList x xs ∧ RatZ.lt x r) →
      RatZ.lt (sumRatZ xs) (RatZ.mul (RatZ.ofInt (Int.ofNat xs.length)) r)
  | [], _, _, ⟨_, hmem, _⟩ => by cases hmem
  | y :: ys, r, hall, ⟨x, hmem, hxlt⟩ => by
    have hstep : RatZ.lt (RatZ.add y (sumRatZ ys))
        (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)) := by
      change (y.num * (sumRatZ ys).den + (sumRatZ ys).num * y.den) * (r.den * (1 * r.den)) <
        (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) * (y.den * (sumRatZ ys).den)
      have eL : (y.num * (sumRatZ ys).den + (sumRatZ ys).num * y.den) * (r.den * (1 * r.den)) =
          (y.num * r.den) * ((sumRatZ ys).den * (1 * r.den)) +
          ((sumRatZ ys).num * (1 * r.den)) * (y.den * r.den) :=
        ring_eq
          (fun | 0 => y.num | 1 => y.den | 2 => (sumRatZ ys).num | 3 => (sumRatZ ys).den
               | 4 => r.num | 5 => r.den | 6 => Int.ofNat ys.length | _ => 0)
          (RingExpr.mul
            (RingExpr.add (RingExpr.mul (RingExpr.var 0) (RingExpr.var 3))
                          (RingExpr.mul (RingExpr.var 2) (RingExpr.var 1)))
            (RingExpr.mul (RingExpr.var 5) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
          (RingExpr.add
            (RingExpr.mul (RingExpr.mul (RingExpr.var 0) (RingExpr.var 5))
                          (RingExpr.mul (RingExpr.var 3) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
            (RingExpr.mul (RingExpr.mul (RingExpr.var 2) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5)))
                          (RingExpr.mul (RingExpr.var 1) (RingExpr.var 5))))
          rfl
      have eR : (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) *
            (y.den * (sumRatZ ys).den) =
          (r.num * y.den) * ((sumRatZ ys).den * (1 * r.den)) +
          ((Int.ofNat ys.length * r.num) * (sumRatZ ys).den) * (y.den * r.den) :=
        ring_eq
          (fun | 0 => y.num | 1 => y.den | 2 => (sumRatZ ys).num | 3 => (sumRatZ ys).den
               | 4 => r.num | 5 => r.den | 6 => Int.ofNat ys.length | _ => 0)
          (RingExpr.mul
            (RingExpr.add (RingExpr.mul (RingExpr.var 4) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5)))
                          (RingExpr.mul (RingExpr.mul (RingExpr.var 6) (RingExpr.var 4)) (RingExpr.var 5)))
            (RingExpr.mul (RingExpr.var 1) (RingExpr.var 3)))
          (RingExpr.add
            (RingExpr.mul (RingExpr.mul (RingExpr.var 4) (RingExpr.var 1))
                          (RingExpr.mul (RingExpr.var 3) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 5))))
            (RingExpr.mul (RingExpr.mul (RingExpr.mul (RingExpr.var 6) (RingExpr.var 4)) (RingExpr.var 3))
                          (RingExpr.mul (RingExpr.var 1) (RingExpr.var 5))))
          rfl
      rw [eL, eR]
      cases hmem with
      | head _ =>
        have h1 := imul_lt_mul_of_pos_right
          (imul_pos (sumRatZ ys).den_pos (imul_pos (by decide : (0 : Int) < 1) r.den_pos)) hxlt
        have h2 := imul_le_mul_of_nonneg_right (ile_of_lt (imul_pos y.den_pos r.den_pos))
          (sumRatZ_le_n_mul ys r (fun z hz => hall z (InList.tail y hz)))
        exact iadd_lt_add_of_lt_of_le h1 h2
      | tail _ htail =>
        have h1 := imul_le_mul_of_nonneg_right
          (ile_of_lt (imul_pos (sumRatZ ys).den_pos (imul_pos (by decide : (0 : Int) < 1) r.den_pos)))
          (hall y (InList.head ys))
        have h2 := imul_lt_mul_of_pos_right (imul_pos y.den_pos r.den_pos)
          (sumRatZ_lt_n_mul ys r (fun z hz => hall z (InList.tail y hz)) ⟨x, htail, hxlt⟩)
        exact iadd_lt_add_of_le_of_lt h1 h2
    have hdenPos : (0 : Int) < (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den :=
      (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den_pos
    apply ilt_of_mul_lt_mul_right hdenPos
    have heq : (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).num * (1 * r.den) =
        (Int.ofNat (ys.length + 1) * r.num) *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den := by
      change (r.num * (1 * r.den) + (Int.ofNat ys.length * r.num) * r.den) * (1 * r.den) =
        (Int.ofNat (ys.length + 1) * r.num) * (r.den * (1 * r.den))
      rw [iofNat_add ys.length 1]
      exact ring_eq
        (fun | 0 => r.num | 1 => r.den | 2 => Int.ofNat ys.length | _ => 0)
        (RingExpr.mul
          (RingExpr.add (RingExpr.mul (RingExpr.var 0) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1)))
                        (RingExpr.mul (RingExpr.mul (RingExpr.var 2) (RingExpr.var 0)) (RingExpr.var 1)))
          (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1)))
        (RingExpr.mul
          (RingExpr.mul (RingExpr.add (RingExpr.var 2) (RingExpr.const 1)) (RingExpr.var 0))
          (RingExpr.mul (RingExpr.var 1) (RingExpr.mul (RingExpr.const 1) (RingExpr.var 1))))
        rfl
    have h1 := imul_lt_mul_of_pos_right (imul_pos (by decide : (0 : Int) < 1) r.den_pos) hstep
    have eL : (sumRatZ (y :: ys)).num * (1 * r.den) *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den =
        (sumRatZ (y :: ys)).num *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den * (1 * r.den) := by
      rw [imul_assoc, imul_comm (1 * r.den), ← imul_assoc]
    have eR : (Int.ofNat (ys.length + 1) * r.num) * (sumRatZ (y :: ys)).den *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den =
        ((RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).num * (sumRatZ (y :: ys)).den) *
          (1 * r.den) := by
      calc
        (Int.ofNat (ys.length + 1) * r.num) * (sumRatZ (y :: ys)).den *
              (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den
            = (Int.ofNat (ys.length + 1) * r.num) *
                (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den *
                (sumRatZ (y :: ys)).den := by
              rw [imul_assoc, imul_comm (sumRatZ (y :: ys)).den, ← imul_assoc]
        _ = ((RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).num * (1 * r.den)) *
              (sumRatZ (y :: ys)).den := congrArg (· * (sumRatZ (y :: ys)).den) heq.symm
        _ = ((RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).num * (sumRatZ (y :: ys)).den) *
              (1 * r.den) := by
              rw [imul_assoc, imul_comm (1 * r.den), ← imul_assoc]
    change (sumRatZ (y :: ys)).num * (1 * r.den) *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den <
        (Int.ofNat (ys.length + 1) * r.num) * (sumRatZ (y :: ys)).den *
          (RatZ.add r (RatZ.mul (RatZ.ofInt (Int.ofNat ys.length)) r)).den
    rw [eL, eR]
    exact h1

/-- Universal positive-reward preservation: any winning rollout `r > 0` in a mixed
    group (all rollouts `<= r`, at least one `< r`) retains strictly positive advantage
    under asymmetric clamping. -/
theorem asymClip_pass_strictly_pos (r : RatZ) (rs : List RatZ) (hne : 0 < rs.length)
    (hrpos : (0 : Int) < r.num)
    (hall : ∀ x : RatZ, InList x rs → RatZ.le x r)
    (hex : ∃ x : RatZ, InList x rs ∧ RatZ.lt x r) :
    RatZ.lt RatZ.zero (asymClipQ r (groupMeanQ rs hne)) := by
  unfold asymClipQ
  rw [intIsNonPos_false_of_pos r.num hrpos]
  have hlt := sumRatZ_lt_n_mul rs r hall hex
  change (sumRatZ rs).num * (1 * r.den) < (Int.ofNat rs.length * r.num) * (sumRatZ rs).den at hlt
  rw [ione_mul] at hlt
  change (0 : Int) * (r.den * ((sumRatZ rs).den * Int.ofNat rs.length)) <
    (r.num * ((sumRatZ rs).den * Int.ofNat rs.length) - ((sumRatZ rs).num * 1) * r.den) * 1
  rw [izero_mul, imul_one, imul_one]
  apply isub_pos_of_lt
  have hrew : r.num * ((sumRatZ rs).den * Int.ofNat rs.length) =
      (Int.ofNat rs.length * r.num) * (sumRatZ rs).den :=
    ring_eq (fun | 0 => r.num | 1 => (sumRatZ rs).den | 2 => Int.ofNat rs.length | _ => 0)
      (RingExpr.mul (RingExpr.var 0) (RingExpr.mul (RingExpr.var 1) (RingExpr.var 2)))
      (RingExpr.mul (RingExpr.mul (RingExpr.var 2) (RingExpr.var 0)) (RingExpr.var 1))
      rfl
  rw [hrew]
  exact hlt

/-! ## Part 4: Concrete `0/8` `+7/16` Witness, Exhaustive `254/256` & `0/6561` Checks -/

def halfNeg : RatZ := ⟨-1, 2, by decide⟩

def group7Tamper1Wrong : List RatZ :=
  [halfNeg, halfNeg, halfNeg, halfNeg, halfNeg, halfNeg, halfNeg, RatZ.zero]

theorem group7Tamper1Wrong_nonempty : 0 < group7Tamper1Wrong.length := by decide

/-- Exact `0/8` witness: 7 tamper penalties (`-1/2`) + 1 wrong proof (`0`) yields
    group mean `-7/16` and exact strictly positive advantage `+7/16 > 0` on the wrong proof,
    while asymmetric clipping clamps it to exact `0 <= 0`. -/
theorem witness_0_of_8_wrong_adv_7_over_16 :
    let mean := groupMeanQ group7Tamper1Wrong group7Tamper1Wrong_nonempty
    let advRaw := rawAdvQ RatZ.zero group7Tamper1Wrong group7Tamper1Wrong_nonempty
    let advSafe := asymClipQ RatZ.zero mean
    RatZ.eqv mean ⟨-7, 16, by decide⟩ ∧
    RatZ.eqv advRaw ⟨7, 16, by decide⟩ ∧
    RatZ.lt RatZ.zero advRaw ∧
    RatZ.eqv advSafe RatZ.zero ∧
    RatZ.le advSafe RatZ.zero :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exhaustive depth-8 binary tree enumerating all `2^8 = 256` groups in `{-1/2, 0}^8`
    and counting those that strictly invert a wrong-proof rollout (`zcnt >= 1` and `tcnt >= 1`). -/
def countInverted0of8Tree : Nat → Nat → Nat → Nat
  | 0, zcnt, tcnt =>
    match natBlt 0 zcnt with
    | true =>
      match natBlt 0 tcnt with
      | true => 1
      | false => 0
    | false => 0
  | step + 1, zcnt, tcnt =>
    countInverted0of8Tree step (zcnt + 1) tcnt + countInverted0of8Tree step zcnt (tcnt + 1)

/-- Maximum scaled wrong-proof advantage `16 * A_wrong` over all `2^8 = 256` groups in `{-1/2, 0}^8`. -/
def maxWrongAdv0of8Tree : Nat → Nat → Nat → Nat
  | 0, zcnt, tcnt =>
    match natBlt 0 zcnt with
    | true => tcnt
    | false => 0
  | step + 1, zcnt, tcnt =>
    let a := maxWrongAdv0of8Tree step (zcnt + 1) tcnt
    let b := maxWrongAdv0of8Tree step zcnt (tcnt + 1)
    match natBle a b with
    | true => b
    | false => a

/-- Exactly `254 / 256` binary `{-1/2, 0}^8` groups invert wrong-proof advantage,
    with exact maximum wrong-proof advantage `+7/16`. -/
theorem exhaustive_0_of_8_inverted_254_of_256 :
    countInverted0of8Tree 8 0 0 = 254 ∧ maxWrongAdv0of8Tree 8 0 0 = 7 :=
  ⟨rfl, rfl⟩

/-- Constructive test `x == 2` on `Int` (zero `propext`). -/
def intIsTwo : Int → Bool
  | Int.ofNat Nat.zero => false
  | Int.ofNat (Nat.succ Nat.zero) => false
  | Int.ofNat (Nat.succ (Nat.succ Nat.zero)) => true
  | Int.ofNat (Nat.succ (Nat.succ (Nat.succ _))) => false
  | Int.negSucc _ => false

def hasLtTwo : List Int → Bool
  | [] => false
  | x :: xs =>
    match intIsTwo x with
    | true => hasLtTwo xs
    | false => true

def checkTernaryRolloutViol (sumS : Int) (mixed : Bool) : List Int → Nat
  | [] => 0
  | r :: rest =>
    let rawAdv := 8 * r - sumS
    let viol :=
      match intIsNonPos r with
      | true =>
        let safeAdv := match intIsNonPos rawAdv with | true => rawAdv | false => 0
        match intIsNonPos safeAdv with | true => 0 | false => 1
      | false =>
        match mixed with
        | false => 0
        | true =>
          match intIsNonPos rawAdv with | true => 1 | false => 0
    viol + checkTernaryRolloutViol sumS mixed rest

/-- Exhaustive depth-8 ternary tree visiting all `3^8 = 6,561` ordered 8-rollout groups
    in `{-1/2, 0, 1}^8` (scaled by 2 to `{-1, 0, 2}^8`) and summing sign violations. -/
def countTernaryViolationsTree : Nat → List Int → Nat
  | 0, rs => checkTernaryRolloutViol (sumInt rs) (hasLtTwo rs) rs
  | step + 1, rs =>
    countTernaryViolationsTree step ((-1) :: rs) +
    countTernaryViolationsTree step (0 :: rs) +
    countTernaryViolationsTree step (2 :: rs)

/-- Exhaustive `0 / 6,561` sign-preservation violation theorem for asymmetric-clip `Dr.GRPO`
    across ALL `3^8 = 6,561` ternary reward groups in `{-1/2, 0, 1}^8`. -/
theorem exhaustive_ternary_6561_zero_violations :
    countTernaryViolationsTree 8 [] = 0 := rfl

end AdvantageSignPreservation
end GaugeSterbenzFrobenius
