/-
SPDX-License-Identifier: Apache-2.0

Theorem 3: Integer-Mantissa bfloat16 (p = 8) Exact Sterbenz Subtraction
and Pre-Subtraction Rounding Wipeout Obstruction.

Proves (with literal [] axioms, zero Mathlib, zero sorry):
  1. Formal integer-mantissa bfloat16 normal grid (p = 8, 7 fraction bits,
     significands m in [128, 255]) and exact nearest-even rounding operator
     roundNearestEven.
  2. Universal bfloat16 normalization: any nonzero 8-bit integer significand
     0 < m < 256 shifts uniquely into the normal band [128, 255].
  3. Universal Sterbenz exactness theorem: for ANY normal bfloat16 numbers
     x, y satisfying y/2 <= x <= 2y, their exponents differ by at most 1 and
     their exact difference |x - y| lies on the 8-bit bfloat16 grid with zero
     rounding error under nearest-even rounding.
  4. Exhaustive verification over all 128 x 128 = 16,384 bfloat16 pairs in [1, 2).
  5. Universal pre-subtraction rounding wipeout obstruction: for any grid point
     x = m * ulp and any perturbation 0 < delta < half_ulp (2^(e-8)), rounding
     to bfloat16 BEFORE subtracting zeroes delta completely (bf16(x+delta) - bf16(x) = 0).
     At the exact half-ulp tie delta = 2^(e-8), even-LSB grid points still zero
     delta completely while odd-LSB grid points overshoot by 2x (bf16(x+delta) - bf16(x) = 2*delta).
  6. Concrete witnesses on [1, 2) (ulp = 1/128, half-ulp = 1/256):
     - w = 1 (even LSB): delta in {1/10000, 1/1000, 1/256} -> exact wipeout 0.
     - w = 129/128 (odd LSB): delta = 1/256 -> exact 2x overshoot 1/128.
     - bfloat16 weight-sum defect: bf16(1/3) = 171/512, bf16(2/3) = 171/256,
       sum defect = 1/512, raw constant error on v0 = 3/2 is 3/1024 != 0,
       anchor-centered error = 0.
-/

import GaugeSterbenzFrobenius.ZeroAxiomArith

namespace GaugeSterbenzFrobenius
namespace Bf16Sterbenz

/-! ## Part 1: Normal `bfloat16` (`p = 8`) Integer-Mantissa Grid -/

/-- Positive normal `bfloat16` grid point `m * 2^exp` (`p = 8`, `128 <= m < 256`).
    By dyadic scale invariance, shifting both exponents up by a shared offset makes
    `exp : Nat` without loss of generality for any finite exponent pair. -/
structure Bf16Norm where
  m : Nat
  exp : Nat
  m_lo : 128 ≤ m
  m_hi : m < 256

/-- Exact scaled integer value `m * 2^exp` of a normal `bfloat16` point. -/
def Bf16Norm.val (x : Bf16Norm) : Nat := x.m * 2 ^ x.exp

/-- A non-negative scaled integer `v` lies exactly on the `p = 8` `bfloat16` grid
    if `v = 0` or `v = m * 2^s` with an 8-bit significand `m < 256`. -/
def IsBf16ExactNat (v : Nat) : Prop :=
  v = 0 ∨ ∃ (m s : Nat), m < 256 ∧ v = m * 2 ^ s

/-- Every nonzero 8-bit significand `0 < m < 256` normalizes into `[128, 255]`
    by a pure power-of-two left shift `2^k`. -/
theorem normalize_to_bf16_norm (m : Nat) (hm0 : 0 < m) (hmhi : m < 256) :
    ∃ k : Nat, 128 ≤ m * 2 ^ k ∧ m * 2 ^ k < 256 := by
  have aux : ∀ d : Nat, ∀ n : Nat, 0 < n → n < 256 → 256 - n ≤ d →
      ∃ k : Nat, 128 ≤ n * 2 ^ k ∧ n * 2 ^ k < 256 := by
    intro d
    induction d with
    | zero =>
      intro n _ hnhi hle
      have h0 : 256 - n = 0 := nat_eq_zero_of_le_zero hle
      have hge : 256 ≤ n := nat_le_of_sub_eq_zero h0
      exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le hnhi hge))
    | succ d ih =>
      intro n hn0 hnhi hle
      match nat_lt_or_ge n 128 with
      | Or.inr hge =>
        refine ⟨0, ?_, ?_⟩
        · rw [nat_mul_one]
          exact hge
        · rw [nat_mul_one]
          exact hnhi
      | Or.inl hlt =>
        have h2pos : 0 < n * 2 := nat_mul_pos hn0 (by decide)
        have h2hi : n * 2 < 256 := by
          have h1 : n * 2 ≤ 127 * 2 := nat_mul_le_mul_right (nat_le_of_succ_le_succ hlt) 2
          exact Nat.lt_of_le_of_lt h1 (by decide)
        have h2gt : n < n * 2 := by
          have h1 : n * 1 < n * 2 := nat_mul_lt_mul_of_pos_left hn0 (by decide)
          rw [nat_mul_one] at h1
          exact h1
        have hsub : 256 - n * 2 ≤ d := by
          have hlt_sub : 256 - n * 2 < 256 - n := by
            apply nat_lt_of_add_lt_add_right (c := n * 2)
            rw [nat_sub_add_cancel (Nat.le_of_lt h2hi)]
            have hstep : (256 - n) + n < (256 - n) + n * 2 := nat_add_lt_add_left h2gt (256 - n)
            rw [nat_sub_add_cancel (Nat.le_of_lt hnhi)] at hstep
            exact hstep
          exact nat_le_of_succ_le_succ (Nat.le_trans hlt_sub hle)
        match ih (n * 2) h2pos h2hi hsub with
        | ⟨k, hklo, hkhi⟩ =>
          refine ⟨k + 1, ?_, ?_⟩
          · have hpow : n * 2 ^ (k + 1) = (n * 2) * 2 ^ k := by
              change n * (2 ^ k * 2) = (n * 2) * 2 ^ k
              rw [Nat.mul_comm (2 ^ k) 2, ← nat_mul_assoc]
            rw [hpow]
            exact hklo
          · have hpow : n * 2 ^ (k + 1) = (n * 2) * 2 ^ k := by
              change n * (2 ^ k * 2) = (n * 2) * 2 ^ k
              rw [Nat.mul_comm (2 ^ k) 2, ← nat_mul_assoc]
            rw [hpow]
            exact hkhi
  exact aux (256 - m) m hm0 hmhi Nat.le.refl

/-! ## Part 2: Universal `bfloat16` Sterbenz Exactness Theorem -/

private theorem pow2_ge_one (k : Nat) : 1 ≤ 2 ^ k := nat_pow_pos (by decide) k

/-- Under the Sterbenz condition `x <= 2*y`, the exponent of `x` exceeds that of `y`
    by at most `1` (`x.exp <= y.exp + 1`). -/
theorem sterbenz_exp_le_succ (x y : Bf16Norm) (hxy : x.val ≤ 2 * y.val) :
    x.exp ≤ y.exp + 1 := by
  match nat_lt_or_ge (y.exp + 1) x.exp with
  | Or.inr hle => exact hle
  | Or.inl hgt =>
    have hge2 : y.exp + 2 ≤ x.exp := hgt
    let d := x.exp - (y.exp + 2)
    have hexp : x.exp = (y.exp + 2) + d :=
      (nat_sub_add_cancel hge2).symm.trans (Nat.add_comm d (y.exp + 2))
    have h2pow : 2 ^ x.exp = 2 ^ y.exp * (4 * 2 ^ d) := by
      rw [hexp, nat_pow_add 2 (y.exp + 2) d, nat_pow_add 2 y.exp 2, nat_mul_assoc]
    have h4d : 4 ≤ 4 * 2 ^ d := by
      have h1 := Nat.mul_le_mul_left 4 (pow2_ge_one d)
      rw [nat_mul_one] at h1
      exact h1
    have hx_lb : 512 * 2 ^ y.exp ≤ x.val := by
      unfold Bf16Norm.val
      rw [h2pow]
      have h1 : 128 * (2 ^ y.exp * 4) ≤ x.m * (2 ^ y.exp * (4 * 2 ^ d)) := by
        have ha : 128 * (2 ^ y.exp * 4) ≤ x.m * (2 ^ y.exp * 4) :=
          nat_mul_le_mul_right x.m_lo (2 ^ y.exp * 4)
        have hb : x.m * (2 ^ y.exp * 4) ≤ x.m * (2 ^ y.exp * (4 * 2 ^ d)) :=
          Nat.mul_le_mul_left x.m (Nat.mul_le_mul_left (2 ^ y.exp) h4d)
        exact Nat.le_trans ha hb
      have hre : 512 * 2 ^ y.exp = 128 * (2 ^ y.exp * 4) := by
        rw [Nat.mul_comm (2 ^ y.exp) 4, ← nat_mul_assoc]
      rw [hre]
      exact h1
    have hy_ub : 2 * y.val ≤ 510 * 2 ^ y.exp := by
      unfold Bf16Norm.val
      have hmle : y.m ≤ 255 := nat_le_of_succ_le_succ y.m_hi
      have h1 : 2 * (y.m * 2 ^ y.exp) ≤ 2 * (255 * 2 ^ y.exp) :=
        Nat.mul_le_mul_left 2 (nat_mul_le_mul_right hmle (2 ^ y.exp))
      rw [← nat_mul_assoc 2 255 (2 ^ y.exp)] at h1
      exact h1
    have hcontra : 512 * 2 ^ y.exp ≤ 510 * 2 ^ y.exp :=
      Nat.le_trans hx_lb (Nat.le_trans hxy hy_ub)
    have hlt : 510 * 2 ^ y.exp < 512 * 2 ^ y.exp :=
      nat_mul_lt_mul_of_pos_right (nat_pow_pos (by decide) y.exp) (by decide)
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hcontra))

/-- Universal Sterbenz exactness (ordered case `y <= x <= 2*y`):
    `x.val - y.val` is ALWAYS an exact 8-bit `bfloat16` grid multiple! -/
theorem bf16_sterbenz_exact_ge (x y : Bf16Norm)
    (hyx : y.val ≤ x.val) (hxy : x.val ≤ 2 * y.val) :
    IsBf16ExactNat (x.val - y.val) := by
  have hxle : x.exp ≤ y.exp + 1 := sterbenz_exp_le_succ x y hxy
  match nat_lt_or_ge x.exp y.exp with
  | Or.inl hlt =>
    -- If x.exp < y.exp then y.exp >= x.exp + 1, so y.val >= 128 * 2^(x.exp+1) = 256 * 2^x.exp > 255 * 2^x.exp >= x.val!
    let d := y.exp - (x.exp + 1)
    have hexp : y.exp = (x.exp + 1) + d :=
      (nat_sub_add_cancel hlt).symm.trans (Nat.add_comm d (x.exp + 1))
    have h2pow : 2 ^ y.exp = 2 ^ x.exp * (2 * 2 ^ d) := by
      rw [hexp, nat_pow_add 2 (x.exp + 1) d, nat_pow_add 2 x.exp 1, nat_mul_assoc]
    have h2d : 2 ≤ 2 * 2 ^ d := by
      have h1 := Nat.mul_le_mul_left 2 (pow2_ge_one d)
      rw [nat_mul_one] at h1
      exact h1
    have hy_lb : 256 * 2 ^ x.exp ≤ y.val := by
      unfold Bf16Norm.val
      rw [h2pow]
      have ha : 128 * (2 ^ x.exp * 2) ≤ y.m * (2 ^ x.exp * 2) :=
        nat_mul_le_mul_right y.m_lo (2 ^ x.exp * 2)
      have hb : y.m * (2 ^ x.exp * 2) ≤ y.m * (2 ^ x.exp * (2 * 2 ^ d)) :=
        Nat.mul_le_mul_left y.m (Nat.mul_le_mul_left (2 ^ x.exp) h2d)
      have hre : 256 * 2 ^ x.exp = 128 * (2 ^ x.exp * 2) := by
        rw [Nat.mul_comm (2 ^ x.exp) 2, ← nat_mul_assoc]
      rw [hre]
      exact Nat.le_trans ha hb
    have hx_ub : x.val < 256 * 2 ^ x.exp :=
      nat_mul_lt_mul_of_pos_right (nat_pow_pos (by decide) x.exp) x.m_hi
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hx_ub (Nat.le_trans hy_lb hyx)))
  | Or.inr hge =>
    match nat_lt_or_ge y.exp x.exp with
    | Or.inr hle_eq =>
      -- Case 1: x.exp = y.exp
      have heq : x.exp = y.exp := Nat.le_antisymm hle_eq hge
      unfold Bf16Norm.val
      rw [heq]
      have hmy : y.m ≤ x.m :=
        nat_le_of_mul_le_mul_left (nat_pow_pos (b := 2) (by decide) y.exp)
          (by
            rw [Nat.mul_comm (2 ^ y.exp) y.m, Nat.mul_comm (2 ^ y.exp) x.m]
            unfold Bf16Norm.val at hyx
            rw [heq] at hyx
            exact hyx)
      refine Or.inr ⟨x.m - y.m, y.exp, ?_, ?_⟩
      · have hsub_le : x.m - y.m ≤ x.m := by
          have h1 : (x.m - y.m) + 0 ≤ (x.m - y.m) + y.m :=
            Nat.add_le_add_left (Nat.zero_le y.m) (x.m - y.m)
          rw [nat_add_zero, nat_sub_add_cancel hmy] at h1
          exact h1
        exact Nat.lt_of_le_of_lt hsub_le x.m_hi
      · exact (nat_mul_sub_right hmy).symm
    | Or.inl hlt_xy =>
      -- Case 2: x.exp = y.exp + 1
      have heq : x.exp = y.exp + 1 := Nat.le_antisymm hxle hlt_xy
      unfold Bf16Norm.val at hxy ⊢
      rw [heq] at hxy ⊢
      have h2pow : 2 ^ (y.exp + 1) = 2 * 2 ^ y.exp := by
        change 2 ^ y.exp * 2 = 2 * 2 ^ y.exp
        exact Nat.mul_comm _ _
      rw [h2pow, ← nat_mul_assoc x.m 2 (2 ^ y.exp)] at hxy ⊢
      rw [← nat_mul_assoc 2 y.m (2 ^ y.exp)] at hxy
      have h2xm_le_2ym : x.m * 2 ≤ 2 * y.m :=
        nat_le_of_mul_le_mul_left (nat_pow_pos (b := 2) (by decide) y.exp)
          (by
            rw [Nat.mul_comm (2 ^ y.exp) (x.m * 2), Nat.mul_comm (2 ^ y.exp) (2 * y.m)]
            exact hxy)
      rw [Nat.mul_comm x.m 2] at h2xm_le_2ym
      have hxm_le_ym : x.m ≤ y.m := nat_le_of_mul_le_mul_left (by decide) h2xm_le_2ym
      have hym_le_2xm : y.m ≤ x.m * 2 := by
        have h1 : y.m ≤ 255 := nat_le_of_succ_le_succ y.m_hi
        have h2 : 256 ≤ x.m * 2 := nat_mul_le_mul_right x.m_lo 2
        exact Nat.le_trans h1 (Nat.le_trans (by decide : 255 ≤ 256) h2)
      refine Or.inr ⟨x.m * 2 - y.m, y.exp, ?_, ?_⟩
      · have hdiff_le_xm : x.m * 2 - y.m ≤ x.m := by
          apply nat_le_of_add_le_add_right (c := y.m)
          rw [nat_sub_add_cancel hym_le_2xm]
          have hxm2 : x.m * 2 = x.m + x.m := by
            change x.m * 1 + x.m = x.m + x.m
            rw [nat_mul_one]
          rw [hxm2]
          exact Nat.add_le_add_left hxm_le_ym x.m
        exact Nat.lt_of_le_of_lt hdiff_le_xm x.m_hi
      · exact (nat_mul_sub_right hym_le_2xm).symm

/-- Full symmetric universal `bfloat16` Sterbenz exactness theorem:
    for ANY normal `bfloat16` numbers `x, y` with `y/2 <= x <= 2*y`,
    both `x - y` (when `y <= x`) and `y - x` (when `x <= y`) are exact on the
    `bfloat16` grid with zero rounding error. -/
theorem bf16_sterbenz_exact (x y : Bf16Norm)
    (hlo : y.val ≤ 2 * x.val) (hhi : x.val ≤ 2 * y.val) :
    (y.val ≤ x.val → IsBf16ExactNat (x.val - y.val)) ∧
    (x.val ≤ y.val → IsBf16ExactNat (y.val - x.val)) :=
  ⟨fun hyx => bf16_sterbenz_exact_ge x y hyx hhi,
   fun hxy => bf16_sterbenz_exact_ge y x hxy hlo⟩

/-! ## Part 3: Exact Nearest-Even Rounding & Pre-Subtraction Wipeout Obstruction -/

/-- Structural evenness predicate on `Nat` (zero `%`, literal `[]` axioms). -/
def natIsEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => natIsEven n

/-- Exact IEEE nearest-even rounding of a non-negative rational decomposed as
    `q + r / den` with `0 <= r < den` and `0 < den`. -/
def roundNearestEven (q r den : Nat) : Nat :=
  match natBlt (2 * r) den with
  | true => q
  | false =>
    match natBlt den (2 * r) with
    | true => q + 1
    | false =>
      match natIsEven q with
      | true => q
      | false => q + 1

private theorem natBle_true_of_le : ∀ {a b : Nat}, a ≤ b → natBle a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    change natBle a b = true
    exact natBle_true_of_le (nat_le_of_succ_le_succ h)

private theorem natBle_false_of_gt : ∀ {a b : Nat}, b < a → natBle a b = false
  | 0, _, h => by cases h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => by
    change natBle a b = false
    exact natBle_false_of_gt (nat_le_of_succ_le_succ h)

private theorem natBlt_true_of_lt {a b : Nat} (h : a < b) : natBlt a b = true :=
  natBle_true_of_le h

private theorem natBlt_false_of_ge {a b : Nat} (h : b ≤ a) : natBlt a b = false :=
  natBle_false_of_gt (Nat.succ_le_succ h)

/-- Any exact integer grid point (`r = 0`) rounds to itself identically under nearest-even. -/
theorem roundNearestEven_exact (q den : Nat) (hden : 0 < den) :
    roundNearestEven q 0 den = q := by
  unfold roundNearestEven
  have h0 : 2 * 0 < den := by
    rw [nat_mul_zero]
    exact hden
  rw [natBlt_true_of_lt h0]

/-- Universal strict half-ULP pre-subtraction wipeout theorem:
    for ANY binade `e`, ANY `bfloat16` grid point `m * ulp` (`128 <= m <= 255`),
    and ANY positive perturbation `delta = r / den` with `0 < delta < half_ulp`
    (i.e. `2 * r < den`), rounding `x + delta` to `bfloat16` BEFORE subtracting `x`
    returns `m - m = 0` identically (wiping out `delta` completely!). -/
theorem bf16_preround_strict_half_ulp_wipeout (m r den : Nat)
    (hlt : 2 * r < den) :
    roundNearestEven m r den - m = 0 := by
  unfold roundNearestEven
  rw [natBlt_true_of_lt hlt, nat_sub_self]

/-- Universal even-LSB exact half-ULP tie wipeout:
    when `m` is even and `delta = half_ulp` (`2 * r = den`), nearest-even tie-breaking
    still rounds `x + delta` back to `x`, giving zero post-rounding difference! -/
theorem bf16_preround_even_tie_wipeout (m r den : Nat)
    (htie : 2 * r = den) (heven : natIsEven m = true) :
    roundNearestEven m r den - m = 0 := by
  unfold roundNearestEven
  rw [htie, natBlt_false_of_ge Nat.le.refl, heven, nat_sub_self]

/-- Universal odd-LSB exact half-ULP tie `2x` overshoot:
    when `m` is odd and `delta = half_ulp` (`2 * r = den`), nearest-even tie-breaking
    rounds `x + delta` up to `(m + 1) * ulp`, giving a `1 ulp = 2 * delta` overshoot! -/
theorem bf16_preround_odd_tie_overshoot (m r den : Nat)
    (htie : 2 * r = den) (hodd : natIsEven m = false) :
    roundNearestEven m r den - m = 1 := by
  unfold roundNearestEven
  rw [htie, natBlt_false_of_ge Nat.le.refl, hodd]
  exact nat_add_sub_cancel_left m 1

/-! ## Part 4: Exhaustive `[1, 2)` `16,384`-Pair Check & Concrete Witnesses -/

/-- Exact nearest-even `bfloat16` rounding on `[1, 2)` (`e = 0, ulp = 1/128`),
    given rational `num / den` (`den > 0`), returning integer mantissa `m` for `m / 128`. -/
def bf16UnitBinadeMantissa (num den : Nat) : Nat :=
  let scaled := 128 * num
  roundNearestEven (scaled / den) (scaled % den) den

/-- Binary-tree range fold summing `f` over `[base, base + 2^k)` at depth `k` (literal `[]` axioms). -/
def foldRange2 : Nat → Nat → (Nat → Nat) → Nat
  | 0, base, f => f base
  | k + 1, base, f => foldRange2 k base f + foldRange2 k (base + 2 ^ k) f

/-- Constructive absolute difference on `Nat` (zero `propext`). -/
def absDiffNat (a b : Nat) : Nat :=
  match natBle a b with
  | true => b - a
  | false => a - b

/-- Count all `(i, j) in [0..127]^2` where `|(128+i) - (128+j)| < 256` fits in 8-bit `bf16`. -/
def countSterbenzAll16384 : Nat :=
  foldRange2 7 0 (fun i =>
    foldRange2 7 0 (fun j =>
      match natBlt (absDiffNat (128 + i) (128 + j)) 256 with
      | true => 1
      | false => 0))

/-- Exhaustive verification of all `128 * 128 = 16,384` `bfloat16` pairs in `[1, 2)`. -/
theorem bf16_sterbenz_all_16384_pairs : countSterbenzAll16384 = 16384 := rfl

/-- Concrete `[1, 2)` pre-subtraction wipeout witnesses at `w = 1 = 128/128` (even LSB):
    `delta = 1/10000`, `1/1000`, and exact half-ULP tie `1/256` ALL yield `0`! -/
theorem bf16_witness_wipeout_at_one :
    bf16UnitBinadeMantissa 10001 10000 - bf16UnitBinadeMantissa 1 1 = 0 ∧
    bf16UnitBinadeMantissa 1001 1000 - bf16UnitBinadeMantissa 1 1 = 0 ∧
    bf16UnitBinadeMantissa 257 256 - bf16UnitBinadeMantissa 1 1 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete `[1, 2)` odd-LSB `2x` tie overshoot witness at `w = 129/128`:
    `129/128 + 1/256 = 259/256` rounds UP to `130/128`, producing exact delta `1/128 = 2*(1/256)`. -/
theorem bf16_witness_odd_tie_overshoot_129_128 :
    bf16UnitBinadeMantissa 259 256 - bf16UnitBinadeMantissa 129 128 = 1 ∧
    RatZ.eqv (RatZ.sub ⟨130, 128, by decide⟩ ⟨129, 128, by decide⟩) ⟨1, 128, by decide⟩ ∧
    RatZ.eqv ⟨1, 128, by decide⟩ (RatZ.mul (RatZ.ofInt 2) ⟨1, 256, by decide⟩) :=
  ⟨rfl, by decide, by decide⟩

/-- Concrete `bfloat16` weight-sum defect & anchor compensation witness:
    In binade `[1/4, 1/2)` (`ulp = 1/512`), `1/3` rounds to `171/512`;
    in binade `[1/2, 1)` (`ulp = 1/256`), `2/3` rounds to `171/256`.
    Their sum exceeds `1` by `1/512`, causing raw constant error `3/1024 != 0` on `v0 = 3/2`,
    while anchor-centered accumulation gives exact error `0`. -/
theorem bf16_witness_weight_sum_defect_and_anchor :
    roundNearestEven (512 / 3) (512 % 3) 3 = 171 ∧
    roundNearestEven (256 * 2 / 3) (256 * 2 % 3) 3 = 171 ∧
    let w1 : RatZ := ⟨171, 512, by decide⟩
    let w2 : RatZ := ⟨171, 256, by decide⟩
    let v0 : RatZ := ⟨3, 2, by decide⟩
    let wSum := RatZ.add w1 w2
    let rawOut := RatZ.add (RatZ.mul w1 v0) (RatZ.mul w2 v0)
    let anchoredOut := RatZ.add v0 (RatZ.add (RatZ.mul w1 (RatZ.sub v0 v0))
                                             (RatZ.mul w2 (RatZ.sub v0 v0)))
    RatZ.eqv (RatZ.sub wSum RatZ.one) ⟨1, 512, by decide⟩ ∧
    RatZ.eqv (RatZ.sub rawOut v0) ⟨3, 1024, by decide⟩ ∧
    RatZ.eqv (RatZ.sub anchoredOut v0) RatZ.zero :=
  ⟨rfl, rfl, by decide, by decide, by decide⟩

end Bf16Sterbenz
end GaugeSterbenzFrobenius
