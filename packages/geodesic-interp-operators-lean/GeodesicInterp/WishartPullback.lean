/-
SPDX-License-Identifier: Apache-2.0

Wishart-regularized pullback metric `g_a = J^T J + a I`:
universal 2x2 PSD determinant rescue, universal Jacobian pullback PSD identity,
universal spectral condition-number contraction, universal over-smoothing
contrast-decay wall, and exact rational witnesses at `a = 3/20` and `a = 10^4`.

Every theorem in this module depends on literally [] axioms.
-/

import GeodesicInterp.ZeroAxiomArith

namespace GeodesicInterp

/-! ## Part 1: Universal 2x2 & 3x3 PSD Regularization Theorems -/

/-- Determinant of a 2x2 symmetric matrix `[[p, q], [q, s]]` regularized by `a * I`. -/
def det2Reg (p q s a : Int) : Int :=
  (p + a) * (s + a) - q * q

/-- Exact algebraic expansion `det(G + a I) = (p*s - q^2) + a*(p + s) + a^2`. -/
theorem wishart_psd2_det_identity (p q s a : Int) :
    det2Reg p q s a = (p * s - q * q) + a * (p + s) + a * a := by
  unfold det2Reg
  let env : Nat → Int | 0 => p | 1 => q | 2 => s | _ => a
  exact poly_eq (env := env)
    (e₁ := PExpr.sub (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
                     (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
    (e₂ := PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
                                (PExpr.mul (PExpr.var 3) (PExpr.add (PExpr.var 0) (PExpr.var 2))))
                     (PExpr.mul (PExpr.var 3) (PExpr.var 3)))
    rfl

/-- Universal PSD determinant lower bound: for any 2x2 symmetric PSD matrix
(`p >= 0`, `s >= 0`, `p*s - q^2 >= 0`) and `a > 0`, `a^2 <= det(G + a I)`. -/
theorem wishart_psd2_det_ge_sq (p q s a : Int)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hdet : 0 ≤ p * s - q * q) (ha : 0 < a) :
    a * a ≤ det2Reg p q s a := by
  rw [wishart_psd2_det_identity]
  have h1 : 0 ≤ a * (p + s) := int_mul_nonneg (int_le_of_lt ha) (int_nonneg_of_add hp hs)
  have h2 : 0 ≤ (p * s - q * q) + a * (p + s) := int_nonneg_of_add hdet h1
  have h3 := int_add_le_add h2 (int_le_refl (a * a))
  rw [int_zero_add] at h3
  exact h3

/-- Universal strict positivity: Wishart regularization `a > 0` makes every 2x2 PSD
matrix strictly invertible (`0 < det(G + a I)`), curing singular pullbacks `det G = 0`. -/
theorem wishart_psd2_det_pos (p q s a : Int)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hdet : 0 ≤ p * s - q * q) (ha : 0 < a) :
    0 < det2Reg p q s a :=
  int_lt_of_lt_of_le (int_pos_mul_pos ha ha) (wishart_psd2_det_ge_sq p q s a hp hs hdet ha)

/-- Universal Lagrange / Cauchy-Schwarz identity for any 2x2 Jacobian pullback `G = J^T J`:
`G` is unconditionally PSD (`p >= 0, s >= 0, p*s - q^2 = (det J)^2 >= 0`). -/
theorem jtj2_is_psd (j11 j12 j21 j22 : Int) :
    let p := j11 * j11 + j21 * j21
    let q := j11 * j12 + j21 * j22
    let s := j12 * j12 + j22 * j22
    0 ≤ p ∧ 0 ≤ s ∧ p * s - q * q = (j11 * j22 - j12 * j21) * (j11 * j22 - j12 * j21) ∧
    0 ≤ p * s - q * q := by
  let p := j11 * j11 + j21 * j21
  let q := j11 * j12 + j21 * j22
  let s := j12 * j12 + j22 * j22
  have hp : 0 ≤ p := int_nonneg_of_add (int_sq_nonneg j11) (int_sq_nonneg j21)
  have hs : 0 ≤ s := int_nonneg_of_add (int_sq_nonneg j12) (int_sq_nonneg j22)
  have hlag : p * s - q * q = (j11 * j22 - j12 * j21) * (j11 * j22 - j12 * j21) := by
    let env : Nat → Int | 0 => j11 | 1 => j12 | 2 => j21 | _ => j22
    exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
                   (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))
                   (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))))
      (e₂ := PExpr.mul
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))) rfl
  have hdet : 0 ≤ p * s - q * q := by
    rw [hlag]
    exact int_sq_nonneg (j11 * j22 - j12 * j21)
  exact ⟨hp, hs, hlag, hdet⟩

/-- Universal 2x2 Jacobian pullback rescue: for EVERY 2x2 Jacobian `J` (including singular `det J = 0`)
and EVERY `a > 0`, `det(J^T J + a I) >= a^2 > 0`. -/
theorem jtj2_wishart_det_pos (j11 j12 j21 j22 a : Int) (ha : 0 < a) :
    let p := j11 * j11 + j21 * j21
    let q := j11 * j12 + j21 * j22
    let s := j12 * j12 + j22 * j22
    a * a ≤ det2Reg p q s a ∧ 0 < det2Reg p q s a := by
  have hpsd := jtj2_is_psd j11 j12 j21 j22
  exact ⟨wishart_psd2_det_ge_sq _ _ _ a hpsd.1 hpsd.2.1 hpsd.2.2.2 ha,
         wishart_psd2_det_pos _ _ _ a hpsd.1 hpsd.2.1 hpsd.2.2.2 ha⟩

/-- Universal 3x3 diagonal PSD regularization: for any nonnegative eigenvalues
`d1, d2, d3 >= 0` and `a > 0`, `a^3 <= (d1 + a)(d2 + a)(d3 + a)` and `0 < det`. -/
theorem wishart_diag3_det_pos (d1 d2 d3 a : Int)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (ha : 0 < a) :
    a * a * a ≤ (d1 + a) * (d2 + a) * (d3 + a) ∧
    0 < (d1 + a) * (d2 + a) * (d3 + a) := by
  have ha0 : 0 ≤ a := int_le_of_lt ha
  have g1 : a ≤ d1 + a := by
    have h := int_add_le_add h1 (int_le_refl a)
    rw [int_zero_add] at h
    exact h
  have g2 : a ≤ d2 + a := by
    have h := int_add_le_add h2 (int_le_refl a)
    rw [int_zero_add] at h
    exact h
  have g3 : a ≤ d3 + a := by
    have h := int_add_le_add h3 (int_le_refl a)
    rw [int_zero_add] at h
    exact h
  have p1 : 0 ≤ d1 + a := int_le_trans ha0 g1
  have p2 : 0 ≤ d2 + a := int_le_trans ha0 g2
  have m12 : a * a ≤ (d1 + a) * (d2 + a) :=
    int_le_trans (int_mul_le_mul_of_nonneg_right ha0 g1) (int_mul_le_mul_of_nonneg_left p1 g2)
  have p12 : 0 ≤ (d1 + a) * (d2 + a) := int_mul_nonneg p1 p2
  have m123 : a * a * a ≤ (d1 + a) * (d2 + a) * (d3 + a) :=
    int_le_trans (int_mul_le_mul_of_nonneg_right ha0 m12) (int_mul_le_mul_of_nonneg_left p12 g3)
  have hpos : 0 < a * a * a := int_pos_mul_pos (int_pos_mul_pos ha ha) ha
  exact ⟨m123, int_lt_of_lt_of_le hpos m123⟩

/-! ## Part 2: Universal Spectral Conditioning Contraction & Over-Smoothing Wall -/

/-- Exact factorization for condition-number difference under Wishart shift `a1 < a2`:
`(lmax + a1)(lmin + a2) - (lmax + a2)(lmin + a1) = (lmax - lmin)(a2 - a1)`. -/
theorem wishart_kappa_diff_factor (lmax lmin a1 a2 : Int) :
    (lmax + a1) * (lmin + a2) - (lmax + a2) * (lmin + a1) = (lmax - lmin) * (a2 - a1) := by
  let env : Nat → Int | 0 => lmax | 1 => lmin | 2 => a1 | _ => a2
  exact poly_eq (env := env)
    (e₁ := PExpr.sub (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.add (PExpr.var 1) (PExpr.var 3)))
                     (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.add (PExpr.var 1) (PExpr.var 2))))
    (e₂ := PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 3) (PExpr.var 2)))
    rfl

/-- Universal strict condition-number contraction (cross-multiplied exact `Int` inequality):
for all `lmax > lmin >= 0` and `0 < a1 < a2`,
`(lmax + a2)/(lmin + a2) < (lmax + a1)/(lmin + a1)`. -/
theorem wishart_kappa_strict_contraction (lmax lmin a1 a2 : Int)
    (_hlmin : 0 ≤ lmin) (hgap : lmin < lmax) (_ha1 : 0 < a1) (ha : a1 < a2) :
    (lmax + a2) * (lmin + a1) < (lmax + a1) * (lmin + a2) := by
  apply int_lt_of_sub_pos
  rw [wishart_kappa_diff_factor]
  exact int_pos_mul_pos (int_sub_pos_of_lt hgap) (int_sub_pos_of_lt ha)

/-- `RatZ` form of strict condition-number contraction. -/
theorem wishart_kappa_strict_contraction_rat (lmax lmin a1 a2 : Int)
    (hlmin : 0 ≤ lmin) (hgap : lmin < lmax) (ha1 : 0 < a1) (ha : a1 < a2) :
    let d1 : 0 < lmin + a1 := int_pos_of_nonneg_add_pos hlmin ha1
    let d2 : 0 < lmin + a2 := int_pos_of_nonneg_add_pos hlmin (int_lt_trans ha1 ha)
    RatZ.lt ⟨lmax + a2, lmin + a2, d2⟩ ⟨lmax + a1, lmin + a1, d1⟩ :=
  wishart_kappa_strict_contraction lmax lmin a1 a2 hlmin hgap ha1 ha

/-- Universal improvement over unregularized `a = 0` when `0 < lmin < lmax` and `0 < a`. -/
theorem wishart_kappa_beats_unreg (lmax lmin a : Int)
    (hgap : lmin < lmax) (ha : 0 < a) :
    (lmax + a) * lmin < lmax * (lmin + a) := by
  apply int_lt_of_sub_pos
  have heq : lmax * (lmin + a) - (lmax + a) * lmin = (lmax - lmin) * a := by
    let env : Nat → Int | 0 => lmax | 1 => lmin | _ => a
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
                       (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1)))
      (e₂ := PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) rfl
  rw [heq]
  exact int_pos_mul_pos (int_sub_pos_of_lt hgap) ha

/-- Universal spectral-contrast decay (over-smoothing wall, cross-multiplied exact `Int` inequality):
for all `lmax > lmin >= 0` and `0 < a1 < a2`,
`(lmax - lmin)/(lmax + lmin + 2*a2) < (lmax - lmin)/(lmax + lmin + 2*a1)`. -/
theorem wishart_contrast_strict_decay (lmax lmin a1 a2 : Int)
    (_hlmin : 0 ≤ lmin) (hgap : lmin < lmax) (_ha1 : 0 < a1) (ha : a1 < a2) :
    (lmax - lmin) * (lmax + lmin + 2 * a1) < (lmax - lmin) * (lmax + lmin + 2 * a2) := by
  apply int_lt_of_sub_pos
  have heq : (lmax - lmin) * (lmax + lmin + 2 * a2) - (lmax - lmin) * (lmax + lmin + 2 * a1) =
      2 * (lmax - lmin) * (a2 - a1) := by
    let env : Nat → Int | 0 => lmax | 1 => lmin | 2 => a1 | _ => a2
    exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1))
          (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 2) (PExpr.var 3))))
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1))
          (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 2) (PExpr.var 2)))))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
        (PExpr.sub (PExpr.var 3) (PExpr.var 2))) rfl
  rw [heq]
  exact int_pos_mul_pos (int_pos_mul_pos (int_pos_of_nat_succ 1) (int_sub_pos_of_lt hgap))
    (int_sub_pos_of_lt ha)

/-- `RatZ` form of strict spectral-contrast decay. -/
theorem wishart_contrast_strict_decay_rat (lmax lmin a1 a2 : Int)
    (hlmin : 0 ≤ lmin) (hgap : lmin < lmax) (ha1 : 0 < a1) (ha : a1 < a2) :
    let s0 : 0 < lmax + lmin := int_pos_of_pos_add_nonneg (int_lt_of_le_of_lt hlmin hgap) hlmin
    let d1 : 0 < lmax + lmin + 2 * a1 :=
      int_pos_of_pos_add_nonneg s0 (int_le_of_lt (int_pos_mul_pos (int_pos_of_nat_succ 1) ha1))
    let d2 : 0 < lmax + lmin + 2 * a2 :=
      int_pos_of_pos_add_nonneg s0
        (int_le_of_lt (int_pos_mul_pos (int_pos_of_nat_succ 1) (int_lt_trans ha1 ha)))
    RatZ.lt ⟨lmax - lmin, lmax + lmin + 2 * a2, d2⟩ ⟨lmax - lmin, lmax + lmin + 2 * a1, d1⟩ :=
  wishart_contrast_strict_decay lmax lmin a1 a2 hlmin hgap ha1 ha

/-- Arbitrary contrast erasure wall: for any target inverse contrast `K > 0`,
choosing `a >= K * (lmax - lmin)` forces `contrast(a) < 1 / (2 * K)`. -/
theorem wishart_contrast_vanishes (lmax lmin a K : Int)
    (hlmin : 0 ≤ lmin) (hgap : lmin < lmax) (_hK : 0 < K)
    (ha_big : K * (lmax - lmin) ≤ a) :
    2 * K * (lmax - lmin) < lmax + lmin + 2 * a := by
  have hs0 : 0 < lmax + lmin := int_pos_of_pos_add_nonneg (int_lt_of_le_of_lt hlmin hgap) hlmin
  have h2a : 2 * (K * (lmax - lmin)) ≤ 2 * a :=
    int_mul_le_mul_of_nonneg_left (int_le_of_lt (int_pos_of_nat_succ 1)) ha_big
  have h2a' : 2 * K * (lmax - lmin) ≤ 2 * a := by
    rw [int_mul_assoc 2 K (lmax - lmin)]
    exact h2a
  have h_add : 0 + 2 * K * (lmax - lmin) < (lmax + lmin) + 2 * a :=
    int_lt_of_lt_of_le (int_add_lt_add_right hs0 (2 * K * (lmax - lmin)))
      (int_add_le_add (int_le_refl (lmax + lmin)) h2a')
  rw [int_zero_add] at h_add
  exact h_add

/-! ## Part 3: Exact Rational Witnesses (`a = 3/20` Sweet Spot vs `a = 10^4` Wall) -/

/-- Exact singular pullback rescue at `a = 3/20`:
- 2x2 singular `g_0 = diag(100, 0)` (`det = 0`) -> `g_{3/20} = diag(2003/20, 3/20)`
  with `det = 6009 / 400 > 0` and `kappa = 2003 / 3`,
- 3x3 rank-2 singular `diag(100, 1, 0)` (`det = 0`) -> `det = 138207 / 8000 > 0`
  with identical `kappa = 2003 / 3`. -/
theorem witness_gi4_singular_rescue :
    -- Common denominator 20: diag(2000, 0) + 3*I = diag(2003, 3)
    det2Reg 2000 0 0 0 = 0 ∧
    RatZ.equiv (RatZ.mkPos (det2Reg 2000 0 0 3) (400 - 1)) (RatZ.mkPos 6009 399) ∧
    RatZ.lt (RatZ.ofInt 0) (RatZ.mkPos 6009 399) ∧
    RatZ.equiv (RatZ.mkPos (2000 + 3) (0 + 3 - 1)) (RatZ.mkPos 2003 2) ∧
    -- 3x3 rank-2 singular diag(2000, 20, 0) / 20 + (3/20) I
    2000 * 20 * 0 = 0 ∧
    RatZ.equiv (RatZ.mkPos ((2000 + 3) * (20 + 3) * (0 + 3)) (8000 - 1)) (RatZ.mkPos 138207 7999) :=
  ⟨rfl, rfl, int_pos_of_nat_succ 6008, rfl, rfl, rfl⟩

/-- Exact ill-conditioned pullback `J = diag(10, 1/100)` (`g_0 = diag(100, 1/10000)`):
at `a = 3/20`, condition number contracts from `kappa_0 = 10^6` to `kappa_a = 1001500 / 1501`
(strict contraction proved directly). -/
theorem witness_gi4_illcond_kappa :
    -- Common denominator 10000: lmax = 1000000, lmin = 1, a = 1500
    let lmax : Int := 1000000
    let a : Int := 1500
    RatZ.equiv (RatZ.mkPos lmax 0) (RatZ.ofInt 1000000) ∧
    RatZ.equiv (RatZ.mkPos (lmax + a) 1500) (RatZ.mkPos 1001500 1500) ∧
    RatZ.lt (RatZ.mkPos 1001500 1500) (RatZ.ofInt 1000000) := by
  refine ⟨rfl, rfl, ?_⟩
  exact wishart_kappa_beats_unreg 1000000 1 1500 (int_pos_of_nat_succ 999998) (int_pos_of_nat_succ 1499)

/-- Exact over-smoothing wall contrast decay for `g_0 = diag(100, 1/10000)`:
- At `a = 3/20`: `contrast(3/20) = 999999 / 1003001`,
- At `a = 10^4`: `contrast(10^4) = 999999 / 201000001`,
- Strict collapse `contrast(10^4) < contrast(3/20)` (over 200x contrast loss:
  `200 * contrast(10^4) < contrast(3/20)`). -/
theorem witness_gi4_oversmoothing_wall :
    -- Common denominator 10000: lmax = 1000000, lmin = 1, a1 = 1500, a2 = 100000000
    let lmax : Int := 1000000
    let lmin : Int := 1
    let a1 : Int := 1500
    let a2 : Int := 100000000
    let num := lmax - lmin
    let den1 := lmax + lmin + 2 * a1
    let den2 := lmax + lmin + 2 * a2
    num = 999999 ∧ den1 = 1003001 ∧ den2 = 201000001 ∧
    RatZ.equiv (RatZ.mkPos num 1003000) (RatZ.mkPos 999999 1003000) ∧
    RatZ.equiv (RatZ.mkPos num 201000000) (RatZ.mkPos 999999 201000000) ∧
    RatZ.lt (RatZ.mkPos 999999 201000000) (RatZ.mkPos 999999 1003000) ∧
    200 * den1 < den2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, Int.NonNeg.mk 399800⟩
  exact wishart_contrast_strict_decay 1000000 1 1500 100000000
    (int_le_of_lt (int_pos_of_nat_succ 0))
    (int_pos_of_nat_succ 999998)
    (int_pos_of_nat_succ 1499)
    (int_pos_of_nat_succ 99998499)

end GeodesicInterp
