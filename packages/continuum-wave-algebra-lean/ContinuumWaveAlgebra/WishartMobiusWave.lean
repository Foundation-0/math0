/-
SPDX-License-Identifier: Apache-2.0

Theorem Suite 1: Wishart Möbius Pulsed-Wave Contraction & a_c = 1
Transcritical Bifurcation.

Proves (Pure-Init Lean 4.36.0, literal [] axioms, zero Mathlib, zero sorry):
  1. Exact rational Möbius pulse f_a(λ) = λ / (λ + a) on positive rationals
     λ > 0, a > 0: positivity preservation, strict upper bound f_a(λ) < 1,
     equivalence congruence, and strict monotonicity in λ.
  2. Strict Condition-Number Contraction Theorem: for all 0 < λ_min < λ_max
     and a > 0, the exact contracted condition ratio satisfies
       κ_1 = f_a(λ_max) / f_a(λ_min) = κ_0 * (λ_min + a) / (λ_max + a)
     and strictly contracts 1 < κ_1 < κ_0 on every single pulse (and strictly
     decreases at every step t -> t + 1 along the pulse train), together with
     the exact cleared-denominator integer equivalence
       λ_max * (λ_min + a) < λ_max * (λ_max + a)  <->  λ_min < λ_max.
  3. Exact Fixed-Point & Transcritical Bifurcation Theorem at a_c = 1:
     - Subcritical (0 < a < 1): unique positive fixed point λ* = 1 - a,
       exact signed-error contraction identity
         f_a(λ) - (1 - a) = (a / (λ + a)) * (λ - (1 - a)),
       and exact monotone basin bounds
         0 < λ < 1 - a  ->  λ < f_a(λ) < 1 - a,
         1 - a < λ      ->  1 - a < f_a(λ) < λ,
       preserved inductively for all pulses t : Nat.
     - Critical (a = 1): no positive fixed point (strict decay f_1(λ) < λ),
       exact closed-form t-pulse iterate f_1^(t)(λ) = λ / (1 + t λ) proved
       by induction on t : Nat, and universal algebraic bound f_1^(t)(λ) < 1/t.
     - Supercritical (a > 1): strict one-step decay 0 < f_a(λ) < λ / a and
       exact geometric extinction bound 0 < f_a^(t)(λ) < λ / a^t for all t >= 1.
  4. Exact concrete rational witnesses at a = 3/20 (λ* = 17/20), including
     1-step and 2-step κ collapse from κ_0 = 1000 for both (1000, 1)
     (1000 -> 23000/20003 -> 469000/460009) and (1, 1/1000)
     (1000 -> 3020/23 -> 9460/469), plus critical a = 1 and supercritical a = 2
     orbit witnesses.
-/

import ContinuumWaveAlgebra.ZeroAxiomArith

namespace ContinuumWaveAlgebra
namespace WishartMobiusWave

open RingExpr

private def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => 0

private def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | _ => 0

private def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | 6 => x6
  | 7 => x7
  | _ => 0

/-! ## Part 1: Positive Rationals and Exact Wishart Möbius Pulse `f_a(λ) = λ / (λ + a)` -/

/-- Strictly positive unquotiented rational `λ > 0`. -/
structure PosRat where
  val : RatZ
  num_pos : (0 : Int) < val.num

def PosRat.mkPos (n d : Int) (hn : (0 : Int) < n) (hd : (0 : Int) < d) : PosRat :=
  ⟨⟨n, d, hd⟩, hn⟩

/-- Denominator `λ + a` of the Wishart Möbius map. -/
def mobiusDen (a lam : RatZ) : RatZ := RatZ.add lam a

theorem mobiusDen_pos {a lam : RatZ} (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    (0 : Int) < (mobiusDen a lam).num :=
  iadd_pos (imul_pos hlam a.den_pos) (imul_pos ha lam.den_pos)

/-- Exact simplified single Möbius pulse `f_a(λ) = (λ_n * a_d) / (λ_n * a_d + a_n * λ_d)`. -/
def mobiusStep (a lam : RatZ) (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) : RatZ :=
  ⟨lam.num * a.den,
   lam.num * a.den + a.num * lam.den,
   iadd_pos (imul_pos hlam a.den_pos) (imul_pos ha lam.den_pos)⟩

theorem mobiusStep_pos {a lam : RatZ} (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    (0 : Int) < (mobiusStep a lam ha hlam).num :=
  imul_pos hlam a.den_pos

/-- `mobiusStep a lam` is equivalent in `RatZ` to `lam / (lam + a)`. -/
theorem mobiusStep_eqv_div (a lam : RatZ) (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    RatZ.eqv (mobiusStep a lam ha hlam)
      (RatZ.divPos lam (mobiusDen a lam) (mobiusDen_pos ha hlam)) := by
  change (lam.num * a.den) * (lam.den * (lam.num * a.den + a.num * lam.den)) =
    (lam.num * (lam.den * a.den)) * (lam.num * a.den + a.num * lam.den)
  exact ring_eq (env4 lam.num lam.den a.num a.den)
    (.mul (.mul (.var 0) (.var 3))
      (.mul (.var 1) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
    (.mul (.mul (.var 0) (.mul (.var 1) (.var 3)))
      (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
    rfl

/-- `mobiusStep` preserves `RatZ.eqv` in both `a` and `λ`. -/
theorem mobiusStep_eqv_congr {a a' lam lam' : RatZ}
    (ha : (0 : Int) < a.num) (ha' : (0 : Int) < a'.num)
    (hlam : (0 : Int) < lam.num) (hlam' : (0 : Int) < lam'.num)
    (hea : RatZ.eqv a a') (hel : RatZ.eqv lam lam') :
    RatZ.eqv (mobiusStep a lam ha hlam) (mobiusStep a' lam' ha' hlam') := by
  change (lam.num * a.den) * (lam'.num * a'.den + a'.num * lam'.den) =
    (lam'.num * a'.den) * (lam.num * a.den + a.num * lam.den)
  have h1 :
      (lam.num * a.den) * (lam'.num * a'.den + a'.num * lam'.den) =
      (lam.num * a.den) * (lam'.num * a'.den) + (lam.num * lam'.den) * (a'.num * a.den) :=
    ring_eq (env8 lam.num lam.den a.num a.den lam'.num lam'.den a'.num a'.den)
      (.mul (.mul (.var 0) (.var 3))
        (.add (.mul (.var 4) (.var 7)) (.mul (.var 6) (.var 5))))
      (.add (.mul (.mul (.var 0) (.var 3)) (.mul (.var 4) (.var 7)))
        (.mul (.mul (.var 0) (.var 5)) (.mul (.var 6) (.var 3))))
      rfl
  have h2 :
      (lam'.num * a'.den) * (lam.num * a.den + a.num * lam.den) =
      (lam.num * a.den) * (lam'.num * a'.den) + (lam'.num * lam.den) * (a.num * a'.den) :=
    ring_eq (env8 lam.num lam.den a.num a.den lam'.num lam'.den a'.num a'.den)
      (.mul (.mul (.var 4) (.var 7))
        (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
      (.add (.mul (.mul (.var 0) (.var 3)) (.mul (.var 4) (.var 7)))
        (.mul (.mul (.var 4) (.var 1)) (.mul (.var 2) (.var 7))))
      rfl
  rw [h1, h2, hel, hea]

/-- Every Möbius pulse strictly bounds the eigenvalue below `1`: `f_a(λ) < 1`. -/
theorem mobiusStep_lt_one (a lam : RatZ) (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    RatZ.lt (mobiusStep a lam ha hlam) RatZ.one := by
  change (lam.num * a.den) * 1 < 1 * (lam.num * a.den + a.num * lam.den)
  rw [imul_one, ione_mul]
  have hpos : (0 : Int) < a.num * lam.den := imul_pos ha lam.den_pos
  have h := iadd_lt_add_left hpos (lam.num * a.den)
  rw [iadd_zero] at h
  exact h

/-- `f_a` is strictly monotone increasing on `(0, ∞)`. -/
theorem mobiusStep_strict_mono {a l1 l2 : RatZ}
    (ha : (0 : Int) < a.num) (h1 : (0 : Int) < l1.num) (h2 : (0 : Int) < l2.num)
    (hlt : RatZ.lt l1 l2) :
    RatZ.lt (mobiusStep a l1 ha h1) (mobiusStep a l2 ha h2) := by
  change (l1.num * a.den) * (l2.num * a.den + a.num * l2.den) <
    (l2.num * a.den) * (l1.num * a.den + a.num * l1.den)
  have hdiff :
      (l2.num * a.den) * (l1.num * a.den + a.num * l1.den) -
      (l1.num * a.den) * (l2.num * a.den + a.num * l2.den) =
      (a.num * a.den) * (l2.num * l1.den - l1.num * l2.den) :=
    ring_eq (env6 l1.num l1.den l2.num l2.den a.num a.den)
      (.sub
        (.mul (.mul (.var 2) (.var 5)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 1))))
        (.mul (.mul (.var 0) (.var 5)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))
      (.mul (.mul (.var 4) (.var 5)) (.sub (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))))
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact imul_pos (imul_pos ha a.den_pos) (isub_pos_of_lt hlt)

/-- Positive-rational step packaging `mobiusStep` and its positivity proof. -/
def mobiusPosStep (a : PosRat) (lam : PosRat) : PosRat :=
  ⟨mobiusStep a.val lam.val a.num_pos lam.num_pos, mobiusStep_pos a.num_pos lam.num_pos⟩

/-- Iterated `t`-pulse Wishart Möbius wave `f_a^(t)(λ)` on positive rationals. -/
def mobiusIterPos (a : PosRat) : Nat → PosRat → PosRat
  | 0, lam => lam
  | t + 1, lam => mobiusPosStep a (mobiusIterPos a t lam)

def mobiusIter (a : PosRat) (t : Nat) (lam : PosRat) : RatZ :=
  (mobiusIterPos a t lam).val

theorem mobiusIter_pos (a : PosRat) (t : Nat) (lam : PosRat) :
    (0 : Int) < (mobiusIter a t lam).num :=
  (mobiusIterPos a t lam).num_pos

theorem mobiusIter_strict_mono (a : PosRat) :
    ∀ (t : Nat) {l1 l2 : PosRat}, RatZ.lt l1.val l2.val →
      RatZ.lt (mobiusIter a t l1) (mobiusIter a t l2)
  | 0, _, _, hlt => hlt
  | t + 1, _, _, hlt =>
    mobiusStep_strict_mono a.num_pos (mobiusIter_pos a t _) (mobiusIter_pos a t _)
      (mobiusIter_strict_mono a t hlt)

theorem mobiusIter_eqv_congr (a : PosRat) :
    ∀ (t : Nat) {l1 l2 : PosRat}, RatZ.eqv l1.val l2.val →
      RatZ.eqv (mobiusIter a t l1) (mobiusIter a t l2)
  | 0, _, _, heq => heq
  | t + 1, _, _, heq =>
    mobiusStep_eqv_congr a.num_pos a.num_pos (mobiusIter_pos a t _) (mobiusIter_pos a t _)
      (RatZ.eqv_refl a.val) (mobiusIter_eqv_congr a t heq)

/-! ## Part 2: Strict Condition-Number Contraction Theorem -/

/-- Exact condition-number ratio `κ = λ_max / λ_min`. -/
def condRatio (lmax lmin : PosRat) : RatZ :=
  RatZ.divPos lmax.val lmin.val lmin.num_pos

/-- Cleared-denominator integer equivalence for condition-number contraction:
    `λ_max * (λ_min + a) < λ_max * (λ_max + a)  <->  λ_min < λ_max`. -/
theorem int_kappa_contraction_iff {lmax lmin a : Int} (hmax : (0 : Int) < lmax) :
    lmax * (lmin + a) < lmax * (lmax + a) ↔ lmin < lmax := by
  constructor
  · intro h
    have hsub :
        lmax * (lmax + a) - lmax * (lmin + a) = (lmax - lmin) * lmax :=
      ring_eq (env4 lmax lmin a 0)
        (.sub (.mul (.var 0) (.add (.var 0) (.var 2)))
              (.mul (.var 0) (.add (.var 1) (.var 2))))
        (.mul (.sub (.var 0) (.var 1)) (.var 0))
        rfl
    have hpos : (0 : Int) < (lmax - lmin) * lmax := by
      rw [← hsub]
      exact isub_pos_of_lt h
    have hpos' : (0 : Int) * lmax < (lmax - lmin) * lmax := by
      rw [izero_mul]
      exact hpos
    exact ilt_of_sub_pos (ilt_of_mul_lt_mul_right hmax hpos')
  · intro hlt
    have hadd : lmin + a < lmax + a := iadd_lt_add_right hlt a
    exact imul_lt_mul_of_pos_left hmax hadd

/-- Exact 1-pulse condition-number formula:
    `κ_1 = f_a(λ_max) / f_a(λ_min) = (λ_max / λ_min) * ((λ_min + a) / (λ_max + a))`. -/
theorem kappa_step_exact_formula (a lmax lmin : PosRat) :
    RatZ.eqv
      (condRatio (mobiusPosStep a lmax) (mobiusPosStep a lmin))
      (RatZ.mul (condRatio lmax lmin)
        (RatZ.divPos (mobiusDen a.val lmin.val) (mobiusDen a.val lmax.val)
          (mobiusDen_pos a.num_pos lmax.num_pos))) := by
  change
    ((lmax.val.num * a.val.den) * (lmin.val.num * a.val.den + a.val.num * lmin.val.den)) *
      ((lmax.val.den * lmin.val.num) *
        ((lmin.val.den * a.val.den) * (lmax.val.num * a.val.den + a.val.num * lmax.val.den))) =
    ((lmax.val.num * lmin.val.den) *
      ((lmin.val.num * a.val.den + a.val.num * lmin.val.den) * (lmax.val.den * a.val.den))) *
      ((lmax.val.num * a.val.den + a.val.num * lmax.val.den) * (lmin.val.num * a.val.den))
  exact ring_eq (env6 lmax.val.num lmax.val.den lmin.val.num lmin.val.den a.val.num a.val.den)
    (.mul
      (.mul (.mul (.var 0) (.var 5)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))
      (.mul (.mul (.var 1) (.var 2))
        (.mul (.mul (.var 3) (.var 5)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 1))))))
    (.mul
      (.mul (.mul (.var 0) (.var 3))
        (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))) (.mul (.var 1) (.var 5))))
      (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 1))) (.mul (.var 2) (.var 5))))
    rfl

/-- Strict Condition-Number Contraction Theorem: for ALL `0 < λ_min < λ_max` and `a > 0`,
    `f_a(λ_max) / f_a(λ_min) < λ_max / λ_min`. -/
theorem kappa_strict_contraction {a lmax lmin : PosRat} (hlt : RatZ.lt lmin.val lmax.val) :
    RatZ.lt (condRatio (mobiusPosStep a lmax) (mobiusPosStep a lmin)) (condRatio lmax lmin) := by
  change
    ((lmax.val.num * a.val.den) * (lmin.val.num * a.val.den + a.val.num * lmin.val.den)) *
      (lmax.val.den * lmin.val.num) <
    (lmax.val.num * lmin.val.den) *
      ((lmax.val.num * a.val.den + a.val.num * lmax.val.den) * (lmin.val.num * a.val.den))
  have hdiff :
      (lmax.val.num * lmin.val.den) *
        ((lmax.val.num * a.val.den + a.val.num * lmax.val.den) * (lmin.val.num * a.val.den)) -
      ((lmax.val.num * a.val.den) * (lmin.val.num * a.val.den + a.val.num * lmin.val.den)) *
        (lmax.val.den * lmin.val.num) =
      ((lmax.val.num * lmin.val.num) * (a.val.den * a.val.den)) *
        (lmax.val.num * lmin.val.den - lmin.val.num * lmax.val.den) :=
    ring_eq (env6 lmax.val.num lmax.val.den lmin.val.num lmin.val.den a.val.num a.val.den)
      (.sub
        (.mul (.mul (.var 0) (.var 3))
          (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 1))) (.mul (.var 2) (.var 5))))
        (.mul
          (.mul (.mul (.var 0) (.var 5)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))
          (.mul (.var 1) (.var 2))))
      (.mul
        (.mul (.mul (.var 0) (.var 2)) (.mul (.var 5) (.var 5)))
        (.sub (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact imul_pos
    (imul_pos (imul_pos lmax.num_pos lmin.num_pos) (imul_pos a.val.den_pos a.val.den_pos))
    (isub_pos_of_lt hlt)

/-- Strict lower bound `1 < κ_1`: contraction never collapses distinct eigenvalues in 1 pulse. -/
theorem kappa_step_gt_one {a lmax lmin : PosRat} (hlt : RatZ.lt lmin.val lmax.val) :
    RatZ.lt RatZ.one (condRatio (mobiusPosStep a lmax) (mobiusPosStep a lmin)) := by
  have hm := mobiusStep_strict_mono a.num_pos lmin.num_pos lmax.num_pos hlt
  change 1 * ((mobiusStep a.val lmax.val a.num_pos lmax.num_pos).den *
      (mobiusStep a.val lmin.val a.num_pos lmin.num_pos).num) <
    ((mobiusStep a.val lmax.val a.num_pos lmax.num_pos).num *
      (mobiusStep a.val lmin.val a.num_pos lmin.num_pos).den) * 1
  rw [ione_mul, imul_one, imul_comm]
  exact hm

/-- Every pulse `t -> t + 1` strictly decreases the condition number `κ_{t+1} < κ_t`. -/
theorem kappa_iter_strict_decreasing (a : PosRat) (t : Nat) {lmax lmin : PosRat}
    (hlt : RatZ.lt lmin.val lmax.val) :
    RatZ.lt
      (condRatio (mobiusIterPos a (t + 1) lmax) (mobiusIterPos a (t + 1) lmin))
      (condRatio (mobiusIterPos a t lmax) (mobiusIterPos a t lmin)) :=
  kappa_strict_contraction (mobiusIter_strict_mono a t hlt)

/-- After any positive number `t + 1` of pulses, `κ_{t+1} < κ_0`. -/
theorem kappa_iter_lt_initial (a : PosRat) :
    ∀ (t : Nat) {lmax lmin : PosRat}, RatZ.lt lmin.val lmax.val →
      RatZ.lt
        (condRatio (mobiusIterPos a (t + 1) lmax) (mobiusIterPos a (t + 1) lmin))
        (condRatio lmax lmin)
  | 0, _, _, hlt => kappa_strict_contraction hlt
  | t + 1, _, _, hlt =>
    RatZ.lt_trans (kappa_iter_strict_decreasing a (t + 1) hlt) (kappa_iter_lt_initial a t hlt)

/-! ## Part 3: Transcritical Bifurcation at `a_c = 1` -/

/-! ### Regime I: Subcritical `0 < a < 1` (Interior Fixed Point `λ* = 1 - a` & Monotone Basin) -/

/-- Exact subcritical fixed point `λ* = 1 - a`. -/
def fixedPt (a : RatZ) : RatZ := RatZ.sub RatZ.one a

theorem fixedPt_pos {a : RatZ} (ha1 : RatZ.lt a RatZ.one) : (0 : Int) < (fixedPt a).num := by
  change (0 : Int) < 1 * a.den - a.num * 1
  exact isub_pos_of_lt ha1

def fixedPtPos (a : RatZ) (ha1 : RatZ.lt a RatZ.one) : PosRat :=
  ⟨fixedPt a, fixedPt_pos ha1⟩

/-- `λ* = 1 - a` is an exact fixed point of `f_a` for every `0 < a < 1`. -/
theorem subcritical_fixedPt {a : RatZ} (ha : (0 : Int) < a.num) (ha1 : RatZ.lt a RatZ.one) :
    RatZ.eqv (mobiusStep a (fixedPt a) ha (fixedPt_pos ha1)) (fixedPt a) := by
  change ((1 * a.den - a.num * 1) * a.den) * (1 * a.den) =
    (1 * a.den - a.num * 1) * ((1 * a.den - a.num * 1) * a.den + a.num * (1 * a.den))
  exact ring_eq (env4 a.num a.den 0 0)
    (.mul (.mul (.sub (.mul (.const 1) (.var 1)) (.mul (.var 0) (.const 1))) (.var 1))
          (.mul (.const 1) (.var 1)))
    (.mul (.sub (.mul (.const 1) (.var 1)) (.mul (.var 0) (.const 1)))
      (.add (.mul (.sub (.mul (.const 1) (.var 1)) (.mul (.var 0) (.const 1))) (.var 1))
            (.mul (.var 0) (.mul (.const 1) (.var 1)))))
    rfl

/-- Uniqueness of the positive fixed point: `f_a(λ) = λ  <->  λ = 1 - a` for all `λ > 0, a > 0`. -/
theorem subcritical_fixedPt_unique {a lam : RatZ}
    (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    RatZ.eqv (mobiusStep a lam ha hlam) lam ↔ RatZ.eqv lam (fixedPt a) := by
  constructor
  · intro heq
    change (lam.num * a.den) * lam.den = lam.num * (lam.num * a.den + a.num * lam.den) at heq
    have hfactor :
        lam.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) =
        (lam.num * a.den) * lam.den - lam.num * (lam.num * a.den + a.num * lam.den) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.mul (.var 0)
          (.sub (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))
                (.mul (.var 0) (.mul (.const 1) (.var 3)))))
        (.sub (.mul (.mul (.var 0) (.var 3)) (.var 1))
              (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
        rfl
    have hzero : lam.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) = 0 := by
      rw [hfactor]
      exact isub_eq_zero_of_eq heq
    have hzero2 :
        lam.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) = lam.num * 0 := by
      rw [imul_zero]
      exact hzero
    have hsub0 := imul_left_cancel_of_ne_zero (ine_of_gt hlam) hzero2
    exact (ieq_of_sub_eq_zero hsub0).symm
  · intro hlamEq
    change lam.num * (1 * a.den) = (1 * a.den - a.num * 1) * lam.den at hlamEq
    change (lam.num * a.den) * lam.den = lam.num * (lam.num * a.den + a.num * lam.den)
    have hdiff :
        (lam.num * a.den) * lam.den - lam.num * (lam.num * a.den + a.num * lam.den) =
        lam.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.sub (.mul (.mul (.var 0) (.var 3)) (.var 1))
              (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
        (.mul (.var 0)
          (.sub (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))
                (.mul (.var 0) (.mul (.const 1) (.var 3)))))
        rfl
    have hzero : (lam.num * a.den) * lam.den - lam.num * (lam.num * a.den + a.num * lam.den) = 0 := by
      rw [hdiff, ← hlamEq, isub_self, imul_zero]
    exact ieq_of_sub_eq_zero hzero

/-- Exact signed-error contraction identity:
    `f_a(λ) - (1 - a) = (a / (λ + a)) * (λ - (1 - a))`. -/
theorem subcritical_error_identity (a lam : RatZ)
    (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num) :
    RatZ.eqv
      (RatZ.sub (mobiusStep a lam ha hlam) (fixedPt a))
      (RatZ.mul (RatZ.divPos a (mobiusDen a lam) (mobiusDen_pos ha hlam))
        (RatZ.sub lam (fixedPt a))) := by
  change
    ((lam.num * a.den) * (1 * a.den) - (1 * a.den - a.num * 1) * (lam.num * a.den + a.num * lam.den)) *
      ((a.den * (lam.num * a.den + a.num * lam.den)) * (lam.den * (1 * a.den))) =
    ((a.num * (lam.den * a.den)) * (lam.num * (1 * a.den) - (1 * a.den - a.num * 1) * lam.den)) *
      ((lam.num * a.den + a.num * lam.den) * (1 * a.den))
  exact ring_eq (env4 lam.num lam.den a.num a.den)
    (.mul
      (.sub (.mul (.mul (.var 0) (.var 3)) (.mul (.const 1) (.var 3)))
            (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1)))
                  (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
      (.mul (.mul (.var 3) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
            (.mul (.var 1) (.mul (.const 1) (.var 3)))))
    (.mul
      (.mul (.mul (.var 2) (.mul (.var 1) (.var 3)))
            (.sub (.mul (.var 0) (.mul (.const 1) (.var 3)))
                  (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))
            (.mul (.const 1) (.var 3))))
    rfl

/-- Exact monotone basin below `1 - a`:
    if `0 < a < 1` and `0 < λ < 1 - a`, then `λ < f_a(λ) < 1 - a`. -/
theorem subcritical_basin_below {a lam : RatZ}
    (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num)
    (hbelow : RatZ.lt lam (fixedPt a)) :
    RatZ.lt lam (mobiusStep a lam ha hlam) ∧ RatZ.lt (mobiusStep a lam ha hlam) (fixedPt a) := by
  have hgap : (0 : Int) < (1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den) :=
    isub_pos_of_lt hbelow
  constructor
  · change lam.num * (lam.num * a.den + a.num * lam.den) < (lam.num * a.den) * lam.den
    have hdiff :
        (lam.num * a.den) * lam.den - lam.num * (lam.num * a.den + a.num * lam.den) =
        lam.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.sub (.mul (.mul (.var 0) (.var 3)) (.var 1))
              (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
        (.mul (.var 0)
          (.sub (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))
                (.mul (.var 0) (.mul (.const 1) (.var 3)))))
        rfl
    apply ilt_of_sub_pos
    rw [hdiff]
    exact imul_pos hlam hgap
  · change (lam.num * a.den) * (1 * a.den) <
      (1 * a.den - a.num * 1) * (lam.num * a.den + a.num * lam.den)
    have hdiff :
        (1 * a.den - a.num * 1) * (lam.num * a.den + a.num * lam.den) -
        (lam.num * a.den) * (1 * a.den) =
        a.num * ((1 * a.den - a.num * 1) * lam.den - lam.num * (1 * a.den)) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.sub (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1)))
                    (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
              (.mul (.mul (.var 0) (.var 3)) (.mul (.const 1) (.var 3))))
        (.mul (.var 2)
          (.sub (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))
                (.mul (.var 0) (.mul (.const 1) (.var 3)))))
        rfl
    apply ilt_of_sub_pos
    rw [hdiff]
    exact imul_pos ha hgap

/-- Exact monotone basin above `1 - a`:
    if `0 < a < 1` and `1 - a < λ`, then `1 - a < f_a(λ) < λ`. -/
theorem subcritical_basin_above {a lam : RatZ}
    (ha : (0 : Int) < a.num) (hlam : (0 : Int) < lam.num)
    (habove : RatZ.lt (fixedPt a) lam) :
    RatZ.lt (fixedPt a) (mobiusStep a lam ha hlam) ∧ RatZ.lt (mobiusStep a lam ha hlam) lam := by
  have hgap : (0 : Int) < lam.num * (1 * a.den) - (1 * a.den - a.num * 1) * lam.den :=
    isub_pos_of_lt habove
  constructor
  · change (1 * a.den - a.num * 1) * (lam.num * a.den + a.num * lam.den) <
      (lam.num * a.den) * (1 * a.den)
    have hdiff :
        (lam.num * a.den) * (1 * a.den) -
        (1 * a.den - a.num * 1) * (lam.num * a.den + a.num * lam.den) =
        a.num * (lam.num * (1 * a.den) - (1 * a.den - a.num * 1) * lam.den) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.sub (.mul (.mul (.var 0) (.var 3)) (.mul (.const 1) (.var 3)))
              (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1)))
                    (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))))
        (.mul (.var 2)
          (.sub (.mul (.var 0) (.mul (.const 1) (.var 3)))
                (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))))
        rfl
    apply ilt_of_sub_pos
    rw [hdiff]
    exact imul_pos ha hgap
  · change (lam.num * a.den) * lam.den < lam.num * (lam.num * a.den + a.num * lam.den)
    have hdiff :
        lam.num * (lam.num * a.den + a.num * lam.den) - (lam.num * a.den) * lam.den =
        lam.num * (lam.num * (1 * a.den) - (1 * a.den - a.num * 1) * lam.den) :=
      ring_eq (env4 lam.num lam.den a.num a.den)
        (.sub (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
              (.mul (.mul (.var 0) (.var 3)) (.var 1)))
        (.mul (.var 0)
          (.sub (.mul (.var 0) (.mul (.const 1) (.var 3)))
                (.mul (.sub (.mul (.const 1) (.var 3)) (.mul (.var 2) (.const 1))) (.var 1))))
        rfl
    apply ilt_of_sub_pos
    rw [hdiff]
    exact imul_pos hlam hgap

/-- Inductive invariance of the subcritical lower basin: all iterates remain `< 1 - a`. -/
theorem subcritical_iter_stays_below (a : PosRat) :
    ∀ (t : Nat) {lam : PosRat}, RatZ.lt lam.val (fixedPt a.val) →
      RatZ.lt (mobiusIter a t lam) (fixedPt a.val)
  | 0, _, h => h
  | t + 1, _, h =>
    (subcritical_basin_below a.num_pos (mobiusIter_pos a t _)
      (subcritical_iter_stays_below a t h)).2

/-- Inductive invariance of the subcritical upper basin: all iterates remain `> 1 - a`. -/
theorem subcritical_iter_stays_above (a : PosRat) :
    ∀ (t : Nat) {lam : PosRat}, RatZ.lt (fixedPt a.val) lam.val →
      RatZ.lt (fixedPt a.val) (mobiusIter a t lam)
  | 0, _, h => h
  | t + 1, _, h =>
    (subcritical_basin_above a.num_pos (mobiusIter_pos a t _)
      (subcritical_iter_stays_above a t h)).1

/-! ### Regime II: Critical Threshold `a = a_c = 1` (Exact Closed-Form `f_1^(t)(λ) = λ / (1 + t λ)`) -/

def onePos : PosRat := PosRat.mkPos 1 1 (by decide) (by decide)

/-- At `a = 1`, every positive eigenvalue strictly decays: `f_1(λ) < λ`. -/
theorem critical_strict_decay (lam : PosRat) :
    RatZ.lt (mobiusStep RatZ.one lam.val onePos.num_pos lam.num_pos) lam.val := by
  change (lam.val.num * 1) * lam.val.den < lam.val.num * (lam.val.num * 1 + 1 * lam.val.den)
  have hdiff :
      lam.val.num * (lam.val.num * 1 + 1 * lam.val.den) - (lam.val.num * 1) * lam.val.den =
      lam.val.num * lam.val.num :=
    ring_eq (env4 lam.val.num lam.val.den 0 0)
      (.sub (.mul (.var 0) (.add (.mul (.var 0) (.const 1)) (.mul (.const 1) (.var 1))))
            (.mul (.mul (.var 0) (.const 1)) (.var 1)))
      (.mul (.var 0) (.var 0))
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact imul_pos lam.num_pos lam.num_pos

/-- At `a = 1`, no positive fixed point exists. -/
theorem critical_no_pos_fixedPt (lam : PosRat) :
    ¬ RatZ.eqv (mobiusStep RatZ.one lam.val onePos.num_pos lam.num_pos) lam.val :=
  RatZ.not_eqv_of_lt (critical_strict_decay lam)

/-- Exact closed-form critical iterate `λ / (1 + t λ) = λ_n / (λ_d + t λ_n)`. -/
def criticalClosedForm (t : Nat) (lam : PosRat) : RatZ :=
  ⟨lam.val.num,
   lam.val.den + Int.ofNat t * lam.val.num,
   iadd_lt_add_of_lt_of_le lam.val.den_pos
     (imul_nonneg (iofNat_nonneg t) (ile_of_lt lam.num_pos)) |>
     fun h => by rw [iadd_zero] at h; exact h⟩

theorem criticalClosedForm_pos (t : Nat) (lam : PosRat) :
    (0 : Int) < (criticalClosedForm t lam).num :=
  lam.num_pos

/-- `criticalClosedForm t lam` equals `λ / (1 + t λ)` in `RatZ`. -/
theorem criticalClosedForm_eqv_div (t : Nat) (lam : PosRat)
    (hden : (0 : Int) < (RatZ.add RatZ.one (RatZ.mul (RatZ.ofInt (Int.ofNat t)) lam.val)).num) :
    RatZ.eqv (criticalClosedForm t lam)
      (RatZ.divPos lam.val (RatZ.add RatZ.one (RatZ.mul (RatZ.ofInt (Int.ofNat t)) lam.val)) hden) := by
  change lam.val.num * (lam.val.den * (1 * (1 * lam.val.den) + (Int.ofNat t * lam.val.num) * 1)) =
    (lam.val.num * (1 * (1 * lam.val.den))) * (lam.val.den + Int.ofNat t * lam.val.num)
  exact ring_eq (env4 lam.val.num lam.val.den (Int.ofNat t) 0)
    (.mul (.var 0)
      (.mul (.var 1)
        (.add (.mul (.const 1) (.mul (.const 1) (.var 1)))
              (.mul (.mul (.var 2) (.var 0)) (.const 1)))))
    (.mul (.mul (.var 0) (.mul (.const 1) (.mul (.const 1) (.var 1))))
          (.add (.var 1) (.mul (.var 2) (.var 0))))
    rfl

/-- Exact Closed-Form Critical Iterate Theorem (by induction on `t : Nat`):
    for ALL `t : Nat` and ALL `λ > 0`, `f_1^(t)(λ) = λ / (1 + t λ)`. -/
theorem critical_iter_closed_form :
    ∀ (t : Nat) (lam : PosRat), RatZ.eqv (mobiusIter onePos t lam) (criticalClosedForm t lam)
  | 0, lam => by
    change lam.val.num * (lam.val.den + (0 : Int) * lam.val.num) = lam.val.num * lam.val.den
    rw [izero_mul, iadd_zero]
  | t + 1, lam => by
    have ih : RatZ.eqv (mobiusIter onePos t lam) (criticalClosedForm t lam) :=
      critical_iter_closed_form t lam
    have hstep1 :
        RatZ.eqv
          (mobiusStep onePos.val (mobiusIter onePos t lam) onePos.num_pos (mobiusIter_pos onePos t lam))
          (mobiusStep onePos.val (criticalClosedForm t lam) onePos.num_pos (criticalClosedForm_pos t lam)) :=
      mobiusStep_eqv_congr onePos.num_pos onePos.num_pos
        (mobiusIter_pos onePos t lam) (criticalClosedForm_pos t lam)
        (RatZ.eqv_refl onePos.val) ih
    have hstep2 :
        RatZ.eqv
          (mobiusStep onePos.val (criticalClosedForm t lam) onePos.num_pos (criticalClosedForm_pos t lam))
          (criticalClosedForm (t + 1) lam) := by
      change (lam.val.num * 1) * (lam.val.den + Int.ofNat (t + 1) * lam.val.num) =
        lam.val.num * (lam.val.num * 1 + 1 * (lam.val.den + Int.ofNat t * lam.val.num))
      have hsucc : Int.ofNat (t + 1) = Int.ofNat t + 1 := rfl
      rw [hsucc]
      exact ring_eq (env4 lam.val.num lam.val.den (Int.ofNat t) 0)
        (.mul (.mul (.var 0) (.const 1))
              (.add (.var 1) (.mul (.add (.var 2) (.const 1)) (.var 0))))
        (.mul (.var 0)
              (.add (.mul (.var 0) (.const 1))
                    (.mul (.const 1) (.add (.var 1) (.mul (.var 2) (.var 0))))))
        rfl
    exact RatZ.eqv_trans hstep1 hstep2

/-- Universal algebraic `O(1/t)` decay bound at `a = 1`: for every `t : Nat` and `λ > 0`,
    `f_1^(t+1)(λ) < 1 / (t + 1)`. -/
theorem critical_iter_algebraic_bound (t : Nat) (lam : PosRat) :
    RatZ.lt (mobiusIter onePos (t + 1) lam)
      (RatZ.divPos RatZ.one (RatZ.ofInt (Int.ofNat (t + 1)))
        (iofNat_pos_of_pos (Nat.succ_pos t))) := by
  have hcf := critical_iter_closed_form (t + 1) lam
  apply RatZ.lt_of_eqv_left (RatZ.eqv_symm hcf)
  change lam.val.num * (1 * Int.ofNat (t + 1)) < (1 * 1) * (lam.val.den + Int.ofNat (t + 1) * lam.val.num)
  have hdiff :
      (1 * 1) * (lam.val.den + Int.ofNat (t + 1) * lam.val.num) -
      lam.val.num * (1 * Int.ofNat (t + 1)) = lam.val.den :=
    ring_eq (env4 lam.val.num lam.val.den (Int.ofNat (t + 1)) 0)
      (.sub (.mul (.mul (.const 1) (.const 1)) (.add (.var 1) (.mul (.var 2) (.var 0))))
            (.mul (.var 0) (.mul (.const 1) (.var 2))))
      (.var 1)
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact lam.val.den_pos

/-! ### Regime III: Supercritical `a > 1` (Strict Decay `f_a(λ) < λ / a` & Geometric Extinction) -/

/-- Exact 1-step supercritical contraction: for ALL `λ > 0, a > 0`,
    `0 < f_a(λ) < λ / a` (strict exponential contraction factor `< 1/a` whenever `a > 1`). -/
theorem supercritical_strict_decay (a lam : PosRat) :
    RatZ.lt (mobiusStep a.val lam.val a.num_pos lam.num_pos)
      (RatZ.divPos lam.val a.val a.num_pos) := by
  change (lam.val.num * a.val.den) * (lam.val.den * a.val.num) <
    (lam.val.num * a.val.den) * (lam.val.num * a.val.den + a.val.num * lam.val.den)
  have hdiff :
      (lam.val.num * a.val.den) * (lam.val.num * a.val.den + a.val.num * lam.val.den) -
      (lam.val.num * a.val.den) * (lam.val.den * a.val.num) =
      (lam.val.num * a.val.den) * (lam.val.num * a.val.den) :=
    ring_eq (env4 lam.val.num lam.val.den a.val.num a.val.den)
      (.sub (.mul (.mul (.var 0) (.var 3))
                  (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
            (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (.mul (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 3)))
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact imul_pos (imul_pos lam.num_pos a.val.den_pos) (imul_pos lam.num_pos a.val.den_pos)

/-- For `a > 1`, `λ / a < λ`, hence `f_a(λ) < λ / a < λ` and no positive fixed point exists. -/
theorem supercritical_div_lt_self {a lam : PosRat} (ha_gt1 : RatZ.lt RatZ.one a.val) :
    RatZ.lt (RatZ.divPos lam.val a.val a.num_pos) lam.val := by
  change (lam.val.num * a.val.den) * lam.val.den < lam.val.num * (lam.val.den * a.val.num)
  have hdiff :
      lam.val.num * (lam.val.den * a.val.num) - (lam.val.num * a.val.den) * lam.val.den =
      (lam.val.num * lam.val.den) * (a.val.num * 1 - 1 * a.val.den) :=
    ring_eq (env4 lam.val.num lam.val.den a.val.num a.val.den)
      (.sub (.mul (.var 0) (.mul (.var 1) (.var 2)))
            (.mul (.mul (.var 0) (.var 3)) (.var 1)))
      (.mul (.mul (.var 0) (.var 1))
            (.sub (.mul (.var 2) (.const 1)) (.mul (.const 1) (.var 3))))
      rfl
  apply ilt_of_sub_pos
  rw [hdiff]
  exact imul_pos (imul_pos lam.num_pos lam.val.den_pos) (isub_pos_of_lt ha_gt1)

theorem supercritical_no_pos_fixedPt {a lam : PosRat} (ha_gt1 : RatZ.lt RatZ.one a.val) :
    ¬ RatZ.eqv (mobiusStep a.val lam.val a.num_pos lam.num_pos) lam.val :=
  RatZ.not_eqv_of_lt (RatZ.lt_trans (supercritical_strict_decay a lam)
    (supercritical_div_lt_self ha_gt1))

/-- Exact Geometric Extinction Bound: for EVERY `t : Nat` and ALL `λ > 0, a > 0`,
    `0 < f_a^(t+1)(λ) < λ / a^(t+1)` (exponential decay to `0` whenever `a > 1`). -/
theorem supercritical_iter_geometric_decay (a : PosRat) :
    ∀ (t : Nat) (lam : PosRat),
      RatZ.lt (mobiusIter a (t + 1) lam)
        (RatZ.divPos lam.val (RatZ.pow a.val (t + 1)) (RatZ.pow_pos a.num_pos (t + 1)))
  | 0, lam => by
    have h1 := supercritical_strict_decay a lam
    have hpow : RatZ.eqv (RatZ.divPos lam.val a.val a.num_pos)
        (RatZ.divPos lam.val (RatZ.pow a.val 1) (RatZ.pow_pos a.num_pos 1)) := by
      apply RatZ.eqv_divPos a.num_pos (RatZ.pow_pos a.num_pos 1) (RatZ.eqv_refl lam.val)
      change a.val.num * (1 * a.val.den) = (1 * a.val.num) * a.val.den
      rw [ione_mul, ione_mul]
    exact RatZ.lt_of_eqv_right hpow h1
  | t + 1, lam => by
    have ih := supercritical_iter_geometric_decay a t lam
    have hstep := supercritical_strict_decay a (mobiusIterPos a (t + 1) lam)
    have hdiv_mono :
        RatZ.lt
          (RatZ.divPos (mobiusIter a (t + 1) lam) a.val a.num_pos)
          (RatZ.divPos lam.val (RatZ.pow a.val (t + 2)) (RatZ.pow_pos a.num_pos (t + 2))) := by
      let cur := mobiusIter a (t + 1) lam
      let ap := RatZ.pow a.val (t + 1)
      change (cur.num * a.val.den) * (lam.val.den * (ap.num * a.val.num)) <
        (lam.val.num * (ap.den * a.val.den)) * (cur.den * a.val.num)
      have hdiff :
          (lam.val.num * (ap.den * a.val.den)) * (cur.den * a.val.num) -
          (cur.num * a.val.den) * (lam.val.den * (ap.num * a.val.num)) =
          (a.val.num * a.val.den) *
            ((lam.val.num * ap.den) * cur.den - cur.num * (lam.val.den * ap.num)) :=
        ring_eq (env8 cur.num cur.den lam.val.num lam.val.den ap.num ap.den a.val.num a.val.den)
          (.sub
            (.mul (.mul (.var 2) (.mul (.var 5) (.var 7))) (.mul (.var 1) (.var 6)))
            (.mul (.mul (.var 0) (.var 7)) (.mul (.var 3) (.mul (.var 4) (.var 6)))))
          (.mul (.mul (.var 6) (.var 7))
            (.sub (.mul (.mul (.var 2) (.var 5)) (.var 1))
                  (.mul (.var 0) (.mul (.var 3) (.var 4)))))
          rfl
      apply ilt_of_sub_pos
      rw [hdiff]
      exact imul_pos (imul_pos a.num_pos a.val.den_pos) (isub_pos_of_lt ih)
    exact RatZ.lt_trans hstep hdiv_mono

/-- Unified Transcritical Bifurcation Summary at `a_c = 1`. -/
theorem transcritical_bifurcation_summary :
    (∀ (a : RatZ) (ha : (0 : Int) < a.num) (ha1 : RatZ.lt a RatZ.one),
      RatZ.eqv (mobiusStep a (fixedPt a) ha (fixedPt_pos ha1)) (fixedPt a)) ∧
    (∀ (t : Nat) (lam : PosRat),
      RatZ.eqv (mobiusIter onePos t lam) (criticalClosedForm t lam)) ∧
    (∀ (a lam : PosRat), RatZ.lt RatZ.one a.val →
      RatZ.lt (mobiusStep a.val lam.val a.num_pos lam.num_pos)
        (RatZ.divPos lam.val a.val a.num_pos) ∧
      RatZ.lt (RatZ.divPos lam.val a.val a.num_pos) lam.val) :=
  ⟨fun _ ha ha1 => subcritical_fixedPt ha ha1,
   fun t lam => critical_iter_closed_form t lam,
   fun a lam hgt => ⟨supercritical_strict_decay a lam, supercritical_div_lt_self hgt⟩⟩

/-! ## Part 4: Exact Concrete Rational Witnesses (`a = 3/20`, `κ_0 = 1000`, `a = 1`, `a = 2`) -/

def a3Over20 : PosRat := PosRat.mkPos 3 20 (by decide) (by decide)
def lam1000 : PosRat := PosRat.mkPos 1000 1 (by decide) (by decide)
def lam1 : PosRat := PosRat.mkPos 1 1 (by decide) (by decide)
def lam1Over1000 : PosRat := PosRat.mkPos 1 1000 (by decide) (by decide)

/-- Witness 1: For `a = 3/20`, the exact fixed point is `λ* = 17/20` and `f_{3/20}(17/20) = 17/20`. -/
theorem witness_a3_20_fixedPt :
    RatZ.eqv (fixedPt a3Over20.val) ⟨17, 20, by decide⟩ ∧
    RatZ.eqv (mobiusStep a3Over20.val ⟨17, 20, by decide⟩ a3Over20.num_pos (by decide))
      ⟨17, 20, by decide⟩ :=
  ⟨by decide, by decide⟩

/-- Witness 2 (High-scale spectrum `λ_max = 1000, λ_min = 1`, `κ_0 = 1000`, `a = 3/20`):
    - Step 1: `f(1000) = 20000/20003`, `f(1) = 20/23`, `κ_1 = 23000/20003 < 23/20 < 1000`.
    - Step 2: `f^2(1000) = 400000/460009`, `f^2(1) = 400/469`, `κ_2 = 469000/460009 < 51/50 < κ_1`. -/
theorem witness_a3_20_kappa1000_high :
    RatZ.eqv (condRatio lam1000 lam1) (RatZ.ofInt 1000) ∧
    RatZ.eqv (mobiusIter a3Over20 1 lam1000) ⟨20000, 20003, by decide⟩ ∧
    RatZ.eqv (mobiusIter a3Over20 1 lam1) ⟨20, 23, by decide⟩ ∧
    RatZ.eqv (condRatio (mobiusIterPos a3Over20 1 lam1000) (mobiusIterPos a3Over20 1 lam1))
      ⟨23000, 20003, by decide⟩ ∧
    RatZ.eqv (mobiusIter a3Over20 2 lam1000) ⟨400000, 460009, by decide⟩ ∧
    RatZ.eqv (mobiusIter a3Over20 2 lam1) ⟨400, 469, by decide⟩ ∧
    RatZ.eqv (condRatio (mobiusIterPos a3Over20 2 lam1000) (mobiusIterPos a3Over20 2 lam1))
      ⟨469000, 460009, by decide⟩ ∧
    RatZ.lt (condRatio (mobiusIterPos a3Over20 2 lam1000) (mobiusIterPos a3Over20 2 lam1))
      (condRatio (mobiusIterPos a3Over20 1 lam1000) (mobiusIterPos a3Over20 1 lam1)) ∧
    RatZ.lt (condRatio (mobiusIterPos a3Over20 1 lam1000) (mobiusIterPos a3Over20 1 lam1))
      (condRatio lam1000 lam1) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Witness 3 (Unit-top spectrum `λ_max = 1, λ_min = 1/1000`, `κ_0 = 1000`, `a = 3/20`):
    - Step 1: `f(1) = 20/23`, `f(1/1000) = 1/151`, `κ_1 = 3020/23`.
    - Step 2: `f^2(1) = 400/469`, `f^2(1/1000) = 20/473`, `κ_2 = 9460/469 < κ_1 < 1000`. -/
theorem witness_a3_20_kappa1000_unit :
    RatZ.eqv (condRatio lam1 lam1Over1000) (RatZ.ofInt 1000) ∧
    RatZ.eqv (mobiusIter a3Over20 1 lam1Over1000) ⟨1, 151, by decide⟩ ∧
    RatZ.eqv (condRatio (mobiusIterPos a3Over20 1 lam1) (mobiusIterPos a3Over20 1 lam1Over1000))
      ⟨3020, 23, by decide⟩ ∧
    RatZ.eqv (mobiusIter a3Over20 2 lam1Over1000) ⟨20, 473, by decide⟩ ∧
    RatZ.eqv (condRatio (mobiusIterPos a3Over20 2 lam1) (mobiusIterPos a3Over20 2 lam1Over1000))
      ⟨9460, 469, by decide⟩ ∧
    RatZ.lt (condRatio (mobiusIterPos a3Over20 2 lam1) (mobiusIterPos a3Over20 2 lam1Over1000))
      (condRatio (mobiusIterPos a3Over20 1 lam1) (mobiusIterPos a3Over20 1 lam1Over1000)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Witness 4 (Critical `a = 1`, `λ = 2`, `t = 5`): `f_1^(5)(2) = 2 / (1 + 5*2) = 2/11 < 1/5`. -/
theorem witness_critical_a1_t5 :
    RatZ.eqv (mobiusIter onePos 5 (PosRat.mkPos 2 1 (by decide) (by decide)))
      ⟨2, 11, by decide⟩ ∧
    RatZ.lt (mobiusIter onePos 5 (PosRat.mkPos 2 1 (by decide) (by decide)))
      ⟨1, 5, by decide⟩ :=
  ⟨by decide, by decide⟩

/-- Witness 5 (Supercritical `a = 2`, `λ = 4`):
    `f_2^(1)(4) = 2/3 < 2`, `f_2^(2)(4) = 1/4 < 1`, `f_2^(3)(4) = 1/9 < 1/2`. -/
theorem witness_supercritical_a2_t3 :
    let a2 := PosRat.mkPos 2 1 (by decide) (by decide)
    let l4 := PosRat.mkPos 4 1 (by decide) (by decide)
    RatZ.eqv (mobiusIter a2 1 l4) ⟨2, 3, by decide⟩ ∧
    RatZ.eqv (mobiusIter a2 2 l4) ⟨1, 4, by decide⟩ ∧
    RatZ.eqv (mobiusIter a2 3 l4) ⟨1, 9, by decide⟩ ∧
    RatZ.lt (mobiusIter a2 3 l4) ⟨1, 2, by decide⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

end WishartMobiusWave
end ContinuumWaveAlgebra
