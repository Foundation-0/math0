/-
SPDX-License-Identifier: Apache-2.0

Theorem 1: Exact Key-Bias Gauge Invariance in Pure Softmax and Hybrid
Exponential-Linear Attention, plus Destructive Naive-Centering Counterexample.

Proves (with literal [] axioms, zero Mathlib, zero sorry):
  1. Pure softmax key-bias cancellation: shifting keys k_i -> k_tilde_i + b_k
     scales every exponential weight by c = exp(q^T b_k) > 0, which cancels
     identically in normalized softmax attention over any finite key list.
  2. Associativity of the positive-mass convex barycenter merge monoid and
     exact decode-step decay cancellation.
  3. Exact algebraic branch-ratio corruption formula for hybrid exponential-linear
     attention when a branch mass shift gamma > 0 is applied instead of c > 0:
       o_true - o_shifted(gamma)
         = (c - gamma) * Z_lin * Z_exp * (o_exp - o_lin)
           / ((Z_lin + c * Z_exp) * (Z_lin + gamma * Z_exp)).
  4. Exact iff gauge theorem: for non-degenerate branches (Z_lin > 0, Z_exp > 0,
     c > 0, gamma > 0, o_exp != o_lin), o_shifted(gamma) = o_true iff gamma = c
     (i.e. log Z_exp is shifted by +q^T b_k).
  5. Concrete counterexample: naive centering (gamma = 1) with c = 5/2,
     e_tilde = [2/3, 4/5, 1/2], f = [1/2, 3/4, 1], v = [3, -1, 2],
     Z_lin = 7/3, o_lin = -2 produces exact error 5376/8023 != 0, whereas the
     gauge-corrected branch shift produces exact error 0.
  6. Concrete rotary-embedding (SO(2)) signed inner-product counterexample in a
     positive-kernel linear branch (-394/125 < 0) and exact anchor convexity.
-/

import GaugeSterbenzFrobenius.ZeroAxiomArith

namespace GaugeSterbenzFrobenius
namespace KeyBiasGauge

open RingExpr

private def env6 (a b c d e f : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => 0

private def env8 (a b c d e f g h : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => 0

private def env12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | 6 => x6
  | 7 => x7
  | 8 => x8
  | 9 => x9
  | 10 => x10
  | 11 => x11
  | _ => 0

/-! ## Part 1: Pure Softmax Key-Bias Cancellation Over Arbitrary Finite Lists -/

/-- Sum of positive unnormalized weights in a `(weight, value)` attention list. -/
def weightedMass : List (RatZ × RatZ) → RatZ
  | [] => RatZ.zero
  | (w, _) :: rest => RatZ.add w (weightedMass rest)

/-- Sum of `weight * value` products in a `(weight, value)` attention list. -/
def weightedNum : List (RatZ × RatZ) → RatZ
  | [] => RatZ.zero
  | (w, v) :: rest => RatZ.add (RatZ.mul w v) (weightedNum rest)

/-- Scaling every weight by `c = exp(q^T b_k)` induced by `k_i -> k_tilde_i + b_k`. -/
def scaleWeights (c : RatZ) : List (RatZ × RatZ) → List (RatZ × RatZ)
  | [] => []
  | (w, v) :: rest => (RatZ.mul c w, v) :: scaleWeights c rest

theorem ratZ_add_eqv {a b c d : RatZ} (h1 : RatZ.eqv a b) (h2 : RatZ.eqv c d) :
    RatZ.eqv (RatZ.add a c) (RatZ.add b d) := by
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) =
    (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have eL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (add (mul (var 0) (var 5)) (mul (var 4) (var 1))) (mul (var 3) (var 7)))
      (add (mul (mul (var 0) (var 3)) (mul (var 5) (var 7)))
           (mul (mul (var 4) (var 7)) (mul (var 1) (var 3))))
      rfl
  have eR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (add (mul (var 2) (var 7)) (mul (var 6) (var 3))) (mul (var 1) (var 5)))
      (add (mul (mul (var 2) (var 1)) (mul (var 5) (var 7)))
           (mul (mul (var 6) (var 5)) (mul (var 1) (var 3))))
      rfl
  rw [eL, eR, h1, h2]

theorem ratZ_mul_eqv {a b c d : RatZ} (h1 : RatZ.eqv a b) (h2 : RatZ.eqv c d) :
    RatZ.eqv (RatZ.mul a c) (RatZ.mul b d) := by
  change (a.num * c.num) * (b.den * d.den) = (b.num * d.num) * (a.den * c.den)
  have eL : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (mul (var 0) (var 4)) (mul (var 3) (var 7)))
      (mul (mul (var 0) (var 3)) (mul (var 4) (var 7)))
      rfl
  have eR : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (mul (var 2) (var 6)) (mul (var 1) (var 5)))
      (mul (mul (var 2) (var 1)) (mul (var 6) (var 5)))
      rfl
  rw [eL, eR, h1, h2]

theorem ratZ_mul_add_eqv (c a b : RatZ) :
    RatZ.eqv (RatZ.add (RatZ.mul c a) (RatZ.mul c b)) (RatZ.mul c (RatZ.add a b)) := by
  change ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
      (c.den * (a.den * b.den)) =
    (c.num * (a.num * b.den + b.num * a.den)) * ((c.den * a.den) * (c.den * b.den))
  exact ring_eq (env6 c.num c.den a.num a.den b.num b.den)
    (mul (add (mul (mul (var 0) (var 2)) (mul (var 1) (var 5)))
              (mul (mul (var 0) (var 4)) (mul (var 1) (var 3))))
         (mul (var 1) (mul (var 3) (var 5))))
    (mul (mul (var 0) (add (mul (var 2) (var 5)) (mul (var 4) (var 3))))
         (mul (mul (var 1) (var 3)) (mul (var 1) (var 5))))
    rfl

theorem ratZ_mul_assoc_eqv (a b c : RatZ) :
    RatZ.eqv (RatZ.mul (RatZ.mul a b) c) (RatZ.mul a (RatZ.mul b c)) := by
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
    (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  exact ring_eq (env6 a.num a.den b.num b.den c.num c.den)
    (mul (mul (mul (var 0) (var 2)) (var 4)) (mul (var 1) (mul (var 3) (var 5))))
    (mul (mul (var 0) (mul (var 2) (var 4))) (mul (mul (var 1) (var 3)) (var 5)))
    rfl

theorem weightedMass_scaleWeights (c : RatZ) :
    ∀ xs : List (RatZ × RatZ),
      RatZ.eqv (weightedMass (scaleWeights c xs)) (RatZ.mul c (weightedMass xs))
  | [] => by
    change 0 * (c.den * 1) = (c.num * 0) * 1
    rw [izero_mul, imul_zero, izero_mul]
  | (w, _) :: rest => by
    change RatZ.eqv
      (RatZ.add (RatZ.mul c w) (weightedMass (scaleWeights c rest)))
      (RatZ.mul c (RatZ.add w (weightedMass rest)))
    exact RatZ.eqv_trans
      (ratZ_add_eqv (RatZ.eqv_refl (RatZ.mul c w)) (weightedMass_scaleWeights c rest))
      (ratZ_mul_add_eqv c w (weightedMass rest))

theorem weightedNum_scaleWeights (c : RatZ) :
    ∀ xs : List (RatZ × RatZ),
      RatZ.eqv (weightedNum (scaleWeights c xs)) (RatZ.mul c (weightedNum xs))
  | [] => by
    change 0 * (c.den * 1) = (c.num * 0) * 1
    rw [izero_mul, imul_zero, izero_mul]
  | (w, v) :: rest => by
    change RatZ.eqv
      (RatZ.add (RatZ.mul (RatZ.mul c w) v) (weightedNum (scaleWeights c rest)))
      (RatZ.mul c (RatZ.add (RatZ.mul w v) (weightedNum rest)))
    exact RatZ.eqv_trans
      (ratZ_add_eqv (ratZ_mul_assoc_eqv c w v) (weightedNum_scaleWeights c rest))
      (ratZ_mul_add_eqv c (RatZ.mul w v) (weightedNum rest))

/-- Universal pure-softmax key-bias cancellation: multiplying both numerator and
    partition function by any positive scalar `c = exp(q^T b_k)` leaves the
    normalized output `N / Z` exactly unchanged. -/
theorem pure_softmax_kbias_invariant (c num mass : RatZ)
    (hc : (0 : Int) < c.num) (hm : (0 : Int) < mass.num) :
    RatZ.eqv
      (RatZ.divPos (RatZ.mul c num) (RatZ.mul c mass) (imul_pos hc hm))
      (RatZ.divPos num mass hm) := by
  change ((c.num * num.num) * (c.den * mass.den)) * (num.den * mass.num) =
    (num.num * mass.den) * ((c.den * num.den) * (c.num * mass.num))
  exact ring_eq (env6 c.num c.den num.num num.den mass.num mass.den)
    (mul (mul (mul (var 0) (var 2)) (mul (var 1) (var 5))) (mul (var 3) (var 4)))
    (mul (mul (var 2) (var 5)) (mul (mul (var 1) (var 3)) (mul (var 0) (var 4))))
    rfl

theorem ratZ_divPos_eqv {a b c d : RatZ}
    (hc : (0 : Int) < c.num) (hd : (0 : Int) < d.num)
    (hab : RatZ.eqv a b) (hcd : RatZ.eqv c d) :
    RatZ.eqv (RatZ.divPos a c hc) (RatZ.divPos b d hd) := by
  change (a.num * c.den) * (b.den * d.num) = (b.num * d.den) * (a.den * c.num)
  have eL : (a.num * c.den) * (b.den * d.num) = (a.num * b.den) * (d.num * c.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (mul (var 0) (var 5)) (mul (var 3) (var 6)))
      (mul (mul (var 0) (var 3)) (mul (var 6) (var 5)))
      rfl
  have eR : (b.num * d.den) * (a.den * c.num) = (b.num * a.den) * (c.num * d.den) :=
    ring_eq (env8 a.num a.den b.num b.den c.num c.den d.num d.den)
      (mul (mul (var 2) (var 7)) (mul (var 1) (var 4)))
      (mul (mul (var 2) (var 1)) (mul (var 4) (var 7)))
      rfl
  rw [eL, eR, hab, hcd]

/-- Pure softmax over ANY finite list of `(weight, value)` pairs is invariant
    under shifting keys by a constant `b_k` (scaling all weights by `c > 0`). -/
theorem pure_softmax_list_kbias_invariant (c : RatZ) (xs : List (RatZ × RatZ))
    (hc : (0 : Int) < c.num)
    (hm : (0 : Int) < (weightedMass xs).num)
    (hms : (0 : Int) < (weightedMass (scaleWeights c xs)).num) :
    RatZ.eqv
      (RatZ.divPos (weightedNum (scaleWeights c xs)) (weightedMass (scaleWeights c xs)) hms)
      (RatZ.divPos (weightedNum xs) (weightedMass xs) hm) :=
  RatZ.eqv_trans
    (ratZ_divPos_eqv hms (imul_pos hc hm)
      (weightedNum_scaleWeights c xs) (weightedMass_scaleWeights c xs))
    (pure_softmax_kbias_invariant c (weightedNum xs) (weightedMass xs) hc hm)

/-! ## Part 2: Positive-Mass Convex Barycenter Merge Monoid & Decay Cancellation -/

theorem ratZ_add_num_pos {a b : RatZ} (ha : (0 : Int) < a.num) (hb : (0 : Int) < b.num) :
    (0 : Int) < (RatZ.add a b).num := by
  change (0 : Int) < a.num * b.den + b.num * a.den
  have h1 : (0 : Int) < a.num * b.den := imul_pos ha b.den_pos
  have h2 : (0 : Int) < b.num * a.den := imul_pos hb a.den_pos
  have hsum : (0 : Int) + 0 < a.num * b.den + b.num * a.den :=
    iadd_lt_add_of_lt_of_le h1 (ile_of_lt h2)
  rw [izero_add] at hsum
  exact hsum

/-- Convex barycenter merge of two branches `(o1, Z1)` and `(o2, Z2)` with positive masses. -/
def hybridMerge (o1 z1 o2 z2 : RatZ) (hz : (0 : Int) < (RatZ.add z1 z2).num) : RatZ :=
  RatZ.divPos (RatZ.add (RatZ.mul z1 o1) (RatZ.mul z2 o2)) (RatZ.add z1 z2) hz

/-- Associativity of the positive-mass convex barycenter merge value across 3 branches. -/
theorem hybrid_merge_assoc (o1 z1 o2 z2 o3 z3 : RatZ)
    (hz1 : (0 : Int) < z1.num) (hz2 : (0 : Int) < z2.num) (hz3 : (0 : Int) < z3.num) :
    let z12 := RatZ.add z1 z2
    let hz12 := ratZ_add_num_pos hz1 hz2
    let o12 := hybridMerge o1 z1 o2 z2 hz12
    let z23 := RatZ.add z2 z3
    let hz23 := ratZ_add_num_pos hz2 hz3
    let o23 := hybridMerge o2 z2 o3 z3 hz23
    RatZ.eqv
      (hybridMerge o12 z12 o3 z3 (ratZ_add_num_pos hz12 hz3))
      (hybridMerge o1 z1 o23 z23 (ratZ_add_num_pos hz1 hz23)) := by
  dsimp only [hybridMerge, RatZ.divPos, RatZ.add, RatZ.mul, RatZ.eqv]
  exact ring_eq
    (env12 o1.num o1.den z1.num z1.den o2.num o2.den z2.num z2.den o3.num o3.den z3.num z3.den)
    (mul
      (mul
        (add
          (mul
            (mul (add (mul (var 2) (var 7)) (mul (var 6) (var 3)))
              (mul
                (add (mul (mul (var 2) (var 0)) (mul (var 7) (var 5)))
                     (mul (mul (var 6) (var 4)) (mul (var 3) (var 1))))
                (mul (var 3) (var 7))))
            (mul (var 11) (var 9)))
          (mul (mul (var 10) (var 8))
            (mul (mul (var 3) (var 7))
              (mul (mul (mul (var 3) (var 1)) (mul (var 7) (var 5)))
                (add (mul (var 2) (var 7)) (mul (var 6) (var 3)))))))
        (mul (mul (var 3) (var 7)) (var 11)))
      (mul
        (mul (mul (var 3) (var 1))
          (mul (mul (var 7) (var 11))
            (mul (mul (mul (var 7) (var 5)) (mul (var 11) (var 9)))
              (add (mul (var 6) (var 11)) (mul (var 10) (var 7))))))
        (add (mul (var 2) (mul (var 7) (var 11)))
             (mul (add (mul (var 6) (var 11)) (mul (var 10) (var 7))) (var 3)))))
    (mul
      (mul
        (add
          (mul (mul (var 2) (var 0))
            (mul (mul (var 7) (var 11))
              (mul (mul (mul (var 7) (var 5)) (mul (var 11) (var 9)))
                (add (mul (var 6) (var 11)) (mul (var 10) (var 7))))))
          (mul
            (mul (add (mul (var 6) (var 11)) (mul (var 10) (var 7)))
              (mul
                (add (mul (mul (var 6) (var 4)) (mul (var 11) (var 9)))
                     (mul (mul (var 10) (var 8)) (mul (var 7) (var 5))))
                (mul (var 7) (var 11))))
            (mul (var 3) (var 1))))
        (mul (var 3) (mul (var 7) (var 11))))
      (mul
        (mul
          (mul (mul (var 3) (var 7))
            (mul (mul (mul (var 3) (var 1)) (mul (var 7) (var 5)))
              (add (mul (var 2) (var 7)) (mul (var 6) (var 3)))))
          (mul (var 11) (var 9)))
        (add (mul (add (mul (var 2) (var 7)) (mul (var 6) (var 3))) (var 11))
             (mul (var 10) (mul (var 3) (var 7))))))
    rfl

/-- Exact decode-step decay cancellation: scaling both numerator and mass by a
    positive decay factor `f > 0` leaves `S / z` unchanged. -/
theorem decode_decay_cancellation (f S z : RatZ)
    (hf : (0 : Int) < f.num) (hz : (0 : Int) < z.num) :
    RatZ.eqv (RatZ.divPos (RatZ.mul f S) (RatZ.mul f z) (imul_pos hf hz))
             (RatZ.divPos S z hz) :=
  pure_softmax_kbias_invariant f S z hf hz

/-! ## Part 3: Hybrid Exponential-Linear Attention Key-Bias Gauge Theorem -/

/-- Exact algebraic branch-ratio corruption identity for hybrid exponential-linear
    attention when the centered exponential mass `zExp` is scaled by `gamma` instead
    of the true key-bias mass factor `c = exp(q^T b_k)`:
      o_true - o_shifted(gamma)
        = (c - gamma) * zLin * zExp * (oExp - oLin)
          / ((zLin + c * zExp) * (zLin + gamma * zExp)). -/
theorem hybrid_kbias_exact_error_formula (zLin oLin zExp oExp c gamma : RatZ)
    (hzLin : (0 : Int) < zLin.num) (hzExp : (0 : Int) < zExp.num)
    (hc : (0 : Int) < c.num) (hg : (0 : Int) < gamma.num) :
    let zTrue := RatZ.mul c zExp
    let zShift := RatZ.mul gamma zExp
    let hDenTrue := ratZ_add_num_pos hzLin (imul_pos hc hzExp)
    let hDenShift := ratZ_add_num_pos hzLin (imul_pos hg hzExp)
    let oTrue := hybridMerge oLin zLin oExp zTrue hDenTrue
    let oShift := hybridMerge oLin zLin oExp zShift hDenShift
    let errNum := RatZ.mul (RatZ.mul (RatZ.sub c gamma) (RatZ.mul zLin zExp))
                           (RatZ.sub oExp oLin)
    let errDen := RatZ.mul (RatZ.add zLin zTrue) (RatZ.add zLin zShift)
    RatZ.eqv
      (RatZ.sub oTrue oShift)
      (RatZ.divPos errNum errDen (imul_pos hDenTrue hDenShift)) := by
  dsimp only [hybridMerge, RatZ.divPos, RatZ.sub, RatZ.add, RatZ.mul, RatZ.eqv]
  exact ring_eq
    (env12 zLin.num zLin.den oLin.num oLin.den zExp.num zExp.den
           oExp.num oExp.den c.num c.den gamma.num gamma.den)
    (mul
      (sub
        (mul
          (mul
            (add (mul (mul (var 0) (var 2)) (mul (mul (var 9) (var 5)) (var 7)))
                 (mul (mul (mul (var 8) (var 4)) (var 6)) (mul (var 1) (var 3))))
            (mul (var 1) (mul (var 9) (var 5))))
          (mul (mul (mul (var 1) (var 3)) (mul (mul (var 11) (var 5)) (var 7)))
               (add (mul (var 0) (mul (var 11) (var 5)))
                    (mul (mul (var 10) (var 4)) (var 1)))))
        (mul
          (mul
            (add (mul (mul (var 0) (var 2)) (mul (mul (var 11) (var 5)) (var 7)))
                 (mul (mul (mul (var 10) (var 4)) (var 6)) (mul (var 1) (var 3))))
            (mul (var 1) (mul (var 11) (var 5))))
          (mul (mul (mul (var 1) (var 3)) (mul (mul (var 9) (var 5)) (var 7)))
               (add (mul (var 0) (mul (var 9) (var 5)))
                    (mul (mul (var 8) (var 4)) (var 1))))))
      (mul
        (mul (mul (mul (var 9) (var 11)) (mul (var 1) (var 5))) (mul (var 7) (var 3)))
        (mul
          (add (mul (var 0) (mul (var 9) (var 5))) (mul (mul (var 8) (var 4)) (var 1)))
          (add (mul (var 0) (mul (var 11) (var 5))) (mul (mul (var 10) (var 4)) (var 1))))))
    (mul
      (mul
        (mul
          (mul (sub (mul (var 8) (var 11)) (mul (var 10) (var 9))) (mul (var 0) (var 4)))
          (sub (mul (var 6) (var 3)) (mul (var 2) (var 7))))
        (mul (mul (var 1) (mul (var 9) (var 5))) (mul (var 1) (mul (var 11) (var 5)))))
      (mul
        (mul (mul (mul (var 1) (var 3)) (mul (mul (var 9) (var 5)) (var 7)))
             (add (mul (var 0) (mul (var 9) (var 5)))
                  (mul (mul (var 8) (var 4)) (var 1))))
        (mul (mul (mul (var 1) (var 3)) (mul (mul (var 11) (var 5)) (var 7)))
             (add (mul (var 0) (mul (var 11) (var 5)))
                  (mul (mul (var 10) (var 4)) (var 1))))))
    rfl

private theorem ratZ_sub_eqv_zero_of_eqv {a b : RatZ} (h : RatZ.eqv a b) :
    RatZ.eqv (RatZ.sub a b) RatZ.zero := by
  change (a.num * b.den - b.num * a.den) * 1 = 0 * (a.den * b.den)
  rw [imul_one, izero_mul]
  exact isub_eq_zero_of_eq h

private theorem ratZ_eqv_of_sub_eqv_zero {a b : RatZ} (h : RatZ.eqv (RatZ.sub a b) RatZ.zero) :
    RatZ.eqv a b := by
  change (a.num * b.den - b.num * a.den) * 1 = 0 * (a.den * b.den) at h
  rw [imul_one, izero_mul] at h
  exact ieq_of_sub_eq_zero h

/-- Gauge-corrected `0-bpw` key-bias separation: applying the exact log-mass shift
    `+q^T b_k` (so `gamma = c`) restores exact zero error for all inputs. -/
theorem hybrid_kbias_gauge_corrected_zero_error (zLin oLin zExp oExp c gamma : RatZ)
    (hzLin : (0 : Int) < zLin.num) (hzExp : (0 : Int) < zExp.num)
    (hc : (0 : Int) < c.num) (hg : (0 : Int) < gamma.num)
    (hgc : RatZ.eqv gamma c) :
    RatZ.eqv
      (hybridMerge oLin zLin oExp (RatZ.mul gamma zExp)
        (ratZ_add_num_pos hzLin (imul_pos hg hzExp)))
      (hybridMerge oLin zLin oExp (RatZ.mul c zExp)
        (ratZ_add_num_pos hzLin (imul_pos hc hzExp))) := by
  have herr := hybrid_kbias_exact_error_formula zLin oLin zExp oExp c gamma hzLin hzExp hc hg
  have hcg0 : (RatZ.sub c gamma).num = 0 := isub_eq_zero_of_eq hgc.symm
  have hrhs0 :
      RatZ.eqv
        (RatZ.divPos
          (RatZ.mul (RatZ.mul (RatZ.sub c gamma) (RatZ.mul zLin zExp)) (RatZ.sub oExp oLin))
          (RatZ.mul (RatZ.add zLin (RatZ.mul c zExp)) (RatZ.add zLin (RatZ.mul gamma zExp)))
          (imul_pos (ratZ_add_num_pos hzLin (imul_pos hc hzExp))
                    (ratZ_add_num_pos hzLin (imul_pos hg hzExp))))
        RatZ.zero := by
    change (((RatZ.sub c gamma).num * (zLin.num * zExp.num)) * (RatZ.sub oExp oLin).num *
        ((zLin.den * (c.den * zExp.den)) * (zLin.den * (gamma.den * zExp.den)))) * 1 =
      0 * _
    rw [hcg0, izero_mul, izero_mul, izero_mul, izero_mul, izero_mul]
  exact (ratZ_eqv_of_sub_eqv_zero (RatZ.eqv_trans herr hrhs0)).symm

/-- Universal `iff` key-bias gauge theorem for hybrid exponential-linear attention:
    for non-degenerate branches (`oExp != oLin`), shifting keys `k_i -> k_tilde_i + b_k`
    leaves the merged hybrid attention output invariant IF AND ONLY IF `log Z_exp` is
    shifted by `+q^T b_k` (equivalently `gamma = c`). -/
theorem hybrid_kbias_gauge_iff (zLin oLin zExp oExp c gamma : RatZ)
    (hzLin : (0 : Int) < zLin.num) (hzExp : (0 : Int) < zExp.num)
    (hc : (0 : Int) < c.num) (hg : (0 : Int) < gamma.num)
    (hdiff : ¬ RatZ.eqv oExp oLin) :
    RatZ.eqv
      (hybridMerge oLin zLin oExp (RatZ.mul gamma zExp)
        (ratZ_add_num_pos hzLin (imul_pos hg hzExp)))
      (hybridMerge oLin zLin oExp (RatZ.mul c zExp)
        (ratZ_add_num_pos hzLin (imul_pos hc hzExp)))
    ↔ RatZ.eqv gamma c := by
  refine Iff.intro ?_ (hybrid_kbias_gauge_corrected_zero_error zLin oLin zExp oExp c gamma hzLin hzExp hc hg)
  intro heq
  have herr := hybrid_kbias_exact_error_formula zLin oLin zExp oExp c gamma hzLin hzExp hc hg
  have hsub0 := ratZ_sub_eqv_zero_of_eqv heq.symm
  have hfrac0 := RatZ.eqv_trans herr.symm hsub0
  change (((RatZ.sub c gamma).num * (zLin.num * zExp.num)) * (RatZ.sub oExp oLin).num *
      ((zLin.den * (c.den * zExp.den)) * (zLin.den * (gamma.den * zExp.den)))) * 1 =
    0 * _ at hfrac0
  rw [imul_one, izero_mul] at hfrac0
  have hdenPos :
      (0 : Int) < (zLin.den * (c.den * zExp.den)) * (zLin.den * (gamma.den * zExp.den)) :=
    imul_pos (imul_pos zLin.den_pos (imul_pos c.den_pos zExp.den_pos))
             (imul_pos zLin.den_pos (imul_pos gamma.den_pos zExp.den_pos))
  match ieq_zero_or_eq_zero_of_mul_eq_zero hfrac0 with
  | Or.inr h0 => exact False.elim (ine_of_gt hdenPos h0)
  | Or.inl hprod =>
    match ieq_zero_or_eq_zero_of_mul_eq_zero hprod with
    | Or.inr ho0 => exact False.elim (hdiff (ieq_of_sub_eq_zero ho0))
    | Or.inl hleft =>
      match ieq_zero_or_eq_zero_of_mul_eq_zero hleft with
      | Or.inr hz0 => exact False.elim (ine_of_gt (imul_pos hzLin hzExp) hz0)
      | Or.inl hcg => exact (ieq_of_sub_eq_zero hcg).symm

/-- Destructive obstruction: omitting `+q^T b_k` (`gamma = 1`) corrupts the hybrid
    attention output whenever `c != 1` and `oExp != oLin`. -/
theorem hybrid_kbias_naive_centering_corrupts (zLin oLin zExp oExp c : RatZ)
    (hzLin : (0 : Int) < zLin.num) (hzExp : (0 : Int) < zExp.num)
    (hc : (0 : Int) < c.num) (hc1 : ¬ RatZ.eqv c RatZ.one) (hdiff : ¬ RatZ.eqv oExp oLin) :
    ¬ RatZ.eqv
        (hybridMerge oLin zLin oExp (RatZ.mul RatZ.one zExp)
          (ratZ_add_num_pos hzLin (imul_pos (by decide : (0 : Int) < RatZ.one.num) hzExp)))
        (hybridMerge oLin zLin oExp (RatZ.mul c zExp)
          (ratZ_add_num_pos hzLin (imul_pos hc hzExp))) := by
  intro heq
  have h1c := (hybrid_kbias_gauge_iff zLin oLin zExp oExp c RatZ.one hzLin hzExp hc
    (by decide) hdiff).mp heq
  exact hc1 h1c.symm

/-! ## Part 4: Exact Concrete Counterexamples (`5376/8023`, RoPE `-394/125`, Anchor) -/

def cBiasWitness : RatZ := ⟨5, 2, by decide⟩

def expBranchTildeWitness : List (RatZ × RatZ) :=
  [ (RatZ.mul ⟨2, 3, by decide⟩ ⟨1, 2, by decide⟩, RatZ.ofInt 3),
    (RatZ.mul ⟨4, 5, by decide⟩ ⟨3, 4, by decide⟩, RatZ.ofInt (-1)),
    (RatZ.mul ⟨1, 2, by decide⟩ (RatZ.ofInt 1),    RatZ.ofInt 2) ]

def zLinWitness : RatZ := ⟨7, 3, by decide⟩
def oLinWitness : RatZ := RatZ.ofInt (-2)

def zExpTildeWitness : RatZ := weightedMass expBranchTildeWitness
def nExpTildeWitness : RatZ := weightedNum expBranchTildeWitness
def zExpTrueWitness : RatZ := weightedMass (scaleWeights cBiasWitness expBranchTildeWitness)
def nExpTrueWitness : RatZ := weightedNum (scaleWeights cBiasWitness expBranchTildeWitness)

theorem zExpTildeWitness_pos : (0 : Int) < zExpTildeWitness.num := by decide
theorem zExpTrueWitness_pos : (0 : Int) < zExpTrueWitness.num := by decide

def oExpTildeWitness : RatZ := RatZ.divPos nExpTildeWitness zExpTildeWitness zExpTildeWitness_pos
def oExpTrueWitness : RatZ := RatZ.divPos nExpTrueWitness zExpTrueWitness zExpTrueWitness_pos

/-- Concrete check: pure softmax cancels `c = 5/2` identically (`o_exp_true = o_exp_tilde = 42/43`). -/
theorem ark_witness_pure_softmax_exact :
    RatZ.eqv oExpTrueWitness oExpTildeWitness ∧
    RatZ.eqv oExpTildeWitness ⟨42, 43, by decide⟩ :=
  ⟨by decide, by decide⟩

theorem zArkTrue_pos : (0 : Int) < (RatZ.add zLinWitness zExpTrueWitness).num := by decide
theorem zArkGauge_pos :
    (0 : Int) < (RatZ.add zLinWitness (RatZ.mul cBiasWitness zExpTildeWitness)).num := by decide
theorem zArkNaive_pos : (0 : Int) < (RatZ.add zLinWitness zExpTildeWitness).num := by decide

def oArkTrueWitness : RatZ :=
  hybridMerge oLinWitness zLinWitness oExpTrueWitness zExpTrueWitness zArkTrue_pos

def oArkGaugeFixedWitness : RatZ :=
  hybridMerge oLinWitness zLinWitness oExpTildeWitness
    (RatZ.mul cBiasWitness zExpTildeWitness) zArkGauge_pos

def oArkNaiveBugWitness : RatZ :=
  hybridMerge oLinWitness zLinWitness oExpTildeWitness zExpTildeWitness zArkNaive_pos

/-- Concrete check: gauge-corrected Ark (`log Z_exp += q^T b_k`) has exact error `0`. -/
theorem ark_witness_gauge_fixed_exact :
    RatZ.eqv oArkGaugeFixedWitness oArkTrueWitness := by decide

/-- Concrete destructive counterexample: naive centering without `+q^T b_k` injects
    the exact nonzero branch-ratio error `5376 / 8023`. -/
theorem ark_witness_naive_error_eq_5376_over_8023 :
    RatZ.eqv (RatZ.sub oArkTrueWitness oArkNaiveBugWitness) ⟨5376, 8023, by decide⟩ := by
  decide

theorem ark_witness_naive_error_nonzero :
    ¬ RatZ.eqv oArkTrueWitness oArkNaiveBugWitness := by
  intro h
  have h1 : RatZ.eqv (RatZ.sub oArkTrueWitness oArkNaiveBugWitness) RatZ.zero :=
    ratZ_sub_eqv_zero_of_eqv h
  have h2 : RatZ.eqv ⟨5376, 8023, by decide⟩ RatZ.zero :=
    RatZ.eqv_trans ark_witness_naive_error_eq_5376_over_8023.symm h1
  have h3 : (5376 : Int) * 1 = 0 * 8023 := h2
  cases h3

/-- Exact rational Pythagorean `SO(2)` rotation step `R = (1/5)[[3, -4], [4, 3]]`
    showing RoPE inside a positive-kernel linear branch produces negative inner product `-394/125`. -/
def ropeStep (x y : RatZ) : RatZ × RatZ :=
  (RatZ.sub (RatZ.mul ⟨3, 5, by decide⟩ x) (RatZ.mul ⟨4, 5, by decide⟩ y),
   RatZ.add (RatZ.mul ⟨4, 5, by decide⟩ x) (RatZ.mul ⟨3, 5, by decide⟩ y))

def ropeStep3 (x y : RatZ) : RatZ × RatZ :=
  let (x1, y1) := ropeStep x y
  let (x2, y2) := ropeStep x1 y1
  ropeStep x2 y2

theorem rope_linear_branch_negative_dot :
    let (kx, ky) := ropeStep3 (RatZ.ofInt 4) (RatZ.ofInt 1)
    let dot := RatZ.add (RatZ.mul (RatZ.ofInt 1) kx) (RatZ.mul (RatZ.ofInt 2) ky)
    RatZ.eqv dot ⟨-394, 125, by decide⟩ ∧ RatZ.lt dot RatZ.zero :=
  ⟨by decide, by decide⟩

/-- Exact anchor-centered convexity witness (`v0 = 2, v1 = 1, v2 = 5, w1 = 1/2, w2 = 1/4`):
    anchored value `9/4` stays in `[1, 5]` while unanchored sum `7/4` shifts by `(1 - (w1+w2))*v0 = 1/2`. -/
theorem ark_anchor_convexity_witness :
    let v0 := RatZ.ofInt 2
    let v1 := RatZ.ofInt 1
    let v2 := RatZ.ofInt 5
    let w1 : RatZ := ⟨1, 2, by decide⟩
    let w2 : RatZ := ⟨1, 4, by decide⟩
    let anchored := RatZ.add v0 (RatZ.add (RatZ.mul w1 (RatZ.sub v1 v0)) (RatZ.mul w2 (RatZ.sub v2 v0)))
    let direct := RatZ.add (RatZ.mul w1 v1) (RatZ.mul w2 v2)
    RatZ.eqv anchored ⟨9, 4, by decide⟩ ∧
    RatZ.eqv direct ⟨7, 4, by decide⟩ ∧
    RatZ.eqv (RatZ.sub anchored direct) ⟨1, 2, by decide⟩ ∧
    RatZ.le v1 anchored ∧ RatZ.le anchored v2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end KeyBiasGauge
end GaugeSterbenzFrobenius
