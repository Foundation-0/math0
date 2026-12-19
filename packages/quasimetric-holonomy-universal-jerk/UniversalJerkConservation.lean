/-
Universal Minimum-Jerk Conservation Laws, 6th-Order Discrete Euler-Lagrange Identity,
Spectral Kink Amplification, and Parseval White-Noise Obstruction.

SPDX-License-Identifier: MIT

Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `axiom`,
zero `admit`, zero `partial`, zero `unsafe`, zero `native_decide`, literal `[]` axioms —
zero `Classical.choice`, zero `propext`, zero `Quot.sound`).
-/

import IntRingZeroAxiom

namespace UniversalJerk

open ZeroAxiomInt

def d1 (u : Int → Int) (t : Int) : Int := u (t + 1) - u t
def d2 (u : Int → Int) (t : Int) : Int := u (t + 2) - 2 * u (t + 1) + u t
def d3 (u : Int → Int) (t : Int) : Int := u (t + 3) - 3 * u (t + 2) + 3 * u (t + 1) - u t
def d6 (u : Int → Int) (t : Int) : Int :=
  u (t + 6) - 6 * u (t + 5) + 15 * u (t + 4) - 20 * u (t + 3)
  + 15 * u (t + 2) - 6 * u (t + 1) + u t

private theorem sq_shift (t k : Int) :
    (t + k) * (t + k) = t * t + 2 * (k * t) + k * k := by
  rw [z_add_mul, z_mul_add, z_mul_add, z_mul_comm t k]
  let env : Nat → Int := fun | 0 => t * t | 1 => k * t | 2 => k * k | _ => 0
  exact z_lin_eq env
    (.add (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2)))
    (.add (.add (.var 0) (.scale 2 (.var 1))) (.var 2))
    rfl

/-- 1. Expressive curvature preservation: quadratics keep non-zero acceleration `2 * a`. -/
theorem quad_d2_eq_two_a (a b c t : Int) :
    d2 (fun k => a * k * k + b * k + c) t = 2 * a := by
  unfold d2
  dsimp only
  rw [z_mul_assoc a (t + 2) (t + 2), z_mul_assoc a (t + 1) (t + 1), z_mul_assoc a t t]
  rw [sq_shift t 2, sq_shift t 1]
  rw [z_mul_add a (t * t + 2 * (2 * t)) (2 * 2), z_mul_add a (t * t) (2 * (2 * t))]
  rw [z_mul_add a (t * t + 2 * (1 * t)) (1 * 1), z_mul_add a (t * t) (2 * (1 * t))]
  rw [z_mul_add b t 2, z_mul_add b t 1, z_mul_one b]
  have h2t : a * (2 * (2 * t)) = 4 * (a * t) := by
    rw [← z_mul_assoc 2 2 t, z_mul_comm a ((2 * 2) * t), z_mul_assoc (2 * 2) t a, z_mul_comm t a]
    rfl
  have h22 : a * (2 * 2) = 4 * a := by rw [z_mul_comm]; rfl
  have h1t : a * (2 * (1 * t)) = 2 * (a * t) := by
    rw [z_one_mul t, z_mul_comm a (2 * t), z_mul_assoc 2 t a, z_mul_comm t a]
  have h11 : a * (1 * 1) = a := by
    change a * 1 = a
    exact z_mul_one a
  have hb2 : b * 2 = 2 * b := z_mul_comm b 2
  rw [h2t, h22, h1t, h11, hb2]
  let env : Nat → Int := fun
    | 0 => a * (t * t) | 1 => a * t | 2 => a | 3 => b * t | 4 => b | 5 => c | _ => 0
  exact z_lin_eq env
    (.add
      (.sub
        (.add (.add (.add (.add (.var 0) (.scale 4 (.var 1))) (.scale 4 (.var 2)))
                    (.add (.var 3) (.scale 2 (.var 4))))
              (.var 5))
        (.scale 2
          (.add (.add (.add (.add (.var 0) (.scale 2 (.var 1))) (.var 2))
                      (.add (.var 3) (.var 4)))
                (.var 5))))
      (.add (.add (.var 0) (.var 3)) (.var 5)))
    (.scale 2 (.var 2))
    rfl

/-- 2. Forward kernel: every discrete parabola has exact zero 3rd-order jerk. -/
theorem quad_d3_zero (a b c t : Int) :
    d3 (fun k => a * k * k + b * k + c) t = 0 := by
  have h1 := quad_d2_eq_two_a a b c (t + 1)
  have h0 := quad_d2_eq_two_a a b c t
  unfold d2 at h1 h0
  dsimp only at h1 h0
  have hs2 : t + 1 + 2 = t + 3 := by
    rw [z_add_assoc]
    rfl
  have hs1 : t + 1 + 1 = t + 2 := by
    rw [z_add_assoc]
    rfl
  rw [hs2, hs1] at h1
  unfold d3
  dsimp only
  let q : Int → Int := fun k => a * k * k + b * k + c
  have hrel :
      q (t + 3) - 3 * q (t + 2) + 3 * q (t + 1) - q t
      = (q (t + 3) - 2 * q (t + 2) + q (t + 1)) - (q (t + 2) - 2 * q (t + 1) + q t) := by
    let env : Nat → Int := fun | 0 => q (t + 3) | 1 => q (t + 2) | 2 => q (t + 1) | 3 => q t | _ => 0
    exact z_lin_eq env
      (.sub (.add (.sub (.var 0) (.scale 3 (.var 1))) (.scale 3 (.var 2))) (.var 3))
      (.sub (.add (.sub (.var 0) (.scale 2 (.var 1))) (.var 2))
            (.add (.sub (.var 1) (.scale 2 (.var 2))) (.var 3)))
      rfl
  change q (t + 3) - 3 * q (t + 2) + 3 * q (t + 1) - q t = 0
  rw [hrel]
  change (q (t + 3) - 2 * q (t + 2) + q (t + 1)) - (q (t + 2) - 2 * q (t + 1) + q t) = 0
  rw [h1, h0]
  exact z_sub_self (2 * a)

/-- 3. Exact converse: `d3 u = 0` everywhere implies `u` is uniquely quadratic on `Nat`. -/
theorem d3_zero_implies_quad (u : Int → Int) (h : ∀ t : Int, d3 u t = 0) :
    ∀ n : Nat,
      2 * u (Int.ofNat n) =
        (u 2 - 2 * u 1 + u 0) * (Int.ofNat n) * (Int.ofNat n)
        + (-u 2 + 4 * u 1 - 3 * u 0) * (Int.ofNat n)
        + 2 * u 0 := by
  let P : Nat → Prop := fun n =>
    2 * u (Int.ofNat n) =
      (u 2 - 2 * u 1 + u 0) * (Int.ofNat n) * (Int.ofNat n)
      + (-u 2 + 4 * u 1 - 3 * u 0) * (Int.ofNat n)
      + 2 * u 0
  have hBase0 : P 0 := by
    change 2 * u 0 = (u 2 - 2 * u 1 + u 0) * 0 * 0 + (-u 2 + 4 * u 1 - 3 * u 0) * 0 + 2 * u 0
    rw [z_mul_zero, z_mul_zero, z_add_zero, z_zero_add]
  have hBase1 : P 1 := by
    change 2 * u 1 = (u 2 - 2 * u 1 + u 0) * 1 * 1 + (-u 2 + 4 * u 1 - 3 * u 0) * 1 + 2 * u 0
    rw [z_mul_one, z_mul_one, z_mul_one]
    let env : Nat → Int := fun | 0 => u 0 | 1 => u 1 | 2 => u 2 | _ => 0
    exact z_lin_eq env
      (.scale 2 (.var 1))
      (.add (.add (.add (.sub (.var 2) (.scale 2 (.var 1))) (.var 0))
                  (.sub (.add (.neg (.var 2)) (.scale 4 (.var 1))) (.scale 3 (.var 0))))
            (.scale 2 (.var 0)))
      rfl
  have hBase2 : P 2 := by
    change 2 * u 2 = (u 2 - 2 * u 1 + u 0) * 2 * 2 + (-u 2 + 4 * u 1 - 3 * u 0) * 2 + 2 * u 0
    rw [z_mul_assoc _ 2 2]
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [h4, z_mul_comm _ 4, z_mul_comm _ 2]
    let env : Nat → Int := fun | 0 => u 0 | 1 => u 1 | 2 => u 2 | _ => 0
    exact z_lin_eq env
      (.scale 2 (.var 2))
      (.add (.add (.scale 4 (.add (.sub (.var 2) (.scale 2 (.var 1))) (.var 0)))
                  (.scale 2 (.sub (.add (.neg (.var 2)) (.scale 4 (.var 1))) (.scale 3 (.var 0)))))
            (.scale 2 (.var 0)))
      rfl
  have hStep : ∀ k : Nat, P k → P (k + 1) → P (k + 2) → P (k + 3) := by
    intro k hk0 hk1 hk2
    let a := u 2 - 2 * u 1 + u 0
    let b := -u 2 + 4 * u 1 - 3 * u 0
    let c := 2 * u 0
    let q : Int → Int := fun t => a * t * t + b * t + c
    have hd := h (Int.ofNat k)
    unfold d3 at hd
    have hq := quad_d3_zero a b c (Int.ofNat k)
    unfold d3 at hq
    dsimp only at hq
    have ht1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    have ht2 : Int.ofNat (k + 2) = Int.ofNat k + 2 := rfl
    have ht3 : Int.ofNat (k + 3) = Int.ofNat k + 3 := rfl
    change 2 * u (Int.ofNat (k + 3)) = q (Int.ofNat (k + 3))
    rw [ht3]
    change 2 * u (Int.ofNat k) = q (Int.ofNat k) at hk0
    change 2 * u (Int.ofNat (k + 1)) = q (Int.ofNat (k + 1)) at hk1
    change 2 * u (Int.ofNat (k + 2)) = q (Int.ofNat (k + 2)) at hk2
    rw [ht1] at hk1
    rw [ht2] at hk2
    have h2hd : 2 * (u (Int.ofNat k + 3) - 3 * u (Int.ofNat k + 2) + 3 * u (Int.ofNat k + 1) - u (Int.ofNat k)) = 0 := by
      rw [hd, z_mul_zero]
    have hRewrite :
        2 * u (Int.ofNat k + 3) - q (Int.ofNat k + 3)
        = 2 * (u (Int.ofNat k + 3) - 3 * u (Int.ofNat k + 2) + 3 * u (Int.ofNat k + 1) - u (Int.ofNat k))
          - (q (Int.ofNat k + 3) - 3 * q (Int.ofNat k + 2) + 3 * q (Int.ofNat k + 1) - q (Int.ofNat k))
          + 3 * (2 * u (Int.ofNat k + 2) - q (Int.ofNat k + 2))
          - 3 * (2 * u (Int.ofNat k + 1) - q (Int.ofNat k + 1))
          + (2 * u (Int.ofNat k) - q (Int.ofNat k)) := by
      let env : Nat → Int := fun
        | 0 => u (Int.ofNat k + 3) | 1 => u (Int.ofNat k + 2) | 2 => u (Int.ofNat k + 1) | 3 => u (Int.ofNat k)
        | 4 => q (Int.ofNat k + 3) | 5 => q (Int.ofNat k + 2) | 6 => q (Int.ofNat k + 1) | 7 => q (Int.ofNat k)
        | _ => 0
      exact z_lin_eq env
        (.sub (.scale 2 (.var 0)) (.var 4))
        (.add
          (.sub
            (.add
              (.sub
                (.scale 2 (.sub (.add (.sub (.var 0) (.scale 3 (.var 1))) (.scale 3 (.var 2))) (.var 3)))
                (.sub (.add (.sub (.var 4) (.scale 3 (.var 5))) (.scale 3 (.var 6))) (.var 7)))
              (.scale 3 (.sub (.scale 2 (.var 1)) (.var 5))))
            (.scale 3 (.sub (.scale 2 (.var 2)) (.var 6))))
          (.sub (.scale 2 (.var 3)) (.var 7)))
        rfl
    have hDiffZero : 2 * u (Int.ofNat k + 3) - q (Int.ofNat k + 3) = 0 := by
      rw [hRewrite, h2hd]
      change 0 - (q (Int.ofNat k + 3) - 3 * q (Int.ofNat k + 2) + 3 * q (Int.ofNat k + 1) - q (Int.ofNat k))
             + 3 * (2 * u (Int.ofNat k + 2) - q (Int.ofNat k + 2))
             - 3 * (2 * u (Int.ofNat k + 1) - q (Int.ofNat k + 1))
             + (2 * u (Int.ofNat k) - q (Int.ofNat k)) = 0
      rw [hq, hk2, hk1, hk0, z_sub_self, z_sub_self, z_sub_self]
      rw [z_sub_self]
      rfl
    calc
      2 * u (Int.ofNat k + 3) = (2 * u (Int.ofNat k + 3) - q (Int.ofNat k + 3)) + q (Int.ofNat k + 3) := by
        let env : Nat → Int := fun | 0 => 2 * u (Int.ofNat k + 3) | 1 => q (Int.ofNat k + 3) | _ => 0
        exact z_lin_eq env (.var 0) (.add (.sub (.var 0) (.var 1)) (.var 1)) rfl
      _ = 0 + q (Int.ofNat k + 3) := by rw [hDiffZero]
      _ = q (Int.ofNat k + 3) := z_zero_add _
  have hTriple : ∀ n : Nat, P n ∧ P (n + 1) ∧ P (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨hBase0, hBase1, hBase2⟩
    | succ k ih => exact ⟨ih.2.1, ih.2.2, hStep k ih.1 ih.2.1 ih.2.2⟩
  intro n
  exact (hTriple n).1

/-- 4. Non-vacuity witness: `C^1` piecewise-quadratic kink has strictly positive jerk energy `E3 = 2`. -/
def c1Kink (t : Int) : Int := if t ≤ 0 then 0 else t * t

theorem c1Kink_jerk_pos :
    d3 c1Kink (-2) * d3 c1Kink (-2) + d3 c1Kink (-1) * d3 c1Kink (-1) = 2 := rfl

/-- 5. Spectral kink targeting: stride-2 sawtooth `(-1)^t` has exact 64x jerk vs 16x acc / 4x vel. -/
def sawtooth (t : Int) : Int := if intEven t then 1 else -1

private theorem sawtooth_add_one (t : Int) : sawtooth (t + 1) = -sawtooth t := by
  unfold sawtooth
  rw [intEven_add_one]
  cases intEven t <;> rfl

theorem sawtooth_amplification (t : Int) :
    d1 sawtooth t * d1 sawtooth t = 4 ∧
    d2 sawtooth t * d2 sawtooth t = 16 ∧
    d3 sawtooth t * d3 sawtooth t = 64 := by
  have h1 : sawtooth (t + 1) = -sawtooth t := sawtooth_add_one t
  have h2 : sawtooth (t + 2) = sawtooth t := by
    have hs : t + 2 = (t + 1) + 1 := by rw [z_add_assoc]; rfl
    rw [hs, sawtooth_add_one, h1, z_neg_neg]
  have h3 : sawtooth (t + 3) = -sawtooth t := by
    have hs : t + 3 = (t + 2) + 1 := by rw [z_add_assoc]; rfl
    rw [hs, sawtooth_add_one, h2]
  have hsq : sawtooth t * sawtooth t = 1 := by
    unfold sawtooth
    cases intEven t <;> rfl
  have hd1 : d1 sawtooth t = (-2) * sawtooth t := by
    unfold d1
    rw [h1]
    let env : Nat → Int := fun | 0 => sawtooth t | _ => 0
    exact z_lin_eq env (.sub (.neg (.var 0)) (.var 0)) (.scale (-2) (.var 0)) rfl
  have hd2 : d2 sawtooth t = 4 * sawtooth t := by
    unfold d2
    rw [h2, h1]
    let env : Nat → Int := fun | 0 => sawtooth t | _ => 0
    exact z_lin_eq env (.add (.sub (.var 0) (.scale 2 (.neg (.var 0)))) (.var 0)) (.scale 4 (.var 0)) rfl
  have hd3 : d3 sawtooth t = (-8) * sawtooth t := by
    unfold d3
    rw [h3, h2, h1]
    let env : Nat → Int := fun | 0 => sawtooth t | _ => 0
    exact z_lin_eq env
      (.sub (.add (.sub (.neg (.var 0)) (.scale 3 (.var 0))) (.scale 3 (.neg (.var 0)))) (.var 0))
      (.scale (-8) (.var 0))
      rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hd1, z_mul_assoc (-2) (sawtooth t) ((-2) * sawtooth t),
        z_mul_comm (sawtooth t) ((-2) * sawtooth t),
        z_mul_assoc (-2) (sawtooth t) (sawtooth t), hsq, z_mul_one]
    rfl
  · rw [hd2, z_mul_assoc 4 (sawtooth t) (4 * sawtooth t),
        z_mul_comm (sawtooth t) (4 * sawtooth t),
        z_mul_assoc 4 (sawtooth t) (sawtooth t), hsq, z_mul_one]
    rfl
  · rw [hd3, z_mul_assoc (-8) (sawtooth t) ((-8) * sawtooth t),
        z_mul_comm (sawtooth t) ((-8) * sawtooth t),
        z_mul_assoc (-8) (sawtooth t) (sawtooth t), hsq, z_mul_one]
    rfl

/-! Helper linearity & monomial-annihilation lemmas for `d6` (literal `[]` axioms). -/

private theorem d6_add (u v : Int → Int) (t : Int) :
    d6 (fun k => u k + v k) t = d6 u t + d6 v t := by
  unfold d6
  dsimp only
  let env : Nat → Int := fun
    | 0 => u (t + 6) | 1 => u (t + 5) | 2 => u (t + 4) | 3 => u (t + 3)
    | 4 => u (t + 2) | 5 => u (t + 1) | 6 => u t
    | 7 => v (t + 6) | 8 => v (t + 5) | 9 => v (t + 4) | 10 => v (t + 3)
    | 11 => v (t + 2) | 12 => v (t + 1) | 13 => v t | _ => 0
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (.add (.var 0) (.var 7))
                                        (.scale 6 (.add (.var 1) (.var 8))))
                                  (.scale 15 (.add (.var 2) (.var 9))))
                            (.scale 20 (.add (.var 3) (.var 10))))
                      (.scale 15 (.add (.var 4) (.var 11))))
                (.scale 6 (.add (.var 5) (.var 12))))
          (.add (.var 6) (.var 13)))
    (.add
      (.add (.sub (.add (.sub (.add (.sub (.var 0) (.scale 6 (.var 1))) (.scale 15 (.var 2)))
                              (.scale 20 (.var 3))) (.scale 15 (.var 4))) (.scale 6 (.var 5))) (.var 6))
      (.add (.sub (.add (.sub (.add (.sub (.var 7) (.scale 6 (.var 8))) (.scale 15 (.var 9)))
                              (.scale 20 (.var 10))) (.scale 15 (.var 11))) (.scale 6 (.var 12))) (.var 13)))
    rfl

private theorem d6_mul_left (c : Int) (u : Int → Int) (t : Int) :
    d6 (fun k => c * u k) t = c * d6 u t := by
  unfold d6
  dsimp only
  rw [z_mul_add, z_mul_sub, z_mul_add, z_mul_sub, z_mul_add, z_mul_sub]
  have h6 : c * (6 * u (t + 5)) = 6 * (c * u (t + 5)) := by rw [← z_mul_assoc, z_mul_comm c 6, z_mul_assoc]
  have h15a : c * (15 * u (t + 4)) = 15 * (c * u (t + 4)) := by rw [← z_mul_assoc, z_mul_comm c 15, z_mul_assoc]
  have h20 : c * (20 * u (t + 3)) = 20 * (c * u (t + 3)) := by rw [← z_mul_assoc, z_mul_comm c 20, z_mul_assoc]
  have h15b : c * (15 * u (t + 2)) = 15 * (c * u (t + 2)) := by rw [← z_mul_assoc, z_mul_comm c 15, z_mul_assoc]
  have h6b : c * (6 * u (t + 1)) = 6 * (c * u (t + 1)) := by rw [← z_mul_assoc, z_mul_comm c 6, z_mul_assoc]
  rw [h6, h15a, h20, h15b, h6b]

private theorem d6_const (c t : Int) : d6 (fun _ => c) t = 0 := by
  unfold d6
  dsimp only
  let env : Nat → Int := fun | 0 => c | _ => 0
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (.var 0) (.scale 6 (.var 0))) (.scale 15 (.var 0)))
                            (.scale 20 (.var 0))) (.scale 15 (.var 0))) (.scale 6 (.var 0))) (.var 0))
    (.const 0)
    rfl

private theorem d6_pow1 (t : Int) : d6 (fun k => k) t = 0 := by
  unfold d6
  dsimp only
  let env : Nat → Int := fun | 0 => t | _ => 0
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (.add (.var 0) (.const 6)) (.scale 6 (.add (.var 0) (.const 5))))
                                  (.scale 15 (.add (.var 0) (.const 4))))
                            (.scale 20 (.add (.var 0) (.const 3))))
                      (.scale 15 (.add (.var 0) (.const 2))))
                (.scale 6 (.add (.var 0) (.const 1))))
          (.var 0))
    (.const 0)
    rfl

private theorem pow2_shift (t k : Int) :
    (t + k) ^ 2 = t ^ 2 + (2 * k) * t + k ^ 2 := by
  rw [z_pow2 (t + k), z_pow2 t, z_pow2 k, sq_shift t k, z_mul_assoc 2 k t]

private theorem pow3_shift (t k : Int) :
    (t + k) ^ 3 = t ^ 3 + (3 * k) * (t ^ 2) + (3 * (k ^ 2)) * t + k ^ 3 := by
  calc
    (t + k) ^ 3 = (t + k) ^ 2 * (t + k) := z_pow3 (t + k)
    _ = (t ^ 2 + (2 * k) * t + k ^ 2) * (t + k) := by rw [pow2_shift]
    _ = (t ^ 2 + (2 * k) * t + k ^ 2) * t + (t ^ 2 + (2 * k) * t + k ^ 2) * k := z_mul_add _ t k
    _ = (t ^ 2 * t + (2 * k) * t * t + k ^ 2 * t) + (t ^ 2 * k + (2 * k) * t * k + k ^ 2 * k) := by
        rw [z_add_mul, z_add_mul, z_add_mul, z_add_mul]
    _ = t ^ 3 + (3 * k) * (t ^ 2) + (3 * (k ^ 2)) * t + k ^ 3 := by
        have h1 : t ^ 2 * t = t ^ 3 := (z_pow3 t).symm
        have h2 : (2 * k) * t * t = 2 * (k * (t ^ 2)) := by
          rw [z_mul_assoc (2 * k) t t, ← z_pow2 t, z_mul_assoc 2 k (t ^ 2)]
        have h3 : t ^ 2 * k = k * (t ^ 2) := z_mul_comm (t ^ 2) k
        have h4 : (2 * k) * t * k = 2 * ((k ^ 2) * t) := by
          rw [z_mul_assoc (2 * k) t k, z_mul_comm t k, ← z_mul_assoc (2 * k) k t,
              z_mul_assoc 2 k k, ← z_pow2 k, z_mul_assoc 2 (k ^ 2) t]
        have h5 : k ^ 2 * k = k ^ 3 := (z_pow3 k).symm
        have h6 : (3 * k) * (t ^ 2) = 3 * (k * (t ^ 2)) := z_mul_assoc 3 k (t ^ 2)
        have h7 : (3 * (k ^ 2)) * t = 3 * ((k ^ 2) * t) := z_mul_assoc 3 (k ^ 2) t
        rw [h1, h2, h3, h4, h5, h6, h7]
        let env : Nat → Int := fun | 0 => t ^ 3 | 1 => k * (t ^ 2) | 2 => (k ^ 2) * t | 3 => k ^ 3 | _ => 0
        exact z_lin_eq env
          (.add (.add (.add (.var 0) (.scale 2 (.var 1))) (.var 2))
                (.add (.add (.var 1) (.scale 2 (.var 2))) (.var 3)))
          (.add (.add (.add (.var 0) (.scale 3 (.var 1))) (.scale 3 (.var 2))) (.var 3))
          rfl

private theorem pow4_shift (t k : Int) :
    (t + k) ^ 4 =
      t ^ 4 + (4 * k) * (t ^ 3) + (6 * (k ^ 2)) * (t ^ 2) + (4 * (k ^ 3)) * t + k ^ 4 := by
  calc
    (t + k) ^ 4 = (t + k) ^ 3 * (t + k) := z_pow4 (t + k)
    _ = (t ^ 3 + (3 * k) * (t ^ 2) + (3 * (k ^ 2)) * t + k ^ 3) * (t + k) := by rw [pow3_shift]
    _ = (t ^ 3 + (3 * k) * (t ^ 2) + (3 * (k ^ 2)) * t + k ^ 3) * t
        + (t ^ 3 + (3 * k) * (t ^ 2) + (3 * (k ^ 2)) * t + k ^ 3) * k := z_mul_add _ t k
    _ = (t ^ 3 * t + (3 * k) * (t ^ 2) * t + (3 * (k ^ 2)) * t * t + k ^ 3 * t)
        + (t ^ 3 * k + (3 * k) * (t ^ 2) * k + (3 * (k ^ 2)) * t * k + k ^ 3 * k) := by
        rw [z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul]
    _ = t ^ 4 + (4 * k) * (t ^ 3) + (6 * (k ^ 2)) * (t ^ 2) + (4 * (k ^ 3)) * t + k ^ 4 := by
        have h1 : t ^ 3 * t = t ^ 4 := (z_pow4 t).symm
        have h2 : (3 * k) * (t ^ 2) * t = 3 * (k * (t ^ 3)) := by
          rw [z_mul_assoc (3 * k) (t ^ 2) t, ← z_pow3 t, z_mul_assoc 3 k (t ^ 3)]
        have h3 : (3 * (k ^ 2)) * t * t = 3 * ((k ^ 2) * (t ^ 2)) := by
          rw [z_mul_assoc (3 * k ^ 2) t t, ← z_pow2 t, z_mul_assoc 3 (k ^ 2) (t ^ 2)]
        have h4 : t ^ 3 * k = k * (t ^ 3) := z_mul_comm (t ^ 3) k
        have h5 : (3 * k) * (t ^ 2) * k = 3 * ((k ^ 2) * (t ^ 2)) := by
          rw [z_mul_assoc (3 * k) (t ^ 2) k, z_mul_comm (t ^ 2) k, ← z_mul_assoc (3 * k) k (t ^ 2),
              z_mul_assoc 3 k k, ← z_pow2 k, z_mul_assoc 3 (k ^ 2) (t ^ 2)]
        have h6 : (3 * (k ^ 2)) * t * k = 3 * ((k ^ 3) * t) := by
          rw [z_mul_assoc (3 * k ^ 2) t k, z_mul_comm t k, ← z_mul_assoc (3 * k ^ 2) k t,
              z_mul_assoc 3 (k ^ 2) k, ← z_pow3 k, z_mul_assoc 3 (k ^ 3) t]
        have h7 : k ^ 3 * k = k ^ 4 := (z_pow4 k).symm
        have hs1 : (4 * k) * (t ^ 3) = 4 * (k * (t ^ 3)) := z_mul_assoc 4 k (t ^ 3)
        have hs2 : (6 * (k ^ 2)) * (t ^ 2) = 6 * ((k ^ 2) * (t ^ 2)) := z_mul_assoc 6 (k ^ 2) (t ^ 2)
        have hs3 : (4 * (k ^ 3)) * t = 4 * ((k ^ 3) * t) := z_mul_assoc 4 (k ^ 3) t
        rw [h1, h2, h3, h4, h5, h6, h7, hs1, hs2, hs3]
        let env : Nat → Int := fun
          | 0 => t ^ 4 | 1 => k * (t ^ 3) | 2 => (k ^ 2) * (t ^ 2) | 3 => (k ^ 3) * t | 4 => k ^ 4 | _ => 0
        exact z_lin_eq env
          (.add (.add (.add (.add (.var 0) (.scale 3 (.var 1))) (.scale 3 (.var 2))) (.var 3))
                (.add (.add (.add (.var 1) (.scale 3 (.var 2))) (.scale 3 (.var 3))) (.var 4)))
          (.add (.add (.add (.add (.var 0) (.scale 4 (.var 1))) (.scale 6 (.var 2))) (.scale 4 (.var 3))) (.var 4))
          rfl

private theorem pow5_shift (t k : Int) :
    (t + k) ^ 5 =
      t ^ 5 + (5 * k) * (t ^ 4) + (10 * (k ^ 2)) * (t ^ 3)
      + (10 * (k ^ 3)) * (t ^ 2) + (5 * (k ^ 4)) * t + k ^ 5 := by
  calc
    (t + k) ^ 5 = (t + k) ^ 4 * (t + k) := z_pow5 (t + k)
    _ = (t ^ 4 + (4 * k) * (t ^ 3) + (6 * (k ^ 2)) * (t ^ 2) + (4 * (k ^ 3)) * t + k ^ 4) * (t + k) := by
        rw [pow4_shift]
    _ = (t ^ 4 + (4 * k) * (t ^ 3) + (6 * (k ^ 2)) * (t ^ 2) + (4 * (k ^ 3)) * t + k ^ 4) * t
        + (t ^ 4 + (4 * k) * (t ^ 3) + (6 * (k ^ 2)) * (t ^ 2) + (4 * (k ^ 3)) * t + k ^ 4) * k := z_mul_add _ t k
    _ = (t ^ 4 * t + (4 * k) * (t ^ 3) * t + (6 * (k ^ 2)) * (t ^ 2) * t + (4 * (k ^ 3)) * t * t + k ^ 4 * t)
        + (t ^ 4 * k + (4 * k) * (t ^ 3) * k + (6 * (k ^ 2)) * (t ^ 2) * k + (4 * (k ^ 3)) * t * k + k ^ 4 * k) := by
        rw [z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul, z_add_mul]
    _ = t ^ 5 + (5 * k) * (t ^ 4) + (10 * (k ^ 2)) * (t ^ 3)
        + (10 * (k ^ 3)) * (t ^ 2) + (5 * (k ^ 4)) * t + k ^ 5 := by
        have h1 : t ^ 4 * t = t ^ 5 := (z_pow5 t).symm
        have h2 : (4 * k) * (t ^ 3) * t = 4 * (k * (t ^ 4)) := by
          rw [z_mul_assoc (4 * k) (t ^ 3) t, ← z_pow4 t, z_mul_assoc 4 k (t ^ 4)]
        have h3 : (6 * (k ^ 2)) * (t ^ 2) * t = 6 * ((k ^ 2) * (t ^ 3)) := by
          rw [z_mul_assoc (6 * k ^ 2) (t ^ 2) t, ← z_pow3 t, z_mul_assoc 6 (k ^ 2) (t ^ 3)]
        have h4 : (4 * (k ^ 3)) * t * t = 4 * ((k ^ 3) * (t ^ 2)) := by
          rw [z_mul_assoc (4 * k ^ 3) t t, ← z_pow2 t, z_mul_assoc 4 (k ^ 3) (t ^ 2)]
        have h5 : t ^ 4 * k = k * (t ^ 4) := z_mul_comm (t ^ 4) k
        have h6 : (4 * k) * (t ^ 3) * k = 4 * ((k ^ 2) * (t ^ 3)) := by
          rw [z_mul_assoc (4 * k) (t ^ 3) k, z_mul_comm (t ^ 3) k, ← z_mul_assoc (4 * k) k (t ^ 3),
              z_mul_assoc 4 k k, ← z_pow2 k, z_mul_assoc 4 (k ^ 2) (t ^ 3)]
        have h7 : (6 * (k ^ 2)) * (t ^ 2) * k = 6 * ((k ^ 3) * (t ^ 2)) := by
          rw [z_mul_assoc (6 * k ^ 2) (t ^ 2) k, z_mul_comm (t ^ 2) k, ← z_mul_assoc (6 * k ^ 2) k (t ^ 2),
              z_mul_assoc 6 (k ^ 2) k, ← z_pow3 k, z_mul_assoc 6 (k ^ 3) (t ^ 2)]
        have h8 : (4 * (k ^ 3)) * t * k = 4 * ((k ^ 4) * t) := by
          rw [z_mul_assoc (4 * k ^ 3) t k, z_mul_comm t k, ← z_mul_assoc (4 * k ^ 3) k t,
              z_mul_assoc 4 (k ^ 3) k, ← z_pow4 k, z_mul_assoc 4 (k ^ 4) t]
        have h9 : k ^ 4 * k = k ^ 5 := (z_pow5 k).symm
        have hs1 : (5 * k) * (t ^ 4) = 5 * (k * (t ^ 4)) := z_mul_assoc 5 k (t ^ 4)
        have hs2 : (10 * (k ^ 2)) * (t ^ 3) = 10 * ((k ^ 2) * (t ^ 3)) := z_mul_assoc 10 (k ^ 2) (t ^ 3)
        have hs3 : (10 * (k ^ 3)) * (t ^ 2) = 10 * ((k ^ 3) * (t ^ 2)) := z_mul_assoc 10 (k ^ 3) (t ^ 2)
        have hs4 : (5 * (k ^ 4)) * t = 5 * ((k ^ 4) * t) := z_mul_assoc 5 (k ^ 4) t
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hs1, hs2, hs3, hs4]
        let env : Nat → Int := fun
          | 0 => t ^ 5 | 1 => k * (t ^ 4) | 2 => (k ^ 2) * (t ^ 3)
          | 3 => (k ^ 3) * (t ^ 2) | 4 => (k ^ 4) * t | 5 => k ^ 5 | _ => 0
        exact z_lin_eq env
          (.add (.add (.add (.add (.add (.var 0) (.scale 4 (.var 1))) (.scale 6 (.var 2))) (.scale 4 (.var 3))) (.var 4))
                (.add (.add (.add (.add (.var 1) (.scale 4 (.var 2))) (.scale 6 (.var 3))) (.scale 4 (.var 4))) (.var 5)))
          (.add (.add (.add (.add (.add (.var 0) (.scale 5 (.var 1))) (.scale 10 (.var 2)))
                            (.scale 10 (.var 3))) (.scale 5 (.var 4))) (.var 5))
          rfl

private theorem d6_pow2 (t : Int) : d6 (fun k => k ^ 2) t = 0 := by
  unfold d6
  dsimp only
  rw [pow2_shift t 6, pow2_shift t 5, pow2_shift t 4, pow2_shift t 3, pow2_shift t 2, pow2_shift t 1]
  let env : Nat → Int := fun | 0 => t ^ 2 | 1 => t | _ => 0
  exact z_lin_eq env
    (.add
      (.sub
        (.add
          (.sub
            (.add
              (.sub (.add (.add (.var 0) (.scale 12 (.var 1))) (.const 36))
                    (.scale 6 (.add (.add (.var 0) (.scale 10 (.var 1))) (.const 25))))
              (.scale 15 (.add (.add (.var 0) (.scale 8 (.var 1))) (.const 16))))
            (.scale 20 (.add (.add (.var 0) (.scale 6 (.var 1))) (.const 9))))
          (.scale 15 (.add (.add (.var 0) (.scale 4 (.var 1))) (.const 4))))
        (.scale 6 (.add (.add (.var 0) (.scale 2 (.var 1))) (.const 1))))
      (.var 0))
    (.const 0)
    rfl

private theorem d6_pow3 (t : Int) : d6 (fun k => k ^ 3) t = 0 := by
  unfold d6
  dsimp only
  rw [pow3_shift t 6, pow3_shift t 5, pow3_shift t 4, pow3_shift t 3, pow3_shift t 2, pow3_shift t 1]
  let env : Nat → Int := fun | 0 => t ^ 3 | 1 => t ^ 2 | 2 => t | _ => 0
  let p : Int → LinExpr := fun k =>
    .add (.add (.add (.var 0) (.scale (3 * k) (.var 1))) (.scale (3 * k ^ 2) (.var 2))) (.const (k ^ 3))
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (p 6) (.scale 6 (p 5))) (.scale 15 (p 4)))
                            (.scale 20 (p 3))) (.scale 15 (p 2))) (.scale 6 (p 1))) (.var 0))
    (.const 0)
    rfl

private theorem d6_pow4 (t : Int) : d6 (fun k => k ^ 4) t = 0 := by
  unfold d6
  dsimp only
  rw [pow4_shift t 6, pow4_shift t 5, pow4_shift t 4, pow4_shift t 3, pow4_shift t 2, pow4_shift t 1]
  let env : Nat → Int := fun | 0 => t ^ 4 | 1 => t ^ 3 | 2 => t ^ 2 | 3 => t | _ => 0
  let p : Int → LinExpr := fun k =>
    .add (.add (.add (.add (.var 0) (.scale (4 * k) (.var 1))) (.scale (6 * k ^ 2) (.var 2)))
               (.scale (4 * k ^ 3) (.var 3))) (.const (k ^ 4))
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (p 6) (.scale 6 (p 5))) (.scale 15 (p 4)))
                            (.scale 20 (p 3))) (.scale 15 (p 2))) (.scale 6 (p 1))) (.var 0))
    (.const 0)
    rfl

private theorem d6_pow5 (t : Int) : d6 (fun k => k ^ 5) t = 0 := by
  unfold d6
  dsimp only
  rw [pow5_shift t 6, pow5_shift t 5, pow5_shift t 4, pow5_shift t 3, pow5_shift t 2, pow5_shift t 1]
  let env : Nat → Int := fun | 0 => t ^ 5 | 1 => t ^ 4 | 2 => t ^ 3 | 3 => t ^ 2 | 4 => t | _ => 0
  let p : Int → LinExpr := fun k =>
    .add (.add (.add (.add (.add (.var 0) (.scale (5 * k) (.var 1))) (.scale (10 * k ^ 2) (.var 2)))
                     (.scale (10 * k ^ 3) (.var 3))) (.scale (5 * k ^ 4) (.var 4))) (.const (k ^ 5))
  exact z_lin_eq env
    (.add (.sub (.add (.sub (.add (.sub (p 6) (.scale 6 (p 5))) (.scale 15 (p 4)))
                            (.scale 20 (p 3))) (.scale 15 (p 2))) (.scale 6 (p 1))) (.var 0))
    (.const 0)
    rfl

/-- 6. Flash-Hogan quintic polynomials lie in the exact kernel of the 6th-order Euler-Lagrange operator `-d6`. -/
theorem quintic_euler_lagrange_zero (c0 c1 c2 c3 c4 c5 t : Int) :
    d6 (fun k => c0 + c1 * k + c2 * k^2 + c3 * k^3 + c4 * k^4 + c5 * k^5) t = 0 := by
  rw [d6_add, d6_add, d6_add, d6_add, d6_add]
  rw [d6_const, d6_mul_left, d6_mul_left, d6_mul_left, d6_mul_left, d6_mul_left]
  rw [d6_pow1, d6_pow2, d6_pow3, d6_pow4, d6_pow5]
  rw [z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero, z_mul_zero]
  rfl

/-- 7. Exact Discrete Euler-Lagrange Summation-by-Parts Identity on impulse test basis `e_k`. -/
def deltaBasis (k t : Int) : Int :=
  match isZeroInt (t - k) with
  | true => 1
  | false => 0

private theorem deltaBasis_self (k : Int) : deltaBasis k k = 1 := by
  unfold deltaBasis
  rw [z_sub_self]
  rfl

private theorem deltaBasis_shift (k c : Int) (h : isZeroInt c = false) : deltaBasis k (k + c) = 0 := by
  unfold deltaBasis
  have hsub : (k + c) - k = c := by
    let env : Nat → Int := fun | 0 => k | 1 => c | _ => 0
    exact z_lin_eq env (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 1) rfl
  rw [hsub, h]

theorem discrete_euler_lagrange_impulse (u : Int → Int) (k : Int) :
    d3 u (k - 3) * d3 (deltaBasis k) (k - 3)
    + d3 u (k - 2) * d3 (deltaBasis k) (k - 2)
    + d3 u (k - 1) * d3 (deltaBasis k) (k - 1)
    + d3 u k * d3 (deltaBasis k) k
    = -d6 u (k - 3) := by
  have hk_shift : ∀ a b : Int, (k - a) + b = k + (b - a) := by
    intro a b
    let env : Nat → Int := fun | 0 => k | 1 => a | 2 => b | _ => 0
    exact z_lin_eq env (.add (.sub (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.sub (.var 2) (.var 1))) rfl
  have hk_sub : ∀ a : Int, k - a = k + (-a) := fun _ => rfl
  have h0_eq : k + 0 = k := z_add_zero k
  have he_m3 : d3 (deltaBasis k) (k - 3) = 1 := by
    unfold d3
    rw [hk_shift 3 3, hk_shift 3 2, hk_shift 3 1, hk_sub 3]
    change deltaBasis k (k + 0) - 3 * deltaBasis k (k + (-1)) + 3 * deltaBasis k (k + (-2)) - deltaBasis k (k + (-3)) = 1
    rw [h0_eq, deltaBasis_self, deltaBasis_shift k (-1) rfl, deltaBasis_shift k (-2) rfl, deltaBasis_shift k (-3) rfl]
    rfl
  have he_m2 : d3 (deltaBasis k) (k - 2) = -3 := by
    unfold d3
    rw [hk_shift 2 3, hk_shift 2 2, hk_shift 2 1, hk_sub 2]
    change deltaBasis k (k + 1) - 3 * deltaBasis k (k + 0) + 3 * deltaBasis k (k + (-1)) - deltaBasis k (k + (-2)) = -3
    rw [h0_eq, deltaBasis_self, deltaBasis_shift k 1 rfl, deltaBasis_shift k (-1) rfl, deltaBasis_shift k (-2) rfl]
    rfl
  have he_m1 : d3 (deltaBasis k) (k - 1) = 3 := by
    unfold d3
    rw [hk_shift 1 3, hk_shift 1 2, hk_shift 1 1, hk_sub 1]
    change deltaBasis k (k + 2) - 3 * deltaBasis k (k + 1) + 3 * deltaBasis k (k + 0) - deltaBasis k (k + (-1)) = 3
    rw [h0_eq, deltaBasis_self, deltaBasis_shift k 2 rfl, deltaBasis_shift k 1 rfl, deltaBasis_shift k (-1) rfl]
    rfl
  have he_0 : d3 (deltaBasis k) k = -1 := by
    unfold d3
    rw [deltaBasis_self, deltaBasis_shift k 3 rfl, deltaBasis_shift k 2 rfl, deltaBasis_shift k 1 rfl]
    rfl
  rw [he_m3, he_m2, he_m1, he_0]
  unfold d3 d6
  rw [hk_shift 3 6, hk_shift 3 5, hk_shift 3 4, hk_shift 3 3, hk_shift 3 2, hk_shift 3 1]
  rw [hk_shift 2 3, hk_shift 2 2, hk_shift 2 1]
  rw [hk_shift 1 3, hk_shift 1 2, hk_shift 1 1]
  rw [hk_sub 3, hk_sub 2, hk_sub 1]
  change (u (k + 0) - 3 * u (k + (-1)) + 3 * u (k + (-2)) - u (k + (-3))) * 1
       + (u (k + 1) - 3 * u (k + 0) + 3 * u (k + (-1)) - u (k + (-2))) * (-3)
       + (u (k + 2) - 3 * u (k + 1) + 3 * u (k + 0) - u (k + (-1))) * 3
       + (u (k + 3) - 3 * u (k + 2) + 3 * u (k + 1) - u k) * (-1)
       = -(u (k + 3) - 6 * u (k + 2) + 15 * u (k + 1) - 20 * u (k + 0)
           + 15 * u (k + (-1)) - 6 * u (k + (-2)) + u (k + (-3)))
  rw [h0_eq, z_mul_one, z_mul_comm _ (-3), z_mul_comm _ 3, z_mul_comm _ (-1)]
  let env : Nat → Int := fun
    | 0 => u (k + 3) | 1 => u (k + 2) | 2 => u (k + 1) | 3 => u k
    | 4 => u (k + (-1)) | 5 => u (k + (-2)) | 6 => u (k + (-3)) | _ => 0
  exact z_lin_eq env
    (.add
      (.add
        (.add
          (.sub (.add (.sub (.var 3) (.scale 3 (.var 4))) (.scale 3 (.var 5))) (.var 6))
          (.scale (-3) (.sub (.add (.sub (.var 2) (.scale 3 (.var 3))) (.scale 3 (.var 4))) (.var 5))))
        (.scale 3 (.sub (.add (.sub (.var 1) (.scale 3 (.var 2))) (.scale 3 (.var 3))) (.var 4))))
      (.scale (-1) (.sub (.add (.sub (.var 0) (.scale 3 (.var 1))) (.scale 3 (.var 2))) (.var 3))))
    (.neg
      (.add (.sub (.add (.sub (.add (.sub (.var 0) (.scale 6 (.var 1))) (.scale 15 (.var 2)))
                              (.scale 20 (.var 3))) (.scale 15 (.var 4))) (.scale 6 (.var 5))) (.var 6)))
    rfl

/-- 8. Parseval White-Noise Obstruction for Proximal AdamW-Jerk vs Acc-Damp (cleared denominators):
    For any `p > 0` and `q > p` (`alpha = p / q in (0, 1)`), `(1 + alpha) / (1 + 3 * alpha) > (1 - alpha) / (1 + alpha)`. -/
theorem parseval_whitenoise_obstruction (p q : Int) (hp : 0 < p) (_hpq : p < q) :
    (q + p) * (q + p) > (q - p) * (q + 3 * p) := by
  have hl : (q + p) * (q + p) = q * q + 2 * (q * p) + p * p := by
    rw [z_add_mul, z_mul_add, z_mul_add, z_mul_comm p q]
    let env : Nat → Int := fun | 0 => q * q | 1 => q * p | 2 => p * p | _ => 0
    exact z_lin_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 1) (.var 2)))
      (.add (.add (.var 0) (.scale 2 (.var 1))) (.var 2))
      rfl
  have hr : (q - p) * (q + 3 * p) = q * q + 2 * (q * p) - 3 * (p * p) := by
    rw [z_sub_mul, z_mul_add, z_mul_add, z_mul_comm p q]
    have h3a : q * (3 * p) = 3 * (q * p) := by rw [← z_mul_assoc, z_mul_comm q 3, z_mul_assoc]
    have h3b : p * (3 * p) = 3 * (p * p) := by rw [← z_mul_assoc, z_mul_comm p 3, z_mul_assoc]
    rw [h3a, h3b]
    let env : Nat → Int := fun | 0 => q * q | 1 => q * p | 2 => p * p | _ => 0
    exact z_lin_eq env
      (.sub (.add (.var 0) (.scale 3 (.var 1))) (.add (.var 1) (.scale 3 (.var 2))))
      (.sub (.add (.var 0) (.scale 2 (.var 1))) (.scale 3 (.var 2)))
      rfl
  have hpos : 0 < p * p := z_mul_pos hp
  have hpos4 : 0 < 4 * (p * p) := by
    have h2 : 0 < p * p + p * p := z_pos_add_pos hpos hpos
    have h4 : 0 < (p * p + p * p) + (p * p + p * p) := z_pos_add_pos h2 h2
    have h4eq : 4 * (p * p) = (p * p + p * p) + (p * p + p * p) := by
      let env : Nat → Int := fun | 0 => p * p | _ => 0
      exact z_lin_eq env (.scale 4 (.var 0)) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) rfl
    rw [h4eq]
    exact h4
  have hgap : (q + p) * (q + p) = (q - p) * (q + 3 * p) + 4 * (p * p) := by
    rw [hl, hr]
    let env : Nat → Int := fun | 0 => q * q | 1 => q * p | 2 => p * p | _ => 0
    exact z_lin_eq env
      (.add (.add (.var 0) (.scale 2 (.var 1))) (.var 2))
      (.add (.sub (.add (.var 0) (.scale 2 (.var 1))) (.scale 3 (.var 2))) (.scale 4 (.var 2)))
      rfl
  change (q - p) * (q + 3 * p) < (q + p) * (q + p)
  rw [hgap]
  exact z_lt_add_pos ((q - p) * (q + 3 * p)) (4 * (p * p)) hpos4

end UniversalJerk
