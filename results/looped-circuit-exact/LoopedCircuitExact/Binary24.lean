/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import LoopedCircuitExact.Stencil

namespace LoopedCircuitExact
namespace Binary24

set_option maxHeartbeats 400000

theorem noTie (s : Nat) (lo : 3 ≤ s) (hi : s < 1388) : ties s = false := by
  have h := (Bool.and_eq_true_iff.mp (checked s lo (by omega))).2
  simpa [hi] using h

theorem noFour (s : Nat) (lo : 3 ≤ s) (hi : s < 1648) : allTie s = false := by
  by_cases h : s < 1388
  · have hn := noTie s lo h
    unfold ties at hn
    simp only [Bool.or_eq_false_iff] at hn
    simp [allTie, hn.1.1.1]
  have e := (Bool.and_eq_true_iff.mp (checked s lo hi)).2
  simpa [h] using e

/-- Differences from the target in order right, left, up, down. -/
def gaps (s : Nat) : List Int :=
  [score s (s-1) (s-1), score s (s-1) (s-3), score s (s-2) (s-2), score s s (s-2)].map
    fun n : Nat => (n : Int) - target s

/-- Verify the two dyadics by squaring their half-unit boundaries.
The exact coefficients are 200 sqrt(8) and 1/sqrt(8). -/
theorem coefficient_bounds :
    (2*4634095-1)^2 < 200^2*8*(2*8192)^2 ∧
    200^2*8*(2*8192)^2 < (2*4634095+1)^2 ∧
    8*(2*11863283-1)^2 < (2*33554432)^2 ∧
    (2*33554432)^2 < 8*(2*11863283+1)^2 := by decide

theorem spacing (x : Nat) (hx : 0 < x) :
    ulpUnits x ≤ x ∧ x < 2 * ulpUnits x := by
  refine ⟨Nat.log2_self_le (by omega), ?_⟩
  simpa [ulpUnits, Nat.pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n:=x))

theorem unit_onset (s : Nat) : 2^23 ≤ lift s s ↔ 2048 ≤ s := by
  unfold lift
  constructor
  · intro h
    by_cases hs : s ≤ 2047
    · have := Nat.mul_le_mul hs hs
      omega
    omega
  · intro hs
    have := Nat.mul_le_mul hs hs
    omega

/-- Ideal score in units of 100. -/
def ideal (s i j : Nat) : Int :=
  2 * ((s-1 : Nat) * (i : Int) + (s-2 : Nat) * (j : Int)) - (lift i j : Int)

/-- Every nonnegative integer below 2^24 survives a single rounding. -/
theorem exact_small (n : Nat) (h : n < 2^24) : rn n = n := by
  by_cases hn : n = 0
  · subst n
    decide
  have lt := (Nat.log2_lt hn).mpr h
  simp [rn, Nat.mod_one, show n.log2 - 23 = 0 by omega]

/-- Completing the square cancels the large position terms. -/
theorem ideal_distance (s i j : Nat) :
    ideal s i j = (lift (s-1) (s-2) : Int) -
      (((s-1 : Nat) - (i : Int))^2 + ((s-2 : Nat) - (j : Int))^2) := by
  simp only [ideal, lift, Int.natCast_add, Int.natCast_mul, Int.pow_succ,
    Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_comm (i : Int) ((s-1 : Nat) : Int),
    Int.mul_comm (j : Int) ((s-2 : Nat) : Int)]
  omega

end Binary24
open Binary24

/-- The first ties on the extrapolated left-head stencil. All score
differences are in units of 2^(-39). At 2049 the up neighbor beats the
target although it trails by 100 in exact arithmetic. -/
theorem parabolic_binary24_ulp_collapse :
    (lift 1388 1388 = 3853088 ∧ 4 * ulpUnits 3853088 = 2^23) ∧
    (lift 1648 1648 = 5431808 ∧ 2 * ulpUnits 5431808 = 2^23) ∧
    (lift 2049 2049 = 8396802 ∧ ulpUnits 8396802 = 2^23 ∧
      rn 8396802 = 8396802 ∧ rn 8396803 = 8396803) ∧
    (∀ s, 3 ≤ s → s < 1388 → ties s = false) ∧
    (∀ s, 3 ≤ s → s < 1648 → allTie s = false) ∧
    (ties 1388 = true ∧ gaps 1388 = [-32 * 2^39, -32 * 2^39, 0, 0]) ∧
    (allTie 1648 = true ∧ gaps 1648 = [0,0,0,0]) ∧
    (ideal 2049 2047 2047 + 1 = ideal 2049 2048 2047 ∧
      gaps 2049 = [0, -128 * 2^39, 64 * 2^39, -192 * 2^39]) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, noTie, noFour,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end LoopedCircuitExact
