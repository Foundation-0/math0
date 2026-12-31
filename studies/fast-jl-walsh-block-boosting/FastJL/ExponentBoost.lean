import Init

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace FastJL

/-! # Exact rational exponent-boosting trajectories for the fast-JL `V^T D V` iteration

The written proof boosts a submatrix bound `R_V(s) ≤ C (s/N)^a` by replacing
`V` with `V^T D V` (fresh sign matrix `D`).  Exact analysis of the pairing
estimate shows:

* the step is valid only while the input exponent satisfies `4a < 1`
  (the variance sum `∑_{j>s} j^{4a-2}` converges iff `a < 1/4`);
* the pairing bound is `(s/N)^{2a} · √log(9eN/s)`, so absorbing the logarithm
  into the exponent costs ANY fixed `δ > 0`: the exact step is
  `a ↦ 2a − δ`, and the written proof's factor `3/2` is the special case
  `δ = a/2`;
* the subgaussian assembly step needs the final exponent strictly above `1/4`.

This module formalizes both trajectories with exact rational arithmetic and
proves the iteration-count optimality theorem: no recurrence respecting the
strict doubling cap `a' < 2a` can cross `1/4` from `1/128` in five steps, while
the sharpened `δ = 1/4096` trajectory crosses it in exactly six (the written
`3/2` trajectory needs nine). -/

/-! ## 1. Baseline trajectory of the written proof: `a_{n+1} = (3/2) a_n` -/

def baseExp : Nat → Rat
  | 0 => 1/128
  | n+1 => (3/2 : Rat) * baseExp n

theorem baseExp_zero : baseExp 0 = 1/128 := rfl

theorem baseExp_succ (n : Nat) : baseExp (n + 1) = (3/2 : Rat) * baseExp n := rfl

theorem baseExp_pos (n : Nat) : 0 < baseExp n := by
  induction n with
  | zero => simp [baseExp]; grind
  | succ n ih => simp [baseExp]; grind

theorem baseExp_le_succ (n : Nat) : baseExp n ≤ baseExp (n + 1) := by
  simp [baseExp]
  have h := baseExp_pos n
  grind

theorem baseExp_monotone {n m : Nat} (h : n ≤ m) : baseExp n ≤ baseExp m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    grind
  | succ m ih =>
    by_cases hnm : n ≤ m
    · have h1 := ih hnm
      have h2 := baseExp_le_succ m
      grind
    · have hn : n = m + 1 := by omega
      subst hn
      grind

theorem baseExp_eighth : baseExp 8 = 6561/32768 := by
  simp [baseExp]; grind

theorem baseExp_ninth : baseExp 9 = 19683/65536 := by
  simp [baseExp]; grind

theorem baseExp_eighth_lt_quarter : baseExp 8 < 1/4 := by
  simp [baseExp]; grind

theorem baseExp_ninth_gt_quarter : baseExp 9 > 1/4 := by
  simp [baseExp]; grind

theorem baseExp_ninth_lt_half : baseExp 9 < 1/2 := by
  simp [baseExp]; grind

/-- 9 is the FIRST index whose exponent exceeds `1/4`; every earlier one stays
strictly below (this is exactly why the written proof stops at nine layers). -/
theorem baseExp_first_crossing (n : Nat) (hn : n < 9) : baseExp n < 1/4 := by
  have hle : baseExp n ≤ baseExp 8 := baseExp_monotone (by omega)
  have h8 : baseExp 8 < 1/4 := baseExp_eighth_lt_quarter
  grind

/-- Step-validity barrier: every input of the nine baseline steps satisfies
`4a < 1` (variance-sum convergence). -/
theorem baseExp_inputs_barrier (n : Nat) (hn : n < 9) : 4 * baseExp n < 1 := by
  have h := baseExp_first_crossing n hn
  grind

/-- The ninth output clears the subgaussian barrier `4a > 1`. -/
theorem baseExp_output_barrier : 1 < 4 * baseExp 9 := by
  simp [baseExp]; grind

/-! ## 2. Exact integer certificates (cross-multiplied form, `decide`-checked) -/

/-- Numerator of the baseline trajectory: `a_n = baseNum n / baseDen n`. -/
def baseNum (n : Nat) : Nat := 3 ^ n

/-- Denominator of the baseline trajectory. -/
def baseDen (n : Nat) : Nat := 2 ^ n * 128

theorem baseNumDen_ninth : baseNum 9 = 19683 ∧ baseDen 9 = 65536 := by decide

theorem baseNumDen_eighth : baseNum 8 = 6561 ∧ baseDen 8 = 32768 := by decide

/-- All nine step inputs satisfy `4 · 3^n < 2^n · 128`, i.e. `a_n < 1/4`. -/
theorem base_inputs_below_quarter : ∀ n : Fin 9, 4 * baseNum n.val < baseDen n.val := by decide

/-- The ninth output satisfies `2^9 · 128 < 4 · 3^9`, i.e. `a_9 > 1/4`. -/
theorem base_output_above_quarter : baseDen 9 < 4 * baseNum 9 := by decide

theorem base_eighth_below_quarter' : 4 * baseNum 8 < baseDen 8 := by decide

/-! ## 3. Sharpened trajectory: `a_{n+1} = 2 a_n − δ` with `δ = 1/4096` -/

/-- Sharpened step. The written proof absorbed the `√log` factor by giving up
`a/2` of exponent (factor `3/2`); exact analysis shows any fixed `δ > 0` works,
so the per-step cap is doubling minus `δ`. With `δ = 1/4096` six steps suffice. -/
def sharpExp : Nat → Rat
  | 0 => 1/128
  | n+1 => 2 * sharpExp n - 1/4096

theorem sharpExp_zero : sharpExp 0 = 1/128 := rfl

theorem sharpExp_succ (n : Nat) : sharpExp (n + 1) = 2 * sharpExp n - 1/4096 := rfl

theorem sharpExp_ge_base (n : Nat) : (1/128 : Rat) ≤ sharpExp n := by
  induction n with
  | zero => simp [sharpExp]
  | succ n ih =>
    simp [sharpExp]
    grind

theorem sharpExp_pos (n : Nat) : 0 < sharpExp n := by
  have h := sharpExp_ge_base n
  grind

theorem sharpExp_le_succ (n : Nat) : sharpExp n ≤ sharpExp (n + 1) := by
  simp [sharpExp]
  have h := sharpExp_ge_base n
  grind

theorem sharpExp_monotone {n m : Nat} (h : n ≤ m) : sharpExp n ≤ sharpExp m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    grind
  | succ m ih =>
    by_cases hnm : n ≤ m
    · have h1 := ih hnm
      have h2 := sharpExp_le_succ m
      grind
    · have hn : n = m + 1 := by omega
      subst hn
      grind

theorem sharpExp_fifth : sharpExp 5 = 993/4096 := by
  simp [sharpExp]; grind

theorem sharpExp_sixth : sharpExp 6 = 1985/4096 := by
  simp [sharpExp]; grind

theorem sharpExp_fifth_lt_quarter : sharpExp 5 < 1/4 := by
  simp [sharpExp]; grind

theorem sharpExp_sixth_gt_quarter : sharpExp 6 > 1/4 := by
  simp [sharpExp]; grind

/-- The sixth output also respects the exact global wall `a < 1/2` (no
orthogonal matrix can beat exponent `1/2`; see `SubmatrixWall`). -/
theorem sharpExp_sixth_lt_half : sharpExp 6 < 1/2 := by
  simp [sharpExp]; grind

/-- All six step inputs stay strictly below the `4a < 1` barrier. -/
theorem sharpExp_inputs_barrier (n : Nat) (hn : n < 6) : 4 * sharpExp n < 1 := by
  have hle : sharpExp n ≤ sharpExp 5 := sharpExp_monotone (by omega)
  have h5 : sharpExp 5 < 1/4 := sharpExp_fifth_lt_quarter
  grind

/-- The sixth output clears the subgaussian barrier `4a > 1`. -/
theorem sharpExp_output_barrier : 1 < 4 * sharpExp 6 := by
  simp [sharpExp]; grind

/-! ## 4. Iteration-count optimality (exact barrier) -/

/-- Strict doubling cap: any integer recurrence with `A (n+1) < 2 · A n` starting
from `A 0 = c` satisfies `A 5 < 32 · c`. Since the cap `a' < 2a` is strict
(log-absorption needs a strictly smaller exponent), five iterations from
`1/128` can never reach `1/4`: scaled by 4096, `4 · A 5 < 4096`. -/
theorem five_steps_cap (A : Nat → Nat) (c : Nat) (h0 : A 0 = c) (hcap : ∀ n, A (n + 1) < 2 * A n) :
    A 5 < 32 * c := by
  have h1 := hcap 0
  have h2 := hcap 1
  have h3 := hcap 2
  have h4 := hcap 3
  have h5 := hcap 4
  simp at h1 h2 h3 h4 h5
  rw [h0] at h1
  omega

/-- With base `1/128` (scaled by 4096 to `A 0 = 32`), five steps stay below
`1/4` under ANY recurrence respecting the strict doubling cap. Hence at least
six iterations are necessary; `sharpExp` shows six are sufficient. -/
theorem five_steps_below_quarter (A : Nat → Nat) (h0 : A 0 = 32) (hcap : ∀ n, A (n + 1) < 2 * A n) :
    4 * A 5 < 4096 := by
  have h := five_steps_cap A 32 h0 hcap
  omega

/-- Summary: the written `3/2`-recurrence first crosses `1/4` at index 9, the
sharpened doubling-minus-`δ` recurrence at index 6, and five steps are
provably impossible for any recurrence under the strict doubling cap. -/
theorem iteration_count_summary :
    baseExp 8 < 1/4 ∧ baseExp 9 > 1/4 ∧ sharpExp 5 < 1/4 ∧ sharpExp 6 > 1/4 :=
  ⟨baseExp_eighth_lt_quarter, baseExp_ninth_gt_quarter,
    sharpExp_fifth_lt_quarter, sharpExp_sixth_gt_quarter⟩

/-! ## 5. Fixed points of the step maps -/

/-- The written step factor `3/2` has no nonzero fixed point; the constraint
boundary `1/4` is a barrier (variance-sum convergence), not a fixed point. -/
theorem step_factor_fixed_point (a : Rat) : (3/2 : Rat) * a = a ↔ a = 0 := by
  grind

/-- The sharpened step `2a − δ` has fixed point exactly `δ = 1/4096`, far below
the `1/4` barrier, so the trajectory crosses the barrier in finitely many steps. -/
theorem sharp_step_fixed_point (a : Rat) : 2 * a - 1/4096 = a ↔ a = 1/4096 := by
  grind

end FastJL
