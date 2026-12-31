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

/-- Tight integer-grid bound: starting from `A 0 = 32` with the strict doubling
cap `A (n+1) < 2 * A n` for `n < 5`, the exact maximum of `A 5` is `993`
(the greedy worst case is `32, 63, 125, 249, 497, 993`). -/
theorem five_step_grid_le_993 (A : Nat → Nat) (h0 : A 0 = 32) (hstep : ∀ n < 5, A (n + 1) < 2 * A n) :
    A 5 ≤ 993 := by
  have h1 : A 1 < 2 * A 0 := by simpa using hstep 0 (by omega)
  have h2 : A 2 < 2 * A 1 := by simpa using hstep 1 (by omega)
  have h3 : A 3 < 2 * A 2 := by simpa using hstep 2 (by omega)
  have h4 : A 4 < 2 * A 3 := by simpa using hstep 3 (by omega)
  have h5 : A 5 < 2 * A 4 := by simpa using hstep 4 (by omega)
  rw [h0] at h1
  omega

/-- For rational exponents, five strict sub-doubling steps starting at or below
`1/128` stay below `1/4`. For sequences
`p : Nat → Int`, `q : Nat → Nat` with positive denominators `q n > 0` for
`n ≤ 5`, starting exponent `a₀ = p₀/q₀ ≤ 1/128` (i.e. `128 * p 0 ≤ q 0`), and
strict sub-doubling `a_{n+1} < 2 a_n` (i.e. `p (n+1) * q n < 2 * p n * q (n+1)`)
for `n < 5`, the fifth exponent satisfies `a₅ < 1/4` (i.e. `4 * p 5 < q 5`). -/
theorem five_step_rat_wall (p : Nat → Int) (q : Nat → Nat)
    (hq : ∀ n ≤ 5, 0 < q n)
    (h0 : 128 * p 0 ≤ (q 0 : Int))
    (hstep : ∀ n < 5, p (n + 1) * (q n : Int) < 2 * p n * (q (n + 1) : Int)) :
    4 * p 5 < (q 5 : Int) := by
  have hqpos (n : Nat) (hn : n ≤ 5) : 0 < (q n : Int) := by exact_mod_cast hq n hn
  have hq0 := hqpos 0 (by omega)
  have hq1 := hqpos 1 (by omega)
  have hq2 := hqpos 2 (by omega)
  have hq3 := hqpos 3 (by omega)
  have hq4 := hqpos 4 (by omega)
  have hq5 := hqpos 5 (by omega)
  -- cancellation: if c > 0 and a*c < b*c then a < b
  have hcancel {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
    by_cases hle : a < b
    · exact hle
    · have hle' : b ≤ a := by omega
      have hle'' : b * c ≤ a * c := OrderedRing.mul_le_mul_of_nonneg_right hle' (by omega)
      omega
  -- key invariant proved by explicit unrolling for k = 1..5
  -- hk1: p 1 * q 0 < 2 * p 0 * q 1
  have hk1 : p 1 * (q 0 : Int) < (2 : Int) * p 0 * (q 1 : Int) := by
    have hs := hstep 0 (by omega)
    simpa using hs
  -- hk2: p 2 * q 0 < 4 * p 0 * q 2
  have hk2 : p 2 * (q 0 : Int) < (4 : Int) * p 0 * (q 2 : Int) := by
    have hs := hstep 1 (by omega)
    have hpos2 : 0 < 2 * (q 2 : Int) := OrderedRing.mul_pos (by omega) hq2
    have hA : p 2 * (q 1 : Int) * (q 0 : Int) < 2 * p 1 * (q 2 : Int) * (q 0 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hs hq0
      grind
    have hB : 2 * p 1 * (q 0 : Int) * (q 2 : Int) < (4 : Int) * p 0 * (q 1 : Int) * (q 2 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hk1 hpos2
      grind
    have hchain : p 2 * (q 1 : Int) * (q 0 : Int) < (4 : Int) * p 0 * (q 1 : Int) * (q 2 : Int) := by grind
    have hrearr : (p 2 * (q 0 : Int)) * (q 1 : Int) < ((4 : Int) * p 0 * (q 2 : Int)) * (q 1 : Int) := by grind
    exact hcancel hq1 hrearr
  -- hk3: p 3 * q 0 < 8 * p 0 * q 3
  have hk3 : p 3 * (q 0 : Int) < (8 : Int) * p 0 * (q 3 : Int) := by
    have hs := hstep 2 (by omega)
    have hpos2 : 0 < 2 * (q 3 : Int) := OrderedRing.mul_pos (by omega) hq3
    have hA : p 3 * (q 2 : Int) * (q 0 : Int) < 2 * p 2 * (q 3 : Int) * (q 0 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hs hq0
      grind
    have hB : 2 * p 2 * (q 0 : Int) * (q 3 : Int) < (8 : Int) * p 0 * (q 2 : Int) * (q 3 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hk2 hpos2
      grind
    have hchain : p 3 * (q 2 : Int) * (q 0 : Int) < (8 : Int) * p 0 * (q 2 : Int) * (q 3 : Int) := by grind
    have hrearr : (p 3 * (q 0 : Int)) * (q 2 : Int) < ((8 : Int) * p 0 * (q 3 : Int)) * (q 2 : Int) := by grind
    exact hcancel hq2 hrearr
  -- hk4: p 4 * q 0 < 16 * p 0 * q 4
  have hk4 : p 4 * (q 0 : Int) < (16 : Int) * p 0 * (q 4 : Int) := by
    have hs := hstep 3 (by omega)
    have hpos2 : 0 < 2 * (q 4 : Int) := OrderedRing.mul_pos (by omega) hq4
    have hA : p 4 * (q 3 : Int) * (q 0 : Int) < 2 * p 3 * (q 4 : Int) * (q 0 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hs hq0
      grind
    have hB : 2 * p 3 * (q 0 : Int) * (q 4 : Int) < (16 : Int) * p 0 * (q 3 : Int) * (q 4 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hk3 hpos2
      grind
    have hchain : p 4 * (q 3 : Int) * (q 0 : Int) < (16 : Int) * p 0 * (q 3 : Int) * (q 4 : Int) := by grind
    have hrearr : (p 4 * (q 0 : Int)) * (q 3 : Int) < ((16 : Int) * p 0 * (q 4 : Int)) * (q 3 : Int) := by grind
    exact hcancel hq3 hrearr
  -- hk5: p 5 * q 0 < 32 * p 0 * q 5
  have hk5 : p 5 * (q 0 : Int) < (32 : Int) * p 0 * (q 5 : Int) := by
    have hs := hstep 4 (by omega)
    have hpos2 : 0 < 2 * (q 5 : Int) := OrderedRing.mul_pos (by omega) hq5
    have hA : p 5 * (q 4 : Int) * (q 0 : Int) < 2 * p 4 * (q 5 : Int) * (q 0 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hs hq0
      grind
    have hB : 2 * p 4 * (q 0 : Int) * (q 5 : Int) < (32 : Int) * p 0 * (q 4 : Int) * (q 5 : Int) := by
      have := OrderedRing.mul_lt_mul_of_pos_right hk4 hpos2
      grind
    have hchain : p 5 * (q 4 : Int) * (q 0 : Int) < (32 : Int) * p 0 * (q 4 : Int) * (q 5 : Int) := by grind
    have hrearr : (p 5 * (q 0 : Int)) * (q 4 : Int) < ((32 : Int) * p 0 * (q 5 : Int)) * (q 4 : Int) := by grind
    exact hcancel hq4 hrearr
  -- use hk5: p 5 * q 0 < 32 * p 0 * q 5
  have h5 := hk5
  -- Now combine with h0: 128 * p 0 ≤ q 0 to get 4 * p 5 < q 5
  by_cases hp5 : p 5 ≤ 0
  · -- p 5 ≤ 0, so 4*p 5 ≤ 0 < q 5
    have : 4 * p 5 ≤ 0 := by omega
    omega
  · -- p 5 > 0
    have hp5pos : 0 < p 5 := by omega
    -- from h0: q 0 ≥ 128 * p 0, multiply by p 5 ≥ 0
    have hmul : p 5 * (q 0 : Int) ≥ 128 * p 0 * p 5 := by
      have := OrderedRing.mul_le_mul_of_nonneg_right h0 (by omega : 0 ≤ p 5)
      grind
    -- combine: 128*p0*p5 ≤ p5*q0 < 32*p0*q5
    have hcomb : 128 * p 0 * p 5 < 32 * p 0 * (q 5 : Int) := by grind
    by_cases hp0 : p 0 ≤ 0
    · -- p 0 ≤ 0: then RHS ≤ 0, so p5*q0 < 0, contradicting p5 > 0, q0 > 0
      have hnonpos : 32 * p 0 * (q 5 : Int) ≤ 0 := by
        have hp0q5 : p 0 * (q 5 : Int) ≤ 0 := by
          -- p0 ≤ 0, q5 ≥ 0 → p0*q5 ≤ 0
          have := OrderedRing.mul_le_mul_of_nonneg_left hp0 (by omega : 0 ≤ (q 5 : Int))
          grind
        -- multiply by 32 ≥ 0
        have := OrderedRing.mul_le_mul_of_nonneg_right hp0q5 (by omega : 0 ≤ (32 : Int))
        grind
      have hpos : 0 < p 5 * (q 0 : Int) := OrderedRing.mul_pos hp5pos hq0
      have hneg : p 5 * (q 0 : Int) < 0 := by grind
      omega
    · -- p 0 > 0: cancel 32*p0 from 128*p0*p5 < 32*p0*q5
      have hp0pos : 0 < p 0 := by omega
      have hpos : 0 < 32 * p 0 :=
        OrderedRing.mul_pos (by omega) hp0pos
      have hrearr : (4 * p 5) * (32 * p 0) < (q 5 : Int) * (32 * p 0) := by
        have hleft : (4 * p 5) * (32 * p 0) = 128 * p 0 * p 5 := by grind
        have hright : (q 5 : Int) * (32 * p 0) = 32 * p 0 * (q 5 : Int) := by grind
        rw [hleft, hright]
        exact hcomb
      exact hcancel hpos hrearr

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
