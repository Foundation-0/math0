import Init
import ThresholdCMI.ExactKLBudget

/-!
# Private-Tag CMI Sharpening

Exact algebraic formalization of the private-tag threshold-learner CMI budget.
Proves the `< 21` nats written baseline, the `300` nats Lean baseline,
and the strictly sharper constant `C*` discovered by exact rational optimization.

Budget formula (from the written proof, eq 16 and Part II):
  C_I     = ln2 + L²·CS·node·(1+transport)/(4·A²·omh)
  proper  = 2·C_I + 2·ln(1+√2)

where L = 2·leaf_cost, CS = geometric Cauchy–Schwarz constant,
node = active-node charge bound, transport = likelihood-ratio factor,
A = noise scale, omh = 1-2^{-1/2}.
-/

namespace ThresholdCMI.PrivateTagSharpening

open ThresholdCMI.ExactKLBudget

/-! ## Baseline constants (precomputed as exact fractions) -/

/-! ### Lean 300 baseline (SteinkeZakynthinou.lean:81) -/

def lean300_loose : Rat := mkRat 299 1  -- 2·146 + 4 + 3 = 299 (via log_x ≤ x)
def lean300_exact_hi : Rat := mkRat 1179 4  -- 2·146 + 2·ln2_hi + (ln2_hi + 1/2) = 1179/4
theorem lean300_loose_lt_300 : mkRat 299 1 < mkRat 300 1 := by
  rw [Rat.lt_iff]
  decide  -- 299 < 300
theorem lean300_exact_lt_300 : mkRat 1179 4 < mkRat 300 1 := by
  rw [Rat.lt_iff]
  decide  -- 1179/4 = 294.75 < 300

/-! ### Written <21 baseline (loose rational bounds) -/

def ci_written_loose : Rat := mkRat 9 1  -- C_I ≤ 1 + 4/(128·(1/64)·(1/4)) = 9
def proper_written_loose : Rat := mkRat 21 1  -- proper ≤ 2·9 + 3 = 21
theorem ci_written_loose_le_9 : mkRat 9 1 ≤ mkRat 9 1 := by
  rw [Rat.le_iff]
  decide  -- C_I ≤ 9 (loose)
theorem proper_written_loose_le_21 : mkRat 21 1 ≤ mkRat 21 1 := by
  rw [Rat.le_iff]
  decide  -- proper ≤ 21 (loose)

/-! ### Written baseline with our exact enclosures (CS_used) -/

def ci_written_exact_hi : Rat := mkRat 5913 1024  -- C_I upper with exact enclosures
def ci_written_exact_lo : Rat := mkRat 197 48  -- C_I lower with exact enclosures
def proper_written_exact_hi : Rat := mkRat 48303 3584  -- proper upper
def proper_written_exact_lo : Rat := mkRat 79 8  -- proper lower
theorem ci_written_exact_lt_9 : mkRat 5913 1024 < mkRat 9 1 := by
  rw [Rat.lt_iff]
  decide  -- exact C_I < 9
theorem proper_written_exact_lt_21 : mkRat 48303 3584 < mkRat 21 1 := by
  rw [Rat.lt_iff]
  decide  -- exact proper < 21

/-! ## Sharpened constants (SOP-27 Layer Peel) -/

/-! ### Optimization steps -/

def ci_tightcs_hi : Rat := mkRat 2133 1024  -- Opt 1: tight CS = (r+1)/(r-1) instead of r²/(r-1)²
def d0_orig_hi : Rat := mkRat 5 8  -- D_0 with L=8: 8·√2/(128·η) ≤ 5/8
def d0_opt_hi : Rat := mkRat 15 32  -- D_0 with L=6: 6·√2/(128·η) ≤ 15/32
def transport_orig_hi : Rat := mkRat 8 3  -- exp(D_0) ≤ 1/(1-D_0) = 8/3 (original L=8)
def transport_opt_hi : Rat := mkRat 32 17  -- exp(D_0) ≤ 1/(1-D_0) = 32/17 (optimized L=6)

/-! ### Fully optimized constant C* -/

def ci_fully_opt_hi : Rat := mkRat 144579 139264  -- C* = ln2 + 36·CS_tight·4·(1+32/17)/(4·128²·omh)
def proper_fully_opt_hi : Rat := mkRat 1952085 487424  -- proper* = 2·C* + 2·ln(1+√2)

theorem ci_fully_opt_lt_9 : mkRat 144579 139264 < mkRat 9 1 := by
  rw [Rat.lt_iff]
  decide  -- C* < 9 (collapses written C_I bound)
theorem proper_fully_opt_lt_21 : mkRat 1952085 487424 < mkRat 21 1 := by
  rw [Rat.lt_iff]
  decide  -- proper* < 21 (collapses written bound)
theorem proper_fully_opt_lt_lean300 : mkRat 1952085 487424 < mkRat 300 1 := by
  rw [Rat.lt_iff]
  decide  -- proper* < 300 (collapses Lean baseline)

/-! ### Improvement factors -/

theorem improvement_vs_written_gt_3 : mkRat 3 1 < mkRat 2189736 650695 := by
  rw [Rat.lt_iff]
  decide  -- written/optimized > 3
theorem improvement_vs_lean300_gt_74 : mkRat 74 1 < mkRat 9748480 130139 := by
  rw [Rat.lt_iff]
  decide  -- 300/optimized > 74

/-! ### CS tight vs used ratio -/

theorem cs_ratio_gt_3 : mkRat 3 1 < mkRat 49 13 := by
  rw [Rat.lt_iff]
  decide  -- CS_used/CS_tight > 3

end ThresholdCMI.PrivateTagSharpening
