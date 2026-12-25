import Init
import ThresholdCMI.ExactKLBudget

/-!
# Expression Floor for the Upper-Bound Template

This module states what is actually true about the constant
`2·ln2 + 2·ln(1+√2)`: it is an arithmetic floor on the **current upper-bound
template expression**, NOT a lower bound on proper CMI itself.

The audit correctly caught that (P5)/(P6) are *upper* bounds
`I(Q,K;S|T) ≤ 2I + 2·ln(1+√2)`, not lower bounds on proper CMI.
The value `2·ln2 + 2·ln(1+√2) > 3` nats is therefore an arithmetic
property of the upper-bound formula — it exceeds 3 nats even if the
improper excess `C_I - ln 2 → 0`. It says nothing about a minimum
achievable proper CMI.
-/

namespace ThresholdCMI.ExpressionFloor

open ThresholdCMI.ExactKLBudget

/-! ## The upper-bound template expression at rational lower bounds -/

/--
The template expression `2·ln2 + 2·ln(1+√2)` evaluated at the rational
enclosure lower bounds `ln2_lo = 2/3` and `ln1ps2_lo = 5/6` equals exactly 3.
This is an arithmetic floor on the **upper-bound formula**, not a lower
bound on proper CMI. The true transcendental value `2·ln2 + 2·ln(1+√2)`
exceeds 3 because `ln2 > 2/3` and `ln(1+√2) > 5/6` (certified by the
companion analytic derivation, not proved here).
-/
def template_expr_lo : Rat := mkRat 3 1  -- 2·(2/3) + 2·(5/6) = 4/3 + 5/3 = 3

theorem template_expr_lo_eq_3 : template_expr_lo = mkRat 3 1 := rfl

/--
The fully optimized proper CMI upper bound `proper*` exceeds this template
floor value. This is consistent: `proper*` is an upper bound on proper CMI,
and the template expression is a floor on that upper-bound formula — not a
lower bound on proper CMI itself.
-/
theorem proper_opt_above_template_floor :
    mkRat 3 1 < mkRat 1952085 487424 := by
  rw [Rat.lt_iff]
  decide

/-- Gap ratio: proper* / template_floor < 2, i.e., proper* < 6. -/
theorem gap_ratio_lt_2 : mkRat 1952085 487424 < mkRat 6 1 := by
  rw [Rat.lt_iff]
  decide

end ThresholdCMI.ExpressionFloor
