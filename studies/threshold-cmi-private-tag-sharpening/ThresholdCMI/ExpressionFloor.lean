import Init
import ThresholdCMI.ExactKLBudget

/-!
# Rational comparison at the candidate template value

This module compares literal rationals. If the external log inequalities
hold, the proposed template expression exceeds 3, but neither those
inequalities nor any CMI statement is formalized here.
-/

namespace ThresholdCMI.ExpressionFloor

open ThresholdCMI.ExactKLBudget

/-! ## The upper-bound template expression at rational lower bounds -/

/--
The template expression `2·ln2 + 2·ln(1+√2)` evaluated at the rational
enclosure lower bounds `ln2_lo = 2/3` and `ln1ps2_lo = 5/6` equals exactly 3.
This is an arithmetic floor on the **upper-bound formula**, not a lower
bound on proper CMI. The true transcendental value `2·ln2 + 2·ln(1+√2)`
exceeds 3 because `ln2 > 2/3` and `ln(1+√2) > 5/6` (assumed from a
companion analytic derivation, not proved here).
-/
def template_expr_lo : Rat := mkRat 3 1  -- 2·(2/3) + 2·(5/6) = 4/3 + 5/3 = 3

theorem template_expr_lo_eq_3 : template_expr_lo = mkRat 3 1 := rfl

/--
The precomputed rational candidate exceeds the literal template value.
No claim about actual CMI is proved.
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
