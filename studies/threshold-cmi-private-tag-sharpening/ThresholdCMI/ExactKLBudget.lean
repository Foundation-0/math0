import Init

/-!
# Exact Rational KL Budget

Pure-`Init` checks on literal rational candidate enclosures used in a proposed
CMI budget. The transcendental quantities themselves are not defined.

All bounds are explicit `mkRat` values; every inequality is proved by
`rw [Rat.lt_iff]; decide` (reduces to `Int` arithmetic).
Zero floats, no placeholders, no custom axioms, no native computation.
-/

namespace ThresholdCMI.ExactKLBudget

/-! ## Fundamental constant enclosures

The intended transcendental enclosure inequalities are external assumptions,
not proved here. The following theorems compare the rational endpoints
and check algebraic relations only.
-/

def ln2_lo : Rat := mkRat 2 3  -- 2/3 < ln 2  (midpoint rule on ∫₁² dt/t)
def ln2_hi : Rat := mkRat 3 4  -- ln 2 < 3/4  (trapezoid rule on ∫₁² dt/t)
def e_lo : Rat := mkRat 8 3  -- 8/3 < e  (series partial sum through k=3)
def e_hi : Rat := mkRat 11 4  -- e < 11/4  (series + geometric tail bound)
def sqrt2_lo : Rat := mkRat 7 5  -- 7/5 < √2  since (7/5)² = 49/25 < 2
def sqrt2_hi : Rat := mkRat 10 7  -- √2 < 10/7  since (10/7)² = 100/49 > 2
def fr2_lo : Rat := mkRat 7 6  -- 7/6 < 2^{1/4}  since (7/6)⁴ = 2401/1296 < 2
def fr2_hi : Rat := mkRat 6 5  -- 2^{1/4} < 6/5  since (6/5)⁴ = 1296/625 > 2
def ln1ps2_lo : Rat := mkRat 5 6  -- 5/6 < ln(1+√2)
def ln1ps2_hi : Rat := mkRat 27 28  -- ln(1+√2) < 27/28

/-! ## Derived enclosures -/

def eta_lo : Rat := mkRat 1 7  -- η = 1-2^{-1/4} > 1/7
def eta_hi : Rat := mkRat 1 6  -- η < 1/6
def omh_lo : Rat := mkRat 2 7  -- 1-2^{-1/2} > 2/7
def omh_hi : Rat := mkRat 3 10  -- 1-2^{-1/2} < 3/10

def cs_used_lo : Rat := mkRat 36 1  -- CS_used = r²/(r-1)² ≥ 36  (at r=6/5)
def cs_used_hi : Rat := mkRat 49 1  -- CS_used ≤ 49  (at r=7/6)
def cs_tight_lo : Rat := mkRat 11 1  -- CS_tight = (r+1)/(r-1) ≥ 11  (at r=6/5)
def cs_tight_hi : Rat := mkRat 13 1  -- CS_tight ≤ 13  (at r=7/6)

/-! ## Loose bounds used in the written proof -/

def ln2_loose_hi : Rat := mkRat 1 1  -- ln 2 < 1
def e_loose_hi : Rat := mkRat 3 1  -- e < 3
def eta_loose_lo : Rat := mkRat 1 8  -- η > 1/8
def omh_loose_lo : Rat := mkRat 1 4  -- 1-2^{-1/2} > 1/4
def ln1ps2_loose_hi : Rat := mkRat 3 2  -- ln(1+√2) < 3/2

/-! ## Rational endpoint comparisons (all by `decide`) -/

theorem ln2_lo_lt_hi : mkRat 2 3 < mkRat 3 4 := by
  rw [Rat.lt_iff]
  decide
theorem e_lo_lt_hi : mkRat 8 3 < mkRat 11 4 := by
  rw [Rat.lt_iff]
  decide
theorem sqrt2_lo_lt_hi : mkRat 7 5 < mkRat 10 7 := by
  rw [Rat.lt_iff]
  decide
theorem fr2_lo_lt_hi : mkRat 7 6 < mkRat 6 5 := by
  rw [Rat.lt_iff]
  decide
theorem ln1ps2_lo_lt_hi : mkRat 5 6 < mkRat 27 28 := by
  rw [Rat.lt_iff]
  decide
theorem eta_lo_lt_hi : mkRat 1 7 < mkRat 1 6 := by
  rw [Rat.lt_iff]
  decide
theorem omh_lo_lt_hi : mkRat 2 7 < mkRat 3 10 := by
  rw [Rat.lt_iff]
  decide
theorem cs_used_lo_lt_hi : mkRat 36 1 < mkRat 49 1 := by
  rw [Rat.lt_iff]
  decide
theorem cs_tight_lo_lt_hi : mkRat 11 1 < mkRat 13 1 := by
  rw [Rat.lt_iff]
  decide

/-- The tight geometric CS constant is strictly smaller than the used one. -/
theorem cs_tight_lt_cs_used : mkRat 13 1 < mkRat 36 1 := by
  rw [Rat.lt_iff]
  decide

/-! ## Algebraic certification of algebraic-number enclosures -/

theorem sqrt2_lo_sq_lt_two : mkRat 49 25 < mkRat 2 1 := by
  rw [Rat.lt_iff]
  decide  -- (7/5)² = 49/25 < 2
theorem two_lt_sqrt2_hi_sq : mkRat 2 1 < mkRat 100 49 := by
  rw [Rat.lt_iff]
  decide  -- 2 < (10/7)² = 100/49
theorem fr2_lo_pow4_lt_two : mkRat 2401 1296 < mkRat 2 1 := by
  rw [Rat.lt_iff]
  decide  -- (7/6)⁴ = 2401/1296 < 2
theorem two_lt_fr2_hi_pow4 : mkRat 2 1 < mkRat 1296 625 := by
  rw [Rat.lt_iff]
  decide  -- 2 < (6/5)⁴ = 1296/625

/-! ## Fine-grained √2 algebraic brackets (exact, no transcendental hypotheses) -/

theorem sqrt2_fine_lower : (mkRat 1414213 1000000) ^ 2 < mkRat 2 1 := by
  rw [Rat.lt_iff]
  decide
theorem sqrt2_fine_upper : mkRat 2 1 < (mkRat 1414214 1000000) ^ 2 := by
  rw [Rat.lt_iff]
  decide

/-! ## Positivity of key bounds -/

theorem ln2_lo_pos : mkRat 0 1 < mkRat 2 3 := by
  rw [Rat.lt_iff]
  decide
theorem e_lo_pos : mkRat 0 1 < mkRat 8 3 := by
  rw [Rat.lt_iff]
  decide
theorem eta_lo_pos : mkRat 0 1 < mkRat 1 7 := by
  rw [Rat.lt_iff]
  decide
theorem omh_lo_pos : mkRat 0 1 < mkRat 2 7 := by
  rw [Rat.lt_iff]
  decide
theorem ln1ps2_lo_pos : mkRat 0 1 < mkRat 5 6 := by
  rw [Rat.lt_iff]
  decide

/-! ## Loose bounds are indeed looser -/

theorem ln2_lt_loose : mkRat 3 4 < mkRat 1 1 := by
  rw [Rat.lt_iff]
  decide
theorem e_lt_loose : mkRat 11 4 < mkRat 3 1 := by
  rw [Rat.lt_iff]
  decide
theorem eta_loose_lt_eta : mkRat 1 8 < mkRat 1 7 := by
  rw [Rat.lt_iff]
  decide
theorem omh_loose_lt_omh : mkRat 1 4 < mkRat 2 7 := by
  rw [Rat.lt_iff]
  decide
theorem ln1ps2_lt_loose : mkRat 27 28 < mkRat 3 2 := by
  rw [Rat.lt_iff]
  decide

end ThresholdCMI.ExactKLBudget
