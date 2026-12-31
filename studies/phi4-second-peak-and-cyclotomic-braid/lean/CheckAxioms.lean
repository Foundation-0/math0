/-
Pure-`Init` Lean 4.36.0 Zero-Axiom Audit.

Prints kernel axiom dependencies for all 34 public theorems in the three modules.
No sorry, no custom axioms, no Classical.choice, no native_decide; any standard
propext / Quot.sound dependencies are recorded explicitly in the audit output.

Zero external imports (0 Mathlib, 0 Std, pure Init only).
-/

import Phi4SecondPeak
import AllRankCrtLift
import CyclotomicBraidAndHenriksson

-- Phi4SecondPeak axioms
#print axioms Phi4SecondPeak.minkowski_gap_identity
#print axioms Phi4SecondPeak.lambdaInf_m2
#print axioms Phi4SecondPeak.lambdaInf_m3
#print axioms Phi4SecondPeak.lambdaInf_m4
#print axioms Phi4SecondPeak.lambdaInf_m5
#print axioms Phi4SecondPeak.lambdaInf_m6
#print axioms Phi4SecondPeak.lambdaInf_m6_witness_222
#print axioms Phi4SecondPeak.second_peak_m2
#print axioms Phi4SecondPeak.second_peak_m3
#print axioms Phi4SecondPeak.second_peak_m4
#print axioms Phi4SecondPeak.second_peak_m5
#print axioms Phi4SecondPeak.second_peak_m6
#print axioms Phi4SecondPeak.phi4_eq
#print axioms Phi4SecondPeak.n_eq_m_phi4

-- AllRankCrtLift axioms
#print axioms AllRankCrtLift.powNat_zero
#print axioms AllRankCrtLift.powNat_succ
#print axioms AllRankCrtLift.dichotomy_R2_m2_k1
#print axioms AllRankCrtLift.dichotomy_R2_m2_k2
#print axioms AllRankCrtLift.dichotomy_R2_m3_k1
#print axioms AllRankCrtLift.dichotomy_R2_m3_k2
#print axioms AllRankCrtLift.dichotomy_R3_m2_k1_lt
#print axioms AllRankCrtLift.dichotomy_R3_m2_k2
#print axioms AllRankCrtLift.dichotomy_R3_m2_k3
#print axioms AllRankCrtLift.first_break_R2_m2
#print axioms AllRankCrtLift.first_break_R3_m2

-- CyclotomicBraidAndHenriksson axioms
#print axioms CyclotomicBraidAndHenriksson.phi6Int_eq
#print axioms CyclotomicBraidAndHenriksson.cube_plus_one_eq_succ_mul_phi6_int
#print axioms CyclotomicBraidAndHenriksson.double_cube_plus_one_eq_int
#print axioms CyclotomicBraidAndHenriksson.four_phi6_eq_int
#print axioms CyclotomicBraidAndHenriksson.phi6_double_eq_int
#print axioms CyclotomicBraidAndHenriksson.common_divisor_dvd_seven
#print axioms CyclotomicBraidAndHenriksson.gcd_phi6_law_finite
#print axioms CyclotomicBraidAndHenriksson.henriksson_discriminant_identity
#print axioms CyclotomicBraidAndHenriksson.henriksson_boundary_homogeneous
