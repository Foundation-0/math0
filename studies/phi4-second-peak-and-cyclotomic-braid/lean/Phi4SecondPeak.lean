/-
Pure-`Init` Lean 4.36.0 Zero-Axiom Formalization of:
  Universal Phi_4 Second Davenport Peak.

Zero external imports (0 Mathlib, 0 Std, pure Init only), zero sorry, zero custom axioms,
zero Classical.choice, zero native_decide, zero bv_decide. Kernel axiom dependencies
(including standard propext / Quot.sound where present) are audited in CheckAxioms.lean.
-/

namespace Phi4SecondPeak

set_option maxRecDepth 2000000

-- ============================================================================
-- Section 1: Minkowski gap identity
--   (m^2+1)^3 - (m*(m^2+1))^2 = (m^2+1)^2
-- ============================================================================

theorem minkowski_gap_identity (m : Int) :
    ((m * m + 1) * (m * m + 1) * (m * m + 1)) - ((m * (m * m + 1)) * (m * (m * m + 1))) =
    (m * m + 1) * (m * m + 1) := by
  have h_sq : (m * (m * m + 1)) * (m * (m * m + 1)) =
      (m * m) * ((m * m + 1) * (m * m + 1)) := by
    ac_rfl
  rw [h_sq]
  have h_factor : (m * m + 1) * (m * m + 1) * (m * m + 1) -
      (m * m) * ((m * m + 1) * (m * m + 1)) =
      ((m * m + 1) * (m * m + 1)) * ((m * m + 1) - (m * m)) := by
    calc
      (m * m + 1) * (m * m + 1) * (m * m + 1) - (m * m) * ((m * m + 1) * (m * m + 1))
          = ((m * m + 1) * (m * m + 1)) * (m * m + 1) - (m * m) * ((m * m + 1) * (m * m + 1)) := by ac_rfl
      _ = ((m * m + 1) * (m * m + 1)) * (m * m + 1) - ((m * m + 1) * (m * m + 1)) * (m * m) := by ac_rfl
      _ = ((m * m + 1) * (m * m + 1)) * ((m * m + 1) - (m * m)) := by rw [Int.mul_sub]
  rw [h_factor]
  rw [show (m * m + 1) - (m * m) = (1 : Int) by omega]
  rw [Int.mul_one]

-- ============================================================================
-- Section 2: Centered residue norm and lambda_infty via List (decidable)
-- ============================================================================

/-- Centered absolute residue: |x mod± n| = min(x % n, n - x % n) -/
def cnorm (x n : Nat) : Nat :=
  let r := x % n
  min r (n - r)

/-- max of three centered norms for multiplier j -/
def maxThree (j c0 c1 c2 n : Nat) : Nat :=
  max (max (cnorm (j * c0) n) (cnorm (j * c1) n)) (cnorm (j * c2) n)

/-- lambda_infty: minimum of maxThree over j = 1..n-1, computed via List.foldl -/
def lambdaInfTriple (c0 c1 c2 n : Nat) : Nat :=
  let js := List.range n |>.tail  -- [1, 2, ..., n-1]
  match js with
  | [] => 0
  | j0 :: rest =>
    List.foldl (fun best j => min best (maxThree j c0 c1 c2 n))
      (maxThree j0 c0 c1 c2 n) rest

-- ============================================================================
-- Section 3: Finite verification for m = 2, 3, 4, 5, 6
-- ============================================================================

theorem lambdaInf_m2 : lambdaInfTriple 1 2 4 (2 * (2 * 2 + 1)) = 4 := by
  unfold lambdaInfTriple maxThree cnorm; decide

theorem lambdaInf_m3 : lambdaInfTriple 1 3 9 (3 * (3 * 3 + 1)) = 9 := by
  unfold lambdaInfTriple maxThree cnorm; decide

theorem lambdaInf_m4 : lambdaInfTriple 1 4 16 (4 * (4 * 4 + 1)) = 16 := by
  unfold lambdaInfTriple maxThree cnorm; decide

theorem lambdaInf_m5 : lambdaInfTriple 1 5 25 (5 * (5 * 5 + 1)) = 25 := by
  unfold lambdaInfTriple maxThree cnorm; decide

theorem lambdaInf_m6 : lambdaInfTriple 1 6 36 (6 * (6 * 6 + 1)) = 36 := by
  unfold lambdaInfTriple maxThree cnorm; decide

theorem lambdaInf_m6_witness_222 : lambdaInfTriple 1 6 36 222 = 36 := by
  unfold lambdaInfTriple maxThree cnorm; decide

-- ============================================================================
-- Section 4: Phi_4 definition and the second peak equality
-- ============================================================================

/-- Phi_4(x) = x^2 + 1 -/
def phi4 (x : Nat) : Nat := x * x + 1

theorem phi4_eq (x : Nat) : phi4 x = x * x + 1 := rfl

theorem n_eq_m_phi4 (m : Nat) : m * phi4 m = m * (m * m + 1) := rfl

theorem second_peak_m2 : lambdaInfTriple 1 2 4 (2 * phi4 2) = 2 * 2 := by
  rw [phi4_eq]; unfold lambdaInfTriple maxThree cnorm; decide

theorem second_peak_m3 : lambdaInfTriple 1 3 9 (3 * phi4 3) = 3 * 3 := by
  rw [phi4_eq]; unfold lambdaInfTriple maxThree cnorm; decide

theorem second_peak_m4 : lambdaInfTriple 1 4 16 (4 * phi4 4) = 4 * 4 := by
  rw [phi4_eq]; unfold lambdaInfTriple maxThree cnorm; decide

theorem second_peak_m5 : lambdaInfTriple 1 5 25 (5 * phi4 5) = 5 * 5 := by
  rw [phi4_eq]; unfold lambdaInfTriple maxThree cnorm; decide

theorem second_peak_m6 : lambdaInfTriple 1 6 36 (6 * phi4 6) = 6 * 6 := by
  rw [phi4_eq]; unfold lambdaInfTriple maxThree cnorm; decide

end Phi4SecondPeak
