/-
Pure-`Init` Lean 4.36.0 Zero-Axiom Formalization of:
  1. Phi_6 Cyclotomic Braid: for all m,
       m^3 + 1 = (m+1) * Phi_6(m)          where Phi_6(x) = x^2 - x + 1
       (2m)^3 + 1 = (2m+1) * Phi_6(2m)
       4 * Phi_6(m) = (2m-3)(2m+1) + 7
       Phi_6(2m) = 4*Phi_6(m) + 2m - 3
     Key GCD lemma: any common divisor of Phi_6(m) and Phi_6(2m) divides 7.
     Finite GCD law verification for all residues modulo 7.
  2. Henriksson Discriminant Degeneration for P_t(X) = 1 - tX + tX^24 - X^25:
       (23t^2 + 25)^2 - 2300 t^2 = (23t^2 - 25)^2
     and the exact rational boundary factorization at t = 25/23.

Zero external imports (0 Mathlib, 0 Std, pure Init only), zero sorry, zero custom axioms,
zero Classical.choice, zero native_decide, zero bv_decide. Kernel axiom dependencies
(including standard propext / Quot.sound where present) are audited in CheckAxioms.lean.
-/

namespace CyclotomicBraidAndHenriksson

-- ============================================================================
-- Section 0: Helper lemmas for Int ring normalization (Pure-Init style)
-- ============================================================================

-- Expand (x+1)*(x^2 - x + 1) = x^3 + 1
private theorem expand_succ_mul_phi6 (x : Int) : (x + 1) * (x * x - x + 1) = x * x * x + 1 := by
  have hsub : x * x - x + 1 = (x * x) + (-x) + 1 := by rw [Int.sub_eq_add_neg]
  rw [hsub]
  rw [Int.mul_add (x+1) ((x*x) + (-x)) 1]
  rw [Int.mul_add (x+1) (x*x) (-x)]
  rw [Int.add_mul x 1 (x*x), Int.add_mul x 1 (-x), Int.mul_one (x+1)]
  rw [Int.one_mul (x*x), Int.one_mul (-x)]
  rw [← Int.mul_assoc x x x]
  rw [Int.mul_neg x x]
  calc
    (((x * x) * x + x * x) + (-(x * x) + (-x))) + (x + 1)
        = ((x * x) * x + x * x + (-(x * x)) + (-x)) + (x + 1) := by ac_rfl
    _ = (x * x) * x + x * x + (-(x * x)) + (-x) + x + 1 := by ac_rfl
    _ = (x * x) * x + (x * x + (-(x * x)) + ((-x) + x)) + 1 := by ac_rfl
    _ = (x * x) * x + (0 + 0) + 1 := by rw [Int.add_right_neg (x*x), Int.add_left_neg x]
    _ = (x * x) * x + 0 + 1 := by rw [Int.add_zero]
    _ = (x * x) * x + 1 := by rw [Int.add_zero]
    _ = x * x * x + 1 := by rw [Int.mul_assoc]

-- ============================================================================
-- Section 1: Phi_6 definition and basic factorization identities
-- ============================================================================

/-- The 6th cyclotomic polynomial evaluated at x: Phi_6(x) = x^2 - x + 1 (Nat version) -/
def phi6 (x : Nat) : Nat := x * x - x + 1

/-- Phi_6 evaluated at an Int (for algebraic identities with subtraction) -/
def phi6Int (x : Int) : Int := x * x - x + 1

theorem phi6Int_eq (x : Int) : phi6Int x = x * x - x + 1 := rfl

-- ----------------------------------------------------------------------------
-- 1.1  m^3 + 1 = (m+1) * Phi_6(m)   for all m : Int
-- ----------------------------------------------------------------------------

theorem cube_plus_one_eq_succ_mul_phi6_int (m : Int) :
    m * m * m + 1 = (m + 1) * phi6Int m := by
  rw [phi6Int_eq]
  rw [expand_succ_mul_phi6 m]

-- ----------------------------------------------------------------------------
-- 1.2  (2m)^3 + 1 = (2m+1) * Phi_6(2m)   for all m : Int
-- ----------------------------------------------------------------------------

theorem double_cube_plus_one_eq_int (m : Int) :
    (2 * m) * (2 * m) * (2 * m) + 1 = (2 * m + 1) * phi6Int (2 * m) := by
  rw [phi6Int_eq]
  rw [expand_succ_mul_phi6 (2 * m)]

-- ----------------------------------------------------------------------------
-- 1.3  4 * Phi_6(m) = (2m-3)(2m+1) + 7   for all m : Int
-- ----------------------------------------------------------------------------

theorem four_phi6_eq_int (m : Int) :
    4 * phi6Int m = ((2 * m - 3) * (2 * m + 1)) + 7 := by
  rw [phi6Int_eq]
  have hL : m * m - m + 1 = (m * m) + (-m) + 1 := by rw [Int.sub_eq_add_neg]
  have hR1 : 2 * m - 3 = (2 * m) + (-3) := by rw [Int.sub_eq_add_neg]
  rw [hL, hR1]
  rw [Int.mul_add 4 ((m*m) + (-m)) 1, Int.mul_add 4 (m*m) (-m)]
  rw [show (4 : Int) * (-m) = (-4 : Int) * m by
    calc
      (4 : Int) * (-m) = -((4 : Int) * m) := by rw [Int.mul_neg]
      _ = (-4 : Int) * m := by rw [Int.neg_mul]
  ]
  rw [show (4 : Int) * 1 = (4 : Int) by decide]
  rw [Int.add_mul (2*m) (-3) (2*m + 1)]
  rw [Int.mul_add (2*m) (2*m) 1, Int.mul_add (-3) (2*m) 1]
  rw [Int.mul_one (2*m), Int.mul_one (-3)]
  have h_sq : (2 * m) * (2 * m) = 4 * (m * m) := by
    calc
      (2 * m) * (2 * m) = ((2 : Int) * m) * ((2 : Int) * m) := rfl
      _ = ((2 : Int) * (2 : Int)) * (m * m) := by ac_rfl
      _ = (4 : Int) * (m * m) := by rw [show (2:Int)*(2:Int) = (4:Int) by decide]
  rw [h_sq]
  have h_neg3 : (-3 : Int) * (2 * m) = (-6 : Int) * m := by
    calc
      (-3 : Int) * (2 * m) = ((-3 : Int) * (2 : Int)) * m := by ac_rfl
      _ = (-6 : Int) * m := by rw [show (-3:Int)*(2:Int) = (-6:Int) by decide]
  rw [h_neg3]
  calc
    4 * (m * m) + ((-4 : Int) * m) + 4
        = 4 * (m * m) + (((2 : Int) * m + (-6 : Int) * m)) + ((-3 : Int) + 7) := by
      rw [show (2 : Int) * m + (-6 : Int) * m = (-4 : Int) * m by
        calc
          (2 : Int) * m + (-6 : Int) * m = ((2 : Int) + (-6 : Int)) * m := by rw [Int.add_mul]
          _ = (-4 : Int) * m := by rw [show (2:Int)+(-6:Int) = (-4:Int) by decide]
      , show (-3 : Int) + 7 = (4 : Int) by decide]
    _ = (4 * (m * m) + (2 : Int) * m) + ((-6 : Int) * m + (-3 : Int)) + 7 := by ac_rfl

-- ----------------------------------------------------------------------------
-- 1.4  Phi_6(2m) = 4*Phi_6(m) + 2m - 3   for all m : Int
-- ----------------------------------------------------------------------------

theorem phi6_double_eq_int (m : Int) :
    phi6Int (2 * m) = 4 * phi6Int m + (2 * m - 3) := by
  rw [phi6Int_eq, phi6Int_eq]
  have hL : (2 * m) * (2 * m) - (2 * m) + 1 = ((2 * m) * (2 * m)) + (-(2 * m)) + 1 := by
    rw [Int.sub_eq_add_neg]
  have hR1 : m * m - m + 1 = (m * m) + (-m) + 1 := by rw [Int.sub_eq_add_neg]
  have hR2 : 2 * m - 3 = (2 * m) + (-3) := by rw [Int.sub_eq_add_neg]
  rw [hL, hR1, hR2]
  rw [Int.mul_add 4 ((m*m) + (-m)) 1, Int.mul_add 4 (m*m) (-m)]
  rw [show (4 : Int) * (-m) = (-4 : Int) * m by
    calc
      (4 : Int) * (-m) = -((4 : Int) * m) := by rw [Int.mul_neg]
      _ = (-4 : Int) * m := by rw [Int.neg_mul]
  ]
  rw [show (4 : Int) * 1 = (4 : Int) by decide]
  have h_sq : (2 * m) * (2 * m) = 4 * (m * m) := by
    calc
      (2 * m) * (2 * m) = ((2 : Int) * m) * ((2 : Int) * m) := rfl
      _ = ((2 : Int) * (2 : Int)) * (m * m) := by ac_rfl
      _ = (4 : Int) * (m * m) := by rw [show (2:Int)*(2:Int) = (4:Int) by decide]
  rw [h_sq]
  rw [show -(2 * m) = (-2 : Int) * m by rw [Int.neg_mul]]
  calc
    4 * (m * m) + ((-2 : Int) * m) + 1
        = 4 * (m * m) + (((-4 : Int) * m + (2 : Int) * m)) + ((4 : Int) + (-3 : Int)) := by
      rw [show (-4 : Int) * m + (2 : Int) * m = (-2 : Int) * m by
        calc
          (-4 : Int) * m + (2 : Int) * m = ((-4 : Int) + (2 : Int)) * m := by rw [Int.add_mul]
          _ = (-2 : Int) * m := by rw [show (-4:Int)+(2:Int) = (-2:Int) by decide]
      , show (4 : Int) + (-3 : Int) = (1 : Int) by decide]
    _ = (4 * (m * m) + ((-4 : Int) * m) + 4) + ((2 * m) + (-3 : Int)) := by ac_rfl

-- ============================================================================
-- Section 2: The GCD law
-- ============================================================================

-- Key lemma: any common divisor d of Phi_6(m) and Phi_6(2m) must divide 7.
theorem common_divisor_dvd_seven (m d : Int) (hd1 : d ∣ phi6Int m) (hd2 : d ∣ phi6Int (2 * m)) :
    d ∣ (7 : Int) := by
  have h_eq1 := phi6_double_eq_int m
  rw [h_eq1] at hd2
  have hd_4phi : d ∣ 4 * phi6Int m := by
    rcases hd1 with ⟨k, hk⟩
    refine ⟨k * 4, ?_⟩
    calc
      4 * phi6Int m = phi6Int m * 4 := by rw [Int.mul_comm]
      _ = (d * k) * 4 := by rw [hk]
      _ = d * (k * 4) := by rw [Int.mul_assoc]
  have hd_sub : d ∣ (2 * m - 3) := by
    rcases hd2 with ⟨k, hk⟩
    rcases hd_4phi with ⟨k', hk'⟩
    refine ⟨k - k', ?_⟩
    calc
      2 * m - 3 = (4 * phi6Int m + (2 * m - 3)) - 4 * phi6Int m := by omega
      _ = d * k - d * k' := by rw [hk, hk']
      _ = d * (k - k') := by rw [Int.mul_sub]
  have h_eq2 := four_phi6_eq_int m
  rw [h_eq2] at hd_4phi
  have hd_prod : d ∣ (2 * m - 3) * (2 * m + 1) := by
    rcases hd_sub with ⟨k, hk⟩
    refine ⟨k * (2 * m + 1), ?_⟩
    calc
      (2 * m - 3) * (2 * m + 1) = (d * k) * (2 * m + 1) := by rw [hk]
      _ = d * (k * (2 * m + 1)) := by rw [Int.mul_assoc]
  rcases hd_4phi with ⟨k, hk⟩
  rcases hd_prod with ⟨k', hk'⟩
  refine ⟨k - k', ?_⟩
  calc
    (7 : Int) = (((2 * m - 3) * (2 * m + 1)) + 7) - (2 * m - 3) * (2 * m + 1) := by omega
    _ = d * k - d * k' := by rw [hk, hk']
    _ = d * (k - k') := by rw [Int.mul_sub]

-- Finite verification of the GCD law for all residues modulo 7.
-- For each r in {0,1,2,3,4,5,6}, we check:
--   Int.gcd (phi6Int r) (phi6Int (2*r)) = 7  iff  r = 5,  else 1.
-- This is the complete classification since any common divisor divides 7
-- (by common_divisor_dvd_seven), and the condition depends only on m mod 7.
theorem gcd_phi6_law_finite (r : Fin 7) :
    (r.val = 5 → Int.gcd (phi6Int (r.val : Int)) (phi6Int (2 * (r.val : Int))) = 7) ∧
    (r.val ≠ 5 → Int.gcd (phi6Int (r.val : Int)) (phi6Int (2 * (r.val : Int))) = 1) := by
  -- Fin 7 has only 7 elements; we check all cases by `decide`
  have h : ∀ (r : Fin 7),
      (r.val = 5 → Int.gcd (phi6Int (r.val : Int)) (phi6Int (2 * (r.val : Int))) = 7) ∧
      (r.val ≠ 5 → Int.gcd (phi6Int (r.val : Int)) (phi6Int (2 * (r.val : Int))) = 1) := by
    decide
  exact h r

-- ============================================================================
-- Section 3: Henriksson discriminant degeneration
--   P_t(X) = 1 - tX + tX^24 - X^25
--   (23t^2 + 25)^2 - 2300 t^2 = (23t^2 - 25)^2
-- ============================================================================

theorem henriksson_discriminant_identity (t : Int) :
    ((23 : Int) * (t * t) + 25) * ((23 : Int) * (t * t) + 25) - 2300 * (t * t) =
    ((23 : Int) * (t * t) - 25) * ((23 : Int) * (t * t) - 25) := by
  let y := t * t
  have hy : y = t * t := rfl
  rw [← hy]
  have hLsub : ((23 : Int) * y + 25) * ((23 : Int) * y + 25) - 2300 * y =
      ((23 : Int) * y + 25) * ((23 : Int) * y + 25) + (-(2300 * y)) := by
    rw [Int.sub_eq_add_neg]
  have hRsub : (23 : Int) * y - 25 = ((23 : Int) * y) + (-25) := by rw [Int.sub_eq_add_neg]
  rw [hLsub, hRsub]
  rw [show ((23 : Int) * y + 25) * ((23 : Int) * y + 25) =
      ((23 : Int) * y) * ((23 : Int) * y) + ((23 : Int) * y) * 25 + 25 * ((23 : Int) * y) + 25 * 25 by
    rw [Int.add_mul ((23 : Int) * y) 25 (((23 : Int) * y) + 25)]
    rw [Int.mul_add ((23 : Int) * y) ((23 : Int) * y) 25]
    rw [Int.mul_add 25 ((23 : Int) * y) 25]
    ac_rfl
  ]
  have h1 : ((23 : Int) * y) * ((23 : Int) * y) = (529 : Int) * (y * y) := by
    calc
      ((23 : Int) * y) * ((23 : Int) * y) = ((23 : Int) * (23 : Int)) * (y * y) := by ac_rfl
      _ = (529 : Int) * (y * y) := by rw [show (23:Int)*(23:Int) = (529:Int) by decide]
  have h2 : ((23 : Int) * y) * 25 = (575 : Int) * y := by
    calc
      ((23 : Int) * y) * 25 = ((23 : Int) * 25) * y := by ac_rfl
      _ = (575 : Int) * y := by rw [show (23:Int)*25 = (575:Int) by decide]
  have h3 : 25 * ((23 : Int) * y) = (575 : Int) * y := by
    calc
      25 * ((23 : Int) * y) = (25 * (23 : Int)) * y := by ac_rfl
      _ = (575 : Int) * y := by rw [show (25:Int)*(23:Int) = (575:Int) by decide]
  have h4 : (25 : Int) * 25 = (625 : Int) := by decide
  rw [h1, h2, h3, h4]
  rw [Int.add_mul ((23 : Int) * y) (-25) (((23 : Int) * y) + (-25))]
  rw [Int.mul_add ((23 : Int) * y) ((23 : Int) * y) (-25)]
  rw [Int.mul_add (-25) ((23 : Int) * y) (-25)]
  have h5 : ((23 : Int) * y) * ((23 : Int) * y) = (529 : Int) * (y * y) := by
    calc
      ((23 : Int) * y) * ((23 : Int) * y) = ((23 : Int) * (23 : Int)) * (y * y) := by ac_rfl
      _ = (529 : Int) * (y * y) := by rw [show (23:Int)*(23:Int) = (529:Int) by decide]
  have h6 : ((23 : Int) * y) * (-25 : Int) = (-575 : Int) * y := by
    calc
      ((23 : Int) * y) * (-25 : Int) = ((23 : Int) * (-25 : Int)) * y := by ac_rfl
      _ = (-575 : Int) * y := by rw [show (23:Int)*(-25:Int) = (-575:Int) by decide]
  have h7 : (-25 : Int) * ((23 : Int) * y) = (-575 : Int) * y := by
    calc
      (-25 : Int) * ((23 : Int) * y) = ((-25 : Int) * (23 : Int)) * y := by ac_rfl
      _ = (-575 : Int) * y := by rw [show (-25:Int)*(23:Int) = (-575:Int) by decide]
  have h8 : (-25 : Int) * (-25 : Int) = (625 : Int) := by decide
  rw [h5, h6, h7, h8]
  have hL_comb1 : (575 : Int) * y + (575 : Int) * y = (1150 : Int) * y := by
    calc
      (575 : Int) * y + (575 : Int) * y = ((575 : Int) + (575 : Int)) * y := by rw [Int.add_mul]
      _ = (1150 : Int) * y := by rw [show (575:Int)+(575:Int) = (1150:Int) by decide]
  have hL_comb2 : (1150 : Int) * y + (-((2300 : Int) * y)) = (-1150 : Int) * y := by
    calc
      (1150 : Int) * y + (-((2300 : Int) * y)) = (1150 : Int) * y + ((-2300 : Int) * y) := by
        rw [show -((2300 : Int) * y) = (-2300 : Int) * y by rw [Int.neg_mul]]
      _ = ((1150 : Int) + (-2300 : Int)) * y := by rw [Int.add_mul]
      _ = (-1150 : Int) * y := by rw [show (1150:Int)+(-2300:Int) = (-1150:Int) by decide]
  have hR_comb : (-575 : Int) * y + (-575 : Int) * y = (-1150 : Int) * y := by
    calc
      (-575 : Int) * y + (-575 : Int) * y = ((-575 : Int) + (-575 : Int)) * y := by rw [Int.add_mul]
      _ = (-1150 : Int) * y := by rw [show (-575:Int)+(-575:Int) = (-1150:Int) by decide]
  calc
    (529 : Int) * (y * y) + (575 : Int) * y + (575 : Int) * y + (625 : Int) + (-((2300 : Int) * y))
        = (529 : Int) * (y * y) + ((575 : Int) * y + (575 : Int) * y) + (625 : Int) + (-((2300 : Int) * y)) := by ac_rfl
    _ = (529 : Int) * (y * y) + (1150 : Int) * y + (625 : Int) + (-((2300 : Int) * y)) := by rw [hL_comb1]
    _ = (529 : Int) * (y * y) + ((1150 : Int) * y + (-((2300 : Int) * y))) + (625 : Int) := by ac_rfl
    _ = (529 : Int) * (y * y) + (-1150 : Int) * y + (625 : Int) := by rw [hL_comb2]
    _ = (529 : Int) * (y * y) + ((-575 : Int) * y + (-575 : Int) * y) + (625 : Int) := by rw [hR_comb]
    _ = (529 : Int) * (y * y) + (-575 : Int) * y + (-575 : Int) * y + (625 : Int) := by ac_rfl
    _ = (529 : Int) * (y * y) + (-575 : Int) * y + ((-575 : Int) * y + (625 : Int)) := by rw [Int.add_assoc]

-- ----------------------------------------------------------------------------
-- 3.1  Boundary equivalence at t = 25/23 (homogeneous form, exact integer check)
-- ----------------------------------------------------------------------------

theorem henriksson_boundary_homogeneous :
    ((23 : Int) * 25 * 25 + 25 * 23 * 23) * ((23 : Int) * 25 * 25 + 25 * 23 * 23) -
    2300 * 25 * 25 * 23 * 23 =
    ((23 : Int) * 25 * 25 - 25 * 23 * 23) * ((23 : Int) * 25 * 25 - 25 * 23 * 23) := by
  decide

end CyclotomicBraidAndHenriksson
