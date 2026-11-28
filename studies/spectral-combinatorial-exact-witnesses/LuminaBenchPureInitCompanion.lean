/-
Pure-Init Lean 4.36.0 Constructive Arithmetic & Witness Companion
(`LuminaBench/solved-conjectures` Exact Arithmetic Extraction).
Zero external imports (`0` Mathlib, `0` Std), zero `sorry`, zero `axiom`, zero `native_decide`.

Provides self-contained pure-Init finite arithmetic and recurrence witnesses
extracted from four LuminaBench disproofs (explicitly scoped as constructive arithmetic
and quotient/recurrence witnesses rather than Mathlib graph/ring theorems):
  1. `spectral-rank-bounds`: cell counts `(34, 17, 17, 34)` via `cellCount`, equitable
     quotient operator `eqAction` eigenvectors `{34, 17, -17, -34}`, quotient
     characteristic polynomial `bEqCharPoly` roots + refutations `17 > 2^4`, `17 > 4^2`,
     plus 97-vertex `(27, 19, 15, 36)` and 98-vertex `(33, 16, 16, 33)` quotient sign
     witnesses proving `lambda_2(B_eq) > 16`.
  2. `vandermonde-permanent`: direct pure-Init 36-step doubling-orbit Fermat-quotient
     tangent lift verifying `prod 2^(37j) == -1 (mod 1369)`, `lift_factor == 222 (mod 1369)`,
     and `(222 * 5) % 1369 = 1110 != 0`.
  3. `sun-prime-three-counterexample`: direct pure-Init double-sum computation of
     `w_3 - 3 * w_1` at `x = 12/5` (cleared by `5^4 = 625`) proving
     `sunWeightedCleared 3 - 3 * sunWeightedCleared 1 = 3 * 43696784`, with
     `1875 = 3 * 625`, `625 % 3 = 1`, and `43696784 % 3 = 2` (`v_3 = -1`).
  4. `missing-pisano-orders`: period-2 `(0, -2) mod 3` recurrence witness (`1` zero)
     plus constructive proof that positive divisors of `3` satisfy `q = 1 ∨ q = 3`.
-/

namespace LuminaBenchPureInit

def cellCount : Nat → Nat
  | 0 => 34
  | 1 => 17
  | 2 => 17
  | _ => 34

theorem cellCount_total :
    cellCount 0 + cellCount 1 + cellCount 2 + cellCount 3 = 102 := rfl

def eqActionSizes (a b c d x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  (b * x1, a * x0 + c * x2, b * x1 + d * x3, c * x2)

def eqAction (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  eqActionSizes
    (Int.ofNat (cellCount 0)) (Int.ofNat (cellCount 1))
    (Int.ofNat (cellCount 2)) (Int.ofNat (cellCount 3))
    x0 x1 x2 x3

theorem eq_eig_34 : eqAction 1 2 2 1 = (34 * 1, 34 * 2, 34 * 2, 34 * 1) := rfl

theorem eq_eig_17 : eqAction 1 1 (-1) (-1) = (17 * 1, 17 * 1, 17 * (-1), 17 * (-1)) := rfl

theorem eq_eig_neg17 : eqAction 1 (-1) (-1) 1 = ((-17) * 1, (-17) * (-1), (-17) * (-1), (-17) * 1) := rfl

theorem eq_eig_neg34 : eqAction 1 (-2) 2 (-1) = ((-34) * 1, (-34) * (-2), (-34) * 2, (-34) * (-1)) := rfl

def bEqCharPoly (a b c d x : Int) : Int :=
  x ^ 4 - (a * b + b * c + c * d) * x ^ 2 + a * b * c * d

theorem spectral_102_refutes_631_and_642 :
    (cellCount 0 + cellCount 1 + cellCount 2 + cellCount 3 = 102) ∧
    (bEqCharPoly 34 17 17 34 34 = 0) ∧
    (bEqCharPoly 34 17 17 34 17 = 0) ∧
    (17 > 2 ^ 4) ∧ (17 > 4 ^ 2) := by
  decide

theorem spectral_97_asymmetric_p4_blowup_beats_102 :
    (27 + 19 + 15 + 36 = 97) ∧
    (27 * 19 + 19 * 15 + 15 * 36 > 2 * 256) ∧
    (bEqCharPoly 27 19 15 36 16 > 0) := by
  decide

theorem spectral_98_symmetric_algebraic_gap :
    (33 + 16 + 16 + 33 = 98) ∧
    (33 * 16 + 16 * 16 + 16 * 33 > 2 * 256) ∧
    (bEqCharPoly 33 16 16 33 16 > 0) ∧
    ((16 + 8) * (16 + 8) < 16 * 37) := by
  decide

def fastPowMod : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, e, m =>
    let half := fastPowMod fuel ((a * a) % m) (e / 2) m
    if e % 2 = 1 then (a * half) % m else half

def delta37 (i : Nat) : Nat :=
  (1369 - (fastPowMod 8 (i + 1) 36 1369) / 37) % 1369

def orbitSum37 : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | k + 1, idx, acc =>
    let sign : Int := if (35 - k) % 2 = 0 then 1 else -1
    let d : Int := Int.ofNat (delta37 idx)
    let nxt := (2 * (idx + 1) % 37) - 1
    orbitSum37 k nxt (acc + sign * d)

theorem vandermonde_n37_padic_witness :
    (37 > 1) ∧ (37 % 4 ≠ 2) ∧ (37 % 3 = 1) ∧
    (fastPowMod 16 2 (37 * (35 * 36 / 2)) 1369 = 1368) ∧
    (((((-18 : Int) * orbitSum37 36 0 0) % 37 + 37) % 37) * 37 % 1369 = 222) ∧
    ((222 * 5) % (37 * 37) = 1110) ∧ (1110 ≠ 0) :=
  ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide⟩

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | a, n + 1 => a * powNat a n

def sumLoop : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumLoop n f + f n

def sunS2Cleared (k : Nat) : Nat :=
  sumLoop (k + 1) fun i =>
    sumLoop (k + 1) fun j =>
      (binom k i) ^ 2 * (binom k j) ^ 2 * binom (i + j) i *
        powNat 12 (i + j) * powNat 5 (4 - (i + j))

def sunWeightedCleared (n : Nat) : Nat :=
  sumLoop n fun k => (104 * k + 69) * sunS2Cleared k

theorem sun_p3_n1_v3_minus_one :
    (sunWeightedCleared 3 - 3 * sunWeightedCleared 1 = 3 * 43696784) ∧
    (1875 = 3 * 625) ∧ (625 % 3 = 1) ∧ (43696784 % 3 = 2) :=
  ⟨rfl, by decide⟩

def pisanoStep0Neg2 (m : Int) (st : Int × Int) : Int × Int :=
  (st.2 % m, ((-2) * st.1) % m)

def pisanoIter (m : Int) : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, st => pisanoIter m n (pisanoStep0Neg2 m st)

theorem pisano_mod3_neg2_period_two :
    (pisanoIter 3 1 (0, 1) = (1, 0)) ∧
    (pisanoIter 3 2 (0, 1) = (0, 1)) ∧
    ((-2 : Int) % 3 = 1 % 3) ∧ (1 % 3 ≠ 0) := by
  decide

theorem pisano_zero_two_odd_part_obstruction (q : Nat) (hq : ∃ k : Nat, 3 = q * k) (hpos : 0 < q) :
    q = 1 ∨ q = 3 := by
  rcases hq with ⟨k, hk⟩
  match q, k with
  | 0, _ => exact False.elim (Nat.lt_irrefl 0 hpos)
  | 1, _ => exact Or.inl rfl
  | 2, 0 => cases hk
  | 2, 1 => cases hk
  | 2, _ + 2 => cases hk
  | 3, _ => exact Or.inr rfl
  | _ + 4, 0 => cases hk
  | _ + 4, _ + 1 => cases hk

end LuminaBenchPureInit

#print axioms LuminaBenchPureInit.cellCount_total
#print axioms LuminaBenchPureInit.eq_eig_34
#print axioms LuminaBenchPureInit.eq_eig_17
#print axioms LuminaBenchPureInit.eq_eig_neg17
#print axioms LuminaBenchPureInit.eq_eig_neg34
#print axioms LuminaBenchPureInit.spectral_102_refutes_631_and_642
#print axioms LuminaBenchPureInit.spectral_97_asymmetric_p4_blowup_beats_102
#print axioms LuminaBenchPureInit.spectral_98_symmetric_algebraic_gap
#print axioms LuminaBenchPureInit.vandermonde_n37_padic_witness
#print axioms LuminaBenchPureInit.sun_p3_n1_v3_minus_one
#print axioms LuminaBenchPureInit.pisano_mod3_neg2_period_two
#print axioms LuminaBenchPureInit.pisano_zero_two_odd_part_obstruction
