/-
Exact point counts of seven elliptic curves at every good prime below `100`,
checked by the kernel (`decide +kernel`, no native code).

A curve is `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`; `#E(𝔽_p)` counts the affine
solutions in `[0, p)²` plus the point at infinity, and `a_p = p + 1 - #E(𝔽_p)`.
The models are the minimal models of the isogeny classes `11a`, `14a`, `37a`,
`389a` (no complex multiplication) and `27a`, `32a`, `49a` (complex
multiplication by `ℤ[ζ₃]`, `ℤ[i]`, `ℤ[(1 + √-7)/2]`).
-/

namespace CurveCounts

structure Curve where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

/-- Brute-force `#E(𝔽_p)` (used at `p = 2`). -/
def countBrute (E : Curve) (p : Nat) : Nat :=
  1 + ((List.range p).map fun (m : Nat) =>
    ((List.range p).filter fun (n : Nat) =>
      let x : Int := m
      let y : Int := n
      (y * y + E.a1 * x * y + E.a3 * y - (x * x * x + E.a2 * x * x + E.a4 * x + E.a6))
        % (p : Int) == 0).length).foldr (· + ·) 0

/-- Completing the square: `(2y + a₁x + a₃)² = Δ(x)` with
`Δ(x) = (a₁x + a₃)² + 4(x³ + a₂x² + a₄x + a₆)`. -/
def disc (E : Curve) (x : Int) : Int :=
  (E.a1 * x + E.a3) * (E.a1 * x + E.a3) + 4 * (x * x * x + E.a2 * x * x + E.a4 * x + E.a6)

/-- Number of square roots of `n` modulo an odd prime `p`, by Euler's criterion. -/
def roots (p n : Nat) : Nat :=
  if n % p = 0 then 1 else if n ^ ((p - 1) / 2) % p = 1 then 2 else 0

/-- `#E(𝔽_p)` for odd `p`: `1 + Σ_x #{z : z² = Δ(x)}`. -/
def countOdd (E : Curve) (p : Nat) : Nat :=
  1 + ((List.range p).map fun (m : Nat) => roots p ((disc E m) % (p : Int)).toNat).foldr (· + ·) 0

def count (E : Curve) (p : Nat) : Nat := if p = 2 then countBrute E p else countOdd E p

def ap (E : Curve) (p : Nat) : Int := (p : Int) + 1 - (count E p : Int)

def apList (E : Curve) (ps : List Nat) : List Int := ps.map (ap E)

/-- Trial-division primality. -/
def isPrime (p : Nat) : Bool := 2 ≤ p && (List.range p).all fun m => m < 2 || p % m != 0


def E11a : Curve := ⟨0, -1, 1, -10, -20⟩

def E14a : Curve := ⟨1, 0, 1, 4, -6⟩

def E37a : Curve := ⟨0, 0, 1, -1, 0⟩

def E389a : Curve := ⟨0, 1, 1, -2, 0⟩

def E27a : Curve := ⟨0, 0, 1, 0, -7⟩

def E32a : Curve := ⟨0, 0, 0, -1, 0⟩

def E49a : Curve := ⟨1, -1, 0, -2, -1⟩


def primes11a : List Nat := [2, 3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes14a : List Nat := [3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes37a : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes389a : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes27a : List Nat := [2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes32a : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def primes49a : List Nat := [2, 3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]


theorem ap_11a : apList E11a primes11a =
    [-2, -1, 1, -2, 4, -2, 0, -1, 0, 7, 3, -8, -6, 8, -6, 5, 12, -7, -3, 4, -10, -6, 15, -7] := by
  decide +kernel

theorem ap_14a : apList E14a primes14a =
    [-2, 0, 0, -4, 6, 2, 0, -6, -4, 2, 6, 8, -12, 6, -6, 8, -4, 0, 2, 8, -6, -6, -10] := by
  decide +kernel

theorem ap_37a : apList E37a primes37a =
    [-2, -3, -2, -1, -5, -2, 0, 0, 2, 6, -4, -9, 2, -9, 1, 8, -8, 8, 9, -1, 4, -15, 4, 4] := by
  decide +kernel

theorem ap_389a : apList E389a primes389a =
    [-2, -2, -3, -5, -4, -3, -6, 5, -4, -6, 4, -8, -3, 12, -2, -6, 3, -8, -5, -10, -7, -13, -12, -8, -9] := by
  decide +kernel

theorem ap_27a : apList E27a primes27a =
    [0, 0, -1, 0, 5, 0, -7, 0, 0, -4, 11, 0, 8, 0, 0, 0, -1, 5, 0, -7, 17, 0, 0, -19] := by
  decide +kernel

theorem ap_32a : apList E32a primes32a =
    [0, -2, 0, 0, 6, 2, 0, 0, -10, 0, -2, 10, 0, 0, 14, 0, -10, 0, 0, -6, 0, 0, 10, 18] := by
  decide +kernel

theorem ap_49a : apList E49a primes49a =
    [1, 0, 0, 4, 0, 0, 0, 8, 2, 0, -6, 0, -12, 0, -10, 0, 0, 4, 16, 0, 8, 0, 0, 0] := by
  decide +kernel

/-! ### Consequences read off the tables -/

/-- Every listed prime is prime, and `a_p² ≤ 4p - 3`, so `-p ≤ b_p ≤ 3p - 3`. -/
def checkRow (ps : List Nat) (as : List Int) : Bool :=
  ps.all isPrime && ps.length == as.length &&
  (ps.zip as).all fun (p, a) => a * a ≤ 4 * (p : Int) - 3 && -(p : Int) ≤ a * a - p

theorem tables_weil_sharp :
    checkRow primes11a (apList E11a primes11a) ∧ checkRow primes14a (apList E14a primes14a) ∧
    checkRow primes37a (apList E37a primes37a) ∧ checkRow primes389a (apList E389a primes389a) ∧
    checkRow primes27a (apList E27a primes27a) ∧ checkRow primes32a (apList E32a primes32a) ∧
    checkRow primes49a (apList E49a primes49a) := by
  rw [ap_11a, ap_14a, ap_37a, ap_389a, ap_27a, ap_32a, ap_49a]; decide

/-- The upper endpoint `b_p = 3p - 3` is attained: `37a` at `p = 3` (`a₃ = -3`,
`3 = 1² + 1 + 1`) and `389a` at `p = 7` (`a₇ = -5`, `7 = 2² + 2 + 1`). -/
theorem upper_endpoint_attained :
    ap E37a 3 = -3 ∧ ap E37a 3 * ap E37a 3 - 3 = 3 * 3 - 3 ∧
    ap E389a 7 = -5 ∧ ap E389a 7 * ap E389a 7 - 7 = 3 * 7 - 3 := by
  decide +kernel

/-- Complex multiplication: `a_p = 0` exactly at the listed primes inert in the CM
field (`p ≡ 2 mod 3`; `p ≡ 3 mod 4`; `(-7/p) = -1`, i.e. `p ≡ 3, 5, 6 mod 7`). -/
def inertZero (inert : Nat → Bool) (ps : List Nat) (as : List Int) : Bool :=
  (ps.zip as).all fun (p, a) => inert p == (a == 0)

theorem CM_inert_zero :
    inertZero (fun p => p % 3 == 2) primes27a (apList E27a primes27a) ∧
    inertZero (fun p => p % 4 == 3) primes32a (apList E32a primes32a) ∧
    inertZero (fun p => p % 7 == 3 || p % 7 == 5 || p % 7 == 6) primes49a
      (apList E49a primes49a) := by
  rw [ap_27a, ap_32a, ap_49a]; decide

/-- At `p = 19` the models `37a` and `32a` both have `a₁₉ = 0`, so `x₁₉ = -1` and the
same local factor `(1 - Z)(1 + Z)²`, although only `32a` has complex
multiplication: a single Frobenius does not see the endomorphism rank. -/
theorem same_frobenius_at_19 : ap E37a 19 = 0 ∧ ap E32a 19 = 0 := by
  decide +kernel

end CurveCounts
