import FmmRigidity.Q444
import FmmRigidity.Data336

/-!
# Corollary: the rank-40 `⟨3,3,6⟩` scheme has no integral term in any rational orbit

The single-term trace `tr (U t V t W t)` is gauge invariant and integral for an integral term.
For this scheme all 40 such traces are `3/2` or `5/4`, so no term can be made integral.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing Data336

/-- Row-major lookup for an `a × b` matrix. -/
def matOfR (a b : Nat) (D : List (List Int)) (t : Nat) : Mat a b Int :=
  fun i j => lget (lget D t []) (b * i.val + j.val) 0

/-- The integer scheme `(U1, V4, W2)`. -/
def q336Int : Scheme 3 3 6 40 Int where
  U t := matOfR 3 3 u1 t.val
  V t := matOfR 3 6 v4 t.val
  W t := matOfR 6 3 w2 t.val

/-- One quarter. -/
def quarter : Q := Q.inv 3

/-- The rank-40 scheme over `ℚ`. -/
def q336 : Scheme 3 3 6 40 Q where
  U t := Mat.ofInt (q336Int.U t)
  V t := quarter • Mat.ofInt (q336Int.V t)
  W t := half • Mat.ofInt (q336Int.W t)

theorem q336Int_brent : ∀ (i : Fin 3) (j k : Fin 3) (l h : Fin 6) (g : Fin 3),
    sumF 40 (fun t => q336Int.U t i j * q336Int.V t k l * q336Int.W t h g) =
      if j = k ∧ l = h ∧ g = i then 8 else 0 := by
  decide +kernel

theorem quarter_half_eight : quarter * half * Q.ofInt 8 = 1 := Q.sound (by decide)

/-- The scheme satisfies all 2916 Brent equations for `3 × 3` by `3 × 6` multiplication. -/
theorem q336_satisfies_brent : Brent q336 := by
  intro i j k l h g
  have e : ∀ t, q336.U t i j * q336.V t k l * q336.W t h g =
      quarter * half * Q.ofInt (q336Int.U t i j * q336Int.V t k l * q336Int.W t h g) := by
    intro t
    show Q.ofInt _ * (quarter * Q.ofInt _) * (half * Q.ofInt _) = _
    rw [Q.ofInt_mul, Q.ofInt_mul]
    simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  rw [sumF_congr e, ← mul_sumF, ← Q.ofInt_sumF, q336Int_brent]
  by_cases hc : j = k ∧ l = h ∧ g = i
  · simp only [eq_true hc, ↓reduceIte]
    exact quarter_half_eight
  · simp only [eq_false hc, ↓reduceIte]
    rw [Q.ofInt_zero, CRing.mul_zero]

/-- All 40 scaled single traces are `≢ 0 (mod 8)`. -/
theorem q336_single_traces : ∀ t, (Mat.trace (single q336Int t)) % 8 ≠ 0 := by
  decide +kernel

theorem q336_single_trace (t : Fin 40) :
    Mat.trace (single q336 t) = quarter * half * Q.ofInt (Mat.trace (single q336Int t)) := by
  simp only [single, q336, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, ← Mat.ofInt_mul,
    Mat.trace_smul, Mat.trace_ofInt, CRing.mul_assoc]
  exact CRing.mul_left_comm _ _ _

theorem eight_quarter_half (x : Q) : Q.ofInt 8 * (quarter * half * x) = x := by
  have e : Q.ofInt 8 * (quarter * half * x) = quarter * half * Q.ofInt 8 * x := by
    simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  rw [e, quarter_half_eight, CRing.one_mul']

/-- **No term of the `⟨3,3,6⟩` scheme is integral in any rational orbit.** -/
theorem q336_no_integral_term (g : Gauge 3 3 6 40 Q) (t : Fin 40) :
    ¬ OuterIn Q.intSub (g.act q336) t := by
  intro h
  have hi := integral_single_has_int_trace Q.intSub (g.act q336) t h
  rw [single_trace_gauge_invariant, q336_single_trace] at hi
  exact Q.not_isInt_of_mul_mod (m := 8) (k := 8) (by decide) (q336_single_traces t)
    (eight_quarter_half _) hi

end FmmRigidity
