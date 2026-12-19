/-
Finite exact algebraic Turan unitary power-sum /
trace-norm identity in Gaussian-integer coordinates (pure Init, constructive).

A conjugate pair (alpha, conj alpha) with alpha = x + i y, x^2 + y^2 = r^2, has
S_k = alpha^k + conj(alpha)^k = 2 * re(alpha^k).  We prove
  * Brahmagupta-Fibonacci norm multiplicativity (al-Tusi norm preservation),
  * the double-angle norm identity (c^2-s^2)^2 + (2cs)^2 = (c^2+s^2)^2,
  * N(alpha^k) = N(alpha)^k,
  * the Chebyshev-Newton recurrence S_{k+2} = 2x S_{k+1} - r^2 S_k,
  * the exact degree-k trace ceiling |S_k| <= 2 m r^k for m pairs on radius r,
  * exact Hasse/Ramanujan checks a_p^2 <= 4p for E: y^2 = x^3 + x + 1 (decide).
-/

namespace TuranTrace

structure GI where
  re : Int
  im : Int

def mul (z w : GI) : GI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def norm (z : GI) : Int := z.re * z.re + z.im * z.im

def gpow (z : GI) : Nat → GI
  | 0 => ⟨1, 0⟩
  | k + 1 => mul z (gpow z k)

def ipow (r : Int) : Nat → Int
  | 0 => 1
  | k + 1 => r * ipow r k

/-- Brahmagupta-Fibonacci: N(zw) = N(z) N(w). -/
theorem norm_mul (z w : GI) : norm (mul z w) = norm z * norm w := by
  cases z with
  | mk a b =>
    cases w with
    | mk c d =>
      simp only [norm, mul, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg,
        Int.mul_comm, Int.mul_left_comm]
      omega

/-- double-angle norm identity. -/
theorem double_angle_norm (c s : Int) :
    (c * c - s * s) * (c * c - s * s) + (c * s + c * s) * (c * s + c * s)
      = (c * c + s * s) * (c * c + s * s) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

/-- N(z^k) = N(z)^k. -/
theorem norm_gpow (z : GI) (k : Nat) : norm (gpow z k) = ipow (norm z) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gpow, ipow, norm_mul, ih]

/-- Chebyshev-Newton recurrence on the real part: re z^{k+2} = 2x re z^{k+1} - N(z) re z^k. -/
theorem chebyshev_newton (z : GI) (k : Nat) :
    (gpow z (k + 2)).re = (z.re + z.re) * (gpow z (k + 1)).re - norm z * (gpow z k).re := by
  cases z with
  | mk x y =>
    show (mul ⟨x, y⟩ (mul ⟨x, y⟩ (gpow ⟨x, y⟩ k))).re
        = (x + x) * (mul ⟨x, y⟩ (gpow ⟨x, y⟩ k)).re - norm ⟨x, y⟩ * (gpow ⟨x, y⟩ k).re
    cases gpow ⟨x, y⟩ k with
    | mk P Q =>
      simp only [mul, norm, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add,
        Int.mul_comm, Int.mul_left_comm]
      omega

theorem ipow_mul (a b : Int) (k : Nat) : ipow (a * b) k = ipow a k * ipow b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ipow, ih, Int.mul_assoc, Int.mul_left_comm]

theorem ipow_nonneg (r : Int) (hr : 0 ≤ r) (k : Nat) : 0 ≤ ipow r k := by
  induction k with
  | zero => show (0 : Int) ≤ 1; decide
  | succ k ih => exact Int.mul_nonneg hr ih

/-- Square-root step: X*X <= R*R with R >= 0 gives -R <= X <= R (constructive). -/
theorem abs_le_of_sq_le (X R : Int) (hR : 0 ≤ R) (h : X * X ≤ R * R) : -R ≤ X ∧ X ≤ R := by
  constructor
  · cases Int.lt_or_le X (-R) with
    | inl hlt =>
      have h1 : R < -X := by omega
      have h2 : R * R < (-X) * (-X) := Int.mul_self_lt_mul_self hR h1
      rw [Int.neg_mul_neg] at h2
      exact absurd h (Int.not_le.mpr h2)
    | inr hle => exact hle
  · cases Int.lt_or_le R X with
    | inl hlt =>
      have h2 : R * R < X * X := Int.mul_self_lt_mul_self hR hlt
      exact absurd h (Int.not_le.mpr h2)
    | inr hle => exact hle

/-- Single conjugate pair ceiling: |re z^k| <= r^k when N(z) = r^2, r >= 0. -/
theorem pair_ceiling (z : GI) (r : Int) (hr : 0 ≤ r) (hz : norm z = r * r) (k : Nat) :
    -ipow r k ≤ (gpow z k).re ∧ (gpow z k).re ≤ ipow r k := by
  apply abs_le_of_sq_le _ _ (ipow_nonneg r hr k)
  have hn : norm (gpow z k) = ipow r k * ipow r k := by
    rw [norm_gpow, hz, ipow_mul]
  have him : 0 ≤ (gpow z k).im * (gpow z k).im := by
    cases Int.lt_or_le ((gpow z k).im) 0 with
    | inl h => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
    | inr h => exact Int.mul_nonneg h h
  unfold norm at hn
  omega

/-- Power sum S_k over a finite multiset (list) of conjugate pairs. -/
def powerSum (k : Nat) : List GI → Int
  | [] => 0
  | z :: zs => ((gpow z k).re + (gpow z k).re) + powerSum k zs

/-- Theorem D (exact Turan trace ceiling): |S_k| <= 2 m r^k for m pairs on radius r. -/
theorem theoremD_trace_ceiling (r : Int) (hr : 0 ≤ r) (k : Nat) :
    ∀ L : List GI, (∀ z ∈ L, norm z = r * r) →
      -(((L.length : Int) + L.length) * ipow r k) ≤ powerSum k L ∧
      powerSum k L ≤ ((L.length : Int) + L.length) * ipow r k := by
  intro L
  induction L with
  | nil => intro _; exact ⟨by simp only [powerSum, List.length_nil]; omega, by simp only [powerSum, List.length_nil]; omega⟩
  | cons z zs ih =>
    intro hall
    have hz := hall z List.mem_cons_self
    have hrest : ∀ w ∈ zs, norm w = r * r := fun w hw => hall w (List.mem_cons_of_mem z hw)
    have ⟨h1, h2⟩ := pair_ceiling z r hr hz k
    have ⟨h3, h4⟩ := ih hrest
    simp only [powerSum, List.length_cons]
    simp only [Int.natCast_add, Int.add_mul, Int.neg_add] at h3 h4 ⊢
    exact ⟨by omega, by omega⟩

/-- Affine point count of E: y^2 = x^3 + x + 1 over F_p (projective count = cnt + 1). -/
def cnt (p : Nat) : Nat :=
  ((List.range p).map (fun x =>
    ((List.range p).filter (fun y => (y * y) % p == (x * x * x + x + 1) % p)).length)).foldl (· + ·) 0

/-- Hasse/Ramanujan-Petersson exact checks for all 11 primes: a_p = p - cnt p, a_p^2 <= 4p. -/
theorem hasse_checks :
    cnt 5 = 8 ∧ cnt 7 = 4 ∧ cnt 11 = 13 ∧ cnt 13 = 17 ∧ cnt 17 = 17 ∧ cnt 19 = 20 ∧ cnt 23 = 27 ∧
    cnt 29 = 35 ∧ cnt 37 = 47 ∧ cnt 41 = 34 ∧ cnt 43 = 33 ∧
    (3 * 3 ≤ 4 * 5) ∧ (3 * 3 ≤ 4 * 7) ∧ (2 * 2 ≤ 4 * 11) ∧ (4 * 4 ≤ 4 * 13) ∧ (0 * 0 ≤ 4 * 17) ∧
    (1 * 1 ≤ 4 * 19) ∧ (4 * 4 ≤ 4 * 23) ∧ (6 * 6 ≤ 4 * 29) ∧ (10 * 10 ≤ 4 * 37) ∧
    (7 * 7 ≤ 4 * 41) ∧ (10 * 10 ≤ 4 * 43) := by decide

/-- NonVacuity witnesses. -/
theorem nonvacuity_theoremD_trace_ceiling :
    (0 : Int) ≤ 5 ∧ norm ⟨3, 4⟩ ≤ 5 * 5 ∧
    norm ⟨3, 4⟩ = 5 * 5 ∧ powerSum 2 [⟨3, 4⟩, ⟨5, 0⟩] = -14 + 50 ∧ (-14 + 50 : Int) ≤ (2 + 2) * 25 := by
  decide

theorem nonvacuity_pair_ceiling : (0 : Int) ≤ 5 ∧ norm ⟨0, 5⟩ = 5 * 5 ∧ (gpow ⟨0, 5⟩ 2).re = -25 := by decide

theorem nonvacuity_abs_le_of_sq_le : (-3 : Int) * -3 ≤ 3 * 3 ∧ (0 : Int) ≤ 3 := by decide

theorem nonvacuity_ipow_nonneg : (0 : Int) ≤ 2 ∧ ipow 2 10 = 1024 := by decide

end TuranTrace

#print axioms TuranTrace.norm_mul
#print axioms TuranTrace.double_angle_norm
#print axioms TuranTrace.norm_gpow
#print axioms TuranTrace.chebyshev_newton
#print axioms TuranTrace.ipow_mul
#print axioms TuranTrace.ipow_nonneg
#print axioms TuranTrace.abs_le_of_sq_le
#print axioms TuranTrace.pair_ceiling
#print axioms TuranTrace.theoremD_trace_ceiling
#print axioms TuranTrace.hasse_checks
#print axioms TuranTrace.nonvacuity_theoremD_trace_ceiling
#print axioms TuranTrace.nonvacuity_pair_ceiling
#print axioms TuranTrace.nonvacuity_abs_le_of_sq_le
#print axioms TuranTrace.nonvacuity_ipow_nonneg
