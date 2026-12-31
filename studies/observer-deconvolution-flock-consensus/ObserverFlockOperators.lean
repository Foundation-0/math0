import Init

/-!
ObserverFlockOperators · Lean v4.37.1 · compiled and kernel-verified
(lake build exit 0, zero warnings; leanchecker --fresh exit 0)

The algebra uses signed integers with denominators cleared. A common scale
for covariance entries and a separate numerator/denominator for each gain
allow rational data. Interpret ratios only for nonzero denominators and
cross-multiply inequalities only by positive scales. These lemmas cover the
scalar algebra, leaving spectral decomposition and statistical assumptions
to the report.
-/

namespace ObserverFlock

private theorem square_pos (x : Int) (h : x ≠ 0) : 0 < x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  cases Int.lt_or_gt_of_ne h with
  | inl hn => exact Int.mul_pos_of_neg_of_neg hn hn
  | inr hp => exact Int.mul_pos hp hp

/-! ## One innovation

Write s, c, v for the target variance, cross-covariance and observation
variance. The risk of gain a/b is riskNum / b². For v > 0 the optimal gain
is c/v with risk (s v − c²)/v.
-/

def riskNum (s c v a b : Int) : Int :=
  s * b ^ 2 - 2 * c * a * b + v * a ^ 2

theorem wiener_identity (s c v a b : Int) :
    v * riskNum s c v a b - (s * v - c ^ 2) * b ^ 2 =
      (v * a - c * b) ^ 2 := by
  unfold riskNum
  grind

theorem wiener_risk_bound (s c v a b : Int) :
    (s * v - c ^ 2) * b ^ 2 ≤ v * riskNum s c v a b := by
  apply Int.le_of_sub_nonneg
  rw [wiener_identity]
  exact Int.sq_nonneg _

theorem wiener_attains (s c v : Int) :
    riskNum s c v c v = v * (s * v - c ^ 2) := by
  unfold riskNum
  grind

theorem wiener_strict (s c v a b : Int) (h : v * a ≠ c * b) :
    (s * v - c ^ 2) * b ^ 2 < v * riskNum s c v a b := by
  apply Int.lt_of_sub_pos
  rw [wiener_identity]
  exact square_pos _ (by omega)

theorem raw_excess (s c v : Int) :
    v * riskNum s c v 1 1 - (s * v - c ^ 2) = (v - c) ^ 2 := by
  unfold riskNum
  grind

/-! A channel of gain p/q, uncorrelated noise variance n and input variance s.
The covariance matrix is scaled by q². For 0 < p < q the second factor on
the right of inverse_wall controls the sign of inverse risk minus raw risk. -/

theorem channel_schur (p q s n : Int) :
    (q ^ 2 * s) * (p ^ 2 * s + q ^ 2 * n) - (p * q * s) ^ 2 =
      q ^ 4 * s * n := by
  grind

def channelRisk (p q s n a b : Int) : Int :=
  riskNum (q ^ 2 * s) (p * q * s) (p ^ 2 * s + q ^ 2 * n) a b

theorem inverse_wall (p q s n : Int) :
    channelRisk p q s n q p - p ^ 2 * channelRisk p q s n 1 1 =
      (q - p) * (q ^ 2 * (q + p) * n - p ^ 2 * (q - p) * s) := by
  unfold channelRisk riskNum
  grind

/-! ## Continuous scalar mode

For z² + g z + k = 0, k = J times the Laplacian eigenvalue.
The critical factorization uses g = 2t with t² = k.
-/

def disc (g k : Int) : Int := g ^ 2 - 4 * k

theorem damping_discriminant (z g k : Int) :
    4 * (z ^ 2 + g * z + k) = (2 * z + g) ^ 2 - disc g k := by
  unfold disc
  grind

theorem critical_mode (z t k : Int) (h : t ^ 2 = k) :
    disc (2 * t) k = 0 ∧ z ^ 2 + 2 * t * z + k = (z + t) ^ 2 := by
  rw [← h]
  unfold disc
  constructor <;> grind

theorem energy_derivative (k g x v : Int) :
    k * x * v + v * (-(k * x) - g * v) = -(g * v ^ 2) := by
  grind

theorem dissipative (k g x v : Int) (hg : 0 ≤ g) :
    k * x * v + v * (-(k * x) - g * v) ≤ 0 := by
  rw [energy_derivative]
  exact Int.neg_nonpos_of_nonneg (Int.mul_nonneg hg (Int.sq_nonneg v))

/-! ## Heavy-ball spectrum

Let a² be the smallest positive eigenvalue and b² the largest, 0 < a ≤ b.
Multiply the heavy-ball characteristic polynomial by (a+b)².
-/

def hbPoly (a b ell z : Int) : Int :=
  (a + b) ^ 2 * z ^ 2 - ((a + b) ^ 2 + (b - a) ^ 2 - 4 * ell) * z +
    (b - a) ^ 2

theorem hb_endpoints (a b z : Int) :
    hbPoly a b (a ^ 2) z = ((a + b) * z - (b - a)) ^ 2 ∧
    hbPoly a b (b ^ 2) z = ((a + b) * z + (b - a)) ^ 2 := by
  unfold hbPoly
  constructor <;> grind

def hbDisc (a b ell : Int) : Int :=
  ((a + b) ^ 2 + (b - a) ^ 2 - 4 * ell) ^ 2 -
    4 * (a + b) ^ 2 * (b - a) ^ 2

theorem hb_discriminant (a b ell : Int) :
    hbDisc a b ell = 16 * (ell - a ^ 2) * (ell - b ^ 2) := by
  unfold hbDisc
  grind

theorem hb_band (a b ell : Int) (lo : a ^ 2 ≤ ell) (hi : ell ≤ b ^ 2) :
    hbDisc a b ell ≤ 0 := by
  rw [hb_discriminant]
  exact Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.mul_nonneg (by decide) (Int.sub_nonneg_of_le lo))
    (Int.sub_nonpos_of_le hi)

/-! The two contraction gaps are 2a/(a+b) and 2a²/(a²+b²).
Their difference has the following numerator over (a+b)(a²+b²). -/

theorem acceleration_identity (a b : Int) :
    2 * a * (a ^ 2 + b ^ 2) - 2 * a ^ 2 * (a + b) =
      2 * a * b * (b - a) := by
  grind

theorem acceleration_strict (a b : Int) (ha : 0 < a) (hab : a < b) :
    2 * a ^ 2 * (a + b) < 2 * a * (a ^ 2 + b ^ 2) := by
  apply Int.lt_of_sub_pos
  rw [acceleration_identity]
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) ha)
    (Int.lt_trans ha hab)) (Int.sub_pos_of_lt hab)

/-! ## Centered finite difference

The consecutive states are w, x, y. For step h one may use a positive
common scale m, d = m g h/2 and k = m J ell h².
-/

def stepResidual (m d k w x y : Int) : Int :=
  m * (y - 2 * x + w) + d * (y - w) + k * x

def stepDisc (m d k : Int) : Int :=
  (2 * m - k) ^ 2 - 4 * (m + d) * (m - d)

theorem step_discriminant (m d k : Int) :
    stepDisc m d k = 4 * d ^ 2 - k * (4 * m - k) := by
  unfold stepDisc
  grind

/-- At continuous critical damping the centered step has distinct roots
    whenever k is nonzero and the leading coefficient is nonzero. -/
theorem continuous_critical_step (m d k : Int) (h : d ^ 2 = m * k) :
    stepDisc m d k = k ^ 2 := by
  rw [step_discriminant, h]
  grind

theorem hb_step (a b ell w x y : Int) :
    stepResidual (a ^ 2 + b ^ 2) (2 * a * b) (4 * ell) w x y =
      (a + b) ^ 2 * y - ((a + b) ^ 2 + (b - a) ^ 2 - 4 * ell) * x +
        (b - a) ^ 2 * w := by
  unfold stepResidual
  grind

def energy (m k x w : Int) : Int := m * (x - w) ^ 2 + k * x * w

theorem energy_split (m k x w : Int) :
    4 * energy m k x w =
      (4 * m - k) * (x - w) ^ 2 + k * (x + w) ^ 2 := by
  unfold energy
  grind

theorem energy_nonneg (m k x w : Int) (lo : 0 ≤ k) (hi : k ≤ 4 * m) :
    0 ≤ energy m k x w := by
  have h : 0 ≤ 4 * energy m k x w := by
    rw [energy_split]
    exact Int.add_nonneg
      (Int.mul_nonneg (Int.sub_nonneg_of_le hi) (Int.sq_nonneg _))
      (Int.mul_nonneg lo (Int.sq_nonneg _))
  omega

theorem energy_positive (m k x w : Int) (lo : 0 < k) (hi : k < 4 * m)
    (hn : x ≠ 0 ∨ w ≠ 0) : 0 < energy m k x w := by
  have h : 0 < 4 * energy m k x w := by
    rw [energy_split]
    by_cases he : x = w
    · exact Int.add_pos_of_nonneg_of_pos
        (Int.mul_nonneg (by omega) (Int.sq_nonneg _))
        (Int.mul_pos lo (square_pos _ (by omega)))
    · exact Int.add_pos_of_pos_of_nonneg
        (Int.mul_pos (Int.sub_pos_of_lt hi) (square_pos _ (by omega)))
        (Int.mul_nonneg (Int.le_of_lt lo) (Int.sq_nonneg _))
  omega

theorem energy_balance (m d k w x y : Int) :
    energy m k x w - energy m k y x =
      d * (y - w) ^ 2 - (y - w) * stepResidual m d k w x y := by
  unfold energy stepResidual
  grind

theorem energy_monotone (m d k w x y : Int) (hd : 0 ≤ d)
    (hs : stepResidual m d k w x y = 0) :
    energy m k y x ≤ energy m k x w := by
  apply Int.le_of_sub_nonneg
  rw [energy_balance m d k w x y, hs, Int.mul_zero, Int.sub_zero]
  exact Int.mul_nonneg hd (Int.sq_nonneg _)

end ObserverFlock
