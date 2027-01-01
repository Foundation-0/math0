/-
Zero-import Lean 4.37.1 formalization of:
  1. PSL(2, R) fractional-linear cross-ratio invariance (Buckmaster Mobius
     radial chart and Kepler/Equant projective dilation);
  2. Exact Cayley PSU(2) -> SO(3) rational orthogonality and determinant +1
     over arbitrary integer quaternions and Hurwitz 5^k shells;
  3. Exact obstruction proving quadratic polar/infinity grading Phi(u) = 1 - u^2
     lies outside PSL(2, R) (non-zero cross-ratio defect -1/4, no Mobius map
     agrees on 4 nodes, degree-2 ramified cover, Schwarzian double pole
     S[1 - u^2] = -3/(2 u^2) vs S[Mobius] = 0, S[tan] = 2, S[sinh] in (-1/2, 1]);
  4. Exact Mobius + Tupu (1 - t = v^2) denominator coercivity D(v) >= 1/2 and
     Bernstein ellipse pole identity for fractional decay (1 + r^2)^(-1/4).

Prelude only (no imports). Exact Int arithmetic throughout. Schwarzian assertions use supplied derivative values; the fractional-power and polar-secant declarations are arithmetic checks only, not analytic results.
-/

/-! ## Section 1: Universal PSL(2, R) cross-ratio invariance -/

/-- Cleared-denominator fractional-linear cross-ratio invariance for ANY
    Mobius transformation M(z) = (a*z + b) / (c*z + d):
    ((M(z1)-M(z3))*(M(z2)-M(z4))) * ((z1-z4)*(z2-z3))
      = ((M(z1)-M(z4))*(M(z2)-M(z3))) * ((z1-z3)*(z2-z4))
    cleared by common denominator factors. -/
theorem mobius_diff_identity (a b c d u v : Int) :
    (a * u + b) * (c * v + d) - (a * v + b) * (c * u + d) =
      (a * d - b * c) * (u - v) := by
  grind

theorem psl2_cross_ratio_cleared (a b c d z1 z2 z3 z4 : Int) :
    let m13 := (a * z1 + b) * (c * z3 + d) - (a * z3 + b) * (c * z1 + d)
    let m24 := (a * z2 + b) * (c * z4 + d) - (a * z4 + b) * (c * z2 + d)
    let m14 := (a * z1 + b) * (c * z4 + d) - (a * z4 + b) * (c * z1 + d)
    let m23 := (a * z2 + b) * (c * z3 + d) - (a * z3 + b) * (c * z2 + d)
    m13 * m24 * ((z1 - z4) * (z2 - z3)) = m14 * m23 * ((z1 - z3) * (z2 - z4)) := by
  dsimp only
  rw [mobius_diff_identity, mobius_diff_identity, mobius_diff_identity, mobius_diff_identity]
  grind

/-- Buckmaster radial Mobius chart M_L(r) = r / (r + L) has determinant L. -/
theorem buckmaster_mobius_det (L : Int) : 1 * L - 0 * 1 = L := by omega

theorem buckmaster_mobius_diff (L r1 r2 : Int) :
    r1 * (r2 + L) - r2 * (r1 + L) = L * (r1 - r2) := by
  grind

theorem buckmaster_mobius_cross_ratio (L r1 r2 r3 r4 : Int) :
    (r1 * (r3 + L) - r3 * (r1 + L)) * (r2 * (r4 + L) - r4 * (r2 + L)) *
        ((r1 - r4) * (r2 - r3)) =
      (r1 * (r4 + L) - r4 * (r1 + L)) * (r2 * (r3 + L) - r3 * (r2 + L)) *
        ((r1 - r3) * (r2 - r4)) := by
  rw [buckmaster_mobius_diff, buckmaster_mobius_diff,
      buckmaster_mobius_diff, buckmaster_mobius_diff]
  grind

/-- Equant hyperbolic dilation E_lam(x) = lam * x preserves cross-ratio identically. -/
theorem equant_dilation_cross_ratio (lam z1 z2 z3 z4 : Int) :
    (lam * z1 - lam * z3) * (lam * z2 - lam * z4) * ((z1 - z4) * (z2 - z3)) =
      (lam * z1 - lam * z4) * (lam * z2 - lam * z3) * ((z1 - z3) * (z2 - z4)) := by
  grind

/-! ## Section 2: Exact Cayley PSU(2) -> SO(3) over Int and Hurwitz 5^k shells -/

def qNorm (a b c d : Int) : Int := a * a + b * b + c * c + d * d

def cay00 (a b c d : Int) : Int := a * a + b * b - c * c - d * d
def cay01 (a b c d : Int) : Int := 2 * (b * c - a * d)
def cay02 (a b c d : Int) : Int := 2 * (b * d + a * c)
def cay10 (a b c d : Int) : Int := 2 * (b * c + a * d)
def cay11 (a b c d : Int) : Int := a * a - b * b + c * c - d * d
def cay12 (a b c d : Int) : Int := 2 * (c * d - a * b)
def cay20 (a b c d : Int) : Int := 2 * (b * d - a * c)
def cay21 (a b c d : Int) : Int := 2 * (c * d + a * b)
def cay22 (a b c d : Int) : Int := a * a - b * b - c * c + d * d

theorem cayley_col0_norm (a b c d : Int) :
    cay00 a b c d * cay00 a b c d + cay10 a b c d * cay10 a b c d +
      cay20 a b c d * cay20 a b c d = qNorm a b c d * qNorm a b c d := by
  simp only [cay00, cay10, cay20, qNorm]
  grind

theorem cayley_col1_norm (a b c d : Int) :
    cay01 a b c d * cay01 a b c d + cay11 a b c d * cay11 a b c d +
      cay21 a b c d * cay21 a b c d = qNorm a b c d * qNorm a b c d := by
  simp only [cay01, cay11, cay21, qNorm]
  grind

theorem cayley_col2_norm (a b c d : Int) :
    cay02 a b c d * cay02 a b c d + cay12 a b c d * cay12 a b c d +
      cay22 a b c d * cay22 a b c d = qNorm a b c d * qNorm a b c d := by
  simp only [cay02, cay12, cay22, qNorm]
  grind

theorem cayley_col01_orth (a b c d : Int) :
    cay00 a b c d * cay01 a b c d + cay10 a b c d * cay11 a b c d +
      cay20 a b c d * cay21 a b c d = 0 := by
  simp only [cay00, cay01, cay10, cay11, cay20, cay21]
  grind

theorem cayley_col02_orth (a b c d : Int) :
    cay00 a b c d * cay02 a b c d + cay10 a b c d * cay12 a b c d +
      cay20 a b c d * cay22 a b c d = 0 := by
  simp only [cay00, cay02, cay10, cay12, cay20, cay22]
  grind

theorem cayley_col12_orth (a b c d : Int) :
    cay01 a b c d * cay02 a b c d + cay11 a b c d * cay12 a b c d +
      cay21 a b c d * cay22 a b c d = 0 := by
  simp only [cay01, cay02, cay11, cay12, cay21, cay22]
  grind

theorem cayley_det_eq_norm_cube (a b c d : Int) :
    cay00 a b c d * (cay11 a b c d * cay22 a b c d - cay12 a b c d * cay21 a b c d) -
    cay01 a b c d * (cay10 a b c d * cay22 a b c d - cay12 a b c d * cay20 a b c d) +
    cay02 a b c d * (cay10 a b c d * cay21 a b c d - cay11 a b c d * cay20 a b c d) =
      qNorm a b c d * qNorm a b c d * qNorm a b c d := by
  simp only [cay00, cay01, cay02, cay10, cay11, cay12, cay20, cay21, cay22, qNorm]
  grind

theorem hurwitz_shell_5_norms :
    qNorm 2 1 0 0 = 5 ∧ qNorm 4 3 0 0 = 25 ∧ qNorm 11 2 0 0 = 125 := by decide

/-- Euler four-square norm multiplicativity closes SO(3, Z[1/5]) under composition. -/
theorem euler_four_square_mul (a b c d e f g h : Int) :
    qNorm (a * e - b * f - c * g - d * h)
          (a * f + b * e + c * h - d * g)
          (a * g - b * h + c * e + d * f)
          (a * h + b * g - c * f + d * e) =
      qNorm a b c d * qNorm e f g h := by
  simp only [qNorm]
  grind

/-! ## Section 3: Tupu Phi(u) = 1 - u^2 obstruction outside PSL(2, R) and Schwarzian derivatives -/

def tupuPhi (u : Int) : Int := 16 - u * u

/-- On nodes (0, 1, 2, 4) (representing 0, 1/4, 1/2, 1), cross-ratio is 3/2
    whereas under Phi(u) = 1 - u^2 (scaled by 16: 16, 15, 12, 0), cross-ratio is 5/4:
    exact rational cross-ratio defect 5/4 - 3/2 = -1/4 != 0. -/
theorem tupu_breaks_cross_ratio_witness :
    let u1 : Int := 0; let u2 : Int := 1; let u3 : Int := 2; let u4 : Int := 4
    let p1 := tupuPhi u1; let p2 := tupuPhi u2; let p3 := tupuPhi u3; let p4 := tupuPhi u4
    ((u1 - u3) * (u2 - u4)) * 2 = ((u1 - u4) * (u2 - u3)) * 3 ∧
    ((p1 - p3) * (p2 - p4)) * 4 = ((p1 - p4) * (p2 - p3)) * 5 ∧
    ((p1 - p3) * (p2 - p4)) * ((u1 - u4) * (u2 - u3)) ≠
      ((p1 - p4) * (p2 - p3)) * ((u1 - u3) * (u2 - u4)) := by
  decide

/-- Universal no-go: NO fractional-linear map (a*u + b)/(c*u + d) can agree with
    16 - u^2 at the four nodes u = 0, 1, 2, 4 (regardless of a, b, c, d in Int). -/
theorem no_mobius_equals_tupu (a b c d : Int)
    (h0 : a * 0 + b = 16 * (c * 0 + d))
    (h1 : a * 1 + b = 15 * (c * 1 + d))
    (h2 : a * 2 + b = 12 * (c * 2 + d))
    (h4 : a * 4 + b = 0 * (c * 4 + d)) :
    a * d - b * c = 0 := by
  have hc0 : c = 0 ∧ d = 0 ∧ a = 0 ∧ b = 0 := by omega
  grind

/-- Ramified degree-2 symmetry: Phi(u) = Phi(-u) everywhere and derivative -2u vanishes at 0. -/
theorem tupu_even_ramified (u : Int) :
    1 - (-u) ^ 2 = 1 - u ^ 2 ∧ (-2 : Int) * 0 = 0 := by
  grind

/-- Exact Schwarzian numerator 2*d1*d3 - 3*d2^2 = 0 for Buckmaster Mobius M_L(r) = r/(r+L).
    Cleared by (r + L)^6: d1 = L*(r+L)^2, d2 = -2*L*(r+L), d3 = 6*L. -/
theorem schwarzian_mobius_zero (L s : Int) :
    let d1 := L * s ^ 2
    let d2 := -2 * L * s
    let d3 := 6 * L
    2 * d1 * d3 - 3 * d2 ^ 2 = 0 := by
  dsimp only
  grind

/-- Exact Schwarzian identity S[tan] = 2 identically in t = tan(x):
    d1 = 1 + t^2, d2 = 2*t*(1+t^2), d3 = 2*(1+t^2)*(1 + 3*t^2),
    so 2*d1*d3 - 3*d2^2 = 4*d1^2 (i.e. d3/d1 - (3/2)*(d2/d1)^2 = 2). -/
theorem schwarzian_tan_const_two (t : Int) :
    let d1 := 1 + t ^ 2
    let d2 := 2 * t * d1
    let d3 := 2 * d1 * (1 + 3 * t ^ 2)
    2 * d1 * d3 - 3 * d2 ^ 2 = 4 * d1 ^ 2 := by
  dsimp only
  grind

/-- Exact Schwarzian double pole S[1 - u^2] = -3 / (2 u^2):
    d1 = -2*u, d2 = -2, d3 = 0 => u^2 * (2*d1*d3 - 3*d2^2) = -3 * d1^2. -/
theorem schwarzian_tupu_double_pole (u : Int) :
    let d1 := -2 * u
    let d2 : Int := -2
    let d3 : Int := 0
    u ^ 2 * (2 * d1 * d3 - 3 * d2 ^ 2) = -3 * d1 ^ 2 := by
  dsimp only
  grind

/-- Exact Schwarzian range of sinh(s) (inverse of arcsinh):
    S[sinh] = 1 - (3/2)*th^2 lies strictly in (-1/2, 1] for all rational |th| < 1
    (cleared by 2*d^2 with th = n/d and n^2 < d^2). -/
theorem schwarzian_sinh_bounded (n d : Int) (hnd : n ^ 2 < d ^ 2) :
    -d ^ 2 < 2 * d ^ 2 - 3 * n ^ 2 ∧ 2 * d ^ 2 - 3 * n ^ 2 ≤ 2 * d ^ 2 := by
  have hn2 : 0 ≤ n ^ 2 := by
    have h : n ^ 2 = n * n := by grind
    rw [h]
    by_cases hn : 0 ≤ n
    · exact Int.mul_nonneg hn hn
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

/-! ## Section 4: Mobius + Tupu (1 - t = v^2) denominator coercivity and pole geometry -/

/-- Exact sum-of-squares identity for the MT chart denominator D(v) = (1 - v^2)^2 + v^4
    at rational v = n/d (cleared by 2*d^4): 2*((d^2 - n^2)^2 + n^4) = (2*n^2 - d^2)^2 + d^4. -/
theorem mt_denom_sos_identity (n d : Int) :
    2 * ((d ^ 2 - n ^ 2) ^ 2 + n ^ 4) = (2 * n ^ 2 - d ^ 2) ^ 2 + d ^ 4 := by
  grind

/-- Universal coercivity lower bound D(v) >= 1/2 for ALL rational v = n/d:
    d^4 <= 2 * ((d^2 - n^2)^2 + n^4), so the MT pullback never approaches a branch point. -/
theorem mt_denom_ge_half (n d : Int) :
    d ^ 4 ≤ 2 * ((d ^ 2 - n ^ 2) ^ 2 + n ^ 4) := by
  rw [mt_denom_sos_identity]
  have hsq : 0 ≤ (2 * n ^ 2 - d ^ 2) ^ 2 := by
    let z := 2 * n ^ 2 - d ^ 2
    have h : z ^ 2 = z * z := by grind
    change 0 ≤ z ^ 2
    rw [h]
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

/-- Strict positivity D(v) > 0 for every rational v = n/d with d != 0. -/
theorem mt_denom_pos (n d : Int) (hd : d ≠ 0) :
    0 < (d ^ 2 - n ^ 2) ^ 2 + n ^ 4 := by
  have hge := mt_denom_ge_half n d
  have hd2_pos : 0 < d ^ 2 := by
    have h : d ^ 2 = d * d := by grind
    rw [h]
    by_cases hp : 0 < d
    · exact Int.mul_pos hp hp
    · have hn : d < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg hn hn
  have hd4_pos : 0 < d ^ 4 := by
    have h : d ^ 4 = d ^ 2 * d ^ 2 := by grind
    rw [h]
    exact Int.mul_pos hd2_pos hd2_pos
  omega

/-- Exact complex pole mapping under z = 2t - 1 = (r - 1)/(r + 1):
    at r = i, (r - 1) = (-1, 1) and i*(r + 1) = (-1, 1), so z(i) = i identically. -/
theorem mobius_pole_image_i :
    ((-1 : Int) = 0 * 1 - 1 * 1) ∧ ((1 : Int) = 0 * 1 + 1 * 1) := by decide

/-- Exact Bernstein ellipse algebraic equation for z = +-i:
    rho = 1 + sqrt(2) satisfies (rho - 1)^2 = 2 iff rho^2 - 2*rho - 1 = 0,
    and 241/100 < rho < 242/100 (verified in exact Int). -/
theorem bernstein_rho_mobius_bounds :
    (241 - 100 : Int) ^ 2 < 2 * 100 ^ 2 ∧ 2 * 100 ^ 2 < (242 - 100 : Int) ^ 2 := by decide

/-- Exact algebraic desingularization of fractional decay (1 + r^2)^(-1/4) under MT (1 - t = v^2):
    r = (d^2 - n^2) / n^2 => (1 + r^2) * n^4 = (d^2 - n^2)^2 + n^4,
    Motivating identity only: the theorem below checks reordering of the summands, not the fractional-power substitution. -/
theorem mt_fractional_fourth_power (n d : Int) :
    n ^ 4 * (n ^ 4 + (d ^ 2 - n ^ 2) ^ 2) =
      n ^ 4 * ((d ^ 2 - n ^ 2) ^ 2 + n ^ 4) := by
  grind

/-! ## Section 5: Polar Puiseux secant blowup vs Tupu bounded secant and sharp Legendre M2 -/

/-- Exact polar secant blowup for Q(x) = sqrt(1 - x^2) near x = 1:
    for ANY proposed rational Lipschitz / Markov bound M = a / b (b != 0),
    taking h = b^2 / (a^2 + b^2) gives (Q(1 - h) / h)^2 = (2 - h) / h = (2*a^2 + b^2) / b^2 > (a/b)^2.
    The theorem below checks only the cleared integer identities; no actual secant or limit is defined. -/
theorem polar_x_secant_blowup (a b : Int) (hb : b ≠ 0) :
    2 * (a ^ 2 + b ^ 2) - b ^ 2 = 2 * a ^ 2 + b ^ 2 ∧
    a ^ 2 < 2 * a ^ 2 + b ^ 2 := by
  have ha2 : 0 ≤ a ^ 2 := by
    have h : a ^ 2 = a * a := by grind
    rw [h]
    by_cases ha : 0 ≤ a
    · exact Int.mul_nonneg ha ha
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hb2 : 0 < b ^ 2 := by
    have h : b ^ 2 = b * b := by grind
    rw [h]
    by_cases hp : 0 < b
    · exact Int.mul_pos hp hp
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  exact ⟨by grind, by omega⟩

/-- The witness step h = b^2 / (a^2 + b^2) lies strictly inside (0, 1) for all a, b > 0. -/
theorem polar_x_secant_step_in_unit (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    0 < b ^ 2 ∧ b ^ 2 < a ^ 2 + b ^ 2 := by
  have ha2 : 0 < a ^ 2 := by
    have h : a ^ 2 = a * a := by grind
    rw [h]
    exact Int.mul_pos ha ha
  have hb2 : 0 < b ^ 2 := by
    have h : b ^ 2 = b * b := by grind
    rw [h]
    exact Int.mul_pos hb hb
  exact ⟨hb2, by omega⟩

/-- Contrast in Tupu u-coordinates (x = 1 - u^2): (Q(u) / u)^2 = 2 - u^2 <= 2
    The theorem below checks only the integer inequality 2*d^2 - n^2 <= 2*d^2, not a function bound. -/
theorem polar_u_secant_bounded (n d : Int) :
    2 * d ^ 2 - n ^ 2 ≤ 2 * d ^ 2 := by
  have hn2 : 0 ≤ n ^ 2 := by
    have h : n ^ 2 = n * n := by grind
    rw [h]
    by_cases hn : 0 ≤ n
    · exact Int.mul_nonneg hn hn
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

/-- Exact Legendre second-derivative Markov sharpening:
    |P_k''(1)| = (k-1)*k*(k+1)*(k+2)/8 <= k^2*(k^2 - 1)/3 for every k >= 0
    (cleared by 24, with exact factorized gap k*(k-1)*(k+1)*(5*k - 6)). -/
theorem legendre_m2_sharper_than_markov (k : Int) (hk : 0 ≤ k) :
    3 * (k - 1) * k * (k + 1) * (k + 2) ≤ 8 * k ^ 2 * (k ^ 2 - 1) := by
  have hdiff :
      8 * k ^ 2 * (k ^ 2 - 1) - 3 * (k - 1) * k * (k + 1) * (k + 2) =
        k * (k - 1) * (k + 1) * (5 * k - 6) := by
    grind
  by_cases hk0 : k = 0
  · subst hk0; decide
  · by_cases hk1 : k = 1
    · subst hk1; decide
    · have hk2 : 2 ≤ k := by omega
      have h1 : 0 < k * (k - 1) := Int.mul_pos (by omega) (by omega)
      have h2 : 0 < k * (k - 1) * (k + 1) := Int.mul_pos h1 (by omega)
      have h3 : 0 < k * (k - 1) * (k + 1) * (5 * k - 6) := Int.mul_pos h2 (by omega)
      omega
