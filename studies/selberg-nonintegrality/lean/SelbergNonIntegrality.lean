/-
Unconditional local arithmetic rigidity for Henriksson's degree-25 factor.

The polynomial is P(t,X) = 1 - tX - X^24(X-t). Its quotient by 1-X
has 23 intermediate coefficients 1-t, hence Q(1)=25-23t and Q(-1)=1+t.
The upper necessary bound 25/23 is sharper than 12/11.

The strict-tail and finite-product lemmas are the arithmetic core of a
pole obstruction argument. The analytic continuation step and the
construction of a global off-line zero are out of scope for this file.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

noncomputable section
namespace SelbergNonIntegrality

/-! ## 1. Local factor algebra (`P_t`) -/

/-- Henriksson's local degree-25 Selberg-class factor. -/
def P (t : ℝ) (X : ℂ) : ℂ := 1 - t * X - X ^ 24 * (X - t)

theorem P_expand (t : ℝ) (X : ℂ) : P t X = 1 - t * X + t * X ^ 24 - X ^ 25 := by
  unfold P; ring

/-- Exact factorization: P_t(X) = (1 - X^25) - tX(1 - X^23). -/
theorem P_factor (t : ℝ) (X : ℂ) : P t X = (1 - X ^ 25) - t * X * (1 - X ^ 23) := by
  rw [P_expand]; ring

/-- Integral collapse of the local factor: coefficient 0 gives P_0(X) = 1 - X^25. -/
theorem P_zero (X : ℂ) : P 0 X = 1 - X ^ 25 := by
  simp [P_expand]

theorem P_at_zero (t : ℝ) : P t 0 = 1 := by
  unfold P; ring

/-- X = 1 is a root of P_t for EVERY parameter t. -/
theorem P_one_root (t : ℝ) : P t 1 = 0 := by
  rw [P_expand]; ring

theorem P_negative (X : ℂ) : P (-1) X = (1 + X) * (1 - X ^ 24) := by
  rw [P_expand, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- Reciprocal symmetry: roots come in pairs X, 1/X (up to sign). -/
theorem P_reciprocal (t : ℝ) {X : ℂ} (hX : X ≠ 0) : X ^ 25 * P t (1 / X) = -P t X := by
  simp only [P_expand]
  field_simp [hX]
  ring

/-! ## 2. Integral collapse: the only integer in the strict tail window (-1, 1) is 0 -/

theorem int_collapse {t : ℤ} (ht : |t| < 1) : t = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  omega

/-- A real coefficient that is an integer cast and lies in the strict tail window
|t| < 1 must vanish. -/
theorem intCast_collapse {t : ℝ} (hint : ∃ n : ℤ, (n : ℝ) = t) (ht : |t| < 1) : t = 0 := by
  rcases hint with ⟨n, rfl⟩
  have h' : ((|n| : ℤ) : ℝ) < 1 := by simpa only [Int.cast_abs] using ht
  have h : |n| < 1 := by exact_mod_cast h'
  have hn : n = 0 := int_collapse h
  simp [hn]

/-! ## 3. Strict-tail dichotomy for prime-indexed coefficients -/

/-- **Integral-collapse of the strict tail.** If all sufficiently large prime
coefficients are integers satisfying the strict tail bound |t_p| < 1, then they
are eventually ZERO: the continuous radial perturbation collapses. -/
theorem tail_eventually_zero (t : ℕ → ℝ)
    (hbound : ∀ p, p.Prime → |t p| < 1)
    (hint : ∃ N : ℕ, ∀ p, p.Prime → N ≤ p → ∃ n : ℤ, (n : ℝ) = t p) :
    ∃ N : ℕ, ∀ p, p.Prime → N ≤ p → t p = 0 := by
  rcases hint with ⟨N, hN⟩
  refine ⟨N, fun p hp hNp => ?_⟩
  exact intCast_collapse (hN p hp hNp) (hbound p hp)

/-- Collapsed local factor: once the tail coefficient vanishes, the local factor
is exactly P_0(X) = 1 - X^25. -/
theorem tail_collapse_local_factor (t : ℕ → ℝ)
    (hbound : ∀ p, p.Prime → |t p| < 1)
    (hint : ∃ N : ℕ, ∀ p, p.Prime → N ≤ p → ∃ n : ℤ, (n : ℝ) = t p) :
    ∃ N : ℕ, ∀ p, p.Prime → N ≤ p → ∀ X : ℂ, P (t p) X = 1 - X ^ 25 := by
  rcases tail_eventually_zero t hbound hint with ⟨N, hN⟩
  refine ⟨N, fun p hp hNp X => ?_⟩
  rw [hN p hp hNp]
  exact P_zero X

/-- **Strict tail non-integrality (headline theorem).**
Let t : ℕ → ℝ be prime-indexed local coefficients in the strict tail window
|t_p| < 1. If infinitely many primes carry a nonzero coefficient (stated in the
unbounded formulation: for every N there is a prime p ≥ N with t_p ≠ 0), then
infinitely many primes carry a NON-INTEGRAL coefficient.
Contrapositive: integrality of all but finitely many strict-tail coefficients
forces the tail to vanish (tail_eventually_zero), collapsing every local factor
to 1 - X^25 and destroying the continuous perturbation. -/
theorem infinitely_many_nonintegral_prime_coeffs (t : ℕ → ℝ)
    (hbound : ∀ p, p.Prime → |t p| < 1)
    (hinf : ∀ N : ℕ, ∃ p, p.Prime ∧ N ≤ p ∧ t p ≠ 0) :
    ∀ N : ℕ, ∃ p, p.Prime ∧ N ≤ p ∧ ∀ n : ℤ, (n : ℝ) ≠ t p := by
  intro N
  by_contra! h
  rcases tail_eventually_zero t hbound ⟨N, h⟩ with ⟨M, hM⟩
  rcases hinf M with ⟨p, hp, hMp, hpne⟩
  exact hpne (hM p hp hMp)

/-! ## 4. Exact unit-circle result for |t| ≤ 1 -/

theorem modulus_identity (t : ℝ) (X : ℂ) :
    ‖1 - t * X‖ ^ 2 - ‖X - (t : ℂ)‖ ^ 2 = (1 - t ^ 2) * (1 - ‖X‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem no_inner_root {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hx : ‖X‖ < 1) : P t X ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hd : 1 - t * X ≠ 0 := by
    intro hz
    have hu : ‖(t : ℂ) * X‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg X) ht) hx
    rw [← sub_eq_zero.mp hz, norm_one] at hu
    exact (lt_irrefl _ hu)
  have he' : X - (t : ℂ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hd he
  have hlt : ‖1 - t * X‖ < ‖X - (t : ℂ)‖ := by
    rw [he, norm_mul, norm_pow]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr he')
      (pow_lt_one₀ (norm_nonneg X) hx (by decide : (24 : ℕ) ≠ 0))
  have h1 : 0 ≤ 1 - t ^ 2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    nlinarith
  have h2 : 0 ≤ 1 - ‖X‖ ^ 2 := by nlinarith [norm_nonneg X]
  have h3 := mul_nonneg h1 h2
  rw [← modulus_identity] at h3
  nlinarith [norm_nonneg (1 - (t : ℂ) * X)]

theorem root_on_circle {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (h : P t X = 0) : ‖X‖ = 1 := by
  rcases lt_trichotomy ‖X‖ 1 with hi | he | ho
  · exact (no_inner_root ht hi h).elim
  · exact he
  · have hx : X ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsmall : ‖1 / X‖ < 1 := by
      rw [norm_div, norm_one]
      exact (div_lt_one (by linarith : 0 < ‖X‖)).mpr ho
    have hh := P_reciprocal t hx
    rw [h, neg_zero] at hh
    exact (no_inner_root ht hsmall ((mul_eq_zero.mp hh).resolve_left
      (pow_ne_zero _ hx))).elim


theorem root_margin_lower {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hX : P t X = 0) :
    4/5 < ‖X‖ := by
  rw [root_on_circle ht hX]
  norm_num

theorem root_margin_upper {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hX : P t X = 0) :
    ‖X‖ < 5/4 := by
  rw [root_on_circle ht hX]
  norm_num

theorem root_annulus_margin {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hX : P t X = 0) :
    4/5 < ‖X‖ ∧ ‖X‖ < 5/4 :=
  ⟨root_margin_lower ht hX, root_margin_upper ht hX⟩

/-! ## 5. Non-vanishing tail obstruction (elementary core of the pole argument) -/

/-- For every finite set T of primes, the collapsed right-hand side
∏_{p∈T} (1 - 1/p) is strictly positive — each factor is ≥ 1/2 since p ≥ 2.
This is the elementary arithmetic core of the finite-support pole obstruction:
the collapsed product can never vanish, so it cannot absorb the ζ(25s) pole
at s = 1/25 (the analytic half of that argument is out of scope for this
standalone file). -/
theorem prod_one_sub_inv_prime_pos (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    0 < ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hT p hp).one_lt
  have hpos : 0 < (p : ℝ) := by linarith
  have hinv : (p : ℝ)⁻¹ < 1 := by
    rw [← one_div, div_lt_one hpos]
    exact hp1
  linarith

/-! ## 6. Exact quotient, root location and integral coefficients -/

/-- The quotient by 1-X, over any commutative ring. -/
def Q {R : Type*} [CommRing R] (t x : R) : R :=
  1 + (1 - t) * (∑ k ∈ Finset.range 23, x ^ (k + 1)) + x ^ 24

theorem factor_identity {R : Type*} [CommRing R] (t x : R) :
    1 - t*x + t*x^24 - x^25 = (1-x) * Q t x := by
  have hs : (∑ k ∈ Finset.range 23, x ^ (k + 1)) =
      (∑ k ∈ Finset.range 23, x ^ k) * x := by
    rw [Finset.sum_mul]
    simp only [pow_succ]
  have hg := geom_sum_mul_neg x 23
  unfold Q
  rw [hs]
  linear_combination (t - 1) * x * hg

theorem P_factor_Q (t : ℝ) (x : ℂ) :
    P t x = (1-x) * Q (t : ℂ) x := by
  rw [P_expand]
  exact factor_identity _ _

theorem Q_at_zero (t : ℝ) : Q t 0 = 1 := by
  simp [Q]

theorem Q_at_one (t : ℝ) : Q t 1 = 25 - 23*t := by
  simp [Q]
  ring

theorem Q_at_neg_one (t : ℝ) : Q t (-1) = 1+t := by
  norm_num [Q, Finset.sum_range_succ]
  ring

theorem Q_continuous (t : ℝ) : Continuous (Q t : ℝ → ℝ) := by
  unfold Q
  have hsum : Continuous (fun x : ℝ => ∑ k ∈ Finset.range 23, x^(k+1)) :=
    continuous_finsetSum _ (fun k _ => continuous_id.pow (k+1))
  exact (continuous_const.add (continuous_const.mul hsum)).add (continuous_id.pow 24)

theorem positive_inner_root {t : ℝ} (ht : 25/23 < t) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ P t (r : ℂ) = 0 := by
  have h0 : Q t 1 < 0 := by rw [Q_at_one]; linarith
  have h1 : 0 < Q t 0 := by rw [Q_at_zero]; norm_num
  obtain ⟨r, hr, hz⟩ := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 1)
    (by norm_num) (Q_continuous t).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (Q t 1) (Q t 0) from ⟨h0, h1⟩)
  have h := factor_identity t r
  rw [hz, mul_zero] at h
  refine ⟨r, hr.1, hr.2, ?_⟩
  rw [P_expand]
  exact_mod_cast h

theorem negative_inner_root {t : ℝ} (ht : t < -1) :
    ∃ r : ℝ, -1 < r ∧ r < 0 ∧ P t (r : ℂ) = 0 := by
  have h0 : Q t (-1) < 0 := by rw [Q_at_neg_one]; linarith
  have h1 : 0 < Q t 0 := by rw [Q_at_zero]; norm_num
  obtain ⟨r, hr, hz⟩ := intermediate_value_Ioo (a := (-1 : ℝ)) (b := 0)
    (by norm_num) (Q_continuous t).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (Q t (-1)) (Q t 0) from ⟨h0, h1⟩)
  have h := factor_identity t r
  rw [hz, mul_zero] at h
  refine ⟨r, hr.1, hr.2, ?_⟩
  rw [P_expand]
  exact_mod_cast h

theorem outer_root_of_inner {t r : ℝ} (hr : r ≠ 0) (habs : |r| < 1)
    (hz : P t (r : ℂ) = 0) : ∃ x : ℝ, 1 < |x| ∧ P t (x : ℂ) = 0 := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hrec := P_reciprocal t hc
  rw [hz, neg_zero] at hrec
  have hroot := (mul_eq_zero.mp hrec).resolve_left (pow_ne_zero _ hc)
  refine ⟨1/r, ?_, ?_⟩
  · rw [abs_div, abs_one]
    exact (lt_div_iff₀ (abs_pos.mpr hr)).2 (by simpa using habs)
  · push_cast
    exact hroot

theorem outer_real_root {t : ℝ} (ht : t < -1 ∨ 25/23 < t) :
    ∃ x : ℝ, 1 < |x| ∧ P t (x : ℂ) = 0 := by
  rcases ht with ht | ht
  · obtain ⟨r, hl, hu, hz⟩ := negative_inner_root ht
    exact outer_root_of_inner (ne_of_lt hu) (abs_lt.mpr ⟨hl, by linarith⟩) hz
  · obtain ⟨r, hl, hu, hz⟩ := positive_inner_root ht
    exact outer_root_of_inner (ne_of_gt hl) (abs_lt.mpr ⟨by linarith, hu⟩) hz

theorem unit_circle_parameter_bound {t : ℝ}
    (h : ∀ x : ℂ, P t x = 0 → ‖x‖ = 1) : -1 ≤ t ∧ t ≤ 25/23 := by
  constructor
  · by_contra! ht
    obtain ⟨r, hr, hz⟩ := outer_real_root (Or.inl ht)
    have he := h (r : ℂ) hz
    rw [Complex.norm_real, Real.norm_eq_abs] at he
    linarith
  · by_contra! ht
    obtain ⟨r, hr, hz⟩ := outer_real_root (Or.inr ht)
    have he := h (r : ℂ) hz
    rw [Complex.norm_real, Real.norm_eq_abs] at he
    linarith

theorem integer_outer_root (n : ℤ) (hn : n ≤ -2 ∨ 2 ≤ n) :
    ∃ x : ℝ, 1 < |x| ∧ P (n : ℝ) (x : ℂ) = 0 := by
  apply outer_real_root
  rcases hn with hn | hn
  · left
    have h : (n : ℝ) ≤ -2 := by exact_mod_cast hn
    linarith
  · right
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem P_positive (x : ℂ) : P 1 x = (1-x)*(1+x^24) := by
  rw [P_expand]
  push_cast
  ring

theorem integer_parameter_iff (n : ℤ) :
    (∀ x : ℂ, P (n : ℝ) x = 0 → ‖x‖ = 1) ↔
      n = -1 ∨ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    obtain ⟨hl, hu⟩ := unit_circle_parameter_bound h
    have hl' : (-1 : ℤ) ≤ n := by exact_mod_cast hl
    have hu' : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
    omega
  · rintro (rfl | rfl | rfl) x hx <;> apply root_on_circle _ hx <;> norm_num

theorem root_of_unity_neg_one {x : ℂ} (hx : P (-1) x = 0) : x^24 = 1 := by
  rw [P_negative] at hx
  rcases mul_eq_zero.mp hx with h | h
  · have he : x = -1 := by linear_combination h
    rw [he]
    norm_num
  · exact (sub_eq_zero.mp h).symm

theorem root_of_unity_zero {x : ℂ} (hx : P 0 x = 0) : x^25 = 1 := by
  rw [P_zero] at hx
  exact (sub_eq_zero.mp hx).symm

theorem root_of_unity_one {x : ℂ} (hx : P 1 x = 0) : x^48 = 1 := by
  rw [P_positive] at hx
  rcases mul_eq_zero.mp hx with h | h
  · rw [(sub_eq_zero.mp h).symm]
    norm_num
  · have he : x^24 = -1 := by linear_combination h
    rw [show (48 : ℕ) = 24*2 by decide, pow_mul, he]
    norm_num

/-- The actual polynomial, so coefficient integrality is a statement about ℤ[X]. -/
def PPoly {R : Type*} [CommRing R] (t : R) : Polynomial R :=
  1 - Polynomial.C t * Polynomial.X + Polynomial.C t * Polynomial.X^24 - Polynomial.X^25

theorem PPoly_eval (t : ℝ) (x : ℂ) :
    (PPoly (t : ℂ)).eval x = P t x := by
  simp [PPoly, P_expand]

theorem PPoly_coeff_one (t : ℝ) : (PPoly t).coeff 1 = -t := by
  simp only [PPoly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num

theorem PPoly_factor_Q (t : ℝ) :
    PPoly t = (1 - Polynomial.X) * Q (Polynomial.C t) Polynomial.X :=
  factor_identity _ _

def IntegralCoefficients (t : ℝ) : Prop :=
  ∃ f : Polynomial ℤ, f.map (Int.castRingHom ℝ) = PPoly t

theorem integral_coefficients_iff (t : ℝ) :
    IntegralCoefficients t ↔ ∃ n : ℤ, (n : ℝ) = t := by
  constructor
  · rintro ⟨f, hf⟩
    have h := congrArg (fun g : Polynomial ℝ => g.coeff 1) hf
    rw [Polynomial.coeff_map, PPoly_coeff_one] at h
    change ((f.coeff 1 : ℤ) : ℝ) = -t at h
    refine ⟨-(f.coeff 1), ?_⟩
    push_cast
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨PPoly n, by simp [PPoly]⟩

theorem nonintegral_window {t : ℝ} (hl : 1 < t) (hu : t ≤ 12/11) :
    ¬ IntegralCoefficients t := by
  rw [integral_coefficients_iff]
  rintro ⟨n, rfl⟩
  have h1 : (1 : ℤ) < n := by exact_mod_cast hl
  have h2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
  omega

theorem integral_unit_circle_rigidity {t : ℝ} (hi : IntegralCoefficients t)
    (hc : ∀ x : ℂ, P t x = 0 → ‖x‖ = 1) :
    (t = -1 ∨ t = 0 ∨ t = 1) ∧
      ∀ x : ℂ, P t x = 0 → ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  obtain ⟨n, rfl⟩ := (integral_coefficients_iff t).mp hi
  rcases (integer_parameter_iff n).mp hc with rfl | rfl | rfl
  · norm_num
    exact fun x hx => ⟨24, by decide, root_of_unity_neg_one hx⟩
  · norm_num
    exact fun x hx => ⟨25, by decide, root_of_unity_zero hx⟩
  · norm_num
    exact fun x hx => ⟨48, by decide, root_of_unity_one hx⟩


end SelbergNonIntegrality
end

#print axioms SelbergNonIntegrality.P_expand
#print axioms SelbergNonIntegrality.P_factor
#print axioms SelbergNonIntegrality.P_zero
#print axioms SelbergNonIntegrality.P_at_zero
#print axioms SelbergNonIntegrality.P_one_root
#print axioms SelbergNonIntegrality.P_negative
#print axioms SelbergNonIntegrality.P_reciprocal
#print axioms SelbergNonIntegrality.int_collapse
#print axioms SelbergNonIntegrality.intCast_collapse
#print axioms SelbergNonIntegrality.tail_eventually_zero
#print axioms SelbergNonIntegrality.tail_collapse_local_factor
#print axioms SelbergNonIntegrality.infinitely_many_nonintegral_prime_coeffs
#print axioms SelbergNonIntegrality.modulus_identity
#print axioms SelbergNonIntegrality.no_inner_root
#print axioms SelbergNonIntegrality.root_on_circle
#print axioms SelbergNonIntegrality.root_margin_lower
#print axioms SelbergNonIntegrality.root_margin_upper
#print axioms SelbergNonIntegrality.root_annulus_margin
#print axioms SelbergNonIntegrality.prod_one_sub_inv_prime_pos
#print axioms SelbergNonIntegrality.factor_identity
#print axioms SelbergNonIntegrality.P_factor_Q
#print axioms SelbergNonIntegrality.Q_at_zero
#print axioms SelbergNonIntegrality.Q_at_one
#print axioms SelbergNonIntegrality.Q_at_neg_one
#print axioms SelbergNonIntegrality.Q_continuous
#print axioms SelbergNonIntegrality.positive_inner_root
#print axioms SelbergNonIntegrality.negative_inner_root
#print axioms SelbergNonIntegrality.outer_root_of_inner
#print axioms SelbergNonIntegrality.outer_real_root
#print axioms SelbergNonIntegrality.unit_circle_parameter_bound
#print axioms SelbergNonIntegrality.integer_outer_root
#print axioms SelbergNonIntegrality.P_positive
#print axioms SelbergNonIntegrality.integer_parameter_iff
#print axioms SelbergNonIntegrality.root_of_unity_neg_one
#print axioms SelbergNonIntegrality.root_of_unity_zero
#print axioms SelbergNonIntegrality.root_of_unity_one
#print axioms SelbergNonIntegrality.PPoly_eval
#print axioms SelbergNonIntegrality.PPoly_coeff_one
#print axioms SelbergNonIntegrality.PPoly_factor_Q
#print axioms SelbergNonIntegrality.integral_coefficients_iff
#print axioms SelbergNonIntegrality.nonintegral_window
#print axioms SelbergNonIntegrality.integral_unit_circle_rigidity
