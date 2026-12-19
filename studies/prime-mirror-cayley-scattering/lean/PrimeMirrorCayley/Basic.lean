/-
Theorems 1–4: the elementary backbone of the prime-mirror scattering picture.

Four unconditional identities and one CONDITIONAL confinement lemma (Theorem 4).
Theorem 4 assumes the existence of a nonzero square-summable fixed vector
`η = W Z(ρ) η`; that hypothesis is exactly the step this development does not
supply. Nothing here proves, or is evidence for, the Riemann Hypothesis.
-/
import Mathlib

open Real MeasureTheory intervalIntegral Finset
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace PrimeMirrorCayley

/-! ## Theorem 1: quadratic area law -/

/-- The `1/r` cancellation `(1 - r₀/r)·r = r - r₀` for `r ≠ 0`. -/
theorem T1_area_cancel (r₀ r : ℝ) (hr : r ≠ 0) : (1 - r₀ / r) * r = r - r₀ := by
  field_simp

/-- Algebraic integrand: `∫_{r₀}^{R} 2π (r - r₀) dr = π (R - r₀)²`. -/
theorem T1_area_law_algebraic (r₀ R : ℝ) :
    ∫ r in r₀..R, 2 * π * (r - r₀) = π * (R - r₀) ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => 2 * π * x) r₀,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Original integrand: `∫_{r₀}^{R} 2π (1 - r₀/r) r dr = π (R - r₀)²` for ALL real `r₀, R`
(the integrand differs from `2π(r - r₀)` only at the null point `r = 0`). -/
theorem T1_area_law (r₀ R : ℝ) :
    ∫ r in r₀..R, 2 * π * ((1 - r₀ / r) * r) = π * (R - r₀) ^ 2 := by
  rw [← T1_area_law_algebraic r₀ R]
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem volume
  filter_upwards [h0] with x hx _
  rw [T1_area_cancel r₀ x hx]

/-! ## Theorem 2: totient primitive-direction seam -/

/-- `φ(n)/n = ∏_{p ∣ n} (1 - 1/p)` in `ℚ`, for `n ≥ 1`. -/
theorem T2_totient_seam_product (n : ℕ) (hn : 1 ≤ n) :
    (n.totient : ℚ) / n = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.totient_eq_mul_prod_factors n]
  field_simp

/-- Dirichlet-convolution form: `Σ_{d ∣ n} μ(d)/d = φ(n)/n` in `ℚ`, for `n ≥ 1`. -/
theorem T2_totient_seam_moebius (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (μ d : ℚ) / d = (n.totient : ℚ) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun m => (m.totient : ℚ)) (g := fun m => (m : ℚ))).mp
      (fun m _ => by exact_mod_cast Nat.sum_totient m) n (by omega)
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℚ) * (b : ℚ))] at hinv
  rw [← hinv, eq_div_iff hn', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hdn hd0]
  field_simp

/-! ## Theorem 3: single-prime conservative Julia cell and strict sign gap -/

/-- Conservative Julia matrix `J(r) = [[-r, √(1-r²)], [√(1-r²), r]]`. -/
def julia (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-r, √(1 - r ^ 2); √(1 - r ^ 2), r]

/-- Redheffer/Schur reflection `S(r,z) = (z - r)/(1 - r z)`. -/
def reflS (r : ℝ) (z : ℂ) : ℂ := (z - r) / (1 - r * z)

/-- (a) `J(r)` is symmetric. -/
theorem T3a_julia_symm (r : ℝ) : (julia r).transpose = julia r := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- (a) `J(r)² = I` (hence orthogonal, being symmetric) for `|r| ≤ 1`. -/
theorem T3a_julia_sq (r : ℝ) (hr : r ^ 2 ≤ 1) : julia r * julia r = 1 := by
  have hc : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [julia, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc]

theorem T3a_julia_orthogonal (r : ℝ) (hr : r ^ 2 ≤ 1) :
    (julia r).transpose * julia r = 1 := by
  rw [T3a_julia_symm, T3a_julia_sq r hr]

/-- (b) Exact norm-defect identity, for real `r` and `1 - r z ≠ 0`:
`1 - |S|² = (1 - r²)(1 - |z|²)/|1 - r z|²`. -/
theorem T3b_norm_defect (r : ℝ) (z : ℂ) (hz : 1 - (r : ℂ) * z ≠ 0) :
    1 - Complex.normSq (reflS r z) =
      (1 - r ^ 2) * (1 - Complex.normSq z) / Complex.normSq (1 - (r : ℂ) * z) := by
  have hn : Complex.normSq (1 - (r : ℂ) * z) ≠ 0 := by
    simpa [Complex.normSq_eq_zero] using hz
  rw [reflS, Complex.normSq_div, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- Redheffer loading of `J(r)` by the delay `z` on port 2 reproduces `S(r,z)`:
`J₁₁ + J₁₂ z (1 - J₂₂ z)⁻¹ J₂₁ = (z - r)/(1 - r z)` (for `r² ≤ 1`, `1 - r z ≠ 0`). -/
theorem T3_redheffer_load (r : ℝ) (hr : r ^ 2 ≤ 1) (z : ℂ) (hz : 1 - (r : ℂ) * z ≠ 0) :
    ((julia r 0 0 : ℝ) : ℂ) + (julia r 0 1 : ℝ) * z * (1 - (julia r 1 1 : ℝ) * z)⁻¹ *
      (julia r 1 0 : ℝ) = reflS r z := by
  have hc : (√(1 - r ^ 2) : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  simp only [julia, reflS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  field_simp
  linear_combination z * hc

/-- Cell radius `r_p = p^{-1/2}` and delay `z_p(s) = p^{1/2 - s}`. -/
def rp (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
def zp (p : ℕ) (s : ℂ) : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - s)

/-- (c)/(d) Euler pivot: `r_p · z_p(s) = p^{-s}`. -/
theorem T3d_pivot (p : ℕ) (hp : 0 < p) (s : ℂ) :
    (rp p : ℂ) * zp p s = (p : ℂ) ^ (-s) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [rp, zp, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast,
    ← Complex.cpow_add _ _ hp']
  congr 1; push_cast; ring

/-- (d) Adjacent arithmetic factor: `1 - r_p² p^{-s} = 1 - p^{-s-1}`. -/
theorem T3d_adjacent (p : ℕ) (hp : 0 < p) (s : ℂ) :
    1 - ((rp p : ℂ)) ^ 2 * (p : ℂ) ^ (-s) = 1 - (p : ℂ) ^ (-s - 1) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hr2 : ((rp p : ℂ)) ^ 2 = (p : ℂ) ^ (-1 : ℂ) := by
    rw [rp, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, ← Complex.cpow_nat_mul]
    congr 1; push_cast; ring
  rw [hr2, ← Complex.cpow_add _ _ hp']
  congr 2; ring

/-- (d) The local ratio `(1 - r_p² p^{-s}) / (1 - r_p z_p(s)) = (1 - p^{-s-1})/(1 - p^{-s})`. -/
theorem T3d_local_ratio (p : ℕ) (hp : 0 < p) (s : ℂ) :
    (1 - ((rp p : ℂ)) ^ 2 * (p : ℂ) ^ (-s)) / (1 - (rp p : ℂ) * zp p s) =
      (1 - (p : ℂ) ^ (-s - 1)) / (1 - (p : ℂ) ^ (-s)) := by
  rw [T3d_adjacent p hp, T3d_pivot p hp]

/-- `|z_p(s)|² = p^{1 - 2 Re s}` (as `(p^{1/2 - Re s})²`). -/
theorem zp_normSq (p : ℕ) (hp : 0 < p) (s : ℂ) :
    Complex.normSq (zp p s) = ((p : ℝ) ^ ((1 / 2 : ℝ) - s.re)) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, zp, show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]
  congr 2; simp

/-- Pivot is nonzero off `Re s = 0` (so the sign theorem below is unconditional there). -/
theorem pivot_ne_zero_of_re_ne_zero (p : ℕ) (hp : 2 ≤ p) (s : ℂ) (hs : s.re ≠ 0) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)] at h1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [Complex.neg_re] at h1
  rcases lt_or_gt_of_ne hs with h | h
  · have := (Real.rpow_lt_rpow_left_iff hp1).2 (show (0 : ℝ) < -s.re by linarith)
    rw [Real.rpow_zero] at this; linarith
  · have := (Real.rpow_lt_rpow_left_iff hp1).2 (show -s.re < (0 : ℝ) by linarith)
    rw [Real.rpow_zero] at this; linarith

/-- (c) Strict sign gap. For prime-cell radius `r_p = p^{-1/2}` (`p ≥ 2`) and delay
`z_p(s) = p^{1/2-s}`, with nonzero Euler pivot `1 - p^{-s}` (automatic when `Re s ≠ 0`),
`D := 1 - |S(r_p, z_p(s))|²` satisfies `D > 0 ↔ Re s > 1/2`, `D = 0 ↔ Re s = 1/2`,
`D < 0 ↔ Re s < 1/2`. -/
theorem T3c_sign_gap (p : ℕ) (hp : 2 ≤ p) (s : ℂ) (hpiv : 1 - (p : ℂ) ^ (-s) ≠ 0) :
    (0 < 1 - Complex.normSq (reflS (rp p) (zp p s)) ↔ 1 / 2 < s.re) ∧
    (1 - Complex.normSq (reflS (rp p) (zp p s)) = 0 ↔ s.re = 1 / 2) ∧
    (1 - Complex.normSq (reflS (rp p) (zp p s)) < 0 ↔ s.re < 1 / 2) := by
  have hp0 : 0 < p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hz : 1 - (rp p : ℂ) * zp p s ≠ 0 := by rwa [T3d_pivot p hp0]
  -- r_p² < 1
  have hr0 : 0 < rp p := by unfold rp; positivity
  have hr1 : rp p < 1 := by
    have := (Real.rpow_lt_rpow_left_iff hp1).2 (show -(1 / 2 : ℝ) < 0 by norm_num)
    rwa [Real.rpow_zero] at this
  have hK : 0 < (1 - rp p ^ 2) / Complex.normSq (1 - (rp p : ℂ) * zp p s) := by
    apply div_pos (by nlinarith)
    exact Complex.normSq_pos.mpr hz
  have hD : 1 - Complex.normSq (reflS (rp p) (zp p s)) =
      (1 - rp p ^ 2) / Complex.normSq (1 - (rp p : ℂ) * zp p s) *
        (1 - ((p : ℝ) ^ ((1 / 2 : ℝ) - s.re)) ^ 2) := by
    rw [T3b_norm_defect _ _ hz, zp_normSq p hp0]; ring
  set K := (1 - rp p ^ 2) / Complex.normSq (1 - (rp p : ℂ) * zp p s)
  set a := (p : ℝ) ^ ((1 / 2 : ℝ) - s.re) with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have hlt : a < 1 ↔ 1 / 2 < s.re := by
    have := Real.rpow_lt_rpow_left_iff hp1 (y := (1 / 2 : ℝ) - s.re) (z := 0)
    rw [Real.rpow_zero] at this
    rw [ha, this]; constructor <;> intro h <;> linarith
  have hgt : 1 < a ↔ s.re < 1 / 2 := by
    have := Real.rpow_lt_rpow_left_iff hp1 (y := 0) (z := (1 / 2 : ℝ) - s.re)
    rw [Real.rpow_zero] at this
    rw [ha, this]; constructor <;> intro h <;> linarith
  rw [hD]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hK, ← hlt]
    constructor <;> intro h <;> nlinarith
  · rw [mul_eq_zero, or_iff_right hK.ne']
    constructor
    · intro h
      rcases lt_trichotomy a 1 with h1 | h1 | h1
      · nlinarith
      · rcases lt_trichotomy s.re (1 / 2) with h2 | h2 | h2
        · linarith [hgt.2 h2]
        · exact h2
        · linarith [hlt.2 h2]
      · nlinarith
    · intro h
      have h1 : a = 1 := by
        rcases lt_trichotomy a 1 with h1 | h1 | h1
        · linarith [hlt.1 h1]
        · exact h1
        · linarith [hgt.1 h1]
      rw [h1]; ring
  · rw [mul_neg_iff, ← hgt]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · nlinarith
      · linarith
    · intro h; left; exact ⟨hK, by nlinarith⟩

/-! ## Theorem 4: conditional ℓ² contact-form confinement (HYPOTHESIS-scoped) -/

section Confinement

variable {ι : Type*}

/-- Rescaled state `η̂ᵢ = √((1 + e^{-2δwᵢ})/2) · ηᵢ`. -/
def hatEta (δ : ℝ) (w : ι → ℝ) (η : ι → ℂ) (i : ι) : ℂ :=
  ((√((1 + exp (-2 * δ * w i)) / 2) : ℝ) : ℂ) * η i

theorem tanh_weight (x : ℝ) :
    tanh x * ((1 + exp (-2 * x)) / 2) = (1 - exp (-2 * x)) / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hx : exp (-2 * x) = (exp x)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hx, Real.exp_neg]
  have he : 0 < exp x := Real.exp_pos x
  field_simp

theorem hatEta_sq (δ : ℝ) (w : ι → ℝ) (η : ι → ℂ) (i : ι) :
    ‖hatEta δ w η i‖ ^ 2 = (1 + exp (-2 * δ * w i)) / 2 * ‖η i‖ ^ 2 := by
  rw [hatEta, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]

theorem contact_pointwise (δ : ℝ) (w : ι → ℝ) (η : ι → ℂ) (i : ι) :
    tanh (δ * w i) * ‖hatEta δ w η i‖ ^ 2 =
      (‖η i‖ ^ 2 - exp (-2 * δ * w i) * ‖η i‖ ^ 2) / 2 := by
  rw [hatEta_sq, ← mul_assoc, show -2 * δ * w i = -2 * (δ * w i) by ring, tanh_weight]
  ring

/-- (a) Exact contact normal form `Σᵢ tanh(δ wᵢ) |η̂ᵢ|² = 0`, given the
norm-balance hypothesis `Σ e^{-2δw}|η|² = Σ |η|²` (both series summable). -/
theorem T4a_contact_normal_form (δ : ℝ) (w : ι → ℝ) (η : ι → ℂ)
    (hη : Summable fun i => ‖η i‖ ^ 2)
    (hηw : Summable fun i => exp (-2 * δ * w i) * ‖η i‖ ^ 2)
    (hbal : ∑' i, exp (-2 * δ * w i) * ‖η i‖ ^ 2 = ∑' i, ‖η i‖ ^ 2) :
    ∑' i, tanh (δ * w i) * ‖hatEta δ w η i‖ ^ 2 = 0 := by
  simp_rw [contact_pointwise]
  rw [tsum_div_const, hη.tsum_sub hηw, hbal, sub_self, zero_div]

/-- (b) Strict one-sign gap forces `δ = 0`, given positive weights, a nonzero
square-summable `η`, and the norm-balance hypothesis. -/
theorem T4b_confinement (δ : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (η : ι → ℂ)
    (hη : Summable fun i => ‖η i‖ ^ 2)
    (hηw : Summable fun i => exp (-2 * δ * w i) * ‖η i‖ ^ 2)
    (hne : ∃ i, η i ≠ 0)
    (hbal : ∑' i, exp (-2 * δ * w i) * ‖η i‖ ^ 2 = ∑' i, ‖η i‖ ^ 2) :
    δ = 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hn0 : 0 < ‖η i₀‖ ^ 2 := by positivity
  set g : ι → ℝ := fun i => (‖η i‖ ^ 2 - exp (-2 * δ * w i) * ‖η i‖ ^ 2) / 2 with hg
  have hgs : Summable g := (hη.sub hηw).div_const 2
  have hg0 : ∑' i, g i = 0 := by
    rw [hg, tsum_div_const, hη.tsum_sub hηw, hbal, sub_self, zero_div]
  have hgi : ∀ i, g i = (1 - exp (-2 * δ * w i)) * ‖η i‖ ^ 2 / 2 := fun i => by
    rw [hg]; ring
  rcases lt_trichotomy δ 0 with hδ | hδ | hδ
  · -- δ < 0: every term ≤ 0, term i₀ < 0
    have hexp : ∀ i, 1 < exp (-2 * δ * w i) := fun i => by
      have := hw i; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
    have hpos := Summable.tsum_pos hgs.neg (fun i => by
        rw [hgi]; have := hexp i; have := sq_nonneg ‖η i‖; nlinarith)
      i₀ (by rw [hgi]; have := hexp i₀; nlinarith)
    rw [tsum_neg, hg0] at hpos; simp at hpos
  · exact hδ
  · -- δ > 0: every term ≥ 0, term i₀ > 0
    have hexp : ∀ i, exp (-2 * δ * w i) < 1 := fun i => by
      have := hw i; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
    have hpos := Summable.tsum_pos hgs (fun i => by
        rw [hgi]; have := hexp i; have := sq_nonneg ‖η i‖; nlinarith)
      i₀ (by rw [hgi]; have := hexp i₀; nlinarith)
    rw [hg0] at hpos; exact absurd hpos (lt_irrefl 0)

/-- The converse is trivial: at `δ = 0` the balance holds. -/
theorem T4_balance_at_zero (w : ι → ℝ) (η : ι → ℂ) :
    ∑' i, exp (-2 * (0 : ℝ) * w i) * ‖η i‖ ^ 2 = ∑' i, ‖η i‖ ^ 2 := by
  simp

end Confinement

/-! ## Theorem 4 bridge: ℓ²(primes), diagonal `Z(ρ)`, arbitrary linear isometry `W`. -/

/-- `|p^{1/2-ρ}|² = e^{-2 (Re ρ - 1/2) log p}`. -/
theorem delay_normSq (p : ℕ) (hp : 0 < p) (ρ : ℂ) :
    ‖(p : ℂ) ^ ((1 / 2 : ℂ) - ρ)‖ ^ 2 = exp (-2 * (ρ.re - 1 / 2) * Real.log p) := by
  rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp),
    Real.rpow_def_of_pos (by exact_mod_cast hp), ← Real.exp_nat_mul]
  congr 1; simp; ring

/-- `‖f‖² = Σ |fᵢ|²` on `ℓ²`. -/
theorem lp_two_norm_sq {ι : Type*} (f : lp (fun _ : ι => ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa [Real.rpow_two] using h

/-- CONDITIONAL confinement on `ℓ²(ℙ)`. HYPOTHESES (not established here; see the README, open hurdles):
`η ∈ ℓ²(ℙ)` nonzero; `ζ = Z(ρ)η ∈ ℓ²(ℙ)` with `ζ_p = p^{1/2-ρ} η_p`; and the
fixed-point equation `η = W ζ` for SOME linear isometry `W` of `ℓ²(ℙ)`.
CONCLUSION: `Re ρ = 1/2`. -/
theorem T4_isometric_fixed_point_confinement
    (W : lp (fun _ : Nat.Primes => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Nat.Primes => ℂ) 2)
    (ρ : ℂ) (η ζ : lp (fun _ : Nat.Primes => ℂ) 2)
    (hζ : ∀ p : Nat.Primes, ζ p = ((p : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - ρ) * η p)
    (hfix : η = W ζ) (hne : η ≠ 0) :
    ρ.re = 1 / 2 := by
  set δ := ρ.re - 1 / 2
  set w : Nat.Primes → ℝ := fun p => Real.log (p : ℕ)
  have hw : ∀ p, 0 < w p := fun p => Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hpt : ∀ p : Nat.Primes, ‖ζ p‖ ^ 2 = exp (-2 * δ * w p) * ‖η p‖ ^ 2 := fun p => by
    rw [hζ, norm_mul, mul_pow, delay_normSq _ p.2.pos]
  have hsum : ∀ f : lp (fun _ : Nat.Primes => ℂ) 2, Summable fun i => ‖f i‖ ^ 2 := fun f => by
    have := (lp.memℓp f).summable (p := 2) (by norm_num)
    simpa [Real.rpow_two] using this
  have hηw : Summable fun p => exp (-2 * δ * w p) * ‖η p‖ ^ 2 := by
    simpa only [hpt] using hsum ζ
  have hbal : ∑' p, exp (-2 * δ * w p) * ‖η p‖ ^ 2 = ∑' p, ‖η p‖ ^ 2 := by
    simp_rw [← hpt]
    rw [← lp_two_norm_sq, ← lp_two_norm_sq, hfix, W.norm_map]
  have hne' : ∃ p, η p ≠ 0 := by
    by_contra h; simp only [ne_eq, not_exists, not_not] at h; exact hne (lp.ext (funext h))
  have h0 : ρ.re - 1 / 2 = 0 := T4b_confinement δ w hw (fun p => η p) (hsum η) hηw hne' hbal
  linarith

set_option linter.unusedSimpArgs false in
/-- The hypotheses of `T4_isometric_fixed_point_confinement` are satisfiable (at
`ρ = 1/2`, with `W = id` and `η = ζ = e₂`), so the theorem is not vacuous. -/
theorem T4_hypotheses_satisfiable :
    ∃ (W : lp (fun _ : Nat.Primes => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Nat.Primes => ℂ) 2)
      (η ζ : lp (fun _ : Nat.Primes => ℂ) 2),
      (∀ p : Nat.Primes, ζ p = ((p : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - (1 / 2 : ℂ)) * η p) ∧
      η = W ζ ∧ η ≠ 0 := by
  refine ⟨LinearIsometry.id, lp.single 2 (⟨2, Nat.prime_two⟩ : Nat.Primes) 1,
    lp.single 2 (⟨2, Nat.prime_two⟩ : Nat.Primes) 1, fun p => by simp, rfl, ?_⟩
  intro h
  have := congrArg
    (fun f : lp (fun _ : Nat.Primes => ℂ) 2 => f (⟨2, Nat.prime_two⟩ : Nat.Primes)) h
  simp only [lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] at this
  exact one_ne_zero this

end PrimeMirrorCayley
