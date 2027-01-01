/-
Q2Sub100Record.lean
Unrestricted Finite-Product Degree-2 Variance-Influence Bounds (`Q2 < 87`, Binary `Q2 < 63`):
  - Unrestricted heterogeneous finite product spaces (arbitrary finite alphabets `A i`,
    arbitrary heterogeneous probability marginals `p i` including zero-mass atoms,
    Efron–Stein degree ≤ 2, `|f x| ≤ B`, `∀ i, nativeInfluence A p f i ≤ M`):
        `(nativeVariance A p f)^2 ≤ (2 * √3 * (1 + √2) + 24 / 25)^2 * B^2 * M`
        `< 87 * B^2 * M < 100 * B^2 * M`
    (for comparison only: the study text mentions a larger constant `C ≈ 105.41624`; its source,
     and the source of a "sub-100 threshold", have not been identified, so no priority is claimed).
  - Heterogeneous binary/Boolean finite product spaces (`∀ i, Fintype.card (A i) ≤ 2`,
    arbitrary heterogeneous Bernoulli marginals including 0 and 1):
        `(nativeVariance A p f)^2 ≤ (4 * √3 + 24 / 25)^2 * B^2 * M < 63 * B^2 * M`
    via a 4-point rational square-domain switching identity.
  - Exact sharp degree-1 bound `(nativeVariance A p f)^2 ≤ 1 * B^2 * M` (achieved by 1-bit witness).
  - Exact degree-2 lower-bound witness (2-bit OR): `Var^2 = (9/8) * B^2 * M`, strictly separating
    degree 2 from degree 1 (`9/8 > 1`).
  - Pointwise simplex section-budget sharpness witness `G(s, t)` achieving `4(1+√2)`.

Lean v4.36.0 + Mathlib (fc4f59e).
Zero sorry / zero admit / zero custom axioms / zero native_decide / zero unsafe.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open Finset BigOperators

namespace Q2Sub100

/-! # Part I: Exact Algebraic Core — Popoviciu, Hölder via Double Cauchy–Schwarz, & 2-Square SOS -/

section AlgebraicCore

/-- Weighted finite Cauchy–Schwarz inequality for nonnegative weights `w`. -/
theorem weighted_cauchy_schwarz {κ : Type*} (s : Finset κ) (w a b : κ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * a x * b x) ^ 2 ≤
      (∑ x ∈ s, w x * (a x) ^ 2) * (∑ x ∈ s, w x * (b x) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ ∑ x ∈ s, w x * (a x + t * b x) ^ 2 := fun t =>
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  set A := ∑ x ∈ s, w x * (a x) ^ 2
  set B := ∑ x ∈ s, w x * a x * b x
  set C := ∑ x ∈ s, w x * (b x) ^ 2
  have hexp : ∀ t : ℝ, ∑ x ∈ s, w x * (a x + t * b x) ^ 2 = A + 2 * B * t + C * t ^ 2 := by
    intro t
    have hterm : ∀ x ∈ s, w x * (a x + t * b x) ^ 2 =
        w x * (a x) ^ 2 + 2 * t * (w x * a x * b x) + t ^ 2 * (w x * (b x) ^ 2) := by
      intro x _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [A, B, C]; ring
  have hA : 0 ≤ A := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  by_cases hC0 : C = 0
  · have hlin : ∀ t : ℝ, 0 ≤ A + 2 * B * t := fun t => by
      have := hquad t; rw [hexp, hC0] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hlin (-(A + 1) / (2 * B))
      have h2 : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := by
        have h2B : (2 : ℝ) * B ≠ 0 := mul_ne_zero (by norm_num) hne
        exact mul_div_cancel₀ _ h2B
      linarith
    rw [hB0, hC0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hmin := hquad (-B / C)
    rw [hexp] at hmin
    have hmul : 0 ≤ C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) := mul_nonneg hCpos.le hmin
    have hsimp : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    linarith

/-- Elementary `(L¹, L², L⁴)` Hölder inequality `t⁶ ≤ u² * q` via two Cauchy–Schwarz steps. -/
theorem weighted_holder_l1_l2_l4 {κ : Type*} (s : Finset κ) (w r : κ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hr : ∀ x ∈ s, 0 ≤ r x) :
    (∑ x ∈ s, w x * (r x) ^ 2) ^ 3 ≤
      (∑ x ∈ s, w x * r x) ^ 2 * (∑ x ∈ s, w x * (r x) ^ 4) := by
  set u := ∑ x ∈ s, w x * r x
  set m2 := ∑ x ∈ s, w x * (r x) ^ 2
  set m3 := ∑ x ∈ s, w x * (r x) ^ 3
  set q := ∑ x ∈ s, w x * (r x) ^ 4
  have hm2_nn : 0 ≤ m2 := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have h1 : m2 ^ 2 ≤ u * m3 := by
    have hcs := weighted_cauchy_schwarz s w (fun x => Real.sqrt (r x))
      (fun x => r x * Real.sqrt (r x)) hw
    have hlhs : ∑ x ∈ s, w x * Real.sqrt (r x) * (r x * Real.sqrt (r x)) = m2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsq : Real.sqrt (r x) * Real.sqrt (r x) = r x := Real.mul_self_sqrt (hr x hx)
      calc
        w x * Real.sqrt (r x) * (r x * Real.sqrt (r x))
            = w x * r x * (Real.sqrt (r x) * Real.sqrt (r x)) := by ring
        _ = w x * r x * r x := by rw [hsq]
        _ = w x * (r x) ^ 2 := by ring
    have hr1 : ∑ x ∈ s, w x * (Real.sqrt (r x)) ^ 2 = u := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Real.sq_sqrt (hr x hx)]
    have hr2 : ∑ x ∈ s, w x * (r x * Real.sqrt (r x)) ^ 2 = m3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_pow, Real.sq_sqrt (hr x hx)]; ring
    rw [hlhs, hr1, hr2] at hcs
    exact hcs
  have h2 : m3 ^ 2 ≤ m2 * q := by
    have hcs := weighted_cauchy_schwarz s w r (fun x => (r x) ^ 2) hw
    have hlhs : ∑ x ∈ s, w x * r x * (r x) ^ 2 = m3 := by
      refine Finset.sum_congr rfl fun x _ => by ring
    have hr2 : ∑ x ∈ s, w x * ((r x) ^ 2) ^ 2 = q := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlhs, hr2] at hcs
    exact hcs
  have hm3_nn : 0 ≤ m3 := Finset.sum_nonneg fun x hx =>
    mul_nonneg (hw x hx) (pow_nonneg (hr x hx) 3)
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (hr x hx)
  by_cases hm20 : m2 = 0
  · rw [hm20]
    have hq_nn : 0 ≤ q := Finset.sum_nonneg fun x hx =>
      mul_nonneg (hw x hx) (pow_nonneg (hr x hx) 4)
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]; exact mul_nonneg (sq_nonneg u) hq_nn
  · have hm2_pos : 0 < m2 := lt_of_le_of_ne hm2_nn (Ne.symm hm20)
    have hsq1 : (m2 ^ 2) ^ 2 ≤ (u * m3) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg m2) (mul_nonneg hu_nn hm3_nn))]
    have h4 : m2 ^ 4 ≤ u ^ 2 * (m2 * q) := by
      calc
        m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (u * m3) ^ 2 := hsq1
        _ = u ^ 2 * m3 ^ 2 := by ring
        _ ≤ u ^ 2 * (m2 * q) := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    have h5 : m2 ^ 3 * m2 ≤ (u ^ 2 * q) * m2 := by linarith
    exact (mul_le_mul_iff_of_pos_right hm2_pos).mp h5

/-- Popoviciu variance bound: for any finite probability distribution `w` and function `g` with
    pairwise variation `|g a - g a'| ≤ Δ`, the variance is at most `Δ^2 / 4`. -/
theorem popoviciu_variance {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (g : α → ℝ) (Δ : ℝ)
    (hvar : ∀ a b, g a - g b ≤ Δ) :
    ∑ a, w a * (g a - ∑ b, w b * g b) ^ 2 ≤ (Δ / 2) ^ 2 := by
  classical
  let s : Finset α := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  obtain ⟨aMax, _, hMax⟩ := Finset.exists_max_image s g hs
  obtain ⟨aMin, _, hMin⟩ := Finset.exists_min_image s g hs
  set M := g aMax
  set m := g aMin
  set μ := ∑ b, w b * g b
  have hMm : M - m ≤ Δ := hvar aMax aMin
  have hMm0 : 0 ≤ M - m := sub_nonneg.mpr (hMax aMin (Finset.mem_univ _))
  have hmid : ∑ a, w a * (g a - μ) ^ 2 ≤ ∑ a, w a * (g a - (M + m) / 2) ^ 2 := by
    have hdiff : ∑ a, w a * (g a - (M + m) / 2) ^ 2 - ∑ a, w a * (g a - μ) ^ 2 =
        (μ - (M + m) / 2) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : α, w a * (g a - (M + m) / 2) ^ 2 - w a * (g a - μ) ^ 2 =
          2 * (μ - (M + m) / 2) * (w a * g a) +
          (((M + m) / 2) ^ 2 - μ ^ 2) * w a := by
        intro a; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
      change 2 * (μ - (M + m) / 2) * μ + (((M + m) / 2) ^ 2 - μ ^ 2) * 1 = (μ - (M + m) / 2) ^ 2
      ring
    nlinarith [sq_nonneg (μ - (M + m) / 2)]
  have hpt : ∀ a : α, (g a - (M + m) / 2) ^ 2 ≤ (Δ / 2) ^ 2 := by
    intro a
    have h1 : m ≤ g a := hMin a (Finset.mem_univ _)
    have h2 : g a ≤ M := hMax a (Finset.mem_univ _)
    have h3 : -((M - m) / 2) ≤ g a - (M + m) / 2 := by linarith
    have h4 : g a - (M + m) / 2 ≤ (M - m) / 2 := by linarith
    have h5 : (g a - (M + m) / 2) ^ 2 ≤ ((M - m) / 2) ^ 2 := by nlinarith
    have h6 : ((M - m) / 2) ^ 2 ≤ (Δ / 2) ^ 2 := by nlinarith
    exact h5.trans h6
  calc
    ∑ a, w a * (g a - μ) ^ 2 ≤ ∑ a, w a * (g a - (M + m) / 2) ^ 2 := hmid
    _ ≤ ∑ a, w a * (Δ / 2) ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hpt a) (hw a)
    _ = (Δ / 2) ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Exact 2-Square Rational SOS (`β = 6/25`).**
    From `t² = a² + s`, Hölder `t⁶ ≤ u² * q`, and shifted-Hilbert fourth moment
    `q ≤ 3 t⁴ - 2 a⁴ + 4 a c s + c² s`, proves `t ≤ √3 * u + (6/25) * c`. -/
theorem shifted_holder_sos_6_25 {a s c t u q : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (_ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht2 : t ^ 2 = a ^ 2 + s)
    (hholder : t ^ 6 ≤ u ^ 2 * q)
    (hfourth : q ≤ 3 * t ^ 4 - 2 * a ^ 4 + 4 * a * c * s + c ^ 2 * s) :
    t ≤ Real.sqrt 3 * u + (6 / 25 : ℝ) * c := by
  by_cases hsmall : t ≤ (6 / 25 : ℝ) * c
  · linarith [mul_nonneg (Real.sqrt_nonneg 3) hu]
  · push Not at hsmall
    have htpos : 0 < t := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 25) hc]
    -- Homogeneous coordinates θ = a/t ∈ [0,1], x = c/t ≥ 0, with 6/25 * x < 1
    set θ := a / t
    set x := c / t
    have hθ0 : 0 ≤ θ := div_nonneg ha htpos.le
    have hx0 : 0 ≤ x := div_nonneg hc htpos.le
    have hx_lt : (6 / 25 : ℝ) * x < 1 := by
      have : (6 / 25 : ℝ) * c / t < t / t := div_lt_div_of_pos_right hsmall htpos
      rw [div_self htpos.ne'] at this
      simpa [x, mul_div_assoc] using this
    -- Step 1 (Exact rational SOS): Q(θ, x) ≤ 3 + (59/50) x + x²
    have hstep1 : 3 - 2 * θ ^ 4 + 4 * θ * (1 - θ ^ 2) * x + (1 - θ ^ 2) * x ^ 2 ≤
        3 + (59 / 50 : ℝ) * x + x ^ 2 := by
      have hcubic : (0 : ℝ) ≤ (1707 / 250 : ℝ) * θ ^ 3 - 4 * θ + 59 / 50 := by
        have hid : (1707 / 250 : ℝ) * θ ^ 3 - 4 * θ + 59 / 50 =
            (1707 / 250 : ℝ) * (θ - 221 / 500) ^ 2 * (θ + 442 / 500) +
            (114761 / 62500000 : ℝ) * θ + 24758546 / 31250000000 := by ring
        rw [hid]
        have h1 : 0 ≤ (1707 / 250 : ℝ) * (θ - 221 / 500) ^ 2 * (θ + 442 / 500) := by
          positivity
        have h2 : 0 ≤ (114761 / 62500000 : ℝ) * θ := by positivity
        linarith
      have hdiff : (3 + (59 / 50 : ℝ) * x + x ^ 2) -
          (3 - 2 * θ ^ 4 + 4 * θ * (1 - θ ^ 2) * x + (1 - θ ^ 2) * x ^ 2) =
          (θ * x - (707 / 500 : ℝ) * θ ^ 2) ^ 2 + (151 / 250000 : ℝ) * θ ^ 4 +
          ((1707 / 250 : ℝ) * θ ^ 3 - 4 * θ + 59 / 50) * x := by ring
      have hsq : 0 ≤ (θ * x - (707 / 500 : ℝ) * θ ^ 2) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (151 / 250000 : ℝ) * θ ^ 4 := by positivity
      have hxmul : 0 ≤ ((1707 / 250 : ℝ) * θ ^ 3 - 4 * θ + 59 / 50) * x :=
        mul_nonneg hcubic hx0
      linarith
    -- Step 2 (Exact 2-square rational SOS): (1 - (6/25) x)² * (3 + (59/50) x + x²) ≤ 3
    have hstep2 : (1 - (6 / 25 : ℝ) * x) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2) ≤ 3 := by
      set r := 1 - (6 / 25 : ℝ) * x
      have hr0 : 0 ≤ r := by dsimp [r]; linarith
      have hr1 : 0 ≤ 1 - r := by dsimp [r]; linarith
      have hg : 0 ≤ r ^ 3 - (802 / 625 : ℝ) * r ^ 2 + (108 / 625 : ℝ) * r + 108 / 625 := by
        have hid : r ^ 3 - (802 / 625 : ℝ) * r ^ 2 + (108 / 625 : ℝ) * r + 108 / 625 =
            r * (r - 77 / 100) ^ 2 + (321 / 1250 : ℝ) * (r - 4201 / 5136) ^ 2 +
            20323 / 20544000 := by ring
        rw [hid]
        have h1 : 0 ≤ r * (r - 77 / 100) ^ 2 := mul_nonneg hr0 (sq_nonneg _)
        have h2 : 0 ≤ (321 / 1250 : ℝ) * (r - 4201 / 5136) ^ 2 := by positivity
        linarith
      have hfact : (6 / 25 : ℝ) ^ 2 *
          (3 - (1 - (6 / 25 : ℝ) * x) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2)) =
          (1 - r) * (r ^ 3 - (802 / 625 : ℝ) * r ^ 2 + (108 / 625 : ℝ) * r + 108 / 625) := by
        dsimp [r]; ring
      have hprod : 0 ≤ (1 - r) *
          (r ^ 3 - (802 / 625 : ℝ) * r ^ 2 + (108 / 625 : ℝ) * r + 108 / 625) :=
        mul_nonneg hr1 hg
      rw [← hfact] at hprod
      have hnn : 0 ≤ 3 - (1 - (6 / 25 : ℝ) * x) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2) := by
        nlinarith
      dsimp [r]; linarith
    -- Combine Steps 1 & 2 to bound q and close via Hölder
    have hDpos : 0 < 3 + (59 / 50 : ℝ) * x + x ^ 2 := by positivity
    have hq_scaled : q ≤ t ^ 4 * (3 + (59 / 50 : ℝ) * x + x ^ 2) := by
      have heq : 3 * t ^ 4 - 2 * a ^ 4 + 4 * a * c * s + c ^ 2 * s =
          t ^ 4 * (3 - 2 * θ ^ 4 + 4 * θ * (1 - θ ^ 2) * x + (1 - θ ^ 2) * x ^ 2) := by
        have hs : s = t ^ 2 - a ^ 2 := by linarith
        rw [hs]
        dsimp [θ, x]
        field_simp [htpos.ne']
      calc
        q ≤ 3 * t ^ 4 - 2 * a ^ 4 + 4 * a * c * s + c ^ 2 * s := hfourth
        _ = t ^ 4 * (3 - 2 * θ ^ 4 + 4 * θ * (1 - θ ^ 2) * x + (1 - θ ^ 2) * x ^ 2) := heq
        _ ≤ t ^ 4 * (3 + (59 / 50 : ℝ) * x + x ^ 2) :=
            mul_le_mul_of_nonneg_left hstep1 (pow_nonneg htpos.le 4)
    have ht2_le : t ^ 2 ≤ u ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2) := by
      have h6 : t ^ 6 ≤ u ^ 2 * (t ^ 4 * (3 + (59 / 50 : ℝ) * x + x ^ 2)) :=
        hholder.trans (mul_le_mul_of_nonneg_left hq_scaled (sq_nonneg u))
      have h6' : t ^ 2 * t ^ 4 ≤ (u ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2)) * t ^ 4 := by
        linarith
      exact (mul_le_mul_iff_of_pos_right (pow_pos htpos 4)).mp h6'
    have hsq_bound : (t - (6 / 25 : ℝ) * c) ^ 2 ≤ 3 * u ^ 2 := by
      have hfactor : (t - (6 / 25 : ℝ) * c) ^ 2 = (1 - (6 / 25 : ℝ) * x) ^ 2 * t ^ 2 := by
        dsimp [x]; field_simp [htpos.ne']
      have hmul : (t - (6 / 25 : ℝ) * c) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2) ≤
          (3 * u ^ 2) * (3 + (59 / 50 : ℝ) * x + x ^ 2) := by
        calc
          (t - (6 / 25 : ℝ) * c) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2)
              = ((1 - (6 / 25 : ℝ) * x) ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2)) * t ^ 2 := by
                rw [hfactor]; ring
          _ ≤ 3 * t ^ 2 := mul_le_mul_of_nonneg_right hstep2 (sq_nonneg t)
          _ ≤ 3 * (u ^ 2 * (3 + (59 / 50 : ℝ) * x + x ^ 2)) :=
              mul_le_mul_of_nonneg_left ht2_le (by norm_num)
          _ = (3 * u ^ 2) * (3 + (59 / 50 : ℝ) * x + x ^ 2) := by ring
      exact (mul_le_mul_iff_of_pos_right hDpos).mp hmul
    have hr3 : (Real.sqrt 3 * u) ^ 2 = 3 * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hlin : t - (6 / 25 : ℝ) * c ≤ Real.sqrt 3 * u := by
      have hl0 : 0 ≤ t - (6 / 25 : ℝ) * c := by linarith
      have hr0 : 0 ≤ Real.sqrt 3 * u := by positivity
      nlinarith [hsq_bound, hr3]
    linarith

end AlgebraicCore

/-! # Part II: Heterogeneous Finite-Product Efron–Stein Decomposition -/

section ProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : ι → Type) [∀ i, Fintype (A i)]

/-- Native heterogeneous product mass `∏ i, p i (x i)`. -/
def nativeMass (p : (i : ι) → A i → ℝ) (x : (i : ι) → A i) : ℝ :=
  ∏ i : ι, p i (x i)

/-- Native mean `∑ x, nativeMass A p x * f x`. -/
def nativeMean (p : (i : ι) → A i → ℝ) (f : ((i : ι) → A i) → ℝ) : ℝ :=
  ∑ x, nativeMass A p x * f x

/-- Native variance `∑ x, nativeMass A p x * (f x - nativeMean A p f)^2`. -/
def nativeVariance (p : (i : ι) → A i → ℝ) (f : ((i : ι) → A i) → ℝ) : ℝ :=
  ∑ x, nativeMass A p x * (f x - nativeMean A p f) ^ 2

/-- Native heat-bath influence on coordinate `i`. -/
def nativeInfluence (p : (i : ι) → A i → ℝ) (f : ((i : ι) → A i) → ℝ) (i : ι) : ℝ :=
  ∑ x, nativeMass A p x *
    (f x - ∑ a : A i, p i a * f (Function.update x i a)) ^ 2

/-- Coordinate merge: `x` on `U`, `y` off `U`. -/
def merge (U : Finset ι) (x y : (i : ι) → A i) : (i : ι) → A i :=
  fun i => if i ∈ U then x i else y i

/-- Conditional expectation given coordinates in `U`. -/
def condExp (p : (i : ι) → A i → ℝ) (U : Finset ι)
    (f : ((i : ι) → A i) → ℝ) (x : (i : ι) → A i) : ℝ :=
  ∑ y, nativeMass A p y * f (merge A U x y)

/-- Efron–Stein Möbius component on coordinate subset `S`. -/
def esComp (p : (i : ι) → A i → ℝ) (S : Finset ι)
    (f : ((i : ι) → A i) → ℝ) (x : (i : ι) → A i) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f x

/-- Pointwise Efron–Stein degree at most `d`. -/
def ESDegreeLE (p : (i : ι) → A i → ℝ) (f : ((i : ι) → A i) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset ι, d < S.card → ∀ x, esComp A p S f x = 0

/-- `g` depends only on coordinates in `T`. -/
def DependsOn (T : Finset ι) (g : ((i : ι) → A i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem nativeMass_nonneg (p : (i : ι) → A i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (x : (i : ι) → A i) :
    0 ≤ nativeMass A p x :=
  Finset.prod_nonneg fun i _ => hp i (x i)

theorem sum_nativeMass (p : (i : ι) → A i → ℝ) (hp1 : ∀ i, ∑ a : A i, p i a = 1) :
    ∑ x : (i : ι) → A i, nativeMass A p x = 1 := by
  unfold nativeMass
  rw [← Fintype.prod_sum]
  simp [hp1]

/-- Key single-coordinate Fubini identity: resampling coordinate `i` under `p i` leaves
    the expectation under `nativeMass A p` unchanged. -/
theorem sum_nativeMass_update (p : (i : ι) → A i → ℝ) (hp1 : ∀ i, ∑ a : A i, p i a = 1)
    (i : ι) (g : ((k : ι) → A k) → ℝ) :
    ∑ x, nativeMass A p x * (∑ a : A i, p i a * g (Function.update x i a)) =
      ∑ x, nativeMass A p x * g x := by
  have hswap : ∀ x : (k : ι) → A k, ∀ a : A i,
      nativeMass A p x * p i a = nativeMass A p (Function.update x i a) * p i (x i) := by
    intro x a
    unfold nativeMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, p k (Function.update x i a k) =
        ∏ k ∈ Finset.univ.erase i, p k (x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hrest, Function.update_self]; ring
  calc
    ∑ x, nativeMass A p x * (∑ a : A i, p i a * g (Function.update x i a))
        = ∑ x, ∑ a : A i, (nativeMass A p x * p i a) * g (Function.update x i a) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ x, ∑ a : A i, p i (x i) * (nativeMass A p (Function.update x i a) * g (Function.update x i a)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hswap x a]; ring
    _ = ∑ a : A i, ∑ x, p i (x i) * (nativeMass A p (Function.update x i a) * g (Function.update x i a)) :=
          Finset.sum_comm
    _ = ∑ y, ∑ b : A i, p i b * (nativeMass A p y * g y) := by
          -- Bijection (a, x) ↦ (x i, update x i a) with inverse (b, y) ↦ (y i, update y i b)
          rw [Finset.sum_comm]
          have hbij :
              (∑ x : (k : ι) → A k, ∑ a : A i,
                p i (x i) * (nativeMass A p (Function.update x i a) * g (Function.update x i a))) =
              ∑ y : (k : ι) → A k, ∑ b : A i, p i b * (nativeMass A p y * g y) := by
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
            refine Fintype.sum_equiv
              { toFun := fun q : ((k : ι) → A k) × A i => (Function.update q.1 i q.2, q.1 i)
                invFun := fun q : ((k : ι) → A k) × A i => (Function.update q.1 i q.2, q.1 i)
                left_inv := fun ⟨x, a⟩ => Prod.ext
                  (by simp [Function.update_idem, Function.update_eq_self])
                  (by simp [Function.update_self])
                right_inv := fun ⟨y, b⟩ => Prod.ext
                  (by simp [Function.update_idem, Function.update_eq_self])
                  (by simp [Function.update_self]) } _ _ fun ⟨x, a⟩ => rfl
          exact hbij
    _ = ∑ y, nativeMass A p y * g y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, hp1 i, one_mul]

theorem condExp_univ (p : (i : ι) → A i → ℝ) (hp1 : ∀ i, ∑ a : A i, p i a = 1)
    (f : ((i : ι) → A i) → ℝ) (x : (i : ι) → A i) :
    condExp A p Finset.univ f x = f x := by
  unfold condExp
  have hm : ∀ y, merge A Finset.univ x y = x := fun y => by ext i; simp [merge]
  simp_rw [hm, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]

theorem condExp_empty (p : (i : ι) → A i → ℝ) (f : ((i : ι) → A i) → ℝ) (x : (i : ι) → A i) :
    condExp A p ∅ f x = nativeMean A p f := by
  unfold condExp nativeMean
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : merge A ∅ x y = y := by ext i; simp [merge]
  rw [hm]

theorem condExp_dependsOn (p : (i : ι) → A i → ℝ) (U : Finset ι) (f : ((i : ι) → A i) → ℝ) :
    DependsOn A U (condExp A p U f) := by
  intro x x' hxx
  unfold condExp
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : merge A U x y = merge A U x' y := by
    ext i; unfold merge; by_cases hi : i ∈ U <;> simp [hi, hxx]
  rw [hm]

theorem esComp_dependsOn (p : (i : ι) → A i → ℝ) (S : Finset ι) (f : ((i : ι) → A i) → ℝ) :
    DependsOn A S (esComp A p S f) := by
  intro x x' hxx
  unfold esComp
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [condExp_dependsOn A p U f x x' (fun i hi => hxx i (Finset.mem_powerset.mp hU hi))]

theorem sum_p_condExp_insert (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (U : Finset ι) (i : ι) (hi : i ∉ U) (f : ((k : ι) → A k) → ℝ) (x : (k : ι) → A k) :
    ∑ a : A i, p i a * condExp A p (insert i U) f (Function.update x i a) = condExp A p U f x := by
  unfold condExp
  have h1 : (∑ a : A i, p i a * ∑ y, nativeMass A p y *
      f (merge A (insert i U) (Function.update x i a) y)) =
      ∑ y, nativeMass A p y * (∑ a : A i, p i a *
        f (Function.update (merge A U x y) i a)) := by
    calc
      (∑ a : A i, p i a * ∑ y, nativeMass A p y *
          f (merge A (insert i U) (Function.update x i a) y))
          = ∑ a : A i, ∑ y, p i a * (nativeMass A p y *
              f (Function.update (merge A U x y) i a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hm : merge A (insert i U) (Function.update x i a) y =
                Function.update (merge A U x y) i a := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [merge, Function.update_self]
              · simp [merge, hki]
            rw [hm]
      _ = ∑ y, ∑ a : A i, nativeMass A p y * (p i a * f (Function.update (merge A U x y) i a)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ y, nativeMass A p y * (∑ a : A i, p i a * f (Function.update (merge A U x y) i a)) := by
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have h2 : ∀ y : (k : ι) → A k, ∀ a : A i,
      Function.update (merge A U x y) i a = merge A U x (Function.update y i a) := by
    intro y a; ext k
    by_cases hki : k = i
    · subst hki; simp [merge, hi, Function.update_self]
    · simp [merge, Function.update_of_ne hki]
  simp_rw [h2]
  exact sum_nativeMass_update A p hp1 i (fun y => f (merge A U x y))

/-- Coordinate centering: for every `i ∈ S`, the Efron–Stein component `esComp A p S f`
    has conditional mean zero in coordinate `i`. -/
theorem esComp_center (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (S : Finset ι) {i : ι} (hi : i ∈ S) (f : ((k : ι) → A k) → ℝ) (x : (k : ι) → A k) :
    ∑ a : A i, p i a * esComp A p S f (Function.update x i a) = 0 := by
  unfold esComp
  have hswap : (∑ a : A i, p i a * ∑ U ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f (Function.update x i a)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
        (∑ a : A i, p i a * condExp A p U f (Function.update x i a)) := by
    calc
      (∑ a : A i, p i a * ∑ U ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f (Function.update x i a))
          = ∑ a : A i, ∑ U ∈ S.powerset,
              (-1 : ℝ) ^ (S.card - U.card) * (p i a * condExp A p U f (Function.update x i a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
      _ = ∑ U ∈ S.powerset, ∑ a : A i,
            (-1 : ℝ) ^ (S.card - U.card) * (p i a * condExp A p U f (Function.update x i a)) :=
            Finset.sum_comm
      _ = ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
            (∑ a : A i, p i a * condExp A p U f (Function.update x i a)) := by
            refine Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  -- Partition S.powerset into subsets with i ∉ U and subsets with i ∈ U (via insert i)
  let P0 := (S.erase i).powerset
  have hpart : S.powerset = P0 ∪ P0.image (insert i) := by
    ext U
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, P0]
    constructor
    · intro hUS
      by_cases hiU : i ∈ U
      · right
        refine ⟨U.erase i, fun k hk => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hk).1, hUS (Finset.mem_erase.mp hk).2⟩, Finset.insert_erase hiU⟩
      · left
        intro k hk
        exact Finset.mem_erase.mpr ⟨fun hki => hiU (hki ▸ hk), hUS hk⟩
    · rintro (hU | ⟨V, hV, rfl⟩)
      · exact hU.trans (Finset.erase_subset i S)
      · exact Finset.insert_subset hi (hV.trans (Finset.erase_subset i S))
  have hdisj : Disjoint P0 (P0.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro U hU hU'
    rw [Finset.mem_image] at hU'
    rcases hU' with ⟨V, _, rfl⟩
    have := Finset.mem_powerset.mp hU (Finset.mem_insert_self i V)
    exact (Finset.mem_erase.mp this).1 rfl
  have hinj : Set.InjOn (insert i) (P0 : Set (Finset ι)) := by
    intro U hU V hV heq
    have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hU h)).1 rfl
    have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
    calc
      U = (insert i U).erase i := (Finset.erase_insert hiU).symm
      _ = (insert i V).erase i := by rw [heq]
      _ = V := Finset.erase_insert hiV
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun U hU => ?_
  have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hU h)).1 rfl
  have hUS : U ⊆ S := (Finset.mem_powerset.mp hU).trans (Finset.erase_subset i S)
  have hcard_lt : U.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUS, fun h => hiU (h ▸ hi)⟩)
  have h1 : ∑ a : A i, p i a * condExp A p U f (Function.update x i a) = condExp A p U f x := by
    have hconst : ∀ a : A i, condExp A p U f (Function.update x i a) = condExp A p U f x := fun a =>
      condExp_dependsOn A p U f _ _ fun k hk => Function.update_of_ne (fun hki => hiU (by rw [← hki]; exact hk)) _ _
    simp_rw [hconst, ← Finset.sum_mul, hp1 i, one_mul]
  have h2 : ∑ a : A i, p i a * condExp A p (insert i U) f (Function.update x i a) =
      condExp A p U f x := sum_p_condExp_insert A p hp1 U i hiU f x
  rw [h1, h2, Finset.card_insert_of_notMem hiU]
  have hsub : S.card - U.card = (S.card - (U.card + 1)) + 1 := by omega
  rw [hsub, pow_succ]; ring

/-- Möbius inversion: every function equals the sum of its Efron–Stein components. -/
theorem esComp_mobius_sum (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (x : (k : ι) → A k) :
    ∑ S : Finset ι, esComp A p S f x = f x := by
  unfold esComp
  have hswap : (∑ S : Finset ι, ∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f x) =
      ∑ U : Finset ι, (∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), (-1 : ℝ) ^ (S.card - U.card)) *
        condExp A p U f x := by
    have h1 : ∀ S : Finset ι,
        (∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f x) =
        ∑ U : Finset ι, if U ⊆ S then (-1 : ℝ) ^ (S.card - U.card) * condExp A p U f x else 0 := by
      intro S
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext U; simp [Finset.mem_powerset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  rw [hswap]
  have hcoeff : ∀ U : Finset ι,
      (∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), (-1 : ℝ) ^ (S.card - U.card)) =
      if U = Finset.univ then 1 else 0 := by
    intro U
    -- Biject {S | U ⊆ S} with Uᶜ.powerset via T ↦ U ∪ T
    have hbij : (∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), (-1 : ℝ) ^ (S.card - U.card)) =
        ∑ T ∈ Uᶜ.powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij (fun S _ => S \ U) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro k hk
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro T hT
        refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint U T := by
          rw [Finset.disjoint_left]
          intro k hkU hkT
          exact Finset.mem_compl.mp (Finset.mem_powerset.mp hT hkT) hkU
        exact Finset.union_sdiff_cancel_left hdisj
      · intro S hS
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]
    rw [hbij]
    by_cases hU : U = Finset.univ
    · subst hU; simp
    · simp only [hU, ↓reduceIte]
      have hne : Uᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hU
        ext k; simp only [Finset.mem_univ, iff_true]
        by_contra hkn
        have : k ∈ Uᶜ := Finset.mem_compl.mpr hkn
        rw [hemp] at this; exact Finset.notMem_empty k this
      obtain ⟨k₀, hk₀⟩ := hne
      let P0 := (Uᶜ.erase k₀).powerset
      have hpart : Uᶜ.powerset = P0 ∪ P0.image (insert k₀) := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, P0]
        constructor
        · intro hT
          by_cases hkT : k₀ ∈ T
          · right
            refine ⟨T.erase k₀, fun k hk => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hk).1, hT (Finset.mem_erase.mp hk).2⟩, Finset.insert_erase hkT⟩
          · left
            intro k hk; exact Finset.mem_erase.mpr ⟨fun h => hkT (by rw [← h]; exact hk), hT hk⟩
        · rintro (hT | ⟨V, hV, rfl⟩)
          · exact hT.trans (Finset.erase_subset k₀ Uᶜ)
          · exact Finset.insert_subset hk₀ (hV.trans (Finset.erase_subset k₀ Uᶜ))
      have hdisj : Disjoint P0 (P0.image (insert k₀)) := by
        rw [Finset.disjoint_left]
        intro T hT hT'
        rw [Finset.mem_image] at hT'
        rcases hT' with ⟨V, _, rfl⟩
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT (Finset.mem_insert_self k₀ V))).1 rfl
      have hinj : Set.InjOn (insert k₀) (P0 : Set (Finset ι)) := by
        intro V₁ hV₁ V₂ hV₂ heq
        have h1 : k₀ ∉ V₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV₁ h)).1 rfl
        have h2 : k₀ ∉ V₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV₂ h)).1 rfl
        calc V₁ = (insert k₀ V₁).erase k₀ := (Finset.erase_insert h1).symm
          _ = (insert k₀ V₂).erase k₀ := by rw [heq]
          _ = V₂ := Finset.erase_insert h2
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hkT : k₀ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      rw [Finset.card_insert_of_notMem hkT, pow_succ]; ring
  simp_rw [hcoeff]
  rw [Finset.sum_eq_single Finset.univ]
  · simp [condExp_univ A p hp1]
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pairwise `L²`-orthogonality of distinct Efron–Stein components. -/
theorem esComp_orthog (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) {S T : Finset ι} (hST : S ≠ T) :
    ∑ x, nativeMass A p x * (esComp A p S f x * esComp A p T f x) = 0 := by
  have hsymm : ∀ (U V : Finset ι), (∃ i ∈ U, i ∉ V) →
      ∑ x, nativeMass A p x * (esComp A p U f x * esComp A p V f x) = 0 := by
    intro U V ⟨i, hiU, hiV⟩
    rw [← sum_nativeMass_update A p hp1 i (fun x => esComp A p U f x * esComp A p V f x)]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hinner : (∑ a : A i, p i a *
        (esComp A p U f (Function.update x i a) * esComp A p V f (Function.update x i a))) = 0 := by
      have hVconst : ∀ a : A i, esComp A p V f (Function.update x i a) = esComp A p V f x := fun a =>
        esComp_dependsOn A p V f _ _ fun k hk => Function.update_of_ne (fun h => hiV (by rw [← h]; exact hk)) _ _
      simp_rw [hVconst]
      have hfac : (∑ a : A i, p i a * (esComp A p U f (Function.update x i a) * esComp A p V f x)) =
          (∑ a : A i, p i a * esComp A p U f (Function.update x i a)) * esComp A p V f x := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac, esComp_center A p hp1 U hiU f x, zero_mul]
    rw [hinner, mul_zero]
  by_cases h1 : ∃ i ∈ S, i ∉ T
  · exact hsymm S T h1
  · push Not at h1
    have h2 : ∃ i ∈ T, i ∉ S := by
      by_contra hno; push Not at hno
      exact hST (Finset.Subset.antisymm h1 hno)
    have := hsymm T S h2
    simpa only [mul_comm] using this

/-- Unordered pairs of coordinates. -/
def pairs (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  Finset.univ.filter fun S : Finset ι => S.card = 2

/-- Efron–Stein degree-2 pointwise expansion: `f x = mean + ∑_i f_i(x) + ∑_{e ∈ pairs} f_e(x)`. -/
theorem degree2_expansion (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2) (x : (k : ι) → A k) :
    f x = nativeMean A p f + (∑ i : ι, esComp A p {i} f x) +
      ∑ e ∈ pairs ι, esComp A p e f x := by
  rw [← esComp_mobius_sum A p hp1 f x]
  have hsplit : (∑ S : Finset ι, esComp A p S f x) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 0), esComp A p S f x) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), esComp A p S f x) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 2), esComp A p S f x) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 < S.card), esComp A p S f x) := by
    have h01 : Disjoint (Finset.univ.filter (fun S : Finset ι => S.card = 0))
        (Finset.univ.filter (fun S : Finset ι => S.card = 1)) := by
      rw [Finset.disjoint_filter]; intro S _ h0 h1; omega
    have h012 : Disjoint ((Finset.univ.filter (fun S : Finset ι => S.card = 0)) ∪
        (Finset.univ.filter (fun S : Finset ι => S.card = 1)))
        (Finset.univ.filter (fun S : Finset ι => S.card = 2)) := by
      rw [Finset.disjoint_left]; intro S hS h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp hS with h0 | h1 <;> (rw [Finset.mem_filter] at *; omega)
    have h0123 : Disjoint (((Finset.univ.filter (fun S : Finset ι => S.card = 0)) ∪
        (Finset.univ.filter (fun S : Finset ι => S.card = 1))) ∪
        (Finset.univ.filter (fun S : Finset ι => S.card = 2)))
        (Finset.univ.filter (fun S : Finset ι => 2 < S.card)) := by
      rw [Finset.disjoint_left]; intro S hS h3
      rw [Finset.mem_filter] at h3
      rcases Finset.mem_union.mp hS with h01' | h2
      · rcases Finset.mem_union.mp h01' with h0 | h1 <;> (rw [Finset.mem_filter] at *; omega)
      · rw [Finset.mem_filter] at h2; omega
    rw [← Finset.sum_union h01, ← Finset.sum_union h012, ← Finset.sum_union h0123]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  rw [hsplit]
  have hgt : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 < S.card), esComp A p S f x = 0 :=
    Finset.sum_eq_zero fun S hS => hdeg S (Finset.mem_filter.mp hS).2 x
  have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 0), esComp A p S f x =
      nativeMean A p f := by
    have heq : Finset.univ.filter (fun S : Finset ι => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [heq, Finset.sum_singleton, esComp]
    simp [condExp_empty]
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), esComp A p S f x =
      ∑ i : ι, esComp A p {i} f x := by
    refine Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec
      have h2' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec
      rw [h1', h2', heq]
    · intro i _
      refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
      have hspec := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
      exact (Finset.singleton_injective hspec).symm
    · intro S hS
      have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
      conv_lhs => rw [hspec]
  rw [h0, h1, hgt, add_zero]
  rfl

/-- Variance equals the sum of squared `L²` norms of singleton and pair components. -/
theorem nativeVariance_eq_es_sum (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2) :
    nativeVariance A p f =
      (∑ i : ι, ∑ x, nativeMass A p x * (esComp A p {i} f x) ^ 2) +
      (∑ e ∈ pairs ι, ∑ x, nativeMass A p x * (esComp A p e f x) ^ 2) := by
  let nonEmpty := Finset.univ.filter (fun S : Finset ι => 1 ≤ S.card ∧ S.card ≤ 2)
  have hdiff : ∀ x, f x - nativeMean A p f = ∑ S ∈ nonEmpty, esComp A p S f x := by
    intro x
    rw [degree2_expansion A p hp1 f hdeg x]
    have hdisj : Disjoint (Finset.univ.filter (fun S : Finset ι => S.card = 1)) (pairs ι) := by
      unfold pairs; rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
    have hun : nonEmpty = (Finset.univ.filter (fun S : Finset ι => S.card = 1)) ∪ pairs ι := by
      ext S; simp only [nonEmpty, pairs, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and]; omega
    rw [hun, Finset.sum_union hdisj]
    have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), esComp A p S f x =
        ∑ i : ι, esComp A p {i} f x := by
      refine Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec,
            (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec, heq]
      · intro i _
        refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
        exact (Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec).symm
      · intro S hS
        conv_lhs => rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec]
    rw [h1]; ring
  have hvar : nativeVariance A p f =
      ∑ S ∈ nonEmpty, ∑ x, nativeMass A p x * (esComp A p S f x) ^ 2 := by
    unfold nativeVariance
    simp_rw [hdiff]
    have h1 : ∀ x, nativeMass A p x * (∑ S ∈ nonEmpty, esComp A p S f x) ^ 2 =
        ∑ S ∈ nonEmpty, ∑ T ∈ nonEmpty,
          nativeMass A p x * (esComp A p S f x * esComp A p T f x) := by
      intro x
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single S]
    · refine Finset.sum_congr rfl fun x _ => by ring
    · intro T _ hTS; exact esComp_orthog A p hp1 f (Ne.symm hTS)
    · intro h; exact absurd hS h
  -- Split nonEmpty into singletons + pairs
  rw [hvar]
  have hdisj : Disjoint (Finset.univ.filter (fun S : Finset ι => S.card = 1)) (pairs ι) := by
    unfold pairs; rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
  have hun : nonEmpty = (Finset.univ.filter (fun S : Finset ι => S.card = 1)) ∪ pairs ι := by
    ext S; simp only [nonEmpty, pairs, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and]; omega
  rw [hun, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec,
        (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec, heq]
  · intro i _
    refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
    exact (Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec).symm
  · intro S hS
    conv_lhs => rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec]

/-- Coordinate section difference identity: `f x - E_{X_i}[f] = esComp {i} + ∑_{j ≠ i} esComp {i, j}`. -/
theorem section_diff_eq_es (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2) (i : ι) (x : (k : ι) → A k) :
    f x - ∑ a : A i, p i a * f (Function.update x i a) =
      esComp A p {i} f x + ∑ j ∈ Finset.univ.erase i, esComp A p {i, j} f x := by
  have hdeg_upd : ∀ a : A i,
      f (Function.update x i a) = nativeMean A p f +
        (∑ k : ι, esComp A p {k} f (Function.update x i a)) +
        ∑ e ∈ pairs ι, esComp A p e f (Function.update x i a) :=
    fun a => degree2_expansion A p hp1 f hdeg (Function.update x i a)
  have havg : ∑ a : A i, p i a * f (Function.update x i a) =
      nativeMean A p f +
      (∑ k ∈ Finset.univ.erase i, esComp A p {k} f x) +
      (∑ e ∈ (pairs ι).filter (fun e => i ∉ e), esComp A p e f x) := by
    simp_rw [hdeg_upd, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1 i, one_mul]
    have h1 : (∑ a : A i, ∑ k : ι, p i a * esComp A p {k} f (Function.update x i a)) =
        ∑ k ∈ Finset.univ.erase i, esComp A p {k} f x := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [esComp_center A p hp1 {i} (Finset.mem_singleton_self i) f x, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hconst : ∀ a : A i, esComp A p {k} f (Function.update x i a) = esComp A p {k} f x :=
        fun a => esComp_dependsOn A p {k} f _ _ fun m hm => by
          rw [Finset.mem_singleton.mp hm]; exact Function.update_of_ne hki _ _
      simp_rw [hconst, ← Finset.sum_mul, hp1 i, one_mul]
    have h2 : (∑ a : A i, ∑ e ∈ pairs ι, p i a * esComp A p e f (Function.update x i a)) =
        ∑ e ∈ (pairs ι).filter (fun e => i ∉ e), esComp A p e f x := by
      rw [Finset.sum_comm]
      have hsplit : pairs ι = (pairs ι).filter (fun e => i ∈ e) ∪
          (pairs ι).filter (fun e => i ∉ e) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((pairs ι).filter (fun e => i ∈ e))
          ((pairs ι).filter (fun e => i ∉ e)) := by
        rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
      have htot_e : ∑ e ∈ pairs ι, ∑ a : A i, p i a * esComp A p e f (Function.update x i a) =
          (∑ e ∈ (pairs ι).filter (fun e => i ∈ e), ∑ a : A i, p i a * esComp A p e f (Function.update x i a)) +
          ∑ e ∈ (pairs ι).filter (fun e => i ∉ e), ∑ a : A i, p i a * esComp A p e f (Function.update x i a) := by
        rw [← Finset.sum_union hdisj, ← hsplit]
      rw [htot_e]
      have hz : ∑ e ∈ (pairs ι).filter (fun e => i ∈ e),
          ∑ a : A i, p i a * esComp A p e f (Function.update x i a) = 0 :=
        Finset.sum_eq_zero fun e he => esComp_center A p hp1 e (Finset.mem_filter.mp he).2 f x
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun e he => ?_
      have hi_not : i ∉ e := (Finset.mem_filter.mp he).2
      have hconst : ∀ a : A i, esComp A p e f (Function.update x i a) = esComp A p e f x :=
        fun a => esComp_dependsOn A p e f _ _ fun m hm =>
          Function.update_of_ne (fun hmi => hi_not (by rw [← hmi]; exact hm)) _ _
      simp_rw [hconst, ← Finset.sum_mul, hp1 i, one_mul]
    -- Push `p i a *` inside sums on LHS
    have hmul1 : ∀ a : A i, p i a * ∑ k : ι, esComp A p {k} f (Function.update x i a) =
        ∑ k : ι, p i a * esComp A p {k} f (Function.update x i a) := fun a => Finset.mul_sum _ _ _
    have hmul2 : ∀ a : A i, p i a * ∑ e ∈ pairs ι, esComp A p e f (Function.update x i a) =
        ∑ e ∈ pairs ι, p i a * esComp A p e f (Function.update x i a) := fun a => Finset.mul_sum _ _ _
    simp_rw [hmul1, hmul2]
    rw [h1, h2]
  rw [degree2_expansion A p hp1 f hdeg x, havg]
  have h1 : (∑ k : ι, esComp A p {k} f x) - ∑ k ∈ Finset.univ.erase i, esComp A p {k} f x =
      esComp A p {i} f x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have h2 : (∑ e ∈ pairs ι, esComp A p e f x) -
      ∑ e ∈ (pairs ι).filter (fun e => i ∉ e), esComp A p e f x =
      ∑ j ∈ Finset.univ.erase i, esComp A p {i, j} f x := by
    have hsplit : pairs ι = (pairs ι).filter (fun e => i ∈ e) ∪
        (pairs ι).filter (fun e => i ∉ e) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((pairs ι).filter (fun e => i ∈ e))
        ((pairs ι).filter (fun e => i ∉ e)) := by
      rw [Finset.disjoint_filter]; intro e _ ha hb; exact hb ha
    have htot_e : ∑ e ∈ pairs ι, esComp A p e f x =
        (∑ e ∈ (pairs ι).filter (fun e => i ∈ e), esComp A p e f x) +
        ∑ e ∈ (pairs ι).filter (fun e => i ∉ e), esComp A p e f x := by
      rw [← Finset.sum_union hdisj, ← hsplit]
    rw [htot_e, add_sub_cancel_right]
    refine Finset.sum_bij (fun e he => (Finset.card_eq_one.mp (by
      have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hmem := (Finset.mem_filter.mp he).2
      rw [Finset.card_erase_of_mem hmem, hcard])).choose) ?_ ?_ ?_ ?_
    · intro e he
      have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hmem := (Finset.mem_filter.mp he).2
      have hspec := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hmem, hcard])).choose_spec
      set j := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hmem, hcard])).choose
      have hj : j ∈ e.erase i := by rw [hspec]; exact Finset.mem_singleton_self j
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hmem₁ := (Finset.mem_filter.mp he₁).2
      have hmem₂ := (Finset.mem_filter.mp he₂).2
      have hcard₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
      have hcard₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
      have hs₁ := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hmem₁, hcard₁])).choose_spec
      have hs₂ := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hmem₂, hcard₂])).choose_spec
      rw [← Finset.insert_erase hmem₁, ← Finset.insert_erase hmem₂, hs₁, hs₂, heq]
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hcard : ({i, j} : Finset ι).card = 2 := Finset.card_pair hji.symm
      have he : ({i, j} : Finset ι) ∈ (pairs ι).filter (fun e => i ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
          Finset.mem_insert_self i {j}⟩
      refine ⟨{i, j}, he, ?_⟩
      have hspec := (Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_self i {j}), hcard])).choose_spec
      have her : ({i, j} : Finset ι).erase i = {j} := by
        ext k; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hki, rfl | rfl⟩
          · exact absurd rfl hki
          · rfl
        · rintro rfl; exact ⟨hji, Or.inr rfl⟩
      exact (Finset.singleton_injective (her.symm.trans hspec)).symm
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hspec := (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hmem, hcard])).choose_spec
      conv_lhs => rw [← Finset.insert_erase hmem, hspec]
  linarith

/-- Native influence equals the sum of squared norms of `{i}` and all pairs `{i, j}` (`j ≠ i`). -/
theorem nativeInfluence_eq_es_sum (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2) (i : ι) :
    nativeInfluence A p f i =
      (∑ x, nativeMass A p x * (esComp A p {i} f x) ^ 2) +
      ∑ j ∈ Finset.univ.erase i, ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2 := by
  let S_i : Finset (Finset ι) := insert {i} ((Finset.univ.erase i).image (fun j => ({i, j} : Finset ι)))
  have hnotmem : ({i} : Finset ι) ∉ (Finset.univ.erase i).image (fun j => ({i, j} : Finset ι)) := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, heq⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjmem : j ∈ ({i} : Finset ι) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    exact hji (Finset.mem_singleton.mp hjmem)
  have hinj : Set.InjOn (fun j => ({i, j} : Finset ι)) ((Finset.univ.erase i : Finset ι) : Set ι) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
    have h2 : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
    have hmem : j₁ ∈ ({i, j₂} : Finset ι) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rcases Finset.mem_insert.mp hmem with rfl | h
    · exact absurd rfl h1
    · exact Finset.mem_singleton.mp h
  have hdiff : ∀ x, f x - ∑ a : A i, p i a * f (Function.update x i a) =
      ∑ S ∈ S_i, esComp A p S f x := by
    intro x
    rw [section_diff_eq_es A p hp1 f hdeg i x]
    dsimp [S_i]
    rw [Finset.sum_insert hnotmem, Finset.sum_image hinj]
  unfold nativeInfluence
  simp_rw [hdiff]
  have hsq : (∑ x, nativeMass A p x * (∑ S ∈ S_i, esComp A p S f x) ^ 2) =
      ∑ S ∈ S_i, ∑ x, nativeMass A p x * (esComp A p S f x) ^ 2 := by
    have h1 : ∀ x, nativeMass A p x * (∑ S ∈ S_i, esComp A p S f x) ^ 2 =
        ∑ S ∈ S_i, ∑ T ∈ S_i, nativeMass A p x * (esComp A p S f x * esComp A p T f x) := by
      intro x
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single S]
    · refine Finset.sum_congr rfl fun x _ => by ring
    · intro T _ hTS; exact esComp_orthog A p hp1 f (Ne.symm hTS)
    · intro h; exact absurd hS h
  rw [hsq]
  dsimp [S_i]
  rw [Finset.sum_insert hnotmem, Finset.sum_image hinj]

/-! # Part III: Hilbert-Norm Popoviciu Owner Cover (`∑ i, c i ≤ 4 * B`) -/

section NonemptyAlphabets

variable [∀ i, Nonempty (A i)]

/-- Canonical arbitrary base word from `[∀ i, Nonempty (A i)]`. -/
noncomputable def baseWord : (i : ι) → A i :=
  fun i => Classical.choice (inferInstance : Nonempty (A i))

/-- Canonical pair component `pairFn A p f i j a b = esComp {i, j} f` evaluated at `(i ↦ a, j ↦ b)`. -/
noncomputable def pairFn (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ)
    (i j : ι) (a : A i) (b : A j) : ℝ :=
  esComp A p {i, j} f (Function.update (Function.update (baseWord A) i a) j b)

theorem esComp_pair_eq_pairFn (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ)
    {i j : ι} (hij : i ≠ j) (x : (k : ι) → A k) :
    esComp A p {i, j} f x = pairFn A p f i j (x i) (x j) := by
  unfold pairFn
  refine esComp_dependsOn A p {i, j} f _ _ fun k hk => ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [Function.update_of_ne hij, Function.update_self]
  · rw [Finset.mem_singleton.mp hk', Function.update_self]

theorem pairFn_symm (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ)
    {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    pairFn A p f i j a b = pairFn A p f j i b a := by
  unfold pairFn
  have hset : ({i, j} : Finset ι) = {j, i} := Finset.pair_comm i j
  rw [hset]
  refine esComp_dependsOn A p {j, i} f _ _ fun k hk => ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self]
  · rw [Finset.mem_singleton.mp hk', Function.update_of_ne hij, Function.update_self,
      Function.update_self]

theorem pairFn_center_left (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) {i j : ι} (hij : i ≠ j) (b : A j) :
    ∑ a : A i, p i a * pairFn A p f i j a b = 0 := by
  have h := esComp_center A p hp1 {i, j} (Finset.mem_insert_self i {j}) f
    (Function.update (baseWord A) j b)
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold pairFn
  refine esComp_dependsOn A p {i, j} f _ _ fun k hk => ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
  · rw [Finset.mem_singleton.mp hk', Function.update_self, Function.update_of_ne hij.symm,
      Function.update_self]

theorem pairFn_center_right (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) {i j : ι} (hij : i ≠ j) (a : A i) :
    ∑ b : A j, p j b * pairFn A p f i j a b = 0 := by
  have h := pairFn_center_left A p hp1 f hij.symm a
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairFn_symm A p f hij]

/-- Mixed second-difference amplitude `Δ i j` of `pairFn A p f i j`. -/
noncomputable def pairDelta (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ) (i j : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q : (A i × A i) × (A j × A j) =>
    |pairFn A p f i j q.1.1 q.2.1 - pairFn A p f i j q.1.1 q.2.2 -
     pairFn A p f i j q.1.2 q.2.1 + pairFn A p f i j q.1.2 q.2.2|

theorem pairDelta_nonneg (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ) (i j : ι) :
    0 ≤ pairDelta A p f i j := by
  let a0 : A i := baseWord A i
  let b0 : A j := baseWord A j
  have hle : |pairFn A p f i j a0 b0 - pairFn A p f i j a0 b0 -
      pairFn A p f i j a0 b0 + pairFn A p f i j a0 b0| ≤ pairDelta A p f i j :=
    Finset.le_sup' (f := fun q : (A i × A i) × (A j × A j) =>
      |pairFn A p f i j q.1.1 q.2.1 - pairFn A p f i j q.1.1 q.2.2 -
       pairFn A p f i j q.1.2 q.2.1 + pairFn A p f i j q.1.2 q.2.2|)
      (Finset.mem_univ ((a0, a0), (b0, b0)))
  exact (abs_nonneg _).trans hle

theorem pairDelta_symm (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ) {i j : ι} (hij : i ≠ j) :
    pairDelta A p f i j = pairDelta A p f j i := by
  have hle : ∀ (u v : ι), u ≠ v → pairDelta A p f u v ≤ pairDelta A p f v u := by
    intro u v huv
    unfold pairDelta
    rw [Finset.sup'_le_iff]
    intro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _
    have heq :
        pairFn A p f u v a₁ b₁ - pairFn A p f u v a₁ b₂ -
        pairFn A p f u v a₂ b₁ + pairFn A p f u v a₂ b₂ =
        pairFn A p f v u b₁ a₁ - pairFn A p f v u b₁ a₂ -
        pairFn A p f v u b₂ a₁ + pairFn A p f v u b₂ a₂ := by
      simp only [pairFn_symm A p f huv]; ring
    rw [heq]
    exact Finset.le_sup' (f := fun q : (A v × A v) × (A u × A u) =>
      |pairFn A p f v u q.1.1 q.2.1 - pairFn A p f v u q.1.1 q.2.2 -
       pairFn A p f v u q.1.2 q.2.1 + pairFn A p f v u q.1.2 q.2.2|)
      (Finset.mem_univ ((b₁, b₂), (a₁, a₂)))
  exact le_antisymm (hle i j hij) (hle j i hij.symm)

theorem exists_pairDelta_attained (p : (i : ι) → A i → ℝ) (f : ((k : ι) → A k) → ℝ) (i j : ι) :
    ∃ (a₁ a₂ : A i) (b₁ b₂ : A j),
      pairFn A p f i j a₁ b₁ - pairFn A p f i j a₁ b₂ -
      pairFn A p f i j a₂ b₁ + pairFn A p f i j a₂ b₂ = pairDelta A p f i j := by
  obtain ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, _, hmax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q : (A i × A i) × (A j × A j) =>
      |pairFn A p f i j q.1.1 q.2.1 - pairFn A p f i j q.1.1 q.2.2 -
       pairFn A p f i j q.1.2 q.2.1 + pairFn A p f i j q.1.2 q.2.2|)
  set val := pairFn A p f i j a₁ b₁ - pairFn A p f i j a₁ b₂ -
      pairFn A p f i j a₂ b₁ + pairFn A p f i j a₂ b₂
  rcases le_or_gt 0 val with hnn | hneg
  · refine ⟨a₁, a₂, b₁, b₂, ?_⟩
    rw [pairDelta, hmax, abs_of_nonneg hnn]
  · refine ⟨a₁, a₂, b₂, b₁, ?_⟩
    have hswap : pairFn A p f i j a₁ b₂ - pairFn A p f i j a₁ b₁ -
        pairFn A p f i j a₂ b₂ + pairFn A p f i j a₂ b₁ = -val := by dsimp [val]; ring
    rw [hswap, pairDelta, hmax, abs_of_neg hneg]

/-- **Popoviciu Hilbert-Norm Bound (halving pointwise `Δ` to `Δ/2`):**
    For every `i ≠ j` and every `b : A j`, the `L²(p i)` Hilbert norm of `a ↦ pairFn i j a b`
    is bounded by `(1/2) * pairDelta A p f i j`! -/
theorem pairFn_hilbert_norm_le_half_delta (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) {i j : ι} (hij : i ≠ j) (b : A j) :
    Real.sqrt (∑ a : A i, p i a * (pairFn A p f i j a b) ^ 2) ≤ pairDelta A p f i j / 2 := by
  have hmean : ∑ a : A i, p i a * pairFn A p f i j a b = 0 :=
    pairFn_center_left A p hp1 f hij b
  have hvar : ∀ a₁ a₂ : A i, pairFn A p f i j a₁ b - pairFn A p f i j a₂ b ≤ pairDelta A p f i j := by
    intro a₁ a₂
    have hrep : pairFn A p f i j a₁ b - pairFn A p f i j a₂ b =
        ∑ b' : A j, p j b' * (pairFn A p f i j a₁ b - pairFn A p f i j a₁ b' -
          pairFn A p f i j a₂ b + pairFn A p f i j a₂ b') := by
      have hterm : ∀ b' : A j,
          p j b' * (pairFn A p f i j a₁ b - pairFn A p f i j a₁ b' -
            pairFn A p f i j a₂ b + pairFn A p f i j a₂ b') =
          p j b' * (pairFn A p f i j a₁ b - pairFn A p f i j a₂ b) -
          p j b' * pairFn A p f i j a₁ b' + p j b' * pairFn A p f i j a₂ b' := by
        intro b'; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1 j,
        one_mul, pairFn_center_right A p hp1 f hij a₁, pairFn_center_right A p hp1 f hij a₂]
      ring
    rw [hrep]
    calc
      ∑ b' : A j, p j b' * (pairFn A p f i j a₁ b - pairFn A p f i j a₁ b' -
          pairFn A p f i j a₂ b + pairFn A p f i j a₂ b')
          ≤ ∑ b' : A j, p j b' * pairDelta A p f i j := by
            refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left ?_ (hp j b')
            exact (le_abs_self _).trans
              (Finset.le_sup' (f := fun q : (A i × A i) × (A j × A j) =>
                |pairFn A p f i j q.1.1 q.2.1 - pairFn A p f i j q.1.1 q.2.2 -
                 pairFn A p f i j q.1.2 q.2.1 + pairFn A p f i j q.1.2 q.2.2|)
                (Finset.mem_univ ((a₁, a₂), (b, b'))))
      _ = pairDelta A p f i j := by rw [← Finset.sum_mul, hp1 j, one_mul]
  have hpop := popoviciu_variance (p i) (hp i) (hp1 i) (fun a => pairFn A p f i j a b)
    (pairDelta A p f i j) hvar
  simp_rw [hmean, sub_zero] at hpop
  have hdn : 0 ≤ pairDelta A p f i j / 2 := div_nonneg (pairDelta_nonneg A p f i j) (by norm_num)
  exact (Real.sqrt_le_iff).mpr ⟨hdn, hpop⟩

/-- **Matching Mixed-Difference Bound (`∑_{k < m} Δ(u k, v k) ≤ 4 * B`).**
    For ANY vertex-disjoint matching `u, v : Fin m → ι`, averaging `f(X⁺ σ) - f(X⁻ σ)` over
    `σ : Fin m → Bool` cancels every singleton and every non-matched pair identically,
    leaving `(1/2) * ∑ k, Δ(u k, v k) ≤ 2 * B`. -/
theorem matching_delta_sum_le_four_B (p : (i : ι) → A i → ℝ)
    (hp1 : ∀ k, ∑ a : A k, p k a = 1) (f : ((k : ι) → A k) → ℝ)
    (hdeg : ESDegreeLE A p f 2) (B : ℝ) (hf : ∀ x, |f x| ≤ B)
    {m : ℕ} (u v : Fin m → ι)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hdisj : ∀ k l, u k ≠ v l) :
    ∑ k : Fin m, pairDelta A p f (u k) (v k) ≤ 4 * B := by
  classical
  -- Choose attaining quadruples (a₁ k, a₂ k, b₁ k, b₂ k) for each matched pair (u k, v k)
  choose a₁ a₂ b₁ b₂ hΔ using fun k : Fin m => exists_pairDelta_attained A p f (u k) (v k)
  -- Build X⁺ σ and X⁻ σ on Fin m → Bool
  let xp : (Fin m → Bool) → (i : ι) → A i := fun σ i =>
    if hu : ∃ k : Fin m, u k = i then
      let k := hu.choose; cast (congrArg A hu.choose_spec) (if σ k then a₁ k else a₂ k)
    else if hv : ∃ k : Fin m, v k = i then
      let k := hv.choose; cast (congrArg A hv.choose_spec) (if σ k then b₁ k else b₂ k)
    else baseWord A i
  let xm : (Fin m → Bool) → (i : ι) → A i := fun σ i =>
    if hu : ∃ k : Fin m, u k = i then
      let k := hu.choose; cast (congrArg A hu.choose_spec) (if σ k then a₁ k else a₂ k)
    else if hv : ∃ k : Fin m, v k = i then
      let k := hv.choose; cast (congrArg A hv.choose_spec) (if σ k then b₂ k else b₁ k)
    else baseWord A i
  have hcast_apply : ∀ {l k : Fin m} (w : Fin m → ι) (hw : Function.Injective w)
      (f_el : (j : Fin m) → A (w j)) (h : w l = w k),
      cast (congrArg A h) (f_el l) = f_el k := by
    intro l k w hw f_el h
    have hlk : l = k := hw h
    subst hlk; rfl
  have hxp_u : ∀ σ k, xp σ (u k) = if σ k then a₁ k else a₂ k := by
    intro σ k
    have hex : ∃ l : Fin m, u l = u k := ⟨k, rfl⟩
    simp only [xp, hex, ↓reduceDIte]
    exact hcast_apply u hu_inj (fun j => if σ j then a₁ j else a₂ j) hex.choose_spec
  have hxm_u : ∀ σ k, xm σ (u k) = if σ k then a₁ k else a₂ k := by
    intro σ k
    have hex : ∃ l : Fin m, u l = u k := ⟨k, rfl⟩
    simp only [xm, hex, ↓reduceDIte]
    exact hcast_apply u hu_inj (fun j => if σ j then a₁ j else a₂ j) hex.choose_spec
  have hxp_v : ∀ σ k, xp σ (v k) = if σ k then b₁ k else b₂ k := by
    intro σ k
    have hnu : ¬ ∃ l : Fin m, u l = v k := fun ⟨l, hl⟩ => hdisj l k hl
    have hex : ∃ l : Fin m, v l = v k := ⟨k, rfl⟩
    simp only [xp, hnu, hex, ↓reduceDIte]
    exact hcast_apply v hv_inj (fun j => if σ j then b₁ j else b₂ j) hex.choose_spec
  have hxm_v : ∀ σ k, xm σ (v k) = if σ k then b₂ k else b₁ k := by
    intro σ k
    have hnu : ¬ ∃ l : Fin m, u l = v k := fun ⟨l, hl⟩ => hdisj l k hl
    have hex : ∃ l : Fin m, v l = v k := ⟨k, rfl⟩
    simp only [xm, hnu, hex, ↓reduceDIte]
    exact hcast_apply v hv_inj (fun j => if σ j then b₂ j else b₁ j) hex.choose_spec
  have hxpm_other : ∀ σ i, (∀ k, u k ≠ i) → (∀ k, v k ≠ i) → xp σ i = xm σ i := by
    intro σ i hnu hnv
    have h1 : ¬ ∃ k, u k = i := fun ⟨k, hk⟩ => hnu k hk
    have h2 : ¬ ∃ k, v k = i := fun ⟨k, hk⟩ => hnv k hk
    simp only [xp, xm, h1, h2, ↓reduceDIte]
  -- Helper: flipping bit k in σ is a bijection on (Fin m → Bool)
  let flip (k : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun σ => Function.update σ k (!σ k)
      invFun := fun σ => Function.update σ k (!σ k)
      left_inv := fun σ => by ext l; by_cases h : l = k <;> simp [h]
      right_inv := fun σ => by ext l; by_cases h : l = k <;> simp [h] }
  -- Helper: sum over σ of `g (σ k)` is `2^(m-1) * (g true + g false)`
  have hsum_one : ∀ (k : Fin m) (g : Bool → ℝ),
      ∑ σ : Fin m → Bool, g (σ k) = (2 ^ m : ℝ) / 2 * (g true + g false) := by
    intro k g
    have hcard_t : (Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card +
        (Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card = 2 ^ m := by
      have hdisj_tf : Disjoint (Finset.univ.filter (fun σ : Fin m → Bool => σ k = true))
          (Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)) := by
        rw [Finset.disjoint_filter]; intro σ _ ht hf; rw [ht] at hf; exact Bool.noConfusion hf
      rw [← Finset.card_union_of_disjoint hdisj_tf]
      have hun : (Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)) ∪
          (Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)) = Finset.univ := by
        ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases σ k <;> simp
      rw [hun, Finset.card_univ, Fintype.card_pi]; simp
    have hcard_eq : (Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card =
        (Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card := by
      refine Finset.card_bij (fun σ _ => flip k σ) ?_ ?_ ?_
      · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
        exact ⟨Finset.mem_univ _, by simp [flip, hσ.2]⟩
      · intro σ₁ _ σ₂ _ heq; exact (flip k).injective heq
      · intro σ hσ; rw [Finset.mem_filter] at hσ
        refine ⟨flip k σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, hσ.2]⟩,
          (flip k).apply_symm_apply σ⟩
    have hsplit : ∑ σ : Fin m → Bool, g (σ k) =
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool => σ k = true), g (σ k)) +
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool => σ k = false), g (σ k)) := by
      have hdisj_tf : Disjoint (Finset.univ.filter (fun σ : Fin m → Bool => σ k = true))
          (Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)) := by
        rw [Finset.disjoint_filter]; intro σ _ ht hf; rw [ht] at hf; exact Bool.noConfusion hf
      rw [← Finset.sum_union hdisj_tf]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      cases σ k <;> simp
    rw [hsplit]
    have ht : (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool => σ k = true), g (σ k)) =
        ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card : ℝ) * g true := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]]
      simp
    have hf' : (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool => σ k = false), g (σ k)) =
        ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card : ℝ) * g false := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]]
      simp
    rw [ht, hf']
    have hcast : ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card : ℝ) +
        ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card : ℝ) = (2 ^ m : ℝ) := by
      exact_mod_cast hcard_t
    have hcast_eq : ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card : ℝ) =
        ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card : ℝ) := by
      exact_mod_cast hcard_eq
    have hhalf_t : ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = true)).card : ℝ) =
        (2 ^ m : ℝ) / 2 := by linarith
    have hhalf_f : ((Finset.univ.filter (fun σ : Fin m → Bool => σ k = false)).card : ℝ) =
        (2 ^ m : ℝ) / 2 := by linarith
    rw [hhalf_t, hhalf_f]; ring
  -- Step 1: Every singleton component cancels over ∑ σ
  have hsing : ∀ i : ι, ∑ σ : Fin m → Bool, (esComp A p {i} f (xp σ) - esComp A p {i} f (xm σ)) = 0 := by
    intro i
    by_cases hv : ∃ k : Fin m, v k = i
    · rcases hv with ⟨k, rfl⟩
      have hflip : ∀ σ, esComp A p {v k} f (xm σ) = esComp A p {v k} f (xp (flip k σ)) := by
        intro σ
        refine esComp_dependsOn A p {v k} f _ _ fun l hl => ?_
        rw [Finset.mem_singleton.mp hl, hxm_v, hxp_v]
        simp [flip]; cases σ k <;> rfl
      rw [Finset.sum_sub_distrib]
      simp_rw [hflip]
      rw [Fintype.sum_equiv (flip k) (fun σ => esComp A p {v k} f (xp (flip k σ)))
        (fun σ => esComp A p {v k} f (xp σ)) fun _ => rfl, sub_self]
    · refine Finset.sum_eq_zero fun σ _ => ?_
      have heq : esComp A p {i} f (xp σ) = esComp A p {i} f (xm σ) := by
        refine esComp_dependsOn A p {i} f _ _ fun l hl => ?_
        rw [Finset.mem_singleton.mp hl]
        by_cases hu : ∃ k, u k = i
        · rcases hu with ⟨k, rfl⟩; rw [hxp_u, hxm_u]
        · exact hxpm_other σ i (fun k hk => hu ⟨k, hk⟩) (fun k hk => hv ⟨k, hk⟩)
      rw [heq, sub_self]
  -- Step 2: Every pair e ∈ pairs ι cancels UNLESS e = {u k, v k} for some k!
  have hpair_nonmatch : ∀ e ∈ pairs ι, (∀ k : Fin m, e ≠ {u k, v k}) →
      ∑ σ : Fin m → Bool, (esComp A p e f (xp σ) - esComp A p e f (xm σ)) = 0 := by
    intro e he hnm
    have hcard : e.card = 2 := (Finset.mem_filter.mp he).2
    by_cases hv : ∃ k : Fin m, v k ∈ e
    · rcases hv with ⟨k, hvk⟩
      -- Since e ≠ {u k, v k}, u k ∉ e!
      have huk_not : u k ∉ e := by
        intro huk
        apply hnm k
        have hsub : ({u k, v k} : Finset ι) ⊆ e := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huk
          · rw [Finset.mem_singleton.mp hx']; exact hvk
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (hdisj k k)])).symm
      -- Check whether the OTHER vertex of e is some v l (l ≠ k)
      obtain ⟨w, hwe, hne_w⟩ : ∃ w ∈ e, w ≠ v k := by
        have h1 : 1 < e.card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
        by_cases hx' : x = v k
        · exact ⟨y, hy, fun h => hxy (hx'.trans h.symm)⟩
        · exact ⟨x, hx, hx'⟩
      have he_eq : e = {v k, w} := by
        have hsub : ({v k, w} : Finset ι) ⊆ e := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvk
          · rw [Finset.mem_singleton.mp hx']; exact hwe
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne_w.symm])).symm
      by_cases hwv : ∃ l : Fin m, v l = w
      · rcases hwv with ⟨l, rfl⟩
        have hlk : l ≠ k := fun h => hne_w (by rw [h])
        -- Flip BOTH k and l simultaneously!
        let flip2 : (Fin m → Bool) ≃ (Fin m → Bool) := (flip k).trans (flip l)
        have hflip : ∀ σ, esComp A p e f (xm σ) = esComp A p e f (xp (flip2 σ)) := by
          intro σ
          refine esComp_dependsOn A p e f _ _ fun x hx => ?_
          rw [he_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [hxm_v, hxp_v]
            have : flip2 σ k = !σ k := by
              simp [flip2, flip, Function.update_of_ne hlk.symm, Function.update_self]
            rw [this]; cases σ k <;> rfl
          · rw [Finset.mem_singleton.mp hx', hxm_v, hxp_v]
            have : flip2 σ l = !σ l := by
              simp [flip2, flip, Function.update_self, Function.update_of_ne hlk]
            rw [this]; cases σ l <;> rfl
        rw [Finset.sum_sub_distrib]
        simp_rw [hflip]
        rw [Fintype.sum_equiv flip2 (fun σ => esComp A p e f (xp (flip2 σ)))
          (fun σ => esComp A p e f (xp σ)) fun _ => rfl, sub_self]
      · -- w is NOT v l for any l, and w ≠ u k, so flipping k alone flips v k while fixing w!
        have hwu : w ≠ u k := fun h => huk_not (by rw [← h]; exact hwe)
        have hflip : ∀ σ, esComp A p e f (xm σ) = esComp A p e f (xp (flip k σ)) := by
          intro σ
          refine esComp_dependsOn A p e f _ _ fun x hx => ?_
          rw [he_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [hxm_v, hxp_v]; simp [flip]; cases σ k <;> rfl
          · rw [Finset.mem_singleton.mp hx']
            by_cases hwu' : ∃ l : Fin m, u l = w
            · rcases hwu' with ⟨l, rfl⟩
              have hlk : l ≠ k := fun h => hwu (by rw [h])
              rw [hxm_u, hxp_u]; simp [flip, Function.update_of_ne hlk]
            · have h1 : xp (flip k σ) w = baseWord A w := by
                simp only [xp, hwu', hwv, ↓reduceDIte]
              have h2 : xm σ w = baseWord A w := by
                simp only [xm, hwu', hwv, ↓reduceDIte]
              rw [h1, h2]
        rw [Finset.sum_sub_distrib]
        simp_rw [hflip]
        rw [Fintype.sum_equiv (flip k) (fun σ => esComp A p e f (xp (flip k σ)))
          (fun σ => esComp A p e f (xp σ)) fun _ => rfl, sub_self]
    · -- No vertex of e is any v k, so xp σ and xm σ agree identically on e!
      refine Finset.sum_eq_zero fun σ _ => ?_
      have heq : esComp A p e f (xp σ) = esComp A p e f (xm σ) := by
        refine esComp_dependsOn A p e f _ _ fun x hx => ?_
        by_cases hu : ∃ k, u k = x
        · rcases hu with ⟨k, rfl⟩; rw [hxp_u, hxm_u]
        · exact hxpm_other σ x (fun k hk => hu ⟨k, hk⟩) (fun k hk => hv ⟨k, by rw [hk]; exact hx⟩)
      rw [heq, sub_self]
  -- Step 3: Each matched pair {u k, v k} contributes (2^m / 2) * Δ(u k, v k)!
  have hpair_match : ∀ k : Fin m,
      ∑ σ : Fin m → Bool, (esComp A p {u k, v k} f (xp σ) - esComp A p {u k, v k} f (xm σ)) =
        (2 ^ m : ℝ) / 2 * pairDelta A p f (u k) (v k) := by
    intro k
    have hterm : ∀ σ : Fin m → Bool,
        esComp A p {u k, v k} f (xp σ) - esComp A p {u k, v k} f (xm σ) =
        (fun b : Bool => if b then pairFn A p f (u k) (v k) (a₁ k) (b₁ k) -
            pairFn A p f (u k) (v k) (a₁ k) (b₂ k)
          else pairFn A p f (u k) (v k) (a₂ k) (b₂ k) -
            pairFn A p f (u k) (v k) (a₂ k) (b₁ k)) (σ k) := by
      intro σ
      rw [esComp_pair_eq_pairFn A p f (hdisj k k) (xp σ),
          esComp_pair_eq_pairFn A p f (hdisj k k) (xm σ),
          hxp_u, hxp_v, hxm_u, hxm_v]
      cases σ k <;> simp
    simp_rw [hterm]
    have h1 := hsum_one k (fun b : Bool => if b then pairFn A p f (u k) (v k) (a₁ k) (b₁ k) -
        pairFn A p f (u k) (v k) (a₁ k) (b₂ k)
      else pairFn A p f (u k) (v k) (a₂ k) (b₂ k) -
        pairFn A p f (u k) (v k) (a₂ k) (b₁ k))
    rw [h1]
    congr 1
    rw [← hΔ k]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  -- Step 4: Combine everything!
  let M_edges : Finset (Finset ι) := Finset.univ.image (fun k : Fin m => ({u k, v k} : Finset ι))
  have hM_sub : M_edges ⊆ pairs ι := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (hdisj k k)⟩
  have hM_inj : Set.InjOn (fun k : Fin m => ({u k, v k} : Finset ι)) ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    intro k₁ _ k₂ _ heq
    dsimp only at heq
    have hmem : u k₁ ∈ ({u k₂, v k₂} : Finset ι) := by
      rw [← heq]; exact Finset.mem_insert_self (u k₁) {v k₁}
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hu_inj h1
    · exact absurd (Finset.mem_singleton.mp h2) (hdisj k₁ k₂)
  have htotal_eq : ∑ σ : Fin m → Bool, (f (xp σ) - f (xm σ)) =
      (2 ^ m : ℝ) / 2 * ∑ k : Fin m, pairDelta A p f (u k) (v k) := by
    have hexp : ∀ σ : Fin m → Bool, f (xp σ) - f (xm σ) =
        (∑ i : ι, (esComp A p {i} f (xp σ) - esComp A p {i} f (xm σ))) +
        ∑ e ∈ pairs ι, (esComp A p e f (xp σ) - esComp A p e f (xm σ)) := by
      intro σ
      rw [degree2_expansion A p hp1 f hdeg (xp σ), degree2_expansion A p hp1 f hdeg (xm σ),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := pairs ι)]
    rw [Finset.sum_eq_zero (fun i _ => hsing i), zero_add]
    rw [← Finset.sum_sdiff hM_sub]
    have hrest : ∑ e ∈ pairs ι \ M_edges,
        ∑ σ : Fin m → Bool, (esComp A p e f (xp σ) - esComp A p e f (xm σ)) = 0 := by
      refine Finset.sum_eq_zero fun e he => hpair_nonmatch e (Finset.mem_sdiff.mp he).1 fun k hk => ?_
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
    rw [hrest, zero_add]
    dsimp [M_edges]
    rw [Finset.sum_image hM_inj]
    simp_rw [hpair_match]
    rw [← Finset.mul_sum]
  have hupper : ∑ σ : Fin m → Bool, (f (xp σ) - f (xm σ)) ≤ (2 ^ m : ℝ) * (2 * B) := by
    calc
      ∑ σ : Fin m → Bool, (f (xp σ) - f (xm σ))
          ≤ ∑ _σ : Fin m → Bool, (2 * B) := Finset.sum_le_sum fun σ _ => by
            have h1 := abs_le.mp (hf (xp σ))
            have h2 := abs_le.mp (hf (xm σ))
            linarith
      _ = (Fintype.card (Fin m → Bool) : ℝ) * (2 * B) := by simp
      _ = (2 ^ m : ℝ) * (2 * B) := by rw [Fintype.card_pi]; simp
  have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [htotal_eq] at hupper
  have hmul : (2 ^ m : ℝ) * (∑ k : Fin m, pairDelta A p f (u k) (v k)) ≤ (2 ^ m : ℝ) * (4 * B) := by
    linarith
  exact (mul_le_mul_iff_of_pos_left hpow_pos).mp hmul

/-- **Greedy Matching Peeling (General Symmetric Edge Weight `w : ι → ι → ℝ`).**
    Produces vertex cover `c : ι → ℝ` and a vertex-disjoint matching `(u, v)` such that:
    (1) `∀ i ≠ j, w i j ≤ max (c i) (c j)`
    (2) `∑ i, c i = 2 * ∑ k, w (u k) (v k)`. -/
theorem greedy_matching_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (hw_nn : ∀ i j, 0 ≤ w i j) (_hw_symm : ∀ i j, i ≠ j → w i j = w j i) :
    ∃ (c : ι → ℝ) (m : ℕ) (u v : Fin m → ι),
      (∀ i, 0 ≤ c i) ∧
      (∀ i j, i ≠ j → w i j ≤ max (c i) (c j)) ∧
      Function.Injective u ∧ Function.Injective v ∧ (∀ k l, u k ≠ v l) ∧
      (∑ i : ι, c i = 2 * ∑ k : Fin m, w (u k) (v k)) := by
  classical
  -- Prove generalized statement on any subset V : Finset ι by strong induction on V.card
  suffices hgen : ∀ (n : ℕ) (V : Finset ι), V.card ≤ n →
      ∃ (c : ι → ℝ) (m : ℕ) (u v : Fin m → ι),
        (∀ i, 0 ≤ c i) ∧ (∀ i ∉ V, c i = 0) ∧
        (∀ i ∈ V, ∀ j ∈ V, i ≠ j → w i j ≤ max (c i) (c j)) ∧
        Function.Injective u ∧ Function.Injective v ∧ (∀ k l, u k ≠ v l) ∧
        (∀ k, u k ∈ V ∧ v k ∈ V) ∧
        (∑ i ∈ V, c i = 2 * ∑ k : Fin m, w (u k) (v k)) by
    obtain ⟨c, m, u, v, hc, _, hcov, hu, hv, hdisj, _, hsum⟩ := hgen (Fintype.card ι) Finset.univ le_rfl
    exact ⟨c, m, u, v, hc, fun i j hij => hcov i (Finset.mem_univ _) j (Finset.mem_univ _) hij,
      hu, hv, hdisj, hsum⟩
  intro n
  induction n with
  | zero =>
    intro V hV
    have hVe : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
    subst hVe
    exact ⟨fun _ => 0, 0, Fin.elim0, Fin.elim0, fun _ => le_rfl, fun _ _ => rfl,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      by simp⟩
  | succ n ih =>
    intro V hV
    let E_V := (V ×ˢ V).filter fun q : ι × ι => q.1 ≠ q.2
    by_cases hE : E_V.Nonempty
    · obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hmax⟩ := Finset.exists_max_image E_V (fun q => w q.1 q.2) hE
      rw [Finset.mem_filter, Finset.mem_product] at hij₀_mem
      obtain ⟨⟨hi₀, hj₀⟩, hij₀⟩ := hij₀_mem
      let V' := (V.erase i₀).erase j₀
      have hV'_card : V'.card ≤ n := by
        have h1 : j₀ ∈ V.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, hj₀⟩
        have h2 : V'.card + 1 = (V.erase i₀).card := Finset.card_erase_add_one h1
        have h3 : (V.erase i₀).card + 1 = V.card := Finset.card_erase_add_one hi₀
        omega
      obtain ⟨c', m', u', v', hc', hc'0, hcov', hu', hv', hdisj', hmem', hsum'⟩ := ih V' hV'_card
      let c : ι → ℝ := fun x => if x = i₀ ∨ x = j₀ then w i₀ j₀ else c' x
      let u : Fin (m' + 1) → ι := Fin.cons i₀ u'
      let v : Fin (m' + 1) → ι := Fin.cons j₀ v'
      have hi₀_not : i₀ ∉ V' := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hj₀_not : j₀ ∉ V' := fun h => (Finset.mem_erase.mp h).1 rfl
      refine ⟨c, m' + 1, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; dsimp [c]; split_ifs
        · exact hw_nn i₀ j₀
        · exact hc' x
      · intro x hx
        have hxi : x ≠ i₀ := fun h => hx (by rw [h]; exact hi₀)
        have hxj : x ≠ j₀ := fun h => hx (by rw [h]; exact hj₀)
        have hx' : x ∉ V' := fun h => hx (Finset.erase_subset i₀ V (Finset.erase_subset j₀ _ h))
        simp [c, hxi, hxj, hc'0 x hx']
      · intro x hx y hy hxy
        by_cases hx0 : x = i₀ ∨ x = j₀
        · have hcx : c x = w i₀ j₀ := by simp [c, hx0]
          have hle : w x y ≤ w i₀ j₀ :=
            hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
          rw [hcx]; exact hle.trans (le_max_left _ _)
        · by_cases hy0 : y = i₀ ∨ y = j₀
          · have hcy : c y = w i₀ j₀ := by simp [c, hy0]
            have hle : w x y ≤ w i₀ j₀ :=
              hmax (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
            rw [hcy]; exact hle.trans (le_max_right _ _)
          · push Not at hx0 hy0
            have hx' : x ∈ V' := Finset.mem_erase.mpr ⟨hx0.2, Finset.mem_erase.mpr ⟨hx0.1, hx⟩⟩
            have hy' : y ∈ V' := Finset.mem_erase.mpr ⟨hy0.2, Finset.mem_erase.mpr ⟨hy0.1, hy⟩⟩
            have hcx : c x = c' x := by simp [c, hx0.1, hx0.2]
            have hcy : c y = c' y := by simp [c, hy0.1, hy0.2]
            rw [hcx, hcy]
            exact hcov' x hx' y hy' hxy
      · intro a
        refine Fin.cases ?_ (fun a' => ?_) a <;> intro b <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · dsimp only [u] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (by rw [hab]; exact (hmem' b').1) hi₀_not
        · dsimp only [u] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (by rw [← hab]; exact (hmem' a').1) hi₀_not
        · dsimp only [u] at hab; simp only [Fin.cons_succ] at hab
          exact congrArg Fin.succ (hu' hab)
      · intro a
        refine Fin.cases ?_ (fun a' => ?_) a <;> intro b <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · dsimp only [v] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (by rw [hab]; exact (hmem' b').2) hj₀_not
        · dsimp only [v] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (by rw [← hab]; exact (hmem' a').2) hj₀_not
        · dsimp only [v] at hab; simp only [Fin.cons_succ] at hab
          exact congrArg Fin.succ (hv' hab)
      · intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · exact hij₀
        · intro heq; dsimp only [u, v] at heq; simp only [Fin.cons_zero, Fin.cons_succ] at heq
          exact hi₀_not (by rw [heq]; exact (hmem' b').2)
        · intro heq; dsimp only [u, v] at heq; simp only [Fin.cons_zero, Fin.cons_succ] at heq
          exact hj₀_not (by rw [← heq]; exact (hmem' a').1)
        · dsimp only [u, v, Fin.cons_succ]; exact hdisj' a' b'
      · intro k
        refine Fin.cases ⟨hi₀, hj₀⟩ (fun k' => ?_) k
        have h := hmem' k'
        exact ⟨Finset.erase_subset i₀ V (Finset.erase_subset j₀ _ h.1),
               Finset.erase_subset i₀ V (Finset.erase_subset j₀ _ h.2)⟩
      · have hj_mem : j₀ ∈ V.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, hj₀⟩
        rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hj_mem]
        have hci : c i₀ = w i₀ j₀ := by simp [c]
        have hcj : c j₀ = w i₀ j₀ := by simp [c]
        have hrest : ∑ x ∈ V', c x = ∑ x ∈ V', c' x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxj : x ≠ j₀ := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [c, hxi, hxj]
        rw [hci, hcj, hrest, hsum', Fin.sum_univ_succ]
        simp only [u, v, Fin.cons_zero, Fin.cons_succ]
        ring
    · -- E_V is empty, so V has ≤ 1 element; c = 0 covers vacuously!
      refine ⟨fun _ => 0, 0, Fin.elim0, Fin.elim0, fun _ => le_rfl, fun _ _ => rfl, ?_,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        by simp⟩
      intro x hx y hy hxy
      exact absurd ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩ hE

/-- **Hilbert-Norm Owner Cover Theorem (`∑ i, c i ≤ 4 * B`):**
    There exists a vertex budget `c : ι → ℝ` (`0 ≤ c i`) and an ownership assignment `own` of
    every unordered pair `e ∈ pairs ι` to one of its two endpoints such that:
    (1) `∑ i, c i ≤ 4 * B` (HALF of the prior `8 * B` pointwise cover!);
    (2) for every `i` and every neighbor `j` owned by `i` and every `b : A j`,
        `√(∑ a, p i a * (pairFn i j a b)^2) ≤ c i`. -/
theorem exists_hilbert_owner_cover_4B (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    ∃ (c : ι → ℝ) (owned : ι → Finset ι),
      (∀ i, 0 ≤ c i) ∧
      (∀ i, i ∉ owned i) ∧
      (∀ i j, i ≠ j → (j ∈ owned i ∧ i ∉ owned j) ∨ (i ∈ owned j ∧ j ∉ owned i)) ∧
      (∀ i, ∀ j ∈ owned i, ∀ b : A j,
        Real.sqrt (∑ a : A i, p i a * (pairFn A p f i j a b) ^ 2) ≤ c i) ∧
      (∑ i : ι, c i ≤ 4 * B) := by
  classical
  let w : ι → ι → ℝ := fun i j => pairDelta A p f i j / 2
  obtain ⟨c, m, u, v, hc, hcov, hu, hv, hdisj, hsum⟩ :=
    greedy_matching_cover w
      (fun i j => div_nonneg (pairDelta_nonneg A p f i j) (by norm_num))
      (fun i j hij => by dsimp [w]; rw [pairDelta_symm A p f hij])
  -- Pick a linear order on ι via Fintype.equivFin to break ties when c i = c j
  let ord : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let owns : ι → ι → Prop := fun i j =>
    i ≠ j ∧ (c j < c i ∨ (c i = c j ∧ ord i < ord j))
  let owned : ι → Finset ι := fun i => Finset.univ.filter (fun j => owns i j)
  refine ⟨c, owned, hc, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.1 rfl
  · intro i j hij
    rcases lt_trichotomy (c i) (c j) with hlt | heq | hgt
    · right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, Or.inl hlt⟩, ?_⟩
      intro hmem; rcases (Finset.mem_filter.mp hmem).2.2 with h1 | ⟨h2, _⟩ <;> linarith
    · have hne_ord : ord i ≠ ord j := fun h => hij (ord.injective h)
      rcases lt_or_gt_of_ne hne_ord with hlt | hgt
      · left
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Or.inr ⟨heq, hlt⟩⟩, ?_⟩
        intro hmem; rcases (Finset.mem_filter.mp hmem).2.2 with h1 | ⟨_, h2⟩
        · linarith
        · exact lt_asymm hlt h2
      · right
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, Or.inr ⟨heq.symm, hgt⟩⟩, ?_⟩
        intro hmem; rcases (Finset.mem_filter.mp hmem).2.2 with h1 | ⟨_, h2⟩
        · linarith
        · exact lt_asymm hgt h2
    · left
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, Or.inl hgt⟩, ?_⟩
      intro hmem; rcases (Finset.mem_filter.mp hmem).2.2 with h1 | ⟨h2, _⟩ <;> linarith
  · intro i j hj b
    obtain ⟨hij, hcmp⟩ := (Finset.mem_filter.mp hj).2
    have hcji : c j ≤ c i := by rcases hcmp with h | ⟨h, _⟩ <;> linarith
    have hmax : max (c i) (c j) = c i := max_eq_left hcji
    have hdel : pairDelta A p f i j / 2 ≤ c i := by rw [← hmax]; exact hcov i j hij
    exact (pairFn_hilbert_norm_le_half_delta A p hp hp1 f hij b).trans hdel
  · have hm_bound := matching_delta_sum_le_four_B A p hp1 f hdeg B hf u v hu hv hdisj
    have h2 : 2 * ∑ k : Fin m, w (u k) (v k) = ∑ k : Fin m, pairDelta A p f (u k) (v k) := by
      dsimp [w]; rw [← Finset.sum_div]; ring
    linarith

/-! # Part IV: Shifted-Hilbert Fourth-Moment Closure by Induction on Owned Neighbors -/

section HilbertFourthMoment

variable {α : Type} [Fintype α]

/-- Weighted inner product in `H = L²(α, q)`. -/
def hInner (q : α → ℝ) (u v : α → ℝ) : ℝ := ∑ a : α, q a * (u a * v a)

/-- Weighted squared norm in `H = L²(α, q)`. -/
def hNormSq (q : α → ℝ) (u : α → ℝ) : ℝ := hInner q u u

theorem hInner_symm (q : α → ℝ) (u v : α → ℝ) : hInner q u v = hInner q v u := by
  unfold hInner; refine Finset.sum_congr rfl fun a _ => by ring

theorem hNormSq_nonneg (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (u : α → ℝ) : 0 ≤ hNormSq q u :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (mul_self_nonneg (u a))

theorem hInner_sq_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (u v : α → ℝ) :
    (hInner q u v) ^ 2 ≤ hNormSq q u * hNormSq q v := by
  have hcs := weighted_cauchy_schwarz Finset.univ q u v (fun a _ => hq a)
  have h1 : (∑ a : α, q a * u a * v a) = hInner q u v := by
    unfold hInner; refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : (∑ a : α, q a * (u a) ^ 2) = hNormSq q u := by
    unfold hNormSq hInner; refine Finset.sum_congr rfl fun a _ => by ring
  have h3 : (∑ a : α, q a * (v a) ^ 2) = hNormSq q v := by
    unfold hNormSq hInner; refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, h3] at hcs; exact hcs

theorem abs_hInner_le (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (u v : α → ℝ) :
    |hInner q u v| ≤ Real.sqrt (hNormSq q u) * Real.sqrt (hNormSq q v) := by
  have hsq := hInner_sq_le q hq u v
  have hr : 0 ≤ Real.sqrt (hNormSq q u) * Real.sqrt (hNormSq q v) := by positivity
  have hr2 : (Real.sqrt (hNormSq q u) * Real.sqrt (hNormSq q v)) ^ 2 =
      hNormSq q u * hNormSq q v := by
    rw [mul_pow, Real.sq_sqrt (hNormSq_nonneg q hq u), Real.sq_sqrt (hNormSq_nonneg q hq v)]
  have h1 : (hInner q u v) ^ 2 ≤ (Real.sqrt (hNormSq q u) * Real.sqrt (hNormSq q v)) ^ 2 := by
    rw [hr2]; exact hsq
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

omit [∀ i, Nonempty (A i)] in
/-- **Inductive Shifted-Hilbert Fourth-Moment Theorem:**
    For any subset `J : Finset ι`, constant vector `v₀ : α → ℝ` (`a = √(hNormSq q v₀)`),
    and independent mean-zero increments `W : (j : ι) → A j → (α → ℝ)` with `√(hNormSq q (W j b)) ≤ c`:
    let `Z(x) = v₀ + ∑ j ∈ J, W j (x j)` and `s = ∑ j ∈ J, E[hNormSq q (W j (X_j))]`.
    Then:
    (1) `E[hNormSq q (Z X)] = a² + s`
    (2) `E[(hNormSq q (Z X))²] ≤ 3 (a² + s)² - 2 a⁴ + 4 a c s + c² s`. -/
theorem shifted_hilbert_moments (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (q : α → ℝ) (hq : ∀ a, 0 ≤ q a)
    (v₀ : α → ℝ) (W : (j : ι) → A j → (α → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hmean : ∀ j a, ∑ b : A j, p j b * W j b a = 0)
    (hbound : ∀ j b, Real.sqrt (hNormSq q (W j b)) ≤ c)
    (J : Finset ι) :
    let a := Real.sqrt (hNormSq q v₀)
    let Z : ((k : ι) → A k) → (α → ℝ) := fun x u => v₀ u + ∑ j ∈ J, W j (x j) u
    let s := ∑ j ∈ J, ∑ b : A j, p j b * hNormSq q (W j b)
    (∑ x, nativeMass A p x * hNormSq q (Z x) = a ^ 2 + s) ∧
    (∑ x, nativeMass A p x * (hNormSq q (Z x)) ^ 2 ≤
      3 * (a ^ 2 + s) ^ 2 - 2 * a ^ 4 + 4 * a * c * s + c ^ 2 * s) ∧
    (∀ u : α, ∑ x, nativeMass A p x * Z x u = v₀ u) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    dsimp only
    have ha2 : (Real.sqrt (hNormSq q v₀)) ^ 2 = hNormSq q v₀ :=
      Real.sq_sqrt (hNormSq_nonneg q hq v₀)
    simp only [Finset.sum_empty, add_zero, mul_zero]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul, one_mul, ha2]
    refine ⟨rfl, ?_, fun u => by rw [← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]⟩
    have ha4 : (Real.sqrt (hNormSq q v₀)) ^ 4 = (hNormSq q v₀) ^ 2 := by
      calc (Real.sqrt (hNormSq q v₀)) ^ 4 = ((Real.sqrt (hNormSq q v₀)) ^ 2) ^ 2 := by ring
        _ = (hNormSq q v₀) ^ 2 := by rw [ha2]
    rw [ha4]; linarith
  | @insert j₀ J' hj₀ ih =>
    obtain ⟨ih2, ih4, ihmean⟩ := ih
    set a := Real.sqrt (hNormSq q v₀)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    set Z' : ((k : ι) → A k) → (α → ℝ) := fun x u => v₀ u + ∑ j ∈ J', W j (x j) u
    set Z : ((k : ι) → A k) → (α → ℝ) := fun x u => v₀ u + ∑ j ∈ insert j₀ J', W j (x j) u
    set s' := ∑ j ∈ J', ∑ b : A j, p j b * hNormSq q (W j b)
    set σ2 := ∑ b : A j₀, p j₀ b * hNormSq q (W j₀ b)
    set s := ∑ j ∈ insert j₀ J', ∑ b : A j, p j b * hNormSq q (W j b)
    have hs_eq : s = σ2 + s' := Finset.sum_insert hj₀
    have hσ2_nn : 0 ≤ σ2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hp j₀ b) (hNormSq_nonneg q hq _)
    have hZ_split : ∀ x u, Z x u = Z' x u + W j₀ (x j₀) u := by
      intro x u; dsimp [Z, Z']; rw [Finset.sum_insert hj₀]; ring
    have hZ'_indep : ∀ x (b : A j₀), Z' (Function.update x j₀ b) = Z' x := by
      intro x b; ext u; dsimp [Z']
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (fun h => hj₀ (by rw [← h]; exact hj))]
    -- Factoring lemma for independent functions of Z' and W j₀ (x j₀):
    have hfactor : ∀ (F : (α → ℝ) → ℝ) (G : A j₀ → ℝ),
        ∑ x, nativeMass A p x * (F (Z' x) * G (x j₀)) =
          (∑ x, nativeMass A p x * F (Z' x)) * (∑ b : A j₀, p j₀ b * G b) := by
      intro F G
      rw [← sum_nativeMass_update A p hp1 j₀ (fun x => F (Z' x) * G (x j₀))]
      have hinner : ∀ x, (∑ b : A j₀, p j₀ b * (F (Z' (Function.update x j₀ b)) *
          G (Function.update x j₀ b j₀))) = F (Z' x) * (∑ b : A j₀, p j₀ b * G b) := by
        intro x
        simp_rw [hZ'_indep x, Function.update_self]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
    -- Bilinear decoupling for hInner (F x) (G (x j₀)):
    have hinner_factor : ∀ (F : (α → ℝ) → (α → ℝ)) (G : A j₀ → (α → ℝ)),
        ∑ x, nativeMass A p x * hInner q (F (Z' x)) (G (x j₀)) =
          hInner q (fun u => ∑ x, nativeMass A p x * F (Z' x) u)
            (fun u => ∑ b : A j₀, p j₀ b * G b u) := by
      intro F G
      unfold hInner
      have h1 : ∀ x, nativeMass A p x * ∑ u : α, q u * (F (Z' x) u * G (x j₀) u) =
          ∑ u : α, q u * (nativeMass A p x * (F (Z' x) u * G (x j₀) u)) := by
        intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, hfactor (fun z => F z u) (fun b => G b u)]
    -- Mean of Z
    have hmeanZ : ∀ u : α, ∑ x, nativeMass A p x * Z x u = v₀ u := by
      intro u
      simp_rw [hZ_split, mul_add, Finset.sum_add_distrib]
      have hW0 : ∑ x, nativeMass A p x * W j₀ (x j₀) u = 0 := by
        have h := hfactor (fun _ => (1 : ℝ)) (fun b => W j₀ b u)
        simp only [one_mul, mul_one, sum_nativeMass A p hp1, hmean j₀ u, mul_zero] at h
        exact h
      rw [ihmean u, hW0, add_zero]
    -- Pointwise norm-squared identity for Z = Z' + W j₀
    have hns_add : ∀ x, hNormSq q (Z x) =
        hNormSq q (Z' x) + 2 * hInner q (Z' x) (W j₀ (x j₀)) + hNormSq q (W j₀ (x j₀)) := by
      intro x; unfold hNormSq hInner
      have hterm : ∀ u : α, q u * (Z x u * Z x u) =
          q u * (Z' x u * Z' x u) + 2 * (q u * (Z' x u * W j₀ (x j₀) u)) +
          q u * (W j₀ (x j₀) u * W j₀ (x j₀) u) := by
        intro u; rw [hZ_split x u]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Second moment of Z
    have hmom2 : ∑ x, nativeMass A p x * hNormSq q (Z x) = a ^ 2 + s := by
      simp_rw [hns_add, mul_add, Finset.sum_add_distrib]
      have hcross : ∑ x, nativeMass A p x * (2 * hInner q (Z' x) (W j₀ (x j₀))) = 0 := by
        have h1 : (∑ x, nativeMass A p x * (2 * hInner q (Z' x) (W j₀ (x j₀)))) =
            2 * ∑ x, nativeMass A p x * hInner q (Z' x) (W j₀ (x j₀)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, hinner_factor (fun z => z) (W j₀)]
        have hz : (fun u => ∑ b : A j₀, p j₀ b * W j₀ b u) = 0 := funext (hmean j₀)
        rw [hz]; unfold hInner; simp
      have hW2 : ∑ x, nativeMass A p x * hNormSq q (W j₀ (x j₀)) = σ2 := by
        have h := hfactor (fun _ => (1 : ℝ)) (fun b => hNormSq q (W j₀ b))
        simp only [one_mul, mul_one, sum_nativeMass A p hp1] at h
        exact h
      rw [ih2, hcross, hW2, hs_eq]; ring
    -- Fourth moment of Z: expand (A + 2B + C)^2 = A^2 + 4AB + 2AC + 4B^2 + 4BC + C^2
    have hmom4 : ∑ x, nativeMass A p x * (hNormSq q (Z x)) ^ 2 ≤
        3 * (a ^ 2 + s) ^ 2 - 2 * a ^ 4 + 4 * a * c * s + c ^ 2 * s := by
      have hexp4 : ∀ x, nativeMass A p x * (hNormSq q (Z x)) ^ 2 =
          nativeMass A p x * (hNormSq q (Z' x)) ^ 2 +
          4 * (nativeMass A p x * hInner q (fun u => hNormSq q (Z' x) * Z' x u) (W j₀ (x j₀))) +
          2 * (nativeMass A p x * (hNormSq q (Z' x) * hNormSq q (W j₀ (x j₀)))) +
          4 * (nativeMass A p x * (hInner q (Z' x) (W j₀ (x j₀))) ^ 2) +
          4 * (nativeMass A p x * hInner q (Z' x) (fun u => hNormSq q (W j₀ (x j₀)) * W j₀ (x j₀) u)) +
          nativeMass A p x * (hNormSq q (W j₀ (x j₀))) ^ 2 := by
        intro x
        have hlin1 : hInner q (fun u => hNormSq q (Z' x) * Z' x u) (W j₀ (x j₀)) =
            hNormSq q (Z' x) * hInner q (Z' x) (W j₀ (x j₀)) := by
          unfold hInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        have hlin2 : hInner q (Z' x) (fun u => hNormSq q (W j₀ (x j₀)) * W j₀ (x j₀) u) =
            hNormSq q (W j₀ (x j₀)) * hInner q (Z' x) (W j₀ (x j₀)) := by
          unfold hInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hns_add x, hlin1, hlin2]; ring
      simp_rw [hexp4, Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Term 1: ih4
      -- Term 2: vanishes by mean zero of W j₀
      have ht2 : ∑ x, nativeMass A p x * hInner q (fun u => hNormSq q (Z' x) * Z' x u) (W j₀ (x j₀)) = 0 := by
        rw [hinner_factor (fun z u => hNormSq q z * z u) (W j₀)]
        have hz : (fun u => ∑ b : A j₀, p j₀ b * W j₀ b u) = 0 := funext (hmean j₀)
        rw [hz]; unfold hInner; simp
      -- Term 3: exact product (a^2 + s') * σ2
      have ht3 : ∑ x, nativeMass A p x * (hNormSq q (Z' x) * hNormSq q (W j₀ (x j₀))) =
          (a ^ 2 + s') * σ2 := by
        rw [hfactor (hNormSq q) (fun b => hNormSq q (W j₀ b)), ih2]
      -- Term 4: ≤ (a^2 + s') * σ2 by Cauchy-Schwarz
      have ht4 : ∑ x, nativeMass A p x * (hInner q (Z' x) (W j₀ (x j₀))) ^ 2 ≤ (a ^ 2 + s') * σ2 := by
        calc
          ∑ x, nativeMass A p x * (hInner q (Z' x) (W j₀ (x j₀))) ^ 2
              ≤ ∑ x, nativeMass A p x * (hNormSq q (Z' x) * hNormSq q (W j₀ (x j₀))) :=
                Finset.sum_le_sum fun x _ =>
                  mul_le_mul_of_nonneg_left (hInner_sq_le q hq _ _) (nativeMass_nonneg A p hp x)
          _ = (a ^ 2 + s') * σ2 := ht3
      -- Term 5: = hInner q v₀ (E[‖W j₀‖² W j₀]) ≤ a * c * σ2
      have ht5 : ∑ x, nativeMass A p x *
          hInner q (Z' x) (fun u => hNormSq q (W j₀ (x j₀)) * W j₀ (x j₀) u) ≤ a * c * σ2 := by
        rw [hinner_factor (fun z => z) (fun b u => hNormSq q (W j₀ b) * W j₀ b u)]
        have hv0 : (fun u => ∑ x, nativeMass A p x * Z' x u) = v₀ := funext ihmean
        rw [hv0]
        -- Expand hInner q v₀ (∑ b, p j₀ b * hNormSq q (W j₀ b) * W j₀ b)
        have hlin : hInner q v₀ (fun u => ∑ b : A j₀, p j₀ b * (hNormSq q (W j₀ b) * W j₀ b u)) =
            ∑ b : A j₀, p j₀ b * hNormSq q (W j₀ b) * hInner q v₀ (W j₀ b) := by
          unfold hInner
          have h1 : ∀ u : α, q u * (v₀ u * ∑ b : A j₀, p j₀ b * (hNormSq q (W j₀ b) * W j₀ b u)) =
              ∑ b : A j₀, p j₀ b * hNormSq q (W j₀ b) * (q u * (v₀ u * W j₀ b u)) := by
            intro u; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        rw [hlin]
        calc
          ∑ b : A j₀, p j₀ b * hNormSq q (W j₀ b) * hInner q v₀ (W j₀ b)
              ≤ ∑ b : A j₀, p j₀ b * hNormSq q (W j₀ b) * (a * c) := by
                refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (hp j₀ b) (hNormSq_nonneg q hq _))
                exact (le_abs_self _).trans ((abs_hInner_le q hq v₀ (W j₀ b)).trans
                  (mul_le_mul_of_nonneg_left (hbound j₀ b) ha_nn))
          _ = a * c * σ2 := by rw [← Finset.sum_mul]; dsimp [σ2]; ring
      -- Term 6: ≤ c² * σ2
      have ht6 : ∑ x, nativeMass A p x * (hNormSq q (W j₀ (x j₀))) ^ 2 ≤ c ^ 2 * σ2 := by
        have hW4 : ∑ x, nativeMass A p x * (hNormSq q (W j₀ (x j₀))) ^ 2 =
            ∑ b : A j₀, p j₀ b * (hNormSq q (W j₀ b)) ^ 2 := by
          have h := hfactor (fun _ => (1 : ℝ)) (fun b => (hNormSq q (W j₀ b)) ^ 2)
          simp only [one_mul, mul_one, sum_nativeMass A p hp1] at h
          exact h
        rw [hW4]
        calc
          ∑ b : A j₀, p j₀ b * (hNormSq q (W j₀ b)) ^ 2
              ≤ ∑ b : A j₀, p j₀ b * (c ^ 2 * hNormSq q (W j₀ b)) := by
                refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hp j₀ b)
                have hcb : hNormSq q (W j₀ b) ≤ c ^ 2 := by
                  have h1 := hbound j₀ b
                  have h2 := hNormSq_nonneg q hq (W j₀ b)
                  nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (hNormSq q (W j₀ b))]
                have h2 := hNormSq_nonneg q hq (W j₀ b)
                nlinarith
          _ = c ^ 2 * σ2 := by
                dsimp [σ2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      -- Assemble induction step: extra 3 * σ2^2 ≥ 0 gives the bound!
      rw [ht2, ht3, hs_eq]
      nlinarith [ih4, ht4, ht5, ht6, sq_nonneg σ2]
    exact ⟨hmom2, hmom4, hmeanZ⟩

end HilbertFourthMoment

/-! # Part V: Section Budgets — Simplex (`2(1+√2) B`) AND Binary Square (`4 B`) -/

omit [∀ i, Nonempty (A i)] in
/-- Exact Bernoulli-`t` switching polynomial identity on a degree-2 function `f`. -/
theorem bernoulli_switch_poly (p : (i : ι) → A i → ℝ) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2) (x y : (k : ι) → A k) :
    ∃ qcoeff : ℝ, ∀ t : ℝ,
      ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) * f (merge A S y x) =
        f x + t * (∑ i : ι, (f (Function.update x i (y i)) - f x)) + t ^ 2 * qcoeff := by
  classical
  -- Helper: Bernoulli weight of subset S
  let μB (t : ℝ) (S : Finset ι) : ℝ := t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card)
  -- Sum of μB t S over all S = 1
  have hsum_all : ∀ t : ℝ, ∑ S : Finset ι, μB t S = 1 := by
    intro t
    have hprod : ∏ _i : ι, (t + (1 - t)) = ∑ S : Finset ι, μB t S := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp [μB]
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ]
    have h1 : ∏ _i : ι, (t + (1 - t)) = 1 := by simp
    rw [← hprod, h1]
  -- Marginal of μB on a single coordinate i: ∑_{i ∈ S} μB = t
  have hsum_i : ∀ (t : ℝ) (i : ι), ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), μB t S = t := by
    intro t i
    have hprod : ∏ _k ∈ Finset.univ.erase i, (t + (1 - t)) = 1 := by simp
    rw [Finset.prod_add] at hprod
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), μB t S) =
        t * ∑ T ∈ (Finset.univ.erase i).powerset,
          t ^ T.card * (1 - t) ^ ((Finset.univ.erase i \ T).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro k hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
      · intro T hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
      · intro S hS
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        have hcard1 : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hiS).symm
        have hsdiff : Finset.univ.erase i \ S.erase i = Finset.univ \ S := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hki, hk⟩; exact fun hkS => hk ⟨hki, hkS⟩
          · intro hkS; exact ⟨fun hki => hkS (by rw [hki]; exact hiS), fun h => hkS h.2⟩
        have hcard2 : (Finset.univ.erase i \ S.erase i).card = Fintype.card ι - S.card := by
          rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        dsimp [μB]
        rw [hcard2, hcard1, pow_succ]; ring
    rw [hbij]
    have hpow : ∑ T ∈ (Finset.univ.erase i).powerset,
        t ^ T.card * (1 - t) ^ ((Finset.univ.erase i \ T).card) = 1 := by
      simpa only [Finset.prod_const] using hprod
    rw [hpow, mul_one]
  -- Marginal of μB on a pair {i, j} (i ≠ j): ∑_{i ∈ S, j ∈ S} μB = t²
  have hsum_ij : ∀ (t : ℝ) (i j : ι), i ≠ j →
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S ∧ j ∈ S), μB t S = t ^ 2 := by
    intro t i j hij
    let R := (Finset.univ.erase i).erase j
    have hprod : ∏ _k ∈ R, (t + (1 - t)) = 1 := by simp
    rw [Finset.prod_add] at hprod
    have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S ∧ j ∈ S), μB t S) =
        t ^ 2 * ∑ T ∈ R.powerset, t ^ T.card * (1 - t) ^ (R \ T).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        intro k hk
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, Finset.mem_univ k⟩⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have ⟨hi₁, hj₁⟩ := (Finset.mem_filter.mp hS₁).2
        have ⟨hi₂, hj₂⟩ := (Finset.mem_filter.mp hS₂).2
        have hj₁' : j ∈ S₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩
        have hj₂' : j ∈ S₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩
        have h1 : S₁.erase i = S₂.erase i := by
          rw [← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', heq]
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h1]
      · intro T hT
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        have hiT : i ∉ T := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).2).1 rfl
        have hi_ins : i ∉ insert j T := by simp [hij, hiT]
        refine ⟨insert i (insert j T), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩, ?_⟩
        rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]
      · intro S hS
        have ⟨hiS, hjS⟩ := (Finset.mem_filter.mp hS).2
        have hjS' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
        have hcard1 : S.card = ((S.erase i).erase j).card + 2 := by
          have h1 := Finset.card_erase_add_one hiS
          have h2 := Finset.card_erase_add_one hjS'
          omega
        have hsdiff : R \ ((S.erase i).erase j) = Finset.univ \ S := by
          ext k; simp only [R, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨⟨hkj, hki⟩, hk⟩; exact fun hkS => hk ⟨hkj, hki, hkS⟩
          · intro hkS
            exact ⟨⟨fun h => hkS (by rw [h]; exact hjS), fun h => hkS (by rw [h]; exact hiS)⟩, fun h => hkS h.2.2⟩
        have hcard2 : (R \ ((S.erase i).erase j)).card = Fintype.card ι - S.card := by
          rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        dsimp [μB]
        rw [hcard2, hcard1, pow_add]; ring
    rw [hbij]
    have hpow : ∑ T ∈ R.powerset, t ^ T.card * (1 - t) ^ (R \ T).card = 1 := by
      simpa only [Finset.prod_const] using hprod
    rw [hpow, mul_one]
  -- Compute exact expectation of each singleton and each pair under μB t
  have hsing_t : ∀ (i : ι) (t : ℝ),
      ∑ S : Finset ι, μB t S * esComp A p {i} f (merge A S y x) =
        esComp A p {i} f x + t * (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x) := by
    intro i t
    have hpt : ∀ S : Finset ι, esComp A p {i} f (merge A S y x) =
        esComp A p {i} f x + if i ∈ S then
          (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x) else 0 := by
      intro S
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have heq : esComp A p {i} f (merge A S y x) = esComp A p {i} f (Function.update x i (y i)) :=
          esComp_dependsOn A p {i} f _ _ fun k hk => by
            rw [Finset.mem_singleton.mp hk]; simp [merge, hi, Function.update_self]
        rw [heq]; ring
      · simp only [hi, ↓reduceIte, add_zero]
        exact esComp_dependsOn A p {i} f _ _ fun k hk => by
          rw [Finset.mem_singleton.mp hk]; simp [merge, hi]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_all t, one_mul]
    congr 1
    have hfilt' : (∑ S : Finset ι, μB t S * if i ∈ S then
        (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S),
          μB t S * (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
    rw [hfilt', ← Finset.sum_mul, hsum_i t i]
  -- Pair quadratic contribution for each e ∈ pairs ι
  let pairQ (e : Finset ι) : ℝ :=
    if he : e.card = 2 then
      let i := (Finset.card_eq_two.mp he).choose
      let j := (Finset.card_eq_two.mp he).choose_spec.choose
      esComp A p e f (Function.update (Function.update x i (y i)) j (y j)) -
      esComp A p e f (Function.update x i (y i)) -
      esComp A p e f (Function.update x j (y j)) +
      esComp A p e f x
    else 0
  have hpair_t : ∀ e ∈ pairs ι, ∀ t : ℝ,
      ∑ S : Finset ι, μB t S * esComp A p e f (merge A S y x) =
        esComp A p e f x +
        t * (∑ k ∈ e, (esComp A p e f (Function.update x k (y k)) - esComp A p e f x)) +
        t ^ 2 * pairQ e := by
    intro e he t
    have hcard : e.card = 2 := (Finset.mem_filter.mp he).2
    set i := (Finset.card_eq_two.mp hcard).choose
    set j := (Finset.card_eq_two.mp hcard).choose_spec.choose
    have hij : i ≠ j := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.1
    have he_eq : e = {i, j} := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.2
    have hpq : pairQ e =
        esComp A p e f (Function.update (Function.update x i (y i)) j (y j)) -
        esComp A p e f (Function.update x i (y i)) -
        esComp A p e f (Function.update x j (y j)) + esComp A p e f x := by
      simp [pairQ, hcard, i, j]
    have hsum_k : ∑ k ∈ e, (esComp A p e f (Function.update x k (y k)) - esComp A p e f x) =
        (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) +
        (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) := by
      rw [he_eq, Finset.sum_pair hij]
    -- Pointwise identity on merge S y x for e = {i, j}
    have hpt : ∀ S : Finset ι, esComp A p e f (merge A S y x) =
        esComp A p e f x +
        (if i ∈ S then (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) else 0) +
        (if j ∈ S then (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) else 0) +
        (if i ∈ S ∧ j ∈ S then pairQ e else 0) := by
      intro S
      rw [hpq]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · have hval : esComp A p e f (merge A S y x) =
            esComp A p e f (Function.update (Function.update x i (y i)) j (y j)) := by
          refine esComp_dependsOn A p e f _ _ fun k hk => ?_
          rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [merge, hi, Function.update_of_ne hij, Function.update_self]
          · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_self]
        rw [hval]; simp [hi, hj]; ring
      · have hval : esComp A p e f (merge A S y x) = esComp A p e f (Function.update x i (y i)) := by
          refine esComp_dependsOn A p e f _ _ fun k hk => ?_
          rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [merge, hi, Function.update_self]
          · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_of_ne hij.symm]
        rw [hval]; simp [hi, hj]
      · have hval : esComp A p e f (merge A S y x) = esComp A p e f (Function.update x j (y j)) := by
          refine esComp_dependsOn A p e f _ _ fun k hk => ?_
          rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [merge, hi, Function.update_of_ne hij]
          · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_self]
        rw [hval]; simp [hi, hj]
      · have hval : esComp A p e f (merge A S y x) = esComp A p e f x := by
          refine esComp_dependsOn A p e f _ _ fun k hk => ?_
          rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
          · simp [merge, hi]
          · rw [Finset.mem_singleton.mp hk']; simp [merge, hj]
        rw [hval]; simp [hi, hj]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have h0 : (∑ S : Finset ι, μB t S * esComp A p e f x) = esComp A p e f x := by
      rw [← Finset.sum_mul, hsum_all t, one_mul]
    have h1 : (∑ S : Finset ι, μB t S * if i ∈ S then
        (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) else 0) =
        t * (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) := by
      have : (∑ S : Finset ι, μB t S * if i ∈ S then
          (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S),
            μB t S * (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
      rw [this, ← Finset.sum_mul, hsum_i t i]
    have h2 : (∑ S : Finset ι, μB t S * if j ∈ S then
        (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) else 0) =
        t * (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) := by
      have : (∑ S : Finset ι, μB t S * if j ∈ S then
          (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι => j ∈ S),
            μB t S * (esComp A p e f (Function.update x j (y j)) - esComp A p e f x) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => by by_cases hj : j ∈ S <;> simp [hj]
      rw [this, ← Finset.sum_mul, hsum_i t j]
    have h3 : (∑ S : Finset ι, μB t S * if i ∈ S ∧ j ∈ S then pairQ e else 0) = t ^ 2 * pairQ e := by
      have : (∑ S : Finset ι, μB t S * if i ∈ S ∧ j ∈ S then pairQ e else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S ∧ j ∈ S), μB t S * pairQ e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by by_cases h : i ∈ S ∧ j ∈ S <;> simp [h]
      rw [this, ← Finset.sum_mul, hsum_ij t i j hij]
    rw [h0, h1, h2, h3, hsum_k]; ring
  -- Linear coefficient identity: ∑_i (f (update x i (y i)) - f x) = ∑_i Δ_i + ∑_{e ∈ pairs} ∑_{k ∈ e} Δ_{e, k}
  have hlin_id : ∑ i : ι, (f (Function.update x i (y i)) - f x) =
      (∑ i : ι, (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x)) +
      ∑ e ∈ pairs ι, ∑ k ∈ e, (esComp A p e f (Function.update x k (y k)) - esComp A p e f x) := by
    have hdiff_i : ∀ i : ι, f (Function.update x i (y i)) - f x =
        (esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x) +
        ∑ e ∈ pairs ι, if i ∈ e then
          (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) else 0 := by
      intro i
      rw [degree2_expansion A p hp1 f hdeg (Function.update x i (y i)),
          degree2_expansion A p hp1 f hdeg x]
      have hs : (∑ k : ι, esComp A p {k} f (Function.update x i (y i))) -
          ∑ k : ι, esComp A p {k} f x =
          esComp A p {i} f (Function.update x i (y i)) - esComp A p {i} f x := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · intro k _ hki
          have heq : esComp A p {k} f (Function.update x i (y i)) = esComp A p {k} f x :=
            esComp_dependsOn A p {k} f _ _ fun m hm => by
              rw [Finset.mem_singleton.mp hm]; exact Function.update_of_ne hki _ _
          rw [heq, sub_self]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hp' : (∑ e ∈ pairs ι, esComp A p e f (Function.update x i (y i))) -
          ∑ e ∈ pairs ι, esComp A p e f x =
          ∑ e ∈ pairs ι, if i ∈ e then
            (esComp A p e f (Function.update x i (y i)) - esComp A p e f x) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hi : i ∈ e
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          have heq : esComp A p e f (Function.update x i (y i)) = esComp A p e f x :=
            esComp_dependsOn A p e f _ _ fun m hm =>
              Function.update_of_ne (fun h => hi (by rw [← h]; exact hm)) _ _
          rw [heq, sub_self]
      linarith
    simp_rw [hdiff_i, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp
  -- Assemble the full Bernoulli switching polynomial!
  refine ⟨∑ e ∈ pairs ι, pairQ e, fun t => ?_⟩
  have hexp : ∀ S : Finset ι, μB t S * f (merge A S y x) =
      μB t S * nativeMean A p f +
      (∑ i : ι, μB t S * esComp A p {i} f (merge A S y x)) +
      (∑ e ∈ pairs ι, μB t S * esComp A p e f (merge A S y x)) := by
    intro S
    rw [degree2_expansion A p hp1 f hdeg (merge A S y x), mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
  change ∑ S : Finset ι, μB t S * f (merge A S y x) = _
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hsum_all t, one_mul,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm (s := Finset.univ) (t := pairs ι)]
  simp_rw [hsing_t]
  rw [Finset.sum_congr rfl fun e he => hpair_t e he t]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin_id, degree2_expansion A p hp1 f hdeg x]
  ring

/-- **Simplex Pointwise Section Budget (`∑ i, s_i(x) ≤ 2(1 + √2) B`).**
    Holds for ALL arbitrary heterogeneous finite alphabets and ALL product laws (including zero atoms). -/
theorem section_budget_simplex (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (x : (k : ι) → A k) :
    ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
      (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) ≤
      2 * (1 + Real.sqrt 2) * B := by
  classical
  -- Choose coordinatewise max y i and min z i of a ↦ f (update x i a)
  choose y _ hy using fun i : ι =>
    Finset.exists_max_image (Finset.univ : Finset (A i)) (fun a => f (Function.update x i a))
      Finset.univ_nonempty
  choose z _ hz using fun i : ι =>
    Finset.exists_min_image (Finset.univ : Finset (A i)) (fun a => f (Function.update x i a))
      Finset.univ_nonempty
  obtain ⟨q₁, hP⟩ := bernoulli_switch_poly A p hp1 f hdeg x y
  obtain ⟨q₂, hQ⟩ := bernoulli_switch_poly A p hp1 f hdeg x z
  let P (t : ℝ) : ℝ := ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) *
    f (merge A S y x)
  let Qp (t : ℝ) : ℝ := ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) *
    f (merge A S z x)
  have hbound_PQ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |P t - Qp t| ≤ 2 * B := by
    intro t ht0 ht1
    have hsum1 : ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) = 1 := by
      have hprod : ∏ _i : ι, (t + (1 - t)) =
          ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => by
          rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ]
      have h1 : ∏ _i : ι, (t + (1 - t)) = 1 := by simp
      rw [← hprod, h1]
    have hdiff : P t - Qp t = ∑ S : Finset ι,
        t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) *
          (f (merge A S y x) - f (merge A S z x)) := by
      dsimp [P, Qp]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hdiff]
    calc
      |∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) *
          (f (merge A S y x) - f (merge A S z x))|
          ≤ ∑ S : Finset ι, |t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) *
              (f (merge A S y x) - f (merge A S z x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Finset ι, t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) * (2 * B) := by
            refine Finset.sum_le_sum fun S _ => ?_
            have hwnn : 0 ≤ t ^ S.card * (1 - t) ^ (Fintype.card ι - S.card) :=
              mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)
            rw [abs_mul, abs_of_nonneg hwnn]
            refine mul_le_mul_of_nonneg_left ?_ hwnn
            have h1 := abs_le.mp (hf (merge A S y x))
            have h2 := abs_le.mp (hf (merge A S z x))
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 * B := by rw [← Finset.sum_mul, hsum1, one_mul]
  -- Evaluate at t₀ = √2 - 1 ∈ (0, 1) and t = 1!
  set t₀ : ℝ := Real.sqrt 2 - 1
  have hr2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0_pos : 0 < t₀ := by
    have : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have ht0_lt1 : t₀ < 1 := by
    have : Real.sqrt 2 < (2 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hbd_t0 := abs_le.mp (hbound_PQ t₀ ht0_pos.le ht0_lt1.le)
  have hbd_1 := abs_le.mp (hbound_PQ 1 (by norm_num) le_rfl)
  set D : ℝ := ∑ i : ι, (f (Function.update x i (y i)) - f (Function.update x i (z i)))
  have hD_eq : (∑ i : ι, (f (Function.update x i (y i)) - f x)) -
      (∑ i : ι, (f (Function.update x i (z i)) - f x)) = D := by
    dsimp [D]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  have hPt0 : P t₀ - Qp t₀ = t₀ * D + t₀ ^ 2 * (q₁ - q₂) := by
    have h1 := hP t₀; have h2 := hQ t₀
    dsimp [P, Qp]; rw [h1, h2, ← hD_eq]; ring
  have hP1 : P 1 - Qp 1 = D + (q₁ - q₂) := by
    have h1 := hP 1; have h2 := hQ 1
    dsimp [P, Qp]; rw [h1, h2, ← hD_eq]; ring
  -- Eliminate (q₁ - q₂): t₀(1 - t₀) D = (P t₀ - Qp t₀) - t₀² (P 1 - Qp 1)
  have hD_bound : D ≤ 4 * (1 + Real.sqrt 2) * B := by
    have helim : t₀ * (1 - t₀) * D = (P t₀ - Qp t₀) - t₀ ^ 2 * (P 1 - Qp 1) := by
      rw [hPt0, hP1]; ring
    have hle_rhs : (P t₀ - Qp t₀) - t₀ ^ 2 * (P 1 - Qp 1) ≤ (1 + t₀ ^ 2) * (2 * B) := by
      have h1 : P t₀ - Qp t₀ ≤ 2 * B := hbd_t0.2
      have h2 : -(2 * B) ≤ P 1 - Qp 1 := hbd_1.1
      nlinarith [sq_nonneg t₀]
    have hcoeff : 1 + t₀ ^ 2 = 2 * (1 + Real.sqrt 2) * (t₀ * (1 - t₀)) := by
      dsimp [t₀]; nlinarith [hr2_sq]
    have hdenom_pos : 0 < t₀ * (1 - t₀) := mul_pos ht0_pos (by linarith)
    nlinarith
  -- Apply Popoviciu coordinatewise!
  have hcoord : ∀ i : ι, Real.sqrt (∑ a : A i, p i a *
      (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) ≤
      (f (Function.update x i (y i)) - f (Function.update x i (z i))) / 2 := by
    intro i
    have hΔnn : 0 ≤ f (Function.update x i (y i)) - f (Function.update x i (z i)) :=
      sub_nonneg.mpr (hy i (z i) (Finset.mem_univ _))
    have hpop := popoviciu_variance (p i) (hp i) (hp1 i) (fun a => f (Function.update x i a))
      (f (Function.update x i (y i)) - f (Function.update x i (z i))) (fun a b => by
        have h1 := hy i a (Finset.mem_univ _)
        have h2 := hz i b (Finset.mem_univ _)
        linarith)
    exact (Real.sqrt_le_iff).mpr ⟨div_nonneg hΔnn (by norm_num), hpop⟩
  calc
    ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
        (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2)
        ≤ ∑ i : ι, (f (Function.update x i (y i)) - f (Function.update x i (z i))) / 2 :=
          Finset.sum_le_sum fun i _ => hcoord i
    _ = D / 2 := by rw [← Finset.sum_div]
    _ ≤ 2 * (1 + Real.sqrt 2) * B := by linarith

/-- **Square-Domain 2-Parameter Switching Polynomial (for Disjoint Coordinate Sets `S₊, S₋`).**
    When every coordinate has `card (A i) ≤ 2`, the flip sets `S₊` (upward) and `S₋` (downward)
    are disjoint, expanding the switching domain from the simplex to the full square `[0, 1]²`.
    The exact 4-point rational identity `a₁ - a₂ = 3(G(1/2,0) - G(0,1/2)) + (G(1/2,1) - G(1,1/2))`
    gives `∑ i, s_i(x) ≤ 4 * B` (beating `2(1+√2) B ≈ 4.828 B`!). -/
theorem section_budget_binary_square (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (hbin : ∀ i : ι, Fintype.card (A i) ≤ 2)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (_hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (x : (k : ι) → A k) :
    ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
      (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) ≤
      4 * B := by
  classical
  -- For each i, pick the other element `y i` (or `x i` if card = 1)
  let other (i : ι) : A i :=
    if h : ∃ a : A i, a ≠ x i then h.choose else x i
  have hother_cover : ∀ i (a : A i), a = x i ∨ a = other i := by
    intro i a
    by_cases hax : a = x i
    · exact Or.inl hax
    · right
      have hex : ∃ b : A i, b ≠ x i := ⟨a, hax⟩
      simp only [other, hex, ↓reduceDIte]
      by_contra hne
      have hcard3 : 3 ≤ Fintype.card (A i) := by
        have hsub : ({x i, hex.choose, a} : Finset (A i)) ⊆ Finset.univ := Finset.subset_univ _
        have h1 : x i ∉ ({hex.choose, a} : Finset (A i)) := by
          simp [hex.choose_spec.symm, Ne.symm hax]
        have h2 : hex.choose ∉ ({a} : Finset (A i)) := by simp [Ne.symm hne]
        have hc : ({x i, hex.choose, a} : Finset (A i)).card = 3 := by
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
        rw [← hc]; exact Finset.card_le_card hsub
      have := hbin i
      omega
  -- Partition ι into S₊ (where f(update x i (other i)) ≥ f x) and its complement
  let Sp : Finset ι := Finset.univ.filter fun i => f x ≤ f (Function.update x i (other i))
  -- Two-parameter switching expectation G(s, t) for (s, t) ∈ [0, 1]²
  let w2 (s t : ℝ) (U : Finset ι) : ℝ :=
    ∏ i : ι, if i ∈ Sp then (if i ∈ U then s else 1 - s)
             else (if i ∈ U then t else 1 - t)
  let G (s t : ℝ) : ℝ := ∑ U : Finset ι, w2 s t U * f (merge A U other x)
  have hsum_w2 : ∀ s t : ℝ, ∑ U : Finset ι, w2 s t U = 1 := by
    intro s t
    have hprod : ∏ i : ι, ((if i ∈ Sp then s else t) + (if i ∈ Sp then 1 - s else 1 - t)) =
        ∑ U : Finset ι, w2 s t U := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp [w2]
      symm
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ U)]
      rw [Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by by_cases hiS : i ∈ Sp <;> simp [hi, hiS]
      · refine Finset.prod_congr rfl fun i hi => by
          have hiU : i ∉ U := (Finset.mem_sdiff.mp hi).2
          by_cases hiS : i ∈ Sp <;> simp [hiU, hiS]
    have h1 : ∏ i : ι, ((if i ∈ Sp then s else t) + (if i ∈ Sp then 1 - s else 1 - t)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hiS : i ∈ Sp <;> simp [hiS]
    rw [← hprod, h1]
  -- Marginal of w2 on single coordinate i: s if i ∈ Sp, t if i ∉ Sp
  have hmarg1 : ∀ (s t : ℝ) (i : ι),
      ∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U), w2 s t U =
        if i ∈ Sp then s else t := by
    intro s t i
    let R := Finset.univ.erase i
    have hprod : ∏ k ∈ R, ((if k ∈ Sp then s else t) + (if k ∈ Sp then 1 - s else 1 - t)) = 1 := by
      refine Finset.prod_eq_one fun k _ => by by_cases hk : k ∈ Sp <;> simp [hk]
    rw [Finset.prod_add] at hprod
    have hbij : (∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U), w2 s t U) =
        (if i ∈ Sp then s else t) *
        ∑ T ∈ R.powerset, (∏ k ∈ T, if k ∈ Sp then s else t) *
          (∏ k ∈ R \ T, if k ∈ Sp then 1 - s else 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun U _ => U.erase i) ?_ ?_ ?_ ?_
      · intro U _; rw [Finset.mem_powerset]
        intro k hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hU₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hU₂).2, heq]
      · intro T hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
      · intro U hU
        have hiU : i ∈ U := (Finset.mem_filter.mp hU).2
        dsimp [w2]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hi_fac : (if i ∈ Sp then if i ∈ U then s else 1 - s else if i ∈ U then t else 1 - t) =
            if i ∈ Sp then s else t := by by_cases hiS : i ∈ Sp <;> simp [hiS, hiU]
        rw [hi_fac]
        congr 1
        have hdisj_T : Disjoint (U.erase i) (R \ U.erase i) := Finset.disjoint_sdiff
        have hun_T : U.erase i ∪ (R \ U.erase i) = R :=
          Finset.union_sdiff_of_subset (fun k hk =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩)
        change (∏ k ∈ R, if k ∈ Sp then if k ∈ U then s else 1 - s else if k ∈ U then t else 1 - t) = _
        conv_lhs => rw [← hun_T]
        rw [Finset.prod_union hdisj_T]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkU : k ∈ U := (Finset.mem_erase.mp hk).2
          by_cases hkS : k ∈ Sp <;> simp [hkS, hkU]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
          have hkU : k ∉ U := fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨hki, h⟩)
          by_cases hkS : k ∈ Sp <;> simp [hkS, hkU]
    rw [hbij, hprod, mul_one]
  -- Marginal of w2 on pair {i, j} (i ≠ j): product of single marginals!
  have hmarg2 : ∀ (s t : ℝ) (i j : ι), i ≠ j →
      ∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U ∧ j ∈ U), w2 s t U =
        (if i ∈ Sp then s else t) * (if j ∈ Sp then s else t) := by
    intro s t i j hij
    let R := (Finset.univ.erase i).erase j
    have hprod : ∏ k ∈ R, ((if k ∈ Sp then s else t) + (if k ∈ Sp then 1 - s else 1 - t)) = 1 := by
      refine Finset.prod_eq_one fun k _ => by by_cases hk : k ∈ Sp <;> simp [hk]
    rw [Finset.prod_add] at hprod
    have hbij : (∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U ∧ j ∈ U), w2 s t U) =
        ((if i ∈ Sp then s else t) * (if j ∈ Sp then s else t)) *
        ∑ T ∈ R.powerset, (∏ k ∈ T, if k ∈ Sp then s else t) *
          (∏ k ∈ R \ T, if k ∈ Sp then 1 - s else 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun U _ => (U.erase i).erase j) ?_ ?_ ?_ ?_
      · intro U _; rw [Finset.mem_powerset]
        intro k hk
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, Finset.mem_univ k⟩⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have ⟨hi₁, hj₁⟩ := (Finset.mem_filter.mp hU₁).2
        have ⟨hi₂, hj₂⟩ := (Finset.mem_filter.mp hU₂).2
        have hj₁' : j ∈ U₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩
        have hj₂' : j ∈ U₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩
        have h1 : U₁.erase i = U₂.erase i := by
          rw [← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', heq]
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h1]
      · intro T hT
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        have hiT : i ∉ T := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).2).1 rfl
        have hi_ins : i ∉ insert j T := by simp [hij, hiT]
        refine ⟨insert i (insert j T), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩, ?_⟩
        rw [Finset.erase_insert hi_ins, Finset.erase_insert hjT]
      · intro U hU
        have ⟨hiU, hjU⟩ := (Finset.mem_filter.mp hU).2
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        dsimp [w2]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hj_mem, ← mul_assoc]
        have hi_fac : (if i ∈ Sp then if i ∈ U then s else 1 - s else if i ∈ U then t else 1 - t) =
            if i ∈ Sp then s else t := by by_cases hiS : i ∈ Sp <;> simp [hiS, hiU]
        have hj_fac : (if j ∈ Sp then if j ∈ U then s else 1 - s else if j ∈ U then t else 1 - t) =
            if j ∈ Sp then s else t := by by_cases hjS : j ∈ Sp <;> simp [hjS, hjU]
        rw [hi_fac, hj_fac]
        congr 1
        have hsub : (U.erase i).erase j ⊆ R := fun k hk =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, Finset.mem_univ k⟩⟩
        change (∏ k ∈ R, if k ∈ Sp then if k ∈ U then s else 1 - s else if k ∈ U then t else 1 - t) = _
        conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
        rw [Finset.prod_union Finset.disjoint_sdiff]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkU : k ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
          by_cases hkS : k ∈ Sp <;> simp [hkS, hkU]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2).1
          have hkU : k ∉ U := fun h => (Finset.mem_sdiff.mp hk).2
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, h⟩⟩)
          by_cases hkS : k ∈ Sp <;> simp [hkS, hkU]
    rw [hbij, hprod, mul_one]
  -- Evaluate the exact 4-point rational linear combination:
  -- 3*(G(1/2, 0) - G(0, 1/2)) + (G(1/2, 1) - G(1, 1/2)) = a₁ - a₂!
  -- Check on each monomial (1, s, t, s², st, t²):
  have h4pt_sing : ∀ i : ι,
      3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) - (if i ∈ Sp then 0 else (1 / 2 : ℝ))) +
      ((if i ∈ Sp then (1 / 2 : ℝ) else 1) - (if i ∈ Sp then 1 else (1 / 2 : ℝ))) =
      if i ∈ Sp then 1 else -1 := by
    intro i; by_cases hi : i ∈ Sp <;> simp [hi] <;> norm_num
  have h4pt_pair : ∀ i j : ι,
      3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) * (if j ∈ Sp then (1 / 2 : ℝ) else 0) -
           (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (if j ∈ Sp then 0 else (1 / 2 : ℝ))) +
      ((if i ∈ Sp then (1 / 2 : ℝ) else 1) * (if j ∈ Sp then (1 / 2 : ℝ) else 1) -
       (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (if j ∈ Sp then 1 else (1 / 2 : ℝ))) = 0 := by
    intro i j; by_cases hi : i ∈ Sp <;> by_cases hj : j ∈ Sp <;> simp [hi, hj] <;> norm_num
  -- Expand G(s, t) by degree-2 Efron-Stein decomposition
  have hG_exp : ∀ s t : ℝ, G s t =
      f x +
      (∑ i : ι, (if i ∈ Sp then s else t) * (f (Function.update x i (other i)) - f x)) +
      ∑ e ∈ pairs ι,
        if he : e.card = 2 then
          let i := (Finset.card_eq_two.mp he).choose
          let j := (Finset.card_eq_two.mp he).choose_spec.choose
          (if i ∈ Sp then s else t) * (if j ∈ Sp then s else t) *
          (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
           esComp A p e f (Function.update x i (other i)) -
           esComp A p e f (Function.update x j (other j)) + esComp A p e f x)
        else 0 := by
    intro s t
    let α (i : ι) : ℝ := if i ∈ Sp then s else t
    -- Exact expansion of each singleton under w2 s t
    have hs_i : ∀ i : ι, ∑ U : Finset ι, w2 s t U * esComp A p {i} f (merge A U other x) =
        esComp A p {i} f x + α i * (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x) := by
      intro i
      have hpt : ∀ U : Finset ι, esComp A p {i} f (merge A U other x) =
          esComp A p {i} f x + if i ∈ U then
            (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x) else 0 := by
        intro U; by_cases hi : i ∈ U
        · simp only [hi, ↓reduceIte]
          have heq : esComp A p {i} f (merge A U other x) =
              esComp A p {i} f (Function.update x i (other i)) :=
            esComp_dependsOn A p {i} f _ _ fun k hk => by
              rw [Finset.mem_singleton.mp hk]; simp [merge, hi, Function.update_self]
          rw [heq]; ring
        · simp only [hi, ↓reduceIte, add_zero]
          exact esComp_dependsOn A p {i} f _ _ fun k hk => by
            rw [Finset.mem_singleton.mp hk]; simp [merge, hi]
      simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w2 s t, one_mul]
      congr 1
      have hfilt : (∑ U : Finset ι, w2 s t U * if i ∈ U then
          (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x) else 0) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U),
            w2 s t U * (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => by by_cases hi : i ∈ U <;> simp [hi]
      rw [hfilt, ← Finset.sum_mul, hmarg1 s t i]
    -- Exact expansion of each pair e ∈ pairs ι under w2 s t
    have hp_e : ∀ e ∈ pairs ι, ∑ U : Finset ι, w2 s t U * esComp A p e f (merge A U other x) =
        esComp A p e f x +
        (∑ k ∈ e, α k * (esComp A p e f (Function.update x k (other k)) - esComp A p e f x)) +
        (if he : e.card = 2 then
          let i := (Finset.card_eq_two.mp he).choose
          let j := (Finset.card_eq_two.mp he).choose_spec.choose
          α i * α j *
          (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
           esComp A p e f (Function.update x i (other i)) -
           esComp A p e f (Function.update x j (other j)) + esComp A p e f x)
        else 0) := by
      intro e he
      have hcard : e.card = 2 := (Finset.mem_filter.mp he).2
      simp only [hcard, ↓reduceDIte]
      set i := (Finset.card_eq_two.mp hcard).choose
      set j := (Finset.card_eq_two.mp hcard).choose_spec.choose
      have hij : i ≠ j := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.1
      have he_eq : e = {i, j} := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec.2
      set qij := esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
          esComp A p e f (Function.update x i (other i)) -
          esComp A p e f (Function.update x j (other j)) + esComp A p e f x
      have hpt : ∀ U : Finset ι, esComp A p e f (merge A U other x) =
          esComp A p e f x +
          (if i ∈ U then (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0) +
          (if j ∈ U then (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) else 0) +
          (if i ∈ U ∧ j ∈ U then qij else 0) := by
        intro U; dsimp [qij]; by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
        · have hval : esComp A p e f (merge A U other x) =
              esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) := by
            refine esComp_dependsOn A p e f _ _ fun k hk => ?_
            rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · simp [merge, hi, Function.update_of_ne hij, Function.update_self]
            · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_self]
          rw [hval]; simp [hi, hj]; ring
        · have hval : esComp A p e f (merge A U other x) = esComp A p e f (Function.update x i (other i)) := by
            refine esComp_dependsOn A p e f _ _ fun k hk => ?_
            rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · simp [merge, hi, Function.update_self]
            · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_of_ne hij.symm]
          rw [hval]; simp [hi, hj]
        · have hval : esComp A p e f (merge A U other x) = esComp A p e f (Function.update x j (other j)) := by
            refine esComp_dependsOn A p e f _ _ fun k hk => ?_
            rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · simp [merge, hi, Function.update_of_ne hij]
            · rw [Finset.mem_singleton.mp hk']; simp [merge, hj, Function.update_self]
          rw [hval]; simp [hi, hj]
        · have hval : esComp A p e f (merge A U other x) = esComp A p e f x := by
            refine esComp_dependsOn A p e f _ _ fun k hk => ?_
            rw [he_eq] at hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · simp [merge, hi]
            · rw [Finset.mem_singleton.mp hk']; simp [merge, hj]
          rw [hval]; simp [hi, hj]
      simp_rw [hpt, mul_add, Finset.sum_add_distrib]
      have h0 : (∑ U : Finset ι, w2 s t U * esComp A p e f x) = esComp A p e f x := by
        rw [← Finset.sum_mul, hsum_w2 s t, one_mul]
      have h1 : (∑ U : Finset ι, w2 s t U * if i ∈ U then
          (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0) =
          α i * (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) := by
        have : (∑ U : Finset ι, w2 s t U * if i ∈ U then
            (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0) =
            ∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U),
              w2 s t U * (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => by by_cases hi : i ∈ U <;> simp [hi]
        rw [this, ← Finset.sum_mul, hmarg1 s t i]
      have h2 : (∑ U : Finset ι, w2 s t U * if j ∈ U then
          (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) else 0) =
          α j * (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) := by
        have : (∑ U : Finset ι, w2 s t U * if j ∈ U then
            (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) else 0) =
            ∑ U ∈ Finset.univ.filter (fun U : Finset ι => j ∈ U),
              w2 s t U * (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => by by_cases hj : j ∈ U <;> simp [hj]
        rw [this, ← Finset.sum_mul, hmarg1 s t j]
      have h3 : (∑ U : Finset ι, w2 s t U * if i ∈ U ∧ j ∈ U then qij else 0) = α i * α j * qij := by
        have : (∑ U : Finset ι, w2 s t U * if i ∈ U ∧ j ∈ U then qij else 0) =
            ∑ U ∈ Finset.univ.filter (fun U : Finset ι => i ∈ U ∧ j ∈ U), w2 s t U * qij := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => by by_cases h : i ∈ U ∧ j ∈ U <;> simp [h]
        rw [this, ← Finset.sum_mul, hmarg2 s t i j hij]
      have hsum_k : ∑ k ∈ e, α k * (esComp A p e f (Function.update x k (other k)) - esComp A p e f x) =
          α i * (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) +
          α j * (esComp A p e f (Function.update x j (other j)) - esComp A p e f x) := by
        conv_lhs => rw [he_eq]
        rw [Finset.sum_pair hij, ← he_eq]
      rw [h0, h1, h2, h3, hsum_k]; ring
    -- Combine singletons + pairs
    have hlin_w : ∑ i : ι, α i * (f (Function.update x i (other i)) - f x) =
        (∑ i : ι, α i * (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x)) +
        ∑ e ∈ pairs ι, ∑ k ∈ e, α k * (esComp A p e f (Function.update x k (other k)) - esComp A p e f x) := by
      have hdiff_i : ∀ i : ι, f (Function.update x i (other i)) - f x =
          (esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x) +
          ∑ e ∈ pairs ι, if i ∈ e then
            (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0 := by
        intro i
        rw [degree2_expansion A p hp1 f hdeg (Function.update x i (other i)),
            degree2_expansion A p hp1 f hdeg x]
        have hs : (∑ k : ι, esComp A p {k} f (Function.update x i (other i))) -
            ∑ k : ι, esComp A p {k} f x =
            esComp A p {i} f (Function.update x i (other i)) - esComp A p {i} f x := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · intro k _ hki
            have heq : esComp A p {k} f (Function.update x i (other i)) = esComp A p {k} f x :=
              esComp_dependsOn A p {k} f _ _ fun m hm => by
                rw [Finset.mem_singleton.mp hm]; exact Function.update_of_ne hki _ _
            rw [heq, sub_self]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hp' : (∑ e ∈ pairs ι, esComp A p e f (Function.update x i (other i))) -
            ∑ e ∈ pairs ι, esComp A p e f x =
            ∑ e ∈ pairs ι, if i ∈ e then
              (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hi : i ∈ e
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            have heq : esComp A p e f (Function.update x i (other i)) = esComp A p e f x :=
              esComp_dependsOn A p e f _ _ fun m hm =>
                Function.update_of_ne (fun h => hi (by rw [← h]; exact hm)) _ _
            rw [heq, sub_self]
        linarith
      simp_rw [hdiff_i, mul_add, Finset.sum_add_distrib]
      congr 1
      have hpush : ∀ i : ι, α i * (∑ e ∈ pairs ι, if i ∈ e then
          (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0) =
          ∑ e ∈ pairs ι, if i ∈ e then
            α i * (esComp A p e f (Function.update x i (other i)) - esComp A p e f x) else 0 := by
        intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp
    dsimp [G]
    have hexp : ∀ U : Finset ι, w2 s t U * f (merge A U other x) =
        w2 s t U * nativeMean A p f +
        (∑ i : ι, w2 s t U * esComp A p {i} f (merge A U other x)) +
        (∑ e ∈ pairs ι, w2 s t U * esComp A p e f (merge A U other x)) := by
      intro U
      rw [degree2_expansion A p hp1 f hdeg (merge A U other x), mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hsum_w2 s t, one_mul,
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
        Finset.sum_comm (s := Finset.univ) (t := pairs ι)]
    simp_rw [hs_i]
    rw [Finset.sum_congr rfl fun e he => hp_e e he]
    simp_rw [Finset.sum_add_distrib]
    rw [hlin_w, degree2_expansion A p hp1 f hdeg x]
    ring
  -- Apply the 4-point rational identity!
  have h4pt_eq : 3 * (G (1 / 2) 0 - G 0 (1 / 2)) + (G (1 / 2) 1 - G 1 (1 / 2)) =
      ∑ i : ι, |f (Function.update x i (other i)) - f x| := by
    rw [hG_exp (1 / 2) 0, hG_exp 0 (1 / 2), hG_exp (1 / 2) 1, hG_exp 1 (1 / 2)]
    have hsing_comb :
        3 * ((∑ i : ι, (if i ∈ Sp then (1 / 2 : ℝ) else 0) * (f (Function.update x i (other i)) - f x)) -
             (∑ i : ι, (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (f (Function.update x i (other i)) - f x))) +
        ((∑ i : ι, (if i ∈ Sp then (1 / 2 : ℝ) else 1) * (f (Function.update x i (other i)) - f x)) -
         (∑ i : ι, (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (f (Function.update x i (other i)) - f x))) =
        ∑ i : ι, |f (Function.update x i (other i)) - f x| := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfac := h4pt_sing i
      have hlhs : 3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) * (f (Function.update x i (other i)) - f x) -
            (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (f (Function.update x i (other i)) - f x)) +
          ((if i ∈ Sp then (1 / 2 : ℝ) else 1) * (f (Function.update x i (other i)) - f x) -
           (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (f (Function.update x i (other i)) - f x)) =
          (3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) - (if i ∈ Sp then 0 else (1 / 2 : ℝ))) +
           ((if i ∈ Sp then (1 / 2 : ℝ) else 1) - (if i ∈ Sp then 1 else (1 / 2 : ℝ)))) *
          (f (Function.update x i (other i)) - f x) := by ring
      rw [hlhs, hfac]
      by_cases hi : i ∈ Sp
      · have hle : f x ≤ f (Function.update x i (other i)) := (Finset.mem_filter.mp hi).2
        simp [hi, abs_of_nonneg (sub_nonneg.mpr hle)]
      · have hlt : f (Function.update x i (other i)) < f x := by
          by_contra hge; push Not at hge
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        simp [hi, abs_of_neg (sub_neg.mpr hlt)]
    have hpair_comb :
        3 * ((∑ e ∈ pairs ι, if he : e.card = 2 then
                let i := (Finset.card_eq_two.mp he).choose
                let j := (Finset.card_eq_two.mp he).choose_spec.choose
                (if i ∈ Sp then (1 / 2 : ℝ) else 0) * (if j ∈ Sp then (1 / 2 : ℝ) else 0) *
                (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
                 esComp A p e f (Function.update x i (other i)) -
                 esComp A p e f (Function.update x j (other j)) + esComp A p e f x) else 0) -
             (∑ e ∈ pairs ι, if he : e.card = 2 then
                let i := (Finset.card_eq_two.mp he).choose
                let j := (Finset.card_eq_two.mp he).choose_spec.choose
                (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (if j ∈ Sp then 0 else (1 / 2 : ℝ)) *
                (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
                 esComp A p e f (Function.update x i (other i)) -
                 esComp A p e f (Function.update x j (other j)) + esComp A p e f x) else 0)) +
        ((∑ e ∈ pairs ι, if he : e.card = 2 then
            let i := (Finset.card_eq_two.mp he).choose
            let j := (Finset.card_eq_two.mp he).choose_spec.choose
            (if i ∈ Sp then (1 / 2 : ℝ) else 1) * (if j ∈ Sp then (1 / 2 : ℝ) else 1) *
            (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
             esComp A p e f (Function.update x i (other i)) -
             esComp A p e f (Function.update x j (other j)) + esComp A p e f x) else 0) -
         (∑ e ∈ pairs ι, if he : e.card = 2 then
            let i := (Finset.card_eq_two.mp he).choose
            let j := (Finset.card_eq_two.mp he).choose_spec.choose
            (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (if j ∈ Sp then 1 else (1 / 2 : ℝ)) *
            (esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
             esComp A p e f (Function.update x i (other i)) -
             esComp A p e f (Function.update x j (other j)) + esComp A p e f x) else 0)) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e he => ?_
      have hcard : e.card = 2 := (Finset.mem_filter.mp he).2
      simp only [hcard, ↓reduceDIte]
      set i := (Finset.card_eq_two.mp hcard).choose
      set j := (Finset.card_eq_two.mp hcard).choose_spec.choose
      set qij := esComp A p e f (Function.update (Function.update x i (other i)) j (other j)) -
          esComp A p e f (Function.update x i (other i)) -
          esComp A p e f (Function.update x j (other j)) + esComp A p e f x
      have hfac := h4pt_pair i j
      calc
        3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) * (if j ∈ Sp then (1 / 2 : ℝ) else 0) * qij -
             (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (if j ∈ Sp then 0 else (1 / 2 : ℝ)) * qij) +
        ((if i ∈ Sp then (1 / 2 : ℝ) else 1) * (if j ∈ Sp then (1 / 2 : ℝ) else 1) * qij -
         (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (if j ∈ Sp then 1 else (1 / 2 : ℝ)) * qij)
            = (3 * ((if i ∈ Sp then (1 / 2 : ℝ) else 0) * (if j ∈ Sp then (1 / 2 : ℝ) else 0) -
                    (if i ∈ Sp then 0 else (1 / 2 : ℝ)) * (if j ∈ Sp then 0 else (1 / 2 : ℝ))) +
               ((if i ∈ Sp then (1 / 2 : ℝ) else 1) * (if j ∈ Sp then (1 / 2 : ℝ) else 1) -
                (if i ∈ Sp then 1 else (1 / 2 : ℝ)) * (if j ∈ Sp then 1 else (1 / 2 : ℝ)))) * qij := by ring
        _ = 0 * qij := by rw [hfac]
        _ = 0 := zero_mul _
    linarith
  -- Bound |G s t| ≤ B on [0, 1]²
  have hG_bound : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |G s t| ≤ B := by
    intro s t hs0 hs1 ht0 ht1
    dsimp [G]
    calc
      |∑ U : Finset ι, w2 s t U * f (merge A U other x)|
          ≤ ∑ U : Finset ι, |w2 s t U * f (merge A U other x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ U : Finset ι, w2 s t U * B := by
            refine Finset.sum_le_sum fun U _ => ?_
            have hwnn : 0 ≤ w2 s t U := Finset.prod_nonneg fun i _ => by
              by_cases hiS : i ∈ Sp <;> by_cases hiU : i ∈ U <;> simp [hiS, hiU] <;> linarith
            rw [abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_left (hf _) hwnn
      _ = B := by rw [← Finset.sum_mul, hsum_w2 s t, one_mul]
  have h1 := abs_le.mp (hG_bound (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h2 := abs_le.mp (hG_bound 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h3 := abs_le.mp (hG_bound (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h4 := abs_le.mp (hG_bound 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hsum_le_8B : ∑ i : ι, |f (Function.update x i (other i)) - f x| ≤ 8 * B := by linarith
  -- Apply Popoviciu coordinatewise (every a ∈ A i is either x i or other i, so variation ≤ |f(update other) - f x|)!
  have hcoord : ∀ i : ι, Real.sqrt (∑ a : A i, p i a *
      (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) ≤
      |f (Function.update x i (other i)) - f x| / 2 := by
    intro i
    have hpop := popoviciu_variance (p i) (hp i) (hp1 i) (fun a => f (Function.update x i a))
      |f (Function.update x i (other i)) - f x| (fun a b => by
        rcases hother_cover i a with rfl | rfl <;> rcases hother_cover i b with rfl | rfl
        · simp [abs_nonneg]
        · rw [Function.update_eq_self]
          have := neg_le_abs (f (Function.update x i (other i)) - f x); linarith
        · rw [Function.update_eq_self]; exact le_abs_self _
        · simp [abs_nonneg])
    exact (Real.sqrt_le_iff).mpr ⟨div_nonneg (abs_nonneg _) (by norm_num), hpop⟩
  calc
    ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
        (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2)
        ≤ ∑ i : ι, |f (Function.update x i (other i)) - f x| / 2 :=
          Finset.sum_le_sum fun i _ => hcoord i
    _ = (∑ i : ι, |f (Function.update x i (other i)) - f x|) / 2 := (Finset.sum_div _ _ _).symm
    _ ≤ 4 * B := by linarith

/-! # Part VI: Jensen Contraction & Main Sub-87 / Sub-63 Q2 Theorems -/

/-- General assembly theorem: given any integrated section budget `U * B`, the Popoviciu
    Hilbert-norm cover (`∑ c i ≤ 4 * B`) + inductive shifted-Hilbert fourth moment + exact
    2-square SOS (`β = 6/25`) yields `(nativeVariance A p f)^2 ≤ (√3 * U + 24/25)^2 * B^2 * M`. -/
theorem heterogeneous_q2_from_section_budget (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B M U : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hf : ∀ x, |f x| ≤ B)
    (hinf : ∀ i, nativeInfluence A p f i ≤ M)
    (hsec : ∀ x : (k : ι) → A k,
      ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
        (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) ≤ U * B) :
    (nativeVariance A p f) ^ 2 ≤ (Real.sqrt 3 * U + 24 / 25) ^ 2 * B ^ 2 * M := by
  classical
  -- Step 1: Obtain Popoviciu Hilbert-norm owner cover with ∑ c i ≤ 4 * B
  obtain ⟨c, owned, hc, hnotself, hpart, hcov, hcsum⟩ :=
    exists_hilbert_owner_cover_4B A p hp hp1 f hdeg B hf
  -- Define singleton vector v₀ i (a) = esComp {i} f (update base i a)
  let v0 (i : ι) (a : A i) : ℝ := esComp A p {i} f (Function.update (baseWord A) i a)
  let W (i j : ι) (b : A j) (a : A i) : ℝ := if j = i then 0 else pairFn A p f i j a b
  -- Owned Hilbert vector at vertex i: Z i x a = v0 i a + ∑ j ∈ owned i, pairFn i j a (x j)
  let Z (i : ι) (x : (k : ι) → A k) (a : A i) : ℝ := v0 i a + ∑ j ∈ owned i, W i j (x j) a
  -- Owned energy e i = a_i² + s_i
  let e (i : ι) : ℝ := hNormSq (p i) (v0 i) +
    ∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W i j b)
  let u (i : ι) : ℝ := ∑ x, nativeMass A p x * Real.sqrt (hNormSq (p i) (Z i x))
  -- Helper: L² norm of esComp {i} equals hNormSq (p i) (v0 i)
  have hsing_norm : ∀ i : ι,
      ∑ x, nativeMass A p x * (esComp A p {i} f x) ^ 2 = hNormSq (p i) (v0 i) := by
    intro i
    rw [← sum_nativeMass_update A p hp1 i (fun x => (esComp A p {i} f x) ^ 2)]
    have hinner : ∀ x, ∑ a : A i, p i a * (esComp A p {i} f (Function.update x i a)) ^ 2 =
        hNormSq (p i) (v0 i) := by
      intro x; unfold hNormSq hInner
      refine Finset.sum_congr rfl fun a _ => ?_
      have heq : esComp A p {i} f (Function.update x i a) = v0 i a :=
        esComp_dependsOn A p {i} f _ _ fun k hk => by
          rw [Finset.mem_singleton.mp hk, Function.update_self, Function.update_self]
      rw [heq]; ring
    simp_rw [hinner, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
  -- Helper: L² norm of esComp {i, j} (j ≠ i) equals ∑ b, p j b * hNormSq (p i) (pairFn i j · b)
  have hpair_norm : ∀ i j : ι, j ≠ i →
      ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2 =
        ∑ b : A j, p j b * hNormSq (p i) (W i j b) := by
    intro i j hji
    rw [← sum_nativeMass_update A p hp1 j (fun x => (esComp A p {i, j} f x) ^ 2)]
    rw [← sum_nativeMass_update A p hp1 i
      (fun x => ∑ b : A j, p j b * (esComp A p {i, j} f (Function.update x j b)) ^ 2)]
    have hinner : ∀ x,
        (∑ a : A i, p i a * ∑ b : A j, p j b *
          (esComp A p {i, j} f (Function.update (Function.update x i a) j b)) ^ 2) =
        ∑ b : A j, p j b * hNormSq (p i) (W i j b) := by
      intro x
      have hpush : ∀ a : A i, p i a * ∑ b : A j, p j b *
          (esComp A p {i, j} f (Function.update (Function.update x i a) j b)) ^ 2 =
          ∑ b : A j, p j b * (p i a * (W i j b a * W i j b a)) := by
        intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [esComp_pair_eq_pairFn A p f hji.symm, Function.update_of_ne hji.symm,
          Function.update_self, Function.update_self]
        dsimp [W]; simp only [hji, ↓reduceIte]; ring
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]; rfl
    simp_rw [hinner, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
  -- Step 2: Variance partition: nativeVariance = ∑ i, e i
  have hvar_eq : nativeVariance A p f = ∑ i : ι, e i := by
    rw [nativeVariance_eq_es_sum A p hp1 f hdeg]
    dsimp [e]
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hsing_norm i
    · -- Biject pairs ι with Sigma (fun i => owned i) via the exact ownership partition hpart!
      have hpair_sum :
          (∑ i : ι, ∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W i j b)) =
          ∑ i : ι, ∑ j ∈ owned i, ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => by subst h; exact hnotself _ hj
        exact (hpair_norm i j hji).symm
      rw [hpair_sum]
      -- Rewrite double sum over (i, j ∈ owned i) as sum over Sigma type and biject with pairs ι
      rw [Finset.sum_sigma' Finset.univ owned (fun i j => ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2)]
      symm
      refine Finset.sum_bij (fun q _ => ({q.1, q.2} : Finset ι)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq
        rw [Finset.mem_sigma] at hq
        have hji : j ≠ i := fun h => by subst h; exact hnotself _ hq.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hji.symm⟩
      · intro ⟨i₁, j₁⟩ hq₁ ⟨i₂, j₂⟩ hq₂ heq
        rw [Finset.mem_sigma] at hq₁ hq₂
        have hji₁ : j₁ ≠ i₁ := fun h => by subst h; exact hnotself _ hq₁.2
        have hmem_i₁ : i₁ ∈ ({i₂, j₂} : Finset ι) := by
          rw [← heq]; exact Finset.mem_insert_self i₁ {j₁}
        have hmem_j₁ : j₁ ∈ ({i₂, j₂} : Finset ι) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
        rcases Finset.mem_insert.mp hmem_i₁ with rfl | hi₁j₂
        · rcases Finset.mem_insert.mp hmem_j₁ with hji | hj₁j₂
          · exact absurd hji hji₁
          · rw [Finset.mem_singleton.mp hj₁j₂]
        · have hi1 : i₁ = j₂ := Finset.mem_singleton.mp hi₁j₂
          have hj1 : j₁ = i₂ := by
            rcases Finset.mem_insert.mp hmem_j₁ with h | h
            · exact h
            · exact absurd ((Finset.mem_singleton.mp h).trans hi1.symm) hji₁
          subst hi1; subst hj1
          rcases hpart j₁ i₁ hji₁ with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact absurd hq₁.2 hnot
          · exact absurd hq₂.2 hnot
      · intro ep hep
        have hcard : ep.card = 2 := (Finset.mem_filter.mp hep).2
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
        rcases hpart i j hij with ⟨hj, _⟩ | ⟨hi, _⟩
        · exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        · exact ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hi⟩, Finset.pair_comm j i⟩
      · intro ⟨i, j⟩ _; rfl
  -- Step 3: Energy cap e i ≤ M (and 0 ≤ e i)
  have he_nn : ∀ i : ι, 0 ≤ e i := fun i =>
    add_nonneg (hNormSq_nonneg (p i) (hp i) _)
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hp j b) (hNormSq_nonneg (p i) (hp i) _))
  have he_cap : ∀ i : ι, e i ≤ M := by
    intro i
    have hle_inf : e i ≤ nativeInfluence A p f i := by
      rw [nativeInfluence_eq_es_sum A p hp1 f hdeg i, hsing_norm i]
      dsimp [e]
      refine add_le_add le_rfl ?_
      have hsub : owned i ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => by subst h; exact hnotself _ hj, Finset.mem_univ j⟩
      have heq_sub : ∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W i j b) =
          ∑ j ∈ owned i, ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj =>
          (hpair_norm i j (fun h => by subst h; exact hnotself _ hj)).symm
      rw [heq_sub]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (nativeMass_nonneg A p hp x) (sq_nonneg _)
    exact hle_inf.trans (hinf i)
  -- Step 4: Local site inequality √(e i) ≤ √3 * u i + (6/25) * c i
  have hsite : ∀ i : ι, Real.sqrt (e i) ≤ Real.sqrt 3 * u i + (6 / 25 : ℝ) * c i := by
    intro i
    -- Restrict W i to J = owned i (set W' = W i on owned i, 0 outside) so hbound holds for all j
    let W' (j : ι) (b : A j) (a : A i) : ℝ := if j ∈ owned i then W i j b a else 0
    have hZ_eq : ∀ x, Z i x = fun a => v0 i a + ∑ j ∈ owned i, W' j (x j) a := by
      intro x; ext a; dsimp [Z, W']
      congr 1; refine Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
    have hs_eq : (∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W' j b)) =
        ∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W i j b) := by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b _ => ?_
      have : W' j b = W i j b := by ext a; simp [W', hj]
      rw [this]
    have hmeanW' : ∀ j a, ∑ b : A j, p j b * W' j b a = 0 := by
      intro j a
      by_cases hj : j ∈ owned i
      · have hji : j ≠ i := fun h => by subst h; exact hnotself _ hj
        have hterm : ∀ b : A j, W' j b a = pairFn A p f i j a b := fun b => by
          dsimp [W', W]; simp only [hj, hji, ↓reduceIte]
        simp_rw [hterm]
        exact pairFn_center_right A p hp1 f hji.symm a
      · simp [W', hj]
    have hboundW' : ∀ j b, Real.sqrt (hNormSq (p i) (W' j b)) ≤ c i := by
      intro j b
      by_cases hj : j ∈ owned i
      · have hji : j ≠ i := fun h => by subst h; exact hnotself _ hj
        have hns : hNormSq (p i) (W' j b) = ∑ a : A i, p i a * (pairFn A p f i j a b) ^ 2 := by
          unfold hNormSq hInner
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [W', W]
          simp only [hj, hji, ↓reduceIte]; ring
        rw [hns]
        exact hcov i j hj b
      · have hns : hNormSq (p i) (W' j b) = 0 := by unfold hNormSq hInner; simp [W', hj]
        rw [hns, Real.sqrt_zero]; exact hc i
    obtain ⟨hmom2, hmom4, _⟩ :=
      shifted_hilbert_moments A p hp hp1 (p i) (hp i) (v0 i) W' (c i) (hc i) hmeanW' hboundW' (owned i)
    simp_rw [← hZ_eq, hs_eq] at hmom2 hmom4
    -- Set scalar variables for shifted_holder_sos_6_25
    set a_i := Real.sqrt (hNormSq (p i) (v0 i))
    set s_i := ∑ j ∈ owned i, ∑ b : A j, p j b * hNormSq (p i) (W i j b)
    set t_i := Real.sqrt (e i)
    set q_i := ∑ x, nativeMass A p x * (hNormSq (p i) (Z i x)) ^ 2
    have ht2 : t_i ^ 2 = a_i ^ 2 + s_i := by
      dsimp [t_i, a_i, e]
      rw [Real.sq_sqrt (he_nn i), Real.sq_sqrt (hNormSq_nonneg (p i) (hp i) (v0 i))]
    have hholder : t_i ^ 6 ≤ (u i) ^ 2 * q_i := by
      have hh := weighted_holder_l1_l2_l4 Finset.univ (nativeMass A p)
        (fun x => Real.sqrt (hNormSq (p i) (Z i x)))
        (fun x _ => nativeMass_nonneg A p hp x) (fun x _ => Real.sqrt_nonneg _)
      have hm2_eq : (∑ x, nativeMass A p x * (Real.sqrt (hNormSq (p i) (Z i x))) ^ 2) = t_i ^ 2 := by
        have h1 : ∀ x, (Real.sqrt (hNormSq (p i) (Z i x))) ^ 2 = hNormSq (p i) (Z i x) :=
          fun x => Real.sq_sqrt (hNormSq_nonneg (p i) (hp i) (Z i x))
        simp_rw [h1]
        rw [hmom2, ← ht2]
      have hq_eq : (∑ x, nativeMass A p x * (Real.sqrt (hNormSq (p i) (Z i x))) ^ 4) = q_i := by
        dsimp [q_i]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h4 : (Real.sqrt (hNormSq (p i) (Z i x))) ^ 4 = (hNormSq (p i) (Z i x)) ^ 2 := by
          calc (Real.sqrt (hNormSq (p i) (Z i x))) ^ 4
              = ((Real.sqrt (hNormSq (p i) (Z i x))) ^ 2) ^ 2 := by ring
            _ = (hNormSq (p i) (Z i x)) ^ 2 := by
                rw [Real.sq_sqrt (hNormSq_nonneg (p i) (hp i) (Z i x))]
        rw [h4]
      rw [hm2_eq, hq_eq] at hh
      have h6 : t_i ^ 6 = (t_i ^ 2) ^ 3 := by ring
      rw [h6]; exact hh
    have hu_nn : 0 ≤ u i :=
      Finset.sum_nonneg fun x _ => mul_nonneg (nativeMass_nonneg A p hp x) (Real.sqrt_nonneg _)
    have hfourth : q_i ≤ 3 * t_i ^ 4 - 2 * a_i ^ 4 + 4 * a_i * c i * s_i + (c i) ^ 2 * s_i := by
      have ht4 : t_i ^ 4 = (a_i ^ 2 + s_i) ^ 2 := by
        calc t_i ^ 4 = (t_i ^ 2) ^ 2 := by ring
          _ = (a_i ^ 2 + s_i) ^ 2 := by rw [ht2]
      rw [ht4]; exact hmom4
    exact shifted_holder_sos_6_25 (Real.sqrt_nonneg _) (hc i) (Real.sqrt_nonneg _) hu_nn
      ht2 hholder hfourth
  -- Step 5: Jensen contraction: u i ≤ E_X[sectionNorm i X]!
  have hjensen : ∀ i : ι,
      u i ≤ ∑ x, nativeMass A p x * Real.sqrt (∑ a : A i, p i a *
        (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) := by
    intro i
    -- Full section vector V i x a = f (update x i a) - ∑ b, p i b * f (update x i b)
    -- = v0 i a + ∑ j ≠ i, pairFn i j a (x j) = Z i x a + R i x a
    -- where R i x a = ∑ j ∈ (univ.erase i) \ owned i, pairFn i j a (x j)!
    let V (x : (k : ι) → A k) (a : A i) : ℝ :=
      f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)
    -- Key identity: conditional expectation of V (merge (owned i) x y) over y ~ nativeMass A p equals Z i x!
    have hcond_V : ∀ x (a : A i),
        ∑ y, nativeMass A p y * V (merge A (owned i) x y) a = Z i x a := by
      intro x a
      have hV_es : ∀ w, V w a = v0 i a + ∑ j ∈ Finset.univ.erase i, pairFn A p f i j a (w j) := by
        intro w
        have hsd := section_diff_eq_es A p hp1 f hdeg i (Function.update w i a)
        have hupd_eq : ∀ b : A i, Function.update (Function.update w i a) i b = Function.update w i b :=
          fun b => by simp [Function.update_idem]
        simp_rw [hupd_eq] at hsd
        change f (Function.update w i a) - ∑ b : A i, p i b * f (Function.update w i b) = _
        rw [hsd]
        congr 1
        · exact esComp_dependsOn A p {i} f _ _ fun k hk => by
            rw [Finset.mem_singleton.mp hk, Function.update_self, Function.update_self]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          rw [esComp_pair_eq_pairFn A p f hji.symm, Function.update_self, Function.update_of_ne hji]
      simp_rw [hV_es, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
      dsimp [Z]
      congr 1
      have hpush : ∀ y, nativeMass A p y * ∑ j ∈ Finset.univ.erase i,
          pairFn A p f i j a (merge A (owned i) x y j) =
          ∑ j ∈ Finset.univ.erase i, nativeMass A p y * pairFn A p f i j a (merge A (owned i) x y j) :=
        fun y => Finset.mul_sum _ _ _
      simp_rw [hpush]
      rw [Finset.sum_comm]
      have hsub : owned i ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => by subst h; exact hnotself _ hj, Finset.mem_univ j⟩
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ j ∈ Finset.univ.erase i \ owned i,
          ∑ y, nativeMass A p y * pairFn A p f i j a (merge A (owned i) x y j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
        have hj_not : j ∉ owned i := (Finset.mem_sdiff.mp hj).2
        have hmg : ∀ y, merge A (owned i) x y j = y j := fun y => by simp [merge, hj_not]
        simp_rw [hmg]
        rw [← sum_nativeMass_update A p hp1 j (fun y => pairFn A p f i j a (y j))]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [Function.update_self]
        rw [pairFn_center_right A p hp1 f hji.symm a, mul_zero]
      rw [hrest, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => by subst h; exact hnotself _ hj
      have hmg : ∀ y, merge A (owned i) x y j = x j := fun y => by simp [merge, hj]
      simp_rw [hmg, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
      dsimp [W]; simp only [hji, ↓reduceIte]
    -- Pointwise Hilbert-norm Jensen: √(hNormSq (p i) (Z i x)) ≤ ∑ y, nativeMass A p y * √(hNormSq (p i) (V (merge (owned i) x y)))
    have hpt_jensen : ∀ x,
        Real.sqrt (hNormSq (p i) (Z i x)) ≤
          ∑ y, nativeMass A p y * Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y))) := by
      intro x
      set r := Real.sqrt (hNormSq (p i) (Z i x))
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      by_cases hr0 : r = 0
      · rw [hr0]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (nativeMass_nonneg A p hp y) (Real.sqrt_nonneg _)
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        -- r² = hInner (p i) (Z i x) (Z i x) = ∑ y, nativeMass y * hInner (p i) (Z i x) (V (merge x y))
        --    ≤ ∑ y, nativeMass y * (r * √(hNormSq (V (merge x y)))) = r * RHS!
        have hr2 : r ^ 2 = ∑ y, nativeMass A p y * hInner (p i) (Z i x) (V (merge A (owned i) x y)) := by
          dsimp [r]; rw [Real.sq_sqrt (hNormSq_nonneg (p i) (hp i) (Z i x))]
          unfold hNormSq hInner
          have h1 : (∑ a : A i, p i a * (Z i x a * Z i x a)) =
              ∑ a : A i, p i a * (Z i x a * ∑ y, nativeMass A p y * V (merge A (owned i) x y) a) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hcond_V x a]
          rw [h1]
          have hpush : ∀ a : A i, p i a * (Z i x a * ∑ y, nativeMass A p y * V (merge A (owned i) x y) a) =
              ∑ y, nativeMass A p y * (p i a * (Z i x a * V (merge A (owned i) x y) a)) := by
            intro a; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          simp_rw [hpush]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        have hle : r ^ 2 ≤ r * ∑ y, nativeMass A p y * Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y))) := by
          rw [hr2, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have hcs := (le_abs_self _).trans (abs_hInner_le (p i) (hp i) (Z i x) (V (merge A (owned i) x y)))
          have hmy := nativeMass_nonneg A p hp y
          have hmul := mul_le_mul_of_nonneg_left hcs hmy
          calc nativeMass A p y * hInner (p i) (Z i x) (V (merge A (owned i) x y))
              ≤ nativeMass A p y * (r * Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y)))) := hmul
            _ = r * (nativeMass A p y * Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y)))) := by ring
        have hle' : r * r ≤ r * ∑ y, nativeMass A p y * Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y))) := by
          linarith
        exact (mul_le_mul_iff_of_pos_left hr_pos).mp hle'
    -- Average over x ~ nativeMass A p using invariance of merge (owned i) x y under independent (x, y)!
    have hmerge_invar : ∀ (U : Finset ι) (g : ((k : ι) → A k) → ℝ),
        ∑ x, nativeMass A p x * ∑ y, nativeMass A p y * g (merge A U x y) =
          ∑ z, nativeMass A p z * g z := by
      intro U g
      have hmass_prod : ∀ x y : (k : ι) → A k,
          nativeMass A p x * nativeMass A p y =
            nativeMass A p (merge A U x y) * nativeMass A p (merge A U y x) := by
        intro x y; unfold nativeMass
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k ∈ U <;> simp [merge, hk, mul_comm]
      have hbij :
          (∑ x, ∑ y, nativeMass A p x * nativeMass A p y * g (merge A U x y)) =
          ∑ z, ∑ w, nativeMass A p z * nativeMass A p w * g z := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          { toFun := fun q : ((k : ι) → A k) × ((k : ι) → A k) => (merge A U q.1 q.2, merge A U q.2 q.1)
            invFun := fun q : ((k : ι) → A k) × ((k : ι) → A k) => (merge A U q.1 q.2, merge A U q.2 q.1)
            left_inv := fun ⟨x, y⟩ => Prod.ext
              (funext fun k => by by_cases hk : k ∈ U <;> simp [merge, hk])
              (funext fun k => by by_cases hk : k ∈ U <;> simp [merge, hk])
            right_inv := fun ⟨z, w⟩ => Prod.ext
              (funext fun k => by by_cases hk : k ∈ U <;> simp [merge, hk])
              (funext fun k => by by_cases hk : k ∈ U <;> simp [merge, hk]) } _ _ fun ⟨x, y⟩ => by
          dsimp only; rw [hmass_prod x y]; rfl
      calc
        ∑ x, nativeMass A p x * ∑ y, nativeMass A p y * g (merge A U x y)
            = ∑ x, ∑ y, nativeMass A p x * nativeMass A p y * g (merge A U x y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ z, ∑ w, nativeMass A p z * nativeMass A p w * g z := hbij
        _ = ∑ z, (∑ w, nativeMass A p w) * (nativeMass A p z * g z) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ z, nativeMass A p z * g z := by
              simp_rw [sum_nativeMass A p hp1, one_mul]
    calc
      u i ≤ ∑ x, nativeMass A p x * ∑ y, nativeMass A p y *
            Real.sqrt (hNormSq (p i) (V (merge A (owned i) x y))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_jensen x) (nativeMass_nonneg A p hp x)
      _ = ∑ z, nativeMass A p z * Real.sqrt (hNormSq (p i) (V z)) :=
          hmerge_invar (owned i) (fun z => Real.sqrt (hNormSq (p i) (V z)))
      _ = ∑ x, nativeMass A p x * Real.sqrt (∑ a : A i, p i a *
            (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 2; unfold hNormSq hInner V
          refine Finset.sum_congr rfl fun a _ => by ring
  -- Step 6: Integrated section budget ∑ i, u i ≤ U * B
  have hu_sum : ∑ i : ι, u i ≤ U * B := by
    calc
      ∑ i : ι, u i
          ≤ ∑ i : ι, ∑ x, nativeMass A p x * Real.sqrt (∑ a : A i, p i a *
              (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) :=
            Finset.sum_le_sum fun i _ => hjensen i
      _ = ∑ x, nativeMass A p x * ∑ i : ι, Real.sqrt (∑ a : A i, p i a *
              (f (Function.update x i a) - ∑ b : A i, p i b * f (Function.update x i b)) ^ 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x, nativeMass A p x * (U * B) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsec x) (nativeMass_nonneg A p hp x)
      _ = U * B := by rw [← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
  -- Step 7: Final summation V = ∑ i, e i ≤ √M * (√3 * U + 24/25) * B ⇒ V² ≤ (√3 * U + 24/25)² * B² * M!
  have hV_le : nativeVariance A p f ≤ (Real.sqrt 3 * U + 24 / 25) * B * Real.sqrt M := by
    have hlocal : ∀ i : ι, e i ≤ Real.sqrt M * (Real.sqrt 3 * u i + (6 / 25 : ℝ) * c i) := by
      intro i
      have hre : Real.sqrt (e i) ≤ Real.sqrt M := Real.sqrt_le_sqrt (he_cap i)
      calc
        e i = Real.sqrt (e i) * Real.sqrt (e i) := (Real.mul_self_sqrt (he_nn i)).symm
        _ ≤ Real.sqrt M * Real.sqrt (e i) := mul_le_mul_of_nonneg_right hre (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt M * (Real.sqrt 3 * u i + (6 / 25 : ℝ) * c i) :=
            mul_le_mul_of_nonneg_left (hsite i) (Real.sqrt_nonneg _)
    calc
      nativeVariance A p f = ∑ i : ι, e i := hvar_eq
      _ ≤ ∑ i : ι, Real.sqrt M * (Real.sqrt 3 * u i + (6 / 25 : ℝ) * c i) :=
            Finset.sum_le_sum fun i _ => hlocal i
      _ = Real.sqrt M * (Real.sqrt 3 * (∑ i : ι, u i) + (6 / 25 : ℝ) * (∑ i : ι, c i)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.sqrt M * (Real.sqrt 3 * (U * B) + (6 / 25 : ℝ) * (4 * B)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hu_sum (Real.sqrt_nonneg 3)
            linarith [hcsum]
      _ = (Real.sqrt 3 * U + 24 / 25) * B * Real.sqrt M := by ring
  have hV_nn : 0 ≤ nativeVariance A p f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (nativeMass_nonneg A p hp x) (sq_nonneg _)
  have hR_nn : 0 ≤ (Real.sqrt 3 * U + 24 / 25) * B * Real.sqrt M := by positivity
  have hsq : (nativeVariance A p f) ^ 2 ≤ ((Real.sqrt 3 * U + 24 / 25) * B * Real.sqrt M) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hV_le) (add_nonneg hR_nn hV_nn)]
  calc
    (nativeVariance A p f) ^ 2 ≤ ((Real.sqrt 3 * U + 24 / 25) * B * Real.sqrt M) ^ 2 := hsq
    _ = (Real.sqrt 3 * U + 24 / 25) ^ 2 * B ^ 2 * (Real.sqrt M) ^ 2 := by ring
    _ = (Real.sqrt 3 * U + 24 / 25) ^ 2 * B ^ 2 * M := by rw [Real.sq_sqrt hM]

/-- **Unrestricted Heterogeneous Finite-Product `Q2 < 87` (`C < 87 < 100`):**
    For EVERY finite index set `ι`, EVERY heterogeneous family of finite nonempty alphabets `A i`,
    EVERY heterogeneous product law `p` (zero-mass atoms allowed), and EVERY degree-≤2 function `f`
    with `|f x| ≤ B` and `∀ i, nativeInfluence A p f i ≤ M`:
      `(nativeVariance A p f)^2 ≤ (2 * √3 * (1 + √2) + 24 / 25)^2 * B^2 * M < 87 * B^2 * M`. -/
theorem heterogeneous_q2_sub87_unconditional (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M → (∀ i, nativeInfluence A p f i ≤ M) →
      (nativeVariance A p f) ^ 2 ≤ (2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25) ^ 2 * B ^ 2 * M := by
  intro M hM hinf
  have h := heterogeneous_q2_from_section_budget A p hp hp1 f hdeg B M (2 * (1 + Real.sqrt 2))
    hB hM (by positivity) hf hinf (section_budget_simplex A p hp hp1 f hdeg B hB hf)
  have hK : Real.sqrt 3 * (2 * (1 + Real.sqrt 2)) + 24 / 25 =
      2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25 := by ring
  rwa [hK] at h

/-- Strict numerical certification: `(2 * √3 * (1 + √2) + 24 / 25)^2 < 87 < 100 < 105.416`! -/
theorem constant_sub87_strict :
    (2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25) ^ 2 < 87 := by
  have hr2 : Real.sqrt 2 < 141422 / 100000 := by
    have h1 : (Real.sqrt 2) ^ 2 < (141422 / 100000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hr3 : Real.sqrt 3 < 173206 / 100000 := by
    have h1 : (Real.sqrt 3) ^ 2 < (173206 / 100000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hK : 2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25 < 9324 / 1000 := by
    have hprod : Real.sqrt 3 * (1 + Real.sqrt 2) < (173206 / 100000 : ℝ) * (1 + 141422 / 100000) := by
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
    linarith
  have hK0 : 0 ≤ 2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25 := by positivity
  nlinarith

/-- Corollary: explicit strict `C ≤ 87` (and `< 100`) bound for unrestricted finite heterogeneous Q2! -/
theorem heterogeneous_q2_le_87_unconditional (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M → (∀ i, nativeInfluence A p f i ≤ M) →
      (nativeVariance A p f) ^ 2 ≤ 87 * B ^ 2 * M := by
  intro M hM hinf
  have h1 := heterogeneous_q2_sub87_unconditional A p hp hp1 f hdeg B hB hf M hM hinf
  have h2 := constant_sub87_strict.le
  have hBM : 0 ≤ B ^ 2 * M := mul_nonneg (sq_nonneg B) hM
  calc
    (nativeVariance A p f) ^ 2
        ≤ (2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25) ^ 2 * (B ^ 2 * M) := by linarith
    _ ≤ 87 * (B ^ 2 * M) := mul_le_mul_of_nonneg_right h2 hBM
    _ = 87 * B ^ 2 * M := by ring

/-- **Heterogeneous Binary Finite-Product `Q2 < 63`:**
    When every coordinate alphabet has cardinality `≤ 2` (arbitrary heterogeneous Bernoulli
    marginals including degenerate `0` and `1`), the square-domain 4-point identity sharpens
    the constant all the way down to `(4 * √3 + 24 / 25)^2 < 63`! -/
theorem binary_heterogeneous_q2_sub63_unconditional (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (hbin : ∀ i : ι, Fintype.card (A i) ≤ 2)
    (f : ((k : ι) → A k) → ℝ) (hdeg : ESDegreeLE A p f 2)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M → (∀ i, nativeInfluence A p f i ≤ M) →
      (nativeVariance A p f) ^ 2 ≤ (4 * Real.sqrt 3 + 24 / 25) ^ 2 * B ^ 2 * M := by
  intro M hM hinf
  have h := heterogeneous_q2_from_section_budget A p hp hp1 f hdeg B M 4
    hB hM (by norm_num) hf hinf (section_budget_binary_square A p hp hp1 hbin f hdeg B hB hf)
  have hK : Real.sqrt 3 * 4 + 24 / 25 = 4 * Real.sqrt 3 + 24 / 25 := by ring
  rwa [hK] at h

theorem constant_sub63_strict : (4 * Real.sqrt 3 + 24 / 25) ^ 2 < 63 := by
  have hr3 : Real.sqrt 3 < 173206 / 100000 := by
    have h1 : (Real.sqrt 3) ^ 2 < (173206 / 100000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hK0 : 0 ≤ 4 * Real.sqrt 3 + 24 / 25 := by positivity
  nlinarith

/-- **Exact Sharp Degree-1 Variance-Influence Bound (`C = 1`):**
    For Efron–Stein degree `≤ 1` on arbitrary heterogeneous finite product spaces,
    `(nativeVariance A p f)^2 ≤ 1 * B^2 * M` (optimal constant `1`, matching exact sharpness). -/
theorem heterogeneous_q1_sharp_one (p : (i : ι) → A i → ℝ)
    (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : A k, p k a = 1)
    (f : ((k : ι) → A k) → ℝ) (hdeg1 : ESDegreeLE A p f 1)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M → (∀ i, nativeInfluence A p f i ≤ M) →
      (nativeVariance A p f) ^ 2 ≤ B ^ 2 * M := by
  classical
  intro M hM hinf
  have hdeg2 : ESDegreeLE A p f 2 := fun S hS x => hdeg1 S (by omega) x
  have hpair_zero : ∀ e ∈ pairs ι, ∀ x, esComp A p e f x = 0 := fun e he x =>
    hdeg1 e (by have := (Finset.mem_filter.mp he).2; omega) x
  -- Degree-1 expansion: f x = mean + ∑ i, g_i(x i)
  let g (i : ι) (a : A i) : ℝ := esComp A p {i} f (Function.update (baseWord A) i a)
  have hf_add : ∀ x, f x = nativeMean A p f + ∑ i : ι, g i (x i) := by
    intro x
    rw [degree2_expansion A p hp1 f hdeg2 x,
        Finset.sum_eq_zero (fun e he => hpair_zero e he x), add_zero]
    congr 1; refine Finset.sum_congr rfl fun i _ =>
      esComp_dependsOn A p {i} f _ _ fun k hk => by
        rw [Finset.mem_singleton.mp hk, Function.update_self]
  choose aMax _ hMax using fun i : ι =>
    Finset.exists_max_image (Finset.univ : Finset (A i)) (g i) Finset.univ_nonempty
  choose aMin _ hMin using fun i : ι =>
    Finset.exists_min_image (Finset.univ : Finset (A i)) (g i) Finset.univ_nonempty
  have hsum_range : ∑ i : ι, (g i (aMax i) - g i (aMin i)) ≤ 2 * B := by
    have heq : ∑ i : ι, (g i (aMax i) - g i (aMin i)) = f aMax - f aMin := by
      rw [hf_add aMax, hf_add aMin, Finset.sum_sub_distrib]; ring
    rw [heq]
    have h1 := abs_le.mp (hf aMax)
    have h2 := abs_le.mp (hf aMin)
    linarith
  have hvar_i : ∀ i : ι, ∑ x, nativeMass A p x * (esComp A p {i} f x) ^ 2 =
      ∑ a : A i, p i a * (g i a) ^ 2 := by
    intro i
    rw [← sum_nativeMass_update A p hp1 i (fun x => (esComp A p {i} f x) ^ 2)]
    have hinner : ∀ x, ∑ a : A i, p i a * (esComp A p {i} f (Function.update x i a)) ^ 2 =
        ∑ a : A i, p i a * (g i a) ^ 2 := by
      intro x; refine Finset.sum_congr rfl fun a _ => ?_
      have heq : esComp A p {i} f (Function.update x i a) = g i a :=
        esComp_dependsOn A p {i} f _ _ fun k hk => by
          rw [Finset.mem_singleton.mp hk, Function.update_self, Function.update_self]
      rw [heq]
    simp_rw [hinner, ← Finset.sum_mul, sum_nativeMass A p hp1, one_mul]
  have hsd_i : ∀ i : ι, Real.sqrt (∑ a : A i, p i a * (g i a) ^ 2) ≤ (g i (aMax i) - g i (aMin i)) / 2 := by
    intro i
    have hmean : ∑ a : A i, p i a * g i a = 0 :=
      esComp_center A p hp1 {i} (Finset.mem_singleton_self i) f (baseWord A)
    have hpop := popoviciu_variance (p i) (hp i) (hp1 i) (g i) (g i (aMax i) - g i (aMin i))
      (fun a b => by linarith [hMax i a (Finset.mem_univ _), hMin i b (Finset.mem_univ _)])
    simp_rw [hmean, sub_zero] at hpop
    exact (Real.sqrt_le_iff).mpr ⟨div_nonneg (sub_nonneg.mpr (hMax i (aMin i) (Finset.mem_univ _))) (by norm_num), hpop⟩
  have hV_le : nativeVariance A p f ≤ B * Real.sqrt M := by
    rw [nativeVariance_eq_es_sum A p hp1 f hdeg2]
    have hpz : ∑ e ∈ pairs ι, ∑ x, nativeMass A p x * (esComp A p e f x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun x _ => by rw [hpair_zero e he x]; ring
    rw [hpz, add_zero]
    calc
      ∑ i : ι, ∑ x, nativeMass A p x * (esComp A p {i} f x) ^ 2
          = ∑ i : ι, ∑ a : A i, p i a * (g i a) ^ 2 := Finset.sum_congr rfl fun i _ => hvar_i i
      _ ≤ ∑ i : ι, Real.sqrt M * ((g i (aMax i) - g i (aMin i)) / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hnn : 0 ≤ ∑ a : A i, p i a * (g i a) ^ 2 :=
              Finset.sum_nonneg fun a _ => mul_nonneg (hp i a) (sq_nonneg _)
            have hleM : ∑ a : A i, p i a * (g i a) ^ 2 ≤ M := by
              have hinf_i := hinf i
              rw [nativeInfluence_eq_es_sum A p hp1 f hdeg2 i, hvar_i i] at hinf_i
              have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i,
                  ∑ x, nativeMass A p x * (esComp A p {i, j} f x) ^ 2 :=
                Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ =>
                  mul_nonneg (nativeMass_nonneg A p hp x) (sq_nonneg _)
              linarith
            have hrt : Real.sqrt (∑ a : A i, p i a * (g i a) ^ 2) ≤ Real.sqrt M :=
              Real.sqrt_le_sqrt hleM
            calc
              ∑ a : A i, p i a * (g i a) ^ 2
                  = Real.sqrt (∑ a : A i, p i a * (g i a) ^ 2) *
                    Real.sqrt (∑ a : A i, p i a * (g i a) ^ 2) := (Real.mul_self_sqrt hnn).symm
              _ ≤ Real.sqrt M * Real.sqrt (∑ a : A i, p i a * (g i a) ^ 2) :=
                  mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
              _ ≤ Real.sqrt M * ((g i (aMax i) - g i (aMin i)) / 2) :=
                  mul_le_mul_of_nonneg_left (hsd_i i) (Real.sqrt_nonneg _)
      _ = Real.sqrt M * ((∑ i : ι, (g i (aMax i) - g i (aMin i))) / 2) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ Real.sqrt M * (2 * B / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_range (by norm_num)) (Real.sqrt_nonneg _)
      _ = B * Real.sqrt M := by ring
  have hV_nn : 0 ≤ nativeVariance A p f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (nativeMass_nonneg A p hp x) (sq_nonneg _)
  have hsq : (nativeVariance A p f) ^ 2 ≤ (B * Real.sqrt M) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hV_le) (add_nonneg (mul_nonneg hB (Real.sqrt_nonneg M)) hV_nn)]
  calc
    (nativeVariance A p f) ^ 2 ≤ (B * Real.sqrt M) ^ 2 := hsq
    _ = B ^ 2 * (Real.sqrt M) ^ 2 := by ring
    _ = B ^ 2 * M := by rw [Real.sq_sqrt hM]

end NonemptyAlphabets

/-- Direct common-alphabet corollary (matching `actual_source_q2_23802_unconditional` signature):
    for any finite nonempty common alphabet `α` and heterogeneous marginals `p : ι → α → ℝ`,
    `(nativeVariance (fun _ => α) p f)^2 ≤ (2 * √3 * (1 + √2) + 24/25)^2 * B^2 * M < 87 * B^2 * M`. -/
theorem common_alphabet_q2_sub87_unconditional {α : Type} [Fintype α] [Nonempty α]
    (p : ι → α → ℝ) (hp : ∀ k a, 0 ≤ p k a) (hp1 : ∀ k, ∑ a : α, p k a = 1)
    (f : (ι → α) → ℝ) (hdeg : ESDegreeLE (fun _ => α) p f 2)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∀ M : ℝ, 0 ≤ M → (∀ i, nativeInfluence (fun _ => α) p f i ≤ M) →
      (nativeVariance (fun _ => α) p f) ^ 2 ≤
        (2 * Real.sqrt 3 * (1 + Real.sqrt 2) + 24 / 25) ^ 2 * B ^ 2 * M :=
  heterogeneous_q2_sub87_unconditional (fun _ => α) p hp hp1 f hdeg B hB hf

end ProductSpace

/-! # Part VII: Exact Sharpness & Negative Controls (Law-4 Non-Vacuity) -/

section Controls

/-- **Control 1 (Degree-1 Exact Sharpness `C = 1`):**
    On 1 uniform bit `f(b) = if b then 1 else -1`, `B = 1`, `Var = 1`, `Inf = 1`,
    achieving exact equality `Var^2 = 1 * B^2 * M`. -/
theorem degree1_sharpness_witness :
    let A : Fin 1 → Type := fun _ => Bool
    let p : (i : Fin 1) → A i → ℝ := fun _ _ => 1 / 2
    let f : ((i : Fin 1) → A i) → ℝ := fun x => if x 0 then 1 else -1
    (∀ x, |f x| ≤ 1) ∧
    nativeVariance A p f = 1 ∧
    nativeInfluence A p f 0 = 1 ∧
    (nativeVariance A p f) ^ 2 = 1 * (1 : ℝ) ^ 2 * nativeInfluence A p f 0 := by
  intro A p f
  have hmean : nativeMean A p f = 0 := by
    unfold nativeMean nativeMass
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool => (1 / 2 : ℝ) * (if b then 1 else -1))]
    · simp
    · intro x; simp [A, p, f]
  have hvar : nativeVariance A p f = 1 := by
    unfold nativeVariance nativeMass
    rw [hmean]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool => (1 / 2 : ℝ) * ((if b then (1 : ℝ) else -1) - 0) ^ 2)]
    · simp
    · intro x; simp [A, p, f]
  have hinf : nativeInfluence A p f 0 = 1 := by
    unfold nativeInfluence nativeMass
    have hcond : ∀ x : (i : Fin 1) → A i, (∑ a : A 0, p 0 a * f (Function.update x 0 a)) = 0 := by
      intro x
      change (∑ a : Bool, (1 / 2 : ℝ) * f (Function.update x 0 a)) = 0
      simp [f]
    simp_rw [hcond, sub_zero]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool => (1 / 2 : ℝ) * (if b then (1 : ℝ) else -1) ^ 2)]
    · simp
    · intro x; simp [A, p, f]
  refine ⟨fun x => by dsimp [f]; split_ifs <;> norm_num, hvar, hinf, ?_⟩
  rw [hvar, hinf]; norm_num

/-- **Control 2 (Degree-2 Lower Bound `C ≥ 9/8 > 1`):**
    The 2-bit OR function `f(x₀, x₁) = if x₀ ∨ x₁ then 1 else -1` on uniform `Bool²` has
    `ESDegreeLE 2`, `|f| ≤ 1`, `Var = 3/4`, `Inf₀ = Inf₁ = 1/2`, hence
    `Var^2 = 9/16 = (9/8) * 1^2 * (1/2)`, strictly separating degree 2 from degree 1 (`9/8 > 1`)! -/
theorem degree2_lower_bound_nine_eighths :
    let A : Fin 2 → Type := fun _ => Bool
    let p : (i : Fin 2) → A i → ℝ := fun _ _ => 1 / 2
    let f : ((i : Fin 2) → A i) → ℝ := fun x => if x 0 || x 1 then 1 else -1
    (∀ x, |f x| ≤ 1) ∧
    ESDegreeLE A p f 2 ∧
    nativeVariance A p f = 3 / 4 ∧
    nativeInfluence A p f 0 = 1 / 2 ∧
    nativeInfluence A p f 1 = 1 / 2 ∧
    (nativeVariance A p f) ^ 2 = (9 / 8 : ℝ) * (1 : ℝ) ^ 2 * (1 / 2) := by
  intro A p f
  let e : ((i : Fin 2) → A i) ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun q => ![q.1, q.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  have he0 : ∀ x, (e x).1 = x 0 := fun _ => rfl
  have he1 : ∀ x, (e x).2 = x 1 := fun _ => rfl
  have hmean : nativeMean A p f = 1 / 2 := by
    unfold nativeMean nativeMass
    rw [Fintype.sum_equiv e _ (fun q : Bool × Bool => (1 / 4 : ℝ) * (if q.1 || q.2 then 1 else -1))]
    · simp [Fintype.sum_prod_type]; norm_num
    · intro x; rw [he0 x, he1 x]; dsimp only [p, f]; rw [Fin.prod_univ_two]; ring
  have hvar : nativeVariance A p f = 3 / 4 := by
    unfold nativeVariance nativeMass
    rw [hmean]
    rw [Fintype.sum_equiv e _ (fun q : Bool × Bool => (1 / 4 : ℝ) * ((if q.1 || q.2 then (1 : ℝ) else -1) - 1 / 2) ^ 2)]
    · simp [Fintype.sum_prod_type]; norm_num
    · intro x; rw [he0 x, he1 x]; dsimp only [p, f]; rw [Fin.prod_univ_two]; ring
  have hinf0 : nativeInfluence A p f 0 = 1 / 2 := by
    unfold nativeInfluence nativeMass
    rw [Fintype.sum_equiv e _ (fun q : Bool × Bool => (1 / 4 : ℝ) *
      ((if q.1 || q.2 then (1 : ℝ) else -1) -
        ((1 / 2 : ℝ) * (if true || q.2 then (1 : ℝ) else -1) +
         (1 / 2 : ℝ) * (if false || q.2 then (1 : ℝ) else -1))) ^ 2)]
    · simp [Fintype.sum_prod_type]; norm_num
    · intro x
      have hupd : (∑ a : A 0, p 0 a * f (Function.update x 0 a)) =
          (1 / 2 : ℝ) * (if true || x 1 then (1 : ℝ) else -1) +
          (1 / 2 : ℝ) * (if false || x 1 then (1 : ℝ) else -1) := by
        change (∑ a : Bool, (1 / 2 : ℝ) * f (Function.update x 0 a)) = _
        simp [f, Function.update_self]
      rw [hupd, he0 x, he1 x]; dsimp only [p, f]; rw [Fin.prod_univ_two]; ring
  have hinf1 : nativeInfluence A p f 1 = 1 / 2 := by
    unfold nativeInfluence nativeMass
    rw [Fintype.sum_equiv e _ (fun q : Bool × Bool => (1 / 4 : ℝ) *
      ((if q.1 || q.2 then (1 : ℝ) else -1) -
        ((1 / 2 : ℝ) * (if q.1 || true then (1 : ℝ) else -1) +
         (1 / 2 : ℝ) * (if q.1 || false then (1 : ℝ) else -1))) ^ 2)]
    · simp [Fintype.sum_prod_type]; norm_num
    · intro x
      have hupd : (∑ a : A 1, p 1 a * f (Function.update x 1 a)) =
          (1 / 2 : ℝ) * (if x 0 || true then (1 : ℝ) else -1) +
          (1 / 2 : ℝ) * (if x 0 || false then (1 : ℝ) else -1) := by
        change (∑ a : Bool, (1 / 2 : ℝ) * f (Function.update x 1 a)) = _
        simp [f, Function.update_self]
      rw [hupd, he0 x, he1 x]; dsimp only [p, f]; rw [Fin.prod_univ_two]; ring
  have hdeg : ESDegreeLE A p f 2 := by
    intro S hS
    have hcard : S.card ≤ 2 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = 2 := by decide
    omega
  refine ⟨fun x => by dsimp [f]; split_ifs <;> norm_num, hdeg, hvar, hinf0, hinf1, ?_⟩
  rw [hvar]; norm_num

/-- **Control 3 (pointwise simplex switching lemma: bound and slope):**
    On the 2D simplex `Δ = {s ≥ 0, t ≥ 0, s + t ≤ 1}`, the degree-2 polynomial
    `G(s, t) = 2(1+√2)(s - t) - (3 + 2√2)(s² - t²)` satisfies `|G(s, t)| ≤ 1` everywhere on `Δ`.
    This theorem proves only that bound. The companion theorem
    `simplex_section_budget_slope` states `G(ε, 0) - G(0, ε) = 4(1+√2) ε - 2(3+2√2) ε²`, i.e. the
    directional slope `∂_s G(0,0) - ∂_t G(0,0) = 4(1+√2)`. Together they show that the constant
    `2(1+√2)` in this pointwise switching lemma cannot be improved by this lemma alone; they do
    not show that the final constant `C` of the variance-influence inequality is sharp. -/
theorem simplex_section_budget_sharpness (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    |2 * (1 + Real.sqrt 2) * (s - t) - (3 + 2 * Real.sqrt 2) * (s ^ 2 - t ^ 2)| ≤ 1 := by
  have hr2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set v := s + t
  set u := s - t
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := hst
  have huv : |u| ≤ v := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfac : 2 * (1 + Real.sqrt 2) * (s - t) - (3 + 2 * Real.sqrt 2) * (s ^ 2 - t ^ 2) =
      u * (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v) := by
    dsimp [u, v]; ring
  rw [hfac, abs_mul]
  -- Bound |u| * |A - D v| ≤ v * |A - D v| ≤ 1 on v ∈ [0, 1]!
  have h1 : |u| * |2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v| ≤
      v * |2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v| :=
    mul_le_mul_of_nonneg_right huv (abs_nonneg _)
  have h2 : v * |2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v| ≤ 1 := by
    -- Check both signs of (2*(1+√2) - (3+2√2)*v):
    -- Upper: v*(2*(1+√2) - (3+2√2)*v) = 1 - (3+2√2)*(v - (√2-1))^2 ≤ 1!
    -- Lower: -v*(2*(1+√2) - (3+2√2)*v) = (3+2√2)*v^2 - 2*(1+√2)*v ≤ 1 on [0, 1]
    --        since at v = 1 it is (3+2√2) - (2+2√2) = 1 and at v = 0 it is 0 (convex quadratic)!
    have hupper : v * (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v) ≤ 1 := by
      have hid : 1 - v * (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v) =
          (3 + 2 * Real.sqrt 2) * (v - (Real.sqrt 2 - 1)) ^ 2 := by
        nlinarith [hr2_sq]
      have hnn : 0 ≤ (3 + 2 * Real.sqrt 2) * (v - (Real.sqrt 2 - 1)) ^ 2 := by positivity
      linarith
    have hlower : -(v * (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v)) ≤ 1 := by
      have hid : 1 + v * (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v) =
          (1 - v) * (1 + (3 + 2 * Real.sqrt 2) * v) + 0 := by nlinarith [hr2_sq]
      have hnn : 0 ≤ (1 - v) * (1 + (3 + 2 * Real.sqrt 2) * v) := by
        exact mul_nonneg (by linarith) (by positivity)
      linarith
    rcases le_or_gt 0 (2 * (1 + Real.sqrt 2) - (3 + 2 * Real.sqrt 2) * v) with hpos | hneg
    · rw [abs_of_nonneg hpos]; exact hupper
    · rw [abs_of_neg hneg]; linarith
  exact h1.trans h2

/-- The slope fact referred to in the docstring of `simplex_section_budget_sharpness`. -/
theorem simplex_section_budget_slope (ε : ℝ) :
    (2 * (1 + Real.sqrt 2) * (ε - 0) - (3 + 2 * Real.sqrt 2) * (ε ^ 2 - 0 ^ 2)) -
      (2 * (1 + Real.sqrt 2) * (0 - ε) - (3 + 2 * Real.sqrt 2) * (0 ^ 2 - ε ^ 2)) =
    4 * (1 + Real.sqrt 2) * ε - 2 * (3 + 2 * Real.sqrt 2) * ε ^ 2 := by
  ring

end Controls

end Q2Sub100

#print axioms Q2Sub100.shifted_holder_sos_6_25
#print axioms Q2Sub100.pairFn_hilbert_norm_le_half_delta
#print axioms Q2Sub100.matching_delta_sum_le_four_B
#print axioms Q2Sub100.exists_hilbert_owner_cover_4B
#print axioms Q2Sub100.shifted_hilbert_moments
#print axioms Q2Sub100.section_budget_simplex
#print axioms Q2Sub100.section_budget_binary_square
#print axioms Q2Sub100.heterogeneous_q2_sub87_unconditional
#print axioms Q2Sub100.heterogeneous_q2_le_87_unconditional
#print axioms Q2Sub100.common_alphabet_q2_sub87_unconditional
#print axioms Q2Sub100.constant_sub87_strict
#print axioms Q2Sub100.binary_heterogeneous_q2_sub63_unconditional
#print axioms Q2Sub100.constant_sub63_strict
#print axioms Q2Sub100.heterogeneous_q1_sharp_one
#print axioms Q2Sub100.degree1_sharpness_witness
#print axioms Q2Sub100.degree2_lower_bound_nine_eighths
#print axioms Q2Sub100.simplex_section_budget_sharpness
#print axioms Q2Sub100.simplex_section_budget_slope
