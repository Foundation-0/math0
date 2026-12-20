/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import HasseWeilFE

/-! # Zeros of the Hasse–Weil L-function over ℚ

The two linear factors of each local denominator have summable deviations from 1.
We multiply their product by the Euler product in `Atlas.euler` to obtain 1.
On the left, the entire reciprocal Gamma function relates the plain L-function
to the removable completion, even at the nonpositive integers.
-/
noncomputable section
namespace Math0.HasseWeilZeros

open Math0.HasseWeilFE
open OAI.NumberTheory.RankCircuits.XL.Classic hiding arch
open scoped Real ComplexConjugate

section Euler

/-- At good primes the two parameters are conjugates of norm √p.
At bad primes we take the trace and zero. -/
private theorem local_parameters (A : Atlas) (q : Nat.Primes) :
    ∃ a b : ℂ, ‖a‖ ≤ √(q : ℝ) ∧ ‖b‖ ≤ √(q : ℝ) ∧
      a + b = A.trace q ∧ a * b = A.det q := by
  by_cases h : A.good q
  · let x := (A.trace q : ℝ) / 2
    have hx : 0 ≤ (q : ℝ) - x ^ 2 := by
      have ht : (A.trace q : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast A.hasse q
      unfold x
      linarith
    let a : ℂ := ⟨x, √((q : ℝ) - x ^ 2)⟩
    have hn : Complex.normSq a = q := by
      rw [Complex.normSq_mk, Real.mul_self_sqrt hx, ← sq]
      ring
    have ha : ‖a‖ = √(q : ℝ) := by rw [Complex.norm_def, hn]
    refine ⟨a, conj a, ha.le, by rw [Complex.norm_conj, ha], ?_, ?_⟩
    · rw [Complex.add_conj, show 2 * a.re = (A.trace q : ℝ) by change 2 * x = _; unfold x; ring,
        Complex.ofReal_intCast]
    · rw [Complex.mul_conj, hn, Atlas.det, ite_eq_left h, Complex.ofReal_natCast, Int.cast_natCast]
  · refine ⟨A.trace q, 0, ?_, by simp, by simp, by simp [Atlas.det, h]⟩
    rw [Complex.norm_intCast]
    have ht : |(A.trace q : ℝ)| ≤ 1 := by exact_mod_cast A.bad q h
    exact ht.trans (Real.one_le_sqrt.mpr (by exact_mod_cast q.2.one_le))

private theorem linear_product {s : ℂ} (hs : 3 / 2 < s.re) (a : Nat.Primes → ℂ)
    (ha : ∀ q, ‖a q‖ ≤ √(q : ℝ)) :
    Multipliable (fun q : Nat.Primes => 1 - a q * (q : ℂ) ^ (-s)) ∧
    ∀ q : Nat.Primes, 1 - a q * (q : ℂ) ^ (-s) ≠ 0 := by
  have hb (q : Nat.Primes) : ‖a q * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (1/2 - s.re) := by
    have hp : 0 < (q : ℝ) := by exact_mod_cast q.2.pos
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos q.2.pos, Complex.neg_re,
      sub_eq_add_neg, Real.rpow_add hp, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (ha q) (by positivity)
  constructor
  · have ht : Summable (fun n : ℕ => (n : ℝ) ^ (1/2 - s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact multipliable_one_sub_of_summable
      ((ht.comp_injective Nat.Primes.coe_nat_injective).of_nonneg_of_le
        (fun _ => norm_nonneg _) hb)
  · intro q h
    have hlt := (hb q).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast q.2.one_lt) (by linarith))
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact lt_irrefl _ hlt

private theorem tune_ne_zero (A : Atlas) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeries A.tune s ≠ 0 := by
  choose a b ha hb ht hd using local_parameters A
  obtain ⟨pa, na⟩ := linear_product hs a ha
  obtain ⟨pb, nb⟩ := linear_product hs b hb
  obtain ⟨D, hD⟩ := pa.mul pb
  have he : HasProd (fun _ : Nat.Primes => (1 : ℂ)) (LSeries A.tune s * D) := by
    refine ((A.euler hs).mul hD).congr_fun fun q => ?_
    have hq (X : ℂ) : (A.poly q).eval₂ (Int.castRingHom ℂ) X =
        (1 - a q * X) * (1 - b q * X) := by
      simp only [Atlas.poly, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Int.coe_castRingHom, ← ht q, ← hd q]
      ring
    rw [hq, inv_mul_cancel₀ (mul_ne_zero (na q) (nb q))]
  exact left_ne_zero_of_mul_eq_one (he.unique hasProd_one)

end Euler

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Use one witness of the functional equation for all the statements below. -/
def level : ℕ := (certified E).choose
def sign : ℂ := (certified E).choose_spec.choose
def L : ℂ → ℂ := (certified E).choose_spec.choose_spec.choose

/-- The selected continuation agrees with the arithmetic series throughout its
half-plane of absolute convergence and has the certified functional equation. -/
theorem continuation :
    1 < level E ∧ (sign E = 1 ∨ sign E = -1) ∧ Realized E (level E) (sign E) (L E) ∧
    (∀ z, AnalyticAt ℂ (L E) z) ∧ (∀ z, AnalyticAt ℂ (Lambda (level E) (L E)) z) ∧
    (∀ s : ℂ, 3 / 2 < s.re → L E s = E.LSeries s) ∧
    ∀ s, Lambda (level E) (L E) (2 - s) = sign E * Lambda (level E) (L E) s := by
  obtain ⟨hN, hw, hr, hL, hΛ, he, _, hfe, _⟩ := (certified E).choose_spec.choose_spec.choose_spec
  exact ⟨hN, hw, hr, hL, hΛ, fun s h => (he s h).2, hfe⟩

private theorem sign_ne_zero : sign E ≠ 0 := by
  rcases (continuation E).2.1 with h | h <;> simp [h]

/-- Nonvanishing for the original series, its continuation and its completion. -/
theorem LSeries_ne_zero_of_three_halves_lt {s : ℂ} (hs : 3 / 2 < s.re) :
    E.LSeries s ≠ 0 ∧ L E s ≠ 0 ∧ Lambda (level E) (L E) s ≠ 0 := by
  obtain ⟨_, _, ⟨A, f, hn, _, score, _, _, hL, hΛ⟩, _, _, he, _⟩ := continuation E
  let : NeZero (level E) := ⟨hn.pos.ne'⟩
  have hpos : 0 < s.re := by linarith
  have hl : L E s ≠ 0 := by
    rw [hL, Cadence.plain_eq score hs]
    exact tune_ne_zero A hs
  refine ⟨by rwa [← he s hs], hl, ?_⟩
  rw [hΛ, Cadence.plain_complete hpos, ← hL]
  exact mul_ne_zero (mul_ne_zero (Cadence.scale_ne s) (Complex.Gamma_ne_zero_of_re_pos hpos)) hl

theorem lambda_reflect_eq_zero_iff (s : ℂ) :
    Lambda (level E) (L E) (2 - s) = 0 ↔ Lambda (level E) (L E) s = 0 := by
  obtain ⟨_, _, _, _, _, _, hfe⟩ := continuation E
  rw [hfe, mul_eq_zero, or_iff_right (sign_ne_zero E)]

theorem lambda_ne_zero_outside_critical_strip {s : ℂ}
    (hs : s.re < 1 / 2 ∨ 3 / 2 < s.re) : Lambda (level E) (L E) s ≠ 0 := by
  rcases hs with h | h
  · have ht : 3 / 2 < (2 - s).re := by rw [Complex.sub_re]; norm_num; linarith
    exact mt (lambda_reflect_eq_zero_iff E s).mpr
      (LSeries_ne_zero_of_three_halves_lt E ht).2.2
  · exact (LSeries_ne_zero_of_three_halves_lt E h).2.2

theorem lambda_zero_mem_critical_strip {s : ℂ} (hs : Lambda (level E) (L E) s = 0) :
    1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2 :=
  ⟨le_of_not_gt fun h => lambda_ne_zero_outside_critical_strip E (.inl h) hs,
   le_of_not_gt fun h => lambda_ne_zero_outside_critical_strip E (.inr h) hs⟩

theorem analyticOrderAt_lambda_ne_top (s : ℂ) :
    analyticOrderAt (Lambda (level E) (L E)) s ≠ ⊤ := by
  obtain ⟨_, _, _, _, ha, _⟩ := continuation E
  have h4 := (LSeries_ne_zero_of_three_halves_lt E (s := 4) (by norm_num)).2.2
  intro ht
  exact h4 (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s ha).mp ht) 4)

/-- Reflection is locally invertible and the root number is a unit. -/
theorem analyticOrderAt_lambda_reflect (s : ℂ) :
    analyticOrderAt (Lambda (level E) (L E)) (2 - s) =
      analyticOrderAt (Lambda (level E) (L E)) s := by
  obtain ⟨_, _, _, _, ha, _, hfe⟩ := continuation E
  let F := Lambda (level E) (L E)
  have hr : AnalyticAt ℂ (fun z : ℂ => 2 - z) s := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun z : ℂ => 2 - z) s ≠ 0 := by simp
  have he : F ∘ (fun z => 2 - z) = (fun _ => sign E) * F := funext hfe
  have hc : AnalyticAt ℂ (fun _ : ℂ => sign E) s := analyticAt_const
  exact (analyticOrderAt_comp_of_deriv_ne_zero (f := F) hr hd).symm.trans (by
    rw [he, analyticOrderAt_mul hc (ha s), hc.analyticOrderAt_eq_zero.mpr (sign_ne_zero E),
      zero_add])

/-- Differentiate the everywhere valid recurrence for reciprocal Gamma.
This avoids taking the derivative of totalized Gamma at a pole. -/
private theorem reciprocal_gamma_deriv (k : ℕ) :
    deriv (fun z => (Complex.Gamma z)⁻¹) (-(k : ℂ)) = (-1 : ℂ) ^ k * k.factorial := by
  let G : ℂ → ℂ := fun z => (Complex.Gamma z)⁻¹
  have hd : Differentiable ℂ G := Complex.differentiable_one_div_Gamma
  have step (z : ℂ) : deriv G z = G (z + 1) + z * deriv G (z + 1) := by
    have he : G = fun x => x * G (x + 1) :=
      funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
    have ht : HasDerivAt (fun x => G (x + 1)) (deriv G (z + 1)) z := by
      simpa only [Function.comp_def, mul_one] using
        (hd (z + 1)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const 1)
    refine (congrArg (fun f => deriv f z) he).trans ?_
    simpa only [one_mul] using ((hasDerivAt_id' z).fun_mul ht).deriv
  change deriv G _ = _
  induction k with
  | zero => simp [step 0, G]
  | succ k ih =>
    rw [step, Nat.cast_succ, show -((k : ℂ) + 1) + 1 = -k by ring, ih,
      show G (-k) = 0 by simp [G, Complex.Gamma_neg_nat_eq_zero],
      pow_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem arch_base_ne : ((√(level E) / (2 * π) : ℝ) : ℂ) ≠ 0 := by
  have hn : 0 < level E := lt_trans Nat.zero_lt_one (continuation E).1
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem arch_ne (s : ℂ) : arch (level E) s ≠ 0 := by
  rw [arch, Complex.cpow_def_of_ne_zero (arch_base_ne E)]
  exact Complex.exp_ne_zero _

/-- This identity holds also at the removed singularities of the completion. -/
private theorem L_factor :
    L E = (Lambda (level E) (L E) * (arch (level E))⁻¹) * (fun z => (Complex.Gamma z)⁻¹) := by
  obtain ⟨_, _, ⟨_, f, _, _, _, _, _, hL, hΛ⟩, _⟩ := continuation E
  rw [hΛ, hL]
  funext z
  have hscale : Cadence.scale (level E) z = arch (level E) z := by
    rw [Cadence.scale, arch, ← inv_div, Complex.ofReal_inv, Complex.inv_cpow,
      Complex.cpow_neg, inv_inv]
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  simp only [Cadence.plain, hscale, Pi.mul_apply, Pi.inv_apply]

theorem trivial_zeros_iff {s : ℂ} (hs : s.re < 1 / 2) :
    L E s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ) := by
  have hn := mul_ne_zero (lambda_ne_zero_outside_critical_strip E (Or.inl hs))
    (inv_ne_zero (arch_ne E s))
  rw [L_factor E, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, mul_eq_zero, or_iff_right hn,
    inv_eq_zero, Complex.Gamma_eq_zero_iff]

/-- Exact value of the first derivative at each trivial zero. -/
theorem trivial_zero_deriv (k : ℕ) :
    deriv (L E) (-(k : ℂ)) = Lambda (level E) (L E) (-k) * (arch (level E) (-k))⁻¹ *
      ((-1 : ℂ) ^ k * k.factorial) := by
  obtain ⟨_, _, _, _, ha, _⟩ := continuation E
  have hd : Differentiable ℂ (arch (level E)) :=
    differentiable_id.const_cpow (Or.inl (arch_base_ne E))
  have hu := (ha (-k)).differentiableAt.mul ((hd (-k)).inv (arch_ne E (-k)))
  conv_lhs => rw [L_factor E]
  rw [deriv_mul hu (Complex.differentiable_one_div_Gamma _),
    reciprocal_gamma_deriv, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add]
  rfl

theorem trivial_zero_simple (k : ℕ) :
    L E (-(k : ℂ)) = 0 ∧ analyticOrderAt (L E) (-k) = 1 ∧ deriv (L E) (-k) ≠ 0 := by
  have hs : (-(k : ℂ)).re < 1 / 2 := by
    rw [Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz := (trivial_zeros_iff E hs).mpr ⟨k, rfl⟩
  have hd : deriv (L E) (-k) ≠ 0 := by
    rw [trivial_zero_deriv]
    exact mul_ne_zero (mul_ne_zero (lambda_ne_zero_outside_critical_strip E (Or.inl hs))
      (inv_ne_zero (arch_ne E _))) (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  obtain ⟨_, _, _, ha, _⟩ := continuation E
  exact ⟨hz, (ha _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd, hd⟩

end Math0.HasseWeilZeros
