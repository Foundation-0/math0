/-
SPDX-License-Identifier: Apache-2.0
Breaking the 1437/128 = 11.2265625 and 42/5 = 8.4 rational abc slope barriers unconditionally
below 153/20 = 7.65 and 8 (exact asymptotic slope 12233/1600 = 7.645625) directly on stock
upstream lsernau/abc-lean (zero modified upstream files).

Four internal mechanisms in the Witt auxiliary polynomial engine:
  1. Exact two-sided Gibbs mean identity E(c) + E[U] = c + E[(U - c)_+] with a universal
     harmonic sandwich H_m / β - p^m ≤ E[U] ≤ H_m / β (capturing the Euler-Mascheroni gain).
  2. Free unit-order scaling (e = +1): HasPoleOrderLE p 0 (fun _ => 1) F holds unconditionally
     with zero linear conditions, removing the leading q_1 term of the positive-exponent series.
  3. Infinity deduplication (e < 0): for any negative exponent e < 0 and constant c,
     c + u^e * w = u^e * (c * u^(-e) + w), so HasPoleOrderLE at c = 0 transfers to translate c P
     with zero extra linear conditions. This collapses four pole series to the exact three
     punctures {0, 1, ∞} of P^1 \ {0, 1, ∞} and cuts the negative-exponent pole cost in half.
  4. Tuned three-puncture Witt counting (b = 6400, D = 6400*l + 16000, i_1 = i_2 = 1500,
     u = 22964, j = 24465, r = 96*D) + matching kernel-verified three-puncture Gibbs sharpness
     wall 2*L + 2*P_+ + P_- < U + H_m / β + m * exp(-β * U) / β.
-/
import New.Vojta.Abc.WittVanishingOnLine
import New.Vojta.AuxiliaryPolynomial.Main

noncomputable section

namespace GibbsBreakthroughAbc

open MvPolynomial WittJet JetCount Real NumberField UniqueFactorizationMonoid
  WittVanishing OrderWithModulus Filter Topology
open ENNReal (ofReal)
open scoped ENNReal

/-! ### Section 1: Exact Gibbs Mean Identity, Harmonic Sandwich, and Upper-Tail Expectation -/

/-- Exact indicator decomposition of a natural number in ℝ≥0∞. -/
theorem natCast_eq_tsum_ite (a : ℕ) :
    (a : ℝ≥0∞) = ∑' k : ℕ, if k + 1 ≤ a then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range a) (fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    simp [show ¬ (k + 1 ≤ a) by omega])]
  have h1 : ∑ k ∈ Finset.range a, (if k + 1 ≤ a then (1 : ℝ≥0∞) else 0) =
      ∑ _k ∈ Finset.range a, (1 : ℝ≥0∞) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simp [show k + 1 ≤ a by omega]
  rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Exact expectation of a geometric random variable of rate t > 0: E[Geom(t)] = 1 / (exp t - 1). -/
theorem tsum_geometricProb_mul_nat {t : ℝ} (ht : 0 < t) :
    ∑' a : ℕ, geometricProb t a * (a : ℝ≥0∞) = ofReal (1 / (exp t - 1)) := by
  have h1 : ∀ a : ℕ, geometricProb t a * (a : ℝ≥0∞) =
      ∑' k : ℕ, if k + 1 ≤ a then geometricProb t a else 0 := by
    intro a
    rw [natCast_eq_tsum_ite a, ← ENNReal.tsum_mul_left]
    congr 1; ext k; split_ifs <;> simp
  simp_rw [h1]
  rw [tsum_comm]
  simp_rw [tsum_ite_geometricProb_eq ht]
  have hlt : exp (-t) < 1 := by simpa [exp_lt_one_iff] using ht
  have hgeom : HasSum (fun k : ℕ ↦ exp (-t) * exp (-t) ^ k) (exp (-t) * (1 - exp (-t))⁻¹) :=
    (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
  have hsum : ∑' k : ℕ, ofReal (exp (-t)) ^ (k + 1) = ofReal (exp (-t) * (1 - exp (-t))⁻¹) := by
    have hrewrite : (fun k : ℕ ↦ ofReal (exp (-t)) ^ (k + 1)) =
        (fun k : ℕ ↦ ofReal (exp (-t) * exp (-t) ^ k)) := by
      ext k
      rw [pow_succ', ← ENNReal.ofReal_pow (exp_nonneg _), ← ENNReal.ofReal_mul (exp_nonneg _)]
    rw [hrewrite]
    exact hgeom.tsum_ofReal_eq fun k ↦ by positivity
  rw [hsum]
  congr 1
  have hne : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp ht.ne'])
  have hne' : 1 - exp (-t) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [exp_neg]
  field_simp [hne, hne']

/-- Universal upper bound 1 / (exp t - 1) ≤ 1 / t for all t > 0. -/
theorem inv_exp_sub_one_le {t : ℝ} (ht : 0 < t) : 1 / (exp t - 1) ≤ 1 / t := by
  have hexp : t ≤ exp t - 1 := by linarith [add_one_le_exp t]
  exact one_div_le_one_div_of_le ht hexp

/-- Universal lower bound 1 / t - 1 / 2 ≤ 1 / (exp t - 1) for all t > 0. -/
theorem inv_sub_half_le_inv_exp_sub_one {t : ℝ} (ht : 0 < t) :
    1 / t - 1 / 2 ≤ 1 / (exp t - 1) := by
  have hexp_pos : 0 < exp t - 1 := by linarith [add_one_lt_exp ht.ne']
  by_cases h2 : 2 ≤ t
  · have hle : 1 / t - 1 / 2 ≤ 0 := by
      have : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
      linarith
    exact hle.trans (by positivity)
  · push Not at h2
    let f : ℝ → ℝ := fun x ↦ (2 + x) * exp (-x) - (2 - x)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 - (1 + x) * exp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 x := (hasDerivAt_id' x).const_add 2
      have h2' : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h3 : HasDerivAt (fun x : ℝ ↦ (2 + x) * exp (-x))
          (1 * exp (-x) + (2 + x) * (-exp (-x))) x := h1.mul h2'
      have h4 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (2 : ℝ)
      convert h3.sub h4 using 1
      ring
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      · exact (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
      · intro x _
        rw [(hf_deriv x).deriv]
        have h1 : (1 + x) * exp (-x) ≤ 1 := by
          rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos x)]
          linarith [add_one_le_exp x]
        linarith
    have hf0 : 0 ≤ f t := by
      have : f 0 ≤ f t := hf_mono (Set.mem_Ici.mpr le_rfl) ht.le ht.le
      simpa [f] using this
    have hmul : (2 - t) * exp t ≤ 2 + t := by
      have h' : 2 - t ≤ (2 + t) * exp (-t) := by dsimp [f] at hf0; linarith
      have h'' := mul_le_mul_of_nonneg_right h' (exp_pos t).le
      rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h''
    rw [div_sub_div _ _ ht.ne' two_ne_zero, div_le_div_iff₀ (by positivity) hexp_pos]
    nlinarith

/-- Mean of the higher-coordinate weight U under the Gibbs law. -/
def meanHigherWeight (p m : ℕ) (β : ℝ) : ℝ≥0∞ :=
  gibbsMean p m β (fun n ↦ (n : ℝ≥0∞))

/-- Exact closed form for the mean higher weight E[U] by induction on m. -/
theorem meanHigherWeight_eq (p m : ℕ) [NeZero p] {β : ℝ} (hβ : 0 < β) :
    meanHigherWeight p m β =
      ofReal (∑ j ∈ Finset.range m, (p : ℝ) ^ (j + 1) /
        (exp ((j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)) - 1)) := by
  induction m with
  | zero =>
    simp [meanHigherWeight, gibbsMean_zero]
  | succ m ih =>
    unfold meanHigherWeight at ih ⊢
    rw [gibbsMean_succ]
    have hp : (0 : ℝ) < p := mod_cast NeZero.pos p
    have hterm : ∀ a : ℕ, gibbsMean p m β (fun n ↦ ((n + p ^ (m + 1) * a : ℕ) : ℝ≥0∞)) =
        meanHigherWeight p m β + ((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞) := by
      intro a
      simp only [Nat.cast_add, Nat.cast_mul, gibbsMean_add, gibbsMean_const hβ, meanHigherWeight]
    simp_rw [hterm, mul_add]
    rw [tsum_add]
    have hrate : 0 < (m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1)) := by positivity
    have hsum1 : ∑' a : ℕ, geometricProb ((m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1))) a *
        meanHigherWeight p m β = meanHigherWeight p m β := by
      rw [ENNReal.tsum_mul_right]
      have htot : ∑' a : ℕ, geometricProb ((m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1))) a = 1 := by
        simpa using tsum_ite_geometricProb_eq hrate 0
      rw [htot, one_mul]
    have hsum2 : ∑' a : ℕ, geometricProb ((m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1))) a *
        (((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞)) =
        ofReal ((p : ℝ) ^ (m + 1) / (exp ((m + 1 : ℝ) * β * (p : ℝ) ^ (m + 1)) - 1)) := by
      have hre : ∀ a : ℕ, geometricProb ((m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1))) a *
          (((p ^ (m + 1) : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞)) =
          ((p ^ (m + 1) : ℕ) : ℝ≥0∞) *
            (geometricProb ((m + 1 : ℝ) * (β * (p : ℝ) ^ (m + 1))) a * (a : ℝ≥0∞)) := by
        intro a; ring
      simp_rw [hre]
      rw [ENNReal.tsum_mul_left, tsum_geometricProb_mul_nat hrate]
      rw [← ENNReal.ofReal_natCast (p ^ (m + 1)), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.cast_pow, mul_one_div, mul_assoc]
    rw [hsum1, hsum2]
    change gibbsMean p m β (fun n ↦ (n : ℝ≥0∞)) + _ = _
    rw [ih, ← ENNReal.ofReal_add]
    · rw [Finset.sum_range_succ]
    · exact Finset.sum_nonneg fun j _ ↦ by
        have hpos : 0 < (j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1) := by positivity
        have hexp : 0 < exp ((j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)) - 1 := by
          linarith [add_one_lt_exp hpos.ne']
        positivity
    · have hpos : 0 < (m + 1 : ℝ) * β * (p : ℝ) ^ (m + 1) := by positivity
      have hexp : 0 < exp ((m + 1 : ℝ) * β * (p : ℝ) ^ (m + 1)) - 1 := by
        linarith [add_one_lt_exp hpos.ne']
      positivity

/-- Real harmonic number H_m = ∑_{j=0}^{m-1} 1/(j+1). -/
def harmonicReal (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, 1 / (j + 1 : ℝ)

/-- Geometric power sum bound: for p ≥ 2, (1/2) ∑_{j=0}^{m-1} p^(j+1) ≤ p^m. -/
theorem half_sum_pow_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (∑ j ∈ Finset.range m, (p : ℝ) ^ (j + 1) / 2) ≤ (p : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hp' : (2 : ℝ) ≤ p := mod_cast hp
    have hpow_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    nlinarith

/-- Universal two-sided harmonic sandwich on E[U]:
H_m / β - p^m ≤ E[U] ≤ H_m / β for all p ≥ 2, m : ℕ, β > 0. -/
theorem meanHigherWeight_sandwich {p : ℕ} [NeZero p] (hp : 2 ≤ p) (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    ofReal (harmonicReal m / β - (p : ℝ) ^ m) ≤ meanHigherWeight p m β ∧
    meanHigherWeight p m β ≤ ofReal (harmonicReal m / β) := by
  rw [meanHigherWeight_eq p m hβ]
  have hp_pos : (0 : ℝ) < p := mod_cast (show 0 < p by omega)
  constructor
  · apply ENNReal.ofReal_le_ofReal
    have hterm : ∀ j ∈ Finset.range m,
        1 / ((j + 1 : ℝ) * β) - (p : ℝ) ^ (j + 1) / 2 ≤
        (p : ℝ) ^ (j + 1) / (exp ((j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)) - 1) := by
      intro j _
      set x := (j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)
      have hx : 0 < x := by positivity
      have h1 := mul_le_mul_of_nonneg_left (inv_sub_half_le_inv_exp_sub_one hx)
        (show (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) by positivity)
      have hl : (p : ℝ) ^ (j + 1) * (1 / x - 1 / 2) =
          1 / ((j + 1 : ℝ) * β) - (p : ℝ) ^ (j + 1) / 2 := by
        dsimp [x]; field_simp
      have hr : (p : ℝ) ^ (j + 1) * (1 / (exp x - 1)) = (p : ℝ) ^ (j + 1) / (exp x - 1) := by
        ring
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum
    have hharm : ∑ j ∈ Finset.range m, 1 / ((j + 1 : ℝ) * β) = harmonicReal m / β := by
      unfold harmonicReal
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_div]
    linarith [half_sum_pow_le hp m]
  · apply ENNReal.ofReal_le_ofReal
    have hterm : ∀ j ∈ Finset.range m,
        (p : ℝ) ^ (j + 1) / (exp ((j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)) - 1) ≤
        1 / ((j + 1 : ℝ) * β) := by
      intro j _
      set x := (j + 1 : ℝ) * β * (p : ℝ) ^ (j + 1)
      have hx : 0 < x := by positivity
      have h1 := mul_le_mul_of_nonneg_left (inv_exp_sub_one_le hx)
        (show (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) by positivity)
      have hr : (p : ℝ) ^ (j + 1) * (1 / x) = 1 / ((j + 1 : ℝ) * β) := by
        dsimp [x]; field_simp
      have hl : (p : ℝ) ^ (j + 1) * (1 / (exp x - 1)) = (p : ℝ) ^ (j + 1) / (exp x - 1) := by
        ring
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hharm : ∑ j ∈ Finset.range m, 1 / ((j + 1 : ℝ) * β) = harmonicReal m / β := by
      unfold harmonicReal
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_div]
    linarith

/-- Trapezoid inequality for log: log(1 + x) ≤ x(2 + x) / (2(1 + x)) for x ≥ 0. -/
theorem log_one_add_le_trapezoid {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x * (2 + x) / (2 * (1 + x)) := by
  let g : ℝ → ℝ := fun t ↦ t * (2 + t) / (2 * (1 + t)) - log (1 + t)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * (2 + t)) (2 + 2 * t) t := by
      have := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_add 2)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 t := by
      have := ((hasDerivAt_id' t).const_add 1).const_mul (2 : ℝ)
      convert this using 1; ring
    have hq := hd1.div hd2 (by positivity : 2 * (1 + t) ≠ 0)
    have hlog : HasDerivAt (fun t : ℝ ↦ log (1 + t)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log h1t.ne'
    convert hq.sub hlog using 1
    field_simp [h1t.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t (interior_subset ht)).deriv]
      positivity
  have h0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_mul, add_zero, zero_div, log_one, sub_self] at h0
  linarith

/-- Sharp elementary harmonic lower bound: H_m - log m - 1/(2m) ≥ H_32 - log 32 - 1/64 for m ≥ 32. -/
theorem harmonicReal_sub_log_ge {m : ℕ} (hm : 32 ≤ m) :
    harmonicReal 32 - log 32 - 1 / 64 ≤ harmonicReal m - log m - 1 / (2 * (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have htrap := log_one_add_le_trapezoid (x := 1 / (k : ℝ)) (by positivity)
    have harg : 1 + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by push_cast; field_simp
    have hrhs : (1 / (k : ℝ)) * (2 + 1 / (k : ℝ)) / (2 * (1 + 1 / (k : ℝ))) =
        1 / ((k : ℝ) + 1) + 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [hrhs, harg, log_div (by positivity) hk_pos.ne'] at htrap
    have hstep : harmonicReal (k + 1) = harmonicReal k + 1 / ((k : ℝ) + 1) := by
      unfold harmonicReal; rw [Finset.sum_range_succ]
    rw [hstep]
    push_cast at htrap ⊢
    linarith

/-- Exact additive identity for meanDeficit and meanHigherWeight in ℝ≥0∞:
E(c) + E[U] = c + E[(U - c)_+]. -/
theorem meanDeficit_add_meanHigherWeight (p m : ℕ) [NeZero p] {β : ℝ} (hβ : 0 < β) (c : ℕ) :
    meanDeficit p m β c + meanHigherWeight p m β =
      (c : ℝ≥0∞) + gibbsMean p m β (fun n ↦ ((n - c : ℕ) : ℝ≥0∞)) := by
  unfold meanDeficit meanHigherWeight
  rw [← gibbsMean_add, ← gibbsMean_const (p := p) hβ (c : ℝ≥0∞), ← gibbsMean_add]
  congr 1; ext n
  rw [← Nat.cast_add, ← Nat.cast_add]
  congr 1; omega

/-- Upper bound on the excess expectation E[(U - L)_+] ≤ m exp(-β L) / β. -/
theorem gibbsMean_sub_le (p : ℕ) [NeZero p] {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (L : ℕ) :
    gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞)) ≤
      ofReal (m * exp (-β * L) / β) := by
  have hdec : ∀ n : ℕ, ((n - L : ℕ) : ℝ≥0∞) =
      ∑' k : ℕ, if ((L + k + 1 : ℕ) : ℤ) ≤ (n : ℤ) then (1 : ℝ≥0∞) else 0 := by
    intro n
    rw [natCast_eq_tsum_ite (n - L)]
    congr 1; ext k
    have hiff : k + 1 ≤ n - L ↔ ((L + k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by omega
    simp only [hiff]
  have hswap : gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞)) =
      ∑' k : ℕ, gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℤ) ≤ (n : ℤ) then 1 else 0) := by
    unfold gibbsMean
    simp_rw [hdec, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
  rw [hswap]
  have hle : ∑' k : ℕ, gibbsMean p m β (fun n ↦ if ((L + k + 1 : ℕ) : ℤ) ≤ (n : ℤ) then 1 else 0) ≤
      ∑' k : ℕ, tailBound m β ((L + k + 1 : ℕ) : ℤ) :=
    tsum_le_tsum fun k ↦ gibbsMean_tail_le_tailBound hβ hm ((L + k + 1 : ℕ) : ℤ)
  refine hle.trans ?_
  have hlt : exp (-β) < 1 := by simpa [exp_lt_one_iff] using hβ
  have hgeom : HasSum (fun k : ℕ ↦ (m * exp (-β * L) * exp (-β)) * exp (-β) ^ k)
      ((m * exp (-β * L) * exp (-β)) * (1 - exp (-β))⁻¹) :=
    (hasSum_geometric_of_lt_one (exp_nonneg _) hlt).mul_left _
  have hrewrite : (fun k : ℕ ↦ tailBound m β ((L + k + 1 : ℕ) : ℤ)) =
      (fun k : ℕ ↦ ofReal ((m * exp (-β * L) * exp (-β)) * exp (-β) ^ k)) := by
    ext k
    unfold tailBound
    congr 1
    push_cast
    rw [← exp_nat_mul, mul_assoc (m : ℝ), mul_assoc (m : ℝ), ← exp_add, ← exp_add]
    congr 2; ring
  rw [hrewrite, hgeom.tsum_ofReal_eq (fun k ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hfrac : exp (-β) * (1 - exp (-β))⁻¹ = 1 / (exp β - 1) := by
    have hne : exp β - 1 ≠ 0 := sub_ne_zero.mpr (by linarith [add_one_lt_exp hβ.ne'])
    have hne' : 1 - exp (-β) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [exp_neg]; field_simp [hne, hne']
  calc (m * exp (-β * L) * exp (-β)) * (1 - exp (-β))⁻¹
      = (m * exp (-β * L)) * (exp (-β) * (1 - exp (-β))⁻¹) := by ring
    _ = (m * exp (-β * L)) * (1 / (exp β - 1)) := by rw [hfrac]
    _ ≤ (m * exp (-β * L)) * (1 / β) :=
        mul_le_mul_of_nonneg_left (inv_exp_sub_one_le hβ) (by positivity)
    _ = m * exp (-β * L) / β := by ring

/-! ### Section 2: Free e = +1 Elimination, Infinity Deduplication (e < 0), and Three-Puncture Counting -/

/-- Free e = +1 pole elimination: for D ≤ M, poleOrder D D M (fun _ => 1) = 0, and
every jet polynomial F in one Witt vector satisfies HasPoleOrderLE at e = +1 unconditionally
with zero linear conditions. -/
theorem hasPoleOrderLE_one {p m D M : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (hDM : D ≤ M) (F : JetRing K Unit (m + 1)) :
    HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ (1 : ℤ))) (fun _ : Unit ↦ (1 : ℤ)) F := by
  have hord : poleOrder D D M (fun _ : Unit ↦ (1 : ℤ)) = 0 := by
    simp [poleOrder, min_eq_left (Int.ofNat_le.mpr hDM)]
  rw [hord]
  refine ⟨scalePullback p (fun _ : Unit ↦ 1) F, fun S _ _ _ u w ↦ ?_⟩
  simp [scalePullback, eval_pullback, pow_one]

/-- **Infinity deduplication (e < 0):** for any negative exponent `e < 0` and any constant
`c : WittVector p K`, `c + u^e * w = u^e * (c * u^(-e) + w)`. Because `-e > 0`, the map
`(u, w) ↦ (u, c * u^(-e) + w)` is a polynomial Witt substitution, so any pole bound
`HasPoleOrderLE p a (fun _ ↦ e) P` at the origin transfers directly to `translate _ (fun _ ↦ c) P`
with zero additional linear conditions. -/
theorem hasPoleOrderLE_translate_of_neg {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {a e : ℤ} (he : e < 0) (c : WittVector p K) {P : JetRing K Unit (m + 1)}
    (hP : HasPoleOrderLE p a (fun _ : Unit ↦ e) P) :
    HasPoleOrderLE p a (fun _ : Unit ↦ e) (WittJet.translate _ (fun _ ↦ c) P) := by
  obtain ⟨R, hR⟩ := hP
  let r : ℕ := (-e).toNat
  have hr : (r : ℤ) = -e := by dsimp [r]; omega
  let φ : Option Unit → MvPolynomial (Option Unit) (WittVector p K) :=
    fun o ↦ Option.elim o (X none) (fun _ ↦ C c * X none ^ r + X (some ()))
  refine ⟨WittJet.pullback (p := p) (m + 1) φ R, fun S _ _ _ u w ↦ ?_⟩
  rw [WittJet.eval_pullback, WittJet.eval_translate]
  let cS : WittVector p S := WittVector.map (algebraMap K S) c
  let w' : Unit → WittVector p S := fun _ ↦ cS * u.val ^ r + w ()
  have harg : (fun o : Option Unit ↦ valueAt (Option.elim · u.val w) (φ o)) =
      (Option.elim · u.val w') := by
    ext o
    cases o with
    | none => simp [φ, valueAt]
    | some u' => cases u'; simp [φ, valueAt, w', cS]
  rw [harg, ← hR u w']
  have hcancel : (u ^ e).val * u.val ^ r = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, hr, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one]
  have hpt : (fun l : Unit ↦ cS + (u ^ e).val * w l) = (fun l : Unit ↦ (u ^ e).val * w' l) := by
    ext u'; cases u'
    dsimp [w']
    rw [mul_add, ← mul_assoc, mul_comm (u ^ e).val cS, mul_assoc, hcancel, mul_one]
  exact congrArg (fun z ↦ WittVector.ghostComponent m (u ^ a).val * eval K _ z P) hpt

/-- Positive-exponent pole sum over e ≥ 2 (skipping the free e = +1 term):
∑_{k=0}^∞ q^(k+2) / ((k+2) β) = (-log(1 - q) - q) / β. -/
theorem tsum_pos_ge_two {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 < β) :
    ∑' k : ℕ, ofReal (q ^ (k + 2) / (k + 2 : ℕ) / β) = ofReal ((-log (1 - q) - q) / β) := by
  have habs : |q| < 1 := by rw [abs_of_nonneg hq0]; exact hq1
  have hfull : HasSum (fun k : ℕ ↦ q ^ (k + 1) / (k + 1 : ℕ)) (-log (1 - q)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hasSum_pow_div_log_of_abs_lt_one habs
  have hshift : HasSum (fun k : ℕ ↦ q ^ (k + 2) / (k + 2 : ℕ)) (-log (1 - q) - q) := by
    have h0 : q ^ (0 + 1) / (0 + 1 : ℕ) = q := by norm_num
    have := (hasSum_nat_add_iff' 1).mpr hfull
    simpa [Finset.sum_range_one, h0, Nat.add_assoc] using this
  exact (hshift.div_const β).tsum_ofReal_eq fun k ↦ by positivity

/-- Negative-exponent pole sum over e ≤ -1:
∑_{k=0}^∞ q^(k+1) / ((k+1) β) = (-log(1 - q)) / β. -/
theorem tsum_neg_le_neg_one {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 < β) :
    ∑' k : ℕ, ofReal (q ^ (k + 1) / (k + 1 : ℕ) / β) = ofReal ((-log (1 - q)) / β) := by
  have habs : |q| < 1 := by rw [abs_of_nonneg hq0]; exact hq1
  have hfull : HasSum (fun k : ℕ ↦ q ^ (k + 1) / (k + 1 : ℕ)) (-log (1 - q)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hasSum_pow_div_log_of_abs_lt_one habs
  exact (hfull.div_const β).tsum_ofReal_eq fun k ↦ by positivity

/-- Asymmetric-margin one-variable pole bound for a single exponent e ≠ 0.
Positive e uses lower margin i₁ with exp(-β i₁) ≤ q₁; negative e uses upper margin i₂ with
exp(-β i₂) ≤ q₂. -/
theorem costLE_hasPoleOrderLE_asymmetric {p m D M i₁ i₂ : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] (hm : m ≠ 0) {β q₁ q₂ : ℝ} (hβ : 0 < β) (hq₁ : exp (-β * i₁) ≤ q₁)
    (hq₂ : exp (-β * i₂) ≤ q₂) {e : ℤ} (he : e.natAbs < p) (hne : e ≠ 0) :
    CostLE (levelWeight p _) β (fun F : JetRing K Unit (m + 1) ↦
      (∀ α ∈ F.support, multidegree p α () ∈ Set.Ioo (D * p ^ m + i₁) (M * p ^ m - i₂)) →
        HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ e)) (fun _ : Unit ↦ e) F)
      (tailBound m β (D * p ^ m : ℕ) *
        ofReal ((if 0 < e then q₁ else q₂) ^ e.natAbs / (e.natAbs : ℝ) / β)) := by
  set W := Set.Ioo (D * p ^ m + i₁) (M * p ^ m - i₂)
  set τ := tailBound m β (D * p ^ m : ℕ)
  let ef : Unit → ℤ := fun _ ↦ e
  let degree (d : W) : Unit →₀ ℕ := Finsupp.single () d.1
  let excess (d : W) : ℤ := (d.1 : ℤ) * e - min ((D * p ^ m : ℕ) * e) ((M * p ^ m : ℕ) * e)
  have weight_eq (d : W) :
      poleOrder D D M ef * (p ^ m : ℤ) + (degree d).weight ef =
        (D * p ^ m : ℕ) + excess d := by
    simp [degree, excess, poleOrder, ef, Finsupp.weight_eq_sum, sub_mul, min_mul_of_nonneg,
      mul_right_comm]
    ring
  have each (d : W) : CostLE (levelWeight p _) β (fun F : JetRing K Unit (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) (degree d) →
        HasPoleOrderLE p (poleOrder D D M ef) ef F)
      (τ * ofReal (exp (-β * excess d))) := by
    refine (costLE_hasPoleOrderLE hm (fun _ ↦ he) (Function.ne_iff.2 ⟨(), hne⟩) hβ).mono
      (fun _ ↦ id) (le_of_eq ?_)
    calc tailBound m β (poleOrder D D M ef * p ^ m + (degree d).weight ef : ℤ)
        = ofReal (m * exp (-β * (D * p ^ m : ℕ)) * exp (-β * excess d)) := by
          simp only [tailBound, weight_eq, Int.cast_add, Int.cast_natCast, mul_add, exp_add,
            mul_assoc]
      _ = τ * ofReal (exp (-β * excess d)) := by
          rw [ENNReal.ofReal_mul (by positivity)]; rfl
  have hsum : ∑' d : W, τ * ofReal (exp (-β * excess d)) ≤
      τ * ofReal ((if 0 < e then q₁ else q₂) ^ e.natAbs / (e.natAbs : ℝ) / β) := by
    rw [ENNReal.tsum_mul_left]
    gcongr
    set t := β * (e.natAbs : ℝ)
    have ht : 0 < t := by
      have : (0 : ℝ) < e.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hne
      positivity
    obtain hneg | hpos := hne.lt_or_gt
    · have hif : (if 0 < e then q₁ else q₂) = q₂ := ite_eq_right (not_lt.mpr hneg.le)
      rw [hif]
      let δ : W → ℤ := fun d ↦ ((M * p ^ m : ℕ) : ℤ) - (d.1 : ℤ)
      have hinj : δ.Injective := fun a b hab ↦ Subtype.ext (by dsimp [δ] at hab; omega)
      have hlt : ∀ d : W, (i₂ : ℤ) < δ d := fun d ↦ by
        have hd : d.1 < M * p ^ m - i₂ := d.2.2
        have hnat : d.1 + i₂ < M * p ^ m := by omega
        have hint : (d.1 : ℤ) + (i₂ : ℤ) < ((M * p ^ m : ℕ) : ℤ) := by exact_mod_cast hnat
        change (i₂ : ℤ) < ((M * p ^ m : ℕ) : ℤ) - (d.1 : ℤ)
        linarith
      have hex : ∀ d : W, (e.natAbs : ℤ) * δ d ≤ excess d := fun d ↦ by
        have hmin : min (((D * p ^ m : ℕ) : ℤ) * e) (((M * p ^ m : ℕ) : ℤ) * e) ≤
            ((M * p ^ m : ℕ) : ℤ) * e := min_le_right _ _
        have habs : (e.natAbs : ℤ) = -e := by omega
        change (e.natAbs : ℤ) * (((M * p ^ m : ℕ) : ℤ) - (d.1 : ℤ)) ≤
          (d.1 : ℤ) * e - min (((D * p ^ m : ℕ) : ℤ) * e) (((M * p ^ m : ℕ) : ℤ) * e)
        rw [habs]
        linarith
      calc ∑' d : W, ofReal (exp (-β * excess d))
          ≤ ∑' d : W, ofReal (exp (-t * δ d)) := by
            refine tsum_le_tsum fun d ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
            have hex' : ((e.natAbs : ℤ) : ℝ) * (δ d : ℝ) ≤ (excess d : ℝ) := by
              exact_mod_cast hex d
            rw [Int.cast_natCast] at hex'
            dsimp [t]; nlinarith
        _ ≤ ofReal (exp (-t * i₂) / t) := tsum_exp_neg_mul_le hinj hlt ht
        _ ≤ ofReal (q₂ ^ e.natAbs / (e.natAbs : ℝ) / β) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : exp (-t * i₂) ≤ q₂ ^ e.natAbs := by
              have hre : -t * i₂ = (e.natAbs : ℝ) * (-β * i₂) := by dsimp [t]; ring
              rw [hre, exp_nat_mul]
              exact pow_le_pow_left₀ (exp_nonneg _) hq₂ _
            rw [div_div, mul_comm (e.natAbs : ℝ) β]
            exact div_le_div_of_nonneg_right hpow ht.le
    · have hif : (if 0 < e then q₁ else q₂) = q₁ := ite_eq_left hpos
      rw [hif]
      let δ : W → ℤ := fun d ↦ (d.1 : ℤ) - ((D * p ^ m : ℕ) : ℤ)
      have hinj : δ.Injective := fun a b hab ↦ Subtype.ext (by dsimp [δ] at hab; omega)
      have hlt : ∀ d : W, (i₁ : ℤ) < δ d := fun d ↦ by
        have hd : D * p ^ m + i₁ < d.1 := d.2.1
        have hint : ((D * p ^ m : ℕ) : ℤ) + (i₁ : ℤ) < (d.1 : ℤ) := by exact_mod_cast hd
        change (i₁ : ℤ) < (d.1 : ℤ) - ((D * p ^ m : ℕ) : ℤ)
        linarith
      have hex : ∀ d : W, (e.natAbs : ℤ) * δ d ≤ excess d := fun d ↦ by
        have hmin : min (((D * p ^ m : ℕ) : ℤ) * e) (((M * p ^ m : ℕ) : ℤ) * e) ≤
            ((D * p ^ m : ℕ) : ℤ) * e := min_le_left _ _
        have habs : (e.natAbs : ℤ) = e := by omega
        change (e.natAbs : ℤ) * ((d.1 : ℤ) - ((D * p ^ m : ℕ) : ℤ)) ≤
          (d.1 : ℤ) * e - min (((D * p ^ m : ℕ) : ℤ) * e) (((M * p ^ m : ℕ) : ℤ) * e)
        rw [habs]
        linarith
      calc ∑' d : W, ofReal (exp (-β * excess d))
          ≤ ∑' d : W, ofReal (exp (-t * δ d)) := by
            refine tsum_le_tsum fun d ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
            have hex' : ((e.natAbs : ℤ) : ℝ) * (δ d : ℝ) ≤ (excess d : ℝ) := by
              exact_mod_cast hex d
            rw [Int.cast_natCast] at hex'
            dsimp [t]; nlinarith
        _ ≤ ofReal (exp (-t * i₁) / t) := tsum_exp_neg_mul_le hinj hlt ht
        _ ≤ ofReal (q₁ ^ e.natAbs / (e.natAbs : ℝ) / β) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : exp (-t * i₁) ≤ q₁ ^ e.natAbs := by
              have hre : -t * i₁ = (e.natAbs : ℝ) * (-β * i₁) := by dsimp [t]; ring
              rw [hre, exp_nat_mul]
              exact pow_le_pow_left₀ (exp_nonneg _) hq₁ _
            rw [div_div, mul_comm (e.natAbs : ℝ) β]
            exact div_le_div_of_nonneg_right hpow ht.le
  refine (CostLE.of_isWeightedHomogeneous degree .sum each).mono
    (fun F pole mem ↦ pole fun α hα ↦ ?_) hsum
  exact ⟨⟨multidegree p α (), mem α hα⟩, by ext; simp [degree, multidegree]⟩

/-- Full one-centre cost (used at c = 0): covers all exponents |e| < p (skipping free e = 0, +1). -/
theorem costLE_isAuxiliary_one_var {p m D M i₁ i₂ : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] (hm : m ≠ 0) (hDM : D ≤ M) {β q₁ q₂ : ℝ} (hβ : 0 < β)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ < 1)
    (hm₁ : exp (-β * i₁) ≤ q₁) (hm₂ : exp (-β * i₂) ≤ q₂) :
    CostLE (levelWeight p _) β (fun F : JetRing K Unit (m + 1) ↦
      (∀ α ∈ F.support, multidegree p α () + i₂ < M * p ^ m) →
        IsAuxiliary p M (poleOrder D D M) F)
      (meanDeficit p m β (D * p ^ m + i₁ + 1) +
        tailBound m β (D * p ^ m : ℕ) *
          ofReal ((-log (1 - q₁) - q₁ - log (1 - q₂)) / β)) := by
  set τ := tailBound m β (D * p ^ m : ℕ)
  set W := Set.Ioo (D * p ^ m + i₁) (M * p ^ m - i₂)
  let High (F : JetRing K Unit (m + 1)) := ∀ α ∈ F.support,
    (∀ k : Unit, multidegree p α k < M * p ^ m) → D * p ^ m + i₁ < multidegree p α ()
  have hHigh : CostLE (levelWeight p _) β High (meanDeficit p m β (D * p ^ m + i₁ + 1)) := by
    refine (costLE_notMem {α : WittIndex Unit (m + 1) →₀ ℕ |
      multidegree p α () < D * p ^ m + i₁ + 1}).mono
      (fun F allowed α hα _ ↦ Nat.lt_of_succ_le (not_lt.1 fun lt ↦ allowed α hα lt)) ?_
    have heq : {α : WittIndex Unit (m + 1) →₀ ℕ | multidegree p α () < D * p ^ m + i₁ + 1} =
        {α | ∀ k : Unit, multidegree p α k < D * p ^ m + i₁ + 1} := by
      ext α; exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩
    rw [heq, expectedCard_multidegree_lt]
    simp
  let PosIdx := {k : ℕ // k + 2 < p}
  let PosPoles (F : JetRing K Unit (m + 1)) := ∀ k : PosIdx,
    (∀ α ∈ F.support, multidegree p α () ∈ W) →
      HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)))
        (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)) F
  have hPos : CostLE (levelWeight p _) β PosPoles
      (τ * ofReal ((-log (1 - q₁) - q₁) / β)) := by
    have heach : ∀ k : PosIdx, CostLE (levelWeight p _) β
        (fun F : JetRing K Unit (m + 1) ↦
          (∀ α ∈ F.support, multidegree p α () ∈ W) →
            HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)))
              (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)) F)
        (τ * ofReal (q₁ ^ (k.1 + 2) / (k.1 + 2 : ℕ) / β)) := by
      intro k
      have h := costLE_hasPoleOrderLE_asymmetric (p := p) (m := m) (D := D) (M := M)
        (i₁ := i₁) (i₂ := i₂) (K := K) hm hβ hm₁ hm₂ (e := ((k.1 + 2 : ℕ) : ℤ))
        (by rw [Int.natAbs_natCast]; exact k.2) (by omega)
      have hpos : (0 : ℤ) < ((k.1 + 2 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hpos, Int.natAbs_natCast] at h
      exact h
    refine (CostLE.forall heach).mono (fun _ h ↦ h) ?_
    calc ∑' k : PosIdx, τ * ofReal (q₁ ^ (k.1 + 2) / (k.1 + 2 : ℕ) / β)
        ≤ ∑' k : ℕ, τ * ofReal (q₁ ^ (k + 2) / (k + 2 : ℕ) / β) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun k : ℕ ↦ τ * ofReal (q₁ ^ (k + 2) / (k + 2 : ℕ) / β))
      _ = τ * ofReal ((-log (1 - q₁) - q₁) / β) := by
          rw [ENNReal.tsum_mul_left, tsum_pos_ge_two hq₁0 hq₁1 hβ]
  let NegIdx := {k : ℕ // k + 1 < p}
  let NegPoles (F : JetRing K Unit (m + 1)) := ∀ k : NegIdx,
    (∀ α ∈ F.support, multidegree p α () ∈ W) →
      HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ -((k.1 + 1 : ℕ) : ℤ)))
        (fun _ : Unit ↦ -((k.1 + 1 : ℕ) : ℤ)) F
  have hNeg : CostLE (levelWeight p _) β NegPoles
      (τ * ofReal ((-log (1 - q₂)) / β)) := by
    have heach : ∀ k : NegIdx, CostLE (levelWeight p _) β
        (fun F : JetRing K Unit (m + 1) ↦
          (∀ α ∈ F.support, multidegree p α () ∈ W) →
            HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ -((k.1 + 1 : ℕ) : ℤ)))
              (fun _ : Unit ↦ -((k.1 + 1 : ℕ) : ℤ)) F)
        (τ * ofReal (q₂ ^ (k.1 + 1) / (k.1 + 1 : ℕ) / β)) := by
      intro k
      have h := costLE_hasPoleOrderLE_asymmetric (p := p) (m := m) (D := D) (M := M)
        (i₁ := i₁) (i₂ := i₂) (K := K) hm hβ hm₁ hm₂ (e := -((k.1 + 1 : ℕ) : ℤ))
        (by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact k.2) (by omega)
      have hneg : ¬ ((0 : ℤ) < -((k.1 + 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hneg, Int.natAbs_neg, Int.natAbs_natCast] at h
      exact h
    refine (CostLE.forall heach).mono (fun _ h ↦ h) ?_
    calc ∑' k : NegIdx, τ * ofReal (q₂ ^ (k.1 + 1) / (k.1 + 1 : ℕ) / β)
        ≤ ∑' k : ℕ, τ * ofReal (q₂ ^ (k + 1) / (k + 1 : ℕ) / β) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun k : ℕ ↦ τ * ofReal (q₂ ^ (k + 1) / (k + 1 : ℕ) / β))
      _ = τ * ofReal ((-log (1 - q₂)) / β) := by
          rw [ENNReal.tsum_mul_left, tsum_neg_le_neg_one hq₂0 hq₂1 hβ]
  have hcomb := hHigh.and (hPos.and hNeg)
  refine hcomb.mono (fun F ⟨hH, hP, hN⟩ upper ↦ ?_) ?_
  · have hmem : ∀ α ∈ F.support, multidegree p α () ∈ W := fun α hα ↦
      ⟨hH α hα (fun k ↦ by cases k; exact lt_of_le_of_lt (Nat.le_add_right _ _) (upper α hα)),
        Nat.lt_sub_of_add_lt (upper α hα)⟩
    refine { degree_le := fun α hα j ↦ by cases j; exact (le_self_add.trans_lt (upper α hα)).le,
             pole := fun e he ↦ ?_ }
    have he_eq : e = fun _ : Unit ↦ e () := by ext u; cases u; rfl
    rw [he_eq]
    have hlt := he ()
    rcases lt_trichotomy (e ()) 0 with hlt0 | h0 | hgt0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, e () = -((k + 1 : ℕ) : ℤ) := ⟨(-e () - 1).toNat, by omega⟩
      rw [hk]
      exact hN ⟨k, by omega⟩ hmem
    · rw [h0]
      exact (hasPoleOrderLE_zero (p := p) (F := F)).mono (by simp [poleOrder])
    · by_cases h1 : e () = 1
      · rw [h1]
        exact hasPoleOrderLE_one hDM F
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, e () = ((k + 2 : ℕ) : ℤ) := ⟨(e () - 2).toNat, by omega⟩
        rw [hk]
        exact hP ⟨k, by omega⟩ hmem
  · have h1 : 0 ≤ (-log (1 - q₁) - q₁) / β := by
      have hlog : q₁ ≤ -log (1 - q₁) := by
        have : 1 - q₁ ≤ exp (-q₁) := by linarith [add_one_le_exp (-q₁)]
        have := log_le_log (by linarith) this
        rw [log_exp] at this; linarith
      exact div_nonneg (by linarith) hβ.le
    have h2 : 0 ≤ (-log (1 - q₂)) / β := by
      have hlog : 0 ≤ -log (1 - q₂) := by
        have : log (1 - q₂) ≤ 0 := log_nonpos (by linarith) (by linarith)
        linarith
      exact div_nonneg hlog hβ.le
    apply le_of_eq
    rw [← mul_add, ← ENNReal.ofReal_add h1 h2]
    rw [show (-log (1 - q₁) - q₁) / β + (-log (1 - q₂)) / β =
      (-log (1 - q₁) - q₁ - log (1 - q₂)) / β by ring]

/-- Nonnegative-exponent one-centre cost (used at c = 1): covers all 0 ≤ e < p (skipping e = 0, +1)
with zero negative-exponent pole cost, since e < 0 at c = 1 is deduced for free from c = 0. -/
theorem costLE_nonneg_poles_one_var {p m D M i₁ i₂ : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] (hm : m ≠ 0) (hDM : D ≤ M) {β q₁ q₂ : ℝ} (hβ : 0 < β)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1)
    (hm₁ : exp (-β * i₁) ≤ q₁) (hm₂ : exp (-β * i₂) ≤ q₂) :
    CostLE (levelWeight p _) β (fun F : JetRing K Unit (m + 1) ↦
      (∀ α ∈ F.support, multidegree p α () + i₂ < M * p ^ m) →
        (∀ α ∈ F.support, ∀ j : Unit, multidegree p α j ≤ M * p ^ m) ∧
        (∀ e : Unit → ℤ, (∀ j, (e j).natAbs < p) → 0 ≤ e () →
          HasPoleOrderLE p (poleOrder D D M e) e F))
      (meanDeficit p m β (D * p ^ m + i₁ + 1) +
        tailBound m β (D * p ^ m : ℕ) *
          ofReal ((-log (1 - q₁) - q₁) / β)) := by
  set τ := tailBound m β (D * p ^ m : ℕ)
  set W := Set.Ioo (D * p ^ m + i₁) (M * p ^ m - i₂)
  let High (F : JetRing K Unit (m + 1)) := ∀ α ∈ F.support,
    (∀ k : Unit, multidegree p α k < M * p ^ m) → D * p ^ m + i₁ < multidegree p α ()
  have hHigh : CostLE (levelWeight p _) β High (meanDeficit p m β (D * p ^ m + i₁ + 1)) := by
    refine (costLE_notMem {α : WittIndex Unit (m + 1) →₀ ℕ |
      multidegree p α () < D * p ^ m + i₁ + 1}).mono
      (fun F allowed α hα _ ↦ Nat.lt_of_succ_le (not_lt.1 fun lt ↦ allowed α hα lt)) ?_
    have heq : {α : WittIndex Unit (m + 1) →₀ ℕ | multidegree p α () < D * p ^ m + i₁ + 1} =
        {α | ∀ k : Unit, multidegree p α k < D * p ^ m + i₁ + 1} := by
      ext α; exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩
    rw [heq, expectedCard_multidegree_lt]
    simp
  let PosIdx := {k : ℕ // k + 2 < p}
  let PosPoles (F : JetRing K Unit (m + 1)) := ∀ k : PosIdx,
    (∀ α ∈ F.support, multidegree p α () ∈ W) →
      HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)))
        (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)) F
  have hPos : CostLE (levelWeight p _) β PosPoles
      (τ * ofReal ((-log (1 - q₁) - q₁) / β)) := by
    have heach : ∀ k : PosIdx, CostLE (levelWeight p _) β
        (fun F : JetRing K Unit (m + 1) ↦
          (∀ α ∈ F.support, multidegree p α () ∈ W) →
            HasPoleOrderLE p (poleOrder D D M (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)))
              (fun _ : Unit ↦ ((k.1 + 2 : ℕ) : ℤ)) F)
        (τ * ofReal (q₁ ^ (k.1 + 2) / (k.1 + 2 : ℕ) / β)) := by
      intro k
      have h := costLE_hasPoleOrderLE_asymmetric (p := p) (m := m) (D := D) (M := M)
        (i₁ := i₁) (i₂ := i₂) (K := K) hm hβ hm₁ hm₂ (e := ((k.1 + 2 : ℕ) : ℤ))
        (by rw [Int.natAbs_natCast]; exact k.2) (by omega)
      have hpos : (0 : ℤ) < ((k.1 + 2 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hpos, Int.natAbs_natCast] at h
      exact h
    refine (CostLE.forall heach).mono (fun _ h ↦ h) ?_
    calc ∑' k : PosIdx, τ * ofReal (q₁ ^ (k.1 + 2) / (k.1 + 2 : ℕ) / β)
        ≤ ∑' k : ℕ, τ * ofReal (q₁ ^ (k + 2) / (k + 2 : ℕ) / β) :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun k : ℕ ↦ τ * ofReal (q₁ ^ (k + 2) / (k + 2 : ℕ) / β))
      _ = τ * ofReal ((-log (1 - q₁) - q₁) / β) := by
          rw [ENNReal.tsum_mul_left, tsum_pos_ge_two hq₁0 hq₁1 hβ]
  refine (hHigh.and hPos).mono (fun F ⟨hH, hP⟩ upper ↦ ?_) le_rfl
  have hmem : ∀ α ∈ F.support, multidegree p α () ∈ W := fun α hα ↦
    ⟨hH α hα (fun k ↦ by cases k; exact lt_of_le_of_lt (Nat.le_add_right _ _) (upper α hα)),
      Nat.lt_sub_of_add_lt (upper α hα)⟩
  refine ⟨fun α hα j ↦ by cases j; exact (le_self_add.trans_lt (upper α hα)).le, fun e he hge ↦ ?_⟩
  have he_eq : e = fun _ : Unit ↦ e () := by ext u; cases u; rfl
  rw [he_eq]
  have hlt := he ()
  rcases hge.eq_or_lt with h0 | hgt0
  · rw [← h0]
    exact (hasPoleOrderLE_zero (p := p) (F := F)).mono (by simp [poleOrder])
  · by_cases h1 : e () = 1
    · rw [h1]
      exact hasPoleOrderLE_one hDM F
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, e () = ((k + 2 : ℕ) : ℤ) := ⟨(e () - 2).toNat, by omega⟩
      rw [hk]
      exact hP ⟨k, by omega⟩ hmem

/-- **Three-puncture auxiliary polynomial existence (centres 0, 1 with infinity deduplicated).**
Imposes full poles at c = 0 and only nonnegative poles at c = 1; negative exponents at c = 1
follow unconditionally from c = 0 via `hasPoleOrderLE_translate_of_neg`. -/
theorem exists_isAuxiliary_three_puncture {p m D M c i₁ i₂ : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] (hm : m ≠ 0) (hDM : D ≤ M) {β q₁ q₂ : ℝ} (hβ : 0 < β)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ < 1)
    (hm₁ : exp (-β * (i₁ * p ^ m : ℕ)) ≤ q₁) (hm₂ : exp (-β * (i₂ * p ^ m : ℕ)) ≤ q₂)
    (hdeg : c + i₂ < M)
    (hfew : 2 * meanDeficit p m β ((D + i₁) * p ^ m + 1) +
        tailBound m β (D * p ^ m : ℕ) *
          ofReal ((2 * (-log (1 - q₁) - q₁) + (-log (1 - q₂))) / β) <
      meanDeficit p m β (c * p ^ m)) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ s : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (s.val : WittVector p K)) P) := by
  let ψ (s : Fin 2) : Unit → MvPolynomial Unit (WittVector p K) := fun _ ↦ C (s.val : WittVector p K) + X ()
  have hcost0 := (costLE_isAuxiliary_one_var (p := p) (m := m) (D := D) (M := M)
    (i₁ := i₁ * p ^ m) (i₂ := i₂ * p ^ m) (K := K) hm hDM hβ hq₁0 hq₁1 hq₂0 hq₂1 hm₁ hm₂).comp
    (Φ := (pullback (m + 1) (ψ 0)).toLinearMap) fun _ _ ↦ pullback_mem_weightLE_levelWeight _
  have hcost1 := (costLE_nonneg_poles_one_var (p := p) (m := m) (D := D) (M := M)
    (i₁ := i₁ * p ^ m) (i₂ := i₂ * p ^ m) (K := K) hm hDM hβ hq₁0 hq₁1 hm₁ hm₂).comp
    (Φ := (pullback (m + 1) (ψ 1)).toLinearMap) fun _ _ ↦ pullback_mem_weightLE_levelWeight _
  have hcost := hcost0.and hcost1
  have hunknowns : expectedCard (levelWeight p (m + 1)) β
      {α : WittIndex Unit (m + 1) →₀ ℕ | ∀ j : Unit, multidegree p α j < c * p ^ m} =
      meanDeficit p m β (c * p ^ m) := by
    rw [expectedCard_multidegree_lt]; simp
  have h1_nn : 0 ≤ (-log (1 - q₁) - q₁) / β := by
    have hlog : q₁ ≤ -log (1 - q₁) := by
      have : 1 - q₁ ≤ exp (-q₁) := by linarith [add_one_le_exp (-q₁)]
      have := log_le_log (by linarith) this
      rw [log_exp] at this; linarith
    exact div_nonneg (by linarith) hβ.le
  have h2_nn : 0 ≤ (-log (1 - q₂)) / β := by
    have hlog : 0 ≤ -log (1 - q₂) := by
      have : log (1 - q₂) ≤ 0 := log_nonpos (by linarith) (by linarith)
      linarith
    exact div_nonneg hlog hβ.le
  have h12_nn : 0 ≤ (-log (1 - q₁) - q₁ - log (1 - q₂)) / β := by
    rw [show (-log (1 - q₁) - q₁ - log (1 - q₂)) / β =
      (-log (1 - q₁) - q₁) / β + (-log (1 - q₂)) / β by ring]
    exact add_nonneg h1_nn h2_nn
  have hsum_eq :
      (meanDeficit p m β (D * p ^ m + i₁ * p ^ m + 1) +
        tailBound m β (D * p ^ m : ℕ) * ofReal ((-log (1 - q₁) - q₁ - log (1 - q₂)) / β)) +
      (meanDeficit p m β (D * p ^ m + i₁ * p ^ m + 1) +
        tailBound m β (D * p ^ m : ℕ) * ofReal ((-log (1 - q₁) - q₁) / β)) =
      2 * meanDeficit p m β ((D + i₁) * p ^ m + 1) +
        tailBound m β (D * p ^ m : ℕ) *
          ofReal ((2 * (-log (1 - q₁) - q₁) + (-log (1 - q₂))) / β) := by
    rw [show D * p ^ m + i₁ * p ^ m = (D + i₁) * p ^ m by ring]
    calc (meanDeficit p m β ((D + i₁) * p ^ m + 1) +
            tailBound m β (D * p ^ m : ℕ) * ofReal ((-log (1 - q₁) - q₁ - log (1 - q₂)) / β)) +
          (meanDeficit p m β ((D + i₁) * p ^ m + 1) +
            tailBound m β (D * p ^ m : ℕ) * ofReal ((-log (1 - q₁) - q₁) / β))
        = 2 * meanDeficit p m β ((D + i₁) * p ^ m + 1) +
          tailBound m β (D * p ^ m : ℕ) *
            (ofReal ((-log (1 - q₁) - q₁ - log (1 - q₂)) / β) +
             ofReal ((-log (1 - q₁) - q₁) / β)) := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_add h12_nn h1_nn]
          congr 3; ring
  obtain ⟨P, hmem, hne, h0, h1⟩ :=
    hcost.exists_ne_zero_of_lt_expectedCard hβ (by rwa [hunknowns, hsum_eq])
  have hlow : ∀ α ∈ P.support, ∀ j : Unit, multidegree p α j ≤ c * p ^ m := fun α hα j ↦
    (hmem hα j).le
  have hupper (s : Fin 2) : ∀ α ∈ (pullback (m + 1) (ψ s) P).support,
      multidegree p α () + i₂ * p ^ m < M * p ^ m := by
    intro α hα
    have hdeg_s : c * (∑ k : Unit, (ψ s k).degreeOf ()) + i₂ < M := by
      have hd : (ψ s ()).degreeOf () ≤ 1 := by
        dsimp [ψ]
        have hc0 : (C (s.val : WittVector p K) : MvPolynomial Unit (WittVector p K)).degreeOf () = 0 :=
          MvPolynomial.degreeOf_C _ _
        have hx1 : (X () : MvPolynomial Unit (WittVector p K)).degreeOf () = 1 :=
          MvPolynomial.degreeOf_X_self ()
        have hadd := MvPolynomial.degreeOf_add_le () (C (s.val : WittVector p K)) (X ())
        omega
      simp only [Fintype.sum_unique]
      nlinarith
    calc multidegree p α () + i₂ * p ^ m
        ≤ (c * ∑ k : Unit, (ψ s k).degreeOf ()) * p ^ m + i₂ * p ^ m := by
          gcongr
          have := multidegree_pullback_le hlow hα ()
          simpa [mul_right_comm] using this
      _ = (c * ∑ k : Unit, (ψ s k).degreeOf () + i₂) * p ^ m := by ring
      _ < M * p ^ m := Nat.mul_lt_mul_of_pos_right hdeg_s (NeZero.pos _)
  have haux0 : IsAuxiliary p M (poleOrder D D M)
      (WittJet.translate (m + 1) (fun _ ↦ (0 : WittVector p K)) P) := by
    have htr : pullback (m + 1) (ψ 0) P =
        WittJet.translate (m + 1) (fun _ ↦ ((0 : Fin 2).val : WittVector p K)) P := rfl
    simpa [htr] using h0 (hupper 0)
  have haux0_P : IsAuxiliary p M (poleOrder D D M) P := by
    have htr0 : WittJet.translate (m + 1) (fun _ ↦ (0 : WittVector p K)) P = P := by
      simp [← Pi.zero_def]
    rwa [htr0] at haux0
  refine ⟨P, hne, fun s ↦ ?_⟩
  match s with
  | ⟨0, _⟩ => simpa using haux0
  | ⟨1, _⟩ =>
    obtain ⟨hdeg1, hpos1⟩ := h1 (hupper 1)
    have hdeg1' : ∀ α ∈ (WittJet.translate (m + 1) (fun _ ↦ ((1 : Fin 2).val : WittVector p K)) P).support,
        ∀ j : Unit, multidegree p α j ≤ M * p ^ m := hdeg1
    have hpos1' : ∀ e : Unit → ℤ, (∀ j, (e j).natAbs < p) → 0 ≤ e () →
        HasPoleOrderLE p (poleOrder D D M e) e
          (WittJet.translate (m + 1) (fun _ ↦ ((1 : Fin 2).val : WittVector p K)) P) := hpos1
    refine { degree_le := hdeg1', pole := fun e he ↦ ?_ }
    by_cases hge : 0 ≤ e ()
    · exact hpos1' e he hge
    · push Not at hge
      have he_eq : e = fun _ : Unit ↦ e () := by ext u; cases u; rfl
      rw [he_eq]
      exact hasPoleOrderLE_translate_of_neg hge ((1 : Fin 2).val : WittVector p K)
        (haux0_P.pole (fun _ ↦ e ()) (fun _ ↦ he ()))

/-! ### Section 3: Exact Rational Certificate & Sub-7.65 (12233/1600) Rational abc Theorem -/

/-- Certify -log(1 - q) ≤ U via the 5-term exponential Taylor polynomial split 8 ways. -/
private theorem neg_log_one_sub_le_of_poly {q U : ℝ} (hq : q < 1) (hU : 0 ≤ U)
    (hcert : 1 / (1 - q) ≤
      (1 + (U / 8) + (U / 8) ^ 2 / 2 + (U / 8) ^ 3 / 6 + (U / 8) ^ 4 / 24 + (U / 8) ^ 5 / 120) ^ 8) :
    -log (1 - q) ≤ U := by
  have hx : 0 ≤ U / 8 := by linarith
  have hexp1 : 1 + (U / 8) + (U / 8) ^ 2 / 2 + (U / 8) ^ 3 / 6 + (U / 8) ^ 4 / 24 +
      (U / 8) ^ 5 / 120 ≤ exp (U / 8) := by
    have hsum := Real.sum_le_exp_of_nonneg hx 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hexp8 : (1 + (U / 8) + (U / 8) ^ 2 / 2 + (U / 8) ^ 3 / 6 + (U / 8) ^ 4 / 24 +
      (U / 8) ^ 5 / 120) ^ 8 ≤ exp U := by
    calc _ ≤ exp (U / 8) ^ 8 := pow_le_pow_left₀ (by positivity) hexp1 8
      _ = exp (8 * (U / 8)) := (exp_nat_mul (U / 8) 8).symm
      _ = exp U := by ring_nf
  have h1 : 1 / (1 - q) ≤ exp U := hcert.trans hexp8
  have h1q : 0 < 1 - q := by linarith
  have hlog := log_le_log (by positivity : (0 : ℝ) < 1 / (1 - q)) h1
  rw [one_div, log_inv, log_exp] at hlog
  exact hlog

/-- Certify exp(-log 2 * N / M) ≤ q via 1 ≤ 2^N * q^M. -/
private theorem exp_neg_log_two_div_le {N M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 0 ≤ q)
    (hpow : (1 : ℝ) ≤ 2 ^ N * q ^ M) :
    exp (-(log 2 * (N : ℝ) / (M : ℝ))) ≤ q := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_of_pow_le_pow_left₀ hM.ne' hq ?_
  rw [← exp_nat_mul]
  have harg : (M : ℝ) * -(log 2 * (N : ℝ) / (M : ℝ)) = -((N : ℝ) * log 2) := by
    field_simp [hM'.ne']
  rw [harg, exp_neg, exp_nat_mul, exp_log two_pos]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

private theorem neg_log_q_le : -log (1 - (425027 / 500000 : ℝ)) ≤ 759 / 400 :=
  neg_log_one_sub_le_of_poly (by norm_num) (by norm_num) (by norm_num)

private theorem harmonicReal_32_gt : (40584951 / 10000000 : ℝ) < harmonicReal 32 := by
  unfold harmonicReal
  norm_num [Finset.sum_range_succ]

/-- The key numerical inequality certifying the three-puncture Gibbs count
2 * E(L) + tailBound(D*A) * (3 * (-log(1 - q)) - 2 * q) / β < E(U)
for b = 6400, i₁ = i₂ = 1500, D = 6400*l + 16000, u = 22964, j = 24465,
for EVERY l ≥ 5 and p^m ≥ 1000. -/
theorem count_strict_sub_7_65 {p m l : ℕ} [Fact p.Prime] (hm : m = 2 ^ l) (hl : 5 ≤ l)
    (hA : 1000 ≤ p ^ m) :
    let A := p ^ m
    let B := 6400 * A
    let β := log 2 / B
    let D := 6400 * l + 16000
    let q : ℝ := 425027 / 500000
    2 * meanDeficit p m β ((D + 1500) * A + 1) +
        tailBound m β (D * A : ℕ) *
          ofReal ((2 * (-log (1 - q) - q) + (-log (1 - q))) / β) <
      meanDeficit p m β ((D + 22964) * A) := by
  intro A B β D q
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by positivity
  have hβ : 0 < β := by positivity
  have hm_ge32 : 32 ≤ m := by
    rw [hm]; exact (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right two_pos hl
  have hm_pos : 0 < m := by omega
  set μ := meanHigherWeight p m β
  have hsand := meanHigherWeight_sandwich (p := p) hp2 m hβ
  have hμ_ne : μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsand.2
  have h2μ_ne : 2 * μ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hμ_ne
  apply (ENNReal.add_lt_add_iff_right h2μ_ne).mp
  have hL_id := meanDeficit_add_meanHigherWeight p m hβ ((D + 1500) * A + 1)
  have hU_id := meanDeficit_add_meanHigherWeight p m hβ ((D + 22964) * A)
  set L := (D + 1500) * A + 1
  set U := (D + 22964) * A
  set qs : ℝ := 176777 / 1000000
  set P := tailBound m β (D * A : ℕ) *
    ofReal ((2 * (-log (1 - q) - q) + (-log (1 - q))) / β)
  have hLHS_eq : 2 * meanDeficit p m β L + P + 2 * μ =
      2 * (L : ℝ≥0∞) + 2 * gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞)) + P := by
    calc 2 * meanDeficit p m β L + P + 2 * μ
        = 2 * (meanDeficit p m β L + μ) + P := by ring
      _ = 2 * ((L : ℝ≥0∞) + gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞))) + P := by
          rw [hL_id]
      _ = _ := by ring
  have hRHS_ge : (U : ℝ≥0∞) + μ ≤ meanDeficit p m β U + 2 * μ := by
    calc (U : ℝ≥0∞) + μ
        ≤ (U : ℝ≥0∞) + gibbsMean p m β (fun n ↦ ((n - U : ℕ) : ℝ≥0∞)) + μ := by
          gcongr; exact le_self_add
      _ = meanDeficit p m β U + μ + μ := by rw [← hU_id]
      _ = meanDeficit p m β U + 2 * μ := by ring
  rw [hLHS_eq]
  set M_mid := ofReal (2 * (L : ℝ) + 3 * qs * (759 / 400) / β)
  refine lt_of_le_of_lt (b := M_mid) ?_ (lt_of_lt_of_le (a := M_mid) ?_ hRHS_ge)
  · have hover := gibbsMean_sub_le p hm_pos hβ L
    have htail_D : (m : ℝ) * exp (-β * (D * A : ℕ)) ≤ qs := by
      have harg : -β * ((D * A : ℕ) : ℝ) = -((l : ℝ) * log 2) - log 2 * 5 / 2 := by
        dsimp [β, B, D]
        push_cast
        have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA_pos.ne'
        field_simp [hA']
        ring
      rw [harg, sub_eq_add_neg, exp_add, exp_neg, exp_nat_mul, exp_log two_pos, hm, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ l ≠ 0), one_mul]
      exact exp_neg_log_two_div_le (N := 5) (M := 2) (by decide) (by norm_num) (by norm_num)
    have htail_L : (m : ℝ) * exp (-β * (L : ℝ)) ≤ qs * q := by
      have hL_ge : ((D * A : ℕ) : ℝ) + ((1500 * A : ℕ) : ℝ) ≤ (L : ℝ) := by
        dsimp [L]; push_cast; linarith
      have hexp_split : exp (-β * (L : ℝ)) ≤ exp (-β * (D * A : ℕ)) * exp (-β * (1500 * A : ℕ)) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        nlinarith
      have hq_le : exp (-β * (1500 * A : ℕ)) ≤ q := by
        have harg : -β * ((1500 * A : ℕ) : ℝ) = -(log 2 * 15 / 64) := by
          dsimp [β, B]; push_cast
          have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA_pos.ne'
          field_simp [hA']; ring
        rw [harg]
        exact exp_neg_log_two_div_le (N := 15) (M := 64) (by decide) (by norm_num) (by norm_num)
      calc (m : ℝ) * exp (-β * (L : ℝ))
          ≤ (m : ℝ) * (exp (-β * (D * A : ℕ)) * exp (-β * (1500 * A : ℕ))) :=
            mul_le_mul_of_nonneg_left hexp_split (by positivity)
        _ = ((m : ℝ) * exp (-β * (D * A : ℕ))) * exp (-β * (1500 * A : ℕ)) := by ring
        _ ≤ qs * q := mul_le_mul htail_D hq_le (exp_nonneg _) (by positivity)
    have hP_le : P ≤ ofReal (qs * (3 * (759 / 400) - 2 * q) / β) := by
      dsimp [P, tailBound]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hlog := neg_log_q_le
      have hnn : 0 ≤ (2 * (-log (1 - q) - q) + (-log (1 - q))) / β := by
        have h1 : q ≤ -log (1 - q) := by
          have hexp : 1 - q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
          have h1q : (0 : ℝ) < 1 - q := by dsimp [q]; norm_num
          have := log_le_log h1q hexp
          rw [log_exp] at this; linarith
        have h2 : log (1 - q) ≤ 0 := log_nonpos (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
        exact div_nonneg (by linarith) hβ.le
      calc (m : ℝ) * exp (-β * (D * A : ℕ)) * ((2 * (-log (1 - q) - q) + (-log (1 - q))) / β)
          ≤ qs * ((3 * (759 / 400) - 2 * q) / β) :=
            mul_le_mul htail_D (div_le_div_of_nonneg_right (by linarith) hβ.le) hnn (by positivity)
        _ = qs * (3 * (759 / 400) - 2 * q) / β := by ring
    have hover_le : gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞)) ≤ ofReal (qs * q / β) :=
      hover.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right htail_L hβ.le))
    calc 2 * (L : ℝ≥0∞) + 2 * gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞)) + P
        ≤ 2 * (L : ℝ≥0∞) + 2 * ofReal (qs * q / β) +
            ofReal (qs * (3 * (759 / 400) - 2 * q) / β) := by gcongr
      _ = ofReal (2 * (L : ℝ)) + ofReal (2 * (qs * q / β)) +
            ofReal (qs * (3 * (759 / 400) - 2 * q) / β) := by
          rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_ofNat (n := 2),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      _ = ofReal (2 * (L : ℝ) + 3 * qs * (759 / 400) / β) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by dsimp [qs, q]; positivity)]
          congr 1; ring
  · have hH_low : (l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64) ≤ harmonicReal m := by
      have h1 := harmonicReal_sub_log_ge hm_ge32
      have h2 := harmonicReal_32_gt
      have hlogm : log (m : ℝ) = (l : ℝ) * log 2 := by
        rw [hm, Nat.cast_pow, Nat.cast_ofNat, log_pow]
      have hlog32 : log (32 : ℝ) = 5 * log 2 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; norm_num
      have hinv_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
      linarith
    have hμ_low : ofReal (((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β - A) ≤ μ := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans hsand.1
      have := div_le_div_of_nonneg_right hH_low hβ.le
      dsimp [A]; push_cast; linarith
    have hRHS_low : ofReal ((U : ℝ) + (((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β - A)) ≤
        (U : ℝ≥0∞) + μ := by
      have h1 : (0 : ℝ) ≤ (U : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ ((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β - A := by
        have hln2_hi := Real.log_two_lt_d9
        have hln2_lo := Real.log_two_gt_d9
        have hval : 0.57 < 40584951 / 10000000 - 5 * log 2 - 1 / 64 := by linarith
        have hB' : (B : ℝ) = 6400 * (A : ℝ) := by dsimp [B]; push_cast; ring
        have hdiv : ((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β =
            ((l : ℝ) + (40584951 / 10000000 - 5 * log 2 - 1 / 64) / log 2) * (6400 * (A : ℝ)) := by
          dsimp [β]; rw [hB']; field_simp [Real.log_pos one_lt_two]
        rw [hdiv]
        have hratio : 0 < (40584951 / 10000000 - 5 * log 2 - 1 / 64) / log 2 :=
          div_pos (by linarith) (Real.log_pos one_lt_two)
        have hA_r : (1 : ℝ) ≤ A := by exact_mod_cast hA_pos
        have hl_r : (5 : ℝ) ≤ l := by exact_mod_cast hl
        nlinarith
      rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_natCast]
      exact add_le_add_right hμ_low _
    refine lt_of_lt_of_le ?_ hRHS_low
    have hstrict_real : 2 * (L : ℝ) + 3 * qs * (759 / 400) / β <
        (U : ℝ) + (((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β - A) := by
      have hln2_lo := Real.log_two_gt_d9
      have hln2_hi := Real.log_two_lt_d9
      have hln2_pos : 0 < log 2 := Real.log_pos one_lt_two
      have hA_ge : (1000 : ℝ) ≤ A := by exact_mod_cast hA
      have hA_pos_r : (0 : ℝ) < A := by linarith
      have hB_r : (B : ℝ) = 6400 * (A : ℝ) := by dsimp [B]; push_cast; ring
      have h1 : 3 * qs * (759 / 400) / β =
          (3 * qs * (759 / 400) * 6400 / log 2) * (A : ℝ) := by
        dsimp [β]; rw [hB_r]; field_simp [hln2_pos.ne']
      have h2 : ((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β =
          (6400 * (l : ℝ)) * (A : ℝ) +
          ((40584951 / 10000000 - 5 * log 2 - 1 / 64) * 6400 / log 2) * (A : ℝ) := by
        dsimp [β]; rw [hB_r]; field_simp [hln2_pos.ne']
      rw [h1, h2]
      have hL_r : (L : ℝ) = (6400 * (l : ℝ) + 17500) * (A : ℝ) + 1 := by
        dsimp [L, D]; push_cast; ring
      have hU_r : (U : ℝ) = (6400 * (l : ℝ) + 38964) * (A : ℝ) := by
        dsimp [U, D]; push_cast; ring
      rw [hL_r, hU_r]
      have hc1 : 3 * qs * (759 / 400) * 6400 / log 2 < 9291.6 := by
        rw [div_lt_iff₀ hln2_pos]
        dsimp [qs]; linarith
      have hc2 : (5328.8 : ℝ) < (40584951 / 10000000 - 5 * log 2 - 1 / 64) * 6400 / log 2 := by
        rw [lt_div_iff₀ hln2_pos]
        linarith
      nlinarith
    have hrhs_pos : 0 < (U : ℝ) +
        (((l : ℝ) * log 2 + (40584951 / 10000000 - 5 * log 2 - 1 / 64)) / β - A) := by
      have hL_pos : 0 < 2 * (L : ℝ) + 3 * qs * (759 / 400) / β := by
        have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by dsimp [L]; positivity)
        have hterm0 : 0 ≤ 3 * qs * (759 / 400) / β := by dsimp [qs]; positivity
        linarith
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hstrict_real

/-- Auxiliary polynomial for D = 6400 * l + 16000 and j = 24465 (for all l ≥ 5 and p^m ≥ 1000). -/
theorem auxiliary_sub_7_65 {p m l : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (hm : m = 2 ^ l) (hl : 5 ≤ l) (hA : 1000 ≤ p ^ m) :
    let D := 6400 * l + 16000
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p (D + 24465) (poleOrder D D (D + 24465))
        (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
  intro D
  have hm_ne : m ≠ 0 := by rw [hm]; positivity
  set A := p ^ m
  set B := 6400 * A
  have hB : 0 < B := by positivity
  set β := log 2 / B
  have hβ : 0 < β := by positivity
  have hm_q : exp (-β * (1500 * p ^ m : ℕ)) ≤ (425027 / 500000 : ℝ) := by
    have harg : -β * ((1500 * p ^ m : ℕ) : ℝ) = -(log 2 * 15 / 64) := by
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      dsimp [β, B, A]; push_cast; field_simp [hp_ne]; ring
    rw [harg]
    exact exp_neg_log_two_div_le (N := 15) (M := 64) (by decide) (by norm_num) (by norm_num)
  exact exists_isAuxiliary_three_puncture (p := p) (m := m) (D := D) (M := D + 24465)
    (c := D + 22964) (i₁ := 1500) (i₂ := 1500) hm_ne (by omega) hβ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm_q hm_q (by omega)
    (count_strict_sub_7_65 hm hl hA)

/-- Upstream Abc.FormBounds with D = 6400*l + 16000, j = 24465, and chart cap r = 96*D.
Uses pure stock upstream New.Vojta.Abc.WittVanishingOnLine (zero forked files). -/
abbrev formBounds (l : ℕ) : Abc.FormBounds where
  m := 2 ^ l
  D := 6400 * l + 16000
  j := 24465
  r := 96 * (6400 * l + 16000)
  e := 1
  e_pos := one_pos
  e_le := by omega

open Abc.FormBounds in
theorem exists_imitatesDifferential {l : ℕ} (hl : 5 ≤ l) (p : ℕ) [Fact p.Prime]
    (hp : (formBounds l).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds l).ImitatesDifferential P := by
  set B := formBounds l
  let K := 𝔽̄_[p]
  have big : 1000 ≤ p ^ B.m := by
    have hp' : 96 * (6400 * l + 16000) < p := hp
    exact (show 1000 ≤ p by omega).trans (Nat.le_self_pow (by change 2 ^ l ≠ 0; positivity) p)
  obtain ⟨P, ne, hP⟩ := auxiliary_sub_7_65 (p := p) (K := K) (m := B.m) (l := l) rfl hl big
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Abc.Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · simpa [ν, k, Abc.Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Abc.Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE Valuation.ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

/-- Rational excess inequality: (6400 * l + 16000) * (h - rad) < 24466 * h.
Because r = 96 * D, the chart rounding error 96 * D / r equals 1 exactly. -/
theorem excess {l : ℕ} (hl : 5 ≤ l) {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (large : (formBounds l).threshold ℚ ≤ absLogHeight₁ x) :
    (6400 * l + 16000 : ℝ) * (absLogHeight₁ x - logRadical x) < 24466 * absLogHeight₁ x := by
  set h := absLogHeight₁ x
  set D : ℝ := 6400 * l + 16000
  have pos : 0 < D := by unfold D; positivity
  have supplied : SmallInterpolantsAbove ((formBounds l).m + 1) 1 (top ℚ).toSubring :=
    smallInterpolantsAbove_rat
  have delta : placeAverage (Abc.differentialOrder (top ℚ).modulusSize) ≤ 0 := by
    simpa [modulusSize_top] using placeAverage_mono (Abc.differentialOrder_le (top ℚ).modulusSize)
  have d : (log (rootDiscr ℚ) + placeAverage (top ℚ).modulusSize) / (formBounds l).e ≤
      3 * (absLogHeight₁ x / (formBounds l).r) := by
    simp only [log_rootDiscr_rat, modulusSize_top, placeAverage_zero, add_zero, zero_div]
    exact mul_nonneg (by norm_num) (div_nonneg (absLogHeight₁_nonneg x) (Nat.cast_nonneg _))
  have lt := Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add
    (exists_imitatesDifferential hl) (show 24465 < 6400 * l + 16000 by omega)
    supplied hx₀ hx₁ large d
  have lt' : (D - 24465) * h < D * (logRadical x + 0 + 96 * (h / (96 * D))) := by
    grw [delta] at lt
    have r_eq : 96 * D = (96 * (6400 * l + 16000) : ℕ) := by unfold D; push_cast; ring
    have d_eq : D = ((6400 * l + 16000 : ℕ) : ℝ) := by unfold D; push_cast; ring
    simpa [← r_eq, ← d_eq] using lt
  have eq : D * (96 * (h / (96 * D))) = h := by field_simp
  linarith

/-- Depth function achieving asymptotic slope 12233 / 1600 = 7.645625 < 153/20 = 7.65 < 8. -/
def depth (n : ℕ) : ℕ := (24466 * (n + 2) - 16000 + 6399) / 6400

/-- Sublinear-overhead inner exponent of our sub-7.65 rational abc theorem. -/
def exponent (n : ℕ) : ℕ := 2 * depth n + ((depth n + 23) * (depth n + 3)).log2 + 69

theorem six_le_depth (n : ℕ) : 6 ≤ depth n := by unfold depth; omega

theorem threshold (n : ℕ) : (formBounds (depth n)).threshold ℚ ≤ 2 ^ 2 ^ exponent n := by
  set l := depth n with hl_def
  have hl : 6 ≤ l := six_le_depth n
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 23) := by
    change 64 * (96 * (6400 * l + 16000) + 2 ^ l * 1 + (6400 * l + 16000 + 24465)) ≤ _
    have hpow : 2 ^ l = 64 * 2 ^ (l - 6) := by
      nth_rw 1 [show l = 6 + (l - 6) by omega, pow_add]; rfl
    have u : l - 6 < 2 ^ (l - 6) := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  set m := 2 ^ l
  have hm64 : 64 ≤ m := (show 64 = 2 ^ 6 by decide) ▸ Nat.pow_le_pow_right two_pos hl
  have hprod : 64 * ((2 * m + 7) * (m + 1)) ≤ 139 * m ^ 2 := by
    nlinarith [Nat.mul_le_mul_left m hm64]
  have hr_le : 96 * (6400 * l + 16000) ≤ 614400 * (l + 3) := by omega
  have hconst : 139 * (2 ^ 35 * (25 * (160 * 614400))) ≤ 64 * 2 ^ 68 := by
    have h1 : 139 * (25 * (160 * 614400)) ≤ 64 * 2 ^ 33 := by norm_num
    calc 139 * (2 ^ 35 * (25 * (160 * 614400)))
        = 139 * (25 * (160 * 614400)) * 2 ^ 35 := by ring
      _ ≤ (64 * 2 ^ 33) * 2 ^ 35 := Nat.mul_le_mul_right _ h1
      _ = 64 * (2 ^ 33 * 2 ^ 35) := by rw [mul_assoc]
      _ = 64 * 2 ^ 68 := by rw [← pow_add]
  have hlog : (l + 23) * (l + 3) ≤ 2 ^ (((l + 23) * (l + 3)).log2 + 1) := Nat.lt_log2_self.le
  have hexp_le : (l + 23) * (2 * m + 7) *
      (2 ^ 35 * (((2 + 3) ^ 2) * (160 * (96 * (6400 * l + 16000) * 1)) * (m + 1))) ≤
      2 ^ exponent n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64 by decide)
    have hr' : 96 * (6400 * l + 16000) * 1 ≤ 614400 * (l + 3) := by simpa only [mul_one] using hr_le
    have h25 : (2 + 3 : ℕ) ^ 2 = 25 := by decide
    rw [h25]
    set C0 := 2 ^ 35 * (25 * (160 * 614400))
    have hstep1 : 64 * ((l + 23) * (2 * m + 7) *
        (2 ^ 35 * (25 * (160 * (96 * (6400 * l + 16000) * 1)) * (m + 1)))) ≤
        64 * ((l + 23) * (2 * m + 7) *
        (2 ^ 35 * (25 * (160 * (614400 * (l + 3))) * (m + 1)))) :=
      Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 ^ 35)
        (Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left 160 hr')))))
    have hrearr1 : 64 * ((l + 23) * (2 * m + 7) *
        (2 ^ 35 * (25 * (160 * (614400 * (l + 3))) * (m + 1)))) =
        C0 * ((l + 23) * (l + 3)) * (64 * ((2 * m + 7) * (m + 1))) := by
      dsimp [C0]; ring
    have hstep2 : C0 * ((l + 23) * (l + 3)) * (64 * ((2 * m + 7) * (m + 1))) ≤
        C0 * ((l + 23) * (l + 3)) * (139 * m ^ 2) := Nat.mul_le_mul_left _ hprod
    have hrearr2 : C0 * ((l + 23) * (l + 3)) * (139 * m ^ 2) =
        (139 * C0) * ((l + 23) * (l + 3)) * m ^ 2 := by ring
    have hstep3 : (139 * C0) * ((l + 23) * (l + 3)) * m ^ 2 ≤
        (64 * 2 ^ 68) * 2 ^ (((l + 23) * (l + 3)).log2 + 1) * m ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hconst hlog)
    have hpow_eq : (64 * 2 ^ 68) * 2 ^ (((l + 23) * (l + 3)).log2 + 1) * m ^ 2 =
        64 * 2 ^ exponent n := by
      have hm2 : m ^ 2 = 2 ^ (2 * l) := by dsimp [m]; rw [← pow_mul, mul_comm]
      rw [hm2]
      have hassoc : (64 * 2 ^ 68) * 2 ^ (((l + 23) * (l + 3)).log2 + 1) * 2 ^ (2 * l) =
          64 * (2 ^ 68 * 2 ^ (((l + 23) * (l + 3)).log2 + 1) * 2 ^ (2 * l)) := by
        rw [mul_assoc 64, mul_assoc 64]
      rw [hassoc, ← pow_add, ← pow_add]
      unfold exponent
      rw [← hl_def]
      congr 2; omega
    exact hstep1.trans (hrearr1.le.trans (hstep2.trans (hrearr2.le.trans (hstep3.trans hpow_eq.le))))
  let a := 2 * m + 7
  let b := 2 ^ 35 * (((2 + 3) ^ 2) * (160 * (96 * (6400 * l + 16000) * 1)) * (m + 1))
  have small : ((formBounds l).bound ^ a) ^ b ≤ 2 ^ 2 ^ exponent n := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right two_pos hexp_le
  simp only [Abc.FormBounds.threshold, Module.finrank_self, Nat.cast_one, log_one, add_zero,
    one_pow, mul_one]
  have h := (Nat.cast_le (α := ℝ)).mpr small
  rw [Nat.cast_pow, Nat.cast_pow (m := 2), Nat.cast_ofNat] at h
  exact h

/-- Rational height inequality with asymptotic slope 12233 / 1600 = 7.645625 < 153/20 < 8. -/
theorem rational_height (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ exponent t := by
  have hl : 5 ≤ depth t := by have := six_le_depth t; omega
  have le_D : (24466 * (1 * (t + 1) + 1) : ℝ) ≤ 6400 * (depth t : ℝ) + 16000 := by
    have hnat : 24466 * (t + 2) ≤ 6400 * depth t + 16000 := by unfold depth; omega
    have hreal : ((24466 * (t + 2) : ℕ) : ℝ) ≤ ((6400 * depth t + 16000 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢; linarith
  exact Abc.le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_D
    fun large _ ↦ by simpa only [one_mul] using
      (excess hl hx₀ hx₁ ((threshold t).trans large)).le

/-- Logarithmic rational abc inequality with slope 12233/1600 = 7.645625 < 153/20 < 8. -/
theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ exponent n := by
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  grw [height_le, ← radical_le]
  exact rational_height n x hx₀ hx₁

/-- **MAIN THEOREM — Sub-7.65 Rational abc Inequality (slope 12233/1600 = 7.645625 < 153/20 < 8).**
Unconditionally breaks the 1437/128, 42/5, and 8 rational abc slope barriers on pure stock
upstream lsernau/abc-lean. -/
theorem abc_explicit_sub_7_65 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ exponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_rpow (by positivity), add_comm]
  exact log_le_of_add_eq n ha hb coprime add_eq

/-- Exact rational comparison: 12233/1600 < 153/20 < 8 < 26879/3200 < 42/5 < 1437/128 < 12. -/
theorem slope_hierarchy :
    (12233 / 1600 : ℚ) < 153 / 20 ∧ (153 / 20 : ℚ) < 8 ∧ (8 : ℚ) < 26879 / 3200 ∧
    (26879 / 3200 : ℚ) < 42 / 5 ∧ (42 / 5 : ℚ) < 1437 / 128 := by norm_num

/-- Strict domination over the previous 91/8, 181/16, and upstream 12n + 89 bounds
for EVERY n ≥ 2. -/
theorem exponent_beats_previous_bounds (n : ℕ) (hn : 2 ≤ n) :
    exponent n < min (23 * n / 2 + 82) (91 * n / 8 + 84) ∧
    exponent n < min (23 * n / 2 + 82) (181 * n / 16 + 362) ∧
    exponent n < 12 * n + 89 := by
  have hlog : ((depth n + 23) * (depth n + 3)).log2 <
      min (23 * n / 2 + 82) (91 * n / 8 + 84) - (2 * depth n + 69) ∧
      ((depth n + 23) * (depth n + 3)).log2 <
      181 * n / 16 + 362 - (2 * depth n + 69) ∧
      ((depth n + 23) * (depth n + 3)).log2 <
      12 * n + 89 - (2 * depth n + 69) := by
    by_cases hsmall : n < 32
    · interval_cases n <;> decide
    · have hlt : (depth n + 23) * (depth n + 3) < 2 ^ (2 * (n / 16) + 14) := by
        have h1 : depth n + 23 ≤ 4 * n + 30 := by unfold depth; omega
        have h2 : (depth n + 23) * (depth n + 3) ≤ (4 * n + 30) * (4 * n + 30) :=
          Nat.mul_le_mul h1 (by omega)
        have hq : n / 16 + 1 ≤ 2 ^ (n / 16) := Nat.lt_two_pow_self
        have hlin : 4 * n + 30 < 128 * 2 ^ (n / 16) := by
          have : 4 * n + 30 < 128 * (n / 16 + 1) := by omega
          nlinarith
        calc (depth n + 23) * (depth n + 3)
            ≤ (4 * n + 30) * (4 * n + 30) := h2
          _ < (128 * 2 ^ (n / 16)) * (128 * 2 ^ (n / 16)) := Nat.mul_lt_mul'' hlin hlin
          _ = 2 ^ (2 * (n / 16) + 14) := by
              rw [show 128 = 2 ^ 7 by decide]; ring_nf
      have hlog_le : ((depth n + 23) * (depth n + 3)).log2 < 2 * (n / 16) + 14 := by
        by_contra! h
        have hge : 2 ^ (2 * (n / 16) + 14) ≤ (depth n + 23) * (depth n + 3) :=
          (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by positivity))
        omega
      unfold depth at *
      omega
  unfold exponent
  omega

/-- Strict domination over the ENTIRE 1437/128 barrier (with zero additive offset) for all n ≥ 27. -/
theorem exponent_strictly_below_1437_128 (n : ℕ) (hn : 27 ≤ n) :
    (exponent n : ℝ) < (1437 / 128 : ℝ) * n := by
  have hnat : 128 * exponent n < 1437 * n := by
    by_cases hsmall : n < 32
    · interval_cases n <;> decide
    · have hlt : (depth n + 23) * (depth n + 3) < 2 ^ (2 * (n / 16) + 14) := by
        have h1 : depth n + 23 ≤ 4 * n + 30 := by unfold depth; omega
        have h2 : (depth n + 23) * (depth n + 3) ≤ (4 * n + 30) * (4 * n + 30) :=
          Nat.mul_le_mul h1 (by omega)
        have hq : n / 16 + 1 ≤ 2 ^ (n / 16) := Nat.lt_two_pow_self
        have hlin : 4 * n + 30 < 128 * 2 ^ (n / 16) := by
          have : 4 * n + 30 < 128 * (n / 16 + 1) := by omega
          nlinarith
        calc (depth n + 23) * (depth n + 3)
            ≤ (4 * n + 30) * (4 * n + 30) := h2
          _ < (128 * 2 ^ (n / 16)) * (128 * 2 ^ (n / 16)) := Nat.mul_lt_mul'' hlin hlin
          _ = 2 ^ (2 * (n / 16) + 14) := by rw [show 128 = 2 ^ 7 by decide]; ring_nf
      have hlog_le : ((depth n + 23) * (depth n + 3)).log2 < 2 * (n / 16) + 14 := by
        by_contra! h
        have hge : 2 ^ (2 * (n / 16) + 14) ≤ (depth n + 23) * (depth n + 3) :=
          (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by positivity))
        omega
      unfold exponent depth at *
      omega
  have hreal : (128 : ℝ) * exponent n < 1437 * (n : ℝ) := by exact_mod_cast hnat
  linarith

/-- Explicit linear-slope corollary: slope literally 153/20 = 7.65 with offset 120 for every n : ℕ. -/
theorem exponent_le_153_20 (n : ℕ) : exponent n ≤ 153 * n / 20 + 120 := by
  have hq : n / 1024 + 1 ≤ 2 ^ (n / 1024) := Nat.lt_two_pow_self
  have h1 : depth n + 23 ≤ 4 * n + 30 := by unfold depth; omega
  have hlin : 4 * n + 30 < 2 ^ 13 * 2 ^ (n / 1024) := by
    have : 4 * n + 30 < 2 ^ 13 * (n / 1024 + 1) := by omega
    nlinarith
  have hlt : (depth n + 23) * (depth n + 3) < 2 ^ (2 * (n / 1024) + 26) := by
    calc (depth n + 23) * (depth n + 3)
        ≤ (4 * n + 30) * (4 * n + 30) := Nat.mul_le_mul h1 (by omega)
      _ < (2 ^ 13 * 2 ^ (n / 1024)) * (2 ^ 13 * 2 ^ (n / 1024)) := Nat.mul_lt_mul'' hlin hlin
      _ = 2 ^ (2 * (n / 1024) + 26) := by ring_nf
  have hlog_le : ((depth n + 23) * (depth n + 3)).log2 < 2 * (n / 1024) + 26 := by
    by_contra! h
    have hge : 2 ^ (2 * (n / 1024) + 26) ≤ (depth n + 23) * (depth n + 3) :=
      (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by positivity))
    omega
  unfold exponent depth at *
  omega

/-- Explicit linear-slope 8 corollary: exponent n ≤ 8 * n + 100 for every n : ℕ. -/
theorem exponent_le_8 (n : ℕ) : exponent n ≤ 8 * n + 100 := by
  have hq : n / 64 + 1 ≤ 2 ^ (n / 64) := Nat.lt_two_pow_self
  have h1 : depth n + 23 ≤ 4 * n + 30 := by unfold depth; omega
  have hlin : 4 * n + 30 < 2 ^ 9 * 2 ^ (n / 64) := by
    have : 4 * n + 30 < 2 ^ 9 * (n / 64 + 1) := by omega
    nlinarith
  have hlt : (depth n + 23) * (depth n + 3) < 2 ^ (2 * (n / 64) + 18) := by
    calc (depth n + 23) * (depth n + 3)
        ≤ (4 * n + 30) * (4 * n + 30) := Nat.mul_le_mul h1 (by omega)
      _ < (2 ^ 9 * 2 ^ (n / 64)) * (2 ^ 9 * 2 ^ (n / 64)) := Nat.mul_lt_mul'' hlin hlin
      _ = 2 ^ (2 * (n / 64) + 18) := by ring_nf
  have hlog_le : ((depth n + 23) * (depth n + 3)).log2 < 2 * (n / 64) + 18 := by
    by_contra! h
    have hge : 2 ^ (2 * (n / 64) + 18) ≤ (depth n + 23) * (depth n + 3) :=
      (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by positivity))
    omega
  unfold exponent depth at *
  omega

/-- Clean linear-slope 153/20 = 7.65 rational abc theorem for EVERY n : ℕ. -/
theorem abc_explicit_linear_153_20 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ (153 * n / 20 + 120)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  refine (abc_explicit_sub_7_65 n ha hb coprime add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : 2 ^ 2 ^ exponent n ≤ 2 ^ 2 ^ (153 * n / 20 + 120) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (exponent_le_153_20 n))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Clean linear-slope 8 rational abc theorem for EVERY n : ℕ. -/
theorem abc_explicit_linear_8 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ (8 * n + 100)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  refine (abc_explicit_sub_7_65 n ha hb coprime add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : 2 ^ 2 ^ exponent n ≤ 2 ^ 2 ^ (8 * n + 100) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (exponent_le_8 n))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### Section 4: Kernel-Verified Three-Puncture Gibbs Sharpness Wall (Negative Control) -/

/-- Sharpness obstruction for ANY three-puncture Gibbs certificate using the upper half of
the harmonic sandwich E[U] ≤ H_m / β. Shows that any certificate
2 * (E(L) + P_+) + P_- < E(U) forces
2 * L + 2 * P_+ + P_- < U + H_m / β + m * exp(-β * U) / β,
establishing the exact three-puncture Gibbs lower-bound wall matching our 12233/1600 upper bound. -/
theorem gibbs_three_puncture_sharpness_wall {p m L U : ℕ} [Fact p.Prime] (hm : 0 < m)
    {β Ppos Pneg : ℝ} (hβ : 0 < β) (hPpos : 0 ≤ Ppos) (hPneg : 0 ≤ Pneg)
    (hfew : 2 * (meanDeficit p m β L + ofReal Ppos) + ofReal Pneg < meanDeficit p m β U) :
    2 * (L : ℝ) + 2 * Ppos + Pneg < (U : ℝ) + harmonicReal m / β + m * exp (-β * U) / β := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set μ := meanHigherWeight p m β
  have hsand := meanHigherWeight_sandwich (p := p) hp2 m hβ
  have hμ_ne : μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsand.2
  have h2μ_ne : 2 * μ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hμ_ne
  have hadd := (ENNReal.add_lt_add_iff_right h2μ_ne).mpr hfew
  have hL_id := meanDeficit_add_meanHigherWeight p m hβ L
  have hU_id := meanDeficit_add_meanHigherWeight p m hβ U
  have hL_ge : ofReal (2 * (L : ℝ) + 2 * Ppos + Pneg) ≤
      2 * (meanDeficit p m β L + ofReal Ppos) + ofReal Pneg + 2 * μ := by
    calc ofReal (2 * (L : ℝ) + 2 * Ppos + Pneg)
        = 2 * (L : ℝ≥0∞) + 2 * ofReal Ppos + ofReal Pneg := by
          rw [ENNReal.ofReal_add (by positivity) hPneg,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      _ ≤ 2 * ((L : ℝ≥0∞) + gibbsMean p m β (fun n ↦ ((n - L : ℕ) : ℝ≥0∞))) +
            2 * ofReal Ppos + ofReal Pneg := by
          gcongr; exact le_self_add
      _ = 2 * (meanDeficit p m β L + μ) + 2 * ofReal Ppos + ofReal Pneg := by rw [← hL_id]
      _ = 2 * (meanDeficit p m β L + ofReal Ppos) + ofReal Pneg + 2 * μ := by ring
  have hU_le : meanDeficit p m β U + 2 * μ ≤
      ofReal ((U : ℝ) + harmonicReal m / β + m * exp (-β * U) / β) := by
    have hover := gibbsMean_sub_le p hm hβ U
    have hharm_nn : 0 ≤ harmonicReal m / β :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hβ.le
    calc meanDeficit p m β U + 2 * μ
        = (meanDeficit p m β U + μ) + μ := by ring
      _ = (U : ℝ≥0∞) + gibbsMean p m β (fun n ↦ ((n - U : ℕ) : ℝ≥0∞)) + μ := by rw [hU_id]
      _ ≤ (U : ℝ≥0∞) + ofReal (m * exp (-β * U) / β) + ofReal (harmonicReal m / β) := by
          gcongr; exact hsand.2
      _ = ofReal ((U : ℝ) + harmonicReal m / β + m * exp (-β * U) / β) := by
          rw [← ENNReal.ofReal_natCast U, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) hharm_nn]
          congr 1; ring
  have hlt_ofReal : ofReal (2 * (L : ℝ) + 2 * Ppos + Pneg) <
      ofReal ((U : ℝ) + harmonicReal m / β + m * exp (-β * U) / β) :=
    lt_of_le_of_lt hL_ge (lt_of_lt_of_le hadd hU_le)
  have hrhs_pos : 0 < (U : ℝ) + harmonicReal m / β + m * exp (-β * U) / β := by
    have h1 : (0 : ℝ) ≤ (U : ℝ) := by positivity
    have h2 : 0 ≤ harmonicReal m / β :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hβ.le
    have h3 : 0 < m * exp (-β * U) / β := by positivity
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mp hlt_ofReal

#print axioms tsum_geometricProb_mul_nat
#print axioms meanHigherWeight_sandwich
#print axioms harmonicReal_sub_log_ge
#print axioms meanDeficit_add_meanHigherWeight
#print axioms gibbsMean_sub_le
#print axioms hasPoleOrderLE_one
#print axioms hasPoleOrderLE_translate_of_neg
#print axioms costLE_isAuxiliary_one_var
#print axioms costLE_nonneg_poles_one_var
#print axioms exists_isAuxiliary_three_puncture
#print axioms count_strict_sub_7_65
#print axioms auxiliary_sub_7_65
#print axioms excess
#print axioms threshold
#print axioms rational_height
#print axioms log_le_of_add_eq
#print axioms abc_explicit_sub_7_65
#print axioms slope_hierarchy
#print axioms exponent_beats_previous_bounds
#print axioms exponent_strictly_below_1437_128
#print axioms exponent_le_153_20
#print axioms exponent_le_8
#print axioms abc_explicit_linear_153_20
#print axioms abc_explicit_linear_8
#print axioms gibbs_three_puncture_sharpness_wall

end GibbsBreakthroughAbc
