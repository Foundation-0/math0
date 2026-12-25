import SpinorWY.Flow

/-!
# Comparison with two rational one-step schemes

Field `(0, 0, B)`, step `h`, and the dimensionless parameters `x = αBh` (damping), `y = γBh`
(precession). Near the north pole the squared transverse distance is multiplied in one step by

* exact flow: `e^{-2x}`, whatever `y` is;
* explicit Cayley step: `((1 - x)² + y²/4) / (1 + y²/4)`;
* implicit midpoint rule: `((1 - x/2)² + y²/4) / ((1 + x/2)² + y²/4)`.

The rational factors are derived here from the schemes, not postulated. For `y = 0` and small `x` both are
*smaller* than `e^{-2x}`: the exact flow contracts faster only beyond an explicit crossover.
-/

namespace SpinorWY

open Matrix Filter Topology

/-! ### Explicit Cayley step -/

/-- Angular velocity `ω = γ H + α (s × H)`, for which `llg = ω × s` on the sphere. -/
def omega (γ α : ℝ) (H s : Fin 3 → ℝ) : Fin 3 → ℝ := γ • H + α • crossProduct s H

theorem llg_eq_omega_cross (γ α : ℝ) (H s : Fin 3 → ℝ) :
    llg γ α H s = crossProduct (omega γ α H s) s := by
  apply ext_three <;> simp [llg, omega, cross_zero, cross_one, cross_two] <;> ring

/-- Cayley rotation with vector `v`: `s + 2/(1 + |v|²) (v × s + v × (v × s))`. -/
noncomputable def cayley (v s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  s + (2 / (1 + v ⬝ᵥ v)) • (crossProduct v s + crossProduct v (crossProduct v s))

/-- It is the Cayley transform of `s ↦ v × s`: `s' - s = v × (s' + s)`. -/
theorem cayley_spec (v s : Fin 3 → ℝ) : cayley v s - s = crossProduct v (cayley v s + s) := by
  have h : 1 + (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) ≠ 0 := by
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  apply ext_three <;> simp [cayley, cross_zero, cross_one, cross_two, dot_three] <;> field_simp <;>
    ring

/-- It preserves the norm. -/
theorem cayley_normSq (v s : Fin 3 → ℝ) : cayley v s ⬝ᵥ cayley v s = s ⬝ᵥ s := by
  have h := congrArg (fun u => u ⬝ᵥ (cayley v s + s)) (cayley_spec v s)
  simp only [dotProduct_comm (crossProduct v _), dot_cross_self, sub_dotProduct,
    dotProduct_add] at h
  rw [dotProduct_comm s (cayley v s)] at h
  linarith

/-- One explicit Cayley step for the Landau–Lifshitz–Gilbert equation. -/
noncomputable def cayleyStep (γ α : ℝ) (H : Fin 3 → ℝ) (h : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cayley ((h / 2) • omega γ α H s) s

theorem omega_axis (γ α B : ℝ) (s : Fin 3 → ℝ) :
    omega γ α ![0, 0, B] s = ![α * (B * s 1), -(α * (B * s 0)), γ * B] := by
  apply ext_three
  · simp only [omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_zero]; simp [mul_comm]
  · simp only [omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_one]; simp [mul_comm]
  · simp only [omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_two]; simp

/-- Exact change of height. Unlike the exact flow it depends on `y`. -/
theorem cayleyStep_height {γ α B h : ℝ} {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) :
    cayleyStep γ α ![0, 0, B] h s 2 - s 2
      = (α * B * h) * (1 - s 2 ^ 2) * (1 - α * B * h * s 2 / 2)
        / (1 + (α * B * h) ^ 2 * (1 - s 2 ^ 2) / 4 + (γ * B * h) ^ 2 / 4) := by
  rw [dot_three] at hs
  have hxy : s 0 * s 0 + s 1 * s 1 = 1 - s 2 ^ 2 := by linarith
  have hv : ((h / 2) • omega γ α ![0, 0, B] s) ⬝ᵥ ((h / 2) • omega γ α ![0, 0, B] s)
      = (α * B * h) ^ 2 * (1 - s 2 ^ 2) / 4 + (γ * B * h) ^ 2 / 4 := by
    rw [← hxy, dot_three, omega_axis]
    simp
    ring
  have hD : 1 + (α * B * h) ^ 2 * (1 - s 2 ^ 2) / 4 + (γ * B * h) ^ 2 / 4 ≠ 0 := by
    rw [← hxy]
    nlinarith [mul_nonneg (sq_nonneg (α * B * h)) (add_nonneg (mul_self_nonneg (s 0))
      (mul_self_nonneg (s 1))), sq_nonneg (γ * B * h)]
  rw [cayleyStep, cayley, hv, ← add_assoc, ← hxy] at *
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  congr 1
  simp only [omega_axis, Pi.add_apply, cross_zero, cross_one, cross_two, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-- Squared pole factor of the explicit Cayley step. -/
noncomputable def cayleyPole (x y : ℝ) : ℝ := ((1 - x) ^ 2 + y ^ 2 / 4) / (1 + y ^ 2 / 4)

/-- `1 - z' = ρ (1 - z)` with an explicit `ρ` whose value at `z = 1` is `cayleyPole`. -/
theorem cayleyStep_ratio {γ α B h : ℝ} {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) :
    let x := α * B * h
    let y := γ * B * h
    let ρ : ℝ → ℝ := fun z =>
      1 - x * (1 + z) * (1 - x * z / 2) / (1 + x ^ 2 * (1 - z ^ 2) / 4 + y ^ 2 / 4)
    1 - cayleyStep γ α ![0, 0, B] h s 2 = ρ (s 2) * (1 - s 2) ∧
      Tendsto ρ (𝓝 1) (𝓝 (cayleyPole x y)) := by
  intro x y ρ
  constructor
  · have e := cayleyStep_height (γ := γ) (α := α) (B := B) (h := h) hs
    have e' : cayleyStep γ α ![0, 0, B] h s 2 = s 2 + x * (1 - s 2 ^ 2) * (1 - x * s 2 / 2)
        / (1 + x ^ 2 * (1 - s 2 ^ 2) / 4 + y ^ 2 / 4) := by linarith
    rw [e']
    simp only [ρ]
    ring
  · have h1 : ρ 1 = cayleyPole x y := by
      have : 1 + y ^ 2 / 4 ≠ 0 := by positivity
      simp only [ρ, cayleyPole]
      field_simp
      ring
    rw [← h1]
    have hD : 1 + x ^ 2 * (1 - (1 : ℝ) ^ 2) / 4 + y ^ 2 / 4 ≠ 0 := by
      have : 0 ≤ y ^ 2 := sq_nonneg y
      norm_num; positivity
    exact tendsto_const_nhds.sub (((by fun_prop : Continuous fun z : ℝ =>
      x * (1 + z) * (1 - x * z / 2)).tendsto 1).div ((by fun_prop : Continuous fun z : ℝ =>
      1 + x ^ 2 * (1 - z ^ 2) / 4 + y ^ 2 / 4).tendsto 1) hD)

/-- **Stability wall.** The explicit Cayley step is linearly stable at the pole iff `0 < x < 2`,
for every precession `y`. -/
theorem cayleyPole_lt_one_iff (x y : ℝ) : cayleyPole x y < 1 ↔ 0 < x ∧ x < 2 := by
  rw [cayleyPole, div_lt_one (by positivity)]
  constructor
  · intro h
    have : 0 < x * (2 - x) := by nlinarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact absurd h.2 (by linarith [h.1])
  · rintro ⟨h0, h2⟩; nlinarith [mul_pos h0 (sub_pos.2 h2)]

/-- For `0 < x ≤ 2` the explicit Cayley step still moves every point other than the poles up. -/
theorem cayleyStep_up {γ α B h : ℝ} {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (h0 : 0 < α * B * h)
    (h2 : α * B * h ≤ 2) (hz : s 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    s 2 < cayleyStep γ α ![0, 0, B] h s 2 := by
  rw [← sub_pos, cayleyStep_height hs]
  have h1 : 0 < 1 - s 2 ^ 2 := by nlinarith [hz.1, hz.2]
  have h3 : 0 < 1 - α * B * h * s 2 / 2 := by
    have := mul_lt_mul_of_pos_left hz.2 h0
    linarith
  positivity

/-- **Beyond the wall** (`x > 2`) every point with `2/x < z < 1` is pushed away from the pole. -/
theorem cayleyStep_down {γ α B h : ℝ} {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (h2 : 2 < α * B * h)
    (hz : s 2 ∈ Set.Ioo (2 / (α * B * h)) 1) : cayleyStep γ α ![0, 0, B] h s 2 < s 2 := by
  have h0 : 0 < α * B * h := by linarith
  have hz0 : 0 < s 2 := (div_pos two_pos h0).trans hz.1
  have h1 : 0 < 1 - s 2 ^ 2 := by nlinarith [hz.2]
  have h3 : 1 - α * B * h * s 2 / 2 < 0 := by
    have := (div_lt_iff₀ h0).1 hz.1
    linarith
  rw [← sub_neg, cayleyStep_height hs]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h0 h1) h3) (by positivity)

/-! ### Implicit midpoint rule -/

/-- `s'` is an implicit midpoint step from `s`. -/
def IsMidpointStep (γ α : ℝ) (H : Fin 3 → ℝ) (h : ℝ) (s s' : Fin 3 → ℝ) : Prop :=
  s' = s + h • llg γ α H ((1 / 2 : ℝ) • (s + s'))

/-- Midpoint steps preserve the norm. -/
theorem IsMidpointStep.normSq_eq {γ α h : ℝ} {H s s' : Fin 3 → ℝ}
    (hm : IsMidpointStep γ α H h s s') : s' ⬝ᵥ s' = s ⬝ᵥ s := by
  have h1 : s' - s = h • llg γ α H ((1 / 2 : ℝ) • (s + s')) := by
    rw [sub_eq_iff_eq_add, add_comm]; exact hm
  have h2 := dot_llg γ α H ((1 / 2 : ℝ) • (s + s'))
  rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right (by norm_num)] at h2
  have h3 : (s + s') ⬝ᵥ (s' - s) = 0 := by rw [h1, dotProduct_smul, h2, smul_zero]
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm s' s] at h3
  linarith

/-- Squared pole factor of the implicit midpoint rule. -/
noncomputable def midpointPole (x y : ℝ) : ℝ :=
  ((1 - x / 2) ^ 2 + y ^ 2 / 4) / ((1 + x / 2) ^ 2 + y ^ 2 / 4)

/-- **Exact transverse factor.** For every midpoint step (not only near the pole) the squared
transverse part is multiplied by `midpointPole (x z̄) y`, with `z̄` the mean of the two heights. -/
theorem IsMidpointStep.transverse {γ α B h : ℝ} {s s' : Fin 3 → ℝ}
    (hm : IsMidpointStep γ α ![0, 0, B] h s s') :
    let x := α * B * h * ((s 2 + s' 2) / 2)
    let y := γ * B * h
    (s' 0 ^ 2 + s' 1 ^ 2) * ((1 + x / 2) ^ 2 + y ^ 2 / 4)
      = (s 0 ^ 2 + s 1 ^ 2) * ((1 - x / 2) ^ 2 + y ^ 2 / 4) := by
  intro x y
  have e0 := congrFun hm 0
  have e1 := congrFun hm 1
  rw [Pi.add_apply, Pi.smul_apply, llg_zero] at e0
  rw [Pi.add_apply, Pi.smul_apply, llg_one] at e1
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons] at e0 e1
  -- `(1 + x/2) s'₀ + (y/2) s'₁ = (1 - x/2) s₀ - (y/2) s₁`, and the companion equation
  have f0 : (1 + x / 2) * s' 0 + y / 2 * s' 1 = (1 - x / 2) * s 0 - y / 2 * s 1 := by
    simp only [x, y]; linear_combination e0
  have f1 : (1 + x / 2) * s' 1 - y / 2 * s' 0 = (1 - x / 2) * s 1 + y / 2 * s 0 := by
    simp only [x, y]; linear_combination e1
  linear_combination ((1 + x / 2) * s' 0 + y / 2 * s' 1 + ((1 - x / 2) * s 0 - y / 2 * s 1)) * f0
    + ((1 + x / 2) * s' 1 - y / 2 * s' 0 + ((1 - x / 2) * s 1 + y / 2 * s 0)) * f1

theorem midpointPole_tendsto {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Tendsto (fun z => midpointPole (x * z) y) (𝓝 1) (𝓝 (midpointPole x y)) := by
  have hD : (1 + x * 1 / 2) ^ 2 + y ^ 2 / 4 ≠ 0 := by positivity
  have := ((by fun_prop : Continuous fun z : ℝ => (1 - x * z / 2) ^ 2 + y ^ 2 / 4).tendsto 1).div
    ((by fun_prop : Continuous fun z : ℝ => (1 + x * z / 2) ^ 2 + y ^ 2 / 4).tendsto 1) hD
  simp only [mul_one] at this
  exact this

/-- The midpoint rule has no stability wall: its pole factor is below one for every `x > 0`. -/
theorem midpointPole_lt_one {x : ℝ} (hx : 0 < x) (y : ℝ) : midpointPole x y < 1 := by
  rw [midpointPole, div_lt_one (by positivity)]
  nlinarith

/-! ### The midpoint factor without precession -/

/-- `m(x) = (1 - x/2) / (1 + x/2)`, the `[1/1]` Padé approximant of `e^{-x}`. -/
noncomputable def pade (x : ℝ) : ℝ := (1 - x / 2) / (1 + x / 2)

theorem midpointPole_zero (x : ℝ) : midpointPole x 0 = pade x ^ 2 := by
  simp [midpointPole, pade, div_pow]

theorem pade_eq {x : ℝ} (hx : 0 < 1 + x / 2) : pade x = 2 / (1 + x / 2) - 1 := by
  rw [pade, div_sub_one hx.ne']; congr 1; ring

theorem pade_strictAntiOn : StrictAntiOn pade (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  rw [pade_eq (by linarith), pade_eq (by linarith)]
  have := div_lt_div_of_pos_left (two_pos : (0 : ℝ) < 2) (by linarith : 0 < 1 + a / 2)
    (by linarith : 1 + a / 2 < 1 + b / 2)
  linarith

/-- The factor reaches zero at `x = 2` and is negative beyond: the transverse part flips sign. -/
theorem pade_two : pade 2 = 0 := by norm_num [pade]

theorem pade_neg {x : ℝ} (hx : 2 < x) : pade x < 0 := by
  rw [← pade_two]
  exact pade_strictAntiOn (by norm_num) (by simp; linarith) hx

/-- `m²` decreases on `[0, 2]` and increases on `[2, ∞)`. -/
theorem pade_sq_mono :
    StrictAntiOn (fun x => pade x ^ 2) (Set.Icc 0 2) ∧
      StrictMonoOn (fun x => pade x ^ 2) (Set.Ici 2) := by
  constructor
  · intro a ha b hb hab
    have h1 := pade_strictAntiOn ha.1 hb.1 hab
    have h2 : 0 ≤ pade b := by
      rw [← pade_two]; exact pade_strictAntiOn.antitoneOn hb.1 (by norm_num) hb.2
    exact pow_lt_pow_left₀ h1 h2 two_ne_zero
  · intro a ha b hb hab
    have ha' : (2 : ℝ) ≤ a := ha
    have hb' : (2 : ℝ) ≤ b := hb
    have h1 := pade_strictAntiOn (a := a) (b := b) (by simp; linarith) (by simp; linarith) hab
    have h2 : pade a ≤ 0 := by
      rw [← pade_two]
      exact pade_strictAntiOn.antitoneOn (by norm_num) (by simp; linarith) ha'
    change pade a ^ 2 < pade b ^ 2
    nlinarith

/-- `m(x)² → 1` as `x → ∞`, whereas `e^{-2x} → 0`. -/
theorem pade_sq_tendsto :
    Tendsto (fun x => pade x ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) := by
  constructor
  · have h1 : Tendsto (fun x : ℝ => 1 + x / 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const two_pos)
    have h2 : Tendsto (fun x : ℝ => (2 / (1 + x / 2) - 1) ^ 2) atTop (𝓝 ((0 - 1) ^ 2)) :=
      ((tendsto_const_nhds.div_atTop h1).sub_const 1).pow 2
    norm_num at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [pade_eq (by linarith)]
  · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))

/-! ### Exact flow against the midpoint rule, `y = 0` -/

/-- `m(x) < e^{-x}` for every `x > 0`. -/
theorem pade_lt_exp {x : ℝ} (hx : 0 < x) : pade x < Real.exp (-x) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => (1 + y / 2) * Real.exp (-y) + y / 2)
      (1 / 2 * (1 - (1 + y) * Real.exp (-y))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 + y / 2) (1 / 2) y :=
      ((hasDerivAt_id y).div_const 2).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * -1) y :=
      (hasDerivAt_id y).neg.exp
    exact ((h1.fun_mul h2).fun_add ((hasDerivAt_id y).div_const 2)).congr_deriv (by ring)
  have hmono : StrictMonoOn (fun y : ℝ => (1 + y / 2) * Real.exp (-y) + y / 2) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy' : (0 : ℝ) < y := hy
    rw [(hd y).deriv]
    have h1 : (1 + y) * Real.exp (-y) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos y), add_comm]
      exact Real.add_one_lt_exp hy'.ne'
    linarith
  have h0 := hmono (a := 0) (b := x) (by simp) hx.le hx
  norm_num at h0
  rw [pade, div_lt_iff₀ (by linarith)]
  linarith

theorem exp_neg_two_mul (x : ℝ) : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
  rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- **The naive comparison is false for small steps.** For `0 < x ≤ 2` the midpoint factor is strictly
smaller than the exact one. -/
theorem midpoint_faster_small {x : ℝ} (h0 : 0 < x) (h2 : x ≤ 2) :
    midpointPole x 0 < Real.exp (-2 * x) := by
  have h1 : 0 ≤ pade x := by
    rw [← pade_two]; exact pade_strictAntiOn.antitoneOn h0.le (by norm_num) h2
  rw [midpointPole_zero, exp_neg_two_mul]
  exact pow_lt_pow_left₀ (pade_lt_exp h0) h1 two_ne_zero

/-- If `f` is continuous and strictly increasing on `[0, ∞)`, `f a < 0 < f b` and `0 ≤ a < b`, then `f`
has a unique zero there, and it lies in `(a, b)`. -/
theorem exists_crossover {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (hm : StrictMonoOn f (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hfa : f a < 0)
    (hfb : 0 < f b) : ∃ c ∈ Set.Ioo a b, f c = 0 ∧ ∀ x, 0 ≤ x → (0 < f x ↔ c < x) := by
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hab.le
    (hc.mono fun x hx => ha.trans hx.1) ⟨hfa.le, hfb.le⟩
  have hac : a ≠ c := by rintro rfl; exact hfa.ne hc2
  have hcb : c ≠ b := by rintro rfl; exact hfb.ne' hc2
  refine ⟨c, ⟨lt_of_le_of_ne hc1.1 hac, lt_of_le_of_ne hc1.2 hcb⟩, hc2, fun x hx => ?_⟩
  rw [← hc2]
  exact hm.lt_iff_lt (ha.trans hc1.1) hx

theorem exp_twelve_fifths_bounds :
    (11 : ℝ) < Real.exp (12 / 5) ∧ Real.exp (12 / 5) < 11025 / 1000 := by
  have e : Real.exp (12 / 5) ^ 5 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor
  · refine lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le ?_
    rw [e]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 12)
  · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [e]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h2.le 12) (by norm_num)

/-- **Exact comparison with the midpoint rule, no precession.** There is a crossover
`2.399 < x* < 2.4`, the positive root of `(x - 2) = (x + 2) e^{-x}`. For `x > 0` the exact factor is
smaller iff `x > x*`; the midpoint factor is smaller iff `x < x*`. -/
theorem exact_vs_midpoint : ∃ c ∈ Set.Ioo (2399 / 1000 : ℝ) (12 / 5),
    c - 2 = (c + 2) * Real.exp (-c) ∧
      (∀ x, 0 < x → (Real.exp (-2 * x) < midpointPole x 0 ↔ c < x)) ∧
      ∀ x, 0 < x → (midpointPole x 0 < Real.exp (-2 * x) ↔ x < c) := by
  obtain ⟨hlo, hhi⟩ := exp_twelve_fifths_bounds
  have hcont : ContinuousOn (fun x : ℝ => -pade x - Real.exp (-x)) (Set.Ici 0) := by
    have h1 : ContinuousOn pade (Set.Ici 0) := by
      refine ContinuousOn.div (f := fun x : ℝ => 1 - x / 2) (g := fun x : ℝ => 1 + x / 2)
        (by fun_prop) (by fun_prop) fun x hx => ?_
      have : (0 : ℝ) ≤ x := hx
      positivity
    exact h1.neg.sub (Real.continuous_exp.comp continuous_neg).continuousOn
  have hmono : StrictMonoOn (fun x : ℝ => -pade x - Real.exp (-x)) (Set.Ici 0) := by
    intro a ha b hb hab
    have h1 := pade_strictAntiOn ha hb hab
    have h2 := Real.exp_lt_exp.2 (neg_lt_neg hab)
    change -pade a - Real.exp (-a) < -pade b - Real.exp (-b)
    linarith
  obtain ⟨c, hc, hc0, hciff⟩ := exists_crossover hcont hmono (a := 2399 / 1000) (b := 12 / 5)
    (by norm_num) (by norm_num) (by
      have h1 : Real.exp (2399 / 1000) < 4399 / 399 :=
        (Real.exp_lt_exp.2 (by norm_num)).trans (hhi.trans (by norm_num))
      have h2 : (399 / 4399 : ℝ) < Real.exp (-(2399 / 1000)) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        norm_num at h1 ⊢; exact h1
      norm_num [pade] at h2 ⊢; exact h2) (by
      have h2 : Real.exp (-(12 / 5)) < 1 / 11 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num; exact hlo
      norm_num [pade] at h2 ⊢; exact h2)
  have hc2 : (2 : ℝ) < c := lt_trans (by norm_num) hc.1
  have key : ∀ x, 0 < x → ((Real.exp (-2 * x) < midpointPole x 0 ↔ c < x) ∧
      (midpointPole x 0 < Real.exp (-2 * x) ↔ x < c)) := by
    intro x hx
    have hE := Real.exp_pos (-x)
    have hp := pade_lt_exp hx
    have hgt : 0 < -pade x - Real.exp (-x) ↔ c < x := hciff x hx.le
    have hlt : -pade x - Real.exp (-x) < 0 ↔ x < c := by
      rw [← hc0]
      exact hmono.lt_iff_lt hx.le (by simp; linarith : c ∈ Set.Ici (0 : ℝ))
    rw [midpointPole_zero, exp_neg_two_mul, ← hgt, ← hlt]
    constructor
    · constructor
      · intro h
        by_contra hn
        push Not at hn
        nlinarith
      · intro h; nlinarith
    · constructor
      · intro h
        by_contra hn
        push Not at hn
        nlinarith
      · intro h; nlinarith
  refine ⟨c, hc, ?_, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  have h3 : -pade c = Real.exp (-c) := by
    have : -pade c - Real.exp (-c) = 0 := hc0
    linarith
  rw [← h3, pade]
  field_simp
  ring

/-! ### Exact flow against the explicit Cayley step, `y = 0` -/

theorem cayleyPole_zero (x : ℝ) : cayleyPole x 0 = (1 - x) ^ 2 := by simp [cayleyPole]

theorem exp_bounds_cayley :
    (1000 / 279 : ℝ) < Real.exp (1279 / 1000) ∧ Real.exp (1278 / 1000) < 1000 / 278 := by
  have e : Real.exp (32 / 25) ^ 25 = Real.exp 1 ^ 32 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hlo : (3596 / 1000 : ℝ) < Real.exp (32 / 25) := by
    refine lt_of_pow_lt_pow_left₀ 25 (Real.exp_pos _).le ?_
    rw [e]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 32)
  have hhi : Real.exp (32 / 25) < 3597 / 1000 := by
    refine lt_of_pow_lt_pow_left₀ 25 (by norm_num) ?_
    rw [e]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h2.le 32) (by norm_num)
  constructor
  · have h3 : Real.exp (1279 / 1000) = Real.exp (32 / 25) * Real.exp (-(1 / 1000)) := by
      rw [← Real.exp_add]; norm_num
    have h4 : (999 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000)) := by
      have := Real.add_one_le_exp (-(1 / 1000 : ℝ)); norm_num at this ⊢; exact this
    rw [h3]
    calc (1000 / 279 : ℝ) < 3596 / 1000 * (999 / 1000) := by norm_num
      _ ≤ _ := mul_le_mul hlo.le h4 (by norm_num) (Real.exp_pos _).le
  · exact (Real.exp_lt_exp.2 (by norm_num)).trans (hhi.trans (by norm_num))

/-- **Exact comparison with the explicit Cayley step, no precession.** The crossover is
`1.278 < x** < 1.279`, the positive root of `x - 1 = e^{-x}`. -/
theorem exact_vs_cayley : ∃ c ∈ Set.Ioo (1278 / 1000 : ℝ) (1279 / 1000),
    c - 1 = Real.exp (-c) ∧
      (∀ x, 0 < x → (Real.exp (-2 * x) < cayleyPole x 0 ↔ c < x)) ∧
      ∀ x, 0 < x → (cayleyPole x 0 < Real.exp (-2 * x) ↔ x < c) := by
  obtain ⟨hlo, hhi⟩ := exp_bounds_cayley
  have hmono' : StrictMono fun x : ℝ => x - 1 - Real.exp (-x) := by
    intro a b hab
    have h2 := Real.exp_lt_exp.2 (neg_lt_neg hab)
    change a - 1 - Real.exp (-a) < b - 1 - Real.exp (-b)
    linarith
  obtain ⟨c, hc, hc0, hciff⟩ := exists_crossover (f := fun x : ℝ => x - 1 - Real.exp (-x))
    (by fun_prop) (hmono'.strictMonoOn _) (a := 1278 / 1000) (b := 1279 / 1000)
    (by norm_num) (by norm_num) (by
      have h2 : (278 / 1000 : ℝ) < Real.exp (-(1278 / 1000)) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        norm_num at hhi ⊢; exact hhi
      norm_num at h2 ⊢; linarith) (by
      have h2 : Real.exp (-(1279 / 1000)) < 279 / 1000 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num at hlo ⊢; exact hlo
      norm_num at h2 ⊢; linarith)
  have key : ∀ x, 0 < x → ((Real.exp (-2 * x) < cayleyPole x 0 ↔ c < x) ∧
      (cayleyPole x 0 < Real.exp (-2 * x) ↔ x < c)) := by
    intro x hx
    have hE := Real.exp_pos (-x)
    have hp : 1 - x < Real.exp (-x) := by
      have := Real.add_one_lt_exp (neg_ne_zero.2 hx.ne'); linarith
    have hgt : 0 < x - 1 - Real.exp (-x) ↔ c < x := hciff x hx.le
    have hlt : x - 1 - Real.exp (-x) < 0 ↔ x < c := by
      rw [← hc0]; exact hmono'.lt_iff_lt
    rw [cayleyPole_zero, exp_neg_two_mul, ← hgt, ← hlt]
    constructor
    · constructor
      · intro h
        by_contra hn
        push Not at hn
        nlinarith
      · intro h; nlinarith
    · constructor
      · intro h
        by_contra hn
        push Not at hn
        nlinarith
      · intro h; nlinarith
  refine ⟨c, hc, ?_, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  have : c - 1 - Real.exp (-c) = 0 := hc0
  linarith

/-! ### With precession -/

/-- Exact criterion for the midpoint rule with precession. -/
theorem exact_lt_midpoint_iff {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.exp (-2 * x) < midpointPole x y ↔
      Real.exp (-2 * x) * (1 + x / 2) ^ 2 - (1 - x / 2) ^ 2
        < y ^ 2 / 4 * (1 - Real.exp (-2 * x)) := by
  rw [midpointPole, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Exact criterion for the explicit Cayley step with precession. -/
theorem exact_lt_cayley_iff (x y : ℝ) :
    Real.exp (-2 * x) < cayleyPole x y ↔
      Real.exp (-2 * x) - (1 - x) ^ 2 < y ^ 2 / 4 * (1 - Real.exp (-2 * x)) := by
  rw [cayleyPole, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- For every damping `x > 0`, fast enough precession makes both rational schemes contract more slowly
than the exact flow, whose factor does not depend on `y`. -/
theorem exact_faster_of_large_precession {x : ℝ} (hx : 0 < x) :
    ∃ Y, ∀ y, Y ≤ y → Real.exp (-2 * x) < midpointPole x y ∧ Real.exp (-2 * x) < cayleyPole x y := by
  have hE : 0 < 1 - Real.exp (-2 * x) := by
    have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  set E := Real.exp (-2 * x) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨4 * (1 + x / 2) ^ 2 / (1 - E) + 1, fun y hy => ?_⟩
  have h1 : 0 < 4 * (1 + x / 2) ^ 2 / (1 - E) := by positivity
  have h2 : 4 * (1 + x / 2) ^ 2 / (1 - E) < y ^ 2 := by nlinarith
  rw [div_lt_iff₀ hE] at h2
  rw [hEdef, exact_lt_midpoint_iff hx, exact_lt_cayley_iff, ← hEdef]
  constructor
  · nlinarith [sq_nonneg (1 - x / 2), sq_nonneg (1 + x / 2)]
  · nlinarith [sq_nonneg (1 - x), sq_nonneg (1 + x / 2)]

/-- **Stability summary.** The exact factor is below one for every `x > 0`; the explicit Cayley factor is
not once `x ≥ 2`. -/
theorem exact_unconditional {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.exp (-2 * x) < 1 ∧ (2 ≤ x → 1 ≤ cayleyPole x y) := by
  refine ⟨Real.exp_lt_one_iff.2 (by linarith), fun h => ?_⟩
  by_contra hn
  push Not at hn
  exact absurd ((cayleyPole_lt_one_iff x y).1 hn).2 (not_lt.2 h)

end SpinorWY
