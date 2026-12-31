import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# al-Kashi's cubic contraction

`sin (3α) = 3 sin α - 4 sin³ α` says that `sin α` is a fixed point of `T c x = (c + 4x³) / 3` with
`c = sin (3α)`. On `[0, B]` with `4B² < 1` the map `T c` is a contraction with factor `4B²`; for
`B = 1/50` this factor is `1/625`, and iterating from any point of `[0, 1/50]` computes `sin 1°` from
`sin 3°`.
-/

namespace TusiKashiSchurStiefel

open Real Set Filter Topology

/-- The map `x ↦ (c + 4x³) / 3`. -/
noncomputable def kashiMap (c x : ℝ) : ℝ := (c + 4 * x ^ 3) / 3

/-- **Triple-angle fixed point.** -/
theorem kashiMap_sin (α : ℝ) : kashiMap (sin (3 * α)) (sin α) = sin α := by
  rw [kashiMap, sin_three_mul]
  ring

theorem kashiMap_eq_self_iff (c x : ℝ) : kashiMap c x = x ↔ c = 3 * x - 4 * x ^ 3 := by
  rw [kashiMap, div_eq_iff three_ne_zero]
  constructor <;> intro h <;> linarith

/-- The exact factorization of differences. -/
theorem kashiMap_sub (c x y : ℝ) :
    kashiMap c x - kashiMap c y = 4 / 3 * (x ^ 2 + x * y + y ^ 2) * (x - y) := by
  rw [kashiMap, kashiMap]
  ring

/-! ### Self-mapping and contraction on `[0, B]` -/

section Contraction

variable {B c : ℝ}

/-- `T c` maps `[0, B]` into itself when `0 ≤ c ≤ 3B - 4B³`. -/
theorem maps_to_closed_interval (hc : c ∈ Icc 0 (3 * B - 4 * B ^ 3)) :
    MapsTo (kashiMap c) (Icc 0 B) (Icc 0 B) := by
  rintro x ⟨hx0, hxB⟩
  have h3 : x ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hx0 hxB 3
  have h0 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  rw [kashiMap]
  constructor
  · have := hc.1
    positivity
  · rw [div_le_iff₀ three_pos]
    linarith [hc.2]

/-- The interval of admissible parameters is exact. -/
theorem maps_to_closed_interval_iff (hB : 0 ≤ B) :
    MapsTo (kashiMap c) (Icc 0 B) (Icc 0 B) ↔ c ∈ Icc 0 (3 * B - 4 * B ^ 3) := by
  refine ⟨fun h => ?_, maps_to_closed_interval⟩
  have h0 := (h (left_mem_Icc.mpr hB)).1
  have h1 := (h (right_mem_Icc.mpr hB)).2
  rw [kashiMap] at h0 h1
  rw [div_le_iff₀ three_pos] at h1
  constructor
  · linarith
  · linarith

/-- **Lipschitz bound** with constant `4B²` on `[0, B]`. -/
theorem kashiMap_lipschitz (c : ℝ) {x y : ℝ} (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) :
    |kashiMap c x - kashiMap c y| ≤ 4 * B ^ 2 * |x - y| := by
  obtain ⟨hx0, hxB⟩ := hx
  obtain ⟨hy0, hyB⟩ := hy
  have h0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
  rw [kashiMap_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxB), mul_nonneg hy0 (sub_nonneg.mpr hyB),
    mul_nonneg hx0 (sub_nonneg.mpr hyB), mul_nonneg (hx0.trans hxB) (sub_nonneg.mpr hxB),
    mul_nonneg (hx0.trans hxB) (sub_nonneg.mpr hyB)]

/-- The constant `4B²` cannot be lowered. -/
theorem kashiMap_lipschitz_optimal (c : ℝ) (hB : 0 < B) {L : ℝ}
    (h : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B, |kashiMap c x - kashiMap c y| ≤ L * |x - y|) :
    4 * B ^ 2 ≤ L := by
  have hcont : Tendsto (fun x : ℝ => 4 / 3 * (x ^ 2 + x * B + B ^ 2)) (𝓝[<] B)
      (𝓝 (4 / 3 * (B ^ 2 + B * B + B ^ 2))) :=
    (Continuous.tendsto (by fun_prop) B).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ x in 𝓝[<] B, 4 / 3 * (x ^ 2 + x * B + B ^ 2) ≤ L := by
    filter_upwards [Ioo_mem_nhdsLT hB] with x hx
    have h1 := h x ⟨hx.1.le, hx.2.le⟩ B ⟨hB.le, le_rfl⟩
    have h2 : 0 ≤ x ^ 2 + x * B + B ^ 2 := by
      have := hx.1
      positivity
    rw [kashiMap_sub, abs_mul, abs_of_nonneg (by positivity)] at h1
    exact le_of_mul_le_mul_right h1 (abs_pos.mpr (sub_ne_zero.mpr hx.2.ne))
  have := le_of_tendsto hcont hle
  linarith

/-- Two fixed points in `[0, B]` coincide when `4B² < 1`. -/
theorem kashi_fixedPoint_unique (h4 : 4 * B ^ 2 < 1) {x y : ℝ} (hx : x ∈ Icc 0 B)
    (hy : y ∈ Icc 0 B) (hfx : kashiMap c x = x) (hfy : kashiMap c y = y) : x = y := by
  have h := kashiMap_lipschitz c hx hy
  rw [hfx, hfy] at h
  have h0 : |x - y| ≤ 0 := by nlinarith [abs_nonneg (x - y)]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Existence and uniqueness** of the fixed point in `[0, B]`. -/
theorem kashi_fixedPoint_existsUnique (hB : 0 ≤ B) (h4 : 4 * B ^ 2 < 1)
    (hc : c ∈ Icc 0 (3 * B - 4 * B ^ 3)) : ∃! x, x ∈ Icc 0 B ∧ kashiMap c x = x := by
  have hcont : Continuous (kashiMap c) := by unfold kashiMap; fun_prop
  obtain ⟨x, hx, hfx⟩ :=
    exists_mem_Icc_isFixedPt_of_mapsTo hcont.continuousOn hB (maps_to_closed_interval hc)
  exact ⟨x, ⟨hx, hfx⟩, fun y hy => kashi_fixedPoint_unique h4 hy.1 hx hy.2 hfx⟩

/-- The fixed point in closed form: it is `sin (arcsin c / 3)`. -/
theorem kashi_fixedPoint_eq_sin (hB : 0 < B) (h4 : 4 * B ^ 2 < 1)
    {x : ℝ} (hx : x ∈ Icc 0 B) (hfx : kashiMap c x = x) : x = sin (arcsin c / 3) := by
  have hB2 : B < 1 / 2 := by nlinarith
  have hx1 : x ≤ 1 / 2 := hx.2.trans hB2.le
  have hx0 := hx.1
  -- `arcsin x ∈ [0, π/6]`, so tripling stays inside the range where `arcsin` inverts `sin`
  have h6 : arcsin x ≤ π / 6 := by
    rw [arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_six]
    exact hx1
  have h0 : 0 ≤ arcsin x := arcsin_nonneg.mpr hx0
  have hsin : sin (arcsin x) = x := sin_arcsin (by linarith) (by linarith)
  have h3 : sin (3 * arcsin x) = c := by
    rw [sin_three_mul, hsin]
    exact ((kashiMap_eq_self_iff c x).mp hfx).symm
  rw [← h3, arcsin_sin (by linarith [pi_pos]) (by linarith), mul_div_cancel_left₀ _ three_ne_zero,
    hsin]

/-- **Geometric convergence** of the iteration. -/
theorem kashi_iterate_bound (hc : c ∈ Icc 0 (3 * B - 4 * B ^ 3)) {x₀ xs : ℝ} (h0 : x₀ ∈ Icc 0 B)
    (hs : xs ∈ Icc 0 B) (hfix : kashiMap c xs = xs) (n : ℕ) :
    |(kashiMap c)^[n] x₀ - xs| ≤ (4 * B ^ 2) ^ n * |x₀ - xs| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (kashiMap c)^[n] x₀ ∈ Icc 0 B := (maps_to_closed_interval hc).iterate n h0
    calc |(kashiMap c)^[n + 1] x₀ - xs|
        = |kashiMap c ((kashiMap c)^[n] x₀) - kashiMap c xs| := by
          rw [Function.iterate_succ_apply', hfix]
      _ ≤ 4 * B ^ 2 * |(kashiMap c)^[n] x₀ - xs| := kashiMap_lipschitz c hmem hs
      _ ≤ 4 * B ^ 2 * ((4 * B ^ 2) ^ n * |x₀ - xs|) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (4 * B ^ 2) ^ (n + 1) * |x₀ - xs| := by ring

theorem kashi_tendsto (h4 : 4 * B ^ 2 < 1) (hc : c ∈ Icc 0 (3 * B - 4 * B ^ 3)) {x₀ xs : ℝ}
    (h0 : x₀ ∈ Icc 0 B) (hs : xs ∈ Icc 0 B) (hfix : kashiMap c xs = xs) :
    Tendsto (fun n => (kashiMap c)^[n] x₀) atTop (𝓝 xs) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (kashi_iterate_bound hc h0 hs hfix) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h4).mul_const |x₀ - xs|

/-! ### Rounded iteration -/

/-- **Rounding floor, sharp form.** If each step of the iteration is perturbed by at most `δ` and the
iterates stay in `[0, B]`, the accumulated perturbation is at most `δ (1 + q + ⋯ + qⁿ⁻¹)`,
`q = 4B²`. -/
theorem kashi_rounding_sum {x : ℕ → ℝ} {ε : ℕ → ℝ} {δ xs : ℝ} (hmem : ∀ n, x n ∈ Icc 0 B)
    (hstep : ∀ n, x (n + 1) = kashiMap c (x n) + ε n) (hε : ∀ n, |ε n| ≤ δ) (hs : xs ∈ Icc 0 B)
    (hfix : kashiMap c xs = xs) (n : ℕ) :
    |x n - xs| ≤ (4 * B ^ 2) ^ n * |x 0 - xs| + δ * ∑ i ∈ Finset.range n, (4 * B ^ 2) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc |x (n + 1) - xs| = |(kashiMap c (x n) - kashiMap c xs) + ε n| := by
          rw [hstep, hfix]; ring_nf
      _ ≤ |kashiMap c (x n) - kashiMap c xs| + |ε n| := abs_add_le _ _
      _ ≤ 4 * B ^ 2 * |x n - xs| + δ :=
          add_le_add (kashiMap_lipschitz c (hmem n) hs) (hε n)
      _ ≤ 4 * B ^ 2 * ((4 * B ^ 2) ^ n * |x 0 - xs| +
            δ * ∑ i ∈ Finset.range n, (4 * B ^ 2) ^ i) + δ := by
          gcongr
      _ = _ := by
          simp only [Finset.sum_range_succ', pow_succ' (4 * B ^ 2), ← Finset.mul_sum]
          ring

/-- **Rounding floor.** The error of the perturbed iteration is at most `qⁿ |x₀ - x*| + δ / (1 - q)`,
`q = 4B²`. -/
theorem kashi_rounding_floor (h4 : 4 * B ^ 2 < 1) {x : ℕ → ℝ} {ε : ℕ → ℝ} {δ xs : ℝ}
    (hmem : ∀ n, x n ∈ Icc 0 B) (hstep : ∀ n, x (n + 1) = kashiMap c (x n) + ε n)
    (hε : ∀ n, |ε n| ≤ δ) (hs : xs ∈ Icc 0 B) (hfix : kashiMap c xs = xs) (n : ℕ) :
    |x n - xs| ≤ (4 * B ^ 2) ^ n * |x 0 - xs| + δ / (1 - 4 * B ^ 2) := by
  refine (kashi_rounding_sum hmem hstep hε hs hfix n).trans (add_le_add_right ?_ _)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hε 0)
  have h1 : 0 < 1 - 4 * B ^ 2 := by linarith
  rw [le_div_iff₀ h1, mul_assoc]
  refine mul_le_of_le_one_right hδ ?_
  rw [mul_comm, mul_neg_geom_sum]
  linarith [show 0 ≤ (4 * B ^ 2) ^ n by positivity]

/-- The iterates stay in `[0, B]` automatically when `c` clears both ends of the admissible interval
by `3δ`. -/
theorem kashi_rounding_mem {x : ℕ → ℝ} {ε : ℕ → ℝ} {δ : ℝ} (h0 : x 0 ∈ Icc 0 B)
    (hstep : ∀ n, x (n + 1) = kashiMap c (x n) + ε n) (hε : ∀ n, |ε n| ≤ δ)
    (hc : c ∈ Icc (3 * δ) (3 * B - 4 * B ^ 3 - 3 * δ)) (n : ℕ) : x n ∈ Icc 0 B := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h3 : x n ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ ih.1 ih.2 3
    have h0 : 0 ≤ x n ^ 3 := pow_nonneg ih.1 3
    have he := abs_le.mp (hε n)
    rw [hstep, kashiMap]
    constructor
    · linarith [hc.1, he.1]
    · linarith [hc.2, he.2]

end Contraction

/-! ### The interval `[0, 1/50]` and `sin 1°` -/

theorem fiftieth_constants :
    3 * (1 / 50 : ℝ) - 4 * (1 / 50) ^ 3 = 7496 / 125000 ∧ 4 * (1 / 50 : ℝ) ^ 2 = 1 / 625 := by
  norm_num

/-- `sin 3°` lies in the admissible interval for `B = 1/50`. -/
theorem sin_three_degrees_mem : sin (π / 60) ∈ Icc (0 : ℝ) (7496 / 125000) := by
  have hpos : 0 < π / 60 := by positivity
  refine ⟨(sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos])).le, ?_⟩
  have := sin_lt hpos
  have := pi_lt_d2
  norm_num at this ⊢
  linarith

theorem sin_one_degree_mem : sin (π / 180) ∈ Icc (0 : ℝ) (1 / 50) := by
  have hpos : 0 < π / 180 := by positivity
  refine ⟨(sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos])).le, ?_⟩
  have := sin_lt hpos
  have := pi_lt_d2
  norm_num at this ⊢
  linarith

theorem sin_one_degree_fixed : kashiMap (sin (π / 60)) (sin (π / 180)) = sin (π / 180) := by
  have := kashiMap_sin (π / 180)
  rwa [show 3 * (π / 180) = π / 60 by ring] at this

/-- **The case `B = 1/50`.** For `0 ≤ c ≤ 7496/125000` the map preserves `[0, 1/50]`, has exactly one
fixed point there, and the iteration converges to it with factor `1/625`. -/
theorem kashi_fiftieth {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (7496 / 125000)) :
    MapsTo (kashiMap c) (Icc 0 (1 / 50)) (Icc 0 (1 / 50)) ∧
      ∃ xs ∈ Icc (0 : ℝ) (1 / 50), kashiMap c xs = xs ∧
        (∀ y ∈ Icc (0 : ℝ) (1 / 50), kashiMap c y = y → y = xs) ∧
        ∀ x₀ ∈ Icc (0 : ℝ) (1 / 50), ∀ n : ℕ,
          |(kashiMap c)^[n] x₀ - xs| ≤ (1 / 625) ^ n * |x₀ - xs| := by
  obtain ⟨e1, e2⟩ := fiftieth_constants
  rw [← e1] at hc
  refine ⟨maps_to_closed_interval hc, ?_⟩
  obtain ⟨xs, ⟨hmem, hfix⟩, huniq⟩ :=
    kashi_fixedPoint_existsUnique (by norm_num) (by norm_num) hc
  refine ⟨xs, hmem, hfix, fun y hy hfy => huniq y ⟨hy, hfy⟩, fun x₀ h0 n => ?_⟩
  rw [← e2]
  exact kashi_iterate_bound hc h0 hmem hfix n

/-- **`sin 1°` from `sin 3°`.** From any start in `[0, 1/50]` the error after `n` steps is at most
`(1/625)ⁿ` times the initial error, and `sin 1°` is the only fixed point in `[0, 1/50]`. -/
theorem kashi_sin_one_degree :
    (∀ x₀ ∈ Icc (0 : ℝ) (1 / 50), ∀ n : ℕ,
      |(kashiMap (sin (π / 60)))^[n] x₀ - sin (π / 180)| ≤
        (1 / 625) ^ n * |x₀ - sin (π / 180)|) ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 50), kashiMap (sin (π / 60)) x = x → x = sin (π / 180) := by
  obtain ⟨e1, e2⟩ := fiftieth_constants
  have hc := sin_three_degrees_mem
  rw [← e1] at hc
  refine ⟨fun x₀ h0 n => ?_, fun x hx hfx => ?_⟩
  · rw [← e2]
    exact kashi_iterate_bound hc h0 sin_one_degree_mem sin_one_degree_fixed n
  · exact kashi_fixedPoint_unique (by norm_num) hx sin_one_degree_mem hfx sin_one_degree_fixed

/-- **Rounding floor at `B = 1/50`**: the perturbation is amplified by at most `625/624`, which is
less than `0.161 %` above `1`. -/
theorem kashi_rounding_fiftieth {c : ℝ} {x : ℕ → ℝ} {ε : ℕ → ℝ} {δ xs : ℝ}
    (hmem : ∀ n, x n ∈ Icc (0 : ℝ) (1 / 50)) (hstep : ∀ n, x (n + 1) = kashiMap c (x n) + ε n)
    (hε : ∀ n, |ε n| ≤ δ) (hs : xs ∈ Icc (0 : ℝ) (1 / 50)) (hfix : kashiMap c xs = xs) (n : ℕ) :
    |x n - xs| ≤ (1 / 625) ^ n * |x 0 - xs| + 625 / 624 * δ := by
  have h := kashi_rounding_floor (B := 1 / 50) (by norm_num) hmem hstep hε hs hfix n
  rw [fiftieth_constants.2] at h
  refine h.trans_eq ?_
  ring

/-- **Rounded computation of `sin 1°`.** If every step is rounded with error at most `δ ≤ 1/500`, the
iterates never leave `[0, 1/50]` and the final error is at most `625/624 · δ` plus the decayed
initial error. -/
theorem kashi_rounded_sin_one_degree {x : ℕ → ℝ} {ε : ℕ → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 500)
    (h0 : x 0 ∈ Icc (0 : ℝ) (1 / 50))
    (hstep : ∀ n, x (n + 1) = kashiMap (sin (π / 60)) (x n) + ε n) (hε : ∀ n, |ε n| ≤ δ) (n : ℕ) :
    x n ∈ Icc (0 : ℝ) (1 / 50) ∧
      |x n - sin (π / 180)| ≤ (1 / 625) ^ n * |x 0 - sin (π / 180)| + 625 / 624 * δ := by
  have hc : sin (π / 60) ∈ Icc (3 * δ) (3 * (1 / 50) - 4 * (1 / 50) ^ 3 - 3 * δ) := by
    have hlo := pi_gt_d2
    have hhi := pi_lt_d2
    have hpos : 0 < π / 60 := by positivity
    norm_num at hlo hhi
    have h1 := sin_lt hpos
    have h2 := sin_gt_sub_cube hpos
    have h3 : (π / 60) ^ 3 ≤ (3 / 50) ^ 3 := pow_le_pow_left₀ hpos.le (by linarith) 3
    norm_num at h3
    constructor
    · linarith
    · norm_num
      linarith
  have hmem := kashi_rounding_mem h0 hstep hε hc
  exact ⟨hmem n,
    kashi_rounding_fiftieth hmem hstep hε sin_one_degree_mem sin_one_degree_fixed n⟩

theorem amplification_bound : 1 / (1 - 1 / 625 : ℝ) = 625 / 624 ∧
    (625 / 624 : ℝ) < 1 + 161 / 100000 := by
  norm_num

/-! ### The full parameter range `[0, 3/50]` -/

/-- `B = 1/50` does not serve all of `[0, 3/50]`: at `c = 3/50` the interval is not preserved. -/
theorem fiftieth_not_mapsTo_at_top :
    ¬ MapsTo (kashiMap (3 / 50)) (Icc 0 (1 / 50)) (Icc 0 (1 / 50)) := by
  rw [maps_to_closed_interval_iff (by norm_num)]
  rintro ⟨-, h⟩
  norm_num at h

/-- `B = 1/49` does: for every `c ∈ [0, 3/50]` the map preserves `[0, 1/49]` and the iteration
converges to its only fixed point there with factor `4/2401`. -/
theorem kashi_full_range {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (3 / 50)) :
    MapsTo (kashiMap c) (Icc 0 (1 / 49)) (Icc 0 (1 / 49)) ∧
      ∃ xs ∈ Icc (0 : ℝ) (1 / 49), kashiMap c xs = xs ∧
        (∀ y ∈ Icc (0 : ℝ) (1 / 49), kashiMap c y = y → y = xs) ∧
        ∀ x₀ ∈ Icc (0 : ℝ) (1 / 49), ∀ n : ℕ,
          |(kashiMap c)^[n] x₀ - xs| ≤ (4 / 2401) ^ n * |x₀ - xs| := by
  have hc' : c ∈ Icc (0 : ℝ) (3 * (1 / 49) - 4 * (1 / 49) ^ 3) :=
    ⟨hc.1, hc.2.trans (by norm_num)⟩
  refine ⟨maps_to_closed_interval hc', ?_⟩
  obtain ⟨xs, ⟨hmem, hfix⟩, huniq⟩ :=
    kashi_fixedPoint_existsUnique (by norm_num) (by norm_num) hc'
  refine ⟨xs, hmem, hfix, fun y hy hfy => huniq y ⟨hy, hfy⟩, fun x₀ h0 n => ?_⟩
  rw [show (4 / 2401 : ℝ) = 4 * (1 / 49) ^ 2 by norm_num]
  exact kashi_iterate_bound hc' h0 hmem hfix n

end TusiKashiSchurStiefel
