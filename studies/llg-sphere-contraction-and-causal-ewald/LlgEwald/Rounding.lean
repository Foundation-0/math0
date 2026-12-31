import Mathlib

/-!
# Family 2: perturbed / dyadically rounded iteration of a Lipschitz map

`F` is `q`-Lipschitz, `G` is any map with `dist (G x) (F x) ≤ δ`. All statements hold in an
arbitrary pseudometric space.
-/

namespace LlgEwald

open Finset Filter Topology

section Metric

variable {X : Type*} [PseudoMetricSpace X] {F G : X → X} {q δ : ℝ}

/-- Master inequality on an invariant set `U`, for two different starting points. -/
theorem perturbed_iterate_dist_le_on {U : Set X} (hq : 0 ≤ q)
    (hFU : Set.MapsTo F U U) (hGU : Set.MapsTo G U U)
    (hF : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) ≤ q * dist x y)
    (hG : ∀ x ∈ U, dist (G x) (F x) ≤ δ) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (K : ℕ) :
    dist (G^[K] x) (F^[K] y) ≤ q ^ K * dist x y + δ * ∑ j ∈ range K, q ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hxK : G^[K] x ∈ U := hGU.iterate K hx
    have hyK : F^[K] y ∈ U := hFU.iterate K hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc dist (G (G^[K] x)) (F (F^[K] y))
        ≤ dist (G (G^[K] x)) (F (G^[K] x)) + dist (F (G^[K] x)) (F (F^[K] y)) :=
          dist_triangle _ _ _
      _ ≤ δ + q * dist (G^[K] x) (F^[K] y) := add_le_add (hG _ hxK) (hF _ hxK _ hyK)
      _ ≤ δ + q * (q ^ K * dist x y + δ * ∑ j ∈ range K, q ^ j) := by gcongr
      _ = q ^ (K + 1) * dist x y + δ * ∑ j ∈ range (K + 1), q ^ j := by
          rw [sum_range_succ', mul_add, mul_add, mul_sum, mul_sum, mul_sum]
          have : ∀ j, δ * q ^ (j + 1) = q * (δ * q ^ j) := fun j => by ring
          simp only [this]
          ring

theorem perturbed_iterate_dist_le (hq : 0 ≤ q) (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y)
    (hG : ∀ x, dist (G x) (F x) ≤ δ) (x y : X) (K : ℕ) :
    dist (G^[K] x) (F^[K] y) ≤ q ^ K * dist x y + δ * ∑ j ∈ range K, q ^ j :=
  perturbed_iterate_dist_le_on (U := Set.univ) hq (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)
    (fun x _ y _ => hF x y) (fun x _ => hG x) (Set.mem_univ x) (Set.mem_univ y) K

/-- **Theorem 2.1** (finite depth): `d(F̃ᴷ x₀, Fᴷ x₀) ≤ δ ∑_{j<K} qʲ`. -/
theorem rounding_error_finite_depth (hq : 0 ≤ q) (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y)
    (hG : ∀ x, dist (G x) (F x) ≤ δ) (x₀ : X) (K : ℕ) :
    dist (G^[K] x₀) (F^[K] x₀) ≤ δ * ∑ j ∈ range K, q ^ j := by
  simpa using perturbed_iterate_dist_le hq hF hG x₀ x₀ K

theorem geom_partial_le (hq : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ j ∈ range K, q ^ j ≤ 1 / (1 - q) := by
  have h1 : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1, geom_sum_mul_neg]
  linarith [pow_nonneg hq K]

/-- **Theorem 2.2** (uniform in depth): for `0 ≤ q < 1`, `d(F̃ᴷ x₀, Fᴷ x₀) ≤ δ / (1 - q)`. -/
theorem rounding_error_uniform (hq : 0 ≤ q) (hq1 : q < 1)
    (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y)
    (hG : ∀ x, dist (G x) (F x) ≤ δ) (x₀ : X) (K : ℕ) :
    dist (G^[K] x₀) (F^[K] x₀) ≤ δ / (1 - q) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hG x₀)
  calc _ ≤ δ * ∑ j ∈ range K, q ^ j := rounding_error_finite_depth hq hF hG x₀ K
    _ ≤ δ * (1 / (1 - q)) := by gcongr; exact geom_partial_le hq hq1 K
    _ = δ / (1 - q) := by ring

/-- Uniform bound when the contraction and the rounding bound only hold on an invariant set. -/
theorem rounding_error_uniform_on {U : Set X} (hq : 0 ≤ q) (hq1 : q < 1)
    (hFU : Set.MapsTo F U U) (hGU : Set.MapsTo G U U)
    (hF : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) ≤ q * dist x y)
    (hG : ∀ x ∈ U, dist (G x) (F x) ≤ δ) {x₀ : X} (hx : x₀ ∈ U) (K : ℕ) :
    dist (G^[K] x₀) (F^[K] x₀) ≤ δ / (1 - q) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hG x₀ hx)
  calc _ ≤ q ^ K * dist x₀ x₀ + δ * ∑ j ∈ range K, q ^ j :=
        perturbed_iterate_dist_le_on hq hFU hGU hF hG hx hx K
    _ ≤ δ * (1 / (1 - q)) := by
        rw [dist_self, mul_zero, zero_add]; gcongr; exact geom_partial_le hq hq1 K
    _ = δ / (1 - q) := by ring

/-- **Star-shaped version** (contraction towards one fixed point `p` only, on a region `S` within
radius `r`). If `δ ≤ (1 - q) r`, the perturbed orbit never leaves the region and
`d(F̃ᴷ x, p) ≤ qᴷ d(x, p) + δ/(1-q)` for every `K`. This is the form that applies to LLG. -/
theorem star_contraction_perturbed {S : Set X} {p : X} {r : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hGS : Set.MapsTo G S S) (hF : ∀ x ∈ S, dist x p ≤ r → dist (F x) p ≤ q * dist x p)
    (hG : ∀ x ∈ S, dist x p ≤ r → dist (G x) (F x) ≤ δ) (hδr : δ ≤ (1 - q) * r)
    {x : X} (hx : x ∈ S) (hxr : dist x p ≤ r) (K : ℕ) :
    dist (G^[K] x) p ≤ r ∧ dist (G^[K] x) p ≤ q ^ K * dist x p + δ / (1 - q) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hG x hx hxr)
  have h1 : 0 < 1 - q := by linarith
  induction K with
  | zero =>
    refine ⟨hxr, ?_⟩
    have := div_nonneg hδ h1.le
    simpa using this
  | succ K ih =>
    obtain ⟨ihr, ihb⟩ := ih
    have hxK : G^[K] x ∈ S := hGS.iterate K hx
    have step : dist (G^[K + 1] x) p ≤ δ + q * dist (G^[K] x) p := by
      rw [Function.iterate_succ_apply']
      exact (dist_triangle _ (F (G^[K] x)) _).trans (add_le_add (hG _ hxK ihr) (hF _ hxK ihr))
    constructor
    · have := mul_le_mul_of_nonneg_left ihr hq
      linarith
    · have h2 := mul_le_mul_of_nonneg_left ihb hq
      have h3 : δ + q * (δ / (1 - q)) = δ / (1 - q) := by field_simp; ring
      calc _ ≤ δ + q * (q ^ K * dist x p + δ / (1 - q)) := by linarith
        _ = q ^ (K + 1) * dist x p + (δ + q * (δ / (1 - q))) := by ring
        _ = _ := by rw [h3]

/-! ### Kick recovery -/

/-- **Theorem 2.4**: a kick of size at most `ε` at iterate `k₀` decays by `q^Δk`. -/
theorem kick_recovery {ε : ℝ} (hq : 0 ≤ q) (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y)
    (x₀ : X) (k₀ Δk : ℕ) {y : X} (hy : dist y (F^[k₀] x₀) ≤ ε) :
    dist (F^[Δk] y) (F^[k₀ + Δk] x₀) ≤ q ^ Δk * ε := by
  have h := perturbed_iterate_dist_le (G := F) (δ := 0) hq hF (fun x => by simp) y (F^[k₀] x₀) Δk
  rw [add_comm k₀ Δk, Function.iterate_add_apply]
  calc _ ≤ q ^ Δk * dist y (F^[k₀] x₀) := by simpa using h
    _ ≤ _ := by gcongr

/-- Residual fraction `≤ q^Δk` and recovered fraction `≥ 1 - q^Δk`. -/
theorem kick_recovery_fraction (hq : 0 ≤ q) (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y)
    (x₀ : X) (k₀ Δk : ℕ) {y : X} (hy : 0 < dist y (F^[k₀] x₀)) :
    dist (F^[Δk] y) (F^[k₀ + Δk] x₀) / dist y (F^[k₀] x₀) ≤ q ^ Δk ∧
      1 - q ^ Δk ≤ 1 - dist (F^[Δk] y) (F^[k₀ + Δk] x₀) / dist y (F^[k₀] x₀) := by
  have h : dist (F^[Δk] y) (F^[k₀ + Δk] x₀) / dist y (F^[k₀] x₀) ≤ q ^ Δk := by
    rw [div_le_iff₀ hy]
    exact kick_recovery hq hF x₀ k₀ Δk le_rfl
  exact ⟨h, by linarith⟩

/-- Kick recovery with rounding switched on after the kick. -/
theorem kick_recovery_rounded {ε : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hF : ∀ x y, dist (F x) (F y) ≤ q * dist x y) (hG : ∀ x, dist (G x) (F x) ≤ δ)
    (x₀ : X) (k₀ Δk : ℕ) {y : X} (hy : dist y (F^[k₀] x₀) ≤ ε) :
    dist (G^[Δk] y) (F^[k₀ + Δk] x₀) ≤ q ^ Δk * ε + δ / (1 - q) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans (hG x₀)
  have h := perturbed_iterate_dist_le hq hF hG y (F^[k₀] x₀) Δk
  rw [add_comm k₀ Δk, Function.iterate_add_apply]
  calc _ ≤ q ^ Δk * dist y (F^[k₀] x₀) + δ * ∑ j ∈ range Δk, q ^ j := h
    _ ≤ q ^ Δk * ε + δ * (1 / (1 - q)) := by gcongr; exact geom_partial_le hq hq1 Δk
    _ = _ := by ring

/-- **Escape for expanding maps.** If `F` expands distances by `q > 1` and the separation ever
exceeds the threshold `δ/(q-1)`, no `δ`-bounded perturbation can prevent exponential growth. -/
theorem expanding_escape (hq : 1 < q) (hF : ∀ x y, q * dist x y ≤ dist (F x) (F y))
    (hG : ∀ x, dist (G x) (F x) ≤ δ) (x y : X) (K : ℕ) :
    q ^ K * (dist x y - δ / (q - 1)) + δ / (q - 1) ≤ dist (G^[K] x) (F^[K] y) := by
  have h1 : 0 < q - 1 := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h2 : q * dist (G^[K] x) (F^[K] y) - δ ≤ dist (G (G^[K] x)) (F (F^[K] y)) := by
      have a := hF (G^[K] x) (F^[K] y)
      have b := hG (G^[K] x)
      have c := dist_triangle_left (F (G^[K] x)) (F (F^[K] y)) (G (G^[K] x))
      linarith
    have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ q)
    have h4 : q * (δ / (q - 1)) - δ = δ / (q - 1) := by field_simp; ring
    calc q ^ (K + 1) * (dist x y - δ / (q - 1)) + δ / (q - 1)
        = q * (q ^ K * (dist x y - δ / (q - 1)) + δ / (q - 1)) - δ := by rw [pow_succ]; linarith
      _ ≤ _ := by linarith

end Metric

/-! ### Sharpness witnesses on `ℝ` -/

theorem affine_iterate (q δ : ℝ) (K : ℕ) :
    (fun x : ℝ => q * x + δ)^[K] 0 = δ * ∑ j ∈ range K, q ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih, sum_range_succ', mul_add, mul_sum, mul_sum, mul_sum]
    simp only [pow_zero, mul_one, add_left_inj]
    exact sum_congr rfl fun j _ => by ring

/-- The witness attains the finite-depth bound with equality for every `q ≥ 0`. -/
theorem witness_attains_finite_depth {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (K : ℕ) :
    dist ((fun x : ℝ => q * x + δ)^[K] 0) ((fun x : ℝ => q * x)^[K] 0)
      = δ * ∑ j ∈ range K, q ^ j := by
  have h0 : (fun x : ℝ => q * x)^[K] 0 = 0 := by
    have := affine_iterate q 0 K
    simpa only [add_zero, zero_mul] using this
  rw [affine_iterate, h0, Real.dist_eq, sub_zero, abs_of_nonneg]
  exact mul_nonneg hδ (sum_nonneg fun j _ => pow_nonneg hq j)

/-- **Theorem 2.3**: for `q > 1`, the pair `F x = q x`, `F̃ x = q x + δ` satisfies the hypotheses
of Theorem 2.1 and `d(F̃ᴷ 0, Fᴷ 0) = δ (qᴷ - 1)/(q - 1)` exactly. -/
theorem expanding_witness {q δ : ℝ} (hq : 1 < q) (hδ : 0 ≤ δ) :
    (∀ x y : ℝ, dist (q * x) (q * y) = q * dist x y) ∧
    (∀ x : ℝ, dist (q * x + δ) (q * x) = δ) ∧
    ∀ K : ℕ, dist ((fun x : ℝ => q * x + δ)^[K] 0) ((fun x : ℝ => q * x)^[K] 0)
      = δ * ((q ^ K - 1) / (q - 1)) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun K => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by linarith)]
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hδ]
  · rw [witness_attains_finite_depth (by linarith) hδ, geom_sum_eq hq.ne']

/-- The expanding witness diverges for every `δ > 0`, however small. -/
theorem expanding_witness_diverges {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    Tendsto (fun K : ℕ => dist ((fun x : ℝ => q * x + δ)^[K] 0) ((fun x : ℝ => q * x)^[K] 0))
      atTop atTop := by
  have h1 : 0 < q - 1 := by linarith
  simp only [(expanding_witness hq hδ.le).2.2]
  apply Tendsto.const_mul_atTop hδ
  apply Tendsto.atTop_div_const h1
  exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt hq)

/-- For `0 ≤ q < 1` the same witness converges to `δ/(1-q)`: the constant of Theorem 2.2 is
optimal, and in particular the error is bounded but in general *not* zero. -/
theorem contracting_witness_tendsto {q δ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hδ : 0 ≤ δ) :
    Tendsto (fun K : ℕ => dist ((fun x : ℝ => q * x + δ)^[K] 0) ((fun x : ℝ => q * x)^[K] 0))
      atTop (𝓝 (δ / (1 - q))) := by
  simp only [witness_attains_finite_depth hq hδ]
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hq hq1).tendsto_sum_nat.const_mul δ

/-! ### Signed `Q1.15` rounding -/

/-- Round to the nearest multiple of `2⁻¹⁵`, saturating to the `Q1.15` range
`[-1, 1 - 2⁻¹⁵]`. -/
noncomputable def roundQ115 (x : ℝ) : ℝ :=
  ((max (-2 ^ 15) (min (round (x * 2 ^ 15)) (2 ^ 15 - 1)) : ℤ) : ℝ) / 2 ^ 15

theorem roundQ115_mem (x : ℝ) : roundQ115 x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : (-2 ^ 15 : ℤ) ≤ max (-2 ^ 15) (min (round (x * 2 ^ 15)) (2 ^ 15 - 1)) := le_max_left _ _
  have h2 : max (-2 ^ 15) (min (round (x * 2 ^ 15)) (2 ^ 15 - 1)) ≤ (2 ^ 15 : ℤ) :=
    max_le (by norm_num) ((min_le_right _ _).trans (by norm_num))
  have h1' : ((-2 ^ 15 : ℤ) : ℝ) ≤ _ := Int.cast_le.2 h1
  have h2' := (Int.cast_le (R := ℝ)).2 h2
  constructor
  · rw [roundQ115, le_div_iff₀ (by positivity)]
    calc (-1 : ℝ) * 2 ^ 15 = ((-2 ^ 15 : ℤ) : ℝ) := by norm_num
      _ ≤ _ := h1'
  · rw [roundQ115, div_le_iff₀ (by positivity)]
    calc _ ≤ ((2 ^ 15 : ℤ) : ℝ) := h2'
      _ = 1 * 2 ^ 15 := by norm_num

/-- On `[-1, 1]` the saturating `Q1.15` rounding error is at most `2⁻¹⁵`. -/
theorem abs_roundQ115_sub_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |roundQ115 x - x| ≤ (2 : ℝ)⁻¹ ^ 15 := by
  obtain ⟨hx1, hx2⟩ := hx
  set r : ℤ := round (x * 2 ^ 15) with hr
  have hrd : |x * 2 ^ 15 - r| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨ha, hb⟩ := abs_le.1 hrd
  have hlo : -2 ^ 15 ≤ r := by
    have : ((-2 ^ 15 - 1 : ℤ) : ℝ) < r := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have hhi : r ≤ 2 ^ 15 := by
    have : (r : ℝ) < ((2 ^ 15 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have key : |((max (-2 ^ 15) (min r (2 ^ 15 - 1)) : ℤ) : ℝ) - x * 2 ^ 15| ≤ 1 := by
    rcases le_or_gt r (2 ^ 15 - 1) with h | h
    · rw [min_eq_left h, max_eq_right hlo, abs_sub_comm]
      exact hrd.trans (by norm_num)
    · have hr2 : r = 2 ^ 15 := by omega
      have : max (-2 ^ 15) (min r (2 ^ 15 - 1)) = (2 ^ 15 - 1 : ℤ) := by
        rw [hr2]; norm_num
      rw [this, abs_le]
      rw [hr2] at ha hb
      push_cast at ha hb ⊢
      constructor <;> linarith
  have h2 : roundQ115 x - x
      = (((max (-2 ^ 15) (min r (2 ^ 15 - 1)) : ℤ) : ℝ) - x * 2 ^ 15) / 2 ^ 15 := by
    rw [roundQ115, ← hr]; field_simp
  rw [h2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 15), div_le_iff₀ (by positivity)]
  calc _ ≤ (1 : ℝ) := key
    _ = 2⁻¹ ^ 15 * 2 ^ 15 := by norm_num

/-- The bound is attained at `x = 1`, which is not representable in `Q1.15`. -/
theorem roundQ115_one : |roundQ115 1 - 1| = (2 : ℝ)⁻¹ ^ 15 := by
  have : round ((1 : ℝ) * 2 ^ 15) = 2 ^ 15 := by
    have h : ((1 : ℝ) * 2 ^ 15) = ((2 ^ 15 : ℤ) : ℝ) := by norm_num
    rw [h, round_intCast]
  rw [roundQ115, this]
  norm_num

/-- **`Q1.15` instance of Theorem 2.2** on the box `[-1,1]ⁿ` with the sup metric: a map that is a
`q`-contraction of the box, followed by coordinatewise saturating `Q1.15` rounding, stays within
`2⁻¹⁵/(1-q)` of the exact orbit at every depth. -/
theorem q115_error_uniform {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hFU : Set.MapsTo F {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1})
    (hF : ∀ x ∈ {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1},
      ∀ y ∈ {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}, dist (F x) (F y) ≤ q * dist x y)
    {x₀ : Fin n → ℝ} (hx : ∀ i, x₀ i ∈ Set.Icc (-1 : ℝ) 1) (K : ℕ) :
    dist ((fun x i => roundQ115 (F x i))^[K] x₀) (F^[K] x₀) ≤ (2 : ℝ)⁻¹ ^ 15 / (1 - q) := by
  refine rounding_error_uniform_on (U := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1})
    (G := fun x i => roundQ115 (F x i)) hq hq1 hFU (fun x _ i => roundQ115_mem _) hF (fun x hxU => ?_) hx K
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact abs_roundQ115_sub_le (hFU hxU i)

end LlgEwald
