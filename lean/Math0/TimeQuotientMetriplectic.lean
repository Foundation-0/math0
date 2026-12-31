import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Reversal, linear modes and dissipative phase transport

The Euclidean plane is ℂ. The coordinate identities and the square-weight
optimization work over any linearly ordered field, in particular ℚ.
The kick bounds are adversarial and use a fixed step with additive errors.
-/

set_option autoImplicit false
noncomputable section
namespace Math0.TimeQuotientMetriplectic

section Reversal

variable {X Y : Type*}

/-- Undoing the microscopic step works before every observation. -/
theorem quotient_roundtrip (U : X ≃ X) (π : X → Y) :
    π ∘ U.symm ∘ U = π := by
  funext x
  simp

theorem no_decoder (π : X → Y) (h : ¬ Function.Injective π) :
    ¬ ∃ d : Y → X, Function.LeftInverse d π := by
  rintro ⟨d, hd⟩
  exact h hd.injective

/-- FiberUnidentifiability.factorization specialized to the next observation. -/
theorem macro_closure [Nonempty Y] (U : X ≃ X) (π : X → Y) :
    (∀ x y, π x = π y → π (U x) = π (U y)) ↔ ∃ f : Y → Y, π ∘ U = f ∘ π :=
  Function.factorsThrough_iff (π ∘ U)

/-- A physical reversing involution is extra structure beyond invertibility. -/
theorem reverse_edge (U : X ≃ X) (θ : X → X) (hi : Function.Involutive θ)
    (hr : ∀ x, θ (U (θ x)) = U.symm x) (x : X) :
    U (θ (U x)) = θ x := by
  calc
    _ = θ (θ (U (θ (U x)))) := (hi _).symm
    _ = θ x := by rw [hr, U.symm_apply_apply]

/-- A globally nondecreasing, reversal-even macro observable must be conserved. -/
theorem loschmidt (U : X ≃ X) (θ : X → X) (hi : Function.Involutive θ)
    (hr : ∀ x, θ (U (θ x)) = U.symm x) (π : X → Y) (S : Y → ℝ)
    (he : ∀ x, S (π (θ x)) = S (π x))
    (hm : ∀ x, S (π x) ≤ S (π (U x))) (x : X) :
    S (π (U x)) = S (π x) := by
  have h := hm (θ (U x))
  rw [reverse_edge U θ hi hr x, he, he] at h
  exact le_antisymm h (hm x)

end Reversal

section Modes

def disc (a b c d : ℝ) := (a + d) ^ 2 - 4 * (a * d - b * c)

theorem gradient_discriminant (a b d : ℝ) :
    disc a b b d = (a - d) ^ 2 + 4 * b ^ 2 ∧ 0 ≤ disc a b b d := by
  have h : disc a b b d = (a - d) ^ 2 + 4 * b ^ 2 := by unfold disc; ring
  exact ⟨h, h.symm ▸ (by positivity : 0 ≤ (a - d) ^ 2 + 4 * b ^ 2)⟩

/-- The spectrum of the complexified negative gradient, in every finite dimension. -/
theorem gradient_real_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.IsSymm) (z : ℂ)
    (hz : z ∈ spectrum ℂ (-(G.map Complex.ofReal))) : z.im = 0 := by
  have h : (-(G.map Complex.ofReal)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [hG.apply i j]
  rw [h.spectrum_eq_image_range] at hz
  obtain ⟨r, _, rfl⟩ := hz
  exact Complex.ofReal_im r

theorem skew_discriminant (a w : ℝ) :
    disc (-a) (-w) w (-a) = -4 * w ^ 2 ∧
    (disc (-a) (-w) w (-a) < 0 ↔ w ≠ 0) := by
  have h : disc (-a) (-w) w (-a) = -4 * w ^ 2 := by unfold disc; ring
  rw [h]
  exact ⟨rfl, fun hneg hw => by simp [hw] at hneg,
    fun hw => mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hw)⟩

/-- Unequal diagonal damping gives a different threshold. -/
theorem anisotropic_threshold (a b d w : ℝ) :
    disc (-a) (-b - w) (-b + w) (-d) < 0 ↔
    (a - d) ^ 2 + 4 * b ^ 2 < 4 * w ^ 2 := by
  unfold disc
  constructor <;> intro h <;> linarith

def rate (a w : ℝ) : ℂ := ⟨-a, w⟩

theorem generator_coordinates (a w : ℝ) (z : ℂ) :
    rate a w * z = ⟨-a * z.re - w * z.im, w * z.re - a * z.im⟩ := by
  apply Complex.ext <;> simp [rate]
  ring

theorem generator_norm_sq (a w : ℝ) (z : ℂ) :
    ‖rate a w * z‖ ^ 2 = (a ^ 2 + w ^ 2) * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [rate]
  ring

theorem generator_strict_iff (a w : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ‖rate a w * z‖ ^ 2 < ‖z‖ ^ 2 ↔ a ^ 2 + w ^ 2 < 1 := by
  rw [generator_norm_sq, mul_lt_iff_lt_one_left (by positivity : 0 < ‖z‖ ^ 2)]

theorem flow_norm (a w s : ℝ) (z : ℂ) :
    ‖Complex.exp (s * rate a w) * z‖ = Real.exp (-a * s) * ‖z‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp [rate, mul_comm]

theorem flow_strict {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (w : ℝ)
    {z : ℂ} (hz : z ≠ 0) : ‖Complex.exp (s * rate a w) * z‖ < ‖z‖ := by
  rw [flow_norm]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hz)
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hs))

end Modes

section Spin

open Matrix

def llg (m H : Fin 3 → ℝ) (γ α : ℝ) :=
  (-γ) • (m ⨯₃ H) - α • (m ⨯₃ (m ⨯₃ H))

theorem llg_split (m H : Fin 3 → ℝ) (γ α : ℝ) (hm : m ⬝ᵥ m = 1) :
    llg m H γ α = (-γ) • (m ⨯₃ H) + α • (H - (m ⬝ᵥ H) • m) := by
  rw [llg, cross_cross_eq_smul_sub_smul', hm, one_smul, ← neg_sub H,
    smul_neg, sub_neg_eq_add]

theorem llg_tangent (m H : Fin 3 → ℝ) (γ α : ℝ) :
    m ⬝ᵥ llg m H γ α = 0 := by
  simp [llg, dotProduct_sub, dotProduct_smul, dot_self_cross]

/-- Directional derivative of the energy when H is its negative gradient. -/
theorem llg_energy (m H : Fin 3 → ℝ) (γ α : ℝ) :
    -(H ⬝ᵥ llg m H γ α) = -α * ((m ⨯₃ H) ⬝ᵥ (m ⨯₃ H)) := by
  rw [llg, dotProduct_sub, dotProduct_smul, dotProduct_smul, dot_cross_self,
    cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul,
    dotProduct_smul, cross_dot_cross]
  simp only [smul_eq_mul]
  ring

end Spin


section Coordinates

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def turn (t c : K) (z : K × K) : K × K :=
  (c * ((1 - t ^ 2) * z.1 - 2 * t * z.2) / (1 + t ^ 2),
   c * (2 * t * z.1 + (1 - t ^ 2) * z.2) / (1 + t ^ 2))

def radiusSq (z : K × K) := z.1 ^ 2 + z.2 ^ 2

theorem turn_radius (t c : K) (z : K × K) :
    radiusSq (turn t c z) = c ^ 2 * radiusSq z := by
  unfold radiusSq turn
  dsimp
  have hd : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

theorem turn_many (t c : K) (z : K × K) (k : ℕ) :
    radiusSq ((turn t c)^[k] z) = (c ^ k) ^ 2 * radiusSq z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', turn_radius, ih, pow_succ]
    ring

/-- The phase-sensitive penalty paid even when the radial part is fixed. -/
theorem residual_split (t c : K) (z : K × K) :
    radiusSq (turn t c z - z) =
      ((1 - c) ^ 2 + 4 * c * t ^ 2 / (1 + t ^ 2)) * radiusSq z := by
  simp only [radiusSq, turn, Prod.fst_sub, Prod.snd_sub]
  have hd : 0 < 1 + t ^ 2 := by positivity
  field_simp
  ring

end Coordinates

section Transport

def phase (t : ℝ) : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
def step (t c : ℝ) (z : ℂ) := (c : ℂ) * phase t * z

theorem step_coordinates (t c : ℝ) (z : ℂ) :
    ((step t c z).re, (step t c z).im) = turn t c (z.re, z.im) := by
  apply Prod.ext <;> simp [step, phase, turn] <;> ring

theorem phase_angle (t : ℝ) :
    phase t = Complex.exp (↑(2 * Real.arctan t) * Complex.I) := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    rw [← div_eq_iff (Real.cos_arctan_pos t).ne', ← Real.tan_eq_sin_div_cos,
      Real.tan_arctan]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_sq_arctan]
    unfold phase
    dsimp
    field_simp
    ring
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, hs]
    change 2 * t / (1 + t ^ 2) = _
    rw [show 2 * (t * Real.cos (Real.arctan t)) * Real.cos (Real.arctan t) =
      2 * t * Real.cos (Real.arctan t) ^ 2 by ring, Real.cos_sq_arctan]
    ring

theorem phase_unit (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase_angle, Complex.norm_exp_ofReal_mul_I]

theorem phase_nonreal {t : ℝ} (ht : t ≠ 0) : (phase t).im ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)

theorem gradient_step (c : ℝ) (z : ℂ) : step 0 c z = (c : ℂ) * z := by
  simp [step, phase_angle]

theorem step_norm (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖step t c z‖ = c * ‖z‖ := by
  rw [step, norm_mul, norm_mul, phase_unit, Complex.norm_of_nonneg hc, mul_one]

theorem iterate_phase (t c : ℝ) (z : ℂ) (k : ℕ) :
    (step t c)^[k] z = (c : ℂ) ^ k * phase t ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step, pow_succ, pow_succ]
    ring

theorem iterate_norm (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) (k : ℕ) :
    ‖(step t c)^[k] z‖ = c ^ k * ‖z‖ := by
  rw [iterate_phase, norm_mul, norm_mul, norm_pow, norm_pow, phase_unit,
    Complex.norm_of_nonneg hc, one_pow, mul_one]

theorem symplectic_retention (t : ℝ) (z : ℂ) (k : ℕ) :
    ‖(step t 1)^[k] z‖ = ‖z‖ := by
  simp [iterate_norm t zero_le_one]

theorem kick_decay (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (h1 : c < 1) (z : ℂ) :
    Filter.Tendsto (fun k : ℕ => ‖(step t c)^[k] z‖) Filter.atTop (nhds 0) := by
  simp only [iterate_norm t hc]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc h1).mul_const ‖z‖

/-- A single shared plane cannot preferentially attenuate an unlabelled kick. -/
theorem common_retention (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (x e : ℂ) (k : ℕ) :
    ‖(step t c)^[k] (x + e) - (step t c)^[k] x‖ * ‖x‖ =
      ‖(step t c)^[k] x‖ * ‖e‖ := by
  have he : (step t c)^[k] (x + e) - (step t c)^[k] x = (step t c)^[k] e := by
    simp only [iterate_phase]
    ring
  rw [he, iterate_norm t hc, iterate_norm t hc]
  ring

end Transport


section Kicks

def gain (c : ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, c ^ j

theorem gain_succ (c : ℝ) (k : ℕ) : gain c (k+1) = c * gain c k + 1 :=
  geom_sum_succ

theorem gain_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ gain c k :=
  Finset.sum_nonneg (fun j _ => pow_nonneg hc j)

theorem gain_identity (c : ℝ) (k : ℕ) : (1 - c) * gain c k = 1 - c ^ k := by
  unfold gain
  linarith [mul_geom_sum c k]

theorem gain_strict {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (1 - c) * gain c k < 1 := by
  rw [gain_identity]
  exact sub_lt_self _ (pow_pos hc k)

theorem gain_one (k : ℕ) : gain 1 k = k := by simp [gain]

/-- Post-step additive errors. No randomness or independence assumption. -/
def kicked (t c : ℝ) (z : ℂ) (δ : ℕ → ℂ) : ℕ → ℂ
  | 0 => z
  | n+1 => step t c (kicked t c z δ n) + δ n

theorem kick_bound (t : ℝ) {c ε : ℝ} (hc : 0 ≤ c) (z : ℂ)
    (δ : ℕ → ℂ) (hδ : ∀ n, ‖δ n‖ ≤ ε) (k : ℕ) :
    ‖kicked t c z δ k‖ ≤ c ^ k * ‖z‖ + gain c k * ε := by
  induction k with
  | zero => simp [kicked, gain]
  | succ k ih =>
    rw [kicked]
    refine (norm_add_le _ _).trans ?_
    rw [step_norm t hc, gain_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih hc, hδ k]

theorem uniform_bound (t : ℝ) {c ε : ℝ} (hc : 0 ≤ c) (h1 : c < 1)
    (δ : ℕ → ℂ) (hδ : ∀ n, ‖δ n‖ ≤ ε) (k : ℕ) :
    ‖kicked t c 0 δ k‖ ≤ ε / (1 - c) := by
  have he := (norm_nonneg _).trans (hδ 0)
  have hn := mul_nonneg (pow_nonneg hc k) he
  have hb := kick_bound t hc 0 δ hδ k
  rw [norm_zero, mul_zero, zero_add] at hb
  refine hb.trans ((le_div_iff₀ (sub_pos.mpr h1)).mpr ?_)
  have heq := congrArg (fun a => a * ε) (gain_identity c k)
  linarith

/-- Fixed magnitude, with the perturbation direction tracking the rotation. -/
def aligned (t : ℝ) (v : ℂ) (n : ℕ) := phase t ^ (n+1) * v

theorem aligned_norm (t : ℝ) (v : ℂ) (n : ℕ) : ‖aligned t v n‖ = ‖v‖ := by
  simp [aligned, norm_pow, phase_unit]

theorem aligned_trajectory (t c : ℝ) (v : ℂ) (k : ℕ) :
    kicked t c 0 (aligned t v) k = (gain c k : ℂ) * phase t ^ k * v := by
  induction k with
  | zero => simp [gain, kicked]
  | succ k ih =>
    rw [kicked, ih, step, gain_succ, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, aligned, pow_succ]
    ring

theorem kick_sharp (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : ℂ) (k : ℕ) :
    ‖kicked t c 0 (aligned t v) k‖ = gain c k * ‖v‖ := by
  rw [aligned_trajectory, norm_mul, norm_mul, norm_pow, phase_unit, one_pow,
    mul_one, Complex.norm_of_nonneg (gain_nonneg hc k)]

theorem linear_worst_case (t : ℝ) (v : ℂ) (k : ℕ) :
    ‖kicked t 1 0 (aligned t v) k‖ = k * ‖v‖ := by
  rw [kick_sharp t zero_le_one, gain_one]

theorem sharp_limit (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (h1 : c < 1) (v : ℂ) :
    Filter.Tendsto (fun k => ‖kicked t c 0 (aligned t v) k‖) Filter.atTop
      (nhds (‖v‖ / (1 - c))) := by
  have h (k : ℕ) : gain c k = (1 - c ^ k) / (1 - c) := by
    rw [eq_div_iff (sub_pos.mpr h1).ne', mul_comm, gain_identity]
  simp only [kick_sharp t hc, h]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc h1).const_sub 1
  simpa only [sub_zero, div_mul_eq_mul_div, one_mul] using (ht.div_const (1 - c)).mul_const ‖v‖

theorem cancelling_pair (t : ℝ) (v : ℂ) :
    ‖-step t 1 v‖ = ‖v‖ ∧
    kicked t 1 0 (fun n => if n = 0 then v else -step t 1 v) 2 = 0 := by
  constructor
  · rw [norm_neg, step_norm t zero_le_one, one_mul]
  · simp [kicked, step]

end Kicks


section Cost

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def loss (A B c : K) := A / (1 - c) + B / c

theorem loss_excess (p q : K) {c : K} (hc : 0 < c) (h1 : c < 1) :
    loss (p ^ 2) (q ^ 2) c - (p + q) ^ 2 =
      (c * p - (1 - c) * q) ^ 2 / (c * (1 - c)) := by
  have hd := sub_pos.mpr h1
  unfold loss
  field_simp
  ring

theorem loss_lower (p q : K) {c : K} (hc : 0 < c) (h1 : c < 1) :
    (p + q) ^ 2 ≤ loss (p ^ 2) (q ^ 2) c := by
  rw [← sub_nonneg, loss_excess p q hc h1]
  exact div_nonneg (sq_nonneg _) (mul_pos hc (sub_pos.mpr h1)).le

theorem optimum_interior {p q : K} (hp : 0 < p) (hq : 0 < q) :
    0 < q / (p + q) ∧ q / (p + q) < 1 :=
  ⟨div_pos hq (add_pos hp hq), (div_lt_one (add_pos hp hq)).mpr (by linarith)⟩

theorem loss_eq_iff {p q c : K} (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (h1 : c < 1) :
    loss (p ^ 2) (q ^ 2) c = (p + q) ^ 2 ↔ c = q / (p + q) := by
  have hd := (mul_pos hc (sub_pos.mpr h1)).ne'
  rw [← sub_eq_zero, loss_excess p q hc h1, div_eq_zero_iff, or_iff_left hd,
    sq_eq_zero_iff, eq_div_iff (add_pos hp hq).ne']
  constructor <;> intro h <;> linarith

theorem loss_attained {p q : K} (hp : 0 < p) (hq : 0 < q) :
    loss (p ^ 2) (q ^ 2) (q / (p + q)) = (p + q) ^ 2 := by
  obtain ⟨h0, h1⟩ := optimum_interior hp hq
  exact (loss_eq_iff hp hq h0 h1).mpr rfl

theorem odds_window (A B : K) {c : K} (hc : 0 < c) (h1 : c < 1) :
    loss A B c = A + B + A / ((1 - c) / c) + B * ((1 - c) / c) := by
  have hd := sub_pos.mpr h1
  unfold loss
  field_simp
  ring

theorem rational_example : loss (1 : ℚ) 9 (3 / 4) = 16 := by
  norm_num [loss]

theorem rational_window {c : ℚ} (hc : 0 < c) (h1 : c < 1) :
    loss 1 9 c ≤ 20 ↔ 1 / 2 ≤ c ∧ c ≤ 9 / 10 := by
  have hd := sub_pos.mpr h1
  have h : c * (1 - c) * (loss 1 9 c - 20) =
      20 * (c - 1 / 2) * (c - 9 / 10) := by
    unfold loss
    field_simp
    ring
  have hs (x : ℚ) : x ≤ 0 ↔ c * (1 - c) * x ≤ 0 := by
    rw [← mul_le_mul_iff_right₀ (mul_pos hc hd), mul_zero]
  rw [← sub_nonpos, hs, h, mul_nonpos_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
  · rintro ⟨hl, hr⟩
    exact Or.inl ⟨by linarith, by linarith⟩

theorem real_excess {A B c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (h1 : c < 1) :
    loss A B c - (√A + √B) ^ 2 =
      (c * √A - (1 - c) * √B) ^ 2 / (c * (1 - c)) := by
  simpa only [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] using
    loss_excess (√A) (√B) hc h1

theorem real_optimum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let u := √B / (√A + √B)
    0 < u ∧ u < 1 ∧ loss A B u = (√A + √B) ^ 2 ∧
    ∀ c : ℝ, 0 < c → c < 1 → (√A + √B) ^ 2 ≤ loss A B c ∧
      (loss A B c = (√A + √B) ^ 2 ↔ c = u) := by
  have hp := Real.sqrt_pos_of_pos hA
  have hq := Real.sqrt_pos_of_pos hB
  obtain ⟨h0, h1⟩ := optimum_interior hp hq
  refine ⟨h0, h1, ?_, ?_⟩
  · simpa only [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] using loss_attained hp hq
  · intro c hc hlt
    simpa only [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] using
      And.intro (loss_lower (√A) (√B) hc hlt) (loss_eq_iff hp hq hc hlt)

end Cost

end Math0.TimeQuotientMetriplectic
