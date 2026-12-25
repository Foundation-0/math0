import Mathlib

/-!
# Family 3: causal exponential-sum ("1D Ewald") convolution

`causalConv K u t = ∑_{j=1}^{t} K j * u (t - j)`.
-/

namespace LlgEwald

open Finset

section Ring

variable {R : Type*} [CommRing R]

/-- The causal convolution `(K * u)_t = ∑_{j=1}^t K(j) u_{t-j}`. -/
def causalConv (K u : ℕ → R) (t : ℕ) : R := ∑ j ∈ Icc 1 t, K j * u (t - j)

/-- The rank-`M` exponential kernel `K_long(j) = ∑_m c_m λ_m^{j-1}`. -/
def expKernel {M : ℕ} (c lam : Fin M → R) (j : ℕ) : R := ∑ m, c m * lam m ^ (j - 1)

/-- The one-mode state: `S_0 = 0`, `S_{t+1} = λ S_t + u_t`. -/
def modeState (lam : R) (u : ℕ → R) : ℕ → R
  | 0 => 0
  | t + 1 => lam * modeState lam u t + u t

theorem sum_Icc_one_eq_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (t : ℕ) :
    ∑ j ∈ Icc 1 t, f j = ∑ i ∈ range t, f (i + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- Closed form of the one-mode state. -/
theorem modeState_eq_sum (lam : R) (u : ℕ → R) (t : ℕ) :
    modeState lam u t = ∑ j ∈ Icc 1 t, lam ^ (j - 1) * u (t - j) := by
  rw [sum_Icc_one_eq_range]
  induction t with
  | zero => simp [modeState]
  | succ t ih =>
    rw [modeState, ih, sum_range_succ', mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have h1 : i + 1 + 1 - 1 = (i + 1 - 1) + 1 := by omega
      have h2 : t + 1 - (i + 1 + 1) = t - (i + 1) := by omega
      rw [h1, h2, pow_succ]
      ring
    · simp

/-- **Theorem 3.1**: the `M`-state recurrence reproduces the exponential-kernel convolution
exactly at every time, over any commutative ring (`ℚ`, `ℝ`, `ℂ`, …), with no condition on `λ`. -/
theorem expSum_recurrence_exact {M : ℕ} (c lam : Fin M → R) (u : ℕ → R) (t : ℕ) :
    ∑ m, c m * modeState (lam m) u t = causalConv (expKernel c lam) u t := by
  simp only [causalConv, expKernel, modeState_eq_sum, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun m _ => by ring

/-- Semigroup property: `r` further steps act on the state by `λ^r` plus fresh input. -/
theorem modeState_add (lam : R) (u : ℕ → R) (t r : ℕ) :
    modeState lam u (t + r) = lam ^ r * modeState lam u t + modeState lam (fun i => u (t + i)) r := by
  induction r with
  | zero => simp [modeState]
  | succ r ih =>
    rw [← add_assoc, modeState, ih, modeState]
    ring

/-- **Hybrid evaluation**: a core supported on `j ≤ W` plus the exponential tail is computed
exactly by a length-`W` FIR sum plus the `M`-state recurrence. -/
theorem hybrid_exact {M : ℕ} (W : ℕ) {Kshort : ℕ → R} (hW : ∀ j, W < j → Kshort j = 0)
    (c lam : Fin M → R) (u : ℕ → R) (t : ℕ) :
    causalConv (fun j => Kshort j + expKernel c lam j) u t =
      ∑ j ∈ Icc 1 (min t W), Kshort j * u (t - j) + ∑ m, c m * modeState (lam m) u t := by
  rw [expSum_recurrence_exact]
  simp only [causalConv, add_mul, sum_add_distrib]
  congr 1
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · intro j hj hj'
    simp only [mem_Icc] at hj hj'
    rw [hW j (by omega), zero_mul]

end Ring

section Normed

variable {𝕜 : Type*} [NormedCommRing 𝕜]

/-- **Theorem 3.2**: the output error is at most `ε₁ B`, with `ε₁` the `ℓ¹` kernel error up to a
horizon `T ≥ t`. -/
theorem causalConv_error_le {K K' u : ℕ → 𝕜} {B : ℝ} (hu : ∀ i, ‖u i‖ ≤ B) {t T : ℕ}
    (htT : t ≤ T) :
    ‖causalConv K u t - causalConv K' u t‖ ≤ (∑ j ∈ Icc 1 T, ‖K j - K' j‖) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hu 0)
  calc ‖causalConv K u t - causalConv K' u t‖
      = ‖∑ j ∈ Icc 1 t, (K j - K' j) * u (t - j)‖ := by
        rw [causalConv, causalConv, ← sum_sub_distrib]
        exact congrArg _ (sum_congr rfl fun j _ => by ring)
    _ ≤ ∑ j ∈ Icc 1 t, ‖K j - K' j‖ * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul_le _ _).trans ?_)
        gcongr
        exact hu _
    _ ≤ ∑ j ∈ Icc 1 T, ‖K j - K' j‖ * B :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htT) fun j _ _ => by positivity
    _ = _ := by rw [sum_mul]

/-- With an exact near-field correction `Kshort = K - Klong` on `j ≤ W`, only the tail
`W < j ≤ T` contributes to the error. -/
theorem hybrid_error_le {K Klong Kshort u : ℕ → 𝕜} {W : ℕ}
    (hnear : ∀ j, j ≤ W → Kshort j = K j - Klong j) (hfar : ∀ j, W < j → Kshort j = 0)
    {B : ℝ} (hu : ∀ i, ‖u i‖ ≤ B) {t T : ℕ} (htT : t ≤ T) :
    ‖causalConv K u t - causalConv (fun j => Kshort j + Klong j) u t‖ ≤
      (∑ j ∈ Icc (W + 1) T, ‖K j - Klong j‖) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hu 0)
  refine (causalConv_error_le hu htT).trans ?_
  gcongr
  have h0 : ∀ j ∈ Icc 1 T, j ∉ Icc (W + 1) T → ‖K j - (Kshort j + Klong j)‖ = 0 := by
    intro j hj hj'
    simp only [mem_Icc] at hj hj'
    rw [hnear j (by omega)]
    simp
  rw [← sum_subset (Icc_subset_Icc_left (by omega : 1 ≤ W + 1)) h0]
  refine sum_le_sum fun j hj => ?_
  rw [hfar j (by simp only [mem_Icc] at hj; omega), zero_add]

/-- Rounding in the state recurrence: if each update is off by at most `δ`, the state error is at
most `δ ∑_{j<t} ‖λ‖ʲ`. -/
theorem modeState_rounded {lam : 𝕜} {u S : ℕ → 𝕜} {δ : ℝ} (h0 : S 0 = 0)
    (hS : ∀ t, ‖S (t + 1) - (lam * S t + u t)‖ ≤ δ) (t : ℕ) :
    ‖S t - modeState lam u t‖ ≤ δ * ∑ j ∈ range t, ‖lam‖ ^ j := by
  induction t with
  | zero => simp [h0, modeState]
  | succ t ih =>
    have h1 : S (t + 1) - modeState lam u (t + 1) =
        (S (t + 1) - (lam * S t + u t)) + lam * (S t - modeState lam u t) := by
      rw [modeState]; ring
    calc _ ≤ δ + ‖lam‖ * (δ * ∑ j ∈ range t, ‖lam‖ ^ j) := by
          rw [h1]
          refine (norm_add_le _ _).trans (add_le_add (hS t) ((norm_mul_le _ _).trans ?_))
          gcongr
      _ = _ := by
          rw [sum_range_succ', mul_add, mul_sum, mul_sum, mul_sum, add_comm]
          simp only [pow_zero, mul_one, add_left_inj]
          exact sum_congr rfl fun j _ => by ring

/-- Uniform-in-time version for a strictly decaying mode: `δ/(1-‖λ‖)`. -/
theorem modeState_rounded_uniform {lam : 𝕜} (hlam : ‖lam‖ < 1) {u S : ℕ → 𝕜} {δ : ℝ}
    (h0 : S 0 = 0) (hS : ∀ t, ‖S (t + 1) - (lam * S t + u t)‖ ≤ δ) (t : ℕ) :
    ‖S t - modeState lam u t‖ ≤ δ / (1 - ‖lam‖) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hS 0)
  have h1 : 0 < 1 - ‖lam‖ := by linarith
  refine (modeState_rounded h0 hS t).trans ?_
  rw [div_eq_mul_inv]
  gcongr
  rw [← one_div, le_div_iff₀ h1, geom_sum_mul_neg]
  linarith [pow_nonneg (norm_nonneg lam) t]

end Normed

/-! ### Sharpness, truncation, and the integral representation over `ℝ` -/

/-- The bound of Theorem 3.2 is attained: a sign-matched input of size `B` gives exactly
`ε₁(t) B`. -/
theorem causalConv_error_sharp (K K' : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (t : ℕ) :
    ∃ u : ℕ → ℝ, (∀ i, |u i| ≤ B) ∧
      causalConv K u t - causalConv K' u t = (∑ j ∈ Icc 1 t, |K j - K' j|) * B := by
  refine ⟨fun i => if 0 ≤ K (t - i) - K' (t - i) then B else -B, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp [abs_of_nonneg hB]
  · rw [causalConv, causalConv, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have h : t - (t - j) = j := by simp only [mem_Icc] at hj; omega
    simp only [h]
    split_ifs with h1
    · rw [abs_of_nonneg h1]; ring
    · rw [abs_of_neg (not_le.1 h1)]; ring

/-- Sliding-window truncation of a kernel at lag `W` has output error exactly
`B ∑_{W<j≤t} K(j)` on the constant input `B`. -/
theorem sliding_window_error (K : ℕ → ℝ) (W : ℕ) (B : ℝ) (t : ℕ) :
    causalConv K (fun _ => B) t - causalConv (fun j => if j ≤ W then K j else 0) (fun _ => B) t
      = (∑ j ∈ Icc (W + 1) t, K j) * B := by
  rw [causalConv, causalConv, ← sum_sub_distrib, sum_mul]
  symm
  rw [← sum_subset (Icc_subset_Icc_left (by omega : 1 ≤ W + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [if_neg (by simp only [mem_Icc] at hj; omega)]
    ring
  · intro j hj hj'
    simp only [mem_Icc] at hj hj'
    rw [if_pos (by omega)]
    ring

/-- For `K(j) = 1/j` the truncated tail is at least `log((T+1)/(W+1))`, hence unbounded in `T`. -/
theorem harmonic_tail_ge_log {W T : ℕ} (h : W ≤ T) :
    Real.log ((T + 1 : ℝ) / (W + 1)) ≤ ∑ j ∈ Icc (W + 1) T, (1 : ℝ) / j := by
  induction T, h using Nat.le_induction with
  | base => simp [div_self (by positivity : (W + 1 : ℝ) ≠ 0)]
  | succ T hT ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hT1 : (0 : ℝ) < T + 1 := by positivity
    have hW1 : (0 : ℝ) < W + 1 := by positivity
    have h1 : ((T + 1 : ℕ) + 1 : ℝ) / (W + 1) = (T + 1) / (W + 1) * (1 + 1 / (T + 1)) := by
      push_cast; field_simp
    have h2 : Real.log (1 + 1 / (T + 1 : ℝ)) ≤ 1 / (T + 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (T + 1))
      linarith
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith

/-- `1/j = ∫₀¹ λ^{j-1} dλ`: the kernel `1/j` is an exact continuous superposition of the causal
exponentials that a quadrature rule discretises. -/
theorem one_div_eq_integral_pow {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (0 : ℝ)..1, x ^ (j - 1) = 1 / (j : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp

end LlgEwald
