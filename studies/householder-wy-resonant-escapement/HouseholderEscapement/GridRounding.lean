import HouseholderEscapement.CrestFactor

/-!
# Rounding a product-sphere state to a uniform grid

The grid is `{n / L : n ∈ ℤ, |n| ≤ L}`, step `1 / L`, so nearest-point rounding moves each
coordinate by at most `1 / (2L)`. This gives a relative squared error of at most `k / (4L²)`,
independent of the number of blocks. Equality needs every coordinate at a midpoint, which is a
statement about sums of odd squares: it is impossible unless `4 ∣ k`.
-/

namespace HouseholderEscapement

/-- Nearest grid point, `round (L c) / L`. -/
noncomputable def gridRound (L : ℕ) (c : ℝ) : ℝ := (round (L * c) : ℝ) / L

/-- For `L ≥ 1` and `c ∈ [-1, 1]`, `gridRound L c` is a grid point in `[-1, 1]` at distance at most
`1 / (2L)`. -/
theorem gridRound_spec {L : ℕ} (hL : 1 ≤ L) {c : ℝ} (hc : |c| ≤ 1) :
    (∃ n : ℤ, |n| ≤ L ∧ gridRound L c = n / L) ∧ |gridRound L c - c| ≤ 1 / (2 * L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hr := abs_sub_round ((L : ℝ) * c)
  constructor
  · refine ⟨round ((L : ℝ) * c), ?_, rfl⟩
    have h1 : |(L : ℝ) * c| ≤ L := by
      rw [abs_mul, abs_of_pos hL']; exact mul_le_of_le_one_right hL'.le hc
    have h2 : |((round ((L : ℝ) * c) : ℤ) : ℝ)| < L + 1 := by
      have := abs_sub_abs_le_abs_sub ((round ((L : ℝ) * c) : ℤ) : ℝ) ((L : ℝ) * c)
      rw [abs_sub_comm] at this
      linarith
    have h3 : |round ((L : ℝ) * c)| < (L : ℤ) + 1 := by exact_mod_cast h2
    omega
  · have e : gridRound L c - c = -((L * c - round ((L : ℝ) * c)) / L) := by
      rw [gridRound]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hL', div_le_div_iff₀ hL' (by positivity)]
    nlinarith

/-- Coordinatewise rounding of a state. -/
noncomputable def roundState (L : ℕ) {m k : ℕ} (x : Blocks m k) : Blocks m k :=
  fun b => WithLp.toLp 2 fun j => gridRound L (x b j)

variable {m k : ℕ}

theorem roundState_error {L : ℕ} (hL : 1 ≤ L) {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1)
    (b : Fin m) (j : Fin k) : |roundState L x b j - x b j| ≤ 1 / (2 * L) :=
  (gridRound_spec hL (hx b ▸ abs_coord_le_norm (x b) j)).2

/-- Relative squared error `‖x̂ - x‖² / ‖x‖²` over all blocks. -/
noncomputable def relErr (y x : Blocks m k) : ℝ :=
  (∑ b, ‖y b - x b‖ ^ 2) / ∑ b, ‖x b‖ ^ 2

theorem relErr_le [NeZero m] {x y : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) {C : ℝ}
    (h : ∀ b, ‖y b - x b‖ ^ 2 ≤ C) : relErr y x ≤ C := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have h1 : ∑ b, ‖x b‖ ^ 2 = m := by simp [hx]
  rw [relErr, h1, div_le_iff₀ hm]
  calc ∑ b, ‖y b - x b‖ ^ 2 ≤ ∑ _b : Fin m, C := Finset.sum_le_sum fun b _ => h b
    _ = C * m := by simp [mul_comm]

/-- **Uniform-grid error on `(S^{k-1})^m`.** If every coordinate moves by at most `1/(2L)`, each
block moves by at most `√k / (2L)` and the relative squared error is at most `k / (4L²)`. -/
theorem sphere_uniform_grid_error [NeZero m] {L : ℕ} (hL : 1 ≤ L) {x y : Blocks m k}
    (hx : ∀ b, ‖x b‖ = 1) (hy : ∀ b j, |y b j - x b j| ≤ 1 / (2 * L)) :
    (∀ b, ‖y b - x b‖ ≤ √k / (2 * L)) ∧
      (∑ b, ‖y b - x b‖ ^ 2) / ∑ b, ‖x b‖ ^ 2 ≤ k / (4 * (L : ℝ) ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : ∀ b, ‖y b - x b‖ ^ 2 ≤ k / (4 * (L : ℝ) ^ 2) := fun b => by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j, (y b - x b) j ^ 2 ≤ ∑ _j : Fin k, (1 / (2 * (L : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy b j) 2
      _ = k / (4 * (L : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          norm_num
  refine ⟨fun b => ?_, relErr_le hx hsq⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_pow]
  norm_num
  exact hsq b

/-- The bounds hold for nearest-point rounding. -/
theorem roundState_grid_error [NeZero m] {L : ℕ} (hL : 1 ≤ L) {x : Blocks m k}
    (hx : ∀ b, ‖x b‖ = 1) :
    (∀ b, ‖roundState L x b - x b‖ ≤ √k / (2 * L)) ∧
      relErr (roundState L x) x ≤ k / (4 * (L : ℝ) ^ 2) :=
  sphere_uniform_grid_error hL hx (roundState_error hL hx)

/-- The midpoint next to `2n` on the side of `Y`: an odd integer at distance `1 - |Y - 2n|`. -/
theorem exists_odd_near {Y : ℝ} {n : ℤ} (h : |Y - 2 * n| ≤ 1) :
    ∃ c : ℤ, |Y - (2 * c + 1 : ℤ)| = 1 - |Y - 2 * n| := by
  rcases le_total 0 (Y - 2 * n) with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    refine ⟨n, ?_⟩
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonpos h0] at h ⊢
    refine ⟨n - 1, ?_⟩
    push_cast
    rw [abs_of_nonneg (by linarith)]
    ring

/-- **Parity gap.** If `4 ∤ k`, a unit vector never has all coordinates at grid midpoints, and the
squared rounding error stays below `k / (4L²)` by at least `1 / ((4L+1) 4L²)`. -/
theorem parity_gap {L : ℕ} (hL : 1 ≤ L) (hk : ¬ 4 ∣ k) {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ = 1) {n : Fin k → ℤ} (hn : ∀ j, |(n j : ℝ) / L - v j| ≤ 1 / (2 * L)) :
    ∑ j, ((n j : ℝ) / L - v j) ^ 2 ≤ (k - 1 / (4 * L + 1)) / (4 * (L : ℝ) ^ 2) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set Y : Fin k → ℝ := fun j => 2 * L * v j with hY
  have hYn : ∀ j, |Y j - 2 * n j| ≤ 1 := fun j => by
    have e : Y j - 2 * n j = -(2 * L * ((n j : ℝ) / L - v j)) := by
      simp only [hY]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L)]
    calc 2 * (L : ℝ) * |(n j : ℝ) / L - v j| ≤ 2 * L * (1 / (2 * L)) := by gcongr; exact hn j
      _ = 1 := by field_simp
  choose c hc using fun j => exists_odd_near (hYn j)
  set t : Fin k → ℝ := fun j => 1 - |Y j - 2 * n j| with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => sub_nonneg.mpr (hYn j)
  have ht1 : ∀ j, t j ≤ 1 := fun j => by simp [ht]
  have hYb : ∀ j, |Y j| ≤ 2 * L := fun j => by
    have := hv ▸ abs_coord_le_norm v j
    simp only [hY]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L)]
    exact mul_le_of_le_one_right (by positivity) this
  have hYs : ∑ j, Y j ^ 2 = 4 * (L : ℝ) ^ 2 := by
    have : ∑ j, v j ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
    simp only [hY, mul_pow, ← Finset.mul_sum, this]
    norm_num
  -- the odd squares cannot add up to `4L²`
  have hodd : (1 : ℝ) ≤ |∑ j, (((2 * c j + 1 : ℤ) : ℝ) ^ 2 - Y j ^ 2)| := by
    have hi : (∑ j, (2 * c j + 1) ^ 2 - 4 * (L : ℤ) ^ 2 : ℤ) ≠ 0 := by
      intro h0
      have e : (∑ j, (2 * c j + 1) ^ 2 : ℤ) = 4 * (∑ j, (c j ^ 2 + c j)) + k := by
        rw [Finset.mul_sum, show (k : ℤ) = ∑ _j : Fin k, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e] at h0
      exact hk (by omega)
    have h1 := Int.one_le_abs hi
    have h2 : ∑ j, (((2 * c j + 1 : ℤ) : ℝ) ^ 2 - Y j ^ 2)
        = ((∑ j, (2 * c j + 1) ^ 2 - 4 * (L : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [Finset.sum_sub_distrib, hYs]; push_cast; ring
    rw [h2]
    exact_mod_cast h1
  have hT : 1 ≤ (4 * (L : ℝ) + 1) * ∑ j, t j := by
    refine hodd.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : |((2 * c j + 1 : ℤ) : ℝ) - Y j| = t j := by rw [abs_sub_comm]; exact hc j
    rw [sq_sub_sq, abs_mul, hj]
    have h3 : |((2 * c j + 1 : ℤ) : ℝ) + Y j| ≤ 4 * L + 1 := by
      have e : ((2 * c j + 1 : ℤ) : ℝ) + Y j = (((2 * c j + 1 : ℤ) : ℝ) - Y j) + 2 * Y j := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [hj, abs_mul, abs_two]
      linarith [ht1 j, hYb j]
    exact mul_le_mul_of_nonneg_right h3 (ht0 j)
  have hT' : 1 / (4 * (L : ℝ) + 1) ≤ ∑ j, t j := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have herr : ∀ j, ((n j : ℝ) / L - v j) ^ 2 ≤ (1 - t j) / (4 * (L : ℝ) ^ 2) := fun j => by
    have e : ((n j : ℝ) / L - v j) ^ 2 = (1 - t j) ^ 2 / (4 * (L : ℝ) ^ 2) := by
      simp only [ht, hY, sub_sub_cancel, sq_abs]
      field_simp
      ring
    rw [e]
    gcongr
    nlinarith [ht0 j, ht1 j]
  calc ∑ j, ((n j : ℝ) / L - v j) ^ 2 ≤ ∑ j, (1 - t j) / (4 * (L : ℝ) ^ 2) :=
        Finset.sum_le_sum fun j _ => herr j
    _ = (k - ∑ j, t j) / (4 * (L : ℝ) ^ 2) := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]; simp
    _ ≤ _ := by gcongr

/-- For `4 ∤ k` nearest-point rounding is strictly better than `k / (4L²)`. -/
theorem roundState_grid_error_parity [NeZero m] {L : ℕ} (hL : 1 ≤ L) (hk : ¬ 4 ∣ k)
    {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) :
    relErr (roundState L x) x ≤ (k - 1 / (4 * L + 1)) / (4 * (L : ℝ) ^ 2) := by
  refine relErr_le hx fun b => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact parity_gap hL hk (hx b) (n := fun j => round ((L : ℝ) * x b j)) (roundState_error hL hx b)

/-- For `k = 4` and every odd `L` the bound `k / (4L²)` is attained, by `(½, ½, ½, ½)`. -/
theorem grid_error_attained_dim_four {L : ℕ} (hL : Odd L) :
    ∃ x : Blocks 1 4, (∀ b, ‖x b‖ = 1) ∧
      relErr (roundState L x) x = (4 : ℕ) / (4 * (L : ℝ) ^ 2) := by
  obtain ⟨a, rfl⟩ := hL
  let x : Blocks 1 4 := fun _ => WithLp.toLp 2 fun _ => 1 / 2
  have hx : ∀ b, ‖x b‖ = 1 := fun b => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq]
    simp [x]
    norm_num
  have hr : round (((2 * a + 1 : ℕ) : ℝ) * (1 / 2)) = (a : ℤ) + 1 := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  refine ⟨x, hx, ?_⟩
  have ha : (0 : ℝ) < 2 * a + 1 := by positivity
  simp only [relErr, Finset.univ_unique, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    roundState, gridRound, x, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Bloch sphere at `L = 127`.** The bound is `3 / 64516`, which lies *above* `4.65 · 10⁻⁵` (and
below `4.6501 · 10⁻⁵`); the error itself is nevertheless below `4.65 · 10⁻⁵`, by the parity gap. -/
theorem bloch_grid_error_127 [NeZero m] {x : Blocks m 3} (hx : ∀ b, ‖x b‖ = 1) :
    (3 : ℝ) / (4 * 127 ^ 2) = 3 / 64516 ∧
      relErr (roundState 127 x) x ≤ 3 / 64516 ∧
      (465 / 10 ^ 7 : ℝ) < 3 / 64516 ∧ (3 / 64516 : ℝ) < 46501 / 10 ^ 9 ∧
      relErr (roundState 127 x) x < 465 / 10 ^ 7 := by
  have h := roundState_grid_error_parity (L := 127) (by norm_num) (by norm_num) hx
  refine ⟨by norm_num, h.trans (by norm_num), by norm_num, by norm_num, h.trans_lt (by norm_num)⟩

end HouseholderEscapement
