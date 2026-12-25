import HilbertBookMaster

/-!
# Tightened upper bounds and exact sharp minima for dimensions 3 through 7

This module narrows the general signed-arm upper bound from `8r + 3` to:
1. `n_min(r) ≤ max (3r) (⌊r + 4√r + 6⌋ + 1)` via a tilted symmetric orbit
   (`2r` axis arms, `r` tilted arms, and `z` orthogonal arms), giving
   `n_min(r) ≤ 3r` for all `r ≥ 10` and five new exact sharp minima
   `n_min(3) = 16`, `n_min(4) = 19`, `n_min(5) = 20`, `n_min(6) = 22`,
   and `n_min(7) = 24`.
2. `n_min(r) ≤ 8(r/3) + 3(r%3) + 5 ≤ (8/3)r + 17/3 < 3r` for all `r ≥ 19`
   (the intermediate bound `(8/3)r + 5` holds only when `3 ∣ r`),
   via a rational 8-vector 3-block with uniform column sum `37/13` paired
   with five diagonal arms.
-/
open scoped RealInnerProductSpace CatZeroCone
noncomputable section
namespace HilbertBook
open BookStar Barrier Finset

/-- Transport any valid negative-orthant row matrix on abstract finite types
into `feasibleDim r n` via `BookStar.Space`. -/
theorem feasibleDim_of_rows {α κ : Type} [Fintype α] [Fintype κ] [Inhabited κ]
    {r n : ℕ} (eα : α ≃ Fin r) (eκ : κ ≃ Fin n) (hn : 2 < n)
    (a : κ → α → ℝ) (ha : ∀ i j, a i j ≤ 0) (hb : ∀ i, (∑ j, a i j ^ 2) ≤ 1)
    (hneg : ∀ x : α → ℝ, x ≠ 0 →
      Barrier.residual (∑ j, x j ^ 2) (fun i => ∑ j, x j * a i j) < 0) :
    feasibleDim r n := by
  refine ⟨hn, Space α κ, inferInstance,
    fun i => arm a (eκ.symm i), fun x => test κ (fun j => x (eα j)),
    fun j i => a (eκ.symm i) (eα.symm j),
    fun i => unit a hb _, fun i j h => opposite a ha hb _ _ (eκ.symm.injective.ne h),
    ?_, ?_, ?_⟩
  · intro x y _ _
    rw [iso κ]
    exact eα.sum_comp (fun j => (x j - y j) ^ 2)
  · intro i x hx
    rw [linear a _ _ (fun j => hx (eα j))]
    rw [← eα.symm.sum_comp (fun j => a (eκ.symm i) j * x (eα j))]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  · intro x hx
    let y : α → ℝ := fun j => x (eα j)
    have hy : y ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa [y] using congrFun h (eα.symm j)
    have hq := hneg y hy
    have h1 : (∑ j, y j ^ 2) = ∑ j, x j ^ 2 := eα.sum_comp (fun j => x j ^ 2)
    have hrow (i : κ) : (∑ j, y j * a i j) = ∑ j, x j * a i (eα.symm j) := by
      rw [← eα.symm.sum_comp (fun j => y j * a i j)]
      exact Finset.sum_congr rfl fun j _ => by simp [y]
    have h2 : (∑ i : Fin n, (∑ j, x j * a (eκ.symm i) (eα.symm j)) ^ 2) =
        ∑ i : κ, (∑ j, y j * a i j) ^ 2 := by
      rw [← eκ.symm.sum_comp (fun i => (∑ j, y j * a i j) ^ 2)]
      exact Finset.sum_congr rfl fun i _ => by rw [hrow]
    have h3 : (∑ i : Fin n, ∑ j, x j * a (eκ.symm i) (eα.symm j)) =
        ∑ i : κ, ∑ j, y j * a i j := by
      rw [← eκ.symm.sum_comp (fun i => ∑ j, y j * a i j)]
      exact Finset.sum_congr rfl fun i _ => by rw [hrow]
    have hcard : Fintype.card κ = Fintype.card (Fin n) := Fintype.card_congr eκ
    simpa only [Barrier.residual, h1, h2, h3, hcard] using hq

section TiltedOrbit

/-- Arm index type for `2r` axis rows, `r` symmetric tilted rows, and `z` zero rows. -/
abbrev TiltedArms (r z : ℕ) := (Fin r × Fin 2) ⊕ Fin r ⊕ Fin z

def tiltedRows (r z : ℕ) (b c : ℝ) : TiltedArms r z → Fin r → ℝ
  | .inl (j, _) => fun k => if k = j then -1 else 0
  | .inr (.inl j) => fun k => if k = j then -b else -c
  | .inr (.inr _) => fun _ => 0

theorem tilted_residual_neg {r z : ℕ} {b c s δ : ℝ}
    (hr : 2 ≤ r) (hδ : 0 < δ) (hbc_diff : b - c = δ)
    (hbc_sum : b + ((r : ℝ) - 1) * c = s)
    (hcond : (r : ℝ) * (2 + s) ^ 2 < s ^ 2 * ((3 * r + z : ℕ) - 2 : ℝ))
    (x : Fin r → ℝ) (hx : x ≠ 0) :
    Barrier.residual (∑ j, x j ^ 2) (fun i : TiltedArms r z => ∑ k, x k * tiltedRows r z b c i k) < 0 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hKpos : (0 : ℝ) < ((3 * r + z : ℕ) : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (3 * r + z : ℕ) := by exact_mod_cast (by omega : 6 ≤ 3 * r + z)
    linarith
  have hP_pos : 0 < ∑ j : Fin r, x j ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have hcs : (∑ j : Fin r, x j) ^ 2 ≤ (r : ℝ) * ∑ j : Fin r, x j ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := x)
  have hrow_axis (j : Fin r) (m : Fin 2) :
      (∑ k : Fin r, x k * tiltedRows r z b c (.inl (j, m)) k) = -x j := by
    simp [tiltedRows, mul_ite]
  have hrow_tilt (j : Fin r) :
      (∑ k : Fin r, x k * tiltedRows r z b c (.inr (.inl j)) k) =
        -(δ * x j + c * ∑ k : Fin r, x k) := by
    have hterm : ∀ k : Fin r, x k * tiltedRows r z b c (.inr (.inl j)) k =
        -c * x k + if k = j then -(b - c) * x k else 0 := by
      intro k; simp only [tiltedRows]; split <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ j), hbc_diff]
    ring
  have hrow_zero (i : Fin z) :
      (∑ k : Fin r, x k * tiltedRows r z b c (.inr (.inr i)) k) = 0 := by
    simp [tiltedRows]
  have hsum_sq : (∑ i : TiltedArms r z, (∑ k : Fin r, x k * tiltedRows r z b c i k) ^ 2) =
      2 * (∑ j, x j ^ 2) + δ ^ 2 * (∑ j, x j ^ 2) +
        (2 * δ * c + (r : ℝ) * c ^ 2) * (∑ j, x j) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp_rw [hrow_axis, hrow_tilt, hrow_zero]
    have h1 : (∑ j : Fin r, ∑ _ : Fin 2, (-x j) ^ 2) = 2 * ∑ j, x j ^ 2 := by
      simp [two_mul, Finset.sum_add_distrib]
    have h2 : (∑ j : Fin r, (-(δ * x j + c * ∑ k, x k)) ^ 2) =
        δ ^ 2 * (∑ j, x j ^ 2) + (2 * δ * c + (r : ℝ) * c ^ 2) * (∑ j, x j) ^ 2 := by
      have hstep : ∀ j : Fin r, (-(δ * x j + c * ∑ k, x k)) ^ 2 =
          δ ^ 2 * x j ^ 2 + (2 * δ * c * ∑ k, x k) * x j + c ^ 2 * (∑ k, x k) ^ 2 :=
        fun j => by ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h3 : (∑ _ : Fin z, (0 : ℝ) ^ 2) = 0 := by simp
    rw [h1, h2, h3, add_zero, add_assoc]
  have hsum_lin : (∑ i : TiltedArms r z, ∑ k : Fin r, x k * tiltedRows r z b c i k) =
      -(2 + s) * ∑ j, x j := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp_rw [hrow_axis, hrow_tilt, hrow_zero]
    have h1 : (∑ j : Fin r, ∑ _ : Fin 2, -x j) = -2 * ∑ j, x j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, ← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    have h2 : (∑ j : Fin r, -(δ * x j + c * ∑ k, x k)) = -s * ∑ j, x j := by
      have hstep : ∀ j : Fin r, -(δ * x j + c * ∑ k, x k) = -δ * x j + (-c * ∑ k, x k) :=
        fun j => by ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs : δ + (r : ℝ) * c = s := by linarith [hbc_diff, hbc_sum]
      linear_combination -(∑ j : Fin r, x j) * hs
    have h3 : (∑ _ : Fin z, (0 : ℝ)) = 0 := by simp
    rw [h1, h2, h3, add_zero]
    ring
  have hcoeff : 2 * δ * c + (r : ℝ) * c ^ 2 = (s ^ 2 - δ ^ 2) / r := by
    have hs : δ + (r : ℝ) * c = s := by linarith [hbc_diff, hbc_sum]
    field_simp
    nlinarith
  have hcard : (Fintype.card (TiltedArms r z) : ℝ) = (3 * r + z : ℕ) := by
    exact_mod_cast (show Fintype.card (TiltedArms r z) = 3 * r + z by simp [TiltedArms]; omega)
  unfold Barrier.residual
  rw [hsum_sq, hsum_lin, hcoeff, hcard]
  set P := ∑ j : Fin r, x j ^ 2
  set Sx := ∑ j : Fin r, x j
  set K := ((3 * r + z : ℕ) : ℝ) - 2
  have hrew : P - (2 * P + δ ^ 2 * P + (s ^ 2 - δ ^ 2) / (r : ℝ) * Sx ^ 2) / 2 +
      (-(2 + s) * Sx) ^ 2 / (2 * K) =
      -(δ ^ 2 * ((r : ℝ) * P - Sx ^ 2) / (2 * (r : ℝ))) -
      ((s ^ 2 * K - (r : ℝ) * (2 + s) ^ 2) * Sx ^ 2) / (2 * (r : ℝ) * K) := by
    field_simp
    ring
  rw [hrew]
  have hdiff_nonneg : 0 ≤ (r : ℝ) * P - Sx ^ 2 := sub_nonneg.mpr hcs
  have hcoef_pos : 0 < s ^ 2 * K - (r : ℝ) * (2 + s) ^ 2 := sub_pos.mpr hcond
  by_cases hSx : Sx = 0
  · rw [hSx]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      sub_zero]
    exact neg_lt_zero.mpr (by positivity)
  · have h1 : 0 ≤ δ ^ 2 * ((r : ℝ) * P - Sx ^ 2) / (2 * (r : ℝ)) := by positivity
    have h2 : 0 < (s ^ 2 * K - (r : ℝ) * (2 + s) ^ 2) * Sx ^ 2 / (2 * (r : ℝ) * K) := by
      have : 0 < Sx ^ 2 := sq_pos_of_ne_zero hSx
      positivity
    linarith

/-- General tilted-orbit upper bound: any `n ≥ 3r` above `r + 4√r + 6` is feasible. -/
theorem tilted_feasible (r n : ℕ) (hr : 2 ≤ r) (hn : 3 * r ≤ n)
    (hgap : (r : ℝ) + 4 * Real.sqrt r + 6 < (n : ℝ)) : feasibleDim r n := by
  set z := n - 3 * r with hz_def
  have hz : 3 * r + z = n := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set sr := Real.sqrt r
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hrpos
  have hsr_sq : sr ^ 2 = r := Real.sq_sqrt hrpos.le
  set K : ℝ := (n : ℝ) - 2
  have hk_pos : 0 < K := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    linarith
  have hK_gt : (sr + 2) ^ 2 < K := by
    have : (sr + 2) ^ 2 = (r : ℝ) + 4 * sr + 4 := by nlinarith [hsr_sq]
    linarith
  have hsqrtK_gt : sr + 2 < Real.sqrt K := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ sr + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hK_gt
  set s0 : ℝ := 2 * sr / (Real.sqrt K - sr)
  have hdenom : 0 < Real.sqrt K - sr := by linarith
  have hs0_lt : s0 < sr := by
    rw [div_lt_iff₀ hdenom]
    nlinarith
  have hs0_pos : 0 < s0 := by positivity
  set s : ℝ := (s0 + sr) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt : s < sr := by dsimp only [s]; linarith
  have hs0_lt_s : s0 < s := by dsimp only [s]; linarith
  have hcond : (r : ℝ) * (2 + s) ^ 2 < s ^ 2 * K := by
    have h1 : 2 * sr < s * (Real.sqrt K - sr) := by
      have := (div_lt_iff₀ hdenom).mp hs0_lt_s
      linarith
    have h2 : sr * (2 + s) < s * Real.sqrt K := by linarith
    have h3 : (sr * (2 + s)) ^ 2 < (s * Real.sqrt K) ^ 2 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    rw [mul_pow, mul_pow, hsr_sq, Real.sq_sqrt hk_pos.le] at h3
    exact h3
  set δ : ℝ := min (s / 2) (Real.sqrt (((r : ℝ) - s ^ 2) / ((r : ℝ) - 1)))
  have hgap_s : 0 < (r : ℝ) - s ^ 2 := by
    have : s ^ 2 < sr ^ 2 := pow_lt_pow_left₀ hs_lt hs_pos.le (by norm_num)
    linarith
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hgap_s hrm1))
  have hδ_lt_s : δ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_sq : ((r : ℝ) - 1) * δ ^ 2 ≤ (r : ℝ) - s ^ 2 := by
    have h1 : δ ≤ Real.sqrt (((r : ℝ) - s ^ 2) / ((r : ℝ) - 1)) := min_le_right _ _
    have h2 : δ ^ 2 ≤ ((r : ℝ) - s ^ 2) / ((r : ℝ) - 1) := by
      have := pow_le_pow_left₀ hδ_pos.le h1 2
      rwa [Real.sq_sqrt (div_nonneg hgap_s.le hrm1.le)] at this
    exact (le_div_iff₀' hrm1).mp h2
  set b : ℝ := (s + ((r : ℝ) - 1) * δ) / r
  set c : ℝ := (s - δ) / r
  have hb_nonneg : 0 ≤ b := div_nonneg (by nlinarith) hrpos.le
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith) hrpos.le
  have hbc_diff : b - c = δ := by dsimp only [b, c]; field_simp; ring
  have hbc_sum : b + ((r : ℝ) - 1) * c = s := by dsimp only [b, c]; field_simp; ring
  have hbc_norm : b ^ 2 + ((r : ℝ) - 1) * c ^ 2 ≤ 1 := by
    have hid : b ^ 2 + ((r : ℝ) - 1) * c ^ 2 = (s ^ 2 + ((r : ℝ) - 1) * δ ^ 2) / r := by
      dsimp only [b, c]; field_simp; ring
    rw [hid, div_le_one hrpos]
    linarith
  have : Nonempty (TiltedArms r z) := ⟨.inl (⟨0, by omega⟩, 0)⟩
  let _ : Inhabited (TiltedArms r z) := Classical.inhabited_of_nonempty inferInstance
  have hcard : Fintype.card (TiltedArms r z) = n := by simp [TiltedArms]; omega
  let eκ : TiltedArms r z ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine feasibleDim_of_rows (Equiv.refl (Fin r)) eκ (by omega) (tiltedRows r z b c) ?_ ?_ ?_
  · rintro (⟨j, m⟩ | j | i) k <;> simp only [tiltedRows]
    · split <;> norm_num
    · split <;> linarith
    · exact le_rfl
  · rintro (⟨j, m⟩ | j | i) <;> simp only [tiltedRows]
    · simp [ite_pow]
    · have hsum : (∑ k : Fin r, (if k = j then -b else -c) ^ 2) =
          b ^ 2 + ((r : ℝ) - 1) * c ^ 2 := by
        have hsplit : ∀ k : Fin r, (if k = j then -b else -c) ^ 2 =
            c ^ 2 + if k = j then (b ^ 2 - c ^ 2) else 0 := by
          intro k; split <;> ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
        ring
      rw [hsum]
      exact hbc_norm
    · simp
  · intro x hx
    exact tilted_residual_neg hr hδ_pos hbc_diff hbc_sum (by simpa only [hz] using hcond) x hx

/-- Universal tightened upper bound: `3r` arms suffice for every `r ≥ 10`. -/
theorem feasible_three_r (r : ℕ) (hr : 10 ≤ r) : feasibleDim r (3 * r) := by
  apply tilted_feasible r (3 * r) (by omega) le_rfl
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ r by linarith)
  have hsr : (0 : ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg _
  have h3 : (3 : ℝ) < Real.sqrt r := by nlinarith
  push_cast
  nlinarith

/-- `3r + 7` arms suffice for every `r ≥ 3` (crushing `8r + 3`). -/
theorem feasible_three_r_plus_seven (r : ℕ) (hr : 3 ≤ r) : feasibleDim r (3 * r + 7) := by
  apply tilted_feasible r (3 * r + 7) (by omega) (by omega)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ r by linarith)
  have hsr : (0 : ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg _
  push_cast
  nlinarith [sq_nonneg (Real.sqrt r - 1)]

/-- Exact sharp geometric minima for dimensions 3 through 7. -/
theorem sharp_three : IsLeast {n | feasibleDim 3 n} 16 := by
  refine ⟨tilted_feasible 3 16 (by decide) (by decide) ?_, fun n hn => ?_⟩
  · push_cast
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  · have h := (feasible_lower_bounds 3 n (by decide) hn).1
    push_cast at h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h15 : (15 : ℝ) < n := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
    have : 15 < n := by exact_mod_cast h15
    omega

theorem sharp_four : IsLeast {n | feasibleDim 4 n} 19 := by
  refine ⟨tilted_feasible 4 19 (by decide) (by decide) ?_, fun n hn => ?_⟩
  · push_cast
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num)
    nlinarith [Real.sqrt_nonneg (4 : ℝ)]
  · have h := (feasible_lower_bounds 4 n (by decide) hn).1
    push_cast at h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num)
    have h18 : (18 : ℝ) < n := by nlinarith [Real.sqrt_nonneg (4 : ℝ)]
    have : 18 < n := by exact_mod_cast h18
    omega

theorem sharp_five : IsLeast {n | feasibleDim 5 n} 20 := by
  refine ⟨tilted_feasible 5 20 (by decide) (by decide) ?_, fun n hn => ?_⟩
  · push_cast
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  · have h := (feasible_lower_bounds 5 n (by decide) hn).1
    push_cast at h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have h19 : (19 : ℝ) < n := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
    have : 19 < n := by exact_mod_cast h19
    omega

theorem sharp_six : IsLeast {n | feasibleDim 6 n} 22 := by
  refine ⟨tilted_feasible 6 22 (by decide) (by decide) ?_, fun n hn => ?_⟩
  · push_cast
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    nlinarith [Real.sqrt_nonneg (6 : ℝ)]
  · have h := (feasible_lower_bounds 6 n (by decide) hn).1
    push_cast at h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    have h21 : (21 : ℝ) < n := by nlinarith [Real.sqrt_nonneg (6 : ℝ)]
    have : 21 < n := by exact_mod_cast h21
    omega

theorem sharp_seven : IsLeast {n | feasibleDim 7 n} 24 := by
  refine ⟨tilted_feasible 7 24 (by decide) (by decide) ?_, fun n hn => ?_⟩
  · push_cast
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    nlinarith [Real.sqrt_nonneg (7 : ℝ)]
  · have h := (feasible_lower_bounds 7 n (by decide) hn).1
    push_cast at h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    have h23 : (23 : ℝ) < n := by nlinarith [Real.sqrt_nonneg (7 : ℝ)]
    have : 23 < n := by exact_mod_cast h23
    omega

end TiltedOrbit

section SubThreeBlock

/-- Rational 8-row 3-block built from the (5,12,13) Pythagorean triple with uniform column sum
`37/13` and all row norms at most `1`. -/
def block3Row : Fin 8 → Fin 3 → ℝ
  | 0 => ![-1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, -1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, -1]
  | 5 => ![-(5 : ℝ)/13, 0, -(12 : ℝ)/13]
  | 6 => ![0, -(5 : ℝ)/13, -(12 : ℝ)/13]
  | 7 => ![-(6 : ℝ)/13, -(6 : ℝ)/13, 0]

theorem block3_nonpos (i : Fin 8) (j : Fin 3) : block3Row i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [block3Row]

theorem block3_box (i : Fin 8) : (∑ j : Fin 3, block3Row i j ^ 2) ≤ 1 := by
  fin_cases i <;> norm_num [block3Row, Fin.sum_univ_three]

theorem block3_lin (x : Fin 3 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 3, x j * block3Row i j) = -(37 : ℝ) / 13 * (x 0 + x 1 + x 2) := by
  simp [block3Row, Fin.sum_univ_eight, Fin.sum_univ_three]
  ring

/-- Strict excess over `2‖x‖² + (40/169)(∑ x)²` on every nonzero 3-block vector. -/
theorem block3_quad_lower (x : Fin 3 → ℝ) :
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (40 : ℝ) / 169 * (x 0 + x 1 + x 2) ^ 2 ≤
      ∑ i : Fin 8, (∑ j : Fin 3, x j * block3Row i j) ^ 2 ∧
    (x ≠ 0 → 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (40 : ℝ) / 169 * (x 0 + x 1 + x 2) ^ 2 <
      ∑ i : Fin 8, (∑ j : Fin 3, x j * block3Row i j) ^ 2) := by
  have hval : (∑ i : Fin 8, (∑ j : Fin 3, x j * block3Row i j) ^ 2) -
      (2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (40 : ℝ) / 169 * (x 0 + x 1 + x 2) ^ 2) =
      (25 * (x 0 - x 1) ^ 2 + (13 * (x 0 + x 1) + 36 * x 2) ^ 2 / 13 +
        (706 : ℝ) / 13 * x 2 ^ 2 + 4 * (x 0 + x 1 + x 2) ^ 2) / 338 := by
    simp [block3Row, Fin.sum_univ_eight, Fin.sum_univ_three]
    ring
  constructor
  · linarith [hval, sq_nonneg (x 0 - x 1), sq_nonneg (13 * (x 0 + x 1) + 36 * x 2),
      sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
  · intro hx
    by_contra hle
    have heq : 25 * (x 0 - x 1) ^ 2 + (13 * (x 0 + x 1) + 36 * x 2) ^ 2 / 13 +
        (706 : ℝ) / 13 * x 2 ^ 2 + 4 * (x 0 + x 1 + x 2) ^ 2 = 0 := by
      linarith [hval, sq_nonneg (x 0 - x 1), sq_nonneg (13 * (x 0 + x 1) + 36 * x 2),
        sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (13 * (x 0 + x 1) + 36 * x 2),
        sq_nonneg (x 0 + x 1 + x 2)]
    have h01 : x 0 - x 1 = 0 := by
      nlinarith [sq_nonneg (13 * (x 0 + x 1) + 36 * x 2), sq_nonneg (x 2),
        sq_nonneg (x 0 + x 1 + x 2)]
    have hsum : x 0 + x 1 + x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (13 * (x 0 + x 1) + 36 * x 2), sq_nonneg (x 2)]
    apply hx
    funext j
    simp only [Pi.zero_apply]
    fin_cases j <;> dsimp <;> linarith

/-- 1-block rows matching the exact column sum `37/13`. -/
def block1Val : Fin 3 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => -(11 : ℝ) / 13

abbrev BlockCoord (m t : ℕ) := (Fin m × Fin 3) ⊕ Fin t
abbrev BlockArms (m t : ℕ) := (Fin m × Fin 8) ⊕ (Fin t × Fin 3) ⊕ Fin 5

def blockMatrix (m t : ℕ) (r : ℝ) : BlockArms m t → BlockCoord m t → ℝ
  | .inl (b, i) => fun
    | .inl (b', j) => if b' = b then block3Row i j else 0
    | .inr _ => 0
  | .inr (.inl (c, i)) => fun
    | .inl _ => 0
    | .inr c' => if c' = c then block1Val i else 0
  | .inr (.inr _) => fun _ => -(1 / Real.sqrt r)

theorem block_cs {m t r : ℕ} (hmt : 3 * m + t = r) (hr : 0 < r) (x : BlockCoord m t → ℝ) :
    (∑ p : BlockCoord m t, x p) ^ 2 / (r : ℝ) ≤
      (1 : ℝ) / 3 * (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) +
      ∑ c : Fin t, x (.inr c) ^ 2 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hSx_split : (∑ p : BlockCoord m t, x p) =
      (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2)))) +
      ∑ c : Fin t, x (.inr c) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp [Fin.sum_univ_three, add_assoc]
  let w : Fin m ⊕ Fin t → ℝ := Sum.elim (fun _ => Real.sqrt 3) (fun _ => 1)
  let v : Fin m ⊕ Fin t → ℝ := Sum.elim
    (fun b => (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) / Real.sqrt 3)
    (fun c => x (.inr c))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m ⊕ Fin t)) w v
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hwv : (∑ q : Fin m ⊕ Fin t, w q * v q) = ∑ p : BlockCoord m t, x p := by
    rw [Fintype.sum_sum_type, hSx_split]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w, v, Sum.elim_inl]
      exact mul_div_cancel₀ _ h3pos.ne'
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [w, v]
  have hw2 : (∑ q : Fin m ⊕ Fin t, w q ^ 2) = r := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, h3sq, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (3 * m + t : ℝ) = r := by exact_mod_cast hmt
    linarith
  have hv2 : (∑ q : Fin m ⊕ Fin t, v q ^ 2) =
      (1 : ℝ) / 3 * (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) +
      ∑ c : Fin t, x (.inr c) ^ 2 := by
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [v, Sum.elim_inl, div_pow, h3sq]
    ring
  rw [hwv, hw2, hv2] at hcs
  exact (div_le_iff₀' hrpos).mpr hcs

theorem block_coeff_ineq {m t r : ℕ} (hmt : 3 * m + t = r) (hr : 19 ≤ r) :
    ((37 : ℝ) / 13 + 5 / Real.sqrt r) ^ 2 / (((8 * m + 3 * t + 5 : ℕ) : ℝ) - 2) ≤
      ((120 : ℝ) / 169 + 5) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  have hk_pos : (0 : ℝ) < ((8 * m + 3 * t + 5 : ℕ) : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (8 * m + 3 * t + 5 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 8 * m + 3 * t + 5)
    linarith
  have hk_ge : (8 : ℝ) / 3 * (r : ℝ) + 3 ≤ ((8 * m + 3 * t + 5 : ℕ) : ℝ) - 2 := by
    have hm_eq : ((8 * m + 3 * t + 5 : ℕ) : ℝ) = 8 * (m : ℝ) + 3 * (t : ℝ) + 5 := by push_cast; ring
    have hmt' : (r : ℝ) = 3 * (m : ℝ) + (t : ℝ) := by exact_mod_cast hmt.symm
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  rw [div_le_div_iff₀ hk_pos hrpos]
  have hlhs : ((37 : ℝ) / 13 + 5 / Real.sqrt r) ^ 2 * (r : ℝ) =
      ((37 : ℝ) / 13 * Real.sqrt r + 5) ^ 2 := by
    have hmul : ((37 : ℝ) / 13 + 5 / Real.sqrt r) * Real.sqrt r =
        (37 : ℝ) / 13 * Real.sqrt r + 5 := by
      have := hsr_pos.ne'
      field_simp
    calc
      ((37 : ℝ) / 13 + 5 / Real.sqrt r) ^ 2 * (r : ℝ)
          = ((37 : ℝ) / 13 + 5 / Real.sqrt r) ^ 2 * Real.sqrt r ^ 2 := by rw [hsr_sq]
      _ = (((37 : ℝ) / 13 + 5 / Real.sqrt r) * Real.sqrt r) ^ 2 := (mul_pow _ _ 2).symm
      _ = ((37 : ℝ) / 13 * Real.sqrt r + 5) ^ 2 := by rw [hmul]
  rw [hlhs]
  have hpoly : ((37 : ℝ) / 13 * Real.sqrt r + 5) ^ 2 ≤
      ((120 : ℝ) / 169 + 5) * ((8 : ℝ) / 3 * (r : ℝ) + 3) := by
    have hr19 : (19 : ℝ) ≤ r := by exact_mod_cast hr
    have hsr4 : (4.35 : ℝ) ≤ Real.sqrt r := by
      have : (4.35 : ℝ) ^ 2 ≤ r := by nlinarith
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.35)] at this
    nlinarith [hsr_sq]
  nlinarith

theorem block_strict_ineq {m t : ℕ} (x : BlockCoord m t → ℝ) (hx : x ≠ 0) :
    2 * (∑ p : BlockCoord m t, x p ^ 2) +
      (40 : ℝ) / 169 * (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) +
      (120 : ℝ) / 169 * (∑ c : Fin t, x (.inr c) ^ 2) <
    (∑ b : Fin m, ∑ i : Fin 8, (∑ j : Fin 3, x (.inl (b, j)) * block3Row i j) ^ 2) +
      (∑ c : Fin t, (459 : ℝ) / 169 * x (.inr c) ^ 2) := by
  have hP_split : (∑ p : BlockCoord m t, x p ^ 2) =
      (∑ b : Fin m, (x (.inl (b, 0)) ^ 2 + x (.inl (b, 1)) ^ 2 + x (.inl (b, 2)) ^ 2)) +
      ∑ c : Fin t, x (.inr c) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp [Fin.sum_univ_three, add_assoc]
  rw [hP_split]
  let f3 : Fin m → ℝ := fun b =>
    2 * (x (.inl (b, 0)) ^ 2 + x (.inl (b, 1)) ^ 2 + x (.inl (b, 2)) ^ 2) +
      (40 : ℝ) / 169 * (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2
  let g3 : Fin m → ℝ := fun b =>
    ∑ i : Fin 8, (∑ j : Fin 3, x (.inl (b, j)) * block3Row i j) ^ 2
  let f1 : Fin t → ℝ := fun c => 2 * x (.inr c) ^ 2 + (120 : ℝ) / 169 * x (.inr c) ^ 2
  let g1 : Fin t → ℝ := fun c => (459 : ℝ) / 169 * x (.inr c) ^ 2
  have h3_le : ∀ b : Fin m, f3 b ≤ g3 b := fun b =>
    (block3_quad_lower (fun j => x (.inl (b, j)))).1
  have h1_le : ∀ c : Fin t, f1 c ≤ g1 c := fun c => by
    dsimp only [f1, g1]; nlinarith [sq_nonneg (x (.inr c))]
  have h3_split : 2 * (∑ b : Fin m, (x (.inl (b, 0)) ^ 2 + x (.inl (b, 1)) ^ 2 + x (.inl (b, 2)) ^ 2)) +
      (40 : ℝ) / 169 * (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) =
      ∑ b : Fin m, f3 b := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1_split : 2 * (∑ c : Fin t, x (.inr c) ^ 2) + (120 : ℝ) / 169 * (∑ c : Fin t, x (.inr c) ^ 2) =
      ∑ c : Fin t, f1 c := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hmain : 2 * ((∑ b : Fin m, (x (.inl (b, 0)) ^ 2 + x (.inl (b, 1)) ^ 2 + x (.inl (b, 2)) ^ 2)) +
        ∑ c : Fin t, x (.inr c) ^ 2) +
      (40 : ℝ) / 169 * (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) +
      (120 : ℝ) / 169 * (∑ c : Fin t, x (.inr c) ^ 2) =
      (∑ b : Fin m, f3 b) + (∑ c : Fin t, f1 c) := by
    rw [← h3_split, ← h1_split]
    ring
  rw [hmain]
  change (∑ b : Fin m, f3 b) + (∑ c : Fin t, f1 c) < (∑ b : Fin m, g3 b) + (∑ c : Fin t, g1 c)
  obtain ⟨p0, hp0⟩ := Function.ne_iff.mp hx
  cases p0 with
  | inl bj =>
    obtain ⟨b0, j0⟩ := bj
    have hb0_ne : (fun j : Fin 3 => x (.inl (b0, j))) ≠ 0 := by
      intro h
      exact hp0 (by simpa using congrFun h j0)
    have h3_lt : (∑ b : Fin m, f3 b) < ∑ b : Fin m, g3 b :=
      Finset.sum_lt_sum (fun b _ => h3_le b)
        ⟨b0, Finset.mem_univ _, (block3_quad_lower (fun j => x (.inl (b0, j)))).2 hb0_ne⟩
    have h1_sum : (∑ c : Fin t, f1 c) ≤ ∑ c : Fin t, g1 c :=
      Finset.sum_le_sum fun c _ => h1_le c
    exact add_lt_add_of_lt_of_le h3_lt h1_sum
  | inr c0 =>
    have h3_sum : (∑ b : Fin m, f3 b) ≤ ∑ b : Fin m, g3 b :=
      Finset.sum_le_sum fun b _ => h3_le b
    have h1_lt : (∑ c : Fin t, f1 c) < ∑ c : Fin t, g1 c :=
      Finset.sum_lt_sum (fun c _ => h1_le c)
        ⟨c0, Finset.mem_univ _, by dsimp only [f1, g1]; nlinarith [sq_pos_of_ne_zero hp0]⟩
    exact add_lt_add_of_le_of_lt h3_sum h1_lt

theorem block_residual_neg {m t r : ℕ} (hmt : 3 * m + t = r) (hr : 19 ≤ r)
    (x : BlockCoord m t → ℝ) (hx : x ≠ 0) :
    Barrier.residual (∑ p, x p ^ 2) (fun i : BlockArms m t => ∑ p, x p * blockMatrix m t r i p) < 0 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  set Sx : ℝ := ∑ p : BlockCoord m t, x p
  have hSx_split : Sx = (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2)))) +
      ∑ c : Fin t, x (.inr c) := by
    rw [show Sx = ∑ p, x p from rfl, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp [Fin.sum_univ_three, add_assoc]
  have hrow3 (b : Fin m) (i : Fin 8) :
      (∑ p : BlockCoord m t, x p * blockMatrix m t r (.inl (b, i)) p) =
        ∑ j : Fin 3, x (.inl (b, j)) * block3Row i j := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [blockMatrix, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  have hrow1 (c : Fin t) (i : Fin 3) :
      (∑ p : BlockCoord m t, x p * blockMatrix m t r (.inr (.inl (c, i))) p) =
        x (.inr c) * block1Val i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [blockMatrix, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc']
    · intro h; exact absurd (Finset.mem_univ c) h
  have hrowD (d : Fin 5) :
      (∑ p : BlockCoord m t, x p * blockMatrix m t r (.inr (.inr d)) p) =
        -(1 / Real.sqrt r) * Sx := by
    simp only [blockMatrix, Sx, mul_comm (x _), ← Finset.mul_sum]
  have hsum_lin : (∑ i : BlockArms m t, ∑ p : BlockCoord m t, x p * blockMatrix m t r i p) =
      -((37 : ℝ) / 13 + 5 / Real.sqrt r) * Sx := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [hrow3, hrow1, hrowD, block3_lin]
    have h1 : (∑ c : Fin t, ∑ i : Fin 3, x (.inr c) * block1Val i) =
        -(37 : ℝ) / 13 * ∑ c : Fin t, x (.inr c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [block1Val, Fin.sum_univ_three]
      ring
    have h2 : (∑ _ : Fin 5, -(1 / Real.sqrt r) * Sx) = -(5 / Real.sqrt r) * Sx := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← Finset.mul_sum, h1, h2, hSx_split]
    ring
  have hsum_sq_eq : (∑ i : BlockArms m t, (∑ p : BlockCoord m t, x p * blockMatrix m t r i p) ^ 2) =
      (∑ b : Fin m, ∑ i : Fin 8, (∑ j : Fin 3, x (.inl (b, j)) * block3Row i j) ^ 2) +
      (∑ c : Fin t, (459 : ℝ) / 169 * x (.inr c) ^ 2) +
      (5 : ℝ) / r * Sx ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ← add_assoc]
    simp_rw [hrow3, hrow1, hrowD]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [block1Val, Fin.sum_univ_three]
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (-(1 / Real.sqrt r) * Sx) ^ 2 = (1 / (r : ℝ)) * Sx ^ 2 := by
        rw [mul_pow, neg_sq, one_div, inv_pow, hsr_sq, one_div]
      rw [this]
      ring
  have hblock_strict := block_strict_ineq x hx
  have hcs_block := block_cs hmt (by omega) x
  have hcoeff := block_coeff_ineq hmt hr
  have hcard : (Fintype.card (BlockArms m t) : ℝ) = (8 * m + 3 * t + 5 : ℕ) := by
    exact_mod_cast (show Fintype.card (BlockArms m t) = 8 * m + 3 * t + 5 by simp [BlockArms]; omega)
  unfold Barrier.residual
  rw [hsum_sq_eq, hsum_lin, hcard]
  generalize (∑ p : BlockCoord m t, x p ^ 2) = P at hblock_strict ⊢
  generalize (∑ b : Fin m, ∑ i : Fin 8, (∑ j : Fin 3, x (.inl (b, j)) * block3Row i j) ^ 2) = Q3 at hblock_strict ⊢
  generalize (∑ c : Fin t, (459 : ℝ) / 169 * x (.inr c) ^ 2) = Q1 at hblock_strict ⊢
  generalize (∑ b : Fin m, (x (.inl (b, 0)) + x (.inl (b, 1)) + x (.inl (b, 2))) ^ 2) = B3 at hblock_strict hcs_block ⊢
  generalize (∑ c : Fin t, x (.inr c) ^ 2) = B1 at hblock_strict hcs_block ⊢
  set N : ℝ := ((8 * m + 3 * t + 5 : ℕ) : ℝ)
  have h1 : 2 * P + ((120 : ℝ) / 169 + 5) / (r : ℝ) * Sx ^ 2 <
      Q3 + Q1 + (5 : ℝ) / (r : ℝ) * Sx ^ 2 := by
    have hcs' : (120 : ℝ) / 169 * (Sx ^ 2 / (r : ℝ)) ≤
        (40 : ℝ) / 169 * B3 + (120 : ℝ) / 169 * B1 := by
      linarith [mul_le_mul_of_nonneg_left hcs_block (show (0 : ℝ) ≤ 120 / 169 by norm_num)]
    have hrew : ((120 : ℝ) / 169 + 5) / (r : ℝ) * Sx ^ 2 =
        (120 : ℝ) / 169 * (Sx ^ 2 / (r : ℝ)) + (5 : ℝ) / (r : ℝ) * Sx ^ 2 := by ring
    linarith [hblock_strict, hcs', hrew]
  have h2 : (-((37 : ℝ) / 13 + 5 / Real.sqrt r) * Sx) ^ 2 / (2 * (N - 2)) ≤
      (((120 : ℝ) / 169 + 5) / (r : ℝ) * Sx ^ 2) / 2 := by
    have hN2 : N - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ ((8 * m + 3 * t + 5 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 8 * m + 3 * t + 5)
      linarith
    have hrew : (-((37 : ℝ) / 13 + 5 / Real.sqrt r) * Sx) ^ 2 / (2 * (N - 2)) =
        (((37 : ℝ) / 13 + 5 / Real.sqrt r) ^ 2 / (N - 2)) * (Sx ^ 2 / 2) := by
      field_simp [hN2]
    have hrew2 : (((120 : ℝ) / 169 + 5) / (r : ℝ) * Sx ^ 2) / 2 =
        (((120 : ℝ) / 169 + 5) / (r : ℝ)) * (Sx ^ 2 / 2) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith [h1, h2]

/-- Sub-`3r` construction: for every `r ≥ 19`, `n = 8(r/3) + 3(r%3) + 5` arms realize a strictly
negative definite Schur form on `ℝ^r`. Here `n = (8/3)r + 5 + (r%3)/3 ≤ (8/3)r + 17/3 < 3r` (the
bound `(8/3)r + 5` holds only when `3 ∣ r`; for `r%3 = 1, 2` the excess is `1/3, 2/3`). -/
theorem feasible_sub_three (r : ℕ) (hr : 19 ≤ r) :
    feasibleDim r (8 * (r / 3) + 3 * (r % 3) + 5) := by
  set m := r / 3
  set t := r % 3
  have hmt : 3 * m + t = r := by omega
  set n := 8 * m + 3 * t + 5
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  have hcard_α : Fintype.card (BlockCoord m t) = r := by simp [BlockCoord]; omega
  have hcard_κ : Fintype.card (BlockArms m t) = n := by simp [BlockArms, n]; omega
  have : Nonempty (BlockArms m t) := ⟨.inr (.inr 0)⟩
  let _ : Inhabited (BlockArms m t) := Classical.inhabited_of_nonempty inferInstance
  let eα : BlockCoord m t ≃ Fin r := Fintype.equivFinOfCardEq hcard_α
  let eκ : BlockArms m t ≃ Fin n := Fintype.equivFinOfCardEq hcard_κ
  refine feasibleDim_of_rows eα eκ (by omega) (blockMatrix m t r) ?_ ?_ (block_residual_neg hmt hr)
  · rintro (⟨b, i⟩ | ⟨c, i⟩ | d) (⟨b', j⟩ | c') <;> simp only [blockMatrix]
    · split
      · exact block3_nonpos i j
      · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · split
      · fin_cases i <;> norm_num [block1Val]
      · exact le_rfl
    · exact neg_nonpos.mpr (by positivity)
    · exact neg_nonpos.mpr (by positivity)
  · rintro (⟨b, i⟩ | ⟨c, i⟩ | d)
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [blockMatrix, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
      have h1 : (∑ b' : Fin m, ∑ j : Fin 3, (if b' = b then block3Row i j else 0) ^ 2) =
          ∑ j : Fin 3, block3Row i j ^ 2 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [h1]
      exact block3_box i
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [blockMatrix, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single c]
      · fin_cases i <;> norm_num [block1Val]
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · simp only [blockMatrix, neg_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_α]
      rw [one_div, inv_pow, hsr_sq, mul_inv_cancel₀ hrpos.ne']

end SubThreeBlock

#print axioms feasibleDim_of_rows
#print axioms tilted_residual_neg
#print axioms tilted_feasible
#print axioms feasible_three_r
#print axioms feasible_three_r_plus_seven
#print axioms sharp_three
#print axioms sharp_four
#print axioms sharp_five
#print axioms sharp_six
#print axioms sharp_seven
#print axioms block3_nonpos
#print axioms block3_box
#print axioms block3_lin
#print axioms block3_quad_lower
#print axioms block_cs
#print axioms block_coeff_ineq
#print axioms block_strict_ineq
#print axioms block_residual_neg
#print axioms feasible_sub_three
end HilbertBook
