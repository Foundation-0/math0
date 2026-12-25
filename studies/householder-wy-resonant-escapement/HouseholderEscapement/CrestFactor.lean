import Mathlib

/-!
# Crest factor on a product of spheres

States are `x = (x⁽¹⁾, …, x⁽ᵐ⁾)` with blocks in `ℝᵏ`; the crest factor is the largest absolute
coordinate divided by the root mean square over all `m k` coordinates.
-/

namespace HouseholderEscapement

/-- `m` blocks in `ℝᵏ`. -/
abbrev Blocks (m k : ℕ) := Fin m → EuclideanSpace ℝ (Fin k)

/-- `RMS(x) = √((1/(mk)) ∑_b ‖x⁽ᵇ⁾‖²)`. -/
noncomputable def rms {m k : ℕ} (x : Blocks m k) : ℝ :=
  √(1 / ((m : ℝ) * k) * ∑ b, ‖x b‖ ^ 2)

/-- `max_{b,j} |x⁽ᵇ⁾_j|`. -/
noncomputable def peak {m k : ℕ} (x : Blocks m k) : ℝ :=
  ⨆ q : Fin m × Fin k, |x q.1 q.2|

/-- Crest factor. -/
noncomputable def crest {m k : ℕ} (x : Blocks m k) : ℝ := peak x / rms x

variable {m k : ℕ}

theorem abs_le_peak (x : Blocks m k) (b : Fin m) (j : Fin k) : |x b j| ≤ peak x :=
  le_ciSup (f := fun q : Fin m × Fin k => |x q.1 q.2|) (Set.finite_range _).bddAbove (b, j)

/-- `peak` is an attained maximum. -/
theorem exists_abs_eq_peak [NeZero m] [NeZero k] (x : Blocks m k) :
    ∃ b j, |x b j| = peak x := by
  obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q : Fin m × Fin k => |x q.1 q.2|)
  exact ⟨q.1, q.2, hq⟩

theorem abs_coord_le_norm (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) : |v j| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v j

/-- A unit vector with a coordinate of absolute value `1` is `±eⱼ`. -/
theorem abs_coord_eq_one_iff {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) (j : Fin k) :
    |v j| = 1 ↔ v = EuclideanSpace.single j 1 ∨ v = EuclideanSpace.single j (-1) := by
  constructor
  · intro h
    have hs : ∑ i, v i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
    have hj : v j ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj] at hs
    have h0 : ∀ i, i ≠ j → v i = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).mp
        (by linarith : ∑ i ∈ Finset.univ.erase j, v i ^ 2 = 0) i (by simp [hi])
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rcases (abs_eq zero_le_one).mp h with e | e
    · left; ext i; by_cases hi : i = j
      · subst hi; simp [e]
      · simp [h0 i hi, hi]
    · right; ext i; by_cases hi : i = j
      · subst hi; simp [e]
      · simp [h0 i hi, hi]
  · rintro (rfl | rfl) <;> simp

section ProductSphere

variable [NeZero m] [NeZero k]

omit [NeZero k] in
theorem rms_of_unit_blocks {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) : rms x = 1 / √k := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h : 1 / ((m : ℝ) * k) * ∑ b, ‖x b‖ ^ 2 = 1 / k := by
    simp only [hx, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
  rw [rms, h, Real.sqrt_div zero_le_one, Real.sqrt_one]

omit [NeZero k] in
theorem crest_of_unit_blocks {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) :
    crest x = peak x * √k := by
  rw [crest, rms_of_unit_blocks hx, div_div_eq_mul_div, div_one]

theorem peak_eq_one_iff {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) :
    peak x = 1 ↔ ∃ b j, x b = EuclideanSpace.single j 1 ∨ x b = EuclideanSpace.single j (-1) := by
  have hle : peak x ≤ 1 := by
    obtain ⟨b, j, h⟩ := exists_abs_eq_peak x
    exact h ▸ hx b ▸ abs_coord_le_norm (x b) j
  constructor
  · intro h
    obtain ⟨b, j, e⟩ := exists_abs_eq_peak x
    exact ⟨b, j, (abs_coord_eq_one_iff (hx b) j).mp (e.trans h)⟩
  · rintro ⟨b, j, h⟩
    exact le_antisymm hle ((abs_coord_eq_one_iff (hx b) j).mpr h ▸ abs_le_peak x b j)

/-- **Crest factor on `(S^{k-1})^m`.** The RMS is `1/√k` for every state, every coordinate is at
most `1`, the crest factor is at most `√k`, and equality holds iff some block is `±eⱼ`. -/
theorem product_sphere_crest_bound {x : Blocks m k} (hx : ∀ b, ‖x b‖ = 1) :
    rms x = 1 / √k ∧ (∀ b j, |x b j| ≤ 1) ∧ crest x ≤ √k ∧
      (crest x = √k ↔
        ∃ b j, x b = EuclideanSpace.single j 1 ∨ x b = EuclideanSpace.single j (-1)) := by
  have hk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have h1 : ∀ b j, |x b j| ≤ 1 := fun b j => hx b ▸ abs_coord_le_norm (x b) j
  have hp : peak x ≤ 1 := by
    obtain ⟨b, j, h⟩ := exists_abs_eq_peak x
    exact h ▸ h1 b j
  refine ⟨rms_of_unit_blocks hx, h1, ?_, ?_⟩
  · rw [crest_of_unit_blocks hx]
    exact mul_le_of_le_one_left hk.le hp
  · rw [crest_of_unit_blocks hx, mul_eq_right₀ hk.ne', peak_eq_one_iff hx]

/-- Any nonzero state, blocks unconstrained: the crest factor is at most `√(mk)`. -/
theorem crest_le_sqrt_dim {x : Blocks m k} (hx : 0 < ∑ b, ‖x b‖ ^ 2) :
    crest x ≤ √((m : ℝ) * k) := by
  have hN : 0 < (m : ℝ) * k :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos k))
  have hr : 0 < rms x := Real.sqrt_pos.mpr (by positivity)
  rw [crest, div_le_iff₀ hr, rms, ← Real.sqrt_mul hN.le]
  obtain ⟨b, j, h⟩ := exists_abs_eq_peak x
  rw [← h]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
  calc |x b j| ^ 2 ≤ ‖x b‖ ^ 2 := by
        gcongr
        exact abs_coord_le_norm _ _
    _ ≤ ∑ b, ‖x b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ b)

/-- **Sharp ceilings and their ratio.** The largest crest factor is `√k` on the product of unit
spheres and `√(mk)` on the unit sphere of the full space `(ℝᵏ)ᵐ`; the ratio is `√m`. -/
theorem crest_ceiling_reduction (m k : ℕ) [NeZero m] [NeZero k] :
    IsGreatest {c | ∃ x : Blocks m k, (∀ b, ‖x b‖ = 1) ∧ crest x = c} (√k) ∧
      IsGreatest {c | ∃ x : Blocks m k, ∑ b, ‖x b‖ ^ 2 = 1 ∧ crest x = c} (√((m : ℝ) * k)) ∧
      √((m : ℝ) * k) / √k = √m := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hx : ∀ b, ‖(fun _ => EuclideanSpace.single 0 1 : Blocks m k) b‖ = 1 := fun b => by simp
    exact ⟨_, hx, (product_sphere_crest_bound hx).2.2.2.mpr ⟨0, 0, Or.inl rfl⟩⟩
  · rintro c ⟨x, hx, rfl⟩
    exact (product_sphere_crest_bound hx).2.2.1
  · let x : Blocks m k := Pi.single 0 (EuclideanSpace.single 0 1)
    have hx : ∑ b, ‖x b‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [x]
      · intro b _ hb; simp [x, hb]
      · simp
    refine ⟨x, hx, le_antisymm (crest_le_sqrt_dim (hx ▸ one_pos)) ?_⟩
    have hp : 1 ≤ peak x := by simpa [x] using abs_le_peak x 0 0
    rw [crest, rms, hx, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div,
      div_one]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hp
  · rintro c ⟨x, hx, rfl⟩
    exact crest_le_sqrt_dim (hx ▸ one_pos)
  · rw [Real.sqrt_mul hm.le, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hk).ne']

end ProductSphere

/-- The crest factor does not depend on the overall scale, so the comparison with the unit sphere
of `(ℝᵏ)ᵐ` also applies to the sphere of radius `√m`, which contains the product. -/
theorem crest_smul (x : Blocks m k) {c : ℝ} (hc : c ≠ 0) : crest (c • x) = crest x := by
  have h1 : peak (c • x) = |c| * peak x := by
    simp only [peak, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, abs_mul]
    rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
  have h2 : rms (c • x) = |c| * rms x := by
    simp only [rms, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs,
      sq_abs]
    rw [mul_left_comm, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [crest, crest, h1, h2, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- **Bloch sphere**, `k = 3`: the ceiling is `√3`, attained, with `1.732 < √3 < 1.733`. -/
theorem bloch_crest_bound {m : ℕ} [NeZero m] {x : Blocks m 3} (hx : ∀ b, ‖x b‖ = 1) :
    crest x ≤ √3 ∧
      (crest x = √3 ↔
        ∃ b j, x b = EuclideanSpace.single j 1 ∨ x b = EuclideanSpace.single j (-1)) ∧
      (1732 / 1000 : ℝ) < √3 ∧ √3 < (1733 / 1000 : ℝ) := by
  obtain ⟨-, -, h1, h2⟩ := product_sphere_crest_bound hx
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end HouseholderEscapement
