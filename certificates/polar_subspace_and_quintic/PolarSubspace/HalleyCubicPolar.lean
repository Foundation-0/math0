import PolarSubspace.QuinticOscillationBand
import PolarSubspace.OddPolySubspace

/-!
# Two cubically convergent maps

`h(x) = x (3 + x²) / (1 + 3 x²)` and `g₅(x) = (15 x - 10 x³ + 3 x⁵) / 8`.
Exact error formulas and exact difference formulas replace all calculus.
-/

namespace PolarSubspace

open Mat

/-- Absolute value by cases. -/
theorem abs_cases' (z : Rat) : (0 ≤ z ∧ z.abs = z) ∨ (z < 0 ∧ z.abs = -z) := by
  unfold Rat.abs; split <;> grind

theorem eq_div_of_mul_eq {a b D : Rat} (hD : 0 < D) (h : a * D = b) : a = b / D := by
  rw [← h]; grind

theorem pow_add' (x : Rat) (m : Nat) : ∀ n, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by grind
  | n + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, pow_add' x m n, Rat.pow_succ]; grind

/-! ## The rational map -/

/-- `h(x) = x (3 + x²) / (1 + 3 x²)`. -/
def h (x : Rat) : Rat := x * (3 + x ^ 2) / (1 + 3 * x ^ 2)

theorem den_pos (x : Rat) : 0 < 1 + 3 * x ^ 2 := by have := sq_nonneg x; grind

/-- `1 - h(x) = (1 - x)³ / (1 + 3 x²)`. -/
theorem h_error (x : Rat) : 1 - h x = (1 - x) ^ 3 / (1 + 3 * x ^ 2) := by
  have := den_pos x; unfold h; grind

/-- The exact difference formula. -/
theorem h_sub (x y : Rat) : h y - h x =
    (y - x) * (3 * (1 - x * y) ^ 2 + (x - y) ^ 2) / ((1 + 3 * x ^ 2) * (1 + 3 * y ^ 2)) := by
  have hx := den_pos x; have hy := den_pos y
  have e : ∀ z, h z * (1 + 3 * z ^ 2) = z * (3 + z ^ 2) := fun z => by
    have := den_pos z; unfold h; grind
  have hD := Rat.mul_pos hx hy
  have ex := e x; have ey := e y
  have key : (h y - h x) * ((1 + 3 * x ^ 2) * (1 + 3 * y ^ 2)) =
      (y - x) * (3 * (1 - x * y) ^ 2 + (x - y) ^ 2) := by
    have : (h y - h x) * ((1 + 3 * x ^ 2) * (1 + 3 * y ^ 2)) =
        h y * (1 + 3 * y ^ 2) * (1 + 3 * x ^ 2) - h x * (1 + 3 * x ^ 2) * (1 + 3 * y ^ 2) := by grind
    rw [this, ex, ey]; grind
  exact eq_div_of_mul_eq hD key

/-- `h` is strictly increasing on all rationals. -/
theorem h_strictMono {x y : Rat} (hxy : x < y) : h x < h y := by
  have h1 := h_sub x y
  have hD := Rat.mul_pos (den_pos x) (den_pos y)
  have h2 := Rat.mul_pos (show 0 < y - x by grind) (show 0 < y - x by grind)
  have h3 := sq_nonneg (1 - x * y)
  have h4 := div_pos (Rat.mul_pos (show 0 < y - x by grind)
    (show 0 < 3 * (1 - x * y) ^ 2 + (x - y) ^ 2 by grind)) hD
  grind

/-- `h` keeps the order in both directions. -/
theorem h_le_iff {x y : Rat} : h x ≤ h y ↔ x ≤ y := by
  constructor
  · intro hh; apply Classical.byContradiction; intro hn
    have := h_strictMono (show y < x by grind); grind
  · intro hh
    by_cases e : x = y
    · subst e; exact Rat.le_refl
    · exact Rat.le_of_lt (h_strictMono (by grind))

/-- The error is at most the cube of the previous error. -/
theorem h_cubic (x : Rat) : (1 - h x).abs ≤ (1 - x).abs ^ 3 := by
  have hp := den_pos x
  have hs := sq_nonneg x
  rw [h_error]
  rcases abs_cases' (1 - x) with h1 | h1
  · have h3 := pow_nonneg h1.1 3
    have h4 := div_nonneg h3 hp
    rcases abs_cases' ((1 - x) ^ 3 / (1 + 3 * x ^ 2)) with h2 | h2 <;> rw [h1.2, h2.2]
    · rw [div_le_iff hp]
      have := Rat.mul_nonneg h3 hs; grind
    · grind
  · have h3 := pow_nonneg (show 0 ≤ -(1 - x) by grind) 3
    have e : (1 - x) ^ 3 / (1 + 3 * x ^ 2) = -((-(1 - x)) ^ 3 / (1 + 3 * x ^ 2)) := by grind
    have h4 := div_nonneg h3 hp
    have h5 : (-(1 - x)) ^ 3 / (1 + 3 * x ^ 2) ≤ (-(1 - x)) ^ 3 := by
      rw [div_le_iff hp]; have := Rat.mul_nonneg h3 hs; grind
    rcases abs_cases' ((1 - x) ^ 3 / (1 + 3 * x ^ 2)) with h2 | h2 <;> rw [h1.2, h2.2] <;> grind

/-- For every positive `x ≠ 1` the error strictly decreases, and the side of one is kept. -/
theorem h_improves {x : Rat} (hx : 0 < x) (h1 : x ≠ 1) :
    (x < 1 → x < h x ∧ h x < 1) ∧ (1 < x → 1 < h x ∧ h x < x) := by
  have one : h 1 = 1 := by unfold h; grind
  have hp := den_pos x
  have e : (h x - x) * (1 + 3 * x ^ 2) = 2 * x * ((1 - x) * (1 + x)) := by unfold h; grind
  refine ⟨fun hlt => ⟨?_, by have := h_strictMono hlt; grind⟩,
    fun hgt => ⟨by have := h_strictMono hgt; grind, ?_⟩⟩
  · apply Classical.byContradiction; intro hn
    have a := Rat.mul_pos hx (Rat.mul_pos (show 0 < 1 - x by grind) (show 0 < 1 + x by grind))
    have b := Rat.mul_nonneg (show 0 ≤ -(h x - x) by grind) (Rat.le_of_lt hp)
    grind
  · apply Classical.byContradiction; intro hn
    have a := Rat.mul_pos hx (Rat.mul_pos (show 0 < x - 1 by grind) (show 0 < 1 + x by grind))
    have b := Rat.mul_nonneg (show 0 ≤ h x - x by grind) (Rat.le_of_lt hp)
    grind

theorem h_end_values : h (17 / 25) = 1 - 128 / 9325 ∧ h (57 / 50) = 1 + 343 / 612350 := by
  unfold h; constructor <;> grind

/-- Sharp image of the band under one step. Both ends are attained. -/
theorem h_band {x : Rat} (hx : InBand x) : 1 - 128 / 9325 ≤ h x ∧ h x ≤ 1 + 343 / 612350 := by
  rw [← h_end_values.1, ← h_end_values.2]
  exact ⟨h_le_iff.mpr hx.1, h_le_iff.mpr hx.2⟩

/-- One step from the band leaves an error below `1/72`. -/
theorem h_one_step {x : Rat} (hx : InBand x) : (1 - h x).abs < 1 / 72 := by
  have := h_band hx
  rcases abs_cases' (1 - h x) with h1 | h1 <;> rw [h1.2] <;> grind

/-- Two steps from the band leave an error below `10⁻⁶`. -/
theorem h_two_steps {x : Rat} (hx : InBand x) : (1 - h (h x)).abs < 1 / 1000000 := by
  have h1 := h_band hx
  have a := h_le_iff.mpr h1.1
  have b := h_le_iff.mpr h1.2
  have c : 1 - 1 / 1000000 < h (1 - 128 / 9325) := by unfold h; grind
  have d : h (1 + 343 / 612350) < 1 + 1 / 1000000 := by unfold h; grind
  rcases abs_cases' (1 - h (h x)) with h1 | h1 <;> rw [h1.2] <;> grind

/-- After `n + 1` steps from the band the error is at most `(1/72)^(3^n)`. -/
theorem h_iter {x : Rat} (hx : InBand x) :
    ∀ n : Nat, (1 - iter h (n + 1) x).abs ≤ (1 / 72 : Rat) ^ (3 ^ n)
  | 0 => by
      have := h_one_step hx
      show (1 - h x).abs ≤ (1 / 72 : Rat) ^ 1
      grind
  | n + 1 => by
      have ih := h_iter hx n
      have h0 : 0 ≤ (1 - iter h (n + 1) x).abs := by
        rcases abs_cases' (1 - iter h (n + 1) x) with h1 | h1 <;> grind
      have h1 := h_cubic (iter h (n + 1) x)
      have h2 := mul_le_mul h0 ih h0 ih
      have h3 := mul_le_mul (Rat.mul_nonneg h0 h0) h2 h0 ih
      have e : (1 / 72 : Rat) ^ (3 ^ (n + 1)) =
          (1 / 72 : Rat) ^ (3 ^ n) * (1 / 72 : Rat) ^ (3 ^ n) * (1 / 72 : Rat) ^ (3 ^ n) := by
        rw [← pow_add', ← pow_add']; congr 1; omega
      rw [e]
      show (1 - h (iter h (n + 1) x)).abs ≤ _
      grind

/-! ## The polynomial map -/

/-- `g₅(x) = (15/8) x - (10/8) x³ + (3/8) x⁵`. -/
def g5 (x : Rat) : Rat := 15 / 8 * x - 10 / 8 * x ^ 3 + 3 / 8 * x ^ 5

/-- `1 - g₅(x) = (1/8) (1 - x)³ (8 + 9 x + 3 x²)`. -/
theorem g5_error (x : Rat) : 1 - g5 x = 1 / 8 * (1 - x) ^ 3 * (8 + 9 * x + 3 * x ^ 2) := by
  unfold g5; grind

/-- Exact difference formula, with `m` the midpoint and `d` half the distance. -/
theorem g5_sub (m d : Rat) : g5 (m + d) - g5 (m - d) =
    15 / 4 * d * ((1 - m ^ 2 - d ^ 2 / 3) ^ 2 + 4 / 3 * (m * d) ^ 2 + 4 / 45 * (d ^ 2) ^ 2) := by
  unfold g5; grind

/-- `g₅` is strictly increasing on all rationals. -/
theorem g5_strictMono {x y : Rat} (hxy : x < y) : g5 x < g5 y := by
  have e := g5_sub ((x + y) / 2) ((y - x) / 2)
  have e1 : (x + y) / 2 + (y - x) / 2 = y := by grind
  have e2 : (x + y) / 2 - (y - x) / 2 = x := by grind
  rw [e1, e2] at e
  have hd : 0 < (y - x) / 2 := by grind
  generalize (y - x) / 2 = d at *
  generalize (x + y) / 2 = m at *
  have h1 := sq_nonneg (1 - m ^ 2 - d ^ 2 / 3)
  have h2 := sq_nonneg (m * d)
  have h3 := Rat.mul_pos hd hd
  have h4 := Rat.mul_pos h3 h3
  have h5 := Rat.mul_pos hd (show 0 < (1 - m ^ 2 - d ^ 2 / 3) ^ 2 + 4 / 3 * (m * d) ^ 2 +
    4 / 45 * (d ^ 2) ^ 2 by grind)
  grind

theorem g5_mono {x y : Rat} (hxy : x ≤ y) : g5 x ≤ g5 y := by
  by_cases e : x = y
  · subst e; exact Rat.le_refl
  · exact Rat.le_of_lt (g5_strictMono (by grind))

/-- Sharp image of the band under one step. Both ends are attained. -/
theorem g5_band {x : Rat} (hx : InBand x) :
    9145337 / 9765625 ≤ g5 x ∧ g5 x ≤ 2519001171 / 2500000000 := by
  have a : g5 (17 / 25) = 9145337 / 9765625 := by unfold g5; grind
  have b : g5 (57 / 50) = 2519001171 / 2500000000 := by unfold g5; grind
  rw [← a, ← b]; exact ⟨g5_mono hx.1, g5_mono hx.2⟩

/-- One step from the band leaves an error below `8/125`. -/
theorem g5_one_step {x : Rat} (hx : InBand x) : (1 - g5 x).abs < 8 / 125 := by
  have := g5_band hx
  rcases abs_cases' (1 - g5 x) with h1 | h1 <;> rw [h1.2] <;> grind

/-- Two steps from the band leave an error below `1/1000`. -/
theorem g5_two_steps {x : Rat} (hx : InBand x) : (1 - g5 (g5 x)).abs < 1 / 1000 := by
  have h1 := g5_band hx
  have a := g5_mono h1.1
  have b := g5_mono h1.2
  have c : 1 - 1 / 1000 < g5 (9145337 / 9765625) := by unfold g5; grind
  have d : g5 (2519001171 / 2500000000) < 1 + 1 / 1000 := by unfold g5; grind
  rcases abs_cases' (1 - g5 (g5 x)) with h1 | h1 <;> rw [h1.2] <;> grind

/-- Contraction on the band: one step reduces the error at least five times, and the new error is at
most three times the cube of the old one. -/
theorem g5_contracts {x : Rat} (hx : InBand x) :
    (1 - g5 x).abs ≤ 1 / 5 * (1 - x).abs ∧ (1 - g5 x).abs ≤ 3 * (1 - x).abs ^ 3 := by
  obtain ⟨hl, hu⟩ := hx
  have q0 : 0 ≤ (1 - x) ^ 2 := by have := sq_nonneg (1 - x); grind
  have hx2 := mul_le_mul (show 0 ≤ x by grind) hu (show 0 ≤ x by grind) hu
  have c0 : 0 ≤ 8 + 9 * x + 3 * x ^ 2 := by have := sq_nonneg x; grind
  have c1 : 8 + 9 * x + 3 * x ^ 2 ≤ 24 := by grind
  -- the factor `(1 - x)² (8 + 9 x + 3 x²) / 8` is at most `1/5`
  have hf : 1 / 8 * (1 - x) ^ 2 * (8 + 9 * x + 3 * x ^ 2) ≤ 1 / 5 := by
    by_cases h1 : x ≤ 1
    · have s1 := mul_le_mul (show 0 ≤ 1 - x by grind) (show 1 - x ≤ 8 / 25 by grind)
        (show 0 ≤ 1 - x by grind) (show 1 - x ≤ 8 / 25 by grind)
      -- `(1 - x)(8 + 9x + 3x²) = 8 + x - 6x² - 3x³` is decreasing on this range
      have s2 : (1 - x) * (8 + 9 * x + 3 * x ^ 2) ≤ 8 / 25 * (15.5072) := by
        have e : 8 / 25 * (15.5072) - (1 - x) * (8 + 9 * x + 3 * x ^ 2) =
            (x - 17 / 25) * (3 * x ^ 2 + 201 / 25 * x + 2792 / 625) := by grind
        have := Rat.mul_nonneg (show 0 ≤ x - 17 / 25 by grind)
          (show 0 ≤ 3 * x ^ 2 + 201 / 25 * x + 2792 / 625 by have := sq_nonneg x; grind)
        grind
      have s3 := mul_le_mul (show 0 ≤ 1 - x by grind) (show 1 - x ≤ 8 / 25 by grind)
        (Rat.mul_nonneg (show 0 ≤ 1 - x by grind) c0) s2
      grind
    · have s1 := mul_le_mul (show 0 ≤ x - 1 by grind) (show x - 1 ≤ 7 / 50 by grind)
        (show 0 ≤ x - 1 by grind) (show x - 1 ≤ 7 / 50 by grind)
      have s2 := mul_le_mul (Rat.mul_nonneg (show 0 ≤ x - 1 by grind) (show 0 ≤ x - 1 by grind))
        s1 c0 c1
      grind
  have f0 : 0 ≤ 1 / 8 * (1 - x) ^ 2 * (8 + 9 * x + 3 * x ^ 2) := by
    have := Rat.mul_nonneg q0 c0; grind
  have f1 : 1 / 8 * (1 - x) ^ 2 * (8 + 9 * x + 3 * x ^ 2) ≤ 3 * (1 - x) ^ 2 := by
    have := Rat.mul_nonneg q0 (show 0 ≤ 24 - (8 + 9 * x + 3 * x ^ 2) by grind); grind
  have e : 1 - g5 x = 1 / 8 * (1 - x) ^ 2 * (8 + 9 * x + 3 * x ^ 2) * (1 - x) := by
    rw [g5_error]; grind
  rw [e]
  generalize hF : 1 / 8 * (1 - x) ^ 2 * (8 + 9 * x + 3 * x ^ 2) = F at *
  generalize 1 - x = z at *
  have ha : (F * z).abs = F * z.abs := by
    rcases abs_cases' z with hz | hz
    · have := Rat.mul_nonneg f0 hz.1
      rcases abs_cases' (F * z) with h | h <;> rw [hz.2, h.2] <;> grind
    · have := Rat.mul_nonneg f0 (show 0 ≤ -z by grind)
      rcases abs_cases' (F * z) with h | h <;> rw [hz.2, h.2] <;> grind
  have hz0 : 0 ≤ z.abs := by rcases abs_cases' z with h | h <;> grind
  have hz2 : z.abs * z.abs = z ^ 2 := by rcases abs_cases' z with h | h <;> rw [h.2] <;> grind
  rw [ha]
  have a1 := Rat.mul_nonneg (show 0 ≤ 1 / 5 - F by grind) hz0
  have a2 := Rat.mul_nonneg (show 0 ≤ 3 * z ^ 2 - F by grind) hz0
  refine ⟨by grind, ?_⟩
  have : z.abs ^ 3 = z.abs * z.abs * z.abs := by grind
  rw [this, hz2]; grind

/-! ## Back to matrices -/

theorem oddScalar_three (a b c x : Rat) :
    oddScalar [a, b, c] x = a * x + b * x ^ 3 + c * x ^ 5 := by
  have : oddScalar [a, b, c] x = a * x ^ 1 + (b * x ^ 3 + (c * x ^ 5 + 0)) := rfl
  rw [this]; grind

/-- The matrix polynomial with the coefficients of `f` applies `f` to each singular value. -/
theorem matrix_f {m n r : Nat} {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ : Fin r → Rat) :
    oddPoly [34445 / 10000, -47750 / 10000, 20315 / 10000] (U * diag σ * Vᵀ) =
      U * diag (fun i => f (σ i)) * Vᵀ := by
  rw [oddPoly_svd _ hU hV]
  have : (fun i => oddScalar [34445 / 10000, -47750 / 10000, 20315 / 10000] (σ i)) =
      fun i => f (σ i) := by funext i; rw [oddScalar_three]; unfold f; grind
  rw [this]

/-- The matrix polynomial with the coefficients of `g₅` applies `g₅` to each singular value. -/
theorem matrix_g5 {m n r : Nat} {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ : Fin r → Rat) :
    oddPoly [15 / 8, -10 / 8, 3 / 8] (U * diag σ * Vᵀ) = U * diag (fun i => g5 (σ i)) * Vᵀ := by
  rw [oddPoly_svd _ hU hV]
  have : (fun i => oddScalar [15 / 8, -10 / 8, 3 / 8] (σ i)) = fun i => g5 (σ i) := by
    funext i; rw [oddScalar_three]; unfold g5; grind
  rw [this]

/-- If the singular values lie in the band, one matrix step of `g₅` brings the matrix within
`(8/125)² r` of its polar factor in squared Frobenius distance. -/
theorem matrix_g5_near_polar {m n r : Nat} {U : Mat m r} {V : Mat n r} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {σ : Fin r → Rat} (hσ : ∀ i, InBand (σ i)) {Q : Mat m n}
    (hQ : IsPolar (U * diag σ * Vᵀ) Q) :
    frob (Q - oddPoly [15 / 8, -10 / 8, 3 / 8] (U * diag σ * Vᵀ))
      (Q - oddPoly [15 / 8, -10 / 8, 3 / 8] (U * diag σ * Vᵀ)) ≤ (8 / 125) ^ 2 * r := by
  rw [matrix_g5 hU hV, hQ.unique (isPolar_svd hU hV fun i => by have := (hσ i).1; grind),
    ← mul_diag_one, ← Mat.sub_mul, ← Mat.mul_sub]
  have e : diag (fun _ : Fin r => 1) - diag (fun i => g5 (σ i)) = diag fun i => 1 - g5 (σ i) := by
    apply ext; intro i j; simp only [sub_apply, diag_apply]; split <;> grind
  rw [e, frob_svd hU hV]
  have h1 := sum_nonneg (fun i => (8 / 125) ^ 2 - (1 - g5 (σ i)) * (1 - g5 (σ i))) (fun i => by
    have h2 := g5_one_step (hσ i)
    have h0 : 0 ≤ (1 - g5 (σ i)).abs := by rcases abs_cases' (1 - g5 (σ i)) with h | h <;> grind
    have h3 := mul_le_mul h0 (Rat.le_of_lt h2) h0 (Rat.le_of_lt h2)
    have h4 : (1 - g5 (σ i)).abs * (1 - g5 (σ i)).abs = (1 - g5 (σ i)) * (1 - g5 (σ i)) := by
      rcases abs_cases' (1 - g5 (σ i)) with h | h <;> rw [h.2] <;> grind
    grind)
  rw [sum_sub, sum_const] at h1; grind

end PolarSubspace
