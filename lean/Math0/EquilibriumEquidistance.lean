import Mathlib

/-!
# Equilibrium, equidistant points, and what a circle is

Real-number statements, checked with Lean 4.33.1 and the Mathlib commit pinned by `math0/lean`.

* Pillar 1: a shell is a stable equilibrium exactly when the radial force changes sign; the
  equilibrium set is the sphere of whichever norm measures distance.
* Pillar 2: equidistance gives a diamond or a square as readily as a circle; isotropy makes it round.
* Pillar 3: one start point and one repeated 3-4-5 turn give a dense, never repeating, countable
  set of equidistant points of total length zero; growing the radius alone can leave four points.
  Six repelling points on a sphere settle into an octahedron.
* Pillar 4: staircases converge to the circle as sets while their length stays `8R`, not `2πR`.

All results are classical mathematics (`N0`); this file contributes machine-checked statements.
-/

set_option autoImplicit false

open Set Real Finset

namespace Math0.EquilibriumEquidistance

/-! ## Pillar 1 and equilibrium and force reversal -/

/-- Radial energy `V(r) = a/r² − b/r`. -/
noncomputable def V (a b r : ℝ) : ℝ := a / r ^ 2 - b / r

/-- Radial force `F(r) = −V'(r) = (2a − b r)/r³`. -/
noncomputable def F (a b r : ℝ) : ℝ := (2 * a - b * r) / r ^ 3

theorem hasDerivAt_V (a b r : ℝ) (hr : r ≠ 0) : HasDerivAt (V a b) (-F a b r) r := by
  have h1 : HasDerivAt (fun r : ℝ => a / r ^ 2 - b / r)
      ((0 * r ^ 2 - a * (2 * r)) / (r ^ 2) ^ 2 - (0 * r - b * 1) / r ^ 2) r := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact ((hasDerivAt_const r a).div hp (pow_ne_zero 2 hr)).sub
      ((hasDerivAt_const r b).div (hasDerivAt_id r) hr)
  have h2 : ((0 * r ^ 2 - a * (2 * r)) / (r ^ 2) ^ 2 - (0 * r - b * 1) / r ^ 2) = -F a b r := by
    unfold F; field_simp; ring
  rw [← h2]; exact h1

/-- `V''(r*) = b⁴/(8a³)`, computed as the derivative of `V' = −F`. -/
theorem hasDerivAt_neg_F_at_min (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun r => -F a b r) (b ^ 4 / (8 * a ^ 3)) (2 * a / b) := by
  have hr : (2 * a / b) ≠ 0 := by positivity
  set r := 2 * a / b with hrdef
  have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  have hn : HasDerivAt (fun r : ℝ => 2 * a - b * r) (0 - b * 1) r :=
    (hasDerivAt_const r (2 * a)).sub ((hasDerivAt_id r).const_mul b)
  have h := (hn.div hp (pow_ne_zero 3 hr)).neg
  have e : -(((0 - b * 1) * r ^ 3 - (2 * a - b * r) * (3 * r ^ 2)) / (r ^ 3) ^ 2)
      = b ^ 4 / (8 * a ^ 3) := by
    rw [hrdef]; field_simp; ring
  rw [← e]; exact h

/-- Complete square: the energy excess over the shell value. -/
theorem V_sub_min (a b r : ℝ) (ha : a ≠ 0) (_hb : b ≠ 0) (hr : r ≠ 0) :
    V a b r - V a b (2 * a / b) = (b * r - 2 * a) ^ 2 / (4 * a * r ^ 2) := by
  unfold V; field_simp; ring

theorem V_min_le (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    V a b (2 * a / b) ≤ V a b r := by
  have h := V_sub_min a b r ha.ne' hb.ne' hr.ne'
  have : 0 ≤ (b * r - 2 * a) ^ 2 / (4 * a * r ^ 2) := by positivity
  linarith

/-- The minimiser is unique. -/
theorem V_eq_min_iff (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    V a b r = V a b (2 * a / b) ↔ r = 2 * a / b := by
  constructor
  · intro h
    have h1 := V_sub_min a b r ha.ne' hb.ne' hr.ne'
    rw [h, sub_self] at h1
    have h2 : (b * r - 2 * a) ^ 2 = 0 := by
      have hd : (4 * a * r ^ 2) ≠ 0 := by positivity
      rcases div_eq_zero_iff.1 h1.symm with h' | h'
      · exact h'
      · exact absurd h' hd
    have h3 : b * r - 2 * a = 0 := by simpa using h2
    field_simp; linarith
  · rintro rfl; rfl

theorem F_pos_iff (a b r : ℝ) (hb : 0 < b) (hr : 0 < r) : 0 < F a b r ↔ r < 2 * a / b := by
  unfold F
  rw [div_pos_iff_of_pos_right (by positivity), lt_div_iff₀ hb]
  constructor <;> intro h <;> linarith

theorem F_neg_iff (a b r : ℝ) (hb : 0 < b) (hr : 0 < r) : F a b r < 0 ↔ 2 * a / b < r := by
  have h3 : 0 < r ^ 3 := by positivity
  unfold F
  rw [div_lt_iff₀ h3, zero_mul, div_lt_iff₀ hb]
  constructor <;> intro h <;> linarith

theorem F_zero_iff (a b r : ℝ) (hb : 0 < b) (hr : 0 < r) : F a b r = 0 ↔ r = 2 * a / b := by
  unfold F
  rw [div_eq_zero_iff, eq_div_iff hb.ne']
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (by positivity)
  · intro h; left; linarith

/-- No sign competition, no shell: a force zero at a positive radius exists iff `a b > 0`. -/
theorem shell_exists_iff (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ F a b r = 0) ↔ 0 < a * b := by
  constructor
  · rintro ⟨r, hr, h⟩
    unfold F at h
    have h' : 2 * a - b * r = 0 := by
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h (by positivity)
    have ha : a = b * r / 2 := by linarith
    have hb : b ≠ 0 := by
      rintro rfl
      rcases hab with h1 | h1
      · exact h1 (by simpa using ha)
      · exact h1 rfl
    rw [ha]
    have : 0 < b * b := mul_self_pos.2 hb
    nlinarith [mul_pos this hr]
  · intro h
    have hb : b ≠ 0 := by rintro rfl; simp at h
    refine ⟨2 * a / b, ?_, ?_⟩
    · have : 2 * a / b = 2 * (a * b) / (b * b) := by field_simp
      rw [this]
      exact div_pos (by linarith) (mul_self_pos.2 hb)
    · unfold F; field_simp; ring

/-- **General equivalence.** Let `V` be differentiable near `r` with no other critical point
there. Then `r` is a strict local minimum iff the force `−V'` flips from outward to inward. -/
theorem strictMin_iff_forceReversal (W : ℝ → ℝ) (r δ : ℝ) (hδ : 0 < δ)
    (hd : ∀ x ∈ Ioo (r - δ) (r + δ), DifferentiableAt ℝ W x)
    (hne : ∀ x ∈ Ioo (r - δ) (r + δ), x ≠ r → deriv W x ≠ 0) :
    (∃ ε > 0, ∀ x, x ≠ r → |x - r| < ε → W r < W x) ↔
      ((∀ x ∈ Ioo (r - δ) r, 0 < -deriv W x) ∧ (∀ x ∈ Ioo r (r + δ), -deriv W x < 0)) := by
  have hcont : ContinuousOn W (Ioo (r - δ) (r + δ)) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have hL : Ioo (r - δ) r ⊆ Ioo (r - δ) (r + δ) := Ioo_subset_Ioo_right (by linarith)
  have hR : Ioo r (r + δ) ⊆ Ioo (r - δ) (r + δ) := Ioo_subset_Ioo_left (by linarith)
  have hL' : Ioc (r - δ) r ⊆ Ioo (r - δ) (r + δ) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hR' : Ico r (r + δ) ⊆ Ioo (r - δ) (r + δ) := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  constructor
  · rintro ⟨ε, hε, hmin⟩
    have dL := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (r - δ) r)
      (f := W) (f' := deriv W) (m := 0)
      (fun x hx => (hd x (hL hx)).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hne x (hL hx) hx.2.ne)
    have dR := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo r (r + δ))
      (f := W) (f' := deriv W) (m := 0)
      (fun x hx => (hd x (hR hx)).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hne x (hR hx) hx.1.ne')
    set η := min ε δ / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηε : η < ε := by
      have := min_le_left ε δ; linarith [hη, lt_min hε hδ]
    have hηδ : η < δ := by
      have := min_le_right ε δ; linarith [hη, lt_min hε hδ]
    constructor
    · rcases dL with h | h
      · intro x hx; linarith [h x hx]
      · exfalso
        have hm : StrictMonoOn W (Ioc (r - δ) r) :=
          strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hcont.mono hL')
            (by rw [interior_Ioc]; exact h)
        have h1 := hm (a := r - η) ⟨by linarith, by linarith⟩ (b := r) ⟨by linarith, le_refl _⟩
          (by linarith)
        have h2 := hmin (r - η) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
        linarith
    · rcases dR with h | h
      · exfalso
        have hm : StrictAntiOn W (Ico r (r + δ)) :=
          strictAntiOn_of_deriv_neg (convex_Ico _ _) (hcont.mono hR')
            (by rw [interior_Ico]; exact h)
        have h1 := hm (a := r) ⟨le_refl _, by linarith⟩ (b := r + η) ⟨by linarith, by linarith⟩
          (by linarith)
        have h2 := hmin (r + η) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
        linarith
      · intro x hx; linarith [h x hx]
  · rintro ⟨h1, h2⟩
    have hmL : StrictAntiOn W (Ioc (r - δ) r) :=
      strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hcont.mono hL')
        (by rw [interior_Ioc]; intro x hx; linarith [h1 x hx])
    have hmR : StrictMonoOn W (Ico r (r + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Ico _ _) (hcont.mono hR')
        (by rw [interior_Ico]; intro x hx; linarith [h2 x hx])
    refine ⟨δ, hδ, fun x hx hxr => ?_⟩
    rw [abs_lt] at hxr
    rcases lt_or_gt_of_ne hx with h | h
    · exact hmL ⟨by linarith, h.le⟩ ⟨by linarith, le_refl _⟩ h
    · exact hmR ⟨le_refl _, by linarith⟩ ⟨h.le, by linarith⟩ h

/-- A force reversal forces `V'(r) = 0` at the crossing. -/
theorem deriv_zero_of_forceReversal (W : ℝ → ℝ) (r δ : ℝ) (hδ : 0 < δ)
    (hd : ∀ x ∈ Ioo (r - δ) (r + δ), DifferentiableAt ℝ W x)
    (h1 : ∀ x ∈ Ioo (r - δ) r, 0 < -deriv W x) (h2 : ∀ x ∈ Ioo r (r + δ), -deriv W x < 0) :
    deriv W r = 0 := by
  have hne : ∀ x ∈ Ioo (r - δ) (r + δ), x ≠ r → deriv W x ≠ 0 := by
    intro x hx hxr
    rcases lt_or_gt_of_ne hxr with h | h
    · have : deriv W x < 0 := by linarith [h1 x ⟨hx.1, h⟩]
      exact this.ne
    · have : 0 < deriv W x := by linarith [h2 x ⟨h, hx.2⟩]
      exact this.ne'
  obtain ⟨ε, hε, hmin⟩ := (strictMin_iff_forceReversal W r δ hδ hd hne).2 ⟨h1, h2⟩
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [Metric.ball_mem_nhds r hε] with x hx
  by_cases hxr : x = r
  · rw [hxr]
  · exact (hmin x hxr (by simpa [Real.dist_eq] using hx)).le

/-- `V'' > 0` is sufficient but NOT necessary: `(r−1)⁴` is a stable well with `V''(1) = 0`. -/
theorem quartic_well_flat_second_derivative :
    (∀ x : ℝ, x ≠ 1 → ((1 : ℝ) - 1) ^ 4 < (x - 1) ^ 4) ∧
      deriv (deriv (fun x : ℝ => (x - 1) ^ 4)) 1 = 0 := by
  constructor
  · intro x hx
    have : 0 < (x - 1) ^ 4 := by
      have : x - 1 ≠ 0 := sub_ne_zero.2 hx
      positivity
    simpa using this
  · have h1 : deriv (fun x : ℝ => (x - 1) ^ 4) = fun x => 4 * (x - 1) ^ 3 := by
      funext x
      simp
    rw [h1]
    simp

/-- **The isolated-critical-point hypothesis cannot be dropped.** `x⁴(2 + sin(1/x))` has a strict
minimum at `0`, yet its force takes both signs in every interval `(0, δ)`. -/
theorem strictMin_without_forceReversal :
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ 4 * (2 + Real.sin (1 / 0)) < x ^ 4 * (2 + Real.sin (1 / x))) ∧
    ∀ δ > 0, (∃ x ∈ Ioo (0 : ℝ) δ, deriv (fun x : ℝ => x ^ 4 * (2 + Real.sin (1 / x))) x < 0) ∧
      (∃ x ∈ Ioo (0 : ℝ) δ, 0 < deriv (fun x : ℝ => x ^ 4 * (2 + Real.sin (1 / x))) x) := by
  have hder : ∀ x : ℝ, x ≠ 0 → deriv (fun x : ℝ => x ^ 4 * (2 + Real.sin (1 / x))) x
      = 4 * x ^ 3 * (2 + Real.sin (1 / x)) - x ^ 2 * Real.cos (1 / x) := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have h2 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have h3 := h2.mul (h1.sin.const_add 2)
    have h4 := h3.deriv
    refine h4.trans ?_
    field_simp
    ring
  refine ⟨fun x hx => ?_, fun δ hδ => ?_⟩
  · have h1 := Real.neg_one_le_sin (1 / x)
    have h2 : 0 < x ^ 4 := by positivity
    have : 0 < x ^ 4 * (2 + Real.sin (1 / x)) := mul_pos h2 (by linarith)
    simpa using this
  · obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 9)
    have hn1 : 1 / δ < n := (le_max_left _ _).trans_lt hn
    have hn9 : (9 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have hpi := Real.pi_gt_three
    have hsin : Real.sin (n * (2 * π)) = 0 := by
      have := Real.sin_nat_mul_pi (2 * n)
      rwa [show ((2 * n : ℕ) : ℝ) * π = n * (2 * π) by push_cast; ring] at this
    have small : ∀ y : ℝ, (n : ℝ) ≤ y → 1 / y ∈ Ioo (0 : ℝ) δ ∧ 1 / y < 1 / 9 := by
      intro y hy
      have hy0 : 0 < y := by linarith
      refine ⟨⟨by positivity, ?_⟩, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩
      rw [div_lt_iff₀ hy0]
      rw [div_lt_iff₀ hδ] at hn1
      nlinarith
    constructor
    · have hy : (n : ℝ) ≤ n * (2 * π) := by nlinarith
      obtain ⟨hm, hs⟩ := small _ hy
      refine ⟨_, hm, ?_⟩
      rw [hder _ hm.1.ne', one_div_one_div, hsin, Real.cos_nat_mul_two_pi]
      have h0 := hm.1
      nlinarith [mul_pos (mul_pos h0 h0) (by linarith : 0 < 1 - 8 * (1 / (n * (2 * π))))]
    · have hy : (n : ℝ) ≤ n * (2 * π) + π := by nlinarith
      obtain ⟨hm, _⟩ := small _ hy
      refine ⟨_, hm, ?_⟩
      have e1 : Real.sin (n * (2 * π) + π) = 0 := by
        rw [Real.sin_add_pi, hsin, neg_zero]
      have e2 : Real.cos (n * (2 * π) + π) = -1 := by
        rw [Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      rw [hder _ hm.1.ne', one_div_one_div, e1, e2]
      have h0 := hm.1
      have : 0 < (1 / (n * (2 * π) + π)) ^ 3 := by positivity
      have : 0 < (1 / (n * (2 * π) + π)) ^ 2 := by positivity
      linarith

/-- **The equilibrium set is the norm sphere and for EVERY norm.** The sign reversal fixes the
radius; the norm fixes the shape. -/
theorem equilibrium_set_eq_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    {x : E | x ≠ 0 ∧ ∀ y : E, y ≠ 0 → V a b ‖x‖ ≤ V a b ‖y‖} =
      Metric.sphere (0 : E) (2 * a / b) := by
  have hr : 0 < 2 * a / b := by positivity
  ext x
  simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy⟩ := exists_norm_eq E hr.le
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact absurd hy.symm hr.ne'
    have h1 := h y hy0
    rw [hy] at h1
    exact (V_eq_min_iff a b ‖x‖ ha hb (norm_pos_iff.2 hx)).1
      (le_antisymm h1 (V_min_le a b _ ha hb (norm_pos_iff.2 hx)))
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h; exact absurd h.symm hr.ne'
    refine ⟨hx, fun y hy => ?_⟩
    rw [h]; exact V_min_le a b _ ha hb (norm_pos_iff.2 hy)

/-! ## Pillar 2 and equidistance alone does not give roundness -/

/-- The rational rotation with half-angle tangent `t`. -/
noncomputable def rot (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - t ^ 2) / (1 + t ^ 2) * p.1 - 2 * t / (1 + t ^ 2) * p.2,
   2 * t / (1 + t ^ 2) * p.1 + (1 - t ^ 2) / (1 + t ^ 2) * p.2)

theorem l2_rot_invariant (t : ℝ) (p : ℝ × ℝ) :
    (rot t p).1 ^ 2 + (rot t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  unfold rot; field_simp; ring

/-- `t = 1/2` is the 3-4-5 rotation; it takes `(1,0)` off the `ℓ¹` unit "circle". -/
theorem l1_not_rot_invariant :
    rot (1 / 2) (1, 0) = (3 / 5, 4 / 5) ∧ |(1 : ℝ)| + |(0 : ℝ)| = 1 ∧
      |(rot (1 / 2) (1, 0)).1| + |(rot (1 / 2) (1, 0)).2| = 7 / 5 := by
  have h : rot (1 / 2) (1, 0) = (3 / 5, 4 / 5) := by unfold rot; norm_num
  refine ⟨h, by norm_num, ?_⟩
  rw [h]; norm_num [abs_of_pos]

/-- The `ℓ∞` "circle" (a square) also moves under the 3-4-5 rotation. -/
theorem linf_not_rot_invariant :
    max |(1 : ℝ)| |(0 : ℝ)| = 1 ∧
      max |(rot (1 / 2) (1, 0)).1| |(rot (1 / 2) (1, 0)).2| = 4 / 5 := by
  have h : rot (1 / 2) (1, 0) = (3 / 5, 4 / 5) := l1_not_rot_invariant.1
  refine ⟨by norm_num, ?_⟩
  rw [h]; norm_num [abs_of_pos]

/-- In the closed first quadrant the `ℓ¹` "circle" is one straight segment. -/
theorem l1_quadrant_is_segment (R x y : ℝ) (hR : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x| + |y| = R ↔ ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) * R ∧ y = s * R := by
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  constructor
  · intro h
    refine ⟨y / R, ⟨by positivity, by rw [div_le_one hR]; linarith⟩, ?_, ?_⟩
    · field_simp; linarith
    · field_simp
  · rintro ⟨s, _, rfl, rfl⟩; ring

/-- The four corners lie on both the `ℓ¹` and the `ℓ²` spheres. -/
theorem corners_shared (R : ℝ) (hR : 0 < R) :
    ∀ p ∈ ({(R, 0), (0, R), (-R, 0), (0, -R)} : Set (ℝ × ℝ)),
      |p.1| + |p.2| = R ∧ p.1 ^ 2 + p.2 ^ 2 = R ^ 2 := by
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [abs_of_pos hR]

/-- **Isotropy is what makes it round.** A positively homogeneous gauge on the plane that gives
every direction the same value is a multiple of the Euclidean norm. -/
theorem isotropic_gauge_is_euclidean (N : ℂ → ℝ)
    (hhom : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → N (r * z) = r * N z)
    (hiso : ∀ u z : ℂ, ‖u‖ = 1 → N (u * z) = N z) (z : ℂ) : N z = N 1 * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; have := hhom 0 0 le_rfl; simpa using this
  · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have h1 : z = (‖z‖ : ℝ) * (z / ‖z‖ * 1) := by field_simp
    have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div]; simp [hz]
    conv_lhs => rw [h1]
    rw [hhom _ _ (norm_nonneg z), hiso _ _ h2]; ring

/-- Lattice-crystal (Wulff) comparison for bond energy `|n₁|+|n₂|`: a `w × h` bounding box costs
`2(w+h)`, never below `4√(area)`, with equality exactly for the square. -/
theorem lattice_box_energy (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    4 * √(w * h) ≤ 2 * (w + h) ∧ (4 * √(w * h) = 2 * (w + h) ↔ w = h) := by
  have hs : √(w * h) = √w * √h := Real.sqrt_mul hw.le h
  have h1 : √w ^ 2 = w := Real.sq_sqrt hw.le
  have h2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  have key : 2 * (w + h) - 4 * √(w * h) = 2 * (√w - √h) ^ 2 := by
    rw [hs]; linear_combination (-2 : ℝ) * h1 - 2 * h2
  constructor
  · nlinarith [sq_nonneg (√w - √h)]
  · constructor
    · intro h3
      have h4 : (√w - √h) ^ 2 = 0 := by linarith
      have h5 : √w = √h := by
        have : √w - √h = 0 := by simpa using h4
        linarith
      rw [← h1, ← h2, h5]
    · rintro rfl; rw [Real.sqrt_mul_self hw.le]; ring

/-! ## Pillar 3 and equidistant points: arithmetic and energy -/

/-- No integer point at squared distance `N` when `N ≡ 3 (mod 4)` (so none for 3, 7, 15). -/
theorem no_lattice_points_three_mod_four (N x y : ℤ) (hN : N % 4 = 3) : x ^ 2 + y ^ 2 ≠ N := by
  intro h
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · left; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
    · right; obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      subst hk; ring_nf; omega
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · left; obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h; ring_nf; omega
    · right; obtain ⟨k, hk⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
      subst hk; ring_nf; omega
  omega

theorem pythagorean_family (m n : ℤ) :
    (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring

theorem pythagorean_witnesses :
    (3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ (5 : ℤ) ^ 2 + 12 ^ 2 = 13 ^ 2 := by norm_num

/-- **Refining forever can leave you with four points.** On the circles of radius `2^k` the only
lattice points are the four `ℓ¹`-diamond corners. -/
theorem radius_two_pow_only_corners (k : ℕ) :
    ∀ x y : ℤ, x ^ 2 + y ^ 2 = (2 ^ k) ^ 2 → x = 0 ∨ y = 0 := by
  induction k with
  | zero =>
    intro x y h
    by_contra hc
    push Not at hc
    have h1 : 0 < x ^ 2 := by have := hc.1; positivity
    have h2 : 0 < y ^ 2 := by have := hc.2; positivity
    norm_num at h; omega
  | succ k ih =>
    intro x y h
    have h4 : x ^ 2 + y ^ 2 = 4 * (2 ^ k) ^ 2 := by rw [h]; ring
    have hx : x % 2 = 0 ∧ y % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
        rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · exact ⟨hx, hy⟩
      all_goals
        exfalso
        obtain ⟨a, ha⟩ : ∃ a, x = 2 * a + x % 2 := ⟨x / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, y = 2 * b + y % 2 := ⟨y / 2, by omega⟩
        rw [ha, hb, hx, hy] at h4
        ring_nf at h4
        omega
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hx.1
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero hx.2
    have h5 : a ^ 2 + b ^ 2 = (2 ^ k) ^ 2 := by nlinarith
    rcases ih a b h5 with rfl | rfl <;> simp

/-! ### The most literal reading: one start point, one repeated 3-4-5 turn -/

/-- Integer coordinates of `(3+4i)^n`. -/
def gpow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (gpow n).1 - 4 * (gpow n).2, 4 * (gpow n).1 + 3 * (gpow n).2)

theorem gpow_norm (n : ℕ) : (gpow n).1 ^ 2 + (gpow n).2 ^ 2 = (5 ^ n) ^ 2 := by
  induction n with
  | zero => simp [gpow]
  | succ n ih => simp only [gpow]; rw [pow_succ]; linear_combination 25 * ih

theorem gpow_mod_five (n : ℕ) : (gpow (n + 1)).1 % 5 = 3 ∧ (gpow (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    have h1 : (gpow (n + 2)).1 = 3 * (gpow (n + 1)).1 - 4 * (gpow (n + 1)).2 := rfl
    have h2 : (gpow (n + 2)).2 = 4 * (gpow (n + 1)).1 + 3 * (gpow (n + 1)).2 := rfl
    rw [h1, h2]; omega

theorem gpow_never_returns (n : ℕ) : (gpow (n + 1)).2 ≠ 0 := by
  have := (gpow_mod_five n).2
  intro h; rw [h] at this; norm_num at this

/-- The 3-4-5 rotation as a point of the unit circle. -/
noncomputable def w : Circle :=
  ⟨(3 + 4 * Complex.I) / 5, by
    refine mem_sphere_zero_iff_norm.2 ?_
    have : ((3 : ℂ) + 4 * Complex.I) / 5 = ⟨3 / 5, 4 / 5⟩ := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_def, Complex.normSq_mk]
    norm_num⟩

theorem w_pow_coe (n : ℕ) :
    ((w ^ n : Circle) : ℂ) = (((gpow n).1 : ℂ) + ((gpow n).2 : ℂ) * Complex.I) / 5 ^ n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [pow_succ, Circle.coe_mul, ih]
    have hw : (w : ℂ) = (3 + 4 * Complex.I) / 5 := rfl
    rw [hw]
    simp only [gpow]
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination (4 * ((gpow n).2 : ℂ)) * Complex.I_sq

theorem w_infinite_order (n : ℕ) (hn : 0 < n) : w ^ n ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := w_pow_coe (m + 1)
  rw [h] at h1
  have h5 : (5 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff h5, Circle.coe_one, one_mul] at h1
  have h2 := congrArg Complex.im h1
  have h3 : ((5 : ℂ) ^ (m + 1)).im = 0 := by
    have : ((5 : ℂ) ^ (m + 1)) = ((5 ^ (m + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_im _
  rw [h3] at h2
  simp at h2
  exact gpow_never_returns m (by exact_mod_cast h2.symm)

/-- **The postulate, made literal and proved.** Start at one point and repeat one fixed 3-4-5
turn: all points are equidistant from the centre, none ever repeats, and they fill the circle
densely. The circle is the closure of this countable series. -/
theorem one_point_one_turn_dense :
    DenseRange (fun n : ℕ => w ^ n) ∧ Function.Injective (fun n : ℕ => w ^ n) := by
  have hfin : ¬ IsOfFinOrder w := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    exact w_infinite_order n hn h
  refine ⟨?_, injective_pow_iff_not_isOfFinOrder.2 hfin⟩
  rw [← denseRange_zpow_iff_pow]
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let e := AddCircle.homeomorphCircle'
  let a : AddCircle (2 * π) := e.symm w
  have hmap : ∀ n : ℤ, e (n • a) = w ^ n := by
    intro n
    have h1 : ∀ x : AddCircle (2 * π), e x = AddCircle.toCircle x := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        change Circle.exp x = _
        rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
    rw [h1, AddCircle.toCircle_zsmul, ← h1]
    exact congrArg (· ^ n) (e.apply_symm_apply w)
  have horder : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn h
    apply w_infinite_order n hn
    have h2 := hmap n
    rw [natCast_zsmul, h] at h2
    have h3 := hmap 0
    rw [zero_smul, zpow_zero] at h3
    rw [zpow_natCast] at h2
    rw [← h2, h3]
  have hd := (AddCircle.denseRange_zsmul_iff (a := a)).2 horder
  have := e.surjective.denseRange.comp hd e.continuous
  convert this using 1
  funext n
  exact (hmap n).symm

/-- The series is countable, so its length (one-dimensional Hausdorff measure) is zero: the
drawn points are dense, but all of the circle's length sits on the points never drawn. -/
theorem series_has_zero_length :
    MeasureTheory.Measure.hausdorffMeasure 1
      (Set.range (fun n : ℕ => ((w ^ n : Circle) : ℂ))) = 0 := by
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (d := 1) one_pos
  exact (Set.countable_range _).measure_zero _

/-- **One rotation is enough.** A continuous gauge unchanged by the single 3-4-5 turn is already
fully isotropic, hence Euclidean up to scale. -/
theorem one_rotation_forces_round (N : ℂ → ℝ) (hc : Continuous N)
    (hhom : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → N (r * z) = r * N z)
    (hinv : ∀ z : ℂ, N ((w : ℂ) * z) = N z) (z : ℂ) : N z = N 1 * ‖z‖ := by
  have hpow : ∀ (n : ℕ) (z : ℂ), N (((w ^ n : Circle) : ℂ) * z) = N z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [pow_succ, Circle.coe_mul, mul_assoc, ih, hinv]
  have hall : ∀ (u : Circle) (z : ℂ), N ((u : ℂ) * z) = N z := by
    intro u z
    have hcl : IsClosed {u : Circle | N ((u : ℂ) * z) = N z} :=
      isClosed_eq (hc.comp (continuous_subtype_val.mul continuous_const)) continuous_const
    have := one_point_one_turn_dense.1.induction_on (p := fun u : Circle => N ((u : ℂ) * z) = N z)
      u hcl (fun n => hpow n z)
    exact this
  by_cases hz : z = 0
  · subst hz; have := hhom 0 0 le_rfl; simpa using this
  · have h1 : z = (‖z‖ : ℝ) * (z / ‖z‖ * 1) := by
      have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
      field_simp
    have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by rw [norm_div]; simp [hz]
    let u : Circle := ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 h2⟩
    conv_lhs => rw [h1]
    rw [hhom _ _ (norm_nonneg z)]
    have := hall u 1
    have hu : (u : ℂ) = z / ‖z‖ := rfl
    rw [hu] at this
    rw [this]; ring

/-! ## Pillar 3b and six mutually repelling points on a sphere -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem gram_sum_nonneg {n : ℕ} (x : Fin n → E3) : 0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) := by
  have h : ∑ i, ∑ j, inner ℝ (x i) (x j) = inner ℝ (∑ i, x i) (∑ j, x j) := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
  rw [h]; exact real_inner_self_nonneg

theorem gram_sq_sum_ge {n : ℕ} (x : Fin n → E3) (hx : ∀ i, ‖x i‖ = 1) :
    (n : ℝ) ^ 2 / 3 ≤ ∑ i, ∑ j, (inner ℝ (x i) (x j)) ^ 2 := by
  let M : Fin 3 → Fin 3 → ℝ := fun p q => ∑ i, x i p * x i q
  have hin : ∀ i j, inner ℝ (x i) (x j) = ∑ p, x i p * x j p := by
    intro i j
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
  have h1 : ∑ i, ∑ j, (inner ℝ (x i) (x j)) ^ 2 = ∑ p, ∑ q, M p q ^ 2 := by
    simp only [hin, M, pow_two, Finset.sum_mul_sum]
    simp only [Fin.sum_univ_three, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have htr : M 0 0 + M 1 1 + M 2 2 = n := by
    simp only [M, ← Finset.sum_add_distrib]
    have : ∀ i, x i 0 * x i 0 + x i 1 * x i 1 + x i 2 * x i 2 = 1 := by
      intro i
      have h := hin i i
      rw [real_inner_self_eq_norm_sq, hx i, Fin.sum_univ_three] at h
      linarith
    simp [this]
  rw [h1]
  simp only [Fin.sum_univ_three]
  rw [← htr]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 0 0 - M 2 2),
    sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 0), sq_nonneg (M 1 2),
    sq_nonneg (M 2 0), sq_nonneg (M 2 1)]

/-- Dual-certificate bound: a pair energy lying above `c₀ + c₁ t + c₂ t²` (`c₁,c₂ ≥ 0`, `t` the
inner product) has total energy at least `n²(c₀ + c₂/3) − n(c₀+c₁+c₂)`, for ANY `n` unit vectors. -/
theorem lp_bound {n : ℕ} (x : Fin n → E3) (hx : ∀ i, ‖x i‖ = 1) (f : E3 → E3 → ℝ)
    (c0 c1 c2 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (hf : ∀ i j, i ≠ j →
      c0 + c1 * inner ℝ (x i) (x j) + c2 * (inner ℝ (x i) (x j)) ^ 2 ≤ f (x i) (x j)) :
    (n : ℝ) ^ 2 * (c0 + c2 / 3) - n * (c0 + c1 + c2) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) := by
  let h : Fin n → Fin n → ℝ := fun i j =>
    c0 + c1 * inner ℝ (x i) (x j) + c2 * (inner ℝ (x i) (x j)) ^ 2
  have hdiag : ∀ i, h i i = c0 + c1 + c2 := by
    intro i; simp only [h]; rw [real_inner_self_eq_norm_sq, hx i]; ring
  have hfull : ∑ i, ∑ j, h i j = (n : ℝ) ^ 2 * c0 + c1 * ∑ i, ∑ j, inner ℝ (x i) (x j)
      + c2 * ∑ i, ∑ j, (inner ℝ (x i) (x j)) ^ 2 := by
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, h i j = ∑ i, ∑ j, h i j - n * (c0 + c1 + c2) := by
    have : ∀ i, ∑ j ∈ Finset.univ.erase i, h i j = ∑ j, h i j - (c0 + c1 + c2) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (h i) (Finset.mem_univ i), hdiag]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hle : ∑ i, ∑ j ∈ Finset.univ.erase i, h i j ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      hf i j (Finset.ne_of_mem_erase hj).symm
  have g1 := mul_nonneg h1 (gram_sum_nonneg x)
  have g2 := mul_le_mul_of_nonneg_left (gram_sq_sum_ge x hx) h2
  rw [hsplit, hfull] at hle
  nlinarith

theorem dist_sq_eq (x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by
  rw [norm_sub_sq_real, hx, hy]; ring

/-- Coulomb certificate: `1/d` lies above a quadratic in `t = 1 − d²/2`, touching at `d = √2`
(right angles) and `d = 2` (antipodes). -/
theorem coulomb_certificate (d : ℝ) (h0 : 0 < d) (h2 : d ≤ 2) :
    √2 / 2 + √2 / 4 * (1 - d ^ 2 / 2) + (2 - √2) / 4 * (1 - d ^ 2 / 2) ^ 2 ≤ 1 / d := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 2 := by nlinarith
  rw [le_div_iff₀ h0]
  have key : 1 - (√2 / 2 + √2 / 4 * (1 - d ^ 2 / 2) + (2 - √2) / 4 * (1 - d ^ 2 / 2) ^ 2) * d
      = (d - √2) ^ 2 * (2 - d) * ((2 - √2) / 16 * (d ^ 2 + (2 + 2 * √2) * d) + 1 / 4) := by
    have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hs]
    have h4 : √2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num
    ring_nf
    rw [h4, h3, hs]
    ring
  have hpos : 0 ≤ (d - √2) ^ 2 * (2 - d) *
      ((2 - √2) / 16 * (d ^ 2 + (2 + 2 * √2) * d) + 1 / 4) := by
    have a1 : 0 ≤ 2 - d := by linarith
    have a2 : 0 ≤ 2 - √2 := by linarith
    positivity
  linarith

/-- **Thomson problem, `N = 6`.** Any six distinct points on the unit sphere have Coulomb energy
(over ordered pairs) at least `12√2 + 3`, i.e. `6√2 + 3/2` over unordered pairs. -/
theorem thomson_six (x : Fin 6 → E3) (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    12 * √2 + 3 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - x j‖ := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 2 := by nlinarith
  have h := lp_bound x hx (fun u v => 1 / ‖u - v‖) (√2 / 2) (√2 / 4) ((2 - √2) / 4)
    (by positivity) (by linarith) (by
      intro i j hij
      have hd : 0 < ‖x i - x j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne hij))
      have hd2 : ‖x i - x j‖ ≤ 2 := by
        have := norm_sub_le (x i) (x j); rw [hx i, hx j] at this; linarith
      have hc := coulomb_certificate _ hd hd2
      have ht : 1 - ‖x i - x j‖ ^ 2 / 2 = inner ℝ (x i) (x j) := by
        rw [dist_sq_eq _ _ (hx i) (hx j)]; ring
      rwa [ht] at hc)
  push_cast at h
  linarith

/-- Same statement for the exactly rational inverse-square energy: at least `27/2`. -/
theorem riesz_six (x : Fin 6 → E3) (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x) :
    27 / 2 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - x j‖ ^ 2 := by
  have h := lp_bound x hx (fun u v => 1 / ‖u - v‖ ^ 2) (1 / 2) (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by
      intro i j hij
      have hd : 0 < ‖x i - x j‖ ^ 2 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne hij)); positivity
      have hge : -1 ≤ inner ℝ (x i) (x j) := by
        have := (abs_le.1 (abs_real_inner_le_norm (x i) (x j))).1
        rwa [hx i, hx j, mul_one] at this
      have ht := dist_sq_eq _ _ (hx i) (hx j)
      show _ ≤ 1 / ‖x i - x j‖ ^ 2
      rw [le_div_iff₀ hd, ht]
      set t := inner ℝ (x i) (x j)
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 + t)])
  push_cast at h
  linarith

/-- The octahedron `±e₀, ±e₁, ±e₂`. -/
noncomputable def octa : Fin 6 → E3 :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

theorem octa_unit (i : Fin 6) : ‖octa i‖ = 1 := by
  fin_cases i <;> simp [octa, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- The octahedron attains the Coulomb bound, so it is a global minimiser. -/
theorem octa_attains : ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖octa i - octa j‖ = 12 * √2 + 3 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : (√2)⁻¹ = √2 / 2 := by
    have : √2 ≠ 0 := by positivity
    field_simp; linarith
  have e : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, 1 / ‖octa i - octa j‖
      = ∑ j, 1 / ‖octa i - octa j‖ := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => 1 / ‖octa i - octa j‖) (Finset.mem_univ i)]
    simp
  simp only [e, Fin.sum_univ_six]
  simp [octa, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num [sqrt_four, hs']
  ring

/-- Tightness of the dual certificate: if the energy meets the bound, every pair meets it. -/
theorem lp_tight {n : ℕ} (x : Fin n → E3) (hx : ∀ i, ‖x i‖ = 1) (f : E3 → E3 → ℝ)
    (c0 c1 c2 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
    (hf : ∀ i j, i ≠ j →
      c0 + c1 * inner ℝ (x i) (x j) + c2 * (inner ℝ (x i) (x j)) ^ 2 ≤ f (x i) (x j))
    (hE : ∑ i, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) ≤
      (n : ℝ) ^ 2 * (c0 + c2 / 3) - n * (c0 + c1 + c2)) (i j : Fin n) (hij : i ≠ j) :
    f (x i) (x j) = c0 + c1 * inner ℝ (x i) (x j) + c2 * (inner ℝ (x i) (x j)) ^ 2 := by
  refine le_antisymm ?_ (hf i j hij)
  by_contra hlt
  push Not at hlt
  have hdiag : ∀ k, inner ℝ (x k) (x k) = (1 : ℝ) := by
    intro k; rw [real_inner_self_eq_norm_sq, hx k]; norm_num
  have hstrict : ∑ i, ∑ j ∈ Finset.univ.erase i,
      (c0 + c1 * inner ℝ (x i) (x j) + c2 * (inner ℝ (x i) (x j)) ^ 2) <
      ∑ i, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) := by
    refine Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun l hl =>
      hf k l (Finset.ne_of_mem_erase hl).symm) ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.sum_lt_sum (fun l hl => hf i l (Finset.ne_of_mem_erase hl).symm)
      ⟨j, Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩, hlt⟩
  have hbound := lp_bound x hx (fun u v => c0 + c1 * inner ℝ u v + c2 * (inner ℝ u v) ^ 2)
    c0 c1 c2 h1 h2 (fun _ _ _ => le_rfl)
  linarith

/-- Uniqueness of the Gram pattern: any six-point Coulomb minimiser has all angles `90°` or
`180°`, i.e. it is an octahedron. -/
theorem thomson_six_equality (x : Fin 6 → E3) (hx : ∀ i, ‖x i‖ = 1) (hinj : Function.Injective x)
    (hE : ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ‖x i - x j‖ = 12 * √2 + 3) (i j : Fin 6)
    (hij : i ≠ j) : inner ℝ (x i) (x j) = (0 : ℝ) ∨ inner ℝ (x i) (x j) = (-1 : ℝ) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 2 := by nlinarith
  have hd : ∀ i j, i ≠ j → 0 < ‖x i - x j‖ := fun i j h =>
    norm_pos_iff.2 (sub_ne_zero.2 (hinj.ne h))
  have hd2 : ∀ i j, ‖x i - x j‖ ≤ 2 := by
    intro i j; have := norm_sub_le (x i) (x j); rw [hx i, hx j] at this; linarith
  have ht : ∀ i j, 1 - ‖x i - x j‖ ^ 2 / 2 = inner ℝ (x i) (x j) := by
    intro i j; rw [dist_sq_eq _ _ (hx i) (hx j)]; ring
  have h := lp_tight x hx (fun u v => 1 / ‖u - v‖) (√2 / 2) (√2 / 4) ((2 - √2) / 4)
    (by positivity) (by linarith)
    (fun i j h => by have hc := coulomb_certificate _ (hd i j h) (hd2 i j); rwa [ht] at hc)
    (by rw [hE]; push_cast; linarith) i j hij
  have h' : 1 / ‖x i - x j‖ = _ := h
  rw [← ht i j] at h' ⊢
  set d := ‖x i - x j‖ with hdd
  have hd0 : 0 < d := hd i j hij
  rw [div_eq_iff hd0.ne'] at h'
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hs]
  have h4 : √2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num
  have key : (d - √2) ^ 2 * (2 - d) * ((2 - √2) / 16 * (d ^ 2 + (2 + 2 * √2) * d) + 1 / 4) = 0 := by
    rw [← sub_eq_zero] at h'
    rw [← h']
    ring_nf
    rw [h4, h3, hs]
    ring
  have hpos : (2 - √2) / 16 * (d ^ 2 + (2 + 2 * √2) * d) + 1 / 4 ≠ 0 := by
    have : 0 ≤ 2 - √2 := by linarith
    positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hpos) with h5 | h5
  · left
    have h6 : d = √2 := by have := pow_eq_zero_iff (two_ne_zero) |>.1 h5; linarith
    rw [h6, hs]; norm_num
  · right
    have h6 : d = 2 := by linarith
    rw [h6]; norm_num

/-! ## Pillar 4 and the staircase obstruction -/

/-- Telescoping: a path that never backtracks has `ℓ¹` length fixed by its end points alone. -/
theorem monotone_l1_length (x y : ℕ → ℝ) (hx : Antitone x) (hy : Monotone y) (n : ℕ) :
    ∑ k ∈ Finset.range n, (|x (k + 1) - x k| + |y (k + 1) - y k|)
      = (x 0 - x n) + (y n - y 0) := by
  have h : ∀ k, |x (k + 1) - x k| + |y (k + 1) - y k|
      = (y (k + 1) - y k) - (x (k + 1) - x k) := by
    intro k
    rw [abs_of_nonpos (by linarith [hx (Nat.le_succ k)]),
      abs_of_nonneg (by linarith [hy (Nat.le_succ k)])]
    ring
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- Euclidean distance in the plane. -/
noncomputable def edist2 (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Euclidean length of the staircase through `(x k, y k)`: each step goes up, then left. -/
noncomputable def stairLength (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (edist2 (x k, y k) (x k, y (k + 1))
    + edist2 (x k, y (k + 1)) (x (k + 1), y (k + 1)))

/-- **Staircase invariance.** Every monotone staircase from `(R,0)` to `(0,R)` has Euclidean
length exactly `2R`, whatever the steps. Four quadrants give `8R`. -/
theorem stairLength_eq (x y : ℕ → ℝ) (R : ℝ) (n : ℕ) (hx : Antitone x) (hy : Monotone y)
    (hx0 : x 0 = R) (hy0 : y 0 = 0) (hxn : x n = 0) (hyn : y n = R) :
    stairLength x y n = 2 * R := by
  have h : ∀ k, edist2 (x k, y k) (x k, y (k + 1)) + edist2 (x k, y (k + 1)) (x (k + 1), y (k + 1))
      = |x (k + 1) - x k| + |y (k + 1) - y k| := by
    intro k
    simp only [edist2, sub_self]
    rw [show (0 : ℝ) ^ 2 + (y k - y (k + 1)) ^ 2 = (y k - y (k + 1)) ^ 2 by ring,
      show (x k - x (k + 1)) ^ 2 + (0 : ℝ) ^ 2 = (x k - x (k + 1)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm (y k), abs_sub_comm (x k)]
    ring
  unfold stairLength
  simp only [h]
  rw [monotone_l1_length x y hx hy, hx0, hy0, hxn, hyn]; ring

/-- The gap: inscribed square `4√2 R` < circle `2πR` < staircase `8R`. -/
theorem perimeter_gap (R : ℝ) (hR : 0 < R) :
    4 * √2 * R < 2 * π * R ∧ 2 * π * R < 44 / 7 * R ∧ 44 / 7 * R < 8 * R := by
  have h1 : √2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 := Real.pi_gt_three
  have h3 : π < 22 / 7 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Points of the quarter circle at `n` equal angular steps. -/
noncomputable def cx (R : ℝ) (n k : ℕ) : ℝ := R * Real.cos (min (k : ℝ) n * (π / 2) / n)
noncomputable def cy (R : ℝ) (n k : ℕ) : ℝ := R * Real.sin (min (k : ℝ) n * (π / 2) / n)

theorem angle_mem (n k : ℕ) (hn : 0 < n) :
    0 ≤ min (k : ℝ) n * (π / 2) / n ∧ min (k : ℝ) n * (π / 2) / n ≤ π / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < π / 2 := by positivity
  constructor
  · have : (0 : ℝ) ≤ min (k : ℝ) n := le_min (by positivity) hn'.le
    positivity
  · rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le

theorem angle_mono (n : ℕ) : Monotone fun k : ℕ => min (k : ℝ) n * (π / 2) / n := by
  intro i j hij
  have h1 : min (i : ℝ) n ≤ min (j : ℝ) n := min_le_min_right _ (by exact_mod_cast hij)
  have h2 : (0 : ℝ) ≤ π / 2 := by positivity
  have h3 : (0 : ℝ) ≤ n := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3

theorem cx_antitone (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : 0 < n) : Antitone (cx R n) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (angle_mem n i hn).1 ?_
    (angle_mono n hij)) hR
  linarith [(angle_mem n j hn).2, Real.pi_pos]

theorem cy_monotone (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : 0 < n) : Monotone (cy R n) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ (angle_mem n j hn).2
    (angle_mono n hij)) hR
  linarith [(angle_mem n i hn).1, Real.pi_pos]

/-- **Refining does not help.** Circle staircases have length exactly `2R` per quadrant for
every number of steps. -/
theorem circle_stair_length (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : 0 < n) :
    stairLength (cx R n) (cy R n) n = 2 * R := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hend : min (n : ℝ) n * (π / 2) / n = π / 2 := by rw [min_self]; field_simp
  apply stairLength_eq _ _ _ _ (cx_antitone R n hR hn) (cy_monotone R n hR hn)
  · simp [cx]
  · simp [cy]
  · simp only [cx, hend, Real.cos_pi_div_two, mul_zero]
  · simp only [cy, hend, Real.sin_pi_div_two, mul_one]

/-- **Same dots, second ruler.** Measured by `|Δx| + |Δy|`, the inscribed chords through the very
same circle points also total exactly `2R` per quadrant, for every `n`. -/
theorem circle_chords_l1_length (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : 0 < n) :
    ∑ k ∈ Finset.range n, (|cx R n (k + 1) - cx R n k| + |cy R n (k + 1) - cy R n k|)
      = 2 * R := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hend : min (n : ℝ) n * (π / 2) / n = π / 2 := by rw [min_self]; field_simp
  have h1 : cx R n 0 = R := by simp [cx]
  have h2 : cy R n 0 = 0 := by simp [cy]
  have h3 : cx R n n = 0 := by simp only [cx, hend, Real.cos_pi_div_two, mul_zero]
  have h4 : cy R n n = R := by simp only [cy, hend, Real.sin_pi_div_two, mul_one]
  rw [monotone_l1_length _ _ (cx_antitone R n hR hn) (cy_monotone R n hR hn), h1, h2, h3, h4]
  ring

/-- Points of the staircase: vertical risers and horizontal treads. -/
def OnStair (x y : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ k < n, (p.1 = x k ∧ p.2 ∈ Icc (y k) (y (k + 1))) ∨
    (p.2 = y (k + 1) ∧ p.1 ∈ Icc (x (k + 1)) (x k))

theorem cy_step (R : ℝ) (n k : ℕ) (hR : 0 ≤ R) :
    |cy R n (k + 1) - cy R n k| ≤ R * (π / 2) / n := by
  unfold cy
  rw [← mul_sub, abs_mul, abs_of_nonneg hR,
    show R * (π / 2) / n = R * (π / 2 / n) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hR
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : |min ((k + 1 : ℕ) : ℝ) n - min (k : ℝ) n| ≤ 1 := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  calc _ ≤ 1 * (π / 2) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = π / 2 := one_mul _

theorem cx_step (R : ℝ) (n k : ℕ) (hR : 0 ≤ R) :
    |cx R n (k + 1) - cx R n k| ≤ R * (π / 2) / n := by
  unfold cx
  rw [← mul_sub, abs_mul, abs_of_nonneg hR,
    show R * (π / 2) / n = R * (π / 2 / n) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hR
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : |min ((k + 1 : ℕ) : ℝ) n - min (k : ℝ) n| ≤ 1 := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  calc _ ≤ 1 * (π / 2) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = π / 2 := one_mul _

/-- Every staircase point is within one mesh `Rπ/(2n)` of a point of the circle. -/
theorem stair_near_circle (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (p : ℝ × ℝ)
    (hp : OnStair (cx R n) (cy R n) n p) :
    ∃ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = R ^ 2 ∧ edist2 p q ≤ R * (π / 2) / n := by
  have hq : ∀ k, (cx R n k) ^ 2 + (cy R n k) ^ 2 = R ^ 2 := by
    intro k; simp only [cx, cy]; rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  obtain ⟨k, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hp
  · refine ⟨(cx R n k, cy R n k), hq k, ?_⟩
    have hs := cy_step R n k hR
    simp only [edist2, h1, sub_self]
    rw [show (0 : ℝ) ^ 2 + (p.2 - cy R n k) ^ 2 = (p.2 - cy R n k) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [h2.1])]
    exact (by linarith [h2.2] : p.2 - cy R n k ≤ cy R n (k + 1) - cy R n k).trans
      ((le_abs_self _).trans hs)
  · refine ⟨(cx R n (k + 1), cy R n (k + 1)), hq (k + 1), ?_⟩
    have hs := cx_step R n k hR
    simp only [edist2, h1, sub_self]
    rw [show (p.1 - cx R n (k + 1)) ^ 2 + (0 : ℝ) ^ 2 = (p.1 - cx R n (k + 1)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [h2.1])]
    refine (by linarith [h2.2] : p.1 - cx R n (k + 1) ≤ -(cx R n (k + 1) - cx R n k)).trans
      ((neg_le_abs _).trans hs)

/-- Every quarter-circle point is within one mesh of the staircase. -/
theorem circle_near_stair (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : 0 < n) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    ∃ p, OnStair (cx R n) (cy R n) n p ∧
      edist2 (R * Real.cos θ, R * Real.sin θ) p ≤ R * (π / 2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp2 : (0 : ℝ) < π / 2 := by positivity
  -- pick the last node whose angle is `≤ θ`, capped at `n - 1`
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k < n, (k : ℝ) * (π / 2) / n ≤ θ ∧
      θ ≤ ((k : ℝ) + 1) * (π / 2) / n := by
    by_cases hθ : θ = π / 2
    · refine ⟨n - 1, by omega, ?_, ?_⟩
      · rw [hθ, div_le_iff₀ hn', mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hp2.le
        exact_mod_cast Nat.sub_le n 1
      · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          rw [Nat.cast_sub hn]; simp
        rw [this, hθ, le_div_iff₀ hn', mul_comm]
    · have hlt : θ < π / 2 := lt_of_le_of_ne h1 hθ
      have hq : 0 ≤ θ * n / (π / 2) := by positivity
      refine ⟨⌊θ * n / (π / 2)⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt hq, div_lt_iff₀ hp2, mul_comm]
        exact mul_lt_mul_of_pos_left hlt hn'
      · have := Nat.floor_le hq
        rw [le_div_iff₀ hp2] at this
        rwa [div_le_iff₀ hn']
      · have := (Nat.lt_floor_add_one (θ * n / (π / 2))).le
        rw [div_le_iff₀ hp2] at this
        rwa [le_div_iff₀ hn']
  have hmin1 : min (k : ℝ) n = k := min_eq_left (by exact_mod_cast hk.le)
  have hmin2 : min ((k + 1 : ℕ) : ℝ) n = (k : ℝ) + 1 := by
    rw [min_eq_left (by exact_mod_cast hk)]; push_cast; rfl
  have ex : cx R n k = R * Real.cos ((k : ℝ) * (π / 2) / n) := by simp only [cx, hmin1]
  have ey : cy R n k = R * Real.sin ((k : ℝ) * (π / 2) / n) := by simp only [cy, hmin1]
  have ey' : cy R n (k + 1) = R * Real.sin (((k : ℝ) + 1) * (π / 2) / n) := by
    simp only [cy, hmin2]
  have hk0 : 0 ≤ (k : ℝ) * (π / 2) / n := by positivity
  have hk1' : ((k : ℝ) + 1) * (π / 2) / n ≤ π / 2 := by
    rw [div_le_iff₀ hn', mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hp2.le
    exact_mod_cast hk
  -- the riser at `x = x k` passes at the same height as the circle point
  refine ⟨(cx R n k, R * Real.sin θ), ⟨k, hk, Or.inl ⟨rfl, ?_, ?_⟩⟩, ?_⟩
  · rw [ey]
    exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hk1) hR
  · rw [ey']
    exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hk1' hk2) hR
  · simp only [edist2, sub_self]
    rw [show (R * Real.cos θ - cx R n k) ^ 2 + (0 : ℝ) ^ 2 = (R * Real.cos θ - cx R n k) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, ex, ← mul_sub, abs_mul, abs_of_nonneg hR,
      show R * (π / 2) / n = R * (π / 2 / n) by ring]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) hR
    rw [abs_of_nonneg (by linarith)]
    have : ((k : ℝ) + 1) * (π / 2) / n - (k : ℝ) * (π / 2) / n = π / 2 / n := by ring
    linarith

/-- Perimeter of the inscribed regular `n`-gon. -/
noncomputable def ngonPerimeter (R : ℝ) (n : ℕ) : ℝ := n * (2 * R * Real.sin (π / n))

theorem ngon_lt_circle (R : ℝ) (n : ℕ) (hR : 0 < R) (hn : 0 < n) :
    ngonPerimeter R n < 2 * π * R := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : Real.sin (π / n) < π / n := Real.sin_lt (by positivity)
  unfold ngonPerimeter
  calc (n : ℝ) * (2 * R * Real.sin (π / n)) < n * (2 * R * (π / n)) := by gcongr
    _ = 2 * π * R := by field_simp

/-- Chords DO recover the length. -/
theorem ngon_tendsto (R : ℝ) :
    Filter.Tendsto (ngonPerimeter R) Filter.atTop (nhds (2 * π * R)) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h1 := hasDerivAt_iff_tendsto_slope.1 hd
  have h2 : Filter.Tendsto (fun n : ℕ => π / (n : ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat π, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (by positivity : π / (n : ℝ) ≠ 0)
  have h3 := (h1.comp h2).const_mul (2 * π * R)
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, slope_def_field, Real.sin_zero, sub_zero, ngonPerimeter]
  field_simp

/-- **Main obstruction.** Staircases get as close to the circle as you like (both ways), yet
their length is stuck at `8R`, a fixed positive amount above `2πR`; chords converge to `2πR`.
So length is not a continuous function of the drawn point set. -/
theorem staircase_obstruction (R : ℝ) (hR : 0 < R) :
    (∀ ε > 0, ∃ n : ℕ, 0 < n ∧
      (∀ p, OnStair (cx R n) (cy R n) n p →
        ∃ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = R ^ 2 ∧ edist2 p q ≤ ε) ∧
      (∀ θ, 0 ≤ θ → θ ≤ π / 2 → ∃ p, OnStair (cx R n) (cy R n) n p ∧
        edist2 (R * Real.cos θ, R * Real.sin θ) p ≤ ε)) ∧
    (∀ n : ℕ, 0 < n → 4 * stairLength (cx R n) (cy R n) n - 2 * π * R = (8 - 2 * π) * R) ∧
    0 < (8 - 2 * π) * R ∧
    Filter.Tendsto (ngonPerimeter R) Filter.atTop (nhds (2 * π * R)) := by
  refine ⟨fun ε hε => ?_, fun n hn => ?_, ?_, ngon_tendsto R⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (R * (π / 2) / ε)
    have hpos : 0 < R * (π / 2) / ε := by positivity
    have hn' : (0 : ℝ) < n := hpos.trans hn
    have hn0 : 0 < n := by exact_mod_cast hn'
    have hle : R * (π / 2) / n ≤ ε := by
      rw [div_lt_iff₀ hε] at hn; rw [div_le_iff₀ hn']; linarith
    refine ⟨n, hn0, fun p hp => ?_, fun θ h0 h1 => ?_⟩
    · obtain ⟨q, hq, h⟩ := stair_near_circle R n hR.le p hp
      exact ⟨q, hq, h.trans hle⟩
    · obtain ⟨p, hp, h⟩ := circle_near_stair R n hR.le hn0 θ h0 h1
      exact ⟨p, hp, h.trans hle⟩
  · rw [circle_stair_length R n hR.le hn]; ring
  · have := Real.pi_lt_d2; nlinarith

end Math0.EquilibriumEquidistance
