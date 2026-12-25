import LlgEwald.Sphere

/-!
# Family 1c: the explicit LLG–Cayley step and its exact *nonlinear* contraction factor

`llgStep h γ α H s` rotates `s` by the Rodrigues formula with the frozen vector
`Ω = (h/2)(γ H + α (s × H))`. It is explicit (no solve), preserves the sphere exactly, and its
distance to the aligned pole obeys a closed-form identity.

With `H = η n`, `n · n = 1`, write `a = hγη/2`, `b = hαη/2`, `z = s · n`.
-/

namespace LlgEwald

open Matrix Filter Topology

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The explicit LLG–Cayley step. -/
def llgStep (h γ α : K) (H s : Fin 3 → K) : Fin 3 → K :=
  rodrigues ((h / 2) • (γ • H + α • (s ⨯₃ H))) s

/-- `‖llgStep s‖² = ‖s‖²` for all parameters, over any ordered field. -/
theorem llgStep_normSq (h γ α : K) (H s : Fin 3 → K) :
    llgStep h γ α H s ⬝ᵥ llgStep h γ α H s = s ⬝ᵥ s := rodrigues_normSq _ _

/-- The same step in the reduced parameters `a = hγη/2`, `b = hαη/2`. -/
def poleStep (a b : K) (n s : Fin 3 → K) : Fin 3 → K := rodrigues (a • n + b • (s ⨯₃ n)) s

theorem llgStep_eq_poleStep (h γ α η : K) (n s : Fin 3 → K) :
    llgStep h γ α (η • n) s = poleStep (h * γ * η / 2) (h * α * η / 2) n s := by
  rw [llgStep, poleStep]
  congr 1
  apply ext3 <;> simp only [cross_zero_apply, cross_one_apply, cross_two_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] <;> ring

theorem poleStep_normSq (a b : K) (n s : Fin 3 → K) :
    poleStep a b n s ⬝ᵥ poleStep a b n s = s ⬝ᵥ s := rodrigues_normSq _ _

theorem denom_pos (a b : K) {z : K} (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    0 < 1 + a ^ 2 + b ^ 2 * (1 - z ^ 2) := by
  have : 0 ≤ 1 - z ^ 2 := by nlinarith
  positivity

theorem sphere_dot_bounds {n s : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) :
    -1 ≤ s ⬝ᵥ n ∧ s ⬝ᵥ n ≤ 1 := by
  have h1 := dot_self_nonneg (s - n)
  have h2 := dot_self_nonneg (s + n)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm n s, hn, hs] at h1
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm n s, hn, hs] at h2
  constructor <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sphere_dist_sq {n s : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) :
    (s - n) ⬝ᵥ (s - n) = 2 * (1 - s ⬝ᵥ n) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm n s, hn, hs]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Exact discrete energy identity** on the sphere:
`s' · n = z + 2b(1-z²)(1-bz)/(1+a²+b²(1-z²))`. -/
theorem poleStep_dot (a b : K) {n s : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) :
    poleStep a b n s ⬝ᵥ n = s ⬝ᵥ n +
      2 * b * (1 - (s ⬝ᵥ n) ^ 2) * (1 - b * (s ⬝ᵥ n)) /
        (1 + a ^ 2 + b ^ 2 * (1 - (s ⬝ᵥ n) ^ 2)) := by
  have h1 : (a • n + b • (s ⨯₃ n)) ⬝ᵥ (a • n + b • (s ⨯₃ n)) =
      a ^ 2 * (n ⬝ᵥ n) + b ^ 2 * ((s ⬝ᵥ s) * (n ⬝ᵥ n) - (s ⬝ᵥ n) ^ 2) := by
    simp only [vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ((a • n + b • (s ⨯₃ n)) ⨯₃ s +
      (a • n + b • (s ⨯₃ n)) ⨯₃ ((a • n + b • (s ⨯₃ n)) ⨯₃ s)) ⬝ᵥ n =
      b * ((s ⬝ᵥ s) * (n ⬝ᵥ n) - (s ⬝ᵥ n) ^ 2) * (1 - b * (s ⬝ᵥ n)) := by
    simp only [vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [poleStep, rodrigues, add_dotProduct, smul_dotProduct, h1, h2, hn, hs, smul_eq_mul]
  ring

/-- The exact squared contraction factor towards the pole, at alignment `z = s · n`. -/
def rho (a b z : K) : K := 1 - 2 * b * (1 + z) * (1 - b * z) / (1 + a ^ 2 + b ^ 2 * (1 - z ^ 2))

/-- **Exact nonlinear contraction identity**: `‖s' - n‖² = ρ(z) ‖s - n‖²` on the whole sphere. -/
theorem poleStep_dist_sq (a b : K) {n s : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) :
    (poleStep a b n s - n) ⬝ᵥ (poleStep a b n s - n) =
      rho a b (s ⬝ᵥ n) * ((s - n) ⬝ᵥ (s - n)) := by
  rw [sphere_dist_sq hn (by rw [poleStep_normSq, hs]), sphere_dist_sq hn hs,
    poleStep_dot a b hn hs, rho]
  ring

/-- The limiting (linearised) squared factor
`q² = ((1 - hαη)² + (hγη/2)²)/(1 + (hγη/2)²)`. -/
def qStepSq (h γ α η : K) : K :=
  ((1 - h * α * η) ^ 2 + (h * γ * η / 2) ^ 2) / (1 + (h * γ * η / 2) ^ 2)

/-- `ρ` at the pole is the linearised factor. -/
theorem rho_one (h γ α η : K) :
    rho (h * γ * η / 2) (h * α * η / 2) 1 = qStepSq h γ α η := by
  have hd : (1 + (h * γ * η / 2) ^ 2 : K) ≠ 0 := by positivity
  rw [rho, qStepSq, one_pow, sub_self, mul_zero, add_zero, eq_div_iff hd, sub_mul,
    div_mul_cancel₀ _ hd]
  ring

/-- **Step-size window**: for `α, η > 0`, `q² < 1` iff `0 < h < 2/(αη)`; the window does not depend
on the precession constant `γ`. -/
theorem qStepSq_lt_one_iff {h γ α η : K} (hα : 0 < α) (hη : 0 < η) :
    qStepSq h γ α η < 1 ↔ 0 < h ∧ h < 2 / (α * η) := by
  have hd : (0 : K) < 1 + (h * γ * η / 2) ^ 2 := by positivity
  have hp : 0 < α * η := mul_pos hα hη
  rw [qStepSq, div_lt_one hd, lt_div_iff₀ hp]
  constructor
  · intro H
    have H' : h * (α * η) * (h * (α * η) - 2) < 0 := by nlinarith
    rcases mul_neg_iff.1 H' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(pos_iff_pos_of_mul_pos h1).2 hp, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    have h3 : 0 < h * (α * η) := mul_pos h1 hp
    nlinarith [mul_pos h3 (sub_pos.2 h2)]

theorem qStepSq_nonneg (h γ α η : K) : 0 ≤ qStepSq h γ α η := by
  rw [qStepSq]; positivity

/-- A uniform squared factor on the cap `{s · n ≥ z₀}`. -/
def rhoCap (a b z₀ : K) : K := 1 - 2 * b * (1 - b) * (1 + z₀) / (1 + a ^ 2 + b ^ 2)

theorem rho_le_rhoCap {a b z₀ z : K} (hb : 0 < b) (hb1 : b < 1) (h0 : -1 ≤ z₀) (hz : z₀ ≤ z)
    (hz1 : z ≤ 1) : rho a b z ≤ rhoCap a b z₀ := by
  have hd := denom_pos a b (h0.trans hz) hz1
  have h1 : 0 < 1 - b := by linarith
  rw [rho, rhoCap, sub_le_sub_iff_left]
  have hbz : 1 - b ≤ 1 - b * z := by nlinarith
  apply div_le_div₀
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · calc 2 * b * (1 - b) * (1 + z₀) = 2 * b * (1 + z₀) * (1 - b) := by ring
      _ ≤ 2 * b * (1 + z) * (1 - b * z) := by
        apply mul_le_mul _ hbz h1.le
        · exact mul_nonneg (by linarith) (by linarith)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · exact hd
  · nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg z)]

theorem rhoCap_lt_one {a b z₀ : K} (hb : 0 < b) (hb1 : b < 1) (h0 : -1 < z₀) :
    rhoCap a b z₀ < 1 := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 + z₀ := by linarith
  have : 0 < 2 * b * (1 - b) * (1 + z₀) / (1 + a ^ 2 + b ^ 2) := by positivity
  rw [rhoCap]; linarith

theorem rhoCap_nonneg {a b z₀ : K} (hb : 0 < b) (h1 : z₀ ≤ 1) (h0 : -1 ≤ z₀) :
    0 ≤ rhoCap a b z₀ := by
  have hd : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
  rw [rhoCap, sub_nonneg, div_le_one hd]
  rcases le_or_gt b 1 with hb1 | hb1
  · have h3 : 0 ≤ 2 * b * (1 - b) := mul_nonneg (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + z₀ ≤ 2) h3
    nlinarith [sq_nonneg a, sq_nonneg (b - 1), sq_nonneg (2 * b - 1), sq_nonneg b]
  · have h3 : 2 * b * (1 - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h4 := mul_nonpos_of_nonpos_of_nonneg h3 (by linarith : 0 ≤ 1 + z₀)
    linarith

/-- The step never decreases the alignment `s · n` when `0 ≤ b ≤ 1`: an exact discrete Lyapunov
function. -/
theorem poleStep_dot_ge (a : K) {b : K} (hb : 0 ≤ b) (hb1 : b ≤ 1) {n s : Fin 3 → K}
    (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) : s ⬝ᵥ n ≤ poleStep a b n s ⬝ᵥ n := by
  obtain ⟨h1, h2⟩ := sphere_dot_bounds hn hs
  rw [poleStep_dot a b hn hs]
  have hd := denom_pos a b h1 h2
  have h3 : 0 ≤ 1 - (s ⬝ᵥ n) ^ 2 := by nlinarith
  have h4 : 0 ≤ 1 - b * (s ⬝ᵥ n) := by nlinarith
  have : 0 ≤ 2 * b * (1 - (s ⬝ᵥ n) ^ 2) * (1 - b * (s ⬝ᵥ n)) /
      (1 + a ^ 2 + b ^ 2 * (1 - (s ⬝ᵥ n) ^ 2)) := by positivity
  linarith

/-- Geometric convergence at the uniform cap rate, for every iterate. -/
theorem poleStep_iterate_dist_sq {a b z₀ : K} (hb : 0 < b) (hb1 : b < 1) (h0 : -1 ≤ z₀)
    {n s : Fin 3 → K} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1) (hz : z₀ ≤ s ⬝ᵥ n) (k : ℕ) :
    ((poleStep a b n)^[k] s) ⬝ᵥ ((poleStep a b n)^[k] s) = 1 ∧
    z₀ ≤ ((poleStep a b n)^[k] s) ⬝ᵥ n ∧
    ((poleStep a b n)^[k] s - n) ⬝ᵥ ((poleStep a b n)^[k] s - n) ≤
      rhoCap a b z₀ ^ k * ((s - n) ⬝ᵥ (s - n)) := by
  have hz1 : z₀ ≤ 1 := hz.trans (sphere_dot_bounds hn hs).2
  have hc := rhoCap_nonneg (a := a) hb hz1 h0
  induction k with
  | zero => exact ⟨hs, hz, by simp⟩
  | succ k ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [poleStep_normSq, i1], i2.trans (poleStep_dot_ge a hb.le hb1.le hn i1), ?_⟩
    rw [poleStep_dist_sq a b hn i1, pow_succ', mul_assoc]
    exact mul_le_mul (rho_le_rhoCap hb hb1 h0 i2 (sphere_dot_bounds hn i1).2) i3
      (dot_self_nonneg _) hc

/-! ### Linearisation of the discrete step -/

/-- The derivative of the step at the pole on tangent vectors: multiplication by
`(1 - 2b + ia)/(1 - ia)` in the tangent plane. -/
def poleStepLin (a b : K) (n δ : Fin 3 → K) : Fin 3 → K :=
  ((1 - 2 * b - a ^ 2) / (1 + a ^ 2)) • δ + (2 * a * (1 - b) / (1 + a ^ 2)) • (n ⨯₃ δ)

end Ordered

/-- `‖dG δ‖² = q² ‖δ‖²` exactly, with the same `q²` as the nonlinear limit `ρ(1)`. -/
theorem poleStepLin_normSq (a b : ℝ) {n δ : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hδ : n ⬝ᵥ δ = 0) :
    poleStepLin a b n δ ⬝ᵥ poleStepLin a b n δ = rho a b 1 * (δ ⬝ᵥ δ) := by
  have h1 : (poleStepLin a b n δ) ⬝ᵥ (poleStepLin a b n δ) =
      (((1 - 2 * b - a ^ 2) / (1 + a ^ 2)) ^ 2 + (2 * a * (1 - b) / (1 + a ^ 2)) ^ 2) *
        (δ ⬝ᵥ δ) := by
    have h2 : (poleStepLin a b n δ) ⬝ᵥ (poleStepLin a b n δ) =
        ((1 - 2 * b - a ^ 2) / (1 + a ^ 2)) ^ 2 * (δ ⬝ᵥ δ) +
        (2 * a * (1 - b) / (1 + a ^ 2)) ^ 2 * ((n ⬝ᵥ n) * (δ ⬝ᵥ δ) - (n ⬝ᵥ δ) ^ 2) := by
      simp only [poleStepLin, vec3_dotProduct, cross_zero_apply, cross_one_apply,
        cross_two_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2, hn, hδ]
    ring
  rw [h1, rho]
  congr 1
  have hd : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [one_pow, sub_self, mul_zero, add_zero]
  field_simp
  ring

/-- `poleStepLin` really is the directional derivative of the nonlinear step at the pole. -/
theorem poleStep_hasDerivAt_pole (a b : ℝ) {n δ : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hδ : n ⬝ᵥ δ = 0) :
    HasDerivAt (fun ε : ℝ => poleStep a b n (n + ε • δ)) (poleStepLin a b n δ) 0 := by
  set u₂ : Fin 3 → ℝ := (b • (δ ⨯₃ n)) ⨯₃ δ with hu₂
  set u₁ : Fin 3 → ℝ := a • (n ⨯₃ δ) + (b • (δ ⨯₃ n)) ⨯₃ n with hu₁
  set P : ℝ := (δ ⨯₃ n) ⬝ᵥ (δ ⨯₃ n) with hP
  let g : ℝ → Fin 3 → ℝ := fun ε => δ + (2 / (1 + (a ^ 2 + ε ^ 2 * (b ^ 2 * P)))) •
    ((u₁ + (a • n) ⨯₃ u₁) + ε • (u₂ + (a • n) ⨯₃ u₂ + (b • (δ ⨯₃ n)) ⨯₃ u₁)
      + ε ^ 2 • ((b • (δ ⨯₃ n)) ⨯₃ u₂))
  have hP0 : 0 ≤ P := dot_self_nonneg _
  have hstep : ∀ ε : ℝ, poleStep a b n (n + ε • δ) = n + ε • g ε := by
    intro ε
    have hΩ : a • n + b • ((n + ε • δ) ⨯₃ n) = a • n + ε • (b • (δ ⨯₃ n)) := by
      apply ext3 <;> simp only [cross_zero_apply, cross_one_apply, cross_two_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    have hΩ2 : (a • n + ε • (b • (δ ⨯₃ n))) ⬝ᵥ (a • n + ε • (b • (δ ⨯₃ n))) =
        a ^ 2 + ε ^ 2 * (b ^ 2 * P) := by
      have : (a • n + ε • (b • (δ ⨯₃ n))) ⬝ᵥ (a • n + ε • (b • (δ ⨯₃ n))) =
          a ^ 2 * (n ⬝ᵥ n) + ε ^ 2 * (b ^ 2 * P) := by
        simp only [hP, vec3_dotProduct, cross_zero_apply, cross_one_apply, cross_two_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, hn, mul_one]
    rw [poleStep, hΩ, rodrigues, hΩ2]
    simp only [g]
    generalize 2 / (1 + (a ^ 2 + ε ^ 2 * (b ^ 2 * P))) = c
    apply ext3 <;> simp only [hu₁, hu₂, cross_zero_apply, cross_one_apply, cross_two_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hg0 : g 0 = poleStepLin a b n δ := by
    have hd : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
    have hW : u₁ + (a • n) ⨯₃ u₁ = (a * (1 - b)) • (n ⨯₃ δ) - (b + a ^ 2) • δ := by
      rw [vec3_dotProduct] at hn hδ
      apply ext3 <;> simp only [hu₁, cross_zero_apply, cross_one_apply, cross_two_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · linear_combination (-(b + a ^ 2) * δ 0 - a * b * (n 1 * δ 2 - n 2 * δ 1)) * hn
          + ((b + a ^ 2) * n 0) * hδ
      · linear_combination (-(b + a ^ 2) * δ 1 - a * b * (n 2 * δ 0 - n 0 * δ 2)) * hn
          + ((b + a ^ 2) * n 1) * hδ
      · linear_combination (-(b + a ^ 2) * δ 2 - a * b * (n 0 * δ 1 - n 1 * δ 0)) * hn
          + ((b + a ^ 2) * n 2) * hδ
    simp only [g, hW, poleStepLin]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hgc : ContinuousAt g 0 := by
    have hne : ∀ ε : ℝ, (1 + (a ^ 2 + ε ^ 2 * (b ^ 2 * P))) ≠ 0 := fun ε => by positivity
    have : Continuous g := by
      refine continuous_const.add (Continuous.smul (continuous_const.div (by fun_prop) hne) ?_)
      exact (continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_pow 2).smul continuous_const)
    exact this.continuousAt
  rw [hasDerivAt_iff_tendsto_slope, ← hg0]
  refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := hε
  rw [slope_def_module, hstep, hstep]
  simp [smul_smul, inv_mul_cancel₀ hε']

/-- The nonlinear factor converges to the linearised one at the pole, so `q²` is the exact (not
merely an upper bound for the) local contraction factor. -/
theorem rho_tendsto_pole (h γ α η : ℝ) :
    Tendsto (rho (h * γ * η / 2) (h * α * η / 2)) (𝓝 1) (𝓝 (qStepSq h γ α η)) := by
  rw [← rho_one]
  have hd : 1 + (h * γ * η / 2) ^ 2 + (h * α * η / 2) ^ 2 * (1 - (1 : ℝ) ^ 2) ≠ 0 := by
    rw [one_pow, sub_self, mul_zero, add_zero]; positivity
  have : ContinuousAt (rho (h * γ * η / 2) (h * α * η / 2)) (1 : ℝ) := by
    unfold rho
    exact continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop) hd)
  exact this.tendsto

/-- **Global convergence off the antipode**: for `0 < hαη < 2`, every start on the sphere except
`-n` converges to the aligned pole. -/
theorem llgStep_tendsto_pole {h γ α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hh : 0 < h)
    (hh2 : h < 2 / (α * η)) {n s : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hs : s ⬝ᵥ s = 1)
    (hne : s ≠ -n) : Tendsto (fun k => (llgStep h γ α (η • n))^[k] s) atTop (𝓝 n) := by
  have hfun : llgStep h γ α (η • n) = poleStep (h * γ * η / 2) (h * α * η / 2) n :=
    funext fun s => llgStep_eq_poleStep h γ α η n s
  rw [hfun]
  set a := h * γ * η / 2
  set b := h * α * η / 2 with hbdef
  have hb : 0 < b := by positivity
  have hb1 : b < 1 := by
    have := (lt_div_iff₀ (mul_pos hα hη)).1 hh2
    rw [hbdef]; linarith
  have hz : -1 < s ⬝ᵥ n := by
    refine lt_of_le_of_ne (sphere_dot_bounds hn hs).1 fun h => hne ?_
    have h2 : (s + n) ⬝ᵥ (s + n) = 0 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm n s, hn, hs, ← h]
      norm_num
    exact eq_neg_of_add_eq_zero_left (dot_self_eq_zero.1 h2)
  have hlim : Tendsto (fun k : ℕ => rhoCap a b (s ⬝ᵥ n) ^ k * ((s - n) ⬝ᵥ (s - n))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (rhoCap_nonneg hb (sphere_dot_bounds hn hs).2 hz.le) (rhoCap_lt_one hb hb1 hz)).mul_const
        ((s - n) ⬝ᵥ (s - n))
  have hsq : Tendsto (fun k : ℕ => ((poleStep a b n)^[k] s - n) ⬝ᵥ ((poleStep a b n)^[k] s - n))
      atTop (𝓝 0) :=
    squeeze_zero (fun k => dot_self_nonneg _)
      (fun k => (poleStep_iterate_dist_sq hb hb1 hz.le hn hs le_rfl k).2.2) hlim
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsqrt
  rw [Real.dist_eq]
  apply Real.abs_le_sqrt
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => ((poleStep a b n)^[k] s - n) j *
    ((poleStep a b n)^[k] s - n) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

end LlgEwald
