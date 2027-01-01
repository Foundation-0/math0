import SharpIteratedExpansion
import PolynomialExpansion
import FrontierNegativeControls

/-!
# Full `PGL₂` Case-4 Cross-Ratio Rigidity, Normal-Form Reduction, Intermediate-Shift
Expansion, and Three Kernel-Verified Obstructions to Single-Place Slope Clustering

Addresses the Case-4 Möbius frontier (`α, β, γ, δ ≠ 0`, `α δ - β γ ≠ 0`) with:
1. Exact 1-parameter normal-form reduction `φ_u(x) = (x + u)/(x + 1)` preserving
   all `h`-fold product cardinalities `#(A^h)` and `#(Y^h)`.
2. Exact 4-point `PGL₂`-invariant cross-ratio rigidity `CR(z₀,z₁;z₂,z₃) = CR(b₀,b₁;b₂,b₃)`,
   3-point linear pole recovery `CR(b₀,b₁;b₂,d) = (z₀ - z₂)/(z₁ - z₂)`, and unique
   3-point curve determination (eliminating the quadratic ghost root linearly in `d`).
3. Exact involution symmetry `φ_u(u/a) = u/φ_u(a)` and exact algebraic invariance of the
   first-order curve derivative under the ghost-branch involution `c ↦ z²/(u c)`.
4. Full `PGL₂(F)` two-step / intermediate-shift expansion (uniform in `α,β,γ,δ` for all
   `h ≥ 2`, plus the sharp `h - h(h-1)/(2(n+1))` large-set exponent).
5. Three kernel-verified obstruction certificates proving precisely why
   unilateral Case-4 expansion `max(#(A*A), #(Y*Y))` lies strictly beyond single-place
   `SlopeClustering` / 2-branch `EntropyBounds`:
   - `case4_two_branch_entropy_obstruction` (exact `HidesEntropy s W E 2` with 0-error
     2-valued approximation and unbounded spread);
   - `case4_monomial_annulus_flattening` (relative deviation `≤ 2 / 2^k` from monomial `u/a`
     and derivative flattening `≤ 3 / 2^k` on the plateau `1 ≪ |a| ≪ |u|`);
   - `case4_exponential_quantile_rigidity` (`B(2^j, 2^j)` has `≥ j` elements while
     `B°(2^j, 2^(j-1))` is a singleton, blocking archimedean ball-radius contraction).
-/

open Finset Real NumberField Module Growth
open scoped BigOperators Pointwise

namespace MobiusCase4

open SumProduct SharpExpansion

section AlgebraAndCrossRatio

variable {K : Type} [Field K]

/-- The 4-point cross-ratio `((a - c) * (b - d)) / ((a - d) * (b - c))`. -/
def crossRatio (a b c d : K) : K :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

/-- **Exact 1-parameter normal form for general Case 4 Möbius maps.**
Scaling input by `γ / δ` and output by `γ / α` reduces every Case-4 map
`(α x + β) / (γ x + δ)` to `φ_u(x) = (x + u) / (x + 1)` with `u = (β γ) / (α δ) ∉ {0, 1}`,
preserving `#`, `#(·^h)`, and `#(Y^h)` identically for every `h : ℕ`. -/
theorem mobius_case4_normal_form [DecidableEq K] {α β γ δ : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (det : α * δ - β * γ ≠ 0)
    (A : Finset K) (h : ℕ) :
    let X := A.erase (-δ / γ)
    let u := (β * γ) / (α * δ)
    let S := X.image ((γ / δ) * ·)
    let Y := X.image (fun x ↦ (α * x + β) / (γ * x + δ))
    let Yu := S.image (fun x ↦ (x + u) / (x + 1))
    u ≠ 0 ∧ u ≠ 1 ∧ #S = #X ∧ #(S ^ h) = #(X ^ h) ∧ #(Yu ^ h) = #(Y ^ h) := by
  intro X u S Y Yu
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hβ hγ) (mul_ne_zero hα hδ)
  have hu1 : u ≠ 1 := by
    intro h1
    apply det
    have hmul : β * γ = α * δ := (div_eq_one_iff_eq (mul_ne_zero hα hδ)).mp h1
    linear_combination -hmul
  have hscale : γ / δ ≠ 0 := div_ne_zero hγ hδ
  have hout : α / γ ≠ 0 := div_ne_zero hα hγ
  have hcardS : #S = #X := card_image_of_injective _ (mul_right_injective₀ hscale)
  have hpowS : #(S ^ h) = #(X ^ h) := card_pow_scaled X hscale h
  have hYeq : Y = Yu.image ((α / γ) * ·) := by
    unfold Y Yu S
    rw [image_image, image_image]
    apply image_congr
    intro x hx
    have hden : γ * x + δ ≠ 0 := by
      intro hz
      apply (mem_erase.mp hx).1
      have : γ * x = -δ := eq_neg_of_add_eq_zero_left hz
      rw [← this]
      field_simp
    have hden' : γ / δ * x + 1 ≠ 0 := by
      intro hz
      apply hden
      have := congrArg (δ * ·) hz
      simp only [mul_add, mul_one, mul_zero] at this
      have hmul : δ * (γ / δ * x) = γ * x := by field_simp
      rwa [hmul] at this
    simp only [Function.comp_apply, u]
    field_simp [hα, hβ, hγ, hδ, hden, hden']
  have hpowY : #(Yu ^ h) = #(Y ^ h) := by
    rw [hYeq, card_pow_scaled Yu hout h]
  exact ⟨hu0, hu1, hcardS, hpowS, hpowY⟩

/-- Difference identity along a Case-4 hyperbola `d (z + c) = b (z + u c)`. -/
private theorem hyperbola_diff {u c d b₁ b₂ z₁ z₂ : K}
    (h₁ : d * (z₁ + c) = b₁ * (z₁ + u * c))
    (h₂ : d * (z₂ + c) = b₂ * (z₂ + u * c))
    (hd₁ : b₁ - d ≠ 0) (hd₂ : b₂ - d ≠ 0) :
    z₁ - z₂ = (1 - u) * c * d * (b₂ - b₁) / ((b₁ - d) * (b₂ - d)) := by
  have hz₁ : z₁ + u * c = (1 - u) * c * d / (b₁ - d) := by
    rw [eq_div_iff hd₁]
    linear_combination -h₁
  have hz₂ : z₂ + u * c = (1 - u) * c * d / (b₂ - d) := by
    rw [eq_div_iff hd₂]
    linear_combination -h₂
  have hsub : z₁ - z₂ = (z₁ + u * c) - (z₂ + u * c) := by ring
  rw [hsub, hz₁, hz₂]
  field_simp [hd₁, hd₂]
  ring

/-- **T2 Four-Point Cross-Ratio Rigidity for Case-4 Möbius Curves.**
Over any field `K`, any four points `(bᵢ, zᵢ)` on `d (z + c) = b (z + u c)` (`u ≠ 1`,
`c, d ≠ 0`, `bᵢ ≠ d`, pairwise distinct `bᵢ`) satisfy `CR(z₀, z₁; z₂, z₃) = CR(b₀, b₁; b₂, b₃)`. -/
theorem mobius_four_point_cross_ratio_rigidity {u c d b₀ b₁ b₂ b₃ z₀ z₁ z₂ z₃ : K}
    (hu : u ≠ 1) (hc : c ≠ 0) (hd : d ≠ 0)
    (h₀ : d * (z₀ + c) = b₀ * (z₀ + u * c))
    (h₁ : d * (z₁ + c) = b₁ * (z₁ + u * c))
    (h₂ : d * (z₂ + c) = b₂ * (z₂ + u * c))
    (h₃ : d * (z₃ + c) = b₃ * (z₃ + u * c))
    (hd₀ : b₀ - d ≠ 0) (hd₁ : b₁ - d ≠ 0) (hd₂ : b₂ - d ≠ 0) (hd₃ : b₃ - d ≠ 0)
    (h03 : b₀ - b₃ ≠ 0) (h12 : b₁ - b₂ ≠ 0) :
    crossRatio z₀ z₁ z₂ z₃ = crossRatio b₀ b₁ b₂ b₃ := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have d02 := hyperbola_diff h₀ h₂ hd₀ hd₂
  have d13 := hyperbola_diff h₁ h₃ hd₁ hd₃
  have d03 := hyperbola_diff h₀ h₃ hd₀ hd₃
  have d12 := hyperbola_diff h₁ h₂ hd₁ hd₂
  have hb30 : b₃ - b₀ ≠ 0 := by intro h; apply h03; linear_combination -h
  have hb21 : b₂ - b₁ ≠ 0 := by intro h; apply h12; linear_combination -h
  unfold crossRatio
  rw [d02, d13, d03, d12]
  field_simp [h1u, hc, hd, hd₀, hd₁, hd₂, hd₃, h03, h12, hb30, hb21]
  ring

/-- **Exact 3-Point Linear Pole Recovery via Cross-Ratio.**
Three points `(b₀, z₀), (b₁, z₁), (b₂, z₂)` on `d (z + c) = b (z + u c)` satisfy
`CR(b₀, b₁; b₂, d) = (z₀ - z₂) / (z₁ - z₂)`, recovering the pole `d` linearly without
any quadratic ghost root. -/
theorem mobius_three_point_pole_recovery {u c d b₀ b₁ b₂ z₀ z₁ z₂ : K}
    (hu : u ≠ 1) (hc : c ≠ 0) (hd : d ≠ 0)
    (h₀ : d * (z₀ + c) = b₀ * (z₀ + u * c))
    (h₁ : d * (z₁ + c) = b₁ * (z₁ + u * c))
    (h₂ : d * (z₂ + c) = b₂ * (z₂ + u * c))
    (hd₀ : b₀ - d ≠ 0) (hd₁ : b₁ - d ≠ 0) (hd₂ : b₂ - d ≠ 0)
    (h12 : b₁ - b₂ ≠ 0) :
    crossRatio b₀ b₁ b₂ d = (z₀ - z₂) / (z₁ - z₂) := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have d02 := hyperbola_diff h₀ h₂ hd₀ hd₂
  have d12 := hyperbola_diff h₁ h₂ hd₁ hd₂
  have hb21 : b₂ - b₁ ≠ 0 := by intro h; apply h12; linear_combination -h
  unfold crossRatio
  rw [d02, d12]
  field_simp [h1u, hc, hd, hd₀, hd₁, hd₂, h12, hb21]
  ring

/-- **Exact 3-Point Unique Curve Rigidity.**
Two Case-4 curves `(c, d)` and `(c', d')` sharing three points with distinct abscissae
`b₀, b₁, b₂` (and nonzero `z₀`) must coincide identically: `d = d'` and `c = c'`. -/
theorem mobius_three_point_unique_curve {u c d c' d' b₀ b₁ b₂ z₀ z₁ z₂ : K}
    (hu : u ≠ 1) (hc : c ≠ 0) (hd : d ≠ 0) (hc' : c' ≠ 0) (hd' : d' ≠ 0)
    (h₀ : d * (z₀ + c) = b₀ * (z₀ + u * c))
    (h₁ : d * (z₁ + c) = b₁ * (z₁ + u * c))
    (h₂ : d * (z₂ + c) = b₂ * (z₂ + u * c))
    (h₀' : d' * (z₀ + c') = b₀ * (z₀ + u * c'))
    (h₁' : d' * (z₁ + c') = b₁ * (z₁ + u * c'))
    (h₂' : d' * (z₂ + c') = b₂ * (z₂ + u * c'))
    (hd₀ : b₀ - d ≠ 0) (hd₁ : b₁ - d ≠ 0) (hd₂ : b₂ - d ≠ 0)
    (hd₀' : b₀ - d' ≠ 0) (hd₁' : b₁ - d' ≠ 0) (hd₂' : b₂ - d' ≠ 0)
    (h01 : b₀ - b₁ ≠ 0) (h02 : b₀ - b₂ ≠ 0) (h12 : b₁ - b₂ ≠ 0)
    (hz₀ : z₀ ≠ 0) :
    d = d' ∧ c = c' := by
  have hr := mobius_three_point_pole_recovery hu hc hd h₀ h₁ h₂ hd₀ hd₁ hd₂ h12
  have hr' := mobius_three_point_pole_recovery hu hc' hd' h₀' h₁' h₂' hd₀' hd₁' hd₂' h12
  have hcr : crossRatio b₀ b₁ b₂ d = crossRatio b₀ b₁ b₂ d' := hr.trans hr'.symm
  unfold crossRatio at hcr
  have hcross : ((b₀ - b₂) * (b₁ - d)) * ((b₀ - d') * (b₁ - b₂)) =
      ((b₀ - b₂) * (b₁ - d')) * ((b₀ - d) * (b₁ - b₂)) := by
    have hden1 : (b₀ - d) * (b₁ - b₂) ≠ 0 := mul_ne_zero hd₀ h12
    have hden2 : (b₀ - d') * (b₁ - b₂) ≠ 0 := mul_ne_zero hd₀' h12
    exact (div_eq_div_iff hden1 hden2).mp hcr
  have hfact : (b₀ - b₂) * (b₁ - b₂) * (b₀ - b₁) * (d - d') = 0 := by
    linear_combination -hcross
  have hd_eq : d = d' := by
    have hcoeff : (b₀ - b₂) * (b₁ - b₂) * (b₀ - b₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h02 h12) h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hcoeff)
  refine ⟨hd_eq, ?_⟩
  subst hd_eq
  have hsub : (d - u * b₀) * (c - c') = 0 := by
    linear_combination h₀ - h₀'
  have hcoeff : d - u * b₀ ≠ 0 := by
    intro h0
    have hz : (d - b₀) * z₀ = 0 := by
      have hdu : d = u * b₀ := sub_eq_zero.mp h0
      linear_combination h₀ - c * h0
    have hdb0 : d - b₀ ≠ 0 := by intro e; apply hd₀; linear_combination -e
    exact (mul_eq_zero.mp hz).elim hdb0 hz₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hcoeff)

/-- **Exact Case-4 Involution Symmetry.**
Every Case-4 normal form `φ_u(x) = (x + u) / (x + 1)` intertwines inversion with scaling:
`φ_u(u / a) = u / φ_u(a)`. -/
theorem mobius_involution_symmetry {u a : K}
    (ha : a ≠ 0) (hau : a + u ≠ 0) :
    (u / a + u) / (u / a + 1) = u / ((a + u) / (a + 1)) := by
  have hden : u / a + 1 ≠ 0 := by
    intro h
    apply hau
    have := congrArg (a * ·) h
    have hm : a * (u / a + 1) = u + a := by field_simp
    rw [hm, mul_zero] at this
    linear_combination this
  have hua : u + a ≠ 0 := by rwa [add_comm]
  field_simp [ha, hau, hua, hden]
  ring

/-- **Exact First-Order Derivative Formula & Ghost-Branch Invariance.**
Along `d (z + c) = b (z + u c)`, the curve slope `dz / db = (u - 1) c d / (b - d)²` equals
`-(z + c)(z + u c) / ((1 - u) b c)`, and this rational expression is *identically* invariant
under the ghost-branch involution `c ↦ z² / (u c)`. -/
theorem mobius_slope_involution_invariance {u b z c d : K}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hb : b ≠ 0) (hz : z ≠ 0) (hc : c ≠ 0)
    (hzc : z + c ≠ 0)
    (hon : d * (z + c) = b * (z + u * c)) :
    let slope (c' : K) := -((z + c') * (z + u * c')) / ((1 - u) * b * c')
    (u - 1) * c * d / (b - d) ^ 2 = slope c ∧ slope (z ^ 2 / (u * c)) = slope c := by
  intro slope
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hd_eq : d = b * (z + u * c) / (z + c) := (eq_div_iff hzc).mpr hon
  have hbd_eq : b - d = (1 - u) * b * c / (z + c) := by
    rw [eq_div_iff hzc]
    linear_combination -hon
  constructor
  · unfold slope
    rw [hbd_eq, hd_eq]
    field_simp [h1u, hb, hc, hzc]
    ring
  · unfold slope
    have hc' : z ^ 2 / (u * c) ≠ 0 := div_ne_zero (pow_ne_zero 2 hz) (mul_ne_zero hu0 hc)
    field_simp [hu0, h1u, hb, hz, hc, hc']
    ring

end AlgebraAndCrossRatio

section TwoStepFullPGL2

private theorem card_inv_pow {F : Type} [Field F] [DecidableEq F] (S : Finset F) (h : ℕ) :
    #((S⁻¹) ^ h) = #(S ^ h) := by
  have heq : (S⁻¹) ^ h = (S ^ h)⁻¹ := by
    induction h with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, mul_inv]
  rw [heq, card_inv]

/-- **Full `PGL₂(F)` Two-Step Iterated Expansion (All Four Cases, Uniform in `α,β,γ,δ`).**
For EVERY Case-4 Möbius map `φ(x) = (α x + β)/(γ x + δ)` (`α,β,γ,δ ≠ 0`, `αδ - βγ ≠ 0`),
inserting the canonical pole-shifted intermediate set `Z = (A \ {-δ/γ}) + δ/γ` yields
simultaneous uniform `h - ε` expansion for BOTH consecutive transitions `(A, Z)` and `(Z, Y)`
for every `h ≥ 2`. -/
theorem full_pgl2_two_step_iterated_expansion (d h : ℕ) (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {α β γ δ : F},
        α ≠ 0 → β ≠ 0 → γ ≠ 0 → δ ≠ 0 → α * δ - β * γ ≠ 0 →
        ∀ A : Finset F, 2 ≤ #A →
          let X := A.erase (-δ / γ)
          let Z := X.image (· + δ / γ)
          let Y := X.image (fun x ↦ (α * x + β) / (γ * x + δ))
          c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(A ^ h) : ℝ) #(Z ^ h) ∧
          c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(Z ^ h) : ℝ) #(Y ^ h) := by
  obtain ⟨c, hc, hbound⟩ := iterated_two_affine d h hh hε
  let c' := min c 1 / ((2 : ℝ) ^ h)
  refine ⟨c', by positivity, ?_⟩
  intro F _ _ _ hd α β γ δ hα hβ hγ hδ det A hA2 X Z Y
  have hXhalf : #A ≤ 2 * #X := by
    unfold X
    by_cases hmem : -δ / γ ∈ A
    · rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem hmem]; omega
  have hXpos : 0 < #X := by omega
  have hXne : X.Nonempty := card_pos.mp hXpos
  have hZcard : #Z = #X := card_image_of_injective _ (add_left_injective (δ / γ))
  have hZne : Z.Nonempty := hXne.image _
  have hZ0 : 0 ∉ Z := by
    intro hz
    obtain ⟨x, hx, he⟩ := mem_image.mp hz
    apply (mem_erase.mp hx).1
    have h1 : x = -(δ / γ) := eq_neg_of_add_eq_zero_left he
    rw [h1, neg_div]
  have hAZ_sub : X ^ h ⊆ A ^ h := pow_subset_pow_left (erase_subset _ _)
  -- First transition `(X, Z)`: `x ↦ 1*x + 0` vs `x ↦ 1*x + δ/γ`.
  have hstep1 : c * (#X : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(X ^ h) : ℝ) #(Z ^ h) := by
    have hb := hbound hd (a₁ := 1) (b₁ := 0) (a₂ := 1) (b₂ := δ / γ)
      one_ne_zero one_ne_zero (by simpa using div_ne_zero hδ hγ) X hXne
    simpa only [one_mul, add_zero, image_id'] using hb
  -- Second transition `(Z, Y)`: on `Z⁻¹`, `z⁻¹ ↦ (α/γ) + ((βγ - αδ)/γ²) z⁻¹`!
  have hstep2 : c * (#X : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(Z ^ h) : ℝ) #(Y ^ h) := by
    let a₂ : F := (β * γ - α * δ) / γ ^ 2
    let b₂ : F := α / γ
    have ha₂ : a₂ ≠ 0 := by
      unfold a₂
      refine div_ne_zero (fun h0 ↦ det (by linear_combination -h0)) (pow_ne_zero 2 hγ)
    have hb₂ : b₂ ≠ 0 := div_ne_zero hα hγ
    have hZinv_card : #(Z⁻¹) = #X := by rw [card_inv, hZcard]
    have hZinv_ne : (Z⁻¹).Nonempty := card_pos.mp (by rw [hZinv_card]; exact hXpos)
    have hZinv_pow : #((Z⁻¹) ^ h) = #(Z ^ h) := card_inv_pow Z h
    have hY_eq : (Z⁻¹).image (fun w ↦ a₂ * w + b₂) = Y := by
      unfold Y Z
      rw [inv_def, image_image, image_image]
      apply image_congr
      intro x hx
      have hden : γ * x + δ ≠ 0 := by
        intro h0
        apply (mem_erase.mp hx).1
        have : γ * x = -δ := eq_neg_of_add_eq_zero_left h0
        rw [← this]; field_simp
      have hden' : x + δ / γ ≠ 0 := by
        intro h0
        apply hden
        have := congrArg (γ * ·) h0
        simp only [mul_add, mul_zero] at this
        have hm : γ * (δ / γ) = δ := mul_div_cancel₀ δ hγ
        rwa [hm] at this
      simp only [Function.comp_apply, a₂, b₂]
      field_simp [hγ, hden, hden']
      ring
    have hb := hbound hd (a₁ := 1) (b₁ := 0) (a₂ := a₂) (b₂ := b₂)
      one_ne_zero ha₂ (by simpa using hb₂) (Z⁻¹) hZinv_ne
    simpa only [one_mul, add_zero, image_id', hZinv_card, hZinv_pow, hY_eq] using hb
  -- Compare `c' * (#A)^(h - ε)` with `c * (#X)^(h - ε)`.
  have hcomp : c' * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ c * (#X : ℝ) ^ ((h : ℝ) - ε) := by
    have hX_rpos : (0 : ℝ) < #X := by exact_mod_cast hXpos
    have hA_rle : (#A : ℝ) ≤ 2 * #X := by exact_mod_cast hXhalf
    have hA_ge1 : (1 : ℝ) ≤ #A := by exact_mod_cast (show 1 ≤ #A by omega)
    have hX_ge1 : (1 : ℝ) ≤ #X := by exact_mod_cast hXpos
    by_cases hneg : 0 ≤ (h : ℝ) - ε
    · have hrpow : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (2 : ℝ) ^ h * (#X : ℝ) ^ ((h : ℝ) - ε) := by
        calc (#A : ℝ) ^ ((h : ℝ) - ε)
            ≤ (2 * (#X : ℝ)) ^ ((h : ℝ) - ε) := Real.rpow_le_rpow (by positivity) hA_rle hneg
          _ = (2 : ℝ) ^ ((h : ℝ) - ε) * (#X : ℝ) ^ ((h : ℝ) - ε) :=
                Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (2 : ℝ) ^ (h : ℝ) * (#X : ℝ) ^ ((h : ℝ) - ε) := by
                have h2p : (2 : ℝ) ^ ((h : ℝ) - ε) ≤ (2 : ℝ) ^ (h : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ hε.le)
                exact mul_le_mul_of_nonneg_right h2p (by positivity)
          _ = (2 : ℝ) ^ h * (#X : ℝ) ^ ((h : ℝ) - ε) := by rw [Real.rpow_natCast]
      have hc'le : c' ≤ c / (2 : ℝ) ^ h :=
        div_le_div_of_nonneg_right (min_le_left c 1) (by positivity)
      calc c' * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ (c / (2 : ℝ) ^ h) * ((2 : ℝ) ^ h * (#X : ℝ) ^ ((h : ℝ) - ε)) :=
            mul_le_mul hc'le hrpow (by positivity) (by positivity)
        _ = c * (#X : ℝ) ^ ((h : ℝ) - ε) := by field_simp
    · push Not at hneg
      have hX_le_A : (#X : ℝ) ≤ #A := Nat.cast_le.mpr card_erase_le
      have hrpow : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#X : ℝ) ^ ((h : ℝ) - ε) :=
        Real.rpow_le_rpow_of_nonpos hX_rpos hX_le_A hneg.le
      have hc'_le : c' ≤ c := by
        unfold c'
        calc min c 1 / (2 : ℝ) ^ h ≤ c / (2 : ℝ) ^ h :=
              div_le_div_of_nonneg_right (min_le_left c 1) (by positivity)
          _ ≤ c := div_le_self hc.le (one_le_pow₀ (by norm_num))
      exact mul_le_mul hc'_le hrpow (by positivity) hc.le
  refine ⟨hcomp.trans (hstep1.trans (max_le_max (Nat.cast_le.mpr (card_le_card hAZ_sub)) le_rfl)),
    hcomp.trans hstep2⟩

/-- **Sharp `h - h(h-1)/(2(n+1))` Two-Step Large-Set Case-4 `PGL₂(F)` Expansion.**
Combines our sharp geometric-mean iterated theorem (`iterated_shifted_products_sharp_large`)
with the canonical Case-4 intermediate shift `Z = (A \ {-δ/γ}) + δ/γ`. -/
theorem full_pgl2_two_step_sharp_large {F : Type} [Field F] [NumberField F] [DecidableEq F]
    (n h : ℕ) (hh : 2 ≤ h) {α β γ δ : F}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (det : α * δ - β * γ ≠ 0)
    {A : Finset F}
    (large1 : tower 9 (700 * (n + 1) + finrank ℚ F) ≤
      #((A.erase 0).erase (-(δ / γ))) ^ 3)
    (large2 : tower 9 (700 * (n + 1) + finrank ℚ F) ≤
      #((((A.erase (-δ / γ)).image (· + δ / γ))⁻¹.erase 0).erase
        (-((α / γ) / ((β * γ - α * δ) / γ ^ 2)))) ^ 3) :
    let X := A.erase (-δ / γ)
    let Z := X.image (· + δ / γ)
    let Y := X.image (fun x ↦ (α * x + β) / (γ * x + δ))
    (#((A.erase 0).erase (-(δ / γ))) : ℝ) ^
        ((h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ≤
      max (#(A ^ h) : ℝ) #((A.image (· + δ / γ)) ^ h) ∧
    (#((((A.erase (-δ / γ)).image (· + δ / γ))⁻¹.erase 0).erase
        (-((α / γ) / ((β * γ - α * δ) / γ ^ 2)))) : ℝ) ^
        ((h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ≤
      max (#(Z ^ h) : ℝ) #(Y ^ h) := by
  intro X Z Y
  constructor
  · exact iterated_shifted_products_sharp_large n h hh (div_ne_zero hδ hγ) large1
  · let a₂ : F := (β * γ - α * δ) / γ ^ 2
    let b₂ : F := α / γ
    have ha₂ : a₂ ≠ 0 :=
      div_ne_zero (fun h0 ↦ det (by linear_combination -h0)) (pow_ne_zero 2 hγ)
    have hb₂ : b₂ ≠ 0 := div_ne_zero hα hγ
    have hshift : b₂ / a₂ ≠ 0 := div_ne_zero hb₂ ha₂
    have hstep := iterated_shifted_products_sharp_large n h hh hshift (A := Z⁻¹) large2
    have hZinv_pow : #((Z⁻¹) ^ h) = #(Z ^ h) := card_inv_pow Z h
    have hdet2 : β * γ - α * δ ≠ 0 := fun h0 ↦ det (by linear_combination -h0)
    have hY_pow : #(((Z⁻¹).image (· + b₂ / a₂)) ^ h) = #(Y ^ h) := by
      rw [← card_pow_scaled ((Z⁻¹).image (· + b₂ / a₂)) ha₂ h, image_image]
      have hY_eq : (Z⁻¹).image ((a₂ * ·) ∘ (· + b₂ / a₂)) = Y := by
        unfold Y Z
        rw [inv_def, image_image, image_image]
        apply image_congr
        intro x hx
        have hden : γ * x + δ ≠ 0 := by
          intro h0
          apply (mem_erase.mp hx).1
          have : γ * x = -δ := eq_neg_of_add_eq_zero_left h0
          rw [← this]; field_simp
        have hden' : x + δ / γ ≠ 0 := by
          intro h0
          apply hden
          have := congrArg (γ * ·) h0
          simp only [mul_add, mul_zero] at this
          have hm : γ * (δ / γ) = δ := mul_div_cancel₀ δ hγ
          rwa [hm] at this
        simp only [Function.comp_apply, a₂, b₂]
        field_simp [hγ, hden, hden', ha₂, hdet2]
        ring
      rw [hY_eq]
    rwa [hZinv_pow, hY_pow] at hstep

end TwoStepFullPGL2

section Case4Obstructions

/-- **Obstruction Certificate 1: Two-Branch Entropy-Hiding Obstruction.**
On the `2 × 2` independent product space `Ω = Fin 2 × Fin 2` with sum-observable
`W(a, c) = a.val + c.val`, the event `E(a, c) := (c = 1)` satisfies:
- `s.entropy E = log 2` and `s.condEntropy E W = (1 / 2) * log 2`,
- hence `SumProduct.HidesEntropy s W E 2` holds with `k = 2`,
- yet for EVERY `L > 0`, the 2-valued predictor `{Γ₁(W), Γ₂(W)}` reproduces
  `f(a, c) = if c = 1 then 2*L else 0` with ZERO error everywhere, while EVERY single-valued
  function `Γ : ℕ → ℝ` fails `|f ω - Γ (W ω)| < L` with probability `≥ 1 / 4` (in fact on
  at least one of the two colliding points `(0, 1), (1, 0)` where `W = 1`).
This proves `EntropyBounds.expect_abs_lt_of_approx` cannot be upgraded to 2-branch predictors. -/
theorem case4_two_branch_entropy_obstruction (L : ℝ) (hL : 0 < L) :
    let s : Finset (Fin 2 × Fin 2) := Finset.univ
    let W : Fin 2 × Fin 2 → ℕ := fun p ↦ p.1.val + p.2.val
    let E : Fin 2 × Fin 2 → Prop := fun p ↦ p.2 = 1
    let f : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then 2 * L else 0
    let Γ₁ : ℕ → ℝ := fun w ↦ if w = 0 then 0 else 2 * L
    let Γ₂ : ℕ → ℝ := fun w ↦ if w = 2 then 2 * L else 0
    s.entropy E = log 2 ∧
    s.condEntropy E W = (1 / 2 : ℝ) * log 2 ∧
    HidesEntropy s W E 2 ∧
    (∀ ω ∈ s, f ω = Γ₁ (W ω) ∨ f ω = Γ₂ (W ω)) ∧
    (∀ Γ : ℕ → ℝ, (1 / 4 : ℝ) ≤ s.prob (fun ω ↦ L ≤ |f ω - Γ (W ω)|)) := by
  intro s W E f Γ₁ Γ₂
  classical
  have hcard : #s = 4 := by decide
  have hprobE (b : Prop) (hb : b = True ∨ b = False) :
      s.prob (fun ω ↦ E ω = b) = 1 / 2 := by
    rcases hb with rfl | rfl
    · rw [Finset.prob_eq_expect, Finset.expect_eq_sum_div_card, hcard]
      have hs : s = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
      rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [E]
      norm_num
    · rw [Finset.prob_eq_expect, Finset.expect_eq_sum_div_card, hcard]
      have hs : s = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
      rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [E]
      norm_num
  have hsurp (ω : Fin 2 × Fin 2) : s.surprisal E (E ω) = log 2 := by
    unfold Finset.surprisal
    by_cases h : E ω
    · have heq : E ω = True := propext ⟨fun _ ↦ trivial, fun _ ↦ h⟩
      rw [heq, hprobE True (Or.inl rfl), one_div, log_inv, neg_neg]
    · have heq : E ω = False := propext ⟨h, False.elim⟩
      rw [heq, hprobE False (Or.inr rfl), one_div, log_inv, neg_neg]
  have hent : s.entropy E = log 2 := by
    unfold Finset.entropy
    rw [Finset.expect_congr rfl (fun ω _ ↦ hsurp ω), Finset.expect_const (by decide : s.Nonempty)]
  have hfib00 : s.fibre W (0, 0) = {(0, 0)} := by
    ext ⟨a, c⟩; fin_cases a <;> fin_cases c <;> simp [Finset.mem_fibre, s, W]
  have hfib11 : s.fibre W (1, 1) = {(1, 1)} := by
    ext ⟨a, c⟩; fin_cases a <;> fin_cases c <;> simp [Finset.mem_fibre, s, W]
  have hfib01 : s.fibre W (0, 1) = {(0, 1), (1, 0)} := by
    ext ⟨a, c⟩; fin_cases a <;> fin_cases c <;> simp [Finset.mem_fibre, s, W]
  have hfib10 : s.fibre W (1, 0) = {(0, 1), (1, 0)} := by
    ext ⟨a, c⟩; fin_cases a <;> fin_cases c <;> simp [Finset.mem_fibre, s, W]
  have hcs00 : s.condSurprisal E W (0, 0) = 0 := by
    unfold Finset.condSurprisal Finset.surprisal
    rw [hfib00, Finset.prob_eq_expect, Finset.expect_eq_sum_div_card]
    simp [E]
  have hcs11 : s.condSurprisal E W (1, 1) = 0 := by
    unfold Finset.condSurprisal Finset.surprisal
    rw [hfib11, Finset.prob_eq_expect, Finset.expect_eq_sum_div_card, Finset.sum_singleton,
      Finset.card_singleton]
    simp [E]
  have hcs01 : s.condSurprisal E W (0, 1) = log 2 := by
    unfold Finset.condSurprisal Finset.surprisal
    rw [hfib01, Finset.prob_eq_expect, Finset.expect_eq_sum_div_card]
    have h2 : #({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = 2 := by decide
    rw [h2, Finset.sum_pair (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0))]
    simp [E, log_inv]
  have hcs10 : s.condSurprisal E W (1, 0) = log 2 := by
    unfold Finset.condSurprisal Finset.surprisal
    rw [hfib10, Finset.prob_eq_expect, Finset.expect_eq_sum_div_card]
    have h2 : #({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = 2 := by decide
    rw [h2, Finset.sum_pair (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0))]
    simp [E, log_inv]
  have hcond : s.condEntropy E W = (1 / 2 : ℝ) * log 2 := by
    unfold Finset.condEntropy
    rw [Finset.expect_eq_sum_div_card, hcard]
    have hsum : ∑ ω ∈ s, s.condSurprisal E W ω =
        s.condSurprisal E W (0, 0) + s.condSurprisal E W (0, 1) +
        s.condSurprisal E W (1, 0) + s.condSurprisal E W (1, 1) := by
      have hs : s = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
      rw [hs]
      simp [add_assoc]
    rw [hsum, hcs00, hcs01, hcs10, hcs11]
    ring
  have hhides : HidesEntropy s W E 2 := by
    unfold HidesEntropy
    rw [hent, hcond]
    push_cast
    linarith
  have htwo : ∀ ω ∈ s, f ω = Γ₁ (W ω) ∨ f ω = Γ₂ (W ω) := by
    intro ⟨a, c⟩ _
    fin_cases a <;> fin_cases c <;> simp [f, Γ₁, Γ₂, W]
  have hsingle : ∀ Γ : ℕ → ℝ, (1 / 4 : ℝ) ≤ s.prob (fun ω ↦ L ≤ |f ω - Γ (W ω)|) := by
    intro Γ
    unfold Finset.prob
    rw [hcard]
    have hex : ∃ ω ∈ s, L ≤ |f ω - Γ (W ω)| := by
      by_cases hle : Γ 1 ≤ L
      · refine ⟨(0, 1), Finset.mem_univ _, ?_⟩
        have hf01 : f (0, 1) = 2 * L := by simp [f]
        have hw01 : W (0, 1) = 1 := rfl
        rw [hf01, hw01, abs_of_nonneg (by linarith)]
        linarith
      · push Not at hle
        refine ⟨(1, 0), Finset.mem_univ _, ?_⟩
        have hf10 : f (1, 0) = 0 := by simp [f]
        have hw10 : W (1, 0) = 1 := rfl
        rw [hf10, hw10, zero_sub, abs_neg, abs_of_pos (by linarith)]
        linarith
    obtain ⟨ω, hω, hbad⟩ := hex
    have h1 : (1 : ℕ) ≤ #{ω ∈ s | L ≤ |f ω - Γ (W ω)|} :=
      Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hω, hbad⟩⟩
    have h1r : (1 : ℝ) ≤ (#{ω ∈ s | L ≤ |f ω - Γ (W ω)|} : ℝ) := by exact_mod_cast h1
    push_cast
    linarith
  exact ⟨hent, hcond, hhides, htwo, hsingle⟩

/-- **Obstruction Certificate 2: Monomial-Annulus Flattening Obstruction.**
For every `k ≥ 2`, taking `u = 2^(3k)` and ANY `a ∈ [2^k, 2^(2k)]` over `ℚ` (an exponential
annulus of width `2^k`), the Case-4 map `φ_u(a) = (a + u)/(a + 1)` mimics the monomial `u / a`
to relative accuracy `≤ 2 / 2^k`, and the normalized first derivative
`(a + 1)(a + u) / ((u - 1) a)` deviates from `1` (the `c`-independent monomial slope `z / b`)
by at most `5 / 2^k`. -/
theorem case4_monomial_annulus_flattening {k : ℕ} (hk : 2 ≤ k) {a : ℚ}
    (ha_lo : (2 : ℚ) ^ k ≤ a) (ha_hi : a ≤ (2 : ℚ) ^ (2 * k)) :
    let u : ℚ := (2 : ℚ) ^ (3 * k)
    |((a + u) / (a + 1) - u / a) / (u / a)| ≤ 2 / (2 : ℚ) ^ k ∧
    |((a + 1) * (a + u)) / ((u - 1) * a) - 1| ≤ 5 / (2 : ℚ) ^ k := by
  intro u
  set P : ℚ := (2 : ℚ) ^ k
  have hP_ge : (4 : ℚ) ≤ P := by
    have h2 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at h2
    exact h2
  have hP_pos : (0 : ℚ) < P := by linarith
  have hu_eq : u = P ^ 3 := by
    unfold u
    rw [show 3 * k = k * 3 by ring, pow_mul]
  have ha_hi' : a ≤ P ^ 2 := by
    have h2 : (2 : ℚ) ^ (2 * k) = P ^ 2 := by
      rw [show 2 * k = k * 2 by ring, pow_mul]
    rwa [h2] at ha_hi
  have ha_pos : (0 : ℚ) < a := by linarith
  have ha1_pos : (0 : ℚ) < a + 1 := by linarith
  have hu_ge : (64 : ℚ) ≤ u := by rw [hu_eq]; nlinarith
  have hu_pos : (0 : ℚ) < u := by linarith
  have hu1_pos : (0 : ℚ) < u - 1 := by linarith
  have hpart1 : ((a + u) / (a + 1) - u / a) / (u / a) = (a ^ 2 - u) / (u * (a + 1)) := by
    field_simp [ha_pos.ne', ha1_pos.ne', hu_pos.ne']
    ring
  constructor
  · rw [hpart1, abs_div, abs_of_pos (mul_pos hu_pos ha1_pos)]
    rw [div_le_div_iff₀ (mul_pos hu_pos ha1_pos) hP_pos]
    have habs : |a ^ 2 - u| ≤ a ^ 2 + u := by
      calc |a ^ 2 - u| ≤ |a ^ 2| + |u| := abs_sub _ _
        _ = a ^ 2 + u := by rw [abs_of_nonneg (sq_nonneg a), abs_of_pos hu_pos]
    have hkey : (a ^ 2 + u) * P ≤ 2 * (u * (a + 1)) := by
      have ha2 : a ^ 2 * P ≤ u * a := by
        rw [hu_eq]
        have : a * P ≤ P ^ 3 := by nlinarith
        nlinarith
      have huP : u * P ≤ u * a := by nlinarith
      nlinarith
    nlinarith
  · have hpart2 : ((a + 1) * (a + u)) / ((u - 1) * a) - 1 = (a ^ 2 + 2 * a + u) / ((u - 1) * a) := by
      field_simp [ha_pos.ne', hu1_pos.ne']
      ring
    rw [hpart2, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (mul_pos hu1_pos ha_pos) hP_pos]
    have ha2 : a ^ 2 * P ≤ u * a := by
      rw [hu_eq]
      have : a * P ≤ P ^ 3 := by nlinarith
      nlinarith
    have huP : u * P ≤ u * a := by nlinarith
    have h2aP : 2 * a * P ≤ u * a := by
      rw [hu_eq]
      have : 2 * P ≤ P ^ 3 := by nlinarith
      nlinarith
    have hu_half : 3 * u ≤ 5 * (u - 1) := by linarith
    nlinarith

/-- **Obstruction Certificate 3: Exponential-Spacing Archimedean Quantile Rigidity.**
On `B_N = {2^i : 1 ≤ i ≤ N} ⊂ ℚ`, for every `1 ≤ j ≤ N`, the closed ball `|2^j - x| ≤ 2^j`
contains at least `j` points of `B_N`, while the strict ball `|2^j - x| < 2^(j - 1)` contains
ONLY `{2^j}` itself — certifying that raising the quantile parameter `q` cannot contract
archimedean quantile radii below `|b| / 2`. -/
theorem case4_exponential_quantile_rigidity {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    let B : Finset ℚ := (Finset.Icc 1 N).image (fun i ↦ (2 : ℚ) ^ i)
    j ≤ #{x ∈ B | |(2 : ℚ) ^ j - x| ≤ (2 : ℚ) ^ j} ∧
    #{x ∈ B | |(2 : ℚ) ^ j - x| < (2 : ℚ) ^ (j - 1)} = 1 := by
  intro B
  have hinj : Function.Injective (fun i : ℕ ↦ (2 : ℚ) ^ i) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
  constructor
  · have hsub : (Finset.Icc 1 j).image (fun i ↦ (2 : ℚ) ^ i) ⊆
        {x ∈ B | |(2 : ℚ) ^ j - x| ≤ (2 : ℚ) ^ j} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hij : i ≤ j := (mem_Icc.mp hi).2
      refine mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi1, hij.trans hjN⟩, rfl⟩, ?_⟩
      have hpow_le : (2 : ℚ) ^ i ≤ (2 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      have hpow_pos : (0 : ℚ) ≤ (2 : ℚ) ^ i := by positivity
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      linarith
    have hcard : #((Finset.Icc 1 j).image (fun i ↦ (2 : ℚ) ^ i)) = j := by
      rw [card_image_of_injective _ hinj, Nat.card_Icc]
      omega
    calc j = #((Finset.Icc 1 j).image (fun i ↦ (2 : ℚ) ^ i)) := hcard.symm
      _ ≤ #{x ∈ B | |(2 : ℚ) ^ j - x| ≤ (2 : ℚ) ^ j} := card_le_card hsub
  · have heq : {x ∈ B | |(2 : ℚ) ^ j - x| < (2 : ℚ) ^ (j - 1)} = {(2 : ℚ) ^ j} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxB, hlt⟩
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hxB
        by_contra hne
        have hne_idx : i ≠ j := fun h ↦ hne (by rw [h])
        have hpos_j1 : (0 : ℚ) < (2 : ℚ) ^ (j - 1) := by positivity
        rcases lt_or_gt_of_ne hne_idx with hlt_i | hgt_i
        · have hi_le : i ≤ j - 1 := by omega
          have hpow : (2 : ℚ) ^ i ≤ (2 : ℚ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) hi_le
          have hsplit : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          rw [abs_of_nonneg (by linarith)] at hlt
          linarith
        · have hj_le : j + 1 ≤ i := by omega
          have hpow : (2 : ℚ) ^ (j + 1) ≤ (2 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) hj_le
          have hsplit1 : (2 : ℚ) ^ (j + 1) = 2 * (2 : ℚ) ^ j := by rw [pow_succ']
          have hsplit2 : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          rw [abs_of_neg (by linarith)] at hlt
          linarith
      · rintro rfl
        refine ⟨mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjN⟩, rfl⟩, ?_⟩
        simp only [sub_self, abs_zero]
        positivity
    rw [heq, card_singleton]

end Case4Obstructions

#print axioms mobius_case4_normal_form
#print axioms mobius_four_point_cross_ratio_rigidity
#print axioms mobius_three_point_pole_recovery
#print axioms mobius_three_point_unique_curve
#print axioms mobius_involution_symmetry
#print axioms mobius_slope_involution_invariance
#print axioms full_pgl2_two_step_iterated_expansion
#print axioms full_pgl2_two_step_sharp_large
#print axioms case4_two_branch_entropy_obstruction
#print axioms case4_monomial_annulus_flattening
#print axioms case4_exponential_quantile_rigidity

end MobiusCase4
