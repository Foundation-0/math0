import Definitions.Variety.Affine
import Lib.Birational.Canonical
import Lib.Pluricanonical.Transport

/-!
# General-type double covers of `ℙ¹ × ℙ¹` branched along quintic pairs

We prove a general algebraic-surface theorem
(`doubleCover_product_quintic_isCutOut_and_dominatesGeneralType`):
for any algebraically closed field `k` of characteristic zero and any two injective five-tuples
`u, v : Fin 5 → k`, the affine hypersurface
`X = {(x, y, w) ∈ k³ | w² = ∏_{j=0}^4 (x - uⱼ) · ∏_{j=0}^4 (y - vⱼ)}`
is cut out in degree `10` and dominates a variety of general type (in fact, its own function field
is of general type).

The proof constructs the function field directly as the quadratic extension
`L = Frac(k[x, y])[w] / (w² - f(x) g(y))` and proves `HasBigPluricanonicalSystem k L 1 ∅` by a
purely algebraic valuation-ring calculation showing that the three 2-forms `dx ∧ dy / w`,
`x dx ∧ dy / w`, and `y dx ∧ dy / w` are regular at every valuation ring `O` of `L / k`, handling
smooth branch points, `A₁` nodal crossings, and the divisor at infinity uniformly via `O`-unit
splitting and Leibniz cancellation.
-/

open MvPolynomial Polynomial IntermediateField FunctionField AffineVariety

namespace PostAbcErdos

section ValuationHelpers

variable {k W : Type} [Field k] [Field W] [Algebra k W]

private lemma mem_of_sq_mem (O : ValuationSubring W) {x : W} (hx : x ^ 2 ∈ O) : x ∈ O := by
  by_contra h
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h
  have hx0 : x ≠ 0 := fun h0 => h (h0 ▸ O.zero_mem)
  have hmul : x ^ 2 * x⁻¹ ∈ O := mul_mem hx hinv
  have heq : x ^ 2 * x⁻¹ = x := by field_simp [hx0]
  exact h (heq ▸ hmul)

private lemma mem_maximalIdeal_of_inv_notMem (O : ValuationSubring W) {a : W}
    (ha : a ∈ O) (hinv : a⁻¹ ∉ O) : (⟨a, ha⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨⟨b, hb⟩, hmul⟩ := hu.exists_right_inv
  have hab : a * b = 1 := congrArg Subtype.val hmul
  have hb_eq : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  exact hinv (hb_eq ▸ hb)

private lemma algebraMap_isUnit_subring (O : ValuationSubring W) (hO : O.IsOver k)
    {c : k} (hc : c ≠ 0) : IsUnit (⟨algebraMap k W c, hO c⟩ : O) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap k W c⁻¹, hO c⁻¹⟩, Subtype.ext ?_⟩
  change algebraMap k W c * algebraMap k W c⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

private lemma one_sub_mul_inv_mem (O : ValuationSubring W) (hO : O.IsOver k)
    {x : W} (hx : x ∈ O) (hxinv : x⁻¹ ∉ O) (c : k) :
    (1 - algebraMap k W c * x)⁻¹ ∈ O := by
  by_contra h
  have hcx : algebraMap k W c * x ∈ O := mul_mem (hO c) hx
  have h1 : 1 - algebraMap k W c * x ∈ O := sub_mem O.one_mem hcx
  have hm1 : (⟨1 - algebraMap k W c * x, h1⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
    mem_maximalIdeal_of_inv_notMem O h1 h
  have hm2 : (⟨algebraMap k W c * x, hcx⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    have hmx := mem_maximalIdeal_of_inv_notMem O hx hxinv
    exact Ideal.mul_mem_left _ ⟨algebraMap k W c, hO c⟩ hmx
  have hsum := Ideal.add_mem _ hm1 hm2
  have hone : (⟨1 - algebraMap k W c * x, h1⟩ : O) + ⟨algebraMap k W c * x, hcx⟩ =
      (1 : O) := Subtype.ext (by change (1 - algebraMap k W c * x) + algebraMap k W c * x = 1; ring)
  rw [hone] at hsum
  exact (IsLocalRing.mem_maximalIdeal _).mp hsum isUnit_one

private lemma prod_linear_split (O : ValuationSubring W) (hO : O.IsOver k)
    {r : Fin 5 → k} (hr : Function.Injective r) {x : W} (hx : x ∈ O) :
    (∃ U : W, U ∈ O ∧ U⁻¹ ∈ O ∧ ∏ j : Fin 5, (x - algebraMap k W (r j)) = U) ∨
    (∃ (j₀ : Fin 5) (U : W), U ∈ O ∧ U⁻¹ ∈ O ∧
      ∏ j : Fin 5, (x - algebraMap k W (r j)) = U * (x - algebraMap k W (r j₀))) := by
  by_cases hall : ∀ j : Fin 5, (x - algebraMap k W (r j))⁻¹ ∈ O
  · left
    refine ⟨∏ j : Fin 5, (x - algebraMap k W (r j)),
      prod_mem (fun j _ => sub_mem hx (hO (r j))), ?_, rfl⟩
    rw [← Finset.prod_inv_distrib]
    exact prod_mem (fun j _ => hall j)
  · right
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hother : ∀ j : Fin 5, j ≠ j₀ → (x - algebraMap k W (r j))⁻¹ ∈ O := by
      intro j hne
      by_contra hinv
      have ha : x - algebraMap k W (r j₀) ∈ O := sub_mem hx (hO (r j₀))
      have hb : x - algebraMap k W (r j) ∈ O := sub_mem hx (hO (r j))
      have hma := mem_maximalIdeal_of_inv_notMem O ha hj₀
      have hmb := mem_maximalIdeal_of_inv_notMem O hb hinv
      have hdiff := Ideal.sub_mem _ hmb hma
      have hne_r : r j₀ - r j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hr h).symm)
      have heq : (⟨x - algebraMap k W (r j), hb⟩ : O) - ⟨x - algebraMap k W (r j₀), ha⟩ =
          ⟨algebraMap k W (r j₀ - r j), hO (r j₀ - r j)⟩ := Subtype.ext (by
        change (x - algebraMap k W (r j)) - (x - algebraMap k W (r j₀)) =
          algebraMap k W (r j₀ - r j)
        rw [map_sub]
        ring)
      rw [heq] at hdiff
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff (algebraMap_isUnit_subring O hO hne_r)
    let U : W := ∏ j ∈ Finset.univ.erase j₀, (x - algebraMap k W (r j))
    refine ⟨j₀, U, prod_mem (fun j _ => sub_mem hx (hO (r j))), ?_, ?_⟩
    · simp only [U]
      rw [← Finset.prod_inv_distrib]
      exact prod_mem (fun j hj => hother j (Finset.ne_of_mem_erase hj))
    · have hprod := Finset.mul_prod_erase Finset.univ (fun j : Fin 5 => x - algebraMap k W (r j))
        (Finset.mem_univ j₀)
      simpa [U, mul_comm] using hprod.symm

private lemma prod_linear_at_infty (O : ValuationSubring W) (hO : O.IsOver k)
    (r : Fin 5 → k) {x : W} (hx : x ∉ O) :
    let x' := x⁻¹
    ∃ U : W, U ∈ O ∧ U⁻¹ ∈ O ∧
      x' ^ 5 * (∏ j : Fin 5, (x - algebraMap k W (r j))) = U := by
  intro x'
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hx' : x' ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hx'inv : x'⁻¹ ∉ O := by simpa [x'] using hx
  refine ⟨∏ j : Fin 5, (1 - algebraMap k W (r j) * x'),
    prod_mem (fun j _ => sub_mem O.one_mem (mul_mem (hO (r j)) hx')), ?_, ?_⟩
  · rw [← Finset.prod_inv_distrib]
    exact prod_mem (fun j _ => one_sub_mul_inv_mem O hO hx' hx'inv (r j))
  · have hpow : x' ^ 5 = ∏ _j : Fin 5, x' := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [x']
    field_simp [hx0]

private lemma deriv_inv_eq (δ : Derivation k W W) {x : W} (hx : x ≠ 0) :
    δ x = -x ^ 2 * δ x⁻¹ := by
  have h1 : δ (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, δ.map_one_eq_zero]
  rw [Derivation.leibniz] at h1
  simp only [smul_eq_mul] at h1
  have h2 : x⁻¹ * δ x = -x * δ x⁻¹ := by linear_combination h1
  calc δ x = x * (x⁻¹ * δ x) := by field_simp [hx]
    _ = x * (-x * δ x⁻¹) := by rw [h2]
    _ = -x ^ 2 * δ x⁻¹ := by ring

private lemma div_w_deriv_mem (O : ValuationSubring W) (hO : O.IsOver k)
    (δ : Derivation k W W) (hδ : ∀ z ∈ O, δ z ∈ O)
    {U α w : W} (hU : U ∈ O) (hUinv : U⁻¹ ∈ O) (hα : α ∈ O) (hw0 : w ≠ 0)
    (hsq : w ^ 2 = U * α) : w⁻¹ * δ α ∈ O := by
  have hw : w ∈ O := mem_of_sq_mem O (hsq ▸ mul_mem hU hα)
  have hU0 : U ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsq; exact pow_ne_zero 2 hw0 hsq
  have hdiff : 2 * w * δ w = δ U * α + U * δ α := by
    have h := congrArg δ hsq
    rw [show w ^ 2 = w * w by ring, Derivation.leibniz, Derivation.leibniz] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have hα_eq : α = U⁻¹ * w ^ 2 := by
    rw [hsq]
    field_simp [hU0]
  have h2 : (2 : W) ∈ O := by
    have := hO (2 : k)
    simp
  have hmem : U⁻¹ * (2 * δ w - U⁻¹ * w * δ U) ∈ O :=
    mul_mem hUinv (sub_mem (mul_mem h2 (hδ w hw)) (mul_mem (mul_mem hUinv hw) (hδ U hU)))
  have h1 : U * δ α = w * (2 * δ w - U⁻¹ * w * δ U) := by
    calc U * δ α = 2 * w * δ w - δ U * α := by linear_combination -hdiff
      _ = 2 * w * δ w - δ U * (U⁻¹ * w ^ 2) := by rw [hα_eq]
      _ = w * (2 * δ w - U⁻¹ * w * δ U) := by ring
  have heq : w⁻¹ * δ α = U⁻¹ * (2 * δ w - U⁻¹ * w * δ U) := by
    calc w⁻¹ * δ α = w⁻¹ * (U⁻¹ * (U * δ α)) := by field_simp [hU0]
      _ = w⁻¹ * (U⁻¹ * (w * (2 * δ w - U⁻¹ * w * δ U))) := by rw [h1]
      _ = U⁻¹ * (2 * δ w - U⁻¹ * w * δ U) := by field_simp [hw0]
  exact heq ▸ hmem

private lemma div_w_det_unit (O : ValuationSubring W)
    (δ : Fin 2 → Derivation k W W) (hδ : ∀ s z, z ∈ O → δ s z ∈ O)
    {U α β w : W} (hUinv : U⁻¹ ∈ O) (hα : α ∈ O) (hβ : β ∈ O)
    (hsq : w ^ 2 = U) :
    w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) ∈ O := by
  have hwinv_sq : (w⁻¹) ^ 2 = U⁻¹ := by rw [inv_pow, hsq]
  have hwinv : w⁻¹ ∈ O := mem_of_sq_mem O (hwinv_sq ▸ hUinv)
  exact mul_mem hwinv (sub_mem (mul_mem (hδ 0 α hα) (hδ 1 β hβ))
    (mul_mem (hδ 1 α hα) (hδ 0 β hβ)))

private lemma div_w_det_left (O : ValuationSubring W) (hO : O.IsOver k)
    (δ : Fin 2 → Derivation k W W) (hδ : ∀ s z, z ∈ O → δ s z ∈ O)
    {U α β w : W} (hU : U ∈ O) (hUinv : U⁻¹ ∈ O) (hα : α ∈ O) (hβ : β ∈ O) (hw0 : w ≠ 0)
    (hsq : w ^ 2 = U * α) :
    w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) ∈ O := by
  have h0 := div_w_deriv_mem O hO (δ 0) (hδ 0) hU hUinv hα hw0 hsq
  have h1 := div_w_deriv_mem O hO (δ 1) (hδ 1) hU hUinv hα hw0 hsq
  have heq : w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) =
      (w⁻¹ * δ 0 α) * δ 1 β - (w⁻¹ * δ 1 α) * δ 0 β := by ring
  rw [heq]
  exact sub_mem (mul_mem h0 (hδ 1 β hβ)) (mul_mem h1 (hδ 0 β hβ))

private lemma div_w_det_right (O : ValuationSubring W) (hO : O.IsOver k)
    (δ : Fin 2 → Derivation k W W) (hδ : ∀ s z, z ∈ O → δ s z ∈ O)
    {U α β w : W} (hU : U ∈ O) (hUinv : U⁻¹ ∈ O) (hα : α ∈ O) (hβ : β ∈ O) (hw0 : w ≠ 0)
    (hsq : w ^ 2 = U * β) :
    w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) ∈ O := by
  have h0 := div_w_deriv_mem O hO (δ 0) (hδ 0) hU hUinv hβ hw0 hsq
  have h1 := div_w_deriv_mem O hO (δ 1) (hδ 1) hU hUinv hβ hw0 hsq
  have heq : w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) =
      δ 0 α * (w⁻¹ * δ 1 β) - δ 1 α * (w⁻¹ * δ 0 β) := by ring
  rw [heq]
  exact sub_mem (mul_mem (hδ 0 α hα) h1) (mul_mem (hδ 1 α hα) h0)

private lemma div_w_det_node (O : ValuationSubring W) (hO : O.IsOver k)
    (δ : Fin 2 → Derivation k W W) (hδ : ∀ s z, z ∈ O → δ s z ∈ O)
    {U α β w : W} (hU : U ∈ O) (hUinv : U⁻¹ ∈ O) (hα : α ∈ O) (hβ : β ∈ O) (hw0 : w ≠ 0)
    (hsq : w ^ 2 = U * α * β) :
    w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) ∈ O := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, mul_zero, zero_mul] at hsq; exact pow_ne_zero 2 hw0 hsq
  have hβ0 : β ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsq; exact pow_ne_zero 2 hw0 hsq
  rcases O.mem_or_inv_mem (β / α) with hlam | hlam_inv
  · set lam : W := β / α
    set μ : W := w / α
    have hμ0 : μ ≠ 0 := div_ne_zero hw0 hα0
    have hμsq : μ ^ 2 = U * lam := by
      simp only [μ, lam]
      rw [div_pow, hsq]
      field_simp [hα0]
    have h0 := div_w_deriv_mem O hO (δ 0) (hδ 0) hU hUinv hlam hμ0 hμsq
    have h1 := div_w_deriv_mem O hO (δ 1) (hδ 1) hU hUinv hlam hμ0 hμsq
    have hβ_eq : β = lam * α := by simp only [lam]; field_simp [hα0]
    have hd0 : δ 0 β = lam * δ 0 α + α * δ 0 lam := by
      rw [hβ_eq, Derivation.leibniz]
      simp only [smul_eq_mul]
    have hd1 : δ 1 β = lam * δ 1 α + α * δ 1 lam := by
      rw [hβ_eq, Derivation.leibniz]
      simp only [smul_eq_mul]
    have heq : w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) =
        δ 0 α * (μ⁻¹ * δ 1 lam) - δ 1 α * (μ⁻¹ * δ 0 lam) := by
      rw [hd0, hd1]
      simp only [μ]
      field_simp [hw0, hα0]
      ring
    rw [heq]
    exact sub_mem (mul_mem (hδ 0 α hα) h1) (mul_mem (hδ 1 α hα) h0)
  · set lam : W := α / β
    have hlam : lam ∈ O := by simpa [lam, inv_div] using hlam_inv
    set μ : W := w / β
    have hμ0 : μ ≠ 0 := div_ne_zero hw0 hβ0
    have hμsq : μ ^ 2 = U * lam := by
      simp only [μ, lam]
      rw [div_pow, hsq]
      field_simp [hβ0]
    have h0 := div_w_deriv_mem O hO (δ 0) (hδ 0) hU hUinv hlam hμ0 hμsq
    have h1 := div_w_deriv_mem O hO (δ 1) (hδ 1) hU hUinv hlam hμ0 hμsq
    have hα_eq : α = lam * β := by simp only [lam]; field_simp [hβ0]
    have hd0 : δ 0 α = lam * δ 0 β + β * δ 0 lam := by
      rw [hα_eq, Derivation.leibniz]
      simp only [smul_eq_mul]
    have hd1 : δ 1 α = lam * δ 1 β + β * δ 1 lam := by
      rw [hα_eq, Derivation.leibniz]
      simp only [smul_eq_mul]
    have heq : w⁻¹ * (δ 0 α * δ 1 β - δ 1 α * δ 0 β) =
        (μ⁻¹ * δ 0 lam) * δ 1 β - (μ⁻¹ * δ 1 lam) * δ 0 β := by
      rw [hd0, hd1]
      simp only [μ]
      field_simp [hw0, hβ0]
      ring
    rw [heq]
    exact sub_mem (mul_mem h0 (hδ 1 β hβ)) (mul_mem h1 (hδ 0 β hβ))

/-- **Core regularity theorem for the double cover `w² = f(x) g(y)`** with `f, g` squarefree
degree-5 split polynomials: at every valuation ring `O` of `W / k`, the three 2-forms `dx ∧ dy / w`,
`x dx ∧ dy / w`, and `y dx ∧ dy / w` all lie in `formsAt k ∅ O ![x, y] 1`. -/
theorem doubleCover_quintic_forms_mem_formsAt (O : ValuationSubring W) (hO : O.IsOver k)
    {u v : Fin 5 → k} (hu : Function.Injective u) (hv : Function.Injective v)
    {x y w : W} (hw0 : w ≠ 0)
    (hsq : w ^ 2 = (∏ j : Fin 5, (x - algebraMap k W (u j))) *
      (∏ j : Fin 5, (y - algebraMap k W (v j))))
    {a : W} (ha : a = 1 ∨ a = x ∨ a = y) :
    w⁻¹ * a ∈ formsAt k ∅ O ![x, y] 1 := by
  intro δ hδ_tan
  have hδ : ∀ s z, z ∈ O → δ s z ∈ O := fun s => (isTangentAt_empty_iff).mp (hδ_tan s)
  rw [pow_one, jacobian_fin_two]
  change w⁻¹ * a * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) ∈ O
  by_cases hx : x ∈ O <;> by_cases hy : y ∈ O
  · -- Case 1: both `x ∈ O` and `y ∈ O`.
    have ha_mem : a ∈ O := by rcases ha with h | h | h <;> rw [h]; exacts [O.one_mem, hx, hy]
    have hcore : w⁻¹ * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) ∈ O := by
      rcases prod_linear_split O hO hu hx with ⟨Uu, hUu, hUuinv, hfu⟩ | ⟨ju, Uu, hUu, hUuinv, hfu⟩
      · rcases prod_linear_split O hO hv hy with ⟨Uv, hUv, hUvinv, hfv⟩ | ⟨jv, Uv, hUv, hUvinv, hfv⟩
        · exact div_w_det_unit O δ hδ (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) hx hy
            (by rw [hsq, hfu, hfv])
        · have hd0 : δ 0 (y - algebraMap k W (v jv)) = δ 0 y := by simp
          have hd1 : δ 1 (y - algebraMap k W (v jv)) = δ 1 y := by simp
          rw [← hd0, ← hd1]
          exact div_w_det_right O hO δ hδ (mul_mem hUu hUv)
            (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) hx (sub_mem hy (hO (v jv))) hw0
            (by rw [hsq, hfu, hfv]; ring)
      · rcases prod_linear_split O hO hv hy with ⟨Uv, hUv, hUvinv, hfv⟩ | ⟨jv, Uv, hUv, hUvinv, hfv⟩
        · have hd0 : δ 0 (x - algebraMap k W (u ju)) = δ 0 x := by simp
          have hd1 : δ 1 (x - algebraMap k W (u ju)) = δ 1 x := by simp
          rw [← hd0, ← hd1]
          exact div_w_det_left O hO δ hδ (mul_mem hUu hUv)
            (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) (sub_mem hx (hO (u ju))) hy hw0
            (by rw [hsq, hfu, hfv]; ring)
        · have hdx0 : δ 0 (x - algebraMap k W (u ju)) = δ 0 x := by simp
          have hdx1 : δ 1 (x - algebraMap k W (u ju)) = δ 1 x := by simp
          have hdy0 : δ 0 (y - algebraMap k W (v jv)) = δ 0 y := by simp
          have hdy1 : δ 1 (y - algebraMap k W (v jv)) = δ 1 y := by simp
          rw [← hdx0, ← hdx1, ← hdy0, ← hdy1]
          exact div_w_det_node O hO δ hδ (mul_mem hUu hUv)
            (by rw [mul_inv]; exact mul_mem hUuinv hUvinv)
            (sub_mem hx (hO (u ju))) (sub_mem hy (hO (v jv))) hw0
            (by rw [hsq, hfu, hfv]; ring)
    have hmul : w⁻¹ * a * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) =
        a * (w⁻¹ * (δ 0 x * δ 1 y - δ 1 x * δ 0 y)) := by ring
    rw [hmul]
    exact mul_mem ha_mem hcore
  · -- Case 2: `x ∈ O`, `y ∉ O`. Set `y' = y⁻¹`, `w' = y'^3 * w`.
    have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ O.zero_mem)
    set y' : W := y⁻¹
    have hy' : y' ∈ O := (O.mem_or_inv_mem y).resolve_left hy
    have hy'0 : y' ≠ 0 := inv_ne_zero hy0
    set w' : W := y' ^ 3 * w
    have hw'0 : w' ≠ 0 := mul_ne_zero (pow_ne_zero 3 hy'0) hw0
    obtain ⟨Uv, hUv, hUvinv, hfv⟩ := prod_linear_at_infty O hO v hy
    have hw'sq : w' ^ 2 = (∏ j : Fin 5, (x - algebraMap k W (u j))) * (Uv * y') := by
      calc w' ^ 2 = (y' ^ 5 * ∏ j : Fin 5, (y - algebraMap k W (v j))) *
            (∏ j : Fin 5, (x - algebraMap k W (u j))) * y' := by
            simp only [w', mul_pow, ← pow_mul, hsq]; ring
        _ = Uv * (∏ j : Fin 5, (x - algebraMap k W (u j))) * y' := by rw [hfv]
        _ = (∏ j : Fin 5, (x - algebraMap k W (u j))) * (Uv * y') := by ring
    have hcore : w'⁻¹ * (δ 0 x * δ 1 y' - δ 1 x * δ 0 y') ∈ O := by
      rcases prod_linear_split O hO hu hx with ⟨Uu, hUu, hUuinv, hfu⟩ | ⟨ju, Uu, hUu, hUuinv, hfu⟩
      · exact div_w_det_right O hO δ hδ (mul_mem hUu hUv)
          (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) hx hy' hw'0
          (by rw [hw'sq, hfu]; ring)
      · have hdx0 : δ 0 (x - algebraMap k W (u ju)) = δ 0 x := by simp
        have hdx1 : δ 1 (x - algebraMap k W (u ju)) = δ 1 x := by simp
        rw [← hdx0, ← hdx1]
        exact div_w_det_node O hO δ hδ (mul_mem hUu hUv)
          (by rw [mul_inv]; exact mul_mem hUuinv hUvinv)
          (sub_mem hx (hO (u ju))) hy' hw'0
          (by rw [hw'sq, hfu]; ring)
    have hdy0 := deriv_inv_eq (δ 0) hy0
    have hdy1 := deriv_inv_eq (δ 1) hy0
    have hfactor : -(a * y') ∈ O := by
      rcases ha with h | h | h <;> rw [h]
      · exact neg_mem (by simpa using hy')
      · exact neg_mem (mul_mem hx hy')
      · rw [show y * y' = 1 from mul_inv_cancel₀ hy0]
        exact neg_mem O.one_mem
    have heq : w⁻¹ * a * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) =
        -(a * y') * (w'⁻¹ * (δ 0 x * δ 1 y' - δ 1 x * δ 0 y')) := by
      rw [hdy0, hdy1]
      simp only [w', y']
      field_simp [hw0, hy0]
      ring
    rw [heq]
    exact mul_mem hfactor hcore
  · -- Case 3: `x ∉ O`, `y ∈ O`. Set `x' = x⁻¹`, `w' = x'^3 * w`.
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    set x' : W := x⁻¹
    have hx' : x' ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hx'0 : x' ≠ 0 := inv_ne_zero hx0
    set w' : W := x' ^ 3 * w
    have hw'0 : w' ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx'0) hw0
    obtain ⟨Uu, hUu, hUuinv, hfu⟩ := prod_linear_at_infty O hO u hx
    have hw'sq : w' ^ 2 = (Uu * x') * (∏ j : Fin 5, (y - algebraMap k W (v j))) := by
      calc w' ^ 2 = (x' ^ 5 * ∏ j : Fin 5, (x - algebraMap k W (u j))) * x' *
            (∏ j : Fin 5, (y - algebraMap k W (v j))) := by
            simp only [w', mul_pow, ← pow_mul, hsq]; ring
        _ = (Uu * x') * (∏ j : Fin 5, (y - algebraMap k W (v j))) := by rw [hfu]
    have hcore : w'⁻¹ * (δ 0 x' * δ 1 y - δ 1 x' * δ 0 y) ∈ O := by
      rcases prod_linear_split O hO hv hy with ⟨Uv, hUv, hUvinv, hfv⟩ | ⟨jv, Uv, hUv, hUvinv, hfv⟩
      · exact div_w_det_left O hO δ hδ (mul_mem hUu hUv)
          (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) hx' hy hw'0
          (by rw [hw'sq, hfv]; ring)
      · have hdy0 : δ 0 (y - algebraMap k W (v jv)) = δ 0 y := by simp
        have hdy1 : δ 1 (y - algebraMap k W (v jv)) = δ 1 y := by simp
        rw [← hdy0, ← hdy1]
        exact div_w_det_node O hO δ hδ (mul_mem hUu hUv)
          (by rw [mul_inv]; exact mul_mem hUuinv hUvinv)
          hx' (sub_mem hy (hO (v jv))) hw'0
          (by rw [hw'sq, hfv]; ring)
    have hdx0 := deriv_inv_eq (δ 0) hx0
    have hdx1 := deriv_inv_eq (δ 1) hx0
    have hfactor : -(a * x') ∈ O := by
      rcases ha with h | h | h <;> rw [h]
      · exact neg_mem (by simpa using hx')
      · rw [show x * x' = 1 from mul_inv_cancel₀ hx0]
        exact neg_mem O.one_mem
      · exact neg_mem (mul_mem hy hx')
    have heq : w⁻¹ * a * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) =
        -(a * x') * (w'⁻¹ * (δ 0 x' * δ 1 y - δ 1 x' * δ 0 y)) := by
      rw [hdx0, hdx1]
      simp only [w', x']
      field_simp [hw0, hx0]
      ring
    rw [heq]
    exact mul_mem hfactor hcore
  · -- Case 4: both `x ∉ O` and `y ∉ O`. Set `x' = x⁻¹`, `y' = y⁻¹`, `w' = x'^3 * y'^3 * w`.
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ O.zero_mem)
    set x' : W := x⁻¹
    set y' : W := y⁻¹
    have hx' : x' ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hy' : y' ∈ O := (O.mem_or_inv_mem y).resolve_left hy
    have hx'0 : x' ≠ 0 := inv_ne_zero hx0
    have hy'0 : y' ≠ 0 := inv_ne_zero hy0
    set w' : W := x' ^ 3 * y' ^ 3 * w
    have hw'0 : w' ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx'0) (pow_ne_zero 3 hy'0)) hw0
    obtain ⟨Uu, hUu, hUuinv, hfu⟩ := prod_linear_at_infty O hO u hx
    obtain ⟨Uv, hUv, hUvinv, hfv⟩ := prod_linear_at_infty O hO v hy
    have hw'sq : w' ^ 2 = (Uu * Uv) * x' * y' := by
      calc w' ^ 2 = (x' ^ 5 * ∏ j : Fin 5, (x - algebraMap k W (u j))) *
            (y' ^ 5 * ∏ j : Fin 5, (y - algebraMap k W (v j))) * x' * y' := by
            simp only [w', mul_pow, ← pow_mul, hsq]; ring
        _ = (Uu * Uv) * x' * y' := by rw [hfu, hfv]
    have hcore : w'⁻¹ * (δ 0 x' * δ 1 y' - δ 1 x' * δ 0 y') ∈ O :=
      div_w_det_node O hO δ hδ (mul_mem hUu hUv)
        (by rw [mul_inv]; exact mul_mem hUuinv hUvinv) hx' hy' hw'0 hw'sq
    have hdx0 := deriv_inv_eq (δ 0) hx0
    have hdx1 := deriv_inv_eq (δ 1) hx0
    have hdy0 := deriv_inv_eq (δ 0) hy0
    have hdy1 := deriv_inv_eq (δ 1) hy0
    have hfactor : a * x' * y' ∈ O := by
      rcases ha with h | h | h <;> rw [h]
      · simpa using mul_mem hx' hy'
      · rw [show x * x' = 1 from mul_inv_cancel₀ hx0, one_mul]
        exact hy'
      · have heq1 : y * x' * y' = x' := by
          calc y * x' * y' = x' * (y * y') := by ring
            _ = x' := by rw [mul_inv_cancel₀ hy0, mul_one]
        rw [heq1]
        exact hx'
    have heq : w⁻¹ * a * (δ 0 x * δ 1 y - δ 1 x * δ 0 y) =
        (a * x' * y') * (w'⁻¹ * (δ 0 x' * δ 1 y' - δ 1 x' * δ 0 y')) := by
      rw [hdx0, hdx1, hdy0, hdy1]
      simp only [w', x', y']
      field_simp [hw0, hx0, hy0]
    rw [heq]
    exact mul_mem hfactor hcore

end ValuationHelpers

section SurfaceConstruction

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
private lemma aeval_ratFunc_injective :
    Function.Injective
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C (RatFunc.X : RatFunc k)] :
        MvPolynomial (Fin 2) k →ₐ[k] Polynomial (RatFunc k)) := by
  let e1 : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    (MvPolynomial.finSuccEquiv k 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))
  let e2 : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
    (MvPolynomial.finSuccEquiv k 1).trans (Polynomial.mapAlgEquiv e1)
  let j : Polynomial (Polynomial k) →ₐ[k] Polynomial (RatFunc k) :=
    Polynomial.mapAlgHom (Algebra.ofId k[X] (RatFunc k) |>.restrictScalars k)
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (RatFunc k) := j.comp e2.toAlgHom
  have hφ_eq : φ = MvPolynomial.aeval ![Polynomial.X, Polynomial.C (RatFunc.X : RatFunc k)] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [φ, j, e2, e1, MvPolynomial.finSuccEquiv_X_zero]
    · rw [MvPolynomial.aeval_X]
      change Polynomial.map (algebraMap k[X] (RatFunc k))
        (Polynomial.map (e1 : MvPolynomial (Fin 1) k →+* k[X])
          ((MvPolynomial.finSuccEquiv k 1) (MvPolynomial.X (Fin.succ 0)))) =
        Polynomial.C RatFunc.X
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.map_C]
      congr 1
      change algebraMap k[X] (RatFunc k)
        (Polynomial.map (MvPolynomial.isEmptyAlgEquiv k (Fin 0) : MvPolynomial (Fin 0) k →+* k)
          ((MvPolynomial.finSuccEquiv k 0) (MvPolynomial.X 0))) = RatFunc.X
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]
  rw [← hφ_eq]
  have hj_inj : Function.Injective j :=
    Polynomial.map_injective _ (IsFractionRing.injective k[X] (RatFunc k))
  exact hj_inj.comp e2.injective

omit [IsAlgClosed k] [CharZero k] in
/-- Non-squareness of `∏ (X₀ - uⱼ) · ∏ (X₁ - vⱼ)` in `Frac(k[X₀, X₁])`. -/
theorem prod_quintic_not_sq {u v : Fin 5 → k} (hu : Function.Injective u) :
    let F₂ : MvPolynomial (Fin 2) k :=
      (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
      (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
    ∀ r : FractionRing (MvPolynomial (Fin 2) k),
      r ^ 2 ≠ algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) F₂ := by
  classical
  intro F₂ r hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) k) r
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hdiv : (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) a) ^ 2 =
      (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) b) ^ 2 *
      algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) F₂ := by
    have hbK : algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    rw [div_pow] at hr
    exact ((div_eq_iff (pow_ne_zero 2 hbK)).mp hr).trans (mul_comm _ _)
  have heqR : a ^ 2 = b ^ 2 * F₂ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
    simpa only [map_pow, map_mul] using hdiv
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (RatFunc k) :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C (RatFunc.X : RatFunc k)]
  have hψ_inj : Function.Injective ψ := aeval_ratFunc_injective
  have hψ_eq : (ψ a) ^ 2 = (ψ b) ^ 2 * ψ F₂ := by
    have := congrArg ψ heqR
    simpa only [map_pow, map_mul] using this
  have hψb_ne : ψ b ≠ 0 := fun h => hb0 (hψ_inj (by simpa using h))
  let c₀ : RatFunc k := ∏ j : Fin 5, ((RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) (v j))
  have hc₀_ne : c₀ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ hzero => ?_
    have hX : (RatFunc.X : RatFunc k) = algebraMap k (RatFunc k) (v j) := sub_eq_zero.mp hzero
    exact RatFunc.transcendental_X (hX ▸ isAlgebraic_algebraMap (v j))
  let fRF : Polynomial (RatFunc k) :=
    ∏ j : Fin 5, (Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) (u j)))
  have hψF : ψ F₂ = Polynomial.C c₀ * fRF := by
    have halg (c : k) : algebraMap k (Polynomial (RatFunc k)) c =
        Polynomial.C (algebraMap k (RatFunc k) c) := rfl
    simp only [F₂, ψ, c₀, fRF, map_mul, map_prod, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      halg]
    ring
  have hf_ne : fRF ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _
  have hrhs_ne : (ψ b) ^ 2 * (Polynomial.C c₀ * fRF) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hψb_ne) (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₀_ne) hf_ne)
  have hψa_ne : ψ a ≠ 0 := fun h => hrhs_ne (by rw [← hψF, ← hψ_eq, h, zero_pow two_ne_zero])
  let r₀ : RatFunc k := algebraMap k (RatFunc k) (u 0)
  have hmul_sq (q : Polynomial (RatFunc k)) (hq : q ≠ 0) :
      Polynomial.rootMultiplicity r₀ (q ^ 2) = 2 * Polynomial.rootMultiplicity r₀ q := by
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hq hq), two_mul]
  have hmul_f : Polynomial.rootMultiplicity r₀ fRF = 1 := by
    let rest : Polynomial (RatFunc k) :=
      ∏ j ∈ Finset.univ.erase (0 : Fin 5),
        (Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) (u j)))
    have hsplit : fRF = (Polynomial.X - Polynomial.C r₀) * rest := by
      simpa [fRF, rest, r₀] using (Finset.mul_prod_erase Finset.univ
        (fun j : Fin 5 => Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) (u j)))
        (Finset.mem_univ (0 : Fin 5))).symm
    have hrest_ne : rest ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _
    have hrest_eval : rest.eval r₀ ≠ 0 := by
      simp only [rest, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, r₀]
      refine sub_ne_zero.mpr fun heq => Finset.ne_of_mem_erase hj ?_
      exact (hu ((algebraMap k (RatFunc k)).injective heq)).symm
    have hrest_mult : Polynomial.rootMultiplicity r₀ rest = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hroot => absurd hroot hrest_eval)
    rw [hsplit, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₀) hrest_ne),
      Polynomial.rootMultiplicity_X_sub_C, hrest_mult, add_zero]
    simp
  have hmul_rhs : Polynomial.rootMultiplicity r₀ ((ψ b) ^ 2 * (Polynomial.C c₀ * fRF)) =
      2 * Polynomial.rootMultiplicity r₀ (ψ b) + 1 := by
    rw [Polynomial.rootMultiplicity_mul hrhs_ne,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₀_ne) hf_ne),
      hmul_sq (ψ b) hψb_ne, Polynomial.rootMultiplicity_C, hmul_f, zero_add]
  have hcontra : 2 * Polynomial.rootMultiplicity r₀ (ψ a) =
      2 * Polynomial.rootMultiplicity r₀ (ψ b) + 1 := by
    rw [← hmul_sq (ψ a) hψa_ne, ← hmul_rhs, ← hψF, hψ_eq]
  omega

omit [IsAlgClosed k] [CharZero k] in
/-- Division with remainder modulo `X₂² - F(X₀, X₁)` in `k[X₀, X₁, X₂]`. -/
theorem mvPoly_div_mod_quad (F₂ : MvPolynomial (Fin 2) k) (P : MvPolynomial (Fin 3) k) :
    let ι₂ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
      MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)
    let G : MvPolynomial (Fin 3) k := MvPolynomial.X 2 ^ 2 - ι₂ F₂
    ∃ (Q : MvPolynomial (Fin 3) k) (A B : MvPolynomial (Fin 2) k),
      P = Q * G + ι₂ A + ι₂ B * MvPolynomial.X 2 := by
  intro ι₂ G
  let R₂ := MvPolynomial (Fin 2) k
  let e : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial R₂ :=
    (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) (2 : Fin 3))).trans
      ((MvPolynomial.finSuccEquiv k 2).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) (1 : Fin 2)))))
  have he_X2 : e (MvPolynomial.X 2) = Polynomial.X := by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv k 2)
      ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) (2 : Fin 3))) (MvPolynomial.X 2))) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
      MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have he_X0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv k 2)
      ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) (2 : Fin 3))) (MvPolynomial.X 0))) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
      show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl, MvPolynomial.finSuccEquiv_X_succ,
      Polynomial.map_C]
    change Polynomial.C ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) (1 : Fin 2)))
      (MvPolynomial.X 1)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right]
  have he_X1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) := by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv k 2)
      ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 3) (2 : Fin 3))) (MvPolynomial.X 1))) = _
    have hswap1 : Equiv.swap (0 : Fin 3) (2 : Fin 3) 1 = (1 : Fin 3) := by decide
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hswap1,
      show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl, MvPolynomial.finSuccEquiv_X_succ,
      Polynomial.map_C]
    change Polynomial.C ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) (1 : Fin 2)))
      (MvPolynomial.X 0)) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left]
  have he_ι₂ (A : R₂) : e (ι₂ A) = Polynomial.C A := by
    have hcomp : e.toAlgHom.comp ι₂ = Polynomial.CAlgHom.comp (AlgHom.id k R₂) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simpa [ι₂] using he_X0
      · simpa [ι₂] using he_X1
    exact AlgHom.congr_fun hcomp A
  have he_G : e G = Polynomial.X ^ 2 - Polynomial.C F₂ := by
    simp only [G, map_sub, map_pow, he_X2, he_ι₂]
  let D : Polynomial R₂ := Polynomial.X ^ 2 - Polynomial.C F₂
  have hD_monic : D.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  let qP : Polynomial R₂ := e P /ₘ D
  let rP : Polynomial R₂ := e P %ₘ D
  have hdecomp : e P = rP + D * qP := (Polynomial.modByMonic_add_div (e P) D).symm
  have hrdeg : rP.degree < D.degree := Polynomial.degree_modByMonic_lt (e P) hD_monic
  have hDdeg : D.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hD_monic.ne_zero, Polynomial.natDegree_X_pow_sub_C F₂]
    rfl
  let a0 : R₂ := rP.coeff 0
  let a1 : R₂ := rP.coeff 1
  have hr_eq : rP = Polynomial.C a0 + Polynomial.C a1 * Polynomial.X := by
    ext m
    rcases m with _ | _ | m
    · simp [a0, a1]
    · simp [a0, a1]
    · have hgt : D.degree ≤ ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [hDdeg]; exact_mod_cast (by omega : 2 ≤ m + 2)
      have hlt : rP.degree < ((m + 2 : ℕ) : WithBot ℕ) := lt_of_lt_of_le hrdeg hgt
      rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
      simp
  refine ⟨e.symm qP, a0, a1, ?_⟩
  apply e.injective
  rw [map_add, map_add, map_mul, map_mul, e.apply_symm_apply, he_G, he_ι₂, he_ι₂, he_X2]
  calc e P = rP + D * qP := hdecomp
    _ = (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) + D * qP := congrArg (· + D * qP) hr_eq
    _ = qP * (Polynomial.X ^ 2 - Polynomial.C F₂) + Polynomial.C a0 +
          Polynomial.C a1 * Polynomial.X := by
        simp only [D]; ring

omit [IsAlgClosed k] in
/-- Helper: if `F = k(x, y, w)` with `x, y` algebraically independent over `k` and
`w² = ∏ (x - uⱼ) · ∏ (y - vⱼ) ≠ 0`, then `F` is transcendental over `k` and of general type.
Working over an opaque field `F` avoids unfolding `AdjoinRoot` or nested `IntermediateField`s. -/
private lemma isGeneralType_of_doubleCover_quintic
    {F : Type} [Field F] [Algebra k F] {u v : Fin 5 → k}
    (hu : Function.Injective u) (hv : Function.Injective v)
    {xF yF wF : F}
    (htop : IntermediateField.adjoin k ({xF, yF, wF} : Set F) = ⊤)
    (hindep : AlgebraicIndependent k ![xF, yF])
    (hw_ne : wF ≠ 0)
    (hw_sq : wF ^ 2 = (∏ j : Fin 5, (xF - algebraMap k F (u j))) *
      (∏ j : Fin 5, (yF - algebraMap k F (v j)))) :
    Algebra.Transcendental k F ∧ IsGeneralType k F := by
  have hfg : Algebra.EssFiniteType k F :=
    Algebra.EssFiniteType.of_adjoin_eq_top (S := {xF, yF, wF}) (by simp) htop
  let Axy : Subalgebra k F := Algebra.adjoin k (Set.range ![xF, yF])
  let xA : Axy := ⟨xF, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  let yA : Axy := ⟨yF, Algebra.subset_adjoin ⟨1, rfl⟩⟩
  let F_sub : Axy :=
    (∏ j : Fin 5, (xA - algebraMap k Axy (u j))) *
    (∏ j : Fin 5, (yA - algebraMap k Axy (v j)))
  have hF_sub_val : (F_sub : F) = wF ^ 2 := by
    rw [hw_sq]
    change (Axy.val) F_sub = _
    simp only [F_sub, map_mul, map_prod, map_sub, AlgHom.commutes]
    rfl
  have hF_sub_ne : F_sub ≠ 0 := by
    intro h0
    have : wF ^ 2 = 0 := by rw [← hF_sub_val, h0]; rfl
    exact hw_ne (eq_zero_of_pow_eq_zero this)
  -- Every element of `F = k(xF, yF, wF)` has the form `(a + b * wF) / c` with `a, b, c ∈ Axy`, `c ≠ 0`.
  let T : IntermediateField k F :=
    { carrier := {z : F | ∃ a b c : Axy, c ≠ 0 ∧ (c : F) * z = (a : F) + (b : F) * wF}
      zero_mem' := ⟨0, 0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 0, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun r => ⟨algebraMap k Axy r, 0, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, c₁, hc₁, h₁⟩ ⟨a₂, b₂, c₂, hc₂, h₂⟩
        refine ⟨a₁ * c₂ + a₂ * c₁, b₁ * c₂ + b₂ * c₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
        push_cast
        linear_combination (c₂ : F) * h₁ + (c₁ : F) * h₂
      mul_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, c₁, hc₁, h₁⟩ ⟨a₂, b₂, c₂, hc₂, h₂⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * F_sub, a₁ * b₂ + a₂ * b₁, c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
        push_cast
        rw [hF_sub_val]
        calc (c₁ : F) * (c₂ : F) * (z₁ * z₂) = ((c₁ : F) * z₁) * ((c₂ : F) * z₂) := by ring
          _ = ((a₁ : F) + (b₁ : F) * wF) * ((a₂ : F) + (b₂ : F) * wF) := by rw [h₁, h₂]
          _ = (a₁ : F) * (a₂ : F) + (b₁ : F) * (b₂ : F) * wF ^ 2 +
                ((a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F)) * wF := by ring
      inv_mem' := by
        rintro z ⟨a, b, c, hc, h⟩
        by_cases hz : z = 0
        · subst hz; exact ⟨0, 0, 1, one_ne_zero, by simp⟩
        · have hcF : (c : F) ≠ 0 := fun h0 => hc (Subtype.ext h0)
          have hcz_ne : (c : F) * z ≠ 0 := mul_ne_zero hcF hz
          have hsum_ne : (a : F) + (b : F) * wF ≠ 0 := h ▸ hcz_ne
          by_cases hconj : (a : F) - (b : F) * wF = 0
          · have ha_eq : (a : F) = (b : F) * wF := sub_eq_zero.mp hconj
            have hb_ne : b ≠ 0 := by
              intro hb0
              have hbF : (b : F) = 0 := congrArg Subtype.val hb0
              rw [ha_eq, hbF, zero_mul, add_zero] at hsum_ne
              exact hsum_ne rfl
            have h2F : (2 : F) ≠ 0 := by
              intro h0
              have h2k : algebraMap k F (2 : k) = algebraMap k F 0 := by
                rw [map_ofNat, map_zero, h0]
              exact (two_ne_zero : (2 : k) ≠ 0) ((algebraMap k F).injective h2k)
            have h2ne : (2 : Axy) ≠ 0 := by
              intro h0
              have h1 : (Axy.val (2 : Axy)) = Axy.val 0 := congrArg Axy.val h0
              rw [map_ofNat, map_zero] at h1
              exact h2F h1
            have h2bF_ne : (2 : Axy) * b * F_sub ≠ 0 :=
              mul_ne_zero (mul_ne_zero h2ne hb_ne) hF_sub_ne
            refine ⟨0, c, (2 : Axy) * b * F_sub, h2bF_ne, ?_⟩
            have hcz2 : (c : F) * z = 2 * (b : F) * wF := by rw [h, ha_eq]; ring
            have hmul_z : ((2 : F) * (b : F) * wF ^ 2 * z⁻¹) * z = ((c : F) * wF) * z := by
              rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
              calc (2 : F) * (b : F) * wF ^ 2 = (2 * (b : F) * wF) * wF := by ring
                _ = ((c : F) * z) * wF := by rw [← hcz2]
                _ = (c : F) * wF * z := by ring
            have hres := mul_right_cancel₀ hz hmul_z
            push_cast
            rw [hF_sub_val, zero_add]
            exact hres
          · have hnorm_ne : a ^ 2 - b ^ 2 * F_sub ≠ 0 := by
              intro h0
              have hF0 : (a : F) ^ 2 - (b : F) ^ 2 * wF ^ 2 = 0 := by
                rw [← hF_sub_val]
                exact congrArg Subtype.val h0
              have hfac : ((a : F) + (b : F) * wF) * ((a : F) - (b : F) * wF) = 0 := by
                linear_combination hF0
              exact (mul_ne_zero hsum_ne hconj) hfac
            refine ⟨c * a, -(c * b), a ^ 2 - b ^ 2 * F_sub, hnorm_ne, ?_⟩
            have hmul_z : (((a : F) ^ 2 - (b : F) ^ 2 * wF ^ 2) * z⁻¹) * z =
                ((c : F) * (a : F) + -((c : F) * (b : F)) * wF) * z := by
              rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
              calc (a : F) ^ 2 - (b : F) ^ 2 * wF ^ 2
                  = ((a : F) + (b : F) * wF) * ((a : F) - (b : F) * wF) := by ring
                _ = ((c : F) * z) * ((a : F) - (b : F) * wF) := by rw [← h]
                _ = ((c : F) * (a : F) + -((c : F) * (b : F)) * wF) * z := by ring
            have hres := mul_right_cancel₀ hz hmul_z
            simpa [hF_sub_val] using hres }
  have hT_top : T = ⊤ := by
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro t ht
    rcases ht with ht | ht | ht
    · rw [ht]; exact ⟨xA, 0, 1, one_ne_zero, by simp [xA]⟩
    · rw [ht]; exact ⟨yA, 0, 1, one_ne_zero, by simp [yA]⟩
    · rw [ht]; exact ⟨0, 1, 1, one_ne_zero, by simp⟩
  have halg_over : Algebra.IsAlgebraic Axy F := by
    refine ⟨fun z => ?_⟩
    have hzT : z ∈ T := hT_top.symm ▸ trivial
    obtain ⟨a, b, c, hc, hcz⟩ := hzT
    let p : Axy[X] :=
      Polynomial.C (c ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (2 * c * a) * Polynomial.X +
      Polynomial.C (a ^ 2 - b ^ 2 * F_sub)
    refine ⟨p, ?_, ?_⟩
    · intro hp0
      have hc2 : p.coeff 2 = c ^ 2 := by
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have h0 : c ^ 2 = 0 := by rw [← hc2, hp0, Polynomial.coeff_zero]
      exact hc (eq_zero_of_pow_eq_zero h0)
    · simp only [p, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change (c : F) ^ 2 * z ^ 2 - (2 * (c : F) * (a : F)) * z +
        ((a : F) ^ 2 - (b : F) ^ 2 * (F_sub : F)) = 0
      rw [hF_sub_val]
      have hsq : ((c : F) * z - (a : F)) ^ 2 = ((b : F) * wF) ^ 2 := by
        have h1 : (c : F) * z - (a : F) = (b : F) * wF := by linear_combination hcz
        rw [h1]
      linear_combination hsq
  have hbasis : IsTranscendenceBasis k ![xF, yF] :=
    hindep.isTranscendenceBasis_iff_isAlgebraic.mpr halg_over
  have hbig : HasBigPluricanonicalSystem k F 1 ∅ := by
    refine HasBigPluricanonicalSystem.of_mul_mem hfg hbasis (inv_ne_zero hw_ne) hbasis ?_
    intro a ha O hO
    have ha' : a = 1 ∨ a = xF ∨ a = yF := by
      rcases ha with rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    exact doubleCover_quintic_forms_mem_formsAt O hO.isOver hu hv hw_ne hw_sq ha'
  have hGT : IsGeneralType k F :=
    ((isLogGeneralType_iff (k := k) (K := F) (Δ := ∅)).mpr ⟨1, hbig⟩).isGeneralType
  have htrans : Algebra.Transcendental k F := ⟨xF, hindep.transcendental 0⟩
  exact ⟨htrans, hGT⟩

omit [IsAlgClosed k] in
/-- Package `DominatesGeneralType X` from an opaque function field `L` generated by `![xL, yL, wL]`
so the unifier never unfolds `AdjoinRoot`. -/
private lemma dominatesGeneralType_of_doubleCover_field
    {u v : Fin 5 → k} (hu : Function.Injective u) (hv : Function.Injective v)
    {X : Set (Fin 3 → k)}
    (L : Type) [Field L] [Algebra k L] (xL yL wL : L)
    (hvan : vanishingIdeal k {![xL, yL, wL]} = vanishingIdeal k X)
    (hgen : IntermediateField.adjoin k (Set.range ![xL, yL, wL]) = ⊤)
    (hindepL : AlgebraicIndependent k ![xL, yL])
    (hwL_ne : wL ≠ 0)
    (hwL_sq : wL ^ 2 = (∏ j : Fin 5, (xL - algebraMap k L (u j))) *
      (∏ j : Fin 5, (yL - algebraMap k L (v j)))) :
    DominatesGeneralType X := by
  let W : IntermediateField k L := ⊤
  let xW : W := ⟨xL, trivial⟩
  let yW : W := ⟨yL, trivial⟩
  let wW : W := ⟨wL, trivial⟩
  have htopW : IntermediateField.adjoin k ({xW, yW, wW} : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : (z : L) ∈ IntermediateField.adjoin k (Set.range ![xL, yL, wL]) :=
      hgen.symm ▸ trivial
    have hsub : IntermediateField.adjoin k (Set.range ![xL, yL, wL]) ≤
        (IntermediateField.adjoin k ({xW, yW, wW} : Set W)).map W.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨xW, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
      · exact ⟨yW, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
      · exact ⟨wW, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
    obtain ⟨z', hz', heq⟩ := hsub hz
    exact (Subtype.ext heq : z' = z) ▸ hz'
  have hindepW : AlgebraicIndependent k ![xW, yW] := by
    have hcomp : Subtype.val ∘ ![xW, yW] = ![xL, yL] := by ext i; fin_cases i <;> rfl
    exact AlgebraicIndependent.of_comp W.val (hcomp.symm ▸ hindepL)
  have hwW_ne : wW ≠ 0 := fun h0 => hwL_ne (congrArg Subtype.val h0)
  have hwW_sq : wW ^ 2 = (∏ j : Fin 5, (xW - algebraMap k W (u j))) *
      (∏ j : Fin 5, (yW - algebraMap k W (v j))) := Subtype.ext (by
    simpa [xW, yW, wW] using hwL_sq)
  obtain ⟨htrans, hGT⟩ := isGeneralType_of_doubleCover_quintic hu hv htopW hindepW hwW_ne hwW_sq
  exact ⟨L, inferInstance, inferInstance, ![xL, yL, wL], W, hvan, hgen.symm.le, htrans, hGT⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Irreducibility of `X² - F₂` over `Frac(k[X₀, X₁])`. -/
private lemma prod_quintic_poly_irreducible {u v : Fin 5 → k} (hu : Function.Injective u) :
    let R₂ := MvPolynomial (Fin 2) k
    let K₀ := FractionRing R₂
    let F₂ : R₂ :=
      (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
      (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap R₂ K₀ F₂) : K₀[X]) := by
  intro R₂ K₀ F₂
  let Pq : K₀[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap R₂ K₀ F₂)
  change Irreducible Pq
  have hPq_monic : Pq.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hPq_deg : Pq.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (algebraMap R₂ K₀ F₂)
  refine ⟨?_, ?_⟩
  · intro hu'
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu'
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hPq_monic.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hPq_monic.ne_zero (by rw [hab, h, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hPq_deg]
    by_cases ha : a.natDegree = 0
    · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : K₀ := -a.coeff 0 / a.leadingCoeff
        have hcoeff1 : a.coeff 1 = a.leadingCoeff := by
          rw [← ha1, Polynomial.coeff_natDegree]
        have haroot : a.eval r = 0 := by
          have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) :=
            (Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le).trans (by rw [hcoeff1])
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        have hPq_root : Pq.eval r = 0 := by rw [hab, Polynomial.eval_mul, haroot, zero_mul]
        simp only [Pq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hPq_root
        exact prod_quintic_not_sq hu r hPq_root

/-- Vanishing ideal equality for an opaque generic point `![xL, yL, wL]` on the double-cover
surface. -/
private lemma vanishingIdeal_doubleCover_eq {u v : Fin 5 → k}
    (hu : Function.Injective u)
    {L : Type} [Field L] [Algebra k L] {xL yL wL : L}
    (hwL_sq : wL ^ 2 = (∏ j : Fin 5, (xL - algebraMap k L (u j))) *
      (∏ j : Fin 5, (yL - algebraMap k L (v j))))
    (hlin : ∀ A B : MvPolynomial (Fin 2) k,
      MvPolynomial.aeval ![xL, yL] A + MvPolynomial.aeval ![xL, yL] B * wL = 0 →
        A = 0 ∧ B = 0) :
    let X : Set (Fin 3 → k) :=
      {p | p 2 ^ 2 = (∏ j : Fin 5, (p 0 - u j)) * (∏ j : Fin 5, (p 1 - v j))}
    vanishingIdeal k {![xL, yL, wL]} = vanishingIdeal k X := by
  intro X
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let F₂ : R₂ :=
    (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
    (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
  let ι₂ : R₂ →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)
  let F₃ : MvPolynomial (Fin 3) k :=
    (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
    (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
  have hι₂_F : ι₂ F₂ = F₃ := by
    simp only [ι₂, F₂, F₃, map_mul, map_prod, map_sub]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_
    · rw [MvPolynomial.rename_X, MvPolynomial.rename_C]; rfl
    · rw [MvPolynomial.rename_X, MvPolynomial.rename_C]; rfl
  let G : MvPolynomial (Fin 3) k := MvPolynomial.X 2 ^ 2 - F₃
  let ξ : Fin 3 → L := ![xL, yL, wL]
  have haeval_G : MvPolynomial.aeval ξ G = 0 := by
    simp only [G, F₃, map_sub, map_pow, map_mul, map_prod, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, sub_eq_zero]
    exact hwL_sq
  have haeval_ι₂ (A : R₂) : MvPolynomial.aeval ξ (ι₂ A) = MvPolynomial.aeval ![xL, yL] A := by
    rw [show ι₂ = MvPolynomial.rename Fin.castSucc from rfl, MvPolynomial.aeval_rename]
    have hfun : ξ ∘ Fin.castSucc = ![xL, yL] := by ext i; fin_cases i <;> rfl
    rw [hfun]
  have heval_ι₂ (A : R₂) (p : Fin 3 → k) :
      MvPolynomial.eval p (ι₂ A) = MvPolynomial.eval ![p 0, p 1] A := by
    rw [show ι₂ = MvPolynomial.rename Fin.castSucc from rfl, MvPolynomial.eval_rename]
    have hfun : p ∘ Fin.castSucc = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [hfun]
  ext P
  rw [mem_vanishingIdeal_singleton_iff]
  change MvPolynomial.aeval ξ P = 0 ↔ ∀ p ∈ X, MvPolynomial.eval p P = 0
  obtain ⟨Q, A, B, rfl⟩ := mvPoly_div_mod_quad F₂ P
  have hG_eq : MvPolynomial.X 2 ^ 2 - ι₂ F₂ = G := by rw [hι₂_F]
  rw [hG_eq]
  constructor
  · intro hξ p hpX
    have hG_p : MvPolynomial.eval p G = 0 := by
      simp only [G, F₃, map_sub, map_pow, map_mul, map_prod, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_eq_zero]
      exact hpX
    have hξ2 : MvPolynomial.aeval ξ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = wL := by
      simp [ξ]
    rw [map_add, map_add, map_mul, map_mul, haeval_G, mul_zero, zero_add,
      haeval_ι₂ A, haeval_ι₂ B, hξ2] at hξ
    obtain ⟨hA0, hB0⟩ := hlin A B hξ
    subst hA0; subst hB0
    simp [hG_p]
  · intro hX
    have hA0 : A = 0 := by
      apply MvPolynomial.funext
      intro q
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : k, w₀ ^ 2 =
          (∏ j : Fin 5, (q 0 - u j)) * (∏ j : Fin 5, (q 1 - v j)) :=
        IsAlgClosed.exists_pow_nat_eq _ two_pos
      have hp1 : ![q 0, q 1, w₀] ∈ X := by simpa [X] using hw₀
      have hp2 : ![q 0, q 1, -w₀] ∈ X := by simpa [X] using hw₀
      have h1 := hX ![q 0, q 1, w₀] hp1
      have h2 := hX ![q 0, q 1, -w₀] hp2
      have hG1 : MvPolynomial.eval ![q 0, q 1, w₀] G = 0 := by
        simp [G, F₃, sub_eq_zero]; exact hw₀
      have hG2 : MvPolynomial.eval ![q 0, q 1, -w₀] G = 0 := by
        simp [G, F₃, sub_eq_zero]; exact hw₀
      have hq1 : ![![q 0, q 1, w₀] 0, ![q 0, q 1, w₀] 1] = q := by ext i; fin_cases i <;> rfl
      have hq2 : ![![q 0, q 1, -w₀] 0, ![q 0, q 1, -w₀] 1] = q := by ext i; fin_cases i <;> rfl
      have h1' : MvPolynomial.eval q A + MvPolynomial.eval q B * w₀ = 0 := by
        rw [map_add, map_add, map_mul, map_mul, hG1, mul_zero, zero_add, heval_ι₂, heval_ι₂,
          hq1] at h1
        simpa using h1
      have h2' : MvPolynomial.eval q A + MvPolynomial.eval q B * (-w₀) = 0 := by
        rw [map_add, map_add, map_mul, map_mul, hG2, mul_zero, zero_add, heval_ι₂, heval_ι₂,
          hq2] at h2
        simpa using h2
      have h2A : (2 : k) * MvPolynomial.eval q A = 0 := by linear_combination h1' + h2'
      exact (mul_eq_zero.mp h2A).resolve_left two_ne_zero
    subst hA0
    have hB0 : B = 0 := by
      have hBF : B ^ 2 * F₂ = 0 := by
        apply MvPolynomial.funext
        intro q
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : k, w₀ ^ 2 =
            (∏ j : Fin 5, (q 0 - u j)) * (∏ j : Fin 5, (q 1 - v j)) :=
          IsAlgClosed.exists_pow_nat_eq _ two_pos
        have hp1 : ![q 0, q 1, w₀] ∈ X := by simpa [X] using hw₀
        have h1 := hX ![q 0, q 1, w₀] hp1
        have hG1 : MvPolynomial.eval ![q 0, q 1, w₀] G = 0 := by
          simp [G, F₃, sub_eq_zero]; exact hw₀
        have hq1 : ![![q 0, q 1, w₀] 0, ![q 0, q 1, w₀] 1] = q := by ext i; fin_cases i <;> rfl
        have h1' : MvPolynomial.eval q B * w₀ = 0 := by
          rw [map_add, map_add, map_mul, map_mul, hG1, mul_zero, zero_add, map_zero, map_zero,
            zero_add, heval_ι₂, hq1] at h1
          simpa using h1
        have hFq : MvPolynomial.eval q F₂ = w₀ ^ 2 := by
          simp [F₂]; exact hw₀.symm
        simp only [map_mul, map_pow, hFq]
        calc MvPolynomial.eval q B ^ 2 * w₀ ^ 2 = (MvPolynomial.eval q B * w₀) ^ 2 := by ring
          _ = 0 := by rw [h1', zero_pow two_ne_zero]
      have hF₂_ne : F₂ ≠ 0 := fun h0 =>
        prod_quintic_not_sq (v := v) hu 0 (by
          rw [zero_pow two_ne_zero]
          change (0 : K₀) = algebraMap R₂ K₀ F₂
          rw [h0, map_zero])
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hBF).resolve_right hF₂_ne)
    subst hB0
    simp [haeval_G]

omit [IsAlgClosed k] [CharZero k] in
/-- Construct the generic function field `L = k(x, y)[w] / (w² - F₂)` of the double-cover surface,
returning `L` existentially so downstream proofs treat `L` as opaque. -/
private lemma exists_doubleCover_generic_field {u v : Fin 5 → k}
    (hu : Function.Injective u) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (xL yL wL : L),
      (∀ A B : MvPolynomial (Fin 2) k,
        MvPolynomial.aeval ![xL, yL] A + MvPolynomial.aeval ![xL, yL] B * wL = 0 →
          A = 0 ∧ B = 0) ∧
      IntermediateField.adjoin k (Set.range ![xL, yL, wL]) = ⊤ ∧
      AlgebraicIndependent k ![xL, yL] ∧
      wL ≠ 0 ∧
      wL ^ 2 = (∏ j : Fin 5, (xL - algebraMap k L (u j))) *
        (∏ j : Fin 5, (yL - algebraMap k L (v j))) := by
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let F₂ : R₂ :=
    (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
    (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
  let Pq : K₀[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap R₂ K₀ F₂)
  have : Fact (Irreducible Pq) := ⟨prod_quintic_poly_irreducible hu⟩
  let L : Type := AdjoinRoot Pq
  let xL : L := algebraMap R₂ L (MvPolynomial.X 0)
  let yL : L := algebraMap R₂ L (MvPolynomial.X 1)
  let wL : L := AdjoinRoot.root Pq
  let ξ : Fin 3 → L := ![xL, yL, wL]
  have haeval_Pq : Polynomial.aeval wL Pq = 0 := by
    rw [show wL = AdjoinRoot.root Pq from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hwL_sq_F₂ : wL ^ 2 = algebraMap K₀ L (algebraMap R₂ K₀ F₂) := by
    have hroot := haeval_Pq
    simp only [Pq, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hroot
    exact hroot
  have hwL_sq : wL ^ 2 = (∏ j : Fin 5, (xL - algebraMap k L (u j))) *
      (∏ j : Fin 5, (yL - algebraMap k L (v j))) := by
    have hroot := hwL_sq_F₂
    have hmap : algebraMap K₀ L (algebraMap R₂ K₀ F₂) = algebraMap R₂ L F₂ :=
      (IsScalarTower.algebraMap_apply R₂ K₀ L F₂).symm
    rw [hmap] at hroot
    have hC (c : k) : algebraMap R₂ L (MvPolynomial.C c) = algebraMap k L c := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k R₂ L]
    simpa [F₂, xL, yL, map_mul, map_prod, map_sub, hC] using hroot
  have hval_eq : ∀ q : R₂, MvPolynomial.aeval ![xL, yL] q = algebraMap R₂ L q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k R₂ L]
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      fin_cases i <;> simp [map_mul, h₁, xL, yL]
  have hlin : ∀ A B : R₂, MvPolynomial.aeval ![xL, yL] A + MvPolynomial.aeval ![xL, yL] B * wL = 0 →
      A = 0 ∧ B = 0 := by
    intro A B hAB
    rw [hval_eq A, hval_eq B] at hAB
    have hlin' : algebraMap K₀ L (algebraMap R₂ K₀ A) +
        algebraMap K₀ L (algebraMap R₂ K₀ B) * wL = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply R₂ K₀ L] using hAB
    have hB0 : B = 0 := by
      by_contra hB
      have hBK : algebraMap R₂ K₀ B ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R₂ K₀)).mpr hB
      have hBL : algebraMap K₀ L (algebraMap R₂ K₀ B) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K₀ L).injective).mpr hBK
      have hw_eq : wL = algebraMap K₀ L (-(algebraMap R₂ K₀ A) / algebraMap R₂ K₀ B) := by
        rw [map_div₀, map_neg]
        refine eq_div_of_mul_eq hBL ?_
        linear_combination hlin'
      have hroot := haeval_Pq
      rw [hw_eq, Polynomial.aeval_algebraMap_apply] at hroot
      have hrootK : Pq.eval (-(algebraMap R₂ K₀ A) / algebraMap R₂ K₀ B) = 0 :=
        (algebraMap K₀ L).injective (by simpa using hroot)
      have hsqK : (-(algebraMap R₂ K₀ A) / algebraMap R₂ K₀ B) ^ 2 = algebraMap R₂ K₀ F₂ := by
        simpa [Pq, sub_eq_zero] using hrootK
      exact prod_quintic_not_sq hu _ hsqK
    subst hB0
    have hA0 : A = 0 := by
      simp only [map_zero, zero_mul, add_zero] at hlin'
      have hAK : algebraMap R₂ K₀ A = 0 :=
        (algebraMap K₀ L).injective (hlin'.trans (RingHom.map_zero (algebraMap K₀ L)).symm)
      exact IsFractionRing.injective R₂ K₀ (hAK.trans (RingHom.map_zero (algebraMap R₂ K₀)).symm)
    exact ⟨hA0, rfl⟩
  have hgen : IntermediateField.adjoin k (Set.range ξ) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hK₀_le : ∀ r : K₀, algebraMap K₀ L r ∈ IntermediateField.adjoin k (Set.range ξ) := by
      intro r
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R₂) r
      rw [map_div₀]
      have hR₂_mem (p : R₂) : algebraMap R₂ L p ∈ IntermediateField.adjoin k (Set.range ξ) := by
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k R₂ L]
          exact (IntermediateField.adjoin k (Set.range ξ)).algebraMap_mem c
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | mul_X p₁ i h₁ =>
          rw [map_mul]
          refine mul_mem h₁ ?_
          fin_cases i
          · exact IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
          · exact IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
      have hstep (p : R₂) : algebraMap K₀ L (algebraMap R₂ K₀ p) = algebraMap R₂ L p :=
        (IsScalarTower.algebraMap_apply R₂ K₀ L p).symm
      rw [hstep a, hstep b]
      exact div_mem (hR₂_mem a) (hR₂_mem b)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    have hpoly : ∀ q : K₀[X], Polynomial.aeval (AdjoinRoot.root Pq) q ∈
        IntermediateField.adjoin k (Set.range ξ) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        have hw_mem : AdjoinRoot.root Pq ∈ IntermediateField.adjoin k (Set.range ξ) :=
          IntermediateField.subset_adjoin k _ ⟨2, rfl⟩
        exact mul_mem (hK₀_le c) (pow_mem hw_mem n)
    exact hpoly p
  have hindepL : AlgebraicIndependent k ![xL, yL] := by
    rw [algebraicIndependent_iff]
    intro p hp
    exact (hlin p 0 (by simpa using hp)).1
  have hwL_ne : wL ≠ 0 := by
    intro h0
    have hB0 : (1 : R₂) = 0 := (hlin 0 1 (by simp [h0])).2
    exact one_ne_zero hB0
  exact ⟨L, inferInstance, inferInstance, xL, yL, wL, hlin, hgen, hindepL, hwL_ne, hwL_sq⟩

/-- **Main surface theorem.** For any algebraically closed field `k` of characteristic zero and
injective five-tuples `u, v : Fin 5 → k`, the double-cover surface
`w² = ∏_{j=0}^4 (x - uⱼ) · ∏_{j=0}^4 (y - vⱼ)` in `k³` is cut out in degree `10` and dominates a
variety of general type. -/
theorem doubleCover_product_quintic_isCutOut_and_dominatesGeneralType
    {u v : Fin 5 → k} (hu : Function.Injective u) (hv : Function.Injective v) :
    let X : Set (Fin 3 → k) :=
      {p | p 2 ^ 2 = (∏ j : Fin 5, (p 0 - u j)) * (∏ j : Fin 5, (p 1 - v j))}
    IsCutOutInDegree 10 X ∧ DominatesGeneralType X := by
  intro X
  let F₃ : MvPolynomial (Fin 3) k :=
    (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u j))) *
    (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v j)))
  let G : MvPolynomial (Fin 3) k := MvPolynomial.X 2 ^ 2 - F₃
  have hdeg_lin (i : Fin 3) (c : k) :
      (MvPolynomial.X i - MvPolynomial.C c : MvPolynomial (Fin 3) k).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X i).le (by simp))
  have hdeg_prod (i : Fin 3) (r : Fin 5 → k) :
      (∏ j : Fin 5, (MvPolynomial.X i - MvPolynomial.C (r j))).totalDegree ≤ 5 := by
    have hfin (s : Finset (Fin 5)) :
        (∏ j ∈ s, (MvPolynomial.X i - MvPolynomial.C (r j))).totalDegree ≤ s.card := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        have h1 := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdeg_lin i (r a)) ih)
        omega
    simpa using hfin Finset.univ
  have hdegG : G.totalDegree ≤ 10 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hdeg_prod 0 u) (hdeg_prod 1 v))
  have hcut : IsCutOutInDegree 10 X := by
    refine ⟨{G}, by simpa using hdegG, ?_⟩
    ext p
    simp [X, G, F₃, sub_eq_zero]
  obtain ⟨L, _, _, xL, yL, wL, hlin, hgen, hindepL, hwL_ne, hwL_sq⟩ :=
    exists_doubleCover_generic_field (v := v) hu
  have hvan : vanishingIdeal k {![xL, yL, wL]} = vanishingIdeal k X :=
    vanishingIdeal_doubleCover_eq hu hwL_sq hlin
  exact ⟨hcut, dominatesGeneralType_of_doubleCover_field hu hv L xL yL wL hvan hgen hindepL hwL_ne hwL_sq⟩

end SurfaceConstruction

end PostAbcErdos
