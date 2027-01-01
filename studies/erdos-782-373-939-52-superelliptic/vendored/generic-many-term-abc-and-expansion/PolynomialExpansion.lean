import AffineExpansion
import ShiftedProducts
import IteratedShiftedProducts

/-!
# Expansion for affine families parametrized by a finite set

Only the exceptional slopes and the multiplicities of the intercepts matter.
Polynomial degree bounds certify these two hypotheses uniformly in the coefficients.
The final application treats the four single-zero fractional linear families.
-/

open Finset Real Module Growth
open scoped Pointwise

namespace SumProduct

variable {K : Type} [Field K] [DecidableEq K] [NumberField K] {A : Finset K}

/-- Choose one nonzero slope per intercept after dropping the exceptional parameters. -/
theorem bounded_fibre_expansion_large (n r f : ℕ) (hf : 1 ≤ f) (g h : K → K)
    (zeros : #{y ∈ A | g y = 0} ≤ r)
    (fibres : ∀ b, #{y ∈ A | h y = b} ≤ f)
    (enough : 2 * r ≤ #A)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ #A) :
    (#A : ℝ) ^ (2 - 1 / (n + 1) : ℝ) ≤
      4 * f * max (#(A * A) : ℝ) #(image₂ (fun a y => g y * a + h y) A A) := by
  let X := A.erase 0
  let U := A.filter (fun y => g y ≠ 0)
  let B := U.image h
  have two : 2 ≤ #A := le_trans (by omega) ((le_tower _ _).trans large)
  have hx : #A ≤ 2 * #X := by
    unfold X
    by_cases hz : 0 ∈ A
    · rw [card_erase_of_mem hz]
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  have hu : #A ≤ 2 * #U := by
    have eq : #{y ∈ A | g y = 0} + #U = #A := card_filter_add_card_filter_not _
    omega
  have subU : U ⊆ A := filter_subset ..
  have ub : #U ≤ f * #B :=
    card_le_mul_card_image U f fun b _ =>
      (card_le_card (filter_subset_filter _ subU)).trans (fibres b)
  have hb : #A ≤ 2 * f * #B := by rw [mul_assoc]; omega
  have chooseSlope (b : K) : ∃ s : Kˣ, b ∈ B → ∃ y ∈ A, h y = b ∧ (s : K) = g y := by
    by_cases mem : b ∈ B
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp mem
      obtain ⟨hay, nz⟩ := mem_filter.mp hy
      exact ⟨Units.mk0 _ nz, fun _ => ⟨y, hay, rfl, rfl⟩⟩
    · exact ⟨1, fun e => (mem e).elim⟩
  choose ρ spec using chooseSlope
  have sub : affineImage ρ X B ⊆ image₂ (fun a y => g y * a + h y) A A := by
    intro z hz
    obtain ⟨a, ha, b, hmem, rfl⟩ := mem_image₂.mp hz
    obtain ⟨y, hy, he, hs⟩ := spec b hmem
    exact mem_image₂.mpr ⟨a, (mem_erase.mp ha).2, y, hy, by rw [he, hs]⟩
  have nx : X.Nonempty := card_pos.mp (by omega)
  have nb : B.Nonempty := (show U.Nonempty from card_pos.mp (by omega)).image _
  have bn : #B ≤ #A := card_image_le.trans (card_le_card subU)
  have az : 0 ∉ X := notMem_erase 0 A
  have estimate (S : Finset K) (hs : #A ≤ 2 * f * #S) :
      (#A : ℝ) ^ (2 - 1 / (n + 1) : ℝ) ≤
        4 * f * ((#X * #S : ℝ) * (#A : ℝ) ^ (-(1 / (n + 1) : ℝ))) := by
    have p : 0 < (#A : ℝ) := by exact_mod_cast (show 0 < #A by omega)
    rw [sub_eq_add_neg, Real.rpow_add p, Real.rpow_two, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ : (#A : ℝ) ≤ 2 * #X := by exact_mod_cast hx
    have h₂ : (#A : ℝ) ≤ 2 * f * #S := by exact_mod_cast hs
    nlinarith [mul_le_mul h₁ h₂ (by positivity) (by positivity)]
  have xle : #X ≤ #A := card_erase_le
  obtain left | right := lt_card_affine_or_lt_card_mul ρ n nx nb nx az az xle bn xle large
  · exact (estimate B hb).trans (mul_le_mul_of_nonneg_left
      (left.le.trans ((Nat.cast_le.mpr (card_le_card sub)).trans (le_max_right _ _))) (by positivity))
  · have subX : X ⊆ A := erase_subset ..
    have hx' : #A ≤ 2 * f * #X :=
      hx.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf))
    exact (estimate X hx').trans (mul_le_mul_of_nonneg_left
      (right.le.trans ((Nat.cast_le.mpr (card_le_card (mul_subset_mul subX subX))).trans
        (le_max_left _ _))) (by positivity))

/-- The functions and the field may be chosen after the constant. -/
theorem bounded_fibre_expansion (d r f : ℕ) (hf : 1 ≤ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ (g h : F → F) (A : Finset F), A.Nonempty →
        #{y ∈ A | g y = 0} ≤ r → (∀ b, #{y ∈ A | h y = b} ≤ f) →
        c * (#A : ℝ) ^ (2 - ε) ≤
          max (#(A * A) : ℝ) #(image₂ (fun a y => g y * a + h y) A A) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let T := tower 9 (700 * (n + 1) + d) + 2 * r
  have fp : 0 < f := hf
  refine ⟨(4 * f + (T : ℝ) ^ 2)⁻¹, by positivity, ?_⟩
  intro F _ _ _ hd g h A hA zeros fibres
  rw [inv_mul_le_iff₀ (by positivity)]
  have one : 1 ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  by_cases big : T ≤ #A
  · have large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A :=
      (tower_mono le_rfl (Nat.add_le_add_left hd _)).trans
        ((Nat.le_add_right _ _).trans big)
    exact (Real.rpow_le_rpow_of_exponent_le one (sub_le_sub_left hn.le 2)).trans
      ((bounded_fibre_expansion_large n r f hf g h zeros fibres
        ((Nat.le_add_left _ _).trans big) large).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
  · have prod : 1 ≤ (#(A * A) : ℝ) := by exact_mod_cast (hA.mul hA).card_pos
    calc
      _ ≤ (#A : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ ≤ 4 * f + (T : ℝ) ^ 2 := by
        rw [Real.rpow_two]
        exact le_add_of_nonneg_of_le (by positivity) (by gcongr; omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (prod.trans (le_max_left _ _))

open Polynomial in
omit [NumberField K] in
private theorem eval_zeros_le (A : Finset K) {p : K[X]} (hp : p ≠ 0) :
    #{x ∈ A | p.eval x = 0} ≤ p.natDegree := by
  refine (card_le_card ?_).trans (p.roots.toFinset_card_le.trans p.card_roots')
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hx).2)

open Polynomial in
/-- Any degree bounds suffice. No restriction on the coefficients is needed. -/
theorem polynomial_bivariate_expansion (d r f : ℕ) (hf : 1 ≤ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ g h : F[X], g ≠ 0 → g.natDegree ≤ r →
        1 ≤ h.natDegree → h.natDegree ≤ f → ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ (2 - ε) ≤
          max (#(A * A) : ℝ) #(image₂ (fun a y => g.eval y * a + h.eval y) A A) := by
  obtain ⟨c, hc, bound⟩ := bounded_fibre_expansion d r f hf hε
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ hd g h hg gr hh hf' A hA
  refine bound hd (fun y => g.eval y) (fun y => h.eval y) A hA
    ((eval_zeros_le A hg).trans gr) ?_
  intro b
  have nz : h - C b ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, natDegree_C] at hh
    omega
  simpa only [eval_sub, eval_C, sub_eq_zero, natDegree_sub_C] using
    (eval_zeros_le A nz).trans (natDegree_sub_C.trans_le hf')

open Polynomial in
/-- The polynomial y(a+y), with the same y in both factors. -/
theorem mul_add_sq_expansion (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ (2 - ε) ≤
          max (#(A * A) : ℝ) #(image₂ (fun a y => y * (a + y)) A A) := by
  obtain ⟨c, hc, bound⟩ := polynomial_bivariate_expansion d 1 2 (by decide) hε
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ hd A hA
  have e := bound hd X (X ^ 2) X_ne_zero (by simp) (by simp) (by simp) A hA
  simpa only [eval_X, eval_mul, eval_pow, mul_add, sq] using e

#print axioms bounded_fibre_expansion_large
#print axioms bounded_fibre_expansion
#print axioms polynomial_bivariate_expansion
#print axioms mul_add_sq_expansion

omit [NumberField K] in
private theorem inv_product_card (S : Finset K) : #(S⁻¹ * S⁻¹) = #(S * S) := by
  simpa using card_inv (S * S)

omit [NumberField K] in
/-- Invert the input, the output, both, or neither to obtain a nonconstant
affine map with nonzero intercept. Inversion preserves product cardinality. -/
private theorem mobius_normal_form {α β γ δ : K} (det : α * δ - β * γ ≠ 0)
    (zero : α = 0 ∨ β = 0 ∨ γ = 0 ∨ δ = 0)
    (diag : β ≠ 0 ∨ γ ≠ 0) (anti : α ≠ 0 ∨ δ ≠ 0)
    (X : Finset K) (nz : 0 ∉ X) :
    let Y := X.image (fun x => (α * x + β) / (γ * x + δ))
    ∃ S : Finset K, #S = #X ∧ #(S * S) = #(X * X) ∧
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧
        let T := S.image (fun x => a * x + b)
        Finset.card (T * T) = #(Y * Y) := by
  intro Y
  have nonzero (x : K) (hx : x ∈ X) : x ≠ 0 := fun he => nz (he ▸ hx)
  rcases zero with rfl | rfl | rfl | rfl
  · simp only [zero_mul, zero_sub, neg_ne_zero, ne_eq, mul_eq_zero, not_or] at det
    have hδ := anti.resolve_left (by simp)
    refine ⟨X, rfl, rfl, γ / β, δ / β, div_ne_zero det.2 det.1, div_ne_zero hδ det.1, ?_⟩
    have e : X.image (fun x => γ / β * x + δ / β) = Y⁻¹ := by
      unfold Y
      rw [inv_def, image_image]
      apply image_congr
      intro x _
      simp only [Function.comp_apply, zero_mul, zero_add, inv_div]
      ring
    dsimp only
    rw [e, inv_product_card]
  · simp only [zero_mul, sub_zero, ne_eq, mul_eq_zero, not_or] at det
    have hγ := diag.resolve_left (by simp)
    refine ⟨X⁻¹, card_inv _, inv_product_card _, δ / α, γ / α,
      div_ne_zero det.2 det.1, div_ne_zero hγ det.1, ?_⟩
    have e : (X⁻¹).image (fun x => δ / α * x + γ / α) = Y⁻¹ := by
      unfold Y
      rw [inv_def, inv_def, image_image, image_image]
      apply image_congr
      intro x hx
      have hx' := nonzero x hx
      have ha := det.1
      simp only [Function.comp_apply, add_zero, inv_div]
      field_simp
      ring
    dsimp only
    rw [e, inv_product_card]
  · simp only [mul_zero, sub_zero, ne_eq, mul_eq_zero, not_or] at det
    have hβ := diag.resolve_right (by simp)
    refine ⟨X, rfl, rfl, α / δ, β / δ, div_ne_zero det.1 det.2, div_ne_zero hβ det.2, ?_⟩
    have e : X.image (fun x => α / δ * x + β / δ) = Y := by
      apply image_congr
      intro x _
      simp only [zero_mul, zero_add]
      ring
    dsimp only
    rw [e]
  · simp only [mul_zero, zero_sub, neg_ne_zero, ne_eq, mul_eq_zero, not_or] at det
    have hα := anti.resolve_right (by simp)
    refine ⟨X⁻¹, card_inv _, inv_product_card _, β / γ, α / γ,
      div_ne_zero det.1 det.2, div_ne_zero hα det.2, ?_⟩
    have e : (X⁻¹).image (fun x => β / γ * x + α / γ) = Y := by
      unfold Y
      rw [inv_def, image_image]
      apply image_congr
      intro x hx
      have hx' := nonzero x hx
      have hg := det.2
      simp only [Function.comp_apply, add_zero]
      field_simp
      ring
    dsimp only
    rw [e]

/-- All four single-zero Möbius families. When γ = 0 the displayed erasure
removes 0 by the field convention for division by zero. This also implies
the bound with the entire affine image in that case. -/
theorem mobius_elementary_expansion (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {α β γ δ : F}, α * δ - β * γ ≠ 0 →
      (α = 0 ∨ β = 0 ∨ γ = 0 ∨ δ = 0) → (β ≠ 0 ∨ γ ≠ 0) → (α ≠ 0 ∨ δ ≠ 0) →
      ∀ A : Finset F, A.Nonempty →
        let Y := (A.erase (-δ / γ)).image (fun x => (α * x + β) / (γ * x + δ))
        c * (#A : ℝ) ^ (2 - ε) ≤ max (#(A * A) : ℝ) #(Y * Y) := by
  obtain ⟨c, hc, bound⟩ := iterated_two_affine d 2 (by decide) hε
  refine ⟨min c 1 / 16, by positivity, ?_⟩
  intro F _ _ _ hd α β γ δ det zero diag anti A hA Y
  have one : 1 ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  by_cases big : 4 ≤ #A
  · let X := (A.erase (-δ / γ)).erase 0
    have loss (S : Finset F) (x : F) : #S ≤ #(S.erase x) + 1 := by
      by_cases hx : x ∈ S
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    have half : #A ≤ 2 * #X := by
      have := loss A (-δ / γ)
      have := loss (A.erase (-δ / γ)) 0
      unfold X
      omega
    have nx : X.Nonempty := card_pos.mp (by omega)
    let Z := X.image (fun x => (α * x + β) / (γ * x + δ))
    obtain ⟨S, size, prod, a, b, ha, hb, eq⟩ :=
      mobius_normal_form det zero diag anti X (notMem_erase _ _)
    have ns : S.Nonempty := card_pos.mp (by rw [size]; exact nx.card_pos)
    have applyBound := bound hd (a₁ := 1) (b₁ := 0) (a₂ := a) (b₂ := b)
      one_ne_zero ha (by simpa using hb) S ns
    dsimp only at eq
    have result : c * (#X : ℝ) ^ (2 - ε) ≤ max (#(X * X) : ℝ) #(Z * Z) := by
      simpa only [Nat.cast_ofNat, size, one_mul, add_zero, image_id', sq, prod, eq, Z] using applyBound
    have sx : X ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
    have sz : Z ⊆ Y := image_mono _ (erase_subset _ _)
    have xle : (#X : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card sx)
    have xhalf : (#A : ℝ) ≤ 2 * #X := by exact_mod_cast half
    have compare : (#A : ℝ) ^ (2 - ε) ≤ 16 * (#X : ℝ) ^ (2 - ε) := by
      have xp : 0 < (#X : ℝ) := by exact_mod_cast nx.card_pos
      rw [sub_eq_add_neg, Real.rpow_add (by linarith : 0 < (#A : ℝ)), Real.rpow_add xp,
        Real.rpow_two, Real.rpow_two, ← mul_assoc]
      exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_nonpos xp xle (by linarith))
        (by positivity) (by positivity)
    calc
      _ ≤ c / 16 * (16 * (#X : ℝ) ^ (2 - ε)) := by
        gcongr
        exact min_le_left ..
      _ = c * (#X : ℝ) ^ (2 - ε) := by ring
      _ ≤ _ := result.trans (max_le_max
        (Nat.cast_le.mpr (card_le_card (mul_subset_mul sx sx)))
        (Nat.cast_le.mpr (card_le_card (mul_subset_mul sz sz))))
  · have prod : 1 ≤ (#(A * A) : ℝ) := by exact_mod_cast (hA.mul hA).card_pos
    have small : (#A : ℝ) ≤ 4 := by exact_mod_cast (show #A ≤ 4 by omega)
    have upper : (#A : ℝ) ^ (2 - ε) ≤ 16 := by
      refine (Real.rpow_le_rpow_of_exponent_le one (sub_le_self 2 hε.le)).trans ?_
      rw [Real.rpow_two]
      nlinarith
    calc
      _ ≤ 1 / 16 * (16 : ℝ) := by
        gcongr
        exact min_le_right ..
      _ = 1 := by norm_num
      _ ≤ _ := prod.trans (le_max_left _ _)

#print axioms mobius_elementary_expansion
end SumProduct
