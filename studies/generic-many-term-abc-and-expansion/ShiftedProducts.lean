import AffineExpansion

/-!
# Shifted products in number fields

The shift can vary with the set. The bound depends only on the degree bound and
the exponent loss. The family indexed by t b has affine map a ↦ b a + t b.
-/

open Finset Real Module Growth
open scoped Pointwise

namespace SumProduct

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B C : Finset K}

/-- Three independent sets. Neither A nor its translate needs to equal B or C. -/
theorem shifted_three_sets (n : ℕ) {t : K} (ht : t ≠ 0) {N : ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (az : 0 ∉ A) (bz : 0 ∉ B) (cz : 0 ∉ C)
    (an : #A ≤ N) (bn : #B ≤ N) (cn : #C ≤ N)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #((A.image (· + t)) * B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  let ρ : K → Kˣ := fun x ↦ if hx : x = 0 then 1 else Units.mk0 (x / t) (div_ne_zero hx ht)
  let D := B.image (fun b ↦ t * b)
  have size : #D = #B := card_image_of_injective _ (mul_right_injective₀ ht)
  have sub : affineImage ρ A D ⊆ (A.image (· + t)) * B := by
    intro x hx
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_image₂.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    have nz := mul_ne_zero ht (show b ≠ 0 from fun e ↦ bz (e ▸ hb))
    have coeff : (ρ (t * b) : K) = b := by
      simp [ρ, nz, ht]
    exact mem_mul.mpr ⟨a + t, mem_image_of_mem _ ha, b, hb, by rw [coeff]; ring⟩
  have expand := lt_card_affine_or_lt_card_mul ρ n hA (show D.Nonempty from hB.image _)
    hC az cz an (size.trans_le bn) cn large
  rw [size] at expand
  exact expand.imp_left fun h ↦ h.trans_le (Nat.cast_le.mpr (card_le_card sub))

omit [Field K] [NumberField K] in
private theorem erase_half {S : Finset K} (two : 2 ≤ #S) (x : K) :
    #S ≤ 2 * #(S.erase x) := by
  by_cases hx : x ∈ S
  · rw [card_erase_of_mem hx]
    omega
  · rw [erase_eq_of_notMem hx]
    omega

/-- Both product sets use all of A, even if it contains 0 or -t. -/
theorem shifted_products_large (n : ℕ) {t : K} (ht : t ≠ 0)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ #A) :
    (#A : ℝ) ^ (2 - 1 / (n + 1) : ℝ) ≤
      4 * max (#(A * A) : ℝ) #((A.image (· + t)) * (A.image (· + t))) := by
  have two : 2 ≤ #A := le_trans (by omega) ((le_tower _ _).trans large)
  let X := A.erase 0
  let Y := (A.image (· + t)).erase 0
  have card : #(A.image (· + t)) = #A := card_image_of_injective _ (add_left_injective t)
  have hx : #A ≤ 2 * #X := erase_half two 0
  have hy : #A ≤ 2 * #Y := card.symm.trans_le (erase_half (two.trans_eq card.symm) 0)
  have xle : #X ≤ #A := card_erase_le
  have yle : #Y ≤ #A := card_erase_le.trans_eq card
  have p : 0 < (#A : ℝ) := by exact_mod_cast (show 0 < #A from by omega)
  have smaller (S : Finset K) (hs : #A ≤ 2 * #S) :
      (#A : ℝ) ^ (2 - 1 / (n + 1) : ℝ) ≤
        4 * ((#X * #S : ℝ) * (#A : ℝ) ^ (-(1 / (n + 1) : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add p, Real.rpow_two, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ : (#A : ℝ) ≤ 2 * #X := by exact_mod_cast hx
    have h₂ : (#A : ℝ) ≤ 2 * #S := by exact_mod_cast hs
    nlinarith [mul_le_mul h₁ h₂ (by positivity) (by positivity)]
  obtain left | right := shifted_three_sets n ht (A := X) (B := Y) (C := X)
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (notMem_erase _ _) (notMem_erase _ _) (notMem_erase _ _) xle yle xle large
  · have sub : X.image (· + t) * Y ⊆ (A.image (· + t)) * (A.image (· + t)) :=
      mul_subset_mul (image_mono (fun a : K ↦ a + t) (erase_subset 0 A)) (erase_subset _ _)
    exact (smaller Y hy).trans (mul_le_mul_of_nonneg_left
      (left.le.trans ((Nat.cast_le.mpr (card_le_card sub)).trans (le_max_right _ _))) (by norm_num))
  · have sub : X * X ⊆ A * A := mul_subset_mul (erase_subset _ _) (erase_subset _ _)
    exact (smaller X hx).trans (mul_le_mul_of_nonneg_left
      (right.le.trans ((Nat.cast_le.mpr (card_le_card sub)).trans (le_max_left _ _))) (by norm_num))

/-- The constant is uniform over all nonzero shifts and fields of degree at most d. -/
theorem shifted_products (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {t : F}, t ≠ 0 → ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ (2 - ε) ≤
          max (#(A * A) : ℝ) #((A.image (· + t)) * (A.image (· + t))) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let T := tower 9 (700 * (n + 1) + d)
  refine ⟨(4 + (T : ℝ) ^ 2)⁻¹, by positivity, ?_⟩
  intro F _ _ _ hd t ht A hA
  rw [inv_mul_le_iff₀ (by positivity)]
  have one : 1 ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  by_cases h : T ≤ #A
  · have large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A :=
      (tower_mono le_rfl (Nat.add_le_add_left hd _)).trans h
    exact (Real.rpow_le_rpow_of_exponent_le one (sub_le_sub_left hn.le 2)).trans
      ((shifted_products_large n ht large).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
  · have prod : 1 ≤ (#(A * A) : ℝ) := by exact_mod_cast (hA.mul hA).card_pos
    calc
      _ ≤ (#A : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ ≤ 4 + (T : ℝ) ^ 2 := by
        rw [Real.rpow_two]
        exact le_add_of_nonneg_of_le (by norm_num) (by gcongr; omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (prod.trans (le_max_left _ _))

#print axioms shifted_three_sets
#print axioms shifted_products_large
#print axioms shifted_products
end SumProduct
