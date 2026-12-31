import CauchyBinetFaddeev.Basic

/-!
# Cauchy–Binet and the weighted Gram expansion

Cauchy–Binet follows by comparing the top coefficient of `det (1 + λ A B)` with the coefficient of
the same degree in `det (1 + λ B A)`, which Mathlib expands into principal minors. The same argument
applied to `S = uᵀ (diag(w) u)` gives the weighted expansion of `det (1 + λ S)`.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

section CauchyBinet

variable {R : Type*} [CommRing R]

/-- **Cauchy–Binet.** The determinant of a product `(p × n) (n × p)` is the sum over the
`p`-element subsets `s` of `n` of the products of the corresponding maximal minors, the elements of
`s` being listed in increasing order. -/
theorem cauchy_binet {p : ℕ} {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix (Fin p) n R) (B : Matrix n (Fin p) R) :
    det (A * B) = ∑ s : {s : Finset n // s.card = p},
      det (A.submatrix id (s.1.orderEmbOfFin s.2)) *
        det (B.submatrix (s.1.orderEmbOfFin s.2) id) := by
  have h1 : det (A * B) = detCoeff (B * A) p := by
    rw [detCoeff_mul_comm, ← detCoeff_card, Fintype.card_fin]
  rw [h1, detCoeff, coeff_det_one_add_X_smul_eq_sum_minors,
    Finset.sum_subtype (univ.powersetCard p) (p := fun s : Finset n => s.card = p)
      (fun s => by simp [Finset.mem_powersetCard])
      (fun s => ((B * A).submatrix (Subtype.val : s → n) Subtype.val).det)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← det_submatrix_equiv_self (s.1.orderIsoOfFin s.2).toEquiv, mul_comm, ← det_mul]
  congr 1

end CauchyBinet

section Pushforward

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Weighted Cauchy–Binet expansion.** Over any commutative ring,
`[λ ^ p] det (1 + λ S) = ∑_{|I| = p} (∏_{i ∈ I} w i) det (G_I)`. -/
theorem weighted_cauchy_binet_charpoly (w : ι → R) (u : Matrix ι κ R) (p : ℕ) :
    (det (1 + (X : R[X]) • (scatter w u).map C)).coeff p =
      ∑ I ∈ univ.powersetCard p,
        (∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b) := by
  change detCoeff (scatter w u) p = _
  rw [scatter_eq, detCoeff_mul_comm, detCoeff, coeff_det_one_add_X_smul_eq_sum_minors]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h : ((diagonal w * u) * uᵀ).submatrix (Subtype.val : I → ι) Subtype.val =
      diagonal (fun i : I => w i) * of fun a b : I => u a ⬝ᵥ u b := by
    ext a b
    rw [Matrix.mul_assoc, submatrix_apply, diagonal_mul, diagonal_mul]
    rfl
  rw [h, det_mul, det_diagonal, Finset.prod_coe_sort I w]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A repeated index makes the tuple Gram matrix singular. -/
theorem det_gram_of_not_injective {p : ℕ} (u : Matrix ι κ R) {f : Fin p → ι}
    (hf : ¬ Function.Injective f) : det (of fun a b => u (f a) ⬝ᵥ u (f b)) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective] using hf
  exact det_zero_of_row_eq hne (by ext c; simp [hab])

omit [Fintype ι] [DecidableEq κ] in
/-- The minor of the Gram matrix on a finite set can be computed from any enumeration of it. -/
theorem det_gram_of_enum {m : Type*} [Fintype m] [DecidableEq m] (u : Matrix ι κ R)
    {I : Finset ι} {f : m → ι} (hf : Function.Injective f) (hI : ∀ i, i ∈ I ↔ ∃ a, f a = i) :
    det (of fun a b => u (f a) ⬝ᵥ u (f b)) = det (of fun a b : I => u a ⬝ᵥ u b) := by
  let e : m ≃ I := Equiv.ofBijective (fun a => ⟨f a, (hI _).2 ⟨a, rfl⟩⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h),
      fun i => ((hI i).1 i.2).imp fun _ h => Subtype.ext h⟩
  exact det_submatrix_equiv_self e (of fun a b : I => u a ⬝ᵥ u b)

omit [DecidableEq κ] in
/-- The tuples with image `I`, `|I| = p`, are the `p!` enumerations of `I`, and all contribute the
same term. -/
theorem sum_tuples_with_image {p : ℕ} (w : ι → R) (u : Matrix ι κ R) {I : Finset ι}
    (hI : I.card = p) :
    ∑ f : Fin p → ι with univ.image f = I,
        (∏ a, w (f a)) * det (of fun a b => u (f a) ⬝ᵥ u (f b)) =
      (p.factorial : R) * ((∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b)) := by
  have hinj : ∀ f : Fin p → ι, univ.image f = I → Function.Injective f := fun f himg => by
    have hc : (univ.image f).card = (univ : Finset (Fin p)).card := by simp [himg, hI]
    simpa using Finset.card_image_iff.1 hc
  have hcard : (univ.filter fun f : Fin p → ι => univ.image f = I).card = p.factorial := by
    have hc : Fintype.card (Fin p ≃ I) = p.factorial := by
      rw [Fintype.card_equiv (I.equivFinOfCardEq hI).symm, Fintype.card_fin]
    rw [← hc, ← card_univ]
    symm
    refine Finset.card_bij (fun e _ a => (e a : ι)) ?_ ?_ ?_
    · intro e _
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext i
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
    · intro e _ e' _ h
      ext a
      exact congrFun h a
    · intro f hf
      have himg : univ.image f = I := (mem_filter.1 hf).2
      have hmem : ∀ a, f a ∈ I := fun a => himg ▸ mem_image_of_mem f (mem_univ a)
      refine ⟨Equiv.ofBijective (fun a => (⟨f a, hmem a⟩ : I)) ?_, mem_univ _, rfl⟩
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b h => hinj f himg (congrArg Subtype.val h), by simp [hI]⟩
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun f hf => ?_
  have himg : univ.image f = I := (mem_filter.1 hf).2
  rw [det_gram_of_enum u (hinj f himg) (I := I) (by simp [← himg]), ← himg,
    Finset.prod_image fun a _ b _ h => hinj f himg h]

/-- **Ordered-tuple form**, valid over every commutative ring. -/
theorem ordered_tuple_pushforward (w : ι → R) (u : Matrix ι κ R) (p : ℕ) :
    ∑ f : Fin p → ι, (∏ a, w (f a)) * det (of fun a b => u (f a) ⬝ᵥ u (f b)) =
      (p.factorial : R) * (det (1 + (X : R[X]) • (scatter w u).map C)).coeff p := by
  rw [weighted_cauchy_binet_charpoly, Finset.mul_sum,
    ← Finset.sum_fiberwise (univ : Finset (Fin p → ι)) (fun f => univ.image f),
    ← Finset.sum_subset (Finset.subset_univ (univ.powersetCard p))]
  · exact Finset.sum_congr rfl fun I hI => sum_tuples_with_image w u (mem_powersetCard.1 hI).2
  · intro I _ hI
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [det_gram_of_not_injective u, mul_zero]
    intro hinj
    refine hI (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
    rw [← (mem_filter.1 hf).2, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- The ordered-tuple form solved for the coefficient, over a `ℚ`-algebra. -/
theorem coeff_eq_inv_factorial_smul_tuple_sum [Algebra ℚ R] (w : ι → R) (u : Matrix ι κ R)
    (p : ℕ) :
    (det (1 + (X : R[X]) • (scatter w u).map C)).coeff p =
      (p.factorial : ℚ)⁻¹ •
        ∑ f : Fin p → ι, (∏ a, w (f a)) * det (of fun a b => u (f a) ⬝ᵥ u (f b)) := by
  have hp : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  rw [ordered_tuple_pushforward, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hp]

omit [Fintype ι] [DecidableEq ι] in
/-- A Gram determinant of more than `d` points in dimension `d` is zero. -/
theorem det_gram_eq_zero {m : Type*} [Fintype m] [DecidableEq m] (v : Matrix m κ R)
    (h : Fintype.card κ < Fintype.card m) : det (gram v) = 0 := by
  rw [gram_eq, ← detCoeff_card, detCoeff_mul_comm, detCoeff_eq_zero _ h]

omit [DecidableEq ι] in
/-- **Vanishing above the ambient dimension**, for any number of points: if `p > d`, the weighted
`p`-tuple sum is zero, because each term is. -/
theorem pushforward_vanishes_above_dim (w : ι → R) (u : Matrix ι κ R) {p : ℕ}
    (hp : Fintype.card κ < p) :
    (∀ f : Fin p → ι, det (of fun a b => u (f a) ⬝ᵥ u (f b)) = 0) ∧
      ∑ f : Fin p → ι, (∏ a, w (f a)) * det (of fun a b => u (f a) ⬝ᵥ u (f b)) = 0 := by
  have h : ∀ f : Fin p → ι, det (of fun a b => u (f a) ⬝ᵥ u (f b)) = 0 := fun f =>
    det_gram_eq_zero (u.submatrix f id) (by simpa using hp)
  exact ⟨h, Finset.sum_eq_zero fun f _ => by rw [h f, mul_zero]⟩

end Pushforward

end CauchyBinetFaddeev
