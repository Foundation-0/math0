import CauchyBinetFaddeev.CauchyBinet
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Non-negativity

Every Gram minor is a sum of squares of maximal minors, by Cauchy–Binet. Over a linearly ordered
commutative ring, non-negative weights therefore make every term and every coefficient of
`det (1 + λ S)` non-negative.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

/-- `det (G_I) = ∑_{|J| = p} det (u_{I,J}) ^ 2`, over any commutative ring. -/
theorem det_gram_eq_sum_sq {ι κ R : Type*} [CommRing R] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (u : Matrix ι κ R) {p : ℕ} {I : Finset ι} (hI : I.card = p) :
    det (of fun a b : I => u a ⬝ᵥ u b) = ∑ J : {J : Finset κ // J.card = p},
      det (u.submatrix (I.orderEmbOfFin hI) (J.1.orderEmbOfFin J.2)) ^ 2 := by
  rw [← det_gram_of_enum u (I.orderEmbOfFin hI).injective (fun i => by
    rw [← mem_coe, ← I.range_orderEmbOfFin hI, Set.mem_range])]
  have h := cauchy_binet (u.submatrix (I.orderEmbOfFin hI) id)
    (u.submatrix (I.orderEmbOfFin hI) id)ᵀ
  refine h.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [sq, ← det_transpose ((u.submatrix (I.orderEmbOfFin hI) id)ᵀ.submatrix _ _)]
  rfl

variable {ι κ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype κ]

/-- Gram determinants are non-negative. -/
theorem det_gram_nonneg {m : Type*} [Fintype m] [DecidableEq m] (v : Matrix m κ R) :
    0 ≤ det (gram v) := by
  let e := Fintype.equivFin m
  let c := Fintype.equivFin κ
  have h : (gram v).submatrix e.symm e.symm =
      v.submatrix e.symm c.symm * (v.submatrix e.symm c.symm)ᵀ := by
    ext a b
    exact (Equiv.sum_comp c.symm fun k => v (e.symm a) k * v (e.symm b) k).symm
  rw [← det_submatrix_equiv_self e.symm, h, cauchy_binet]
  refine Finset.sum_nonneg fun J _ => ?_
  rw [← det_transpose ((v.submatrix e.symm c.symm)ᵀ.submatrix _ _)]
  exact mul_self_nonneg _

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- **Non-negativity** of every term of the expansion and of every coefficient. -/
theorem weighted_gram_pushforward_nonneg {w : ι → R} (hw : ∀ i, 0 ≤ w i) (u : Matrix ι κ R)
    (p : ℕ) :
    (∀ I : Finset ι, 0 ≤ (∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b)) ∧
      0 ≤ (det (1 + (X : R[X]) • (scatter w u).map C)).coeff p := by
  have h : ∀ I : Finset ι, 0 ≤ (∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b) := fun I =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i)
      (det_gram_nonneg (u.submatrix (Subtype.val : I → ι) id))
  refine ⟨h, ?_⟩
  rw [weighted_cauchy_binet_charpoly]
  exact Finset.sum_nonneg fun I _ => h I

end CauchyBinetFaddeev
