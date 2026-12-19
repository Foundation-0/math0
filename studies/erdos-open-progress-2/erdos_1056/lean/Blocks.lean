import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.ZMod.Basic

/-! The fixed-offset obstruction for distinct nonempty finite sets. -/
open Polynomial Finset
namespace Blocks

noncomputable def poly (S : Finset ℤ) : ℤ[X] := (∏ a ∈ S, (X - C (-a))) - 1

theorem monic {S : Finset ℤ} (hs : S.Nonempty) : (poly S).Monic := by
  apply (monic_prod_X_sub_C (fun a : ℤ => -a) S).sub_of_left
  apply degree_lt_degree
  rw [natDegree_one, natDegree_finsetProd_X_sub_C_eq_card]
  exact card_pos.mpr hs

theorem deg {S : Finset ℤ} (hs : S.Nonempty) : (poly S).natDegree = S.card := by
  unfold poly
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_finsetProd_X_sub_C_eq_card]
  rw [natDegree_one, natDegree_finsetProd_X_sub_C_eq_card]
  exact card_pos.mpr hs

theorem detect (S : Finset ℤ) (a : ℤ) : eval (-a) (poly S) = -1 ↔ a ∈ S := by
  rw [poly, eval_sub, eval_prod, eval_one, sub_eq_iff_eq_add, neg_add_cancel]
  simp [prod_eq_zero_iff, neg_add_eq_zero]

theorem injective : Function.Injective poly := by
  intro S T e
  ext a
  rw [← detect, ← detect, e]

theorem irreducible {S : Finset ℤ} (hs : S.Nonempty) : Irreducible (poly S) := by
  refine (monic hs).irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro h
    have := deg hs
    rw [h, natDegree_one] at this
    exact (card_pos.mpr hs).ne this
  intro f g hf hg hfg
  by_contra! h
  have de : f.natDegree + g.natDegree = S.card := by
    rw [← natDegree_mul hf.ne_zero hg.ne_zero, hfg, deg hs]
  have e : f + g = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f + g)
      (f := fun a : S => -(a : ℤ)) (fun a b hab => Subtype.ext (neg_injective hab))
    · intro a
      have m := (detect S a).mpr a.property
      rw [← hfg, eval_mul] at m
      rw [eval_add]
      have u := IsUnit.of_mul_eq_one (a := eval (-(a : ℤ)) f) (-eval (-(a : ℤ)) g)
        (by rw [mul_neg, m, neg_neg])
      rcases Int.isUnit_iff.mp u with e | e <;> rw [e] at m ⊢ <;> simp at m <;> omega
    · rw [Fintype.card_coe]
      exact (natDegree_add_le f g).trans_lt (max_lt (by omega) (by omega))
  have ee := congrArg leadingCoeff (eq_neg_of_add_eq_zero_left e)
  rw [leadingCoeff_neg, hf.leadingCoeff, hg.leadingCoeff] at ee
  omega

noncomputable def obstruction (S T : Finset ℤ) : ℤ := (poly S).resultant (poly T) S.card T.card

theorem nonzero {S T : Finset ℤ} (hs : S.Nonempty) (ht : T.Nonempty) (hne : S ≠ T) :
    obstruction S T ≠ 0 := by
  let φ := algebraMap ℤ ℚ
  have a : Irreducible ((poly S).map φ) :=
    ((monic hs).irreducible_iff_irreducible_map_fraction_map).mp (irreducible hs)
  have b : Irreducible ((poly T).map φ) :=
    ((monic ht).irreducible_iff_irreducible_map_fraction_map).mp (irreducible ht)
  have cop : IsCoprime ((poly S).map φ) ((poly T).map φ) := by
    rw [a.coprime_iff_not_dvd, a.dvd_irreducible_iff_associated b]
    intro he
    have eq := eq_of_monic_of_associated ((monic hs).map φ) ((monic ht).map φ) he
    exact hne (injective (Polynomial.map_injective φ (IsFractionRing.injective ℤ ℚ) eq))
  have rn := resultant_ne_zero _ _ cop
  rw [(monic hs).natDegree_map, (monic ht).natDegree_map, deg hs, deg ht,
      resultant_map_map] at rn
  intro e
  unfold obstruction at e
  exact rn (by rw [e, map_zero])

theorem eval_mod (p : ℕ) (x : ZMod p) (S : Finset ℤ) :
    eval₂ (Int.castRingHom (ZMod p)) x (poly S) = (∏ a ∈ S, (x + ↑a)) - 1 := by
  simp only [poly, eval₂_sub, eval₂_one, eval₂_finsetProd, eval₂_X, eval₂_C]
  simp

theorem divides {S T : Finset ℤ} (hs : S.Nonempty) (ht : T.Nonempty)
    {p : ℕ} (x : ZMod p)
    (hS : ∏ a ∈ S, (x + (a : ZMod p)) = 1)
    (hT : ∏ a ∈ T, (x + (a : ZMod p)) = 1) : (p : ℤ) ∣ obstruction S T := by
  obtain ⟨u, v, _, _, e⟩ := exists_mul_add_mul_eq_C_resultant (poly S) (poly T)
    (deg hs).le (deg ht).le (.inl (card_pos.mpr hs).ne')
  have ev := congrArg (eval₂ (Int.castRingHom (ZMod p)) x) e
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval_mod, eval_mod, hS, hT, eval₂_C] at ev
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa [obstruction] using ev.symm

theorem bound {S T : Finset ℤ} (hs : S.Nonempty) (ht : T.Nonempty) (hne : S ≠ T)
    {p : ℕ} (x : ZMod p)
    (hS : ∏ a ∈ S, (x + (a : ZMod p)) = 1)
    (hT : ∏ a ∈ T, (x + (a : ZMod p)) = 1) : p ≤ (obstruction S T).natAbs := by
  exact Int.natAbs_le_of_dvd_ne_zero (divides hs ht x hS hT) (nonzero hs ht hne)

#print axioms irreducible
#print axioms bound
end Blocks
