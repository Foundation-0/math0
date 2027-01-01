import RamseyGeometry
import TensorProjection
import LineColor

/- Forward implication of the classification in openai/math,
   EuclideanRamsey.lean:42-45. The quotient separates a prescribed
   spatial block from the joint range of two additive maps. -/

namespace OAI.EuclideanRamsey
open scoped TensorProduct
noncomputable section

private theorem separate_block {P X Y : Type} [AddCommGroup P] [Module ℚ P]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (A : P →+ X) (G : P →+ Y) (J : Y)
    (h : ¬ ∃ p, A p = 0 ∧ G p = J) :
    ∃ f : X →+ ℚ, (∀ p, G p = 0 → f (A p) = 0) ∧
      ∀ p, G p = J → f (A p) = 1 := by
  let T : P →ₗ[ℚ] X × Y := (A.prod G).toRatLinearMap
  let S := LinearMap.range T
  have hn : (0, J) ∉ S := by
    rintro ⟨p,hp⟩
    exact h ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hne : S.mkQ (0,J) ≠ 0 := fun e => hn ((Submodule.Quotient.mk_eq_zero S).mp e)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  let L := g.comp S.mkQ
  have hz (p : P) : L (A p, G p) = 0 := by
    have hp : S.mkQ (A p, G p) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr ⟨p, rfl⟩
    exact (congrArg g hp).trans (map_zero _)
  have hu : L (0,J) = 1 := hg
  let f : X →+ ℚ := ⟨⟨fun x => -L (x,0), by change -L 0 = 0; rw [map_zero, neg_zero]⟩, fun x y => by
    change -L (x+y,0) = -L (x,0) + -L (y,0)
    rw [show (x+y,(0 : Y)) = (x,0) + (y,0) by simp, map_add, neg_add]⟩
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    change -L (A p, 0) = 0
    rw [← hp, hz, neg_zero]
  · intro p hp
    have he : (A p, G p) = (A p, 0) + (0, J) := by simp [hp]
    have ht := hz p
    rw [he, map_add, hu] at ht
    change -L (A p, 0) = 1
    linarith

private theorem sum_components {s : ℕ} {X : Type} [AddCommGroup X]
    (f : (Fin s → X) →+ ℚ) (u : Fin s → X) :
    (∑ i, (f (fun j => if i = j then u i else 0) : ℝ)) = (f u : ℝ) := by
  have he : (∑ i, fun j => if i = j then u i else 0) = u := by
    funext j
    simp [Finset.sum_apply]
  rw [← Rat.cast_sum, ← map_sum, he]

variable {s d : ℕ} (a : Fin s → Space d)

private abbrev ArraySpace := Matrix (Option (Fin d)) (Option (Fin d)) (TensorRing a)

private def evaluation : ArraySpace a →+ (Fin s → TensorRing a) where
  toFun P i := ∑ α, ∑ β, (augmented a i α ⊗ₜ[ℚ] (1 : Coeff a)) * P α β *
    ((1 : Coeff a) ⊗ₜ[ℚ] augmented a i β)
  map_zero' := by funext i; simp
  map_add' P Q := by funext i; simp [mul_add, add_mul, Finset.sum_add_distrib]

private def spatial : ArraySpace a →+ (Fin d → Fin d → Coeff a) where
  toFun P k l := multiply a (P (some k) (some l))
  map_zero' := by funext k l; simp
  map_add' P Q := by funext k l; simp

private def identityBlock (k l : Fin d) : Coeff a := if k = l then 1 else 0

private theorem constant_array (z : TensorRing a) :
    ∃ P, evaluation a P = (fun _ => z) ∧ spatial a P = 0 := by
  let P : ArraySpace a := fun k l => if k = none ∧ l = none then z else 0
  refine ⟨P, ?_, ?_⟩
  · funext i
    simp [evaluation, P, Fintype.sum_option, augmented, ← Algebra.TensorProduct.one_def]
  · funext k l
    simp [spatial, P]

/-- The same point function works for all congruent realizations. -/
private theorem realize_block (o : Fin s) (hspan : affineSpan ℝ (Set.range a) = ⊤) :
    ∃ H : ∀ D, Space D → TensorRing a,
      ∀ (D : ℕ) (b : Fin s → Space D), Congruent a b →
        ∃ P, evaluation a P = (fun i => H D (b i)) ∧ spatial a P = identityBlock a := by
  obtain ⟨π, B, hπ, hmul, hl, hr, hm⟩ := tensor_projection a
  refine ⟨fun _ x => ∑ j, B (x j) (x j), ?_⟩
  intro D b hb
  obtain ⟨R, he, hg⟩ := congruent_rows a b o hspan hb
  let P : ArraySpace a := fun k l => ∑ j, B (R j k) (R j l)
  refine ⟨P, ?_, ?_⟩
  · funext i
    change (∑ k, ∑ l, (augmented a i k ⊗ₜ[ℚ] (1 : Coeff a)) * P k l *
      ((1 : Coeff a) ⊗ₜ[ℚ] augmented a i l)) = ∑ j, B (b i j) (b i j)
    have row (j : Fin D) := project_row a B hl hr hm (augmented a i) (R j)
    simp only [he] at row
    simp_rw [← row]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [P, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  · funext k l
    change multiply a (∑ j, B (R j (some k)) (R j (some l))) = identityBlock a k l
    rw [map_sum]
    simp only [hmul, ← map_sum, hg, identityBlock]
    split <;> simp [hπ]

theorem ramsey_implies_field (hs : 2 ≤ s) (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hR : Ramsey a) : FieldCriterion a := by
  classical
  by_contra hno
  have hn : ¬ ∃ P, evaluation a P = 0 ∧ spatial a P = identityBlock a := by
    rintro ⟨P,hp,hq⟩
    exact hno ⟨P, fun i => congrFun hp i, fun k l => congrFun (congrFun hq k) l⟩
  obtain ⟨f,hzero,hone⟩ := separate_block (evaluation a) (spatial a) (identityBlock a) hn
  obtain ⟨H, hH⟩ := realize_block a ⟨0, by omega⟩ hspan
  refine ramsey_sum_obstruction a hs
    (fun D i x => (f (fun j => if i = j then H D x else 0) : ℝ)) ?_ ?_ hR
  · intro D x
    obtain ⟨P,hp,hq⟩ := constant_array a (H D x)
    rw [sum_components f (fun _ => H D x), ← hp, hzero P hq, Rat.cast_zero]
  · intro D b hb
    obtain ⟨P,hp,hq⟩ := hH D b hb
    rw [sum_components f (fun i => H D (b i)), ← hp, hone P hq, Rat.cast_one]

end
end OAI.EuclideanRamsey
