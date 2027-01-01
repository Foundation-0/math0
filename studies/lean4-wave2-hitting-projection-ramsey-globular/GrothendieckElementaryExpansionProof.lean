import Mathlib
import OAI.CategoryTheory.Globular.CutoffExpansion

/- uncompiled_source
   openai/math, ComparatorChallenges/GrothendieckElementaryExpansion.lean:465-472.
   The definitions come from OAI/CategoryTheory/Globular/Model.lean.
   The cutoff argument adapts ElementaryExpansion.lean:9-62, Apache-2.0.
   The splitting below is independent of the cellular presentation of X. -/

namespace OAI

universe u v w

namespace Grothendieck

open CategoryTheory CategoryTheory.Limits

namespace GlobularTheory.Model

/-- A retraction acts on the based quotient without a basepoint cast.
Below the attaching dimension it is already a two-sided inverse on cells. -/
theorem expansion_split {C : GlobularTheory.{v}} (hC : C.IsCoherator)
    {X Y : C.Model} (n : ℕ) (a : disk C n ⟶ X) (i : X ⟶ Y)
    (b : disk C (n + 1) ⟶ Y) (sq : IsPushout a (J C n) i b) :
    (∃ g : Y.Components → X.Components, Function.LeftInverse g (componentsMap i) ∧
      (0 < n → Function.RightInverse g (componentsMap i))) ∧
    ∀ (x : X.underlying.Cell 0) (k : ℕ),
      ∃ g : Y.HomotopyGroup hC ((underlyingMap i).app 0 x) k → X.HomotopyGroup hC x k,
        Function.LeftInverse g (homotopyMap i hC x k) ∧
        (k + 1 < n → Function.RightInverse g (homotopyMap i hC x k)) := by
  obtain ⟨r, hr⟩ := elementary_pushout_retraction hC n a i b sq
  have left (d : ℕ) (z : X.underlying.Cell d) :
      (underlyingMap r).app d ((underlyingMap i).app d z) = z :=
    congrArg (fun f : X ⟶ X => (underlyingMap f).app d z) hr
  have right (d : ℕ) (hd : d < n) (z : Y.underlying.Cell d) :
      (underlyingMap i).app d ((underlyingMap r).app d z) = z := by
    obtain ⟨w, rfl⟩ := (elementary_pushout_low_bijective hC n a i b sq d hd).surjective z
    rw [left]
  constructor
  · refine ⟨componentsMap r, ?_, ?_⟩
    · intro z
      induction z using Quot.inductionOn with | h z =>
        exact congrArg (Quot.mk (X.underlying.Joined 0)) (left 0 z)
    · intro hn z
      induction z using Quot.inductionOn with | h z =>
        exact congrArg (Quot.mk (Y.underlying.Joined 0)) (right 0 hn z)
  · intro x k
    let y := (underlyingMap i).app 0 x
    have base : (underlyingMap r).app k (Y.baseCell hC y k) = X.baseCell hC x k :=
      (map_baseCell r hC y k).trans (congrArg (fun t => X.baseCell hC t k) (left 0 x))
    let back : Y.Loops hC y k → X.Loops hC x k := fun z =>
      ⟨(underlyingMap r).app (k + 1) z.1,
        by rw [← (underlyingMap r).source_app, z.2.1, base],
        by rw [← (underlyingMap r).target_app, z.2.2, base]⟩
    let g : Y.HomotopyGroup hC y k → X.HomotopyGroup hC x k :=
      Quot.map back (by
        intro z w h
        exact (underlyingMap r).map_joined h)
    refine ⟨g, ?_, ?_⟩
    · intro z
      induction z using Quot.inductionOn with | h z =>
        apply congrArg (Quot.mk _)
        apply Subtype.ext
        exact left (k + 1) z.1
    · intro hk z
      induction z using Quot.inductionOn with | h z =>
        apply congrArg (Quot.mk _)
        apply Subtype.ext
        exact right (k + 1) hk z.1

end GlobularTheory.Model

namespace GlobularSet

theorem lift_at_cutoff {X Y R S : GlobularSet.{v}}
    (i : Hom X Y) (j : Hom R S) (a : Hom X R) (b : Hom Y S)
    (sq : i.comp b = a.comp j) (hj : ExactBoundaryTest j) (d : ℕ)
    (ha : ∀ k, k ≤ d → Function.Bijective (a.app k))
    (hb : Function.Injective (b.app d)) (hb₁ : Function.Surjective (b.app (d+1)))
    (bd : X.Boundary d) (y : Y.Cell d) (hy : Y.boundary d y = i.boundaryMap d bd) :
    ∃ x : X.Cell d, X.boundary d x = bd ∧ Y.Joined d (i.app d x) y := by
  have hy' : S.boundary d (b.app d y) = j.boundaryMap d (a.boundaryMap d bd) := by
    rw [← b.boundary_app,hy, ← Hom.boundaryMap_comp, sq, Hom.boundaryMap_comp]
  obtain ⟨r,hr,z,zs,zt⟩ := hj d (a.boundaryMap d bd) (b.app d y) hy'
  obtain ⟨x,hx⟩ := (ha d le_rfl).surjective r
  have hxbd : X.boundary d x = bd := by
    apply (Hom.boundaryMap_bijective_of_low a d (fun k hk => ha k (by omega))).injective
    rw [a.boundary_app,hx,hr]
  obtain ⟨c,hc⟩ := hb₁ z
  have hsquare : b.app d (i.app d x) = j.app d (a.app d x) :=
    congrFun (congrArg (fun f => f.app d) sq) x
  refine ⟨x,hxbd,c, ?_, ?_⟩
  · apply hb
    rw [b.source_app,hc,zs,hsquare,hx]
  · apply hb
    rw [b.target_app,hc,zt]

end GlobularSet

theorem elementary_expansion (C : GlobularTheory.{v}) (hC : C.IsCoherator)
    (X : C.Model) (hX : X.IsCellular) (n : ℕ)
    (a : GlobularTheory.Model.disk C n ⟶ X)
    (Y : C.Model) (i : X ⟶ Y)
    (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y)
    (square : IsPushout a (GlobularTheory.Model.J C n) i b) :
    GlobularTheory.Model.WeakEquivalence hC i := by
  apply GlobularTheory.Model.weakEquivalence_of_exactBoundaryTest hC
  intro d bd y hy
  let q := max n (d + 1)
  have hnq : n ≤ q := Nat.le_max_left _ _
  have hdq : d ≤ q := by dsimp [q]; omega
  have hd₁q : d+1 ≤ q := Nat.le_max_right _ _
  let F := GlobularTheory.Model.cutoffFunctor hC q
  let ηX := GlobularTheory.Model.underlyingMap
    (GlobularTheory.Model.cutoffUnit hC q X)
  let ηY := GlobularTheory.Model.underlyingMap
    (GlobularTheory.Model.cutoffUnit hC q Y)
  have hs : (GlobularTheory.Model.underlyingMap i).comp ηY =
      ηX.comp (GlobularTheory.Model.underlyingMap (F.map i).hom) :=
    congrArg GlobularTheory.Model.underlyingMap
      ((GlobularTheory.Model.cutoffAdjunction hC q).unit.naturality i)
  exact GlobularSet.lift_at_cutoff
    (GlobularTheory.Model.underlyingMap i)
    (GlobularTheory.Model.underlyingMap (F.map i).hom) ηX ηY hs
    (GlobularTheory.Model.cutoff_elementary_exactBoundaryTest hC q n hnq hX a i b square)
    d (fun k hk => GlobularTheory.Model.cutoffUnit_low_bijective hC q X k (hk.trans hdq))
    (GlobularTheory.Model.cutoffUnit_low_bijective hC q Y d hdq).injective
    (GlobularTheory.Model.cutoffUnit_low_bijective hC q Y (d+1) hd₁q).surjective bd y hy

end Grothendieck

end OAI
