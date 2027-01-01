import Apex
import FoldDefect
import CatZeroCone
open CatZeroCone
open scoped RealInnerProductSpace
noncomputable section
namespace HilbertBook.Fold
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

theorem product_opposite (x y : WithLp 2 (X × Y)) :
    IsOpposite x y ↔ IsOpposite x.fst y.fst ∧ IsOpposite x.snd y.snd := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : WithLp 2 (X × Y) => z.fst) (show x ∔ y = 0 from h),
      congrArg (fun z : WithLp 2 (X × Y) => z.snd) (show x ∔ y = 0 from h)⟩
  · rintro ⟨a,b⟩
    exact congrArg (WithLp.toLp 2) (Prod.ext a b : (x.fst ∔ y.fst,x.snd ∔ y.snd) = (0,0))

theorem same_split (x y : WithLp 2 (X × Y)) (h : IsOpposite x y) :
    ‖y.fst‖ = ‖x.fst‖ ∧ ‖y.snd‖ = ‖x.snd‖ :=
  ⟨((product_opposite x y).mp h).1.norm_eq, ((product_opposite x y).mp h).2.norm_eq⟩

theorem flat_signed (l m : List X) (hl : internal l = 0) (hm : internal m = 0)
    (hc : cross l m = 0) : 0 ≤ gram l l + gram m m - 2 * gram l m := by
  linarith [conservation l m, sq_nonneg (dist (total l) (total m))]

theorem starGram (l : List X) (hu : ∀ x ∈ l, ‖x‖ = 1) (ho : l.Pairwise IsOpposite) :
    gram l l = (l.length : ℝ) * (2-l.length) := by
  induction l with
  | nil => simp [gram]
  | cons x l ih =>
    obtain ⟨hx,ho⟩ := List.pairwise_cons.mp ho
    have he (y) (hy : y ∈ l) : ⟪x,y⟫ = -1 := by
      have a := norm_coneAdd_sq x y
      rw [show x ∔ y = 0 from hx y hy, CatZeroCone.norm_zero, hu x (by simp),
        hu y (by simp [hy])] at a
      linarith
    have hr : row x l = -(l.length : ℝ) := by
      have hr' : (l.map fun y => ⟪x,y⟫) = l.map (fun _ => (-1 : ℝ)) :=
        List.map_congr_left he
      rw [row,hr']
      simp
    change ⟪x,x⟫ + row x l + gram l (x::l) = _
    rw [gram_cons, hr, ih (fun y hy => hu y (by simp [hy])) ho, CatZeroCone.inner_self,
      hu x (by simp), List.length_cons]
    push_cast; ring

theorem even_zero (l : List X) (ho : l.Pairwise IsOpposite) (he : Even l.length) :
    total l = 0 := by
  match l with
  | [] => rfl
  | [_] => simp at he
  | x::y::l =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ho
    have hh := even_zero l (List.pairwise_cons.mp ht).2 (by
      obtain ⟨n,hn⟩ := he
      simp only [List.length_cons] at hn
      exact ⟨n-1,by omega⟩)
    change x ∔ (y ∔ total l) = 0
    rw [hh, coneAdd_zero]
    exact hx y (by simp)

theorem star_defect (l : List X) (hu : ∀ x ∈ l, ‖x‖ = 1) (ho : l.Pairwise IsOpposite) :
    (l.length : ℝ)*(l.length-2) ≤ 2*internal l ∧
    (Even l.length → 2*internal l = (l.length : ℝ)*(l.length-2)) := by
  have h := norm_sq l
  rw [starGram l hu ho] at h
  constructor
  · linarith [sq_nonneg ‖total l‖]
  · intro he
    rw [even_zero l ho he, CatZeroCone.norm_zero] at h
    linarith

#print axioms same_split
#print axioms star_defect
#print axioms flat_signed
end HilbertBook.Fold
