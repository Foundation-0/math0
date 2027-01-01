import BookPath

noncomputable section
open Classical
open scoped RealInnerProductSpace
namespace HilbertBook

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
structure Book (Q : Seam H) (κ : Type*) [Inhabited κ] where
  tag : κ
  val : H
  base : val ∈ Q.carrier → tag = default

namespace Book
variable {Q : Seam H} {κ : Type*} [Inhabited κ]

def inc (Q : Seam H) (i : κ) (x : H) : Book Q κ :=
  ⟨if x ∈ Q.carrier then default else i,x,by simp_all⟩

theorem repr (x : Book Q κ) : inc Q x.tag x.val = x := by
  obtain ⟨i,x,h⟩ := x
  by_cases hx : x ∈ Q.carrier <;> simp_all [inc]

theorem shared {x : H} (hx : x ∈ Q.carrier) (i j : κ) : inc Q i x = inc Q j x := by
  simp [inc,hx]

variable [ProperSpace H]

def path (x y : Book Q κ) :=
  if x.tag = y.tag then dist x.val y.val else Q.gap x.val y.val

theorem around (x y z : H) : Q.gap x z ≤ dist x y + Q.gap y z := by
  have h := Q.via x z (Q.mem y z)
  unfold Seam.gap at *
  linarith [dist_triangle x y (Q.atQ y z)]

instance metric : MetricSpace (Book Q κ) where
  dist := path
  dist_self x := by simp [path]
  dist_comm x y := by simp only [path,eq_comm,dist_comm,Q.symm]
  dist_triangle x y z := by
    have h := around (Q := Q) x.val y.val z.val
    have g := around (Q := Q) z.val y.val x.val
    rw [Q.symm z.val x.val, Q.symm y.val x.val,dist_comm z.val y.val] at g
    have hu := Q.lower x.val y.val
    have hv := Q.lower y.val z.val
    have ht := dist_triangle x.val y.val z.val
    simp only [path]
    grind
  eq_of_dist_eq_zero := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
    change (if i = j then dist x y else Q.gap x y) = 0 at h
    split at h
    · have := dist_eq_zero.mp h
      congr
    · have he : x = y := dist_eq_zero.mp (le_antisymm ((Q.lower x y).trans_eq h) dist_nonneg)
      subst y
      have hf : dist x (Q.atQ x x) = 0 := by unfold Seam.gap at h; linarith
      have hm : x ∈ Q.carrier := (dist_eq_zero.mp hf).symm ▸ Q.mem x x
      exact False.elim (by grind)

theorem inc_dist (Q : Seam H) (i : κ) (x y : H) : dist (inc Q i x) (inc Q i y) = dist x y := by
  change path _ _ = _
  by_cases hx : x ∈ Q.carrier
  · simp [path,inc,hx,Q.onQ hx]
  by_cases hy : y ∈ Q.carrier
  · simp [path,inc,hy,Q.symm x y,Q.onQ hy,dist_comm]
  simp [path,inc,hx,hy]

instance complete [Fintype κ] : CompleteSpace (Book Q κ) := by
  let S := fun i : κ => Set.range (inc Q i)
  have ci (i : κ) : IsComplete (S i) :=
    (isometry_iff_dist_eq.mpr (inc_dist Q i)).isUniformInducing.isComplete_range
  have hu (t : Finset κ) : IsComplete (⋃ i ∈ t, S i) := by
    induction t using Finset.induction_on with
    | empty => simp; exact isCompact_empty.isComplete
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (ci i).union ih
  have cov : (Set.univ : Set (Book Q κ)) = ⋃ i ∈ (Finset.univ : Finset κ), S i := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion₂.mpr ⟨x.tag,Finset.mem_univ _,x.val,repr x⟩
  rw [completeSpace_iff_isComplete_univ,cov]
  exact hu _

def pair (x y : Book Q κ) :=
  if x.tag = y.tag then ⟪x.val,y.val⟫ else Q.low x.val y.val

theorem comm (x y : Book Q κ) : pair x y = pair y x := by
  simp only [pair,eq_comm,real_inner_comm,Q.low_symm]

theorem self (x : Book Q κ) : pair x x = ‖x.val‖^2 := by simp [pair]

theorem pair_inc (i : κ) (x : H) (y : Book Q κ) :
    pair (inc Q i x) y = if i = y.tag then ⟪x,y.val⟫ else Q.low x y.val := by
  by_cases h : x ∈ Q.carrier
  · simp [pair,inc,h,Q.low_on h]
  simp [pair,inc,h]

theorem both (Q : Seam H) (i j : κ) (x y : H) :
    pair (inc Q i x) (inc Q j y) = if i = j then ⟪x,y⟫ else Q.low x y := by
  rw [pair_inc]
  by_cases h : y ∈ Q.carrier
  · simp [inc,h,Q.low_symm x y,Q.low_on h,real_inner_comm]
  simp [inc,h]

end Book
end HilbertBook
