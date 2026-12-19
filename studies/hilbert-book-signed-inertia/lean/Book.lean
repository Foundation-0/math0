import BookMetric
import BookSupport

/-! Gluing Hilbert sheets along a common closed convex cone.
Addition is specified by its support inequalities and exact squared norm. -/
open Classical
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace HilbertBook.Book
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {Q : Seam H} {κ : Type*} [Inhabited κ]

def SumExists (x y : Book Q κ) := ∃ w : Book Q κ,
  (∀ z, pair x z + pair y z ≤ pair w z) ∧
  pair w w = pair x x + pair y y + 2 * pair x y

theorem SumExists.swap {x y : Book Q κ} (h : SumExists x y) : SumExists y x := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w, fun z => by rw [add_comm]; exact hw z, by rw [he,add_comm (pair x x), comm x y]⟩

theorem same (Q : Seam H) (i : κ) (x y : H) : SumExists (inc Q i x) (inc Q i y) := by
  refine ⟨inc Q i (x+y),fun z => ?_,?_⟩
  · rw [pair_inc,pair_inc,pair_inc]
    split
    · rw [inner_add_left]
    · exact Q.low_add x y _
  · rw [self,self,self,both,ite_eq_left rfl]
    change ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*⟪x,y⟫
    rw [norm_add_sq_real]; ring

theorem across {i j : κ} {x y p : H} (ne : i ≠ j) (hp : p ∈ Q.carrier)
    (hm : dist x p + dist y p = Q.gap x y) (hx : 0 < dist x p) (hy : 0 < dist y p)
    (hle : dist y p ≤ dist x p) : SumExists (inc Q i x) (inc Q j y) := by
  obtain ⟨ht,he⟩ := Q.unfold_at hp hm hx
  refine ⟨inc Q i (x+Seam.turn x y p), fun z => ?_, ?_⟩
  · rw [pair_inc,pair_inc,pair_inc]
    by_cases h : i = z.tag
    · have h' : j ≠ z.tag := fun hh => ne (h.trans hh.symm)
      rw [ite_eq_left h, ite_eq_right h',ite_eq_left h,inner_add_left,Q.low_symm]
      apply add_le_add le_rfl
      rw [real_inner_comm]
      exact Q.support _ ht
    · rw [ite_eq_right h,ite_eq_right h]
      apply le_trans _ (Q.low_turn hp hm hx hy hle z.val)
      exact add_le_add le_rfl (by split; exact le_rfl; exact Q.low_le _ _)
  · rw [self,self,self,both,ite_eq_right ne,he]
    change ‖x+Seam.turn x y p‖^2 = ‖x‖^2 + ‖y‖^2 + 2*⟪x,Seam.turn x y p⟫
    rw [norm_add_sq_real,ht.1]; ring

theorem exists_sum (x y : Book Q κ) : SumExists x y := by
  rw [← repr x, ← repr y]
  by_cases e : x.tag = y.tag
  · rw [e]; apply same
  by_cases hx : x.val ∈ Q.carrier
  · rw [shared hx x.tag y.tag]; apply same
  by_cases hy : y.val ∈ Q.carrier
  · rw [shared hy y.tag x.tag]; apply same
  let p := Q.atQ x.val y.val
  have hp : p ∈ Q.carrier := Q.mem _ _
  have h1 : 0 < dist x.val p := dist_pos.mpr (fun he => hx (he.symm ▸ hp))
  have h2 : 0 < dist y.val p := dist_pos.mpr (fun he => hy (he.symm ▸ hp))
  rcases le_total (dist y.val p) (dist x.val p) with h|h
  · exact across e hp rfl h1 h2 h
  · exact (across (Ne.symm e) hp (by rw [add_comm,Q.symm y.val]; rfl) h2 h1 h).swap

instance cone [Fintype κ] : CatZeroCone (Book Q κ) where
  zero := inc Q default 0
  smul a x := inc Q x.tag ((a : ℝ) • x.val)
  inner := pair
  coneAdd x y := (exists_sum x y).choose
  inner_eq x y := by
    have hd (z : Book Q κ) : path z (inc Q default 0) = ‖z.val‖ := by
      simp [path, inc, Q.symm z.val 0, Q.onQ Q.zero]
    change pair x y = (path x (inc Q default 0)^2 + path y (inc Q default 0)^2 - path x y^2)/2
    rw [hd, hd, pair, path]
    split
    · rw [dist_eq_norm,norm_sub_sq_real]; ring
    · rfl
  inner_smul_left a x y := by
    change pair (inc Q x.tag ((a:ℝ) • x.val)) y = (a : ℝ)*pair x y
    rw [pair_inc,pair,real_inner_smul_left,Q.low_scale _ _ a.coe_nonneg]
    split <;> rfl
  inner_add_inner_le z x y := by
    rw [comm z x,comm z y,comm z]
    exact (exists_sum x y).choose_spec.1 z
  inner_coneAdd_self_le x y := (exists_sum x y).choose_spec.2.le

#print axioms cone
end HilbertBook.Book
