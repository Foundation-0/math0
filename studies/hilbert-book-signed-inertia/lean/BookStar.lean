import Book

open scoped RealInnerProductSpace CatZeroCone
noncomputable section
namespace HilbertBook.BookStar
open Book
variable {α κ : Type*} [Fintype α] [Fintype κ] [Inhabited κ]
abbrev Ambient (α : Type*) := EuclideanSpace ℝ (α ⊕ Unit)

def orthant (α : Type*) [Fintype α] : Seam (Ambient α) where
  carrier := {x | x (.inr ()) = 0 ∧ ∀ i, 0 ≤ x (.inl i)}
  closed := by
    change IsClosed ({x : Ambient α | x (.inr ()) = 0} ∩
      {x : Ambient α | ∀ i, 0 ≤ x (.inl i)})
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  zero := by simp
  add := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨by simp [hx,hy],fun i => add_nonneg (h i) (k i)⟩
  scale := by
    rintro x t ht ⟨hx,h⟩
    exact ⟨by simp [hx],fun i => mul_nonneg ht (h i)⟩

abbrev Space (α κ : Type*) [Fintype α] [Inhabited κ] := Book (orthant α) κ

def vec (x : α → ℝ) (t : ℝ) : Ambient α := WithLp.toLp 2 (Sum.elim x (fun _ => t))
def pad (x : α → ℝ) := vec x (Real.sqrt (1 - ∑ i, x i ^ 2))

theorem vdot (x y : α → ℝ) (t s : ℝ) :
    ⟪vec x t, vec y s⟫ = (∑ i, x i*y i) + t*s := by
  simp [vec, PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]

theorem pad_unit (x : α → ℝ) (hx : (∑ i, x i^2) ≤ 1) : ‖pad x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    pad,vdot,← sq,Real.sq_sqrt (sub_nonneg.mpr hx)]
  simp [sq]

theorem polar (x : α → ℝ) (hx : ∀ i, x i ≤ 0) (q : Ambient α)
    (hq : q ∈ (orthant α).carrier) : ⟪pad x,q⟫ ≤ 0 := by
  change q (.inr ()) = 0 ∧ ∀ i, 0 ≤ q (.inl i) at hq
  simp [pad,vec,PiLp.inner_apply,Fintype.sum_sum_type,hq.1]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hq.2 i) (hx i)

theorem far (x : α → ℝ) (hx : ∀ i, x i ≤ 0) (h : (∑ i, x i^2) ≤ 1)
    (q : Ambient α) (hq : q ∈ (orthant α).carrier) : 1 ≤ dist (pad x) q := by
  rw [← sq_le_sq₀ zero_le_one dist_nonneg,dist_eq_norm,norm_sub_sq_real,pad_unit x h]
  linarith [polar x hx q hq, sq_nonneg ‖q‖]

def arm (a : κ → α → ℝ) (i : κ) : Space α κ := inc (orthant α) i (pad (a i))
def test (κ : Type*) [Inhabited κ] (x : α → ℝ) : Space α κ :=
  inc (orthant α) default (vec x 0)

theorem unit (a : κ → α → ℝ) (box : ∀ i, (∑ j, a i j^2) ≤ 1) (i : κ) :
    ‖arm a i‖ = 1 := by
  rw [← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) zero_le_one, ← CatZeroCone.inner_self]
  change pair (arm a i) (arm a i) = _
  rw [Book.self]
  exact congrArg (fun z : ℝ => z^2) (pad_unit (a i) (box i))

theorem opposite (a : κ → α → ℝ) (ha : ∀ i j, a i j ≤ 0)
    (box : ∀ i, (∑ j, a i j^2) ≤ 1) (i j : κ) (ne : i ≠ j) :
    arm a i ∔ arm a j = 0 := by
  let Q := orthant α
  let p := Q.atQ (pad (a i)) (pad (a j))
  have hp : p ∈ Q.carrier := Q.mem _ _
  have g : 2 ≤ Q.gap (pad (a i)) (pad (a j)) :=
    (by norm_num : (2:ℝ) ≤ 1+1).trans (add_le_add (far _ (ha i) (box i) p hp)
      (far _ (ha j) (box j) p hp))
  have he : ⟪arm a i,arm a j⟫ ≤ -1 := by
    change pair (inc Q i (pad (a i))) (inc Q j (pad (a j))) ≤ -1
    rw [both, ite_eq_right ne, Seam.low,pad_unit _ (box i),pad_unit _ (box j)]
    nlinarith
  have h := CatZeroCone.norm_coneAdd_sq (arm a i) (arm a j)
  rw [unit a box,unit a box] at h
  rw [← CatZeroCone.norm_eq_zero]
  nlinarith

omit [Fintype κ] in
theorem iso (κ : Type*) [Inhabited κ] (x y : α → ℝ) :
    dist (test κ x) (test κ y)^2 = ∑ i, (x i - y i)^2 := by
  rw [test,test,inc_dist,dist_eq_norm,← real_inner_self_eq_norm_sq]
  rw [show vec x 0 - vec y 0 = vec (fun i => x i-y i) 0 by
        ext i; cases i <;> simp [vec], vdot]
  simp [sq]

theorem linear (a : κ → α → ℝ) (i : κ) (x : α → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ⟪arm a i,test κ x⟫ = ∑ j, a i j*x j := by
  have h : vec x 0 ∈ (orthant α).carrier := ⟨rfl,hx⟩
  rw [test,shared h default i]
  change pair (inc _ i _) (inc _ i _) = _
  rw [both,ite_eq_left rfl,pad,vdot,mul_zero,add_zero]

theorem test_pair (κ : Type*) [Fintype κ] [Inhabited κ] (x y : α → ℝ) :
    ⟪test κ x,test κ y⟫ = ∑ i, x i*y i := by
  change pair (inc (orthant α) (default : κ) (vec x 0)) (inc _ default (vec y 0)) = _
  rw [both,ite_eq_left rfl,vdot,mul_zero,add_zero]

#print axioms HilbertBook.Book.cone
#print axioms opposite
#print axioms linear
end HilbertBook.BookStar
