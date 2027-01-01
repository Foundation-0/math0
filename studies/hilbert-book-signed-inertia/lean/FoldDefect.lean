import CatZeroCone

noncomputable section
open CatZeroCone
open scoped RealInnerProductSpace
namespace HilbertBook.Fold
variable {X : Type*} [CatZeroCone X]

def total (l : List X) := l.foldr (· ∔ ·) 0
def row (z : X) (l : List X) := (l.map (fun x => ⟪z,x⟫)).sum
def gram (l m : List X) := (l.map (fun x => row x m)).sum

def excess (z : X) : List X → ℝ
  | [] => 0
  | x :: l => (⟪z,x ∔ total l⟫ - (⟪z,x⟫ + ⟪z,total l⟫)) + excess z l

def internal : List X → ℝ
  | [] => 0
  | x :: l => internal l + excess x l

def cross (l m : List X) := excess (total m) l + (l.map (fun x => excess x m)).sum

theorem ex_nonneg (z : X) (l : List X) : 0 ≤ excess z l := by
  induction l with
  | nil => simp [excess]
  | cons x l ih => exact add_nonneg (sub_nonneg.mpr (inner_add_inner_le z x (total l))) ih

theorem int_nonneg (l : List X) : 0 ≤ internal l := by
  induction l with
  | nil => simp [internal]
  | cons x l ih => exact add_nonneg ih (ex_nonneg x l)

theorem cross_nonneg (l m : List X) : 0 ≤ cross l m := by
  apply add_nonneg (ex_nonneg _ _)
  induction l with
  | nil => simp
  | cons x l ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg (ex_nonneg x m) ih

theorem pairing (z : X) (l : List X) : ⟪z,total l⟫ = row z l + excess z l := by
  induction l with
  | nil => simp [total, row, excess]
  | cons x l ih =>
    change ⟪z,x ∔ total l⟫ = ⟪z,x⟫ + row z l + _
    rw [excess]; linarith

theorem gram_cons (x : X) (l m : List X) : gram l (x :: m) = row x l + gram l m := by
  induction l with
  | nil => simp [row, gram]
  | cons y l ih =>
    change ⟪y,x⟫ + row y m + gram l (x :: m) = ⟪x,y⟫ + row x l + (row y m + gram l m)
    rw [ih,CatZeroCone.inner_comm y x]; ring

theorem norm_sq (l : List X) : ‖total l‖^2 = gram l l + 2*internal l := by
  induction l with
  | nil => simp [total, gram, internal]
  | cons x l ih =>
    change ‖x ∔ total l‖^2 = ⟪x,x⟫ + row x l + gram l (x :: l) + 2*internal (x :: l)
    rw [norm_coneAdd_sq, ih, pairing, gram_cons, CatZeroCone.inner_self, internal]; ring

theorem paired (l m : List X) : ⟪total l, total m⟫ = gram l m + cross l m := by
  have he : row (total m) l = gram l m + (l.map (fun x => excess x m)).sum := by
    induction l with
    | nil => simp [row,gram]
    | cons x l ih =>
      change ⟪total m,x⟫ + row (total m) l = row x m + gram l m +
        (excess x m + (l.map (fun z => excess z m)).sum)
      rw [CatZeroCone.inner_comm (total m), pairing, ih]; ring
  rw [CatZeroCone.inner_comm, pairing, he, cross]; ring

theorem conservation (l m : List X) :
    dist (total l) (total m)^2 + 2*cross l m =
      gram l l + gram m m - 2*gram l m + 2*internal l + 2*internal m := by
  rw [dist_sq_eq, norm_sq, norm_sq, paired]; ring

#print axioms conservation
#print axioms cross_nonneg
#print axioms int_nonneg
end HilbertBook.Fold
