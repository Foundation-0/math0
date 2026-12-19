import StarPick
open Matrix Module Finset
noncomputable section
namespace HilbertBook

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Largest dimension among all strictly negative subspaces. -/
def NegIndex (Q : E → ℝ) (n : ℕ) : Prop :=
  IsGreatest {m | ∃ W : Submodule ℝ E, finrank ℝ W = m ∧
    ∀ v ∈ W, v ≠ 0 → Q v < 0} n

omit [FiniteDimensional ℝ E] in
theorem index_of_projection (Q : E → ℝ) (z : Q 0 = 0)
    (L : F →ₗ[ℝ] E) (P : E →ₗ[ℝ] F)
    (hl : ∀ x, x ≠ 0 → Q (L x) < 0) (hp : ∀ y, P y = 0 → 0 ≤ Q y) :
    NegIndex Q (finrank ℝ F) := by
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    by_contra h
    have lt := hl x h
    rw [hx,z] at lt
    exact lt_irrefl _ lt
  constructor
  · refine ⟨LinearMap.range L, LinearMap.finrank_range_of_inj inj, ?_⟩
    rintro _ ⟨x,rfl⟩ h
    exact hl x (by rintro rfl; simp at h)
  · rintro m ⟨W,rfl,hw⟩
    apply LinearMap.finrank_le_finrank_of_injective (f := P.comp W.subtype)
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h
    exact (hw x x.property (by intro e; exact h (Subtype.ext e))).not_ge (hp x hx)

theorem index_all (Q : E → ℝ) (z : Q 0 = 0) (h : ∀ v, v ≠ 0 → Q v < 0) :
    NegIndex Q (finrank ℝ E) :=
  index_of_projection Q z LinearMap.id LinearMap.id h fun v hv => by
    change v = 0 at hv
    rw [hv,z]

variable {ι J : Type*} [Fintype ι] [Fintype J]
def starQ (x : ι → ℝ) := 2 * (x ⬝ᵥ x) - (∑ i, x i)^2

def borderQ (l : ι → ℝ) (C : Matrix ι J ℝ) (H : Matrix J J ℝ)
    (v : (ι → ℝ) × (J → ℝ)) :=
  starQ (l * v.1) + 2 * ((l * v.1) ⬝ᵥ (C *ᵥ v.2)) + v.2 ⬝ᵥ (H *ᵥ v.2)

def solveMat (C : Matrix ι J ℝ) := Matrix.of fun i j => starSolve (fun a => C a j) i

theorem solveMul (hn : 2 < Fintype.card ι) (C : Matrix ι J ℝ) (w : J → ℝ) (i : ι) :
    2 * (solveMat C *ᵥ w) i - (∑ a, (solveMat C *ᵥ w) a) = (C *ᵥ w) i := by
  simp only [solveMat, mulVec, dotProduct, of_apply]
  rw [sum_comm (f := fun a j => starSolve (fun b => C b j) a * w j), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← mul_assoc, ← sub_mul, starSolve_right hn]

theorem polar (x y b : ι → ℝ) (he : ∀ i, 2*y i - (∑ j, y j) = b i) :
    starQ (x+y) = starQ x + 2 * (x ⬝ᵥ b) + b ⬝ᵥ y := by
  have dot (a : ι → ℝ) : a ⬝ᵥ b = 2*(a ⬝ᵥ y) - (∑ i, a i)*(∑ i, y i) := by
    simp only [dotProduct, ← he, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [Finset.mul_sum _ _ (2 : ℝ)]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [dot, dotProduct_comm b, dot]
  simp only [starQ, add_dotProduct, dotProduct_add, Pi.add_apply, sum_add_distrib]
  rw [dotProduct_comm y x]
  ring

theorem complete_square (hn : 2 < Fintype.card ι) (l : ι → ℝ) (C : Matrix ι J ℝ)
    (H K : Matrix J J ℝ)
    (hs : ∀ i j, schur (H i j) (fun a => C a i) (fun a => C a j) = K i j)
    (x : ι → ℝ) (w : J → ℝ) :
    borderQ l C H (x,w) = starQ (l*x + solveMat C *ᵥ w) + w ⬝ᵥ (K *ᵥ w) := by
  have he : K = H - Cᵀ * solveMat C := by
    ext i j
    rw [← hs, schur_eq]
    rfl
  have hdot : (C *ᵥ w) ⬝ᵥ (solveMat C *ᵥ w) = w ⬝ᵥ ((Cᵀ * solveMat C) *ᵥ w) := by
    rw [← mulVec_mulVec, dotProduct_mulVec w Cᵀ, vecMul_transpose]
  rw [polar _ _ _ (solveMul hn C w), hdot, he, sub_mulVec, dotProduct_sub]
  simp only [borderQ]
  ring

def liftNeg (l : ι → ℝ) (C : Matrix ι J ℝ) :
    (ℝ × (J → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (J → ℝ)) where
  toFun v := (fun i => (v.1 - (solveMat C *ᵥ v.2) i)/l i, v.2)
  map_add' x y := by
    simp [mulVec_add]
    funext i
    simp; ring
  map_smul' t x := by
    simp [mulVec_smul]
    funext i
    simp; ring

def projectNeg (l : ι → ℝ) :
    ((ι → ℝ) × (J → ℝ)) →ₗ[ℝ] (ℝ × (J → ℝ)) where
  toFun v := (∑ i, l i * v.1 i, v.2)
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' t x := by simp [mul_sum, mul_left_comm]

theorem weighted_index (hn : 2 < Fintype.card ι) (l : ι → ℝ) (hl : ∀ i, l i ≠ 0)
    (C : Matrix ι J ℝ) (H K : Matrix J J ℝ)
    (hs : ∀ i j, schur (H i j) (fun a => C a i) (fun a => C a j) = K i j)
    (neg : ∀ w, w ≠ 0 → w ⬝ᵥ (K *ᵥ w) < 0) :
    NegIndex (borderQ l C H) (1 + Fintype.card J) := by
  have he : 1 + Fintype.card J = finrank ℝ (ℝ × (J → ℝ)) := by simp [Module.finrank_prod]
  rw [he]
  apply index_of_projection _ (by simp [borderQ, starQ]) (liftNeg l C) (projectNeg l)
  · rintro ⟨a,w⟩ h
    change borderQ l C H ((fun i => (a-(solveMat C *ᵥ w) i)/l i), w) < 0
    rw [complete_square hn l C H K hs]
    have e : l * (fun i => (a-(solveMat C *ᵥ w) i)/l i) + solveMat C *ᵥ w = fun _ => a := by
      funext i
      simp [mul_div_cancel₀ _ (hl i)]
    rw [e]
    have q : starQ (fun _ : ι => a) = -(((Fintype.card ι : ℝ)-2)*Fintype.card ι*a^2) := by
      simp [starQ, dotProduct]; ring
    rw [q]
    have hk : 0 < (Fintype.card ι : ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
    by_cases hw : w = 0
    · subst w
      have ha : a ≠ 0 := by intro eq; exact h (by simp [eq])
      simp only [mulVec_zero, dotProduct_zero, add_zero]
      exact neg_neg_of_pos (by positivity)
    · exact add_neg_of_nonpos_of_neg (neg_nonpos.mpr (by positivity)) (neg w hw)
  · rintro ⟨x,w⟩ h
    change (∑ i, l i * x i, w) = (0,0) at h
    obtain ⟨h1,rfl⟩ := Prod.mk.inj h
    simp [borderQ,starQ,h1,dotProduct]
    exact sum_nonneg fun i _ => mul_self_nonneg _

#print axioms weighted_index
end HilbertBook
