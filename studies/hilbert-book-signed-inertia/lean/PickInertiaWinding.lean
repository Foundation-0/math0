import StarInertia
import PickDet
import PickPhase
import Fourteen

open Matrix Filter Real
open scoped Topology
noncomputable section
namespace HilbertBook

def pick (ds : List ℝ) (u : Fin ds.length → ℝ) :=
  Matrix.of fun i j => (1 - invProd ds (u i) * invProd ds (u j))/(u i + u j)

theorem pick_neg (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u)
    (w : Fin ds.length → ℝ) (hw : w ≠ 0) : w ⬝ᵥ (pick ds u *ᵥ w) < 0 := by
  have eq : pick ds u = -(features ds u * (features ds u)ᵀ) := by
    ext i j
    exact (feature_formula ds hd).2 _ _ (hu i) (hu j)
  have h : w ᵥ* features ds u ≠ 0 :=
    fun h => hw (eq_zero_of_vecMul_eq_zero (det_ne ds hd u hu hi) h)
  rw [eq, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
    mulVec_transpose, neg_lt_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

variable {ι : Type*} [Fintype ι]

/-- Exact indices in the sense of maximal negative subspace dimension.
The phase limit is evaluated at one common height for all factors. -/
def FourWay (ds : List ℝ) (u : Fin ds.length → ℝ) (l : ι → ℝ)
    (C : Matrix ι (Fin ds.length) ℝ) (H : Matrix (Fin ds.length) (Fin ds.length) ℝ) :=
  (features ds u).rank = ds.length ∧
  NegIndex (fun w => w ⬝ᵥ (pick ds u *ᵥ w)) (features ds u).rank ∧
  NegIndex (borderQ l C H) (1 + (features ds u).rank) ∧
  Tendsto (fun T => -(phaseSum ds T - phaseSum ds (-T))/(2*π)) atTop
    (𝓝 ((features ds u).rank : ℝ))

theorem master (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u)
    (hn : 2 < Fintype.card ι) (l : ι → ℝ) (hl : ∀ i, l i ≠ 0)
    (C : Matrix ι (Fin ds.length) ℝ) (H : Matrix (Fin ds.length) (Fin ds.length) ℝ)
    (hs : ∀ i j, schur (H i j) (fun a => C a i) (fun a => C a j) = pick ds u i j) :
    FourWay ds u l C H := by
  have inv : IsUnit (features ds u) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_ne ds hd u hu hi))
  have hneg := pick_neg ds hd u hu hi
  unfold FourWay
  rw [rank_of_isUnit _ inv, Fintype.card_fin]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simpa using index_all (fun w => w ⬝ᵥ (pick ds u *ᵥ w)) (by simp) hneg
  · simpa using weighted_index hn l hl C H (pick ds u) hs hneg
  · have h := (uniform_turn ds hd).neg.div_const (2*π)
    rwa [show -(-2*π*(ds.length : ℝ))/(2*π) = ds.length by field_simp] at h

def testGram {J A : Type*} [Fintype A] (y : J → A → ℝ) :=
  Matrix.of fun i j => ∑ a, y i a * y j a

theorem master_general (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u)
    (l : Arms (Fin ds.length) → ℝ) (hl : ∀ i, l i ≠ 0) :
    let y := fun i => liftTest (feature ds (u i))
    FourWay ds u l (Matrix.of fun a i => corr (y i) a) (testGram y) := by
  refine master ds hd u hu hi (by rw [arm_count]; omega) l hl _ _ ?_
  intro i j
  exact (star_negative (feature ds (u i)) (feature ds (u j))).trans
    ((feature_formula ds hd).2 _ _ (hu i) (hu j)).symm

theorem master_fourteen (d e : ℝ) (hd : 0 < d) (he : 0 < e) (u : Fin 2 → ℝ)
    (hu : ∀ i, regular [d,e] (u i)) (hi : Function.Injective u)
    (l : Fin 14 → ℝ) (hl : ∀ i, l i ≠ 0) :
    let y := fun i (j : Fin 2) => 5 * feature [d,e] (u i) j
    FourWay [d,e] u l (Matrix.of fun a i => pyCorr (y i) a) (testGram y) := by
  have hp : ∀ b ∈ [d,e], 0 < b := by simp [hd,he]
  refine master [d,e] hp u hu hi (by simp) l hl _ _ ?_
  intro i j
  simp only [testGram, Matrix.of_apply, pick]
  rw [fourteen, (feature_formula [d,e] hp).2 _ _ (hu i) (hu j)]
  simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  ring

omit [Fintype ι] in
theorem prime_weights (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    ∀ i, Real.log (p i) ≠ 0 :=
  fun i => (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'

#print axioms master
#print axioms master_general
#print axioms master_fourteen
#print axioms prime_weights
end HilbertBook
