import BookStar
import PickInertiaWinding
import SignedBarrier

open scoped RealInnerProductSpace CatZeroCone
noncomputable section
namespace HilbertBook.BookStar
variable {α κ : Type*} [Fintype α] [Fintype κ] [Inhabited κ]

/-- Both matrices are computed from the points of the complete glued cone. -/
def Realized (a : κ → α → ℝ) (ds : List ℝ) (u : Fin ds.length → ℝ)
    (l : κ → ℝ) (y : Fin ds.length → α → ℝ) :=
  (∀ i, ‖arm a i‖ = 1) ∧ (∀ i j, i ≠ j → arm a i ∔ arm a j = 0) ∧
  (∀ i m, 0 ≤ y i m) ∧
  FourWay ds u l (Matrix.of fun i j => ⟪arm a i,test κ (y j)⟫)
    (Matrix.of fun i j => ⟪test κ (y i),test κ (y j)⟫)

theorem realize (a : κ → α → ℝ) (ha : ∀ i j, a i j ≤ 0)
    (hb : ∀ i, (∑ j, a i j^2) ≤ 1)
    (ds : List ℝ) (u : Fin ds.length → ℝ) (l : κ → ℝ) (y : Fin ds.length → α → ℝ)
    (hy : ∀ i m, 0 ≤ y i m) (c : (α → ℝ) → κ → ℝ)
    (hc : ∀ x i, (∑ j, a i j * x j) = c x i)
    (hm : FourWay ds u l (Matrix.of fun i j => c (y j) i) (testGram y)) :
    Realized a ds u l y := by
  refine ⟨unit a hb,opposite a ha hb,hy,?_⟩
  simpa only [linear a _ _ (hy _), hc, test_pair, testGram] using hm

def pyRows (i : Fin 14) : Fin 2 → ℝ :=
  ![pyCorr ![1,0] i,pyCorr ![0,1] i]

theorem pyNonpos (i : Fin 14) (j : Fin 2) : pyRows i j ≤ 0 := by
  fin_cases j <;> fin_cases i <;> norm_num [pyRows,pyCorr]

theorem pyBox (i : Fin 14) : (∑ j, pyRows i j^2) ≤ 1 := by
  fin_cases i <;> norm_num [pyRows,pyCorr, Fin.sum_univ_two]

theorem pyLinear (x : Fin 2 → ℝ) (i : Fin 14) :
    (∑ j, pyRows i j * x j) = pyCorr x i := by
  fin_cases i <;> norm_num [pyRows,pyCorr,Fin.sum_univ_two] <;> ring

theorem fourteenCone (d e : ℝ) (hd : 0 < d) (he : 0 < e) (u : Fin 2 → ℝ)
    (hu : ∀ i, regular [d,e] (u i)) (hi : Function.Injective u)
    (l : Fin 14 → ℝ) (hl : ∀ i, l i ≠ 0) :
    Realized pyRows [d,e] u l (fun i j => 5 * feature [d,e] (u i) j) := by
  refine realize pyRows pyNonpos pyBox _ _ _ _ ?_ pyCorr pyLinear
    (master_fourteen d e hd he u hu hi l hl)
  intro i j
  exact mul_nonneg (by norm_num) ((feature_formula [d,e] (by simp [hd,he])).1 _ (hu i) j)

def axisRows [DecidableEq α] : Arms α → α → ℝ
  | .inl (i,_) => fun j => if i = j then -1 else 0
  | .inr _ => fun _ => 0

theorem generalCone (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u)
    (l : Arms (Fin ds.length) → ℝ) (hl : ∀ i, l i ≠ 0) :
    Realized axisRows ds u l (fun i => liftTest (feature ds (u i))) := by
  refine realize axisRows ?_ ?_ _ _ _ _ ?_ corr ?_ (master_general ds hd u hu hi l hl)
  · rintro (⟨i,m⟩ | i) j <;> simp [axisRows]
    split <;> norm_num
  · rintro (⟨i,m⟩ | i) <;> simp [axisRows,ite_pow]
  · exact fun i => liftTest_nonneg ((feature_formula ds hd).1 _ (hu i))
  · rintro x (⟨i,m⟩ | i) <;> simp [axisRows,corr,ite_mul]

#print axioms fourteenCone
#print axioms generalCone
end HilbertBook.BookStar
