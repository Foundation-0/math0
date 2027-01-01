import BookMinimum
import FoldStar
import StarBorder

/-!
# Geometric minima and the prime-log specializations

The book test map extends to a whole Euclidean sheet. On that sheet signed
energy is nonnegative. The raw mixed Gram sum is nonnegative on the orthant.
The folds below use normalized arms. Logarithmic weights enter the bordered
quadratic form through the diagonal change of variables in `borderQ`.
-/
open scoped RealInnerProductSpace CatZeroCone
noncomputable section
namespace HilbertBook
open BookStar Barrier

/-- A star of n unit arms, an isometric orthant of dimension r, linear arm
pairings there, and a strictly negative Schur form on the real span. -/
def feasibleDim (r n : ℕ) : Prop := 2 < n ∧
  ∃ (X : Type) (_ : CatZeroCone X) (u : Fin n → X) (Y : (Fin r → ℝ) → X)
    (c : Fin r → Fin n → ℝ),
    (∀ i, ‖u i‖ = 1) ∧
    (∀ i j, i ≠ j → u i ∔ u j = 0) ∧
    (∀ x y, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
      dist (Y x) (Y y)^2 = ∑ j, (x j - y j)^2) ∧
    (∀ i x, (∀ j, 0 ≤ x j) → ⟪u i,Y x⟫ = ∑ j, x j*c j i) ∧
    ∀ x : Fin r → ℝ, x ≠ 0 →
      Barrier.residual (∑ j, x j^2) (fun i => ∑ j, x j*c j i) < 0

def armOrder (r : ℕ) : Fin (8*r+3) ≃ Arms (Fin r) :=
  (Fintype.equivFinOfCardEq (by rw [arm_count, Fintype.card_fin])).symm

theorem axis_linear (r : ℕ) (x : Fin r → ℝ) (i : Arms (Fin r)) :
    (∑ j, x j * axisRows i j) = corr x i := by
  rcases i with ⟨i,m⟩ | i <;> simp [axisRows,corr,mul_ite]

theorem general_feasible (r : ℕ) (_hr : 0 < r) : feasibleDim r (8*r+3) := by
  let e := armOrder r
  let a : Arms (Fin r) → Fin r → ℝ := axisRows
  have ha : ∀ i j, a i j ≤ 0 := by
    rintro (⟨i,m⟩ | i) j <;> simp [a,axisRows]
    split <;> norm_num
  have hb : ∀ i, (∑ j, a i j ^ 2) ≤ 1 := by
    rintro (⟨i,m⟩ | i) <;> simp [a,axisRows,ite_pow]
  refine ⟨by omega, Space (Fin r) (Arms (Fin r)), inferInstance,
    fun i => arm a (e i), test (Arms (Fin r)), fun j i => a (e i) j,
    fun i => unit a hb _, fun i j h => opposite a ha hb _ _ (e.injective.ne h),
    fun x y _ _ => iso _ x y, ?_, ?_⟩
  · intro i x hx
    rw [linear _ _ _ hx]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro x hx
    have hc (i) : (∑ j, x j * a (e i) j) = corr x (e i) := axis_linear r x _
    simp only [Barrier.residual, hc]
    rw [e.sum_comp (fun i => corr x i ^ 2), e.sum_comp (corr x), Fintype.card_congr e]
    simpa only [schur, sq] using orthant_negative x hx

/-- Apply the signed comparison to the actual rows of the geometric witness. -/
theorem feasible_lower_bounds (r n : ℕ) (hr : 0 < r) (hf : feasibleDim r n) :
    2 + 8 * Real.sqrt r < (n : ℝ) ∧
      (12 ≤ r → 2 * (r : ℝ) + 2 * (r : ℝ) / ((r : ℝ) - 2 * Real.sqrt r - 1) < n) := by
  obtain ⟨hn,X,inst,u,Y,c,hu,ho,hs,hl,hq⟩ := hf
  have hdiag (j) : Barrier.residual 1 (c j) < 0 := by
    let e : Fin r → ℝ := fun k => if k = j then 1 else 0
    have he : e ≠ 0 := fun h => by simpa [e] using congrFun h j
    simpa [e,ite_mul,ite_pow] using hq e he
  have hall : Barrier.residual r (fun i => ∑ j, c j i) < 0 := by
    simpa using hq (fun _ => 1) (fun h => by simpa using congrFun h ⟨0,hr⟩)
  have box (i) : (∑ j, c j i ^ 2) ≤ 1 := flat_row (u i) (hu i) _ Y hs (hl i)
  have opp (j i k) (h : i ≠ k) : c j i + c j k ≤ 0 := by
    let e : Fin r → ℝ := fun m => if m = j then 1 else 0
    have he (m) : 0 ≤ e m := by unfold e; split <;> norm_num
    have ht := CatZeroCone.inner_add_inner_le (Y e) (u i) (u k)
    rw [ho i k h, CatZeroCone.inner_zero_right, CatZeroCone.inner_comm (Y e),
      CatZeroCone.inner_comm (Y e), hl i e he, hl k e he] at ht
    simpa [e] using ht
  let k := (n : ℝ) - 2
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast hn)
  have he : (Fintype.card (Fin n) : ℝ) = k + 2 := by simp [k]
  have h1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact_mod_cast hr
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have ht := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    ⟨⟨0,hr⟩, Finset.mem_univ _⟩ (fun j _ => score_of_neg hk he (hdiag j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_comm,← h2] at ht
  have hj := score_of_neg hk he hall
  rw [← h2] at hj
  obtain ⟨lo,hi⟩ := combined_barrier hk h1 he (by rw [Fintype.card_fin,h2]) c box opp ht hj
  unfold k at *
  rw [h2] at hi
  refine ⟨by linarith, fun h12 => ?_⟩
  have h12' : (12:ℝ) ≤ r := by exact_mod_cast h12
  have hp : 0 < (r:ℝ) - 2 * Real.sqrt r - 1 := by nlinarith
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
  linarith [hi h12']

theorem sharp_eleven : IsLeast {n | feasibleDim 1 n} 11 := by
  refine ⟨general_feasible 1 (by decide), ?_⟩
  intro n hn
  have h := (feasible_lower_bounds 1 n (by decide) hn).1
  norm_num at h
  omega

theorem sharp_fourteen : IsLeast {n | feasibleDim 2 n} 14 :=
  BookStar.sharp_fourteen

#print axioms axis_linear
#print axioms general_feasible
#print axioms feasible_lower_bounds
#print axioms sharp_eleven
#print axioms sharp_fourteen
end HilbertBook

namespace HilbertBook
open BookStar Fold

section Sheet
variable {α : Type*} [Fintype α] (κ : Type*) [Fintype κ] [Inhabited κ]

theorem test_add (x y : α → ℝ) :
    test κ (x+y) = test κ x ∔ test κ y := by
  apply CatZeroCone.eq_coneAdd_of_inner_eq_add <;>
    simp only [test_pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem test_total (l : List (α → ℝ)) :
    total (l.map (test κ)) = test κ l.sum := by
  induction l with
  | nil =>
    change (0 : Space α κ) = test κ (0 : α → ℝ)
    symm
    rw [← CatZeroCone.norm_eq_zero, ← sq_eq_zero_iff, ← CatZeroCone.inner_self, test_pair]
    simp
  | cons x l ih =>
    change test κ x ∔ total (l.map (test κ)) = _
    rw [ih, List.sum_cons, test_add]

theorem test_gram (l m : List (α → ℝ)) :
    gram (l.map (test κ)) (m.map (test κ)) = ∑ j, l.sum j * m.sum j := by
  have h (x : α → ℝ) : row (test κ x) (m.map (test κ)) = ∑ j, x j * m.sum j := by
    induction m with
    | nil => simp [row]
    | cons y m hm =>
      change ⟪test κ x,test κ y⟫ + row (test κ x) (m.map (test κ)) = _
      simp only [test_pair,hm,List.sum_cons,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  induction l with
  | nil => simp [gram]
  | cons x l ih =>
    change row (test κ x) (m.map (test κ)) + gram (l.map (test κ)) (m.map (test κ)) = _
    simp only [h,ih,List.sum_cons,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- The defect terms vanish even for signed coordinates. The mixed Gram
sum has a separate nonnegativity conclusion for two lists in the orthant. -/
def TestLaw (α κ : Type*) [Fintype α] [Fintype κ] [Inhabited κ] :=
  ∀ l m : List (α → ℝ),
    let P := l.map (test κ)
    let N := m.map (test κ)
    internal P = 0 ∧ internal N = 0 ∧ cross P N = 0 ∧
    0 ≤ gram P P + gram N N - 2 * gram P N ∧
    ((∀ x ∈ l, ∀ j, 0 ≤ x j) → (∀ x ∈ m, ∀ j, 0 ≤ x j) → 0 ≤ gram P N)

theorem test_law : TestLaw α κ := by
  intro l m
  dsimp only
  have hi (u : List (α → ℝ)) : internal (u.map (test κ)) = 0 := by
    have h := Fold.norm_sq (u.map (test κ))
    rw [test_total, ← CatZeroCone.inner_self, test_pair, test_gram] at h
    linarith
  have hc : cross (l.map (test κ)) (m.map (test κ)) = 0 := by
    have h := paired (l.map (test κ)) (m.map (test κ))
    rw [test_total, test_total, test_pair, test_gram] at h
    linarith
  refine ⟨hi l, hi m, hc, flat_signed _ _ (hi l) (hi m) hc, ?_⟩
  intro hl hm
  have hp : (0 : α → ℝ) ≤ l.sum := List.sum_nonneg hl
  have hn : (0 : α → ℝ) ≤ m.sum := List.sum_nonneg hm
  rw [test_gram]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (hn j)

end Sheet

/-- Right-associated folding leaves a single unit arm for odd list length. -/
theorem odd_norm {X : Type*} [CatZeroCone X] (l : List X)
    (hu : ∀ x ∈ l, ‖x‖ = 1) (ho : l.Pairwise CatZeroCone.IsOpposite)
    (he : Odd l.length) : ‖total l‖ = 1 := by
  cases l with
  | nil => simp at he
  | cons x l =>
    have h : Even l.length := by
      obtain ⟨n,hn⟩ := he
      rw [List.length_cons] at hn
      exact ⟨n, by omega⟩
    change ‖x ∔ total l‖ = 1
    rw [even_zero l (List.pairwise_cons.mp ho).2 h, CatZeroCone.coneAdd_zero, hu x (by simp)]

theorem ordered_odd {X : Type*} [CatZeroCone X] {n : ℕ} (v : Fin n → X)
    (hu : ∀ i, ‖v i‖ = 1) (ho : ∀ i j, i ≠ j → v i ∔ v j = 0) (hn : Odd n) :
    2*internal (List.ofFn v) = ((n:ℝ)-1)^2 := by
  have h1 : ∀ z ∈ List.ofFn v, ‖z‖ = 1 := List.forall_mem_ofFn_iff.mpr hu
  have h2 : (List.ofFn v).Pairwise CatZeroCone.IsOpposite :=
    List.pairwise_ofFn.mpr fun i j h => ho i j h.ne
  have h := Fold.norm_sq (List.ofFn v)
  rw [odd_norm _ h1 h2 (by simpa using hn),starGram _ h1 h2,List.length_ofFn] at h
  linarith

#print axioms test_add
#print axioms test_total
#print axioms test_gram
#print axioms test_law
#print axioms odd_norm
#print axioms ordered_odd
end HilbertBook

namespace HilbertBook
open BookStar

section Weights
variable {κ X : Type*} [CatZeroCone X]

def logArm (p : κ → ℕ) (u : κ → X) (i : κ) :=
  (Real.log (p i)).toNNReal • u i

/-- Actual dilations in the cone have precisely the star and cross entries
encoded by the diagonal weights of the bordered quadratic form. -/
def PrimeGeometry (p : κ → ℕ) (u : κ → X) : Prop :=
  (∀ i, ‖logArm p u i‖ = Real.log (p i)) ∧
  (∀ i j, i ≠ j → ⟪logArm p u i,logArm p u j⟫ =
    -(Real.log (p i) * Real.log (p j))) ∧
  (∀ i z, ⟪logArm p u i,z⟫ = Real.log (p i) * ⟪u i,z⟫)

theorem log_geometry (p : κ → ℕ) (hp : ∀ i, (p i).Prime) (u : κ → X)
    (hu : ∀ i, ‖u i‖ = 1) (ho : ∀ i j, i ≠ j → u i ∔ u j = 0) :
    PrimeGeometry p u := by
  have h (i) : 0 ≤ Real.log (p i) := Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le)
  refine ⟨fun i => ?_, fun i j hj => ?_, fun i z => ?_⟩
  · rw [logArm,CatZeroCone.norm_smul,Real.coe_toNNReal _ (h i),hu,mul_one]
  · have he := CatZeroCone.norm_coneAdd_sq (u i) (u j)
    rw [ho i j hj,CatZeroCone.norm_zero,hu,hu] at he
    rw [logArm,logArm,CatZeroCone.inner_smul_smul,Real.coe_toNNReal _ (h i),
      Real.coe_toNNReal _ (h j),show ⟪u i,u j⟫ = -1 by linarith,mul_neg_one]
  · rw [logArm,CatZeroCone.inner_smul_left,Real.coe_toNNReal _ (h i)]
end Weights

/-- The fourteen normalized arms have twice internal defect 168. Log dilation
of these very arms gives the bordered form of negative index three. -/
theorem prime_log_fourteen (p : Fin 14 → ℕ) (hp : ∀ i, (p i).Prime)
    (d e : ℝ) (hd : 0 < d) (he : 0 < e) (u : Fin 2 → ℝ)
    (hu : ∀ i, regular [d,e] (u i)) (hi : Function.Injective u) :
    Realized pyRows [d,e] u (fun i => Real.log (p i))
      (fun i j => 5 * feature [d,e] (u i) j) ∧
    2 * Fold.internal (List.ofFn (arm pyRows)) = 14 * 12 ∧
    TestLaw (Fin 2) (Fin 14) ∧ PrimeGeometry p (arm pyRows) := by
  have h := fourteenCone d e hd he u hu hi _ (prime_weights p hp)
  refine ⟨h, ?_, test_law _, log_geometry p hp _ h.1 h.2.1⟩
  have h1 : ∀ z ∈ List.ofFn (arm pyRows), ‖z‖ = 1 := List.forall_mem_ofFn_iff.mpr h.1
  have h2 : (List.ofFn (arm pyRows)).Pairwise CatZeroCone.IsOpposite :=
    List.pairwise_ofFn.mpr fun i j hij => h.2.1 i j hij.ne
  have hs := (Fold.star_defect _ h1 h2).2 (by rw [List.length_ofFn]; exact ⟨7,rfl⟩)
  rw [List.length_ofFn] at hs
  norm_num at hs ⊢
  exact hs

/-- Every enumeration of the 8r+3 arms has the same odd-length correction.
Repeated positive distances and repeated prime labels are allowed. -/
theorem prime_log_general (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d)
    (p : Arms (Fin ds.length) → ℕ) (hp : ∀ i, (p i).Prime)
    (u : Fin ds.length → ℝ) (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u) :
    Realized axisRows ds u (fun i => Real.log (p i))
      (fun i => liftTest (feature ds (u i))) ∧
    (∀ e : Fin (8*ds.length+3) ≃ Arms (Fin ds.length),
      2 * Fold.internal (List.ofFn (fun i => arm axisRows (e i))) =
        (8 * (ds.length : ℝ) + 2)^2) ∧
    TestLaw (Fin ds.length) (Arms (Fin ds.length)) ∧ PrimeGeometry p (arm axisRows) := by
  have h := generalCone ds hd u hu hi _ (prime_weights p hp)
  refine ⟨h,fun e => ?_,test_law _,log_geometry p hp _ h.1 h.2.1⟩
  rw [ordered_odd _ (fun i => h.1 (e i))
    (fun i j hij => h.2.1 _ _ (e.injective.ne hij)) (by exact ⟨4*ds.length+1,by omega⟩)]
  push_cast
  ring

#print axioms log_geometry
#print axioms prime_log_fourteen
#print axioms prime_log_general
end HilbertBook
