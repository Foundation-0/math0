import StarPick
open Matrix Polynomial Finset
noncomputable section
namespace HilbertBook

def den : List ℝ → ℝ[X]
  | [] => 1
  | d::ds => (X - C d) * den ds

def num : (ds : List ℝ) → Fin ds.length → ℝ[X]
  | [] => Fin.elim0
  | d::ds => Fin.cons (C (Real.sqrt (2*d)) * den ds) (fun j => (X+C d)*num ds j)

def factors : List ℝ → ℝ
  | [] => 1
  | d::ds => Real.sqrt (2*d) * (den ds).eval (-d) * factors ds

theorem den_deg (ds : List ℝ) : (den ds).natDegree ≤ ds.length := by
  induction ds with
  | nil => simp [den]
  | cons d ds ih =>
    rw [den, List.length_cons]
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)

theorem num_deg (ds : List ℝ) (i : Fin ds.length) : (num ds i).natDegree < ds.length := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons d ds ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [num, Fin.cons_zero, List.length_cons]
      exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C,zero_add]; exact Nat.lt_succ_of_le (den_deg ds))
    | succ j =>
      simp only [num, Fin.cons_succ, List.length_cons]
      exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_add_C]; have := ih j; omega)

def evalMat (ds : List ℝ) (u : Fin ds.length → ℝ) :=
  Matrix.of fun i j => (num ds j).eval (u i)

def coeffMat (ds : List ℝ) :=
  Matrix.of fun (i j : Fin ds.length) => (num ds j).coeff i

theorem evalDet (ds : List ℝ) (u : Fin ds.length → ℝ) :
    (evalMat ds u).det = (vandermonde u).det * (coeffMat ds).det := by
  rw [← det_mul]
  congr 1
  ext i j
  simp only [evalMat, coeffMat, Matrix.mul_apply, eval, of_apply, eval₂_eq_sum]
  have h := supp_subset_range (num_deg ds j)
  rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul (u i ^ k)) h,
      ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by simp [vandermonde_apply, mul_comm]

theorem vand_step {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    (vandermonde (Fin.cons a v)).det =
      (∏ i, (v i-a)) * (vandermonde v).det := by
  simp only [det_vandermonde, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ]

theorem eval_step (d : ℝ) (ds : List ℝ) (v : Fin ds.length → ℝ) :
    (evalMat (d::ds) (Fin.cons (-d) v)).det =
      Real.sqrt (2*d) * (den ds).eval (-d) *
      ((∏ i, (v i - -d)) * (evalMat ds v).det) := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, ← det_mul_column]
  simp [evalMat, num, sub_eq_add_neg, submatrix]

theorem coeff_det (ds : List ℝ) : (coeffMat ds).det = factors ds := by
  induction ds with
  | nil => simp [coeffMat, factors]
  | cons d ds ih =>
    let v := fun i : Fin ds.length => (i.val : ℝ) + 1 - d
    have hi : Function.Injective v := by
      intro i j h
      unfold v at h
      exact Fin.ext (by exact_mod_cast add_right_cancel (sub_left_inj.mp h))
    have hn : (∏ i, (v i - -d)) * (vandermonde v).det ≠ 0 := by
      refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ?_) (det_vandermonde_ne_zero_iff.mpr hi)
      unfold v
      linarith [(Nat.cast_nonneg (α := ℝ) i.val)]
    have he := eval_step d ds v
    rw [evalDet, vand_step, evalDet, ih] at he
    apply mul_left_cancel₀ hn
    rw [he,factors]; ring

def features (ds : List ℝ) (u : Fin ds.length → ℝ) :=
  Matrix.of fun i j => feature ds (u i) j

theorem cleared (ds : List ℝ) (x : ℝ) (hx : regular ds x) (j : Fin ds.length) :
    (den ds).eval x * feature ds x j = (num ds j).eval x := by
  induction ds with
  | nil => exact Fin.elim0 j
  | cons d ds ih =>
    have hm := sub_pos.mpr (hx.2 d List.mem_cons_self)
    have ht : regular ds x := ⟨hx.1, fun b hb => hx.2 b (List.mem_cons_of_mem d hb)⟩
    cases j using Fin.cases with
    | zero =>
      simp [den, num, feature]
      field_simp
    | succ i =>
      simp [den, num, feature, ← ih ht i]
      field_simp

theorem feature_determinant (ds : List ℝ) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) :
    (∏ i, (den ds).eval (u i)) * (features ds u).det =
      (vandermonde u).det * factors ds := by
  rw [← det_mul_column, ← coeff_det, ← evalDet]
  congr 1
  ext i j
  exact cleared ds (u i) (hu i) j

theorem factors_ne (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) : factors ds ≠ 0 := by
  induction ds with
  | nil => simp [factors]
  | cons d ds ih =>
    have hp := hd d List.mem_cons_self
    have ht : ∀ b ∈ ds, 0 < b := fun b hb => hd b (List.mem_cons_of_mem d hb)
    rw [factors]
    refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (ih ht)
    clear ih hd
    induction ds with
    | nil => simp [den]
    | cons b ds ih =>
      simp only [den, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (by linarith [ht b List.mem_cons_self])
        (ih fun a ha => ht a (List.mem_cons_of_mem b ha))

theorem det_ne (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : Fin ds.length → ℝ)
    (hu : ∀ i, regular ds (u i)) (hi : Function.Injective u) : (features ds u).det ≠ 0 := by
  have h := mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hi) (factors_ne ds hd)
  rw [← feature_determinant ds u hu] at h
  exact right_ne_zero_of_mul h

#print axioms feature_determinant
#print axioms det_ne
end HilbertBook
