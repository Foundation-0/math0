import CatZeroCone

noncomputable section
open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace HilbertBook
variable {X : Type*} [CatZeroCone X]

/-- Six complete copies of a cone identified only at their apex. -/
structure Apex (X : Type*) [CatZeroCone X] where
  tag : Fin 6
  val : X
  base : val = 0 → tag = 0

namespace Apex

open Classical

def inc (i : Fin 6) (x : X) : Apex X := ⟨if x = 0 then 0 else i, x, by simp_all⟩

def path (x y : Apex X) :=
  if x.tag = y.tag then dist x.val y.val else ‖x.val‖ + ‖y.val‖

instance metric : MetricSpace (Apex X) where
  dist := path
  dist_self x := by simp [path]
  dist_comm x y := by simp [path, eq_comm, dist_comm, add_comm]
  dist_triangle x y z := by
    have h1 := dist_triangle x.val y.val z.val
    have h2 := dist_triangle x.val 0 z.val
    have h3 := dist_triangle x.val y.val 0
    have h4 := dist_triangle z.val y.val 0
    rw [dist_comm 0] at h2
    rw [dist_comm z.val y.val] at h4
    have h5 := dist_nonneg (x := y.val) (y := (0 : X))
    simp only [path, CatZeroCone.norm_def]
    grind
  eq_of_dist_eq_zero := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
    change (if i = j then dist x y else ‖x‖+‖y‖) = 0 at h
    split at h
    · have := dist_eq_zero.mp h
      congr
    · have ex := CatZeroCone.norm_eq_zero.mp (show ‖x‖ = 0 by
        linarith [CatZeroCone.norm_nonneg x, CatZeroCone.norm_nonneg y])
      have ey := CatZeroCone.norm_eq_zero.mp (show ‖y‖ = 0 by
        linarith [CatZeroCone.norm_nonneg x, CatZeroCone.norm_nonneg y])
      grind

theorem inc_dist (i : Fin 6) (x y : X) : dist (inc i x) (inc i y) = dist x y := by
  change path _ _ = _
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [path, inc, hx, hy, CatZeroCone.norm_def, dist_comm]

instance complete : CompleteSpace (Apex X) := by
  have ci (i : Fin 6) : IsComplete (Set.range (inc i : X → Apex X)) :=
    (isometry_iff_dist_eq.mpr (inc_dist i)).isUniformInducing.isComplete_range
  let S := fun i : Fin 6 => Set.range (inc i : X → Apex X)
  have cov : Set.univ = S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4 ∪ S 5 := by
    symm
    apply Set.eq_univ_of_forall
    rintro ⟨i,x,h⟩
    have hi : (⟨i,x,h⟩ : Apex X) ∈ S i := by
      exact ⟨x, by by_cases he : x = 0 <;> simp_all [inc]⟩
    fin_cases i <;> simp only [Set.mem_union] <;> tauto
  rw [completeSpace_iff_isComplete_univ, cov]
  exact (((((ci 0).union (ci 1)).union (ci 2)).union (ci 3)).union (ci 4)).union (ci 5)

def pair (x y : Apex X) : ℝ :=
  if x.tag = y.tag then ⟪x.val, y.val⟫ else -(‖x.val‖ * ‖y.val‖)

theorem pair_comm (x y : Apex X) : pair x y = pair y x := by
  simp [pair, eq_comm, CatZeroCone.inner_comm, mul_comm]

theorem pair_inc (x : Apex X) (i : Fin 6) (y : X) :
    pair x (inc i y) = if x.tag = i then ⟪x.val,y⟫ else -(‖x.val‖ * ‖y‖) := by
  by_cases hy : y = 0 <;> simp [pair,inc,hy]

theorem self (x : Apex X) : pair x x = ‖x.val‖^2 := by simp [pair, CatZeroCone.inner_self]

def ratio (x y : Apex X) : ℝ≥0 := ((‖x.val‖-‖y.val‖)/‖x.val‖).toNNReal

theorem ratio_eq (x y : Apex X) (h : ‖y.val‖ ≤ ‖x.val‖) :
    (ratio x y : ℝ) * ‖x.val‖ = ‖x.val‖ - ‖y.val‖ := by
  have hx := CatZeroCone.norm_nonneg x.val
  rw [ratio, Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr h) hx)]
  by_cases hz : ‖x.val‖ = 0
  · have hy : ‖y.val‖ = 0 := by linarith [CatZeroCone.norm_nonneg y.val]
    simp [hz, hy]
  exact div_mul_cancel₀ _ hz

def rem (x y : Apex X) := inc x.tag (ratio x y • x.val)

theorem rem_norm (x y : Apex X) (h : ‖y.val‖ ≤ ‖x.val‖) :
    ‖(rem x y).val‖ = ‖x.val‖ - ‖y.val‖ :=
  (CatZeroCone.norm_smul (ratio x y) x.val).trans (ratio_eq x y h)

theorem rem_le (z x y : Apex X) (ne : x.tag ≠ y.tag) (h : ‖y.val‖ ≤ ‖x.val‖) :
    pair z x + pair z y ≤ pair z (rem x y) := by
  have he := ratio_eq x y h
  have hz := CatZeroCone.norm_nonneg z.val
  have hy := CatZeroCone.norm_nonneg y.val
  rw [rem, pair_inc, CatZeroCone.inner_smul_right, CatZeroCone.norm_smul]
  unfold pair
  by_cases e : z.tag = x.tag
  · simp only [e, ne, ↓reduceIte]
    by_cases h0 : ‖x.val‖ = 0
    · have ex := CatZeroCone.norm_eq_zero.mp h0
      simp [ex, mul_nonneg hz hy]
    have hx := lt_of_le_of_ne (CatZeroCone.norm_nonneg x.val) (Ne.symm h0)
    apply le_of_mul_le_mul_right _ hx
    linarith only [congrArg (fun a => a * ⟪z.val,x.val⟫) he,
      mul_le_mul_of_nonneg_right (inner_le_norm_mul_norm z.val x.val) hy]
  · simp only [ite_eq_right e, he]
    split
    · linarith [inner_le_norm_mul_norm z.val y.val]
    · linarith [mul_nonneg hz hy]

def combine (x y : Apex X) :=
  if x.tag = y.tag then inc x.tag (x.val ∔ y.val)
  else if ‖y.val‖ ≤ ‖x.val‖ then rem x y else rem y x

instance cone : CatZeroCone (Apex X) where
  zero := inc 0 0
  smul t x := inc x.tag (t • x.val)
  inner := pair
  coneAdd := combine
  inner_eq x y := by
    have e (z : Apex X) : path z (inc 0 0) = ‖z.val‖ := by
      simp [path, inc, CatZeroCone.norm_def]
    change pair x y = (path x (inc 0 0)^2 + path y (inc 0 0)^2 - path x y^2)/2
    rw [e, e, pair, path]
    split
    · exact CatZeroCone.inner_def _ _
    · ring
  inner_smul_left t x y := by
    change pair (inc x.tag (t • x.val)) y = (t : ℝ)*pair x y
    rw [pair_comm, pair_inc, pair_comm x y, pair, CatZeroCone.inner_smul_right,
      CatZeroCone.norm_smul]
    split <;> ring
  inner_add_inner_le z x y := by
    unfold combine
    split
    · next e =>
      rw [pair_inc, pair, pair, e]
      split
      · exact inner_add_inner_le _ _ _
      · linarith [mul_le_mul_of_nonneg_left (norm_coneAdd_le x.val y.val)
          (CatZeroCone.norm_nonneg z.val)]
    · next ne =>
      split
      · exact rem_le _ _ _ ne (by assumption)
      · rw [add_comm]; exact rem_le _ _ _ (Ne.symm ne) (le_of_not_ge (by assumption))
  inner_coneAdd_self_le x y := by
    rw [self, self x, self y, pair, combine]
    split
    · exact (norm_coneAdd_sq x.val y.val).le
    · split
      · rw [rem_norm x y (by assumption)]; exact le_of_eq (by ring)
      · rw [rem_norm y x (le_of_not_ge (by assumption))]; exact le_of_eq (by ring)

end Apex
end HilbertBook

namespace HilbertBook

section Product
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

theorem distSq (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity :
    0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2)]

instance prodCone : CatZeroCone (WithLp 2 (X × Y)) where
  zero := WithLp.toLp 2 (0,0)
  smul t x := WithLp.toLp 2 (t • x.fst, t • x.snd)
  inner x y := ⟪x.fst,y.fst⟫ + ⟪x.snd,y.snd⟫
  coneAdd x y := WithLp.toLp 2 (x.fst ∔ y.fst, x.snd ∔ y.snd)
  inner_eq x y := by
    rw [distSq, distSq, distSq, CatZeroCone.inner_eq, CatZeroCone.inner_eq]
    change _ = (dist x.fst 0^2 + dist x.snd 0^2 + (dist y.fst 0^2 + dist y.snd 0^2) - _)/2
    ring
  inner_smul_left t x y := by
    change ⟪t • x.fst,y.fst⟫ + ⟪t • x.snd,y.snd⟫ = _
    rw [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_left, mul_add]
  inner_add_inner_le z x y := by
    rw [add_add_add_comm]
    exact add_le_add (inner_add_inner_le z.fst x.fst y.fst) (inner_add_inner_le z.snd x.snd y.snd)
  inner_coneAdd_self_le x y := by
    rw [mul_add, add_add_add_comm ⟪x.fst,x.fst⟫, add_add_add_comm]
    exact add_le_add (inner_coneAdd_self_le x.fst y.fst) (inner_coneAdd_self_le x.snd y.snd)
end Product

scoped instance halfLine : CatZeroCone ℝ≥0 where
  zero := 0
  smul t x := t*x
  inner x y := (x:ℝ)*y
  coneAdd x y := x+y
  inner_eq x y := by simp [NNReal.dist_eq, sq_abs]; ring
  inner_smul_left t x y := by simp [mul_assoc]
  inner_add_inner_le z x y := by simp [mul_add]
  inner_coneAdd_self_le x y := by push_cast; exact le_of_eq (by ring)

#print axioms Apex.cone
#print axioms prodCone
#print axioms halfLine
end HilbertBook

namespace HilbertBook
namespace Eleven

theorem inPair {X : Type*} [CatZeroCone X] (i j : Fin 6) (x y : X) :
    ⟪Apex.inc i x, Apex.inc j y⟫ =
      if i = j then ⟪x,y⟫ else -(‖x‖*‖y‖) := by
  change Apex.pair _ _ = _
  rw [Apex.pair_inc]
  by_cases e : x = 0 <;> simp [Apex.inc, e]

theorem inNorm {X : Type*} [CatZeroCone X] (i : Fin 6) (x : X) :
    ‖Apex.inc i x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _),
      ← CatZeroCone.inner_self, inPair, ite_eq_left rfl, CatZeroCone.inner_self]

abbrev Plane := WithLp 2 (Apex ℝ≥0 × ℝ≥0)
local instance (priority := 2000) planeNorm : Norm Plane := CatZeroCone.toNorm
abbrev Space := Apex Plane
abbrev Idx := Fin 6 ⊕ Fin 5

def hor (i : Fin 6) : Plane := WithLp.toLp 2 (Apex.inc i 1,0)
def vert : Plane := WithLp.toLp 2 (0,1)

theorem horPair (i j : Fin 6) : ⟪hor i,hor j⟫ = if i = j then 1 else -1 := by
  change ⟪Apex.inc i (1 : ℝ≥0), Apex.inc j 1⟫ + (0:ℝ)*0 = _
  rw [inPair]
  have h : ⟪(1:ℝ≥0), (1:ℝ≥0)⟫ = 1 := by change (1:ℝ)*1 = 1; norm_num
  simp [h, CatZeroCone.norm_def, NNReal.dist_eq]

theorem horVert (i : Fin 6) : ⟪vert, hor i⟫ = 0 := by
  change ⟪(0:Apex ℝ≥0), Apex.inc i 1⟫ + (1:ℝ)*0 = 0
  simp

theorem unit_of_pair {X : Type*} [CatZeroCone X] {x : X} (h : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
  rw [CatZeroCone.inner_self] at h
  nlinarith [CatZeroCone.norm_nonneg x]

theorem horUnit (i : Fin 6) : ‖hor i‖ = 1 := unit_of_pair (by simp [horPair])
theorem vertUnit : ‖vert‖ = 1 := by
  apply unit_of_pair
  change ⟪(0:Apex ℝ≥0), (0:Apex ℝ≥0)⟫ + (1:ℝ)*1 = 1
  simp

def arm : Idx → Space
  | .inl i => Apex.inc 0 (hor i)
  | .inr j => Apex.inc j.succ vert

def test : Space := Apex.inc 0 vert

theorem unit (i : Idx) : ‖arm i‖ = 1 := by
  cases i <;> simp [arm, inNorm, horUnit, vertUnit]

theorem opp (i j : Idx) (h : i ≠ j) : arm i ∔ arm j = 0 := by
  have he : ⟪arm i, arm j⟫ = -1 := by
    cases i <;> cases j <;>
      simp_all [arm, inPair, horUnit, vertUnit, horPair, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  rw [← CatZeroCone.norm_eq_zero]
  have hq := norm_coneAdd_sq (arm i) (arm j)
  rw [unit, unit, he] at hq
  nlinarith

theorem correlations (i : Idx) :
    ⟪test,arm i⟫ = Sum.elim (fun _ => (0:ℝ)) (fun _ => -1) i := by
  cases i <;> simp [test, arm, inPair, horVert, vertUnit, Ne.symm (Fin.succ_ne_zero _)]

theorem witness :
    (∀ i, ‖arm i‖ = 1) ∧ (∀ i j, i ≠ j → arm i ∔ arm j = 0) ∧ ‖test‖ = 1 ∧
    ‖test‖^2 - (∑ i, ⟪test, arm i⟫^2)/2 +
      (∑ i, ⟪test, arm i⟫)^2/(2*((Fintype.card Idx : ℝ)-2)) = -1/9 := by
  have ht : ‖test‖ = 1 := by rw [test, inNorm, vertUnit]
  refine ⟨unit,opp,ht,?_⟩
  norm_num [ht, Idx, Fintype.sum_sum_type, correlations]

#print axioms witness
end Eleven
end HilbertBook
