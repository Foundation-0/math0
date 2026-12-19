import New.Vojta.Inequality.LogJacobianBound
import New.WittVanishing.Interpolant.Subrings
import Lib.Height.Combination

/-!
# Logarithmic maximal minors of a hyperplane

There are n independent ratios, n+1 nonconstant coordinates in the chart
and n+2 homogeneous coordinates. The same function on places bounds every
maximal minor, so that the choice of omitted column can vary with the place.
-/

open NumberField IsDedekindDomain Real Module Size Vojta Matrix
namespace GenericAbc

variable {n B E : ℕ} {K : Type} [Field K] {y : Fin (n + 1) → K}
  {v : Fin n → Fin (n + 1) → K}

/-- Deleting column j leaves the reciprocal of the product of all other
coordinates, up to the orientation sign. This works over any field. -/
theorem hyperplane_minor_abs (w : AbsoluteValue K ℝ) (hy : ∀ i, y i ≠ 0)
    (dual : ∀ b (i : Fin n), v b i.castSucc = if b = i then 1 else 0)
    (last : ∀ b, v b (Fin.last n) = -1) (j : Fin (n + 1)) :
    w (of fun b i => v b (j.succAbove i) / y (j.succAbove i)).det =
      w (y j / ∏ i, y i) := by
  let M := of v
  have sum (b) : ∑ i, M b i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [M, dual, last]
  have base : M.submatrix id (Fin.last n).succAbove = 1 := by
    ext b i
    simp [M, dual, Matrix.one_apply]
  have unit : w (M.submatrix id j.succAbove).det = 1 := by
    rw [submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det' M sum j (Fin.last n),
      base, det_one]
    simp [Units.smul_def]
  have factor : (of fun b i => v b (j.succAbove i) / y (j.succAbove i)) =
      M.submatrix id j.succAbove * diagonal (fun i => (y (j.succAbove i))⁻¹) := by
    ext b i
    simp [M, div_eq_mul_inv]
  rw [factor, det_mul, map_mul, unit, one_mul, det_diagonal, Finset.prod_inv_distrib,
    Fin.prod_univ_succAbove y j]
  congr 1
  rw [div_mul_eq_div_div, div_self (hy j), one_div]

open MvPolynomial in
/-- The missing coordinate costs exactly n+1 signed terms of degree at most one. -/
theorem hyperplane_poly_size {g : ℕ} (hg : 1 ≤ g) (room : n + 1 ≤ 2 ^ g) :
    PolySizeLE g (-1 - ∑ i : Fin n, X i : MvPolynomial (Fin n) ℤ) := by
  have terms : IsSignedMonomialSum (Set.range X) n 1
      (∑ i : Fin n, X i : MvPolynomial (Fin n) ℤ) := by
    simpa using IsSignedMonomialSum.sum (I := Finset.univ) (n := fun _ : Fin n => 1)
      (u := fun i => (X i : MvPolynomial (Fin n) ℤ)) (S := Set.range X)
      (d := 1) (fun i _ => .of_mem ⟨i, rfl⟩)
  exact mem_smallPolyValues_range_X.mp
    ((IsSignedMonomialSum.one.neg.sub terms).mono (by omega) hg)

open MvPolynomial in
theorem hyperplane_last_value (sum : 1 + ∑ i, y i = 0) :
    y (Fin.last n) = aeval (y ∘ Fin.castSucc)
      (-1 - ∑ i : Fin n, X i : MvPolynomial (Fin n) ℤ) := by
  rw [Fin.sum_univ_castSucc] at sum
  simp only [map_sub, map_neg, map_one, map_sum, aeval_X, Function.comp_apply]
  linear_combination sum

/-- The small hyperplane equation forces the remaining column of the dual frame. -/
theorem hyperplane_last_velocity (hB : 2 ≤ B) (room : n + 1 ≤ 2 ^ (B - 1))
    (sum : 1 + ∑ i, y i = 0) (tangent : ∀ b, v b ∈ relationTangentSpace B y)
    (dual : ∀ b (i : Fin n), v b i.castSucc = if b = i then 1 else 0) (b : Fin n) :
    v b (Fin.last n) = -1 := by
  rw [apply_eq_derivAlong_of_lt (tangent b) (hyperplane_poly_size (by omega) room)
    (by omega) (hyperplane_last_value sum)]
  simp [dual]

variable [NumberField K]

/-- A common logarithmic error and the dual frame for every minor. -/
theorem hyperplane_log_jacobians (hB : 2 ≤ B) (room : n + 1 ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (n + finrank ℚ K) B ≤ E)
    (sum : 1 + ∑ i, y i = 0) (free : ¬ HasRelationOfSize E (y ∘ Fin.castSucc))
    {J : ℝ} (hJ : 0 ≤ J) (small : ∀ i : Fin n, absLogHeight₁ (y i.castSucc) ≤ J) :
    ∃ v : Fin n → Fin (n + 1) → K,
      (∀ b (i : Fin n), v b i.castSucc = if b = i then 1 else 0) ∧
      (∀ b, v b (Fin.last n) = -1) ∧
      LogJacobiansLE K y (log (rootDiscr K) + (J + E) / B) v := by
  have root (i) : y i ∈ smallPolyRoots B (Set.range (y ∘ Fin.castSucc)) := by
    induction i using Fin.lastCases with
    | cast j => exact mem_smallPolyRoots_self (by omega) ⟨j, rfl⟩
    | last =>
      have val := (hyperplane_poly_size (by omega) room).aeval_mem (y ∘ Fin.castSucc)
      rw [← hyperplane_last_value sum] at val
      exact smallPolyRoots_mono (by omega : B - 1 + 1 ≤ B) le_rfl
        (mem_smallPolyRoots_succ_of_mem_smallPolyValues val)
  obtain ⟨v, tan, dual, bounded⟩ :=
    exists_logJacobiansLE_of_not_hasSmallRelation K ℚ root
      (dim_le := by simp) (B_pos := by omega) (card_le := by simp; omega)
      hE (mt hasSmallRelation_empty_iff.mp free) hJ small
  exact ⟨v, dual, hyperplane_last_velocity hB room sum tan dual,
    by simpa [degreeDiscrError] using bounded⟩

/-- The omitted homogeneous coordinate is a sum of the others. Only the
infinite places require a cardinality factor. -/
theorem recover_first_coordinate {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → K}
    (sum : ∑ i, x i = 0) (w : Place K) {b : ℝ}
    (le : ∀ j : Fin m, w.abs (x j.succ) ≤ exp b) (i : Fin (m + 1)) :
    w.abs (x i) ≤ exp (b + w.arch * log m) := by
  refine Fin.cases ?_ (fun j => (le j).trans ?_) i
  · rw [Fin.sum_univ_succ] at sum
    rw [eq_neg_of_add_eq_zero_left sum, map_neg_eq_map, exp_add, mul_comm,
      exp_nat_mul, exp_log (by exact_mod_cast (show 0 < m from hm))]
    simpa using w.abs.sum_le_card_pow_arch_mul (s := Finset.univ)
      (x := fun j : Fin m => x j.succ) (exp_nonneg b) (fun j _ => le j)
  · exact exp_le_exp.mpr (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hm))))

/-- The logarithmic minors have the same pole allowance for every omitted index.
Outside S the ratios are units and the pole allowance vanishes. -/
theorem hyperplane_local_bound {C : ℝ} (hy : ∀ i, y i ≠ 0)
    (dual : ∀ b (i : Fin n), v b i.castSucc = if b = i then 1 else 0)
    (last : ∀ b, v b (Fin.last n) = -1) (bounded : LogJacobiansLE K y C v)
    {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite)
    (units : ∀ p ∉ S, ∀ i, (Place.finite p).abs (y i) = 1) :
    ∃ f : Place K → ℝ, f.HasFiniteSupport ∧ placeAverage f ≤ C + truncatedCount S ∧
      ∀ w : Place K, ∀ j, w.abs (y j / ∏ i, y i) ≤ exp (f w) := by
  obtain ⟨γ, fin, avg, jac⟩ := bounded
  let step := (Place.finite '' S).indicator Place.valueGroupStep
  have fs : Function.HasFiniteSupport step :=
    (finite.image _).subset Set.support_indicator_subset
  have mean : placeAverage step = truncatedCount S := by
    simp [step, placeAverage_indicator_valueGroupStep]
  refine ⟨fun w => γ w + step w, by fun_prop, ?_, ?_⟩
  · rw [placeAverage_add fin fs, mean]
    exact add_le_add_left avg _
  intro w j
  rw [← hyperplane_minor_abs w.abs hy dual last j]
  have pole := jac j.succAbove w
  have full := pole.le_pole
  rw [w.under_self] at full
  by_cases mem : w ∈ Place.finite '' S
  · simpa only [step, Set.indicator_of_mem mem] using full
  dsimp only
  rw [show step w = 0 from Set.indicator_of_notMem mem _]
  cases w with
  | infinite w => simpa using full
  | finite p =>
    have hp : p ∉ S := fun h => mem ⟨p, h, rfl⟩
    exact pole.le_of_abs_log_le le_rfl (by simp [units p hp])

/-- Apply the product formula to the common denominator of all minors. -/
theorem hyperplane_height_bound {x : Fin (n + 1 + 1) → K} (hx : ∀ i, x i ≠ 0)
    (sum : ∑ i, x i = 0) (ratios : ∀ i, y i = x i.succ / x 0)
    {C : ℝ} (dual : ∀ b (i : Fin n), v b i.castSucc = if b = i then 1 else 0)
    (last : ∀ b, v b (Fin.last n) = -1) (bounded : LogJacobiansLE K y C v)
    {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite)
    (equal : ∀ p ∉ S, ∀ i j, p.valuation K (x i) = p.valuation K (x j)) :
    absLogHeight x ≤ C + truncatedCount S + log (↑(n + 1 : ℕ) : ℝ) := by
  have hy (i) : y i ≠ 0 := by rw [ratios]; exact div_ne_zero (hx _) (hx _)
  have units (p) (hp : p ∉ S) (i) : (Place.finite p).abs (y i) = 1 := by
    rw [ratios, map_div₀]
    rw [div_eq_iff ((Place.finite p).abs.pos (hx 0)).ne', one_mul]
    · exact le_antisymm ((Place.abs_finite_le_iff p).mpr (equal p hp _ _).le)
        ((Place.abs_finite_le_iff p).mpr (equal p hp _ _).le)
  obtain ⟨f, fs, avg, le⟩ := hyperplane_local_bound hy dual last bounded finite units
  let D := x 0 * ∏ i, y i
  have dn : D ≠ 0 := mul_ne_zero (hx _) (Finset.prod_ne_zero_iff.mpr fun i _ => hy i)
  let b (w : Place K) := f w + log (w.abs D)
  have tail (w : Place K) (j : Fin (n + 1)) : w.abs (x j.succ) ≤ exp (b w) := by
    have e : y j / (∏ i, y i) = x j.succ / D := by
      unfold D
      rw [ratios, div_mul_eq_div_div]
    have l := le w j
    rw [e, map_div₀, div_le_iff₀ (w.abs.pos dn)] at l
    simpa only [b, exp_add, exp_log (w.abs.pos dn)] using l
  have ne : x ≠ 0 := fun e => hx 0 (congrFun e 0)
  have fb : Function.HasFiniteSupport b := by unfold b; fun_prop
  refine (absLogHeight_le_placeAverage ne
    (fun w => recover_first_coordinate (Nat.succ_pos n) sum w (tail w))).trans ?_
  rw [placeAverage_add fb, placeAverage_arch_mul]
  unfold b
  rw [placeAverage_add fs, placeAverage_log_abs, add_zero]
  exact add_le_add_left avg _

#print axioms hyperplane_minor_abs
#print axioms hyperplane_poly_size
#print axioms hyperplane_last_value
#print axioms hyperplane_last_velocity
#print axioms hyperplane_log_jacobians
#print axioms recover_first_coordinate
#print axioms hyperplane_local_bound
#print axioms hyperplane_height_bound

end GenericAbc
