import Mathlib

namespace OAI

noncomputable section
open scoped TensorProduct
namespace EuclideanRamsey

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k

-- uncompiled_source
-- openai/math, ComparatorChallenges/EuclideanRamseySpherical.lean:19-22
open scoped RealInnerProductSpace

/-- The affine part of the squared distance to a variable center. -/
private def centerTerms {s d : ℕ} (a : Fin s → Space d) :
    (Space d × ℝ) →ₗ[ℝ] (Fin s → ℝ) where
  toFun p i := 2 * ⟪a i, p.1⟫ + p.2
  map_add' p q := by
    funext i
    change 2 * ⟪a i, p.1 + q.1⟫ + (p.2 + q.2) =
      (2 * ⟪a i, p.1⟫ + p.2) + (2 * ⟪a i, q.1⟫ + q.2)
    rw [inner_add_right]
    ring
  map_smul' r p := by
    funext i
    change 2 * ⟪a i, r • p.1⟫ + r * p.2 = r * (2 * ⟪a i, p.1⟫ + p.2)
    rw [real_inner_smul_right]
    ring

/-- Separate the vector of squared norms from the space of affine terms. -/
private theorem separatingWeights {s d : ℕ} (a : Fin s → Space d) (o : Fin s)
    (h : ¬ EuclideanGeometry.Cospherical (Set.range a)) :
    ∃ w : Fin s → ℝ, (∑ i, w i) = 0 ∧ (∑ i, w i • a i) = 0 ∧
      (∑ i, w i * ‖a i‖ ^ 2) = 1 := by
  let q : Fin s → ℝ := fun i => ‖a i‖ ^ 2
  let U := LinearMap.range (centerTerms a)
  have hq : U.mkQ q ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨⟨c, t⟩, hc⟩
    have he (i : Fin s) : dist (a i) c ^ 2 = t + ‖c‖ ^ 2 := by
      have hi : 2 * ⟪a i, c⟫ + t = ‖a i‖ ^ 2 := congrFun hc i
      rw [dist_eq_norm, norm_sub_sq_real, ← hi]
      ring
    apply h
    refine ⟨c, dist (a o) c, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((he i).trans (he o).symm)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hq
  let L : (Fin s → ℝ) →ₗ[ℝ] ℝ := φ.comp U.mkQ
  let e : Fin s → Fin s → ℝ := fun i j => if i = j then 1 else 0
  let w : Fin s → ℝ := fun i => L (e i)
  have hL (x : Fin s → ℝ) : (∑ i, w i * x i) = L x := by
    have hx : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply, e, mul_ite]
    calc
      _ = ∑ i, L (x i • e i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul, smul_eq_mul]
        exact mul_comm (w i) (x i)
      _ = L x := by rw [← map_sum, hx]
  have hz (c : Space d) (t : ℝ) :
      (∑ i, w i * (2 * ⟪a i, c⟫ + t)) = 0 := by
    have hu : centerTerms a (c, t) ∈ U := ⟨(c, t), rfl⟩
    refine (hL (centerTerms a (c, t))).trans ?_
    change φ (U.mkQ (centerTerms a (c, t))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]
  refine ⟨w, ?_, ?_, (hL q).trans hφ⟩
  · simpa using hz 0 1
  · let v := ∑ i, w i • a i
    have hv : 2 * ⟪v, v⟫ = 0 := by
      calc
        _ = ∑ i, w i * (2 * ⟪a i, v⟫ + 0) := by
          change 2 * ⟪∑ i, w i • a i, v⟫ = _
          rw [sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [real_inner_smul_left]
          ring
        _ = 0 := hz v 0
    exact (inner_self_eq_zero (𝕜 := ℝ) (x := v)).mp
      ((mul_eq_zero.mp hv).resolve_left two_ne_zero)

/-- For these weights the choice of origin has no effect. -/
private theorem weightedDistance {s d : ℕ} (a : Fin s → Space d) (w : Fin s → ℝ)
    (hw : (∑ i, w i) = 0) (ha : (∑ i, w i • a i) = 0) (p : Space d) :
    (∑ i, w i * dist (a i) p ^ 2) = ∑ i, w i * ‖a i‖ ^ 2 := by
  calc
    _ = ∑ i, (w i * ‖a i‖ ^ 2 - 2 * ⟪w i • a i, p⟫ + w i * ‖p‖ ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, ha, inner_zero_left, ← Finset.sum_mul, hw]
      ring

/-- The squared norm of a zero-mass combination depends only on pairwise distances. -/
private theorem transportWeights {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D)
    (hc : Congruent a b) (o : Fin s) (w : Fin s → ℝ) (hw : (∑ i, w i) = 0)
    (ha : (∑ i, w i • a i) = 0) (hq : (∑ i, w i * ‖a i‖ ^ 2) = 1) :
    (∑ i, w i * ‖b i‖ ^ 2) = 1 := by
  have hd (i j : Fin s) : ‖b i - b j‖ = ‖a i - a j‖ := by
    simpa only [dist_eq_norm] using hc i j
  have hb : (∑ i, w i • b i) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      _ = ⟪∑ i, w i • a i, ∑ i, w i • a i⟫ := by
        rw [inner_sum_smul_sum_smul_of_sum_eq_zero b hw b hw,
          inner_sum_smul_sum_smul_of_sum_eq_zero a hw a hw]
        simp only [hd]
      _ = 0 := by rw [ha, inner_zero_left]
  rw [← weightedDistance b w hw hb (b o)]
  have he (i : Fin s) := hc i o
  simp only [he]
  exact (weightedDistance a w hw ha (a o)).trans hq

/-- Natural floor is applied only after taking a nonnegative fractional part. -/
private def colorBin (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  ⟨⌊(M : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x))).mpr
    exact mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one x)⟩

private theorem sameBin {M : ℕ} {hM : 0 < M} {x y : ℝ}
    (h : colorBin M hM x = colorBin M hM y) :
    |(M : ℝ) * (Int.fract x - Int.fract y)| ≤ 1 := by
  have he : ⌊(M : ℝ) * Int.fract x⌋₊ = ⌊(M : ℝ) * Int.fract y⌋₊ :=
    congrArg Fin.val h
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((M : ℝ) * Int.fract x)
  have hy' := Nat.lt_floor_add_one ((M : ℝ) * Int.fract y)
  rw [he] at hx hx'
  rw [abs_le, mul_sub]
  constructor
  · linarith only [hx, hy']
  · linarith only [hy, hx']

/-- The total rounding error is at most s/M, too small to reach a half integer. -/
private theorem excludeHalf {s M : ℕ} (hM : 0 < M) (hlarge : 2 * s < M)
    (x y : Fin s → ℝ) (hsum : (∑ i, (x i - y i)) = 1 / 2)
    (hsame : ∀ i, colorBin M hM (x i) = colorBin M hM (y i)) : False := by
  let N : ℤ := ∑ i, (⌊x i⌋ - ⌊y i⌋)
  have he : (∑ i, (Int.fract (x i) - Int.fract (y i))) = 1 / 2 - (N : ℝ) := by
    dsimp only [N]
    rw [← hsum, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Int.cast_sub]
    unfold Int.fract
    ring
  have bound : |(M : ℝ) * (1 / 2 - (N : ℝ))| ≤ (s : ℝ) := by
    rw [← he, Finset.mul_sum]
    calc
      _ ≤ ∑ i, |(M : ℝ) * (Int.fract (x i) - Int.fract (y i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin s, (1 : ℝ) := Finset.sum_le_sum fun i _ => sameBin (hsame i)
      _ = _ := by simp
  obtain ⟨hl, hr⟩ := abs_le.mp bound
  have hsize : 2 * (s : ℝ) < (M : ℝ) := by exact_mod_cast hlarge
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases le_or_gt N 0 with h | h
  · have hn : (N : ℝ) ≤ 0 := by exact_mod_cast h
    linarith only [hr, hsize, mul_nonpos_of_nonneg_of_nonpos hm hn]
  · have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    linarith only [hl, hsize, mul_le_mul_of_nonneg_left hn hm]

theorem ramsey_cospherical {s d : ℕ} (a : Fin s → Space d)
    (ha : Function.Injective a) (hR : Ramsey a) :
    EuclideanGeometry.Cospherical (Set.range a) := by
  classical
  clear ha
  by_cases hs : s = 0
  · subst s
    refine ⟨0, 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  let o : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
  by_contra h
  obtain ⟨w, hw, ha₀, hq⟩ := separatingWeights a o h
  let M := 2 * s + 1
  have hlarge : 2 * s < M := Nat.lt_succ_self _
  have hM : 0 < M := by omega
  have hr : 2 ≤ M ^ s :=
    (show 2 ≤ M by omega).trans (le_self_pow₀ (show 1 ≤ M from hM) hs)
  let encode : (Fin s → Fin M) ≃ Fin (M ^ s) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  obtain ⟨D, _, good⟩ := hR (M ^ s) hr
  let t : Space D → Fin s → ℝ := fun x i => w i * ‖x‖ ^ 2 / 2
  let bins : Space D → Fin s → Fin M := fun x i => colorBin M hM (t x i)
  obtain ⟨b, hb, k, hk⟩ := good (fun x => encode (bins x))
  have hq' := transportWeights a b hb o w hw ha₀ hq
  refine excludeHalf hM hlarge (fun i => t (b i) i) (t (b o)) ?_ ?_
  · dsimp only [t]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hq',
      ← Finset.sum_mul, hw, zero_mul, zero_div, sub_zero]
  · intro i
    have hi : bins (b i) = bins (b o) := encode.injective ((hk i).trans (hk o).symm)
    exact congrFun hi i

end EuclideanRamsey

end

end OAI
