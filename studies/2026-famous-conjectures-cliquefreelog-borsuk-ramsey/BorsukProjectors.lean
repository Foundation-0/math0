import Mathlib

namespace OAI

namespace BorsukNine

abbrev Vector4 := EuclideanSpace ℝ (Fin 4)
abbrev Matrix4 := EuclideanSpace ℝ (Fin 4 × Fin 4)

def projector (u : Vector4) : Matrix4 :=
  WithLp.toLp 2 (fun ij => u ij.1 * u ij.2)

def projectorSet : Set Matrix4 :=
  projector '' {u : Vector4 | ‖u‖ = 1}

def traceOneSymmetric : Set Matrix4 :=
  {A | (∀ i j : Fin 4, A (i, j) = A (j, i)) ∧ ∑ i : Fin 4, A (i, i) = 1}

def HasTenSmallCover : Prop :=
  ∃ C : Fin 10 → Set Matrix4,
    (∀ i, C i ⊆ projectorSet) ∧
    projectorSet ⊆ ⋃ i, C i ∧
    ∀ i, Metric.diam (C i) < Real.sqrt 2

/- Definitions from openai/math. Independent partial formalization.
   Status on the target toolchain is uncompiled_source. -/

private theorem unit_sum {u : Vector4} (h : ‖u‖ = 1) :
    (∑ i, (u i)^2) = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow]

theorem projector_sq_dist {u v : Vector4} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) ^ 2 =
      2 - 2 * (∑ i, u i * v i) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ j, (u i * u j - v i * v j) ^ 2) = _
  calc
    _ = ∑ i, ∑ j, ((u i)^2 * (u j)^2 + (v i)^2 * (v j)^2 -
        2 * (u i * v i) * (u j * v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        unit_sum hu, unit_sum hv, mul_one, ← Finset.sum_mul]
      ring

theorem projector_geometry :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneSymmetric ∧
    Metric.diam projectorSet = Real.sqrt 2 := by
  have hc : IsCompact projectorSet := by
    have h : Continuous projector := by
      unfold projector
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun ij => (PiLp.continuous_apply 2 _ ij.1).mul
        (PiLp.continuous_apply 2 _ ij.2)
    have hs : IsCompact {u : Vector4 | ‖u‖ = 1} := by
      simpa [Metric.sphere] using isCompact_sphere (0 : Vector4) (1 : ℝ)
    exact hs.image h
  refine ⟨hc, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun i j => mul_comm (u i) (u j), ?_⟩
    change ∑ i, u i * u i = 1
    simpa only [pow_two] using (unit_sum (u := u) hu)
  · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    apply (Real.le_sqrt (dist_nonneg) (by norm_num)).mpr
    rw [projector_sq_dist (u := u) (v := v) hu hv]
    nlinarith [sq_nonneg (∑ i, u i * v i)]
  · let e : Fin 4 → Vector4 := fun i => EuclideanSpace.single i 1
    have he (i : Fin 4) : ‖e i‖ = 1 := by simp [e]
    have hm (i : Fin 4) : projector (e i) ∈ projectorSet := ⟨e i, he i, rfl⟩
    have hz : (∑ i, e 0 i * e 1 i) = 0 := by
      norm_num [e, Fin.sum_univ_succ, EuclideanSpace.single, PiLp.single_apply]
    have hd := projector_sq_dist (he 0) (he 1)
    rw [hz] at hd
    refine le_trans ?_ (Metric.dist_le_diam_of_mem hc.isBounded (hm 0) (hm 1))
    exact (Real.sqrt_le_iff.mpr ⟨dist_nonneg, by linarith⟩)

theorem gap_from_small_cover (h : HasTenSmallCover) :
    ∃ f : Vector4 → Fin 10, ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : Vector4, ‖u‖ = 1 → ‖v‖ = 1 → f u = f v →
        δ ≤ (∑ i, u i * v i) ^ 2 := by
  classical
  obtain ⟨C, hsub, hcov, hsmall⟩ := h
  have pick (u : Vector4) : ∃ i, ‖u‖ = 1 → projector u ∈ C i := by
    by_cases h : ‖u‖ = 1
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ⟨u, h, rfl⟩)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hu => (h hu).elim⟩
  choose f hf using pick
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => Metric.diam (C i)) Finset.univ_nonempty
  refine ⟨f, (2 - Metric.diam (C j)^2) / 2, ?_, ?_⟩
  · have ht := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn : 0 ≤ Metric.diam (C j) := Metric.diam_nonneg
    nlinarith [hsmall j]
  · intro u v hu hv he
    have hb := projector_geometry.1.isBounded.subset (hsub (f v))
    have hm := hf u hu
    rw [he] at hm
    have hd := (Metric.dist_le_diam_of_mem hb hm (hf v hv)).trans
      (hj (f v) (Finset.mem_univ _))
    have hs := pow_le_pow_left₀ dist_nonneg hd 2
    rw [projector_sq_dist hu hv] at hs
    linarith

end BorsukNine
end OAI
