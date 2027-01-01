import RamseyScales

/- A finite configuration and two target points fit into a single initial
   coordinate interval. Rescale there, reflect one displacement to the
   other and translate. This allows coincident targets at scale zero. -/

namespace OAI.EuclideanRamsey
noncomputable section
open scoped RealInnerProductSpace

variable {s d : ℕ}

/-- Extend a vector by zeros past the first d coordinates. -/
def padSpace (u : Space d) : ℕ →₀ ℝ :=
  Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm u.ofLp)

theorem padSpace_apply (u : Space d) (i : Fin d) : padSpace u i = u i :=
  Finsupp.embDomain_apply_self Fin.valEmbedding (Finsupp.equivFunOnFinite.symm u.ofLp) i

theorem padSpace_zero (u : Space d) {n : ℕ} (h : d ≤ n) : padSpace u n = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨i,hi⟩
  exact (Nat.not_lt_of_le h) (hi ▸ i.isLt)

theorem finiteSq_padSpace (u v : Space d) :
    finiteSq (padSpace u) (padSpace v) = dist u v ^ 2 := by
  have hs : padSpace u - padSpace v = padSpace (u - v) := by
    ext n
    rw [Finsupp.sub_apply]
    by_cases h : n < d
    · let i : Fin d := ⟨n,h⟩
      change padSpace u i - padSpace v i = padSpace (u - v) i
      rw [padSpace_apply, padSpace_apply, padSpace_apply, PiLp.sub_apply]
    · simp only [padSpace_zero _ (le_of_not_gt h), sub_zero]
  rw [finiteSq, hs, padSpace, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp),
      PiLp.dist_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.dist_eq, sq_abs]
  rfl

private def cutSpace (D : ℕ) (x : ℕ →₀ ℝ) : Space D :=
  WithLp.toLp 2 fun i : Fin D => x i

private theorem pad_cut {D : ℕ} {x : ℕ →₀ ℝ} (hx : x.support ⊆ Finset.range D) :
    padSpace (cutSpace D x) = x := by
  ext n
  by_cases h : n < D
  · exact padSpace_apply (cutSpace D x) ⟨n,h⟩
  · rw [padSpace_zero _ (le_of_not_gt h)]
    exact (Finsupp.notMem_support_iff.mp (fun hn => h (Finset.mem_range.mp (hx hn)))).symm

private theorem fit_inside {D : ℕ} (b : Fin s → Space D) (i j : Fin s)
    (hij : b j ≠ b i) (x y : Space D) :
    ∃ (f : Fin s → Space D) (t : ℝ), 0 ≤ t ∧ f i = x ∧ f j = y ∧
      ∀ k l, dist (f k) (f l) ^ 2 = t * dist (b k) (b l) ^ 2 := by
  let c := dist y x / dist (b j) (b i)
  have hc : 0 ≤ c := div_nonneg dist_nonneg dist_nonneg
  have hn : ‖c • (b j - b i)‖ = ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, ← dist_eq_norm, ← dist_eq_norm]
    exact div_mul_cancel₀ _ (dist_pos.mpr hij).ne'
  let R := Submodule.reflection (ℝ ∙ (c • (b j - b i) - (y - x)))ᗮ
  have hR : R (c • (b j - b i)) = y - x := Submodule.reflection_sub hn
  refine ⟨fun k => x + R (c • (b k - b i)), c ^ 2, sq_nonneg _, ?_, ?_, ?_⟩
  · simp
  · dsimp only
    rw [hR, add_comm, sub_add_cancel]
  · intro k l
    rw [dist_add_left, R.isometry.dist_eq, dist_smul₀, dist_sub_right,
        Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]

/-- Every ordered pair of letters can occur in two specified distinct roles
    of an injective configuration after a dilation. -/
theorem fit_pair (a : Fin s → Space d) (ha : Function.Injective a) (i j : Fin s)
    (hij : i ≠ j) (x y : ℕ →₀ ℝ) :
    ∃ (f : Fin s → ℕ →₀ ℝ) (t : ℝ), 0 ≤ t ∧ f i = x ∧ f j = y ∧
      ∀ k l, finiteSq (f k) (f l) = t * dist (a k) (a l) ^ 2 := by
  let U := Finset.univ.biUnion (fun k => (padSpace (a k)).support)
  obtain ⟨D,hD⟩ := Finset.exists_nat_subset_range (x.support ∪ y.support ∪ U)
  let b := fun k => cutSpace D (padSpace (a k))
  have hb (k : Fin s) : padSpace (b k) = padSpace (a k) := by
    apply pad_cut
    exact (Finset.subset_biUnion_of_mem (fun l => (padSpace (a l)).support)
      (Finset.mem_univ k)).trans (Finset.subset_union_right.trans hD)
  have hd (k l : Fin s) : dist (b k) (b l) ^ 2 = dist (a k) (a l) ^ 2 := by
    rw [← finiteSq_padSpace, hb, hb, finiteSq_padSpace]
  have hji : b j ≠ b i := by
    intro h
    have he := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hd j i)
    rw [h, dist_self] at he
    exact hij (ha (dist_eq_zero.mp he.symm).symm)
  obtain ⟨g,t,ht,hi,hj,hg⟩ := fit_inside b i j hji (cutSpace D x) (cutSpace D y)
  refine ⟨fun k => padSpace (g k), t, ht, ?_, ?_, ?_⟩
  · dsimp only
    rw [hi]
    exact pad_cut (Finset.subset_union_left.trans (Finset.subset_union_left.trans hD))
  · dsimp only
    rw [hj]
    exact pad_cut (Finset.subset_union_right.trans (Finset.subset_union_left.trans hD))
  · intro k l
    rw [finiteSq_padSpace, hg, hd]

end
end OAI.EuclideanRamsey
