import EuclideanPairs

/- The span of the paired differences transfers all inner products.
   Only the source configuration has to span. -/
namespace OAI.EuclideanRamsey
open scoped RealInnerProductSpace
open AffineSubspace
noncomputable section

private theorem paired_gram {s d D : ℕ} (v : Fin s → Space d × Space D)
    (h : ∀ i j, ⟪(v i).1, (v j).1⟫ = ⟪(v i).2, (v j).2⟫)
    (x y : Space d × Space D)
    (hx : x ∈ Submodule.span ℝ (Set.range v))
    (hy : y ∈ Submodule.span ℝ (Set.range v)) :
    ⟪x.1, y.1⟫ = ⟪x.2, y.2⟫ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact h i j
    | zero => simp
    | add _ _ _ _ ha hb => simp [inner_add_right, ha, hb]
    | smul _ _ _ ha => simp [real_inner_smul_right, ha]
  | zero => simp
  | add _ _ _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul _ _ _ ha => simp [real_inner_smul_left, ha]

theorem congruent_rows {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D)
    (o : Fin s) (hspan : affineSpan ℝ (Set.range a) = ⊤) (hb : Congruent a b) :
    ∃ R : Fin D → Option (Fin d) → ℝ,
      (∀ i j, (∑ k, (augmented a i k : ℝ) * R j k) = b i j) ∧
      ∀ k l, (∑ j, R j (some k) * R j (some l)) = if k = l then 1 else 0 := by
  let v : Fin s → Space d × Space D := fun i => (a i - a o, b i - b o)
  let S := Submodule.span ℝ (Set.range v)
  have hv (i : Fin s) : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hg (i l : Fin s) : ⟪(v i).1, (v l).1⟫ = ⟪(v i).2, (v l).2⟫ := by
    have he := congrArg (fun t : ℝ => t^2) (hb i l)
    have hi := hb i o
    have hl := hb l o
    simp only [dist_eq_norm] at he hi hl
    have hm := norm_sub_sq_real (a i - a o) (a l - a o)
    have hn := norm_sub_sq_real (b i - b o) (b l - b o)
    rw [sub_sub_sub_cancel_right] at hm hn
    rw [hi, hl] at hn
    dsimp [v]
    linarith
  have hall (x : Space d) : ∃ y : Space D, (x,y) ∈ S := by
    have ht : Submodule.span ℝ (Set.range fun i => a i - a o) = ⊤ := by
      change Submodule.span ℝ (Set.range fun i => a i -ᵥ a o) = ⊤
      rw [← vectorSpan_range_eq_span_range_vsub_right, ← direction_affineSpan,
        hspan, direction_top]
    have hx : x ∈ Submodule.span ℝ (Set.range fun i => a i - a o) := by simp [ht]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨_, hv i⟩
    | zero => exact ⟨0, S.zero_mem⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, S.add_mem hy hz⟩
    | smul r _ _ h =>
      obtain ⟨y, hy⟩ := h
      exact ⟨r • y, S.smul_mem r hy⟩
  let e : Fin d → Space d := fun k => EuclideanSpace.single k 1
  choose u hu using fun k => hall (e k)
  have repr (x : Space d) : (∑ k, x k • e k) = x := by
    ext l
    calc
      _ = ⟪e l, ∑ k, x k • e k⟫ := by simp [e, EuclideanSpace.inner_single_left]
      _ = _ := by
        rw [inner_sum]
        simp [e, EuclideanSpace.inner_single_left,
          EuclideanSpace.single, PiLp.single_apply]
  have hu' (x : Space d) : (x, ∑ k, x k • u k) ∈ S := by
    have h := S.sum_mem (t := Finset.univ) fun k _ => S.smul_mem (x k) (hu k)
    have he : (∑ k, x k • (e k, u k)) = (x, ∑ k, x k • u k) := by
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, repr]
    rwa [he] at h
  have hb' (i : Fin s) : b i - b o = ∑ k, (a i - a o) k • u k := by
    let z := v i - (a i - a o, ∑ k, (a i - a o) k • u k)
    have hz : z ∈ S := S.sub_mem (hv i) (hu' _)
    have h := paired_gram v hg z z hz hz
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    simpa [z, v, sq_eq_zero_iff, sub_eq_zero] using h.symm
  let t (j : Fin D) := b o j - ∑ k, a o k * u k j
  refine ⟨fun j k => Option.elim k (t j) (fun l => u l j), ?_, ?_⟩
  · intro i j
    have h := congrArg (fun z : Space D => ⟪EuclideanSpace.single j (1 : ℝ), z⟫) (hb' i)
    dsimp only at h
    rw [inner_sum] at h
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib] at h
    rw [Fintype.sum_option]
    change 1 * t j + ∑ k, a i k * u k j = b i j
    unfold t
    linarith
  · intro k l
    have h := paired_gram v hg _ _ (hu l) (hu k)
    change (∑ j, u k j * u l j) = _
    change ⟪e l, e k⟫ = ⟪u l, u k⟫ at h
    rw [EuclideanSpace.inner_single_left, PiLp.inner_apply] at h
    simpa [e, EuclideanSpace.single, PiLp.single_apply, RCLike.inner_apply, eq_comm] using h.symm

end
end OAI.EuclideanRamsey
