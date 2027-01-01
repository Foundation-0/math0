import OAI.Cuts
import OAI.Laminar

/-! A subspace of two-sided feasible directions for the odd-cut inequalities. -/

open Finset Filter Topology
namespace OAI.MatchingEntropy
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : LooplessGraph V E)

def NestedTight (y : E → ℝ) (L : Finset (Finset V)) : Prop :=
  (∀ A ∈ L, Tight G y A) ∧ (∀ A ∈ L, ∀ B ∈ L, Compatible A B)

lemma maximal_nested (y : E → ℝ) :
    ∃ L, NestedTight G y L ∧
      ∀ A, Tight G y A → A ∉ L → ∃ B ∈ L, ¬ Compatible A B := by
  classical
  let sets := Finset.univ.filter (NestedTight G y)
  have hn : sets.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [NestedTight]⟩⟩
  obtain ⟨L, hL, hm⟩ := sets.exists_max_image Finset.card hn
  have hl := (mem_filter.mp hL).2
  refine ⟨L, hl, ?_⟩
  intro A ha hn
  by_contra! h
  have hadd : insert A L ∈ sets := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hl.1 B hb
    · intro B hb C hc
      rcases mem_insert.mp hb with rfl | hbL <;> rcases mem_insert.mp hc with rfl | hcL
      · exact Or.inl (Finset.Subset.refl _)
      · exact h _ hcL
      · exact (h _ hbL).symm
      · exact hl.2 _ hbL _ hcL
  have hcard := hm _ hadd
  rw [card_insert_of_notMem hn] at hcard
  omega

/-- A tight cut missed by the equations would have a smallest number of crossings.
Uncrossing with one member strictly lowers that number for both new cuts. -/
lemma annihilate_tight {y : E → ℝ} (hy : Fractional G y)
    (L : Finset (Finset V)) (hl : NestedTight G y L)
    (hmax : ∀ A, Tight G y A → A ∉ L → ∃ B ∈ L, ¬ Compatible A B)
    (v : E → ℝ) (hv : ∀ e, y e = 0 → v e = 0)
    (hvl : ∀ B ∈ L, cutRow G B ⬝ᵥ v = 0) :
    ∀ A, Tight G y A → cutRow G A ⬝ᵥ v = 0 := by
  classical
  intro A ha
  by_contra hne
  let bad := Finset.univ.filter (fun T => Tight G y T ∧ cutRow G T ⬝ᵥ v ≠ 0)
  let conflicts := fun T => L.filter (fun B => ¬ Compatible T B)
  obtain ⟨X, hx, hmin⟩ := bad.exists_min_image (fun T => (conflicts T).card)
    ⟨A, mem_filter.mpr ⟨mem_univ _, ha, hne⟩⟩
  obtain ⟨hxt, hxn⟩ := (mem_filter.mp hx).2
  obtain ⟨B, hb, hcross⟩ := hmax X hxt (fun h => hxn (hvl X h))
  obtain ⟨C, D, hc, hd, he, hcb, hdb, hcomp⟩ := uncross_tight G hy hxt (hl.1 B hb) hcross
  have drop (U : Finset V) (hu : Tight G y U) (hub : Compatible U B)
      (hux : ∀ T ∈ L, Compatible X T → Compatible U T) : cutRow G U ⬝ᵥ v = 0 := by
    by_contra hn
    have hsub : conflicts U ⊆ conflicts X := by
      intro T ht
      obtain ⟨ht, hn'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht, fun h => hn' (hux T ht h)⟩
    have hss := (ssubset_iff_of_subset hsub).mpr
      ⟨B, mem_filter.mpr ⟨hb, hcross⟩, fun h => (mem_filter.mp h).2 hub⟩
    exact (card_lt_card hss).not_ge (hmin U (mem_filter.mpr ⟨mem_univ _, hu, hn⟩))
  have h₁ := drop C hc hcb (fun T ht h => (hcomp T h (hl.2 _ hb T ht)).1)
  have h₂ := drop D hd hdb (fun T ht h => (hcomp T h (hl.2 _ hb T ht)).2)
  exact hxn (by linarith [he v hv, hvl B hb])

lemma fractional_perturb {y : E → ℝ} (hy : Fractional G y)
    (v : E → ℝ) (hv : ∀ e, y e = 0 → v e = 0)
    (ht : ∀ A, Tight G y A → cutRow G A ⬝ᵥ v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, Fractional G (fun e => y e + t * v e) := by
  have stay (a b c : ℝ) (h : c ≤ a) (hz : a = c → b = 0) :
      ∀ᶠ t : ℝ in 𝓝 0, c ≤ a + t * b := by
    rcases h.eq_or_lt with ha | ha
    · exact Eventually.of_forall fun _ => by simp [hz ha.symm, ha]
    have hcont : ContinuousAt (fun t : ℝ => a + t * b) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, c < a + t * b :=
      hcont.eventually (Ioi_mem_nhds (show c < a + 0*b by simpa using ha))
    exact he.mono fun _ h' => h'.le
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ y e + t * v e :=
    eventually_all.mpr fun e => stay _ _ _ (hy.1 e) (hv e)
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ A : Finset V, A.card % 2 = 1 →
      1 ≤ cutRow G A ⬝ᵥ y + t * (cutRow G A ⬝ᵥ v) := by
    apply eventually_all.mpr
    intro A
    by_cases ha : A.card % 2 = 1
    · exact (stay _ _ _ (hy.2.2 A ha) (fun h => ht A ⟨ha,h⟩)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [he, hc] with t het hct
  change Fractional G (y + t • v)
  refine ⟨het, ?_, ?_⟩
  · intro i
    have hz := ht {i} ⟨by simp, hy.2.1 i⟩
    rw [dotProduct_add, dotProduct_smul, hy.2.1, hz, smul_zero, add_zero]
  · intro A ha
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact hct A ha

variable [DecidableEq E]

def activeMap (y : E → ℝ) (L : Finset (Finset V)) :
    (E → ℝ) →ₗ[ℝ] (↥L ⊕ ↥((positiveEdges y)ᶜ) → ℝ) where
  toFun v := Sum.elim (fun A => cutRow G A.val ⬝ᵥ v) (fun e => v e.val)
  map_add' a b := by
    ext i
    cases i <;> simp [dotProduct_add]
  map_smul' a b := by
    ext i
    cases i <;> simp [dotProduct_smul]

theorem fractional_directions {y : E → ℝ} (hy : Fractional G y) :
    ∃ S : Submodule ℝ (E → ℝ),
      (positiveEdges y).card ≤ Module.finrank ℝ S + 2 * Fintype.card V ∧
      ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, Fractional G (fun e => y e + t * v e) := by
  obtain ⟨L, hl, hm⟩ := maximal_nested G y
  have hne (A) (ha : A ∈ L) : A.Nonempty := by
    have h := (hl.1 A ha).1
    exact card_pos.mp (by omega)
  have hlc := laminar_card L hne hl.2
  let f := activeMap G y L
  refine ⟨f.ker, ?_, ?_⟩
  · have h1 := f.finrank_range_add_finrank_ker
    have h2 := f.range.finrank_le
    rw [Module.finrank_pi] at h1
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Finset.card_compl] at h2
    have := card_le_univ (positiveEdges y)
    omega
  · intro v h
    have hv : f v = 0 := h
    have hzero (e) (he : y e = 0) : v e = 0 :=
      congrFun hv (Sum.inr ⟨e, by simp [positiveEdges, he]⟩)
    have hvl (B) (hb : B ∈ L) : cutRow G B ⬝ᵥ v = 0 :=
      congrFun hv (Sum.inl ⟨B,hb⟩)
    exact fractional_perturb G hy v hzero (annihilate_tight G hy L hl hm v hzero hvl)

end
end OAI.MatchingEntropy
