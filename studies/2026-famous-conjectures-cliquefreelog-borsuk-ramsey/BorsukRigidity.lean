import BorsukLabeling

/- The local topological input concerns one sphere at a time. The
   complementary triple condition is deduced by restricting a refinement
   to an orthogonal hyperplane and lifting faces back to that refinement. -/

namespace OAI.BorsukNine
open BorsukIncidence Finset

def OnSlice (a x : Vector4) : Prop := ‖x‖ = 1 ∧ (∑ j, a j * x j) = 0

def Realized (a : Vector4) (f : Vector4 → TenLabel → ℝ) (B : Block) : Prop :=
  ∃ x, OnSlice a x ∧ ∀ i ∈ B, 0 < f x i

structure PureLabels (a : Vector4) (k : ℕ) (P : Block) (f g : Vector4 → TenLabel → ℝ)
    (F : Finset Block) : Prop where
  global : a = 0 → OpenLabels g
  refine : ∀ x, OnSlice a x → ∀ i, 0 < g x i → 0 < f x i
  ne : F.Nonempty
  size : ∀ B ∈ F, B.card = k
  realized : ∀ B ∈ F, Realized a g B
  pure : ∀ B, Realized a g B → ∃ U ∈ F, B ⊆ U
  pairs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Realized a g {i,j}
  parity : ∀ t : Block, t.card + 1 = k → Even (F.filter (fun B => t ⊆ B)).card

/-- The needed instances of the single-sphere labeling statement. -/
def LabelRigidity : Prop :=
  ∀ (a : Vector4) (k : ℕ) (P : Block) (f : Vector4 → TenLabel → ℝ),
    (a = 0 ∧ k = 4 ∨ ‖a‖ = 1 ∧ k = 3) →
    P.card = k * (k + 1) / 2 → OpenLabels f →
    (∀ x, OnSlice a x → ∀ i, 0 < f x i → i ∈ P) →
    ∃ g F, PureLabels a k P f g F

private theorem two_extensions {a : Vector4} {k : ℕ} {P t : Block}
    {f g : Vector4 → TenLabel → ℝ} {F : Finset Block}
    (h : PureLabels a k P f g F) (ht : t.card + 1 = k) (hr : Realized a g t) :
    ∃ U ∈ F, ∃ V ∈ F, U ≠ V ∧ t ⊆ U ∧ t ⊆ V := by
  obtain ⟨U,hU,hsub⟩ := h.pure t hr
  let I := F.filter (fun B => t ⊆ B)
  have hu : U ∈ I := mem_filter.mpr ⟨hU,hsub⟩
  obtain ⟨m,hm⟩ := h.parity t ht
  change I.card = m + m at hm
  have hp := card_pos.mpr (show I.Nonempty from ⟨U,hu⟩)
  have hq : 0 < (I.erase U).card := by rw [card_erase_of_mem hu]; omega
  obtain ⟨V,hV⟩ := card_pos.mp hq
  obtain ⟨hne,hv⟩ := mem_erase.mp hV
  exact ⟨U,hU,V,(mem_filter.mp hv).1,hne.symm,hsub,(mem_filter.mp hv).2⟩

private theorem insert_extension {t U : Block} (h : t ⊆ U) (hc : t.card + 1 = U.card) :
    ∃ v, insert v t = U := by
  obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < U.card by omega)
  exact ⟨v,eq_of_subset_of_card_le (insert_subset hv h) (by rw [card_insert_of_notMem hn,hc])⟩

theorem facets_of_rigidity (h : LabelRigidity) : FacetExistence := by
  intro f hf
  obtain ⟨g,F,hF⟩ := h 0 4 univ f (.inl ⟨rfl,rfl⟩) (by decide) hf
    (fun _ _ i _ => mem_univ i)
  refine ⟨F,hF.ne,hF.size,?_,?_,?_⟩
  · intro S hS
    obtain ⟨u,hu,hg⟩ := hF.realized S hS
    exact ⟨u,hu.1,fun i hi => hF.refine u hu i (hg i hi)⟩
  · intro S hS t ht h3
    obtain ⟨u,hu,hg⟩ := hF.realized S hS
    obtain ⟨U,hU,V,hV,hne,htu,htv⟩ :=
      two_extensions (t := t) hF (by omega) ⟨u,hu,fun i hi => hg i (ht hi)⟩
    obtain ⟨x,hx⟩ := insert_extension htu (by rw [hF.size U hU,h3])
    obtain ⟨y,hy⟩ := insert_extension htv (by rw [hF.size V hV,h3])
    refine ⟨x,y,?_,hx.symm ▸ hU,hy.symm ▸ hV⟩
    intro he
    apply hne
    rw [← hx,← hy,he]
  · intro S hS x hx y hy hxy
    obtain ⟨a,ha,hg⟩ := hF.realized S hS
    have hOpen := hF.global rfl
    have hpal (z : Vector4) (hz : OnSlice a z) (i : TenLabel) (hi : 0 < g z i) :
        i ∈ Sᶜ :=
      mem_compl.mpr fun his => hOpen.2.2.2.2 a z ha.1 hz.1 hz.2 i (hg i his) hi
    have hsize : Sᶜ.card = 3 * (3+1) / 2 := by
      rw [card_compl, hF.size S hS]; decide
    obtain ⟨p,T,hT⟩ := h a 3 Sᶜ g (.inr ⟨ha.1,rfl⟩) hsize hOpen hpal
    obtain ⟨U,hU,V,hV,hne,hxU,hxV⟩ :=
      two_extensions (t := {x,y}) hT (by simp [hxy]) (hT.pairs x hx y hy hxy)
    have liftFace (B : Block) (hb : B ∈ T) (hsub : ({x,y} : Block) ⊆ B) :
        Outside F S x y B := by
      obtain ⟨z,hz,hp⟩ := hT.realized B hb
      have hpos (i : TenLabel) (hi : i ∈ B) := hT.refine z hz i (hp i hi)
      exact ⟨hT.size B hb,fun i hi => hpal z hz i (hpos i hi),hsub (by simp),hsub (by simp),
        hF.pure B ⟨z,⟨hz.1,by simp⟩,hpos⟩⟩
    exact ⟨U,V,hne,liftFace U hU hxU,liftFace V hV hxV⟩

theorem borsuk_of_rigidity (h : LabelRigidity) :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneSymmetric ∧
    Metric.diam projectorSet = Real.sqrt 2 ∧
    ¬ HasTenSmallCover :=
  borsuk_of_facets (facets_of_rigidity h)

end OAI.BorsukNine
