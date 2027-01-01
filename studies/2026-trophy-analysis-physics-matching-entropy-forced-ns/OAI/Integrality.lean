import OAI.Cuts

/-!
# Matching polytope integrality outside the contraction step

A fractional point satisfies Tutte's condition on its positive support.
At an extreme point with no nontrivial tight odd cut, move a small distance
away from a supported matching. All active equations are preserved, so
extremality identifies the point with that matching.
-/

open Finset SimpleGraph Filter Topology

namespace OAI.MatchingEntropy
noncomputable section

universe u v
variable {V : Type u} {E : Type v} {C : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype C] (G : LooplessGraph V E)

private def supportGraph (y : E → ℝ) : SimpleGraph V where
  Adj a b := ∃ e, 0 < y e ∧
    ((G.left e = a ∧ G.right e = b) ∨ (G.left e = b ∧ G.right e = a))
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  loopless := by
    constructor
    rintro a ⟨e, _, h⟩
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> exact G.loopless e (hl.trans hr.symm)

omit [Fintype V] in
private lemma odd_family_bound {y : E → ℝ} (hy : Fractional G y) (s : Finset V)
    (A : C → Finset V)
    (hodd : ∀ c, (A c).card % 2 = 1)
    (hd : ∀ c, ∀ v ∈ A c, v ∉ s)
    (hu : ∀ c c', ∀ v ∈ A c, v ∈ A c' → c = c')
    (hclose : ∀ c, ∀ v ∈ A c, ∀ w, w ∉ s → (supportGraph G y).Adj v w → w ∈ A c) :
    Fintype.card C ≤ s.card := by
  classical
  have edge (e : E) :
      ∑ c, cutRow G (A c) e * y e ≤ ∑ v ∈ s, cutRow G {v} e * y e := by
    have hn (v : V) (_ : v ∈ s) : 0 ≤ cutRow G {v} e * y e := by
      apply mul_nonneg _ (hy.1 e)
      unfold cutRow
      split <;> norm_num
    rcases (hy.1 e).eq_or_lt with he | he
    · simp [← he]
    have hadj : (supportGraph G y).Adj (G.left e) (G.right e) :=
      ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    by_cases hx : ∃ c, ¬ (G.left e ∈ A c ↔ G.right e ∈ A c)
    · obtain ⟨c, hc⟩ := hx
      rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
      · rw [cutRow, ite_eq_right hc, one_mul]
        by_cases hl : G.left e ∈ A c
        · have hs : G.right e ∈ s := by
            by_contra h
            exact hc (iff_of_true hl (hclose _ _ hl _ h hadj))
          simpa [cutRow, G.loopless e] using Finset.single_le_sum hn hs
        · have hr : G.right e ∈ A c := by tauto
          have hs : G.left e ∈ s := by
            by_contra h
            exact hl (hclose _ _ hr _ h hadj.symm)
          simpa [cutRow, (G.loopless e).symm] using Finset.single_le_sum hn hs
      · intro b _ hb
        have hiff : G.left e ∈ A b ↔ G.right e ∈ A b := by
          by_cases hl : G.left e ∈ A c
          · have hs : G.right e ∈ s := by
              by_contra h
              exact hc (iff_of_true hl (hclose _ _ hl _ h hadj))
            exact iff_of_false (fun h => hb (hu _ _ _ h hl)) (fun h => hd _ _ h hs)
          · have hr : G.right e ∈ A c := by tauto
            have hs : G.left e ∈ s := by
              by_contra h
              exact hl (hclose _ _ hr _ h hadj.symm)
            exact iff_of_false (fun h => hd _ _ h hs) (fun h => hb (hu _ _ _ h hr))
        rw [cutRow, ite_eq_left hiff, zero_mul]
    · push Not at hx
      have hz (c : C) : cutRow G (A c) e = 0 := ite_eq_left (hx c)
      simp only [hz, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg hn
  have hl : (Fintype.card C : ℝ) ≤ ∑ c, cutRow G (A c) ⬝ᵥ y := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun c _ => hy.2.2 (A c) (hodd c)
  have hr : (∑ v ∈ s, cutRow G {v} ⬝ᵥ y) = (s.card : ℝ) := by simp [hy.2.1]
  have h := Finset.sum_le_sum (s := Finset.univ) fun e _ => edge e
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := s)] at h
  exact_mod_cast (hl.trans h).trans_eq hr

private lemma support_tutte {y : E → ℝ} (hy : Fractional G y) :
    ∃ M : (supportGraph G y).Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u
  let H := (⊤ : (supportGraph G y).Subgraph).deleteVerts u
  let C := H.coe.oddComponents
  let A : C → Finset V := fun c => (Subtype.val '' c.val.supp).toFinset
  have hodd (c : C) : (A c).card % 2 = 1 := by
    dsimp only [A]
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Nat.odd_iff.mp c.property
  have hd (c : C) (v) (hv : v ∈ A c) : v ∉ u.toFinset := by
    obtain ⟨x, _, rfl⟩ := Set.mem_toFinset.mp hv
    exact fun h => x.property.2 (Set.mem_toFinset.mp h)
  have hu (c d : C) (v) (hv : v ∈ A c) (hv' : v ∈ A d) : c = d := by
    obtain ⟨x, hx, rfl⟩ := Set.mem_toFinset.mp hv
    obtain ⟨z, hz, hzx⟩ := Set.mem_toFinset.mp hv'
    have : z = x := Subtype.ext hzx
    subst z
    exact Subtype.ext (((c.val.mem_supp_iff x).mp hx).symm.trans ((d.val.mem_supp_iff x).mp hz))
  have hclose (c : C) (v) (hv : v ∈ A c) (w) (hw : w ∉ u.toFinset)
      (hadj : (supportGraph G y).Adj v w) : w ∈ A c := by
    have hwn : w ∉ u := fun h => hw (Set.mem_toFinset.mpr h)
    have hvn : v ∉ u := fun h => hd c v hv (Set.mem_toFinset.mpr h)
    have ha : H.Adj v w := Subgraph.deleteVerts_adj.mpr
      ⟨by trivial, hvn, by trivial, hwn, Subgraph.top_adj.mpr hadj⟩
    have hp : v ∈ Subtype.val '' c.val.supp := Set.mem_toFinset.mp hv
    have hq : w ∈ Subtype.val '' c.val.supp := ConnectedComponent.mem_coe_supp_of_adj
      hp ⟨by trivial, hwn⟩ ha
    exact Set.mem_toFinset.mpr hq
  have h := odd_family_bound G hy u.toFinset A hodd hd hu hclose
  change ¬ u.ncard < C.ncard
  rw [not_lt, Set.ncard_eq_toFinset_card' u, Set.ncard_eq_toFinset_card' C, Set.toFinset_card C]
  exact h

variable [DecidableEq E]

/-- Tutte's condition supplies the pairs. Choosing a label for each
unordered pair lifts the resulting matching to the multigraph. -/
theorem fractional_supported {y : E → ℝ} (hy : Fractional G y) :
    ∃ M : G.Matching, ∀ e ∈ M.val, 0 < y e := by
  classical
  obtain ⟨M, hM⟩ := support_tutte G hy
  let P := {s : Finset V // ∃ e, 0 < y e ∧ ({G.left e, G.right e} : Finset V) = s}
  let pick : P → E := fun s => Classical.choose s.property
  have hp (s : P) : 0 < y (pick s) ∧ ({G.left (pick s), G.right (pick s)} : Finset V) = s.val :=
    Classical.choose_spec s.property
  have hpair (a b : V) (h : M.Adj a b) :
      ∃ e, 0 < y e ∧ ({G.left e, G.right e} : Finset V) = {a,b} := by
    obtain ⟨e, he, hor⟩ := h.adj_sub
    refine ⟨e, he, ?_⟩
    rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
    · rw [hl, hr, Finset.pair_comm]
  let pair : ∀ a b, M.Adj a b → P := fun a b h => ⟨{a,b}, hpair a b h⟩
  let N := Finset.univ.filter (fun e => ∃ a b, ∃ h : M.Adj a b, pick (pair a b h) = e)
  have hinc (a b) (h : M.Adj a b) (v : V) :
      G.Incident v (pick (pair a b h)) ↔ v = a ∨ v = b := by
    have he : v ∈ ({G.left (pick (pair a b h)), G.right (pick (pair a b h))} : Finset V) ↔
        v ∈ ({a,b} : Finset V) := by rw [(hp (pair a b h)).2]
    simpa [LooplessGraph.Incident, eq_comm] using he
  have hN : G.IsPerfectMatching N := by
    intro v
    obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.mp hM v
    refine ⟨pick (pair v w hw), ⟨Finset.mem_filter.mpr ⟨mem_univ _, v, w, hw, rfl⟩,
      (hinc v w hw v).mpr (Or.inl rfl)⟩, ?_⟩
    rintro e ⟨he, hv⟩
    obtain ⟨a, b, hab, rfl⟩ := (Finset.mem_filter.mp he).2
    apply congrArg pick
    apply Subtype.ext
    change ({a, b} : Finset V) = {v, w}
    rcases (hinc a b hab v).mp hv with ha | hb
    · subst a
      rw [hu _ hab]
    · subst b
      rw [hu _ hab.symm, Finset.pair_comm]
  refine ⟨⟨N, hN⟩, ?_⟩
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := (Finset.mem_filter.mp he).2
  exact (hp _).1

omit [Fintype V] in
private lemma singleton_degree (M : G.Matching) (i : V) :
    cutRow G {i} ⬝ᵥ G.indicator M = 1 := by
  classical
  have cut (e : E) : cutRow G {i} e = if G.Incident i e then 1 else 0 := by
    have hne := G.loopless e
    simp only [cutRow, mem_singleton, LooplessGraph.Incident]
    grind
  obtain ⟨e, ⟨he, hei⟩, hu⟩ := M.property i
  unfold dotProduct
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp [cut, hei, LooplessGraph.indicator, he]
  · intro f _ hf
    by_cases hi : G.Incident i f
    · have hn : f ∉ M.val := fun h => hf (hu f ⟨h, hi⟩)
      simp [LooplessGraph.indicator, hn]
    · simp [cut, hi]

omit [DecidableEq E] in
private lemma small_tight_row {y : E → ℝ} {A : Finset V} (ht : Tight G y A)
    (h : A.card ≤ 1 ∨ Aᶜ.card ≤ 1) : ∃ i : V, cutRow G A = cutRow G {i} := by
  rcases h with h | h
  · have hodd := ht.1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    exact ⟨i, rfl⟩
  · have hz : Aᶜ.card ≠ 0 := by
      intro he
      have heq := (Finset.compl_eq_empty_iff A).mp (Finset.card_eq_zero.mp he)
      have he' := ht.2
      simp [heq, cutRow, dotProduct] at he'
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show Aᶜ.card = 1 by omega)
    refine ⟨i, ?_⟩
    rw [← hi]
    funext e
    simp [cutRow]
    grind

omit [Fintype V] [DecidableEq E] in
private lemma compact_fractional : IsCompact {x | Fractional G x} := by
  refine (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have hc (A : Finset V) : Continuous (fun x : E → ℝ => cutRow G A ⬝ᵥ x) :=
      continuous_const.dotProduct continuous_id
    unfold Fractional
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun e =>
      isClosed_le continuous_const (continuous_apply e)) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_eq (hc {i}) continuous_const
    · exact isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le continuous_const (hc A)
  · intro y hy
    refine ⟨hy.1, ?_⟩
    intro e
    let A : Finset V := {G.left e}
    have hh : cutRow G A e = 1 := by simp [A, cutRow, (G.loopless e).symm]
    have hn (f : E) (_ : f ∈ Finset.univ) : 0 ≤ cutRow G A f * y f := by
      apply mul_nonneg _ (hy.1 f)
      unfold cutRow
      split <;> norm_num
    have h := (Finset.single_le_sum hn (mem_univ e)).trans_eq (hy.2.1 (G.left e))
    rw [hh, one_mul] at h
    exact h

omit [Fintype V] [DecidableEq E] in
private lemma convex_fractional : Convex ℝ {x | Fractional G x} := by
  intro x hx y hy a b ha hb hab
  change Fractional G x at hx
  change Fractional G y at hy
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), ?_, ?_⟩
  · intro i
    simp only [dotProduct_add, dotProduct_smul, hx.2.1, hy.2.1, smul_eq_mul, mul_one, hab]
  · intro A hA
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hx.2.2 A hA) ha,
      mul_le_mul_of_nonneg_left (hy.2.2 A hA) hb]

private lemma supported_perturbation {y : E → ℝ} (hy : Fractional G y)
    (hsmall : ∀ A, Tight G y A → A.card ≤ 1 ∨ Aᶜ.card ≤ 1)
    (M : G.Matching) (hs : ∀ e ∈ M.val, 0 < y e) :
    ∀ᶠ t : ℝ in 𝓝 0, Fractional G (y + t • (G.indicator M - y)) := by
  let f := fun t : ℝ => y + t • (G.indicator M - y)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hz : f 0 = y := by simp [f]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ f t e := by
    apply eventually_all.mpr
    intro e
    rcases (hy.1 e).eq_or_lt with he | he
    · have hn : e ∉ M.val := fun h => (hs e h).ne he
      exact Eventually.of_forall fun t => by simp [f, LooplessGraph.indicator, hn, ← he]
    · have hp : 0 < f 0 e := by rwa [hz]
      exact (((continuous_apply e).comp hf).continuousAt.eventually
        (Ioi_mem_nhds hp)).mono fun _ h => le_of_lt h
  have hd (t : ℝ) (v : V) : cutRow G {v} ⬝ᵥ f t = 1 := by
    simp [f, dotProduct_add, dotProduct_smul, dotProduct_sub, singleton_degree G M, hy.2.1]
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ A : Finset V, A.card % 2 = 1 →
      1 ≤ cutRow G A ⬝ᵥ f t := by
    apply eventually_all.mpr
    intro A
    by_cases ho : A.card % 2 = 1
    · rcases (hy.2.2 A ho).eq_or_lt with he | he
      · have ht : Tight G y A := ⟨ho, he.symm⟩
        obtain ⟨v, hv⟩ := small_tight_row G ht (hsmall A ht)
        exact Eventually.of_forall fun t _ => by rw [hv, hd]
      · have hg : Continuous (fun t => cutRow G A ⬝ᵥ f t) := continuous_const.dotProduct hf
        have hp : 1 < cutRow G A ⬝ᵥ f 0 := by rwa [hz]
        exact (hg.continuousAt.eventually (Ioi_mem_nhds hp)).mono fun _ h _ => le_of_lt h
    · exact Eventually.of_forall fun _ h => False.elim (ho h)
  filter_upwards [hn, hc] with t ht ht' using ⟨ht, hd t, ht'⟩

/-- In the absence of a nontrivial tight odd cut, the extreme point
must be the incidence vector of a matching of the support graph. -/
theorem integral_extreme_of_small {y : E → ℝ}
    (hy : y ∈ Set.extremePoints ℝ {x | Fractional G x})
    (hsmall : ∀ A, Tight G y A → A.card ≤ 1 ∨ Aᶜ.card ≤ 1) :
    y ∈ G.polytope := by
  obtain ⟨M, hs⟩ := fractional_supported G hy.1
  let d := G.indicator M - y
  have h := supported_perturbation G hy.1 hsmall M hs
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((h.and (hneg.eventually h)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
  have he : y + t • d = y := by
    refine hy.2 (x₁ := y + t • d) h₁ (x₂ := y + (-t) • d) h₂
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : t • d = 0 := add_left_cancel (he.trans (add_zero y).symm)
  have hm : G.indicator M = y :=
    sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (show 0 < t from ht).ne')
  exact subset_convexHull ℝ _ ⟨M, hm⟩

/-- Strong induction on the vertex count. The hypothesis packages just
the step of contracting both sides of a nontrivial tight odd cut. -/
theorem integral_of_contract
    (contract : ∀ (V' : Type u) (E' : Type v) [Fintype V'] [DecidableEq V']
      [Fintype E'] [DecidableEq E'] (H : LooplessGraph V' E') (x : E' → ℝ),
      Fractional H x →
      (∀ (W : Type u) (F : Type v) [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
        (K : LooplessGraph W F) (z : F → ℝ), Fintype.card W < Fintype.card V' →
          Fractional K z → z ∈ K.polytope) →
      ∀ A : Finset V', Tight H x A → 1 < A.card → 1 < Aᶜ.card → x ∈ H.polytope)
    (y : E → ℝ) (hy : Fractional G y) : y ∈ G.polytope := by
  have hall : ∀ (n : ℕ) (W : Type u) (F : Type v) [Fintype W] [DecidableEq W] [Fintype F]
      [DecidableEq F] (K : LooplessGraph W F) (z : F → ℝ) , Fintype.card W = n →
      Fractional K z → z ∈ K.polytope := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W F _ _ _ _ K z hn hz
      have he : Set.extremePoints ℝ {x | Fractional K x} ⊆ K.polytope := by
        intro x hx
        by_cases hs : ∀ A, Tight K x A → A.card ≤ 1 ∨ Aᶜ.card ≤ 1
        · exact integral_extreme_of_small K hx hs
        push Not at hs
        obtain ⟨A, hA, ha, hb⟩ := hs
        refine contract W F K x hx.1 ?_ A hA ha hb
        intro U D _ _ _ _ J w hlt hw
        exact ih _ (hlt.trans_eq hn) U D J w rfl hw
      have hp : IsClosed K.polytope :=
        ((Set.finite_range K.indicator).isCompact_convexHull ℝ).isClosed
      have hsub := closure_minimal (convexHull_min he (convex_convexHull ℝ _)) hp
      rw [closure_convexHull_extremePoints (compact_fractional K) (convex_fractional K)] at hsub
      exact hsub hz
  exact hall _ V E G y rfl hy

end
end OAI.MatchingEntropy
