import Mathlib

/- The definition of averageDegree is from openai/math, CliqueFreeLog.lean:7-9.
   Independent reduction for the logarithmic independence bound.
   The local estimate used below is an explicit hypothesis. -/

namespace OAI
namespace CliqueFreeLog

noncomputable def averageDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

/-- At least half the vertices have degree at most twice the average. -/
theorem half_low_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 2 ≤ averageDegree G) :
    ∃ S : Finset V, (Fintype.card V : ℝ) ≤ 2 * S.card ∧
      ∀ v ∈ S, (G.degree v : ℝ) ≤ 2 * averageDegree G := by
  classical
  let d := averageDegree G
  have hd0 : 0 < d := by change 2 ≤ d at hd; linarith
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    intro h
    norm_num [averageDegree, h] at hd
  have hsum : ∑ v, (G.degree v : ℝ) = d * (Fintype.card V : ℝ) := by
    unfold d averageDegree
    rw [div_mul_cancel₀ _ hn, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    congr 4
    exact Subsingleton.elim _ _
  let p := fun v => (G.degree v : ℝ) ≤ 2 * d
  let S := Finset.univ.filter p
  let B := Finset.univ.filter (fun v => ¬ p v)
  refine ⟨S, ?_, fun _ hv => (Finset.mem_filter.mp hv).2⟩
  have hc : (S.card : ℝ) + B.card = Fintype.card V := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ) p).trans
      Finset.card_univ
  have hB : (B.card : ℝ) * (2 * d) ≤ d * Fintype.card V := by
    calc
      _ = ∑ _v ∈ B, 2 * d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, (G.degree v : ℝ) := Finset.sum_le_sum fun v hv =>
        (lt_of_not_ge (Finset.mem_filter.mp hv).2).le
      _ ≤ ∑ v, (G.degree v : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ = _ := hsum
  apply le_of_mul_le_mul_left _ hd0
  linarith [congrArg (fun t : ℝ => 2 * d * t) hc]

theorem induced_indep_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  have h : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext x y
    simp [SimpleGraph.compl_adj, Subtype.val_inj]
  rw [← SimpleGraph.cliqueNum_compl, h, ← SimpleGraph.cliqueNum_compl (G := G)]
  exact SimpleGraph.cliqueNum_induce_le S

/-- Here Δ is a real upper bound on each degree, also for graphs of small order. -/
def BoundedDegreeEstimate (r : ℕ) (b : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree r → ∀ Δ : ℝ, 3 ≤ Δ → (∀ v, (G.degree v : ℝ) ≤ Δ) →
    b * (Fintype.card V : ℝ) * Real.log Δ / Δ ≤ (G.indepNum : ℝ)

/-- Uniformity is preserved. A bounded-degree constant b gives b / 4
    for average degree, including the endpoint of average degree two. -/
theorem average_of_bounded_degree (r : ℕ) (b : ℝ) (hb : 0 < b)
    (h : BoundedDegreeEstimate r b) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
      b / 4 * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
        (G.indepNum : ℝ) := by
  classical
  intro V _ G hfree hd
  let d := averageDegree G
  have hd0 : 0 < d := by change 2 ≤ d at hd; linarith
  obtain ⟨S, hsize, hdeg⟩ := half_low_degree G hd
  let A := (S : Set V)
  let H := G.induce A
  let f := SimpleGraph.Embedding.induce (G := G) A
  have hf : H.CliqueFree r := hfree.comap f.isContained
  have hΔ (v : A) : (H.degree v : ℝ) ≤ 2 * d := by
    have hc : H.degree v ≤ G.degree v.val := f.toCopy.degree_le v
    exact (Nat.cast_le.mpr hc).trans (hdeg _ v.property)
  have hi := h H hf (2 * d) (by change 2 ≤ d at hd; linarith) hΔ
  have hc : Fintype.card A = S.card := Fintype.card_coe S
  rw [hc] at hi
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by change 2 ≤ d at hd; linarith)
  have hl := Real.log_le_log hd0 (show d ≤ 2 * d by linarith)
  calc
    _ = b * ((Fintype.card V : ℝ) / 2) * Real.log d / (2 * d) := by unfold d; ring
    _ ≤ b * S.card * Real.log (2 * d) / (2 * d) := by
      have hhalf : (Fintype.card V : ℝ) / 2 ≤ S.card := by linarith
      gcongr
    _ ≤ (H.indepNum : ℝ) := hi
    _ ≤ (G.indepNum : ℝ) := Nat.cast_le.mpr (induced_indep_le G A)


/-- The induced graph outside the closed neighborhood has independence
    number strictly smaller, since the center can be inserted. -/
def survivors {V : Type} (G : SimpleGraph V) (v : V) : Set V :=
  {x | v ≠ x ∧ ¬G.Adj v x}

theorem prune_indep {V : Type} [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce (survivors G v)).indepNum + 1 ≤ G.indepNum := by
  classical
  let A := survivors G v
  have h : (G.induce A)ᶜ = Gᶜ.induce A := by
    ext x y
    simp [SimpleGraph.compl_adj, Subtype.val_inj]
  rw [← SimpleGraph.cliqueNum_compl, h, ← SimpleGraph.cliqueNum_compl (G := G)]
  obtain ⟨t, ht⟩ := (Gᶜ.induce A).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_induce_iff] at ht
  let T := t.map (Function.Embedding.subtype (fun x => x ∈ A))
  have ha (x : V) (hx : x ∈ T) : Gᶜ.Adj v x := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hn : v ∉ T := fun hv => (ha v hv).ne rfl
  have hi : Gᶜ.IsClique (↑(insert v T : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact ht.isClique.insert fun x hx _ => ha x hx
  have hc := hi.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hn, show T.card = _ from ht.card_eq] at hc
  exact hc

/-- The edge term uses both orientations. -/
noncomputable def potential {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) : ℝ :=
  (∑ v, (w v - w v * Real.log (w v))) -
    (∑ v, w v * ∑ x ∈ G.neighborFinset v, w x) / 2

theorem cube_max {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w ∈ Set.Icc (0 : V → ℝ) 1, IsMaxOn (potential G) (Set.Icc 0 1) w := by
  have hc : Continuous (potential G) := by
    unfold potential
    apply Continuous.sub
    · apply continuous_finsetSum
      intro v _
      exact (continuous_apply v).sub (Real.continuous_mul_log.comp (continuous_apply v))
    · fun_prop
  exact isCompact_Icc.exists_isMaxOn ⟨(0 : V → ℝ), le_rfl, zero_le_one⟩ hc.continuousOn

private theorem trial_scalar (Δ : ℝ) (hΔ : 3 ≤ Δ) :
    let p := Real.log Δ / (2 * Δ)
    0 < p ∧ p ≤ 1 ∧
      Real.log Δ ^ 2 / (8 * Δ) ≤ p - p * Real.log p - p * (Δ * p) / 2 := by
  have hd : 0 < Δ := by linarith
  have hl : 0 < Real.log Δ := Real.log_pos (by linarith)
  let p := Real.log Δ / (2 * Δ)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨hp, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_le_sub_one_of_pos hd]
  · have hpd : Δ * p = Real.log Δ / 2 := by unfold p; field_simp
    have hm := Real.log_le_sub_one_of_pos (mul_pos hd hp)
    rw [Real.log_mul hd.ne' hp.ne', hpd] at hm
    have he : Real.log Δ ^ 2 / (8 * Δ) = p * (Real.log Δ / 4) := by
      unfold p
      field_simp
      norm_num
    change _ ≤ p - p * Real.log p - p * (Δ * p) / 2
    rw [hpd, he]
    nlinarith [mul_le_mul_of_nonneg_left hm hp.le]

theorem trial_lower {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℝ) (hΔ : 3 ≤ Δ) (hd : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ∃ w ∈ Set.Icc (0 : V → ℝ) 1,
      Fintype.card V * (Real.log Δ ^ 2 / (8 * Δ)) ≤ potential G w := by
  let p := Real.log Δ / (2 * Δ)
  obtain ⟨hp, hp1, hl⟩ := trial_scalar Δ hΔ
  refine ⟨fun _ => p, ⟨fun _ => hp.le, fun _ => hp1⟩, ?_⟩
  unfold potential
  have hb : (∑ v, p * ∑ _x ∈ G.neighborFinset v, p) ≤ ∑ _v : V, p * (Δ * p) := by
    apply Finset.sum_le_sum
    intro v _
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd v) hp.le) hp.le
  apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)) _)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  convert mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) using 1
  unfold p
  ring

open scoped Classical in
/-- Explicit remaining local hypothesis. Its conclusion is an upper
    bound on the loss at one deletion for a cube maximizer. -/
def PruningEstimate (r : ℕ) (D : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree r → ∀ Δ : ℝ, 3 ≤ Δ → (∀ v, (G.degree v : ℝ) ≤ Δ) →
    ∀ w ∈ Set.Icc (0 : V → ℝ) 1, IsMaxOn (potential G) (Set.Icc 0 1) w →
    ∃ v, potential G w ≤
      potential (G.induce (survivors G v)) (fun x => w x.val) + D * Real.log Δ

private theorem potential_bound (r : ℕ) (D : ℝ) (hD : 0 < D) (h : PruningEstimate r D)
    (Δ : ℝ) (hΔ : 3 ≤ Δ) (k : ℕ) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.indepNum ≤ k → G.CliqueFree r → (∀ v, (G.degree v : ℝ) ≤ Δ) →
    ∀ w ∈ Set.Icc (0 : V → ℝ) 1, potential G w ≤ G.indepNum * (D * Real.log Δ) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ G _ hk hf hd q hq
    cases isEmpty_or_nonempty V with
    | inl he =>
      have hl := Real.log_pos (show 1 < Δ by linarith)
      simp only [potential, Finset.univ_eq_empty, Finset.sum_empty, zero_div, sub_zero]
      positivity
    | inr hn =>
      obtain ⟨w, hw, hm⟩ := cube_max G
      obtain ⟨v, hv⟩ := h G hf Δ hΔ hd w hw hm
      let A := survivors G v
      let H := G.induce A
      let f := SimpleGraph.Embedding.induce (G := G) A
      have hf' : H.CliqueFree r := hf.comap f.isContained
      have hd' (x : A) : (H.degree x : ℝ) ≤ Δ := by
        have hdeg : H.degree x ≤ G.degree x.val := f.toCopy.degree_le x
        exact (Nat.cast_le.mpr hdeg).trans (hd x.val)
      have hp : H.indepNum + 1 ≤ G.indepNum := prune_indep G v
      have hlt : H.indepNum < k := lt_of_lt_of_le hp hk
      have hi := ih H.indepNum hlt H le_rfl hf' hd' (fun x => w x.val)
        ⟨fun x => hw.1 x.val, fun x => hw.2 x.val⟩
      have hl := Real.log_pos (show 1 < Δ by linarith)
      have hc : (H.indepNum : ℝ) + 1 ≤ G.indepNum := by exact_mod_cast hp
      calc
        _ ≤ potential G w := hm hq
        _ ≤ _ := hv
        _ ≤ H.indepNum * (D * Real.log Δ) + D * Real.log Δ := add_le_add_left hi _
        _ = (H.indepNum + 1 : ℝ) * (D * Real.log Δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-- Pruning at a cube maximizer suffices at every maximum degree. -/
theorem bounded_of_pruning (r : ℕ) (D : ℝ) (hD : 0 < D) (h : PruningEstimate r D) :
    BoundedDegreeEstimate r (1 / (8 * D)) := by
  intro V _ G _ hf Δ hΔ hd
  obtain ⟨w, hw, hl⟩ := trial_lower G Δ hΔ hd
  have hu := potential_bound r D hD h Δ hΔ G.indepNum G le_rfl hf hd w hw
  have hp : 0 < Δ := by linarith
  have hlog := Real.log_pos (show 1 < Δ by linarith)
  apply le_of_mul_le_mul_right _ (mul_pos hD hlog)
  convert hl.trans hu using 1
  field_simp

/-- The statement at CliqueFreeLog.lean:11-16 follows from one
    uniform local estimate, with constant 1 / (32 * D). -/
theorem average_of_pruning (r : ℕ) (D : ℝ) (hD : 0 < D) (h : PruningEstimate r D) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
  exact ⟨1 / (8 * D) / 4, by positivity, average_of_bounded_degree r _
    (by positivity) (bounded_of_pruning r D hD h)⟩

end CliqueFreeLog
end OAI
