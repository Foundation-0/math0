import OAI.Glue

namespace OAI.MatchingEntropy

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype E] in
private lemma row_complement (G : LooplessGraph V E) (S : Finset V) :
    cutRow G Sᶜ = cutRow G S := by
  funext e
  simp [cutRow, not_iff_not]

private lemma tight_opposite (G : LooplessGraph V E) (x : E → ℝ)
    (hx : Fractional G x) {A : Finset V} (ha : Tight G x A) : Tight G x Aᶜ := by
  have heven : Fintype.card V % 2 ≠ 1 := by
    intro h
    have hs := hx.2.2 Finset.univ (by simpa using h)
    simp [dotProduct, cutRow] at hs
    exact one_pos.not_ge hs
  refine ⟨?_, by rw [row_complement, ha.2]⟩
  have had := Finset.card_add_card_compl A
  have ho := ha.1
  omega

private def liftShore (A : Finset V) (B : Finset (Option ↥A)) : Finset V :=
  Finset.univ.filter (fun v => collapseVertex A v ∈ B)

@[simp] private lemma mem_liftShore {A : Finset V} {B : Finset (Option ↥A)} {v : V} :
    v ∈ liftShore A B ↔ collapseVertex A v ∈ B := by
  simp [liftShore]

private lemma liftShore_card (A : Finset V) (B : Finset (Option ↥A)) (hn : none ∉ B) :
    (liftShore A B).card = B.card := by
  refine Finset.card_bij (fun v _ => collapseVertex A v)
    (fun _ hv => mem_liftShore.mp hv) ?_ ?_
  · intro a ha b _ hab
    cases h : collapseVertex A a with
    | none => exact (hn (h ▸ mem_liftShore.mp ha)).elim
    | some i =>
      exact (collapseVertex_some.mp h).trans
        (collapseVertex_some.mp (hab.symm.trans h)).symm
  · rintro (_ | i) hi
    · exact (hn hi).elim
    · have h : collapseVertex A i.val = some i := collapseVertex_some.mpr rfl
      exact ⟨i.val, mem_liftShore.mpr (h.symm ▸ hi), h⟩

/-- Edges omitted by contraction have both endpoints outside the shore.
They contribute zero to every lifted cut. -/
private lemma contracted_dot (G : LooplessGraph V E) (x : E → ℝ)
    (A : Finset V) (B : Finset (Option ↥A)) :
    cutRow (contract G A) B ⬝ᵥ (fun e => x e.val) = cutRow G (liftShore A B) ⬝ᵥ x := by
  calc
    _ = ∑ e : ↥(retained G A), cutRow G (liftShore A B) e.val * x e.val := by
      simp only [dotProduct, cutRow, contract, mem_liftShore]
      rfl
    _ = ∑ e ∈ retained G A, cutRow G (liftShore A B) e * x e :=
      Finset.sum_finset_coe (fun e => cutRow G (liftShore A B) e * x e) _
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro e _ he
      have h := mt (mem_retained G).mpr he
      have hl := collapseVertex_none.mpr (not_or.mp h).1
      have hr := collapseVertex_none.mpr (not_or.mp h).2
      simp [cutRow, hl, hr]

/-- On a tight shore the new vertex has degree one. The contracted order
is even, so each odd cut has an odd shore avoiding that vertex. -/
theorem contract_fractional (G : LooplessGraph V E) (x : E → ℝ)
    (hx : Fractional G x) (A : Finset V) (ha : Tight G x A) :
    Fractional (contract G A) (fun e => x e.val) := by
  refine ⟨fun e => hx.1 e.val, ?_, ?_⟩
  · intro i
    rw [contracted_dot]
    cases i with
    | none =>
      have he : liftShore A {none} = Aᶜ := by ext v; simp
      rw [he, row_complement, ha.2]
    | some a =>
      have he : liftShore A {some a} = {a.val} := by ext v; simp
      rw [he, hx.2.1]
  · have hl (B : Finset (Option ↥A)) (hB : B.card % 2 = 1) (hn : none ∉ B) :
        1 ≤ cutRow (contract G A) B ⬝ᵥ (fun e => x e.val) := by
      rw [contracted_dot]
      exact hx.2.2 _ (by rw [liftShore_card _ _ hn, hB])
    intro B hB
    by_cases hn : none ∈ B
    · have hc := Finset.card_add_card_compl B
      rw [Fintype.card_option, Fintype.card_coe] at hc
      have ho := ha.1
      rw [← row_complement (contract G A) B]
      exact hl _ (by omega) (by simp [hn])
    · exact hl B hB hn


theorem contract_cut (V' : Type u) (E' : Type v) [Fintype V'] [DecidableEq V']
    [Fintype E'] [DecidableEq E'] (H : LooplessGraph V' E') (x : E' → ℝ)
    (hx : Fractional H x)
    (ih : ∀ (W : Type u) (F : Type v) [Fintype W] [DecidableEq W] [Fintype F]
      [DecidableEq F] (K : LooplessGraph W F) (z : F → ℝ),
      Fintype.card W < Fintype.card V' → Fractional K z → z ∈ K.polytope)
    (A : Finset V') (ha : Tight H x A) (hA : 1 < A.card) (hB : 1 < Aᶜ.card) :
    x ∈ H.polytope := by
  have hsum := Finset.card_add_card_compl A
  apply glue_contract H x A
  · exact ih _ _ _ _ (by rw [Fintype.card_option, Fintype.card_coe]; omega)
      (contract_fractional H x hx A ha)
  · exact ih _ _ _ _ (by rw [Fintype.card_option, Fintype.card_coe]; omega)
      (contract_fractional H x hx Aᶜ (tight_opposite H x hx ha))

end OAI.MatchingEntropy
