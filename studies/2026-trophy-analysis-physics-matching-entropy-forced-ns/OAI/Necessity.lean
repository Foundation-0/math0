import OAI.Cuts

/-! Counting incident ends of an edge on an odd shore. -/

open Finset
namespace OAI.MatchingEntropy
noncomputable section

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : LooplessGraph V E)

omit [Fintype E] [DecidableEq E] in
private lemma ends (i : V) (e : E) :
    cutRow G {i} e = (if G.left e = i then (1 : ℝ) else 0) +
      (if G.right e = i then (1 : ℝ) else 0) := by
  by_cases h : G.left e = i
  · have hn : G.right e ≠ i := fun h' => G.loopless e (h.trans h'.symm)
    simp [cutRow, h, hn]
  · by_cases h' : G.right e = i <;> simp [cutRow, h, h']

lemma matching_degree (M : G.Matching) (i : V) : cutRow G {i} ⬝ᵥ G.indicator M = 1 := by
  obtain ⟨e, ⟨he, hi⟩, hu⟩ := M.property i
  unfold dotProduct
  rw [sum_eq_single e]
  · rw [ends, LooplessGraph.indicator, ite_eq_left he, mul_one]
    rcases hi with h | h
    · have hn : G.right e ≠ i := fun h' => G.loopless e (h.trans h'.symm)
      simp [h, hn]
    · have hn : G.left e ≠ i := fun h' => G.loopless e (h'.trans h.symm)
      simp [h, hn]
  · intro j _ hj
    by_cases h : j ∈ M.val
    · have hn : ¬ G.Incident i j := fun h' => hj (hu j ⟨h,h'⟩)
      simp only [LooplessGraph.Incident, not_or] at hn
      simp [ends, hn.1, hn.2]
    · simp [LooplessGraph.indicator, h]
  · simp

lemma matching_odd_cut (M : G.Matching) (A : Finset V) (ha : A.card % 2 = 1) :
    1 ≤ cutRow G A ⬝ᵥ G.indicator M := by
  by_contra! hn
  have hstay (e) (he : e ∈ M.val) : G.left e ∈ A ↔ G.right e ∈ A := by
    by_contra h
    have hi : cutRow G A e * G.indicator M e ≤ cutRow G A ⬝ᵥ G.indicator M := by
      refine single_le_sum (s := univ) (f := fun j => cutRow G A j * G.indicator M j)
        (fun j _ => ?_) (mem_univ e)
      unfold cutRow LooplessGraph.indicator
      split_ifs <;> norm_num
    simp [cutRow, h, LooplessGraph.indicator, he] at hi
    exact hn.not_ge hi
  let S := M.val.filter (fun e => G.left e ∈ A)
  have hc : (A.card : ℝ) = 2 * (S.card : ℝ) := by
    calc
      _ = ∑ i ∈ A, cutRow G {i} ⬝ᵥ G.indicator M := by simp [matching_degree]
      _ = ∑ e, (∑ i ∈ A, cutRow G {i} e) * G.indicator M e := by
        unfold dotProduct
        rw [Finset.sum_comm]
        simp only [sum_mul]
      _ = ∑ e : E, if e ∈ S then (2 : ℝ) else 0 := by
        refine sum_congr rfl fun e _ => ?_
        simp only [ends, sum_add_distrib, sum_ite_eq]
        by_cases he : e ∈ M.val
        · by_cases hl : G.left e ∈ A
          · simp [S, he, hl, (hstay e he).mp hl, LooplessGraph.indicator]
            norm_num
          · have hr := mt (hstay e he).mpr hl
            simp [S, he, hl, hr, LooplessGraph.indicator]
        · simp [S, he, LooplessGraph.indicator]
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
  have hnat : A.card = 2 * S.card := by exact_mod_cast hc
  omega

theorem fractional_of_mem {y : E → ℝ} (hy : y ∈ G.polytope) : Fractional G y := by
  obtain ⟨p, ⟨h0, h1⟩, rfl⟩ := feasible_of_polytope G hy
  have hsum (A : Finset V) : cutRow G A ⬝ᵥ G.mean p =
      ∑ M, p M * (cutRow G A ⬝ᵥ G.indicator M) := by
    simp only [dotProduct, LooplessGraph.mean, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun M _ => sum_congr rfl fun e _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro e
    refine sum_nonneg fun M _ => mul_nonneg (h0 M) ?_
    unfold LooplessGraph.indicator
    split <;> norm_num
  · intro i
    simp only [hsum, matching_degree, mul_one, h1]
  · intro A ha
    rw [hsum]
    exact h1.ge.trans (sum_le_sum fun M _ =>
      le_mul_of_one_le_right (h0 M) (matching_odd_cut G M A ha))

end
end OAI.MatchingEntropy
