import Mathlib

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatchingEntropy

/-- Nonnegative real weights with total mass one. -/
def probabilitySimplex (Index : Type*) [Fintype Index] : Set (Index → ℝ) :=
  {weights | (∀ index, 0 ≤ weights index) ∧ ∑ index, weights index = 1}

structure LooplessGraph (V E : Type*) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace LooplessGraph

def Incident (G : LooplessGraph V E) (v : V) (e : E) : Prop :=
  G.left e = v ∨ G.right e = v

def IsPerfectMatching (G : LooplessGraph V E) (M : Finset E) : Prop :=
  ∀ v, ∃! e, e ∈ M ∧ G.Incident v e

abbrev Matching (G : LooplessGraph V E) := {M : Finset E // G.IsPerfectMatching M}

instance matchingFintype (G : LooplessGraph V E) : Fintype G.Matching :=
  Fintype.ofFinite _

def indicator (G : LooplessGraph V E) (M : G.Matching) (e : E) : ℝ :=
  if e ∈ M.val then 1 else 0

def polytope (G : LooplessGraph V E) : Set (E → ℝ) :=
  convexHull ℝ (Set.range G.indicator)

def mean (G : LooplessGraph V E) (p : G.Matching → ℝ) (e : E) : ℝ :=
  ∑ M, p M * G.indicator M e

def feasibleLaws (G : LooplessGraph V E) (y : E → ℝ) : Set (G.Matching → ℝ) :=
  {p | p ∈ probabilitySimplex G.Matching ∧ G.mean p = y}

end LooplessGraph

def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

def marginalEntropy (y : E → ℝ) : ℝ := entropy y

def maxMatchingEntropy (G : LooplessGraph V E) (y : E → ℝ) : ℝ :=
  sSup (entropy '' G.feasibleLaws y)

omit [Fintype V] [DecidableEq V] in
/-- A convex combination can be expanded by zeros to the whole matching type. -/
lemma feasible_of_polytope (G : LooplessGraph V E) {y : E → ℝ}
    (hy : y ∈ G.polytope) : (G.feasibleLaws y).Nonempty := by
  classical
  rw [LooplessGraph.polytope, convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hw1, hw2⟩ := hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hw2
  refine ⟨fun M => if M ∈ s then w M else 0, ⟨?_, ?_⟩, ?_⟩
  · intro M
    dsimp only
    split
    · exact hw M ‹_›
    · exact le_rfl
  · simpa [← Finset.sum_filter] using hw1
  · funext e
    have h := congrFun hw2 e
    simpa [LooplessGraph.mean, ite_mul, ← Finset.sum_filter, Finset.sum_apply] using h

omit [Fintype V] [DecidableEq V] in
lemma maxMatchingEntropy_nonneg (G : LooplessGraph V E) {y : E → ℝ}
    (hy : y ∈ G.polytope) : 0 ≤ maxMatchingEntropy G y := by
  obtain ⟨p, ⟨h0, h1⟩, hp⟩ := feasible_of_polytope G hy
  have hb : BddAbove (entropy '' G.feasibleLaws y) := by
    refine ⟨(Fintype.card G.Matching : ℝ), ?_⟩
    rintro _ ⟨q, ⟨⟨hq, _⟩, _⟩, rfl⟩
    calc
      entropy q ≤ ∑ _ : G.Matching, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Real.negMulLog_le_one_sub_self (hq i)).trans (sub_le_self _ (hq i))
      _ = _ := by simp
  have hn : 0 ≤ entropy p := by
    refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (h0 i) ?_
    exact (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans h1.le
  exact hn.trans (le_csSup hb ⟨p, ⟨⟨h0, h1⟩, hp⟩, rfl⟩)

lemma indicator_mass (G : LooplessGraph V E) {m : ℕ} (hV : Fintype.card V = 2 * m)
    (M : G.Matching) : ∑ e, G.indicator M e = (m : ℝ) := by
  classical
  let f (v : V) (e : E) : ℝ := if G.Incident v e then G.indicator M e else 0
  have hv (v : V) : ∑ e, f v e = 1 := by
    obtain ⟨e, ⟨he, hv⟩, hu⟩ := M.property v
    rw [Finset.sum_eq_single e]
    · simp [f, hv, LooplessGraph.indicator, he]
    · intro j _ hj
      by_cases h : G.Incident v j
      · have hn : j ∉ M.val := fun hj' => hj (hu j ⟨hj', h⟩)
        simp [f, LooplessGraph.indicator, hn]
      · simp [f, h]
    · simp
  have he (e : E) : ∑ v, f v e = 2 * G.indicator M e := by
    have hf (v : V) : f v e =
        (if G.left e = v then G.indicator M e else 0) +
        (if G.right e = v then G.indicator M e else 0) := by
      by_cases hl : G.left e = v
      · have hr : G.right e ≠ v := fun h => G.loopless e (hl.trans h.symm)
        simp [f, LooplessGraph.Incident, hl, hr]
      · simp [f, LooplessGraph.Incident, hl]
    simp_rw [hf]
    simp [Finset.sum_add_distrib, two_mul]
  have h : (Fintype.card V : ℝ) = 2 * ∑ e, G.indicator M e := by
    calc
      _ = ∑ v, ∑ e, f v e := by simp [hv]
      _ = ∑ e, ∑ v, f v e := Finset.sum_comm
      _ = _ := by simp_rw [he, Finset.mul_sum]
  rw [hV] at h
  push_cast at h
  linarith

lemma marginal_facts (G : LooplessGraph V E) {m : ℕ} (hV : Fintype.card V = 2 * m)
    {y : E → ℝ} (hy : y ∈ G.polytope) :
    (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ ∑ e, y e = (m : ℝ) ∧ 0 ≤ marginalEntropy y := by
  obtain ⟨p, ⟨h0, h1⟩, hp⟩ := feasible_of_polytope G hy
  have hb (e : E) : 0 ≤ y e ∧ y e ≤ 1 := by
    rw [← hp, LooplessGraph.mean]
    constructor
    · refine Finset.sum_nonneg fun M _ => mul_nonneg (h0 M) ?_
      simp only [LooplessGraph.indicator]
      split <;> norm_num
    · refine le_trans (Finset.sum_le_sum (g := p) ?_) h1.le
      intro M _
      simp only [LooplessGraph.indicator]
      split <;> simp [h0 M]
  refine ⟨hb, ?_, Finset.sum_nonneg fun e _ => Real.negMulLog_nonneg (hb e).1 (hb e).2⟩
  rw [← hp]
  simp only [LooplessGraph.mean]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, indicator_mass G hV, ← Finset.sum_mul, h1, one_mul]

def positiveEdges (y : E → ℝ) : Finset E := Finset.univ.filter (fun e => y e ≠ 0)

omit [DecidableEq E] in
/-- Sum the tangent inequality for the entropy at the uniform mass on the support. -/
lemma entropy_support_bound {y : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hb : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (hs : ∑ e, y e = m) :
    m ≤ ((positiveEdges y).card : ℝ) ∧
    marginalEntropy y ≤ m * Real.log ((positiveEdges y).card / m) := by
  let s := positiveEdges y
  have h0 (e : E) (he : e ∉ s) : y e = 0 := by
    simpa [s, positiveEdges] using he
  have hs' : ∑ e ∈ s, y e = m := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun e _ he => h0 e he)]
    exact hs
  have hc : m ≤ (s.card : ℝ) := by
    rw [← hs']
    simpa using Finset.sum_le_sum (s := s) (fun e _ => (hb e).2)
  have hH : ∑ e ∈ s, Real.negMulLog (y e) = marginalEntropy y := by
    exact Finset.sum_subset (Finset.subset_univ s)
      (fun e _ he => by rw [h0 e he, Real.negMulLog_zero])
  refine ⟨hc, ?_⟩
  let t : ℝ := s.card / m
  have ht : 0 < t := div_pos (hm.trans_le hc) hm
  have h := Finset.sum_le_sum (s := s)
    (fun e _ => Real.negMulLog_le_one_sub_self (mul_nonneg ht.le (hb e).1))
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs', hH, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have htm : t * m = (s.card : ℝ) := div_mul_cancel₀ _ hm.ne'
  rw [htm, sub_self, Real.negMulLog_eq_neg] at h
  change marginalEntropy y ≤ m * Real.log t
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- The dimension and trace inequalities already suffice with constant four. -/
lemma scalar_deficit {m d H J k : ℝ} (hm : 0 < m) (hd : m ≤ d)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hcap : H ≤ m * Real.log (d / m))
    (hface : d - 4 * m ≤ k)
    (htrace : k ≤ (1 - 4 * Real.exp (-H / m)) * (d - m)) :
    H - J ≤ 4 * m * (1 - Real.exp (-H / m)) := by
  have hd' : 0 < d := hm.trans_le hd
  have hlow : m / d ≤ Real.exp (-H / m) := by
    have hh : H / m ≤ Real.log (d / m) := (div_le_iff₀ hm).mpr (by linarith)
    rw [neg_div, Real.exp_neg, ← inv_div, inv_le_inv₀ (div_pos hd' hm) (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (div_pos hd' hm))
  have hd4 : d ≤ 4 * m := by
    have he : 4 * Real.exp (-H / m) * (d - m) ≤ 3 * m := by
      linarith
    have hl : m ≤ Real.exp (-H / m) * d := (div_le_iff₀ hd').mp hlow
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hd),
      mul_le_mul_of_nonneg_right he hd'.le]
  have hs : H / m ≤ 3 := by
    have hlog : Real.log (d / m) ≤ 3 := by
      have hd'4 := (div_le_iff₀ hm).mpr (show d ≤ 4 * m from hd4)
      linarith [Real.log_le_sub_one_of_pos (div_pos hd' hm)]
    exact (div_le_iff₀ hm).mpr (by linarith [mul_le_mul_of_nonneg_left hlog hm.le])
  let s := H / m
  have hsn : 0 ≤ s := div_nonneg hH hm.le
  have he : Real.exp (-H / m) * (s + 1) ≤ 1 := by
    rw [neg_div, Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos s)).mpr (by simpa using Real.add_one_le_exp s)
  have hh : s ≤ 4 * (1 - Real.exp (-H / m)) := by
    apply le_of_mul_le_mul_right _ (show 0 < s + 1 by linarith)
    have h3 : s ≤ 3 := hs
    linarith [mul_le_mul_of_nonneg_left h3 hsn]
  have hhm := mul_le_mul_of_nonneg_left hh hm.le
  dsimp only [s] at hhm
  rw [mul_div_cancel₀ _ hm.ne'] at hhm
  linarith

def penalized (G : LooplessGraph V E) (m : ℕ) (y : E → ℝ) : ℝ :=
  marginalEntropy y - maxMatchingEntropy G y -
    4 * m * (1 - Real.exp (-marginalEntropy y / m))

/-- A pointwise deduction at a marginal with a dimension and variation certificate. -/
theorem penalized_nonpos_of_trace (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m)
    (y : E → ℝ) (hy : y ∈ G.polytope) (k : ℕ)
    (hface : (positiveEdges y).card - 4 * (m : ℝ) ≤ (k : ℝ))
    (htrace : (k : ℝ) ≤ (1 - 4 * Real.exp (-marginalEntropy y / (m : ℝ))) *
      ((positiveEdges y).card - (m : ℝ))) : penalized G m y ≤ 0 := by
  obtain ⟨hb, hs, hH⟩ := marginal_facts G hV hy
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hd, hcap⟩ := entropy_support_bound hm' hb hs
  exact sub_nonpos.mpr
    (scalar_deficit hm' hd hH (maxMatchingEntropy_nonneg G hy) hcap hface htrace)

/-- Reduction with separate attainment and face variation premises. -/
theorem entropy_main_of_variation (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m)
    (hmax : ∃ z ∈ G.polytope, ∀ w ∈ G.polytope, penalized G m w ≤ penalized G m z)
    (hvar : ∀ z ∈ G.polytope, 0 < penalized G m z →
      (∀ w ∈ G.polytope, penalized G m w ≤ penalized G m z) →
      ∃ k : ℕ, (positiveEdges z).card - 4 * (m : ℝ) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 - 4 * Real.exp (-marginalEntropy z / (m : ℝ))) *
          ((positiveEdges z).card - (m : ℝ)))
    (y : E → ℝ) (hy : y ∈ G.polytope) :
    marginalEntropy y - maxMatchingEntropy G y ≤
      8 * (m : ℝ) * (1 - Real.exp (-marginalEntropy y / (m : ℝ))) := by
  obtain ⟨z, hz, hbest⟩ := hmax
  have hnon : penalized G m z ≤ 0 := by
    by_contra! h
    obtain ⟨k, hk, ht⟩ := hvar z hz h hbest
    exact h.not_ge (penalized_nonpos_of_trace G m hm hV z hz k hk ht)
  have h4 := sub_nonpos.mp (show penalized G m y ≤ 0 from (hbest y hy).trans hnon)
  have hH := (marginal_facts G hV hy).2.2
  have he : Real.exp (-marginalEntropy y / (m : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH)
      (Nat.cast_nonneg m))
  exact h4.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (Nat.cast_nonneg m))
    (sub_nonneg.mpr he))

end MatchingEntropy
end
end OAI
