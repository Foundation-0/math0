import OAI.Entropy

open Filter Topology Set

namespace OAI.MatchingEntropy
noncomputable section

variable {ι : Type*} [Fintype ι]

lemma continuous_lawEntropy : Continuous (entropy (ι := ι)) :=
  continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

lemma compact_lawSimplex : IsCompact (probabilitySimplex ι) := by
  have heq : probabilitySimplex ι = Icc (0 : ι → ℝ) 1 ∩ {p | ∑ i, p i = 1} := by
    ext p
    exact ⟨fun ⟨h0,h1⟩ => ⟨⟨h0, fun i => (Finset.single_le_sum
      (fun j _ => h0 j) (Finset.mem_univ i)).trans h1.le⟩, h1⟩,
      fun ⟨⟨h0,_⟩,h1⟩ => ⟨h0,h1⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

lemma lawEntropy_nonneg {p : ι → ℝ} (hp : p ∈ probabilitySimplex ι) : 0 ≤ entropy p :=
  Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hp.1 i)
    ((Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2.le)

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : LooplessGraph V E)

lemma continuous_lawMean : Continuous G.mean :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul continuous_const

lemma mean_mem_polytope_of_law (p : G.Matching → ℝ) (hp : p ∈ probabilitySimplex G.Matching) :
    G.mean p ∈ G.polytope := by
  rw [LooplessGraph.polytope, convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, p, fun i _ => hp.1 i, hp.2, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hp.2]
  ext e
  simp [Finset.sum_apply, LooplessGraph.mean]

lemma compact_fiber (y : E → ℝ) : IsCompact (G.feasibleLaws y) :=
  compact_lawSimplex.inter_right (isClosed_eq (continuous_lawMean G) continuous_const)

lemma exists_entropy_law {y : E → ℝ} (hy : y ∈ G.polytope) :
    ∃ p ∈ G.feasibleLaws y, ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p := by
  obtain ⟨p, hp, hbest⟩ := (compact_fiber G y).exists_isMaxOn
    (feasible_of_polytope G hy) continuous_lawEntropy.continuousOn
  exact ⟨p, hp, fun _ hq => hbest hq⟩

lemma entropy_value_of_law {y : E → ℝ} {p : G.Matching → ℝ}
    (hp : p ∈ G.feasibleLaws y) (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p) :
    maxMatchingEntropy G y = entropy p := by
  exact IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, by
    rintro _ ⟨q, hq, rfl⟩
    exact hopt q hq⟩

/-- A maximizing law cannot omit any atom attainable in its fiber. -/
theorem optimal_full_support {y : E → ℝ} {p : G.Matching → ℝ}
    (hp : p ∈ G.feasibleLaws y) (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p) :
    ∀ q ∈ G.feasibleLaws y, ∀ M, p M = 0 → q M = 0 := by
  classical
  intro q hq M hz
  by_contra hne
  have hqpos := lt_of_le_of_ne (hq.1.1 M) (Ne.symm hne)
  let u := (entropy p + 1) / q M
  have hu : 0 < u := div_pos (by linarith [lawEntropy_nonneg hp.1]) hqpos
  let t := Real.exp (-u)
  have ht : 0 < t := Real.exp_pos _
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
  let r := fun N => (1-t) * p N + t * q N
  have hr : r ∈ G.feasibleLaws y := by
    refine ⟨⟨fun N => add_nonneg (mul_nonneg ht' (hp.1.1 N))
      (mul_nonneg ht.le (hq.1.1 N)), ?_⟩, ?_⟩
    · simp only [r, Finset.sum_add_distrib, ← Finset.mul_sum, hp.1.2, hq.1.2]
      ring
    · funext e
      have hpe := congrFun hp.2 e
      have hqe := congrFun hq.2 e
      simp only [LooplessGraph.mean] at hpe hqe ⊢
      simp only [r, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hpe, hqe]
      ring
  have hgain (N : G.Matching) :
      (1-t)*Real.negMulLog (p N) + t*Real.negMulLog (q N) +
      (if N = M then t*(entropy p+1) else 0) ≤ Real.negMulLog (r N) := by
    by_cases he : N = M
    · subst N
      have htu : q M * u = entropy p + 1 := mul_div_cancel₀ _ hne
      have hlog : Real.log t = -u := Real.log_exp _
      simp only [r, hz, mul_zero, zero_add, Real.negMulLog_zero, ite_true,
        Real.negMulLog_mul]
      rw [Real.negMulLog_eq_neg]
      simp only [hlog]
      linarith [congrArg (fun x => t * x) htu]
    · rw [ite_eq_right (by exact fun h => (he h).elim), add_zero]
      exact Real.concaveOn_negMulLog.2 (hp.1.1 N) (hq.1.1 N) ht' ht.le (by ring)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun N _ => hgain N
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  change (1-t)*entropy p + t*entropy q + t*(entropy p+1) ≤ entropy r at hsum
  linarith [hopt r hr, mul_nonneg ht.le (lawEntropy_nonneg hq.1)]

def optimalLaws : Set (G.Matching → ℝ) :=
  {p | p ∈ probabilitySimplex G.Matching ∧
    ∀ q ∈ G.feasibleLaws (G.mean p), entropy q ≤ entropy p}

/-- If p is a limit of optimal laws and q has the same mean, then any
nearby optimal law r can be tested against r + (q - p)/2. Zero coordinates
of p cause no restriction. This avoids a polyhedral continuity theorem. -/
lemma closed_optimalLaws : IsClosed (optimalLaws G) := by
  apply isClosed_iff_frequently.mpr
  intro p hlim
  have hp := isClosed_iff_frequently.mp (compact_lawSimplex (ι := G.Matching)).isClosed p
    (hlim.mono fun _ h => h.1)
  refine ⟨hp, ?_⟩
  intro q hq
  let adjust := fun (r : G.Matching → ℝ) M => r M + (q M - p M) / 2
  have hnear : ∀ᶠ r in 𝓝 p, ∀ M, p M ≠ 0 → p M / 2 < r M := by
    apply eventually_all.mpr
    intro M
    by_cases h : p M = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · have hpos := lt_of_le_of_ne (hp.1 M) (Ne.symm h)
      have hlt : p M / 2 < p M := by linarith
      have he : ∀ᶠ r in 𝓝 p, p M / 2 < r M :=
        (continuous_apply M).continuousAt.eventually (Ioi_mem_nhds hlt)
      exact he.mono fun _ h' _ => h'
  have hfreq : ∃ᶠ r in 𝓝 p, entropy (adjust r) ≤ entropy r := by
    refine (hlim.and_eventually hnear).mono ?_
    rintro r ⟨hr, hn⟩
    apply hr.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro M
      dsimp only [adjust]
      by_cases h : p M = 0
      · rw [h, sub_zero]
        exact add_nonneg (hr.1.1 M) (div_nonneg (hq.1.1 M) (by norm_num))
      · linarith [hn M h, hq.1.1 M]
    · simp only [adjust, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        hp.2, hq.1.2, hr.1.2]
      ring
    · funext e
      have hqe := congrFun hq.2 e
      simp only [LooplessGraph.mean] at hqe ⊢
      simp only [adjust, add_mul, div_mul_eq_mul_div, sub_mul, Finset.sum_add_distrib,
        ← Finset.sum_div, Finset.sum_sub_distrib, hqe]
      ring
  have hadj : Continuous adjust := continuous_pi fun i =>
    (continuous_apply i).add continuous_const
  have hup : entropy (adjust p) ≤ entropy p :=
    isClosed_iff_frequently.mp (isClosed_le (continuous_lawEntropy.comp hadj)
      continuous_lawEntropy) p hfreq
  have hlow (M : G.Matching) : (1/2)*Real.negMulLog (p M) + (1/2)*Real.negMulLog (q M)
      ≤ Real.negMulLog (adjust p M) := by
    have he : adjust p M = (1/2) * p M + (1/2) * q M := by dsimp [adjust]; ring
    rw [he]
    exact Real.concaveOn_negMulLog.2 (hp.1 M) (hq.1.1 M)
      (by norm_num) (by norm_num) (by norm_num)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlow i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  change 1/2 * entropy p + 1/2 * entropy q ≤ entropy (adjust p) at h
  linarith

theorem penalized_attained (m : ℕ) (hPM : Nonempty G.Matching) :
    ∃ z ∈ G.polytope, ∀ w ∈ G.polytope, penalized G m w ≤ penalized G m z := by
  have hc := compact_lawSimplex.of_isClosed_subset (closed_optimalLaws G)
    (fun _ h => h.1)
  have hne : (optimalLaws G).Nonempty := by
    obtain ⟨M⟩ := hPM
    obtain ⟨p, hp, hopt⟩ := exists_entropy_law G (show G.indicator M ∈ G.polytope from
      subset_convexHull ℝ _ ⟨M, rfl⟩)
    exact ⟨p, hp.1, by rw [hp.2]; exact hopt⟩
  let f := fun p => entropy (G.mean p) - entropy p -
    4 * m * (1 - Real.exp (-entropy (G.mean p) / m))
  have hf : Continuous f := by
    have ha := continuous_lawEntropy.comp (continuous_lawMean G)
    exact (ha.sub continuous_lawEntropy).sub
      (continuous_const.mul (continuous_const.sub (ha.neg.div_const _).rexp))
  have heq (p) (hp : p ∈ optimalLaws G) : penalized G m (G.mean p) = f p := by
    unfold penalized
    rw [entropy_value_of_law G ⟨hp.1, rfl⟩ hp.2]
    rfl
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne hf.continuousOn
  refine ⟨G.mean p, mean_mem_polytope_of_law G p hp.1, ?_⟩
  intro w hw
  obtain ⟨q, hq, hopt⟩ := exists_entropy_law G hw
  have hq' : q ∈ optimalLaws G := ⟨hq.1, by rw [hq.2]; exact hopt⟩
  rw [← hq.2, heq q hq', heq p hp]
  exact hmax hq'

end
end OAI.MatchingEntropy
