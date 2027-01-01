import OAI.Entropy

/-!
# Entropy variation in a matching polytope

Use opposite perturbations together. Their average returns to the central
fiber. Its first variation therefore vanishes without choosing a multiplier
for any possibly dependent marginal constraints.
-/

open Filter Topology

noncomputable section
namespace OAI.MatchingEntropy

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] [DecidableEq E]

private lemma second_sign {f g : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax f 0)
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (g x) x)
    (h' : HasDerivAt g c 0) : c ≤ 0 := by
  by_contra! hc
  have hg := hmax.hasDerivAt_eq_zero h.self_of_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < g x := by
    filter_upwards [h'.tendsto_slope_zero_right.eventually (eventually_gt_nhds hc),
      self_mem_nhdsWithin] with x hx (hx' : 0 < x)
    simp only [zero_add, hg, sub_zero, smul_eq_mul] at hx
    exact pos_of_mul_pos_right hx (inv_nonneg.mpr hx'.le)
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  obtain ⟨l, r, ⟨hl, hr⟩, hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.and (show ∀ᶠ x in 𝓝 (0 : ℝ), f x ≤ f 0 from hmax))
  obtain ⟨b, hb, hbr⟩ := exists_between (lt_min (show 0 < u from hu) hr)
  have hb₁ := (lt_min_iff.mp hbr).1
  have hb₂ := (lt_min_iff.mp hbr).2
  have hfg (x) (hx : x ∈ Set.Icc 0 b) : HasDerivAt f (g x) x ∧ f x ≤ f 0 :=
    hr' (show x ∈ Set.Ioo l r from ⟨hl.trans_le hx.1, hx.2.trans_lt hb₂⟩)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun x hx => (hfg x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hfg x (Set.Ioo_subset_Icc_self hx)).1)
  have hp : 0 < g x := hu' (show x ∈ Set.Ioo 0 u from ⟨hx.1, hx.2.trans hb₁⟩)
  rw [he] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hfg b ⟨hb.le, le_rfl⟩).2) (sub_nonneg.mpr hb.le))

private def lineH (p v : I → ℝ) (t : ℝ) : ℝ := entropy (fun i => p i + t * v i)

private def lineSlope (p v : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (-Real.log (p i + t * v i) - 1) * v i

private lemma slope_on_support (p v : I → ℝ) (hv : ∀ i, p i = 0 → v i = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (lineH p v) (lineSlope p v t) t := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, p i + t * v i = 0 → v i = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : p i = 0
    · exact Eventually.of_forall fun _ _ => hv i h
    have hne : p i + 0 * v i ≠ 0 := by simpa using h
    have hc : ContinuousAt (fun t : ℝ => p i + t * v i) 0 := by fun_prop
    filter_upwards [hc.eventually_ne hne] with t ht h0 using False.elim (ht h0)
  filter_upwards [he] with t ht
  refine HasDerivAt.fun_sum (A := fun i t => Real.negMulLog (p i + t * v i))
    (A' := fun i => (-Real.log (p i + t * v i) - 1) * v i) fun i _ => ?_
  by_cases h : p i + t * v i = 0
  · simp [ht i h, hasDerivAt_const]
  have hd : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (p i)
  exact (Real.hasDerivAt_negMulLog h).comp t hd

private lemma slope_deriv (p v : I → ℝ) (hv : ∀ i, p i = 0 → v i = 0) :
    HasDerivAt (lineSlope p v) (-(∑ i, v i * v i / p i)) 0 := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => (-Real.log (p i + t * v i) - 1) * v i)
    (A' := fun i => -(v i * v i / p i)) fun i _ => ?_
  by_cases h : p i = 0
  · simp [hv i h, hasDerivAt_const]
  have hd : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (p i)
  convert (((hd.log (by simpa using h)).fun_neg.sub_const 1).mul_const (v i)) using 1
  ring

private def tilt (p a : I → ℝ) (t : ℝ) : ℝ := ∑ i, p i * Real.exp (t * a i)
private def tiltSlope (p a : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * (Real.exp (t * a i) * a i)

private lemma tilt_deriv (p a : I → ℝ) (t : ℝ) :
    HasDerivAt (tilt p a) (tiltSlope p a t) t := by
  refine HasDerivAt.fun_sum (A := fun i t => p i * Real.exp (t * a i))
    (A' := fun i => p i * (Real.exp (t * a i) * a i)) fun i _ => ?_
  simpa using (((hasDerivAt_id' t).mul_const (a i)).exp.const_mul (p i))

private lemma tilt_slope_deriv (p a : I → ℝ) :
    HasDerivAt (tiltSlope p a) (∑ i, p i * (a i)^2) 0 := by
  refine HasDerivAt.fun_sum (A := fun i t => p i * (Real.exp (t * a i) * a i))
    (A' := fun i => p i * (a i)^2) fun i _ => ?_
  simpa [sq] using ((((hasDerivAt_id' (0 : ℝ)).mul_const (a i)).exp.mul_const
    (a i)).const_mul (p i))

private def pairTest (y v : E → ℝ) (p a : I → ℝ) (A : ℝ) (t : ℝ) : ℝ :=
  A * (lineH y v t + lineH y (-v) t + 2 * t ^ 2) -
    (tilt p a t + tilt p (-a) t)

omit [DecidableEq E] in
private lemma pair_second (y v : E → ℝ) (p a : I → ℝ) (A : ℝ)
    (hv : ∀ i, y i = 0 → v i = 0)
    (hn : ∑ i, v i * v i / y i = 1)
    (hmax : IsLocalMax (pairTest y v p a A) 0) :
    A ≤ ∑ i, p i * (a i)^2 := by
  have hnv : ∀ i, y i = 0 → (-v) i = 0 := fun i h => by simp [hv i h]
  let g := fun t : ℝ => A * (lineSlope y v t + lineSlope y (-v) t + 4 * t) -
    (tiltSlope p a t + tiltSlope p (-a) t)
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (pairTest y v p a A) (g t) t := by
    filter_upwards [slope_on_support y v hv, slope_on_support y (-v) hnv] with t h h'
    have hq : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
      convert ((hasDerivAt_id' t).fun_pow 2).const_mul 2 using 1
      norm_num
      ring
    exact (((h.fun_add h').fun_add hq).const_mul A).fun_sub
      ((tilt_deriv p a t).fun_add (tilt_deriv p (-a) t))
  have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 4
  have hd' := second_sign hmax hd
    (((((slope_deriv y v hv).fun_add (slope_deriv y (-v) hnv)).fun_add h4).const_mul A).fun_sub
      ((tilt_slope_deriv p a).fun_add (tilt_slope_deriv p (-a))))
  simp only [Pi.neg_apply, neg_mul_neg, neg_sq, hn] at hd'
  linarith

private lemma dual_single {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p = 0 → q = 0) (a : ℝ) :
    Real.negMulLog q + q * a ≤
      Real.negMulLog p + (- Real.log p - 1) * (q - p) + (p * Real.exp a - p) := by
  rcases hq.eq_or_lt with he | hq'
  · rw [← he, Real.negMulLog_zero, Real.negMulLog_eq_neg]
    linarith [mul_nonneg hp (Real.exp_pos a).le]
  have hp' := lt_of_le_of_ne hp (fun he => hq'.ne' (h he.symm))
  have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp' (Real.exp_pos a)) hq')
  rw [Real.log_div (mul_pos hp' (Real.exp_pos a)).ne' hq'.ne',
    Real.log_mul hp'.ne' (Real.exp_pos a).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog hq
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq'.ne'] at hmul
  simp only [Real.negMulLog_eq_neg]
  linarith

private lemma dual_sum {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, p i = 0 → q i = 0) (t : ℝ) (a : I → ℝ) :
    entropy q + ∑ i, q i * (t * a i) ≤ entropy p +
      ∑ i, (- Real.log (p i) - 1) * (q i - p i) + (tilt p a t - ∑ i, p i) := by
  simpa only [entropy, tilt, Finset.sum_add_distrib, Finset.sum_sub_distrib] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => dual_single (hp i) (hq i) (h i) (t * a i))

private lemma phi_tangent {m : ℝ} (hm : 0 < m) (s t : ℝ) :
    (1 - 4 * Real.exp (-s / m)) * (t - s) ≤
      t - 4 * m * (1 - Real.exp (-t / m)) - (s - 4 * m * (1 - Real.exp (-s / m))) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t / m - -s / m))
    (Real.exp_pos (-s / m)).le
  rw [← Real.exp_add, add_sub_cancel] at h
  have ht := mul_le_mul_of_nonneg_right h hm.le
  rw [mul_assoc, add_mul, sub_mul, div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne'] at ht
  linarith

omit [Fintype V] in
private lemma tangent_le (G : LooplessGraph V E) (m : ℕ) (hm : 0 < m)
    (y : E → ℝ) (hmax : ∀ z ∈ G.polytope, penalized G m z ≤ penalized G m y)
    (w : E → ℝ) (hw : w ∈ G.polytope) :
    (1 - 4 * Real.exp (-marginalEntropy y / m)) * (marginalEntropy w - marginalEntropy y) ≤
      maxMatchingEntropy G w - maxMatchingEntropy G y := by
  have h := hmax w hw
  unfold penalized at h
  linarith [phi_tangent (show 0 < (m : ℝ) by exact_mod_cast hm)
    (marginalEntropy y) (marginalEntropy w)]

private lemma law_delta {p d : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, p i = 0 → d i = 0)
    (hopt : ∀ t : ℝ, (∀ i, 0 ≤ p i + t * d i) → lineH p d t ≤ entropy p) :
    ∑ i, (- Real.log (p i) - 1) * d i = 0 := by
  have hm : IsLocalMax (lineH p d) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ p i + t * d i := by
      refine eventually_all.mpr fun i => ?_
      rcases (hp i).eq_or_lt with he | he
      · exact Eventually.of_forall fun t => by simp [h i he.symm, ← he]
      have hc : ContinuousAt (fun t : ℝ => p i + t * d i) 0 := by fun_prop
      exact (hc.eventually (lt_mem_nhds (show 0 < p i + 0 * d i by simpa using he))).mono
        (fun _ h' => le_of_lt h')
    change ∀ᶠ t in 𝓝 (0 : ℝ), lineH p d t ≤ lineH p d 0
    filter_upwards [hev] with t ht
    simpa [lineH] using hopt t ht
  simpa [lineSlope] using hm.hasDerivAt_eq_zero (slope_on_support p d h).self_of_nhds

omit [Fintype V] in
private lemma opposite_fibers (G : LooplessGraph V E) (y v : E → ℝ) (t : ℝ)
    (p : G.Matching → ℝ) (hp : p ∈ G.feasibleLaws y)
    (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p)
    (hfull : ∀ q ∈ G.feasibleLaws y, ∀ M, p M = 0 → q M = 0)
    {q r : G.Matching → ℝ}
    (hq : q ∈ G.feasibleLaws (fun e => y e + t * v e))
    (hr : r ∈ G.feasibleLaws (fun e => y e + t * (-v) e)) :
    (∀ M, p M = 0 → q M = 0 ∧ r M = 0) ∧
    (∑ M, (- Real.log (p M) - 1) * (q M - p M)) +
    (∑ M, (- Real.log (p M) - 1) * (r M - p M)) = 0 := by
  let d := fun M => q M + r M - 2 * p M
  have hs : ∑ M, d M = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.1.2, hq.1.2, hr.1.2]
    norm_num
  have hmean (e : E) : ∑ M, d M * G.indicator M e = 0 := by
    have hq' := congrFun hq.2 e
    have hr' := congrFun hr.2 e
    have hp' := congrFun hp.2 e
    simp only [LooplessGraph.mean, Pi.neg_apply] at hq' hr' hp'
    simp only [d, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hmem (s : ℝ) (hn : ∀ M, 0 ≤ p M + s * d M) :
      (fun M => p M + s * d M) ∈ G.feasibleLaws y := by
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.1.2, hs]
      ring
    · funext e
      have hep := congrFun hp.2 e
      simp only [LooplessGraph.mean] at hep ⊢
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, hep]
      ring
  have hhalf := hmem (1/2) (fun M => by
    dsimp [d]
    linarith [hq.1.1 M, hr.1.1 M])
  have hsupp (M) (hM : p M = 0) : q M = 0 ∧ r M = 0 := by
    have hh := hfull _ hhalf M hM
    dsimp [d] at hh
    constructor <;> linarith [hq.1.1 M, hr.1.1 M]
  refine ⟨hsupp, ?_⟩
  have hd : ∀ M, p M = 0 → d M = 0 := fun M hM => by
    simp [d, hM, (hsupp M hM).1, (hsupp M hM).2]
  have hz := law_delta hp.1.1 hd (fun s hn => hopt _ (hmem s hn))
  rw [← Finset.sum_add_distrib, ← hz]
  refine Finset.sum_congr rfl fun M _ => ?_
  dsimp [d]
  ring

omit [Fintype V] in
private def score (G : LooplessGraph V E) (y v : E → ℝ) (M : G.Matching) : ℝ :=
  ∑ e, v e * (G.indicator M e - y e) / y e

omit [Fintype V] in
private lemma score_mean (G : LooplessGraph V E) (y v : E → ℝ)
    (hn : ∑ e, v e * v e / y e = 1) (A t : ℝ) {q : G.Matching → ℝ}
    (hq : q ∈ G.feasibleLaws (fun e => y e + t * v e)) :
    ∑ M, q M * (t * (A * score G y v M)) = A * t ^ 2 := by
  simp only [score, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e, A * t ^ 2 * (v e * v e / y e) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hq' := congrFun hq.2 e
      simp only [LooplessGraph.mean] at hq'
      calc
        _ = ∑ M, (q M * G.indicator M e - q M * y e) * (t * A * v e / y e) :=
          Finset.sum_congr rfl (fun M _ => by ring)
        _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.1.2, hq']
          ring
    _ = _ := by rw [← Finset.mul_sum, hn, mul_one]

omit [Fintype V] in
private lemma pair_dual (G : LooplessGraph V E) (y v : E → ℝ)
    (hn : ∑ e, v e * v e / y e = 1)
    (p : G.Matching → ℝ) (hp : p ∈ G.feasibleLaws y)
    (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p)
    (hfull : ∀ q ∈ G.feasibleLaws y, ∀ M, p M = 0 → q M = 0)
    (A t : ℝ)
    (h₁ : (fun e => y e + t * v e) ∈ G.polytope)
    (h₂ : (fun e => y e + t * (-v) e) ∈ G.polytope) :
    let a := fun M => A * score G y v M
    maxMatchingEntropy G (fun e => y e + t * v e) +
      maxMatchingEntropy G (fun e => y e + t * (-v) e) ≤
        2 * entropy p - 2 * A * t ^ 2 + (tilt p a t + tilt p (-a) t) - 2 := by
  intro a
  rw [← le_sub_iff_add_le]
  refine csSup_le ((feasible_of_polytope G h₁).image entropy) ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine csSup_le ((feasible_of_polytope G h₂).image entropy) ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [le_sub_iff_add_le']
  obtain ⟨hsupp, hdel⟩ := opposite_fibers G y v t p hp hopt hfull hq hr
  have hq' := dual_sum hp.1.1 hq.1.1 (fun M h => (hsupp M h).1) t a
  have hr' := dual_sum hp.1.1 hr.1.1 (fun M h => (hsupp M h).2) t (-a)
  have hh : (∑ M, q M * (t * a M)) = A * t ^ 2 := score_mean G y v hn A t hq
  have hh' : (∑ M, r M * (t * (-a) M)) = A * t ^ 2 := by
    simpa [a, score, neg_mul, neg_div, Finset.sum_neg_distrib] using
      score_mean G y (-v) (by simpa using hn) A t hr
  rw [hh, hp.1.2] at hq'
  rw [hh', hp.1.2] at hr'
  linarith

omit [Fintype V] in
private lemma local_pair (G : LooplessGraph V E) (m : ℕ) (hm : 0 < m) (y : E → ℝ)
    (hmax : ∀ w ∈ G.polytope, penalized G m w ≤ penalized G m y)
    (p : G.Matching → ℝ) (hp : p ∈ G.feasibleLaws y)
    (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p)
    (hfull : ∀ q ∈ G.feasibleLaws y, ∀ M, p M = 0 → q M = 0)
    (v : E → ℝ) (hn : ∑ e, v e * v e / y e = 1)
    (hdir : ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t * v e) ∈ G.polytope) :
    let A := 1 - 4 * Real.exp (-marginalEntropy y / m)
    IsLocalMax (pairTest y v p (fun M => A * score G y v M) A) 0 := by
  intro A
  let a := fun M => A * score G y v M
  have hj : maxMatchingEntropy G y = entropy p := by
    refine IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hopt q hq
  have hz (b : G.Matching → ℝ) : tilt p b 0 = 1 := by simpa [tilt] using hp.1.2
  have hz' (w : E → ℝ) : lineH y w 0 = marginalEntropy y := by simp [lineH, marginalEntropy]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  change ∀ᶠ t in 𝓝 (0 : ℝ), pairTest y v p a A t ≤ pairTest y v p a A 0
  filter_upwards [hdir, hneg.eventually hdir] with t ht ht'
  have ht₂ : (fun e => y e + t * (-v) e) ∈ G.polytope := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using ht'
  have h₁ : A * (lineH y v t - marginalEntropy y) ≤
      maxMatchingEntropy G (fun e => y e + t * v e) - maxMatchingEntropy G y :=
    tangent_le G m hm y hmax _ ht
  have h₂ : A * (lineH y (-v) t - marginalEntropy y) ≤
      maxMatchingEntropy G (fun e => y e + t * (-v) e) - maxMatchingEntropy G y :=
    tangent_le G m hm y hmax _ ht₂
  have hq := pair_dual G y v hn p hp hopt hfull A t ht ht₂
  unfold pairTest
  rw [hz, hz, hz', hz']
  rw [hj] at h₁ h₂
  dsimp only [a] at *
  linarith

omit [DecidableEq E] in
private lemma weighted_bessel (y x : E → ℝ) (hy : ∀ e, 0 ≤ y e)
    (k : ℕ) (v : Fin k → E → ℝ)
    (hortho : ∀ i j, ∑ e, v i e * v j e / y e = if i = j then (1 : ℝ) else 0) :
    (∑ i, (∑ e, v i e * x e / y e) ^ 2) ≤ ∑ e, (x e)^2 / y e := by
  let c := fun i => ∑ e, v i e * x e / y e
  let w := fun e => ∑ i, c i * v i e
  have project (u : E → ℝ) :
      (∑ e, w e * u e / y e) = ∑ i, c i * ∑ e, v i e * u e / y e := by
    simp only [w, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hw (i : Fin k) : (∑ e, v i e * w e / y e) = c i := by
    simp_rw [mul_comm (v i _)]
    rw [project]
    simp [hortho]
  have nonneg := Finset.sum_nonneg (s := Finset.univ)
    (fun e _ => div_nonneg (sq_nonneg (x e - w e)) (hy e))
  have expand (e : E) :
      (x e - w e)^2 / y e = (x e)^2 / y e - 2 * (w e * x e / y e) + w e * w e / y e := by
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, project, hw] at nonneg
  change (∑ i, (c i)^2) ≤ _
  have hi : (∑ i, c i * ∑ e, v i e * x e / y e) = ∑ i, c i * c i := rfl
  rw [hi] at nonneg
  simp only [sq]
  simp only [sq] at nonneg
  linarith

omit [Fintype V] in
private lemma binary_variance (G : LooplessGraph V E) (p : G.Matching → ℝ)
    (y : E → ℝ) (hp : p ∈ G.feasibleLaws y) (e : E) :
    (∑ M, p M * ((G.indicator M e - y e)^2 / y e)) =
      (if y e = 0 then 0 else 1) - y e := by
  have hmean := congrFun hp.2 e
  simp only [LooplessGraph.mean] at hmean
  have hbinary (M : G.Matching) : (G.indicator M e)^2 = G.indicator M e := by
    unfold LooplessGraph.indicator
    split <;> simp
  have hterm (M : G.Matching) :
      p M * ((G.indicator M e - y e)^2 / y e) =
        (p M * G.indicator M e - p M * G.indicator M e * (2 * y e) +
          p M * y e ^ 2) / y e := by
    rw [sub_sq, hbinary]
    ring
  simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, hmean]
  split
  · simp [‹y e = 0›]
  · field_simp
    ring

omit [Fintype V] in
private lemma bessel_average (G : LooplessGraph V E) (y : E → ℝ)
    (p : G.Matching → ℝ) (hp : p ∈ G.feasibleLaws y)
    (hnonneg : ∀ e, 0 ≤ y e) (k : ℕ) (v : Fin k → E → ℝ)
    (hortho : ∀ i j, ∑ e, v i e * v j e / y e = if i = j then (1 : ℝ) else 0) :
    (∑ i, ∑ M, p M * (score G y (v i) M)^2) ≤
      ((positiveEdges y).card : ℝ) - ∑ e, y e := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ M, p M * ∑ e, (G.indicator M e - y e)^2 / y e := by
      refine Finset.sum_le_sum fun M _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (weighted_bessel y (fun e => G.indicator M e - y e) hnonneg k v hortho) (hp.1.1 M)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [binary_variance G p y hp]
      rw [Finset.sum_sub_distrib]
      have hsum : (∑ e, if y e = 0 then (0 : ℝ) else 1) = ∑ _e ∈ positiveEdges y, (1 : ℝ) := by
        rw [positiveEdges, Finset.sum_filter]
        simp
      simp [hsum]

variable [DecidableEq V]

lemma tangent_support (G : LooplessGraph V E) (m : ℕ)
    (hV : Fintype.card V = 2 * m) (y v : E → ℝ)
    (hdir : ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t * v e) ∈ G.polytope) :
    ∀ e, y e = 0 → v e = 0 := by
  intro e he
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((hdir.and (hneg.eventually hdir)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
  have h₁' := ((marginal_facts G hV h₁).1 e).1
  have h₂' := ((marginal_facts G hV h₂).1 e).1
  have hz : t * v e = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (show 0 < t from ht).ne'

/-- The upper trace estimate follows from a full-support optimizer and any
weighted orthonormal family of feasible two-sided directions. -/
theorem trace_upper (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m)
    (y : E → ℝ) (hy : y ∈ G.polytope) (hpos : 0 < penalized G m y)
    (hmax : ∀ w ∈ G.polytope, penalized G m w ≤ penalized G m y)
    (p : G.Matching → ℝ) (hp : p ∈ G.feasibleLaws y)
    (hopt : ∀ q ∈ G.feasibleLaws y, entropy q ≤ entropy p)
    (hfull : ∀ q ∈ G.feasibleLaws y, ∀ M, p M = 0 → q M = 0)
    (k : ℕ) (v : Fin k → E → ℝ)
    (hdir : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t * v i e) ∈ G.polytope)
    (hortho : ∀ i j, ∑ e, v i e * v j e / y e = if i = j then (1 : ℝ) else 0) :
    (k : ℝ) ≤ (1 - 4 * Real.exp (-marginalEntropy y / (m : ℝ))) *
      ((positiveEdges y).card - (m : ℝ)) := by
  let A := 1 - 4 * Real.exp (-marginalEntropy y / m)
  obtain ⟨hb, hs, hH⟩ := marginal_facts G hV hy
  have hA : 0 < A := by
    have h : A * (0 - marginalEntropy y) ≤
        0 - 4 * m * (1 - Real.exp (-0 / m)) -
          (marginalEntropy y - 4 * m * (1 - Real.exp (-marginalEntropy y / m))) :=
      phi_tangent (show 0 < (m : ℝ) by exact_mod_cast hm) (marginalEntropy y) 0
    simp only [neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero] at h
    unfold penalized at hpos
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hH, maxMatchingEntropy_nonneg G hy]
  have hi (i : Fin k) : 1 ≤ A * ∑ M, p M * (score G y (v i) M)^2 := by
    have hn : ∑ e, v i e * v i e / y e = 1 := by simpa using hortho i i
    have hd := local_pair G m hm y hmax p hp hopt hfull (v i) hn (hdir i)
    have hv := tangent_support G m hV y (v i) (hdir i)
    have h := pair_second y (v i) p (fun M => A * score G y (v i) M) A hv hn hd
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one]
    refine h.trans_eq ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at hsum
  have ht := bessel_average G y p hp (fun e => (hb e).1) k v hortho
  rw [hs] at ht
  exact hsum.trans (mul_le_mul_of_nonneg_left ht hA.le)

end OAI.MatchingEntropy
end
