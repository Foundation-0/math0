import CliqueWeights
import CliqueFreeCuts

/- Cut one neighborhood into parts of bounded mass. All cuts use the
   original common-neighbor weights with a floor of 1/x, including the
   cuts made after some vertices have already been removed. -/

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [DecidableEq V]
variable {N : V → Finset V} {w : V → ℝ} {C x : ℝ}

/-- Directed loss with both endpoints restricted to the current remainder. -/
private def cutRow (N : V → Finset V) (w : V → ℝ) (U : Finset V)
    (f : V → Finset V) (v : V) :=
  w v * mass w ((N v ∩ U).filter fun z => f v ≠ f z)

/-- Assigning one common label to A costs at most two orientations
    of its cut against the vertices still present. -/
private theorem cost_of_group (hg : Good N w C) {U A : Finset V}
    (ha : A ⊆ U) (f : V → Finset V) :
    let g (v : V) := if v ∈ A then A else f v
    ∑ v ∈ U, cutRow N w U g v ≤
      (∑ v ∈ U \ A, cutRow N w (U \ A) f v) + 2 * links N w A (U \ A) := by
  intro g
  let B := U \ A
  have hA : ∑ v ∈ A, cutRow N w U g v ≤ links N w A B := by
    apply Finset.sum_le_sum
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (hg.pos v).le
    apply mass_mono hg.pos
    intro z hz
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hn, hu⟩ := Finset.mem_inter.mp h
    refine Finset.mem_inter.mpr ⟨hn, Finset.mem_sdiff.mpr ⟨hu, ?_⟩⟩
    intro hzA
    exact he (by simp [g, hv, hzA])
  have hB : ∑ v ∈ B, cutRow N w U g v ≤
      (∑ v ∈ B, cutRow N w B f v) + links N w B A := by
    unfold links
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have hvA := (Finset.mem_sdiff.mp hv).2
    unfold cutRow
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hg.pos v).le
    let D := (N v ∩ B).filter fun z => f v ≠ f z
    refine le_trans (mass_mono hg.pos (J := D ∪ (N v ∩ A)) ?_) ?_
    · intro z hz
      obtain ⟨h, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hn, hu⟩ := Finset.mem_inter.mp h
      apply Finset.mem_union.mpr
      by_cases hzA : z ∈ A
      · exact Or.inr (Finset.mem_inter.mpr ⟨hn,hzA⟩)
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
          ⟨hn,Finset.mem_sdiff.mpr ⟨hu,hzA⟩⟩, ?_⟩
        simpa only [g, ite_eq_right hvA, ite_eq_right hzA] using he
    · have h : mass w (D ∪ (N v ∩ A)) + mass w (D ∩ (N v ∩ A)) =
          mass w D + mass w (N v ∩ A) := Finset.sum_union_inter
      exact (le_add_of_nonneg_right (mass_nn hg.pos _)).trans h.le
  rw [links_swap hg B A] at hB
  rw [← Finset.sum_sdiff ha]
  change (∑ v ∈ B, cutRow N w U g v) + (∑ v ∈ A, cutRow N w U g v) ≤
    (∑ v ∈ B, cutRow N w B f v) + 2 * links N w A B
  linarith only [hA,hB]

private def Expanding (N : V → Finset V) (w d : V → ℝ) (x : ℝ) (U : Finset V) :=
  ∀ A : Finset V, A ⊆ U → A.Nonempty → mass w A ≤ x^10 →
    (1 / x) * (∑ v ∈ A, d v) < links N w A (U \ A)

/-- The second budget b pays only for vertices in an expanding remainder.
    Every other group debits the first budget d once. -/
private theorem group_induction (hg : Good N w C) (hx : 1 ≤ x)
    (H : Finset V) (d b : V → ℝ) (hd : ∀ v, 0 ≤ d v) (hb : ∀ v, 0 ≤ b v)
    (hstop : ∀ U ⊆ H, Expanding N w d x U →
      ∀ v ∈ U, w v * mass w (N v ∩ H) ≤ b v)
    (U : Finset V) (hU : U ⊆ H) :
    ∃ f : V → Finset V, (∀ v ∈ U, v ∈ f v ∧ mass w (f v) ≤ x^10) ∧
      ∑ v ∈ U, cutRow N w U f v ≤
        2 / x * (∑ v ∈ U, d v) + ∑ v ∈ U, b v := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hexp : Expanding N w d x U
    · refine ⟨fun v => {v}, ?_, ?_⟩
      · intro v _
        exact ⟨Finset.mem_singleton_self _, by
          simpa [mass] using (hg.one v).trans (one_le_pow₀ hx (n := 10))⟩
      · have hx0 : 0 < x := by linarith
        refine le_trans ?_ (le_add_of_nonneg_left
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hd v)))
        apply Finset.sum_le_sum
        intro v hv
        refine le_trans ?_ (hstop U hU hexp v hv)
        exact mul_le_mul_of_nonneg_left (mass_mono hg.pos
          ((Finset.filter_subset _ _).trans (Finset.inter_subset_inter_left hU))) (hg.pos v).le
    · unfold Expanding at hexp
      push Not at hexp
      obtain ⟨A,ha,hne,hsize,hcut⟩ := hexp
      obtain ⟨f,hf,hcost⟩ := ih (U \ A) (Finset.sdiff_ssubset ha hne)
        (Finset.sdiff_subset.trans hU)
      refine ⟨fun v => if v ∈ A then A else f v, ?_, ?_⟩
      · intro v hv
        by_cases hvA : v ∈ A
        · simp only [ite_eq_left hvA]
          exact ⟨hvA,hsize⟩
        · simp only [ite_eq_right hvA]
          exact hf v (Finset.mem_sdiff.mpr ⟨hv,hvA⟩)
      · refine (cost_of_group hg ha f).trans ?_
        rw [← Finset.sum_sdiff (f := d) ha, ← Finset.sum_sdiff (f := b) ha]
        have hbA : 0 ≤ ∑ v ∈ A, b v := Finset.sum_nonneg fun v _ => hb v
        rw [show 2 / x = 2 * (1 / x) by ring] at hcost ⊢
        linarith only [hcost, hcut, hbA]

/-- The floor makes even an isolated vertex available for a cheap cut.
    The upper bound on all neighborhood masses is preserved. -/
private def volumeTerm (N : V → Finset V) (w : V → ℝ) (x : ℝ) (H : Finset V)
    (v : V) := w v * max (mass w (N v ∩ H)) (1 / x)

private theorem seed_volume (hg : Good N w C) (hx : 1 ≤ x) {U H : Finset V}
    (he : Expanding N w (volumeTerm N w x H) x U) {v : V} (hv : v ∈ U) :
    1 / x^3 < ∑ z ∈ U ∩ N v, volumeTerm N w x H z := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < 1 / x := by positivity
  have hs : mass w {v} ≤ x^10 := by
    simpa [mass] using (hg.one v).trans (one_le_pow₀ hx (n := 10))
  have hcut := he {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _) hs
  simp only [Finset.sum_singleton, links, volumeTerm] at hcut
  have hw : 1 / x^2 < mass w (U ∩ N v) := by
    rw [Finset.inter_comm]
    apply lt_of_mul_lt_mul_left _ (hg.pos v).le
    calc
      w v * (1 / x^2) = 1 / x * (w v * (1 / x)) := by ring
      _ ≤ 1 / x * (w v * max (mass w (N v ∩ H)) (1 / x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (hg.pos v).le) hp.le
      _ < _ := hcut
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mass_mono hg.pos (Finset.inter_subset_inter_left Finset.sdiff_subset)) (hg.pos v).le
  calc
    1 / x^3 = (1 / x^2) * (1 / x) := by ring
    _ < mass w (U ∩ N v) * (1 / x) := mul_lt_mul_of_pos_right hw hp
    _ ≤ _ := by
      rw [mass, Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hg.pos z).le

private theorem cut_growth (hg : Good N w C) (hx : 0 < x) {U H A B : Finset V}
    (hU : U ⊆ H) (hc : mass w H ≤ Real.exp x) (ha : A ⊆ B) (hb : B ⊆ U)
    (hout : ∀ y ∈ U \ B, mass w (N y ∩ A) ≤ 1 / x^8 / Real.exp x)
    (hcut : (1 / x) * (∑ v ∈ A, volumeTerm N w x H v) < links N w A (U \ A)) :
    (1 + 1 / x) * (∑ v ∈ A, volumeTerm N w x H v) - 1 / x^8 ≤
      ∑ v ∈ B, volumeTerm N w x H v := by
  let d := volumeTerm N w x H
  let r (y : V) := w y * mass w (N y ∩ A)
  have hinside : ∑ y ∈ B \ A, r y ≤ ∑ y ∈ B \ A, d y := by
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (hg.pos y).le
    exact (mass_mono hg.pos (Finset.inter_subset_inter_left
      (ha.trans (hb.trans hU)))).trans (le_max_left _ _)
  have houtside : ∑ y ∈ U \ B, r y ≤ 1 / x^8 := by
    calc
      _ ≤ ∑ y ∈ U \ B, w y * (1 / x^8 / Real.exp x) := Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hout y hy) (hg.pos y).le
      _ = mass w (U \ B) * (1 / x^8 / Real.exp x) := (Finset.sum_mul ..).symm
      _ ≤ Real.exp x * (1 / x^8 / Real.exp x) := mul_le_mul_of_nonneg_right
        ((mass_mono hg.pos (Finset.sdiff_subset.trans hU)).trans hc) (by positivity)
      _ = _ := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  have hsub : B \ A ⊆ U \ A := by
    intro y hy
    obtain ⟨hyB,hyA⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hb hyB,hyA⟩
  have heq : (U \ A) \ (B \ A) = U \ B := by
    ext y
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, fun hB => h.2 ⟨hB,h.1.2⟩⟩,
      fun h => ⟨⟨h.1,fun hA => h.2 (ha hA)⟩, fun h' => h.2 h'.1⟩⟩
  rw [links_swap hg] at hcut
  change (1 / x) * (∑ y ∈ A, d y) < ∑ y ∈ U \ A, r y at hcut
  rw [← Finset.sum_sdiff (f := r) hsub, heq] at hcut
  change (1 + 1 / x) * (∑ y ∈ A, d y) - 1 / x^8 ≤ ∑ y ∈ B, d y
  rw [← Finset.sum_sdiff (f := d) ha]
  linarith only [hcut, hinside, houtside]

/-- Failure of every small cut forces each remaining incidence into
    the exceptional set, as witnessed by the last growing neighborhood. -/
private theorem expanding_bad (hg : Good N w C) (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) (R : ℕ) (hr : x^3 ≤ (R : ℝ))
    (S : V → ℕ → Finset V) (hs : ∀ v, S v 0 = N v) (hmono : ∀ v, Monotone (S v))
    (hout : ∀ v i y, y ∉ S v (i+1) → mass w (N y ∩ S v i) ≤ 1 / x^8 / Real.exp x)
    (u : V) (U : Finset V) (hU : U ⊆ N u)
    (he : Expanding N w (volumeTerm N w x (N u)) x U) (v : V) (hv : v ∈ U) :
    x^10 < mass w (N u ∩ S v R) := by
  by_contra! hsmall
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let A (i : ℕ) := U ∩ S v i
  let d := volumeTerm N w x (N u)
  let vol (i : ℕ) := ∑ z ∈ A i, d z
  have hm : Monotone A := fun _ _ hij => Finset.inter_subset_inter_left (hmono v hij)
  have hsize (i : ℕ) (hi : i ≤ R) : mass w (A i) ≤ x^10 :=
    (mass_mono hg.pos (Finset.inter_subset_inter hU (hmono v hi))).trans hsmall
  have hstart : 1 / x^3 < vol 0 := by
    simp only [vol, A, hs]
    exact seed_volume hg hx1 he hv
  have hlast : vol R ≤ Real.exp x * x^10 := by
    calc
      vol R ≤ ∑ z ∈ A R, w z * Real.exp x := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (hg.pos z).le
        apply max_le
        · exact (mass_mono hg.pos Finset.inter_subset_left).trans (hcap z)
        · exact (div_le_one_of_le₀ hx1 hx0.le).trans (Real.one_le_exp_iff.mpr hx0.le)
      _ = Real.exp x * mass w (A R) := by rw [mass, mul_comm, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsize R le_rfl) (Real.exp_pos _).le
  obtain ⟨i,hi,hgrowth⟩ :=
    OAI.CliqueFreeCuts.sparse_step_exists x R vol hx hr hstart hlast
  have hne : (A 0).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have hv0 : vol 0 = 0 := by simp [vol,h]
    rw [hv0] at hstart
    exact (not_lt_of_ge (by positivity)) hstart
  have hcut := he (A i) Finset.inter_subset_left (hne.mono (hm (Nat.zero_le i))) (hsize i hi.le)
  apply hgrowth.not_ge
  apply cut_growth hg hx0 hU (hcap u) (hm (Nat.le_succ i)) Finset.inter_subset_left _ hcut
  intro y hy
  obtain ⟨hyU,hyB⟩ := Finset.mem_sdiff.mp hy
  have hyS : y ∉ S v (i+1) := fun h => hyB (Finset.mem_inter.mpr ⟨hyU,h⟩)
  exact (mass_mono hg.pos (Finset.inter_subset_inter_left Finset.inter_subset_right)).trans
    (hout v i y hyS)

/-- Inside one neighborhood all groups have bounded mass. The directed loss
    counts the two orientations at each cut and charges the final remainder
    only to exceptional incidences. -/
theorem groups (hg : Good N w C) (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) (R : ℕ) (hr : x^3 ≤ (R : ℝ))
    (S : V → ℕ → Finset V) (hs : ∀ v, S v 0 = N v) (hmono : ∀ v, Monotone (S v))
    (hout : ∀ v i y, y ∉ S v (i+1) → mass w (N y ∩ S v i) ≤ 1 / x^8 / Real.exp x)
    (u : V) :
    ∃ f : V → Finset V, (∀ v ∈ N u, mass w ((N u).filter fun z => f v = f z) ≤ x^10) ∧
      loss N w u f ≤ 2 / x * (links N w (N u) (N u) + mass w (N u)) +
        badMass N w x (fun v => S v R) u := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let d := volumeTerm N w x (N u)
  let b (v : V) := if x^10 < mass w (N u ∩ S v R) then w v * mass w (N v ∩ N u) else 0
  have hd (v : V) : 0 ≤ d v := mul_nonneg (hg.pos v).le
    ((mass_nn hg.pos _).trans (le_max_left _ _))
  have hb (v : V) : 0 ≤ b v := by
    unfold b
    split
    · exact mul_nonneg (hg.pos v).le (mass_nn hg.pos _)
    · exact le_rfl
  have hstop (U : Finset V) (hU : U ⊆ N u) (he : Expanding N w d x U) (v : V) (hv : v ∈ U) :
      w v * mass w (N v ∩ N u) ≤ b v := by
    unfold b
    rw [ite_eq_left (expanding_bad hg hx hcap R hr S hs hmono hout u U hU he v hv)]
  obtain ⟨f,hf,hcost⟩ := group_induction hg hx1 (N u) d b hd hb hstop (N u) (Finset.Subset.refl _)
  refine ⟨f, ?_, hcost.trans ?_⟩
  · intro v hv
    refine (mass_mono hg.pos ?_).trans (hf v hv).2
    intro z hz
    obtain ⟨hzN,hzv⟩ := Finset.mem_filter.mp hz
    rw [hzv]
    exact (hf z hzN).1
  · have hsumb : badMass N w x (fun v => S v R) u = ∑ v ∈ N u, b v := by
      unfold badMass
      rw [Finset.sum_filter]
    rw [hsumb]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [links, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hm : max (mass w (N v ∩ N u)) (1 / x) ≤ mass w (N v ∩ N u) + 1 :=
      max_le (by linarith) ((div_le_one_of_le₀ hx1 hx0.le).trans
        (le_add_of_nonneg_left (mass_nn hg.pos _)))
    simpa [d,volumeTerm,mul_add] using mul_le_mul_of_nonneg_left hm (hg.pos v).le

end
end OAI.CliqueFreeLog
