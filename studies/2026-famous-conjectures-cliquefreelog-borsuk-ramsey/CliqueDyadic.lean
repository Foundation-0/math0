import CliqueGroups
import CliqueGrowth
import CliqueSplit

/- Iterate the splitting inequality with a coefficient depending on the
   current logarithmic scale. Its deficit from a fixed ceiling pays for
   the losses at all the remaining scales. -/

namespace OAI.CliqueFreeLog
noncomputable section

private def reserve (C : ℝ) := 9 + 300*C^2

private theorem reserve_pos (C : ℝ) : 0 < reserve C := by
  unfold reserve
  positivity

private def ceiling (C : ℝ) := 2 * (Real.exp 128 + reserve C)

private theorem ceiling_pos (C : ℝ) : 0 < ceiling C := by
  unfold ceiling
  have := reserve_pos C
  positivity

private def rate (C x : ℝ) := ceiling C - (6 * ceiling C + reserve C) / x

private theorem rate_lower (C : ℝ) {x : ℝ} (hx : 128 ≤ x) : Real.exp 128 ≤ rate C x := by
  have h := ceiling_pos C
  have hp := reserve_pos C
  have h1 : (6 * ceiling C + reserve C) / x ≤ (6 * ceiling C + reserve C) / 128 := by
    gcongr
  unfold rate
  unfold ceiling at h1 ⊢
  linarith [Real.exp_pos 128]

private theorem rate_step {x T M T' M' C : ℝ} (hx : 128 ≤ x/2)
    (hm : 0 ≤ M) (hmm : M' ≤ M) (ht : T' ≤ rate C (x/2) * M')
    (hs : T ≤ T' + (6 * T + reserve C * M) / x) :
    T ≤ rate C x * M := by
  have hx0 : 0 < x := by linarith
  have hr := (Real.exp_pos 128).le.trans (rate_lower C hx)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hmm hr)
  apply le_of_mul_le_mul_left _ (show 0 < x - 6 by linarith)
  have hstep := mul_le_mul_of_nonneg_left hs hx0.le
  rw [mul_add, mul_div_cancel₀ _ hx0.ne'] at hstep
  have hstep' := mul_le_mul_of_nonneg_left ht' hx0.le
  have hid : x * (rate C (x/2) * M) + reserve C * M =
      (x-6) * (rate C x * M) - 6 * (6 * ceiling C + reserve C) / x * M := by
    unfold rate
    field_simp
    ring
  have hnonneg : 0 ≤ 6 * (6 * ceiling C + reserve C) / x * M := by
    have := ceiling_pos C
    have := reserve_pos C
    positivity
  linarith only [hstep,hstep',hid,hnonneg]

variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V} {w : V → ℝ} {C : ℝ}

private theorem low_tris (hg : Good N w C) (h : ∀ v, mass w (N v) ≤ Real.exp 128) :
    tris N w ≤ rate C 128 * edges N w := by
  unfold tris edges
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hg.pos u).le
  rw [links]
  conv_rhs => unfold mass; rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_comm (rate _ _)]
  exact mul_le_mul_of_nonneg_left
    (((mass_mono hg.pos Finset.inter_subset_right).trans (h u)).trans (rate_lower C le_rfl))
    (hg.pos v).le

private theorem edges_nn (hg : Good N w C) : 0 ≤ edges N w :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hg.pos v).le (mass_nn hg.pos _)

/-- Halving the logarithmic scale incurs a loss measured in the old
    weighted triangle and edge counts. Both counts use ordered tuples. -/
private theorem one_scale (hg : Good N w C) (hc : 1 ≤ C) {x : ℝ} (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : W → Finset W) (q : W → ℝ),
      Good P q C ∧ (∀ u, mass q (P u) ≤ Real.exp (x/2)) ∧ edges P q ≤ edges N w ∧
        tris N w ≤ tris P q + (6 * tris N w + reserve C * edges N w) / x := by
  obtain ⟨R,S,hr,hs,hmono,hout,hbad⟩ := growth hg hc hx hcap
  choose f hsize hcost using groups hg hx hcap R hr S hs hmono hout
  obtain ⟨W,instF,instD,P,q,hg',hcap',he',ht'⟩ :=
    split_graph hg (by linarith) f (by positivity) hsize
  refine ⟨W,instF,instD,P,q,hg',fun u => (hcap' u).trans (ten_exp hx),he',ht'.trans ?_⟩
  have h (u : V) : w u * loss N w u (f u) ≤
      2 / x * (w u * links N w (N u) (N u) + w u * mass w (N u)) +
      w u * badMass N w x (fun v => S v R) u := by
    refine (mul_le_mul_of_nonneg_left (hcost u) (hg.pos u).le).trans ?_
    exact le_of_eq (by ring)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun u _ => h u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at ht
  change ∑ u, w u * loss N w u (f u) ≤
    2 / x * (tris N w + edges N w) + ∑ u, w u * badMass N w x (fun v => S v R) u at ht
  have heq : (6 * tris N w + reserve C * edges N w) / x =
      3 * (2 / x * (tris N w + edges N w) + (100*C^2 + 1) / x * edges N w) := by
    unfold reserve
    ring
  rw [heq]
  linarith only [ht,hbad]

private theorem dyadic (hc : 1 ≤ C) (k : ℕ) (hg : Good N w C)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp (128 * 2^k)) :
    tris N w ≤ rate C (128 * 2^k) * edges N w := by
  induction k generalizing V with
  | zero =>
    simp only [pow_zero,mul_one] at hcap ⊢
    exact low_tris hg hcap
  | succ k ih =>
    have hh : (128 : ℝ) * 2^(k+1) / 2 = 128 * 2^k := by rw [pow_succ]; ring
    have hx : (128 : ℝ) ≤ 128 * 2^k :=
      le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    have hx' : (128 : ℝ) ≤ 128 * 2^(k+1) / 2 := hh.symm ▸ hx
    obtain ⟨W,instF,instD,P,q,hg',hcap',he',ht'⟩ := one_scale hg hc (by linarith) hcap
    apply rate_step hx' (edges_nn hg) he' _ ht'
    rw [hh] at hcap' ⊢
    exact ih hg' hcap'

theorem good_triangles (C : ℝ) (hc : 1 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
      {w : V → ℝ}, Good N w C → tris N w ≤ 3 * B * edges N w := by
  refine ⟨ceiling C / 3, (div_pos (ceiling_pos C) (by norm_num)).le, ?_⟩
  intro V _ _ N w hg
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (mass w Finset.univ) (by norm_num : (1 : ℝ) < 2)
  have hcap (u : V) : mass w (N u) ≤ Real.exp (128 * 2^k) := by
    refine ((mass_mono hg.pos (Finset.subset_univ _)).trans hk.le).trans ?_
    linarith [Real.add_one_le_exp (128 * 2^k), show 0 < (2 : ℝ)^k by positivity]
  apply (dyadic hc k hg hcap).trans
  apply mul_le_mul_of_nonneg_right _ (edges_nn hg)
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  apply sub_le_self
  have := ceiling_pos C
  have := reserve_pos C
  positivity

end
end OAI.CliqueFreeLog
