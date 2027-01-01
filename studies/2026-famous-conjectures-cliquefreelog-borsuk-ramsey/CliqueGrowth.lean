import CliqueWeights

/- A deterministic enlargement at each vertex bounds the sum of the
   exceptional incidence masses. Low degree vertices are charged directly
   to the edge sum, so the graph does not need preliminary pruning. -/

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {N : V → Finset V} {w : V → ℝ} {C x : ℝ}

theorem ten_exp (hx : 128 ≤ x) : x^10 ≤ Real.exp (x/2) := by
  have h : 0 < x := by linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have ht := Real.log_le_sub_one_of_pos (show 0 < x / 128 by positivity)
  rw [Real.log_div h.ne' (by norm_num), show (128:ℝ) = 2^7 by norm_num, Real.log_pow] at ht
  rw [Real.log_pow]
  norm_num at ht ⊢
  linarith [Real.log_two_lt_d9]

private theorem factor_bound (hx : 128 ≤ x) :
    1 + Real.exp x ^ 2 * x^8 ≤ Real.exp (4*x) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : 1 ≤ Real.exp x ^ 3 := one_le_pow₀ (by linarith)
  have h8 : x^8 ≤ Real.exp x :=
    (pow_le_pow_right₀ h1 (by norm_num : 8 ≤ 10)).trans
      ((ten_exp hx).trans (Real.exp_monotone (by linarith)))
  have hp := mul_le_mul_of_nonneg_left h8 (sq_nonneg (Real.exp x))
  have hq := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.exp x ^ 3 by positivity)
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul]
  linarith

private theorem depth_bound (hx : 128 ≤ x) :
    x + (⌈x^3⌉₊ : ℝ) * (4*x) ≤ 9*x^4 := by
  have h1 : 1 ≤ x := by linarith
  have h3 : 1 ≤ x^3 := one_le_pow₀ h1
  have hr : (⌈x^3⌉₊ : ℝ) ≤ 2*x^3 := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x^3 by linarith)]
  have h4 : x ≤ x^4 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 4)
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ x by linarith)]

omit [Fintype V] in
private theorem crossed (hg : Good N w C) (A J : Finset V)
    (d : ℝ) (h : ∀ y ∈ A, d ≤ mass w (N y ∩ J)) :
    mass w A * d ≤ links N w A J := by
  unfold mass links
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hg.pos y).le

omit [Fintype V] in
private theorem step_bound (hg : Good N w C) (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) (J A : Finset V)
    (h : ∀ y ∈ A, 1 / x^8 / Real.exp x ≤ mass w (N y ∩ J)) :
    mass w (J ∪ A) ≤ mass w J * Real.exp (4*x) := by
  have hx0 : 0 < x := by linarith
  have h1 : mass w A * (1 / x^8 / Real.exp x) ≤ mass w J * Real.exp x := by
    refine (crossed hg A J _ h).trans ?_
    rw [links_swap hg]
    unfold links mass
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    exact mul_le_mul_of_nonneg_left
      ((mass_mono hg.pos Finset.inter_subset_left).trans (hcap u)) (hg.pos u).le
  have h2 : mass w A ≤ mass w J * (Real.exp x ^ 2 * x^8) := by
    field_simp at h1
    linarith
  have h3 : mass w (J ∪ A) + mass w (J ∩ A) = mass w J + mass w A :=
    Finset.sum_union_inter
  have h4 := mul_le_mul_of_nonneg_left (factor_bound hx) (mass_nn hg.pos J)
  linarith [mass_nn hg.pos (J ∩ A)]

private def expand (N : V → Finset V) (w : V → ℝ) (x : ℝ) (v : V) : ℕ → Finset V
  | 0 => N v
  | i+1 =>
    let J := expand N w x v i
    J ∪ Finset.univ.filter fun y => 1 / x^8 / Real.exp x < mass w (N y ∩ J)

private theorem expanded_bound (hg : Good N w C) (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) (v : V) :
    mass w (expand N w x v ⌈x^3⌉₊) ≤ Real.exp (9*x^4) := by
  suffices ∀ i : ℕ, mass w (expand N w x v i) ≤ Real.exp (x + (i : ℝ) * (4*x)) from
    (this _).trans (Real.exp_monotone (depth_bound hx))
  intro i
  induction i with
  | zero => simpa [expand] using hcap v
  | succ i ih =>
    rw [expand, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add (_ + _)]
    refine (step_bound hg hx hcap _ _ ?_).trans
      (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    exact fun y hy => (Finset.mem_filter.mp hy).2.le

private theorem exceptional_arithmetic {s b : ℝ} (hc : 1 ≤ C) (hx : 128 ≤ x)
    (hs : 1 / x ≤ s) (hb : 0 ≤ b)
    (h : b * x^10 ≤ C * (9*x^4) * s + Real.exp (-(9*x^4))) :
    C * x * b + Real.exp (-x) ≤ (100*C^2 + 1) / x * s := by
  have h1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hc0 : 0 ≤ C := by linarith
  have hs0 : 0 ≤ s := (show 0 ≤ 1 / x by positivity).trans hs
  have hxs := (div_le_iff₀ hx0).mp hs
  have h4 : x ≤ x^4 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 4)
  have hcs : 1 ≤ C * x^4 * s := by
    calc
      1 ≤ s * x := hxs
      _ = 1 * x * s := by ring
      _ ≤ C * x^4 * s := by gcongr
  have he : Real.exp (-(9*x^4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hr : b * x^2 ≤ 10 * C * s := by
    apply le_of_mul_le_mul_right _ (show 0 < x^4 by positivity)
    have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 10)) hb
    linarith
  have ht : Real.exp (-x) * x ≤ s := by
    refine le_trans ?_ hs
    rw [Real.exp_neg]
    have h2 : x^2 ≤ Real.exp x :=
      (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 10)).trans
        ((ten_exp hx).trans (Real.exp_monotone (by linarith)))
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ hx0
  rw [mul_right_comm (_ / x) s x, div_mul_cancel₀ _ hx0.ne']
  linarith [mul_le_mul_of_nonneg_left hr hc0, mul_nonneg (sq_nonneg C) hs0]

private def exceptional (N : V → Finset V) (w : V → ℝ) (x : ℝ) (v : V) (J : Finset V) :=
  (N v).filter fun u => x^10 < mass w (N u ∩ J)

omit [Fintype V] in
private theorem exceptional_bound (hg : Good N w C) (hc : 1 ≤ C) (hx : 128 ≤ x)
    (v : V) (hcap : mass w (N v) ≤ Real.exp x)
    (J : Finset V) (hj : mass w J ≤ Real.exp (9*x^4)) :
    links N w (exceptional N w x v J) (N v) ≤ (100*C^2 + 1) / x * mass w (N v) := by
  have hx0 : 0 < x := by linarith
  let B := exceptional N w x v J
  have hsub : B ⊆ N v := Finset.filter_subset _ _
  have hb := mass_mono hg.pos hsub
  by_cases hs : mass w (N v) ≤ 1 / x
  · calc
      links N w B (N v) ≤ mass w B * (1 / x) := by
        unfold links mass
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          ((mass_mono hg.pos Finset.inter_subset_right).trans hs) (hg.pos u).le
      _ = 1 / x * mass w B := mul_comm _ _
      _ ≤ (100*C^2 + 1) / x * mass w (N v) := by
        have h0 := mass_nn hg.pos B
        have h1 : 1 ≤ 100*C^2 + 1 := by nlinarith [sq_nonneg C]
        gcongr
  have h1 : 1 ≤ x := by linarith
  have h4 : x ≤ x^4 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 4)
  have h4x : x ≤ 9*x^4 := by linarith
  have hbig : mass w (N v) ≤ Real.exp (9*x^4) := hcap.trans (Real.exp_monotone h4x)
  refine (hg.bound x h1 B (N v) (hb.trans hcap) hcap).trans ?_
  apply exceptional_arithmetic hc hx (le_of_not_ge hs) (mass_nn hg.pos B)
  refine (crossed hg B J _ (fun u hu => (Finset.mem_filter.mp hu).2.le)).trans ?_
  refine le_trans ?_ (hg.bound _ (h1.trans h4x) _ _ hbig hj)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
    mul_nonneg (hg.pos u).le (mass_nn hg.pos _)

private theorem exchange (hg : Good N w C) (x : ℝ) (S : V → Finset V) :
    (∑ u, w u * badMass N w x S u) =
      ∑ v, w v * links N w (exceptional N w x v (S v)) (N v) := by
  have h (u : V) (f : V → ℝ) :
      (∑ v ∈ N u, f v) = ∑ v, if v ∈ N u then f v else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [badMass, links, exceptional, Finset.sum_filter, h, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [show u ∈ N v ↔ v ∈ N u from ⟨hg.symm u v, hg.symm v u⟩,
    Finset.inter_comm (N v) (N u), mul_left_comm]

theorem growth (hg : Good N w C) (hc : 1 ≤ C) (hx : 128 ≤ x)
    (hcap : ∀ u, mass w (N u) ≤ Real.exp x) :
    ∃ (R : ℕ) (S : V → ℕ → Finset V), x^3 ≤ (R : ℝ) ∧
    (∀ v, S v 0 = N v) ∧ (∀ v, Monotone (S v)) ∧
    (∀ v i y, y ∉ S v (i+1) → mass w (N y ∩ S v i) ≤ 1 / x^8 / Real.exp x) ∧
    (∑ u, w u * badMass N w x (fun v => S v R) u) ≤ (100*C^2 + 1) / x * edges N w := by
  refine ⟨⌈x^3⌉₊, expand N w x, Nat.le_ceil _, fun v => rfl, ?_, ?_, ?_⟩
  · intro v
    apply monotone_nat_of_le_succ
    intro i
    rw [expand]
    exact Finset.subset_union_left
  · intro v i y hy
    apply le_of_not_gt
    intro h
    apply hy
    rw [expand]
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
  · rw [exchange hg, edges, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [mul_left_comm (_ / x) (w v)]
    exact mul_le_mul_of_nonneg_left
      (exceptional_bound hg hc hx v (hcap v) _ (expanded_bound hg hx hcap v)) (hg.pos v).le

end
end OAI.CliqueFreeLog
