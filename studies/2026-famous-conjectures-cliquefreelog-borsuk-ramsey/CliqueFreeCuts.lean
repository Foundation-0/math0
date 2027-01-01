import Mathlib

/- Independent arithmetic for the deterministic proof of the openai/math
   CliqueFreeLog target. The graph reductions are in CLIQUE_FREE_LOG_PROOF.md.
   Standalone partial formalization, uncompiled_source. -/

namespace OAI.CliqueFreeCuts

private theorem volume_step {x u v : ℝ} (hx : 128 ≤ x) (hu : 1 / x ^ 3 < u)
    (hs : (1 + 1 / x) * u - 1 / x ^ 8 ≤ v) :
    u < v ∧ Real.log u + 1 / (4 * x) ≤ Real.log v := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := lt_trans (by positivity) hu
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have hx4 : 2 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
  have herr : 1 / x ^ 8 ≤ 1 / (2 * x) * (1 / x ^ 3) := by
    have h := mul_le_mul_of_nonneg_right hx4 (show 0 ≤ x ^ 4 by positivity)
    field_simp
    nlinarith
  have ht : 0 < 1 / (2 * x) := by positivity
  have hg : (1 + 1 / (2 * x)) * u ≤ v := by
    have hscale := mul_le_mul_of_nonneg_left hu.le ht.le
    have heq : 1 / x = 2 * (1 / (2 * x)) := by field_simp
    rw [heq] at hs
    linarith
  have hi : (1 + 1 / (2 * x))⁻¹ ≤ 1 - 1 / (4 * x) := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + 1 / (2 * x))]
    field_simp
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / (2 * x))⁻¹ by positivity)
  rw [Real.log_inv] at hl
  have hlog := Real.log_le_log (by positivity) hg
  rw [Real.log_mul (by positivity) hu0.ne'] at hlog
  exact ⟨by linarith [mul_pos ht hu0], by linarith⟩

/-- Section 3.2. Any residual volume sequence starting above the singleton
    lower bound must break the small-set expansion inequality at some step. -/
theorem sparse_step_exists (x : ℝ) (R : ℕ) (volume : ℕ → ℝ)
    (hx : 128 ≤ x) (hR : x ^ 3 ≤ (R : ℝ))
    (hstart : 1 / x ^ 3 < volume 0) (hcap : volume R ≤ Real.exp x * x ^ 10) :
    ∃ i : ℕ, i < R ∧ volume (i+1) < (1 + 1 / x) * volume i - 1 / x ^ 8 := by
  by_contra! hsteps
  have hx0 : 0 < x := by linarith
  have lower (i : ℕ) (hi : i ≤ R) :
      1 / x ^ 3 < volume i ∧
        -3 * Real.log x + (i : ℝ) * (1 / (4*x)) < Real.log (volume i) := by
    induction i with
    | zero =>
      have h := Real.log_lt_log (by positivity) hstart
      rw [one_div, Real.log_inv, Real.log_pow] at h
      refine ⟨hstart, ?_⟩
      norm_num at h ⊢
      linarith
    | succ i ih =>
      obtain ⟨hu, hl⟩ := ih (by omega)
      obtain ⟨huv, hlog⟩ := volume_step hx hu (hsteps i (by omega))
      refine ⟨lt_trans hu huv, ?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨hv, hl⟩ := lower R le_rfl
  have hv0 : 0 < volume R := lt_trans (by positivity) hv
  have hu := Real.log_le_log hv0 hcap
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at hu
  norm_num at hu
  have htime : x ^ 2 / 4 ≤ (R : ℝ) * (1 / (4*x)) := by
    field_simp
    nlinarith
  have hgap : x + 13 * (x - 1) < x ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]
  linarith [Real.log_le_sub_one_of_pos hx0]

/-- Section 4. Index the reductions in reverse, with index zero at the final
    graph and index k at the initial graph. The total charge is geometric. -/
theorem dyadic_triangle_bound (X a M T : ℝ) (k : ℕ) (t : ℕ → ℝ)
    (hx : 0 < X) (ha : 0 ≤ a) (hax : 2*a ≤ X) (hm : 0 ≤ M) (ht : 0 ≤ T)
    (hinitial : t k = T) (hterminal : 3 * t 0 ≤ Real.exp X * M)
    (hstep : ∀ i : ℕ, i < k →
      t (i+1) ≤ t i + (a*T+M)/(X*2^(i+1))) :
    T ≤ 2 * (Real.exp X / 3 + 1 / X) * M := by
  have charge (i : ℕ) (hi : i ≤ k) :
      t i + (a*T+M)/(X*2^i) ≤ t 0 + (a*T+M)/X := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have hs := hstep i (by omega)
      have he : (a*T+M)/(X*2^i) = 2*((a*T+M)/(X*2^(i+1))) := by
        rw [pow_succ]
        field_simp
      rw [he] at h
      linarith
  have h := charge k le_rfl
  rw [hinitial] at h
  have hn : 0 ≤ (a*T+M)/(X*2^k) := by positivity
  have hc : (a*T+M)/X ≤ T/2 + M/X := by
    have hmul := mul_le_mul_of_nonneg_right hax ht
    field_simp
    nlinarith
  have hfinal : T ≤ 2*(Real.exp X*M/3 + M/X) := by linarith
  convert hfinal using 1
  ring

end OAI.CliqueFreeCuts
