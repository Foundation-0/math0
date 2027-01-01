import OAI.Jet

namespace OAI.BalancedTransport.Jet
noncomputable section

def atomBound (a : A) := a.2 + a.2.factorial + 10

theorem prAtomBound : Primrec atomBound := by
  have h : Primrec Nat.factorial := by
    refine (Primrec.nat_rec₁ (f := fun n m => (n+1) * m) 1
      (.mk (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd))).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (h.comp Primrec.snd)) (.const 10)

theorem denom_lower (t : ℝ) : 1/9 ≤ denom t := by
  have h : 1/9 ≤ expNegInvGlue (1/2) := by
    have h₂ : Real.exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    norm_num [expNegInvGlue, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (Real.exp_pos 2) h₂
  unfold denom
  rcases le_total (1/2 : ℝ) t with hu|hu
  · exact (h.trans (expNegInvGlue.monotone hu)).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (h.trans (expNegInvGlue.monotone (show 1/2 ≤ 1-t by linarith))).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private lemma G_bound (n : ℕ) (s : ℝ) : |G n s| ≤ n.factorial := by
  rcases le_or_gt s 0 with hs|hs
  · simp [G, expNegInvGlue.zero_of_nonpos hs]
  have h := (div_le_iff₀ (show (0:ℝ) < n.factorial by positivity)).mp
    (Real.pow_div_factorial_le_exp s⁻¹ (by positivity) n)
  simp only [G,expNegInvGlue,not_le.mpr hs, ↓reduceIte, Real.exp_neg]
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact h

theorem atom_le (M : FiniteMachine) (w : Input M) (z : Z)
    (_ht : z.1 ∈ Set.Icc 0 1) (hx : ‖z.2‖ ≤ 5) (a : A) :
    |atom (signal M w) z a| ≤ atomBound a := by
  have hc (i : Fin 3) : |z.2 i| ≤ 5 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z.2 i).trans hx
  have hd : |(denom z.1)⁻¹| ≤ 9 := by
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 1/9) (denom_lower z.1)
    rw [abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ denom z.1 from (Real.smoothTransition.pos_denom z.1).le))]
    norm_num at h
    exact h
  have hp : |Real.pi/2+signal M w| ≤ 3 :=
    abs_le.mpr ⟨by linarith [Real.pi_pos, signal_nonneg M w],
      by linarith [Real.pi_lt_four, signal_le_half M w]⟩
  obtain ⟨i,n⟩ := a
  have hn : (0:ℝ) ≤ n := by positivity
  have hf : (0:ℝ) ≤ n.factorial := by positivity
  have he : |Real.exp 1| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_one_lt_three.le
  have hz : |z.2 0 - 2| ≤ 7 := by
    exact (abs_sub _ _).trans (by norm_num; linarith [hc 0])
  fin_cases i <;> norm_num [atom,atomBound,-abs_inv] <;>
    linarith only [hd,hp,hz,he,hn,hf,hc 1,hc 2,G_bound n z.1,G_bound n (1-z.1),G_bound n (5-q z.2), Real.exp_one_lt_three]

end
end OAI.BalancedTransport.Jet
