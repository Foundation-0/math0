theorem normal : ∀ i : Fin 24, sumFin (fun k => gramQ i k * weights k) = col t0 i := by
  decide +kernel
theorem value : objective t0 weights = score := by decide +kernel

theorem improved (hRH : RiemannHypothesis) : DistinctBound (score : ℝ) := by
  have ht : 0 ≤ (t0:ℝ) := by norm_num [t0]
  have h : (dual t0).Identities := sd2_identities t0
  apply (cor63 (inputsM_of_RH hRH) (dual t0) (wellFormed t0 ht) h).mono
  rw [evaluate t0 ht weights normal, value]

theorem windows (hRH : RiemannHypothesis) :
    LowDyadic (score : ℝ) ∧ LowCumulative (score : ℝ) :=
  record_of_bound hRH (improved hRH)

end Distinct67.FullBasis
end
