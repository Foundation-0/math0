import OAI.JetFields
import OAI.JetCompute
import OAI.JetBounds
import OAI.Atom

namespace OAI.BalancedTransport.Jet
noncomputable section

/-- Only the atom evaluator needs the machine and tape. The differentiated
polynomials depend just on the multi-index and the component. -/
theorem effective_models (v : Family Velocity) (p : Fin 3 → P)
    (hl : ∀ M w, Localized (v M w))
    (hm : ∀ M w, Models (v M w) (signal M w) p) : EffectiveFamily v := by
  obtain ⟨E,hE,he⟩ := atom_name
  refine ⟨fun x i => readPoly E loss (p i) x, fun x => cap sizeP p x.2, fun _ => 5,
    vec_comp hE prLoss p, ((cap_comp prSize p).comp Primrec.snd).to_comp, .const 5,
    ?_, ?_, ?_⟩
  · intro M w a z n hz i
    have ht : 0 ≤ (z.1 : ℝ) := by exact_mod_cast hz
    have hv := (hl M w).mixed a
    by_cases hb : box z = true
    · obtain ⟨ht',hx⟩ := (box_iff z).mp hb
      rw [(hm M w).mixed (hl M w) a _ ht _ i]
      simp only [readPoly,hb,Bool.cond_true]
      let k := loss (many (p i) a)
      let r (b : A) := E (inputCode M w,z,b,n+k)
      exact (eval_error M w ((z.1 : ℝ),rationalSpace z.2) ⟨ht,ht'⟩ hx
        (many (p i) a) (n+k) r (fun b => he M w z b (n+k))).trans (loss_precision n k)
    · have hzero : mixedD a (v M w) (z.1:ℝ) (rationalSpace z.2) = 0 := by
        by_cases ht' : (z.1:ℝ) ≤ 1
        · exact hv.outside _ _ (lt_of_not_ge (fun hx => hb ((box_iff z).mpr ⟨ht',hx⟩)))
        · exact hv.future _ (le_of_not_ge ht') _
      simp [readPoly,Bool.eq_false_iff.mpr hb,hzero,error]
  · intro M w a t ht x
    have hv := (hl M w).mixed a
    by_cases ht' : t ≤ 1
    · by_cases hx : ‖x‖ ≤ 5
      · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
        intro i
        rw [Real.norm_eq_abs, (hm M w).mixed (hl M w) a t ht x i]
        exact (eval_bound M w (t,x) ⟨ht,ht'⟩ hx (many (p i) a)).trans
          (Nat.cast_le.mpr (cap_le sizeP p a i))
      · simp [hv.outside _ _ (lt_of_not_ge hx)]
    · simp [hv.future _ (le_of_not_ge ht') _]
  · intro M w t _ x hx
    exact (hl M w).outside t x (by simpa using hx)

theorem effective_velocity : EffectiveFamily pulseVelocity :=
  effective_models _ vel (fun M w => driven_local (signal M w))
    (fun M w => velocity_models (signal M w))

theorem effective_inertia : EffectiveFamily firstForce :=
  effective_models _ inertia (fun M w => (driven_local (signal M w)).inertial)
    (fun M w => inertia_models (signal M w))

theorem effective_viscosity : EffectiveFamily secondForce :=
  effective_models _ viscosity (fun M w => (driven_local (signal M w)).viscous)
    (fun M w => viscosity_models (signal M w))

end
end OAI.BalancedTransport.Jet
