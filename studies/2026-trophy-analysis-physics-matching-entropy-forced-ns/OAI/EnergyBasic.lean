import OAI.Transport

namespace OAI.BalancedTransport
open MeasureTheory Set

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Field F}

theorem Smooth.slice (hv : Smooth v) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ (⊤ : ℕ∞) (v t) := by
  rw [← contDiffOn_univ]
  exact ContDiffOn.comp (f := fun x : Space => (t,x)) hv
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)

theorem CH.mem {k : ℕ} (hv : CH k v) {t : ℝ} (ht : 0 ≤ t)
    (a : List (Fin 3)) (ha : a.length ≤ k) : MemLp (spatialD a v t) 2 volume := by
  obtain ⟨V,_,h⟩ := hv a ha
  exact (memLp_congr_ae (h t ht)).mp (Lp.memLp (V t))

end OAI.BalancedTransport
