/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Extension

@[expose] public section

/-! Conductance changes under a whole bundle of parallel additions.
Deleting or weakening edges is the same comparison read in reverse. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

theorem energy_mul (g : Graph) (a : Int) (p : Voltage) :
    energy g (mul a p) = a * a * energy g p := by
  unfold energy
  rw [form_mul, form_mul_right, imul_assoc]

theorem energy_sum (g h : Graph) (p : Voltage) :
    energy (g ++ h) p = energy g p + energy h p := form_append g h p p

theorem energy_scale (n : Nat) (g : Graph) (p : Voltage) :
    energy (scale n g) p = (n : Int) * energy g p := form_scale _ _ _ _

variable {g h : Graph} {s : List Nat} {p q : Voltage}

/-- The two nonnegative terms are the dissipation on the added edges and
the cost on the old graph of redistributing the voltage. -/
theorem rayleigh_gap (h : Graph) (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy (g ++ h) q - energy g p = energy g (diff q p) + energy h q := by
  rw [energy_sum, ← dirichlet hp hq]
  iring [energy g q, energy h q, energy g p]

theorem rayleigh (h : Graph) (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g p ≤ energy (g ++ h) q := by
  apply ile_of_sub_nonneg
  rw [rayleigh_gap h hp hq]
  exact add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)

/-- The same change as a polarized form, requiring both Kirchhoff systems. -/
theorem transfer (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p) :
    energy (g ++ h) q - energy g p = form h q p := by
  rw [← pairing hq (agrees_symm ha), form_append, form_comm g q, pairing hp ha]
  iring [energy g p, form h q p]

/-- Strictness is tested at the *new* solution. An arbitrary old solution
may have nonzero drops across floating components even in the equality case. -/
theorem rayleigh_eq_iff (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) :
    energy (g ++ h) q = energy g p ↔ ∀ e, e ∈ h → 0 < e.w → q e.u = q e.v := by
  constructor
  · intro eq
    apply (energy_zero_iff h q).mp
    have bound := iadd_le_add_right (energy_nonneg g (diff q p)) (energy h q)
    rw [izero_add, ← rayleigh_gap h hp ha, eq, isub_self] at bound
    exact ile_antisymm bound (energy_nonneg h q)
  · intro flat
    apply ieq_of_sub_eq_zero
    rw [transfer hp hq ha]
    exact null_orthogonal ((energy_zero_iff h q).mpr flat) p

/-- Cross-multiplied comparison of effective resistances for voltage spans
`a` on the old graph and `b` on the new graph. Zero energy represents an open circuit.
No sign assumptions on the spans are needed for this homogeneous identity. -/
theorem resistance_order (h : Graph) (a b : Int) (hp : Harmonic g s p)
    (ha : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p ≤ a * a * energy (g ++ h) q := by
  rw [← energy_mul, ← energy_mul]
  exact rayleigh h (harmonic_mul_const hp _) ha

theorem resistance_strict_iff {a b : Int} (ha : a ≠ 0) (hp : Harmonic g s p)
    (hq : Harmonic (g ++ h) s q) (he : Agrees s (mul a q) (mul b p)) :
    b * b * energy g p < a * a * energy (g ++ h) q ↔
      ¬ (∀ e, e ∈ h → 0 < e.w → q e.u = q e.v) := by
  rw [← energy_mul, ← energy_mul]
  have key := rayleigh_eq_iff (harmonic_mul_const hp b) (harmonic_mul_const hq a) he
  constructor
  · intro lt flat
    exact ine_of_gt lt (key.mpr fun e hm hw => congrArg (a * ·) (flat e hm hw))
  · intro live
    cases ilt_or_ge (energy g (mul b p)) (energy (g ++ h) (mul a q)) with
    | inl lt => exact lt
    | inr le =>
      have flat := key.mp (ile_antisymm le (rayleigh h (harmonic_mul_const hp b) he))
      exact False.elim (live fun e hm hw => imul_left_cancel_of_ne_zero ha (flat e hm hw))

end GraphRayleigh.Internal

end
