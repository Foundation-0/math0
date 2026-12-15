/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Rayleigh

@[expose] public section

/-! Two-channel Gram inequality. The channels may use *different* potentials
on the same vertex set. No strict-definiteness assumption enters the proof. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

theorem square_expansion (g : Graph) (x y : Voltage) (a b : Int) :
    energy g (diff (mul a x) (mul b y)) =
      a * a * energy g x - 2 * a * b * form g x y + b * b * energy g y := by
  unfold energy
  rw [form_diff, form_diff_right, form_diff_right, form_mul, form_mul, form_mul, form_mul,
    form_mul_right, form_mul_right, form_mul_right, form_mul_right, form_comm g y x]
  iring [a, b, form g x x, form g x y, form g y y]

theorem diff_energy (g : Graph) (x y : Voltage) :
    energy g (diff x y) = energy g x - 2 * form g x y + energy g y := by
  unfold energy
  rw [form_diff, form_diff_right, form_diff_right, form_comm g y x]
  iring [form g x x, form g x y, form g y y]

theorem sum_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have la := iadd_le_add_left hb a
  have lb := iadd_le_add_right ha b
  rw [h, iadd_zero] at la
  rw [h, izero_add] at lb
  exact ⟨ile_antisymm la ha, ile_antisymm lb hb⟩

theorem gram_sum (g h : Graph) (x y u v : Voltage) :
    (form g x u + form h y v) * (form g x u + form h y v) ≤
      (energy g x + energy h y) * (energy g u + energy h v) := by
  let A := energy g x + energy h y
  let B := form g x u + form h y v
  let D := energy g u + energy h v
  change B * B ≤ A * D
  cases ilt_or_ge 0 D with
  | inr le =>
    have hz := ile_antisymm le (add_nonneg (energy_nonneg g u) (energy_nonneg h v))
    have z := sum_zero (energy_nonneg g u) (energy_nonneg h v) hz
    have hb : B = 0 := by
      unfold B
      rw [form_comm, form_comm h, null_orthogonal z.1, null_orthogonal z.2, izero_add]
    rw [hz, hb, imul_zero, imul_zero]
    exact ile_refl _
  | inl pos =>
    have hh := add_nonneg
      (energy_nonneg g (diff (mul D x) (mul B u)))
      (energy_nonneg h (diff (mul D y) (mul B v)))
    rw [square_expansion, square_expansion] at hh
    have collect (d b : Int) :
        (d * d * energy g x - 2 * d * b * form g x u + b * b * energy g u) +
        (d * d * energy h y - 2 * d * b * form h y v + b * b * energy h v) =
        d * d * A - 2 * d * b * B + b * b * D := by
      unfold A B D
      iring [d, b, energy g x, energy h y, energy g u, energy h v, form g x u, form h y v]
    rw [collect, show D * D * A - 2 * D * B * B + B * B * D = (A * D - B * B) * D by iring [A, B, D]] at hh
    apply ile_of_mul_le_mul_right pos
    rw [isub_mul] at hh
    exact ile_of_sub_nonneg hh

theorem gram (g : Graph) (x u : Voltage) :
    form g x u * form g x u ≤ energy g x * energy g u := by
  have h := gram_sum g [] x x u u
  change (form g x u + 0) * (form g x u + 0) ≤ (energy g x + 0) * (energy g u + 0) at h
  rw [iadd_zero, iadd_zero, iadd_zero] at h
  exact h

end GraphRayleigh.Internal

end
