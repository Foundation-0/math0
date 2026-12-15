/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Gram

@[expose] public section

/-! Rational response bounds for a conductance bundle. Inputs `p`, `q`, `r` use
one common voltage denominator. `mG + nH` clears the contrast `t = n / m`,
so the measured gain `F` is `m` times the gain at `t`. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

theorem mix_energy (m n : Nat) (g h : Graph) (u : Voltage) :
    energy (mix m n g h) u = m * energy g u + n * energy h u := by
  unfold mix
  rw [energy_sum, energy_scale, energy_scale]

variable {g h : Graph} {s : List Nat} {p q r : Voltage}

private theorem cost (m n : Nat) (h : Graph) (hp : Harmonic g s p) (hr : Agrees s r p) :
    gain m n g h p r = m * energy g (diff r p) + n * energy h r := by
  unfold gain
  rw [mix_energy, ← dirichlet hp hr]
  iring [↑m, ↑n, energy g r, energy h r, energy g p]

/-- The finite-difference data obey the same Gram constraint as the endpoint
voltage drops. In particular the synthesis hypotheses are necessary in the
nondegenerate regime. -/
theorem observation_gram (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) :
    let B := energy (g ++ h) q - energy g p
    0 ≤ energy h q ∧ energy h q ≤ B ∧ B ≤ energy h p ∧ B * B ≤ energy h p * energy h q := by
  refine ⟨energy_nonneg h q, ?_, ?_, ?_⟩
  · rw [rayleigh_gap h hp ha]
    have hle := iadd_le_add_right (energy_nonneg g (diff q p)) (energy h q)
    rw [izero_add] at hle
    exact hle
  · have hle := minimum hq (agrees_symm ha)
    rw [energy_sum g h p] at hle
    apply ile_of_sub_nonneg
    rw [show energy h p - (energy (g ++ h) q - energy g p) =
      (energy g p + energy h p) - energy (g ++ h) q by
        iring [energy h p, energy g p, energy (g ++ h) q]]
    exact isub_nonneg_of_le hle
  · rw [transfer hp hq ha, form_comm]
    exact gram h p q

private theorem cross (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Agrees s r p) :
    form g (diff r p) (diff q p) + form h r q = energy (g ++ h) q - energy g p := by
  have hz := hq _ (agrees_free hr)
  rw [form_append, form_diff_right h] at hz
  rw [transfer hp hq ha, form_comm g, form_diff, hp _ (agrees_free hr), form_comm h]
  apply ieq_of_sub_eq_zero
  calc
    _ = form g q (diff r p) + (form h q r - form h q p) := by
      iring [form g q (diff r p), form h q r, form h q p]
    _ = 0 := hz

private theorem old_cost (hp : Harmonic g s p) (ha : Agrees s q p) (h : Graph) :
    energy g (diff q p) = energy (g ++ h) q - energy g p - energy h q := by
  rw [rayleigh_gap h hp ha]
  iring [energy g (diff q p), energy h q]

/-- A lower bound valid even when `r` is only a trial voltage. Use a dual test
with channels `n(q - p)` and `m q` in the weighted sum of the two forms. -/
theorem lower_bound {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Agrees s r p) :
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    (m : Int) * n * B * B ≤ gain m n g h p r * (n * (B - D) + m * D) := by
  let u := diff q p
  let v := diff r p
  let B := energy (g ++ h) q - energy g p
  let D := energy h q
  have test := gram_sum (scale m g) (scale n h) v r (mul n u) (mul m q)
  have mid :
      form (scale m g) v (mul n u) + form (scale n h) r (mul m q) = (m : Int) * n * B := by
    rw [form_scale, form_scale, form_mul_right, form_mul_right]
    calc
      _ = (m : Int) * n * (form g v u + form h r q) := by
        iring [↑m, ↑n, form g v u, form h r q]
      _ = _ := congrArg ((m : Int) * n * ·) (cross hp hq ha hr)
  have norm : energy (scale m g) (mul n u) + energy (scale n h) (mul m q) =
      (n * (B - D) + m * D) * ((m : Int) * n) := by
    rw [energy_scale, energy_scale, energy_mul, energy_mul, show energy g u = B - D from old_cost hp ha h]
    change _ + (n : Int) * ((m : Int) * m * D) = _
    iring [↑m, ↑n, B, D]
  have c : energy (scale m g) v + energy (scale n h) r = gain m n g h p r := by
    rw [energy_scale, energy_scale, cost m n h hp hr]
  rw [mid, norm, c] at test
  have pos : (0 : Int) < (m : Int) * n := imul_pos (iofNat_pos_of_pos hm) (iofNat_pos_of_pos hn)
  change (m : Int) * n * B * B ≤ gain m n g h p r * (n * (B - D) + m * D)
  apply ile_of_mul_le_mul_right pos
  rw [imul_assoc (gain _ _ _ _ _ _), show (m : Int) * n * B * B * ((m : Int) * n) = (m : Int) * n * B * ((m : Int) * n * B) by
    iring [↑m, ↑n, B]]
  exact test

/-- The upper slack is exactly a Gram determinant of two interior variations. -/
theorem defect_identity {m n : Nat} (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let k := mix m n g h
    defect m n (energy h p) (energy (g ++ h) q - energy g p) (energy h q) (gain m n g h p r) =
      energy k (diff p r) * energy k (diff q p) -
        form k (diff p r) (diff q p) * form k (diff p r) (diff q p) := by
  let A := energy h p
  let B := energy (g ++ h) q - energy g p
  let D := energy h q
  let Y := m * (B - D) + n * (A - 2 * B + D)
  let F := gain m n g h p r
  let k := mix m n g h
  have key : form h q p = B := (transfer hp hq ha).symm
  have norm : energy k (diff q p) = Y := by
    rw [mix_energy, old_cost hp ha h, diff_energy, key]
    change (m : Int) * (B - D) + n * (D - 2 * B + A) = _
    unfold Y
    iring [↑m, ↑n, A, B, D]
  have err : energy k (diff p r) = n * A - F := by
    rw [← dirichlet hr (agrees_symm hb), mix_energy]
    unfold F gain A
    iring [↑m, ↑n, energy g p, energy h p, energy (mix m n g h) r]
  have inner : form k (diff p r) (diff q p) = n * (B - A) := by
    rw [form_diff, hr _ (agrees_free ha)]
    unfold k mix
    rw [form_append, form_scale, form_scale, hp _ (agrees_free ha), form_diff_right, form_comm h p q, key]
    change (m : Int) * 0 + n * (B - A) - 0 = _
    iring [↑m, ↑n, A, B]
  change defect m n A B D F = energy k (diff p r) * energy k (diff q p) -
    form k (diff p r) (diff q p) * form k (diff p r) (diff q p)
  rw [norm, err, inner]
  change (n * A * Y - (n : Int) * n * (A - B) * (A - B)) - F * Y =
    (n * A - F) * Y - n * (B - A) * (n * (B - A))
  iring [↑n, A, B, Y, F]

/-- A tighter upper bound than testing with `p` or `q` alone. The direction `q - p`
is used as a test in the new graph, so the bound also works at singularity. -/
theorem upper_bound {m n : Nat} (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q)
    (ha : Agrees s q p) (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) :
    let A := energy h p
    let B := energy (g ++ h) q - energy g p
    let D := energy h q
    let Y := m * (B - D) + n * (A - 2 * B + D)
    gain m n g h p r * Y ≤ n * A * Y - (n : Int) * n * (A - B) * (A - B) := by
  apply ile_of_sub_nonneg
  change 0 ≤ defect m n (energy h p) (energy (g ++ h) q - energy g p)
    (energy h q) (gain m n g h p r)
  rw [defect_identity hp hq ha hr hb]
  exact isub_nonneg_of_le (gram _ _ _)

end GraphRayleigh.Internal

end
