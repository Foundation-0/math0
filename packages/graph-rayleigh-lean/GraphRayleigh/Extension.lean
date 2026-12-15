/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Dirichlet

@[expose] public section

/-! Fraction-free harmonic extension by orthogonalizing one free vertex at a time.
A zero pivot means that its residual direction is in the energy nullspace.
The construction requires neither connectedness nor invertibility. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

def spike (i : Nat) : Voltage := fun j => if j = i then 1 else 0

private theorem reduce_test {s : List Nat} {i : Nat} {v w : Voltage} {e : Int}
    (hv : Free (i :: s) v) (hw : Agrees s w (mul e (spike i))) :
    Free s (diff (mul e v) (mul (v i) w)) := by
  intro j hj
  change e * v j - v i * w j = 0
  rw [hw j hj]
  unfold mul spike
  cases Decidable.em (j = i) with
  | inl he =>
    subst j
    rw [ite_eq_left rfl, imul_one, imul_comm, isub_self]
  | inr he =>
    have hn : j ∉ i :: s := fun h => (split_mem h).elim he hj
    rw [ite_eq_right he, hv j hn, imul_zero, imul_zero, isub_self]

private theorem add_vertex {g : Graph} {s : List Nat} {i : Nat} {e : Int} {w z : Voltage}
    (he : 0 < e) (hw : Agrees s w (mul e (spike i)))
    (hz : Harmonic g s z) (ho : form g z w = 0) : Harmonic g (i :: s) z := by
  intro v hv
  have h := hz _ (reduce_test hv hw)
  rw [form_diff_right, form_mul_right, form_mul_right, ho, imul_zero] at h
  exact imul_left_cancel_of_ne_zero (ine_of_gt he)
    ((ieq_of_sub_eq_zero h).trans (imul_zero e).symm)

/-- For *every* boundary vector, return a positive common denominator and a
harmonic numerator. No hypothesis on the graph, pins or elimination order. -/
theorem harmonic_extension (g : Graph) (s : List Nat) (p : Voltage) :
    ∃ (d : Int) (q : Voltage), 0 < d ∧ Agrees s q (mul d p) ∧ Harmonic g s q := by
  induction s generalizing p with
  | nil =>
    refine ⟨1, p, iofNat_pos_of_pos (Nat.zero_lt_succ 0), fun j _ => (ione_mul _).symm, ?_⟩
    intro v hv
    rw [form_comm]
    apply null_orthogonal
    exact (energy_zero_iff g v).mpr fun a _ _ =>
      (hv a.u List.not_mem_nil).trans (hv a.v List.not_mem_nil).symm
  | cons i s ih =>
    obtain ⟨d, q, hd, hq, hq'⟩ := ih p
    obtain ⟨e, w, he, hw, hw'⟩ := ih (spike i)
    have tail : ∀ j, j ∉ i :: s → j ∉ s := fun _ h h' => h (.tail _ h')
    cases ilt_or_ge 0 (energy g w) with
    | inr h =>
      refine ⟨d, q, hd, fun j hj => hq j (tail j hj), add_vertex he hw hq' ?_⟩
      rw [form_comm]
      exact null_orthogonal (ile_antisymm h (energy_nonneg g w)) q
    | inl h =>
      let a := energy g w
      let b := form g q w
      refine ⟨a * d, diff (mul a q) (mul b w), imul_pos h hd, ?_, add_vertex he hw ?_ ?_⟩
      · intro j hj
        have hn : j ≠ i := fun eq => hj (eq.symm ▸ List.Mem.head s)
        change a * q j - b * w j = a * d * p j
        rw [hq j (tail j hj), hw j (tail j hj)]
        unfold mul spike
        rw [ite_eq_right hn, imul_zero, imul_zero, imul_assoc]
        exact iadd_zero _
      · intro v hv
        rw [form_diff, form_mul, form_mul, hq' v hv, hw' v hv, imul_zero, imul_zero, isub_self]
      · rw [form_diff, form_mul, form_mul]
        exact isub_eq_zero_of_eq (imul_comm a b)

theorem harmonic_mul_const {g : Graph} {s : List Nat} {p : Voltage}
    (h : Harmonic g s p) (d : Int) : Harmonic g s (mul d p) := by
  intro v hv
  rw [form_mul, h v hv, imul_zero]

/-- Simultaneous integer representatives for all three response experiments. -/
theorem common_extension (g h k : Graph) (s : List Nat) (u : Voltage) :
    ∃ (d : Int) (p q r : Voltage), 0 < d ∧ Agrees s p (mul d u) ∧
      Agrees s q p ∧ Agrees s r p ∧ Harmonic g s p ∧ Harmonic h s q ∧ Harmonic k s r := by
  obtain ⟨a, p, ha, hpa, hp⟩ := harmonic_extension g s u
  obtain ⟨b, q, hb, hqb, hq⟩ := harmonic_extension h s u
  obtain ⟨c, r, hc, hrc, hr⟩ := harmonic_extension k s u
  refine ⟨a * b * c, mul (b * c) p, mul (a * c) q, mul (a * b) r, imul_pos (imul_pos ha hb) hc,
    ?_, ?_, ?_, harmonic_mul_const hp _, harmonic_mul_const hq _, harmonic_mul_const hr _⟩
  · intro i hi
    unfold mul
    rw [hpa i hi]
    unfold mul
    iring [a, b, c, u i]
  · intro i hi
    unfold mul
    rw [hpa i hi, hqb i hi]
    unfold mul
    iring [a, b, c, u i]
  · intro i hi
    unfold mul
    rw [hpa i hi, hrc i hi]
    unfold mul
    iring [a, b, c, u i]

end GraphRayleigh.Internal

end
