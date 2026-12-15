/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Basic

@[expose] public section

/-! Dirichlet's principle, including the nullspace when components float. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

theorem form_diff_right (g : Graph) (v p q : Voltage) :
    form g v (diff p q) = form g v p - form g v q := by
  rw [form_comm, form_diff, form_comm g p, form_comm g q]

theorem form_mul_right (g : Graph) (v : Voltage) (a : Int) (p : Voltage) :
    form g v (mul a p) = a * form g v p := by
  rw [form_comm, form_mul, form_comm]

theorem add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  (izero_add 0) ▸ iadd_le_add ha hb

private theorem edge_nonneg (e : Edge) (p : Voltage) :
    0 ≤ (e.w : Int) * drop e p * drop e p := by
  rw [imul_assoc]
  exact imul_nonneg (iofNat_nonneg _) (isq_nonneg _)

theorem energy_nonneg (g : Graph) (p : Voltage) : 0 ≤ energy g p := by
  induction g with
  | nil => exact ile_refl 0
  | cons e _ ih => exact add_nonneg (edge_nonneg e p) ih

theorem split_mem {α : Type} {e a : α} {s : List α} (h : e ∈ a :: s) :
    e = a ∨ e ∈ s :=
  List.Mem.casesOn (motive := fun l _ => l = a :: s → e = a ∨ e ∈ s) h
    (fun _ he => .inl (List.cons.inj he).1)
    (fun _ _ hk he => .inr ((List.cons.inj he).2 ▸ hk)) rfl

private theorem edge_vanish {e : Edge} {p : Voltage} (h : 0 < e.w → p e.u = p e.v)
    (q : Voltage) : (e.w : Int) * drop e p * drop e q = 0 := by
  cases Nat.eq_zero_or_pos e.w with
  | inl hz => rw [hz, show (↑(0 : Nat) : Int) = 0 from rfl, izero_mul, izero_mul]
  | inr hw => rw [show drop e p = 0 from isub_eq_zero_of_eq (h hw), imul_zero, izero_mul]

private theorem orthogonal_of_flat (g : Graph) (p q : Voltage)
    (h : ∀ e, e ∈ g → 0 < e.w → p e.u = p e.v) : form g p q = 0 := by
  induction g with
  | nil => rfl
  | cons e es ih =>
    change _ + form es p q = 0
    rw [edge_vanish (h e (.head _)), izero_add]
    exact ih (fun a ha => h a (.tail _ ha))

theorem energy_zero_iff (g : Graph) (p : Voltage) :
    energy g p = 0 ↔ ∀ e, e ∈ g → 0 < e.w → p e.u = p e.v := by
  refine ⟨?_, orthogonal_of_flat g p p⟩
  induction g with
  | nil => exact fun _ _ h => False.elim (List.not_mem_nil h)
  | cons a es ih =>
    intro hz e he hw
    change (a.w : Int) * drop a p * drop a p + energy es p = 0 at hz
    cases split_mem he with
    | inl eq =>
      subst e
      cases Decidable.em (p a.u = p a.v) with
      | inl eq => exact eq
      | inr ne =>
        have h : 0 < (a.w : Int) * drop a p * drop a p := by
          rw [imul_assoc]
          exact imul_pos (iofNat_pos_of_pos hw) (isq_pos_of_ne_zero (fun h => ne (ieq_of_sub_eq_zero h)))
        have bad := iadd_lt_add_of_lt_of_le h (energy_nonneg es p)
        rw [hz, izero_add] at bad
        exact False.elim (ilt_irrefl _ bad)
    | inr hm =>
      have ht := iadd_le_add_right (edge_nonneg a p) (energy es p)
      rw [hz, izero_add] at ht
      exact ih (ile_antisymm ht (energy_nonneg es p)) e hm hw

theorem null_orthogonal {g : Graph} {p : Voltage} (h : energy g p = 0) (q : Voltage) :
    form g p q = 0 :=
  orthogonal_of_flat g p q ((energy_zero_iff g p).mp h)

variable {g : Graph} {s : List Nat} {p q : Voltage}

theorem agrees_symm (h : Agrees s p q) : Agrees s q p := fun i hi => (h i hi).symm

theorem agrees_free (h : Agrees s p q) : Free s (diff p q) :=
  fun i hi => isub_eq_zero_of_eq (h i hi)

theorem pairing (hp : Harmonic g s p) (hq : Agrees s q p) :
    form g p q = energy g p := by
  have h := hp _ (agrees_free hq)
  rw [form_diff_right] at h
  exact ieq_of_sub_eq_zero h

/-- Exact excess energy of every boundary-preserving competitor. -/
theorem dirichlet (hp : Harmonic g s p) (hq : Agrees s q p) :
    energy g q - energy g p = energy g (diff q p) := by
  change _ = form g (diff q p) (diff q p)
  rw [form_diff, hp _ (agrees_free hq), form_diff_right, form_comm g q p, pairing hp hq]
  exact (iadd_zero _).symm

theorem minimum (hp : Harmonic g s p) (hq : Agrees s q p) : energy g p ≤ energy g q := by
  apply ile_of_sub_nonneg
  rw [dirichlet hp hq]
  exact energy_nonneg _ _

end GraphRayleigh.Internal

end
