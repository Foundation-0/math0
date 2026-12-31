import QldpcHook.Base.Tanner

/-!
# Theorem A: when does a pulled-back schedule commute?

For a voltage lift by any finite group, the overlap and the X-first count of two lifted checks are the
sizes of holonomy fibres of the base.  So the lift is orthogonal and the pulled-back schedule commutes
exactly when every fibre is even in both senses.
-/

namespace QldpcHolonomy

open FinGrp

section
variable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q]
variable {G : Type} [FinGrp G] [DecidableEq G]

/-- The lifted code is a CSS code exactly when every holonomy fibre is even. -/
theorem lift_orth_iff (T : Tanner E C Q) (v : E → G) :
    (T.lift v).Orth ↔ ∀ x z k, T.fibre v x z k % 2 = 0 := by
  constructor
  · intro h x z k
    have h := h (x, one) (z, k)
    rw [T.overlap_lift, one_inv_mul] at h
    exact h
  · intro h x z
    exact (congrArg (· % 2) (T.overlap_lift v x.1 z.1 x.2 z.2)).trans (h _ _ _)

/-- The pulled-back schedule commutes exactly when every holonomy fibre has an even X-first count. -/
theorem lift_commutes_iff (T : Tanner E C Q) (v : E → G) (τ : E → Nat) :
    (T.lift v).Commutes (pull G τ) ↔ ∀ x z k, T.fibreX v τ x z k % 2 = 0 := by
  constructor
  · intro h x z k
    have h := h (x, one) (z, k)
    rw [T.xFirst_lift, one_inv_mul] at h
    exact h
  · intro h x z
    exact (congrArg (· % 2) (T.xFirst_lift v τ x.1 z.1 x.2 z.2)).trans (h _ _ _)

/-- **Theorem A.**  For every finite group `G`, abelian or not, and every voltage assignment, the lift
is a CSS code on which the pulled-back schedule commutes if and only if, for every pair of base checks
and every holonomy, the number of paths and the number of X-first paths are both even. -/
theorem holonomy_criterion (T : Tanner E C Q) (v : E → G) (τ : E → Nat) :
    ((T.lift v).Orth ∧ (T.lift v).Commutes (pull G τ)) ↔
      ∀ x z k, T.fibre v x z k % 2 = 0 ∧ T.fibreX v τ x z k % 2 = 0 := by
  rw [lift_orth_iff, lift_commutes_iff]
  exact ⟨fun h x z k => ⟨h.1 x z k, h.2 x z k⟩, fun h => ⟨fun x z k => (h x z k).1, fun x z k => (h x z k).2⟩⟩

/-- Orthogonality always descends from a lift to its base. -/
theorem orth_of_lift (T : Tanner E C Q) (v : E → G) (h : (T.lift v).Orth) : T.Orth := fun x z => by
  rw [T.overlap_split v]
  exact sum_even fun k _ => (lift_orth_iff T v).mp h x z k

/-- Commutation always descends from a lift to its base.  The converse fails; see `Witness.lean`. -/
theorem commutes_of_lift (T : Tanner E C Q) (v : E → G) (τ : E → Nat)
    (h : (T.lift v).Commutes (pull G τ)) : T.Commutes τ := fun x z => by
  rw [T.xFirst_split v]
  exact sum_even fun k _ => (lift_commutes_iff T v τ).mp h x z k

/-- If all X gates at `x` and Z gates at `z` on shared qubits have one order, for each pair `(x, z)`,
then the schedule commutes on every orthogonal lift.  In particular the circuit that does all X gates
first lifts to every CSS lift. -/
theorem commutes_lift_of_constant (T : Tanner E C Q) (v : E → G) (τ : E → Nat) (o : C → C → Bool)
    (ho : ∀ x z e f, T.path x z e f = true → decide (τ e < τ f) = o x z) (h : (T.lift v).Orth) :
    (T.lift v).Commutes (pull G τ) := by
  rw [lift_commutes_iff]
  intro x z k
  have hf := (lift_orth_iff T v).mp h x z k
  cases hc : o x z with
  | true =>
    have e : T.fibreX v τ x z k = T.fibre v x z k := T.count_congr fun e f => by
      rw [Bool.and_eq_true_iff (x := _ && _)]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [ho x z e f (Bool.and_eq_true_iff.mp h).1, hc]
    rw [e]; exact hf
  | false =>
    have e : T.fibreX v τ x z k = 0 := sum_eq_zero fun e _ => sum_eq_zero fun f _ => ind_false fun h => by
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h
      exact absurd (((ho x z e f h.1.1).trans hc).symm.trans h.2) (by decide)
    rw [e]

theorem sequential_lifts (T : Tanner E C Q) (v : E → G) (τ : E → Nat)
    (hs : ∀ e f, T.kind e = true → T.kind f = false → τ e < τ f) (h : (T.lift v).Orth) :
    (T.lift v).Commutes (pull G τ) :=
  commutes_lift_of_constant T v τ (fun _ _ => true)
    (fun _ _ e f hp => decide_eq_true (hs e f (T.path_iff.mp hp).1 (T.path_iff.mp hp).2.1)) h

end

end QldpcHolonomy
