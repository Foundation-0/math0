import QldpcHolonomy.Summary

/-!
# Theorem D: a gap over the group of order two with eight gates

One X-check with `H_X = [1 | 1]` and two Z-checks with `H_Z = [1+x | 1+x]` and `[1 | 1]`.  Both data qubits
have degree four.  In a depth-four schedule the X gate at a qubit is therefore in the round given by the
number of Z gates before it.  On the ℤ₂-lift, commutation makes this number equal for the two X gates of
a check, and they collide.
-/

namespace QldpcHolonomy
open FinGrp

/-- Edges `0, 1` are X gates.  Edges `2, 3` (qubit 0) and `4, 5` (qubit 1) belong to Z-check 0, and edges
`6, 7` to Z-check 1. -/
def small : Tanner (Fin 8) (Fin 2) (Fin 2) where
  kind := fun e => decide (e.val < 2)
  chk := fun e => [0, 0, 0, 0, 0, 0, 1, 1][e]
  qub := fun e => [0, 1, 0, 0, 1, 1, 0, 1][e]
  elems := fins 8
  nodup := nodup_fins 8
  complete := mem_fins

def smallVolt (e : Fin 8) : Cyc 1 := .of 1 ([0, 0, 0, 1, 0, 1, 0, 0][e])
def smallBase (e : Fin 8) : Nat := [0, 2, 2, 3, 0, 1, 1, 3][e]
def smallLift (e : Fin 8) : Nat := [0, 1, 1, 4, 2, 3, 2, 4][e]

/-- If X-check 0 and a Z-check share the two paths `(0, p)` and `(1, q)` of holonomy `k`, a commuting
schedule of the lift has the same order on both. -/
theorem small_same {σ : Fin 8 × Cyc 1 → Nat} (hc : (small.lift smallVolt).Commutes σ) (z : Fin 2) (k : Cyc 1)
    (p q : Fin 8) (hs : ∀ e f, (small.path 0 z e f && decide (hol smallVolt e f = (.of 1 0 : Cyc 1)⁻¹ᵍ * k)) = true →
      (e = 0 ∧ f = p) ∨ (e = 1 ∧ f = q))
    (hd : ∀ d d' : Bool, small.count (fun e f => (small.path 0 z e f &&
      decide (hol smallVolt e f = (.of 1 0 : Cyc 1)⁻¹ᵍ * k)) && (if e = 0 then d else d')) % 2 = 0 → d = d') :
    decide (σ (0, .of 1 0) < σ (p, k)) = decide (σ (1, .of 1 0) < σ (q, k)) := by
  refine hd _ _ ?_
  have h := hc (0, .of 1 0) (z, k)
  unfold Tanner.xFirst at h
  rw [Tanner.count_lift small smallVolt (fun p q => decide (σ p < σ q))] at h
  refine (congrArg (· % 2) (Tanner.count_congr _ fun e f => ?_)).trans h
  rw [Bool.and_eq_true_iff (x := _ && _), Bool.and_eq_true_iff (x := _ && _)]
  refine and_congr_right fun hp => ?_
  rcases hs e f hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Iff.rfl

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Finite check: in four rounds at two full qubits, equal orders put both X gates in one round. -/
theorem small_rounds : ∀ x a : Fin 4, x ≠ a → ∀ b : Fin 4, x ≠ b → a ≠ b → ∀ c : Fin 4, x ≠ c → a ≠ c → b ≠ c →
    ∀ x' : Fin 4, x ≠ x' → ∀ a' : Fin 4, x' ≠ a' → decide (x.val < a.val) = decide (x'.val < a'.val) →
    ∀ b' : Fin 4, x' ≠ b' → a' ≠ b' → decide (x.val < b.val) = decide (x'.val < b'.val) →
    ∀ c' : Fin 4, x' ≠ c' → a' ≠ c' → b' ≠ c' → ¬ decide (x.val < c.val) = decide (x'.val < c'.val) := by
  decide +kernel

/-- No commuting schedule of the lift has depth four. -/
theorem small_no_schedule {σ : Fin 8 × Cyc 1 → Nat} (hp : (small.lift smallVolt).Proper σ) (hD : Depth σ 4) :
    ¬ (small.lift smallVolt).Commutes σ := fun hc => by
  have ne : ∀ p q : Fin 8 × Cyc 1, p ≠ q → (small.lift smallVolt).Touch p q →
      (⟨σ p, hD p⟩ : Fin 4) ≠ ⟨σ q, hD q⟩ := fun p q h ht he => hp p q h ht (congrArg Fin.val he)
  have qb : ∀ p q : Fin 8 × Cyc 1, p ≠ q → (small.lift smallVolt).qub p = (small.lift smallVolt).qub q →
      (⟨σ p, hD p⟩ : Fin 4) ≠ ⟨σ q, hD q⟩ := fun p q h ht => ne p q h (Or.inr ht)
  exact small_rounds ⟨σ (0, .of 1 0), hD _⟩ ⟨σ (2, .of 1 0), hD _⟩ (qb _ _ (by decide) (by decide))
    ⟨σ (3, .of 1 1), hD _⟩ (qb _ _ (by decide) (by decide)) (qb _ _ (by decide) (by decide))
    ⟨σ (6, .of 1 0), hD _⟩ (qb _ _ (by decide) (by decide)) (qb _ _ (by decide) (by decide))
    (qb _ _ (by decide) (by decide))
    ⟨σ (1, .of 1 0), hD _⟩ (ne _ _ (by decide) (Or.inl ⟨by decide, by decide⟩))
    ⟨σ (4, .of 1 0), hD _⟩ (qb _ _ (by decide) (by decide)) (small_same hc 0 (.of 1 0) 2 4 (by decide) (by decide))
    ⟨σ (5, .of 1 1), hD _⟩ (qb _ _ (by decide) (by decide)) (qb _ _ (by decide) (by decide))
    (small_same hc 0 (.of 1 1) 3 5 (by decide) (by decide))
    ⟨σ (7, .of 1 0), hD _⟩ (qb _ _ (by decide) (by decide)) (qb _ _ (by decide) (by decide))
    (qb _ _ (by decide) (by decide)) (small_same hc 1 (.of 1 0) 6 7 (by decide) (by decide))

/-- **A gap with eight gates over ℤ₂.**  The base has eight gates and a commuting schedule of depth four.
Its ℤ₂-lift is a CSS code without parallel edges, and a commuting schedule of depth `D` exists on the lift
if and only if `5 ≤ D`, whether or not it is pulled back from the base. -/
theorem z2_gap : small.elems.length = 8 ∧ small.Schedulable 4 ∧ (small.lift smallVolt).Orth ∧
    (small.lift smallVolt).Simple ∧ (∀ D, (small.lift smallVolt).Schedulable D ↔ 5 ≤ D) ∧
    ∀ D, LiftSchedulable small smallVolt D ↔ 5 ≤ D := by
  have lower : ∀ D, (small.lift smallVolt).Schedulable D → 5 ≤ D := by
    rintro D ⟨σ, h1, h2, h3⟩
    have h := checkDeg_le_depth (small.lift smallVolt) h1 h2 false (0, .of 1 0)
    rw [Tanner.checkDeg_lift] at h
    refine Nat.lt_of_le_of_ne (show 4 ≤ D from h) fun e => ?_
    subst e
    exact small_no_schedule h1 h2 h3
  have upper : ∀ D, 5 ≤ D → LiftSchedulable small smallVolt D := fun D h => by
    refine ⟨smallLift, ?_, Depth.mono (D := 5) ?_ h, (lift_commutes_iff _ _ _).mpr ?_⟩
    · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
    · unfold Depth; decide
    · exact show ∀ (x z : Fin 2) (k : Fin 2), small.fibreX smallVolt smallLift x z k % 2 = 0 by decide
  refine ⟨by decide, ⟨smallBase, ?_, ?_, ?_⟩, (lift_orth_iff _ _).mpr ?_, simple_lift _ _ ?_,
    fun D => ⟨lower D, fun h => (upper D h).schedulable⟩, fun D => ⟨fun h => lower D h.schedulable, upper D⟩⟩
  · unfold Tanner.Proper Tanner.Touch Tanner.SameCheck; decide
  · unfold Depth; decide
  · unfold Tanner.Commutes; decide
  · exact show ∀ (x z : Fin 2) (k : Fin 2), small.fibre smallVolt x z k % 2 = 0 by decide
  · unfold Tanner.SameCheck; decide

end QldpcHolonomy
