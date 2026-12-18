/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import Erdos1082.Defs

public section

/-! Kernel evaluation of the six terminal tables, the prefix induction and the case split. -/

namespace Erdos1082.Internal.Tail
open Erdos1082.Tail

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
theorem pass1 : valid 1 80 80 row1 = true := by decide +kernel
theorem pass2 : valid 2 157 157 row2 = true := by decide +kernel
theorem pass3 : valid 3 234 234 row3 = true := by decide +kernel
theorem pass4 : valid 4 314 314 row4 = true := by decide +kernel
theorem pass5 : valid 5 390 390 row5 = true := by decide +kernel
theorem pass6 : valid 6 468 800 row6 = true := by decide +kernel

theorem exclude (d n M : Nat) (xs : List Step) (cert : valid d n M xs = true) :
    ¬ feasible d n M := by
  rintro ⟨cost, cap, charge⟩
  have aux : ∀ ys : List Step, ∀ i paid prev : Nat, i ≤ M →
      paid ≤ prefixCost cost n i → (i = 0 ∨ prev ≤ cost (i-1)) →
      check d n M i paid prev ys = true → False := by
    intro ys
    induction ys with
    | nil =>
      intro i paid prev hi hp _ h
      rw [check, decide_eq_true_eq] at h
      have hc := cap i hi
      omega
    | cons r rs ih =>
      intro i paid prev hi hp ht h
      rw [check, Bool.and_eq_true] at h
      have hr := charge i paid prev r hp ht h.1
      have hmore : i+1 ≤ M := by
        have hs := h.1
        unfold step at hs
        dsimp only at hs
        rw [decide_eq_true_eq] at hs
        have hs' := hs.1
        split at hs' <;> omega
      apply ih (i+1) (paid+r.2*n*n) r.2 hmore _ (Or.inr hr) h.2
      rw [prefixCost]
      exact Nat.add_le_add hp (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hr))
  exact aux xs 0 0 precision (Nat.zero_le _) (Nat.zero_le _) (Or.inl rfl) cert

theorem bound (n k : Nat) (rounding : n+1 ≤ 3*k) (geometry : inputs n k) :
    79*n < 234*k := by
  rcases geometry with ⟨a,b,c,d,e,f⟩
  have h1 := exclude _ _ _ _ pass1
  have h2 := exclude _ _ _ _ pass2
  have h3 := exclude _ _ _ _ pass3
  have h4 := exclude _ _ _ _ pass4
  have h5 := exclude _ _ _ _ pass5
  have h6 := exclude _ _ _ _ pass6
  have a1 : ¬(3*k = n+1 ∧ 80 ≤ n) := fun h => h1 (a h.1 h.2)
  have a2 : ¬(3*k = n+2 ∧ 157 ≤ n) := fun h => h2 (b h.1 h.2)
  have a3 : ¬(3*k = n+3 ∧ 234 ≤ n) := fun h => h3 (c h.1 h.2)
  have a4 : ¬(3*k = n+4 ∧ 314 ≤ n) := fun h => h4 (d h.1 h.2)
  have a5 : ¬(3*k = n+5 ∧ 390 ≤ n) := fun h => h5 (e h.1 h.2)
  have a6 : ¬(n+6 ≤ 3*k ∧ 468 ≤ n ∧ n ≥ 78*(3*k-n)) := fun h => h6 (f h.1 h.2.1 h.2.2)
  omega

end Erdos1082.Internal.Tail
