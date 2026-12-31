/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace LoopedCircuitExact

/-- At distance n+1 the parent is at n and a child is at n+2.
A priority rule can choose between parents once these labels are distinct. -/
def separates (n m : Nat) : Prop :=
  n % m ≠ (n+1) % m ∧ (n+1) % m ≠ (n+2) % m ∧ n % m ≠ (n+2) % m

theorem bipartite_mod3_min_modulus (n m : Nat) (hm : 0 < m) :
    n % 2 = (n+2) % 2 ∧ separates n 3 ∧ (separates n m ↔ 3 ≤ m) := by
  unfold separates
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro h
    by_cases h1 : m = 1
    · subst m
      omega
    by_cases h2 : m = 2
    · subst m
      omega
    omega
  · intro h
    have sep (x k : Nat) (hk : 0 < k) (hkm : k < m) : x % m ≠ (x+k) % m := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hkm]
      have := Nat.mod_lt x hm
      by_cases hh : x % m + k < m
      · rw [Nat.mod_eq_of_lt hh]
        omega
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ x % m + k),
        Nat.mod_eq_of_lt (by omega : x % m + k - m < m)]
      omega
    exact ⟨sep n 1 (by decide) (by omega), sep (n+1) 1 (by decide) (by omega),
      sep n 2 (by decide) (by omega)⟩

/-- Perturbation p/d. The ramp is ReLU(z) - ReLU(z-1) at
z = 2(x+p/d) - 1/2. The output has denominator 2d. -/
def tau (x p d : Int) : Int :=
  let z := 4 * (x*d + p) - d
  max z 0 - max (z - 2*d) 0

theorem tau_gate_quarter_margin (p d : Int) (hd : 0 < d) :
    ((tau 0 p d = 0 ∧ tau 1 p d = 2*d) ↔ 4*p.natAbs ≤ d) ∧
    (d < 4*p → 0 < tau 0 p d) ∧ (4*p < -d → tau 1 p d < 2*d) := by
  simp only [tau, Int.zero_mul, Int.one_mul]
  omega

theorem ramp_witness : tau 0 1 4 = 0 ∧ tau 1 (-1) 4 = 8 ∧ tau 0 1 2 = 2 := by
  decide

end LoopedCircuitExact
