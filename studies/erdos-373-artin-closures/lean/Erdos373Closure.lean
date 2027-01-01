import Theorems.Abc
import Erdos373Conditional

/-!
# Erdős 373, with the abc hypothesis discharged

`Erdos373.erdos_373 : Erdos373.S.Finite` is the statement Formal Conjectures
marks `research open` (`FormalConjectures/ErdosProblems/373.lean`). It follows
by composing two proofs written by other people:

* `Theorems.abc_finite`, from github.com/lsernau/abc-lean at commit
  6b1a33c1a32933e35fb9584b09ac00f74f4eea16;
* `Erdos373.erdos_373.variants.of_abc`, from the package `Erdos373Abc`
  (see `Erdos373Conditional.lean`).

The only work here is the passage from the upstream abc statement to the
Formal Conjectures one, which has a set-pairwise coprimality guard. That step
is the same as `fc_abc` in `studies/abc-erdos-closures/lean/FCBridge.lean` of
this repository, repeated here so that this package builds on its own.
-/

open scoped Nat

namespace PostAbc

/-- The abc statement of Formal Conjectures (`ABC.abc`), from the upstream proof. -/
theorem fcAbc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite := by
  refine (Theorems.abc_finite hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, _, pairs, eq, lt⟩
  have hac : a.Coprime c := pairs (by simp) (by simp) (by omega)
  rw [← eq, Nat.coprime_self_add_right] at hac
  exact ⟨ha, hb, hac, eq, by
    simpa [ABC.radical, Nat.radical_eq_prod_primeFactors] using lt⟩

end PostAbc

namespace Erdos373

/-- **Erdős Problem 373.** The equation `n! = a₁! ⋯ a_k!` with
`n - 1 > a₁ ≥ ⋯ ≥ a_k ≥ 2` has only finitely many solutions. -/
theorem erdos_373 : S.Finite := erdos_373.variants.of_abc PostAbc.fcAbc

end Erdos373

namespace PostAbc

/-- The same theorem, stated on the set copied from Formal Conjectures. -/
theorem fc_erdos_373 : fcErdos373S.Finite := Erdos373.erdos_373

end PostAbc

#print axioms PostAbc.fcAbc
#print axioms Erdos373.erdos_373
#print axioms PostAbc.fc_erdos_373
