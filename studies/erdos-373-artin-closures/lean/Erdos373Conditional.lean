import Solution

/-!
# Erdős 373 from abc: the conditional theorem and a statement check

`Solution` is the root module of the package `Erdos373Abc`
(github.com/markprizmic1-source/erdos373-abc-lean at commit
7645045cff72e79a51639cb6081b43ac8bf2e939, MIT licence, Palomar entry
PALOMAR-2026-12-10-000029). It proves `Erdos373.erdos_373.variants.of_abc`:
the abc statement of Formal Conjectures implies that `Erdos373.S` is finite.
Nothing in this file is new mathematics. It checks two things with the kernel:

* the set `Erdos373.S` of that package is, by `rfl`, the set written in
  `FormalConjectures/ErdosProblems/373.lean` (text copied below from Formal
  Conjectures at commit b160bce);
* the conditional theorem depends on the three standard axioms only.

This file needs Mathlib and the `Erdos373Abc` package, not the abc proof.
-/

open scoped Nat

namespace PostAbc

/-- The set of Formal Conjectures' `Erdos373.S`, copied from
`FormalConjectures/ErdosProblems/373.lean`. -/
abbrev fcErdos373S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-- The package's set is the Formal Conjectures set. -/
theorem erdos373S_eq : Erdos373.S = fcErdos373S := rfl

/-- The radical used by the package is Formal Conjectures' `ABC.radical`. -/
theorem abcRadical_eq (n : ℕ) : ABC.radical n = n.primeFactors.prod id := rfl

/-- The known solution `16! = 14! 5! 2!` lies in the set, so the set is not empty. -/
theorem sixteen_mem : (16, [14, 5, 2]) ∈ Erdos373.S := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end PostAbc

#print axioms Erdos373.erdos_373.variants.of_abc
#print axioms PostAbc.erdos373S_eq
#print axioms PostAbc.sixteen_mem
