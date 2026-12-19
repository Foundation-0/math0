import Theorems.Abc
import Erdos977FromAbc

/-! The finite-triples type of FormalConjectures/Wikipedia/ABC.lean, with
its local radical unfolded. In particular the guard is set-pairwise. -/
theorem fc_abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < c}.Finite := by
  refine (Theorems.abc_finite hε).subset ?_
  rintro ⟨a,b,c⟩ ⟨ha,hb,_,pairs,eq,lt⟩
  have hac : a.Coprime c := pairs (by simp) (by simp) (by omega)
  rw [← eq, Nat.coprime_self_add_right] at hac
  exact ⟨ha, hb, hac, eq, by simpa [Nat.radical_eq_prod_primeFactors] using lt⟩

theorem Erdos977.erdos_977.variants.factorial :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n)
      Filter.atTop Filter.atTop := Erdos977.factorial_of_abc (@Theorems.abc)

#print axioms fc_abc
#print axioms Erdos977.erdos_977.variants.factorial
