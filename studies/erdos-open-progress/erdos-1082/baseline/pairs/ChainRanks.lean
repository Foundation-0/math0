prelude
import Init.Omega
import Init.RCases
/- The two discrete arguments for the comparison theorem in order.md. -/
namespace ChainRanks

/-- On m sites, an integer rank in the range 1,...,m-1, strictly increasing
under either one-step enlargement, is equal to the index gap. -/
theorem rank_eq_gap {m : Nat} (r : Nat → Nat → Nat)
    (range : ∀ i j, i < j → j < m → 0 < r i j ∧ r i j < m)
    (right : ∀ i j, i < j → j+1 < m → r i j < r i (j+1))
    (left : ∀ i j, i+1 < j → j < m → r (i+1) j < r i j)
    (i j : Nat) (hij : i < j) (hj : j < m) : r i j = j-i := by
  have low : ∀ k, i < k → k < m → k-i ≤ r i k := by
    intro k
    induction k with
    | zero => omega
    | succ a ih =>
      intro h u
      by_cases h' : i < a
      · have x := ih h' (by omega)
        have y := right i a h' u
        omega
      · have x := (range i (a+1) h u).1
        omega
  have high : ∀ k, k < j → r k j ≤ j-k := by
    have top : ∀ t, 0 < m - t → m - t < m → r 0 (m-t) ≤ m-t := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        intro h u
        by_cases ht : t = 0
        · have x := (range 0 (m-(t+1)) h u).2
          omega
        · have x := ih (by omega) (by omega)
          have y := right 0 (m-(t+1)) h (by omega)
          rw [show m-(t+1)+1 = m-t by omega] at y
          omega
    intro k
    induction k with
    | zero =>
      intro h
      have x := top (m-j) (by omega) (by omega)
      rw [show m-(m-j)=j by omega] at x
      omega
    | succ a ih =>
      intro u
      have x := ih (by omega)
      have y := left a j u hj
      omega
  have x := low j hij hj
  have y := high i hij
  omega

/-- A long increasing run whose jumps can exceed one only in high
ranks must contain three consecutive ranks. -/
theorem three_consecutive {m s : Nat} (r : Nat → Nat)
    (hm : 9 ≤ m) (hs : m ≤ 2*s)
    (bounded : ∀ i, i < s → r i < m)
    (incr : ∀ i, i+1 < s → r i < r (i+1))
    (slow : ∀ i, i+1 < s → r i < (2*m-3)/3 → r (i+1) = r i + 1) :
    ∃ i, i+2 < s ∧ r (i+1) = r i + 1 ∧ r (i+2) = r i + 2 := by
  apply Classical.byContradiction
  intro h
  have first : (2*m-3)/3 ≤ r 0 + 1 := by
    by_cases h' : (2*m-3)/3 ≤ r 0 + 1
    · exact h'
    · have h0 : r 1 = r 0 + 1 := slow 0 (by omega) (by omega)
      have h1 : r (0+2) = r 1 + 1 := slow 1 (by omega) (by omega)
      exact False.elim (h ⟨0, by omega, h0, by omega⟩)
  have step : ∀ i, i+2 < s → r i + 3 ≤ r (i+2) := by
    intro i hi
    have u := incr i (by omega)
    have v : r (i+1) < r (i+2) := incr (i+1) hi
    by_cases k : r i + 3 ≤ r (i+2)
    · exact k
    · exact False.elim (h ⟨i, hi, by omega, by omega⟩)
  have growth : ∀ i, i < s → 2*r 0 + 3*i ≤ 2*r i + 1 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases e : i ≤ 1
      · have x : r 0 < r 1 := incr 0 (by omega)
        have y : i = 0 ∨ i = 1 := by omega
        rcases y with y|y <;> subst i <;> omega
      · have x := ih (i-2) (by omega) (by omega)
        have y := step (i-2) (by omega)
        rw [show i-2+2=i by omega] at y
        omega
  have u := growth (s-1) (by omega)
  have v := bounded (s-1) (by omega)
  omega

#print axioms rank_eq_gap
#print axioms three_consecutive
end ChainRanks
