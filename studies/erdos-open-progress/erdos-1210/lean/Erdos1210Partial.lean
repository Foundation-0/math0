import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Erdős Problem #1210 — elementary structural lemmas (partial results)

For `n ≥ 2` let `M(n)` be the maximum of `∑_{a ∈ A} 1/(n-a)` over pairwise coprime
`A ⊆ [1, n)`.  Erdős asked whether `M(n) ≤ ∑_{p<n} 1/p + O(1)`.  This file does **not**
settle that question.  It formalizes the three elementary facts used in `REPORT.md`:

* `selfRough_pairwise` — the self-rough set `{a < n : a = 1 ∨ n - a < minFac a}`
  is pairwise coprime, so `M(n) ≥ ∑_{a self-rough} 1/(n-a)` (lower bound).
* `relax` — least-prime-factor relaxation:
  `∑_{a∈A} 1/(n-a) ≤ 1/(n-1) + ∑_{p<n prime} best n p`, where `best n p` is the largest
  weight `1/(n-a)` among `2 ≤ a < n` with `minFac a = p`.  This is the certified upper
  bound `U(n)` that the verifiers evaluate.
* `small_charge` — elements whose least prime factor `p` satisfies `p^2 ≤ n - a`
  contribute at most `∑_p 1/p^2` in total; hence only the "rough" elements
  (`minFac a ^ 2 > n - a`) can carry the `log log n` growth.
-/

namespace Erdos1210

open Finset

/-- Two distinct self-rough integers below `n` are coprime. -/
theorem selfRough_coprime {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hra : ∀ p, p.Prime → p ∣ a → n - a < p)
    (hrb : ∀ p, p.Prime → p ∣ b → n - b < p) : Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  rcases lt_or_gt_of_ne hab with h | h
  · have hd : p ∣ b - a := Nat.dvd_sub hpb hpa
    have hle : p ≤ b - a := Nat.le_of_dvd (by omega) hd
    have := hra p hp hpa
    omega
  · have hd : p ∣ a - b := Nat.dvd_sub hpa hpb
    have hle : p ≤ a - b := Nat.le_of_dvd (by omega) hd
    have := hrb p hp hpb
    omega

/-- The self-rough set below `n` (with the convention `P⁻(1) = ∞`). -/
def selfRough (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun a => 1 ≤ a ∧ (a = 1 ∨ n - a < a.minFac))

lemma selfRough_prop {n a : ℕ} (h : a ∈ selfRough n) :
    a < n ∧ ∀ p, p.Prime → p ∣ a → n - a < p := by
  simp only [selfRough, Finset.mem_filter, Finset.mem_range] at h
  refine ⟨h.1, fun p hp hpa => ?_⟩
  rcases h.2.2 with h1 | h2
  · subst h1
    exact absurd (Nat.le_of_dvd one_pos hpa) (by have := hp.two_le; omega)
  · have : a.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpa
    omega

/-- The self-rough set is pairwise coprime (lower-bound construction for `M(n)`). -/
theorem selfRough_pairwise (n : ℕ) :
    ((selfRough n : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := selfRough_prop (Finset.mem_coe.mp ha)
  obtain ⟨hb1, hb2⟩ := selfRough_prop (Finset.mem_coe.mp hb)
  exact selfRough_coprime ha1 hb1 hab ha2 hb2

lemma selfRough_subset (n : ℕ) : ∀ a ∈ selfRough n, 1 ≤ a ∧ a < n := by
  intro a ha
  simp only [selfRough, Finset.mem_filter, Finset.mem_range] at ha
  exact ⟨ha.2.1, ha.1⟩

/-- In a pairwise coprime set of integers `≥ 2`, the least prime factor is injective. -/
lemma minFac_injOn (A : Finset ℕ) (h2 : ∀ a ∈ A, 2 ≤ a)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) : Set.InjOn Nat.minFac (A : Set ℕ) := by
  intro a ha b hb hm
  by_contra hne
  have hc : Nat.Coprime a b := hcop ha hb hne
  have hd : a.minFac ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.minFac_dvd a) (hm ▸ Nat.minFac_dvd b)
  rw [Nat.Coprime.gcd_eq_one hc] at hd
  have h1 : a.minFac = 1 := Nat.dvd_one.mp hd
  have := h2 a (Finset.mem_coe.mp ha)
  rw [Nat.minFac_eq_one_iff] at h1
  omega

/-- Largest weight `1/(n-a)` over `2 ≤ a < n` with least prime factor `p` (0 if none). -/
def best (n p : ℕ) : ℚ :=
  Finset.fold (max : ℚ → ℚ → ℚ) 0 (fun a : ℕ => 1 / ((n : ℚ) - a))
    ((Finset.range n).filter (fun a => 2 ≤ a ∧ a.minFac = p))

lemma best_nonneg (n p : ℕ) : 0 ≤ best n p := by
  unfold best
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

lemma le_best {n a : ℕ} (h2 : 2 ≤ a) (hn : a < n) :
    1 / ((n : ℚ) - a) ≤ best n a.minFac := by
  unfold best
  rw [Finset.le_fold_max]
  refine Or.inr ⟨a, ?_, le_rfl⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hn, h2, trivial⟩

/-- Generic charging: if every element's weight is bounded by a nonnegative function of
its least prime factor, the total is bounded by the sum of that function over primes. -/
lemma charge (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, 2 ≤ a ∧ a < n)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) (w : ℕ → ℚ) (g : ℕ → ℚ)
    (hw : ∀ a ∈ A, w a ≤ g a.minFac) (hg : ∀ p, 0 ≤ g p) :
    ∑ a ∈ A, w a ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, g p := by
  have hinj := minFac_injOn A (fun a ha => (hA a ha).1) hcop
  calc ∑ a ∈ A, w a ≤ ∑ a ∈ A, g a.minFac := Finset.sum_le_sum hw
    _ = ∑ p ∈ A.image Nat.minFac, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ (Finset.range n).filter Nat.Prime, g p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        have h2 := (hA a ha).1
        have hlt := (hA a ha).2
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt, Nat.minFac_prime (by omega)⟩
      · intro p _ _
        exact hg p

/-- Least-prime-factor relaxation: the certified upper bound `U(n) ≥ M(n)`. -/
theorem relax (n : ℕ) (hn : 2 ≤ n) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) :
    ∑ a ∈ A, (1 : ℚ) / ((n : ℚ) - a) ≤
      1 / ((n : ℚ) - 1) + ∑ p ∈ (Finset.range n).filter Nat.Prime, best n p := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a => a = 1)]
  apply add_le_add
  · have hsub : A.filter (fun a => a = 1) ⊆ {1} := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      simp [ha.2]
    calc ∑ a ∈ A.filter (fun a => a = 1), (1 : ℚ) / ((n : ℚ) - a)
        ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℚ) / ((n : ℚ) - a) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _
          simp only [Finset.mem_singleton] at hi
          subst hi
          have : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
          push_cast
          exact div_nonneg zero_le_one (by linarith)
      _ = 1 / ((n : ℚ) - 1) := by simp
  · apply charge n _ _ _ (fun a => (1 : ℚ) / ((n : ℚ) - a)) (best n)
    · intro a ha
      simp only [Finset.mem_filter] at ha
      have := hA a ha.1
      exact le_best (by omega) this.2
    · exact best_nonneg n
    · intro a ha
      simp only [Finset.mem_filter] at ha
      have := hA a ha.1
      exact ⟨by omega, this.2⟩
    · intro a ha b hb hab
      exact hcop (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) hab

/-- Elements whose least prime factor `p` satisfies `p^2 ≤ n - a` contribute at most
`∑_{p<n} 1/p^2 < 1/2` in total. -/
theorem small_charge (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, 2 ≤ a ∧ a < n)
    (hcop : (A : Set ℕ).Pairwise Nat.Coprime) (hsmall : ∀ a ∈ A, a.minFac ^ 2 ≤ n - a) :
    ∑ a ∈ A, (1 : ℚ) / ((n : ℚ) - a) ≤
      ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 := by
  apply charge n A hA hcop _ (fun p => (1 : ℚ) / (p : ℚ) ^ 2)
  · intro a ha
    have h2 := (hA a ha).1
    have hlt := (hA a ha).2
    have hs := hsmall a ha
    have hpos : 0 < a.minFac := Nat.minFac_pos a
    have hcast : ((n : ℚ) - a) = ((n - a : ℕ) : ℚ) := by
      rw [Nat.cast_sub hlt.le]
    rw [hcast]
    have hq : ((a.minFac : ℚ)) ^ 2 ≤ ((n - a : ℕ) : ℚ) := by exact_mod_cast hs
    have hp2 : (0 : ℚ) < (a.minFac : ℚ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le hp2 hq
  · intro p
    positivity

end Erdos1210

#print axioms Erdos1210.selfRough_pairwise
#print axioms Erdos1210.relax
#print axioms Erdos1210.small_charge
