import Erdos811Blowup
import Erdos811OddSum
import Erdos811EvenTwoLayer
import Erdos811FiniteCases

/-!
# Complete Resolution of the Axenovich–Clemen Conjecture (Erdős Problem #811)

Proves `erdos_811_variants_cliques_conjecture` (the open conjecture in
`FormalConjectures/ErdosProblems/811.lean`, `[category research open, AMS 5]`):

$$\forall q \ge 4,\qquad \neg \operatorname{HasRainbowProperty}(\top : \operatorname{SimpleGraph}(\operatorname{Fin} q)).$$

## Proof Architecture

Every integer $q \ge 4$ falls into one of four disjoint regimes, each constructing an explicit
balanced $m$-colouring of a base clique $K_N$ ($m = \binom{q}{2}$, $N \equiv 1 \pmod m$)
avoiding rainbow $K_q$, lifted to arbitrarily large $K_{N^k}$ via the lexicographic power
blow-up (`Erdos811Blowup.not_hasRainbowProperty_of_base`):

1. **$q \ge 6$, $q \equiv 2, 3 \pmod 4$ ($m$ odd):** One-layer cyclic sum colouring on $K_{m+1}$
   via 3-AP excess counting (`Erdos811OddSum.not_hasRainbowProperty_odd_m`).
2. **$q \in \{4, 5\}$ ($m \in \{6, 10\}$):** Explicit balanced $2$-regular base colourings of
   $K_{13}$ and $K_{21}$ certified in the pure-`Init` kernel (`Erdos811FiniteCases`).
3. **$q \in \{8, 9\}$ ($m \in \{28, 36\}$):** Two-layer sum colourings $C_{28, 7}$ on $K_{57}$
   and $C_{36, 9}$ on $K_{73}$, reduced by automorphism symmetry and certified in the
   pure-`Init` kernel (`Erdos811FiniteCases`).
4. **$q \ge 12$, $q \equiv 0, 1 \pmod 4$ ($m$ even):** Two-layer sum colourings $C_{m, m/2}$
   ($q = 12, 13$, Subcase 3a) and $C_{m, 1}$ ($q \ge 16$, Subcase 3b) via the trigonometry-free
   polynomial Fourier obstruction (`Erdos811TrigFree`, `Erdos811EvenTwoLayer`).
-/

open SimpleGraph

namespace Erdos811

/-- **Main Theorem (Axenovich–Clemen Conjecture / Erdős Problem #811):**
For every $q \ge 4$, the complete graph $K_q$ does not have the rainbow property.
Verbatim statement of `erdos_811.variants.cliques_conjecture` from `FormalConjectures`. -/
theorem erdos_811_variants_cliques_conjecture :
    ∀ q : ℕ, 4 ≤ q → ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  intro q hq
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · by_cases h12 : 12 ≤ q
    · exact not_hasRainbowProperty_even_m_ge_12 h12 (Or.inl h0)
    · have hq48 : q = 4 ∨ q = 8 := by omega
      rcases hq48 with rfl | rfl
      · exact erdos_811_variants_k4
      · exact not_hasRainbowProperty_k8
  · by_cases h12 : 12 ≤ q
    · exact not_hasRainbowProperty_even_m_ge_12 h12 (Or.inr h1)
    · have hq59 : q = 5 ∨ q = 9 := by omega
      rcases hq59 with rfl | rfl
      · exact not_hasRainbowProperty_k5
      · exact not_hasRainbowProperty_k9
  · exact not_hasRainbowProperty_odd_m (by omega) (Or.inl h2)
  · exact not_hasRainbowProperty_odd_m (by omega) (Or.inr h3)

/-- Quantitative base-graph version: for every $q \ge 4$, with $m = \binom{q}{2}$, there exists
an explicit base order $N \in \{m + 1, 2m + 1\}$ such that for every $k \ge 1$, $K_{N^k}$
admits a balanced $m$-colouring containing no rainbow copy of $K_q$. -/
theorem exists_balanced_power_family_avoiding_rainbow_clique (q : ℕ) (hq : 4 ≤ q) :
    ∃ N : ℕ, 2 ≤ N ∧ N ≡ 1 [MOD q.choose 2] ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ C : TopEdgeLabeling (Fin (N ^ k)) (Fin (q.choose 2)), IsBalanced C ∧
          ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  have hm_pos : 0 < q.choose 2 := by
    rw [Nat.choose_two_right]
    have : 4 * 3 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have heven := choose_two_even_of_mod_four (Or.inl h0)
    have hm2 : 2 ≤ q.choose 2 := by
      rw [Nat.choose_two_right]
      have : 4 * 3 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
      omega
    refine ⟨2 * q.choose 2 + 1, by omega, ?_, ?_⟩
    · change (2 * q.choose 2 + 1) % q.choose 2 = 1 % q.choose 2
      rw [Nat.mul_add_mod_self_right]
    · intro k hk
      by_cases h16 : 16 ≤ q
      · obtain ⟨C0, hbal0, hno0⟩ :=
          twoLayer_base_exists hm2 heven ⟨0, rfl⟩ (twoLayer_noRainbow_3b h16 heven)
        exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
      · have hq_cases : q = 4 ∨ q = 8 ∨ q = 12 := by omega
        rcases hq_cases with rfl | rfl | rfl
        · obtain ⟨C0, hbal0, hno0⟩ := k4_base_exists
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
        · obtain ⟨C0, hbal0, hno0⟩ :=
            twoLayer_base_exists (m := 28) (s1 := 7) (by omega) ⟨14, rfl⟩ ⟨3, rfl⟩ twoLayer_noRainbow_k8
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
        · obtain ⟨C0, hbal0, hno0⟩ :=
            twoLayer_base_exists (m := 66) (s1 := 33) (by omega) ⟨33, rfl⟩ ⟨16, rfl⟩
              (twoLayer_noRainbow_3a (q := 12) (by omega) (by decide))
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
  · have heven := choose_two_even_of_mod_four (Or.inr h1)
    have hm2 : 2 ≤ q.choose 2 := by
      rw [Nat.choose_two_right]
      have : 5 * 4 ≤ q * (q - 1) := Nat.mul_le_mul (by omega : 5 ≤ q) (by omega)
      omega
    refine ⟨2 * q.choose 2 + 1, by omega, ?_, ?_⟩
    · change (2 * q.choose 2 + 1) % q.choose 2 = 1 % q.choose 2
      rw [Nat.mul_add_mod_self_right]
    · intro k hk
      by_cases h16 : 16 ≤ q
      · obtain ⟨C0, hbal0, hno0⟩ :=
          twoLayer_base_exists hm2 heven ⟨0, rfl⟩ (twoLayer_noRainbow_3b h16 heven)
        exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
      · have hq_cases : q = 5 ∨ q = 9 ∨ q = 13 := by omega
        rcases hq_cases with rfl | rfl | rfl
        · obtain ⟨C0, hbal0, hno0⟩ := k5_base_exists
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
        · obtain ⟨C0, hbal0, hno0⟩ :=
            twoLayer_base_exists (m := 36) (s1 := 9) (by omega) ⟨18, rfl⟩ ⟨4, rfl⟩ twoLayer_noRainbow_k9
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
        · obtain ⟨C0, hbal0, hno0⟩ :=
            twoLayer_base_exists (m := 78) (s1 := 39) (by omega) ⟨39, rfl⟩ ⟨19, rfl⟩
              (twoLayer_noRainbow_3a (q := 13) (by omega) (by decide))
          exact lexPower_exists hm_pos rfl C0 hbal0 hno0 k hk
  · have hq6 : 6 ≤ q := by omega
    have hm_eq : q.choose 2 = q * (q - 1) / 2 := Nat.choose_two_right q
    have hodd : Odd (q.choose 2) := by
      rw [hm_eq]
      obtain ⟨t, rfl⟩ : ∃ t, q = 4 * t + 2 := ⟨q / 4, by omega⟩
      refine ⟨t * (4 * t + 3), ?_⟩
      have h1 : (4 * t + 2) * (4 * t + 2 - 1) = 2 * (2 * (t * (4 * t + 3)) + 1) := by
        have : 4 * t + 2 - 1 = 4 * t + 1 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    have hm3 : 3 ≤ q.choose 2 := by
      rw [hm_eq]; have : 6 * 5 ≤ q * (q - 1) := Nat.mul_le_mul hq6 (by omega); omega
    have hbound : q.choose 2 ≤ q * q - 3 * q := by
      rw [hm_eq]
      have : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
      have : 5 * q ≤ q * q := by nlinarith
      omega
    refine ⟨q.choose 2 + 1, by omega, ?_, ?_⟩
    · change (q.choose 2 + 1) % q.choose 2 = 1 % q.choose 2
      rw [Nat.add_mod_left]
    · intro k hk
      exact axenovich_clemen_strengthened (q.choose 2) k q hm3 hodd hk hq hbound
  · have hq7 : 7 ≤ q := by omega
    have hm_eq : q.choose 2 = q * (q - 1) / 2 := Nat.choose_two_right q
    have hodd : Odd (q.choose 2) := by
      rw [hm_eq]
      obtain ⟨t, rfl⟩ : ∃ t, q = 4 * t + 3 := ⟨q / 4, by omega⟩
      refine ⟨t * (4 * t + 5) + 1, ?_⟩
      have h1 : (4 * t + 3) * (4 * t + 3 - 1) = 2 * (2 * (t * (4 * t + 5) + 1) + 1) := by
        have : 4 * t + 3 - 1 = 4 * t + 2 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    have hm3 : 3 ≤ q.choose 2 := by
      rw [hm_eq]; have : 7 * 6 ≤ q * (q - 1) := Nat.mul_le_mul hq7 (by omega); omega
    have hbound : q.choose 2 ≤ q * q - 3 * q := by
      rw [hm_eq]
      have : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
      have : 5 * q ≤ q * q := by nlinarith
      omega
    refine ⟨q.choose 2 + 1, by omega, ?_, ?_⟩
    · change (q.choose 2 + 1) % q.choose 2 = 1 % q.choose 2
      rw [Nat.add_mod_left]
    · intro k hk
      exact axenovich_clemen_strengthened (q.choose 2) k q hm3 hodd hk hq hbound

end Erdos811
