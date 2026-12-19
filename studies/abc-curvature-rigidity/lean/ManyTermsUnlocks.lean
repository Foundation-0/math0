import Theorems.AbcManyTerms
import Theorems.Bridge.Radical
import Theorems.FourTerm
import Theorems.SumProduct

/-!
# Sparse intersections and two four-term Diophantine bounds

The four-term abc exponent is 3 + ε. Four equal powers give a uniform gap
above 12. The remaining exponents use the separate Fermat surface theorem.
For factorials we count the primes of the two factorials only once.
-/

set_option autoImplicit false

open Finset Module Growth
open scoped Pointwise

/-- Only the intersection and the two test sets need to fit under the size cap. -/
theorem sparse_overlap (n d : ℕ) :
    ∃ T : ℕ, ∀ {K : Type} [Field K] [NumberField K] [DecidableEq K],
    finrank ℚ K = d → ∀ (X Y B C : Finset K) (N : ℕ) (L : ℝ),
    T ≤ N → #(X ∩ Y) ≤ N → #B ≤ N → #C ≤ N →
    B.Nonempty → C.Nonempty → 0 ∉ Y → 0 ∉ C → 0 < L →
    (#(X + B) : ℝ) ≤ L * #B → (#(Y * C) : ℝ) ≤ L * #C →
    (#(X ∩ Y) : ℝ) < L * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  refine ⟨tower 9 (700 * (n + 1) + d), ?_⟩
  intro K _ _ _ hd X Y B C N L large ha hb hc hB hC zeroY zeroC pos add mul
  subst d
  have hn : (0 : ℝ) < N := by exact_mod_cast hB.card_pos.trans_le hb
  by_cases a : (X ∩ Y).Nonempty
  · -- Cancel the nonempty test set in either branch of the dichotomy.
    have cancel (Z : Finset K) (h : Z.Nonempty)
        (lt : (#(X ∩ Y) * #Z : ℝ) * (N : ℝ) ^ (-(1 / (n + 1)) : ℝ) < L * #Z) :
        (#(X ∩ Y) : ℝ) < L * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
      rw [mul_right_comm, Real.rpow_neg hn.le, ← div_eq_mul_inv] at lt
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hn _)).mp
        (lt_of_mul_lt_mul_right lt (by positivity))
    rcases Theorems.erdos_szemeredi_three_sets n a hB hC
        (fun h => zeroY (mem_inter.mp h).2) zeroC ha hb hc large with h | h
    · exact cancel B hB (h.trans_le ((Nat.cast_le.mpr
        (card_le_card (add_subset_add inter_subset_left (Subset.refl B)))).trans add))
    · exact cancel C hC (h.trans_le ((Nat.cast_le.mpr
        (card_le_card (mul_subset_mul inter_subset_right (Subset.refl C)))).trans mul))
  · rw [not_nonempty_iff_eq_empty.mp a, card_empty, Nat.cast_zero]
    positivity

open UniqueFactorizationMonoid

/-- The integer hypothesis with the exact quantifier order of
`Theorems.abc_many_terms`. No pairwise coprimality or sign of K is assumed. -/
def AbcManyTerms : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℝ, ∀ x : Fin (n + 1) → ℤ, univ.gcd x = 1 → ∑ i, x i = 0 →
      (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ univ → ∑ i ∈ I, x i ≠ 0) →
      ∀ i, |(x i : ℝ)| ≤ K * (radical (∏ j, x j) : ℤ) ^ (n.choose 2 + ε)

namespace ManyTerms

/-- Either the subset or its complement consists entirely of positive terms. -/
private theorem no_subsum {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {u : Fin 4 → R} (total : ∑ i, u i = 0) (pos : ∀ i, i ≠ 3 → 0 < u i)
    (I : Finset (Fin 4)) (hne : I.Nonempty) (proper : I ≠ univ) :
    ∑ i ∈ I, u i ≠ 0 := by
  have positive (J : Finset (Fin 4)) (h : J.Nonempty) (hj : 3 ∉ J) : 0 < ∑ i ∈ J, u i :=
    sum_pos (fun i hi => pos i (by rintro rfl; contradiction)) h
  by_cases h : 3 ∈ I
  · have hc : Iᶜ.Nonempty := by
      by_contra he
      exact proper ((compl_eq_empty_iff I).mp (not_nonempty_iff_eq_empty.mp he))
    intro hz
    have hp := positive Iᶜ hc (by simp [h])
    rw [← sum_compl_add_sum I, hz, add_zero] at total
    exact hp.ne' total
  · exact (positive I hne h).ne'

private theorem gcd_four (x : Fin 4 → ℕ) :
    univ.gcd x = (x 0).gcd ((x 1).gcd ((x 2).gcd (x 3))) := by
  rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [gcd_insert, gcd_singleton, normalize_eq, gcd_eq_nat_gcd]

private theorem gcd_four_int (x : Fin 4 → ℤ) :
    univ.gcd x = ((x 0).natAbs.gcd ((x 1).natAbs.gcd
      ((x 2).natAbs.gcd (x 3).natAbs)) : ℕ) := by
  rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  rw [gcd_insert, gcd_insert, gcd_insert, gcd_singleton]
  simp only [← Int.coe_gcd, Int.gcd_eq_natAbs, Int.natAbs_natCast,
    ← Int.abs_eq_normalize, Int.natAbs_abs]

/-- Clear the denominator at ε = 1/m and round the constant up before taking powers. -/
private theorem four_bound (abc : AbcManyTerms) (m : ℕ) (hm : 0 < m) :
    ∃ K : ℕ, ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c →
      a.gcd (b.gcd (c.gcd d)) = 1 → a + b + c = d →
      d ^ m ≤ K ^ m * radical (a * b * c * d) ^ (3 * m + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C, h⟩ := abc (n := 3) (by decide) (ε := 1 / m) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_ge C
  refine ⟨K, ?_⟩
  intro a b c d ha hb hc hg he
  let u : Fin 4 → ℤ := ![↑a, ↑b, ↑c, -(d : ℤ)]
  have prim : univ.gcd u = 1 := by simp [gcd_four_int, u, hg]
  have total : ∑ i, u i = 0 := by
    simp [Fin.sum_univ_succ, u]
    omega
  have pos (i : Fin 4) (hi : i ≠ 3) : 0 < u i := by
    fin_cases i <;> simp [u, ha, hb, hc] at hi ⊢
  have bound := h u prim total (no_subsum total pos) 3
  have prod : (∏ j, u j).natAbs = a * b * c * d := by
    simp [Fin.prod_univ_succ, u, Int.natAbs_mul, mul_assoc]
  rw [← Int.radical_natAbs_eq_radical, prod, Int.cast_natCast] at bound
  rw [show u 3 = -(d : ℤ) from rfl, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at bound
  have exponent : ((↑(Nat.choose 3 2) : ℝ) + 1 / m) * m = ↑(3 * m + 1 : ℕ) := by
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    norm_num [Nat.choose]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg d)
    (bound.trans (mul_le_mul_of_nonneg_right hK (by positivity))) m
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), exponent, Real.rpow_natCast] at raised
  exact_mod_cast raised

/-- The right side dominates each base, uniformly in the positive exponent. -/
private theorem base_le {x : Fin 4 → ℕ} {k : ℕ} (hk : 0 < k)
    (he : x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k) (i : Fin 4) : x i ≤ x 3 := by
  apply le_of_pow_le_pow_left₀ hk.ne' (Nat.zero_le _)
  fin_cases i <;> simp <;> omega

/-- The abc-only range. At ε = 1/5 the exponent gap after clearing
denominators is at least 5 · 13 − 4 · 16 = 1. -/
theorem four_high_of_abc (abc : AbcManyTerms) :
    ∃ B : ℕ, ∀ x : Fin 4 → ℕ, (∀ i, 0 < x i) → univ.gcd x = 1 →
      ∀ k : ℕ, 13 ≤ k → x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k →
        ∀ i, x i ≤ B := by
  obtain ⟨K, bound⟩ := four_bound abc 5 (by decide)
  refine ⟨K ^ 5, ?_⟩
  intro x hx hg k hk he i
  have le := base_le (by omega : 0 < k) he
  rw [gcd_four] at hg
  have prim : (x 0 ^ k).gcd ((x 1 ^ k).gcd ((x 2 ^ k).gcd (x 3 ^ k))) = 1 := by
    simp only [Nat.pow_gcd_pow, hg, one_pow]
  have estimate := bound _ _ _ _ (pow_pos (hx 0) k) (pow_pos (hx 1) k)
    (pow_pos (hx 2) k) prim he
  have rad : radical (x 0 ^ k * x 1 ^ k * x 2 ^ k * x 3 ^ k) ≤ x 3 ^ 4 := by
    calc
      _ ≤ x 0 * x 1 * x 2 * x 3 :=
        (Theorems.Bridge.radical_mul_pow_le _ (hx 3).ne' k).trans
          (Nat.mul_le_mul_right _ (Theorems.Bridge.radical_pow_mul_pow_mul_pow_le
            (hx 0) (hx 1) (hx 2) k k k))
      _ ≤ x 3 * x 3 * x 3 * x 3 := by gcongr <;> apply le
      _ = _ := by ring
  refine (le i).trans (Nat.le_of_mul_le_mul_right (c := x 3 ^ 64) ?_ (pow_pos (hx 3) _))
  calc
    x 3 * x 3 ^ 64 = x 3 ^ 65 := by rw [pow_succ' (x 3) 64]
    _ ≤ x 3 ^ (k * 5) := pow_le_pow_right₀ (hx 3) (by omega)
    _ = (x 3 ^ k) ^ 5 := pow_mul _ _ _
    _ ≤ _ := estimate
    _ ≤ K ^ 5 * (x 3 ^ 4) ^ 16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rad 16)
    _ = _ := by rw [← pow_mul]

/-- The two factorials contribute only the primes of b!, since a! divides b!.
The witness K is uniform in a, b, y and k. -/
theorem factorial_bound_of_abc (abc : AbcManyTerms) :
    ∃ K : ℕ, ∀ a b y k : ℕ, a ≤ b → 4 ≤ k →
      1 + a.factorial + b.factorial = y ^ k →
      y ^ k ≤ K ^ 8 * (4 ^ 28) ^ b := by
  obtain ⟨K, bound⟩ := four_bound abc 2 (by decide)
  refine ⟨K, ?_⟩
  intro a b y k hab hk he
  have hy : 0 < y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (by omega : k ≠ 0)] at he
    omega
  -- Both factorials divide b!, so their product divides (b!)².
  have support : radical (a.factorial * b.factorial) ≤ 4 ^ b := by
    have dvd : a.factorial * b.factorial ∣ b.factorial ^ 2 := by
      rw [sq]
      exact mul_dvd_mul_right (Nat.factorial_dvd_factorial hab) _
    have h := radical_dvd_radical dvd (pow_ne_zero 2 (Nat.factorial_ne_zero b))
    rw [radical_pow _ two_ne_zero] at h
    exact (Nat.le_of_dvd (Nat.radical_pos _) h).trans (Theorems.Bridge.radical_factorial_le b)
  have rad : radical (1 * a.factorial * b.factorial * y ^ k) ≤ 4 ^ b * y := by
    rw [one_mul]
    exact (Theorems.Bridge.radical_mul_pow_le _ hy.ne' k).trans (Nat.mul_le_mul_right _ support)
  have estimate := bound 1 _ _ _ one_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
    (by simp) he
  have small : (y ^ k) ^ 2 ≤ K ^ 2 * (4 ^ b * y) ^ 7 :=
    estimate.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rad 7))
  -- Raise to the fourth power, use y⁴ ≤ yᵏ, then cancel (yᵏ)⁷.
  refine Nat.le_of_mul_le_mul_right (c := (y ^ k) ^ 7) ?_ (by positivity)
  calc
    y ^ k * (y ^ k) ^ 7 = ((y ^ k) ^ 2) ^ 4 := by ring
    _ ≤ (K ^ 2 * (4 ^ b * y) ^ 7) ^ 4 := Nat.pow_le_pow_left small 4
    _ = K ^ 8 * (4 ^ 28) ^ b * (y ^ 4) ^ 7 := by
      rw [pow_right_comm 4 28 b]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_le_pow_right₀ hy hk) 7)

end ManyTerms

open ManyTerms Filter

/-- Finiteness for a variable exponent, conditional only on the integer abc estimate. -/
theorem factorial_three_high_of_abc (abc : AbcManyTerms) :
    {z : ℕ × ℕ | 1 < z.1 ∧ z.1 < z.2 ∧
      ∃ y k : ℕ, 4 ≤ k ∧ 1 + z.1.factorial + z.2.factorial = y ^ k}.Finite := by
  obtain ⟨K, bound⟩ := factorial_bound_of_abc abc
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 28 : ℝ)).const_mul
    ((K : ℝ) ^ 8)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (lim.eventually_lt_const (show (K : ℝ) ^ 8 * 0 < 1 by simp))
  refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨a, b⟩ ⟨_, hab, y, k, hk, he⟩
  change a < b at hab
  have hb : b < N := by
    by_contra! large
    have h := hN b large
    rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos b)] at h
    have lower : K ^ 8 * (4 ^ 28) ^ b < b.factorial := by exact_mod_cast h
    have upper := bound a b y k hab.le hk he
    change 1 + a.factorial + b.factorial = y ^ k at he
    omega
  exact ⟨(hab.trans hb).le, hb.le⟩

/-- Only finitely many ordered index pairs occur, even as y and k vary. -/
theorem factorial_three_high :
    {z : ℕ × ℕ | 1 < z.1 ∧ z.1 < z.2 ∧
      ∃ y k : ℕ, 4 ≤ k ∧ 1 + z.1.factorial + z.2.factorial = y ^ k}.Finite :=
  factorial_three_high_of_abc @Theorems.abc_many_terms

namespace ManyTerms

open Height Real

/-- The surface theorem supplies a uniform constant because the field and
coefficient vector are fixed. Its exponent hypothesis deliberately omits 8. -/
private theorem surface_height :
    ∃ B : ℝ, ∀ x : Fin 4 → ℕ, (∀ i, 0 < x i) →
      ∀ k : ℕ, (k = 7 ∨ 9 ≤ k) → x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k →
        logHeight (Int.cast ∘ (fun i => (x i : ℤ)) : Fin 4 → ℚ) ≤ B := by
  let c : Fin 4 → ℚ := ![1, 1, 1, -1]
  have hc (i : Fin 4) : c i ≠ 0 := by fin_cases i <;> norm_num [c]
  obtain ⟨B, surface⟩ : ∃ B : ℝ, ∀ (k : ℕ), (k = 7 ∨ 9 ≤ k) →
      ∀ v : Fin 4 → ℚ, ∑ i, c i * v i ^ k = 0 →
        (∀ i j, i ≠ j → c i * v i ^ k + c j * v j ^ k ≠ 0) →
        k * (logHeight v / finrank ℚ ℚ) ≤ B :=
    ⟨_, fun _ hk _ => Theorems.fermat_surface_effective hk hc⟩
  refine ⟨B, ?_⟩
  intro x hx k hk he
  let v : Fin 4 → ℚ := Int.cast ∘ (fun i => (x i : ℤ))
  let u : Fin 4 → ℚ := fun i => c i * v i ^ k
  have total : ∑ i, u i = 0 := by
    have eq : (x 0 : ℚ) ^ k + (x 1 : ℚ) ^ k + (x 2 : ℚ) ^ k = (x 3 : ℚ) ^ k := by
      exact_mod_cast he
    simp [Fin.sum_univ_succ, u, c, v]
    linarith
  have pos (i : Fin 4) (hi : i ≠ 3) : 0 < u i := by
    have ci : c i = 1 := by fin_cases i <;> simp [c] at hi ⊢
    have vi : 0 < v i := by simpa [v] using hx i
    exact mul_pos (by rw [ci]; exact one_pos) (pow_pos vi _)
  have off (i j : Fin 4) (hij : i ≠ j) : u i + u j ≠ 0 := by
    have proper : ({i, j} : Finset (Fin 4)) ≠ univ := by
      intro eq
      simpa [hij] using congrArg Finset.card eq
    simpa [hij] using no_subsum total pos {i, j} (by simp) proper
  have bound := surface k hk v total off
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [finrank_self, Nat.cast_one, div_one] at bound
  exact (le_mul_of_one_le_left (logHeight_nonneg v) hk').trans bound

/-- For a primitive integer representative, projective height controls every coordinate. -/
private theorem surface_box :
    ∃ N : ℕ, ∀ x : Fin 4 → ℕ, (∀ i, 0 < x i) → univ.gcd x = 1 →
      ∀ k : ℕ, (k = 7 ∨ 9 ≤ k) → x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k →
        ∀ i, x i ≤ N := by
  obtain ⟨B, bound⟩ := surface_height
  obtain ⟨N, hN⟩ := exists_nat_ge (exp B)
  refine ⟨N, ?_⟩
  intro x hx hg k hk he i
  let z : Fin 4 → ℤ := fun j => x j
  have prim : univ.gcd z = 1 := by
    rw [gcd_four] at hg
    simp [gcd_four_int, z, hg]
  have H := bound x hx k hk he
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one prim] at H
  have pos : (0 : ℝ) < x i := by exact_mod_cast hx i
  have coord : (x i : ℝ) ≤ ((⨆ j, |z j| : ℤ) : ℝ) := by
    have h : (x i : ℤ) ≤ ⨆ j, |z j| := (le_abs_self (z i)).trans
      (Finite.le_ciSup (fun j => |z j|) i)
    exact_mod_cast h
  have le := (log_le_iff_le_exp pos).mp ((log_le_log pos coord).trans H)
  exact_mod_cast le.trans hN

end ManyTerms

/-- Use four-term abc for k ≥ 13 and the repository's independent Fermat
surface theorem for k ∈ {7, 9, 10, 11, 12}. Positivity rules out cancellation. -/
theorem four_uniform_of_abc (abc : AbcManyTerms) :
    {x : Fin 4 → ℕ | (∀ i, 0 < x i) ∧ univ.gcd x = 1 ∧
      ∃ k : ℕ, (k = 7 ∨ 9 ≤ k) ∧
        x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k}.Finite := by
  obtain ⟨A, high⟩ := four_high_of_abc abc
  obtain ⟨B, low⟩ := surface_box
  refine (Set.Finite.pi' fun _ : Fin 4 => Set.finite_Iic (max A B)).subset ?_
  rintro x ⟨hx, hg, k, hk, he⟩ i
  by_cases large : 13 ≤ k
  · exact (high x hx hg k large he i).trans (le_max_left _ _)
  · exact (low x hx hg k hk he i).trans (le_max_right _ _)

/-- Uniform finiteness of positive primitive solutions as the exponent varies. -/
theorem four_uniform :
    {x : Fin 4 → ℕ | (∀ i, 0 < x i) ∧ univ.gcd x = 1 ∧
      ∃ k : ℕ, (k = 7 ∨ 9 ≤ k) ∧
        x 0 ^ k + x 1 ^ k + x 2 ^ k = x 3 ^ k}.Finite :=
  four_uniform_of_abc @Theorems.abc_many_terms

#print axioms sparse_overlap
#print axioms ManyTerms.no_subsum
#print axioms ManyTerms.gcd_four
#print axioms ManyTerms.gcd_four_int
#print axioms ManyTerms.four_bound
#print axioms ManyTerms.base_le
#print axioms ManyTerms.four_high_of_abc
#print axioms ManyTerms.factorial_bound_of_abc
#print axioms factorial_three_high_of_abc
#print axioms factorial_three_high
#print axioms ManyTerms.surface_height
#print axioms ManyTerms.surface_box
#print axioms four_uniform_of_abc
#print axioms four_uniform
