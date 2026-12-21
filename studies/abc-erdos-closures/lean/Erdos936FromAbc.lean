import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Erdős 936. The compatibility block reproduces definitions from the Formal
Conjectures Authors (2025, Apache-2.0), Data/Nat/Full.lean and ErdosProblems/936.lean.
When inserting the proofs in that project, use the existing definitions instead. -/

open Filter Nat UniqueFactorizationMonoid

-- BEGIN FC definitions
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

namespace Erdos936
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
end Erdos936
-- END FC definitions

def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

namespace Erdos936

theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩

theorem radical_sq_le {n : ℕ} (hn : 0 < n) (hp : n.Powerful) : radical n ^ 2 ≤ n := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm.le
  apply Finset.prod_le_prod
  intro p h
  exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors h)
    (((Nat.prime_of_mem_primeFactors h).pow_dvd_iff_le_factorization hn.ne').mp (hp p h))

/-- Cubing abc at ε = 1/3 avoids comparing square roots with fractional powers. -/
theorem neighbor_bound (h_abc : AbcConjecture) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 0 < x → 0 < y → (x + 1 = y ∨ y + 1 = x) →
      y.Powerful → (x : ℝ) ≤ C * ((radical x : ℕ) : ℝ) ^ 4 := by
  obtain ⟨K, hK⟩ := h_abc (1/3) (by norm_num)
  refine ⟨|K| ^ 3, by positivity, ?_⟩
  intro x y hx hy hxy hp
  let c := max x y
  have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by unfold c; omega)
  have prod : min x y * 1 * c = x * y := by
    rw [mul_one]
    exact min_mul_max x y
  have h := hK (min x y) 1 c (by omega) one_pos (Nat.coprime_one_right _)
    (by unfold c; omega)
  rw [prod] at h
  let R : ℝ := (radical (x * y) : ℕ)
  have hR : 0 ≤ R := by unfold R; positivity
  have h' : (c : ℝ) ≤ |K| * R ^ (1 + 1/3 : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hpow : (R ^ (1 + 1/3 : ℝ)) ^ 3 = R ^ 4 := by
    rw [← Real.rpow_mul_natCast hR, show (1 + 1/3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hr : R ≤ ((radical x : ℕ) : ℝ) * ((radical y : ℕ) : ℝ) := by
    unfold R
    exact_mod_cast Nat.le_of_dvd (mul_pos (Nat.radical_pos x) (Nat.radical_pos y)) radical_mul_dvd
  have hyc : ((radical y : ℕ) : ℝ) ^ 2 ≤ c := by
    exact_mod_cast (radical_sq_le hy hp).trans (le_max_right x y)
  have bound : (c : ℝ) ≤ |K| ^ 3 * ((radical x : ℕ) : ℝ) ^ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ) ^ 2 by positivity)
    calc
      (c : ℝ) * c ^ 2 = (c : ℝ) ^ 3 := by ring
      _ ≤ (|K| * R ^ (1 + 1/3 : ℝ)) ^ 3 := by gcongr
      _ = |K| ^ 3 * R ^ 4 := by rw [mul_pow, hpow]
      _ ≤ |K| ^ 3 * (((radical x : ℕ) : ℝ) * ((radical y : ℕ) : ℝ)) ^ 4 := by gcongr
      _ = |K| ^ 3 * ((radical x : ℕ) : ℝ) ^ 4 * (((radical y : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  exact le_trans (by exact_mod_cast le_max_left x y) bound

private theorem both {f : ℕ → ℕ} (h_abc : AbcConjecture)
    (large : ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, C * ((radical (f n) : ℕ) : ℝ) ^ 4 < f n) :
    EventuallyNotPowerful (fun n => f n + 1) ∧ EventuallyNotPowerful (fun n => f n - 1) := by
  obtain ⟨C, hC, bound⟩ := neighbor_bound h_abc
  have h : ∀ᶠ n in atTop, ¬ (f n + 1).Powerful ∧ ¬ (f n - 1).Powerful := by
    filter_upwards [large C hC, large 1 zero_le_one] with n hn hn'
    have hpos : (1 : ℝ) ≤ radical (f n) := by exact_mod_cast Nat.radical_pos _
    have hx : 1 < f n := by
      rw [one_mul] at hn'
      exact_mod_cast lt_of_le_of_lt (one_le_pow₀ hpos) hn'
    exact ⟨fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inl rfl) hp),
      fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inr (by omega)) hp)⟩
  exact eventually_and.mp h

private theorem powers (h_abc : AbcConjecture) :
    EventuallyNotPowerful (2 ^ · + 1) ∧ EventuallyNotPowerful (2 ^ · - 1) := by
  refine both (f := fun n => 2 ^ n) h_abc ?_
  intro C hC
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (C * ((radical (2 : ℕ) : ℕ) : ℝ) ^ 4)), eventually_gt_atTop 0] with n h hn
  simpa only [radical_pow _ hn.ne', Nat.cast_pow, Nat.cast_ofNat] using h

private theorem factorials (h_abc : AbcConjecture) :
    EventuallyNotPowerful (·! + 1) ∧ EventuallyNotPowerful (·! - 1) := by
  refine both (f := Nat.factorial) h_abc ?_
  intro C hC
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop ((4 : ℝ) ^ 4)).const_mul C
  filter_upwards [lim.eventually_lt_const (show C * 0 < 1 by simp)] with n h
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h
  refine lt_of_le_of_lt ?_ h
  rw [← pow_mul, mul_comm 4 n, pow_mul]
  have hr : ((radical n.factorial : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast radical_factorial_le n
  gcongr

theorem erdos_936.variants.two_pow_add_one_of_abc (h_abc : AbcConjecture) :
    EventuallyNotPowerful (2 ^ · + 1) := (powers h_abc).1

theorem erdos_936.variants.two_pow_sub_one_of_abc (h_abc : AbcConjecture) :
    EventuallyNotPowerful (2 ^ · - 1) := (powers h_abc).2

theorem erdos_936.variants.factorial_add_one_of_abc (h_abc : AbcConjecture) :
    EventuallyNotPowerful (·! + 1) := (factorials h_abc).1

theorem erdos_936.variants.factorial_sub_one_of_abc (h_abc : AbcConjecture) :
    EventuallyNotPowerful (·! - 1) := (factorials h_abc).2

theorem finite_of_eventually {f : ℕ → ℕ} (h : EventuallyNotPowerful f) :
    {n : ℕ | (f n).Powerful}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun hle => hN n hle hn

end Erdos936

open Erdos936 erdos_936.variants

theorem erdos_936_two_pow_add_one_of_abc (h_abc : AbcConjecture) :
    {n : ℕ | Nat.Powerful (2 ^ n + 1)}.Finite :=
  finite_of_eventually (two_pow_add_one_of_abc h_abc)

theorem erdos_936_two_pow_sub_one_of_abc (h_abc : AbcConjecture) :
    {n : ℕ | Nat.Powerful (2 ^ n - 1)}.Finite :=
  finite_of_eventually (two_pow_sub_one_of_abc h_abc)

theorem erdos_936_factorial_add_one_of_abc (h_abc : AbcConjecture) :
    {n : ℕ | Nat.Powerful (n.factorial + 1)}.Finite :=
  finite_of_eventually (factorial_add_one_of_abc h_abc)

theorem erdos_936_factorial_sub_one_of_abc (h_abc : AbcConjecture) :
    {n : ℕ | Nat.Powerful (n.factorial - 1)}.Finite :=
  finite_of_eventually (factorial_sub_one_of_abc h_abc)

namespace Erdos936.FormalConjectures

/-- The constant form of abc in Formal Conjectures, Wikipedia/ABC.lean. -/
def Abc : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

private theorem abc_of_pairwise (h : Abc) : AbcConjecture := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, ?_⟩
  rintro a b _ ha hb hab rfl
  have hp : ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
    simp [Set.pairwise_insert_of_symm, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    exact ⟨fun _ => hab.symm, fun _ => hab, fun _ => hab⟩
  simpa only [Nat.radical_eq_prod_primeFactors, id_eq] using
    (hK a b (a + b) ha hb (by omega) hp rfl).le

theorem erdos_936.variants.two_pow_sub_one_of_abc (habc : Abc) :
    EventuallyNotPowerful (2 ^ · - 1) :=
  Erdos936.erdos_936.variants.two_pow_sub_one_of_abc (abc_of_pairwise habc)

theorem erdos_936.variants.factorial_add_one_of_abc (habc : Abc) :
    EventuallyNotPowerful (·! + 1) :=
  Erdos936.erdos_936.variants.factorial_add_one_of_abc (abc_of_pairwise habc)

theorem erdos_936.variants.factorial_sub_one_of_abc (habc : Abc) :
    EventuallyNotPowerful (·! - 1) :=
  Erdos936.erdos_936.variants.factorial_sub_one_of_abc (abc_of_pairwise habc)

end Erdos936.FormalConjectures
