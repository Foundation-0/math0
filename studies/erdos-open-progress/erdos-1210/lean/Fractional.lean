import Prefix

/-!
# Fractional packings on initial distance intervals

For Y < n, the coordinates are indexed by 1 ≤ d ≤ Y. A vector is
represented by a function on the naturals, ignoring coordinates outside
the relevant interval. Restriction therefore uses the very same function.
-/

namespace Erdos1210.Fractional
noncomputable section
open Finset Erdos1210.Prefix
open scoped Classical

def hits (n Y p : ℕ) : Finset ℕ := (Icc 1 Y).filter (fun d => p ∣ n - d)

lemma mem_hits {n Y p d : ℕ} :
    d ∈ hits n Y p ↔ (1 ≤ d ∧ d ≤ Y) ∧ p ∣ n - d := by
  rw [hits, mem_filter, mem_Icc]

def Admissible (n Y : ℕ) (x : ℕ → ℚ) : Prop :=
  (∀ d ∈ Icc 1 Y, 0 ≤ x d ∧ x d ≤ 1) ∧
  ∀ p : ℕ, p.Prime → p ≤ Y → ∑ d ∈ hits n Y p, x d ≤ 1

def value (Y : ℕ) (x : ℕ → ℚ) := ∑ d ∈ Icc 1 Y, x d / (d : ℚ)

def excess (n Y : ℕ) (x : ℕ → ℚ) := value Y x - weight (reference n Y)

def fill (n Y : ℕ) (x : ℕ → ℚ) (d : ℕ) : ℚ :=
  if d ≤ Y then x d else if Rough n d then 1 else 0

lemma hits_mono {n Y Z p : ℕ} (hy : Y ≤ Z) : hits n Y p ⊆ hits n Z p := by
  intro d hd
  obtain ⟨⟨hd1, hdy⟩, hpd⟩ := mem_hits.mp hd
  exact mem_hits.mpr ⟨⟨hd1, hdy.trans hy⟩, hpd⟩

theorem restrict {n Y Z : ℕ} {x : ℕ → ℚ} (hy : Y ≤ Z) (h : Admissible n Z x) :
    Admissible n Y x := by
  refine ⟨fun d hd => h.1 d (Icc_subset_Icc le_rfl hy hd), ?_⟩
  intro p hp hpy
  refine le_trans (sum_le_sum_of_subset_of_nonneg (hits_mono hy) ?_) (h.2 p hp (hpy.trans hy))
  intro d hd _
  exact (h.1 d (mem_filter.mp hd).1).1

/-- Admissibility and excess transfer under congruence modulo the primorial. -/
theorem periodic {n m Y : ℕ} (hn : Y < n) (hm : Y < m)
    (hmod : n ≡ m [MOD primorial Y]) (x : ℕ → ℚ) :
    (Admissible n Y x ↔ Admissible m Y x) ∧ excess n Y x = excess m Y x := by
  have hs : ∀ p : ℕ, p.Prime → p ≤ Y → hits n Y p = hits m Y p := by
    intro p hp hpy
    ext d
    rw [mem_hits, mem_hits]
    exact ⟨fun h => ⟨h.1, transfer_dvd hn hmod h.1.2 hp hpy h.2⟩,
      fun h => ⟨h.1, transfer_dvd hm hmod.symm h.1.2 hp hpy h.2⟩⟩
  constructor
  · constructor
    · intro h
      refine ⟨h.1, fun p hp hpy => ?_⟩
      rw [← hs p hp hpy]
      exact h.2 p hp hpy
    · intro h
      refine ⟨h.1, fun p hp hpy => ?_⟩
      rw [hs p hp hpy]
      exact h.2 p hp hpy
  · have he := Subset.antisymm (transfer_reference hm hmod) (transfer_reference hn hmod.symm)
    rw [excess, excess, he]

/-- Appending all larger rough distances at unit weight is feasible. -/
theorem fill_admissible {n Y Z : ℕ} {x : ℕ → ℚ} (hy : Y ≤ Z) (hz : Z < n)
    (h : Admissible n Y x) : Admissible n Z (fill n Y x) := by
  have hb : ∀ d ∈ Icc 1 Z, 0 ≤ fill n Y x d ∧ fill n Y x d ≤ 1 := by
    intro d hd
    unfold fill
    split
    · next hdy => exact h.1 d (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, hdy⟩)
    · split <;> simp
  refine ⟨hb, ?_⟩
  intro p hp _
  by_cases hpy : p ≤ Y
  · have he : ∑ d ∈ hits n Y p, x d = ∑ d ∈ hits n Z p, fill n Y x d := by
      calc
        _ = ∑ d ∈ hits n Y p, fill n Y x d := by
          apply sum_congr rfl
          intro d hd
          rw [fill, if_pos (mem_hits.mp hd).1.2]
        _ = _ := by
          apply sum_subset (hits_mono hy)
          intro d hd hnot
          obtain ⟨⟨hd1, -⟩, hpd⟩ := mem_hits.mp hd
          have hdy : ¬ d ≤ Y := fun he => hnot (mem_hits.mpr ⟨⟨hd1, he⟩, hpd⟩)
          have hnr : ¬ Rough n d := fun hr => hdy ((hr p hp hpd).le.trans hpy)
          rw [fill, if_neg hdy, if_neg hnr]
    rw [← he]
    exact h.2 p hp hpy
  · have hzero : ∀ d ∈ hits n Z p, ∀ e ∈ hits n Z p, d < e → fill n Y x e = 0 := by
      intro d hd e he hde
      obtain ⟨⟨hd1, -⟩, hpd⟩ := mem_hits.mp hd
      obtain ⟨⟨-, hez⟩, hpe⟩ := mem_hits.mp he
      have hpe' := common_prime_lt hd1 hde (hez.trans_lt hz) hpd hpe
      have hnr : ¬ Rough n e := fun hr => (hr p hp hpe).not_ge hpe'.le
      rw [fill, if_neg (by omega : ¬ e ≤ Y), if_neg hnr]
    by_cases hex : ∃ d ∈ hits n Z p, fill n Y x d ≠ 0
    · obtain ⟨d, hd, hne⟩ := hex
      rw [sum_eq_single_of_mem d hd]
      · exact (hb d (mem_filter.mp hd).1).2
      · intro e he hen
        rcases lt_or_gt_of_ne hen with hel | hdl
        · exact absurd (hzero e he d hd hel) hne
        · exact hzero d hd e he hdl
    · push Not at hex
      rw [sum_eq_zero hex]
      exact zero_le_one

lemma extra_eq (n Y Z : ℕ) :
    extra n Y Z = (Ioc Y Z).filter (Rough n) := by
  ext d
  rw [mem_extra, mem_filter, mem_Ioc, and_assoc]

lemma value_split {Y Z : ℕ} (hy : Y ≤ Z) (x : ℕ → ℚ) :
    value Z x = value Y x + ∑ d ∈ Ioc Y Z, x d / (d : ℚ) := by
  have hu : Icc 1 Y ∪ Ioc Y Z = Icc 1 Z := by
    ext d
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 Y) (Ioc Y Z) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    exact (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2
  rw [value, value, ← hu, sum_union hd]

/-- The extension preserves excess exactly. -/
theorem fill_excess {Y Z : ℕ} (hy : Y ≤ Z) (n : ℕ) (x : ℕ → ℚ) :
    excess n Z (fill n Y x) = excess n Y x := by
  have hval : value Y (fill n Y x) = value Y x := by
    apply sum_congr rfl
    intro d hd
    rw [fill, if_pos (mem_Icc.mp hd).2]
  have ht : (∑ d ∈ Ioc Y Z, fill n Y x d / (d : ℚ)) = weight (extra n Y Z) := by
    rw [extra_eq, weight, sum_filter]
    apply sum_congr rfl
    intro d hd
    rw [fill, if_neg (mem_Ioc.mp hd).1.not_ge]
    split <;> simp
  rw [excess, excess, value_split hy, hval, ht]
  linarith [extra_weight (n := n) hy]

/-- A feasible vector can gain at most its non-rough tail above the restricted excess. -/
theorem excess_tail {n Y Z : ℕ} {x : ℕ → ℚ} (hy : Y ≤ Z) (h : Admissible n Z x) :
    excess n Z x - excess n Y x ≤
      ∑ d ∈ Ioc Y Z with ¬ Rough n d, x d / (d : ℚ) := by
  have hle : (∑ d ∈ Ioc Y Z with Rough n d, x d / (d : ℚ)) ≤ weight (extra n Y Z) := by
    rw [extra_eq, weight]
    apply sum_le_sum
    intro d hd
    obtain ⟨hdy, hdz⟩ := mem_Ioc.mp (mem_filter.mp hd).1
    exact div_le_div_of_nonneg_right (h.1 d (mem_Icc.mpr ⟨by omega, hdz⟩)).2 (by positivity)
  rw [excess, excess, value_split hy]
  have he := sum_filter_add_sum_filter_not (Ioc Y Z) (Rough n) (fun d => x d / (d : ℚ))
  linarith [extra_weight (n := n) hy]

end
end Erdos1210.Fractional

#print axioms Erdos1210.Fractional.restrict
#print axioms Erdos1210.Fractional.periodic
#print axioms Erdos1210.Fractional.fill_admissible
#print axioms Erdos1210.Fractional.fill_excess
#print axioms Erdos1210.Fractional.excess_tail
