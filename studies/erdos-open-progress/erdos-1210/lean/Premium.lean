import Dual

/-!
Price increases above the reciprocal prime baseline. The profitable set
is a packing and the least prime factor can fund each positive deficit.
-/
namespace Erdos1210.Dual
open Finset

def base (p : ℕ) : ℚ := 1 / p
def selected (n : ℕ) := (Ico 2 n).filter (fun a => cost n base a < row n a)
def gain (n a : ℕ) := row n a - cost n base a
def extraTotal (n : ℕ) := ∑ a ∈ selected n, gain n a

theorem selected_mem {n a : ℕ} (ha : a ∈ selected n) : 2 ≤ a ∧ a < n :=
  mem_Ico.mp (mem_filter.mp ha).1

theorem selected_strict {n a : ℕ} (ha : a ∈ selected n) : a ∈ selfRough n := by
  obtain ⟨ha2, hn⟩ := selected_mem ha
  have h : base a.minFac < row n a := by
    apply lt_of_le_of_lt _ (mem_filter.mp ha).2
    exact single_le_sum (f := base) (fun i _ => by unfold base; positivity) (min_mem ha2 hn)
  refine mem_filter.mpr ⟨mem_range.mpr hn, by omega, Or.inr ?_⟩
  by_contra! he
  have hd := Nat.minFac_pos a
  apply h.not_ge
  unfold row base
  rw [← Nat.cast_sub hn.le]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr he)

theorem selected_packing (n : ℕ) : (selected n : Set ℕ).Pairwise Nat.Coprime :=
  (selfRough_pairwise n).mono (fun _ h => selected_strict h)

theorem unavoidable (n : ℕ) (y : ℕ → ℚ)
    (hy : ∀ a ∈ Ico 2 n, row n a ≤ cost n y a) :
    extraTotal n ≤ ∑ p ∈ n.primesBelow, max (y p - base p) 0 := by
  let z := fun p => max (y p - base p) 0
  have hz : ∀ p, 0 ≤ z p := fun _ => le_max_right _ _
  have h : ∀ a ∈ selected n, gain n a ≤ cost n z a := by
    intro a ha
    refine (sub_le_sub_right (hy a (mem_filter.mp ha).1) (cost n base a)).trans ?_
    unfold cost
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _
  calc
    _ ≤ ∑ a ∈ selected n, cost n z a := sum_le_sum h
    _ = ∑ p ∈ n.primesBelow, mass (selected n) (fun _ => 1) p * z p := by
      simp only [mass, cost, supp, sum_filter, sum_mul, ite_mul, one_mul,zero_mul]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun p hp =>
      mul_le_of_le_one_left (hz p) (unit_capacity (selected_packing n) p hp)

def increment (n p : ℕ) := ∑ a ∈ selected n, if a.minFac = p then gain n a else 0

lemma inc_pos (n p : ℕ) : 0 ≤ increment n p := by
  apply sum_nonneg
  intro a ha
  split
  · exact sub_nonneg.mpr (mem_filter.mp ha).2.le
  · exact le_rfl

theorem inc_cost (n : ℕ) : ∑ p ∈ n.primesBelow, increment n p = extraTotal n := by
  unfold increment extraTotal
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  obtain ⟨he,hl⟩ := selected_mem ha
  rw [sum_ite_eq, if_pos (mem_filter.mp (min_mem he hl)).1]

theorem inc_covers (n : ℕ) (a : ℕ) (ha : a ∈ Ico 2 n) :
    row n a ≤ cost n (fun p => base p + increment n p) a := by
  simp only [cost, sum_add_distrib]
  by_cases h : cost n base a < row n a
  · have hs : a ∈ selected n := mem_filter.mpr ⟨ha,h⟩
    have hx : gain n a ≤ increment n a.minFac := by
      have hl := single_le_sum (s := selected n)
        (f := fun i => if i.minFac = a.minFac then gain n i else 0)
        (fun i hi => by
          split
          · exact sub_nonneg.mpr (mem_filter.mp hi).2.le
          · exact le_rfl) hs
      simpa [increment] using hl
    rw [add_comm]
    exact sub_le_iff_le_add.mp (hx.trans (single_le_sum (f := increment n)
      (fun p _ => inc_pos n p) (min_mem (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)))
  · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (sum_nonneg fun p _ => inc_pos n p))

end Erdos1210.Dual
#print axioms Erdos1210.Dual.selected_packing
#print axioms Erdos1210.Dual.unavoidable
#print axioms Erdos1210.Dual.inc_cost
#print axioms Erdos1210.Dual.inc_covers
