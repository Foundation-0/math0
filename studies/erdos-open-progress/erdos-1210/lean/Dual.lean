import Erdos1210Partial

/-! Exact prime-cover inequalities. Handle the empty support at 1 separately. -/
namespace Erdos1210.Dual
open Finset

def supp (n a : ℕ) := n.primesBelow.filter (· ∣ a)
def row (n a : ℕ) : ℚ := 1 / ((n : ℚ) - a)
def mass (A : Finset ℕ) (x : ℕ → ℚ) (p : ℕ) := ∑ a ∈ A.filter (p ∣ ·), x a
def cost (n : ℕ) (y : ℕ → ℚ) (a : ℕ) := ∑ p ∈ supp n a, y p

theorem slack (n : ℕ) (A : Finset ℕ) (x y : ℕ → ℚ) :
    (∑ p ∈ n.primesBelow, y p) - ∑ a ∈ A, x a * row n a =
      (∑ p ∈ n.primesBelow, (1 - mass A x p) * y p) +
        ∑ a ∈ A, x a * (cost n y a - row n a) := by
  have h : (∑ p ∈ n.primesBelow, mass A x p * y p) = ∑ a ∈ A, x a * cost n y a := by
    simp only [cost, supp, mass, sum_filter, Finset.mul_sum, Finset.sum_mul,
      ite_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_comm]
  simp only [sub_mul, one_mul, mul_sub, sum_sub_distrib, h]
  ring

theorem weak_duality {n : ℕ} (A : Finset ℕ) (x y : ℕ → ℚ)
    (hx : ∀ a ∈ A, 0 ≤ x a)
    (hcap : ∀ p ∈ n.primesBelow, mass A x p ≤ 1)
    (hy : ∀ p ∈ n.primesBelow, 0 ≤ y p)
    (hcover : ∀ a ∈ A, row n a ≤ cost n y a) :
    ∑ a ∈ A, x a * row n a ≤ ∑ p ∈ n.primesBelow, y p := by
  rw [← sub_nonneg, slack]
  exact add_nonneg
    (sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hcap p hp)) (hy p hp))
    (sum_nonneg fun a ha => mul_nonneg (hx a ha) (sub_nonneg.mpr (hcover a ha)))

theorem unit_capacity {n : ℕ} {A : Finset ℕ} (hc : (A : Set ℕ).Pairwise Nat.Coprime)
    (p : ℕ) (hp : p ∈ n.primesBelow) : mass A (fun _ => 1) p ≤ 1 := by
  have h : (A.filter (p ∣ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hpa⟩ := mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := mem_filter.mp hb
    by_contra hab
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, (Nat.mem_primesBelow.mp hp).2, hpa, hpb⟩ (hc ha hb hab)
  simpa [mass] using (show ((A.filter (p ∣ ·)).card : ℚ) ≤ 1 by exact_mod_cast h)

def pool (n p : ℕ) := (range n).filter fun a => 2 ≤ a ∧ a.minFac = p

def price (n p : ℕ) : ℚ :=
  (pool n p).fold max 0 fun a =>
    row n a - ∑ q ∈ (supp n a).erase p,
      if p < q ∧ q < n then price n q else 0
termination_by n - p
decreasing_by omega

lemma price_nonneg (n p : ℕ) : 0 ≤ price n p := by
  rw [price, le_fold_max]
  exact Or.inl le_rfl

theorem price_le_best (n p : ℕ) : price n p ≤ best n p := by
  rw [price, fold_max_le]
  refine ⟨best_nonneg _ _, fun a ha => ?_⟩
  obtain ⟨ha, ha2, he⟩ := mem_filter.mp ha
  refine (sub_le_self _ (sum_nonneg ?_)).trans ?_
  · intro q _
    split
    · exact price_nonneg _ _
    · exact le_rfl
  · rw [← he]
    exact le_best ha2 (mem_range.mp ha)

lemma min_mem {n a : ℕ} (ha : 2 ≤ a) (hn : a < n) : a.minFac ∈ supp n a :=
  mem_filter.mpr ⟨Nat.mem_primesBelow.mpr
    ⟨(Nat.minFac_le (by omega)).trans_lt hn, Nat.minFac_prime (by omega)⟩, Nat.minFac_dvd a⟩

theorem price_covers {n a : ℕ} (ha : 2 ≤ a) (hn : a < n) :
    row n a ≤ cost n (price n) a := by
  have h : row n a - ∑ q ∈ (supp n a).erase a.minFac,
        (if a.minFac < q ∧ q < n then price n q else 0) ≤ price n a.minFac := by
    conv_rhs => rw [price]
    rw [le_fold_max]
    exact Or.inr ⟨a, mem_filter.mpr ⟨mem_range.mpr hn, ha, rfl⟩, le_rfl⟩
  rw [cost, ← add_sum_erase _ _ (min_mem ha hn)]
  apply (sub_le_iff_le_add.mp h).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro q _
  split
  · exact le_rfl
  · exact price_nonneg _ _

theorem bound {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a < n) (hc : (A : Set ℕ).Pairwise Nat.Coprime) :
    ∑ a ∈ A, row n a ≤ row n 1 + ∑ p ∈ n.primesBelow, price n p := by
  have sub : A ⊆ insert 1 (A.erase 1) := by
    intro a h
    by_cases he : a = 1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he,h⟩))
  apply (sum_le_sum_of_subset_of_nonneg sub ?_).trans
  · rw [sum_insert (notMem_erase _ _)]
    apply add_le_add le_rfl
    have hc' : (↑(A.erase 1) : Set ℕ).Pairwise Nat.Coprime :=
      hc.mono (by simp)
    have h := weak_duality (n := n) (A.erase 1) (fun _ => 1) (price n)
      (fun _ _ => zero_le_one) (unit_capacity hc') (fun p _ => price_nonneg _ p)
      (fun a h => by
        obtain ⟨hne, h⟩ := mem_erase.mp h
        have := ha a h
        exact price_covers (by omega) this.2)
    simpa using h
  · intro a h hna
    rcases mem_insert.mp h with rfl | h'
    · have : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      simp only [row, Nat.cast_one]
      exact div_nonneg zero_le_one (sub_nonneg.mpr this)
    · exact (hna (mem_erase.mp h').2).elim

end Erdos1210.Dual
#print axioms Erdos1210.Dual.slack
#print axioms Erdos1210.Dual.weak_duality
#print axioms Erdos1210.Dual.price_covers
#print axioms Erdos1210.Dual.price_le_best
#print axioms Erdos1210.Dual.bound
