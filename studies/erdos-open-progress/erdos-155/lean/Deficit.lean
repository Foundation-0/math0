import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of sums of distinct gap lengths

Relative to the interval of the largest k elements of [0,R], the
deficit in the sum of a k-set splits exactly into two nonnegative terms.
One charges the occupied small values and one the missing large values.
-/

namespace Deficit

open Finset

/-- The top-k deficit split at C = R + 1 − k. -/
theorem split {S : Finset ℕ} {R k : ℕ} (hc : S.card = k)
    (hr : ∀ x ∈ S, x ≤ R) :
    2 * (∑ x ∈ S, x) + 2 * (∑ x ∈ S, (R+1-k-x)) +
      2 * (∑ x ∈ range (R+1) \ S, (x-(R+1-k))) + k*k = (2*R+1)*k := by
  let C := R+1-k
  have hsub : S ⊆ range (R+1) := fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (hr _ hx))
  have hk : k ≤ R+1 := by simpa [hc] using card_le_card hsub
  have he : C + k = R+1 := by unfold C; omega
  have hsum : (∑ x ∈ S, x) + (∑ x ∈ S, (C-x)) = k*C + ∑ x ∈ S, (x-C) := by
    have hh : (∑ _x ∈ S, C) = k*C := by simp [hc]
    rw [← hh, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by omega)
  have htop : (∑ x ∈ range (R+1), (x-C)) = ∑ x ∈ range k, x := by
    rw [← he, sum_range_add]
    have hlow : (∑ x ∈ range C, (x-C)) = 0 := by
      exact sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le (mem_range.mp hx).le
    simp [hlow]
  have hrest := sum_sdiff (f := fun x => x-C) hsub
  rw [htop] at hrest
  have htri : (∑ x ∈ range k, x)*2 + k = k*k := by
    rw [sum_range_id_mul_two]
    cases k with
    | zero => simp
    | succ k => simp; ring
  change 2 * (∑ x ∈ S, x) + 2 * (∑ x ∈ S, (C-x)) +
      2 * (∑ x ∈ range (R+1) \ S, (x-C)) + k*k = (2*R+1)*k
  nlinarith only [hsum, hrest, htri, congrArg (fun z => z*k) he]

private theorem charge {S T : Finset ℕ} {f : ℕ → ℕ} {t : ℕ}
    (hsub : T ⊆ S) (hf : ∀ x ∈ T, t ≤ 3*f x) :
    T.card*t ≤ 3 * ∑ x ∈ S, f x := by
  have h1 : (∑ _x ∈ T, t) ≤ ∑ x ∈ T, 3*f x := sum_le_sum hf
  simp only [sum_const, smul_eq_mul, ← mul_sum] at h1
  exact h1.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub))

/-- Quantitative stability for the disjoint first and second gaps of a
cyclic ruler, assuming its second gaps fit almost exactly in their
smallest possible range. -/
theorem missing {A B : Finset ℕ} {t M R : ℕ}
    (hd : Disjoint A B) (ha : A.card = t) (hb : B.card = t)
    (hR : ∀ x ∈ A ∪ B, x ≤ R) (hsa : ∑ x ∈ A, x = M) (hsb : ∑ x ∈ B, x = 2*M)
    (ht : 1000000000 ≤ t) (hm : t*t ≤ M+t) (hu : R ≤ (5*t)/2 + t/100000000 + 1) :
    5*t ≤ 2*R+5 ∧ ((Finset.Icc t R) \ (A ∪ B)).card ≤ 100*(t/100000000+1) ∧
      (B.filter (fun x => x<t)).card ≤ 100*(t/100000000+1) := by
  have hsB := split hb (R := R) (fun x hx => hR x (mem_union_right A hx))
  rw [hsb] at hsB
  have ht0 : 0 < t := by omega
  have hr : 5*t ≤ 2*R+5 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    nlinarith only [hm, hsB,
      Nat.zero_le (∑ x ∈ B, (R+1-t-x)),
      Nat.zero_le (∑ x ∈ range (R+1) \ B, (x-(R+1-t)))]
  have hu' : 2*R ≤ 5*t + 2*(t/100000000+1) := by omega
  refine ⟨hr, ?_, ?_⟩
  · have hcard : (A ∪ B).card = 2*t := by rw [card_union_of_disjoint hd, ha, hb]; omega
    have hsU := split hcard hR
    rw [sum_union hd, hsa, hsb] at hsU
    have hch : (Icc t R \ (A ∪ B)).card*t ≤
        3 * ∑ x ∈ range (R+1) \ (A ∪ B), (x-(R+1-2*t)) := by
      apply charge
      · intro x hx
        obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hx1).2), hx2⟩
      · intro x hx
        have := mem_Icc.mp (mem_sdiff.mp hx).1
        omega
    apply Nat.le_of_mul_le_mul_right _ ht0
    nlinarith only [hsU, hch, hm, Nat.mul_le_mul_right t hu',
      Nat.zero_le (∑ x ∈ A ∪ B, (R+1-2*t-x)), Nat.zero_le t, Nat.zero_le ((t/100000000)*t)]
  · have hch : (B.filter (fun x => x<t)).card*t ≤ 3 * ∑ x ∈ B, (R+1-t-x) := by
      apply charge (filter_subset _ _)
      intro x hx
      have := (mem_filter.mp hx).2
      omega
    apply Nat.le_of_mul_le_mul_right _ ht0
    nlinarith only [hsB, hch, hm, Nat.mul_le_mul_right t hu',
      Nat.zero_le (∑ x ∈ range (R+1) \ B, (x-(R+1-t))), Nat.zero_le t, Nat.zero_le ((t/100000000)*t)]

end Deficit

#print axioms Deficit.missing
