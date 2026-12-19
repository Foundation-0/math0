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
# Integer semicircle estimates
The circle has circumference 4t. All estimates use doubled distances,
so odd and even t are handled together.
-/
namespace Phase
open Finset

def dist (t : ℕ) (z : ℤ) : ℤ :=
  min (z % (4*(t:ℤ))) (4*t - z % (4*(t:ℤ)))

private theorem nearest {t : ℕ} (ht : 0 < t) (x q : ℤ) :
    dist t x ≤ |x - 4*t*q| := by
  have h := Int.emod_add_mul_ediv x (4*t)
  have h₀ := Int.emod_nonneg x (show (4:ℤ)*t ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos x (show (4:ℤ)*t > 0 by omega)
  unfold dist
  by_cases hq : q ≤ x / (4*t)
  · have := mul_le_mul_of_nonneg_left hq (show (0:ℤ) ≤ 4*t by omega)
    rw [abs_eq_max_neg]
    omega
  · have := mul_le_mul_of_nonneg_left (show x / (4*t) + 1 ≤ q by omega)
      (show (0:ℤ) ≤ 4*t by omega)
    rw [mul_add, mul_one] at this
    rw [abs_eq_max_neg]
    omega

private theorem lip_one {t : ℕ} (ht : 0 < t) (x y : ℤ) : dist t x - dist t y ≤ |x-y| := by
  have h := Int.emod_add_mul_ediv y (4*t)
  have h₀ := Int.emod_nonneg y (show (4:ℤ)*t ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos y (show (4:ℤ)*t > 0 by omega)
  have h₂ := nearest ht x (y / (4*t))
  have h₃ := nearest ht x (y / (4*t)+1)
  rw [mul_add, mul_one] at h₃
  unfold dist at *
  simp only [abs_eq_max_neg] at *
  omega

theorem lip {t : ℕ} (ht : 0 < t) (x y : ℤ) : |dist t x - dist t y| ≤ |x-y| := by
  have := lip_one ht x y
  have := lip_one ht y x
  simp only [abs_eq_max_neg] at *
  omega

private def cap (t i : ℕ) : ℤ :=
  3 * max ((t:ℤ) - 1 - 2*i) 0 - 2 * max ((t:ℤ) - 3 - 6*i) 0

private theorem cap_pair {t i : ℕ} (hi : i < t) :
    dist t (3*(2*(i:ℤ)+1-t)) = cap t i + cap t (t-1-i) := by
  unfold dist cap
  let z := 3*(2*(i:ℤ)+1-t)
  by_cases hz : 0 ≤ z
  · rw [Int.emod_eq_of_lt hz (by unfold z; omega)]
    unfold z at hz
    omega
  · have he : z % (4*(t:ℤ)) = z + 4*t := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> unfold z at * <;> omega
    rw [he]
    unfold z at *
    omega

private theorem clipped_sum (t n : ℕ) (hn : n ≤ t) (a b : ℤ)
    (hl : ∀ i : ℕ, i < n → 0 ≤ a-b*(2*i+1))
    (hr : ∀ i : ℕ, n ≤ i → a-b*(2*i+1) ≤ 0) :
    ∑ i ∈ range t, max (a - b*(2*i+1)) 0 = a*n - b*n*n := by
  rw [← sum_range_add_sum_Ico _ hn]
  have hz : ∑ i ∈ Ico n t, max (a - b*(2*i+1)) 0 = 0 :=
    sum_eq_zero (fun i hi => max_eq_right (hr i (mem_Ico.mp hi).1))
  rw [hz, add_zero]
  let f (i : ℕ) : ℤ := a*i - b*i*i
  have he : ∑ i ∈ range n, max (a - b*(2*i+1)) 0 =
      ∑ i ∈ range n, (f (i+1) - f i) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [max_eq_left (hl i (mem_range.mp hi))]
    unfold f
    push_cast
    ring
  rw [he, sum_range_sub]
  simp [f]

private theorem cap_sum (t : ℕ) :
    12 * (∑ i ∈ range t, cap t i) ≥ 7*(t:ℤ)*t-9 := by
  let n := t/2
  let m := (t+2)/6
  have h₁ := clipped_sum t n (by unfold n; omega) t 1
    (by unfold n; intros; omega) (by unfold n; intros; omega)
  have h₂ := clipped_sum t m (by unfold m; omega) t 3
    (by unfold m; intros; omega) (by unfold m; intros; omega)
  have he : ∀ i : ℕ, cap t i =
      3 * max ((t:ℤ)-1*(2*i+1)) 0 - 2 * max ((t:ℤ)-3*(2*i+1)) 0 := by
    intro i
    unfold cap
    omega
  simp_rw [he, sum_sub_distrib, ← mul_sum, h₁, h₂]
  have h₃ : ((t:ℤ)-2*n)^2 ≤ 1 := by
    have h : (t:ℤ)-2*n = 0 ∨ (t:ℤ)-2*n = 1 := by unfold n; omega
    rcases h with h|h <;> rw [h] <;> norm_num
  nlinarith only [h₃, sq_nonneg ((t:ℤ)-6*m)]

theorem ideal {t : ℕ} (_ht : 0 < t) :
    6 * (∑ i ∈ range t, dist t (3*(2*(i:ℤ)+1-t))) ≥ 7*(t:ℤ)*t-9 := by
  have he : (∑ i ∈ range t, dist t (3*(2*(i:ℤ)+1-t))) =
      ∑ i ∈ range t, (cap t i + cap t (t-1-i)) :=
    sum_congr rfl fun _ hi => cap_pair (mem_range.mp hi)
  rw [he, sum_add_distrib, sum_range_reflect]
  have := cap_sum t
  omega

private def side (t : ℕ) (z : ℤ) : ℤ := if z % (4*(t:ℤ)) < 2*t then 1 else 0
private def sep (t : ℕ) (x y : ℤ) : ℤ :=
  side t x * (1-side t y) + (1-side t x) * side t y

private theorem flip {t : ℕ} (ht : 0 < t) (z : ℤ) :
    side t (z + 2*t) = 1 - side t z := by
  have h₀ := Int.emod_nonneg z (show (4:ℤ)*t ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos z (show (4:ℤ)*t > 0 by omega)
  unfold side
  rw [← Int.emod_add_emod z]
  by_cases hz : z % (4*(t:ℤ)) < 2*t
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    split_ifs <;> omega

private theorem pair_count {t : ℕ} (ht : 0 < t) (x y : ℤ) :
    ∑ r ∈ range (2*t), sep t (x+r) (y+r) = dist t (x-y) := by
  let f (z : ℤ) := sep t (x-y+z) z
  let S (z : ℤ) := ∑ r ∈ range (2*t), f (z+r)
  have hstep (z : ℤ) : S (z+1) = S z := by
    have hper : f (z+2*t) = f z := by
      unfold f sep
      rw [← add_assoc, flip ht, flip ht]
      ring
    have h₁ := sum_range_succ' (fun i => f (z+i)) (2*t)
    rw [sum_range_succ] at h₁
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, add_zero, hper] at h₁
    unfold S
    simp_rw [show ∀ i : ℕ, z+1+i = z+(i+1) by intros; omega]
    omega
  have hshift (z : ℤ) : S z = S 0 := by
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih => rw [← hstep, sub_add_cancel, ih]
  have he : ∑ r ∈ range (2*t), sep t (x+r) (y+r) = S y := by
    unfold S f
    simp only [← add_assoc, sub_add_cancel]
  rw [he, hshift]
  unfold S f
  simp only [zero_add]
  let a := (x-y) % (4*(t:ℤ))
  have h₀ : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have h₁ : a < 4*t := Int.emod_lt_of_pos _ (by omega)
  have hh (i : ℕ) (hi : i ∈ range (2*t)) :
      sep t (x-y+i) i = if 2*(t:ℤ) ≤ a+i ∧ a+i < 4*t then 1 else 0 := by
    have := mem_range.mp hi
    have hz : side t i = 1 := by
      unfold side
      rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
    unfold sep
    rw [hz]
    unfold side
    rw [← Int.emod_add_emod (x-y)]
    change (if (a+i) % (4*(t:ℤ)) < _ then _ else _) * _ +
      (1 - (if (a+i) % (4*(t:ℤ)) < _ then _ else _)) * _ = _
    by_cases hw : a+i < 4*t
    · rw [Int.emod_eq_of_lt (by omega) hw]
      split_ifs <;> omega
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      split_ifs <;> omega
  rw [sum_congr rfl hh, sum_boole]
  have hset : {i ∈ range (2*t) | 2*(t:ℤ) ≤ a+(i:ℕ) ∧ a+(i:ℕ) < 4*t} =
      Ico (2*t-a.toNat) (min (2*t) (4*t-a.toNat)) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  change _ = min a (4*(t:ℤ) - a)
  omega

private theorem cross_count (c : ℕ → ℤ) (hc : ∀ i, c i = 0 ∨ c i = 1) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range i, (c i * (1-c j) + (1-c i) * c j)) =
    (∑ i ∈ range n, c i) * (n - ∑ i ∈ range n, c i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ c, ih]
    rcases hc n with h|h <;> simp [h, sum_sub_distrib] <;> ring

private theorem cross_seven (t : ℕ) (x : ℕ → ℤ) :
    (∑ i ∈ range 7, ∑ j ∈ range i, sep t (x i) (x j)) ≤ 12 := by
  let c (i : ℕ) := side t (x i)
  have hc (i : ℕ) : c i = 0 ∨ c i = 1 := by
    unfold c side
    split <;> simp
  unfold sep
  rw [cross_count c hc]
  let z := ∑ i ∈ range 7, c i
  norm_num only [Nat.cast_ofNat]
  have : 0 ≤ (z - 3) * (z - 4) := by
    by_cases hz : z ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  change z * (7 - z) ≤ 12
  nlinarith

/-- Each of 2t semicircle cuts separates at most 12 of 21 unordered pairs. -/
theorem seven {t : ℕ} (ht : 0 < t) (y : ℕ → ℤ) :
    (∑ i ∈ range 7, ∑ j ∈ range i, dist t (y i - y j)) ≤ 24*(t:ℤ) := by
  simp_rw [← pair_count ht]
  have hs (i : ℕ) : (∑ j ∈ range i, ∑ r ∈ range (2*t), sep t (y i+r) (y j+r)) =
      ∑ r ∈ range (2*t), ∑ j ∈ range i, sep t (y i+r) (y j+r) := sum_comm
  simp_rw [hs]
  rw [sum_comm]
  calc
    _ ≤ ∑ _r ∈ range (2*t), (12:ℤ) := sum_le_sum fun r _ =>
      cross_seven t (fun i => y i+r)
    _ = _ := by simp; ring

/-- The same estimate for a block of t integers with a displaced centre. -/
theorem nearby {t l d b : ℕ} (ht : 0<t)
    (hl : |2*(l:ℤ)+(t:ℤ)-1-2*(d:ℤ)*t| ≤ 4*(b:ℤ)) :
    7*(t:ℤ)*t - 9 - 72*(b:ℤ)*t ≤ 6*(∑ x ∈ Finset.Ico l (l+t), dist t (6*((x:ℤ)-(d:ℤ)*t))) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [mul_assoc 2 (d:ℤ) (t:ℤ)] at hl
  have h (i : ℕ) : dist t (3*(2*(i:ℤ)+1-t)) ≤
      dist t (6*(((l+i:ℕ):ℤ)-(d:ℤ)*t)) + 12*b := by
    have hh := lip ht (3*(2*(i:ℤ)+1-t)) (6*(((l+i:ℕ):ℤ)-(d:ℤ)*t))
    simp only [abs_eq_max_neg, Nat.cast_add] at hl hh ⊢
    omega
  have hs := sum_le_sum (s := range t) (fun i _ => h i)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  nlinarith only [hs, ideal ht]

end Phase

#print axioms Phase.ideal
#print axioms Phase.seven
#print axioms Phase.lip
#print axioms Phase.nearby
