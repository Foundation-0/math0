import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Term counts

Exact inequalities between `N.choose p`, the number of terms of the subset expansion, and `N * d ^ 2`,
the number of scalar products `w i * u i a * u i b` summed to form the scatter matrix. These are
statements about integers, not running times.
-/

namespace CauchyBinetFaddeev

theorem le_choose {N q : ℕ} (h1 : 1 ≤ q) (h2 : q + 1 ≤ N) : N ≤ N.choose q := by
  induction N, h2 using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.choose_succ_succ']
    have := Nat.choose_pos (n := N) (k := q) (by omega)
    omega

theorem choose_two_le_choose {N p : ℕ} (h1 : 2 ≤ p) (h2 : p + 2 ≤ N) :
    N.choose 2 ≤ N.choose p := by
  induction N, h2 using Nat.le_induction with
  | base => rw [Nat.choose_symm_add]
  | succ N hN ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
    rw [Nat.choose_succ_succ N p, Nat.choose_succ_succ N 1, Nat.choose_one_right]
    exact Nat.add_le_add (le_choose (by omega) (by omega)) ih

/-- For pairs the comparison is an equivalence: the `N.choose 2` terms outnumber `N * K` exactly
when `N > 2 K + 1`. -/
theorem mul_lt_choose_two_iff (N K : ℕ) : N * K < N.choose 2 ↔ 2 * K + 1 < N := by
  rcases N with _ | N
  · simp
  · have h : 2 * (N + 1).choose 2 = (N + 1) * N := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel']
      rw [mul_comm]
      exact (Nat.even_mul_succ_self N).two_dvd
    constructor
    · intro hlt
      by_contra hc
      have : (N + 1) * N ≤ (N + 1) * (2 * K) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · intro hlt
      have : (N + 1) * (2 * K + 1) ≤ (N + 1) * N := Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- **Term-count dominance.** If `2 ≤ p ≤ N - 2` and `N > 2 d ^ 2 + 1`, there are more `p`-subsets
than the `N * d ^ 2` products needed for the scatter matrix. For `p = 2` the threshold is exact. -/
theorem subset_count_dominates {N d p : ℕ} (hp : 2 ≤ p) (hpN : p + 2 ≤ N)
    (hN : 2 * d ^ 2 + 1 < N) : N * d ^ 2 < N.choose p :=
  ((mul_lt_choose_two_iff N (d ^ 2)).2 hN).trans_le (choose_two_le_choose hp hpN)

/-- Dominance also holds with the `d` products of `d × d` matrices of the Faddeev–LeVerrier
recursion added, from `N = 3 d ^ 2 + 2` on. -/
theorem subset_count_dominates_total {N d p : ℕ} (hp : 2 ≤ p) (hpN : p + 2 ≤ N)
    (hN : 3 * d ^ 2 + 1 < N) : N * d ^ 2 + d * d ^ 3 < N.choose p := by
  refine lt_of_lt_of_le ?_ (choose_two_le_choose hp hpN)
  have h : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [show 3 * d ^ 2 + 1 + M + 1 - 1 = 3 * d ^ 2 + 1 + M by omega] at h
  nlinarith [sq_nonneg (d ^ 2), Nat.zero_le (M * d ^ 2)]

/-- The hypothesis `p + 2 ≤ N` cannot be dropped: for `p = N - 1` there are only `N` subsets. -/
theorem subset_count_not_dominant {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    N.choose (N - 1) ≤ N * d ^ 2 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The ordered-tuple expansion has `N ^ p` terms, more than `N * d ^ 2` iff `d ^ 2 < N ^ (p-1)`. -/
theorem tuple_count_dominates_iff {N d p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) :
    N * d ^ 2 < N ^ p ↔ d ^ 2 < N ^ (p - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [pow_succ' N q, Nat.add_sub_cancel, Nat.mul_lt_mul_left hN]

end CauchyBinetFaddeev
