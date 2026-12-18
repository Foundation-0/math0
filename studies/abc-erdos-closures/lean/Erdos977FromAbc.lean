import Erdos936FromAbc
import Mathlib.Data.Nat.MaxPrimeFac

open Filter UniqueFactorizationMonoid
namespace Erdos977

theorem radical_le_exp_of_smooth {n b : ℕ} (h : n.maxPrimeFac ≤ b) :
    radical n ≤ 4 ^ b := by
  refine le_trans (Nat.le_of_dvd (primorial_pos b) ?_) (primorial_le_four_pow b)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  obtain ⟨pp, dvd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_maxPrimeFac hn pp dvd).trans h)), pp⟩

theorem factorial_of_abc (h_abc : AbcConjecture) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  obtain ⟨K, hK⟩ := h_abc 1 one_pos
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨b, hb⟩ := exists_nat_ge t
  let B : ℝ := (4 * 4 ^ b) ^ 2
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul |K|
  filter_upwards [lim.eventually_lt_const (show |K| * 0 < 1 by simp), eventually_gt_atTop 0]
    with n hn hn0
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at hn
  refine hb.trans ((le_div_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mpr ?_)
  suffices b * n ≤ (n.factorial + 1).maxPrimeFac by exact_mod_cast this
  by_contra! small
  have rad : radical (n.factorial * (n.factorial + 1)) ≤ 4 ^ n * 4 ^ (b * n) :=
    (Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd).trans
      (Nat.mul_le_mul (Erdos936.radical_factorial_le n) (radical_le_exp_of_smooth small.le))
  have abc := hK n.factorial 1 _ (Nat.factorial_pos _) one_pos (Nat.coprime_one_right _) rfl
  rw [mul_one, show (1 : ℝ) + 1 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast] at abc
  have upper : ((radical (n.factorial * (n.factorial + 1)) : ℕ) : ℝ) ≤ (4 * 4 ^ b : ℝ) ^ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast rad
  apply hn.not_ge
  calc
    (n.factorial : ℝ) ≤ ((n.factorial + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    _ ≤ _ := abc
    _ ≤ |K| * ((4 * 4 ^ b : ℝ) ^ n) ^ 2 := by gcongr; exact le_abs_self _
    _ = |K| * B ^ n := by unfold B; rw [← pow_mul, mul_comm n, pow_mul]

end Erdos977
