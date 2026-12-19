import Theorems.Abc
import Theorems.Bridge.Radical

/-! An explicit bound for Brocard's equation from the abc inequality at parameter 1. -/

open Real UniqueFactorizationMonoid
namespace BrocardBound

-- Keep the exponent opaque to prevent kernel reduction of the outer power.
private noncomputable def symbolic (a : ℕ) : ℕ := Classical.choose (show ∃ v : ℕ, v = a from ⟨a, rfl⟩)
private lemma symbolic_eq (a : ℕ) : symbolic a = a := Classical.choose_spec (show ∃ v : ℕ, v = a from ⟨a, rfl⟩)

noncomputable def D1 : ℕ := 2 ^ symbolic (2 ^ 101)
theorem D1_eq : D1 = 2 ^ (2 ^ 101 : ℕ) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) (symbolic_eq _)

/-- Keep the larger half of the factors, including the middle factor for odd n. -/
private lemma tail_bound (n : ℕ) :
    (n / 2 + 1) ^ (n - n / 2) ≤ n.factorial := by
  let k := n / 2
  calc
    _ ≤ (k + 1).ascFactorial (n - k) := Nat.pow_succ_le_ascFactorial _ _
    _ ≤ k.factorial * (k + 1).ascFactorial (n - k) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ = n.factorial := by rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le (Nat.div_le_self n 2)]

lemma factorial_ge_half_pow_half {n : ℕ} (hn : 2 ≤ n) :
    (n / 2) ^ (n / 2) ≤ n.factorial := by
  refine le_trans ?_ (tail_bound n)
  exact (Nat.pow_le_pow_right (by omega : n / 2 > 0) (by omega : n / 2 ≤ n - n / 2)).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

lemma log_factorial_ge_16n {n : ℕ} (hn : 2^65 ≤ n) :
    16 * (n : ℝ) ≤ log (n.factorial : ℝ) := by
  have h : (2 ^ 64) ^ (n - n / 2) ≤ n.factorial :=
    (Nat.pow_le_pow_left (by omega : 2 ^ 64 ≤ n / 2 + 1) _).trans (tail_bound n)
  have l := log_le_log (by positivity : (0 : ℝ) < (2 ^ 64) ^ (n - n / 2 : ℕ))
    (show ((2 : ℝ) ^ 64) ^ (n - n / 2 : ℕ) ≤ (n.factorial : ℝ) by exact_mod_cast h)
  rw [log_pow, log_pow, Nat.cast_ofNat] at l
  have half : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
  have lower : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [half, l, mul_le_mul_of_nonneg_left lower
    (Nat.cast_nonneg (α := ℝ) (n - n / 2))]

private lemma log_upper {n m : ℕ} (hm : n.factorial + 1 = m ^ 2) :
    log (n.factorial : ℝ) < 12 * n + 4 * (D1 : ℝ) := by
  have hmpos : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hm
  have h := Theorems.abc_explicit 1 (Nat.factorial_pos n) one_pos
    (Nat.coprime_one_right _) hm
  rw [mul_one n.factorial, Nat.cast_pow] at h
  have hd : (2 : ℝ) ^ (2 ^ (12 * 1 + 89) : ℕ) = D1 := by
    rw [D1, symbolic_eq]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hd, show (1 + 1 / ((↑(1 : ℕ) : ℝ) + 1)) = 3 / 2 by norm_num] at h
  have hr := (Theorems.Bridge.radical_mul_pow_le n.factorial hmpos.ne' 2).trans
    (Nat.mul_le_mul_right _ (Theorems.Bridge.radical_factorial_le n))
  have bound : (m : ℝ)^2 ≤ exp D1 * ((4 : ℝ)^n * m) ^ (3/2 : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity)) (exp_pos _).le)
  have l := log_le_log (by positivity) bound
  rw [log_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity), log_exp,
    log_rpow (by positivity), log_mul (by positivity) (by positivity), log_pow] at l
  have lt := log_lt_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos n))
    (show (n.factorial : ℝ) < (m : ℝ)^2 by
      exact_mod_cast (show n.factorial < m^2 by omega))
  rw [log_pow, Nat.cast_ofNat] at lt
  have four : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  linarith only [l, lt, mul_le_mul_of_nonneg_left four (Nat.cast_nonneg (α := ℝ) n)]

theorem brocard_explicit_bound {n m : ℕ} (hm : n.factorial + 1 = m ^ 2) : n ≤ D1 := by
  by_contra! h
  have h65 : 65 ≤ symbolic (2 ^ 101) := by rw [symbolic_eq]; norm_num
  have hd : 2 ^ 65 ≤ D1 := Nat.pow_le_pow_right (by decide : 0 < 2) h65
  have lt : (D1 : ℝ) < n := Nat.cast_lt.mpr h
  linarith only [lt, log_factorial_ge_16n (hd.trans h.le), log_upper hm]

theorem brocard_pairs_finite : {(n, m) : ℕ × ℕ | n.factorial + 1 = m ^ 2}.Finite := by
  refine (Set.finite_Iic (D1, D1.factorial + 1)).subset ?_
  rintro ⟨n, m⟩ (hm : n.factorial + 1 = m ^ 2)
  have hn := brocard_explicit_bound hm
  refine ⟨hn, (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans ?_⟩
  rw [← hm]
  exact Nat.add_le_add_right (Nat.factorial_le hn) 1

example : 7 ≤ D1 := brocard_explicit_bound (m := 71) (by decide)

#print axioms D1_eq
#print axioms factorial_ge_half_pow_half
#print axioms log_factorial_ge_16n
#print axioms brocard_explicit_bound
#print axioms brocard_pairs_finite
end BrocardBound
