import Erdos1073Partial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Two prime sum bounds. The first uses the first term in Legendre's formula
for x!. The second interpolates Chebyshev's theta bound with a cardinality cap.
-/

open Real Nat Finset
noncomputable section
namespace Erdos1073

theorem mertens (x : ℕ) (hx : 1 ≤ x) :
    (∑ p ∈ x.primesLE, Real.log p / p) ≤ 2 * Real.log x := by
  have hpos : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x from hx)
  have hsub : x.primesLE ⊆ (x !).primeFactors := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact hpr.mem_primeFactors (Nat.dvd_factorial hpr.pos hle) (factorial_ne_zero x)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ 2 * ∑ p ∈ x.primesLE, ((x !).factorization p : ℝ) * Real.log p := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
      have hl : x / p ≤ (x !).factorization p := by
        rw [factorization_factorial hpr (show Nat.log p x < Nat.log p x + 2 by omega)]
        simpa only [pow_one] using single_le_sum (f := fun i => x / p ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p x + 2) by simp)
      have hd : 1 ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hle)
      have hu := Nat.mod_lt x hpr.pos
      have he := Nat.mod_add_div x p
      have hxp : x ≤ (2 * (x !).factorization p) * p := by
        have := Nat.mul_le_mul_left p (show x / p + 1 ≤ 2 * (x !).factorization p by omega)
        nlinarith
      have hpr' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hdiv : (x:ℝ) / p ≤ 2 * (x !).factorization p :=
        (div_le_iff₀ hpr').mpr (by exact_mod_cast hxp)
      calc
        _ = ((x:ℝ) / p) * Real.log p := by ring
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv hlp
    _ ≤ 2 * Real.log (x !) := by
      rw [Real.log_nat_eq_sum_factorization (x !), Finsupp.sum, Nat.support_factorization]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      have hp1 := (prime_of_mem_primeFactors hp).one_lt
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp1.le))
    _ ≤ 2 * Real.log ((x:ℝ)^x) := by
      have hfac : 0 < ((x !):ℝ) := by exact_mod_cast factorial_pos x
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hfac (by exact_mod_cast factorial_le_pow x)) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

theorem cap (p y : ℕ) (hp : 2 ≤ p) (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime ∧ q ≤ y)
    (hsize : S.card ≤ p^2) :
    (∑ q ∈ S, (Real.log q)^2) ≤ 1000 * y * Real.log p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlp : (1:ℝ)/2 ≤ Real.log p := by
    exact le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hp2)
  have hpos : 0 ≤ Real.log p := by linarith
  have hy : 0 ≤ (y:ℝ) := Nat.cast_nonneg y
  by_cases h : y ≤ p^4
  · have htheta : (∑ q ∈ S, Real.log q) ≤ 3 * y := by
      calc
        _ ≤ ∑ q ∈ y.primesLE, Real.log q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact fun q hq => Nat.mem_primesLE.mpr (hpr q hq).symm
          · intro q hq _
            exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le)
        _ = Chebyshev.theta y := (Chebyshev.theta_eq_sum_primesLE_log _).symm
        _ ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) hy
    calc
      _ ≤ (∑ q ∈ S, Real.log q) * (4 * Real.log p) := by
        rw [sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hprime, hqy⟩ := hpr q hq
        have h1 : 0 < (q:ℝ) := by exact_mod_cast hprime.pos
        have h2 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
        have h3 := Real.log_le_log h1 (show (q:ℝ) ≤ (p:ℝ)^4 by exact_mod_cast hqy.trans h)
        rw [Real.log_pow] at h3
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by simpa using h3) h2
      _ ≤ 3 * y * (4 * Real.log p) := mul_le_mul_of_nonneg_right htheta (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hy hpos]
  · have hs : (S.card:ℝ) ≤ √(y:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (show S.card ^ 2 ≤ y from (Nat.pow_le_pow_left hsize 2).trans
        (by rw [← pow_mul]; exact le_of_not_ge h))
    calc
      _ ≤ ∑ _q ∈ S, 16 * √(y:ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq1,hq2⟩ := hpr q hq
        have hqn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1.one_lt.le)
        have hq3 := Real.log_le_rpow_div (Nat.cast_nonneg q) (by norm_num : 0 < (1:ℝ)/4)
        calc
          _ ≤ ((q:ℝ)^((1:ℝ)/4) / ((1:ℝ)/4))^2 := by gcongr
          _ = 16 * √(q:ℝ) := by
            rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q), Real.sqrt_eq_rpow]
            norm_num
            ring
          _ ≤ _ := by gcongr
      _ = (S.card:ℝ) * (16 * √(y:ℝ)) := by simp
      _ ≤ √(y:ℝ) * (16 * √(y:ℝ)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 16 * y := by nlinarith [Real.sq_sqrt hy]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlp hy]

#print axioms mertens
#print axioms cap
end Erdos1073
