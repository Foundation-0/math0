import Erdos1073Partial

/-! Finite Euler product bound for the divisors of a factorial plus one. -/

open Nat Finset
namespace Erdos1073

/-- The size constraint on the product of all distinct prime divisors. -/
theorem factorial_prime_count {n : ℕ} (hn : 0 < n) :
    #((n ! + 1).primeFactors) ≤ n := by
  apply (Nat.pow_le_pow_iff_right (show 1 < n+1 by omega)).mp
  calc
    (n+1)^#((n ! + 1).primeFactors) =
        ∏ _ ∈ (n ! + 1).primeFactors, (n+1) := by rw [prod_const]
    _ ≤ ∏ p ∈ (n ! + 1).primeFactors, p := by
      refine prod_le_prod' fun p hp => ?_
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Erdos1073Partial.lt_of_prime_dvd hpr hd dvd_rfl
    _ ≤ n ! + 1 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    _ ≤ (n+1)^n := Nat.succ_le_of_lt
      ((Nat.factorial_le_pow n).trans_lt (Nat.pow_lt_pow_left (by omega) hn.ne'))

/-- A strict-cutoff Rankin bound for the divisors of any positive integer. -/
theorem rankin_divisors {N : ℕ} (hN : 0 < N) {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    (#(N.divisors.filter fun d : ℕ => (d : ℝ) < x) : ℝ) ≤
      x^s * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)^(-s))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)^(-s)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have f0 (m : ℕ) : 0 ≤ f m := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have f1 {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 p)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have E := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) f1 N.primeFactors).2
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)] at E
  let D := N.divisors.filter fun d : ℕ => (d : ℝ) < x
  have hfac : N ∈ factoredNumbers N.primeFactors :=
    Nat.mem_factoredNumbers_of_primeFactors_subset hN.ne' (by exact Finset.Subset.refl _)
  let e : ↥D ↪ factoredNumbers N.primeFactors :=
    { toFun := fun d => ⟨d.val, Nat.mem_factoredNumbers_of_dvd hfac
        (Nat.mem_divisors.mp (Finset.mem_filter.mp d.property).1).1⟩
      inj' := by
        intro a b hab
        exact Subtype.ext (congrArg (fun m : factoredNumbers N.primeFactors => m.val) hab) }
  have hxp : 0 < x := by linarith
  calc
    (#D : ℝ) = ∑ _ ∈ D.attach, (1 : ℝ) := by simp
    _ ≤ x^s * ∑ m ∈ D.attach.map e, f m.val := by
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      obtain ⟨hd, hdx⟩ := Finset.mem_filter.mp d.property
      have hd0 : (0 : ℝ) < d.val := by exact_mod_cast Nat.pos_of_mem_divisors hd
      change 1 ≤ x^s * (d.val : ℝ)^(-s)
      rw [Real.rpow_neg hd0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hd0.le hdx.le hs.le
    _ ≤ x^s * ∑' m : factoredNumbers N.primeFactors, f m.val :=
      mul_le_mul_of_nonneg_left (E.summable.sum_le_tsum _ (fun m _ => f0 m.val))
        (by positivity)
    _ = _ := by rw [E.tsum_eq]; rfl

/-- Uniform bound for each index, retaining all divisors including one and primes. -/
theorem rankin_factorial {n : ℕ} (hn : 0 < n) {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    (#((n ! + 1).divisors.filter fun d : ℕ => (d : ℝ) < x) : ℝ) ≤
      x^s * ((1 - ((n : ℝ) + 1)^(-s))⁻¹)^n := by
  refine (rankin_divisors (N := n ! + 1) (by omega) hx hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
  have hn' : (1 : ℝ) < n+1 := by exact_mod_cast (show 1 < n+1 by omega)
  have hn0 : 0 < 1 - ((n : ℝ) + 1)^(-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hn' (by linarith))
  have compare (p : ℕ) (hp : p ∈ (n ! + 1).primeFactors) :
      1 - ((n : ℝ) + 1)^(-s) ≤ 1 - (p : ℝ)^(-s) := by
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hn1 : n + 1 ≤ p := Erdos1073Partial.lt_of_prime_dvd hp' hd dvd_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by linarith)
      (by exact_mod_cast hn1) (by linarith)) _
  calc
    _ ≤ ∏ _ ∈ (n ! + 1).primeFactors, (1 - ((n : ℝ) + 1)^(-s))⁻¹ := by
      refine Finset.prod_le_prod (fun p hp => inv_nonneg.mpr (hn0.le.trans (compare p hp))) ?_
      intro p hp
      exact (inv_le_inv₀ (hn0.trans_le (compare p hp)) hn0).mpr (compare p hp)
    _ ≤ _ := by
      rw [Finset.prod_const]
      apply pow_le_pow_right₀ _ (factorial_prime_count hn)
      exact (one_le_inv₀ hn0).mpr (sub_le_self _ (by positivity))

/-- Exponential version of the individual bound, uniform in the index. -/
theorem rankin_exp {n : ℕ} (hn : 0 < n) {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    (#((n ! + 1).divisors.filter fun d : ℕ => (d : ℝ) < x) : ℝ) ≤
      x^s * Real.exp ((n : ℝ)^(1-s) / (1 - (2:ℝ)^(-s))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let z := ((n:ℝ) + 1)^(-s)
  let c := 1 - (2:ℝ)^(-s)
  have hz : 0 ≤ z := by unfold z; positivity
  have hc : 0 < c := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith))
  have hzc : c ≤ 1 - z :=
    sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)) _
  have he : (1-z)⁻¹ ≤ Real.exp (z / c) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    apply (inv_le_iff_one_le_mul₀ (hc.trans_le hzc)).mpr
    have haux : z ≤ z/c * (1-z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hzc hz
    linarith
  have hz' : (n : ℝ) * z ≤ (n : ℝ)^(1-s) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ)^(-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith)) hn0.le
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
  refine (rankin_factorial hn hx hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
  refine le_trans (pow_le_pow_left₀ (inv_nonneg.mpr (hc.le.trans hzc)) he n) ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hz' hc.le

/-- Every distinct divisor below x from the indicated initial segment.
This includes all qualifying composites having a witness in the segment. -/
noncomputable def initialDivisors (x : ℝ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).biUnion fun n => (n ! + 1).divisors.filter fun d : ℕ => (d : ℝ) < x

theorem mem_initialDivisors {x : ℝ} {N d : ℕ} :
    d ∈ initialDivisors x N ↔ ∃ n : ℕ, (1 ≤ n ∧ n ≤ N) ∧ d ∣ n ! + 1 ∧ (d : ℝ) < x := by
  simp [initialDivisors, Nat.mem_divisors]

/-- Explicit bound for the entire initial segment. -/
theorem rankin_segment (N : ℕ) {x s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (hs' : s ≤ 1) :
    (#(initialDivisors x N) : ℝ) ≤
      N * (x^s * Real.exp ((N : ℝ)^(1-s) / (1 - (2:ℝ)^(-s)))) := by
  let D := fun n : ℕ => (n ! + 1).divisors.filter fun d : ℕ => (d : ℝ) < x
  have hc : 0 < 1 - (2:ℝ)^(-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (#(D n) : ℝ) := by
      have h : #(initialDivisors x N) ≤ ∑ n ∈ Icc 1 N, #(D n) := Finset.card_biUnion_le
      exact_mod_cast h
    _ ≤ ∑ _ ∈ Icc 1 N, x^s * Real.exp ((N : ℝ)^(1-s) / (1 - (2:ℝ)^(-s))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      refine (rankin_exp hn1 hx hs).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (by positivity) (by exact_mod_cast hnN) (by linarith)) hc.le)
    _ = _ := by simp [Nat.card_Icc]

/-- Specialization to N ≤ (log x)^B with s = 1 - 1/(2B). -/
theorem rankin_polylog {N : ℕ} {x B : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hN : (N : ℝ) ≤ (Real.log x)^B) :
    (#(initialDivisors x N) : ℝ) ≤
      N * (x^(1 - 1/(2*B)) * Real.exp (4 * Real.sqrt (Real.log x))) := by
  let s := 1 - 1/(2*B)
  have hB0 : 0 < B := by linarith
  have hhalf : 1 / 2 ≤ s := by
    have : 1/(2*B) ≤ (1:ℝ)/2 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    unfold s
    linarith
  have hs : 0 < s := by linarith
  have hs' : s ≤ 1 := sub_le_self _ (by positivity)
  have hc : 1/4 ≤ 1 - (2:ℝ)^(-s) := by
    have hu : (2:ℝ)^(-s) ≤ (2:ℝ)^(-(1/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (1/2), ← Real.sqrt_eq_rpow] at hu
    have hil : (4:ℝ)/3 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      (by norm_num)
    have hu' : (Real.sqrt 2)⁻¹ ≤ (3:ℝ)/4 :=
      (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    linarith
  have hNs : (N:ℝ)^(1-s) ≤ Real.sqrt (Real.log x) := by
    refine (Real.rpow_le_rpow (by positivity) hN (by linarith : 0 ≤ 1-s)).trans_eq ?_
    rw [← Real.rpow_mul (Real.log_nonneg hx), Real.sqrt_eq_rpow]
    congr 1
    unfold s
    field_simp
    ring
  refine (rankin_segment N hx hs hs').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ (by linarith : 0 < 1 - (2:ℝ)^(-s))).mpr
  nlinarith [Real.sqrt_nonneg (Real.log x)]

#print axioms factorial_prime_count
#print axioms rankin_divisors
#print axioms rankin_factorial
#print axioms rankin_exp
#print axioms mem_initialDivisors
#print axioms rankin_segment
#print axioms rankin_polylog

end Erdos1073
