import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Finite arithmetic for Erdős problem 311

All sets of denominators are finite sets of natural numbers. The hypothesis
`A ⊆ Icc 1 N` imposes positivity and the cutoff. The sign convention is sum minus one.
-/

open Finset
namespace Gap311

def D (N : ℕ) : ℕ := (Icc 1 N).lcm id

def M (N : ℕ) (A : Finset ℕ) : ℤ :=
  (∑ n ∈ A, ((D N / n : ℕ) : ℤ)) - D N

def err (A : Finset ℕ) : ℚ := (∑ n ∈ A, 1 / (n : ℚ)) - 1

def block (N q : ℕ) (A : Finset ℕ) : ℤ :=
  ∑ n ∈ A with q ∣ n, ((D N / n : ℕ) : ℤ)

variable {N p a n : ℕ} {A : Finset ℕ}

theorem D_ne (N : ℕ) : D N ≠ 0 := by
  unfold D
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun _ h => Nat.ne_of_gt (mem_Icc.mp h).1

theorem dvd_D (hn : n ∈ Icc 1 N) : n ∣ D N := dvd_lcm (f := id) hn

theorem clear_error (hA : A ⊆ Icc 1 N) : err A * D N = (M N A : ℚ) := by
  unfold err M
  rw [sub_mul, one_mul, sum_mul, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
  refine congrArg (· - (D N : ℚ)) (sum_congr rfl ?_)
  intro n hn
  have hne : (n : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (mem_Icc.mp (hA hn)).1
  rw [Int.cast_natCast, div_mul_eq_mul_div, one_mul, div_eq_iff hne]
  exact_mod_cast (Nat.div_mul_cancel (dvd_D (hA hn))).symm

theorem error_eq (hA : A ⊆ Icc 1 N) : err A = (M N A : ℚ) / D N :=
  (eq_div_iff (by exact_mod_cast D_ne N : (D N : ℚ) ≠ 0)).mpr (clear_error hA)

theorem gap_lower (hA : A ⊆ Icc 1 N) (hne : err A ≠ 0) : 1 / (D N : ℚ) ≤ |err A| := by
  rw [error_eq hA] at hne ⊢
  have hm : M N A ≠ 0 := fun h => hne (by simp [h])
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (D N) : (0 : ℚ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |M N A| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hm
  exact_mod_cast h

/-- The first prime power above the cutoff cannot divide the LCM. -/
theorem next_power (hp : p.Prime) (hhi : N < p ^ (a+1)) : ¬ p ^ (a+1) ∣ D N := by
  rw [hp.pow_dvd_iff_le_factorization (D_ne N)]
  suffices (D N).factorization p ≤ a by omega
  unfold D
  rw [Finset.factorization_lcm (fun k h => Nat.ne_of_gt (mem_Icc.mp h).1)]
  apply Finset.sup_le_iff.mpr
  intro k hk
  have h := mem_Icc.mp hk
  change k.factorization p ≤ a
  by_contra! hka
  have hd : p ^ (a+1) ∣ k :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.1)).mpr hka
  exact hhi.not_ge ((Nat.le_of_dvd h.1 hd).trans h.2)

theorem power_dvd (hp : p.Prime) (hlo : p ^ a ≤ N) : p ^ a ∣ D N :=
  dvd_D (mem_Icc.mpr ⟨pow_pos hp.pos a, hlo⟩)

/-- Exactly the denominators divisible by the top power survive individually mod p. -/
theorem weight_dvd_iff (hp : p.Prime) (hlo : p ^ a ≤ N) (hhi : N < p ^ (a+1))
    (hn : n ∈ Icc 1 N) : p ∣ D N / n ↔ ¬ p ^ a ∣ n := by
  constructor
  · intro hd hq
    apply next_power hp hhi
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hq hd).trans (dvd_of_eq (Nat.mul_div_cancel' (dvd_D hn)))
  · intro hq
    by_contra hnd
    apply hq
    apply ((hp.coprime_iff_not_dvd.mpr hnd).pow_left a).dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' (dvd_D hn)]
    exact power_dvd hp hlo

theorem residue (hA : A ⊆ Icc 1 N) (hp : p.Prime) (ha : 0 < a)
    (hlo : p ^ a ≤ N) (hhi : N < p ^ (a+1)) :
    M N A ≡ block N (p^a) A [ZMOD (p : ℤ)] := by
  have hd : (p : ℤ) ∣ (D N : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((dvd_pow_self p ha.ne').trans (power_dvd hp hlo))
  have hs : (p : ℤ) ∣ ∑ n ∈ A with ¬p ^ a ∣ n, ((D N / n : ℕ) : ℤ) := by
    apply dvd_sum
    intro n hn
    obtain ⟨h, hq⟩ := mem_filter.mp hn
    exact Int.natCast_dvd_natCast.mpr ((weight_dvd_iff hp hlo hhi (hA h)).mpr hq)
  apply Int.modEq_iff_dvd.mpr
  unfold M block
  rw [← sum_filter_add_sum_filter_not A (fun n => p ^ a ∣ n)
    (fun n => ((D N / n : ℕ) : ℤ)), add_sub_assoc, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_sub hs hd)

/-- The full binary label at an upper-half prime power. -/
theorem binary_block {q : ℕ} (hA : A ⊆ Icc 1 N) (hhalf : N < 2 * q) :
    block N q A = if q ∈ A then ((D N / q : ℕ) : ℤ) else 0 := by
  have hf : A.filter (fun n => q ∣ n) = if q ∈ A then {q} else ∅ := by
    ext n
    rw [mem_filter]
    have he : n ∈ A → q ∣ n → n = q := by
      intro hn hd
      have h := mem_Icc.mp (hA hn)
      exact Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt h.1) hd (h.2.trans_lt hhalf)
    split
    · rename_i hmem
      rw [mem_singleton]
      exact ⟨fun h => he h.1 h.2, by rintro rfl; exact ⟨hmem, dvd_rfl⟩⟩
    · rename_i hmem
      simp only [notMem_empty, iff_false]
      exact fun ⟨hn, hd⟩ => hmem (he hn hd ▸ hn)
  unfold block
  rw [hf]
  split <;> simp only [sum_singleton, sum_empty]

/-- If the only possible multiple is the prime power itself, the modulus
distinguishes its inclusion exactly. -/
theorem binary (hA : A ⊆ Icc 1 N) (hp : p.Prime) (ha : 0 < a)
    (hlo : p ^ a ≤ N) (hhalf : N < 2 * p ^ a) :
    (p : ℤ) ∣ M N A ↔ p ^ a ∉ A := by
  have hhi : N < p^(a+1) := by
    rw [pow_succ, mul_comm]
    exact hhalf.trans_le (Nat.mul_le_mul_right _ hp.two_le)
  have hd := Int.modEq_iff_dvd.mp (residue hA hp ha hlo hhi)
  rw [← dvd_iff_dvd_of_dvd_sub hd]
  rw [binary_block hA hhalf]
  split
  · have hw := (weight_dvd_iff hp hlo hhi (mem_Icc.mpr ⟨pow_pos hp.pos a, hlo⟩))
    rw [Int.natCast_dvd_natCast, hw]
    simp_all
  · simp_all

variable {ι : Type*}

/-- Collect the savings of any number of distinct primes across any family
of nonzero integer factors. A given factor may save many primes. -/
theorem prime_product (I : Finset ι) (P : Finset ℕ) (z : ι → ℤ)
    (B : ℕ → Finset ι) (hP : ∀ p ∈ P, p.Prime)
    (hB : ∀ p ∈ P, B p ⊆ I)
    (hdiv : ∀ p ∈ P, ∀ i ∈ B p, (p : ℤ) ∣ z i)
    (hne : ∀ i ∈ I, z i ≠ 0) :
    (∏ p ∈ P, p ^ (B p).card) ≤ ∏ i ∈ I, (z i).natAbs := by
  classical
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i hi => (Int.natAbs_pos.mpr (hne i hi)).ne'))) ?_
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq h
    exact (Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr h)).pow
  · intro p hp
    rw [← Finset.prod_const]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun i => (z i).natAbs) (hB p hp))
    exact prod_dvd_prod_of_dvd _ _ (fun i hi => Int.natCast_dvd.mp (hdiv p hp i hi))

variable {κ : Type*}

/-- The local factors can be arbitrary integer linear combinations of the
errors, with nonvanishing tested on the rational errors themselves.
The sets B p mark factors whose corresponding blocks cancel modulo p. -/
theorem form_product (I : Finset ι) (J : Finset κ) (P : Finset ℕ)
    (S : κ → Finset ℕ) (c : ι → κ → ℤ) (e : ℕ → ℕ) (B : ℕ → Finset ι)
    (hS : ∀ j ∈ J, S j ⊆ Icc 1 N)
    (hP : ∀ p ∈ P, p.Prime ∧ 0 < e p ∧ p ^ e p ≤ N ∧ N < p ^ (e p + 1))
    (hB : ∀ p ∈ P, B p ⊆ I)
    (hdiv : ∀ p ∈ P, ∀ i ∈ B p, (p : ℤ) ∣ ∑ j ∈ J, c i j * block N (p ^ e p) (S j))
    (hne : ∀ i ∈ I, (∑ j ∈ J, (c i j : ℚ) * err (S j)) ≠ 0) :
    (∏ p ∈ P, (p : ℚ) ^ (B p).card) ≤
      (∏ i ∈ I, |∑ j ∈ J, (c i j : ℚ) * err (S j)|) * (D N : ℚ) ^ I.card := by
  let z (i : ι) := ∑ j ∈ J, c i j * M N (S j)
  have hclear (i : ι) :
      (z i : ℚ) = (∑ j ∈ J, (c i j : ℚ) * err (S j)) * D N := by
    unfold z
    rw [Int.cast_sum, sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    rw [Int.cast_mul, mul_assoc, clear_error (hS j hj)]
  have hz (i : ι) (hi : i ∈ I) : z i ≠ 0 := by
    have hd : (D N : ℚ) ≠ 0 := by exact_mod_cast D_ne N
    have h : (z i : ℚ) ≠ 0 := by rw [hclear]; exact mul_ne_zero (hne i hi) hd
    exact_mod_cast h
  have hzdiv (p : ℕ) (hp : p ∈ P) (i : ι) (hi : i ∈ B p) : (p : ℤ) ∣ z i := by
    obtain ⟨hp', ha, hl, hu⟩ := hP p hp
    refine (dvd_iff_dvd_of_dvd_sub ?_).mp (hdiv p hp i hi)
    unfold z
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro j hj
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (residue (hS j hj) hp' ha hl hu)) _
  have hprod := prime_product I P z B (fun p hp => (hP p hp).1) hB hzdiv hz
  calc
    _ ≤ ∏ i ∈ I, ((z i).natAbs : ℚ) := by exact_mod_cast hprod
    _ = ∏ i ∈ I, |(z i : ℚ)| := by
      refine prod_congr rfl ?_
      intro i _
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = _ := by
      simp_rw [hclear, abs_mul, abs_of_nonneg (Nat.cast_nonneg (D N) : (0 : ℚ) ≤ _)]
      rw [prod_mul_distrib, prod_const]

/-- A collision of two binary labels forces a prime saving on their difference. -/
theorem binary_pair {A' : Finset ℕ} (hA : A ⊆ Icc 1 N) (hA' : A' ⊆ Icc 1 N)
    (hp : p.Prime) (ha : 0 < a) (hlo : p ^ a ≤ N) (hhalf : N < 2 * p ^ a)
    (hlabel : p ^ a ∈ A ↔ p ^ a ∈ A') : (p : ℤ) ∣ M N A - M N A' := by
  have hhi : N < p^(a+1) := by
    rw [pow_succ, mul_comm]
    exact hhalf.trans_le (Nat.mul_le_mul_right _ hp.two_le)
  have hu := residue hA hp ha hlo hhi
  have hv := residue hA' hp ha hlo hhi
  rw [binary_block hA hhalf, if_congr hlabel rfl rfl] at hu
  rw [binary_block hA' hhalf] at hv
  exact Int.modEq_iff_dvd.mp (hv.trans hu.symm)

/-- A dominating summand prevents a zero factor, even with arbitrary signs. -/
theorem dominant [DecidableEq κ] (J : Finset κ) (u : κ → ℚ) {j : κ} (hj : j ∈ J)
    (h : ∑ k ∈ J.erase j, |u k| < |u j|) : ∑ k ∈ J, u k ≠ 0 := by
  intro he
  rw [← sum_erase_add _ _ hj] at he
  have hc := abs_sum_le_sum_abs u (J.erase j)
  rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hc
  exact h.not_ge hc

/-- Weighted version for integer multiplicities w. Supplying lower bounds
on the local savings and upper bounds U on the factors is sufficient. -/
theorem weighted_spacing (I : Finset ι) (J : Finset κ) (P : Finset ℕ)
    (S : κ → Finset ℕ) (c : ι → κ → ℤ) (e : ℕ → ℕ) (B : ℕ → Finset ι)
    (w : ι → ℕ) (s : ℕ → ℕ) (U : ι → ℚ)
    (hS : ∀ j ∈ J, S j ⊆ Icc 1 N)
    (hP : ∀ p ∈ P, p.Prime ∧ 0 < e p ∧ p ^ e p ≤ N ∧ N < p ^ (e p + 1))
    (hB : ∀ p ∈ P, B p ⊆ I)
    (hdiv : ∀ p ∈ P, ∀ i ∈ B p, (p : ℤ) ∣ ∑ j ∈ J, c i j * block N (p ^ e p) (S j))
    (hs : ∀ p ∈ P, s p ≤ ∑ i ∈ B p, w i)
    (hne : ∀ i ∈ I, (∑ j ∈ J, (c i j : ℚ) * err (S j)) ≠ 0)
    (hU : ∀ i ∈ I, |∑ j ∈ J, (c i j : ℚ) * err (S j)| ≤ U i) :
    (∏ p ∈ P, (p : ℚ) ^ s p) ≤ (∏ i ∈ I, U i ^ w i) * (D N : ℚ) ^ (∑ i ∈ I, w i) := by
  let R (i : ι) := range (w i)
  have hb := form_product (I.sigma R) J P S (fun a => c a.1) e
    (fun p => (B p).sigma R) hS hP
    (fun p hp => sigma_mono (hB p hp) (fun _ => Subset.rfl))
    (fun p hp a ha => hdiv p hp a.1 (mem_sigma.mp ha).1)
    (fun a ha => hne a.1 (mem_sigma.mp ha).1)
  rw [prod_sigma] at hb
  simp only [R, card_sigma, card_range, prod_const] at hb
  refine le_trans ?_ (le_trans hb ?_)
  · apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.one_lt.le
    exact pow_le_pow_right₀ hp1 (hs p hp)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply prod_le_prod (fun _ _ => by positivity)
    intro i hi
    exact pow_le_pow_left₀ (abs_nonneg _) (hU i hi) (w i)

/-- Enlarging a set can only increase the signed error. -/
theorem err_mono {A B : Finset ℕ} (h : B ⊆ A) : err B ≤ err A := by
  apply sub_le_sub_right
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem err_insert {A : Finset ℕ} (hn : n ∉ A) :
    err (insert n A) = 1 / (n : ℚ) + err A := by
  unfold err
  rw [sum_insert hn, add_sub_assoc]

/-- The greedy rule adds a denominator when the resulting sum stays
strictly below one. Its deficit after scanning through N is at most 1/N. -/
theorem greedy (hN : 0 < N) :
    ∃ A ⊆ Icc 1 N, err A < 0 ∧ -err A ≤ 1 / (N : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  clear hN
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp [err]⟩
  | succ k ih =>
    obtain ⟨A, hA, hneg, hgap⟩ := ih
    have hsub : A ⊆ Icc 1 k.succ.succ := by
      intro n hn
      have h := mem_Icc.mp (hA hn)
      exact mem_Icc.mpr ⟨h.1, Nat.le_succ_of_le h.2⟩
    have hnew : k.succ.succ ∉ A :=
      fun h => Nat.not_succ_le_self _ (mem_Icc.mp (hA h)).2
    by_cases h : 1 / (k.succ.succ : ℚ) + err A < 0
    · refine ⟨insert k.succ.succ A, insert_subset (mem_Icc.mpr ⟨by omega, le_rfl⟩) hsub, ?_⟩
      rw [err_insert hnew]
      refine ⟨h, ?_⟩
      rw [neg_add_rev, ← sub_eq_add_neg, sub_le_iff_le_add]
      apply hgap.trans
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (show k.succ.succ ≤ (1+1) * k.succ by omega)
    · exact ⟨A, hsub, hneg, neg_le_iff_add_nonneg.mpr (not_lt.mp h)⟩

/-- If an admissible nonzero error comes from a set containing an exact
representation, then the overshoot is at least 1/N. -/
theorem overshoot (hA : A ⊆ Icc 1 N) (hne : err A ≠ 0)
    {B : Finset ℕ} (hB : B ⊆ A) (hzero : err B = 0) : 1 / (N : ℚ) ≤ err A := by
  have hn : ¬ A ⊆ B := fun h => hne ((congrArg err (Subset.antisymm h hB)).trans hzero)
  obtain ⟨n, hmem, hnew⟩ := Finset.not_subset.mp hn
  have h := mem_Icc.mp (hA hmem)
  have hstep := err_mono (insert_subset hmem hB)
  rw [err_insert hnew, hzero, add_zero] at hstep
  exact le_trans (one_div_le_one_div_of_le (by exact_mod_cast h.1 : (0 : ℚ) < n)
    (by exact_mod_cast h.2)) hstep

/-- Equivalent attainable upper thresholds, hence identical minima, with
and without the prohibition on exact representations by subsets. -/
theorem threshold_iff (hN : 0 < N) (t : ℚ) :
    (∃ A ⊆ Icc 1 N, err A ≠ 0 ∧ |err A| ≤ t) ↔
    (∃ A ⊆ Icc 1 N, (∀ B ⊆ A, err B ≠ 0) ∧ |err A| ≤ t) := by
  constructor
  · rintro ⟨A, hA, hne, hgap⟩
    by_cases h : ∀ B ⊆ A, err B ≠ 0
    · exact ⟨A, hA, h, hgap⟩
    push Not at h
    obtain ⟨B, hB, hzero⟩ := h
    obtain ⟨C, hC, hneg, hsmall⟩ := greedy hN
    refine ⟨C, hC, fun F hF => ((err_mono hF).trans_lt hneg).ne, ?_⟩
    rw [abs_of_neg hneg]
    exact hsmall.trans ((overshoot hA hne hB hzero).trans ((le_abs_self _).trans hgap))
  · rintro ⟨A, hA, h, hgap⟩
    exact ⟨A, hA, h A Subset.rfl, hgap⟩

/-- Sawin's three factors, with the upper-half prime gain on the lower-bound
side. The product can run over any subset of the upper-half primes. -/
theorem three_factor {B : Finset ℕ} (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (ha : err A ≠ 0) (hb : err B ≠ 0) (hab : err A ≠ err B)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N ∧ N < 2*p) :
    (∏ p ∈ P, (p : ℚ)) ≤ (D N : ℚ)^3 * |err A * err B * (err A - err B)| := by
  let z := M N A * M N B * (M N A - M N B)
  have hz : (z : ℚ) = (D N : ℚ)^3 * (err A * err B * (err A - err B)) := by
    unfold z
    rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, ← clear_error hA, ← clear_error hB,
      ← sub_mul, mul_mul_mul_comm (err A) (D N : ℚ) (err B) (D N : ℚ),
      mul_mul_mul_comm (err A * err B), ← pow_two, ← pow_succ, mul_comm]
  have hne : z ≠ 0 := by
    have hd : (D N : ℚ) ≠ 0 := by exact_mod_cast D_ne N
    have h : (z : ℚ) ≠ 0 := by
      rw [hz]
      exact mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab))
    exact_mod_cast h
  have hprod : (∏ p ∈ P, p) ∣ z.natAbs := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq h
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr h)
    · intro p hp
      obtain ⟨hpp, hl, hu⟩ := hP p hp
      have hl' : p^1 ≤ N := by simpa only [pow_one] using hl
      have hu' : N < 2 * p^1 := by simpa only [pow_one] using hu
      apply Int.natCast_dvd.mp
      by_cases h1 : p^1 ∈ A
      · by_cases h2 : p^1 ∈ B
        · exact dvd_mul_of_dvd_right
            (binary_pair hA hB hpp Nat.one_pos hl' hu' (iff_of_true h1 h2)) _
        · exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right ((binary hB hpp Nat.one_pos hl' hu').mpr h2) _) _
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left ((binary hA hpp Nat.one_pos hl' hu').mpr h1) _) _
  calc
    _ ≤ (z.natAbs : ℚ) := by
      rw [← Nat.cast_prod (fun p => p)]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hprod)
    _ = |(z : ℚ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = _ := by
      rw [hz, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ (D N : ℚ)^3 by positivity)]

/-- Common upper bound version for two distinct signed nonzero errors. -/
theorem three_uniform {B : Finset ℕ} (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (ha : err A ≠ 0) (hb : err B ≠ 0) (hab : err A ≠ err B)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N ∧ N < 2*p)
    {H : ℚ} (h1 : |err A| ≤ H) (h2 : |err B| ≤ H) :
    (∏ p ∈ P, (p : ℚ)) ≤ (D N : ℚ)^3 * (2*H^3) := by
  refine (three_factor hA hB ha hb hab P hP).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 := (abs_nonneg _).trans h1
  rw [abs_mul, abs_mul]
  calc
    _ ≤ H * H * (H + H) := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) h0)
      ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _) (mul_nonneg h0 h0)
    _ = 2 * H^3 := by rw [← pow_two, ← two_mul, mul_left_comm, ← pow_succ]

end Gap311
