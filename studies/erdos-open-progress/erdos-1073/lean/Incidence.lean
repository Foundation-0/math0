import Erdos1073Partial
import Mathlib.Algebra.Order.Chebyshev
open Nat Finset
namespace Incidence

/-- A prime shared by two factorials divides the intervening product minus one. -/
theorem gap_dvd {n m q : ℕ} (hnm : n < m) (hn : q ∣ n ! + 1) (hm : q ∣ m ! + 1) :
    q ∣ (n + 1).ascFactorial (m - n) - 1 := by
  have h := dvd_mul_of_dvd_left hn ((n + 1).ascFactorial (m - n))
  rw [add_mul, one_mul, factorial_mul_ascFactorial, Nat.add_sub_cancel' hnm.le] at h
  have h' := Nat.dvd_sub h hm
  rw [Nat.add_sub_add_left] at h'
  exact h'

/-- In the block [Q,2Q), two sets of hits at n < m share at most twice their gap. -/
theorem common_bound {n m P Q : ℕ} (hQ : 2 ≤ Q) (hPQ : P ≤ Q)
    (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ 2 * P)
    (s : Finset ℕ) (hs : ∀ q ∈ s, Q ≤ q ∧ q.Prime ∧ q ∣ n ! + 1 ∧ q ∣ m ! + 1) :
    #s ≤ 2 * (m - n) := by
  let d := (n+1).ascFactorial (m - n)
  have hd : 1 < d := by
    exact lt_of_lt_of_le (one_lt_pow₀ (by omega : 1 < n + 1) (by omega : m - n ≠ 0))
      (pow_succ_le_ascFactorial _ _)
  have hp : ∏ q ∈ s, q ∣ d - 1 := by
    refine Finset.prod_primes_dvd _ (fun q h => (hs q h).2.1.prime) ?_
    exact fun q h => gap_dvd hnm (hs q h).2.2.1 (hs q h).2.2.2
  have hpow : Q ^ #s ≤ Q ^ (2 * (m - n)) := by
    calc
      _ = ∏ _q ∈ s, Q := by simp
      _ ≤ ∏ q ∈ s, q := by
        exact Finset.prod_le_prod' (fun q h => (hs q h).1)
      _ ≤ d - 1 := Nat.le_of_dvd (by omega) hp
      _ ≤ d := Nat.sub_le _ _
      _ ≤ (n + (m-n)) ^ (m-n) := ascFactorial_le_pow_add _ _
      _ ≤ _ := by
        rw [pow_mul]
        apply Nat.pow_le_pow_left
        nlinarith [Nat.add_sub_cancel' hnm.le]
  exact (pow_le_pow_iff_right₀ hQ).mp hpow


theorem sum_indicator {A B : Finset ℕ} (h : A ⊆ B) :
    (∑ q ∈ B, if q ∈ A then 1 else 0) = #A := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext q
  simp only [mem_filter]
  exact and_iff_right_of_imp fun hq => h hq

/-- Cauchy–Schwarz written in terms of intersections of the selected rows. -/
theorem incidence_cauchy {T : ℕ} (I B : Finset ℕ) (f : ℕ → Finset ℕ)
    (hf : ∀ n ∈ I, f n ⊆ B) (ht : ∀ n ∈ I, #(f n) = T) :
    (#I * T)^2 ≤ #B * ∑ n ∈ I, ∑ m ∈ I, #(f n ∩ f m) := by
  let a := fun n q => if q ∈ f n then (1:ℕ) else 0
  let c := fun q => ∑ n ∈ I, a n q
  have htotal : ∑ q ∈ B, c q = #I * T := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ _n ∈ I, T := by
        exact sum_congr rfl fun n hn => (sum_indicator (hf n hn)).trans (ht n hn)
      _ = _ := by simp
  have hpair : ∀ n ∈ I, ∀ m, ∑ q ∈ B, a n q * a m q = #(f n ∩ f m) := by
    intro n hn m
    rw [← sum_indicator (show f n ∩ f m ⊆ B from (inter_subset_left.trans (hf n hn)))]
    apply sum_congr rfl
    intro q _
    by_cases h : q ∈ f n <;> simp [a,h]
  have hsquares : ∑ q ∈ B, c q ^ 2 = ∑ n ∈ I, ∑ m ∈ I, #(f n ∩ f m) := by
    unfold c
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    exact sum_congr rfl (fun m _ => hpair n hn m)
  have h := sq_sum_le_card_mul_sum_sq (s := B) (f := c)
  rwa [Nat.cast_id, htotal, hsquares] at h

def hits (Q n : ℕ) := (Ico Q (2*Q)).filter fun q => q.Prime ∧ q ∣ n ! + 1

@[simp] theorem mem_hits {Q n q : ℕ} :
    q ∈ hits Q n ↔ (Q ≤ q ∧ q < 2*Q) ∧ q.Prime ∧ q ∣ n ! + 1 := by simp [hits]


/-- In any interval of length at most T²/(16Q), the number of indices n
with at least T distinct hits in [Q,2Q) satisfies 7 · #I · T ≤ 8Q. -/
theorem local_count {P Q T : ℕ} (hQ : 2 ≤ Q) (hPQ : P ≤ Q)
    (I : Finset ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ 2*P)
    (hspan : ∀ n ∈ I, ∀ m ∈ I, 16 * Q * (m - n) ≤ T^2)
    (hlarge : ∀ n ∈ I, T ≤ #(hits Q n)) :
    7 * (#I * T) ≤ 8 * Q := by
  have hex : ∀ n ∈ I, ∃ s ⊆ hits Q n, #s = T :=
    fun n hn => exists_subset_card_eq (hlarge n hn)
  choose! f hf ht using hex
  have hb : ∀ n ∈ I, f n ⊆ Ico Q (2*Q) :=
    fun n hn q hq => mem_Ico.mpr (mem_hits.mp (hf n hn hq)).1
  have hc := incidence_cauchy I _ f hb ht
  rw [Nat.card_Ico, show 2 * Q - Q = Q by omega] at hc
  have hoff : ∀ n ∈ I, ∀ m ∈ I, n < m → 8 * Q * #(f n ∩ f m) ≤ T^2 := by
    intro n hn m hm hnm
    have hcommon : #(f n ∩ f m) ≤ 2 * (m - n) := by
      refine common_bound hQ hPQ (hI n hn).1 hnm (hI m hm).2 _ ?_
      intro q hq
      obtain ⟨h1,h2⟩ := mem_inter.mp hq
      have hp := mem_hits.mp (hf n hn h1)
      exact ⟨hp.1.1, hp.2.1, hp.2.2, (mem_hits.mp (hf m hm h2)).2.2⟩
    calc
      _ ≤ 8 * Q * (2 * (m - n)) := Nat.mul_le_mul_left _ hcommon
      _ = 16 * Q * (m - n) := by ring
      _ ≤ _ := hspan n hn m hm
  have hbound : ∀ n ∈ I, ∀ m ∈ I,
      8 * Q * #(f n ∩ f m) ≤ T^2 + (if n = m then 8 * Q * T else 0) := by
    intro n hn m hm
    rcases lt_trichotomy n m with h|h|h
    · exact (hoff n hn m hm h).trans (Nat.le_add_right _ _)
    · subst m
      simp [ht n hn]
    · rw [inter_comm]
      exact (hoff m hm n hn h).trans (Nat.le_add_right _ _)
  have hsq : 8 * (#I * T)^2 ≤ (#I * T)^2 + 8 * Q * (#I * T) := by
    calc
      _ ≤ 8 * (Q * ∑ n ∈ I, ∑ m ∈ I, #(f n ∩ f m)) := Nat.mul_le_mul_left _ hc
      _ = ∑ n ∈ I, ∑ m ∈ I, 8 * Q * #(f n ∩ f m) := by
        rw [← mul_assoc]
        simp_rw [mul_sum]
      _ ≤ ∑ n ∈ I, ∑ m ∈ I, (T^2 + if n = m then 8 * Q * T else 0) := by
        exact sum_le_sum fun n hn => sum_le_sum (hbound n hn)
      _ = ∑ _n ∈ I, (#I * T^2 + 8 * Q * T) := by
        refine sum_congr rfl fun n hn => ?_
        simp [sum_add_distrib, hn]
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  by_cases hz : #I * T = 0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  calc
    _ = 7 * (#I * T)^2 := by ring
    _ ≤ 8 * Q * (#I * T) := by omega
    _ = _ := mul_comm _ _

theorem hits_le {n : ℕ} (hn : 1 ≤ n) (Q : ℕ) : #(hits Q n) ≤ n := by
  have hd : ∏ q ∈ hits Q n, q ∣ n ! + 1 :=
    Finset.prod_primes_dvd _ (fun _ h => (mem_hits.mp h).2.1.prime)
      (fun _ h => (mem_hits.mp h).2.2)
  have hp : (n+1)^#(hits Q n) ≤ (n+1)^n := by
    calc
      _ = ∏ _q ∈ hits Q n, (n+1) := by simp
      _ ≤ ∏ q ∈ hits Q n, q := by
        apply Finset.prod_le_prod'
        intro q hq
        have h := mem_hits.mp hq
        exact Erdos1073Partial.lt_of_prime_dvd h.2.1 dvd_rfl h.2.2
      _ ≤ n ! + 1 := Nat.le_of_dvd (by omega) hd
      _ ≤ _ := Nat.succ_le_of_lt ((factorial_le_pow n).trans_lt
        (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)))
  exact (pow_le_pow_iff_right₀ (by omega : 1 < n + 1)).mp hp

theorem heavy_count {P Q T : ℕ} (hQ : 2 ≤ Q) (hPQ : P ≤ Q) (hT : 1 ≤ T)
    (I : Finset ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ 2*P)
    (hlarge : ∀ n ∈ I, T ≤ #(hits Q n)) :
    #I * T^3 ≤ 42 * P * Q^2 := by
  rcases I.eq_empty_or_nonempty with h|⟨n,hn⟩
  · simp [h]
  have hTP := (hlarge n hn).trans ((hits_le (hI n hn).1 Q).trans (hI n hn).2)
  let j := fun n => 16 * Q * n / T^2
  let B := range (32 * Q * P / T^2 + 1)
  have hm : ∀ n ∈ I, j n ∈ B := by
    intro i hi
    unfold B j
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right
      ((Nat.mul_le_mul_left (16*Q) (hI i hi).2).trans_eq (by ring)))
  have h1 : 7 * (#I * T) ≤ #B * (8 * Q) := by
    rw [← smul_eq_mul (#B) (8*Q), ← sum_const, card_eq_sum_card_fiberwise (f := j)
      (s := I) (t := B) (fun i hi => hm i hi), sum_mul, mul_sum]
    refine sum_le_sum fun b _ => local_count hQ hPQ _ ?_ ?_ ?_
    · exact fun i hi => hI i (mem_filter.mp hi).1
    · intro i hi k hk
      have hij := (mem_filter.mp hi).2
      have hkj := (mem_filter.mp hk).2
      unfold j at hij hkj
      have hi' := Nat.div_mul_le_self (16*Q*i) (T^2)
      rw [hij] at hi'
      have hk' := Nat.mod_add_div (16*Q*k) (T^2)
      rw [hkj, mul_comm (T^2) b] at hk'
      have hlt := Nat.mod_lt (16*Q*k) (by positivity : 0 < T^2)
      rw [Nat.mul_sub]
      omega
    · exact fun i hi => hlarge i (mem_filter.mp hi).1
  have hb : #B * T^2 ≤ 36 * Q * P := by
    unfold B
    rw [card_range, add_mul, one_mul]
    have h := Nat.div_mul_le_self (32*Q*P) (T^2)
    have h' := Nat.pow_le_pow_left hTP 2
    nlinarith
  have h3 : 7 * (#I * T^3) ≤ 288 * P * Q^2 := by
    calc
      _ = 7 * (#I * T) * T^2 := by ring
      _ ≤ #B * (8*Q) * T^2 := Nat.mul_le_mul_right _ h1
      _ = #B * T^2 * (8*Q) := by ring
      _ ≤ 36 * Q * P * (8*Q) := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
  nlinarith


/-- The third moment estimate in section 3 of methods/upper.md, with an explicit constant. -/
theorem cubic {P Q : ℕ} (hQ : 2 ≤ Q) (hPQ : P ≤ Q) :
    ∑ n ∈ Icc 1 (2*P), #(hits Q n)^3 ≤ (Nat.log 2 (2*P) + 1) * (336*P*Q^2) := by
  let I := (Icc 1 (2*P)).filter (fun n => #(hits Q n) ≠ 0)
  let j := fun n => Nat.log 2 #(hits Q n)
  let B := range (Nat.log 2 (2*P) + 1)
  have hi : ∀ n ∈ I, 1 ≤ n ∧ n ≤ 2*P := fun n hn => mem_Icc.mp (mem_filter.mp hn).1
  have hm : ∀ n ∈ I, j n ∈ B := by
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.log_mono_right ((hits_le (hi n hn).1 Q).trans (hi n hn).2))
  calc
    _ = ∑ n ∈ I, #(hits Q n)^3 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hn'
      have hzero : #(hits Q n) = 0 := by
        by_contra he
        exact hn' (mem_filter.mpr ⟨hn,he⟩)
      simp [hzero]
    _ = ∑ b ∈ B, ∑ n ∈ I with j n = b, #(hits Q n)^3 :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _b ∈ B, 336*P*Q^2 := by
      refine sum_le_sum fun b _ => ?_
      let J := I.filter fun n => j n = b
      have hl : ∀ n ∈ J, 2^b ≤ #(hits Q n) := by
        intro n hn
        obtain ⟨hnI,hb⟩ := mem_filter.mp hn
        rw [← hb]
        exact Nat.pow_log_le_self _ (mem_filter.mp hnI).2
      have hu : ∀ n ∈ J, #(hits Q n) ≤ 2^b * 2 := by
        intro n hn
        rw [← (mem_filter.mp hn).2, ← pow_succ]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      have hh := heavy_count hQ hPQ (by positivity : 0 < 2^b) J
        (fun n hn => hi n (mem_filter.mp hn).1) hl
      calc
        _ ≤ ∑ _n ∈ J, (2^b*2)^3 := sum_le_sum fun n hn => Nat.pow_le_pow_left (hu n hn) _
        _ = #J * (2^b)^3 * 8 := by rw [sum_const,smul_eq_mul]; ring
        _ ≤ 42 * P * Q^2 * 8 := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]

private theorem two_part (s : Finset ℕ) (a b : ℕ → ℕ) :
    (∑ i ∈ s, a i ^ 2 * b i)^3 ≤ (∑ i ∈ s, a i ^ 3)^2 * (∑ i ∈ s, b i ^ 3) := by
  let X := ∑ i ∈ s, a i ^ 2 * b i
  let Y := ∑ i ∈ s, b i ^ 2 * a i
  let A := ∑ i ∈ s, a i ^ 3
  let B := ∑ i ∈ s, b i ^ 3
  have hx : X^2 ≤ A * Y := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i _
    exact le_of_eq (by ring)
  have hy : Y^2 ≤ B * X := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i _
    exact le_of_eq (by ring)
  change X^3 ≤ A^2 * B
  by_cases hX : X = 0
  · simp [hX]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hX)
  calc
    _ = (X^2)^2 := by ring
    _ ≤ (A*Y)^2 := Nat.pow_le_pow_left hx _
    _ = A^2 * Y^2 := mul_pow _ _ _
    _ ≤ A^2 * (B*X) := Nat.mul_le_mul_left _ hy
    _ = _ := by ring

theorem holder_three (s : Finset ℕ) (a b c : ℕ → ℕ) :
    (∑ i ∈ s, a i * b i * c i)^3 ≤
      (∑ i ∈ s, a i ^ 3) * (∑ i ∈ s, b i ^ 3) * (∑ i ∈ s, c i ^ 3) := by
  have hx : (∑ i ∈ s, a i * b i * c i)^2 ≤
      (∑ i ∈ s, a i ^ 2 * b i) * (∑ i ∈ s, c i ^ 2 * b i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i _
    exact le_of_eq (by ring)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul, show 3*2 = 2*3 by decide, pow_mul]
  refine (Nat.pow_le_pow_left hx 3).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul (two_part s a b) (two_part s c b)).trans_eq (by ring)

/-- Ordered triples from three prime blocks with a common factorial index. -/
theorem triples {P Q R : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    (∑ n ∈ Icc 1 (2*P), #(hits P n) * #(hits Q n) * #(hits R n))^3 ≤
      (336 * (Nat.log 2 (2*P) + 1) * P)^3 * (P*Q*R)^2 := by
  refine (holder_three _ (fun i => #(hits P i)) (fun i => #(hits Q i))
    (fun i => #(hits R i))).trans ?_
  have hPR := hPQ.trans hQR
  exact (Nat.mul_le_mul (Nat.mul_le_mul (cubic hP le_rfl)
    (cubic (hP.trans hPQ) hPQ)) (cubic (hP.trans hPR) hPR)).trans_eq (by ring)

#print axioms gap_dvd
#print axioms common_bound
#print axioms incidence_cauchy
#print axioms local_count
#print axioms heavy_count
#print axioms cubic
#print axioms triples
end Incidence
