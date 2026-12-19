import Mathlib

/-!
# Erdős Problem 461: elementary structural lemmas

The definitions follow `FormalConjectures/ErdosProblems/461.lean` in
google-deepmind/formal-conjectures, with the strict convention `p < t`.
-/

namespace Erdos461

/-- `s_t(n)`: product of the primes `p < t` dividing `n`, with multiplicity. -/
def smoothComponent (t n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (· < t)).prod

/-- `f(n,t)`: number of distinct values of `s_t(m)` for `m ∈ [n+1, n+t]`. -/
def f (n t : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + t)).image (smoothComponent t)).card

/-- The complementary (`t`-rough) part. -/
def roughComponent (t n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => ¬ p < t)).prod

theorem smooth_mul_rough (t n : ℕ) (hn : n ≠ 0) :
    smoothComponent t n * roughComponent t n = n := by
  unfold smoothComponent roughComponent
  rw [← List.prod_append]
  have h := (List.filter_append_perm (fun p => decide (p < t)) n.primeFactorsList).prod_eq
  simp only [decide_not] at h ⊢
  rw [h, Nat.prod_primeFactorsList hn]

/-- Every prime divisor of the rough part is `≥ t`. -/
theorem rough_prime_ge {t n p : ℕ} (hp : p.Prime) (hd : p ∣ roughComponent t n) : t ≤ p := by
  unfold roughComponent at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).1 hd
  rw [List.mem_filter] at hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hq.1
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
  subst this
  simpa using hq.2

/-- For `t ≥ 3` the rough part is odd. -/
theorem rough_odd {t n : ℕ} (ht : 3 ≤ t) : ¬ 2 ∣ roughComponent t n := by
  intro h
  have := rough_prime_ge Nat.prime_two h
  omega

/-- **Fibre spacing lemma.** If `t ≥ 3`, `0 < a < b` and `s_t(a) = s_t(b)`, then
`2 * s_t(a) ≤ b - a`. -/
theorem fibre_spacing {t a b : ℕ} (ht : 3 ≤ t) (ha : 0 < a) (hab : a < b)
    (hs : smoothComponent t a = smoothComponent t b) :
    2 * smoothComponent t a ≤ b - a := by
  have hA := smooth_mul_rough t a (by omega)
  have hB := smooth_mul_rough t b (by omega)
  rw [← hs] at hB
  have hoa : ¬ 2 ∣ roughComponent t a := rough_odd ht
  have hob : ¬ 2 ∣ roughComponent t b := rough_odd ht
  generalize smoothComponent t a = s at hA hB ⊢
  generalize roughComponent t a = ra at hA hoa
  generalize roughComponent t b = rb at hB hob
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, zero_mul] at hA; omega
    · exact h
  have hlt : ra < rb := by
    by_contra hc
    have : s * rb ≤ s * ra := Nat.mul_le_mul_left s (by omega)
    omega
  have h2 : ra + 2 ≤ rb := by omega
  have : s * (ra + 2) ≤ s * rb := Nat.mul_le_mul_left s h2
  rw [mul_add] at this
  omega

/-- Large labels are singletons: inside one window `[n+1, n+t]` with `t ≥ 3`, two distinct
integers never share a value `s_t(m)` with `2 * s_t(m) ≥ t`. -/
theorem large_label_unique {n t a b : ℕ} (ht : 3 ≤ t)
    (ha : a ∈ Finset.Icc (n + 1) (n + t)) (hb : b ∈ Finset.Icc (n + 1) (n + t))
    (hs : smoothComponent t a = smoothComponent t b) (hbig : t ≤ 2 * smoothComponent t a) :
    a = b := by
  rw [Finset.mem_Icc] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · have := fibre_spacing ht (by omega) h hs
    omega
  · exact h
  · have := fibre_spacing ht (by omega) h hs.symm
    rw [← hs] at this
    omega

/-- Trivial lower bound `f(n,t) ≥ 1` for `t ≥ 1` (sanity check of the definitions). -/
theorem f_pos {n t : ℕ} (ht : 1 ≤ t) : 1 ≤ f n t := by
  unfold f
  apply Finset.card_pos.mpr
  refine ⟨smoothComponent t (n + 1), Finset.mem_image.mpr ⟨n + 1, ?_, rfl⟩⟩
  rw [Finset.mem_Icc]; omega

#print axioms smooth_mul_rough
#print axioms rough_prime_ge
#print axioms rough_odd
#print axioms fibre_spacing
#print axioms large_label_unique
#print axioms f_pos

end Erdos461
