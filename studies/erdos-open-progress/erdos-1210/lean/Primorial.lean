import Erdos1210Partial

/-!
# Extra prime distances at multiples of a primorial

The strict self-rough condition permits equality without losing coprimality.
This yields arbitrarily large additive gains over the self-rough construction.
The gain here is measured against that construction, not the Erdős benchmark.
-/

namespace Erdos1210

open Finset

/-- The larger distance bounds every common prime divisor from below.
The difference of the distances is strictly smaller than this bound. -/
theorem weakRough_pairwise {n : ℕ} {A : Finset ℕ}
    (h : ∀ a ∈ A, a < n ∧ ∀ p, p.Prime → p ∣ a → n - a ≤ p) :
    (A : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb hab
  obtain ⟨ha', hqa⟩ := h a ha
  obtain ⟨hb', hqb⟩ := h b hb
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := Nat.le_of_dvd (show 0 < b - a by omega) (Nat.dvd_sub hpb hpa)
    have := hqa p hp hpa
    omega
  · have := Nat.le_of_dvd (show 0 < a - b by omega) (Nat.dvd_sub hpa hpb)
    have := hqb p hp hpb
    omega

/-- The explicit construction uses all prime distances through H. -/
def primorialSet (n H : ℕ) : Finset ℕ :=
  selfRough n ∪ H.primesLE.image (n - ·)

/-- At a prime distance through H, the least prime factor equals the distance. -/
lemma minFac_primorial_sub {n H p : ℕ} (hn : H < n) (hd : primorial H ∣ n)
    (hp : p ∈ H.primesLE) : (n - p).minFac = p := by
  obtain ⟨hph, hpr⟩ := Nat.mem_primesLE.mp hp
  have hpn := dvd_trans (hpr.dvd_primorial_iff.mpr hph) hd
  have hpa := Nat.dvd_sub hpn (dvd_refl p)
  have hne : n - p ≠ 1 := by
    intro he
    rw [he] at hpa
    exact hpr.ne_one (Nat.dvd_one.mp hpa)
  have hq := Nat.minFac_prime hne
  have hqh := (Nat.minFac_le_of_dvd hpr.two_le hpa).trans hph
  have hqn := dvd_trans (hq.dvd_primorial_iff.mpr hqh) hd
  have hqp := Nat.dvd_sub hqn (Nat.minFac_dvd (n - p))
  rw [Nat.sub_sub_self (by omega : p ≤ n)] at hqp
  exact (Nat.prime_dvd_prime_iff_eq hq hpr).mp hqp

/-- The exact additional weight is the entire harmonic prime sum through H. -/
theorem primorial_gain {n H : ℕ} (hn : H < n) (hd : primorial H ∣ n) :
    (∀ a ∈ primorialSet n H, 1 ≤ a ∧ a < n) ∧
    (primorialSet n H : Set ℕ).Pairwise Nat.Coprime ∧
    (∑ a ∈ primorialSet n H, (1 : ℚ) / ((n : ℚ) - a)) =
      (∑ a ∈ selfRough n, (1 : ℚ) / ((n : ℚ) - a)) +
      ∑ p ∈ H.primesLE, (1 : ℚ) / p := by
  refine ⟨?_, weakRough_pairwise (n := n) ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with hr | hi
    · exact selfRough_subset n a hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hph, hpr⟩ := Nat.mem_primesLE.mp hp
    have := hpr.pos
    omega
  · intro a ha
    rcases mem_union.mp ha with hr | hi
    · obtain ⟨hlt, hq⟩ := selfRough_prop hr
      exact ⟨hlt, fun q hq' hqa => (hq q hq' hqa).le⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hph, hpr⟩ := Nat.mem_primesLE.mp hp
    have := hpr.pos
    refine ⟨by omega, fun q hq hqa => ?_⟩
    have hle := Nat.minFac_le_of_dvd hq.two_le hqa
    rw [minFac_primorial_sub hn hd hp] at hle
    omega
  · have hdisj : Disjoint (selfRough n) (H.primesLE.image (n - ·)) := by
      apply disjoint_left.mpr
      intro a ha hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨hph, hpr⟩ := Nat.mem_primesLE.mp hp
      have hpn := dvd_trans (hpr.dvd_primorial_iff.mpr hph) hd
      have hlt := (selfRough_prop ha).2 p hpr (Nat.dvd_sub hpn (dvd_refl p))
      omega
    have hinj : Set.InjOn (n - ·) (H.primesLE : Set ℕ) := by
      intro p hp q hq he
      have hph := Nat.le_of_mem_primesLE hp
      have hqh := Nat.le_of_mem_primesLE hq
      dsimp at he
      omega
    rw [primorialSet, sum_union hdisj, sum_image hinj]
    congr 1
    apply sum_congr rfl
    intro p hp
    have hph := Nat.le_of_mem_primesLE hp
    rw [Nat.cast_sub (by omega : p ≤ n), sub_sub_cancel]

/-- The prime sum on the right of the gain formula is unbounded. -/
lemma unbounded_prime_sum (C : ℚ) :
    ∃ H : ℕ, C < ∑ p ∈ H.primesLE, (1 : ℚ) / p := by
  by_contra! hc
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := C) ?_ ?_
  · intro n
    exact Set.indicator_nonneg (fun p _ => by positivity) n
  · intro k
    have hle : (∑ p ∈ (k - 1).primesLE, (1 : ℝ) / p) ≤ (C : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hc (k - 1))
    rw [← Nat.primesBelow_eq_primesLE_sub_one, Nat.primesBelow_eq_filter_range,
      Finset.sum_filter] at hle
    simpa [Set.indicator_apply] using hle

/-- No uniform constant can bound the optimum by the strict self-rough sum plus
that constant, even after excluding any fixed initial segment. -/
theorem unbounded_selfRough_gain (C : ℚ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) ∧ (A : Set ℕ).Pairwise Nat.Coprime ∧
      (∑ a ∈ selfRough n, (1 : ℚ) / ((n : ℚ) - a)) + C <
      ∑ a ∈ A, (1 : ℚ) / ((n : ℚ) - a) := by
  obtain ⟨H, hH⟩ := unbounded_prime_sum C
  let n := primorial H * (N + H + 1)
  have hle : N + H + 1 ≤ n := Nat.le_mul_of_pos_left _ (primorial_pos H)
  obtain ⟨hs, hc, he⟩ := primorial_gain (by omega : H < n) (dvd_mul_right _ _)
  refine ⟨n, by omega, primorialSet n H, hs, hc, ?_⟩
  rw [he]
  exact add_lt_add_right hH _

end Erdos1210

#print axioms Erdos1210.weakRough_pairwise
#print axioms Erdos1210.primorial_gain
#print axioms Erdos1210.unbounded_selfRough_gain
