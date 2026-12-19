import Prefix
import Primorial

/-!
# Sharp maximum of the gap at a fixed prefix length

If a selected distance d is outside the strict reference set, a prime
p ≤ d divides n−d. Then d ≥ p + (n mod p), and p can be used at most once.
Equality with the full prime sum forces n to be a multiple of the primorial.
-/

namespace Erdos1210.Prefix
noncomputable section
open Finset
open scoped Classical

def cost (n p : ℕ) : ℚ := 1 / ((p + n % p : ℕ) : ℚ)

lemma residue_cost {n d p : ℕ} (hd : d ≤ n) (hp : p.Prime)
    (hpd : p ∣ n - d) (hpe : p ≤ d) : (1 : ℚ) / d ≤ cost n p := by
  have hmod : d % p = n % p := (Nat.modEq_iff_dvd' hd).mpr hpd
  have hstep : d % p ≤ d - p := by
    rw [Nat.mod_eq_sub_mod hpe]
    exact Nat.mod_le _ _
  have hpos := hp.pos
  exact one_div_le_one_div_of_le (by positivity)
    (Nat.cast_le.mpr (by omega : p + n % p ≤ d))

/-- Each prime accounts for at most one selected non-rough distance. -/
lemma charge_nonrough {n Y : ℕ} {S : Finset ℕ} (hn : Y < n) (hs : Feasible n Y S) :
    weight (S \ reference n Y) ≤ ∑ p ∈ Y.primesLE, cost n p := by
  let T := S \ reference n Y
  have hall : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ p ∣ n - d ∧ p ≤ d := by
    intro d hd
    obtain ⟨hi, hr⟩ := mem_sdiff.mp hd
    have hbad : ¬ Rough n d :=
      fun h => hr (mem_reference.mpr ⟨mem_Icc.mp (hs.1 hi), h⟩)
    unfold Rough at hbad
    push Not at hbad
    exact hbad
  choose! f hf using hall
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro d hd e he hfe
    have hd' := (mem_sdiff.mp hd).1
    have he' := (mem_sdiff.mp he).1
    have hp := (hf d hd).1
    have hpd := (hf d hd).2.1
    have hpe : f d ∣ n - e := hfe.symm ▸ (hf e he).2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨f d, hp, hpd, hpe⟩) (hs.2 d hd' e he' h)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨f d, hp, hpe, hpd⟩) (hs.2 e he' d hd' h)
  have him : T.image f ⊆ Y.primesLE := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    have hdy := (mem_Icc.mp (hs.1 (mem_sdiff.mp hd).1)).2
    exact Nat.mem_primesLE.mpr ⟨(hf d hd).2.2.trans hdy, (hf d hd).1⟩
  calc weight T ≤ ∑ d ∈ T, cost n (f d) := by
        apply sum_le_sum
        intro d hd
        have hdy := (mem_Icc.mp (hs.1 (mem_sdiff.mp hd).1)).2
        exact residue_cost (hdy.trans hn.le) (hf d hd).1 (hf d hd).2.1 (hf d hd).2.2
    _ = ∑ p ∈ T.image f, cost n p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ Y.primesLE, cost n p :=
      sum_le_sum_of_subset_of_nonneg him (by intros; unfold cost; positivity)

theorem gap_residue_bound {n Y : ℕ} (hn : Y < n) :
    gap n Y ≤ ∑ p ∈ Y.primesLE, cost n p := by
  obtain ⟨S, hs, he⟩ := exists_opt n Y
  have hle : weight S ≤ weight ((S \ reference n Y) ∪ reference n Y) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      by_cases h : d ∈ reference n Y
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hd, h⟩)
    · intros
      positivity
  rw [gap, he]
  linarith [weight_union_le (S \ reference n Y) (reference n Y), charge_nonrough hn hs]

lemma cost_le (n : ℕ) {p : ℕ} (hp : p.Prime) : cost n p ≤ (1 : ℚ) / p := by
  have := hp.pos
  exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem gap_le_prime_sum {n Y : ℕ} (hn : Y < n) : gap n Y ≤ weight Y.primesLE :=
  (gap_residue_bound hn).trans (sum_le_sum fun _ hp => cost_le n (Nat.prime_of_mem_primesLE hp))

lemma primorial_lower {n Y : ℕ} (hn : Y < n) (hd : primorial Y ∣ n) :
    weight Y.primesLE ≤ gap n Y := by
  have hsub : Y.primesLE ∪ reference n Y ⊆ Icc 1 Y := by
    intro d h
    rcases mem_union.mp h with hp | hr
    · obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hpr.pos, hle⟩
    exact mem_Icc.mpr (mem_reference.mp hr).1
  have hf : Feasible n Y (Y.primesLE ∪ reference n Y) := by
    refine ⟨hsub, ?_⟩
    intro d hd' e he hde
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hlt := common_prime_lt (mem_Icc.mp (hsub hd')).1 hde
      ((mem_Icc.mp (hsub he)).2.trans_lt hn) hpd hpe
    rcases mem_union.mp he with he' | he'
    · have hle := Nat.minFac_le_of_dvd hp.two_le hpe
      rw [minFac_primorial_sub hn hd he'] at hle
      exact hlt.not_ge hle
    exact ((mem_reference.mp he').2 p hp hpe).not_ge hlt.le
  have hdisj : Disjoint Y.primesLE (reference n Y) := by
    apply disjoint_left.mpr
    intro p hp hr
    obtain ⟨hpy, hpr⟩ := Nat.mem_primesLE.mp hp
    have hpn := dvd_trans (hpr.dvd_primorial_iff.mpr hpy) hd
    exact (lt_irrefl p) ((mem_reference.mp hr).2 p hpr (Nat.dvd_sub hpn (dvd_refl p)))
  have he : weight (Y.primesLE ∪ reference n Y) =
      weight Y.primesLE + weight (reference n Y) := sum_union hdisj
  rw [gap, le_sub_iff_add_le, ← he]
  exact le_opt hf

/-- Among all n > Y the largest gap occurs exactly in residue 0 modulo the primorial. -/
theorem gap_eq_prime_sum_iff {n Y : ℕ} (hn : Y < n) :
    gap n Y = weight Y.primesLE ↔ primorial Y ∣ n := by
  refine ⟨fun he => ?_, fun hd => (gap_le_prime_sum hn).antisymm (primorial_lower hn hd)⟩
  have hcost : ∀ p ∈ Y.primesLE, cost n p ≤ (1 : ℚ) / p :=
    fun _ hp => cost_le n (Nat.prime_of_mem_primesLE hp)
  have hsum : (∑ p ∈ Y.primesLE, cost n p) = ∑ p ∈ Y.primesLE, (1 : ℚ) / p :=
    (sum_le_sum hcost).antisymm (he.ge.trans (gap_residue_bound hn))
  rw [primorial_eq_prod_primesLE]
  refine prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).prime) ?_
  intro p hp
  have hsame := (sum_eq_sum_iff_of_le hcost).mp hsum p hp
  have hpos := (Nat.prime_of_mem_primesLE hp).pos
  by_contra hbad
  have hne : n % p ≠ 0 := fun h => hbad (Nat.dvd_of_mod_eq_zero h)
  have hlt : cost n p < (1 : ℚ) / p :=
    one_div_lt_one_div_of_lt (by positivity) (Nat.cast_lt.mpr (by omega : p < p + n % p))
  exact hlt.ne hsame

end
end Erdos1210.Prefix

#print axioms Erdos1210.Prefix.gap_residue_bound
#print axioms Erdos1210.Prefix.gap_le_prime_sum
#print axioms Erdos1210.Prefix.gap_eq_prime_sum_iff
