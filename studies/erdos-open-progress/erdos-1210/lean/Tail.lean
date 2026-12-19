import Prefix

/-!
# An upper bound on the increase of the prefix gap

Only distances that fail the strict roughness test enter the bound.
Each selected such distance is charged to a distinct prime. For the
part above the cutoff we pay the full weight of the corresponding band.
-/

namespace Erdos1210.Prefix
noncomputable section
open Finset
open scoped Classical

/-- Distances whose least prime factor is above the cutoff but at most the distance. -/
def band (n Y Z : ℕ) (z : ℕ → ℤ) : Finset ℕ :=
  (Ioc Y Z).filter (fun d =>
    n - d ≠ 1 ∧ z d < (n - d).minFac ∧ (n - d).minFac ≤ d)

lemma remainder_info {n Y Z d : ℕ} {S : Finset ℕ} (hs : Feasible n Z S)
    (hd : d ∈ remainder n Y S) :
    d ∈ S ∧ Y < d ∧ d ≤ Z ∧ n - d ≠ 1 ∧ (n - d).minFac.Prime ∧ (n - d).minFac ≤ d := by
  obtain ⟨hi, hy, hr⟩ := mem_filter.mp hd
  unfold Rough at hr
  push Not at hr
  obtain ⟨p, hp, hpd, hle⟩ := hr
  have hne : n - d ≠ 1 := by
    intro he
    rw [he] at hpd
    exact hp.ne_one (Nat.dvd_one.mp hpd)
  exact ⟨hi, hy, (mem_Icc.mp (hs.1 hi)).2, hne, Nat.minFac_prime hne,
    (Nat.minFac_le_of_dvd hp.two_le hpd).trans hle⟩

/-- Coprimality gives distinct least prime factors on the non-rough remainder. -/
lemma remainder_inj {n Y Z : ℕ} {S : Finset ℕ} (hs : Feasible n Z S) :
    Set.InjOn (fun d => (n - d).minFac) (remainder n Y S : Set ℕ) := by
  intro d hd e he heq
  obtain ⟨hi, -, -, -, hp, -⟩ := remainder_info hs (mem_coe.mp hd)
  have hj := (remainder_info hs (mem_coe.mp he)).1
  have hdvd : (n - d).minFac ∣ n - e := by
    dsimp at heq
    rw [heq]
    exact Nat.minFac_dvd _
  have hnc := Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨_, hp, Nat.minFac_dvd (n - d), hdvd⟩
  rcases lt_trichotomy d e with h | h | h
  · exact (hnc (hs.2 d hi e hj h)).elim
  · exact h
  · exact (hnc (hs.2 e hj d hi h).symm).elim

lemma remainder_charge {n Y Z : ℕ} {S T P : Finset ℕ} (hs : Feasible n Z S)
    (ht : T ⊆ remainder n Y S) (f : ℕ → ℚ) (hf : ∀ p, 0 ≤ f p)
    (h : ∀ d ∈ T, (n - d).minFac ∈ P ∧ (1 : ℚ) / d ≤ f (n - d).minFac) :
    weight T ≤ ∑ p ∈ P, f p := by
  have hinj : Set.InjOn (fun d => (n - d).minFac) (T : Set ℕ) :=
    (remainder_inj hs).mono (show (T : Set ℕ) ⊆ (remainder n Y S : Set ℕ) from ht)
  calc
    weight T ≤ ∑ d ∈ T, f (n - d).minFac := sum_le_sum fun d hd => (h d hd).2
    _ = ∑ p ∈ T.image (fun d => (n - d).minFac), f p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ P, f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
        exact (h d hd).1
      · exact fun p _ _ => hf p

/-- Two prime charges and the full band weight bound the increase of the gap.
The cutoff is an arbitrary integer function, with no monotonicity requirement. -/
theorem gap_tail_band {n Y Z : ℕ} (hy : Y ≤ Z) (_hz : Z < n)
    (z : ℕ → ℤ) (f : ℕ → ℚ) (hf : ∀ p, 0 ≤ f p)
    (hprice : ∀ d ∈ Ioc Y Z, ∀ p : ℕ, p.Prime → Y < p → (p : ℤ) ≤ z d →
      (1 : ℚ) / d ≤ f p) :
    gap n Z - gap n Y ≤ (Y.primesLE.card : ℚ) / Y +
      (∑ p ∈ Z.primesLE.filter (Y < ·), f p) + weight (band n Y Z z) := by
  obtain ⟨S, hs, he⟩ := exists_opt n Z
  let R := remainder n Y S
  let A := R.filter (fun d => (n - d).minFac ≤ Y)
  let D := R.filter (fun d => ¬(n - d).minFac ≤ Y)
  let T := D.filter (fun d => ((n - d).minFac : ℤ) ≤ z d)
  let B := D.filter (fun d => ¬((n - d).minFac : ℤ) ≤ z d)
  have hsplit : weight A + weight D = weight R :=
    sum_filter_add_sum_filter_not R (fun d => (n - d).minFac ≤ Y) _
  have hsplit' : weight T + weight B = weight D :=
    sum_filter_add_sum_filter_not D (fun d => ((n - d).minFac : ℤ) ≤ z d) _
  have ha : weight A ≤ (Y.primesLE.card : ℚ) / Y := by
    calc
      weight A ≤ ∑ _p ∈ Y.primesLE, (1 : ℚ) / Y := by
        apply remainder_charge hs (filter_subset _ _) (fun _ => (1 : ℚ) / Y)
          (fun _ => by positivity)
        intro d hd
        obtain ⟨hr, hpy⟩ := mem_filter.mp hd
        obtain ⟨-, hyd, -, -, hp, -⟩ := remainder_info hs hr
        have hpos := hp.pos.trans_le hpy
        refine ⟨Nat.mem_primesLE.mpr ⟨hpy, hp⟩, ?_⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hyd.le)
      _ = (Y.primesLE.card : ℚ) / Y := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have ht : weight T ≤ ∑ p ∈ Z.primesLE.filter (Y < ·), f p := by
    apply remainder_charge hs (show T ⊆ R from
      (filter_subset _ _).trans (filter_subset _ _)) f hf
    intro d hd
    obtain ⟨hd', hpz⟩ := mem_filter.mp hd
    obtain ⟨hr, hpy⟩ := mem_filter.mp hd'
    obtain ⟨-, hyd, hdz, -, hp, hpd⟩ := remainder_info hs hr
    have hyp := lt_of_not_ge hpy
    refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpd.trans hdz, hp⟩, hyp⟩, ?_⟩
    exact hprice d (mem_Ioc.mpr ⟨hyd, hdz⟩) _ hp hyp hpz
  have hb : weight B ≤ weight (band n Y Z z) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hd', hpz⟩ := mem_filter.mp hd
      obtain ⟨-, hyd, hdz, hne, -, hpd⟩ := remainder_info hs (mem_filter.mp hd').1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hyd, hdz⟩, hne, lt_of_not_ge hpz, hpd⟩
    · intro d _ _
      positivity
  apply (gap_tail hy hs he).trans
  change weight R ≤ _
  rw [← hsplit, ← hsplit', ← add_assoc]
  exact add_le_add (add_le_add ha ht) hb

end
end Erdos1210.Prefix

#print axioms Erdos1210.Prefix.gap_tail_band
