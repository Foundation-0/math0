import Erdos1210Partial

/-!
# The excess over the strict self-rough sum on an initial segment of distances

All distances lie in the inclusive interval [1,Y] where Y < n.
The optimum and reference sum are rational and periodic in n.
-/

namespace Erdos1210.Prefix
noncomputable section
open Finset
open scoped Classical

def Feasible (n Y : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 Y ∧ ∀ d ∈ S, ∀ e ∈ S, d < e → Nat.Coprime (n - d) (n - e)

def family (n Y : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 Y).powerset.filter (Feasible n Y)

lemma mem_family {n Y : ℕ} {S : Finset ℕ} :
    S ∈ family n Y ↔ Feasible n Y S := by
  rw [family, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

lemma family_nonempty (n Y : ℕ) : (family n Y).Nonempty :=
  ⟨∅, mem_family.mpr ⟨empty_subset _, by simp⟩⟩

def weight (S : Finset ℕ) : ℚ := ∑ d ∈ S, (1 : ℚ) / d

def opt (n Y : ℕ) : ℚ := (family n Y).sup' (family_nonempty n Y) weight

lemma exists_opt (n Y : ℕ) : ∃ S, Feasible n Y S ∧ opt n Y = weight S := by
  obtain ⟨S, hs, he⟩ := exists_mem_eq_sup' (family_nonempty n Y) weight
  exact ⟨S, mem_family.mp hs, he⟩

lemma le_opt {n Y : ℕ} {S : Finset ℕ} (h : Feasible n Y S) :
    weight S ≤ opt n Y := le_sup' weight (mem_family.mpr h)

def Rough (n d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n - d → d < p

def reference (n Y : ℕ) := (Icc 1 Y).filter (Rough n)

def gap (n Y : ℕ) : ℚ := opt n Y - weight (reference n Y)

lemma mem_reference {n Y d : ℕ} :
    d ∈ reference n Y ↔ (1 ≤ d ∧ d ≤ Y) ∧ Rough n d := by
  rw [reference, mem_filter, mem_Icc]

lemma common_prime_lt {n d e p : ℕ} (hd : 1 ≤ d) (hde : d < e) (he : e < n)
    (hpd : p ∣ n - d) (hpe : p ∣ n - e) : p < e := by
  have h := Nat.le_of_dvd (show 0 < n - d - (n - e) by omega) (Nat.dvd_sub hpd hpe)
  omega

lemma transfer_dvd {n m Y d p : ℕ} (hn : Y < n) (hmod : n ≡ m [MOD primorial Y])
    (hd : d ≤ Y) (hp : p.Prime) (hpy : p ≤ Y) (hpd : p ∣ n - d) : p ∣ m - d :=
  ((Nat.modEq_iff_dvd' (by omega : d ≤ n)).mpr hpd |>.trans
    (hmod.of_dvd (hp.dvd_primorial_iff.mpr hpy))).dvd'

lemma transfer_feasible {n m Y : ℕ} {S : Finset ℕ}
    (hm : Y < m) (hmod : n ≡ m [MOD primorial Y])
    (h : Feasible n Y S) : Feasible m Y S := by
  refine ⟨h.1, ?_⟩
  intro d hd e he hde
  obtain ⟨hd1, hdy⟩ := mem_Icc.mp (h.1 hd)
  obtain ⟨-, hey⟩ := mem_Icc.mp (h.1 he)
  apply Nat.coprime_of_dvd
  intro p hp hpd hpe
  have hpy := (common_prime_lt hd1 hde (hey.trans_lt hm) hpd hpe).le.trans hey
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp,
    transfer_dvd hm hmod.symm hdy hp hpy hpd,
    transfer_dvd hm hmod.symm hey hp hpy hpe⟩) (h.2 d hd e he hde)

lemma transfer_reference {n m Y : ℕ} (hm : Y < m) (hmod : n ≡ m [MOD primorial Y]) :
    reference n Y ⊆ reference m Y := by
  intro d hd
  obtain ⟨hr, hs⟩ := mem_reference.mp hd
  refine mem_reference.mpr ⟨hr, ?_⟩
  intro p hp hpd
  by_contra! hle
  exact (hs p hp (transfer_dvd hm hmod.symm hr.2 hp (hle.trans hr.2) hpd)).not_ge hle

/-- Exact periodicity of the gap throughout its domain. -/
theorem gap_periodic {n m Y : ℕ} (hn : Y < n) (hm : Y < m)
    (hmod : n ≡ m [MOD primorial Y]) : gap n Y = gap m Y := by
  have hopt : opt n Y = opt m Y := by
    obtain ⟨S, hs, es⟩ := exists_opt n Y
    obtain ⟨T, ht, et⟩ := exists_opt m Y
    apply le_antisymm
    · rw [es]
      exact le_opt (transfer_feasible hm hmod hs)
    · rw [et]
      exact le_opt (transfer_feasible hn hmod.symm ht)
  have href := Subset.antisymm (transfer_reference hm hmod) (transfer_reference hn hmod.symm)
  rw [gap, gap, hopt, href]

def extra (n Y Z : ℕ) := reference n Z \ reference n Y

lemma mem_extra {n Y Z d : ℕ} :
    d ∈ extra n Y Z ↔ Y < d ∧ d ≤ Z ∧ Rough n d := by
  simp only [extra, mem_sdiff, mem_reference]
  grind

lemma extra_weight {n Y Z : ℕ} (hy : Y ≤ Z) :
    weight (extra n Y Z) + weight (reference n Y) = weight (reference n Z) := by
  have hs : reference n Y ⊆ reference n Z := by
    intro d hd
    obtain ⟨⟨hd1, hdy⟩, hr⟩ := mem_reference.mp hd
    exact mem_reference.mpr ⟨⟨hd1, hdy.trans hy⟩, hr⟩
  exact sum_sdiff hs

lemma extend {n Y Z : ℕ} {S : Finset ℕ} (hy : Y ≤ Z) (hz : Z < n)
    (hs : Feasible n Y S) : Feasible n Z (S ∪ extra n Y Z) := by
  have hsub : S ∪ extra n Y Z ⊆ Icc 1 Z := by
    intro d hd
    apply mem_Icc.mpr
    rcases mem_union.mp hd with hi | hi
    · obtain ⟨hd1, hdy⟩ := mem_Icc.mp (hs.1 hi)
      exact ⟨hd1, hdy.trans hy⟩
    obtain ⟨hd1, hdz, -⟩ := mem_extra.mp hi
    exact ⟨by omega, hdz⟩
  refine ⟨hsub, ?_⟩
  intro d hd e he hde
  rcases mem_union.mp he with he' | he'
  · have hey := (mem_Icc.mp (hs.1 he')).2
    rcases mem_union.mp hd with hd' | hd'
    · exact hs.2 d hd' e he' hde
    · have := (mem_extra.mp hd').1
      omega
  · obtain ⟨-, hez, hr⟩ := mem_extra.mp he'
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have := common_prime_lt (mem_Icc.mp (hsub hd)).1 hde (hez.trans_lt hz) hpd hpe
    exact (hr p hp hpe).not_ge this.le

/-- Every newly available strict self-rough distance can be appended. -/
theorem gap_mono {n Y Z : ℕ} (hy : Y ≤ Z) (hz : Z < n) : gap n Y ≤ gap n Z := by
  obtain ⟨S, hs, es⟩ := exists_opt n Y
  have hd : Disjoint S (extra n Y Z) := by
    apply disjoint_left.mpr
    intro d hi he
    exact (mem_extra.mp he).1.not_ge (mem_Icc.mp (hs.1 hi)).2
  have he : weight (S ∪ extra n Y Z) = weight S + weight (extra n Y Z) :=
    sum_union hd
  have ho := le_opt (extend hy hz hs)
  rw [he] at ho
  unfold gap
  linarith [extra_weight (n := n) hy]

def remainder (n Y : ℕ) (S : Finset ℕ) :=
  S.filter (fun d => Y < d ∧ ¬ Rough n d)

lemma weight_union_le (S T : Finset ℕ) : weight (S ∪ T) ≤ weight S + weight T := by
  have h : 0 ≤ weight (S ∩ T) := sum_nonneg fun _ _ => by positivity
  have he : weight (S ∪ T) + weight (S ∩ T) = weight S + weight T :=
    sum_union_inter
  linarith

/-- At any new optimum the gap increment is bounded by the selected non-rough tail. -/
theorem gap_tail {n Y Z : ℕ} {S : Finset ℕ} (hy : Y ≤ Z)
    (hs : Feasible n Z S) (he : opt n Z = weight S) :
    gap n Z - gap n Y ≤ weight (remainder n Y S) := by
  let T := S.filter (· ≤ Y)
  have ht : Feasible n Y T := by
    refine ⟨?_, ?_⟩
    · intro d hd
      obtain ⟨hi, hdy⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hs.1 hi)).1, hdy⟩
    · intro d hd e hmem
      exact hs.2 d (mem_filter.mp hd).1 e (mem_filter.mp hmem).1
  have hsub : S ⊆ (T ∪ extra n Y Z) ∪ remainder n Y S := by
    intro d hd
    by_cases hdy : d ≤ Y
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hd, hdy⟩))
    have hdz := (mem_Icc.mp (hs.1 hd)).2
    by_cases hr : Rough n d
    · exact mem_union_left _ (mem_union_right _ (mem_extra.mpr ⟨by omega, hdz, hr⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hd, by omega, hr⟩)
  have hle : weight S ≤ weight ((T ∪ extra n Y Z) ∪ remainder n Y S) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  unfold gap
  linarith [le_opt ht, extra_weight (n := n) hy,
    weight_union_le T (extra n Y Z), weight_union_le (T ∪ extra n Y Z) (remainder n Y S)]

end
end Erdos1210.Prefix

#print axioms Erdos1210.Prefix.gap_mono
#print axioms Erdos1210.Prefix.gap_periodic
#print axioms Erdos1210.Prefix.gap_tail
