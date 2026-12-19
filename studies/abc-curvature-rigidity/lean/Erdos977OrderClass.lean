import Theorems.Abc
import Theorems.Bridge.Radical
import Lib.Growth.Logarithm

/-!
# Small prime divisors of neighbouring powers and Erdős 977

The order argument and multiplicity estimates are independent of abc.
The last section specializes the conditional results to the compiled rational abc theorem.
-/

open Filter UniqueFactorizationMonoid Real
open scoped Topology
namespace Erdos977

noncomputable section

def small (V : ℕ) (Y : ℝ) := V.primeFactors.filter fun p : ℕ => (p : ℝ) ≤ Y

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, log p

private lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  Finset.sum_nonneg fun p _ => log_natCast_nonneg p

private lemma mass_log {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    mass s = log ((∏ p ∈ s, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod, log_prod]
  · rfl
  · exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

private lemma cast_pow_one {p a m : ℕ} (ha : 2 ≤ a) :
    (a : ZMod p) ^ m = 1 ↔ p ∣ a ^ m - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), eq_comm,
    ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' (Nat.one_le_pow m a (by omega))]

/-- Count the possible positive quotients (p - 1) / d. -/
private lemma count_class {s : Finset ℕ} {d : ℕ} {Y : ℝ} (hd : 0 < d) (hY : 0 ≤ Y)
    (hs : ∀ p ∈ s, 2 ≤ p ∧ (p : ℝ) ≤ Y ∧ d ∣ p - 1) :
    (s.card : ℝ) * d ≤ Y := by
  let j := fun p : ℕ => (p - 1) / d
  have hj (p) (hp : p ∈ s) : j p * d = p - 1 := Nat.div_mul_cancel (hs p hp).2.2
  have bound : s.card ≤ (Finset.Icc 1 ⌊Y / d⌋₊).card := by
    refine Finset.card_le_card_of_injOn j ?_ ?_
    · intro p hp
      obtain ⟨h, h', _⟩ := hs p hp
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) (hs p hp).2.2) hd
      · rw [← Nat.cast_mul, hj p hp]
        exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) h'
    · intro p hp q hq h
      have he := (hj p hp).symm.trans ((congrArg (· * d) h).trans (hj q hq))
      have := (hs p hp).1
      have := (hs q hq).1
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at bound
  exact (le_div_iff₀ (by positivity)).mp
    ((Nat.cast_le.mpr bound).trans (Nat.floor_le (by positivity)))

private lemma class_bound {s : Finset ℕ} {d a : ℕ} {Y : ℝ} (ha : 2 ≤ a)
    (hd : 0 < d) (hY : 1 ≤ Y)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p : ℝ) ≤ Y ∧ d ∣ p - 1 ∧ p ∣ a ^ d - 1) :
    mass s ≤ √(Y * log Y * log a) := by
  have hprod : (∏ p ∈ s, p) ∣ a ^ d - 1 := by
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq h => ?_) (fun p hp => (hs p hp).2.2.2)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr h)
  have hpow : 1 < a ^ d := one_lt_pow₀ (by omega) hd.ne'
  have h₁ : mass s ≤ d * log a := by
    rw [mass_log (fun p hp => (hs p hp).1), ← log_pow, ← Nat.cast_pow]
    exact log_natCast_le_log_natCast ((Nat.le_of_dvd (by omega) hprod).trans (Nat.sub_le _ _))
  have h₂ : mass s ≤ s.card * log Y := by
    simpa [mass] using Finset.sum_le_sum (s := s) (f := fun p : ℕ => log (p : ℝ))
      (g := fun _ => log Y) (fun p hp => log_le_log (by exact_mod_cast (hs p hp).1.pos)
        (hs p hp).2.1)
  have hc := count_class (s := s) hd (by linarith : 0 ≤ Y)
    (fun p hp => ⟨(hs p hp).1.two_le, (hs p hp).2.1, (hs p hp).2.2.1⟩)
  apply le_sqrt_of_sq_le
  rw [sq]
  calc
    _ ≤ (d * log a) * (s.card * log Y) :=
      mul_le_mul h₁ h₂ (mass_nonneg _) ((mass_nonneg _).trans h₁)
    _ = s.card * (d : ℝ) * log Y * log a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (log_nonneg hY))
      (log_natCast_nonneg _)

/-- (F) for any divisor of a^m - 1. No hypothesis on the largest prime is needed. -/
theorem filtered_order_bound {a m V : ℕ} {Y : ℝ} (ha : 2 ≤ a) (hm : 0 < m)
    (hV : V ∣ a ^ m - 1) (hY : 1 ≤ Y) :
    mass (small V Y) ≤ m.divisors.card * √(Y * log Y * log a) := by
  let ord := fun p : ℕ => orderOf (a : ZMod p)
  have powone (p) (hp : p ∈ small V Y) : (a : ZMod p) ^ m = 1 :=
    (cast_pow_one ha).mpr ((Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1).trans hV)
  have maps (p) (hp : p ∈ small V Y) : ord p ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (powone p hp), hm.ne'⟩
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd => class_bound ha (Nat.pos_of_mem_divisors hd) hY ?_
  intro p hmem
  obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hpf
  let : Fact p.Prime := ⟨pp⟩
  have hn : (a : ZMod p) ≠ 0 := by
    intro hz
    have h := powone p hp
    rw [hz, zero_pow hm.ne'] at h
    exact zero_ne_one h
  exact ⟨pp, hle, ZMod.orderOf_dvd_card_sub_one hn,
    (cast_pow_one ha).mp (pow_orderOf_eq_one _)⟩

def neighbor (a n : ℕ) (plus : Bool) : ℕ := if plus then a ^ n + 1 else a ^ n - 1

private lemma factor (a n : ℕ) :
    a ^ (2 * n) - 1 = (a ^ n + 1) * (a ^ n - 1) := by
  simpa [pow_mul'] using Nat.sq_sub_sq (a ^ n) 1

private lemma neighbor_dvd (a n : ℕ) (plus : Bool) : neighbor a n plus ∣ a ^ (2 * n) - 1 := by
  rw [factor]
  cases plus <;> simp [neighbor]

private lemma neighbor_pos {a n : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (plus : Bool) :
    0 < neighbor a n plus := by
  have : 1 < a ^ n := one_lt_pow₀ (by omega) hn.ne'
  unfold neighbor
  split <;> omega

def simple (V : ℕ) := V.primeFactors.filter fun p : ℕ => ¬ p ^ 2 ∣ V

/-- Separate the primes with multiplicity exactly one. -/
theorem radical_sq_dvd_mul_simple (V : ℕ) :
    radical V ^ 2 ∣ V * ∏ p ∈ simple V, p := by
  apply Theorems.Bridge.radical_sq_dvd
  intro p hp hd
  by_cases h : p ^ 2 ∣ V
  · exact dvd_mul_of_dvd_left h _
  have hv : V ≠ 0 := by rintro rfl; simp at h
  rw [sq]
  exact mul_dvd_mul hd (Finset.dvd_prod_of_mem id
    (show p ∈ simple V from Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hv⟩, h⟩))

/-- Both signs, with the exceptional prime two explicitly removed. -/
theorem simple_non_wieferich {a n p : ℕ} {plus : Bool} (ha : 2 ≤ a)
    (hp : p ∈ simple (neighbor a n plus)) (hodd : 2 < p) :
    ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  intro hw
  obtain ⟨hpf, hsq⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hpf
  have hd := Nat.dvd_of_mem_primeFactors hpf
  have lift (m : ℕ) (h : p ∣ a ^ m - 1) : p ^ 2 ∣ a ^ m - 1 := by
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m a (by omega))).mp
      (Theorems.Bridge.pow_modEq_one_of_wieferich pp hw
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow m a (by omega))).mpr h).symm).symm
  apply hsq
  cases plus
  · exact lift n hd
  · have h := lift (2 * n) (hd.trans (neighbor_dvd a n true))
    rw [factor, mul_comm] at h
    refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left 2
      (pp.coprime_iff_not_dvd.mpr ?_)) h
    intro hd'
    change p ∣ a ^ n + 1 at hd
    have h1 := Nat.one_le_pow n a (by omega)
    have h2 : p ∣ 2 := by
      convert Nat.dvd_sub hd hd' using 1
      omega
    exact hodd.not_ge (Nat.le_of_dvd (by decide) h2)

-- Adapted from abc-lean, Lib/Arithmetic/DivisorBound.lean (Apache-2.0).
-- Copyright 2026 Anthropic, PBC. See LICENSE and NOTICE in the abc-lean repository.
-- Keep these two estimates local so checking this file requires no extra build.
/-- **The divisor bound.** The number `d(N)` of divisors of `N > 0` satisfies
`d(N) ^ k ≤ (k ^ k) ^ 2 ^ k * N`; for `k > 0` this says `d(N) ≤ k ^ 2 ^ k * N ^ (1 / k)`. -/
private lemma tau_pow (k : ℕ) {N : ℕ} (pos : 0 < N) :
    N.divisors.card ^ k ≤ (k ^ k) ^ 2 ^ k * N := by
  -- `(v + 1) ^ k` is at most `p ^ v` for `p ≥ 2 ^ k`, and at most `k ^ k p ^ v` for every prime.
  have local_le (p v : ℕ) (hp : 2 ≤ p) :
      (v + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ v := by
    split_ifs with small
    · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, hp]
    · calc (v + 1) ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ ≤ 1 * p ^ v := by grw [pow_right_comm, not_lt.1 small, one_mul]
  have card_le : {p ∈ N.primeFactors | p < 2 ^ k}.card ≤ 2 ^ k :=
    (Finset.card_le_card (t := Finset.range (2 ^ k)) (by grind)).trans (by simp)
  calc N.divisors.card ^ k = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ k := by
        rw [Nat.card_divisors pos.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ N.factorization p :=
        Finset.prod_le_prod fun p hp => local_le p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ {p ∈ N.primeFactors | p < 2 ^ k}.card * N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ (k ^ k) ^ 2 ^ k * N := by
        gcongr
        exact Nat.pow_self_pos

/-- If `N ≤ X ^ k` with `k > 0` and `X ≥ 0`, then `N` has at most `k ^ 2 ^ k * X` divisors. -/
private lemma tau_root {k N : ℕ} (hk : k ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (le : N ≤ X ^ k) : N.divisors.card ≤ k ^ 2 ^ k * X := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simpa using by positivity
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  grw [mul_pow _ X, pow_right_comm, ← le]
  exact_mod_cast tau_pow k pos


private lemma tau_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ((2*n).divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨((k+1 : ℕ) : ℝ) ^ 2 ^ (k+1) * (2 : ℝ) ^ δ, by positivity, fun n hn => ?_⟩
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  apply tau_root (k := k + 1) (by omega) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  push_cast
  have hx : (1 : ℝ) ≤ 2 * n := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  exact Real.self_le_rpow_of_one_le hx ((div_lt_iff₀ (by positivity)).mp hk).le

def cap (η : ℝ) (n : ℕ) := (n : ℝ) ^ (2 - η)

private lemma scale_sqrt {x η b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    x ^ (η / 4) * √(x ^ (2 - η) * b) / x = √(b / x ^ (η / 2)) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast x 2]
  push_cast
  rw [← mul_assoc, ← Real.rpow_add hx, show η / 4 * 2 + (2 - η) = 2 - η / 2 by ring,
    Real.rpow_sub hx]
  field_simp

/-- The normalized small-prime mass tends to zero, including when the cap is below 2. -/
theorem small_mass_tendsto {a : ℕ} (ha : 2 ≤ a) (plus : Bool) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => mass (small (neighbor a n plus) (cap η n)) / n) atTop (𝓝 0) := by
  by_cases h : 2 ≤ η
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hcap : cap η n ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    have hempty : small (neighbor a n plus) (cap η n) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).two_le
      linarith
    simp [hempty, mass]
  obtain ⟨C, hC, ht⟩ := tau_bound (δ := η / 4) (by positivity)
  have hl : Tendsto (fun n : ℕ => log n / (n : ℝ) ^ (η / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show 0 < η / 2 by positivity)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hu := ((hl.const_mul ((2 - η) * log a)).sqrt).const_mul C
  simp only [mul_zero, Real.sqrt_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => div_nonneg (mass_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 1 ≤ cap η n := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hf := filtered_order_bound ha (by positivity) (neighbor_dvd a n plus) hy
  calc
    _ ≤ (C * (n : ℝ) ^ (η / 4)) * √(cap η n * log (cap η n) * log a) / n :=
      div_le_div_of_nonneg_right
        (hf.trans (mul_le_mul_of_nonneg_right (ht n hn) (Real.sqrt_nonneg _))) hn'.le
    _ = C * √((2 - η) * log a * (log n / (n : ℝ) ^ (η / 2))) := by
      unfold cap
      rw [log_rpow hn', mul_assoc C, mul_div_assoc C, ← mul_div_assoc ((2 - η) * log a),
        show (n : ℝ) ^ (2 - η) * ((2 - η) * log n) * log a =
          (n : ℝ) ^ (2 - η) * ((2 - η) * log a * log n) by ring,
        scale_sqrt (η := η) (b := (2 - η) * log a * log n) hn'
          (mul_nonneg (mul_nonneg (by linarith) (log_natCast_nonneg _)) (log_natCast_nonneg _))]

/-- The simple prime factors strictly above the cutoff. -/
def largeSimple (V : ℕ) (Y : ℝ) := (simple V).filter fun p : ℕ => Y < (p : ℝ)

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => log_natCast_nonneg _

private lemma rad_log (V : ℕ) : log (radical V : ℕ) = mass V.primeFactors := by
  rw [Nat.radical_eq_prod_primeFactors, mass_log fun _ hp => Nat.prime_of_mem_primeFactors hp]

private lemma simple_bounds {V : ℕ} (hv : 0 < V) (Y : ℝ) :
    mass (largeSimple V Y) ≤ log V ∧
    2 * log (radical V : ℕ) ≤ log V + mass (small V Y) + mass (largeSimple V Y) := by
  have sub : simple V ⊆ V.primeFactors := Finset.filter_subset _ _
  constructor
  · refine (mass_mono ((Finset.filter_subset _ _).trans sub)).trans ?_
    rw [← rad_log]
    exact log_natCast_le_log_natCast (Nat.le_of_dvd hv radical_dvd_self)
  have hs (p) (hp : p ∈ simple V) := Nat.prime_of_mem_primeFactors (sub hp)
  have hpos : 0 < ∏ p ∈ simple V, p := Finset.prod_pos fun p hp => (hs p hp).pos
  have h := log_natCast_le_log_natCast
    (Nat.le_of_dvd (Nat.mul_pos hv hpos) (radical_sq_dvd_mul_simple V))
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by positivity),
    ← mass_log hs] at h
  push_cast at h
  have hsplit : mass (simple V) =
      mass ((simple V).filter fun p : ℕ => (p : ℝ) ≤ Y) + mass (largeSimple V Y) := by
    simpa only [mass, largeSimple, not_le] using
      (Finset.sum_filter_add_sum_filter_not (simple V) (fun p : ℕ => (p : ℝ) ≤ Y)
        (fun p => log p)).symm
  have hm : mass ((simple V).filter fun p : ℕ => (p : ℝ) ≤ Y) ≤ mass (small V Y) :=
    mass_mono (Finset.filter_subset_filter _ sub)
  linarith

/-- Rational abc at one specified exponent. -/
def AbcAt (r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y → x + y = z →
    (z : ℝ) ≤ K * (radical (x * y * z) : ℕ) ^ r

def FullAbc : Prop := ∀ ε : ℝ, 0 < ε → AbcAt (1 + ε)

private lemma log_upper {a n : ℕ} (ha : 2 ≤ a) (plus : Bool) :
    log (neighbor a n plus) ≤ log 2 + n * log a := by
  have h : neighbor a n plus ≤ 2 * a ^ n := by
    have := Nat.one_le_pow n a (by omega)
    unfold neighbor
    split <;> omega
  have hu := log_natCast_le_log_natCast h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by norm_num) (by positivity),
    log_pow] at hu
  exact hu

private lemma log_lower {r : ℝ} (hr : 0 < r) (abc : AbcAt r) {a : ℕ}
    (ha : 2 ≤ a) (plus : Bool) :
    ∃ D : ℝ, ∀ n : ℕ, 0 < n →
      log a ≤ D / n + r * (log (radical (neighbor a n plus) : ℕ) / n) := by
  obtain ⟨K, hK⟩ := abc
  refine ⟨log (|K| + 1) + r * log a, fun n hn => ?_⟩
  have hp : 0 < a ^ n := by positivity
  let V := neighbor a n plus
  have hv : 0 < V := neighbor_pos ha hn plus
  have h : (a : ℝ) ^ n ≤ K * (radical (V * a ^ n) : ℕ) ^ r := by
    cases plus
    · have eq : V + 1 = a ^ n := Nat.sub_add_cancel hp
      simpa only [mul_one, Nat.cast_pow] using hK V 1 _ hv one_pos (Nat.coprime_one_right _) eq
    · have hle : a ^ n ≤ V := Nat.le_succ _
      have t := hK (a ^ n) 1 V hp one_pos (Nat.coprime_one_right _) rfl
      rw [mul_one, mul_comm (a ^ n)] at t
      exact le_trans (by exact_mod_cast hle) t
  have t : (a : ℝ) ^ n ≤ (|K| + 1) * (((radical V : ℕ) : ℝ) * a) ^ r := by
    refine h.trans (mul_le_mul (by linarith [le_abs_self K]) ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Theorems.Bridge.radical_mul_pow_le V (by omega : a ≠ 0) n) hr.le
  have hlog := log_le_log (by positivity) t
  have hrad := Nat.radical_pos V
  rw [log_pow, log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity)] at hlog
  change log a ≤ _ / (n : ℝ) + r * (log (radical V : ℕ) / n)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  linarith

private lemma const_div (D : ℝ) :
    Tendsto (fun n : ℕ => D / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The exponent-two abc inequality alone suffices for the largest prime. -/
theorem maxPrimeFac_of_abc_two (abc : AbcAt 2) {a : ℕ} (ha : 2 ≤ a)
    (plus : Bool) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - η) < (neighbor a n plus).maxPrimeFac := by
  obtain ⟨D, hd⟩ := log_lower (by norm_num) abc ha plus
  have hl := (const_div D).add ((small_mass_tendsto ha plus hη).const_mul 2)
  have hpos : (0 : ℝ) + 2 * 0 < log a := by
    simpa using log_pos (show (1 : ℝ) < a by exact_mod_cast ha)
  filter_upwards [hl.eventually_lt_const hpos, eventually_gt_atTop 0] with n h hn
  by_contra! hmax
  have eq : small (neighbor a n plus) (cap η n) = (neighbor a n plus).primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨pp, hdv, hv⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.cast_le.mpr (Nat.le_maxPrimeFac hv pp hdv)).trans hmax
  have hlow := hd n hn
  rw [rad_log, ← eq] at hlow
  exact h.not_ge hlow

private lemma upper_limit (a : ℕ) :
    Tendsto (fun n : ℕ => log 2 / n + log a) atTop (𝓝 (log a)) := by
  simpa using (const_div (log 2)).add_const (log a)

private lemma upper_div {a n : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (plus : Bool) :
    log (neighbor a n plus) / n ≤ log 2 / n + log a := by
  have h := div_le_div_of_nonneg_right (log_upper (n := n) ha plus) (Nat.cast_nonneg (α := ℝ) n)
  rwa [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)] at h

private lemma radical_limit (abc : FullAbc) {a : ℕ} (ha : 2 ≤ a) (plus : Bool) :
    Tendsto (fun n : ℕ => log (radical (neighbor a n plus) : ℕ) / n) atTop (𝓝 (log a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    -- Fix the slope before sending n to infinity.
    let ε := (log a - b) / (|b| + 1)
    have he : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
    have hgap : 0 + (1 + ε) * b < log a := by
      have h : ε * (|b| + 1) = log a - b := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self b) he.le]
    obtain ⟨D, hd⟩ := log_lower (by positivity) (abc ε he) ha plus
    filter_upwards [((const_div D).add_const ((1 + ε) * b)).eventually_lt_const hgap,
      eventually_gt_atTop 0] with n h hn
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (h.trans_le (hd n hn))) (by positivity)
  · intro b hb
    filter_upwards [(upper_limit a).eventually_lt_const hb, eventually_gt_atTop 0] with n h hn
    exact lt_of_le_of_lt ((div_le_div_of_nonneg_right
      (log_natCast_le_log_natCast (Nat.le_of_dvd (neighbor_pos ha hn plus) radical_dvd_self))
      (Nat.cast_nonneg n)).trans (upper_div ha hn plus)) h

/-- (G), in the equivalent form that the sum of log p divided by n tends to log a. -/
theorem full_mass_of_abc (abc : FullAbc) {a : ℕ} (ha : 2 ≤ a) (plus : Bool)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => mass (largeSimple (neighbor a n plus) (cap η n)) / n)
      atTop (𝓝 (log a)) := by
  have hl := (((radical_limit abc ha plus).const_mul 2).sub (upper_limit a)).sub
    (small_mass_tendsto ha plus hη)
  rw [show 2 * log a - log a - 0 = log a by ring] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (upper_limit a) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := div_le_div_of_nonneg_right
      (simple_bounds (neighbor_pos ha hn plus) (cap η n)).2 (Nat.cast_nonneg (α := ℝ) n)
    rw [add_div, add_div, mul_div_assoc] at h
    linarith [upper_div ha hn plus]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_div_of_nonneg_right (simple_bounds (neighbor_pos ha hn plus) (cap η n)).1
      (Nat.cast_nonneg n)).trans (upper_div ha hn plus)

/-! ### Specializations to the compiled rational abc theorem -/

theorem maxPrimeFac_bound {a : ℕ} (ha : 2 ≤ a) (plus : Bool) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - η) < (neighbor a n plus).maxPrimeFac := by
  have h : AbcAt (1 + 1) := Theorems.abc one_pos
  norm_num at h
  exact maxPrimeFac_of_abc_two h ha plus hη

theorem full_mass {a : ℕ} (ha : 2 ≤ a) (plus : Bool) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => mass (largeSimple (neighbor a n plus) (cap η n)) / n)
      atTop (𝓝 (log a)) :=
  full_mass_of_abc (@Theorems.abc) ha plus hη

/-- The exact Mersenne limit in Erdős problem 977. -/
theorem erdos_977 :
    Tendsto (fun n : ℕ => (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) / n) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hl
  filter_upwards [maxPrimeFac_bound (a := 2) le_rfl false (η := 1 / 2) (by norm_num),
    eventually_gt_atTop 0] with n h hn
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by rw [show (2 : ℝ) - 1 / 2 = 1 / 2 + 1 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one]) h.le

/-- Explicit little-o form of (G), with the summation conditions displayed. -/
theorem eq_G {a : ℕ} (ha : 2 ≤ a) (plus : Bool) {η : ℝ} (hη : 0 < η) :
    (fun n : ℕ => (n : ℝ) * log a -
      ∑ p ∈ (neighbor a n plus).primeFactors.filter (fun p : ℕ =>
        ¬ p ^ 2 ∣ neighbor a n plus ∧ (n : ℝ) ^ (2 - η) < (p : ℝ)), log p)
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun h => False.elim ((by positivity : (0 : ℝ) < n).ne' h)
  have h := (full_mass ha plus hη).const_sub (log a)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]
  unfold mass largeSimple simple cap
  rw [Finset.filter_filter]

/-- Even with an explicit odd non-Wieferich filter, the limiting mass is unchanged.
Use the smaller of η and 1 in the lower bound, so its cap is eventually above 2. -/
theorem non_wieferich_mass {a : ℕ} (ha : 2 ≤ a) (plus : Bool) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (∑ p ∈ largeSimple (neighbor a n plus) (cap η n) with
      2 < p ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2], log p) / n) atTop (𝓝 (log a)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (full_mass ha plus (lt_min hη one_pos)) (full_mass ha plus hη) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn' : (n : ℝ) ≤ cap (min η 1) n :=
      Real.self_le_rpow_of_one_le h1 (by linarith [min_le_right η 1])
    have hc : cap η n ≤ cap (min η 1) n :=
      Real.rpow_le_rpow_of_exponent_le h1 (sub_le_sub_left (min_le_left η 1) _)
    refine div_le_div_of_nonneg_right (mass_mono ?_) (Nat.cast_nonneg n)
    intro p hp
    obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
    have h2 : 2 < p := hn.trans_lt (by exact_mod_cast hn'.trans_lt hgt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, hc.trans_lt hgt⟩,
      h2, simple_non_wieferich ha hs h2⟩
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (mass_mono (Finset.filter_subset _ _)) (Nat.cast_nonneg n)

/-- The Stewart variant as stated in FormalConjectures, with c = 1. -/
theorem erdos_977.variants.stewart : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (1 + 1 / (104 * log (log n))) ≤ Nat.maxPrimeFac (2 ^ n - 1) := by
  refine ⟨1, one_pos, ?_⟩
  have hl : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [maxPrimeFac_bound (a := 2) le_rfl false (η := 1 / 2) (by norm_num),
    hl.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with n h ht hn
  rw [one_mul]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_) h.le
  have he : 1 / (104 * log (log n)) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

end
end Erdos977

#print axioms Theorems.abc
#print axioms Erdos977.filtered_order_bound
#print axioms Erdos977.radical_sq_dvd_mul_simple
#print axioms Erdos977.simple_non_wieferich
#print axioms Erdos977.small_mass_tendsto
#print axioms Erdos977.maxPrimeFac_of_abc_two
#print axioms Erdos977.full_mass_of_abc
#print axioms Erdos977.maxPrimeFac_bound
#print axioms Erdos977.full_mass
#print axioms Erdos977.erdos_977
#print axioms Erdos977.eq_G
#print axioms Erdos977.non_wieferich_mass
#print axioms Erdos977.erdos_977.variants.stewart
