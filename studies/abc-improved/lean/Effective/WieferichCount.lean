import Theorems.Abc
import Theorems.Bridge.Radical

/-! Silverman's logarithmic lower bound using abc-lean at 6b1a33c.
We include 2 whenever it satisfies the same divisibility test as other primes. -/
open Real UniqueFactorizationMonoid
noncomputable section

namespace Silverman

def primes (a : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun p =>
    p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1

def D : ℝ := 2 ^ (2 ^ (12 * 1 + 89) : ℕ)
def loss (a : ℕ) : ℝ := 2 * log a + 4 * D / 3
def X₀ (a : ℕ) : ℝ := exp (12 * loss a)

private lemma cast_pow_one {p a k : ℕ} (ha : 2 ≤ a) :
    (a : ZMod p) ^ k = 1 ↔ p ∣ a ^ k - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), eq_comm,
    ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' (Nat.one_le_pow k a (by omega))]

private lemma abc_log {a k v : ℕ} (ha : 2 ≤ a) (hv : 0 < v) (he : v + 1 = a ^ k) :
    (k : ℝ) * log a ≤ D + (3 / 2) * (log (radical v : ℕ) + log a) := by
  have h := Theorems.abc_explicit 1 hv one_pos (Nat.coprime_one_right _) he
  rw [mul_one v, Nat.cast_pow] at h
  have hr := Nat.radical_pos v
  have t : (a : ℝ) ^ k ≤ exp D * (((radical v : ℕ) : ℝ) * a) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / ((↑(1 : ℕ) : ℝ) + 1) by norm_num]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Theorems.Bridge.radical_mul_pow_le v (by omega : a ≠ 0) k)
      (by positivity)) (exp_pos D).le)
  have l := log_le_log (by positivity) t
  rw [log_pow, log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
    log_mul (by positivity) (by positivity)] at l
  exact l

private def hits (a : ℕ) (X : ℝ) (k : ℕ) :=
  (primes a X).filter fun p => orderOf (a : ZMod p) ∣ k

/-- A prime dividing the neighbour only once must occur in this row. -/
private lemma cover {a k v : ℕ} {X : ℝ} (ha : 2 ≤ a) (hk : 0 < k)
    (hv : 0 < v) (he : v + 1 = a ^ k) (hx : (a : ℝ) ^ k ≤ X) :
    radical v ^ 2 ∣ (∏ p ∈ hits a X k, p) * v := by
  apply Theorems.Bridge.radical_sq_dvd
  intro p hp hd
  by_cases hs : p ^ 2 ∣ v
  · exact hs.mul_left _
  have hv' : v = a ^ k - 1 := by omega
  have hm : a ^ k ≡ 1 [MOD p] := by simpa [← he] using hd
  have hw : ¬ p ^ 2 ∣ a ^ (p - 1) - 1 := by
    intro h
    have hw' : a ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ a (by omega))).mpr h).symm
    apply hs
    simpa [← he] using Theorems.Bridge.pow_modEq_one_of_wieferich hp hw' hm
  have hna : ¬ p ∣ a := by
    intro h
    have ht : p ∣ v + 1 := he ▸ h.pow hk.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp ht)
  have hpx : (p : ℝ) ≤ X := by
    have : p ≤ a ^ k := (Nat.le_of_dvd hv hd).trans (by omega)
    exact le_trans (by exact_mod_cast this : (p : ℝ) ≤ (a : ℝ) ^ k) hx
  have mem : p ∈ hits a X k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hpx)), hp, hna, hw⟩, ?_⟩
    exact orderOf_dvd_of_pow_eq_one ((cast_pow_one ha).mpr (hv' ▸ hd))
  rw [sq]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem id mem) hd

private lemma row {a k : ℕ} {X : ℝ} (ha : 2 ≤ a) (hk : 0 < k)
    (hx : (a : ℝ) ^ k ≤ X) :
    (k : ℝ) * log a / 3 - loss a ≤ ∑ p ∈ hits a X k, log p := by
  let v := a ^ k - 1
  have hpow : 1 < a ^ k := one_lt_pow₀ (by omega) hk.ne'
  have hv : 0 < v := by unfold v; omega
  have he : v + 1 = a ^ k := Nat.sub_add_cancel hpow.le
  have hp (p) (h : p ∈ hits a X k) : 0 < p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1.pos
  have hprod : 0 < ∏ p ∈ hits a X k, p := Finset.prod_pos hp
  have h := log_natCast_le_log_natCast
    (Nat.le_of_dvd (Nat.mul_pos hprod hv) (cover ha hk hv he hx))
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by positivity),
    Nat.cast_prod, log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne')] at h
  have hl := log_natCast_le_log_natCast (show v ≤ a ^ k by omega)
  rw [Nat.cast_pow, log_pow] at hl
  unfold loss
  push_cast at h
  linarith only [h, hl, abc_log ha hv he]

/-- Each prime is charged at most M log a, including repeated occurrences. -/
private lemma column {a : ℕ} (ha : 2 ≤ a) (M p : ℕ) :
    (∑ i ∈ Finset.range M, if orderOf (a : ZMod p) ∣ i + 1 then log p else 0)
      ≤ (M : ℝ) * log a := by
  let d := orderOf (a : ZMod p)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
  change ((M / d : ℕ) : ℝ) * log p ≤ _
  obtain hd | hd := Nat.eq_zero_or_pos d
  · rw [hd, Nat.div_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (log_natCast_nonneg a)
  have hdv : p ∣ a ^ d - 1 := (cast_pow_one ha).mp (pow_orderOf_eq_one _)
  have hpow : 1 < a ^ d := one_lt_pow₀ (by omega) hd.ne'
  have hl := log_natCast_le_log_natCast
    ((Nat.le_of_dvd (show 0 < a ^ d - 1 by omega) hdv).trans (Nat.sub_le _ _))
  rw [Nat.cast_pow, log_pow] at hl
  calc
    _ ≤ ((M / d : ℕ) : ℝ) * (d * log a) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self M d))
        (log_natCast_nonneg a)

private lemma total_upper {a : ℕ} (ha : 2 ≤ a) (M : ℕ) (X : ℝ) :
    (∑ i ∈ Finset.range M, ∑ p ∈ hits a X (i+1), log p) ≤
      ((primes a X).card : ℝ) * (M * log a) := by
  simp only [hits, Finset.sum_filter]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => column ha M p

private lemma arithmetic_sum (a M : ℕ) :
    (∑ i ∈ Finset.range M, ((↑(i+1) : ℝ) * log a / 3 - loss a)) =
      (M : ℝ) * (((M : ℝ) + 1) * log a / 6 - loss a) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Finite estimate before converting the exponent to a real cutoff. -/
theorem finite_bound {a M : ℕ} {X : ℝ} (ha : 2 ≤ a) (hM : 0 < M)
    (hx : (a : ℝ) ^ M ≤ X) :
    ((M : ℝ) + 1) * log a / 6 - loss a ≤ (primes a X).card * log a := by
  apply le_of_mul_le_mul_left _ (show 0 < (M : ℝ) by positivity)
  rw [← arithmetic_sum, mul_left_comm (M : ℝ)]
  refine le_trans (Finset.sum_le_sum fun i hi => row ha (Nat.succ_pos i) ?_) (total_upper ha M X)
  exact (pow_le_pow_right₀ (show 1 ≤ (a : ℝ) by exact_mod_cast (show 1 ≤ a by omega))
    (Finset.mem_range.mp hi : i + 1 ≤ M)).trans hx

private lemma base_pos {a : ℕ} (ha : 2 ≤ a) : 0 < log a :=
  log_pos (by exact_mod_cast (show 1 < a by omega))

-- Avoid recursion in the constructor-name style check for the large cutoff.
set_option linter.constructorNameAsVariable false in
theorem real_bound {a : ℕ} (ha : 2 ≤ a) {X : ℝ} (hx : X₀ a ≤ X) :
    log X / (12 * log a) ≤ ((primes a X).card : ℝ) := by
  have hl := base_pos ha
  have hX := (exp_pos _).trans_le hx
  have hlog : 12 * loss a ≤ log X := by
    simpa only [log_exp] using log_le_log (exp_pos _) hx
  have hd : 0 < D := by unfold D; positivity
  have hlarge : log a ≤ log X := by unfold loss at hlog; linarith
  let M := ⌊log X / log a⌋₊
  have hm : 0 < M := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hl, one_mul]
    exact hlarge
  have hpow : (a : ℝ) ^ M ≤ X := by
    apply (log_le_log_iff (by positivity) hX).mp
    rw [log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (hl.le.trans hlarge) hl.le))
  have upper : log X < ((M : ℝ) + 1) * log a :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [upper, hlog, finite_bound ha hm hpow]

end Silverman

open Silverman

/-- Explicit logarithmic lower bound for the number of distinct non-Wieferich primes. -/
theorem silverman_non_wieferich_lower_bound {a : ℕ} (ha : 2 ≤ a) {X : ℝ} (hx : X₀ a ≤ X) :
    log X / (12 * log a) ≤ ((primes a X).card : ℝ) :=
  real_bound ha hx

/-- Infinitude follows from the unbounded quantitative estimate. -/
theorem infinitely_many_non_wieferich {a : ℕ} (ha : 2 ≤ a) :
    {p : ℕ | p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}.Infinite := by
  intro hf
  let t := ((hf.toFinset.card : ℝ) + 1) * (12 * log a)
  let X := max (X₀ a) (exp t)
  have bound := silverman_non_wieferich_lower_bound ha (show X₀ a ≤ X from le_max_left _ _)
  have sub : primes a X ⊆ hf.toFinset :=
    fun _ h => hf.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  have hc : ((primes a X).card : ℝ) ≤ hf.toFinset.card :=
    Nat.cast_le.mpr (Finset.card_le_card sub)
  have hl : 0 < log a := log_pos (by exact_mod_cast (show 1 < a by omega))
  have ht : t ≤ log X := by
    simpa only [log_exp] using log_le_log (exp_pos t) (show exp t ≤ X from le_max_right _ _)
  have h := (le_div_iff₀ (by positivity : 0 < 12 * log a)).mpr ht
  linarith only [h.trans (bound.trans hc)]

theorem infinitely_many_non_wieferich_base2 :
    {p : ℕ | p.Prime ∧ ¬ p ∣ 2 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1}.Infinite :=
  infinitely_many_non_wieferich le_rfl

#print axioms silverman_non_wieferich_lower_bound
#print axioms infinitely_many_non_wieferich
#print axioms infinitely_many_non_wieferich_base2
