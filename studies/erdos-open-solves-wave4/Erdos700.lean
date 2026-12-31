/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted from FormalConjectures/ErdosProblems/700.lean.
-- New material includes the two answer sets, the proofs and the counting argument.
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # Erdős 700. Two characterisations by sums of prime powers -/

namespace Erdos700

open Finset

/-- `f n = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. (The infimum is `0` when the range is empty, i.e.
`n < 4`.) -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- `P n` is the largest prime factor of `n` (and `0` if `n ≤ 1`). -/
noncomputable def P (n : ℕ) : ℕ := n.primeFactors.sup id

/-- $Q(n)$ is the largest prime-power divisor of $n$: the maximum of $p^{v_p(n)}$ over
prime divisors $p$ of $n$. It is `0` when `n ≤ 1`. -/
noncomputable def Q (n : ℕ) : ℕ := n.primeFactors.sup (fun p => p ^ n.factorization p)

/-- The set whose infimum defines `f`. -/
def fSet (n : ℕ) : Set ℕ := {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

open scoped Pointwise

/-- Positive integers obtainable in every indicated base. The entries of a list
are multiplicities of powers starting with the zeroth power. They need not be digits. -/
def sparse (d : ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {x | 0 < x ∧ ∀ p ∈ d.primeFactors, ∃ L : List ℕ, Nat.ofDigits p L = x ∧ L.sum ≤ a p}

/-- A sumset obstruction. Only the primes of d enter the two vectors of bounds. -/
def obstruction (n d : ℕ) : Prop :=
  ∃ a b : ℕ → ℕ, n ∈ sparse d a + sparse d b ∧
    ∀ p ∈ d.primeFactors, a p + b p ≤ (p.digits n).sum + (p - 1) * (n / d).factorization p

/-- The proper divisors immediately across a cut in the divisibility order. -/
def boundary (n B : ℕ) : Set ℕ :=
  {d | d ∣ n ∧ B < d ∧ d < n ∧ ∀ e, e ∣ d → e < d → e ≤ B}

def classAt (b : ℕ → ℕ) : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ b n < n ∧ ∀ d ∈ boundary n (b n), ¬ obstruction n d}

noncomputable def erdos_700.parts.i.answer : Set ℕ := classAt P

noncomputable def erdos_700.variants.prime_power_divisor.answer : Set ℕ := classAt Q

variable {n d p k B : ℕ}

private theorem factorial_weight (hp : p.Prime) (x : ℕ) :
    (p - 1) * x.factorial.factorization p + (p.digits x).sum = x := by
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le _ _)]

/-- Every carry reduces the total number of powers by p - 1. -/
theorem weight_add (hp : p.Prime) (h : k ≤ n) :
    (p.digits k).sum + (p.digits (n - k)).sum =
      (p.digits n).sum + (p - 1) * (n.choose k).factorization p := by
  have e := factorial_weight hp n
  rw [← Nat.choose_mul_factorial_mul_factorial h,
    Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_pos h).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.choose_pos h).ne' (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, Nat.left_distrib, Nat.left_distrib] at e
  have := factorial_weight hp k
  have := factorial_weight hp (n - k)
  omega

private theorem shift (hp : p.Prime) (x i : ℕ) :
    (p.digits (p ^ i * x)).sum = (p.digits x).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rw [Nat.digits_base_pow_mul hp.one_lt hx]
  simp

private theorem weight_le (hp : p.Prime) (L : List ℕ) :
    (p.digits (Nat.ofDigits p L)).sum ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [Nat.ofDigits_cons, List.sum_cons]
    have h := weight_add (n := a + p * Nat.ofDigits p L) (k := a) hp (Nat.le_add_right _ _)
    have e := shift hp (Nat.ofDigits p L) 1
    rw [pow_one] at e
    rw [Nat.add_sub_cancel_left, e] at h
    have := Nat.digit_sum_le p a
    omega

theorem obstruction_iff_weights :
    obstruction n d ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      ∀ p ∈ d.primeFactors, (p.digits x).sum + (p.digits y).sum ≤
        (p.digits n).sum + (p - 1) * (n / d).factorization p := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨x, ⟨hx, ha⟩, y, ⟨hy, hb⟩, e⟩ := Set.mem_add.mp hab
    refine ⟨x, y, hx, hy, e, fun p hp => ?_⟩
    obtain ⟨L, hL, hl⟩ := ha p hp
    obtain ⟨R, hR, hr⟩ := hb p hp
    have pp := (Nat.mem_primeFactors.mp hp).1
    apply le_trans _ (h p hp)
    rw [← hL, ← hR]
    exact Nat.add_le_add ((weight_le pp L).trans hl) ((weight_le pp R).trans hr)
  · rintro ⟨x, y, hx, hy, e, h⟩
    exact ⟨fun p => (p.digits x).sum, fun p => (p.digits y).sum,
      Set.mem_add.mpr ⟨x, ⟨hx, fun p _ => ⟨_, Nat.ofDigits_digits p x, le_rfl⟩⟩,
        y, ⟨hy, fun p _ => ⟨_, Nat.ofDigits_digits p y, le_rfl⟩⟩, e⟩, h⟩

private theorem local_test (hn : 0 < n) (hd : d ∣ n) (hk : k ≤ n) :
    Nat.gcd n (n.choose k) ∣ n / d ↔ ∀ p ∈ d.primeFactors,
      (p.digits k).sum + (p.digits (n - k)).sum ≤
        (p.digits n).sum + (p - 1) * (n / d).factorization p := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hd0
  have inf_eq_min (a b : ℕ) : a ⊓ b = min a b := rfl
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hn).ne' hq.ne',
    Nat.factorization_gcd hn.ne' (Nat.choose_pos hk).ne', Nat.factorization_div hd]
  constructor
  · intro H p hp
    have pp := (Nat.mem_primeFactors.mp hp).1
    have hp0 := pp.factorization_pos_of_dvd hd0.ne' (Nat.mem_primeFactors.mp hp).2.1
    have h := H p
    rw [Finsupp.inf_apply, inf_eq_min, Finsupp.tsub_apply] at h
    rw [weight_add pp hk, Finsupp.tsub_apply]
    have : d.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hd0.ne' hn.ne').mpr hd p
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · intro H p
    rw [Finsupp.inf_apply, inf_eq_min, Finsupp.tsub_apply]
    by_cases h : p ∈ d.primeFactors
    · have pp := (Nat.mem_primeFactors.mp h).1
      have w := H p h
      rw [weight_add pp hk, Finsupp.tsub_apply] at w
      have := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left w)
        (Nat.sub_pos_of_lt pp.one_lt)
      omega
    · have : d.factorization p = 0 := Finsupp.notMem_support_iff.mp h
      omega

/-- The total value on each side has to be a multiple of the testing divisor. -/
theorem divisor_of_split (hn : 0 < n) (hd : d ∣ n) (hk : 0 < k) (hkn : k ≤ n)
    (h : Nat.gcd n (n.choose k) ∣ n / d) : d ∣ k := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hd0
  have hle := (Nat.factorization_le_iff_dvd hd0.ne' hn.ne').mpr hd
  have hfac := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hn).ne' hq.ne').mpr h
  rw [Nat.factorization_gcd hn.ne' (Nat.choose_pos hkn).ne', Nat.factorization_div hd] at hfac
  apply (Nat.factorization_le_iff_dvd hd0.ne' hk.ne').mp
  intro p
  have e := hfac p
  rw [Finsupp.inf_apply, Finsupp.tsub_apply] at e
  change min _ _ ≤ _ at e
  have : d.factorization p ≤ n.factorization p := hle p
  have := Nat.factorization_le_factorization_choose_add (p := p) hkn hk.ne'
  omega

/-- Exact divisibility criterion for the entire set of gcds. -/
theorem obstruction_iff (hn : 0 < n) (hd : d ∣ n) (h1 : 1 < d) :
    obstruction n d ↔ ∃ g ∈ fSet n, g ∣ n / d := by
  rw [obstruction_iff_weights]
  constructor
  · rintro ⟨x, y, hx, hy, rfl, w⟩
    have hx' : x ≤ x + y := by omega
    have h := (local_test hn hd hx').mpr (by rwa [Nat.add_sub_cancel_left])
    have dx := divisor_of_split hn hd hx hx' h
    have dy : d ∣ y := (Nat.dvd_add_right dx).mp hd
    have := Nat.le_of_dvd hx dx
    have := Nat.le_of_dvd hy dy
    by_cases hxy : x ≤ y
    · exact ⟨_, ⟨x, by omega, by omega, rfl⟩, h⟩
    · have e := Nat.choose_symm hx'
      rw [Nat.add_sub_cancel_left] at e
      exact ⟨_, ⟨y, by omega, by omega, rfl⟩, by rwa [e]⟩
  · rintro ⟨_, ⟨k, hk, hkn, rfl⟩, h⟩
    exact ⟨k, n - k, by omega, by omega, by omega, (local_test hn hd (by omega)).mp h⟩

private theorem top_split (hp : p.Prime) {i : ℕ} (hi : 0 < i)
    (hd : p ^ i ∣ n) (hlt : p ^ i < n) : obstruction n (p ^ i) := by
  obtain ⟨m, rfl⟩ := hd
  have hpow := pow_pos hp.pos i
  have hm : 1 < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := p ^ i)
    simpa using hlt
  rw [obstruction_iff_weights]
  refine ⟨p ^ i * 1, p ^ i * (m - 1), by omega, Nat.mul_pos hpow (by omega),
    by rw [← Nat.left_distrib, show 1 + (m - 1) = m by omega], ?_⟩
  intro q hq
  rw [Nat.primeFactors_prime_pow hi.ne' hp, mem_singleton] at hq
  subst q
  rw [shift hp, shift hp, shift hp, Nat.mul_div_cancel_left _ hpow]
  exact le_of_eq (by simpa only [Nat.choose_one_right] using weight_add (k := 1) hp hm.le)

private theorem cofactor_lt (hn : 0 < n) (hb : B ∣ n) (hlt : B < d) :
    n / d < n / B := by
  have hB := Nat.pos_of_dvd_of_pos hb hn
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact (Nat.div_mul_cancel hb).symm.trans_lt
    (Nat.mul_lt_mul_of_pos_left hlt (Nat.div_pos (Nat.le_of_dvd hn hb) hB))

/-- A smaller gcd yields a minimal divisor above B by descending from n / f(n). -/
private theorem proper_reduction (hn : 0 < n) (hb : 1 < B) (h : f n < n / B)
    (hne : (fSet n).Nonempty) :
    ∃ d ∈ boundary n B, obstruction n d := by
  classical
  have hm : f n ∈ fSet n := Nat.sInf_mem hne
  obtain ⟨k, hk, hkn, he⟩ := hm
  have hfn : f n ∣ n := he.symm ▸ Nat.gcd_dvd_left _ _
  let D := n / f n
  have hD : D ∣ n := Nat.div_dvd_of_dvd hfn
  have hB : B < D := by
    by_contra! hle
    have hh := Nat.div_le_div_left (a := n) hle (Nat.pos_of_dvd_of_pos hD hn)
    rw [show n / D = f n from Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hD hn)
      (Nat.mul_div_cancel' hfn).symm] at hh
    omega
  have eq : n / D = f n := Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos hD hn)
    (Nat.mul_div_cancel' hfn).symm
  have dk := divisor_of_split hn hD (by omega : 0 < k) (by omega)
    (by rw [eq, he])
  have dl := Nat.le_of_dvd (by omega : 0 < k) dk
  have ex : ∃ e : ℕ, e ∣ D ∧ B < e := ⟨D, dvd_refl _, hB⟩
  let d := Nat.find ex
  have spec : d ∣ D ∧ B < d := Nat.find_spec ex
  have hdn := spec.1.trans hD
  have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hD hn) spec.1
  refine ⟨d, ⟨hdn, spec.2, by omega, ?_⟩, (obstruction_iff hn hdn (by omega)).mpr
    ⟨f n, Nat.sInf_mem hne, ?_⟩⟩
  · intro e he hel
    exact le_of_not_gt fun heB => Nat.find_min ex hel ⟨he.trans spec.1, heB⟩
  · rw [Nat.dvd_div_iff_mul_dvd hdn]
    exact (Nat.mul_dvd_mul_right spec.1 (f n)).trans (dvd_of_eq (Nat.div_mul_cancel hfn))

/-- One threshold theorem suffices for both readings of the question. -/
theorem threshold (hn : 4 ≤ n) (hd : B ∣ n)
    (hpow : ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ B = p ^ i) :
    f n = n / B ↔ B < n ∧ ∀ d ∈ boundary n B, ¬ obstruction n d := by
  obtain ⟨p, i, hp, hi, rfl⟩ := hpow
  have hb := Nat.one_lt_pow hi.ne' hp.one_lt
  have hn0 : 0 < n := by omega
  have hne : (fSet n).Nonempty := ⟨_, 2, by omega, by omega, rfl⟩
  constructor
  · intro e
    have hmem : f n ∈ fSet n := Nat.sInf_mem hne
    obtain ⟨k, hk, hkn, he⟩ := hmem
    have dk := divisor_of_split hn0 hd (by omega : 0 < k) (by omega) (by rw [← he, e])
    have := Nat.le_of_dvd (by omega : 0 < k) dk
    refine ⟨by omega, fun d hD hw => ?_⟩
    obtain ⟨g, hg, hgd⟩ := (obstruction_iff hn0 hD.1 (hb.trans hD.2.1)).mp hw
    have hle : f n ≤ g := Nat.sInf_le hg
    have hq := Nat.div_pos (Nat.le_of_dvd hn0 hD.1) (Nat.pos_of_dvd_of_pos hD.1 hn0)
    exact (cofactor_lt hn0 hd hD.2.1).not_ge (e ▸ hle.trans (Nat.le_of_dvd hq hgd))
  · rintro ⟨hlt, h⟩
    obtain ⟨g, hg, hgd⟩ := (obstruction_iff hn0 hd hb).mp (top_split hp hi hd hlt)
    have hle : f n ≤ g := Nat.sInf_le hg
    refine le_antisymm (hle.trans (Nat.le_of_dvd (Nat.div_pos hlt.le (by omega)) hgd))
      (le_of_not_gt fun hlt' => ?_)
    obtain ⟨d, hd', w⟩ := proper_reduction hn0 hb hlt' hne
    exact h d hd' w

private theorem describe (b : ℕ → ℕ)
    (H : ∀ n : ℕ, 1 < n → b n ∣ n ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ b n = p ^ i) :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ f n = n / b n} = classAt b := by
  ext n
  simp only [classAt, Set.mem_ofPred]
  by_cases h : ¬ n.Prime ∧ 1 < n
  · have hn : 4 ≤ n := by
      by_contra! hlt
      rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact h.1 Nat.prime_two
      · exact h.1 Nat.prime_three
    rw [threshold hn (H n h.2).1 (H n h.2).2]
  · exact iff_of_false (fun H => h ⟨H.1, H.2.1⟩) (fun H => h ⟨H.1, H.2.1⟩)

private theorem primes_nonempty (hn : 1 < n) : n.primeFactors.Nonempty := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩

/-- For either reading of the largest factor it suffices to use proper divisors
in the short multiplicative interval (B, B P(n)]. -/
theorem boundary_bound (hb : 1 ≤ B) (hd : d ∈ boundary n B) : d ≤ B * P n := by
  obtain ⟨hn, hgt, hlt, hmin⟩ := hd
  obtain ⟨q, hq⟩ := primes_nonempty (hb.trans_lt hgt)
  have pq := Nat.mem_primeFactors.mp hq
  have hle : q ≤ P n := Finset.le_sup (f := id) (Nat.primeFactors_mono hn (by omega) hq)
  have h := hmin (d / q) (Nat.div_dvd_of_dvd pq.2.1)
    (Nat.div_lt_self (by omega) pq.1.one_lt)
  exact (Nat.div_mul_cancel pq.2.1).symm.trans_le (Nat.mul_le_mul h hle)

theorem erdos_700.parts.i :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ f n = n / P n} = erdos_700.parts.i.answer := by
  apply describe P
  intro n hn
  obtain ⟨p, hp, e⟩ := exists_mem_eq_sup _ (primes_nonempty hn) id
  have h := Nat.mem_primeFactors.mp hp
  change P n = p at e
  rw [e]
  exact ⟨h.2.1, p, 1, h.1, by omega, (pow_one _).symm⟩

theorem erdos_700.variants.prime_power_divisor :
    {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ f n = n / Q n} = erdos_700.variants.prime_power_divisor.answer
      := by
  apply describe Q
  intro n hn
  obtain ⟨p, hp, e⟩ := exists_mem_eq_sup _ (primes_nonempty hn) (fun p => p ^ n.factorization p)
  have h := Nat.mem_primeFactors.mp hp
  change Q n = p ^ n.factorization p at e
  rw [e]
  exact ⟨Nat.ordProj_dvd _ _, p, n.factorization p, h.1,
    h.1.factorization_pos_of_dvd h.2.2 h.2.1, rfl⟩

/-! ## A uniform result for every fixed cofactor -/

variable {m r t b L c s : ℕ}

theorem largest_factors (hm : 1 < m) (hr : r.Prime) (hlt : m < r) :
    P (m * r) = r ∧ Q (m * r) = r := by
  have h0 : m ≠ 0 := by omega
  have hs := Nat.primeFactors_mul h0 hr.ne_zero
  rw [hr.primeFactors] at hs
  have hm' : ¬r ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have he : (m * r).factorization r = 1 := by
    rw [Nat.factorization_mul h0 hr.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hm', hr.factorization_self, zero_add]
  have hmem : r ∈ (m * r).primeFactors := by simp [hs]
  constructor
  · refine le_antisymm (Finset.sup_le fun p hp => ?_) (le_sup (f := id) hmem)
    rw [hs, mem_union, mem_singleton] at hp
    rcases hp with hp | rfl
    · exact (Nat.le_of_dvd (by omega : 0 < m) (Nat.mem_primeFactors.mp hp).2.1).trans hlt.le
    · exact le_rfl
  · have hle := le_sup (f := fun p => p ^ (m * r).factorization p) hmem
    rw [he, pow_one] at hle
    refine le_antisymm (Finset.sup_le fun p hp => ?_) hle
    rw [hs, mem_union, mem_singleton] at hp
    rcases hp with hp | rfl
    · have hpm := Nat.le_of_dvd (by omega : 0 < m) (Nat.mem_primeFactors.mp hp).2.1
      have hpr : ¬p ∣ r := by
        intro e
        have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hr).mp e
        omega
      rw [Nat.factorization_mul h0 hr.ne_zero, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpr, add_zero]
      exact (Nat.le_of_dvd (by omega : 0 < m) (Nat.ordProj_dvd m p)).trans hlt.le
    · rw [he, pow_one]

private theorem r_free (hr : r.Prime) (hlt : m < r) (ht : t ≤ m) :
    ¬ r ∣ (m * r).choose (t * r) := by
  have hk := Nat.mul_le_mul_right r ht
  have e := weight_add hr hk
  rw [← Nat.mul_sub_right_distrib, Nat.mul_comm t r, Nat.mul_comm (m - t) r,
    Nat.mul_comm m r] at e
  have w (x : ℕ) (hx : x < r) : (r.digits (r * x)).sum = x := by
    have hs := shift hr x 1
    rw [pow_one] at hs
    rw [hs]
    rcases Nat.eq_zero_or_pos x with rfl | hp
    · simp
    rw [Nat.digits_of_lt r x hp.ne' hx]
    simp
  rw [w t (by omega), w (m - t) (by omega), w m hlt, Nat.mul_comm r t, Nat.mul_comm r m] at e
  intro h
  have := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt)
    (hr.factorization_pos_of_dvd (Nat.choose_pos hk).ne' h)
  omega

/-- With a prime larger than its cofactor only the multiples of that prime matter. -/
theorem cofactor_iff (hm : 1 < m) (hr : r.Prime) (hlt : m < r) :
    f (m * r) = m ↔ ∀ t, 0 < t → t < m → m ∣ (m * r).choose (t * r) := by
  have hn0 := Nat.mul_pos (by omega : 0 < m) hr.pos
  have hnr : r < m * r := by simpa using Nat.mul_lt_mul_of_pos_right hm hr.pos
  have hn : 4 ≤ m * r := by omega
  have hrd : r ∣ m * r := dvd_mul_left r m
  have eq := threshold hn hrd ⟨r, 1, hr, by omega, (pow_one _).symm⟩
  rw [Nat.mul_div_cancel _ hr.pos] at eq
  constructor
  · intro hf t ht htm
    have hk := Nat.mul_lt_mul_of_pos_right htm hr.pos
    have hk0 : 1 < t * r := hr.one_lt.trans_le (by
      simpa using Nat.mul_le_mul_right r ht)
    have hk1 : 1 < m * r - t * r := by
      rw [← Nat.mul_sub_right_distrib]
      exact hr.one_lt.trans_le (by simpa using Nat.mul_le_mul_right r (show 1 ≤ m - t by omega))
    let g := Nat.gcd (m * r) ((m * r).choose (t * r))
    have hmem : g ∈ fSet (m * r) := by
      by_cases hc : t * r ≤ m * r / 2
      · exact ⟨_, hk0, hc, rfl⟩
      · exact ⟨_, hk1, by omega, by rw [Nat.choose_symm hk.le]⟩
    have hge : m ≤ g := hf ▸ (show f (m * r) ≤ g from Nat.sInf_le hmem)
    have hcop : r.Coprime g :=
      hr.coprime_iff_not_dvd.mpr fun h => r_free hr hlt htm.le (h.trans (Nat.gcd_dvd_right _ _))
    have hgm : g ∣ m := hcop.symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    have e := le_antisymm hge (Nat.le_of_dvd (by omega) hgm)
    exact (dvd_of_eq e).trans (Nat.gcd_dvd_right _ _)
  · intro H
    refine eq.mpr ⟨hnr, fun d hd hobs => ?_⟩
    obtain ⟨g, ⟨k, hk, hkn, hg⟩, hgd⟩ :=
      (obstruction_iff hn0 hd.1 (hr.one_lt.trans hd.2.1)).mp hobs
    have hdk := divisor_of_split hn0 hd.1 (by omega : 0 < k) (by omega) (hg ▸ hgd)
    have hrd' : r ∣ d := by
      by_contra h
      have hdm := (hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd.1
      have := Nat.le_of_dvd (by omega : 0 < m) hdm
      have := hd.2.1
      omega
    obtain ⟨t, ht⟩ := hrd'.trans hdk
    rw [Nat.mul_comm] at ht
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at ht; omega)
    have htm : t < m := Nat.lt_of_mul_lt_mul_right (by omega : t * r < m * r)
    have hmg : m ∣ g := by rw [hg, ht]; exact Nat.dvd_gcd (dvd_mul_right m r) (H t ht0 htm)
    have lt := cofactor_lt hn0 hrd hd.2.1
    rw [Nat.mul_div_cancel _ hr.pos] at lt
    exact lt.not_ge (Nat.le_of_dvd (Nat.div_pos hd.2.2.1.le
      (Nat.pos_of_dvd_of_pos hd.1 hn0)) (hmg.trans hgd))

/-- A digit c for which the whole cell [c/b,(c+1)/b) lies between
1/m and 1/(m-1). -/
def forcesCarry (m b c : ℕ) : Prop :=
  b ≤ m * c ∧ (m - 1) * (c + 1) ≤ b

theorem carry_digit (hm : 1 < m) (hb : 2 * m * m ≤ b) :
    b / m + 1 < b ∧ forcesCarry m b (b / m + 1) := by
  have h : 2 * m ≤ b / m := (Nat.le_div_iff_mul_le (by omega)).mpr hb
  have h1 := Nat.mul_div_le b m
  have h2 := Nat.div_add_mod b m
  have h3 := Nat.mod_lt b (by omega : 0 < m)
  have h4 : 2 * (b / m) ≤ m * (b / m) := Nat.mul_le_mul_right _ hm
  refine ⟨by omega, by rw [Nat.mul_add, mul_one]; omega, ?_⟩
  rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_add, mul_one]
  omega

private theorem carry_at (hm : 1 < m) (ht : 0 < t) (htm : t < m) (hc : forcesCarry m b c)
    {u : ℕ} (hu : 0 < u) (he : r / u % b = c) :
    u * b ≤ t * r % (u * b) + (m - t) * r % (u * b) := by
  let v := r % (u * b)
  have hcell : v = r % u + u * c := by rw [← he]; exact Nat.mod_mul
  have hv : v < u * (c + 1) := by rw [hcell, Nat.mul_add, mul_one]; have := Nat.mod_lt r hu; omega
  have hmax : (m - 1) * v < u * b := calc
    _ < (m - 1) * (u * (c + 1)) := Nat.mul_lt_mul_of_pos_left hv (by omega)
    _ = u * ((m - 1) * (c + 1)) := Nat.mul_left_comm _ _ _
    _ ≤ u * b := Nat.mul_le_mul_left _ hc.2
  have reduce (a : ℕ) (ha : a < m) : a * r % (u * b) = a * v := by
    rw [← Nat.mul_mod_mod]
    exact Nat.mod_eq_of_lt ((Nat.mul_le_mul_right v (show a ≤ m - 1 by omega)).trans_lt hmax)
  rw [reduce t htm, reduce (m - t) (by omega), ← Nat.add_mul, Nat.add_sub_cancel' htm.le]
  calc
    u * b ≤ u * (m * c) := Nat.mul_le_mul_left _ hc.1
    _ = m * (u * c) := Nat.mul_left_comm _ _ _
    _ ≤ m * v := Nat.mul_le_mul_left _ (by omega)

/-- Count a chosen digit in the low L places, including any leading zeroes. -/
def occurrences (b c L r : ℕ) : ℕ :=
  #{j ∈ range L | r / b ^ j % b = c}

/-- A single digit count bounds all the relevant valuations at once. -/
theorem carries (hm : 1 < m) (ht : 0 < t) (htm : t < m) (hp : p.Prime)
    (hs : 0 < s) (hc : forcesCarry m (p ^ s) c) (r L : ℕ) :
    occurrences (p ^ s) c L r ≤ ((m * r).choose (t * r)).factorization p := by
  rw [Nat.factorization_choose hp (Nat.mul_le_mul_right _ htm.le)
    (show Nat.log p (m * r) < Nat.log p (m * r) + s * L + 1 by omega),
    ← Nat.mul_sub_right_distrib]
  apply card_le_card_of_injOn (fun j => s * (j + 1))
  · intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    have h := Nat.mul_le_mul_left s (show j + 1 ≤ L from mem_range.mp hj)
    have hpos := Nat.mul_pos hs (Nat.succ_pos j)
    apply mem_filter.mpr
    dsimp only
    refine ⟨mem_Ico.mpr ⟨hpos, by omega⟩, ?_⟩
    rw [Nat.mul_succ, pow_add, pow_mul]
    exact carry_at hm ht htm hc (pow_pos (pow_pos hp.pos _) _) he
  · intro i _ j _ e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hs e)

/-- A sufficient test that does not inspect any binomial coefficient. -/
theorem hit_of_occurrences (hm : 1 < m) (hr : r.Prime) (hlt : m < r)
    (H : ∀ p ∈ m.primeFactors, ∃ s c L, 0 < s ∧ forcesCarry m (p ^ s) c ∧
      m.factorization p ≤ occurrences (p ^ s) c L r) : f (m * r) = m := by
  apply (cofactor_iff hm hr hlt).mpr
  intro t ht htm
  apply (Nat.factorization_le_iff_dvd (by omega : m ≠ 0)
    (Nat.choose_pos (Nat.mul_le_mul_right r htm.le)).ne').mp
  intro p
  by_cases h : p ∈ m.primeFactors
  · obtain ⟨s, c, L, hs, hc, hw⟩ := H p h
    exact hw.trans (carries hm ht htm (Nat.prime_of_mem_primeFactors h) hs hc r L)
  · have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [hz]
    exact Nat.zero_le _

/-! ## Counting exceptions by giving each non-matching digit weight z -/

variable {z a X : ℕ}

private theorem peel (b c L r : ℕ) :
    occurrences b c (L + 1) r = occurrences b c L (r / b) + if r % b = c then 1 else 0 := by
  unfold occurrences
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_range_succ']
  simp only [pow_succ', Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]

private theorem divide_block (hb : 0 < b) (N : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (N * b), f x =
      ∑ u ∈ range N, ∑ v ∈ range b, f (v + b * u) := by
  rw [← sum_product' (range N) (range b) (fun u v => f (v + b * u))]
  refine sum_bij' (fun x _ => (x / b, x % b)) (fun q _ => q.2 + b * q.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (mem_range.mp hx)),
      mem_range.mpr (Nat.mod_lt _ hb)⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := mem_product.mp h
    have := Nat.mul_le_mul_right b (show u + 1 ≤ N from mem_range.mp hu)
    rw [Nat.succ_mul, Nat.mul_comm u b] at this
    change v + b * u ∈ range (N * b)
    have := mem_range.mp hv
    simp only [mem_range]
    omega
  · intro x _
    exact Nat.mod_add_div x b
  · rintro ⟨u, v⟩ h
    have hv : v < b := mem_range.mp (mem_product.mp h).2
    simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hv, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · intro x _
    exact congrArg f (Nat.mod_add_div x b).symm

/-- The finite generating function for the number of missed digits. -/
theorem digit_mass (hc : c < b) (z L : ℕ) :
    ∑ r ∈ range (b ^ L), z ^ (L - occurrences b c L r) = ((b - 1) * z + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hb : 0 < b := by omega
    rw [pow_succ b, divide_block hb, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro u _
    have hle : occurrences b c L u ≤ L := (card_filter_le _ _).trans (card_range _).le
    have e (v : ℕ) (hv : v ∈ range b) :
        z ^ (L + 1 - occurrences b c (L + 1) (v + b * u)) =
          z ^ (L - occurrences b c L u) * (if v = c then 1 else z) := by
      have h := mem_range.mp hv
      rw [peel, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
      by_cases he : v = c
      · simp [he]
      · rw [ite_eq_right he, ite_eq_right he, add_zero,
          show L + 1 - occurrences b c L u = L - occurrences b c L u + 1 by omega, pow_succ]
    rw [sum_congr rfl e, ← mul_sum, ← sum_erase_add _ _ (mem_range.mpr hc)]
    have hsum : ∑ v ∈ (range b).erase c, (if v = c then 1 else z) = (b - 1) * z := by
      rw [sum_const_nat (m := z) (fun v hv => ite_eq_right (mem_erase.mp hv).1),
        card_erase_of_mem (mem_range.mpr hc), card_range]
    rw [hsum, ite_eq_left rfl]

theorem rare_digits (hc : c < b) (hz : 0 < z) (L a : ℕ) :
    #{r ∈ range (b ^ L) | occurrences b c L r < a} ≤
      z ^ (a - 1) * ((b - 1) * z + 1) ^ L / z ^ L := by
  rw [Nat.le_div_iff_mul_le (pow_pos hz _), ← digit_mass hc, mul_sum, card_eq_sum_ones, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r => occurrences b c L r < a) (range (b ^ L))) (by intros; exact Nat.zero_le _))
  apply sum_le_sum
  intro r hr
  have := (mem_filter.mp hr).2
  rw [one_mul, ← pow_add]
  exact Nat.pow_le_pow_right hz (by omega)

/-- Base and precision chosen separately for each prime of m. -/
def width (m p : ℕ) := Nat.log p (2 * m * m) + 1
def block (m p : ℕ) := p ^ width m p

/-- Integers having too few copies of the specified digit. -/
def rare (b c a X : ℕ) : Finset ℕ :=
  {r ∈ range X | occurrences b c (Nat.log b X + 1) r < a}

def missed (m p X : ℕ) : Finset ℕ :=
  rare (block m p) (block m p / m + 1) (m.factorization p) X

noncomputable def exceptions (m X : ℕ) : Finset ℕ := by
  classical
  exact {r ∈ range X | r.Prime ∧ m < r ∧ f (m * r) ≠ m}

theorem exceptional_cover (hm : 1 < m) (X : ℕ) :
    exceptions m X ⊆ m.primeFactors.biUnion (fun p => missed m p X) := by
  classical
  intro r h
  obtain ⟨hx, hr, hlt, hf⟩ := mem_filter.mp h
  by_contra hn
  apply hf
  apply hit_of_occurrences hm hr hlt
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hb : 2 * m * m ≤ block m p := (Nat.lt_pow_succ_log_self pp.one_lt _).le
  refine ⟨width m p, block m p / m + 1, Nat.log (block m p) X + 1, Nat.succ_pos _,
    (carry_digit hm hb).2, le_of_not_gt fun hmiss => ?_⟩
  exact hn (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hmiss⟩⟩)

theorem rare_bound (hb : 1 < b) (hc : c < b) (hz : 0 < z) (X a : ℕ) :
    (rare b c a X).card * z ^ (Nat.log b X + 1) ≤
      z ^ (a - 1) * ((b - 1) * z + 1) ^ (Nat.log b X + 1) := by
  apply (Nat.le_div_iff_mul_le (pow_pos hz _)).mp
  apply le_trans _ (rare_digits hc hz _ _)
  apply card_le_card
  intro r h
  obtain ⟨hr, h⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans (Nat.lt_pow_succ_log_self hb X)), h⟩

/-! ## Relative density among primes, using only integer inequalities -/

def primeCount (X : ℕ) := #{r ∈ range X | r.Prime}

/-- Compare the central binomial coefficient with the product of its prime powers. -/
private theorem prime_supply (hX : 10 ≤ X) (hb : 1 < b) :
    X ≤ 3 * (b * (Nat.log b X + 1)) * primeCount X := by
  let k := (X - 1) / 2
  have hk : 4 ≤ k := by unfold k; omega
  have hkx : 2 * k < X := by unfold k; omega
  have h0 : 2 ^ k ≤ k.centralBinom := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ k) _ (pow_pos (by decide) _)
    calc
      2 ^ k * 2 ^ k = 4 ^ k := (Nat.mul_pow 2 2 k).symm
      _ ≤ k * k.centralBinom := (Nat.four_pow_lt_mul_centralBinom _ hk).le
      _ ≤ 2 ^ k * k.centralBinom := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le
  have h1 : k.centralBinom ≤ X ^ primeCount X := by
    let S := (range (2 * k + 1)).filter Nat.Prime
    have hle : S.card ≤ primeCount X := by
      apply card_le_card
      exact filter_subset_filter _ (range_mono hkx)
    rw [← Nat.prod_pow_factorization_centralBinom]
    have he : ∏ p ∈ S, p ^ k.centralBinom.factorization p =
        ∏ p ∈ range (2 * k + 1), p ^ k.centralBinom.factorization p := by
      apply prod_subset (filter_subset _ _)
      intro p h hp
      have hnp : ¬ p.Prime := fun hh => hp (mem_filter.mpr ⟨h, hh⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    rw [← he]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : X > 0) hle)
    rw [← prod_const]
    apply Finset.prod_le_prod
    intro p _
    exact (Nat.pow_factorization_choose_le (by omega : 0 < 2 * k)).trans hkx.le
  have h2 : X ≤ 2 ^ (b * (Nat.log b X + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hb X).le.trans (Nat.pow_le_pow_left
      (Nat.lt_pow_self (by decide)).le _)
  have h3 := (h0.trans h1).trans (Nat.pow_le_pow_left h2 (primeCount X))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h3
  rw [Nat.mul_assoc]
  unfold k at h3
  omega

private theorem linear_gain (d L : ℕ) : L * d ^ L ≤ d * (d + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ, Nat.mul_add, mul_one, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right d ih
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) L)

/-- Apply the linear gain to two pieces of the exponent. -/
private theorem geometric_gain (C d : ℕ) (hd : 0 < d)
    (hL : 2 * (C * (d * d) * 2) ≤ L) : C * L * d ^ L ≤ (d + 1) ^ L := by
  let h := C * (d * d) * 2
  change 2 * h ≤ L at hL
  have he : h + (L - h) = L := by omega
  have h1 : d * d * (C * L) ≤ h * (L - h) := calc
    _ = C * (d * d) * L := by ac_rfl
    _ ≤ C * (d * d) * (2 * (L - h)) := Nat.mul_le_mul_left _ (by omega)
    _ = h * (L - h) := (Nat.mul_assoc _ _ _).symm
  have h2 := Nat.mul_le_mul (linear_gain d h) (linear_gain d (L - h))
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm d, ← pow_add, ← pow_add, he] at h2
  exact Nat.le_of_mul_le_mul_left (by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h1).trans h2) (Nat.mul_pos hd hd)

private theorem negligible (hb : 1 < b) (hc : c < b) (a A : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, A * (rare b c a X).card ≤ primeCount X := by
  let d := (b - 1) * 2 + 1
  let C := 3 * b * b * A * 2 ^ (a - 1)
  let E := 2 * (C * (d * d) * 2)
  refine ⟨max 10 (b ^ E), fun X hx => ?_⟩
  have hX := (le_max_left _ _).trans hx
  let L := Nat.log b X + 1
  have hL : E ≤ L := (Nat.le_log_of_pow_le hb ((le_max_right _ _).trans hx)).trans
    (Nat.le_succ _)
  have g : C * L * d ^ L ≤ (b * 2) ^ L := by
    have he : b * 2 = d + 1 := by unfold d; omega
    rw [he]
    exact geometric_gain C d (by unfold d; omega) hL
  have hpow : b ^ L ≤ b * X := by
    unfold L
    rw [pow_succ']
    exact Nat.mul_le_mul_left b (Nat.pow_log_le_self _ (by omega))
  let u := 3 * (b * L)
  let y := (rare b c a X).card
  have hmass : y * 2 ^ L ≤ 2 ^ (a - 1) * d ^ L := rare_bound hb hc (by decide) X a
  have h : b * (u * (A * y)) * 2 ^ L ≤ b * X * 2 ^ L := calc
    _ = b * u * A * (y * 2 ^ L) := by ac_rfl
    _ ≤ b * u * A * (2 ^ (a - 1) * d ^ L) := Nat.mul_le_mul_left _ hmass
    _ = C * L * d ^ L := by unfold C u; ac_rfl
    _ ≤ (b * 2) ^ L := g
    _ ≤ b * X * 2 ^ L := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ hpow
  have hu : 0 < u := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.succ_pos _))
  have hh := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right h (pow_pos (by decide) _)) (by omega)
  exact Nat.le_of_mul_le_mul_left (hh.trans (prime_supply hX hb)) hu

private theorem union_bound (S : Finset ℕ) (F : ℕ → ℕ → Finset ℕ)
    (H : ∀ i ∈ S, ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N, A * (F i X).card ≤ primeCount X)
    (A : ℕ) : ∃ N : ℕ, ∀ X ≥ N, A * (S.biUnion fun i => F i X).card ≤ primeCount X := by
  classical
  by_cases h : S.Nonempty
  · have hex : ∀ i, ∃ N : ℕ, i ∈ S → ∀ X ≥ N, S.card * A * (F i X).card ≤ primeCount X := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨N, hn⟩ := H i hi (S.card * A)
        exact ⟨N, fun _ => hn⟩
      · exact ⟨0, fun hs => (hi hs).elim⟩
    let N := fun i => Classical.choose (hex i)
    refine ⟨S.sup N, fun X hx => ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply le_trans (sum_le_card_nsmul _ _ (primeCount X) ?_) (by simp)
    exact fun i hi => Classical.choose_spec (hex i) hi X ((Finset.le_sup (f := N) hi).trans hx)
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨0, by simp⟩

/-- For every fixed m > 1 the exceptional primes have relative density zero.
The integer A specifies the reciprocal of the desired error tolerance. -/
theorem density_one (hm : 1 < m) (A : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, A * (exceptions m X).card ≤ primeCount X := by
  have H : ∀ p ∈ m.primeFactors, ∀ B : ℕ, ∃ N : ℕ,
      ∀ X ≥ N, B * (missed m p X).card ≤ primeCount X := by
    intro p hp B
    have pp := Nat.prime_of_mem_primeFactors hp
    have hb : 2 * m * m ≤ block m p := (Nat.lt_pow_succ_log_self pp.one_lt _).le
    exact negligible (Nat.one_lt_pow (Nat.succ_ne_zero _) pp.one_lt)
      (carry_digit hm hb).1 _ B
  obtain ⟨N, hn⟩ := union_bound m.primeFactors (missed m) H A
  exact ⟨N, fun X hx => (Nat.mul_le_mul_left A (card_le_card (exceptional_cover hm X))).trans
    (hn X hx)⟩

private theorem many_primes (T N : ℕ) : ∃ X ≥ N, T ≤ primeCount X := by
  induction T with
  | zero => exact ⟨N, le_rfl, Nat.zero_le _⟩
  | succ T ih =>
    obtain ⟨X, hN, hX⟩ := ih
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes X
    have hnot : q ∉ (range X).filter Nat.Prime := by simp [Nat.not_lt.mpr hq]
    have sub : insert q ((range X).filter Nat.Prime) ⊆ (range (q + 1)).filter Nat.Prime := by
      intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), hprime⟩
      · exact filter_subset_filter _ (range_mono (by omega : X ≤ q + 1)) h
    refine ⟨q + 1, by omega, ?_⟩
    have := card_le_card sub
    rw [card_insert_of_notMem hnot] at this
    exact (Nat.succ_le_succ hX).trans this

/-- A single arbitrarily large prime works for every member of any finite family. -/
theorem simultaneous (S : Finset ℕ) (hs : ∀ m ∈ S, 1 < m) (T : ℕ) :
    ∃ r : ℕ, T < r ∧ r.Prime ∧ ∀ m ∈ S, m < r ∧
      P (m * r) = r ∧ Q (m * r) = r ∧ f (m * r) = m := by
  classical
  let B := max T (S.sup id) + 1
  obtain ⟨N, hN⟩ := union_bound S exceptions (fun m hm => density_one (hs m hm)) 2
  obtain ⟨X, hX, hlarge⟩ := many_primes (2 * B + 1) N
  let bad := S.biUnion (fun m => exceptions m X)
  have hbad : 2 * bad.card ≤ primeCount X := hN X hX
  have hsub : ¬ (range X).filter Nat.Prime ⊆ range B ∪ bad := by
    intro hh
    have h : primeCount X ≤ (range B).card + bad.card :=
      (card_le_card hh).trans (card_union_le _ _)
    rw [card_range] at h
    omega
  obtain ⟨r, hr, hgood⟩ := not_subset.mp hsub
  obtain ⟨hrx, hp⟩ := mem_filter.mp hr
  have hb : max T (S.sup id) < r :=
    Nat.le_of_not_gt fun h => hgood (mem_union_left _ (mem_range.mpr h))
  refine ⟨r, (le_max_left _ _).trans_lt hb, hp, fun m hm => ?_⟩
  have hlt : m < r := (Finset.le_sup (f := id) hm).trans_lt ((le_max_right _ _).trans_lt hb)
  have he := largest_factors (hs m hm) hp hlt
  refine ⟨hlt, he.1, he.2, ?_⟩
  by_contra hf
  apply hgood
  exact mem_union_right _ (mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨hrx, hp, hlt, hf⟩⟩)

/-- Every finite set of integers above one has arbitrarily large prime dilates
contained in the intersection of the two answer sets. -/
theorem prime_dilates (S : Finset ℕ) (hs : ∀ m ∈ S, 1 < m) (T : ℕ) :
    ∃ r : ℕ, T < r ∧ r.Prime ∧ ∀ m ∈ S,
      m * r ∈ erdos_700.parts.i.answer ∩ erdos_700.variants.prime_power_divisor.answer := by
  obtain ⟨r, hT, hp, hr⟩ := simultaneous S hs T
  refine ⟨r, hT, hp, fun m hm => ?_⟩
  obtain ⟨_, hP, hQ, hf⟩ := hr m hm
  have hlt : r < m * r := by simpa using Nat.mul_lt_mul_of_pos_right (hs m hm) hp.pos
  have h1 := hp.one_lt.trans hlt
  have hcomp : ¬ (m * r).Prime := fun h =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_left _ _))
  rw [← erdos_700.parts.i, ← erdos_700.variants.prime_power_divisor]
  exact ⟨⟨hcomp, h1, by rw [hf, hP, Nat.mul_div_cancel _ hp.pos]⟩,
    ⟨hcomp, h1, by rw [hf, hQ, Nat.mul_div_cancel _ hp.pos]⟩⟩

end Erdos700

#print axioms Erdos700.weight_add
#print axioms Erdos700.obstruction_iff_weights
#print axioms Erdos700.divisor_of_split
#print axioms Erdos700.obstruction_iff
#print axioms Erdos700.threshold
#print axioms Erdos700.boundary_bound
#print axioms Erdos700.erdos_700.parts.i
#print axioms Erdos700.erdos_700.variants.prime_power_divisor
#print axioms Erdos700.largest_factors
#print axioms Erdos700.cofactor_iff
#print axioms Erdos700.carry_digit
#print axioms Erdos700.carries
#print axioms Erdos700.hit_of_occurrences
#print axioms Erdos700.digit_mass
#print axioms Erdos700.rare_digits
#print axioms Erdos700.exceptional_cover
#print axioms Erdos700.rare_bound
#print axioms Erdos700.density_one
#print axioms Erdos700.simultaneous
#print axioms Erdos700.prime_dilates
