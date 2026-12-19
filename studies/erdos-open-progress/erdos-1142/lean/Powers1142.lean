import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Erdős problem 1142

The exponent is positive. We do not include the vacuous cases n ≤ 2.
-/

namespace Powers1142
open Finset

def Good (n : ℕ) : Prop :=
  2 < n ∧ ∀ k : ℕ, 0 < k → 2 ^ k < n → (n - 2 ^ k).Prime

variable {n p k d : ℕ}

/-- A divisor greater than one must be the difference itself. -/
theorem hit_eq (hn : Good n) (hk : 0 < k) (hlt : 2 ^ k < n)
    (hp : 1 < p) (h : p ∣ n - 2 ^ k) : n - 2 ^ k = p :=
  ((Nat.dvd_prime (hn.2 k hk hlt)).mp h).resolve_left hp.ne' |>.symm

theorem avoid (hn : Good n) (hk : 0 < k) (hp : 1 < p)
    (hlt : 2 ^ k + p < n) : ¬ n ≡ 2 ^ k [MOD p] := by
  intro hc
  have h := hit_eq hn hk (by omega) hp ((Nat.modEq_iff_dvd' (by omega)).mp hc.symm)
  omega

theorem odd (hn : Good n) (h : 4 < n) : Odd n := by
  have h₂ := avoid (k := 1) (p := 2) hn (by decide) (by decide) (by omega)
  rw [Nat.odd_iff]
  unfold Nat.ModEq at h₂
  omega

/-- Every power in the orbit has a representative with positive exponent at most d,
where d is the order. This includes the residue 1. -/
theorem orbit_exclusion (hn : Good n) (hp : 1 < p)
    (hd : orderOf (2 : ZMod p) = d) (hd₀ : 0 < d)
    (hlt : 2 ^ d + p < n) (i : ℕ) : ¬ n ≡ 2 ^ i [MOD p] := by
  intro hc
  obtain ⟨j, hj, hj', he⟩ :
      ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ (2 : ZMod p) ^ j = 2 ^ i := by
    have hpow := pow_mod_orderOf (2 : ZMod p) i
    rw [hd] at hpow
    by_cases h : i % d = 0
    · refine ⟨d, hd₀, le_rfl, ?_⟩
      rw [h, pow_zero] at hpow
      rw [← hd, pow_orderOf_eq_one, hpow]
    exact ⟨i % d, Nat.pos_of_ne_zero h, (Nat.mod_lt i hd₀).le, hpow⟩
  have hm : 2 ^ j ≡ 2 ^ i [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  have hle : 2 ^ j ≤ (2 : ℕ) ^ d := Nat.pow_le_pow_right (by decide) hj'
  exact avoid hn hj hp (by omega) (hc.trans hm.symm)

/-- Primitive-root forcing with the strict size guard. -/
theorem forced (hn : Good n) (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) = p - 1) (hlt : 2 ^ (p - 1) + p < n) : p ∣ n := by
  have hp' := hp.one_lt
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p - 1) := ⟨by omega⟩
  by_contra h
  have hne : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp h
  have hroot : IsPrimitiveRoot (2 : ZMod p) (p - 1) :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  obtain ⟨i, _, he⟩ := hroot.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  apply orbit_exclusion hn hp' hord (by omega) hlt i
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using he.symm

theorem forced_product (hn : Good n) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ orderOf (2 : ZMod q) = q - 1 ∧ 2 ^ (q - 1) + q < n) :
    (∏ q ∈ S, q) ∣ n := by
  refine Finset.prod_primes_dvd n (fun q hq => (hs q hq).1.prime) ?_
  exact fun q hq => forced hn (hs q hq).1 (hs q hq).2.1 (hs q hq).2.2

/-- Every fixed finite family of primes misses arbitrarily large odd integers, even
when the family includes 2 and every admissible exponent is tested. -/
theorem escape (S : Finset ℕ) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧
      ∀ p ∈ S, Nat.Prime p → ∀ k : ℕ, 0 < k → 2 ^ k < n → ¬ p ∣ n - 2 ^ k := by
  let T := S.filter fun p => p.Prime ∧ p ≠ 2
  let M := ∏ p ∈ T, p
  have ho : Odd M := by
    have haux (U : Finset ℕ) (hU : ∀ q ∈ U, Odd q) : Odd (∏ q ∈ U, q) := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert q U hq ih =>
        rw [prod_insert hq]
        exact (hU q (mem_insert_self _ _)).mul (ih (fun r hr => hU r (mem_insert_of_mem hr)))
    exact haux T fun p h => (mem_filter.mp h).2.1.odd_of_ne_two (mem_filter.mp h).2.2
  have hm : 1 ≤ M := by have := Nat.odd_iff.mp ho; omega
  let n := M * (2 * B + 1)
  have hn : Odd n := ho.mul ⟨B, rfl⟩
  refine ⟨n, ?_, hn, ?_⟩
  · have h := Nat.mul_le_mul_right (2 * B + 1) hm
    unfold n
    omega
  intro p hp hp' k hk hlt hd
  by_cases h₂ : p = 2
  · subst p
    have ht : 2 ∣ 2 ^ k := dvd_pow_self _ (Nat.ne_of_gt hk)
    have hn₂ := (Nat.dvd_sub_iff_left hlt.le ht).mp hd
    exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hn₂)
  · have hT : p ∈ T := mem_filter.mpr ⟨hp, hp', h₂⟩
    have hdM : p ∣ M := dvd_prod_of_mem (fun q => q) hT
    have hdn : p ∣ n := dvd_mul_of_dvd_left hdM _
    have ht : p ∣ 2 ^ k := (Nat.dvd_sub_iff_right hlt.le hdn).mp hd
    exact h₂ (Nat.prime_eq_prime_of_dvd_pow hp' Nat.prime_two ht)


/-- Exact primality check for the initial interval. -/
def Small (n : ℕ) : Prop :=
  n = 4 ∨ n = 7 ∨ n = 15 ∨ n = 21 ∨ n = 45 ∨ n = 75 ∨ n = 105

instance (n) : Decidable (Small n) := by unfold Small; infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- K positive powers, represented by bits numbered from zero. -/
def powers (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => powers p k ||| 2 ^ (2 ^ (k + 1) % p)

theorem clear (hn : Good n) (hp : 1 < p) (hlt : 2 ^ k + p < n) :
    (powers p k).testBit (n % p) = false := by
  induction k with
  | zero => simp [powers]
  | succ k ih =>
    have hne : 2 ^ (k + 1) % p ≠ n % p :=
      Ne.symm (avoid hn (Nat.succ_pos _) hp hlt)
    have hk := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
    simp [powers, ih (by omega), hne]

/-- One mask for the multiplier x of a candidate n = M(2x+1), beginning at x = u. -/
def seed (p u M K : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => seed p u M K x |||
      (if (powers p K).testBit (M * (2 * (u + x) + 1) % p) then 0 else 2 ^ x)

variable {u M K w x r : ℕ}

theorem seed_set (hx : x < r)
    (h : (powers p K).testBit (M * (2 * (u + x) + 1) % p) = false) :
    (seed p u M K r).testBit x = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with hxr|hxr
    · subst r
      simp [seed, h]
    · simp [seed, ih hxr]

/-- Repeated doubling by bitwise shifts. -/
def tile (a p : ℕ) : ℕ → ℕ
  | 0 => a
  | d + 1 => let b := tile a p d
             b ||| (b <<< (p * 2 ^ d))

theorem tile_set {a : ℕ} (hx : x < p * 2 ^ d) (ha : a.testBit (x % p) = true) :
    (tile a p d).testBit x = true := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at hx
    simpa [tile, Nat.mod_eq_of_lt hx] using ha
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at hx
    rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : x < p * 2 ^ d
    · simp [ih h ha]
    · have hd : p * 2 ^ d ≤ x := by omega
      have hmod : (x - p * 2 ^ d) % p = x % p := by
        conv => rhs; rw [← Nat.sub_add_cancel hd]
        rw [Nat.add_mul_mod_self_left]
      have ha' : a.testBit ((x - p * 2 ^ d) % p) = true := hmod ▸ ha
      simp [hd, ih (x := x - p * 2 ^ d) (by omega) ha']

def sieve (u M K w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => (1 <<< w) - 1
  | (p,d) :: ps => tile (seed p u M K p) p d &&& sieve u M K w ps

/-- Every candidate with the desired property sets its bit in the sieve. -/
theorem sieve_set (hn : Good n) (hc : n = M * (2 * (u + x) + 1))
    (hx : x < w) (hl : 2 ^ K + 256 < n) (ps : List (ℕ × ℕ))
    (hs : ∀ e ∈ ps, 1 < e.1 ∧ e.1 ≤ 256 ∧ w ≤ e.1 * 2 ^ e.2) :
    (sieve u M K w ps).testBit x = true := by
  induction ps with
  | nil => simp [sieve, hx, Nat.shiftLeft_eq]
  | cons e ps ih =>
    obtain ⟨p,d⟩ := e
    obtain ⟨hp, hp', hw⟩ := hs (p,d) (by simp)
    change 1 < p at hp
    change p ≤ 256 at hp'
    change w ≤ p * 2 ^ d at hw
    rw [sieve, Nat.testBit_and, ih (fun e he => hs e (List.mem_cons_of_mem _ he)), Bool.and_true]
    apply tile_set (hx.trans_le hw)
    apply seed_set (Nat.mod_lt _ (by omega))
    have he : M * (2 * (u + x % p) + 1) % p = n % p := by
      rw [hc]
      exact ((((Nat.mod_modEq x p).add_left u).mul_left 2).add_right 1).mul_left M
    rw [he]
    exact clear hn hp (by omega)

theorem block {U : ℕ} (u w K : ℕ) (ps : List (ℕ × ℕ))
    (hn : Good n) (hM : M ∣ n) (hl : 2 ^ K + 256 < n)
    (hs : ∀ e ∈ ps, 1 < e.1 ∧ e.1 ≤ 256 ∧ w ≤ e.1 * 2 ^ e.2)
    (hb : M * (2 * u - 1) ≤ 2 ^ K + 256 ∧ U < M * (2 * (u + w) + 1))
    (hc : sieve u M K w ps = 0) : U < n := by
  obtain ⟨t, ht⟩ := hM
  have ho := odd hn ((show 4 < 256 by decide).trans_le (Nat.le_add_left _ _) |>.trans hl)
  rw [ht, Nat.odd_mul] at ho
  obtain ⟨y, hy⟩ := ho.2
  rw [hy] at ht
  have hu : u ≤ y := by
    by_contra! h
    have h' : 2 * y + 1 ≤ 2 * u - 1 := by omega
    have h'' := Nat.mul_le_mul_left M h'
    omega
  by_cases h : u + w ≤ y
  · exact hb.2.trans_le (ht ▸ Nat.mul_le_mul_left M (show 2 * (u + w) + 1 ≤ 2 * y + 1 by omega))
  · have hn' : n = M * (2 * (u + (y - u)) + 1) := by rwa [Nat.add_sub_of_le hu]
    have hh := sieve_set hn hn' (by omega : y - u < w) hl ps hs
    simp [hc] at hh

theorem extend (p : ℕ) (hn : Good n) (hM : M ∣ n)
    (hp : p.Prime) (hC : M.Coprime p) (hl : 2 ^ (p - 1) + p < n)
    (he : 2 ^ (p - 1) % p = 1 % p)
    (hne : ∀ i : Fin (p - 1), 0 < i.val → 2 ^ i.val % p ≠ 1 % p) : M * p ∣ n := by
  apply hC.mul_dvd_of_dvd_of_dvd hM
  apply forced hn hp _ hl
  have hp' := hp.one_lt
  apply (orderOf_eq_iff (by omega : 0 < p - 1)).mpr
  constructor
  · simpa using (ZMod.natCast_eq_natCast_iff' _ _ p).mpr he
  · intro i hi hi' h
    apply hne ⟨i, hi⟩ hi'
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    simpa using h

theorem initial (hn : n ≤ 512) : Good n ↔ Small n := by
  have hall : Good n ↔
      (2 < n ∧ ∀ j : Fin 10, 0 < j.val → 2 ^ j.val < n → (n - 2 ^ j.val).Prime) := by
    constructor
    · exact fun h => ⟨h.1, fun j => h.2 j.val⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, fun j hj hlt => ?_⟩
      have hj' : j < 10 := by
        by_contra! hge
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
      exact h' ⟨j, hj'⟩ hj hlt
  by_cases h₀ : n ≤ 21
  · have hc : ∀ m : Fin 22,
        (2 < m.val ∧ ∀ j : Fin 10, 0 < j.val → 2 ^ j.val < m.val →
          (m.val - 2 ^ j.val).Prime) ↔ Small m.val := by decide +kernel
    exact hall.trans (hc ⟨n, by omega⟩)
  by_cases h₁ : Good n ∨ Small n
  · have hm : 15 ∣ n ∧ Odd n := by
      rcases h₁ with hg | hs
      · have h₃ : 3 ∣ n := extend 3 hg (one_dvd n) (by decide) (by decide) (by omega)
          (by decide) (by decide +kernel)
        exact ⟨extend 5 hg h₃ (by decide) (by decide) (by omega)
          (by decide) (by decide +kernel), odd hg (by omega)⟩
      · unfold Small at hs
        rw [Nat.odd_iff]
        omega
    obtain ⟨⟨t, ht⟩, ho⟩ := hm
    rw [ht, Nat.odd_mul] at ho
    obtain ⟨x, hx⟩ := ho.2
    rw [hx] at ht
    have hc : ∀ y : Fin 17, let m := 15 * (2 * y.val + 1);
                                (2 < m ∧ ∀ j : Fin 10, 0 < j.val → 2 ^ j.val < m →
                                  (m - 2 ^ j.val).Prime) ↔ Small m := by decide +kernel
    rw [hall, ht]
    exact hc ⟨x, by omega⟩
  · exact ⟨fun h => (h₁ (.inl h)).elim, fun h => (h₁ (.inr h)).elim⟩

theorem classification (h : n ≤ 2 ^ 77) : Good n ↔ Small n := by
  by_cases h₀ : n ≤ 512
  · exact initial h₀
  refine ⟨fun hn => ?_, fun hs => ?_⟩
  · have h₃ : 3 ∣ n := extend 3 hn (one_dvd n) (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₅ : 15 ∣ n := extend 5 hn h₃ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₁ : 2 ^ 10 + 256 < n :=
      block 17 26 8 [(11,2),(13,1)] hn h₅ (by omega)
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₁₁ : 165 ∣ n := extend 11 hn h₅ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₂ : 2 ^ 12 + 256 < n :=
      block 4 9 10 [(13,0),(19,0)] hn h₁₁ h₁
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₁₃ : 2145 ∣ n := extend 13 hn h₁₁ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₃' : 2 ^ 18 + 256 < n :=
      block 1 60 12 [(19,2),(7,4),(17,2),(23,2),(29,2)] hn h₁₃ h₂
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₁₉ : 40755 ∣ n := extend 19 hn h₁₃ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₄ : 2 ^ 28 + 256 < n :=
      block 3 3290 18 [(29,7),(37,7),(23,8),(17,8),(7,9),(41,7),(53,6),
        (47,7),(59,6),(67,6),(31,7),(71,6),(89,6)] hn h₁₉ h₃'
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₂₉ : 1181895 ∣ n := extend 29 hn h₁₉ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₅' : 2 ^ 36 + 256 < n :=
      block 114 28958 28 [(37,10),(53,10),(47,10),(23,11),(41,10),(17,11),(67,9),
        (59,9),(71,9),(101,9),(113,9),(7,13),(61,9),(149,8)] hn h₂₉ h₄
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₃₇ : 43730115 ∣ n := extend 37 hn h₂₉ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₆ : 2 ^ 44 + 256 < n :=
      block 786 200359 36 [(53,12),(59,12),(61,12),(67,12),(71,12),(41,13),
        (17,14),(47,13),(7,15),(23,14),(83,12),(79,12),(157,11),(97,12),
        (113,11),(31,13),(101,11),(103,11)] hn h₃₇ h₅'
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₇ : 2 ^ 52 + 256 < n :=
      block 201145 51291969 44 [(53,20),(59,20),(61,20),(67,20),(83,20),(79,20),
        (71,20),(47,21),(41,21),(23,22),(17,22),(97,20),(101,19),(7,23),(103,19),
        (107,19),(131,19),(109,19),(43,21),(137,19),(139,19),(149,19),(157,19),
        (163,19),(167,19),(173,19),(113,19),(179,19),(197,18)] hn h₃₇ h₆
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₅₃ : 2317696095 ∣ n := extend 53 hn h₃₇ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₈ : 2 ^ 58 + 256 < n :=
      block 971568 61208797 52 [(59,20),(61,20),(67,20),(83,20),(101,20),(103,20),
        (97,20),(79,20),(71,20),(47,21),(41,21),(107,20),(23,22),(17,22),(7,24),
        (131,19),(137,19),(139,19),(149,19),(157,19),(109,20),(163,19),(173,19)] hn h₅₃ h₇
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₅₉ : 136744069605 ∣ n := extend 59 hn h₅₃ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₉ : 2 ^ 60 + 256 < n :=
      block 1053904 3161714 58 [(61,16),(67,16),(83,16),(101,15),(107,15),(103,15),
        (97,15),(79,16),(71,16),(47,17),(41,17),(23,18),(17,18),(131,15),
        (7,19),(139,15),(163,15)] hn h₅₉ h₈
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₆₁ : 8341388245905 ∣ n := extend 61 hn h₅₉ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₁₀ : 2 ^ 66 + 256 < n :=
      block 69108 4353835 60 [(67,16),(83,16),(101,16),(107,16),(103,16),(97,16),
        (79,16),(71,16),(47,17),(41,17),(23,18),(17,18),(131,16),(137,15),(139,15),
        (7,20),(149,15),(167,15),(173,15),(179,15),(181,15),(109,16)] hn h₆₁ h₉
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₆₇ : 558873012475635 ∣ n := extend 67 hn h₆₁ (by decide) (by decide) (by omega)
      (by decide) (by decide +kernel)
    have h₁₂ : 2 ^ 72 + 256 < n :=
      block 66014 4158887 66 [(83,16),(101,16),(107,16),(131,15),(103,16),(97,16),
        (79,16),(71,16),(47,17),(41,17),(137,15),(23,18),(139,15),(17,18),(149,15),
        (7,20),(163,15),(167,15),(173,15),(179,15),(181,15),(191,15),(157,15)] hn h₆₇ h₁₀
        (by decide +kernel) (by decide) (by decide +kernel)
    have h₁₄ : 2 ^ 77 < n :=
      block 4224901 130971936 72 [(83,21),(101,21),(107,21),(131,20),(139,20),(137,20),
        (103,21),(97,21),(79,21),(71,21),(47,22),(41,22),(149,20),(23,23),(17,23),
        (163,20),(167,20),(7,25),(173,20),(179,20),(181,20),(191,20),(193,20),
        (199,20),(211,20),(43,22),(229,20)] hn h₆₇ h₁₂
        (by decide +kernel) (by decide) (by decide +kernel)
    omega
  · unfold Small at hs
    omega

end Powers1142
