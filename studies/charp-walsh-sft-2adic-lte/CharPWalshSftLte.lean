/-!
# Characteristic-p Walsh Divided-Power Obstruction and SFT 2-Adic LTE Theorem

Standalone pure-`Init` Lean 4.37.1 formalization (zero external imports) covering:

1. **Part I (Universal SFT `k >= 3` 2-adic LTE Theorem):**
   For every integer `k >= 3` and every pair of integers `n, d` with `d > 0`,
   `(n + d)^k - n^k != 2^(k - 1) * d^k`.
   - Proves the `d | k` denominator constraint directly by induction, kills all odd `k >= 3`
     by parity (`2 | d | k`), bounds `0 < n < d` for even `k >= 4` purely algebraically across
     all signs of `n`, establishes the 2-adic Lifting the Exponent identity via exact
     `2^e * odd` factorization, and closes with `3 * k^2 < 2^(2k - 1)`.
   - Also proves the `k = 3` golden-ratio reduction `n^2 + n * d - d^2 = 0` for `d != 0`.

2. **Part II (Fixed-Characteristic-p Walsh Divided-Power Obstruction):**
   - Exact integer Chebyshev-band cutoff `uBand a = min a ((a + Nat.sqrt (4 * a)) / 2)` and
     universal first-obstruction threshold `a_p = 2 * p + 2 - r` (`r^2 <= 8p + 4 < (r + 1)^2`),
     proving `p <= uBand a_p` and `uBand (a_p - 1) < p` for every `p >= 1` (including `p = 3`
     with `a_3 = 3`, `uBand 3 = 3`).
   - Concrete commuting-nilpotent deletion algebra `B_i` (`B_i^2 = 0`, `B_i B_j = B_j B_i`),
     summed ladder `D_-`, and divided powers `D_-^{[k]}`, proving `D_-^k = k! * D_-^{[k]}`
     universally.
   - Proves `p | D_-^k` for all `k >= p`, non-vanishing `D_-^{[p]}(eTop a)(dropFirst p) = 1`
     for EVERY `a >= p` (including `a = 9, 10, 11` for `p = 3`), and that NO polynomial in `D_-`
     matches `D_-^{[p]}` or the projected exponential `E_+(D_-; uBand a)` modulo `p^e` (`e >= 1`).
   - Proves Euclid's lemma, `p | k! <-> p <= k` for prime `p`, CRT factorial non-invertibility
     mod `p^e`, Vandermonde's identity, Lucas's congruence `choose a p % p = (a / p) % p`,
     and the exact scalar trace vanishing criterion `p | choose a p <-> a % (p * p) < p`.
-/

namespace CharPWalshSftLte

/-! ## Helper arithmetic lemmas -/

private theorem int_mul_pow (a b : Int) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, int_mul_pow a b k]
    grind

private theorem int_neg_pow_even (x : Int) : ∀ h : Nat, (-x) ^ (2 * h) = x ^ (2 * h)
  | 0 => by simp
  | h + 1 => by
    have h2 : 2 * (h + 1) = 2 * h + 1 + 1 := by omega
    rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, int_neg_pow_even x h]
    grind

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hx k) hx

private theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx k) hx

private theorem int_pow_even_nonneg (x : Int) (h : Nat) : 0 ≤ x ^ (2 * h) := by
  by_cases hx : 0 ≤ x
  · exact int_pow_nonneg hx (2 * h)
  · rw [← int_neg_pow_even x h]
    exact int_pow_nonneg (by omega) (2 * h)

private theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    have h1 : a ^ k * a ≤ b ^ k * a := Int.mul_le_mul_of_nonneg_right (int_pow_le_pow ha hab k) ha
    have h2 : b ^ k * a ≤ b ^ k * b := Int.mul_le_mul_of_nonneg_left hab (int_pow_nonneg hb k)
    exact Int.le_trans h1 h2

private theorem int_ofNat_pow (a k : Nat) : ((a : Int) ^ k) = ((a ^ k : Nat) : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    rfl

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by simp
  | k + 1 => Nat.mul_pos (nat_pow_pos ha k) ha

private theorem nat_coprime_dvd_of_dvd_mul {d k m : Nat}
    (hcop : Nat.gcd d m = 1) (hdvd : d ∣ k * m) : d ∣ k := by
  have h1 : Nat.gcd (d * k) (k * m) = k * Nat.gcd d m := by
    rw [Nat.mul_comm d k, Nat.gcd_mul_left]
  rw [hcop, Nat.mul_one] at h1
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right d k) hdvd

private theorem nat_coprime_mul_right {d a b : Nat}
    (ha : Nat.gcd d a = 1) (hb : Nat.gcd d b = 1) : Nat.gcd d (a * b) = 1 := by
  have hg1 : Nat.gcd d (a * b) ∣ d := Nat.gcd_dvd_left d (a * b)
  have hg2 : Nat.gcd d (a * b) ∣ b * a := by
    rw [Nat.mul_comm b a]
    exact Nat.gcd_dvd_right d (a * b)
  have hcop_a : Nat.gcd (Nat.gcd d (a * b)) a = 1 := by
    have hdiv : Nat.gcd (Nat.gcd d (a * b)) a ∣ Nat.gcd d a :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hg1) (Nat.gcd_dvd_right _ _)
    rw [ha] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  have hgb : Nat.gcd d (a * b) ∣ b := nat_coprime_dvd_of_dvd_mul hcop_a hg2
  exact Nat.eq_one_of_dvd_one (by rw [← hb]; exact Nat.dvd_gcd hg1 hgb)

private theorem nat_coprime_pow_right {d a : Nat} (ha : Nat.gcd d a = 1) :
    ∀ k : Nat, Nat.gcd d (a ^ k) = 1
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    exact nat_coprime_mul_right (nat_coprime_pow_right ha k) ha

private theorem int_pow_mod2 (x : Int) : ∀ k : Nat, 1 ≤ k → (x ^ k) % 2 = x % 2
  | 0, hk => by omega
  | 1, _ => by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
  | k + 2, _ => by
    have ih := int_pow_mod2 x (k + 1) (by omega)
    rw [Int.pow_succ, Int.mul_emod, ih]
    have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

/-! ## Part I: Universal SFT `k >= 3` 2-adic LTE Theorem -/

/-- First-order expansion `(n + d)^k - n^k = d * (k * n^(k - 1)) + d^2 * R` for all `k >= 1`. -/
theorem diff_pow_mod_sq (n d : Int) :
    ∀ k : Nat, 1 ≤ k →
      ∃ R : Int, (n + d) ^ k - n ^ k = d * ((k : Int) * n ^ (k - 1)) + d * d * R
  | 0, hk => by omega
  | 1, _ => ⟨0, by rw [Int.pow_succ, Int.pow_zero, Int.pow_succ, Int.pow_zero]; grind⟩
  | k + 2, _ => by
    obtain ⟨R, hR⟩ := diff_pow_mod_sq n d (k + 1) (by omega)
    refine ⟨((k + 1 : Nat) : Int) * n ^ k + (n + d) * R, ?_⟩
    have hk1 : k + 1 - 1 = k := by omega
    have hk2 : k + 2 - 1 = k + 1 := by omega
    rw [hk1] at hR
    rw [hk2]
    have hstep : (n + d) ^ (k + 2) - n ^ (k + 2) =
        (n + d) * ((n + d) ^ (k + 1) - n ^ (k + 1)) + d * n ^ (k + 1) := by
      rw [Int.pow_succ, Int.pow_succ]
      grind
    rw [hstep, hR]
    have hof : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hof, Int.pow_succ]
    grind

/-- Any coprime integer solution to `(n + d)^k - n^k = 2^(k - 1) * d^k` (`k >= 2`, `d > 0`)
    satisfies `d | k`. -/
theorem sft_denom_dvd_k {k : Nat} (hk : 2 ≤ k) {n d : Int} (hd : 0 < d)
    (hcop : Nat.gcd d.natAbs n.natAbs = 1)
    (heq : (n + d) ^ k - n ^ k = (2 : Int) ^ (k - 1) * d ^ k) :
    d.natAbs ∣ k := by
  obtain ⟨R, hR⟩ := diff_pow_mod_sq n d k (by omega)
  have hdk : d ^ k = d * d * d ^ (k - 2) := by
    have hk2 : k = (k - 2) + 1 + 1 := by omega
    calc d ^ k = d ^ ((k - 2) + 1 + 1) := congrArg (d ^ ·) hk2
         _ = d ^ (k - 2) * d * d := by rw [Int.pow_succ, Int.pow_succ]
         _ = d * d * d ^ (k - 2) := by grind
  have hlin : d * ((k : Int) * n ^ (k - 1)) =
      d * (d * ((2 : Int) ^ (k - 1) * d ^ (k - 2) - R)) := by
    rw [hdk] at heq
    grind
  have hmul : (k : Int) * n ^ (k - 1) = d * ((2 : Int) ^ (k - 1) * d ^ (k - 2) - R) := by
    have hd0 : d ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hd0 hlin
  have habs : ((k : Int) * n ^ (k - 1)).natAbs =
      (d * ((2 : Int) ^ (k - 1) * d ^ (k - 2) - R)).natAbs := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at habs
  have hdvd : d.natAbs ∣ k * n.natAbs ^ (k - 1) :=
    ⟨((2 : Int) ^ (k - 1) * d ^ (k - 2) - R).natAbs, habs⟩
  exact nat_coprime_dvd_of_dvd_mul (nat_coprime_pow_right hcop (k - 1)) hdvd

/-- Parity obstruction: any integer solution to `(n + d)^k - n^k = 2^(k - 1) * d^k` (`k >= 2`)
    must have even `d`. -/
theorem sft_denom_even {k : Nat} (hk : 2 ≤ k) {n d : Int}
    (heq : (n + d) ^ k - n ^ k = (2 : Int) ^ (k - 1) * d ^ k) :
    2 ∣ d.natAbs := by
  by_cases hodd : d % 2 = 0
  · have h2 : (2 : Int) ∣ d := Int.dvd_of_emod_eq_zero hodd
    rcases h2 with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul] using this
  · have hd1 : d % 2 = 1 := by omega
    have hlhs : ((n + d) ^ k - n ^ k) % 2 = 1 := by
      rw [Int.sub_emod, int_pow_mod2 (n + d) k (by omega), int_pow_mod2 n k (by omega)]
      omega
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have hrhs : ((2 : Int) ^ (k - 1) * d ^ k) % 2 = 0 := by
      rw [hk1, Int.pow_succ]
      have hre : (2 : Int) ^ (k - 2) * 2 * d ^ k = 2 * ((2 : Int) ^ (k - 2) * d ^ k) := by grind
      rw [hre]
      omega
    rw [heq] at hlhs
    omega

/-- Lower bound `(n + d)^k - n^k >= (2^k - 1) * d^k` whenever `0 < d <= n` and `k >= 1`. -/
theorem sft_upper_region_lb {n d : Int} (hd : 0 < d) (hnd : d ≤ n) :
    ∀ k : Nat, 1 ≤ k → ((2 : Int) ^ k - 1) * d ^ k ≤ (n + d) ^ k - n ^ k
  | 0, hk => by omega
  | 1, _ => by
    rw [Int.pow_succ, Int.pow_zero, Int.pow_succ, Int.pow_zero, Int.pow_succ, Int.pow_zero,
      Int.pow_succ, Int.pow_zero]
    grind
  | k + 2, _ => by
    have ih := sft_upper_region_lb hd hnd (k + 1) (by omega)
    have hstep : (n + d) ^ (k + 2) - n ^ (k + 2) =
        (n + d) * ((n + d) ^ (k + 1) - n ^ (k + 1)) + d * n ^ (k + 1) := by
      rw [Int.pow_succ, Int.pow_succ]
      grind
    rw [hstep]
    have h2d : 2 * d ≤ n + d := by omega
    have hpos_lhs : 0 ≤ ((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1) := by
      have hp1 : (1 : Int) ≤ (2 : Int) ^ (k + 1) := by
        have := int_pow_pos (show (0 : Int) < 2 by decide) (k + 1)
        omega
      exact Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) (k + 1))
    have h1 : (2 * d) * (((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1)) ≤
        (n + d) * ((n + d) ^ (k + 1) - n ^ (k + 1)) := by
      have ha : (2 * d) * (((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1)) ≤
          (n + d) * (((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1)) :=
        Int.mul_le_mul_of_nonneg_right h2d hpos_lhs
      have hb : (n + d) * (((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1)) ≤
          (n + d) * ((n + d) ^ (k + 1) - n ^ (k + 1)) :=
        Int.mul_le_mul_of_nonneg_left ih (by omega)
      exact Int.le_trans ha hb
    have h2 : d * d ^ (k + 1) ≤ d * n ^ (k + 1) :=
      Int.mul_le_mul_of_nonneg_left (int_pow_le_pow (by omega) hnd (k + 1)) (by omega)
    have hcomb : ((2 : Int) ^ (k + 2) - 1) * d ^ (k + 2) =
        (2 * d) * (((2 : Int) ^ (k + 1) - 1) * d ^ (k + 1)) + d * d ^ (k + 1) := by
      rw [Int.pow_succ, Int.pow_succ]
      grind
    rw [hcomb]
    omega

/-- For even `k >= 2`, any solution to `(n + d)^k - n^k = 2^(k - 1) * d^k` with `d > 0`
    satisfies `0 < n < d` (eliminating both `n <= 0` and `n >= d`). -/
theorem sft_even_k_bounds {h : Nat} (hh : 1 ≤ h) {n d : Int} (hd : 0 < d)
    (heq : (n + d) ^ (2 * h) - n ^ (2 * h) = (2 : Int) ^ (2 * h - 1) * d ^ (2 * h)) :
    0 < n ∧ n < d := by
  have hdk_pos : 0 < d ^ (2 * h) := int_pow_pos hd (2 * h)
  have h2k_ge2 : (2 : Int) ≤ (2 : Int) ^ (2 * h - 1) := by
    have hk1 : 2 * h - 1 = (2 * h - 2) + 1 := by omega
    rw [hk1, Int.pow_succ]
    have hp := int_pow_pos (show (0 : Int) < 2 by decide) (2 * h - 2)
    omega
  constructor
  · by_cases hpos : 0 < n
    · exact hpos
    · by_cases hnd : n + d ≤ 0
      · have hle : (n + d) ^ (2 * h) ≤ n ^ (2 * h) := by
          rw [← int_neg_pow_even (n + d) h, ← int_neg_pow_even n h]
          exact int_pow_le_pow (by omega) (by omega) (2 * h)
        have hrhs : 0 < (2 : Int) ^ (2 * h - 1) * d ^ (2 * h) :=
          Int.mul_pos (by omega) hdk_pos
        omega
      · have hle1 : (n + d) ^ (2 * h) ≤ d ^ (2 * h) :=
          int_pow_le_pow (by omega) (by omega) (2 * h)
        have hnn : 0 ≤ n ^ (2 * h) := int_pow_even_nonneg n h
        have hrhs : 2 * d ^ (2 * h) ≤ (2 : Int) ^ (2 * h - 1) * d ^ (2 * h) :=
          Int.mul_le_mul_of_nonneg_right h2k_ge2 (by omega)
        omega
  · by_cases hlt : n < d
    · exact hlt
    · have hnd_ge : d ≤ n := by omega
      have hlb := sft_upper_region_lb hd hnd_ge (2 * h) (by omega)
      have hgt : (2 : Int) ^ (2 * h - 1) < (2 : Int) ^ (2 * h) - 1 := by
        have hk1 : 2 * h = (2 * h - 1) + 1 := by omega
        have hpow : (2 : Int) ^ (2 * h) = (2 : Int) ^ (2 * h - 1) * 2 := by
          calc (2 : Int) ^ (2 * h) = (2 : Int) ^ ((2 * h - 1) + 1) := congrArg ((2 : Int) ^ ·) hk1
               _ = (2 : Int) ^ (2 * h - 1) * 2 := Int.pow_succ _ _
        omega
      have hstrict : (2 : Int) ^ (2 * h - 1) * d ^ (2 * h) <
          ((2 : Int) ^ (2 * h) - 1) * d ^ (2 * h) := by
        have := Int.mul_pos (show 0 < ((2 : Int) ^ (2 * h) - 1) - (2 : Int) ^ (2 * h - 1) by omega) hdk_pos
        grind
      omega

/-- Exact `2^e * odd` decomposition for every positive natural number. -/
theorem exists_pow2_mul_odd : ∀ m : Nat, 0 < m → ∃ e q : Nat, q % 2 = 1 ∧ m = 2 ^ e * q := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have hlt : m / 2 < m := Nat.div_lt_self hm (by decide)
      have hpos : 0 < m / 2 := by omega
      obtain ⟨e, q, hq, heq⟩ := ih (m / 2) hlt hpos
      refine ⟨e + 1, q, hq, ?_⟩
      have hm2 : m = 2 * (m / 2) := by omega
      rw [Nat.pow_succ]
      grind

/-- Uniqueness of the 2-adic exponent in `2^e * odd` factorizations. -/
theorem pow2_mul_odd_eq_exp :
    ∀ e1 e2 q1 q2 : Nat, q1 % 2 = 1 → q2 % 2 = 1 → 2 ^ e1 * q1 = 2 ^ e2 * q2 → e1 = e2
  | 0, 0, _, _, _, _, _ => rfl
  | 0, e2 + 1, q1, q2, hq1, _, h => by
    have hmod : (2 ^ 0 * q1) % 2 = (2 ^ (e2 + 1) * q2) % 2 := congrArg (· % 2) h
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at hmod
    have h2 : (2 ^ e2 * 2 * q2) % 2 = 0 := by
      have : 2 ^ e2 * 2 * q2 = 2 * (2 ^ e2 * q2) := by grind
      rw [this, Nat.mul_mod_right]
    omega
  | e1 + 1, 0, q1, q2, _, hq2, h => by
    have hmod : (2 ^ (e1 + 1) * q1) % 2 = (2 ^ 0 * q2) % 2 := congrArg (· % 2) h
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at hmod
    have h2 : (2 ^ e1 * 2 * q1) % 2 = 0 := by
      have : 2 ^ e1 * 2 * q1 = 2 * (2 ^ e1 * q1) := by grind
      rw [this, Nat.mul_mod_right]
    omega
  | e1 + 1, e2 + 1, q1, q2, hq1, hq2, h => by
    have h' : 2 ^ e1 * q1 = 2 ^ e2 * q2 := by
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have h2 : 2 * (2 ^ e1 * q1) = 2 * (2 ^ e2 * q2) := by grind
      exact Nat.eq_of_mul_eq_mul_left (by decide) h2
    exact congrArg Nat.succ (pow2_mul_odd_eq_exp e1 e2 q1 q2 hq1 hq2 h')

private theorem odd_pow_odd (q : Nat) (hq : q % 2 = 1) : ∀ k : Nat, (q ^ k) % 2 = 1
  | 0 => by simp
  | k + 1 => by rw [Nat.pow_succ, Nat.mul_mod, odd_pow_odd q hq k, hq]

/-- Odd-exponent difference factorization: for odd `a >= b` and odd `m >= 1`,
    `a^m - b^m = (a - b) * S` with `S` odd. -/
theorem odd_pow_diff_odd_factor (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : b ≤ a) :
    ∀ m : Nat, m % 2 = 1 → ∃ S : Nat, S % 2 = 1 ∧ a ^ m - b ^ m = (a - b) * S := by
  intro m hm
  have hgeom : ∀ t : Nat, ∃ S : Nat, S % 2 = t % 2 ∧ a ^ t - b ^ t = (a - b) * S := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨S, hSmod, hSeq⟩ := ih
      refine ⟨a * S + b ^ t, ?_, ?_⟩
      · have hbt : (b ^ t) % 2 = 1 := odd_pow_odd b hb t
        rw [Nat.add_mod, Nat.mul_mod, ha, hSmod, hbt]
        omega
      · have hpow_le : b ^ t ≤ a ^ t := Nat.pow_le_pow_left hab t
        have hstep : a ^ (t + 1) - b ^ (t + 1) = a * (a ^ t - b ^ t) + (a - b) * b ^ t := by
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 : a ^ t * a = a * a ^ t := Nat.mul_comm _ _
          have h2 : b ^ t * b = b * b ^ t := Nat.mul_comm _ _
          rw [h1, h2]
          have h3 : a * (a ^ t - b ^ t) = a * a ^ t - a * b ^ t := Nat.mul_sub_left_distrib a _ _
          have h4 : (a - b) * b ^ t = a * b ^ t - b * b ^ t := Nat.mul_sub_right_distrib a b _
          have h5 : b * b ^ t ≤ a * b ^ t := Nat.mul_le_mul_right _ hab
          have h6 : a * b ^ t ≤ a * a ^ t := Nat.mul_le_mul_left _ hpow_le
          omega
        rw [hstep, hSeq]
        grind
  obtain ⟨S, hSmod, hSeq⟩ := hgeom m
  exact ⟨S, by omega, hSeq⟩

private theorem odd_sq_mod4 (x : Nat) (hx : x % 2 = 1) : (x ^ 2) % 4 = 1 := by
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases hx4 with h1 | h3
  · rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, h1]
  · rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, h3]

private theorem odd_pow_even_mod4 (x : Nat) (hx : x % 2 = 1) :
    ∀ t : Nat, (x ^ (2 * t)) % 4 = 1
  | 0 => by simp
  | t + 1 => by
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h2, Nat.pow_add, Nat.mul_mod, odd_pow_even_mod4 x hx t, odd_sq_mod4 x hx]

private theorem nat_diff_sq_factor (A B : Nat) (hle : B ≤ A) :
    A * A - B * B = (A - B) * (A + B) := by
  have h1 : B * B ≤ A * B := Nat.mul_le_mul_right B hle
  have h2 : A * B ≤ A * A := Nat.mul_le_mul_left A hle
  have h3 : (A - B) * (A + B) = A * (A + B) - B * (A + B) :=
    Nat.mul_sub_right_distrib A B (A + B)
  grind

/-- 2-adic Lifting the Exponent for power-of-two exponents `2^r` (`r >= 1`) and odd `a >= b`. -/
theorem lte_two_pow2 (a b e1 e2 q1 q2 : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : b ≤ a)
    (hq1 : q1 % 2 = 1) (hq2 : q2 % 2 = 1)
    (hsub : a - b = 2 ^ e1 * q1) (hadd : a + b = 2 ^ e2 * q2) :
    ∀ r : Nat, 1 ≤ r →
      ∃ Q : Nat, Q % 2 = 1 ∧ a ^ (2 ^ r) - b ^ (2 ^ r) = 2 ^ (e1 + e2 + r - 1) * Q
  | 0, hr => by omega
  | 1, _ => by
    refine ⟨q1 * q2, ?_, ?_⟩
    · rw [Nat.mul_mod, hq1, hq2]
    · have hsq : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
        rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
        exact nat_diff_sq_factor a b hab
      have hexp : e1 + e2 + 1 - 1 = e1 + e2 := by omega
      rw [hexp]
      calc a ^ (2 ^ 1) - b ^ (2 ^ 1) = a ^ 2 - b ^ 2 := rfl
           _ = (a - b) * (a + b) := hsq
           _ = (2 ^ e1 * q1) * (2 ^ e2 * q2) := by rw [hsub, hadd]
           _ = 2 ^ (e1 + e2) * (q1 * q2) := by rw [Nat.pow_add]; grind
  | r + 2, _ => by
    obtain ⟨Q, hQ, hih⟩ := lte_two_pow2 a b e1 e2 q1 q2 ha hb hab hq1 hq2 hsub hadd (r + 1) (by omega)
    have heven : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha4 : (a ^ (2 ^ (r + 1))) % 4 = 1 := by rw [heven]; exact odd_pow_even_mod4 a ha (2 ^ r)
    have hb4 : (b ^ (2 ^ (r + 1))) % 4 = 1 := by rw [heven]; exact odd_pow_even_mod4 b hb (2 ^ r)
    have hsum4 : (a ^ (2 ^ (r + 1)) + b ^ (2 ^ (r + 1))) % 4 = 2 := by omega
    let t := (a ^ (2 ^ (r + 1)) + b ^ (2 ^ (r + 1))) / 2
    have ht_odd : t % 2 = 1 := by omega
    have hsum_eq : a ^ (2 ^ (r + 1)) + b ^ (2 ^ (r + 1)) = 2 * t := by omega
    have hdiff_sq : a ^ (2 ^ (r + 2)) - b ^ (2 ^ (r + 2)) =
        (a ^ (2 ^ (r + 1)) - b ^ (2 ^ (r + 1))) * (a ^ (2 ^ (r + 1)) + b ^ (2 ^ (r + 1))) := by
      have hexp : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
      calc a ^ (2 ^ (r + 2)) - b ^ (2 ^ (r + 2))
          = a ^ (2 ^ (r + 1) + 2 ^ (r + 1)) - b ^ (2 ^ (r + 1) + 2 ^ (r + 1)) := by rw [hexp]
        _ = a ^ (2 ^ (r + 1)) * a ^ (2 ^ (r + 1)) - b ^ (2 ^ (r + 1)) * b ^ (2 ^ (r + 1)) := by
            rw [Nat.pow_add a (2 ^ (r + 1)), Nat.pow_add b (2 ^ (r + 1))]
        _ = (a ^ (2 ^ (r + 1)) - b ^ (2 ^ (r + 1))) * (a ^ (2 ^ (r + 1)) + b ^ (2 ^ (r + 1))) :=
            nat_diff_sq_factor (a ^ (2 ^ (r + 1))) (b ^ (2 ^ (r + 1))) (Nat.pow_le_pow_left hab _)
    refine ⟨Q * t, ?_, ?_⟩
    · rw [Nat.mul_mod, hQ, ht_odd]
    · rw [hdiff_sq, hih, hsum_eq]
      have hexp2 : e1 + e2 + (r + 2) - 1 = (e1 + e2 + (r + 1) - 1) + 1 := by omega
      rw [hexp2, Nat.pow_succ]
      grind

/-- Full 2-adic Lifting the Exponent for odd `a >= b` and even `k = 2^r * m` (`r >= 1`, `m` odd). -/
theorem lte_two_even (a b e1 e2 q1 q2 r m : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : b ≤ a)
    (hq1 : q1 % 2 = 1) (hq2 : q2 % 2 = 1)
    (hsub : a - b = 2 ^ e1 * q1) (hadd : a + b = 2 ^ e2 * q2)
    (hr : 1 ≤ r) (hm : m % 2 = 1) :
    ∃ Q : Nat, Q % 2 = 1 ∧ a ^ (2 ^ r * m) - b ^ (2 ^ r * m) = 2 ^ (e1 + e2 + r - 1) * Q := by
  obtain ⟨Q0, hQ0, h2r⟩ := lte_two_pow2 a b e1 e2 q1 q2 ha hb hab hq1 hq2 hsub hadd r hr
  have hr_eq : r = (r - 1) + 1 := by omega
  have heven : 2 ^ r = 2 * 2 ^ (r - 1) := by
    calc 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) hr_eq
         _ = 2 ^ (r - 1) * 2 := Nat.pow_succ _ _
         _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have ha2r : (a ^ (2 ^ r)) % 2 = 1 := by
    have h4 := odd_pow_even_mod4 a ha (2 ^ (r - 1))
    rw [← heven] at h4
    omega
  have hb2r : (b ^ (2 ^ r)) % 2 = 1 := by
    have h4 := odd_pow_even_mod4 b hb (2 ^ (r - 1))
    rw [← heven] at h4
    omega
  have hle2r : b ^ (2 ^ r) ≤ a ^ (2 ^ r) := Nat.pow_le_pow_left hab (2 ^ r)
  obtain ⟨S, hS, hm_eq⟩ := odd_pow_diff_odd_factor (a ^ (2 ^ r)) (b ^ (2 ^ r)) ha2r hb2r hle2r m hm
  refine ⟨Q0 * S, ?_, ?_⟩
  · rw [Nat.mul_mod, hQ0, hS]
  · rw [Nat.pow_mul, Nat.pow_mul, hm_eq, h2r, Nat.mul_assoc]

/-- Exponential beats quadratic: `3 * k^2 < 2^(2k - 1)` for all `k >= 4`. -/
theorem pow2_two_k_sub_one_gt_three_sq : ∀ k : Nat, 4 ≤ k → 3 * k * k < 2 ^ (2 * k - 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := pow2_two_k_sub_one_gt_three_sq (k + 4) (by omega)
    have hexp : 2 * (k + 5) - 1 = (2 * (k + 4) - 1) + 2 := by omega
    rw [hexp, Nat.pow_add]
    grind

/-- **Main SFT Theorem (Universal, all `k >= 3`, all `n, d : Int` with `d > 0`):**
    The equation `(y + 1)^k - y^k = 2^(k - 1)` has no rational solution for any `k >= 3`. -/
theorem sft_no_rational_solution (k : Nat) (hk : 3 ≤ k) (n d : Int) (hd : 0 < d) :
    (n + d) ^ k - n ^ k ≠ (2 : Int) ^ (k - 1) * d ^ k := by
  intro heq
  -- Step 1: Reduce `(n, d)` by `g = gcd(|d|, |n|) > 0` to coprime `(n', d')` with `d' > 0`.
  let g : Nat := Nat.gcd d.natAbs n.natAbs
  have hd_nat_pos : 0 < d.natAbs := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n.natAbs hd_nat_pos
  have hg_dvd_d : (g : Int) ∣ d := by
    have h1 : g ∣ d.natAbs := Nat.gcd_dvd_left d.natAbs n.natAbs
    rcases h1 with ⟨q, hq⟩
    refine ⟨(q : Int), ?_⟩
    have hcast : (d.natAbs : Int) = (g : Int) * (q : Int) := by
      rw [hq]; rfl
    omega
  have hg_dvd_n : (g : Int) ∣ n := by
    have h1 : g ∣ n.natAbs := Nat.gcd_dvd_right d.natAbs n.natAbs
    rcases h1 with ⟨q, hq⟩
    have hcast : (n.natAbs : Int) = (g : Int) * (q : Int) := by
      rw [hq]; rfl
    by_cases hn : 0 ≤ n
    · refine ⟨(q : Int), ?_⟩; omega
    · refine ⟨-((q : Int)), ?_⟩
      have hneg : n = -((n.natAbs : Int)) := by omega
      rw [hneg, hcast]
      grind
  rcases hg_dvd_d with ⟨d', hd'⟩
  rcases hg_dvd_n with ⟨n', hn'⟩
  have hd'_pos : 0 < d' := by
    by_cases hpos : 0 < d'
    · exact hpos
    · have hmul : (g : Int) * d' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hcop : Nat.gcd d'.natAbs n'.natAbs = 1 := by
    have hd_abs : d.natAbs = g * d'.natAbs := by
      have := congrArg Int.natAbs hd'
      simpa [Int.natAbs_mul] using this
    have hn_abs : n.natAbs = g * n'.natAbs := by
      have := congrArg Int.natAbs hn'
      simpa [Int.natAbs_mul] using this
    have hg_eq : g = g * Nat.gcd d'.natAbs n'.natAbs := by
      calc g = Nat.gcd d.natAbs n.natAbs := rfl
           _ = Nat.gcd (g * d'.natAbs) (g * n'.natAbs) := by rw [hd_abs, hn_abs]
           _ = g * Nat.gcd d'.natAbs n'.natAbs := Nat.gcd_mul_left g _ _
    have h1 : g * 1 = g * Nat.gcd d'.natAbs n'.natAbs := by omega
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  have heq' : (n' + d') ^ k - n' ^ k = (2 : Int) ^ (k - 1) * d' ^ k := by
    have hgk_pos : (0 : Int) < (g : Int) ^ k := int_pow_pos (by omega) k
    have hgk_ne : (g : Int) ^ k ≠ 0 := by omega
    have hscaled : (g : Int) ^ k * ((n' + d') ^ k - n' ^ k) =
        (g : Int) ^ k * ((2 : Int) ^ (k - 1) * d' ^ k) := by
      have h1 : (g : Int) * n' + (g : Int) * d' = (g : Int) * (n' + d') := by grind
      rw [hd', hn'] at heq
      rw [h1, int_mul_pow, int_mul_pow, int_mul_pow] at heq
      grind
    exact Int.eq_of_mul_eq_mul_left hgk_ne hscaled
  -- Step 2: Parity + RRT force `2 | d' | k`, killing all odd `k >= 3`.
  have hd_dvd_k : d'.natAbs ∣ k := sft_denom_dvd_k (by omega) hd'_pos hcop heq'
  have h2_dvd_d : 2 ∣ d'.natAbs := sft_denom_even (by omega) heq'
  have h2_dvd_k : 2 ∣ k := Nat.dvd_trans h2_dvd_d hd_dvd_k
  -- Step 3: Even `k >= 4`: force `0 < n' < d'` and apply 2-adic LTE.
  rcases h2_dvd_k with ⟨h, hh_eq⟩
  have heq_h : (n' + d') ^ (2 * h) - n' ^ (2 * h) = (2 : Int) ^ (2 * h - 1) * d' ^ (2 * h) := by
    rw [← hh_eq]; exact heq'
  obtain ⟨hn'_pos, hn'_lt⟩ := sft_even_k_bounds (by omega) hd'_pos heq_h
  -- Transfer to `Nat` variables `u = n'.natAbs`, `v = d'.natAbs`.
  let u : Nat := n'.natAbs
  let v : Nat := d'.natAbs
  have hv_pos : 0 < v := by omega
  have hu_odd : u % 2 = 1 := by
    by_cases hodd : u % 2 = 1
    · exact hodd
    · have h2u : 2 ∣ u := by omega
      have h2g : 2 ∣ Nat.gcd v u := Nat.dvd_gcd h2_dvd_d h2u
      rw [hcop] at h2g
      omega
  have hv_even : v % 2 = 0 := by
    rcases h2_dvd_d with ⟨t, ht⟩
    omega
  have hnat_eq : (u + v) ^ k - u ^ k = 2 ^ (k - 1) * v ^ k := by
    have hn_cast : n' = (u : Int) := by omega
    have hd_cast : d' = (v : Int) := by omega
    rw [hn_cast, hd_cast] at heq'
    have hcast : (((u + v) ^ k : Nat) : Int) - ((u ^ k : Nat) : Int) =
        ((2 ^ (k - 1) * v ^ k : Nat) : Int) := by
      have h1 : (u : Int) + (v : Int) = ((u + v : Nat) : Int) := rfl
      rw [h1, int_ofNat_pow, int_ofNat_pow, int_ofNat_pow] at heq'
      have h2 : (2 : Int) ^ (k - 1) = ((2 ^ (k - 1) : Nat) : Int) := int_ofNat_pow 2 (k - 1)
      rw [h2] at heq'
      exact heq'
    have hle : u ^ k ≤ (u + v) ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  -- Exact `2^e * odd` decompositions of `k`, `v`, and `2*u + v`.
  obtain ⟨r, m, hm_odd, hk_fac⟩ := exists_pow2_mul_odd k (by omega)
  have hr_ge1 : 1 ≤ r := by
    by_cases hr1 : 1 ≤ r
    · exact hr1
    · have hr_eq : r = 0 := by omega
      rw [hr_eq, Nat.pow_zero, Nat.one_mul] at hk_fac
      omega
  obtain ⟨ev, qv, hqv_odd, hv_fac⟩ := exists_pow2_mul_odd v hv_pos
  have hev_ge1 : 1 ≤ ev := by
    by_cases hev1 : 1 ≤ ev
    · exact hev1
    · have hev_eq : ev = 0 := by omega
      rw [hev_eq, Nat.pow_zero, Nat.one_mul] at hv_fac
      omega
  obtain ⟨es, qs, hqs_odd, hs_fac⟩ := exists_pow2_mul_odd (2 * u + v) (by omega)
  have hsub : (u + v) - u = 2 ^ ev * qv := by omega
  have hadd : (u + v) + u = 2 ^ es * qs := by omega
  have huv_odd : (u + v) % 2 = 1 := by omega
  obtain ⟨Q, hQ_odd, hlte⟩ :=
    lte_two_even (u + v) u ev es qv qs r m huv_odd hu_odd (by omega) hqv_odd hqs_odd
      hsub hadd hr_ge1 hm_odd
  rw [← hk_fac, hnat_eq] at hlte
  -- Compare 2-adic exponents of LHS and RHS.
  have hrhs_fac : 2 ^ (k - 1) * v ^ k = 2 ^ (k - 1 + k * ev) * qv ^ k := by
    rw [hv_fac, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    have hcomm : ev * k = k * ev := Nat.mul_comm ev k
    rw [hcomm]
  rw [hrhs_fac] at hlte
  have hexp_eq : k - 1 + k * ev = ev + es + r - 1 :=
    pow2_mul_odd_eq_exp (k - 1 + k * ev) (ev + es + r - 1) (qv ^ k) Q
      (odd_pow_odd qv hqv_odd k) hQ_odd hlte
  have hsum_ge : 2 * k - 1 ≤ es + r := by
    have hsub_ev : k - 1 ≤ (k - 1) * ev := by
      calc k - 1 = (k - 1) * 1 := (Nat.mul_one _).symm
           _ ≤ (k - 1) * ev := Nat.mul_le_mul_left _ hev_ge1
    have hmul_sub : k * ev = (k - 1) * ev + ev := by
      have hk1 : k = (k - 1) + 1 := by omega
      calc k * ev = ((k - 1) + 1) * ev := congrArg (· * ev) hk1
           _ = (k - 1) * ev + 1 * ev := Nat.add_mul _ _ _
           _ = (k - 1) * ev + ev := by rw [Nat.one_mul]
    omega
  -- Size contradiction: `2^(2k - 1) <= 2^es * 2^r < 3 * k^2`.
  have h2es_lt : 2 ^ es < 3 * k := by
    have hqs_pos : 1 ≤ qs := by omega
    have hle1 : 2 ^ es ≤ 2 * u + v := by
      calc 2 ^ es = 2 ^ es * 1 := (Nat.mul_one _).symm
           _ ≤ 2 ^ es * qs := Nat.mul_le_mul_left _ hqs_pos
           _ = 2 * u + v := hs_fac.symm
    have hv_le_k : v ≤ k := Nat.le_of_dvd (by omega) hd_dvd_k
    omega
  have h2r_le : 2 ^ r ≤ k := by
    have hm_pos : 1 ≤ m := by omega
    calc 2 ^ r = 2 ^ r * 1 := (Nat.mul_one _).symm
         _ ≤ 2 ^ r * m := Nat.mul_le_mul_left _ hm_pos
         _ = k := hk_fac.symm
  have hpow_le : 2 ^ (2 * k - 1) ≤ 2 ^ (es + r) :=
    Nat.pow_le_pow_right (by decide) hsum_ge
  have hprod_lt : 2 ^ (es + r) < 3 * k * k := by
    rw [Nat.pow_add]
    have h2r_pos : 0 < 2 ^ r := nat_pow_pos (by decide) r
    have h1 : 2 ^ es * 2 ^ r < (3 * k) * 2 ^ r := Nat.mul_lt_mul_of_pos_right h2es_lt h2r_pos
    have h2 : (3 * k) * 2 ^ r ≤ (3 * k) * k := Nat.mul_le_mul_left (3 * k) h2r_le
    omega
  have hgt : 3 * k * k < 2 ^ (2 * k - 1) := pow2_two_k_sub_one_gt_three_sq k (by omega)
  omega

/-- Exact `k = 3` golden-ratio reduction: for `d != 0`,
    `(n + d)^3 - n^3 = 4 * d^3 <-> n^2 + n * d - d^2 = 0`. -/
theorem sft_k3_golden_reduction (n d : Int) (hd : d ≠ 0) :
    (n + d) ^ 3 - n ^ 3 = 4 * d ^ 3 ↔ n ^ 2 + n * d - d ^ 2 = 0 := by
  have hfac : (n + d) ^ 3 - n ^ 3 - 4 * d ^ 3 = (3 * d) * (n ^ 2 + n * d - d ^ 2) := by
    simp only [Int.pow_succ, Int.pow_zero]
    grind
  constructor
  · intro h
    have h0 : (3 * d) * (n ^ 2 + n * d - d ^ 2) = (3 * d) * 0 := by omega
    have h3d : 3 * d ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left h3d h0
  · intro h
    rw [h, Int.mul_zero] at hfac
    omega

/-- Irrationality of the golden ratio root `phi^{-1}` as a direct corollary of `sft_no_rational_solution`. -/
theorem sft_k3_golden_no_rational (n d : Int) (hd : 0 < d) :
    n ^ 2 + n * d - d ^ 2 ≠ 0 := by
  intro h
  have h3 := (sft_k3_golden_reduction n d (by omega)).mpr h
  exact sft_no_rational_solution 3 (by decide) n d hd h3

/-! ## Part II: Fixed-Characteristic-p Walsh Divided-Power Obstruction -/

/-- Exact integer Chebyshev band upper bound `u(a) = min(a, floor(a / 2 + sqrt(a)))`
    computed without floating point via `floor(a / 2 + sqrt(a)) = (a + isqrt(4 * a)) / 2`. -/
def uBand (a : Nat) : Nat :=
  min a ((a + Nat.sqrt (4 * a)) / 2)

/-- Exact polynomial characterization of `p <= uBand a`. -/
theorem uBand_ge_iff (a p : Nat) :
    p ≤ uBand a ↔ p ≤ a ∧ (2 * p ≤ a ∨ (2 * p - a) ^ 2 ≤ 4 * a) := by
  unfold uBand
  have hs1 : Nat.sqrt (4 * a) * Nat.sqrt (4 * a) ≤ 4 * a := Nat.sqrt_le (4 * a)
  have hs2 : 4 * a < (Nat.sqrt (4 * a) + 1) * (Nat.sqrt (4 * a) + 1) := Nat.lt_succ_sqrt (4 * a)
  let s := Nat.sqrt (4 * a)
  have hs1' : s * s ≤ 4 * a := hs1
  have hs2' : 4 * a < (s + 1) * (s + 1) := hs2
  constructor
  · intro h
    have ha : p ≤ a := Nat.le_trans h (Nat.min_le_left _ _)
    have hb : p ≤ (a + s) / 2 := Nat.le_trans h (Nat.min_le_right _ _)
    refine ⟨ha, ?_⟩
    by_cases h2p : 2 * p ≤ a
    · exact Or.inl h2p
    · right
      have hle : 2 * p - a ≤ s := by omega
      have hsq : (2 * p - a) * (2 * p - a) ≤ s * s := Nat.mul_le_mul hle hle
      rw [Nat.pow_succ, Nat.pow_one]
      omega
  · rintro ⟨ha, hcase⟩
    have hb : p ≤ (a + s) / 2 := by
      rcases hcase with h2p | hsq
      · omega
      · by_cases h2p : 2 * p ≤ a
        · omega
        · have hle : 2 * p - a ≤ s := by
            by_cases hle' : 2 * p - a ≤ s
            · exact hle'
            · have hge : s + 1 ≤ 2 * p - a := by omega
              have hmul : (s + 1) * (s + 1) ≤ (2 * p - a) * (2 * p - a) := Nat.mul_le_mul hge hge
              rw [Nat.pow_succ, Nat.pow_one] at hsq
              omega
          omega
    exact Nat.le_min.mpr ⟨ha, hb⟩

/-- **Universal Exact First-Obstruction Width `a_p = 2p + 2 - isqrt(8p + 4)`:**
    For EVERY `p >= 1` and `r = isqrt(8p + 4)` (`r^2 <= 8p + 4 < (r + 1)^2`),
    the exact threshold `a_p = 2 * p + 2 - r` satisfies `p <= uBand a_p` AND `uBand (a_p - 1) < p`.
    (Includes `p = 3`, where `a_3 = 3`, `uBand 3 = 3`, `uBand 2 = 2`.) -/
theorem first_obstruction_threshold_exact (p r : Nat) (hp : 1 ≤ p)
    (hr1 : r * r ≤ 8 * p + 4) (hr2 : 8 * p + 4 < (r + 1) * (r + 1)) :
    let a_p := 2 * p + 2 - r
    p ≤ uBand a_p ∧ uBand (a_p - 1) < p := by
  intro a_p
  have hr_ge3 : 3 ≤ r := by
    by_cases h3 : 3 ≤ r
    · exact h3
    · have hle : r + 1 ≤ 3 := by omega
      have : (r + 1) * (r + 1) ≤ 9 := Nat.mul_le_mul hle hle
      omega
  have hr_le_p2 : r ≤ p + 2 := by
    by_cases hp4 : 4 ≤ p
    · by_cases hle : r ≤ p + 2
      · exact hle
      · have hge : p + 3 ≤ r := by omega
        have hsq : (p + 3) * (p + 3) ≤ r * r := Nat.mul_le_mul hge hge
        have hexp_p : (p + 3) * (p + 3) = p * p + 6 * p + 9 := by grind
        have hpp : 2 * p ≤ p * p := by
          calc 2 * p ≤ 4 * p := by omega
               _ ≤ p * p := Nat.mul_le_mul_right p hp4
        omega
    · have hp123 : p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases hp123 with rfl | rfl | rfl
      · by_cases hle : r ≤ 3
        · exact hle
        · have hge : 4 ≤ r := by omega
          have := Nat.mul_le_mul hge hge
          omega
      · by_cases hle : r ≤ 4
        · exact hle
        · have hge : 5 ≤ r := by omega
          have := Nat.mul_le_mul hge hge
          omega
      · by_cases hle : r ≤ 5
        · exact hle
        · have hge : 6 ≤ r := by omega
          have := Nat.mul_le_mul hge hge
          omega
  constructor
  · rw [uBand_ge_iff]
    refine ⟨by omega, Or.inr ?_⟩
    have hdiff : 2 * p - a_p = r - 2 := by omega
    rw [hdiff, Nat.pow_succ, Nat.pow_one]
    have h4ap : 4 * a_p = 8 * p + 8 - 4 * r := by omega
    have hr2sq : (r - 2) * (r - 2) + 4 * r = r * r + 4 := by
      have hr_s : r = (r - 2) + 2 := by omega
      have hsq : r * r = ((r - 2) + 2) * ((r - 2) + 2) := by rw [← hr_s]
      grind
    omega
  · by_cases hlt : uBand (a_p - 1) < p
    · exact hlt
    · have hge' : p ≤ uBand (a_p - 1) := by omega
      rw [uBand_ge_iff] at hge'
      rcases hge' with ⟨hpa, hcase⟩
      rcases hcase with h2p | hsq
      · omega
      · have hdiff : 2 * p - (a_p - 1) = r - 1 := by omega
        rw [hdiff, Nat.pow_succ, Nat.pow_one] at hsq
        have h4ap : 4 * (a_p - 1) = 8 * p + 4 - 4 * r := by omega
        have hr1sq : (r - 1) * (r - 1) + 4 * r = (r + 1) * (r + 1) := by
          have hr_s : r = (r - 1) + 1 := by omega
          have hsq1 : (r + 1) * (r + 1) = ((r - 1) + 2) * ((r - 1) + 2) := by
            have : r + 1 = (r - 1) + 2 := by omega
            rw [this]
          grind
        omega

private theorem uBand_eq_of_poly (a m : Nat)
    (h1 : m ≤ a ∧ (2 * m ≤ a ∨ (2 * m - a) ^ 2 ≤ 4 * a))
    (h2 : ¬ (m + 1 ≤ a ∧ (2 * (m + 1) ≤ a ∨ (2 * (m + 1) - a) ^ 2 ≤ 4 * a))) :
    uBand a = m := by
  have hge : m ≤ uBand a := (uBand_ge_iff a m).mpr h1
  have hlt : ¬ (m + 1 ≤ uBand a) := fun h => h2 ((uBand_ge_iff a (m + 1)).mp h)
  omega

/-- Concrete prime thresholds including `p = 3` (`a_3 = 3`, `u(3) = 3`), `p = 5`, `p = 7`,
    `p = 11` (`a_11 = 15`), and the byte-prime cutoff `p = 251` (`a_251 = 460`). -/
theorem obstruction_thresholds_concrete :
    (uBand 2 = 2 ∧ uBand 3 = 3) ∧
    (uBand 5 = 4 ∧ uBand 6 = 5) ∧
    (uBand 8 = 6 ∧ uBand 9 = 7) ∧
    (uBand 14 = 10 ∧ uBand 15 = 11) ∧
    (uBand 459 = 250 ∧ uBand 460 = 251) := by
  refine ⟨⟨uBand_eq_of_poly 2 2 (by decide) (by decide),
           uBand_eq_of_poly 3 3 (by decide) (by decide)⟩,
          ⟨uBand_eq_of_poly 5 4 (by decide) (by decide),
           uBand_eq_of_poly 6 5 (by decide) (by decide)⟩,
          ⟨uBand_eq_of_poly 8 6 (by decide) (by decide),
           uBand_eq_of_poly 9 7 (by decide) (by decide)⟩,
          ⟨uBand_eq_of_poly 14 10 (by decide) (by decide),
           uBand_eq_of_poly 15 11 (by decide) (by decide)⟩,
          ⟨uBand_eq_of_poly 459 250 (by decide) (by decide),
           uBand_eq_of_poly 460 251 (by decide) (by decide)⟩⟩

/-! ### Concrete commuting-nilpotent deletion algebra `B_i`, `D_-`, and `D_-^{[k]}` -/

/-- Single-bit deletion operator `B_i` acting on integer-valued functions on subsets `Nat -> Bool`. -/
def delOp (i : Nat) (v : (Nat → Bool) → Int) (t : Nat → Bool) : Int :=
  if t i then 0 else v (fun j => if j = i then true else t j)

/-- Nilpotence `B_i^2 = 0` on every vector and subset. -/
theorem delOp_sq_zero (i : Nat) (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    delOp i (delOp i v) t = 0 := by
  unfold delOp
  by_cases h : t i = true
  · simp [h]
  · simp [h]

/-- Commutativity `B_i B_j = B_j B_i` for all `i, j`. -/
theorem delOp_comm (i j : Nat) (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    delOp i (delOp j v) t = delOp j (delOp i v) t := by
  by_cases hij : i = j
  · subst hij; rfl
  · unfold delOp
    have hji : j ≠ i := Ne.symm hij
    by_cases hi : t i = true <;> by_cases hj : t j = true
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, hij, hji, ↓reduceIte, Bool.false_eq_true]
      congr 1
      funext x
      by_cases hxi : x = i <;> by_cases hxj : x = j
      · subst hxi; exact absurd hxj hij
      · simp [hxi]
      · simp [hxj]
      · simp [hxi, hxj]

private theorem delOp_zero (i : Nat) (t : Nat → Bool) :
    delOp i (fun _ => 0) t = 0 := by
  unfold delOp
  split <;> rfl

private theorem delOp_add (i : Nat) (u v : (Nat → Bool) → Int) (t : Nat → Bool) :
    delOp i (fun s => u s + v s) t = delOp i u t + delOp i v t := by
  unfold delOp
  split <;> simp

private theorem delOp_smul (i : Nat) (c : Int) (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    delOp i (fun s => c * v s) t = c * delOp i v t := by
  unfold delOp
  split <;> simp

/-- Summed deletion ladder `D_-(a) = sum_{i < a} B_i`. -/
def dminusOp : Nat → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | 0, _, _ => 0
  | a + 1, v, t => dminusOp a v t + delOp a v t

/-- Divided power `D_-^{[k]}(a) = sum_{i_1 < ... < i_k < a} B_{i_1} ... B_{i_k}`. -/
def divPowOp : Nat → Nat → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | _, 0, v, t => v t
  | 0, _ + 1, _, _ => 0
  | a + 1, k + 1, v, t => divPowOp a (k + 1) v t + delOp a (divPowOp a k v) t

/-- Ordinary `k`-th power `D_-(a)^k`. -/
def dminusPow (a : Nat) : Nat → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | 0, v, t => v t
  | k + 1, v, t => dminusOp a (dminusPow a k v) t

/-- Factorial `k!`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

private theorem dminusOp_add (a : Nat) (u v : (Nat → Bool) → Int) (t : Nat → Bool) :
    dminusOp a (fun s => u s + v s) t = dminusOp a u t + dminusOp a v t := by
  induction a with
  | zero => simp [dminusOp]
  | succ a ih =>
    simp only [dminusOp, ih, delOp_add]
    grind

private theorem dminusOp_smul (a : Nat) (c : Int) (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    dminusOp a (fun s => c * v s) t = c * dminusOp a v t := by
  induction a with
  | zero => simp [dminusOp]
  | succ a ih =>
    simp only [dminusOp, ih, delOp_smul]
    grind

private theorem dminusOp_delOp_comm (a j : Nat) (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    dminusOp a (delOp j v) t = delOp j (dminusOp a v) t := by
  induction a with
  | zero =>
    change 0 = delOp j (fun _ => 0) t
    rw [delOp_zero]
  | succ a ih =>
    simp only [dminusOp]
    rw [ih, delOp_comm a j, delOp_add]

private theorem dminusPow_succ_width_succ (a : Nat) :
    ∀ k : Nat, ∀ v : (Nat → Bool) → Int, ∀ t : Nat → Bool,
      dminusPow (a + 1) (k + 1) v t =
        dminusPow a (k + 1) v t + ((k + 1 : Nat) : Int) * delOp a (dminusPow a k v) t
  | 0, v, t => by
    change dminusOp a v t + delOp a v t = dminusOp a v t + 1 * delOp a v t
    grind
  | k + 1, v, t => by
    have ih : dminusPow (a + 1) (k + 1) v = fun s =>
        dminusPow a (k + 1) v s + ((k + 1 : Nat) : Int) * delOp a (dminusPow a k v) s := by
      funext s
      exact dminusPow_succ_width_succ a k v s
    change dminusOp a (dminusPow (a + 1) (k + 1) v) t +
        delOp a (dminusPow (a + 1) (k + 1) v) t = _
    rw [ih, dminusOp_add, delOp_add, dminusOp_smul, dminusOp_delOp_comm,
      delOp_smul, delOp_sq_zero]
    change dminusPow a (k + 2) v t + ((k + 1 : Nat) : Int) * delOp a (dminusPow a (k + 1) v) t +
        (delOp a (dminusPow a (k + 1) v) t + ((k + 1 : Nat) : Int) * 0) =
      dminusPow a (k + 2) v t + ((k + 2 : Nat) : Int) * delOp a (dminusPow a (k + 1) v) t
    have hof : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hof]
    grind

/-- **Universal Integral Operator Identity:** `D_-(a)^k = k! * D_-^{[k]}(a)` for all `a, k`. -/
theorem dminus_pow_eq_fact_mul_divpow :
    ∀ a k : Nat, ∀ v : (Nat → Bool) → Int, ∀ t : Nat → Bool,
      dminusPow a k v t = ((fact k : Nat) : Int) * divPowOp a k v t
  | 0, 0, v, t => by simp [dminusPow, divPowOp, fact]
  | 0, k + 1, v, t => by simp [dminusPow, dminusOp, divPowOp]
  | a + 1, 0, v, t => by simp [dminusPow, divPowOp, fact]
  | a + 1, k + 1, v, t => by
    rw [dminusPow_succ_width_succ a k v t]
    have ih1 := dminus_pow_eq_fact_mul_divpow a (k + 1) v t
    have ih2 : dminusPow a k v = fun s => ((fact k : Nat) : Int) * divPowOp a k v s := by
      funext s; exact dminus_pow_eq_fact_mul_divpow a k v s
    rw [ih1, ih2, delOp_smul]
    simp only [divPowOp, fact]
    have hmul : (((k + 1) * fact k : Nat) : Int) = ((k + 1 : Nat) : Int) * ((fact k : Nat) : Int) := rfl
    rw [hmul]
    grind

/-- Divisibility `m | k!` whenever `1 <= m <= k`. -/
theorem dvd_fact_of_le {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) : m ∣ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : m = k + 1
    · subst heq
      exact ⟨fact k, rfl⟩
    · exact Nat.dvd_trans (ih (by omega)) ⟨k + 1, by rw [fact, Nat.mul_comm]⟩

/-- **Characteristic-p Nilpotence of `D_-^k`:** for all `p >= 1` and `k >= p`,
    `p` divides every entry of `D_-(a)^k v`. -/
theorem dminus_pow_dvd_mod (p a k : Nat) (hp : 1 ≤ p) (hpk : p ≤ k)
    (v : (Nat → Bool) → Int) (t : Nat → Bool) :
    (p : Int) ∣ dminusPow a k v t := by
  rw [dminus_pow_eq_fact_mul_divpow]
  obtain ⟨q, hq⟩ := dvd_fact_of_le hp hpk
  refine ⟨(q : Int) * divPowOp a k v t, ?_⟩
  have hcast : ((fact k : Nat) : Int) = (p : Int) * (q : Int) := by rw [hq]; rfl
  rw [hcast]
  grind

/-! ### Exact non-vanishing witness for `D_-^{[p]}` at EVERY `a >= p` -/

/-- Decidable check that `s j = true` for all `j < a`. -/
def allTrueBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | a + 1, s => s a && allTrueBelow a s

/-- Indicator vector of the top subset `{0, ..., a - 1}`. -/
def eTop (a : Nat) (s : Nat → Bool) : Int :=
  if allTrueBelow a s then 1 else 0

/-- Target subset obtained from `{0, ..., a - 1}` by removing `{0, ..., p - 1}`. -/
def dropFirst (p : Nat) (j : Nat) : Bool :=
  decide (p ≤ j)

/-- Count of `false` entries of `s` below `a`. -/
def falseCountBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | a + 1, s => (if s a then 0 else 1) + falseCountBelow a s

private theorem allTrueBelow_eq_iff (a : Nat) (s : Nat → Bool) :
    allTrueBelow a s = true ↔ falseCountBelow a s = 0 := by
  induction a with
  | zero => simp [allTrueBelow, falseCountBelow]
  | succ a ih =>
    simp only [allTrueBelow, falseCountBelow, Bool.and_eq_true]
    cases hs : s a <;> simp [ih]

private theorem falseCountBelow_congr (a : Nat) (s1 s2 : Nat → Bool)
    (h : ∀ j, j < a → s1 j = s2 j) :
    falseCountBelow a s1 = falseCountBelow a s2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [falseCountBelow]
    rw [h a (Nat.lt_succ_self a), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem falseCountBelow_dropFirst (a p : Nat) (hpa : p ≤ a) :
    falseCountBelow a (dropFirst p) = p := by
  induction a with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; rfl
  | succ a ih =>
    by_cases hpa' : p ≤ a
    · simp only [falseCountBelow, dropFirst, decide_eq_true hpa', ↓reduceIte, Nat.zero_add]
      exact ih hpa'
    · have hp_eq : p = a + 1 := by omega
      subst hp_eq
      have hsub : ∀ b, b ≤ a + 1 → falseCountBelow b (dropFirst (a + 1)) = b := by
        intro b hb
        induction b with
        | zero => rfl
        | succ b ihb =>
          simp only [falseCountBelow, dropFirst]
          have hnot : ¬ (a + 1 ≤ b) := by omega
          simp [hnot, ihb (by omega)]
          omega
      exact hsub (a + 1) (Nat.le_refl _)

private theorem divPowOp_congr_below (a : Nat) :
    ∀ k : Nat, ∀ v1 v2 : (Nat → Bool) → Int, ∀ t : Nat → Bool,
      (∀ s : Nat → Bool, (∀ j, a ≤ j → s j = t j) → v1 s = v2 s) →
      divPowOp a k v1 t = divPowOp a k v2 t
  | 0, v1, v2, t, hv => by
    simp only [divPowOp]
    exact hv t (fun _ _ => rfl)
  | k + 1, v1, v2, t, hv => by
    cases a with
    | zero => rfl
    | succ a =>
      simp only [divPowOp]
      have h1 := divPowOp_congr_below a (k + 1) v1 v2 t
        (fun s hs => hv s (fun j hj => hs j (by omega)))
      have h2 : delOp a (divPowOp a k v1) t = delOp a (divPowOp a k v2) t := by
        unfold delOp
        by_cases hta : t a = true
        · simp [hta]
        · simp only [hta, ↓reduceIte, Bool.false_eq_true]
          exact divPowOp_congr_below a k v1 v2 (fun j => if j = a then true else t j)
            (fun s hs => hv s (fun j hj => by
              have hne : j ≠ a := by omega
              simpa [hne] using hs j (by omega)))
      rw [h1, h2]

private theorem divPowOp_zero_of_const_zero (a : Nat) :
    ∀ k : Nat, ∀ t : Nat → Bool, divPowOp a k (fun _ => 0) t = 0
  | 0, _ => by simp [divPowOp]
  | k + 1, t => by
    cases a with
    | zero => rfl
    | succ a =>
      simp only [divPowOp]
      rw [divPowOp_zero_of_const_zero a (k + 1) t]
      have hfun : divPowOp a k (fun _ => (0 : Int)) = fun _ => 0 := by
        funext s; exact divPowOp_zero_of_const_zero a k s
      rw [hfun, delOp_zero]
      rfl

/-- **Exact Action of `D_-^{[k]}` on the Top Basis Vector `eTop a`:**
    `(D_-^{[k]} eTop_a)(t) = 1` if `t` has exactly `k` missing elements below `a`, else `0`. -/
theorem divPowOp_eTop_exact (a : Nat) :
    ∀ k : Nat, ∀ t : Nat → Bool,
      divPowOp a k (eTop a) t = if falseCountBelow a t = k then 1 else 0 := by
  induction a with
  | zero =>
    intro k t
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ a ih =>
    intro k t
    cases k with
    | zero =>
      simp only [divPowOp, eTop]
      by_cases h : allTrueBelow (a + 1) t = true
      · have hf : falseCountBelow (a + 1) t = 0 := (allTrueBelow_eq_iff (a + 1) t).mp h
        simp [h, hf]
      · have hf : falseCountBelow (a + 1) t ≠ 0 := by
          intro h0
          exact h ((allTrueBelow_eq_iff (a + 1) t).mpr h0)
        simp [h, hf]
    | succ k =>
      simp only [divPowOp]
      by_cases hta : t a = true
      · have hdel : delOp a (divPowOp a k (eTop (a + 1))) t = 0 := by
          simp [delOp, hta]
        have hleft : divPowOp a (k + 1) (eTop (a + 1)) t = divPowOp a (k + 1) (eTop a) t := by
          apply divPowOp_congr_below a (k + 1) (eTop (a + 1)) (eTop a) t
          intro s hs
          have hsa : s a = true := by rw [hs a (Nat.le_refl a), hta]
          simp [eTop, allTrueBelow, hsa]
        rw [hleft, hdel, Int.add_zero, ih (k + 1) t]
        simp [falseCountBelow, hta]
      · have hta_f : t a = false := by cases h : t a <;> simp_all
        have hleft : divPowOp a (k + 1) (eTop (a + 1)) t = 0 := by
          have hcongr : divPowOp a (k + 1) (eTop (a + 1)) t =
              divPowOp a (k + 1) (fun _ => 0) t := by
            apply divPowOp_congr_below a (k + 1) (eTop (a + 1)) (fun _ => 0) t
            intro s hs
            have hsa : s a = false := by rw [hs a (Nat.le_refl a), hta_f]
            simp [eTop, allTrueBelow, hsa]
          rw [hcongr, divPowOp_zero_of_const_zero]
        have hdel : delOp a (divPowOp a k (eTop (a + 1))) t =
            divPowOp a k (eTop a) (fun j => if j = a then true else t j) := by
          simp only [delOp, hta_f, ↓reduceIte, Bool.false_eq_true]
          apply divPowOp_congr_below a k (eTop (a + 1)) (eTop a)
          intro s hs
          have hsa : s a = true := by simpa using hs a (Nat.le_refl a)
          simp [eTop, allTrueBelow, hsa]
        rw [hleft, hdel, Int.zero_add, ih k]
        have hfc : falseCountBelow a (fun j => if j = a then true else t j) =
            falseCountBelow a t := by
          apply falseCountBelow_congr
          intro j hj
          have hne : j ≠ a := by omega
          simp [hne]
        rw [hfc]
        simp only [falseCountBelow, hta_f, ↓reduceIte, Bool.false_eq_true]
        by_cases heq : falseCountBelow a t = k
        · have h1 : 1 + falseCountBelow a t = k + 1 := by omega
          simp [heq, Nat.add_comm]
        · have h1 : 1 + falseCountBelow a t ≠ k + 1 := by omega
          simp [heq, h1]

/-- **Universal Non-Vanishing of `D_-^{[p]}` for EVERY `a >= p`:**
    Unlike the scalar trace `choose a p`, the operator `D_-^{[p]}` has entry `1` at
    `(eTop a, dropFirst p)` for ALL `a >= p` (including `a = 9, 10, 11` for `p = 3`). -/
theorem divPowOp_nonzero_all_ge (a p : Nat) (hpa : p ≤ a) :
    divPowOp a p (eTop a) (dropFirst p) = 1 := by
  rw [divPowOp_eTop_exact, falseCountBelow_dropFirst a p hpa]
  simp

/-- Evaluation of any integer polynomial `sum_j c_j * D_-(a)^j` on a vector `v`. -/
def evalPolyDminusAux (a : Nat) : Nat → List Int → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | _, [], _, _ => 0
  | deg, c :: cs, v, t =>
    c * dminusPow a deg v t + evalPolyDminusAux a (deg + 1) cs v t

def evalPolyDminus (a : Nat) (coeffs : List Int) (v : (Nat → Bool) → Int) (t : Nat → Bool) : Int :=
  evalPolyDminusAux a 0 coeffs v t

private theorem evalPolyDminusAux_eTop_dropFirst (a p : Nat) (hp : 1 ≤ p) (hpa : p ≤ a) :
    ∀ deg : Nat, ∀ coeffs : List Int,
      (p : Int) ∣ evalPolyDminusAux a deg coeffs (eTop a) (dropFirst p) := by
  intro deg coeffs
  induction coeffs generalizing deg with
  | nil => exact ⟨0, by simp [evalPolyDminusAux]⟩
  | cons c cs ih =>
    simp only [evalPolyDminusAux]
    have hterm : (p : Int) ∣ c * dminusPow a deg (eTop a) (dropFirst p) := by
      rw [dminus_pow_eq_fact_mul_divpow, divPowOp_eTop_exact, falseCountBelow_dropFirst a p hpa]
      by_cases hdp : p = deg
      · subst hdp
        obtain ⟨q, hq⟩ := dvd_fact_of_le hp (Nat.le_refl p)
        refine ⟨c * (q : Int), ?_⟩
        have hcast : ((fact p : Nat) : Int) = (p : Int) * (q : Int) := by rw [hq]; rfl
        simp only [↓reduceIte, Int.mul_one]
        rw [hcast]
        grind
      · simp [hdp]
    obtain ⟨q1, hq1⟩ := hterm
    obtain ⟨q2, hq2⟩ := ih (deg + 1)
    exact ⟨q1 + q2, by rw [hq1, hq2]; grind⟩

/-- **Structural Polynomial Obstruction over `Z/p^e Z` (`p >= 2`, `e >= 1`, `a >= p`):**
    No univariate polynomial `P(D_-)` can match `D_-^{[p]}` modulo `p^e` on `(eTop a, dropFirst p)`. -/
theorem poly_in_dminus_misses_divpow_mod_pow (p e a : Nat) (hp : 2 ≤ p) (he : 1 ≤ e)
    (hpa : p ≤ a) (coeffs : List Int) :
    evalPolyDminus a coeffs (eTop a) (dropFirst p) % ((p ^ e : Nat) : Int) ≠
      divPowOp a p (eTop a) (dropFirst p) % ((p ^ e : Nat) : Int) := by
  intro heq
  rw [divPowOp_nonzero_all_ge a p hpa] at heq
  have he1 : e = (e - 1) + 1 := by omega
  have hpe_fac : p ^ e = p * p ^ (e - 1) := by
    calc p ^ e = p ^ ((e - 1) + 1) := congrArg (p ^ ·) he1
         _ = p ^ (e - 1) * p := Nat.pow_succ _ _
         _ = p * p ^ (e - 1) := Nat.mul_comm _ _
  have hp_dvd_pe : (p : Int) ∣ ((p ^ e : Nat) : Int) := by
    refine ⟨((p ^ (e - 1) : Nat) : Int), ?_⟩
    rw [hpe_fac]
    rfl
  obtain ⟨q_poly, hq_poly⟩ := evalPolyDminusAux_eTop_dropFirst a p (by omega) hpa 0 coeffs
  change evalPolyDminusAux a 0 coeffs (eTop a) (dropFirst p) % ((p ^ e : Nat) : Int) =
    1 % ((p ^ e : Nat) : Int) at heq
  have hpe_ge2 : (2 : Int) ≤ ((p ^ e : Nat) : Int) := by
    have hpos := nat_pow_pos (by omega : 0 < p) (e - 1)
    have hp_le : p ≤ p ^ e := by
      rw [hpe_fac]
      calc p = p * 1 := (Nat.mul_one p).symm
           _ ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p hpos
    omega
  have h1mod : (1 : Int) % ((p ^ e : Nat) : Int) = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  rw [h1mod] at heq
  have hdiv_diff : ((p ^ e : Nat) : Int) ∣
      (evalPolyDminusAux a 0 coeffs (eTop a) (dropFirst p) - 1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, heq, h1mod]
    simp
  have hp_dvd_diff : (p : Int) ∣ (evalPolyDminusAux a 0 coeffs (eTop a) (dropFirst p) - 1) :=
    Int.dvd_trans hp_dvd_pe hdiv_diff
  obtain ⟨q_diff, hq_diff⟩ := hp_dvd_diff
  have hp_dvd_1 : (p : Int) ∣ 1 := ⟨q_poly - q_diff, by grind⟩
  rcases hp_dvd_1 with ⟨k, hk⟩
  have h1 : p * k.natAbs = 1 := by
    have := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using this.symm
  have hle : p ≤ 1 := by
    cases hk0 : k.natAbs with
    | zero => rw [hk0] at h1; omega
    | succ m =>
      rw [hk0] at h1
      have hmul : p ≤ p * (m + 1) := by
        calc p = p * 1 := (Nat.mul_one p).symm
             _ ≤ p * (m + 1) := Nat.mul_le_mul_left p (by omega)
      omega
  omega

/-- Divided-power truncated exponential `E_+(D_-; u) = sum_{k=0}^u D_-^{[k]}(a)`. -/
def expDivPow (a : Nat) : Nat → ((Nat → Bool) → Int) → (Nat → Bool) → Int
  | 0, v, t => divPowOp a 0 v t
  | u + 1, v, t => expDivPow a u v t + divPowOp a (u + 1) v t

/-- On `(eTop a, dropFirst p)`, `E_+(D_-; u)` equals `1` whenever `p <= u` and `p <= a`. -/
theorem expDivPow_eTop_dropFirst_eq_one (a p : Nat) (hpa : p ≤ a) :
    ∀ u : Nat, p ≤ u → expDivPow a u (eTop a) (dropFirst p) = 1 := by
  have hbelow : ∀ u : Nat, u < p → expDivPow a u (eTop a) (dropFirst p) = 0 := by
    intro u
    induction u with
    | zero =>
      intro hu
      simp only [expDivPow, divPowOp_eTop_exact, falseCountBelow_dropFirst a p hpa]
      have hne : p ≠ 0 := by omega
      simp [hne]
    | succ u ih =>
      intro hu
      simp only [expDivPow, ih (by omega), Int.zero_add, divPowOp_eTop_exact,
        falseCountBelow_dropFirst a p hpa]
      have hne : p ≠ u + 1 := by omega
      simp [hne]
  intro u hpu
  induction u with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp [expDivPow, divPowOp_eTop_exact, falseCountBelow_dropFirst]
  | succ u ih =>
    by_cases hpu' : p ≤ u
    · simp only [expDivPow, ih hpu', divPowOp_eTop_exact, falseCountBelow_dropFirst a p hpa]
      have hne : p ≠ u + 1 := by omega
      simp [hne]
    · have heq : p = u + 1 := by omega
      simp only [expDivPow]
      rw [hbelow u (by omega), Int.zero_add, divPowOp_eTop_exact,
        falseCountBelow_dropFirst a p hpa, heq]
      simp

/-- **Projected-Band Obstruction at Width `a >= a_p`:**
    Whenever `p >= 2`, `e >= 1`, and `p <= uBand a`, no polynomial `P(D_-)` matches the
    projected divided-power pass `E_+(D_-; uBand a)` modulo `p^e`. -/
theorem poly_in_dminus_misses_projected_exp (p e a : Nat) (hp : 2 ≤ p) (he : 1 ≤ e)
    (hu : p ≤ uBand a) (coeffs : List Int) :
    evalPolyDminus a coeffs (eTop a) (dropFirst p) % ((p ^ e : Nat) : Int) ≠
      expDivPow a (uBand a) (eTop a) (dropFirst p) % ((p ^ e : Nat) : Int) := by
  have hpa : p ≤ a := ((uBand_ge_iff a p).mp hu).1
  rw [expDivPow_eTop_dropFirst_eq_one a p hpa (uBand a) hu]
  have hneq := poly_in_dminus_misses_divpow_mod_pow p e a hp he hpa coeffs
  rwa [divPowOp_nonzero_all_ge a p hpa] at hneq

/-! ### Prime divisibility, CRT factorial obstruction, and universal Lucas theorem -/

/-- Primality predicate in pure `Init`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma in pure `Init`: if prime `p | a * b`, then `p | a` or `p | b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hg_dvd with hg1 | hgp
  · exact Or.inr (nat_coprime_dvd_of_dvd_mul hg1 (by rw [Nat.mul_comm]; exact h))
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

/-- For prime `p`, `p | u!` if and only if `p <= u`. -/
theorem prime_dvd_fact_iff {p : Nat} (hp : IsPrime p) (u : Nat) : p ∣ fact u ↔ p ≤ u := by
  constructor
  · intro hdvd
    induction u with
    | zero =>
      rcases hdvd with ⟨q, hq⟩
      have h2 := hp.1
      cases q with
      | zero => simp [fact] at hq
      | succ m =>
        simp only [fact] at hq
        have hmul : p ≤ p * (m + 1) := by
          calc p = p * 1 := (Nat.mul_one p).symm
               _ ≤ p * (m + 1) := Nat.mul_le_mul_left p (by omega)
        omega
    | succ u ih =>
      rw [fact] at hdvd
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos u) h1
      · exact Nat.le_trans (ih h2) (Nat.le_succ u)
  · intro hle
    exact dvd_fact_of_le (by have := hp.1; omega) hle

/-- **CRT / Prime-Power Factorial Obstruction:**
    Over `Z / p^e Z` (`p >= 2`, `e >= 1`), `u!` has NO multiplicative inverse whenever `u >= p`. -/
theorem fact_not_unit_mod_prime_pow (p e u : Nat) (hp : 2 ≤ p) (he : 1 ≤ e) (hpu : p ≤ u)
    (inv : Nat) :
    (fact u * inv) % (p ^ e) ≠ 1 := by
  intro heq
  have hp_dvd_fact : p ∣ fact u := dvd_fact_of_le (by omega) hpu
  have he1 : e = (e - 1) + 1 := by omega
  have hp_dvd_pe : p ∣ p ^ e := by
    refine ⟨p ^ (e - 1), ?_⟩
    calc p ^ e = p ^ ((e - 1) + 1) := congrArg (p ^ ·) he1
         _ = p ^ (e - 1) * p := Nat.pow_succ _ _
         _ = p * p ^ (e - 1) := Nat.mul_comm _ _
  have hp_dvd_prod : p ∣ fact u * inv := Nat.dvd_trans hp_dvd_fact (Nat.dvd_mul_right _ _)
  let qdiv := (fact u * inv) / (p ^ e)
  have hmod : fact u * inv = (p ^ e) * qdiv + 1 := by
    have hdm := (Nat.div_add_mod (fact u * inv) (p ^ e)).symm
    rw [heq] at hdm
    exact hdm
  obtain ⟨q1, hq1⟩ := hp_dvd_prod
  obtain ⟨q2, hq2⟩ := hp_dvd_pe
  have hsub : p * q1 = p * (q2 * qdiv) + 1 := by
    calc p * q1 = fact u * inv := hq1.symm
         _ = p ^ e * qdiv + 1 := hmod
         _ = p * q2 * qdiv + 1 := by rw [hq2]
         _ = p * (q2 * qdiv) + 1 := by rw [Nat.mul_assoc]
  have hrem : (p * q1) % p = 0 := Nat.mul_mod_right p q1
  have hrem2 : (p * (q2 * qdiv) + 1) % p = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at hrem
  omega

/-- Binomial coefficient `choose n k` via Pascal recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_gt_zero : ∀ a b : Nat, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp [choose, choose_gt_zero a b (by omega), choose_gt_zero a (b + 1) (by omega)]

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_gt_zero n (n + 1) (Nat.lt_succ_self n)]

/-- Absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem choose_absorption : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => simp [choose, ihm]; omega
    simp only [choose, h1]
    omega
  | n + 1, k + 1 => by
    have h1 := choose_absorption n k
    have h2 := choose_absorption n (k + 1)
    have hrec : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
      (n + 2) * choose (n + 1) (k + 1)
    have hlhs : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
        (k + 2) * choose (n + 1) (k + 2) := by grind
    rw [hlhs, h1, h2]
    have hrhs : (n + 2) * choose (n + 1) (k + 1) =
        (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by grind
    rw [hrhs]
    have hmul : (n + 1) * choose (n + 1) (k + 1) =
        (n + 1) * choose n k + (n + 1) * choose n (k + 1) := by
      rw [hrec, Nat.mul_add]
    omega

/-- For prime `p` and `1 <= j < p`, `p | choose p j`. -/
theorem prime_dvd_choose {p j : Nat} (hp : IsPrime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ choose p j := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hj1' : j = (j - 1) + 1 := by omega
  have habs := choose_absorption (p - 1) (j - 1)
  rw [← hp1, ← hj1'] at habs
  have hdvd : p ∣ j * choose p j := ⟨choose (p - 1) (j - 1), by rw [habs]⟩
  rcases prime_dvd_mul hp hdvd with hdiv_j | hdiv_c
  · have hle := Nat.le_of_dvd (by omega) hdiv_j
    omega
  · exact hdiv_c

/-- Sum `sum_{j=0}^{m} f j`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | m + 1 => sumNat f m + f (m + 1)

private theorem sumNat_add (f g : Nat → Nat) :
    ∀ m : Nat, sumNat (fun j => f j + g j) m = sumNat f m + sumNat g m
  | 0 => rfl
  | m + 1 => by simp only [sumNat, sumNat_add f g m]; omega

private theorem sumNat_dvd (p : Nat) (f : Nat → Nat) :
    ∀ m : Nat, (∀ j, j ≤ m → p ∣ f j) → p ∣ sumNat f m
  | 0, hf => hf 0 (Nat.le_refl 0)
  | m + 1, hf => by
    simp only [sumNat]
    exact Nat.dvd_add (sumNat_dvd p f m (fun j hj => hf j (Nat.le_succ_of_le hj)))
      (hf (m + 1) (Nat.le_refl _))

/-- Vandermonde's identity: `choose (a + b) k = sum_{j=0}^k choose a (k - j) * choose b j`. -/
theorem vandermonde (a : Nat) :
    ∀ b k : Nat, choose (a + b) k = sumNat (fun j => choose a (k - j) * choose b j) k
  | 0, k => by
    have hzero : ∀ m : Nat, m < k → sumNat (fun j => choose a (k - j) * choose 0 j) (m + 1) =
        sumNat (fun j => choose a (k - j) * choose 0 j) 0 := by
      intro m
      induction m with
      | zero => intro _; simp [sumNat, choose]
      | succ m ihm =>
        intro hm
        simp only [sumNat, choose, Nat.mul_zero, Nat.add_zero]
        exact ihm (by omega)
    cases k with
    | zero => simp [sumNat, choose]
    | succ k =>
      rw [Nat.add_zero, hzero k (Nat.lt_succ_self k)]
      simp [sumNat, choose]
  | b + 1, 0 => by simp [sumNat, choose]
  | b + 1, k + 1 => by
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, choose, vandermonde a b k, vandermonde a b (k + 1)]
    have hshift : sumNat (fun j => choose a (k + 1 - j) * choose (b + 1) j) (k + 1) =
        choose a (k + 1) * 1 +
        sumNat (fun j => choose a (k - j) * choose b j + choose a (k - j) * choose b (j + 1)) k := by
      have hgen : ∀ m : Nat, m ≤ k →
          sumNat (fun j => choose a (k + 1 - j) * choose (b + 1) j) (m + 1) =
          choose a (k + 1) * 1 +
          sumNat (fun j => choose a (k - j) * choose b j + choose a (k - j) * choose b (j + 1)) m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [sumNat, choose, Nat.sub_zero]
          have h1 : k + 1 - 1 = k := by omega
          rw [h1]
          grind
        | succ m ihm =>
          intro hm
          change sumNat (fun j => choose a (k + 1 - j) * choose (b + 1) j) (m + 1) +
              choose a (k + 1 - (m + 2)) * choose (b + 1) (m + 2) =
            choose a (k + 1) * 1 +
              (sumNat (fun j => choose a (k - j) * choose b j + choose a (k - j) * choose b (j + 1)) m +
                (choose a (k - (m + 1)) * choose b (m + 1) + choose a (k - (m + 1)) * choose b (m + 2)))
          rw [ihm (by omega)]
          have hsub : k + 1 - (m + 2) = k - (m + 1) := by omega
          rw [hsub, choose]
          grind
      exact hgen k (Nat.le_refl k)
    rw [hshift, sumNat_add]
    have hright : sumNat (fun j => choose a (k + 1 - j) * choose b j) (k + 1) =
        choose a (k + 1) * 1 + sumNat (fun j => choose a (k - j) * choose b (j + 1)) k := by
      have hgen2 : ∀ m : Nat, m ≤ k →
          sumNat (fun j => choose a (k + 1 - j) * choose b j) (m + 1) =
          choose a (k + 1) * 1 + sumNat (fun j => choose a (k - j) * choose b (j + 1)) m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [sumNat, choose, Nat.sub_zero]
          have h1 : k + 1 - 1 = k := by omega
          rw [h1]
        | succ m ihm =>
          intro hm
          change sumNat (fun j => choose a (k + 1 - j) * choose b j) (m + 1) +
              choose a (k + 1 - (m + 2)) * choose b (m + 2) =
            choose a (k + 1) * 1 +
              (sumNat (fun j => choose a (k - j) * choose b (j + 1)) m +
                choose a (k - (m + 1)) * choose b (m + 2))
          rw [ihm (by omega)]
          have hsub : k + 1 - (m + 2) = k - (m + 1) := by omega
          rw [hsub]
          omega
      exact hgen2 k (Nat.le_refl k)
    rw [hright]
    omega

/-- Periodicity step for Lucas: `choose (a + p) p % p = (choose a p + 1) % p` for prime `p`. -/
theorem choose_add_prime_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    choose (a + p) p % p = (choose a p + 1) % p := by
  rw [vandermonde a p p]
  have hp2 := hp.1
  have hsplit : sumNat (fun j => choose a (p - j) * choose p j) p =
      choose a p +
      sumNat (fun j => if 1 ≤ j ∧ j < p then choose a (p - j) * choose p j else 0) (p - 1) +
      1 := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hstep : sumNat (fun j => choose a (p - j) * choose p j) p =
        sumNat (fun j => choose a (p - j) * choose p j) (p - 1) +
        choose a (p - p) * choose p p := by
      calc sumNat (fun j => choose a (p - j) * choose p j) p
          = sumNat (fun j => choose a (p - j) * choose p j) ((p - 1) + 1) :=
              congrArg (sumNat _) hp1
        _ = sumNat (fun j => choose a (p - j) * choose p j) (p - 1) +
            choose a (p - ((p - 1) + 1)) * choose p ((p - 1) + 1) := rfl
        _ = sumNat (fun j => choose a (p - j) * choose p j) (p - 1) +
            choose a (p - p) * choose p p := by rw [← hp1]
    have htop : choose a (p - p) * choose p p = 1 := by
      rw [Nat.sub_self, choose_self]
      simp [choose]
    have hmid : ∀ m : Nat, m ≤ p - 1 →
        sumNat (fun j => choose a (p - j) * choose p j) m =
        choose a p +
        sumNat (fun j => if 1 ≤ j ∧ j < p then choose a (p - j) * choose p j else 0) m := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [sumNat, choose]
      | succ m ihm =>
        intro hm
        simp only [sumNat]
        rw [ihm (by omega)]
        have hcond : 1 ≤ m + 1 ∧ m + 1 < p := by omega
        simp [hcond]
        omega
    rw [hstep, htop, hmid (p - 1) (Nat.le_refl _)]
  rw [hsplit]
  have hdvd_mid : p ∣ sumNat (fun j => if 1 ≤ j ∧ j < p then choose a (p - j) * choose p j else 0) (p - 1) := by
    apply sumNat_dvd
    intro j _
    by_cases hc : 1 ≤ j ∧ j < p
    · simp only [hc, and_self, ↓reduceIte]
      exact Nat.dvd_trans (prime_dvd_choose hp hc.1 hc.2) (Nat.dvd_mul_left _ _)
    · simp only [hc, ↓reduceIte]
      exact Nat.dvd_zero p
  rcases hdvd_mid with ⟨q, hq⟩
  rw [hq]
  have hre : choose a p + p * q + 1 = (choose a p + 1) + p * q := by omega
  rw [hre, Nat.add_mul_mod_self_left]

/-- **Universal Lucas Theorem at Weight `p`:**
    For EVERY prime `p` and EVERY `a : Nat`, `choose a p % p = (a / p) % p`. -/
theorem lucas_choose_prime_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    choose a p % p = (a / p) % p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hgen : ∀ q r : Nat, r < p → choose (q * p + r) p % p = q % p := by
    intro q r hr
    induction q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_mod]
      rw [choose_gt_zero r p hr]
      rfl
    | succ q ih =>
      have hre : (q + 1) * p + r = (q * p + r) + p := by grind
      rw [hre, choose_add_prime_mod hp, Nat.add_mod, ih, ← Nat.add_mod]
  have hdiv : a = (a / p) * p + a % p := by
    have := (Nat.div_add_mod a p).symm
    rw [Nat.mul_comm] at this
    exact this
  have hlt : a % p < p := Nat.mod_lt a hp_pos
  calc choose a p % p = choose ((a / p) * p + a % p) p % p := congrArg (fun x => choose x p % p) hdiv
       _ = (a / p) % p := hgen (a / p) (a % p) hlt

/-- **Exact Scalar Trace Vanishing Criterion:**
    For prime `p`, `p | choose a p <-> a % (p * p) < p` (NOT `p * p | a`!). -/
theorem lucas_choose_prime_dvd_iff {p : Nat} (hp : IsPrime p) (a : Nat) :
    p ∣ choose a p ↔ a % (p * p) < p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have h1 : p ∣ choose a p ↔ choose a p % p = 0 := Nat.dvd_iff_mod_eq_zero
  rw [h1, lucas_choose_prime_mod hp]
  have hdivmod : a % (p * p) = p * ((a / p) % p) + a % p := by
    have hq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have hq2 : a / p = p * ((a / p) / p) + (a / p) % p := (Nat.div_add_mod (a / p) p).symm
    have hlt1 : a % p < p := Nat.mod_lt a hp_pos
    have hlt2 : (a / p) % p < p := Nat.mod_lt (a / p) hp_pos
    have hbig : a = (p * p) * ((a / p) / p) + (p * ((a / p) % p) + a % p) := by
      calc a = p * (a / p) + a % p := hq
           _ = p * (p * ((a / p) / p) + (a / p) % p) + a % p := by rw [← hq2]
           _ = (p * p) * ((a / p) / p) + (p * ((a / p) % p) + a % p) := by grind
    have hbound : p * ((a / p) % p) + a % p < p * p := by
      have hle : (a / p) % p + 1 ≤ p := by omega
      have hmul : p * ((a / p) % p + 1) ≤ p * p := Nat.mul_le_mul_left p hle
      grind
    calc a % (p * p)
        = ((p * p) * ((a / p) / p) + (p * ((a / p) % p) + a % p)) % (p * p) :=
            congrArg (· % (p * p)) hbig
      _ = (p * ((a / p) % p) + a % p) % (p * p) := Nat.mul_add_mod_self_left _ _ _
      _ = p * ((a / p) % p) + a % p := Nat.mod_eq_of_lt hbound
  rw [hdivmod]
  have hlt1 : a % p < p := Nat.mod_lt a hp_pos
  constructor
  · intro h0
    rw [h0, Nat.mul_zero, Nat.zero_add]
    exact hlt1
  · intro hlt
    by_cases h0 : (a / p) % p = 0
    · exact h0
    · have hge1 : 1 ≤ (a / p) % p := by omega
      have hmul : p ≤ p * ((a / p) % p) := by
        calc p = p * 1 := (Nat.mul_one p).symm
             _ ≤ p * ((a / p) % p) := Nat.mul_le_mul_left p hge1
      omega

/-- **Explicit Counterexample at `p = 3, a = 10`:**
    Certifies simultaneously that:
    (1) `3 | choose 10 3` (120 = 3 * 40) while `¬ (9 | 10)` (refuting `p^2 | a`), and
    (2) the operator `D_-^{[3]}(10)` is STILL nonzero (`divPowOp 10 3 (eTop 10) (dropFirst 3) = 1`),
    whereas `D_-(10)^3` vanishes identically mod 3. -/
theorem char3_a10_counterexample :
    (choose 10 3 % 3 = 0 ∧ 10 % 9 ≠ 0) ∧
    divPowOp 10 3 (eTop 10) (dropFirst 3) = 1 ∧
    dminusPow 10 3 (eTop 10) (dropFirst 3) % 3 = 0 := by
  refine ⟨by decide, divPowOp_nonzero_all_ge 10 3 (by decide), ?_⟩
  obtain ⟨q, hq⟩ := dminus_pow_dvd_mod 3 10 3 (by decide) (by decide) (eTop 10) (dropFirst 3)
  rw [hq]
  omega

/-- Concrete `p = 3` threshold refutation of `u(3) = 2`: true `uBand 3 = 3 >= 3`, `uBand 2 = 2 < 3`,
    so the first obstruction for `p = 3` is at `a_3 = 3` (not `a = 4`). -/
theorem char3_first_threshold_is_a3 :
    uBand 3 = 3 ∧ uBand 2 = 2 ∧
    divPowOp 3 3 (eTop 3) (dropFirst 3) = 1 ∧
    dminusPow 3 3 (eTop 3) (dropFirst 3) % 3 = 0 := by
  refine ⟨uBand_eq_of_poly 3 3 (by decide) (by decide),
          uBand_eq_of_poly 2 2 (by decide) (by decide),
          divPowOp_nonzero_all_ge 3 3 (by decide), ?_⟩
  obtain ⟨q, hq⟩ := dminus_pow_dvd_mod 3 3 3 (by decide) (by decide) (eTop 3) (dropFirst 3)
  rw [hq]
  omega

end CharPWalshSftLte
