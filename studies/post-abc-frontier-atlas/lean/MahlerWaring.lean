import Mathlib

/-!
# An explicit Mahler-type threshold for the Waring ideal condition

Write `3 ^ k = q * 2 ^ k + r` with `q = 3 ^ k / 2 ^ k` and `r = 3 ^ k % 2 ^ k`.
The *Waring ideal condition* at `k` is `r + q ≤ 2 ^ k`.  By work of Dickson, Pillai,
Rubugunday and Niven it implies `g(k) = 2 ^ k + ⌊(3/2) ^ k⌋ - 2` (that implication is
not formalised here).  Mahler (1957) proved that it fails for at most finitely many `k`,
ineffectively.

This file shows that an explicit abc inequality with exponent `4/3`,
`c ≤ exp D * rad (a b c) ^ (4/3)`, yields the explicit threshold `k ≥ 58 * D + 218`.

* `waringIdeal_of_abcCubed`: from the cubed inequality `c ^ 3 ≤ C * rad (a b c) ^ 4`.
* `abcCubed_of_shape`: the real exponent `1 + 1 / (2 + 1)` gives the cubed inequality.
* `waringIdeal_of_shape`: the threshold `58 * D + 218 ≤ k`.
* `waringIdeal_of_doubleExp`, `waringIdeal_of_upstream_shape`: constants `D = 2 ^ 2 ^ e`.
-/

namespace PostAbc

open UniqueFactorizationMonoid

/-- Cubed form of an explicit abc inequality with exponent 4/3. -/
def AbcCubed (C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ^ 3 ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ 4

/-- The Waring ideal condition at `k` (Dickson, Pillai, Rubugunday, Niven). -/
def WaringIdeal (k : ℕ) : Prop := 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k

instance : DecidablePred WaringIdeal := fun k =>
  inferInstanceAs (Decidable (3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k))

/-! ### Step 1: elementary bounds for the radical of a natural number -/

/-- The radical of a nonzero natural number is at most that number. -/
lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : radical n ≤ n :=
  Nat.radical_le_self_iff.mpr hn

/-- A divisor of `p ^ k` has radical at most `p`. -/
lemma radical_le_of_dvd_pow {p a k : ℕ} (hp : p ≠ 0) (h : a ∣ p ^ k) : radical a ≤ p := by
  -- rad a ∣ rad (p ^ k) ∣ rad p ∣ p
  have h1 : radical a ∣ radical (p ^ k) := radical_dvd_radical h (pow_ne_zero k hp)
  have h2 : radical (p ^ k) ∣ radical p := radical_pow_dvd
  have h3 : radical p ∣ p := radical_dvd_self
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (h1.trans (h2.trans h3))

/-! ### Step 2: the coprime triple produced by a failure of the condition -/

/-- If `3 ^ k = 2 ^ k * q + r` with `r < 2 ^ k < r + q`, then with `s = 2 ^ k - r` we have
`3 ^ k + s = (q + 1) * 2 ^ k`.  Dividing by `g = gcd (3 ^ k) s` gives a coprime triple
`a + b = m * 2 ^ k` with `b ≤ q + 1`, `m ≤ q + 1` and radical at most `6 * b * m`. -/
lemma exists_triple {k q r : ℕ} (hdm : 2 ^ k * q + r = 3 ^ k) (hr : r < 2 ^ k)
    (h : 2 ^ k < r + q) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ 0 < m ∧ a.Coprime b ∧ a + b = m * 2 ^ k ∧
      b ≤ q + 1 ∧ m ≤ q + 1 ∧ radical (a * b * (m * 2 ^ k)) ≤ 6 * b * m := by
  -- `s = 2 ^ k - r` is positive and smaller than `q`.
  obtain ⟨s, hs⟩ : ∃ s, r + s = 2 ^ k := ⟨2 ^ k - r, by omega⟩
  have hs_pos : 0 < s := by omega
  have hs_lt : s < q := by omega
  have hsum : 3 ^ k + s = (q + 1) * 2 ^ k := by linarith
  -- Divide out the gcd of `3 ^ k` and `s`.
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime (3 ^ k) s
  have hg_pos : 0 < Nat.gcd (3 ^ k) s := Nat.gcd_pos_of_pos_right _ hs_pos
  generalize Nat.gcd (3 ^ k) s = g at ha hb hg_pos
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at ha
      exact absurd ha (by positivity)
    · exact h0
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, zero_mul] at hb
      omega
    · exact h0
  -- `g` divides `3 ^ k`, hence is coprime to `2 ^ k`, hence divides `q + 1`.
  have hg3 : g ∣ 3 ^ k := ⟨a, by rw [ha, mul_comm]⟩
  have hgs : g ∣ s := ⟨b, by rw [hb, mul_comm]⟩
  have hcop : Nat.Coprime g (2 ^ k) :=
    Nat.Coprime.coprime_dvd_left hg3 (Nat.Coprime.pow k k (by norm_num))
  have hg_dvd : g ∣ (q + 1) * 2 ^ k := by
    rw [← hsum]
    exact dvd_add hg3 hgs
  obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_right hg_dvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm
      omega
    · exact h0
  -- The reduced triple.
  have hsum' : a + b = m * 2 ^ k := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (a + b) = a * g + b * g := by ring
      _ = 3 ^ k + s := by rw [← ha, ← hb]
      _ = (q + 1) * 2 ^ k := hsum
      _ = g * (m * 2 ^ k) := by rw [hm]; ring
  have hb_le : b ≤ q + 1 := by
    have : b ≤ b * g := Nat.le_mul_of_pos_right b hg_pos
    omega
  have hm_le : m ≤ q + 1 := by
    have : m ≤ g * m := Nat.le_mul_of_pos_left m hg_pos
    omega
  refine ⟨a, b, m, ha_pos, hb_pos, hm_pos, hab, hsum', hb_le, hm_le, ?_⟩
  -- The radical is submultiplicative: rad (x y) ∣ rad x * rad y.
  have h1 : radical (a * b * (m * 2 ^ k)) ∣
      radical a * radical b * (radical m * radical (2 ^ k)) :=
    radical_mul_dvd.trans (mul_dvd_mul radical_mul_dvd radical_mul_dvd)
  have h2 : radical (a * b * (m * 2 ^ k)) ≤
      radical a * radical b * (radical m * radical (2 ^ k)) :=
    Nat.le_of_dvd (by positivity) h1
  -- `a` divides `3 ^ k`, so rad a ≤ 3; rad (2 ^ k) ≤ 2; rad x ≤ x otherwise.
  have ra : radical a ≤ 3 := radical_le_of_dvd_pow (by norm_num) ⟨g, ha⟩
  have rb : radical b ≤ b := radical_le_self hb_pos.ne'
  have rm : radical m ≤ m := radical_le_self hm_pos.ne'
  have r2 : radical (2 ^ k) ≤ 2 := radical_le_of_dvd_pow (by norm_num) dvd_rfl
  calc radical (a * b * (m * 2 ^ k))
      ≤ radical a * radical b * (radical m * radical (2 ^ k)) := h2
    _ ≤ 3 * b * (m * 2) := by gcongr
    _ = 6 * b * m := by ring

/-! ### Step 3: the real inequality -/

/-- Pure real-number core, with `X = 2 ^ k`, `Y = 3 ^ k`, `Q = q + 1`, `B = b`, `M = m`
and `R` the radical: from `(M X) ^ 3 ≤ C R ^ 4` we get `X ^ 8 ≤ 41472 C Y ^ 5`. -/
lemma real_core {C X Y Q B M R : ℝ} (hC : 0 ≤ C) (hX : 0 < X) (hM : 0 < M) (hB : 0 ≤ B)
    (hBQ : B ≤ Q) (hMQ : M ≤ Q) (hR0 : 0 ≤ R) (hR : R ≤ 6 * B * M) (hQX : Q * X ≤ 2 * Y)
    (habc : (M * X) ^ 3 ≤ C * R ^ 4) : X ^ 8 ≤ 41472 * C * Y ^ 5 := by
  have hQ : 0 < Q := hM.trans_le hMQ
  -- Insert the radical bound.
  have h1 : (M * X) ^ 3 ≤ C * (6 * B * M) ^ 4 := habc.trans (by gcongr)
  -- Cancel `M ^ 3`.
  have h2 : M ^ 3 * X ^ 3 ≤ M ^ 3 * (1296 * C * B ^ 4 * M) := by
    calc M ^ 3 * X ^ 3 = (M * X) ^ 3 := by ring
      _ ≤ C * (6 * B * M) ^ 4 := h1
      _ = M ^ 3 * (1296 * C * B ^ 4 * M) := by ring
  have h3 : X ^ 3 ≤ 1296 * C * B ^ 4 * M := le_of_mul_le_mul_left h2 (by positivity)
  -- Use `B ≤ Q` and `M ≤ Q`.
  have h4 : X ^ 3 ≤ 1296 * C * Q ^ 5 := by
    calc X ^ 3 ≤ 1296 * C * B ^ 4 * M := h3
      _ ≤ 1296 * C * Q ^ 4 * Q := by gcongr
      _ = 1296 * C * Q ^ 5 := by ring
  -- Multiply by `X ^ 5` and use `Q X ≤ 2 Y`.
  calc X ^ 8 = X ^ 3 * X ^ 5 := by ring
    _ ≤ 1296 * C * Q ^ 5 * X ^ 5 := by gcongr
    _ = 1296 * C * (Q * X) ^ 5 := by ring
    _ ≤ 1296 * C * (2 * Y) ^ 5 := by gcongr
    _ = 41472 * C * Y ^ 5 := by ring

/-! ### Claim A -/

/-- **Claim A.** A cubed abc inequality with constant `C` forces the Waring ideal condition
at every `k` with `41472 * C * 243 ^ k < 256 ^ k`. -/
theorem waringIdeal_of_abcCubed {C : ℝ} (hC : 0 ≤ C) (h : AbcCubed C) {k : ℕ}
    (hk : 41472 * C * 243 ^ k < 256 ^ k) : WaringIdeal k := by
  by_contra hW
  have hlt : 2 ^ k < 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k := not_le.mp hW
  -- The coprime triple of Step 2, with `q = 3 ^ k / 2 ^ k`, `r = 3 ^ k % 2 ^ k`.
  obtain ⟨a, b, m, ha, hb, hm, hab, hsum, hbq, hmq, hrad⟩ :=
    exists_triple (Nat.div_add_mod (3 ^ k) (2 ^ k)) (Nat.mod_lt _ (by positivity)) hlt
  -- The abc hypothesis for this triple.
  have habc := h a b (m * 2 ^ k) ha hb hab hsum
  -- `(q + 1) * 2 ^ k ≤ 3 ^ k + 2 ^ k ≤ 2 * 3 ^ k`.
  have hq : (3 ^ k / 2 ^ k + 1) * 2 ^ k ≤ 2 * 3 ^ k := by
    have h1 : 3 ^ k / 2 ^ k * 2 ^ k ≤ 3 ^ k := Nat.div_mul_le_self _ _
    have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    linarith
  -- Transfer to the reals and apply Step 3.
  have key : ((2 : ℝ) ^ k) ^ 8 ≤ 41472 * C * ((3 : ℝ) ^ k) ^ 5 :=
    real_core (Q := ((3 ^ k / 2 ^ k + 1 : ℕ) : ℝ)) (B := (b : ℝ)) (M := (m : ℝ))
      (R := ((radical (a * b * (m * 2 ^ k)) : ℕ) : ℝ))
      hC (by positivity) (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hbq)
      (by exact_mod_cast hmq) (by positivity) (by exact_mod_cast hrad)
      (by exact_mod_cast hq) (by push_cast at habc; exact habc)
  -- `(2 ^ k) ^ 8 = 256 ^ k` and `(3 ^ k) ^ 5 = 243 ^ k`.
  have e1 : ((2 : ℝ) ^ k) ^ 8 = 256 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : ((3 : ℝ) ^ k) ^ 5 = 243 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, e2] at key
  exact absurd key (not_le.mpr hk)

/-! ### Claim B -/

/-- The shape of `Theorems.abc_explicit` (lsernau/abc-lean) at a fixed `n`, with the
constant `exp D`. -/
def AbcExplicitShape (n : ℕ) (D : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ Real.exp D * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / (n + 1) : ℝ)

/-- **Claim B.** Cubing the inequality with real exponent `1 + 1 / (2 + 1) = 4 / 3`. -/
theorem abcCubed_of_shape {D : ℝ} (h : AbcExplicitShape 2 D) : AbcCubed (Real.exp (3 * D)) := by
  intro a b c ha hb hab hsum
  have h1 := h a b c ha hb hab hsum
  have hR0 : (0 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((radical (a * b * c) : ℕ) : ℝ) = R at h1 hR0 ⊢
  -- Cube both sides (both are nonnegative).
  have h2 : (c : ℝ) ^ 3 ≤ (Real.exp D * R ^ (1 + 1 / (((2 : ℕ) : ℝ) + 1))) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) h1 3
  -- `(R ^ (4/3)) ^ 3 = R ^ 4`.
  have h3 : (R ^ (1 + 1 / (((2 : ℕ) : ℝ) + 1))) ^ 3 = R ^ 4 := by
    have he : (1 + 1 / (((2 : ℕ) : ℝ) + 1)) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, he, Real.rpow_natCast]
  -- `(exp D) ^ 3 = exp (3 D)`.
  have h4 : Real.exp D ^ 3 = Real.exp (3 * D) := by
    rw [← Real.exp_nat_mul]; norm_num
  calc (c : ℝ) ^ 3 ≤ (Real.exp D * R ^ (1 + 1 / (((2 : ℕ) : ℝ) + 1))) ^ 3 := h2
    _ = Real.exp D ^ 3 * (R ^ (1 + 1 / (((2 : ℕ) : ℝ) + 1))) ^ 3 := mul_pow _ _ _
    _ = Real.exp (3 * D) * R ^ 4 := by rw [h3, h4]

/-! ### Claim C -/

/-- `e ^ 3 * 243 ^ 58 ≤ 256 ^ 58`, i.e. `e ^ 3 ≤ (256 / 243) ^ 58 ≈ 20.5`, since
`e < 2.7182818286` gives `e ^ 3 < 20.09`. -/
lemma exp_three_mul_le : Real.exp 3 * 243 ^ 58 ≤ 256 ^ 58 := by
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  rw [h1]
  calc Real.exp 1 ^ 3 * 243 ^ 58 ≤ (2.7182818286 : ℝ) ^ 3 * 243 ^ 58 := by gcongr
    -- A comparison of explicit rational numbers.
    _ ≤ 256 ^ 58 := by norm_num

/-- `41472 * 243 ^ j < 256 ^ j` for `j ≥ 218`, i.e. `41472 < (256 / 243) ^ 218 ≈ 85900`.
Done in `ℕ`, where the comparison at `j = 218` is a plain computation. -/
lemma const_nat {j : ℕ} (hj : 218 ≤ j) : 41472 * 243 ^ j < 256 ^ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h0 : 41472 * 243 ^ 218 < 256 ^ 218 := by norm_num
  have h1 : 243 ^ i ≤ 256 ^ i := Nat.pow_le_pow_left (by norm_num) i
  calc 41472 * 243 ^ (218 + i) = 41472 * 243 ^ 218 * 243 ^ i := by rw [pow_add, mul_assoc]
    _ < 256 ^ 218 * 256 ^ i := Nat.mul_lt_mul_of_lt_of_le h0 h1 (by positivity)
    _ = 256 ^ (218 + i) := by rw [pow_add]

/-- The same inequality in `ℝ`. -/
lemma const_lt {j : ℕ} (hj : 218 ≤ j) : (41472 : ℝ) * 243 ^ j < 256 ^ j := by
  exact_mod_cast const_nat hj

/-- **Claim C.** The explicit threshold: `58 * D + 218 ≤ k` makes the hypothesis of
Claim A hold with `C = exp (3 * D)`. -/
theorem threshold_ineq {D k : ℕ} (hk : 58 * D + 218 ≤ k) :
    41472 * Real.exp (3 * (D : ℝ)) * 243 ^ k < (256 : ℝ) ^ k := by
  -- Write `k = 58 * D + j` with `j ≥ 218`.
  obtain ⟨j, rfl, hj⟩ : ∃ j, k = 58 * D + j ∧ 218 ≤ j := ⟨k - 58 * D, by omega, by omega⟩
  -- `exp (3 D) * 243 ^ (58 D) = (e ^ 3 * 243 ^ 58) ^ D ≤ (256 ^ 58) ^ D`.
  have h1 : Real.exp (3 * (D : ℝ)) * 243 ^ (58 * D) ≤ 256 ^ (58 * D) := by
    have h0 : Real.exp (3 * (D : ℝ)) = Real.exp 3 ^ D := by
      rw [← Real.exp_nat_mul, mul_comm]
    calc Real.exp (3 * (D : ℝ)) * 243 ^ (58 * D) = (Real.exp 3 * 243 ^ 58) ^ D := by
          rw [h0, mul_pow, ← pow_mul]
      _ ≤ ((256 : ℝ) ^ 58) ^ D := pow_le_pow_left₀ (by positivity) exp_three_mul_le D
      _ = 256 ^ (58 * D) := by rw [← pow_mul]
  -- Multiply with `41472 * 243 ^ j < 256 ^ j`.
  calc 41472 * Real.exp (3 * (D : ℝ)) * 243 ^ (58 * D + j)
      = Real.exp (3 * (D : ℝ)) * 243 ^ (58 * D) * (41472 * 243 ^ j) := by
        rw [pow_add]; ring
    _ < 256 ^ (58 * D) * 256 ^ j := mul_lt_mul' h1 (const_lt hj) (by positivity) (by positivity)
    _ = 256 ^ (58 * D + j) := by rw [pow_add]

/-! ### The thresholds -/

/-- An abc inequality `c ≤ exp D * rad (a b c) ^ (4/3)` with a natural number `D` gives the
Waring ideal condition for all `k ≥ 58 * D + 218`. -/
theorem waringIdeal_of_shape {D : ℕ} (h : AbcExplicitShape 2 D) {k : ℕ}
    (hk : 58 * D + 218 ≤ k) : WaringIdeal k :=
  waringIdeal_of_abcCubed (Real.exp_pos _).le (abcCubed_of_shape h) (threshold_ineq hk)

/-- Same with any double-exponential constant `D = 2 ^ 2 ^ e`, `e ≥ 3`: threshold
`2 ^ (2 ^ e + 6)`. -/
theorem waringIdeal_of_doubleExp {e : ℕ} (he : 3 ≤ e)
    (h : AbcExplicitShape 2 ((2 : ℝ) ^ 2 ^ e)) {k : ℕ} (hk : 2 ^ (2 ^ e + 6) ≤ k) :
    WaringIdeal k := by
  -- The constant is the cast of the natural number `2 ^ 2 ^ e`.
  have hcast : ((2 ^ 2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ 2 ^ e := by push_cast; rfl
  have h' : AbcExplicitShape 2 ((2 ^ 2 ^ e : ℕ) : ℝ) := by rw [hcast]; exact h
  refine waringIdeal_of_shape h' (le_trans ?_ hk)
  -- `58 * N + 218 ≤ 64 * N` for `N = 2 ^ 2 ^ e ≥ 2 ^ 8 = 256`.
  have h8 : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h256 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h8
  have hN : 256 ≤ 2 ^ 2 ^ e := le_trans (by norm_num) h256
  have h64 : 2 ^ (2 ^ e + 6) = 64 * 2 ^ 2 ^ e := by rw [pow_add]; ring
  rw [h64]
  generalize 2 ^ 2 ^ e = N at hN ⊢
  omega

/-- With the upstream constant `D = 2 ^ 2 ^ 113` (`n = 2` in `exp (2 ^ 2 ^ (12 n + 89))`). -/
theorem waringIdeal_of_upstream_shape (h : AbcExplicitShape 2 ((2 : ℝ) ^ 2 ^ 113)) {k : ℕ}
    (hk : 2 ^ (2 ^ 113 + 6) ≤ k) : WaringIdeal k :=
  waringIdeal_of_doubleExp (e := 113) (by norm_num) h hk

/-! ### The bridge from the upstream statement -/

/-- The statement of `Theorems.abc_explicit` (lsernau/abc-lean), as a hypothesis. -/
def UpstreamAbcExplicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ}, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

/-- The upstream statement at `n = 2` is literally `AbcExplicitShape 2 (2 ^ 2 ^ 113)`
(only `12 * 2 + 89 = 113` has to be evaluated). -/
theorem abcExplicitShape_of_upstream (h : UpstreamAbcExplicit) :
    AbcExplicitShape 2 ((2 : ℝ) ^ 2 ^ 113) :=
  fun _ _ _ ha hb hco hadd => h 2 ha hb hco hadd

/-- Conditional on the upstream statement: the Waring ideal condition holds for all
`k ≥ 2 ^ (2 ^ 113 + 6)`. -/
theorem waringIdeal_of_upstream (h : UpstreamAbcExplicit) {k : ℕ}
    (hk : 2 ^ (2 ^ 113 + 6) ≤ k) : WaringIdeal k :=
  waringIdeal_of_upstream_shape (abcExplicitShape_of_upstream h) hk

/-! ### Sanity checks: the definition matches the classical table for small `k` -/

example : (3 ^ 4 / 2 ^ 4, 3 ^ 4 % 2 ^ 4) = (5, 1) := by decide  -- 81 = 5 * 16 + 1
example : WaringIdeal 1 := by decide
example : WaringIdeal 2 := by decide
example : WaringIdeal 3 := by decide
example : WaringIdeal 4 := by decide  -- 1 + 5 ≤ 16
example : WaringIdeal 5 := by decide
example : WaringIdeal 6 := by decide
example : WaringIdeal 7 := by decide
example : WaringIdeal 8 := by decide
example : WaringIdeal 9 := by decide
example : WaringIdeal 10 := by decide
example : WaringIdeal 11 := by decide
example : WaringIdeal 12 := by decide

/-- The condition holds for every `k ≤ 12` (including the trivial case `k = 0`). -/
theorem waringIdeal_of_le_twelve : ∀ k ≤ 12, WaringIdeal k := by decide

end PostAbc

#print axioms PostAbc.waringIdeal_of_abcCubed
#print axioms PostAbc.abcCubed_of_shape
#print axioms PostAbc.waringIdeal_of_shape
#print axioms PostAbc.waringIdeal_of_upstream_shape
#print axioms PostAbc.waringIdeal_of_doubleExp
#print axioms PostAbc.threshold_ineq
#print axioms PostAbc.waringIdeal_of_upstream

/-
Intended bridge (requires lsernau/abc-lean; not compiled here):

  import MahlerWaring
  -- plus the upstream module providing `Theorems.abc_explicit`

  open PostAbc in
  theorem waringIdeal_unconditional_of_upstream {k : ℕ} (hk : 2 ^ (2 ^ 113 + 6) ≤ k) :
      WaringIdeal k :=
    waringIdeal_of_upstream_shape
      (fun _ _ _ ha hb hco hadd => Theorems.abc_explicit 2 ha hb hco hadd) hk

  -- equivalently: `waringIdeal_of_upstream Theorems.abc_explicit hk`
-/
