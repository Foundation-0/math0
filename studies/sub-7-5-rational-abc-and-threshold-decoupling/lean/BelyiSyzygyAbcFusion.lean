import Sub74ProjectiveAbc

/-!
# Belyi–Syzygy × Sub-7.375 `abc` Fusion

This module fuses the **Belyi–Syzygy Master Criterion** (`Q_syz(Φ; S) = d / w > 1 ↔ s + 2 g_X > 2 + R_out`)
with the unconditional sub-7.375 rational `abc` theorems proven in `Sub74ProjectiveAbc` on stock
upstream `lsernau/abc-lean`.

Whereas standalone Belyi–Syzygy formalizations keep the analytic `abc` height inequality as an
external hypothesis, this module discharges that inequality using the `Sub74ProjectiveAbc` theorems
(which inherit the validity of the pinned upstream engine). **Scope:** the Fermat–Catalan, Beal,
Pillai–Catalan and Hall cutoffs below are direct corollaries of those `abc` theorems and use no
`BelyiSyzygyCert`. `master_belyi_syzygy_*` is conditional on a supplied `BelyiSyzygyCert`, whose
Riemann–Hurwitz identity is a structure field (`hrh`), not derived here. The Chebyshev, elliptic
duplication and binomial-block cutoffs are *conditional templates*: they take the scale
realization (`h_ge`, `rad_le`) as hypotheses, and the certificates `chebyshevCert` etc. are chosen
numerical tuples with no proved link to the named identities. Families:
- General `BelyiSyzygyCert` covers (`master_belyi_syzygy_abc_cutoff`, `master_belyi_syzygy_L_le`)
- **Generalized Fermat–Catalan** (`A x^p + B y^q = C z^r`, `1/p + 1/q + 1/r < 1` ⇒ `≤ 41/42`,
  `n = 41`, **`E(41) = 383`**)
- **Generalized Beal / Tijdeman–Zagier** (`p, q, r ≥ 3`, not all `3` ⇒ `≤ 11/12`, `n = 11`,
  **`E(11) = 157`**)
- **Effective Pillai–Tijdeman & Catalan–Tijdeman** (`A x^p - B y^q = K`, `p, q ≥ 2`, not both `2`
  ⇒ `≤ 5/6`, `n = 5`, **`E(5) = 110`**)
- **Effective Hall's Conjecture** (`|x^3 - y^2| ≥ c x^{1/2 - ε}`, general `n ≥ 5`, plus explicit
  `7/26 > 1/4` exponent at `n = 11`, **`E(11) = 157`**)
- **Conditional templates** (hypothesis-parametrized, family names are indicative only):
  Chebyshev-type tuple (`Q_syz = 4j / (4j - 1)`, `n = 4j - 1`),
  elliptic-duplication-type tuple (`Q_syz = 16/15`, `n = 15`, **`E(15) = 187`**), and
  binomial-block-type tuple (`Q_syz = 4/3`, `n = 3`, **`E(3) = 94`**)
- **Boundary sharpness negative control** (`Q_syz ≤ 1` cannot bound `L`; see
  `boundary_witnesses_Q_eq_one` for exactly what is proved).
-/

open Real UniqueFactorizationMonoid Sub74ProjectiveAbc

noncomputable section

namespace BelyiSyzygyAbcFusion

/-! ### Section 1: Radical Arithmetic Helpers & Universal Reciprocal Gaps -/

private lemma list_prod_dvd_of_pairwise_coprime {l : List ℕ} {M : ℕ}
    (hpair : l.Pairwise Nat.Coprime) (hdvd : ∀ p ∈ l, p ∣ M) : l.prod ∣ M := by
  induction l with
  | nil => exact one_dvd M
  | cons a t ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.prod_cons]
    have ht : t.prod ∣ M := ih hpair.2 (fun p hp ↦ hdvd p (List.mem_cons_of_mem a hp))
    have hcop : a.Coprime t.prod := by
      have h1 : ∀ x ∈ t, a.Coprime x := hpair.1
      clear ih hdvd ht hpair
      induction t with
      | nil => exact Nat.coprime_one_right a
      | cons b s ihs =>
        rw [List.prod_cons]
        exact (h1 b (List.mem_cons_self ..)).mul_right
          (ihs fun x hx ↦ h1 x (List.mem_cons_of_mem b hx))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (List.mem_cons_self ..)) ht

/-- The radical of a product divides the product of the radicals, hence `radical (x * y) ≤ radical x * radical y`. -/
theorem radical_mul_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    radical (x * y) ≤ radical x * radical y := by
  have hpos : 0 < radical x * radical y :=
    mul_pos (Nat.pos_of_ne_zero radical_ne_zero) (Nat.pos_of_ne_zero radical_ne_zero)
  refine Nat.le_of_dvd hpos ?_
  -- Every prime dividing `x * y` divides `x` or `y`, hence divides `radical x * radical y`.
  have hsf : Squarefree (radical (x * y)) := squarefree_radical
  have hdvd_p : ∀ p : ℕ, p.Prime → p ∣ radical (x * y) → p ∣ radical x * radical y := by
    intro p hp hp_rad
    have hp_xy : p ∣ x * y := (dvd_radical_iff_of_irreducible hp (mul_ne_zero hx.ne' hy.ne')).mp hp_rad
    rcases hp.dvd_mul.mp hp_xy with hpx | hpy
    · exact dvd_mul_of_dvd_left
        ((dvd_radical_iff_of_irreducible hp hx.ne').mpr hpx) _
    · exact dvd_mul_of_dvd_right
        ((dvd_radical_iff_of_irreducible hp hy.ne').mpr hpy) _
  -- A squarefree natural number divides `M` iff every prime dividing it divides `M`.
  exact (Nat.squarefree_iff_nodup_primeFactorsList (radical_ne_zero (a := x * y))).mp hsf
    |> fun hnodup ↦ by
      have hprod : (radical (x * y)).primeFactorsList.prod = radical (x * y) :=
        Nat.prod_primeFactorsList radical_ne_zero
      rw [← hprod]
      have hpair : (radical (x * y)).primeFactorsList.Pairwise Nat.Coprime :=
        hnodup.imp_of_mem fun {p q} hp hq hne ↦
          (Nat.prime_of_mem_primeFactorsList hp).coprime_iff_not_dvd.mpr fun hd ↦
            hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactorsList hp)
              (Nat.prime_of_mem_primeFactorsList hq)).mp hd)
      exact list_prod_dvd_of_pairwise_coprime hpair fun p hp ↦
        hdvd_p p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

/-- For `0 < x` and any `k : ℕ`, `radical (x ^ k) ≤ x`. -/
theorem radical_pow_le {x : ℕ} (hx : 0 < x) (k : ℕ) :
    radical (x ^ k) ≤ x := by
  refine Nat.le_of_dvd hx ?_
  have hsf : Squarefree (radical (x ^ k)) := squarefree_radical
  have hnodup := (Nat.squarefree_iff_nodup_primeFactorsList (radical_ne_zero (a := x ^ k))).mp hsf
  have hprod : (radical (x ^ k)).primeFactorsList.prod = radical (x ^ k) :=
    Nat.prod_primeFactorsList radical_ne_zero
  rw [← hprod]
  have hpair : (radical (x ^ k)).primeFactorsList.Pairwise Nat.Coprime :=
    hnodup.imp_of_mem fun {p q} hp hq hne ↦
      (Nat.prime_of_mem_primeFactorsList hp).coprime_iff_not_dvd.mpr fun hd ↦
        hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactorsList hp)
          (Nat.prime_of_mem_primeFactorsList hq)).mp hd)
  exact list_prod_dvd_of_pairwise_coprime hpair fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactorsList hp
    have hp_rad := Nat.dvd_of_mem_primeFactorsList hp
    have hp_xk : p ∣ x ^ k :=
      (dvd_radical_iff_of_irreducible hp_pr (pow_ne_zero k hx.ne')).mp hp_rad
    exact hp_pr.dvd_of_dvd_pow hp_xk

/-- For `0 < x`, `radical x ≤ x`. -/
theorem radical_le_self {x : ℕ} (hx : 0 < x) : radical x ≤ x := by
  simpa using radical_pow_le hx 1

/-- Radical upper bound for generalized Fermat–Catalan triples `A x^p, B y^q, C z^r`. -/
theorem radical_fermat_catalan_le {A B C x y z : ℕ} (p q r : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    radical (A * x ^ p * (B * y ^ q) * (C * z ^ r)) ≤ A * B * C * x * y * z := by
  have h1 := radical_mul_le (x := A * x ^ p * (B * y ^ q)) (y := C * z ^ r) (by positivity) (by positivity)
  have h2 := radical_mul_le (x := A * x ^ p) (y := B * y ^ q) (by positivity) (by positivity)
  have hA' := radical_mul_le hA (pow_pos hx p)
  have hB' := radical_mul_le hB (pow_pos hy q)
  have hC' := radical_mul_le hC (pow_pos hz r)
  have rA := radical_le_self hA
  have rB := radical_le_self hB
  have rC := radical_le_self hC
  have rx := radical_pow_le hx p
  have ry := radical_pow_le hy q
  have rz := radical_pow_le hz r
  calc radical (A * x ^ p * (B * y ^ q) * (C * z ^ r))
      ≤ radical (A * x ^ p * (B * y ^ q)) * radical (C * z ^ r) := h1
    _ ≤ (radical (A * x ^ p) * radical (B * y ^ q)) * radical (C * z ^ r) :=
        Nat.mul_le_mul_right _ h2
    _ ≤ ((radical A * radical (x ^ p)) * (radical B * radical (y ^ q))) *
          (radical C * radical (z ^ r)) := by gcongr
    _ ≤ ((A * x) * (B * y)) * (C * z) := by gcongr
    _ = A * B * C * x * y * z := by ring

/-- **Universal Fermat–Catalan Reciprocal Gap (`41 / 42`):**
For all integers `p, q, r ≥ 2`, if `1/p + 1/q + 1/r < 1`, then `1/p + 1/q + 1/r ≤ 41/42`.
(Sharp at `{p, q, r} = {2, 3, 7}`.) -/
theorem reciprocal_sum_le_41_42 {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hlt : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hmain : ∀ a b c : ℕ, 2 ≤ a → a ≤ b → b ≤ c →
      (1 : ℝ) / a + 1 / b + 1 / c < 1 → (1 : ℝ) / a + 1 / b + 1 / c ≤ 41 / 42 := by
    intro a b c ha hab hbc hlt'
    have h4 : a < 4 → b < 7 → (1 : ℝ) / a + 1 / b + 1 / c ≤ 41 / 42 := by
      intro ha4 hb7
      interval_cases a
      · interval_cases b
        · -- a = 2, b = 2: 1/2 + 1/2 + 1/c > 1, impossible!
          have : (0 : ℝ) < 1 / (c : ℝ) := by positivity
          linarith
        · -- a = 2, b = 3: need 1/c < 1/6, so c ≥ 7!
          have hc7 : 7 ≤ c := by
            by_contra hc; push Not at hc
            interval_cases c <;> norm_num at hlt'
          have : (1 : ℝ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (mod_cast hc7)
          linarith
        · -- a = 2, b = 4: need 1/c < 1/4, so c ≥ 5!
          have hc5 : 5 ≤ c := by
            by_contra hc; push Not at hc
            interval_cases c; norm_num at hlt'
          have : (1 : ℝ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (mod_cast hc5)
          linarith
        · -- a = 2, b = 5: c ≥ 5, 1/2 + 1/5 + 1/5 = 9/10 ≤ 41/42!
          have : (1 : ℝ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (mod_cast hbc)
          linarith
        · -- a = 2, b = 6: c ≥ 6, 1/2 + 1/6 + 1/6 = 5/6 ≤ 41/42!
          have : (1 : ℝ) / c ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (mod_cast hbc)
          linarith
      · interval_cases b
        · -- a = 3, b = 3: need 1/c < 1/3, so c ≥ 4!
          have hc4 : 4 ≤ c := by
            by_contra hc; push Not at hc
            interval_cases c; norm_num at hlt'
          have : (1 : ℝ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hc4)
          linarith
        · -- a = 3, b = 4: c ≥ 4, 1/3 + 1/4 + 1/4 = 5/6 ≤ 41/42!
          have : (1 : ℝ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hbc)
          linarith
        · -- a = 3, b = 5: c ≥ 5
          have : (1 : ℝ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (mod_cast hbc)
          linarith
        · -- a = 3, b = 6: c ≥ 6
          have : (1 : ℝ) / c ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (mod_cast hbc)
          linarith
    by_cases ha4 : a < 4
    · by_cases hb7 : b < 7
      · exact h4 ha4 hb7
      · push Not at hb7
        have h1 : (1 : ℝ) / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (mod_cast ha)
        have h2 : (1 : ℝ) / b ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (mod_cast hb7)
        have h3 : (1 : ℝ) / c ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (mod_cast (hb7.trans hbc))
        linarith
    · push Not at ha4
      have h1 : (1 : ℝ) / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast ha4)
      have h2 : (1 : ℝ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast (ha4.trans hab))
      have h3 : (1 : ℝ) / c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast ((ha4.trans hab).trans hbc))
      linarith
  -- Sort `(p, q, r)` into nondecreasing order by case analysis.
  rcases le_total p q with hpq | hqp <;>
  rcases le_total q r with hqr | hrq <;>
  rcases le_total p r with hpr | hrp
  · exact hmain p q r hp hpq hqr hlt
  · exact hmain p q r hp hpq hqr hlt
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain p r q hp hpr hrq (by linarith)
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain r p q hr hrp hpq (by linarith)
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain q p r hq hqp hpr (by linarith)
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain q r p hq hqr hrp (by linarith)
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain q p r hq hqp hpr (by linarith)
  · simpa [add_assoc, add_comm, add_left_comm] using
      hmain r q p hr hrq hqp (by linarith)

/-- **Universal Beal Reciprocal Gap (`11 / 12`):**
For all integers `p, q, r ≥ 3` not all equal to `3`, `1/p + 1/q + 1/r ≤ 11/12`.
(Sharp at `{p, q, r} = {3, 3, 4}`.) -/
theorem beal_reciprocal_sum_le_11_12 {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hne : ¬(p = 3 ∧ q = 3 ∧ r = 3)) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 11 / 12 := by
  have h1 : (1 : ℝ) / p ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (mod_cast hp)
  have h2 : (1 : ℝ) / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (mod_cast hq)
  have h3 : (1 : ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (mod_cast hr)
  have hex4 : 4 ≤ p ∨ 4 ≤ q ∨ 4 ≤ r := by omega
  rcases hex4 with hp4 | hq4 | hr4
  · have : (1 : ℝ) / p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hp4)
    linarith
  · have : (1 : ℝ) / q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hq4)
    linarith
  · have : (1 : ℝ) / r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (mod_cast hr4)
    linarith

/-- **Universal Pillai–Catalan Reciprocal Gap (`5 / 6`):**
For all integers `p, q ≥ 2` not both equal to `2`, `1/p + 1/q ≤ 5/6`. -/
theorem pillai_reciprocal_sum_le_5_6 {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hne : ¬(p = 2 ∧ q = 2)) :
    (1 : ℝ) / p + 1 / q ≤ 5 / 6 := by
  have h1 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (mod_cast hp)
  have h2 : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (mod_cast hq)
  have hex3 : 3 ≤ p ∨ 3 ≤ q := by omega
  rcases hex3 with hp3 | hq3
  · have : (1 : ℝ) / p ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (mod_cast hp3)
    linarith
  · have : (1 : ℝ) / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (mod_cast hq3)
    linarith

/-! ### Section 2: Belyi–Syzygy Master Criterion × Sub-7.375 `abc` Fusion -/

/-- **Belyi–Syzygy Certificate:**
A three-fibre Belyi-type cover of degree `d` on a curve of genus `gX` with outside ramification
`Rout` and marked-factor savings `s` fixes the radical weight `w` by the Riemann–Hurwitz identity
`w + s + 2 * gX = d + 2 + Rout`. -/
structure BelyiSyzygyCert where
  d : ℕ
  w : ℕ
  s : ℕ
  gX : ℕ
  Rout : ℕ
  hw_pos : 0 < w
  hrh : w + s + 2 * gX = d + 2 + Rout

namespace BelyiSyzygyCert

/-- **Belyi–Syzygy Master Criterion:**
The syzygy quality ratio `Q_syz = d / w` exceeds `1` if and only if marked-factor savings plus
`2 * g_X` strictly exceed `2 + R_out`. -/
theorem Q_syz_gt_one_iff (cert : BelyiSyzygyCert) :
    (1 : ℝ) < (cert.d : ℝ) / (cert.w : ℝ) ↔ 2 + cert.Rout < cert.s + 2 * cert.gX := by
  have hw : (0 : ℝ) < (cert.w : ℝ) := mod_cast cert.hw_pos
  rw [one_lt_div hw]
  constructor
  · intro h
    have hnat : cert.w < cert.d := by exact_mod_cast h
    have := cert.hrh; omega
  · intro h
    have hnat : cert.w < cert.d := by have := cert.hrh; omega
    exact_mod_cast hnat

/-- Canonical minimal admissible `abc` index `n = w / (d - w)` satisfying
`1 + 1 / (n + 1) < d / w` whenever `w < d`. -/
def canonicalN (cert : BelyiSyzygyCert) : ℕ := cert.w / (cert.d - cert.w)

theorem canonicalN_admissible (cert : BelyiSyzygyCert) (hgt : 2 + cert.Rout < cert.s + 2 * cert.gX) :
    1 + 1 / ((cert.canonicalN : ℝ) + 1) < (cert.d : ℝ) / (cert.w : ℝ) := by
  have hwd : cert.w < cert.d := by have := cert.hrh; omega
  have hgap : 0 < cert.d - cert.w := by omega
  have hdiv : cert.w < (cert.canonicalN + 1) * (cert.d - cert.w) := by
    dsimp [canonicalN]
    have h1 := Nat.div_add_mod cert.w (cert.d - cert.w)
    have h2 := Nat.mod_lt cert.w hgap
    nlinarith
  have hw_pos : (0 : ℝ) < (cert.w : ℝ) := mod_cast cert.hw_pos
  have hn1_pos : (0 : ℝ) < (cert.canonicalN : ℝ) + 1 := by positivity
  have hcast : (cert.w : ℝ) < ((cert.canonicalN : ℝ) + 1) * ((cert.d : ℝ) - (cert.w : ℝ)) := by
    have hsub : ((cert.d - cert.w : ℕ) : ℝ) = (cert.d : ℝ) - (cert.w : ℝ) := Nat.cast_sub hwd.le
    rw [← hsub]; exact_mod_cast hdiv
  rw [show (1 : ℝ) + 1 / ((cert.canonicalN : ℝ) + 1) = ((cert.canonicalN : ℝ) + 2) / ((cert.canonicalN : ℝ) + 1) by
    field_simp [hn1_pos.ne']; ring]
  rw [div_lt_div_iff₀ hn1_pos hw_pos]
  linarith

end BelyiSyzygyCert

/-- **Master Belyi–Syzygy × Sub-7.375 `abc` Fusion Theorem (conditional on the supplied cert and scale hypotheses):**
For ANY `cert : BelyiSyzygyCert` with `s + 2 g_X > 2 + R_out`, ANY `n : ℕ` satisfying
`1 + 1 / (n + 1) < d / w`, and ANY coprime triple `a + b = c` realizing the syzygy at scale `L`
(`d L - a₀ ≤ log c` and `log rad(a b c) ≤ w L + b₀`), the scale `L` is unconditionally bounded
above with the exact `11799 / 1600 = 7.374375` double-exponential height cutoff. -/
theorem master_belyi_syzygy_abc_cutoff (cert : BelyiSyzygyCert) (n : ℕ)
    (hadm : (1 : ℝ) + 1 / ((n : ℝ) + 1) < (cert.d : ℝ) / (cert.w : ℝ))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c)
    {L a₀ b₀ : ℝ}
    (h_ge : (cert.d : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ (cert.w : ℝ) * L + b₀) :
    0 < (cert.d : ℝ) - (1 + 1 / ((n : ℝ) + 1)) * (cert.w : ℝ) ∧
    ((cert.d : ℝ) - (1 + 1 / ((n : ℝ) + 1)) * (cert.w : ℝ)) * L ≤
      2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) +
        a₀ + (1 + 1 / ((n : ℝ) + 1)) * b₀ := by
  have hw : (0 : ℝ) < (cert.w : ℝ) := mod_cast cert.hw_pos
  have hpos : 0 < (cert.d : ℝ) - (1 + 1 / ((n : ℝ) + 1)) * (cert.w : ℝ) := by
    have := (lt_div_iff₀ hw).mp hadm
    linarith
  have habc := abc_log_le_exact_slope_11799_1600 n ha hb coprime add_eq
  have hlam : 0 ≤ (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left rad_le hlam
  exact ⟨hpos, by linarith⟩

/-- Explicit solved-for-`L` version of `master_belyi_syzygy_abc_cutoff` at the canonical index
`n = cert.canonicalN`. -/
theorem master_belyi_syzygy_L_le (cert : BelyiSyzygyCert)
    (hgt : 2 + cert.Rout < cert.s + 2 * cert.gX)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c)
    {L a₀ b₀ : ℝ}
    (h_ge : (cert.d : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ (cert.w : ℝ) * L + b₀) :
    L ≤ (2 ^ 2 ^ (11799 * cert.canonicalN / 1600 + 3 * Nat.log 2 (cert.canonicalN + 2) + 74) +
          a₀ + (1 + 1 / ((cert.canonicalN : ℝ) + 1)) * b₀) /
        ((cert.d : ℝ) - (1 + 1 / ((cert.canonicalN : ℝ) + 1)) * (cert.w : ℝ)) := by
  have hadm := cert.canonicalN_admissible hgt
  have ⟨hden_pos, hbound⟩ :=
    master_belyi_syzygy_abc_cutoff cert cert.canonicalN hadm ha hb coprime add_eq h_ge rad_le
  rw [le_div_iff₀' hden_pos]
  exact hbound

/-- Point-evaluated `BelyiSyzygyCert` fusion template (plugs in sharp point cutoffs `E(n)`). -/
theorem master_belyi_syzygy_of_point_abc (cert : BelyiSyzygyCert) {n E : ℕ}
    {a b c : ℕ}
    (habc : Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ E)
    {L a₀ b₀ : ℝ}
    (h_ge : (cert.d : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ (cert.w : ℝ) * L + b₀) :
    ((cert.d : ℝ) - (1 + 1 / ((n : ℝ) + 1)) * (cert.w : ℝ)) * L ≤
      2 ^ 2 ^ E + a₀ + (1 + 1 / ((n : ℝ) + 1)) * b₀ := by
  have hlam : 0 ≤ (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left rad_le hlam
  linarith

/-! ### Section 3: Direct Explicit Diophantine Cutoffs Across Classic Families -/

/-- **Direct (relative to the pinned upstream engine) Generalized Fermat–Catalan Cutoff (`E(41) = 383`):**
For positive integers `A, B, C, x, y, z, p, q, r` with `p, q, r ≥ 2`, `1/p + 1/q + 1/r < 1`,
`A x^p` coprime to `B y^q`, and `A x^p + B y^q = C z^r`:
`log (C z^r) ≤ 1764 * 2 ^ 2 ^ 383 + 1806 * log (A B C)`.
(Cutting the double-exponential cutoff from `408` at the three-puncture wall and `581` upstream down to `383`.) -/
theorem fermat_catalan_log_cutoff {A B C x y z p q r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hhyp : (1 : ℝ) / p + 1 / q + 1 / r < 1)
    (hcop : (A * x ^ p).Coprime (B * y ^ q))
    (heq : A * x ^ p + B * y ^ q = C * z ^ r) :
    Real.log ((C * z ^ r : ℕ) : ℝ) ≤ 1764 * 2 ^ 2 ^ 383 + 1806 * Real.log ((A * B * C : ℕ) : ℝ) := by
  have hgap := reciprocal_sum_le_41_42 hp hq hr hhyp
  have hrad_nat := radical_fermat_catalan_le p q r hA hB hC hx hy hz
  have hrad_log : Real.log (radical (A * x ^ p * (B * y ^ q) * (C * z ^ r)) : ℕ) ≤
      Real.log ((A * B * C : ℕ) : ℝ) + (41 / 42 : ℝ) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
    have h1 : Real.log (radical (A * x ^ p * (B * y ^ q) * (C * z ^ r)) : ℕ) ≤
        Real.log ((A * B * C * x * y * z : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero)
        (Nat.cast_le.mpr hrad_nat)
    have h2 : Real.log ((A * B * C * x * y * z : ℕ) : ℝ) =
        Real.log ((A * B * C : ℕ) : ℝ) + Real.log x + Real.log y + Real.log z := by
      have hcast : ((A * B * C * x * y * z : ℕ) : ℝ) =
          (((A * B * C : ℕ) : ℝ) * (x : ℝ)) * (y : ℝ) * (z : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hxp : Real.log x ≤ (1 / (p : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : x ^ p ≤ C * z ^ r := by
        calc x ^ p ≤ A * x ^ p := Nat.le_mul_of_pos_left _ hA
          _ ≤ C * z ^ r := by omega
      have hlog := Real.log_le_log (by positivity) (show ((x ^ p : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]
      exact hlog
    have hyq : Real.log y ≤ (1 / (q : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : y ^ q ≤ C * z ^ r := by
        calc y ^ q ≤ B * y ^ q := Nat.le_mul_of_pos_left _ hB
          _ ≤ C * z ^ r := by omega
      have hlog := Real.log_le_log (by positivity) (show ((y ^ q : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]
      exact hlog
    have hzr : Real.log z ≤ (1 / (r : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : z ^ r ≤ C * z ^ r := Nat.le_mul_of_pos_left _ hC
      have hlog := Real.log_le_log (by positivity) (show ((z ^ r : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]
      exact hlog
    have hL_nn : 0 ≤ Real.log ((C * z ^ r : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (show 0 < C * z ^ r by positivity))
    have hsum : Real.log x + Real.log y + Real.log z ≤
        ((1 : ℝ) / p + 1 / q + 1 / r) * Real.log ((C * z ^ r : ℕ) : ℝ) := by linarith
    have h41 : ((1 : ℝ) / p + 1 / q + 1 / r) * Real.log ((C * z ^ r : ℕ) : ℝ) ≤
        (41 / 42 : ℝ) * Real.log ((C * z ^ r : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hgap hL_nn
    linarith
  have habc := abc_log_le_n41 (a := A * x ^ p) (b := B * y ^ q) (c := C * z ^ r)
    (by positivity) (by positivity) hcop heq
  have hcoef : (1 : ℝ) + 1 / ((41 : ℝ) + 1) = 43 / 42 := by norm_num
  rw [hcoef] at habc
  generalize (2 : ℝ) ^ 2 ^ 383 = D at habc ⊢
  linarith

/-- **Direct Generalized Beal Cutoff (`E(11) = 157`):**
For positive integers `A, B, C, x, y, z, p, q, r` with `p, q, r ≥ 3`, not all `3`, `A x^p` coprime
to `B y^q`, and `A x^p + B y^q = C z^r`:
`log (C z^r) ≤ 144 * 2 ^ 2 ^ 157 + 156 * log (A B C)`. -/
theorem generalized_beal_log_cutoff {A B C x y z p q r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hne : ¬(p = 3 ∧ q = 3 ∧ r = 3))
    (hcop : (A * x ^ p).Coprime (B * y ^ q))
    (heq : A * x ^ p + B * y ^ q = C * z ^ r) :
    Real.log ((C * z ^ r : ℕ) : ℝ) ≤ 144 * 2 ^ 2 ^ 157 + 156 * Real.log ((A * B * C : ℕ) : ℝ) := by
  have hgap := beal_reciprocal_sum_le_11_12 hp hq hr hne
  have hrad_nat := radical_fermat_catalan_le p q r hA hB hC hx hy hz
  have hrad_log : Real.log (radical (A * x ^ p * (B * y ^ q) * (C * z ^ r)) : ℕ) ≤
      Real.log ((A * B * C : ℕ) : ℝ) + (11 / 12 : ℝ) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
    have h1 : Real.log (radical (A * x ^ p * (B * y ^ q) * (C * z ^ r)) : ℕ) ≤
        Real.log ((A * B * C * x * y * z : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero)
        (Nat.cast_le.mpr hrad_nat)
    have h2 : Real.log ((A * B * C * x * y * z : ℕ) : ℝ) =
        Real.log ((A * B * C : ℕ) : ℝ) + Real.log x + Real.log y + Real.log z := by
      have hcast : ((A * B * C * x * y * z : ℕ) : ℝ) =
          (((A * B * C : ℕ) : ℝ) * (x : ℝ)) * (y : ℝ) * (z : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hxp : Real.log x ≤ (1 / (p : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : x ^ p ≤ C * z ^ r := (Nat.le_mul_of_pos_left _ hA).trans (by omega)
      have hlog := Real.log_le_log (by positivity) (show ((x ^ p : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hlog
    have hyq : Real.log y ≤ (1 / (q : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : y ^ q ≤ C * z ^ r := (Nat.le_mul_of_pos_left _ hB).trans (by omega)
      have hlog := Real.log_le_log (by positivity) (show ((y ^ q : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hlog
    have hzr : Real.log z ≤ (1 / (r : ℝ)) * Real.log ((C * z ^ r : ℕ) : ℝ) := by
      have hle : z ^ r ≤ C * z ^ r := Nat.le_mul_of_pos_left _ hC
      have hlog := Real.log_le_log (by positivity) (show ((z ^ r : ℕ) : ℝ) ≤ (C * z ^ r : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hlog
    have hL_nn : 0 ≤ Real.log ((C * z ^ r : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (show 0 < C * z ^ r by positivity))
    have h11 : ((1 : ℝ) / p + 1 / q + 1 / r) * Real.log ((C * z ^ r : ℕ) : ℝ) ≤
        (11 / 12 : ℝ) * Real.log ((C * z ^ r : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hgap hL_nn
    linarith
  have habc := abc_log_le_n11 (a := A * x ^ p) (b := B * y ^ q) (c := C * z ^ r)
    (by positivity) (by positivity) hcop heq
  have hcoef : (1 : ℝ) + 1 / ((11 : ℝ) + 1) = 13 / 12 := by norm_num
  rw [hcoef] at habc
  generalize (2 : ℝ) ^ 2 ^ 157 = D at habc ⊢
  linarith

/-- Pure Beal specialization (`A = B = C = 1`, `x^p + y^q = z^r`, `E(11) = 157`). -/
theorem pure_beal_log_cutoff {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hne : ¬(p = 3 ∧ q = 3 ∧ r = 3))
    (hcop : x.Coprime y) (heq : x ^ p + y ^ q = z ^ r) :
    Real.log ((z ^ r : ℕ) : ℝ) ≤ 144 * 2 ^ 2 ^ 157 := by
  have hcop' : (1 * x ^ p).Coprime (1 * y ^ q) := by simpa using (hcop.pow p q)
  have h := generalized_beal_log_cutoff one_pos one_pos one_pos hx hy hz hp hq hr hne hcop' (by simpa using heq)
  simpa using h

/-- **Direct Effective Pillai–Tijdeman Cutoff (`E(5) = 110`):**
For positive integers `A, B, K, x, y, p, q` with `p, q ≥ 2`, not both `2`, `B y^q` coprime to `K`,
and `B y^q + K = A x^p`:
`log (A x^p) ≤ 36 * 2 ^ 2 ^ 110 + 42 * log (A B K)`. -/
theorem pillai_tijdeman_log_cutoff {A B K x y p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hx : 0 < x) (hy : 0 < y)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : ¬(p = 2 ∧ q = 2))
    (hcop : (B * y ^ q).Coprime K) (heq : B * y ^ q + K = A * x ^ p) :
    Real.log ((A * x ^ p : ℕ) : ℝ) ≤ 36 * 2 ^ 2 ^ 110 + 42 * Real.log ((A * B * K : ℕ) : ℝ) := by
  have hgap := pillai_reciprocal_sum_le_5_6 hp hq hne
  have hrad_nat : radical (B * y ^ q * K * (A * x ^ p)) ≤ A * B * K * x * y := by
    have h1 := radical_mul_le (x := B * y ^ q * K) (y := A * x ^ p) (by positivity) (by positivity)
    have h2 := radical_mul_le (x := B * y ^ q) (y := K) (by positivity) hK
    have hB' := radical_mul_le hB (pow_pos hy q)
    have hA' := radical_mul_le hA (pow_pos hx p)
    have rA := radical_le_self hA
    have rB := radical_le_self hB
    have rK := radical_le_self hK
    have rx := radical_pow_le hx p
    have ry := radical_pow_le hy q
    calc radical (B * y ^ q * K * (A * x ^ p))
        ≤ radical (B * y ^ q * K) * radical (A * x ^ p) := h1
      _ ≤ (radical (B * y ^ q) * radical K) * radical (A * x ^ p) := Nat.mul_le_mul_right _ h2
      _ ≤ ((radical B * radical (y ^ q)) * radical K) * (radical A * radical (x ^ p)) := by gcongr
      _ ≤ ((B * y) * K) * (A * x) := by gcongr
      _ = A * B * K * x * y := by ring
  have hrad_log : Real.log (radical (B * y ^ q * K * (A * x ^ p)) : ℕ) ≤
      Real.log ((A * B * K : ℕ) : ℝ) + (5 / 6 : ℝ) * Real.log ((A * x ^ p : ℕ) : ℝ) := by
    have h1 : Real.log (radical (B * y ^ q * K * (A * x ^ p)) : ℕ) ≤
        Real.log ((A * B * K * x * y : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero)
        (Nat.cast_le.mpr hrad_nat)
    have h2 : Real.log ((A * B * K * x * y : ℕ) : ℝ) =
        Real.log ((A * B * K : ℕ) : ℝ) + Real.log x + Real.log y := by
      have hcast : ((A * B * K * x * y : ℕ) : ℝ) =
          (((A * B * K : ℕ) : ℝ) * (x : ℝ)) * (y : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hxp : Real.log x ≤ (1 / (p : ℝ)) * Real.log ((A * x ^ p : ℕ) : ℝ) := by
      have hle : x ^ p ≤ A * x ^ p := Nat.le_mul_of_pos_left _ hA
      have hlog := Real.log_le_log (by positivity) (show ((x ^ p : ℕ) : ℝ) ≤ (A * x ^ p : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hlog
    have hyq : Real.log y ≤ (1 / (q : ℝ)) * Real.log ((A * x ^ p : ℕ) : ℝ) := by
      have hle : y ^ q ≤ A * x ^ p := (Nat.le_mul_of_pos_left _ hB).trans (by omega)
      have hlog := Real.log_le_log (by positivity) (show ((y ^ q : ℕ) : ℝ) ≤ (A * x ^ p : ℕ) by exact_mod_cast hle)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]; exact hlog
    have hL_nn : 0 ≤ Real.log ((A * x ^ p : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (show 0 < A * x ^ p by positivity))
    have h56 : ((1 : ℝ) / p + 1 / q) * Real.log ((A * x ^ p : ℕ) : ℝ) ≤
        (5 / 6 : ℝ) * Real.log ((A * x ^ p : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hgap hL_nn
    linarith
  have habc := abc_log_le_n5 (a := B * y ^ q) (b := K) (c := A * x ^ p)
    (by positivity) hK hcop heq
  have hcoef : (1 : ℝ) + 1 / ((5 : ℝ) + 1) = 7 / 6 := by norm_num
  rw [hcoef] at habc
  generalize (2 : ℝ) ^ 2 ^ 110 = D at habc ⊢
  linarith

/-- Catalan specialization (`x^p - y^q = 1`, `E(5) = 110`). -/
theorem catalan_log_cutoff {x y p q : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : ¬(p = 2 ∧ q = 2)) (heq : y ^ q + 1 = x ^ p) :
    Real.log ((x ^ p : ℕ) : ℝ) ≤ 36 * 2 ^ 2 ^ 110 := by
  have h := pillai_tijdeman_log_cutoff one_pos one_pos one_pos hx hy hp hq hne
    (by simp) (by simpa using heq)
  simpa using h

/-- **Direct Effective Hall's Conjecture (All `n ≥ 5`, Exact `11799 / 1600` Constant):**
For coprime `x^3` and `y^2` with `y^2 + k = x^3` (or `x^3 + k = y^2`, `k > 0`):
`((n - 4) / (6 * (n + 2))) * log (max (x^3) (y^2)) ≤ log k + ((n + 1) / (n + 2)) * 2^2^E(n)`,
approaching `|x^3 - y^2| ≥ c_ε * x^{1/2 - ε}` as `n → ∞`. -/
theorem effective_hall_cutoff (n : ℕ) (hn : 5 ≤ n) {x y k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hk : 0 < k) (hcop : x.Coprime y)
    (heq : y ^ 2 + k = x ^ 3 ∨ x ^ 3 + k = y ^ 2) :
    0 < (((n : ℝ) - 4) / (6 * ((n : ℝ) + 2))) ∧
    (((n : ℝ) - 4) / (6 * ((n : ℝ) + 2))) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ≤
      Real.log (k : ℝ) + (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
        2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) := by
  have hrad_common (a b c : ℕ) (hab : a * b * c = x ^ 3 * y ^ 2 * k) :
      Real.log (radical (a * b * c) : ℕ) ≤
        (5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ) := by
    rw [hab]
    have hrad : radical (x ^ 3 * y ^ 2 * k) ≤ x * y * k := by
      have h1 := radical_mul_le (x := x ^ 3 * y ^ 2) (y := k) (by positivity) hk
      have h2 := radical_mul_le (x := x ^ 3) (y := y ^ 2) (by positivity) (by positivity)
      calc radical (x ^ 3 * y ^ 2 * k)
          ≤ (radical (x ^ 3) * radical (y ^ 2)) * radical k := h1.trans (Nat.mul_le_mul_right _ h2)
        _ ≤ (x * y) * k := by
            gcongr
            · exact radical_pow_le hx 3
            · exact radical_pow_le hy 2
            · exact radical_le_self hk
    have hlog1 : Real.log (radical (x ^ 3 * y ^ 2 * k) : ℕ) ≤ Real.log ((x * y * k : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero) (Nat.cast_le.mpr hrad)
    have hlog2 : Real.log ((x * y * k : ℕ) : ℝ) = Real.log x + Real.log y + Real.log k := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have hx3 : Real.log x ≤ (1 / 3 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) (show ((x ^ 3 : ℕ) : ℝ) ≤ (max (x ^ 3) (y ^ 2) : ℕ) by exact_mod_cast le_max_left _ _)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith
    have hy2 : Real.log y ≤ (1 / 2 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) (show ((y ^ 2 : ℕ) : ℝ) ≤ (max (x ^ 3) (y ^ 2) : ℕ) by exact_mod_cast le_max_right _ _)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith
    linarith
  have hstep : Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ≤
      (1 + 1 / ((n : ℝ) + 1)) * ((5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ)) +
        2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) := by
    rcases heq with h1 | h2
    · have hmax : max (x ^ 3) (y ^ 2) = x ^ 3 := max_eq_left (by omega)
      have hcop_yk : (y ^ 2).Coprime k := by
        have hxy : (y ^ 2).Coprime (x ^ 3) := (hcop.symm).pow 2 3
        have h3 : (y ^ 2).Coprime (y ^ 2 + k) := h1 ▸ hxy
        exact Nat.coprime_self_add_right.mp h3
      have habc := abc_log_le_exact_slope_11799_1600 n (pow_pos hy 2) hk hcop_yk h1
      have hrad := hrad_common (y ^ 2) k (x ^ 3) (by ring)
      rw [hmax]
      have hlam : 0 ≤ (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hrad hlam
      rw [hmax] at this
      linarith
    · have hmax : max (x ^ 3) (y ^ 2) = y ^ 2 := max_eq_right (by omega)
      have hcop_xk : (x ^ 3).Coprime k := by
        have hxy : (x ^ 3).Coprime (y ^ 2) := hcop.pow 3 2
        have h3 : (x ^ 3).Coprime (x ^ 3 + k) := h2 ▸ hxy
        exact Nat.coprime_self_add_right.mp h3
      have habc := abc_log_le_exact_slope_11799_1600 n (pow_pos hx 3) hk hcop_xk h2
      have hrad := hrad_common (x ^ 3) k (y ^ 2) (by ring)
      rw [hmax]
      have hlam : 0 ≤ (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hrad hlam
      rw [hmax] at this
      linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlam : (1 : ℝ) + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    field_simp [hn1.ne']; ring
  rw [hlam] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) by positivity)
  have hcancel : (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) = 1 := by
    field_simp [hn1.ne', hn2.ne']
  have hlhs : (((n : ℝ) + 1) / ((n : ℝ) + 2)) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) -
      (5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) =
      (((n : ℝ) - 4) / (6 * ((n : ℝ) + 2))) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
    field_simp [hn2.ne']; ring
  have hrhs_eq : (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
      (((n : ℝ) + 2) / ((n : ℝ) + 1) * ((5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ)) +
        2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74)) =
      (5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ) +
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * 2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) := by
    have hdist : (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
        ((((n : ℝ) + 2) / ((n : ℝ) + 1)) * ((5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ))) =
        (5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ) := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [mul_add, hdist]
  have hcoef_pos : 0 < (((n : ℝ) - 4) / (6 * ((n : ℝ) + 2))) := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := mod_cast hn
    exact div_pos (by linarith) (by positivity)
  exact ⟨hcoef_pos, by linarith⟩

/-- **Explicit Effective Hall `7/26 > 1/4` Cutoff at `E(11) = 157`:**
`(7 / 26) * log x ≤ log |x^3 - y^2| + 2 ^ 2 ^ 157` for all coprime `x, y > 0` with `x^3 ≠ y^2`. -/
theorem effective_hall_n11_cutoff {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hcop : x.Coprime y) (heq : y ^ 2 + k = x ^ 3 ∨ x ^ 3 + k = y ^ 2) :
    (7 / 26 : ℝ) * Real.log (x : ℝ) ≤ Real.log (k : ℝ) + (12 / 13 : ℝ) * 2 ^ 2 ^ 157 := by
  have hstep : Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ≤
      (13 / 12 : ℝ) * ((5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ)) +
        2 ^ 2 ^ 157 := by
    have hrad_common (a b c : ℕ) (hab : a * b * c = x ^ 3 * y ^ 2 * k) :
        Real.log (radical (a * b * c) : ℕ) ≤
          (5 / 6 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) + Real.log (k : ℝ) := by
      rw [hab]
      have hrad : radical (x ^ 3 * y ^ 2 * k) ≤ x * y * k := by
        have h1 := radical_mul_le (x := x ^ 3 * y ^ 2) (y := k) (by positivity) hk
        have h2 := radical_mul_le (x := x ^ 3) (y := y ^ 2) (by positivity) (by positivity)
        calc radical (x ^ 3 * y ^ 2 * k)
            ≤ (radical (x ^ 3) * radical (y ^ 2)) * radical k := h1.trans (Nat.mul_le_mul_right _ h2)
          _ ≤ (x * y) * k := by
              gcongr
              · exact radical_pow_le hx 3
              · exact radical_pow_le hy 2
              · exact radical_le_self hk
      have hlog1 : Real.log (radical (x ^ 3 * y ^ 2 * k) : ℕ) ≤ Real.log ((x * y * k : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero) (Nat.cast_le.mpr hrad)
      have hlog2 : Real.log ((x * y * k : ℕ) : ℝ) = Real.log x + Real.log y + Real.log k := by
        push_cast
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      have hx3 : Real.log x ≤ (1 / 3 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
        have h := Real.log_le_log (by positivity) (show ((x ^ 3 : ℕ) : ℝ) ≤ (max (x ^ 3) (y ^ 2) : ℕ) by exact_mod_cast le_max_left _ _)
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith
      have hy2 : Real.log y ≤ (1 / 2 : ℝ) * Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
        have h := Real.log_le_log (by positivity) (show ((y ^ 2 : ℕ) : ℝ) ≤ (max (x ^ 3) (y ^ 2) : ℕ) by exact_mod_cast le_max_right _ _)
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith
      linarith
    have hcoef : (1 : ℝ) + 1 / ((11 : ℝ) + 1) = 13 / 12 := by norm_num
    rcases heq with h1 | h2
    · have hmax : max (x ^ 3) (y ^ 2) = x ^ 3 := max_eq_left (by omega)
      have hcop_yk : (y ^ 2).Coprime k :=
        Nat.coprime_self_add_right.mp (h1 ▸ (hcop.symm).pow 2 3)
      have habc := abc_log_le_n11 (pow_pos hy 2) hk hcop_yk h1
      rw [hcoef] at habc
      have hrad := hrad_common (y ^ 2) k (x ^ 3) (by ring)
      rw [hmax] at hrad ⊢
      generalize (2 : ℝ) ^ 2 ^ 157 = D at habc ⊢
      linarith
    · have hmax : max (x ^ 3) (y ^ 2) = y ^ 2 := max_eq_right (by omega)
      have hcop_xk : (x ^ 3).Coprime k :=
        Nat.coprime_self_add_right.mp (h2 ▸ hcop.pow 3 2)
      have habc := abc_log_le_n11 (pow_pos hx 3) hk hcop_xk h2
      rw [hcoef] at habc
      have hrad := hrad_common (x ^ 3) k (y ^ 2) (by ring)
      rw [hmax] at hrad ⊢
      generalize (2 : ℝ) ^ 2 ^ 157 = D at habc ⊢
      linarith
  generalize (2 : ℝ) ^ 2 ^ 157 = D at hstep ⊢
  have hx_le : 3 * Real.log (x : ℝ) ≤ Real.log ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) := by
    have h := Real.log_le_log (by positivity) (show ((x ^ 3 : ℕ) : ℝ) ≤ (max (x ^ 3) (y ^ 2) : ℕ) by exact_mod_cast le_max_left _ _)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h; linarith only [h]
  linarith

/-! ### Section 4: Concrete Belyi–Syzygy Families & Boundary Sharpness Controls -/

/-- All-order Chebyshev Belyi–Syzygy certificate (`j ≥ 1`, `d = 4 j`, `w = 4 j - 1`, `Q_syz = 4j / (4j - 1)`). -/
def chebyshevCert (j : ℕ) (hj : 1 ≤ j) : BelyiSyzygyCert where
  d := 4 * j
  w := 4 * j - 1
  s := 3
  gX := 0
  Rout := 0
  hw_pos := by omega
  hrh := by omega

/-- **Conditional template** (not an unconditional Chebyshev result): given any scale `L` and
constants `a₀ b₀` with `4j·L - a₀ ≤ log c` and `log rad(abc) ≤ (4j-1)·L + b₀` (hypotheses `h_ge`,
`rad_le`), `L` is bounded with exact `11799/1600` slope at `n = 4j - 1`. `chebyshevCert` is a chosen
tuple `(d, w, s, gX, Rout) = (4j, 4j-1, 3, 0, 0)` with no proved link to the Chebyshev identity;
for `T_j² = 1 + (X² - 1) U_{j-1}²` the radical degree equals the degree (radical quality 1), so this
tuple should not be read as describing that identity. -/
theorem chebyshev_belyi_syzygy_cutoff (j : ℕ) (hj : 1 ≤ j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c)
    {L a₀ b₀ : ℝ}
    (h_ge : ((4 * j : ℕ) : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ ((4 * j - 1 : ℕ) : ℝ) * L + b₀) :
    (1 / ((4 * j : ℕ) : ℝ)) * L ≤
      2 ^ 2 ^ (11799 * (4 * j - 1) / 1600 + 3 * Nat.log 2 (4 * j + 1) + 74) +
        a₀ + (1 + 1 / ((4 * j : ℕ) : ℝ)) * b₀ := by
  let cert := chebyshevCert j hj
  have hcan : cert.canonicalN = 4 * j - 1 := by
    dsimp [BelyiSyzygyCert.canonicalN, cert, chebyshevCert]
    have h1 : 4 * j - (4 * j - 1) = 1 := by omega
    rw [h1, Nat.div_one]
  have hadm := cert.canonicalN_admissible (by dsimp [cert, chebyshevCert]; omega)
  rw [hcan] at hadm
  have hraw := (master_belyi_syzygy_abc_cutoff cert (4 * j - 1) hadm ha hb coprime add_eq h_ge rad_le).2
  have hcast1 : ((4 * j - 1 : ℕ) : ℝ) + 1 = ((4 * j : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * j - 1 + 1 = 4 * j by omega)
  have hcast2 : 4 * j - 1 + 2 = 4 * j + 1 := by omega
  have hgap_eq : ((4 * j : ℕ) : ℝ) - (1 + 1 / ((4 * j : ℕ) : ℝ)) * ((4 * j - 1 : ℕ) : ℝ) =
      1 / ((4 * j : ℕ) : ℝ) := by
    have h4j : (0 : ℝ) < ((4 * j : ℕ) : ℝ) := by positivity
    have hsub : ((4 * j - 1 : ℕ) : ℝ) = ((4 * j : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hsub]; field_simp [h4j.ne']; ring
  dsimp [cert, chebyshevCert] at hraw
  rw [hcast1, hcast2, hgap_eq] at hraw
  exact hraw

/-- Elliptic duplication Belyi–Syzygy certificate (`d = 16`, `w = 15`, `Q_syz = 16 / 15`, `n = 15`). -/
def ellipticDuplicationCert : BelyiSyzygyCert where
  d := 16
  w := 15
  s := 3
  gX := 0
  Rout := 0
  hw_pos := by omega
  hrh := by omega

/-- **Conditional template** (hypotheses `h_ge`, `rad_le`; no proved link to an elliptic duplication
relation) at point **`E(15) = 187`**:
`(1 / 16) * L ≤ 2 ^ 2 ^ 187 + a₀ + (17 / 16) * b₀`. -/
theorem elliptic_duplication_cutoff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) {L a₀ b₀ : ℝ}
    (h_ge : (16 : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ (15 : ℝ) * L + b₀) :
    (1 / 16 : ℝ) * L ≤ 2 ^ 2 ^ 187 + a₀ + (17 / 16 : ℝ) * b₀ := by
  have h := master_belyi_syzygy_of_point_abc ellipticDuplicationCert
    (abc_log_le_n15 ha hb coprime add_eq) (by simpa [ellipticDuplicationCert] using h_ge)
    (by simpa [ellipticDuplicationCert] using rad_le)
  dsimp [ellipticDuplicationCert] at h
  generalize (2 : ℝ) ^ 2 ^ 187 = D at h ⊢
  norm_num at h
  linarith

/-- Binomial-block / Erdős #364 Belyi–Syzygy certificate (`d = 4`, `w = 3`, `Q_syz = 4 / 3`, `n = 3`). -/
def binomialBlockCert : BelyiSyzygyCert where
  d := 4
  w := 3
  s := 3
  gX := 0
  Rout := 0
  hw_pos := by omega
  hrh := by omega

/-- **Conditional template** (hypotheses `h_ge`, `rad_le`; no proved link to binomial-block / Erdős #364
triples) at point **`E(3) = 94`**:
`(1 / 4) * L ≤ 2 ^ 2 ^ 94 + a₀ + (5 / 4) * b₀`. -/
theorem binomial_block_cutoff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) {L a₀ b₀ : ℝ}
    (h_ge : (4 : ℝ) * L - a₀ ≤ Real.log c)
    (rad_le : Real.log (radical (a * b * c) : ℕ) ≤ (3 : ℝ) * L + b₀) :
    (1 / 4 : ℝ) * L ≤ 2 ^ 2 ^ 94 + a₀ + (5 / 4 : ℝ) * b₀ := by
  have h := master_belyi_syzygy_of_point_abc binomialBlockCert
    (abc_log_le_n3 ha hb coprime add_eq) (by simpa [binomialBlockCert] using h_ge)
    (by simpa [binomialBlockCert] using rad_le)
  dsimp [binomialBlockCert] at h
  generalize (2 : ℝ) ^ 2 ^ 94 = D at h ⊢
  norm_num at h
  linarith

/-- **Sharpness Negative Control at `Q_syz ≤ 1`:**
Whenever `s + 2 * g_X ≤ 2 + R_out` (so `Q_syz = d / w ≤ 1`), for EVERY `abc` slope `λ ≥ 1`, EVERY
additive constant `E ≥ 0`, and EVERY scale `L ≥ 0`, the exact realizations `(h, ρ) = (d L, w L)`
satisfy `h ≤ λ * ρ + E`. Thus NO `abc` bound of slope `≥ 1` can bound `L` at `Q_syz = 1`
(covering Beal `(3,3,3)`, Fermat–Catalan `(2,3,6)` & `(2,4,4)`, Hall `β = 1/2`, and van Doorn `θ = 1/2`). -/
theorem belyi_syzygy_sharpness_at_boundary (cert : BelyiSyzygyCert)
    (hcrit : cert.s + 2 * cert.gX ≤ 2 + cert.Rout) :
    (cert.d : ℝ) / (cert.w : ℝ) ≤ 1 ∧
    ∀ (lam E L : ℝ), 1 ≤ lam → 0 ≤ E → 0 ≤ L →
      (cert.d : ℝ) * L ≤ lam * ((cert.w : ℝ) * L) + E := by
  have hd_le_w : cert.d ≤ cert.w := by have := cert.hrh; omega
  have hw_pos : (0 : ℝ) < (cert.w : ℝ) := mod_cast cert.hw_pos
  have hd_le_w' : (cert.d : ℝ) ≤ (cert.w : ℝ) := mod_cast hd_le_w
  refine ⟨(div_le_one hw_pos).mpr hd_le_w', fun lam E L hlam hE hL ↦ ?_⟩
  have hwL : 0 ≤ (cert.w : ℝ) * L := mul_nonneg hw_pos.le hL
  nlinarith

/-- Concrete `Q_syz = 1` boundary data: four rational-sum identities (`1/3+1/3+1/3`, `1/2+1/3+1/6`,
`1/2+1/4+1/4`, `1/3+1/2+1/6`, all `= 1`) and one `BelyiSyzygyCert` with
`(d, w, s, gX, Rout) = (2, 2, 2, 0, 0)`. No `BelyiSyzygyCert` is constructed for Beal,
Fermat–Catalan or Hall here, and the rational sums are not tied to a syzygy; the Beal, Fermat–Catalan
and Hall exponent sums are only the familiar boundary exponent triples. -/
theorem boundary_witnesses_Q_eq_one :
    ((1 : ℚ) / 3 + 1 / 3 + 1 / 3 = 1) ∧
    ((1 : ℚ) / 2 + 1 / 3 + 1 / 6 = 1) ∧
    ((1 : ℚ) / 2 + 1 / 4 + 1 / 4 = 1) ∧
    ((1 : ℚ) / 3 + 1 / 2 + 1 / 6 = 1) ∧
    (∃ cert : BelyiSyzygyCert, cert.d = 2 ∧ cert.w = 2 ∧ cert.s = 2 ∧ cert.gX = 0 ∧ cert.Rout = 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact ⟨⟨2, 2, 2, 0, 0, by omega, by omega⟩, rfl, rfl, rfl, rfl, rfl⟩

end BelyiSyzygyAbcFusion
