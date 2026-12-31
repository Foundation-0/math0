import PadicValuation

/-!
# Weil–étale determinant comparison and the archimedean barrier

Over a function field `𝔽_q(C)` the leading term of the L-function is an
exact determinant comparison: with `q = p₀^f`, arithmetic Frobenius `γ`,
`L*(1)/(log q)^r = q^b · R_F · N(1/q) / |T(𝔽_q)|²`, and the characteristic
prime contributes the slope correction `v_ℓ N(1/q) = v_ℓ|D^γ| − 1_{ℓ=p₀}·f·h`
with slope balance `χ + d = b − h`.  Over `ℚ` there is no archimedean
Frobenius: a finite Dirichlet series in `a^{-s}` is periodic with imaginary
period `2π/log a`, which forces rational log ratios between distinct good
primes — impossible by unique factorization.  We formalize the number-theoretic
core of both statements.
-/

namespace BsdValuationBridge

/-! ## 1. Primes and prime powers (Euclid-style, since Pure `Init` has no
`Nat.Prime`) -/

/-- Prime predicate via Euclid's property (packages `Euclid` from
`PadicValuation` with `1 < p`). -/
structure Prime (p : Nat) where
  one_lt : 1 < p
  euclid : Euclid p

/-- A prime dividing a positive power divides the base. -/
theorem Prime.dvd_of_dvd_pow {p a n : Nat} (hp : Prime p) (h : p ∣ a ^ (n + 1)) :
    p ∣ a := by
  induction n with
  | zero =>
    rw [Nat.pow_one] at h
    exact h
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rcases hp.euclid _ _ h with (h' | h'')
    · exact ih h'
    · exact h''

/-- Two primes dividing each other are equal. -/
theorem Prime.eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) : p = q := by
  have hkeep := h
  rcases h with ⟨k, hk⟩
  have hq' : q ∣ p * k := by
    rw [← hk]
    exact Nat.dvd_refl _
  rcases hq.euclid _ _ hq' with (hqp | hqk)
  · exact Nat.dvd_antisymm hkeep hqp
  · rcases hqk with ⟨j, hj⟩
    -- q = p*k and k = q*j  →  q = q*(p*j)  →  1 = p*j  →  p ∣ 1, contradiction
    have hq0 : 0 < q := by
      have := hq.one_lt
      omega
    have heq : q = q * (p * j) := by
      calc
        q = p * k := hk
        _ = p * (q * j) := by rw [hj]
        _ = q * (p * j) := by ac_rfl
    have hqq : q * 1 = q * (p * j) := by
      calc
        q * 1 = q := by simp
        _ = q * (p * j) := heq
    have hone : 1 = p * j := Nat.eq_of_mul_eq_mul_left hq0 hqq
    have hp1 : p ∣ 1 := by
      rw [hone]
      exact Nat.dvd_mul_right p j
    have hple : p ≤ 1 := Nat.le_of_dvd (by decide) hp1
    have := hp.one_lt
    omega

/-- Distinct primes have distinct positive powers: `p^m = q^n` with
`m, n ≥ 1` forces `p = q` (unique factorization core). -/
theorem prime_pow_injective {p q m n : Nat} (hp : Prime p) (hq : Prime q)
    (hm : 0 < m) (hn : 0 < n) (h : p ^ m = q ^ n) : p = q := by
  apply Prime.eq_of_dvd hp hq
  -- goal: p ∣ q
  have hpq : p ∣ q ^ n := by
    rw [← h]
    have h1m : 1 ≤ m := by omega
    have hpow : p ^ 1 ∣ p ^ m := Nat.pow_dvd_pow p h1m
    rwa [Nat.pow_one] at hpow
  rcases n with (rfl | k)
  · omega
  · exact hp.dvd_of_dvd_pow hpq

/-! ## 2. The archimedean barrier: no finite Frobenius method over `ℚ`

A finite rational expression in `a^{-s}` (`a > 1` an integer) is periodic in
`s` with imaginary period `2π/log a`.  If it agreed with `L(E,s)` in a
half-plane, uniqueness of Dirichlet series would force `n^{2πi/log a} = 1`
for every `n` with nonzero coefficient, i.e. `log n / log a ∈ ℚ`.  Two
distinct good primes `ℓ₁, ℓ₂` would then have rational log ratio, giving
`ℓ₁^M = ℓ₂^N` with `M,N ≥ 1` — impossible by `prime_pow_injective`. -/

/-- **Barrier core.**  If `ℓ₁` and `ℓ₂` are distinct primes whose logs are
both commensurable with `log a` (i.e. `ℓ₁^m₁ = a^n₁` and `ℓ₂^m₂ = a^n₂` with
positive exponents), we reach a contradiction. -/
theorem archimedean_barrier {a l₁ l₂ m₁ n₁ m₂ n₂ : Nat}
    (h1 : Prime l₁) (h2 : Prime l₂) (hne : l₁ ≠ l₂)
    (hm₁ : 0 < m₁) (hn₁ : 0 < n₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂)
    (e₁ : l₁ ^ m₁ = a ^ n₁) (e₂ : l₂ ^ m₂ = a ^ n₂) : False := by
  have h : l₁ ^ (m₁ * n₂) = l₂ ^ (m₂ * n₁) := by
    calc
      l₁ ^ (m₁ * n₂) = (l₁ ^ m₁) ^ n₂ := by rw [Nat.pow_mul]
      _ = (a ^ n₁) ^ n₂ := by rw [e₁]
      _ = a ^ (n₁ * n₂) := by rw [Nat.pow_mul]
      _ = a ^ (n₂ * n₁) := by rw [Nat.mul_comm n₁ n₂]
      _ = (a ^ n₂) ^ n₁ := by rw [Nat.pow_mul]
      _ = (l₂ ^ m₂) ^ n₁ := by rw [← e₂]
      _ = l₂ ^ (m₂ * n₁) := by rw [Nat.pow_mul]
  have hpos₁ : 0 < m₁ * n₂ := Nat.mul_pos hm₁ hn₂
  have hpos₂ : 0 < m₂ * n₁ := Nat.mul_pos hm₂ hn₁
  exact hne (prime_pow_injective h1 h2 hpos₁ hpos₂ h)

/-- Boolean primality test (trial division) for decided checks. -/
def primeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p + 1)).all (fun d =>
    decide (d ≤ 1) || decide (p ≤ d) || !(p % d == 0))

/-- Decided face of the barrier: no two distinct primes `≤ 20` have a common
power with exponents in `[1,8]`. -/
theorem barrier_decided :
    (List.range 21).all (fun p =>
      (List.range 21).all (fun q =>
        (List.range 8).all (fun m =>
          (List.range 8).all (fun n =>
            !(primeBool p && primeBool q && !(p == q) && (p ^ (m + 1) == q ^ (n + 1))))))) = true := by
  decide

/-! ## 3. Function-field determinant comparison

Over `𝔽_q(C)` with `q = p₀^f`: the analytic leading term is
`L*(1)/(log q)^r = q^b · R_F · N(1/q) / |T(𝔽_q)|²` and the arithmetic
(Weil–étale Euler characteristic) value is `q^(χ+d) · R_F · |D^γ| / |T|²`;
the comparison `N(1/q) = q^(χ+d−b) · |D^γ|` is forced by rationality plus the
valuation law `v_ℓ N(1/q) = v_ℓ|D^γ| − 1_{ℓ=p₀}·f·h` with slope balance
`χ + d = b − h`. -/

/-- **Slope balance as a power identity.**  If `χ + d + h = b` then
`q^χ · q^d · q^h = q^b` — the `q^(χ+d)` arithmetic factor and the `q^h`
characteristic-prime correction combine exactly into the analytic `q^b`. -/
theorem slope_balance_pow (q chi d h b : Nat) (hbal : chi + d + h = b) :
    q ^ chi * q ^ d * q ^ h = q ^ b := by
  rw [← Nat.pow_add, ← Nat.pow_add, hbal]

/-- **Characteristic-prime correction, exact face.**  For the test
polynomial `N(u) = 1 − u + q²u²` (Newton slopes 0 and 2), `N(1/q) = (2q−1)/q`
has valuation exactly `−f` at `p₀` when `q = p₀^f`: the numerator `2q−1` is a
`p₀`-unit while the denominator carries the full `f`.  This is the term that
an argument using only the characteristic-prime Tate lattice misses. -/
theorem test_poly_char_prime (p₀ f : Nat) (hp : 2 ≤ p₀) (hf : 0 < f) :
    (vp p₀ (2 * p₀ ^ f - 1) : Int) - (vp p₀ (p₀ ^ f) : Int) = -(f : Int) := by
  have hden : vp p₀ (p₀ ^ f) = f := vp_pow p₀ f hp hf
  have hnum : vp p₀ (2 * p₀ ^ f - 1) = 0 := by
    apply vp_eq_zero_of_not_dvd
    intro hdiv
    have hpf : p₀ ∣ p₀ ^ f := by
      have h : p₀ ^ 1 ∣ p₀ ^ f := Nat.pow_dvd_pow p₀ (by omega : 1 ≤ f)
      rwa [Nat.pow_one] at h
    have h2q : p₀ ∣ 2 * p₀ ^ f := by
      rw [Nat.mul_comm]
      exact Nat.dvd_trans hpf (Nat.dvd_mul_right _ _)
    have hX : 1 ≤ 2 * p₀ ^ f := by
      have h1 : 1 ≤ p₀ ^ f := Nat.one_le_pow f p₀ (by omega)
      omega
    have hsub : 2 * p₀ ^ f - (2 * p₀ ^ f - 1) = 1 := by omega
    have hdvd1 : p₀ ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub h2q hdiv
    have hple : p₀ ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  rw [hnum, hden]
  omega

/-- Decided instances of the characteristic-prime correction. -/
theorem test_poly_char_prime_decided :
    ((vp 3 (2 * 3 ^ 2 - 1) : Int) - (vp 3 (3 ^ 2) : Int) = -2) ∧
    ((vp 2 (2 * 2 ^ 3 - 1) : Int) - (vp 2 (2 ^ 3) : Int) = -3) ∧
    ((vp 5 (2 * 5 ^ 1 - 1) : Int) - (vp 5 (5 ^ 1) : Int) = -1) := by
  decide

/-- **The comparison identity as an exponent law.**  Rationality of the
cofactor `N(1/q)` together with the valuation law at every `ℓ` (including the
characteristic correction `−f·h` at `ℓ = p₀`) and the slope balance
`χ + d = b − h` forces `N(1/q) = q^(−h) · |D^γ|`: the valuations agree at
all primes and both sides are positive rationals.  We record the exponent
bookkeeping as an exact identity. -/
theorem comparison_exponent_law (chi d b h f vD vN : Int)
    (hbal : chi + d = b - h) (hcorr : vN = vD - f * h) :
    (chi + d - b : Int) = -h ∧ vN - vD = -(f * h) := by
  constructor <;> omega

end BsdValuationBridge
