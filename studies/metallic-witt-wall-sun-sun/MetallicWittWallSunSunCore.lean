import Init

/-!
# Universal Metallic-Clock Witt-Carry Matrix Law & Wall-Sun-Sun Equivalence

Standalone `import Init` Lean `4.37.1` formalization (zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `maxHeartbeats`) proving three linked
arithmetic-dynamical pillars (classical period-lift results are credited in README; no novelty claim):

1. Universal Companion-Matrix Lucas & `W_2(Z/pZ)` Witt-Carry Harmonics:
   - Exact `2x2` integer matrix algebra for `M_m = [[m, 1], [1, 0]]`, universal
     Cayley-Hamilton `M_m^2 = m M_m + I`, exact Lucas representation `M_m^{n+1}`,
     exact zero-denominator integer identity `2 M_m^n = L_n(m) I + U_n(m)(2 M_m - m I)`,
     and universal Cassini/Lucas law `L_n(m)^2 - (m^2 + 4) U_n(m)^2 = 4 (-1)^n`.
   - Exact quadratic companion ring `QQuad m = Z[theta]/(theta^2 - m*theta - 1)`,
     universal binomial theorem, exact odd-index pairing identity
     `m^{2k+1} - L_{2k+1}(m) = sum_{j=1}^k (-1)^j C(2k+1, j) L_{2k+1-2j}(m)` over `Int`,
     self-contained pure-`Init` proofs of Euclid's lemma, `p | C(p, j)`, Freshman's Dream,
     Fermat's Little Theorem `p | (a^p - a)`, and the Wilson-binomial congruence
     `C(p - 1, j - 1) == (-1)^{j - 1} (mod p)`.
   - Universal Witt-carry 2-cocycle `S_1(alpha, beta) = (L_p(m) - m^p) / p` and exact
     cleared-denominator harmonic-Lucas identity
     `(k!) * S_1(alpha, beta) == sum_{j=1}^k ((k!)/j) * L_{p-2j}(m) (mod p)`.

2. Universal Metallic-Clock Witt-Carry Matrix Law & Exact Wall-Sun-Sun Equivalence:
   - Universal Euler-Legendre sector dichotomy for every odd prime `p` with `p ∤ (m^2 + 4)`:
     `eps in {+1, -1}` with `p | ((m^2 + 4)^{(p-1)/2} - eps)` and `p | (U_p(m) - eps)`.
   - Universal mod-`p^2` Lucas trace lock `L_{p - eps}(m) == 2 * eps (mod p^2)` covering
     BOTH split (`eps = +1`) and inert (`eps = -1`) sectors simultaneously.
   - Universal Metallic-Clock Witt-Carry Matrix Law (cleared denominators over `Int`):
     `(m^2 + 4) * U_{p - eps}(m) == 2 * (L_p(m) - m) (mod p^2)` and
     `2 * (m^2 + 4) * M_m^{p - eps} == 2 * (m^2 + 4) * eps * I + 2 * (L_p(m) - m) * (2 M_m - m I) (mod p^2)`.
   - Universal Exact Wall-Sun-Sun & Pisano Period-Lift Equivalence:
     `p^2 | U_{p - eps}(m) <-> M_m^{p - eps} == eps * I (mod p^2) <-> p^2 | (L_p(m) - m) <-> p | (delta_p(m) + S_1(alpha, beta))`,
     AND for any minimal mod-`p` period `k` (`M_m^k == I (mod p)`, `k | 2(p - eps)`),
     `M_m^k == I (mod p^2) <-> p^2 | (L_p(m) - m)` (else exact period mod `p^2` is `p * k`)!
   - Universal refutation of the naive `(M_m - I)^p / p` lift (`det(M_m - I) = -m`, so
     `p ∤ m -> (M_m - I)^p` is NEVER divisible by `p`), plus nine certified witness pairs including Pell p=13,31. The Python census finds ten hits (m=1..12, p<200), including (6,191), not certified by the Lean witness theorem.

3. Split/Inert Companion (Mersenne Prime Inertness vs Fermat-Shift Moduli):
   - Universal proof that every Mersenne number `2^r - 1` (`r >= 2`) satisfies `(2^r - 1) % 4 = 3`,
     and that NO prime `p == 3 (mod 4)` admits a Gaussian root `a^2 + 1 == 0 (mod p)`.
   - Universal proof that every odd prime `p | (2^{2k} + 1)` has power-of-2 shift root `a = 2^k`
     (`p | (a^2 + 1)`), forcing `p % 4 = 1` (hence NEVER Mersenne!), with certified shift-root
     witnesses (`p = 5, 13, 17, 29, 41, 113, 241` with `241 | 64^2 + 1`), plus the Pell
     discriminant `Delta(2) = 8` split/inert witness (`p = 13` inert vs `p = 31` split).
-/

namespace MetallicWittWallSunSunCore

/-! ## Section 0: Pure-`Init` Arithmetic Helpers, Primality, Binomials, & Fermat's Little Theorem -/

/-- Exact integer sum `sum_{j=0}^{n-1} f j`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Exact integer sum `sum_{j=1}^{k} f j`. -/
def sumInt1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumInt1 f k + f (k + 1)

private theorem int_ofNat_add (a b : Nat) :
    Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_pow (a : Nat) :
    ∀ n : Nat, Int.ofNat (a ^ n) = (Int.ofNat a) ^ n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.pow_succ, Int.pow_succ, int_ofNat_mul, int_ofNat_pow a n]

private theorem sumInt_ext {f g : Nat → Int} :
    ∀ n : Nat, (∀ k : Nat, k < n → f k = g k) → sumInt f n = sumInt g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumInt]
      rw [sumInt_ext n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem sumInt1_ext {f g : Nat → Int} :
    ∀ n : Nat, (∀ k : Nat, 1 ≤ k → k ≤ n → f k = g k) → sumInt1 f n = sumInt1 g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumInt1]
      rw [sumInt1_ext n (fun k h1 hk => h k h1 (by omega)), h (n + 1) (by omega) (Nat.le_refl _)]

private theorem sumInt1_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sumInt1 f n = sumInt1 (fun k => c * f k) n
  | 0 => Int.mul_zero c
  | n + 1 => by
      simp only [sumInt1, Int.mul_add, sumInt1_mul_left c f n]

private theorem sumInt1_dvd (d : Int) (f : Nat → Int) :
    ∀ n : Nat, (∀ k : Nat, 1 ≤ k → k ≤ n → d ∣ f k) → d ∣ sumInt1 f n
  | 0, _ => ⟨0, by simp [sumInt1]⟩
  | n + 1, h => by
      simp only [sumInt1]
      exact Int.dvd_add (sumInt1_dvd d f n (fun k h1 hk => h k h1 (by omega)))
        (h (n + 1) (by omega) (Nat.le_refl _))

private theorem sumInt_dvd (d : Int) (f : Nat → Int) :
    ∀ n : Nat, (∀ k : Nat, k < n → d ∣ f k) → d ∣ sumInt f n
  | 0, _ => ⟨0, by simp [sumInt]⟩
  | n + 1, h => by
      simp only [sumInt]
      exact Int.dvd_add (sumInt_dvd d f n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

private theorem int_neg_one_pow_even : ∀ k : Nat, (-1 : Int) ^ (2 * k) = 1
  | 0 => rfl
  | k + 1 => by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, Int.pow_succ, Int.pow_succ, int_neg_one_pow_even k]
      rfl

private theorem int_neg_one_pow_odd (k : Nat) : (-1 : Int) ^ (2 * k + 1) = -1 := by
  rw [Int.pow_succ, int_neg_one_pow_even k]
  rfl

private theorem int_neg_pow_odd (a : Int) (k : Nat) : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := by
  have h : -a = (-1) * a := by omega
  rw [h, Int.mul_pow, int_neg_one_pow_odd k]
  omega

/-- Pure-`Init` primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Exact binomial coefficient `C(n, k)` over `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Exact factorial `n!` over `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
      have hgt : ∀ m r : Nat, m < r → choose m r = 0 := by
        intro m
        induction m with
        | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
        | succ m ih =>
            intro r hr
            cases r with
            | zero => omega
            | succ r =>
                simp only [choose, ih r (by omega), ih (r + 1) (by omega)]
      simp only [choose, choose_self n, hgt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

private theorem choose_gt_zero : ∀ m r : Nat, m < r → choose m r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, r + 1, h => by
      simp only [choose, choose_gt_zero m r (by omega), choose_gt_zero m (r + 1) (by omega)]

private theorem choose_symm : ∀ n k : Nat, k ≤ n → choose n (n - k) = choose n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [choose, choose_self]
  | n + 1, k + 1, h => by
      by_cases hk : k = n
      · subst hk; simp [choose, choose_self, choose_gt_zero k (k + 1) (Nat.lt_succ_self k)]
      · have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        simp only [choose]
        rw [choose_symm n (k + 1) (by omega), ← hsub2, choose_symm n k (by omega), Nat.add_comm]

/-- Exact integer absorption law: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem choose_absorption : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
      simp only [choose, Nat.mul_one]
      have h1 : ∀ m : Nat, choose m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ t ih => simp only [choose, ih]; omega
      rw [h1 n]; omega
  | n + 1, k + 1 => by
      have ih1 := choose_absorption n k
      have ih2 := choose_absorption n (k + 1)
      have h1 : (k + 1 + 1) * choose (n + 1) (k + 1) = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) :=
        Nat.succ_mul (k + 1) (choose (n + 1) (k + 1))
      have h2 : (n + 1 + 1) * choose n k = (n + 1) * choose n k + choose n k :=
        Nat.succ_mul (n + 1) (choose n k)
      have h3 : (n + 1 + 1) * choose n (k + 1) = (n + 1) * choose n (k + 1) + choose n (k + 1) :=
        Nat.succ_mul (n + 1) (choose n (k + 1))
      have h6 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      change (k + 1 + 1) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 1 + 1)) =
        (n + 1 + 1) * (choose n k + choose n (k + 1))
      rw [Nat.mul_add, Nat.mul_add, h1, ih1, ih2, h2, h3, h6]
      omega

private theorem nat_gcd_bezout :
    ∀ a b : Nat, ∃ x y : Int, Int.ofNat (Nat.gcd a b) = x * Int.ofNat a + y * Int.ofNat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b
      by_cases ha : a = 0
      · subst ha
        refine ⟨0, 1, ?_⟩
        simp
      · have hmod : b % a < a := Nat.mod_lt b (by omega)
        obtain ⟨x, y, hxy⟩ := ih (b % a) hmod a
        have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
        have hdiv : Int.ofNat (b % a) = Int.ofNat b - Int.ofNat (b / a) * Int.ofNat a := by
          have hn : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
          have hi : Int.ofNat b = Int.ofNat a * Int.ofNat (b / a) + Int.ofNat (b % a) := by
            rw [← int_ofNat_mul, ← int_ofNat_add, ← hn]
          rw [Int.mul_comm (Int.ofNat (b / a)) (Int.ofNat a)]
          omega
        refine ⟨y - x * Int.ofNat (b / a), x, ?_⟩
        rw [hgcd, hxy, hdiv]
        have hm1 : x * (Int.ofNat b - Int.ofNat (b / a) * Int.ofNat a) =
            x * Int.ofNat b - x * (Int.ofNat (b / a) * Int.ofNat a) := Int.mul_sub _ _ _
        have hm2 : (y - x * Int.ofNat (b / a)) * Int.ofNat a =
            y * Int.ofNat a - (x * Int.ofNat (b / a)) * Int.ofNat a := Int.sub_mul _ _ _
        have hm3 : x * (Int.ofNat (b / a) * Int.ofNat a) =
            (x * Int.ofNat (b / a)) * Int.ofNat a := (Int.mul_assoc _ _ _).symm
        rw [hm1, hm2, hm3]
        omega

/-- Pure-`Init` Euclid's Lemma over `Nat` and `Int`. -/
theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hg with h1 | hp_eq
  · right
    obtain ⟨x, y, hxy⟩ := nat_gcd_bezout p a
    rw [h1] at hxy
    have hmul : Int.ofNat b = x * Int.ofNat p * Int.ofNat b + y * Int.ofNat (a * b) := by
      calc
        Int.ofNat b = Int.ofNat 1 * Int.ofNat b := (Int.one_mul _).symm
        _ = (x * Int.ofNat p + y * Int.ofNat a) * Int.ofNat b := by rw [hxy]
        _ = x * Int.ofNat p * Int.ofNat b + y * Int.ofNat a * Int.ofNat b := Int.add_mul _ _ _
        _ = x * Int.ofNat p * Int.ofNat b + y * Int.ofNat (a * b) := by rw [Int.mul_assoc y, ← int_ofNat_mul]
    obtain ⟨q, hq⟩ := h
    have hdvd_i : Int.ofNat p ∣ Int.ofNat b := by
      refine ⟨x * Int.ofNat b + y * Int.ofNat q, ?_⟩
      have hrearr : x * Int.ofNat p * Int.ofNat b + y * Int.ofNat (p * q) =
          Int.ofNat p * (x * Int.ofNat b + y * Int.ofNat q) := by
        calc
          x * Int.ofNat p * Int.ofNat b + y * Int.ofNat (p * q)
              = Int.ofNat p * (x * Int.ofNat b) + Int.ofNat p * (y * Int.ofNat q) := by
                  rw [int_ofNat_mul, Int.mul_comm x (Int.ofNat p), Int.mul_assoc,
                      ← Int.mul_assoc y (Int.ofNat p), Int.mul_comm y (Int.ofNat p), Int.mul_assoc]
          _ = Int.ofNat p * (x * Int.ofNat b + y * Int.ofNat q) := (Int.mul_add _ _ _).symm
      rw [hq] at hmul
      exact Eq.trans hmul hrearr
    exact Int.ofNat_dvd.mp hdvd_i
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : Int.ofNat p ∣ a * b) : Int.ofNat p ∣ a ∨ Int.ofNat p ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases prime_dvd_mul_nat hp hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem prime_sq_dvd_mul_of_coprime {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : Int.ofNat p * Int.ofNat p ∣ a * b) (hnb : ¬ Int.ofNat p ∣ b) :
    Int.ofNat p * Int.ofNat p ∣ a := by
  have hp_ab : Int.ofNat p ∣ a * b := by
    obtain ⟨q, hq⟩ := h
    exact ⟨Int.ofNat p * q, by rw [hq, Int.mul_assoc]⟩
  have hpa : Int.ofNat p ∣ a := by
    rcases prime_dvd_mul_int hp hp_ab with ha | hb
    · exact ha
    · exact False.elim (hnb hb)
  obtain ⟨a1, ha1⟩ := hpa
  obtain ⟨q, hq⟩ := h
  have hq2 : Int.ofNat p * (a1 * b) = Int.ofNat p * (Int.ofNat p * q) := by
    calc
      Int.ofNat p * (a1 * b) = (Int.ofNat p * a1) * b := (Int.mul_assoc _ _ _).symm
      _ = a * b := by rw [← ha1]
      _ = (Int.ofNat p * Int.ofNat p) * q := hq
      _ = Int.ofNat p * (Int.ofNat p * q) := Int.mul_assoc _ _ _
  have hp_ne : Int.ofNat p ≠ 0 := by intro h0; have hp0 : p = 0 := Int.ofNat.inj h0; have hp2 := hp.1; omega
  have ha1b : Int.ofNat p ∣ a1 * b := ⟨q, (Int.mul_eq_mul_left_iff hp_ne).mp hq2⟩
  have hpa1 : Int.ofNat p ∣ a1 := by
    rcases prime_dvd_mul_int hp ha1b with h1 | h2
    · exact h1
    · exact False.elim (hnb h2)
  obtain ⟨a2, ha2⟩ := hpa1
  exact ⟨a2, by rw [ha1, ha2, Int.mul_assoc]⟩

/-- Prime Binomial Divisibility: for prime `p` and `1 <= j < p`, `p | C(p, j)`. -/
theorem prime_dvd_choose {p j : Nat} (hp : IsPrime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ choose p j := by
  have habs : j * choose p j = p * choose (p - 1) (j - 1) := by
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    have hj_eq : j = (j - 1) + 1 := by omega
    conv => lhs; rw [hp1, hj_eq]
    rw [choose_absorption (p - 1) (j - 1), ← hp1]
  have hdvd : p ∣ j * choose p j := ⟨choose (p - 1) (j - 1), habs⟩
  rcases prime_dvd_mul_nat hp hdvd with hj | hc
  · have hle : p ≤ j := Nat.le_of_dvd (by omega) hj
    omega
  · exact hc

/-- Exact Wilson-Binomial Congruence (Lock 1): for EVERY prime `p` and `1 <= j <= p - 1`,
`p | (C(p - 1, j - 1) - (-1)^{j - 1})`, i.e., `C(p - 1, j - 1) == (-1)^{j - 1} (mod p)`! -/
theorem prime_choose_pred_mod_p {p : Nat} (hp : IsPrime p) :
    ∀ j : Nat, 1 ≤ j → j ≤ p - 1 →
      Int.ofNat p ∣ (Int.ofNat (choose (p - 1) (j - 1)) - (-1 : Int) ^ (j - 1)) := by
  intro j
  induction j with
  | zero => intro h1 _; omega
  | succ k ih =>
      intro _ hkp
      cases k with
      | zero =>
          refine ⟨0, ?_⟩
          simp [choose]
      | succ m =>
          have ih_m := ih (by omega) (by omega)
          have hchoose_dvd : Int.ofNat p ∣ Int.ofNat (choose p (m + 1)) :=
            Int.ofNat_dvd.mpr (prime_dvd_choose hp (by omega) (by have := hp.1; omega))
          have hpascal : choose p (m + 1) = choose (p - 1) m + choose (p - 1) (m + 1) := by
            have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
            conv => lhs; rw [hp1]
            rfl
          have hpow : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by
            rw [Int.pow_succ]; omega
          have hsum : Int.ofNat (choose (p - 1) (m + 1)) - (-1 : Int) ^ (m + 1) =
              Int.ofNat (choose p (m + 1)) - (Int.ofNat (choose (p - 1) m) - (-1 : Int) ^ m) := by
            rw [hpascal, int_ofNat_add, hpow]; omega
          rw [show m + 1 + 1 - 1 = m + 1 by omega, hsum]
          exact Int.dvd_sub hchoose_dvd ih_m

/-- Exact Integer Binomial Theorem over `Int`. -/
theorem int_add_pow_binom (a b : Int) :
    ∀ n : Nat,
      (a + b) ^ n = sumInt (fun j => Int.ofNat (choose n j) * (a ^ j * b ^ (n - j))) (n + 1)
  | 0 => by simp [sumInt, choose]
  | n + 1 => by
      rw [Int.pow_succ, int_add_pow_binom a b n]
      -- Expand sum * (a + b) = sum * a + sum * b and shift index
      have hmul : ∀ (f : Nat → Int) (c : Int) (k : Nat),
          sumInt f k * c = sumInt (fun j => f j * c) k := by
        intro f c k
        induction k with
        | zero => simp [sumInt]
        | succ t ih => simp only [sumInt, Int.add_mul, ih]
      have hadd : ∀ (f g : Nat → Int) (k : Nat),
          sumInt (fun j => f j + g j) k = sumInt f k + sumInt g k := by
        intro f g k
        induction k with
        | zero => rfl
        | succ t ih => simp only [sumInt, ih]; omega
      have hshift : ∀ (f : Nat → Int) (k : Nat),
          sumInt f (k + 1) = f 0 + sumInt (fun j => f (j + 1)) k := by
        intro f k
        induction k with
        | zero => simp [sumInt]
        | succ t ih =>
            change sumInt f (t + 1) + f (t + 1) = f 0 + (sumInt (fun j => f (j + 1)) t + f (t + 1))
            rw [ih]; omega
      rw [Int.mul_add, hmul, hmul]
      -- Re-index RHS sumInt over 0..n+1: separate j=0 and j=n+1, split middle by Pascal
      rw [hshift _ (n + 1)]
      change _ = Int.ofNat (choose (n + 1) 0) * (a ^ 0 * b ^ (n + 1 - 0)) +
        (sumInt (fun j => Int.ofNat (choose (n + 1) (j + 1)) * (a ^ (j + 1) * b ^ (n + 1 - (j + 1)))) n +
         Int.ofNat (choose (n + 1) (n + 1)) * (a ^ (n + 1) * b ^ (n + 1 - (n + 1))))
      have hmid :
          sumInt (fun j => Int.ofNat (choose (n + 1) (j + 1)) * (a ^ (j + 1) * b ^ (n + 1 - (j + 1)))) n =
            sumInt (fun j => Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * a) n +
            sumInt (fun j => Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * b ^ (n - (j + 1))) * b) n := by
        rw [← hadd]
        refine sumInt_ext n (fun j hj => ?_)
        have hsub1 : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [hsub1]
        simp only [choose, int_ofNat_add, Int.add_mul]
        have t1 : Int.ofNat (choose n j) * (a ^ (j + 1) * b ^ (n - j)) =
            Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * a := by
          calc
            Int.ofNat (choose n j) * (a ^ (j + 1) * b ^ (n - j))
                = Int.ofNat (choose n j) * (a ^ j * (a * b ^ (n - j))) := by rw [Int.pow_succ, Int.mul_assoc]
            _ = Int.ofNat (choose n j) * (a ^ j * (b ^ (n - j) * a)) := by rw [Int.mul_comm a (b ^ (n - j))]
            _ = Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * a := by rw [← Int.mul_assoc (a ^ j), ← Int.mul_assoc]
        have t2 : Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * b ^ (n - j)) =
            Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * b ^ (n - (j + 1))) * b := by
          calc
            Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * b ^ (n - j))
                = Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * (b ^ (n - (j + 1)) * b)) := by rw [hsub2, Int.pow_succ b]
            _ = Int.ofNat (choose n (j + 1)) * (a ^ (j + 1) * b ^ (n - (j + 1))) * b := by
                rw [← Int.mul_assoc (a ^ (j + 1)), ← Int.mul_assoc]
        rw [t1, t2]
      -- Peel j=n from first LHS sum and j=0 from second LHS sum
      change (sumInt (fun j => Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * a) n +
              Int.ofNat (choose n n) * (a ^ n * b ^ (n - n)) * a) +
             sumInt (fun j => Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * b) (n + 1) = _
      rw [hshift (fun j => Int.ofNat (choose n j) * (a ^ j * b ^ (n - j)) * b) n, hmid]
      have h0 : Int.ofNat (choose n 0) * (a ^ 0 * b ^ (n - 0)) * b =
          Int.ofNat (choose (n + 1) 0) * (a ^ 0 * b ^ (n + 1 - 0)) := by
        simp [choose, Int.pow_succ]
      have hn : Int.ofNat (choose n n) * (a ^ n * b ^ (n - n)) * a =
          Int.ofNat (choose (n + 1) (n + 1)) * (a ^ (n + 1) * b ^ (n + 1 - (n + 1))) := by
        simp [choose_self, Int.pow_succ]
      rw [h0, hn]
      omega

/-- Freshman's Dream over `Int`: for every prime `p` and `a, b : Int`, `p | ((a + b)^p - (a^p + b^p))`. -/
theorem prime_freshmans_dream {p : Nat} (hp : IsPrime p) (a b : Int) :
    Int.ofNat p ∣ ((a + b) ^ p - (a ^ p + b ^ p)) := by
  rw [int_add_pow_binom a b p]
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hshift : ∀ (f : Nat → Int) (k : Nat),
      sumInt f (k + 1) = f 0 + sumInt (fun j => f (j + 1)) k := by
    intro f k
    induction k with
    | zero => simp [sumInt]
    | succ t ih =>
        change sumInt f (t + 1) + f (t + 1) = f 0 + (sumInt (fun j => f (j + 1)) t + f (t + 1))
        rw [ih]; omega
  change Int.ofNat p ∣
    (sumInt (fun j => Int.ofNat (choose p j) * (a ^ j * b ^ (p - j))) p +
     Int.ofNat (choose p p) * (a ^ p * b ^ (p - p)) - (a ^ p + b ^ p))
  have hsplit := hshift (fun j => Int.ofNat (choose p j) * (a ^ j * b ^ (p - j))) (p - 1)
  rw [← hp1] at hsplit
  rw [hsplit]
  have h0 : Int.ofNat (choose p 0) * (a ^ 0 * b ^ (p - 0)) = b ^ p := by simp [choose]
  have hlast : Int.ofNat (choose p p) * (a ^ p * b ^ (p - p)) = a ^ p := by simp [choose_self]
  rw [h0, hlast]
  have hcancel : b ^ p + sumInt (fun j => Int.ofNat (choose p (j + 1)) * (a ^ (j + 1) * b ^ (p - (j + 1)))) (p - 1) + a ^ p - (a ^ p + b ^ p) =
      sumInt (fun j => Int.ofNat (choose p (j + 1)) * (a ^ (j + 1) * b ^ (p - (j + 1)))) (p - 1) := by omega
  rw [hcancel]
  refine sumInt_dvd (Int.ofNat p) _ (p - 1) (fun j hj => ?_)
  exact Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (prime_dvd_choose hp (by omega) (by have := hp.1; omega)))

/-- Pure-`Init` Fermat's Little Theorem over `Nat` and `Int` (for odd primes `p`). -/
theorem fermat_little_nat {p : Nat} (hp : IsPrime p) :
    ∀ a : Nat, Int.ofNat p ∣ ((Int.ofNat a) ^ p - Int.ofNat a)
  | 0 => by
      have hp0 : p ≠ 0 := by have := hp.1; omega
      have hz : (0 : Int) ^ p = 0 := by
        cases p with
        | zero => omega
        | succ k => rw [Int.pow_succ, Int.mul_zero]
      exact ⟨0, by rw [show Int.ofNat 0 = 0 from rfl, hz]; omega⟩
  | a + 1 => by
      have ih := fermat_little_nat hp a
      have hfd := prime_freshmans_dream hp (Int.ofNat a) 1
      have h1 : (1 : Int) ^ p = 1 := by
        clear hp ih hfd
        induction p with
        | zero => rfl
        | succ k ihk => rw [Int.pow_succ, ihk, Int.mul_one]
      rw [int_ofNat_add a 1, show Int.ofNat 1 = (1 : Int) from rfl]
      have heq : (Int.ofNat a + 1) ^ p - (Int.ofNat a + 1) =
          ((Int.ofNat a + 1) ^ p - ((Int.ofNat a) ^ p + (1 : Int) ^ p)) + ((Int.ofNat a) ^ p - Int.ofNat a) := by
        rw [h1]; omega
      rw [heq]
      exact Int.dvd_add hfd ih

theorem fermat_little_odd_int {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a : Int) :
    Int.ofNat p ∣ (a ^ p - a) := by
  cases a with
  | ofNat n => exact fermat_little_nat hp n
  | negSucc n =>
      have hk : p = 2 * (p / 2) + 1 := by omega
      have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [hneg, hk, int_neg_pow_odd (Int.ofNat (n + 1)) (p / 2), ← hk]
      have hnat := fermat_little_nat hp (n + 1)
      have heq : -((Int.ofNat (n + 1)) ^ p) - -(Int.ofNat (n + 1)) =
          -((Int.ofNat (n + 1)) ^ p - Int.ofNat (n + 1)) := by omega
      rw [heq]
      exact Int.dvd_neg.mpr hnat

/-- Pure-`Init` Euler Criterion Dichotomy: for every odd prime `p` and every `D : Int`
with `¬ (p | D)`, there exists `eps in {+1, -1}` such that `p | (D^{(p-1)/2} - eps)`. -/
theorem euler_legendre_sector {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (D : Int) (hnd : ¬ Int.ofNat p ∣ D) :
    ∃ eps : Int, (eps = 1 ∨ eps = -1) ∧ Int.ofNat p ∣ (D ^ ((p - 1) / 2) - eps) := by
  have hflt := fermat_little_odd_int hp hodd D
  have hfac : D ^ p - D = D * (D ^ (p - 1) - 1) := by
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    conv => lhs; arg 1; rw [hp1]
    rw [Int.pow_succ, Int.mul_sub, Int.mul_one, Int.mul_comm D (D ^ (p - 1))]
  rw [hfac] at hflt
  have hpm1 : Int.ofNat p ∣ (D ^ (p - 1) - 1) := by
    rcases prime_dvd_mul_int hp hflt with hd | h1
    · exact False.elim (hnd hd)
    · exact h1
  have hsq : D ^ (p - 1) - 1 = (D ^ ((p - 1) / 2) - 1) * (D ^ ((p - 1) / 2) + 1) := by
    have hev : p - 1 = (p - 1) / 2 + (p - 1) / 2 := by omega
    conv => lhs; arg 1; rw [hev]
    rw [Int.pow_add]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  rw [hsq] at hpm1
  rcases prime_dvd_mul_int hp hpm1 with hm | hp1
  · exact ⟨1, Or.inl rfl, hm⟩
  · exact ⟨-1, Or.inr rfl, by
      have : D ^ ((p - 1) / 2) - (-1) = D ^ ((p - 1) / 2) + 1 := by omega
      rw [this]; exact hp1⟩

/-! ## Section 1: Metallic Companion Matrix `M_m`, Exact Lucas Sequences, & `QQuad m` -/

/-- Exact `2x2` integer matrix. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def matI : Mat2 := ⟨1, 0, 0, 1⟩

def matM (m : Int) : Mat2 := ⟨m, 1, 1, 0⟩

def matAdd (A B : Mat2) : Mat2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def matSub (A B : Mat2) : Mat2 :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a10 - B.a10, A.a11 - B.a11⟩

def matScale (c : Int) (A : Mat2) : Mat2 :=
  ⟨c * A.a00, c * A.a01, c * A.a10, c * A.a11⟩

def matMul (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

def matPow (A : Mat2) : Nat → Mat2
  | 0 => matI
  | n + 1 => matMul (matPow A n) A

def matDet (A : Mat2) : Int := A.a00 * A.a11 - A.a01 * A.a10

def matTr (A : Mat2) : Int := A.a00 + A.a11

/-- Entrywise congruence `A == B (mod d)` over `Int`. -/
def matCongr (d : Int) (A B : Mat2) : Prop :=
  d ∣ (A.a00 - B.a00) ∧ d ∣ (A.a01 - B.a01) ∧ d ∣ (A.a10 - B.a10) ∧ d ∣ (A.a11 - B.a11)

/-- Entrywise divisibility `d | A`. -/
def matDvd (d : Int) (A : Mat2) : Prop :=
  d ∣ A.a00 ∧ d ∣ A.a01 ∧ d ∣ A.a10 ∧ d ∣ A.a11

private theorem matMul_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul]
  congr 1 <;> (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)

private theorem matMul_matI_left (A : Mat2) : matMul matI A = A := by
  cases A; simp [matMul, matI]

private theorem matMul_matI_right (A : Mat2) : matMul A matI = A := by
  cases A; simp [matMul, matI]

private theorem matPow_add (A : Mat2) (a : Nat) :
    ∀ b : Nat, matPow A (a + b) = matMul (matPow A a) (matPow A b)
  | 0 => by simp [matPow, matMul_matI_right]
  | b + 1 => by
      rw [← Nat.add_assoc, matPow, matPow, matPow_add A a b, matMul_assoc]

private theorem matPow_mul (A : Mat2) (a : Nat) :
    ∀ b : Nat, matPow A (a * b) = matPow (matPow A a) b
  | 0 => rfl
  | b + 1 => by
      rw [Nat.mul_succ, matPow_add, matPow, matPow_mul A a b]

private theorem matDet_mul (A B : Mat2) : matDet (matMul A B) = matDet A * matDet B := by
  cases A with | mk a00 a01 a10 a11 =>
  cases B with | mk b00 b01 b10 b11 =>
  simp only [matDet, matMul]
  have h1 : (a00 * b00 + a01 * b10) * (a10 * b01 + a11 * b11) =
      a00 * b00 * (a10 * b01) + a00 * b00 * (a11 * b11) +
      a01 * b10 * (a10 * b01) + a01 * b10 * (a11 * b11) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h2 : (a00 * b01 + a01 * b11) * (a10 * b00 + a11 * b10) =
      a00 * b01 * (a10 * b00) + a00 * b01 * (a11 * b10) +
      a01 * b11 * (a10 * b00) + a01 * b11 * (a11 * b10) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have h3 : (a00 * a11 - a01 * a10) * (b00 * b11 - b01 * b10) =
      a00 * a11 * (b00 * b11) - a00 * a11 * (b01 * b10) -
      a01 * a10 * (b00 * b11) + a01 * a10 * (b01 * b10) := by
    simp only [Int.sub_mul, Int.mul_sub]; omega
  have c1 : a00 * b00 * (a10 * b01) = a00 * b01 * (a10 * b00) := by
    calc
      a00 * b00 * (a10 * b01) = a00 * (b00 * (a10 * b01)) := Int.mul_assoc _ _ _
      _ = a00 * (a10 * (b00 * b01)) := by rw [← Int.mul_assoc b00 a10 b01, Int.mul_comm b00 a10, Int.mul_assoc]
      _ = a00 * (a10 * (b01 * b00)) := by rw [Int.mul_comm b00 b01]
      _ = a00 * (b01 * (a10 * b00)) := by rw [← Int.mul_assoc a10 b01 b00, Int.mul_comm a10 b01, Int.mul_assoc]
      _ = a00 * b01 * (a10 * b00) := (Int.mul_assoc _ _ _).symm
  have c2 : a01 * b10 * (a11 * b11) = a01 * b11 * (a11 * b10) := by
    calc
      a01 * b10 * (a11 * b11) = a01 * (b10 * (a11 * b11)) := Int.mul_assoc _ _ _
      _ = a01 * (a11 * (b10 * b11)) := by rw [← Int.mul_assoc b10 a11 b11, Int.mul_comm b10 a11, Int.mul_assoc]
      _ = a01 * (a11 * (b11 * b10)) := by rw [Int.mul_comm b10 b11]
      _ = a01 * (b11 * (a11 * b10)) := by rw [← Int.mul_assoc a11 b11 b10, Int.mul_comm a11 b11, Int.mul_assoc]
      _ = a01 * b11 * (a11 * b10) := (Int.mul_assoc _ _ _).symm
  have c3 : a00 * b00 * (a11 * b11) = a00 * a11 * (b00 * b11) := by
    calc
      a00 * b00 * (a11 * b11) = a00 * (b00 * (a11 * b11)) := Int.mul_assoc _ _ _
      _ = a00 * (a11 * (b00 * b11)) := by rw [← Int.mul_assoc b00 a11 b11, Int.mul_comm b00 a11, Int.mul_assoc]
      _ = a00 * a11 * (b00 * b11) := (Int.mul_assoc _ _ _).symm
  have c4 : a01 * b10 * (a10 * b01) = a01 * a10 * (b01 * b10) := by
    calc
      a01 * b10 * (a10 * b01) = a01 * (b10 * (a10 * b01)) := Int.mul_assoc _ _ _
      _ = a01 * (a10 * (b10 * b01)) := by rw [← Int.mul_assoc b10 a10 b01, Int.mul_comm b10 a10, Int.mul_assoc]
      _ = a01 * (a10 * (b01 * b10)) := by rw [Int.mul_comm b10 b01]
      _ = a01 * a10 * (b01 * b10) := (Int.mul_assoc _ _ _).symm
  have c5 : a00 * b01 * (a11 * b10) = a00 * a11 * (b01 * b10) := by
    calc
      a00 * b01 * (a11 * b10) = a00 * (b01 * (a11 * b10)) := Int.mul_assoc _ _ _
      _ = a00 * (a11 * (b01 * b10)) := by rw [← Int.mul_assoc b01 a11 b10, Int.mul_comm b01 a11, Int.mul_assoc]
      _ = a00 * a11 * (b01 * b10) := (Int.mul_assoc _ _ _).symm
  have c6 : a01 * b11 * (a10 * b00) = a01 * a10 * (b00 * b11) := by
    calc
      a01 * b11 * (a10 * b00) = a01 * (b11 * (a10 * b00)) := Int.mul_assoc _ _ _
      _ = a01 * (a10 * (b11 * b00)) := by rw [← Int.mul_assoc b11 a10 b00, Int.mul_comm b11 a10, Int.mul_assoc]
      _ = a01 * (a10 * (b00 * b11)) := by rw [Int.mul_comm b11 b00]
      _ = a01 * a10 * (b00 * b11) := (Int.mul_assoc _ _ _).symm
  omega

private theorem matDet_pow (A : Mat2) : ∀ n : Nat, matDet (matPow A n) = (matDet A) ^ n
  | 0 => by simp [matPow, matDet, matI]
  | n + 1 => by rw [matPow, matDet_mul, matDet_pow A n, Int.pow_succ]

/-- Metallic Lucas `U`-sequence (`U_0 = 0, U_1 = 1, U_{n+2} = m U_{n+1} + U_n`). -/
def lucasU (m : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => m * lucasU m (n + 1) + lucasU m n

/-- Metallic Lucas `L`-sequence (`L_0 = 2, L_1 = m, L_{n+2} = m L_{n+1} + L_n`). -/
def lucasL (m : Int) : Nat → Int
  | 0 => 2
  | 1 => m
  | n + 2 => m * lucasL m (n + 1) + lucasL m n

/-- Universal Cayley-Hamilton and Exact Lucas Power Law for `M_m = [[m, 1], [1, 0]]`. -/
theorem matM_cayley_hamilton (m : Int) :
    matMul (matM m) (matM m) = matAdd (matScale m (matM m)) matI ∧
      matDet (matM m) = -1 := by
  constructor
  · simp [matMul, matM, matAdd, matScale, matI]
  · simp [matDet, matM]

theorem matM_pow_eq_lucas (m : Int) :
    ∀ n : Nat,
      matPow (matM m) (n + 1) = ⟨lucasU m (n + 2), lucasU m (n + 1), lucasU m (n + 1), lucasU m n⟩
  | 0 => by simp [matPow, matMul, matI, matM, lucasU]
  | n + 1 => by
      rw [matPow, matM_pow_eq_lucas m n]
      simp only [matMul, matM, lucasU, Int.mul_one, Int.mul_zero, Int.add_zero]
      congr 1
      · rw [Int.mul_comm _ m]
      · rw [Int.mul_comm _ m]

/-- Exact trace relation `L_{n+1}(m) = U_{n+2}(m) + U_n(m)` for all `m : Int, n : Nat`. -/
theorem lucasL_eq_U_sum (m : Int) :
    ∀ n : Nat, lucasL m (n + 1) = lucasU m (n + 2) + lucasU m n
  | 0 => by simp [lucasL, lucasU]
  | 1 => by simp [lucasL, lucasU]; omega
  | n + 2 => by
      have ih1 := lucasL_eq_U_sum m (n + 1)
      have ih0 := lucasL_eq_U_sum m n
      simp only [lucasL, lucasU] at ih1 ih0 ⊢
      rw [ih1, ih0, Int.mul_add]
      omega

/-- Exact zero-denominator universal matrix decomposition (for ALL `m : Int` and ALL `n >= 1`):
`2 * M_m^n = L_n(m) * I + U_n(m) * (2 * M_m - m * I)`! -/
theorem matM_pow_double_decomp (m : Int) (n : Nat) :
    matScale 2 (matPow (matM m) (n + 1)) =
      matAdd (matScale (lucasL m (n + 1)) matI)
             (matScale (lucasU m (n + 1)) (matSub (matScale 2 (matM m)) (matScale m matI))) := by
  rw [matM_pow_eq_lucas m n, lucasL_eq_U_sum m n]
  simp only [matScale, matAdd, matSub, matI, matM, Int.mul_zero, Int.mul_one, Int.zero_add]
  have hrec : lucasU m (n + 2) = m * lucasU m (n + 1) + lucasU m n := rfl
  have hm : lucasU m (n + 1) * (2 * m - m) = m * lucasU m (n + 1) := by
    have h1 : 2 * m - m = m := by omega
    rw [h1, Int.mul_comm]
  have hm2 : lucasU m (n + 1) * (0 - m) = -(m * lucasU m (n + 1)) := by
    have h1 : 0 - m = -m := by omega
    rw [h1, Int.mul_neg, Int.mul_comm]
  have h2 : lucasU m (n + 1) * 2 = 2 * lucasU m (n + 1) := Int.mul_comm _ _
  congr 1 <;> omega

/-- Universal Cassini / Lucas Fundamental Identity (for ALL `m : Int, n : Nat`):
`L_n(m)^2 - (m^2 + 4) * U_n(m)^2 = 4 * (-1)^n`. -/
theorem lucas_cassini_identity (m : Int) :
    ∀ n : Nat, lucasL m n * lucasL m n - (m * m + 4) * (lucasU m n * lucasU m n) = 4 * (-1 : Int) ^ n
  | 0 => by simp [lucasL, lucasU]
  | n + 1 => by
      have hdet : matDet (matPow (matM m) (n + 1)) = (-1 : Int) ^ (n + 1) := by
        rw [matDet_pow, (matM_cayley_hamilton m).2]
      rw [matM_pow_eq_lucas m n] at hdet
      simp only [matDet] at hdet
      have hL : lucasL m (n + 1) = lucasU m (n + 2) + lucasU m n := lucasL_eq_U_sum m n
      have hrec : lucasU m (n + 2) - lucasU m n = m * lucasU m (n + 1) := by
        have : lucasU m (n + 2) = m * lucasU m (n + 1) + lucasU m n := rfl
        omega
      let a := lucasU m (n + 2)
      let b := lucasU m n
      let u := lucasU m (n + 1)
      have h1 : (a + b) * (a + b) - (a - b) * (a - b) = 4 * (a * b) := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
        have hc : b * a = a * b := Int.mul_comm b a
        omega
      have h2 : (a - b) * (a - b) = (m * m) * (u * u) := by
        change (lucasU m (n + 2) - lucasU m n) * (lucasU m (n + 2) - lucasU m n) = _
        rw [hrec]
        calc
          m * u * (m * u) = m * (u * (m * u)) := Int.mul_assoc _ _ _
          _ = m * (m * (u * u)) := by rw [← Int.mul_assoc u m u, Int.mul_comm u m, Int.mul_assoc]
          _ = m * m * (u * u) := (Int.mul_assoc _ _ _).symm
      have h3 : (m * m + 4) * (u * u) = (m * m) * (u * u) + 4 * (u * u) := Int.add_mul _ _ _
      rw [hL]
      change (a + b) * (a + b) - (m * m + 4) * (u * u) = 4 * (-1 : Int) ^ (n + 1)
      have hdet' : a * b - u * u = (-1 : Int) ^ (n + 1) := hdet
      rw [h3, ← h2]
      omega

/-- Exact Integer Neighbor-Step Lucas Identities linking `L_p(m)` to `(U_{p-1}, L_{p-1})`
and `(U_{p+1}, L_{p+1})` simultaneously (zero denominators over `Int`!). -/
theorem lucas_neighbor_identities (m : Int) (n : Nat) :
    2 * lucasL m (n + 1) = (m * m + 4) * lucasU m n + m * lucasL m n ∧
      2 * lucasL m n = (m * m + 4) * lucasU m (n + 1) - m * lucasL m (n + 1) ∧
      lucasL m n = 2 * lucasU m (n + 1) - m * lucasU m n ∧
      lucasL m (n + 1) = 2 * lucasU m n + m * lucasU m (n + 1) := by
  have hL1 : lucasL m (n + 1) = lucasU m (n + 2) + lucasU m n := lucasL_eq_U_sum m n
  have hrec : lucasU m (n + 2) = m * lucasU m (n + 1) + lucasU m n := rfl
  have hLn : lucasL m n = 2 * lucasU m (n + 1) - m * lucasU m n := by
    cases n with
    | zero => simp [lucasL, lucasU]
    | succ k =>
        have hk : lucasL m (k + 1) = lucasU m (k + 2) + lucasU m k := lucasL_eq_U_sum m k
        have hr : lucasU m (k + 2) = m * lucasU m (k + 1) + lucasU m k := rfl
        rw [hk, hr]; omega
  have hLn1 : lucasL m (n + 1) = 2 * lucasU m n + m * lucasU m (n + 1) := by omega
  have hmul : (m * m + 4) * lucasU m n = m * (m * lucasU m n) + 4 * lucasU m n := by
    rw [Int.add_mul, Int.mul_assoc]
  have hmul2 : (m * m + 4) * lucasU m (n + 1) = m * (m * lucasU m (n + 1)) + 4 * lucasU m (n + 1) := by
    rw [Int.add_mul, Int.mul_assoc]
  refine ⟨?_, ?_, hLn, hLn1⟩
  · rw [hLn1, hLn, Int.mul_sub, hmul]
    have hc : m * (2 * lucasU m (n + 1)) = 2 * (m * lucasU m (n + 1)) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    omega
  · rw [hLn, hLn1, Int.mul_add, hmul2]
    have hc : m * (2 * lucasU m n) = 2 * (m * lucasU m n) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
    omega

/-! ## Section 2: Quadratic Companion Ring `QQuad m = Z[theta]/(theta^2 - m*theta - 1)` & Exact Odd-Index Witt-Carry Identity -/

/-- Element `c0 + c1 * theta` of the metallic quadratic order `Z[theta]/(theta^2 - m*theta - 1)`. -/
structure QQuad where
  c0 : Int
  c1 : Int
  deriving DecidableEq

def qZero : QQuad := ⟨0, 0⟩
def qOne : QQuad := ⟨1, 0⟩
def qOfInt (c : Int) : QQuad := ⟨c, 0⟩
def qAlpha : QQuad := ⟨0, 1⟩
def qBeta (m : Int) : QQuad := ⟨m, -1⟩

def qAdd (x y : QQuad) : QQuad := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
def qSub (x y : QQuad) : QQuad := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
def qNeg (x : QQuad) : QQuad := ⟨-x.c0, -x.c1⟩
def qScale (c : Int) (x : QQuad) : QQuad := ⟨c * x.c0, c * x.c1⟩

def qMul (m : Int) (x y : QQuad) : QQuad :=
  ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + m * (x.c1 * y.c1)⟩

def qPow (m : Int) (x : QQuad) : Nat → QQuad
  | 0 => qOne
  | n + 1 => qMul m (qPow m x n) x

def sumQQuad (f : Nat → QQuad) : Nat → QQuad
  | 0 => qZero
  | n + 1 => qAdd (sumQQuad f n) (f n)

private theorem qAdd_comm (x y : QQuad) : qAdd x y = qAdd y x := by
  cases x; cases y; simp only [qAdd]; congr 1 <;> omega

private theorem qAdd_assoc (x y z : QQuad) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  cases x; cases y; cases z; simp only [qAdd]; congr 1 <;> omega

private theorem qAdd_zero_left (x : QQuad) : qAdd qZero x = x := by
  cases x; simp [qAdd, qZero]

private theorem qAdd_zero_right (x : QQuad) : qAdd x qZero = x := by
  cases x; simp [qAdd, qZero]

private theorem qMul_comm (m : Int) (x y : QQuad) : qMul m x y = qMul m y x := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  simp only [qMul]
  congr 1
  · rw [Int.mul_comm x0 y0, Int.mul_comm x1 y1]
  · rw [Int.mul_comm x0 y1, Int.mul_comm x1 y0, Int.mul_comm x1 y1]; omega

private theorem qMul_assoc (m : Int) (x y z : QQuad) :
    qMul m (qMul m x y) z = qMul m x (qMul m y z) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  cases z with | mk z0 z1 =>
  simp only [qMul]
  have h1 : (x0 * y0 + x1 * y1) * z0 + (x0 * y1 + x1 * y0 + m * (x1 * y1)) * z1 =
      x0 * (y0 * z0 + y1 * z1) + x1 * (y0 * z1 + y1 * z0 + m * (y1 * z1)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have c : m * (x1 * (y1 * z1)) = x1 * (m * (y1 * z1)) := by
      rw [← Int.mul_assoc m x1, Int.mul_comm m x1, Int.mul_assoc]
    omega
  have h2 : (x0 * y0 + x1 * y1) * z1 + (x0 * y1 + x1 * y0 + m * (x1 * y1)) * z0 +
      m * ((x0 * y1 + x1 * y0 + m * (x1 * y1)) * z1) =
      x0 * (y0 * z1 + y1 * z0 + m * (y1 * z1)) + x1 * (y0 * z0 + y1 * z1) +
      m * (x1 * (y0 * z1 + y1 * z0 + m * (y1 * z1))) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have c1 : m * (x0 * (y1 * z1)) = x0 * (m * (y1 * z1)) := by
      rw [← Int.mul_assoc m x0, Int.mul_comm m x0, Int.mul_assoc]
    have c2 : m * (x1 * (y1 * z0)) = m * (x1 * (y1 * z0)) := rfl
    have c3 : m * (m * (x1 * (y1 * z1))) = m * (x1 * (m * (y1 * z1))) := by
      congr 1; rw [← Int.mul_assoc m x1, Int.mul_comm m x1, Int.mul_assoc]
    omega
  congr 1

private theorem qMul_one_left (m : Int) (x : QQuad) : qMul m qOne x = x := by
  cases x; simp [qMul, qOne]

private theorem qMul_one_right (m : Int) (x : QQuad) : qMul m x qOne = x := by
  cases x; simp [qMul, qOne]

private theorem qMul_add (m : Int) (x y z : QQuad) :
    qMul m x (qAdd y z) = qAdd (qMul m x y) (qMul m x z) := by
  cases x; cases y; cases z
  simp only [qMul, qAdd, Int.mul_add]
  congr 1 <;> omega

private theorem qAdd_mul (m : Int) (x y z : QQuad) :
    qMul m (qAdd x y) z = qAdd (qMul m x z) (qMul m y z) := by
  rw [qMul_comm, qMul_add, qMul_comm m z x, qMul_comm m z y]

private theorem qScale_mul_left (m c : Int) (x y : QQuad) :
    qMul m (qScale c x) y = qScale c (qMul m x y) := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  simp only [qMul, qScale, Int.mul_add, Int.mul_assoc]
  congr 1
  have h : m * (c * (x1 * y1)) = c * (m * (x1 * y1)) := by
    rw [← Int.mul_assoc m c, Int.mul_comm m c, Int.mul_assoc]
  omega

private theorem qScale_mul_right (m c : Int) (x y : QQuad) :
    qMul m x (qScale c y) = qScale c (qMul m x y) := by
  rw [qMul_comm, qScale_mul_left, qMul_comm]

private theorem qScale_add (c : Int) (x y : QQuad) :
    qScale c (qAdd x y) = qAdd (qScale c x) (qScale c y) := by
  cases x; cases y; simp [qScale, qAdd, Int.mul_add]

private theorem qAdd_scale (a b : Int) (x : QQuad) :
    qScale (a + b) x = qAdd (qScale a x) (qScale b x) := by
  cases x; simp [qScale, qAdd, Int.add_mul]

private theorem qScale_scale (a b : Int) (x : QQuad) :
    qScale a (qScale b x) = qScale (a * b) x := by
  cases x; simp [qScale, Int.mul_assoc]

private theorem qOfInt_mul (m c : Int) (x : QQuad) : qMul m (qOfInt c) x = qScale c x := by
  cases x; simp [qMul, qOfInt, qScale]

private theorem qOfInt_pow (m c : Int) : ∀ n : Nat, qPow m (qOfInt c) n = qOfInt (c ^ n)
  | 0 => by simp [qPow, qOne, qOfInt]
  | n + 1 => by
      rw [qPow, qOfInt_pow m c n, qOfInt_mul, Int.pow_succ]
      simp [qScale, qOfInt]

private theorem qPow_add (m : Int) (x : QQuad) (a : Nat) :
    ∀ b : Nat, qPow m x (a + b) = qMul m (qPow m x a) (qPow m x b)
  | 0 => by simp [qPow, qMul_one_right]
  | b + 1 => by
      rw [← Nat.add_assoc, qPow, qPow, qPow_add m x a b, qMul_assoc]

private theorem qPow_mul (m : Int) (x : QQuad) (a : Nat) :
    ∀ b : Nat, qPow m x (a * b) = qPow m (qPow m x a) b
  | 0 => rfl
  | b + 1 => by
      rw [Nat.mul_succ, qPow_add, qPow, qPow_mul m x a b]

private theorem qMul_pow (m : Int) (x y : QQuad) :
    ∀ n : Nat, qPow m (qMul m x y) n = qMul m (qPow m x n) (qPow m y n)
  | 0 => by simp [qPow, qMul_one_left]
  | n + 1 => by
      rw [qPow, qPow, qPow, qMul_pow m x y n]
      calc
        qMul m (qMul m (qPow m x n) (qPow m y n)) (qMul m x y)
            = qMul m (qPow m x n) (qMul m (qPow m y n) (qMul m x y)) := qMul_assoc _ _ _ _
        _ = qMul m (qPow m x n) (qMul m (qMul m (qPow m y n) x) y) := by rw [← qMul_assoc m (qPow m y n) x y]
        _ = qMul m (qPow m x n) (qMul m (qMul m x (qPow m y n)) y) := by rw [qMul_comm m (qPow m y n) x]
        _ = qMul m (qPow m x n) (qMul m x (qMul m (qPow m y n) y)) := by rw [qMul_assoc]
        _ = qMul m (qMul m (qPow m x n) x) (qMul m (qPow m y n) y) := (qMul_assoc _ _ _ _).symm

private theorem sumQQuad_ext {f g : Nat → QQuad} :
    ∀ n : Nat, (∀ k : Nat, k < n → f k = g k) → sumQQuad f n = sumQQuad g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumQQuad]
      rw [sumQQuad_ext n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem sumQQuad_add (f g : Nat → QQuad) :
    ∀ n : Nat, sumQQuad (fun k => qAdd (f k) (g k)) n = qAdd (sumQQuad f n) (sumQQuad g n)
  | 0 => rfl
  | n + 1 => by
      simp only [sumQQuad, sumQQuad_add f g n]
      rw [qAdd_assoc, qAdd_assoc]
      congr 1
      rw [← qAdd_assoc (sumQQuad g n), qAdd_comm (sumQQuad g n) (f n), qAdd_assoc]

private theorem sumQQuad_mul_right (m : Int) (f : Nat → QQuad) (c : QQuad) :
    ∀ n : Nat, qMul m (sumQQuad f n) c = sumQQuad (fun k => qMul m (f k) c) n
  | 0 => by cases c; simp [sumQQuad, qMul, qZero]
  | n + 1 => by simp only [sumQQuad, qAdd_mul, sumQQuad_mul_right m f c n]

private theorem sumQQuad_shift (f : Nat → QQuad) :
    ∀ n : Nat, sumQQuad f (n + 1) = qAdd (f 0) (sumQQuad (fun k => f (k + 1)) n)
  | 0 => by simp [sumQQuad, qAdd_zero_left, qAdd_zero_right]
  | n + 1 => by
      change qAdd (sumQQuad f (n + 1)) (f (n + 1)) =
        qAdd (f 0) (qAdd (sumQQuad (fun k => f (k + 1)) n) (f (n + 1)))
      rw [sumQQuad_shift f n, qAdd_assoc]

/-- Exact Binomial Theorem in the Quadratic Companion Ring `QQuad m`. -/
theorem qQuad_binom (m : Int) (x y : QQuad) :
    ∀ n : Nat,
      qPow m (qAdd x y) n =
        sumQQuad (fun j => qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) (n + 1)
  | 0 => by simp [qPow, sumQQuad, choose, qScale, qAdd_zero_left, qOne, qMul]
  | n + 1 => by
      rw [qPow, qQuad_binom m x y n, qMul_add, sumQQuad_mul_right, sumQQuad_mul_right]
      rw [sumQQuad_shift _ (n + 1)]
      change _ = qAdd
        (qScale (Int.ofNat (choose (n + 1) 0)) (qMul m (qPow m x 0) (qPow m y (n + 1 - 0))))
        (qAdd
          (sumQQuad (fun j => qScale (Int.ofNat (choose (n + 1) (j + 1)))
            (qMul m (qPow m x (j + 1)) (qPow m y (n + 1 - (j + 1))))) n)
          (qScale (Int.ofNat (choose (n + 1) (n + 1)))
            (qMul m (qPow m x (n + 1)) (qPow m y (n + 1 - (n + 1))))))
      have hmid :
          sumQQuad (fun j => qScale (Int.ofNat (choose (n + 1) (j + 1)))
            (qMul m (qPow m x (j + 1)) (qPow m y (n + 1 - (j + 1))))) n =
          qAdd
            (sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) x) n)
            (sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n (j + 1))) (qMul m (qPow m x (j + 1)) (qPow m y (n - (j + 1))))) y) n) := by
        rw [← sumQQuad_add]
        refine sumQQuad_ext n (fun j hj => ?_)
        have hs1 : n + 1 - (j + 1) = n - j := by omega
        have hs2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [hs1]
        simp only [choose, int_ofNat_add, qAdd_scale]
        have t1 : qScale (Int.ofNat (choose n j)) (qMul m (qPow m x (j + 1)) (qPow m y (n - j))) =
            qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) x := by
          rw [qScale_mul_left, qPow]
          congr 1
          rw [qMul_assoc, qMul_comm m x (qPow m y (n - j)), ← qMul_assoc]
        have t2 : qScale (Int.ofNat (choose n (j + 1))) (qMul m (qPow m x (j + 1)) (qPow m y (n - j))) =
            qMul m (qScale (Int.ofNat (choose n (j + 1))) (qMul m (qPow m x (j + 1)) (qPow m y (n - (j + 1))))) y := by
          rw [qScale_mul_left, hs2,
              show qPow m y (n - (j + 1) + 1) = qMul m (qPow m y (n - (j + 1))) y from rfl,
              ← qMul_assoc]
        rw [t1, t2]
      change qAdd
        (qAdd
          (sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) x) n)
          (qMul m (qScale (Int.ofNat (choose n n)) (qMul m (qPow m x n) (qPow m y (n - n)))) x))
        (sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) y) (n + 1)) = _
      rw [sumQQuad_shift (fun j => qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) y) n, hmid]
      have h0 : qMul m (qScale (Int.ofNat (choose n 0)) (qMul m (qPow m x 0) (qPow m y (n - 0)))) y =
          qScale (Int.ofNat (choose (n + 1) 0)) (qMul m (qPow m x 0) (qPow m y (n + 1 - 0))) := by
        simp only [choose, Nat.sub_zero, qPow, qMul_one_left, qScale_mul_left]
      have hn : qMul m (qScale (Int.ofNat (choose n n)) (qMul m (qPow m x n) (qPow m y (n - n)))) x =
          qScale (Int.ofNat (choose (n + 1) (n + 1))) (qMul m (qPow m x (n + 1)) (qPow m y (n + 1 - (n + 1)))) := by
        simp only [choose_self, Nat.sub_self, qPow, qMul_one_right, qScale_mul_left]
      rw [h0, hn]
      -- Rearrange 4-term qAdd sum: (A + D) + (C + B) = C + ((A + B) + D)
      let A := sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n j)) (qMul m (qPow m x j) (qPow m y (n - j)))) x) n
      let B := sumQQuad (fun j => qMul m (qScale (Int.ofNat (choose n (j + 1))) (qMul m (qPow m x (j + 1)) (qPow m y (n - (j + 1))))) y) n
      let C := qScale (Int.ofNat (choose (n + 1) 0)) (qMul m (qPow m x 0) (qPow m y (n + 1 - 0)))
      let D := qScale (Int.ofNat (choose (n + 1) (n + 1))) (qMul m (qPow m x (n + 1)) (qPow m y (n + 1 - (n + 1))))
      change qAdd (qAdd A D) (qAdd C B) = qAdd C (qAdd (qAdd A B) D)
      rw [qAdd_comm C B, ← qAdd_assoc, qAdd_assoc A D B, qAdd_comm D B, ← qAdd_assoc A B D, qAdd_comm (qAdd (qAdd A B) D) C]

/-- Exact Binet Representation in `QQuad m`:
`alpha + beta = m`, `alpha * beta = -1`, `alpha^n + beta^n = L_n(m)`,
`alpha^n - beta^n = U_n(m) * (alpha - beta)`, and `(alpha - beta)^2 = m^2 + 4`. -/
theorem qQuad_binet_relations (m : Int) :
    qAdd qAlpha (qBeta m) = qOfInt m ∧
      qMul m qAlpha (qBeta m) = qOfInt (-1) ∧
      qPow m (qSub qAlpha (qBeta m)) 2 = qOfInt (m * m + 4) ∧
      (∀ n : Nat, qAdd (qPow m qAlpha n) (qPow m (qBeta m) n) = qOfInt (lucasL m n)) ∧
      (∀ n : Nat, qSub (qPow m qAlpha n) (qPow m (qBeta m) n) =
        qScale (lucasU m n) (qSub qAlpha (qBeta m))) := by
  have hsum : qAdd qAlpha (qBeta m) = qOfInt m := by simp [qAdd, qAlpha, qBeta, qOfInt]
  have hprod : qMul m qAlpha (qBeta m) = qOfInt (-1) := by simp [qMul, qAlpha, qBeta, qOfInt]; omega
  have hdiffsq : qPow m (qSub qAlpha (qBeta m)) 2 = qOfInt (m * m + 4) := by
    simp only [qPow, qMul, qSub, qAlpha, qBeta, qOne, qOfInt]
    congr 1 <;> (simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega)
  have halpha_sq : qMul m qAlpha qAlpha = qAdd (qScale m qAlpha) qOne := by
    simp [qMul, qAlpha, qAdd, qScale, qOne]
  have hbeta_sq : qMul m (qBeta m) (qBeta m) = qAdd (qScale m (qBeta m)) qOne := by
    simp only [qMul, qBeta, qAdd, qScale, qOne]
    congr 1 <;> omega
  have hL : ∀ n : Nat, qAdd (qPow m qAlpha n) (qPow m (qBeta m) n) = qOfInt (lucasL m n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        match n with
        | 0 => simp [qPow, qAdd, qOne, qOfInt, lucasL]
        | 1 => simp [qPow, qMul_one_left, lucasL, hsum]
        | k + 2 =>
            have ha : qPow m qAlpha (k + 2) = qAdd (qScale m (qPow m qAlpha (k + 1))) (qPow m qAlpha k) := by
              change qMul m (qMul m (qPow m qAlpha k) qAlpha) qAlpha = _
              rw [qMul_assoc, halpha_sq, qMul_add, qScale_mul_right, qMul_one_right]; rfl
            have hb : qPow m (qBeta m) (k + 2) = qAdd (qScale m (qPow m (qBeta m) (k + 1))) (qPow m (qBeta m) k) := by
              change qMul m (qMul m (qPow m (qBeta m) k) (qBeta m)) (qBeta m) = _
              rw [qMul_assoc, hbeta_sq, qMul_add, qScale_mul_right, qMul_one_right]; rfl
            rw [ha, hb]
            have hrearr : ∀ p1 p2 q1 q2 : QQuad,
                qAdd (qAdd p1 q1) (qAdd p2 q2) = qAdd (qAdd p1 p2) (qAdd q1 q2) := by
              intro p1 p2 q1 q2
              rw [qAdd_assoc, ← qAdd_assoc q1 p2 q2, qAdd_comm q1 p2, qAdd_assoc p2 q1 q2, ← qAdd_assoc]
            rw [hrearr, ← qScale_add, ih (k + 1) (by omega), ih k (by omega)]
            simp [lucasL, qScale, qAdd, qOfInt]
  have hU : ∀ n : Nat, qSub (qPow m qAlpha n) (qPow m (qBeta m) n) =
      qScale (lucasU m n) (qSub qAlpha (qBeta m)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        match n with
        | 0 => simp [qPow, qSub, qOne, qScale, lucasU]
        | 1 => simp [qPow, qMul_one_left, qScale, lucasU]
        | k + 2 =>
            have ha : qPow m qAlpha (k + 2) = qAdd (qScale m (qPow m qAlpha (k + 1))) (qPow m qAlpha k) := by
              change qMul m (qMul m (qPow m qAlpha k) qAlpha) qAlpha = _
              rw [qMul_assoc, halpha_sq, qMul_add, qScale_mul_right, qMul_one_right]; rfl
            have hb : qPow m (qBeta m) (k + 2) = qAdd (qScale m (qPow m (qBeta m) (k + 1))) (qPow m (qBeta m) k) := by
              change qMul m (qMul m (qPow m (qBeta m) k) (qBeta m)) (qBeta m) = _
              rw [qMul_assoc, hbeta_sq, qMul_add, qScale_mul_right, qMul_one_right]; rfl
            rw [ha, hb]
            have hsub_add : ∀ p1 p2 q1 q2 : QQuad,
                qSub (qAdd p1 q1) (qAdd p2 q2) = qAdd (qSub p1 p2) (qSub q1 q2) := by
              intro p1 p2 q1 q2; cases p1; cases p2; cases q1; cases q2
              simp only [qSub, qAdd]; congr 1 <;> omega
            have hscale_sub : ∀ c : Int, ∀ x y : QQuad,
                qSub (qScale c x) (qScale c y) = qScale c (qSub x y) := by
              intro c x y; cases x; cases y; simp [qSub, qScale, Int.mul_sub]
            rw [hsub_add, hscale_sub, ih (k + 1) (by omega), ih k (by omega), qScale_scale, ← qAdd_scale]
            rfl
  exact ⟨hsum, hprod, hdiffsq, hL, hU⟩

private theorem sumQQuad_c0 (f : Nat → QQuad) :
    ∀ n : Nat, (sumQQuad f n).c0 = sumInt (fun j => (f j).c0) n
  | 0 => rfl
  | n + 1 => by simp only [sumQQuad, sumInt, qAdd, sumQQuad_c0 f n]

private theorem sumQQuad_c1 (f : Nat → QQuad) :
    ∀ n : Nat, (sumQQuad f n).c1 = sumInt (fun j => (f j).c1) n
  | 0 => rfl
  | n + 1 => by simp only [sumQQuad, sumInt, qAdd, sumQQuad_c1 f n]

private theorem sumInt_split_odd_pairs (f : Nat → Int) :
    ∀ k : Nat,
      sumInt f (2 * k + 2) =
        f 0 + f (2 * k + 1) + sumInt1 (fun j => f j + f (2 * k + 1 - j)) k := by
  intro k
  have hgen : ∀ r : Nat, r ≤ k →
      sumInt (fun j => f (j + 1)) r + sumInt (fun j => f (2 * k + 1 - (j + 1))) r =
        sumInt1 (fun j => f j + f (2 * k + 1 - j)) r := by
    intro r _
    induction r with
    | zero => rfl
    | succ t ih =>
        simp only [sumInt, sumInt1]
        omega
  have htail : ∀ (g : Nat → Int) (a b : Nat), sumInt g (a + b) = sumInt g a + sumInt (fun j => g (a + j)) b := by
    intro g a b
    induction b with
    | zero => simp [sumInt]
    | succ t ih =>
        rw [← Nat.add_assoc, sumInt, sumInt, ih]
        omega
  have hrev : ∀ a r : Nat, r ≤ a →
      sumInt (fun j => f (a - r + j)) r = sumInt (fun j => f (a - (j + 1))) r := by
    intro a r
    induction r with
    | zero => intro _; rfl
    | succ t ih =>
        intro hta
        have hshift : ∀ (g : Nat → Int) (n : Nat), sumInt g (n + 1) = g 0 + sumInt (fun j => g (j + 1)) n := by
          intro g n
          induction n with
          | zero => simp [sumInt]
          | succ m ihm =>
              change sumInt g (m + 1) + g (m + 1) = g 0 + (sumInt (fun j => g (j + 1)) m + g (m + 1))
              rw [ihm]; omega
        rw [hshift _ t]
        have h0 : a - (t + 1) + 0 = a - (t + 1) := by omega
        have h1 : sumInt (fun j => f (a - (t + 1) + (j + 1))) t = sumInt (fun j => f (a - t + j)) t :=
          sumInt_ext t (fun j hj => by congr 1; omega)
        rw [h0, h1, ih (by omega)]
        simp only [sumInt]
        omega
  have h1 : sumInt f (2 * k + 2) = sumInt f (2 * k + 1) + f (2 * k + 1) := rfl
  have h2 : sumInt f (2 * k + 1) = f 0 + sumInt (fun j => f (j + 1)) (2 * k) := by
    have hshift : ∀ (g : Nat → Int) (n : Nat), sumInt g (n + 1) = g 0 + sumInt (fun j => g (j + 1)) n := by
      intro g n
      induction n with
      | zero => simp [sumInt]
      | succ m ihm =>
          change sumInt g (m + 1) + g (m + 1) = g 0 + (sumInt (fun j => g (j + 1)) m + g (m + 1))
          rw [ihm]; omega
    exact hshift f (2 * k)
  have h3 : sumInt (fun j => f (j + 1)) (2 * k) =
      sumInt (fun j => f (j + 1)) k + sumInt (fun j => f (k + 1 + j)) k := by
    rw [show 2 * k = k + k by omega, htail]
    congr 1
    exact sumInt_ext k (fun j _ => by congr 1; omega)
  have h4 : sumInt (fun j => f (k + 1 + j)) k = sumInt (fun j => f (2 * k + 1 - (j + 1))) k := by
    have hr := hrev (2 * k + 1) k (by omega)
    have heq : sumInt (fun j => f (k + 1 + j)) k = sumInt (fun j => f (2 * k + 1 - k + j)) k :=
      sumInt_ext k (fun j _ => by congr 1; omega)
    rw [heq, hr]
  rw [h1, h2, h3, h4]
  have hg := hgen k (Nat.le_refl k)
  omega

/-- Universal Exact Odd-Index Lucas-Binomial Identity over `Int` (ZERO modulus needed!):
for EVERY `m : Int` and EVERY odd integer `p = 2*k + 1`:
`m^{2k+1} - L_{2k+1}(m) = sum_{j=1}^k (-1)^j * C(2k+1, j) * L_{2k+1-2j}(m)`. -/
theorem lucasL_odd_binomial_identity (m : Int) (k : Nat) :
    m ^ (2 * k + 1) - lucasL m (2 * k + 1) =
      sumInt1 (fun j => (-1 : Int) ^ j * Int.ofNat (choose (2 * k + 1) j) * lucasL m (2 * k + 1 - 2 * j)) k := by
  obtain ⟨hsum, hprod, _, hL, _⟩ := qQuad_binet_relations m
  have hbin := qQuad_binom m qAlpha (qBeta m) (2 * k + 1)
  rw [hsum, qOfInt_pow] at hbin
  have hc0 : (qOfInt (m ^ (2 * k + 1))).c0 =
      sumInt (fun j => (qScale (Int.ofNat (choose (2 * k + 1) j))
        (qMul m (qPow m qAlpha j) (qPow m (qBeta m) (2 * k + 1 - j)))).c0) (2 * k + 2) := by
    rw [hbin, sumQQuad_c0]
  simp only [qOfInt] at hc0
  rw [sumInt_split_odd_pairs _ k] at hc0
  have h0_last :
      (qScale (Int.ofNat (choose (2 * k + 1) 0)) (qMul m (qPow m qAlpha 0) (qPow m (qBeta m) (2 * k + 1 - 0)))).c0 +
      (qScale (Int.ofNat (choose (2 * k + 1) (2 * k + 1))) (qMul m (qPow m qAlpha (2 * k + 1)) (qPow m (qBeta m) (2 * k + 1 - (2 * k + 1))))).c0 =
      lucasL m (2 * k + 1) := by
    rw [choose_self (2 * k + 1)]
    simp only [choose, Nat.sub_zero, Nat.sub_self, qPow, qMul_one_left, qMul_one_right, qScale,
               show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul]
    have hLk := congrArg QQuad.c0 (hL (2 * k + 1))
    simp only [qAdd, qOfInt, qPow] at hLk
    omega
  have hpairs :
      sumInt1 (fun j =>
        (qScale (Int.ofNat (choose (2 * k + 1) j)) (qMul m (qPow m qAlpha j) (qPow m (qBeta m) (2 * k + 1 - j)))).c0 +
        (qScale (Int.ofNat (choose (2 * k + 1) (2 * k + 1 - j))) (qMul m (qPow m qAlpha (2 * k + 1 - j)) (qPow m (qBeta m) (2 * k + 1 - (2 * k + 1 - j))))).c0) k =
      sumInt1 (fun j => (-1 : Int) ^ j * Int.ofNat (choose (2 * k + 1) j) * lucasL m (2 * k + 1 - 2 * j)) k := by
    refine sumInt1_ext k (fun j hj1 hjk => ?_)
    have hsym := choose_symm (2 * k + 1) j (by omega)
    have hsub1 : 2 * k + 1 - (2 * k + 1 - j) = j := by omega
    have hsub2 : 2 * k + 1 - j = j + (2 * k + 1 - 2 * j) := by omega
    rw [hsym, hsub1]
    have hterm :
        qAdd (qMul m (qPow m qAlpha j) (qPow m (qBeta m) (2 * k + 1 - j)))
             (qMul m (qPow m qAlpha (2 * k + 1 - j)) (qPow m (qBeta m) j)) =
        qOfInt ((-1 : Int) ^ j * lucasL m (2 * k + 1 - 2 * j)) := by
      have ha1 : qMul m (qPow m qAlpha j) (qPow m (qBeta m) (2 * k + 1 - j)) =
          qMul m (qPow m (qMul m qAlpha (qBeta m)) j) (qPow m (qBeta m) (2 * k + 1 - 2 * j)) := by
        rw [hsub2, qPow_add, qMul_pow, qMul_assoc]
      have ha2 : qMul m (qPow m qAlpha (2 * k + 1 - j)) (qPow m (qBeta m) j) =
          qMul m (qPow m (qMul m qAlpha (qBeta m)) j) (qPow m qAlpha (2 * k + 1 - 2 * j)) := by
        rw [hsub2, qPow_add, qMul_pow, qMul_assoc, qMul_comm m (qPow m qAlpha (2 * k + 1 - 2 * j)) (qPow m (qBeta m) j), ← qMul_assoc]
      rw [ha1, ha2, ← qMul_add, qAdd_comm, hL (2 * k + 1 - 2 * j), hprod, qOfInt_pow, qOfInt_mul]
      simp [qScale, qOfInt]
    have hc := congrArg QQuad.c0 hterm
    simp only [qAdd, qOfInt] at hc
    simp only [qScale]
    rw [← Int.mul_add, hc]
    calc
      Int.ofNat (choose (2 * k + 1) j) * ((-1 : Int) ^ j * lucasL m (2 * k + 1 - 2 * j))
          = (Int.ofNat (choose (2 * k + 1) j) * (-1 : Int) ^ j) * lucasL m (2 * k + 1 - 2 * j) := (Int.mul_assoc _ _ _).symm
      _ = (-1 : Int) ^ j * Int.ofNat (choose (2 * k + 1) j) * lucasL m (2 * k + 1 - 2 * j) := by
            rw [Int.mul_comm (Int.ofNat (choose (2 * k + 1) j))]
  rw [h0_last, hpairs] at hc0
  omega

/-- Exact Integer Witt-Carry Cocycle `S_1(alpha, beta) = (L_p(m) - m^p) / p` for odd `p = 2k+1`,
and Exact Fermat Quotient `delta_p(m) = (m^p - m) / p`. -/
def wittS1Eigen (m : Int) (p : Nat) : Int :=
  (lucasL m p - m ^ p) / Int.ofNat p

def fermatQuo (m : Int) (p : Nat) : Int :=
  (m ^ p - m) / Int.ofNat p

/-- Universal Exact Witt-Carry Integrality & Harmonic-Lucas Congruence Theorem:
for EVERY `m : Int` and EVERY odd prime `p = 2*k + 1`:
1. `p | (L_p(m) - m^p)`, so `S_1(alpha, beta) = (L_p(m) - m^p)/p` is an EXACT integer with
   `L_p(m) - m = p * (fermatQuo m p + wittS1Eigen m p)`!
2. Clearing denominators by `k!`:
   `(k!) * S_1(alpha, beta) == sum_{j=1}^k ((k!)/j) * L_{p-2j}(m) (mod p)`
   (proving `S_1(alpha, beta) == sum_{j=1}^{(p-1)/2} L_{p-2j}(m) / j (mod p)` in `F_p`)! -/
theorem witt_s1_integrality_and_harmonic_lucas_law (m : Int) (p : Nat)
    (hp : IsPrime p) (hodd : p % 2 = 1) :
    Int.ofNat p ∣ (lucasL m p - m ^ p) ∧
      lucasL m p - m = Int.ofNat p * (fermatQuo m p + wittS1Eigen m p) ∧
      let k := (p - 1) / 2
      Int.ofNat p ∣
        (Int.ofNat (fact k) * wittS1Eigen m p -
          sumInt1 (fun j => Int.ofNat (fact k / j) * lucasL m (p - 2 * j)) k) := by
  let k := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  have hbin := lucasL_odd_binomial_identity m k
  rw [← hp_eq] at hbin
  have hsum_dvd : Int.ofNat p ∣ (m ^ p - lucasL m p) := by
    rw [hbin]
    refine sumInt1_dvd (Int.ofNat p) _ k (fun j hj1 hjk => ?_)
    have hch : Int.ofNat p ∣ Int.ofNat (choose p j) :=
      Int.ofNat_dvd.mpr (prime_dvd_choose hp hj1 (by omega))
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hch)
  have hs1_dvd : Int.ofNat p ∣ (lucasL m p - m ^ p) := by
    have : lucasL m p - m ^ p = -(m ^ p - lucasL m p) := by omega
    rw [this]; exact Int.dvd_neg.mpr hsum_dvd
  have hflt : Int.ofNat p ∣ (m ^ p - m) := fermat_little_odd_int hp hodd m
  have hp_ne : Int.ofNat p ≠ 0 := by intro h0; have hp0 : p = 0 := Int.ofNat.inj h0; have hp2 := hp.1; omega
  have hmul_s1 : Int.ofNat p * wittS1Eigen m p = lucasL m p - m ^ p := by
    unfold wittS1Eigen
    rw [Int.mul_comm]
    exact Int.ediv_mul_cancel hs1_dvd
  have hmul_dq : Int.ofNat p * fermatQuo m p = m ^ p - m := by
    unfold fermatQuo
    rw [Int.mul_comm]
    exact Int.ediv_mul_cancel hflt
  have hdecomp : lucasL m p - m = Int.ofNat p * (fermatQuo m p + wittS1Eigen m p) := by
    rw [Int.mul_add, hmul_dq, hmul_s1]; omega
  refine ⟨hs1_dvd, hdecomp, ?_⟩
  -- Prove harmonic congruence: p | (fact k * S1 - sum_{j=1}^k (fact k / j) * L_{p-2j})
  -- First prove j | fact k for all 1 <= j <= k
  have hdvd_fact : ∀ n j : Nat, 1 ≤ j → j ≤ n → j ∣ fact n := by
    intro n
    induction n with
    | zero => intro j h1 h0; omega
    | succ t ih =>
        intro j h1 hj
        by_cases heq : j = t + 1
        · subst heq; exact ⟨fact t, rfl⟩
        · exact Nat.dvd_trans (ih j h1 (by omega)) ⟨t + 1, by rw [fact, Nat.mul_comm]⟩
  -- Multiply exact identity p * S1 = - sum (-1)^j C(p, j) L_{p-2j} by fact k, cancel p!
  have hfact_s1 :
      Int.ofNat (fact k) * wittS1Eigen m p =
        sumInt1 (fun j => (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) *
          Int.ofNat (choose (p - 1) (j - 1)) * lucasL m (p - 2 * j)) k := by
    have hmul_p :
        Int.ofNat p * (Int.ofNat (fact k) * wittS1Eigen m p) =
          Int.ofNat p * sumInt1 (fun j => (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) *
            Int.ofNat (choose (p - 1) (j - 1)) * lucasL m (p - 2 * j)) k := by
      have hlhs : Int.ofNat p * (Int.ofNat (fact k) * wittS1Eigen m p) =
          Int.ofNat (fact k) * (lucasL m p - m ^ p) := by
        rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat p), Int.mul_assoc, hmul_s1]
      rw [hlhs, show lucasL m p - m ^ p = -(m ^ p - lucasL m p) by omega, hbin, Int.mul_neg]
      rw [sumInt1_mul_left, sumInt1_mul_left]
      have hneg_sum : ∀ (f : Nat → Int) (n : Nat), -(sumInt1 f n) = sumInt1 (fun j => -(f j)) n := by
        intro f n
        induction n with
        | zero => rfl
        | succ t ih => simp only [sumInt1]; omega
      rw [hneg_sum]
      refine sumInt1_ext k (fun j hj1 hjk => ?_)
      have hjf : j ∣ fact k := hdvd_fact k j hj1 hjk
      have hf_eq : fact k = (fact k / j) * j := (Nat.div_mul_cancel hjf).symm
      have habs : j * choose p j = p * choose (p - 1) (j - 1) := by
        have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
        have hj1' : j = (j - 1) + 1 := by omega
        conv => lhs; rw [hp1, hj1']
        rw [choose_absorption (p - 1) (j - 1), ← hp1]
      have hneg1 : -((-1 : Int) ^ j) = (-1 : Int) ^ (j - 1) := by
        have hj1' : j = (j - 1) + 1 := by omega
        conv => lhs; arg 1; rw [hj1']
        rw [Int.pow_succ]; omega
      have hf_abs : Int.ofNat (fact k) * Int.ofNat (choose p j) =
          Int.ofNat p * (Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1))) := by
        rw [← int_ofNat_mul, ← int_ofNat_mul, ← int_ofNat_mul]
        congr 1
        calc
          fact k * choose p j = (fact k / j * j) * choose p j := by rw [← hf_eq]
          _ = (fact k / j) * (j * choose p j) := Nat.mul_assoc _ _ _
          _ = (fact k / j) * (p * choose (p - 1) (j - 1)) := by rw [habs]
          _ = p * (fact k / j * choose (p - 1) (j - 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (fact k / j) p, Nat.mul_assoc]
      have hl : -(Int.ofNat (fact k) * ((-1 : Int) ^ j * Int.ofNat (choose p j) * lucasL m (p - 2 * j))) =
          (-1 : Int) ^ (j - 1) * (Int.ofNat (fact k) * Int.ofNat (choose p j)) * lucasL m (p - 2 * j) := by
        calc
          -(Int.ofNat (fact k) * ((-1 : Int) ^ j * Int.ofNat (choose p j) * lucasL m (p - 2 * j)))
              = -((-1 : Int) ^ j) * (Int.ofNat (fact k) * Int.ofNat (choose p j)) * lucasL m (p - 2 * j) := by
                  have t1 : Int.ofNat (fact k) * ((-1 : Int) ^ j * Int.ofNat (choose p j) * lucasL m (p - 2 * j)) =
                      (-1 : Int) ^ j * (Int.ofNat (fact k) * Int.ofNat (choose p j)) * lucasL m (p - 2 * j) := by
                    rw [← Int.mul_assoc (Int.ofNat (fact k)), ← Int.mul_assoc (Int.ofNat (fact k)),
                        Int.mul_comm (Int.ofNat (fact k)) ((-1 : Int) ^ j), Int.mul_assoc ((-1 : Int) ^ j)]
                  rw [t1, Int.neg_mul, Int.neg_mul]
          _ = (-1 : Int) ^ (j - 1) * (Int.ofNat (fact k) * Int.ofNat (choose p j)) * lucasL m (p - 2 * j) := by
                rw [hneg1]
      rw [hl, hf_abs]
      calc
        (-1 : Int) ^ (j - 1) * (Int.ofNat p * (Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1)))) * lucasL m (p - 2 * j)
            = Int.ofNat p * ((-1 : Int) ^ (j - 1) * (Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1))) * lucasL m (p - 2 * j)) := by
                rw [← Int.mul_assoc ((-1 : Int) ^ (j - 1)), Int.mul_comm ((-1 : Int) ^ (j - 1)) (Int.ofNat p),
                    Int.mul_assoc (Int.ofNat p), Int.mul_assoc (Int.ofNat p)]
        _ = Int.ofNat p * ((-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1)) * lucasL m (p - 2 * j)) := by
                rw [← Int.mul_assoc ((-1 : Int) ^ (j - 1))]
    exact (Int.mul_eq_mul_left_iff hp_ne).mp hmul_p
  dsimp only
  rw [hfact_s1]
  have hsub_sum : ∀ (f g : Nat → Int) (n : Nat),
      sumInt1 f n - sumInt1 g n = sumInt1 (fun j => f j - g j) n := by
    intro f g n
    induction n with
    | zero => rfl
    | succ t ih => simp only [sumInt1]; omega
  rw [hsub_sum]
  refine sumInt1_dvd (Int.ofNat p) _ k (fun j hj1 hjk => ?_)
  have hwil := prime_choose_pred_mod_p hp j hj1 (by omega)
  have hsq1 : (-1 : Int) ^ (j - 1) * (-1 : Int) ^ (j - 1) = 1 := by
    rw [← Int.pow_add, show (j - 1) + (j - 1) = 2 * (j - 1) by omega, int_neg_one_pow_even]
  have hfac :
      (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1)) * lucasL m (p - 2 * j) -
        Int.ofNat (fact k / j) * lucasL m (p - 2 * j) =
      ((-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * lucasL m (p - 2 * j)) *
        (Int.ofNat (choose (p - 1) (j - 1)) - (-1 : Int) ^ (j - 1)) := by
    rw [Int.mul_sub]
    have t1 : (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * lucasL m (p - 2 * j) * Int.ofNat (choose (p - 1) (j - 1)) =
        (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * Int.ofNat (choose (p - 1) (j - 1)) * lucasL m (p - 2 * j) := by
      rw [Int.mul_assoc ((-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j)),
          Int.mul_comm (lucasL m (p - 2 * j)), ← Int.mul_assoc]
    have t2 : (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * lucasL m (p - 2 * j) * (-1 : Int) ^ (j - 1) =
        Int.ofNat (fact k / j) * lucasL m (p - 2 * j) := by
      calc
        (-1 : Int) ^ (j - 1) * Int.ofNat (fact k / j) * lucasL m (p - 2 * j) * (-1 : Int) ^ (j - 1)
            = ((-1 : Int) ^ (j - 1) * (-1 : Int) ^ (j - 1)) * (Int.ofNat (fact k / j) * lucasL m (p - 2 * j)) := by
                rw [Int.mul_comm _ ((-1 : Int) ^ (j - 1)), ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc _ (Int.ofNat (fact k / j))]
        _ = Int.ofNat (fact k / j) * lucasL m (p - 2 * j) := by rw [hsq1, Int.one_mul]
    rw [t1, t2]
  rw [hfac]
  exact Int.dvd_mul_of_dvd_right hwil

/-! ## Section 3: Universal Metallic-Clock Witt-Carry Matrix Law & Exact Wall-Sun-Sun Equivalence -/

/-- Universal Lucas `U_p(m)` Euler-Legendre Congruence:
for EVERY `m : Int` and EVERY odd prime `p`, `p | (U_p(m) - (m^2 + 4)^{(p - 1) / 2})`! -/
theorem lucasU_prime_mod_p (m : Int) (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    Int.ofNat p ∣ (lucasU m p - (m * m + 4) ^ ((p - 1) / 2)) := by
  let k := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by omega
  obtain ⟨_, _, hdiffsq, _, hU⟩ := qQuad_binet_relations m
  have hpow_lhs : qPow m (qSub qAlpha (qBeta m)) p =
      qScale ((m * m + 4) ^ k) (qSub qAlpha (qBeta m)) := by
    rw [hp_eq, qPow, qPow_mul, hdiffsq, qOfInt_pow, qOfInt_mul]
  have hsub_eq : qSub qAlpha (qBeta m) = qAdd qAlpha (qNeg (qBeta m)) := by
    simp [qSub, qAdd, qNeg, qAlpha, qBeta]
  have hbin := qQuad_binom m qAlpha (qNeg (qBeta m)) p
  rw [← hsub_eq, hpow_lhs] at hbin
  have hneg_pow : ∀ r : Nat, qPow m (qNeg (qBeta m)) r = qScale ((-1 : Int) ^ r) (qPow m (qBeta m) r) := by
    intro r
    induction r with
    | zero => simp [qPow, qScale, qOne]
    | succ t ih =>
        have hneg1 : qNeg (qBeta m) = qScale (-1) (qBeta m) := by simp [qNeg, qScale, qBeta]
        rw [qPow, qPow, ih, hneg1, qScale_mul_left, qScale_mul_right, qScale_scale, Int.pow_succ]
  have hc1 := congrArg QQuad.c1 hbin
  rw [sumQQuad_c1] at hc1
  -- Peel j=0 and j=p from sumInt over 0..p
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hshift : ∀ (f : Nat → Int) (n : Nat), sumInt f (n + 1) = f 0 + sumInt (fun j => f (j + 1)) n := by
    intro f n
    induction n with
    | zero => simp [sumInt]
    | succ t iht =>
        change sumInt f (t + 1) + f (t + 1) = f 0 + (sumInt (fun j => f (j + 1)) t + f (t + 1))
        rw [iht]; omega
  change (qScale ((m * m + 4) ^ k) (qSub qAlpha (qBeta m))).c1 =
      sumInt (fun j => (qScale (Int.ofNat (choose p j)) (qMul m (qPow m qAlpha j) (qPow m (qNeg (qBeta m)) (p - j)))).c1) p +
      (qScale (Int.ofNat (choose p p)) (qMul m (qPow m qAlpha p) (qPow m (qNeg (qBeta m)) (p - p)))).c1 at hc1
  have hsplit := hshift (fun j => (qScale (Int.ofNat (choose p j)) (qMul m (qPow m qAlpha j) (qPow m (qNeg (qBeta m)) (p - j)))).c1) (p - 1)
  rw [← hp1] at hsplit
  rw [hsplit] at hc1
  have hlhs_c1 : (qScale ((m * m + 4) ^ k) (qSub qAlpha (qBeta m))).c1 = 2 * (m * m + 4) ^ k := by
    simp only [qScale, qSub, qAlpha, qBeta]
    rw [show (1 : Int) - -1 = 2 by rfl, Int.mul_comm]
  have h0_c1 : (qScale (Int.ofNat (choose p 0)) (qMul m (qPow m qAlpha 0) (qPow m (qNeg (qBeta m)) (p - 0)))).c1 =
      -(qPow m (qBeta m) p).c1 := by
    rw [Nat.sub_zero, hneg_pow, show (-1 : Int) ^ p = -1 by rw [hp_eq, int_neg_one_pow_odd]]
    simp only [choose, qPow, qMul_one_left, qScale, show Int.ofNat 1 = (1 : Int) from rfl, Int.one_mul, Int.neg_mul]
  have hp_c1 : (qScale (Int.ofNat (choose p p)) (qMul m (qPow m qAlpha p) (qPow m (qNeg (qBeta m)) (p - p)))).c1 =
      (qPow m qAlpha p).c1 := by
    rw [choose_self p, Nat.sub_self]
    simp [qPow, qMul_one_right, qScale]
  have hUp_c1 : (qPow m qAlpha p).c1 - (qPow m (qBeta m) p).c1 = 2 * lucasU m p := by
    have hu := congrArg QQuad.c1 (hU p)
    simp only [qSub, qScale, qAlpha, qBeta] at hu
    rw [show (1 : Int) - -1 = 2 by rfl, Int.mul_comm] at hu
    exact hu
  rw [hlhs_c1, h0_c1, hp_c1] at hc1
  have h2dvd : Int.ofNat p ∣ (2 * (lucasU m p - (m * m + 4) ^ k)) := by
    have heq : 2 * (lucasU m p - (m * m + 4) ^ k) =
        -(sumInt (fun j => (qScale (Int.ofNat (choose p (j + 1)))
          (qMul m (qPow m qAlpha (j + 1)) (qPow m (qNeg (qBeta m)) (p - (j + 1))))).c1) (p - 1)) := by
      omega
    rw [heq]
    refine Int.dvd_neg.mpr (sumInt_dvd (Int.ofNat p) _ (p - 1) (fun j hj => ?_))
    simp only [qScale]
    exact Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (prime_dvd_choose hp (by omega) (by have := hp.1; omega)))
  rcases prime_dvd_mul_int hp h2dvd with h2 | hgoal
  · have h2_nat : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2_nat
    have hp2 := hp.1
    omega
  · exact hgoal

/-- Universal Metallic-Clock Witt-Carry Matrix Theorem & Exact Wall-Sun-Sun Equivalence
(BOTH Split `eps = +1` and Inert `eps = -1` Sectors!):
For EVERY `m : Int`, EVERY odd prime `p` with `p ∤ (m^2 + 4)`, and sector `eps in {+1, -1}`
satisfying `p | ((m^2 + 4)^{(p - 1) / 2} - eps)`, let `n = if eps = 1 then p - 1 else p + 1`:
1. `p | U_n(m)` and `p^2 | (L_n(m) - 2 * eps)` (exact mod-`p^2` Lucas trace lock).
2. Exact cleared-denominator Witt-Carry Scalar Law:
   `p^2 | ((m^2 + 4) * U_n(m) - 2 * (L_p(m) - m))`, where `L_p(m) - m = p * (fermatQuo m p + wittS1Eigen m p)`.
3. Exact cleared-denominator Witt-Carry Matrix Law:
   `2 * (m^2 + 4) * M_m^n == 2 * (m^2 + 4) * eps * I + 2 * (L_p(m) - m) * (2 * M_m - m * I) (mod p^2)`!
4. Exact 4-way Wall-Sun-Sun Equivalence:
   `(p^2 | U_n(m)) <-> matCongr (p^2) (M_m^n) (eps * I) <-> (p^2 | (L_p(m) - m)) <-> (p | (fermatQuo m p + wittS1Eigen m p))`! -/
theorem metallic_clock_universal_witt_carry_and_wss_equiv
    (m : Int) (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ Int.ofNat p ∣ (m * m + 4))
    (eps : Int) (heps : eps = 1 ∨ eps = -1)
    (hleg : Int.ofNat p ∣ ((m * m + 4) ^ ((p - 1) / 2) - eps)) :
    let n := if eps = 1 then p - 1 else p + 1
    let p2 := Int.ofNat p * Int.ofNat p
    Int.ofNat p ∣ lucasU m n ∧
      p2 ∣ (lucasL m n - 2 * eps) ∧
      p2 ∣ ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) ∧
      matCongr p2
        (matScale (2 * (m * m + 4)) (matPow (matM m) n))
        (matAdd (matScale (2 * (m * m + 4) * eps) matI)
                (matScale (2 * (lucasL m p - m)) (matSub (matScale 2 (matM m)) (matScale m matI)))) ∧
      ((p2 ∣ lucasU m n ↔ matCongr p2 (matPow (matM m) n) (matScale eps matI)) ∧
       (p2 ∣ lucasU m n ↔ p2 ∣ (lucasL m p - m)) ∧
       (p2 ∣ (lucasL m p - m) ↔ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p))) := by
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  have h2_ndvd : ¬ Int.ofNat p ∣ (2 : Int) := by
    intro h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h2)
    omega
  have hUp_eps : Int.ofNat p ∣ (lucasU m p - eps) := by
    have h1 := lucasU_prime_mod_p m p hp hodd
    have heq : lucasU m p - eps = (lucasU m p - (m * m + 4) ^ ((p - 1) / 2)) + ((m * m + 4) ^ ((p - 1) / 2) - eps) := by omega
    rw [heq]; exact Int.dvd_add h1 hleg
  have hLp_m : Int.ofNat p ∣ (lucasL m p - m) := by
    have h1 := (witt_s1_integrality_and_harmonic_lucas_law m p hp hodd).2.1
    exact ⟨fermatQuo m p + wittS1Eigen m p, h1⟩
  -- Unified proof helper for n = p - 1 (eps = 1) or n = p + 1 (eps = -1)
  have hcore :
      ∀ (n : Nat), n ≥ 1 → n % 2 = 0 →
        Int.ofNat p ∣ lucasU m n →
        Int.ofNat p ∣ (lucasL m n - 2 * eps) →
        2 * lucasL m p = (m * m + 4) * lucasU m n + eps * m * lucasL m n →
        let p2 := Int.ofNat p * Int.ofNat p
        Int.ofNat p ∣ lucasU m n ∧
          p2 ∣ (lucasL m n - 2 * eps) ∧
          p2 ∣ ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) ∧
          matCongr p2
            (matScale (2 * (m * m + 4)) (matPow (matM m) n))
            (matAdd (matScale (2 * (m * m + 4) * eps) matI)
                    (matScale (2 * (lucasL m p - m)) (matSub (matScale 2 (matM m)) (matScale m matI)))) ∧
          ((p2 ∣ lucasU m n ↔ matCongr p2 (matPow (matM m) n) (matScale eps matI)) ∧
           (p2 ∣ lucasU m n ↔ p2 ∣ (lucasL m p - m)) ∧
           (p2 ∣ (lucasL m p - m) ↔ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p))) := by
    intro n hn1 hnev hUn_p hLn_p hstep
    let p2 := Int.ofNat p * Int.ofNat p
    have hUn_sq : p2 ∣ (lucasU m n * lucasU m n) := by
      obtain ⟨q, hq⟩ := hUn_p
      exact ⟨q * q, by rw [hq]; calc Int.ofNat p * q * (Int.ofNat p * q) = Int.ofNat p * (q * (Int.ofNat p * q)) := Int.mul_assoc _ _ _
        _ = Int.ofNat p * (Int.ofNat p * (q * q)) := by rw [← Int.mul_assoc q (Int.ofNat p), Int.mul_comm q (Int.ofNat p), Int.mul_assoc]
        _ = (Int.ofNat p * Int.ofNat p) * (q * q) := (Int.mul_assoc _ _ _).symm⟩
    have hcas := lucas_cassini_identity m n
    have hpow_ev : (-1 : Int) ^ n = 1 := by
      rw [show n = 2 * (n / 2) by omega, int_neg_one_pow_even]
    rw [hpow_ev, Int.mul_one] at hcas
    have hLn_sq : p2 ∣ ((lucasL m n - 2 * eps) * (lucasL m n + 2 * eps)) := by
      have heps_sq : eps * eps = 1 := by rcases heps with rfl | rfl <;> rfl
      have hfac : (lucasL m n - 2 * eps) * (lucasL m n + 2 * eps) = lucasL m n * lucasL m n - 4 := by
        simp only [Int.sub_mul, Int.mul_add]
        have c1 : 2 * eps * (2 * eps) = 4 := by
          calc 2 * eps * (2 * eps) = 2 * (eps * (2 * eps)) := Int.mul_assoc _ _ _
            _ = 2 * (2 * (eps * eps)) := by rw [← Int.mul_assoc eps 2 eps, Int.mul_comm eps 2, Int.mul_assoc]
            _ = 4 := by rw [heps_sq]; rfl
        have c2 : lucasL m n * (2 * eps) = 2 * eps * lucasL m n := Int.mul_comm _ _
        omega
      rw [hfac, show lucasL m n * lucasL m n - 4 = (m * m + 4) * (lucasU m n * lucasU m n) by omega]
      exact Int.dvd_mul_of_dvd_right hUn_sq
    have hcop_Ln : ¬ Int.ofNat p ∣ (lucasL m n + 2 * eps) := by
      intro hd
      have h4e : Int.ofNat p ∣ (4 * eps) := by
        have : 4 * eps = (lucasL m n + 2 * eps) - (lucasL m n - 2 * eps) := by omega
        rw [this]; exact Int.dvd_sub hd hLn_p
      have h4 : Int.ofNat p ∣ (4 : Int) := by
        rcases heps with rfl | rfl
        · simpa using h4e
        · exact Int.dvd_neg.mp (by simpa using h4e)
      rcases prime_dvd_mul_int hp (show Int.ofNat p ∣ (2 : Int) * 2 from h4) with h2 | h2 <;> exact h2_ndvd h2
    have hLn_p2 : p2 ∣ (lucasL m n - 2 * eps) := prime_sq_dvd_mul_of_coprime hp hLn_sq hcop_Ln
    -- Step 2: Scalar carry law (m^2 + 4) * U_n - 2 * (L_p - m) = -eps * m * (L_n - 2 * eps)
    have hscalar_p2 : p2 ∣ ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) := by
      have heps_sq : eps * eps = 1 := by rcases heps with rfl | rfl <;> rfl
      have halg : (m * m + 4) * lucasU m n - 2 * (lucasL m p - m) = -(eps * m) * (lucasL m n - 2 * eps) := by
        have hm1 : -(eps * m) * (lucasL m n - 2 * eps) = -(eps * m * lucasL m n) + 2 * (eps * eps) * m := by
          rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]
          have c1 : eps * m * (2 * eps) = 2 * (eps * eps) * m := by
            calc eps * m * (2 * eps) = eps * (m * (2 * eps)) := Int.mul_assoc _ _ _
              _ = eps * (2 * (eps * m)) := by rw [← Int.mul_assoc m 2 eps, Int.mul_comm m 2, Int.mul_assoc, Int.mul_comm m eps]
              _ = 2 * (eps * (eps * m)) := by rw [← Int.mul_assoc eps 2, Int.mul_comm eps 2, Int.mul_assoc]
              _ = 2 * (eps * eps) * m := by rw [← Int.mul_assoc eps eps m, ← Int.mul_assoc 2]
          omega
        rw [hm1, heps_sq]; omega
      rw [halg]
      exact Int.dvd_mul_of_dvd_right hLn_p2
    -- Step 3: Matrix carry law via matM_pow_double_decomp
    have hmat_decomp : matScale 2 (matPow (matM m) n) =
        matAdd (matScale (lucasL m n) matI)
               (matScale (lucasU m n) (matSub (matScale 2 (matM m)) (matScale m matI))) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      have hd := matM_pow_double_decomp m (n - 1)
      rw [← hn_eq] at hd
      exact hd
    have hmat_p2 :
        matCongr p2
          (matScale (2 * (m * m + 4)) (matPow (matM m) n))
          (matAdd (matScale (2 * (m * m + 4) * eps) matI)
                  (matScale (2 * (lucasL m p - m)) (matSub (matScale 2 (matM m)) (matScale m matI)))) := by
      have hsc : matScale (2 * (m * m + 4)) (matPow (matM m) n) =
          matScale (m * m + 4) (matScale 2 (matPow (matM m) n)) := by
        cases matPow (matM m) n
        simp only [matScale]
        congr 1 <;> (rw [← Int.mul_assoc, Int.mul_comm (m * m + 4) 2])
      rw [hsc, hmat_decomp]
      simp only [matCongr, matScale, matAdd, matSub, matI, matM, Int.mul_zero, Int.mul_one, Int.zero_add, Int.sub_zero]
      have hD_Ln : p2 ∣ ((m * m + 4) * (lucasL m n - 2 * eps)) := Int.dvd_mul_of_dvd_right hLn_p2
      have hlin_comb : ∀ (D L U W c : Int),
          D * (L + U * c) - (2 * D * eps + 2 * W * c) =
            D * (L - 2 * eps) + (D * U - 2 * W) * c := by
        intro D L U W c
        rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc D U c]
        have h1 : D * (2 * eps) = 2 * D * eps := by
          rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hlin_comb (m * m + 4) (lucasL m n) (lucasU m n) (lucasL m p - m) (2 * m - m)]
        exact Int.dvd_add hD_Ln (Int.dvd_mul_of_dvd_left hscalar_p2)
      · have heq : (m * m + 4) * (lucasU m n * 2) - 2 * (lucasL m p - m) * 2 =
            ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) * 2 := by
          rw [Int.sub_mul, Int.mul_assoc (m * m + 4)]
        rw [heq]; exact Int.dvd_mul_of_dvd_left hscalar_p2
      · have heq : (m * m + 4) * (lucasU m n * 2) - 2 * (lucasL m p - m) * 2 =
            ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) * 2 := by
          rw [Int.sub_mul, Int.mul_assoc (m * m + 4)]
        rw [heq]; exact Int.dvd_mul_of_dvd_left hscalar_p2
      · rw [hlin_comb (m * m + 4) (lucasL m n) (lucasU m n) (lucasL m p - m) (0 - m)]
        exact Int.dvd_add hD_Ln (Int.dvd_mul_of_dvd_left hscalar_p2)
    -- Step 4: Exact 4-way Wall-Sun-Sun Equivalence
    have heq1 : p2 ∣ lucasU m n ↔ matCongr p2 (matPow (matM m) n) (matScale eps matI) := by
      constructor
      · intro hU_p2
        have hn_eq : n = (n - 1) + 1 := by omega
        have hM := matM_pow_eq_lucas m (n - 1)
        rw [← hn_eq] at hM
        rw [hM]
        simp only [matCongr, matScale, matI, Int.mul_one, Int.mul_zero, Int.sub_zero]
        have h00_2 : p2 ∣ (2 * (lucasU m (n - 1 + 2) - eps)) := by
          have heq : 2 * (lucasU m (n - 1 + 2) - eps) = (lucasL m n - 2 * eps) + m * lucasU m n := by
            have h1 := (lucas_neighbor_identities m (n - 1)).2.2.2
            have hrec : lucasU m (n - 1 + 2) = m * lucasU m n + lucasU m (n - 1) := by
              have : lucasU m (n - 1 + 2) = m * lucasU m (n - 1 + 1) + lucasU m (n - 1) := rfl
              rw [← hn_eq] at this; exact this
            rw [← hn_eq] at h1
            omega
          rw [heq]; exact Int.dvd_add hLn_p2 (Int.dvd_mul_of_dvd_right hU_p2)
        have h11_2 : p2 ∣ (2 * (lucasU m (n - 1) - eps)) := by
          have heq : 2 * (lucasU m (n - 1) - eps) = (lucasL m n - 2 * eps) - m * lucasU m n := by
            have h1 := (lucas_neighbor_identities m (n - 1)).2.2.2
            rw [← hn_eq] at h1
            omega
          rw [heq]; exact Int.dvd_sub hLn_p2 (Int.dvd_mul_of_dvd_right hU_p2)
        have h00 : p2 ∣ (lucasU m (n - 1 + 2) - eps) :=
          prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ 2]; exact h00_2) h2_ndvd
        have h11 : p2 ∣ (lucasU m (n - 1) - eps) :=
          prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ 2]; exact h11_2) h2_ndvd
        exact ⟨h00, hU_p2, hU_p2, h11⟩
      · intro hmc
        have hn_eq : n = (n - 1) + 1 := by omega
        have hM := matM_pow_eq_lucas m (n - 1)
        rw [← hn_eq] at hM
        rw [hM] at hmc
        simpa [matCongr, matScale, matI] using hmc.2.1
    have heq2 : p2 ∣ lucasU m n ↔ p2 ∣ (lucasL m p - m) := by
      constructor
      · intro hU_p2
        have h2L : p2 ∣ (2 * (lucasL m p - m)) := by
          have heq : 2 * (lucasL m p - m) = (m * m + 4) * lucasU m n - ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) := by omega
          rw [heq]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hU_p2) hscalar_p2
        exact prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ 2]; exact h2L) h2_ndvd
      · intro hL_p2
        have hDU : p2 ∣ ((m * m + 4) * lucasU m n) := by
          have heq : (m * m + 4) * lucasU m n = ((m * m + 4) * lucasU m n - 2 * (lucasL m p - m)) + 2 * (lucasL m p - m) := by omega
          rw [heq]; exact Int.dvd_add hscalar_p2 (Int.dvd_mul_of_dvd_right hL_p2)
        exact prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ (m * m + 4)]; exact hDU) hnd
    have heq3 : p2 ∣ (lucasL m p - m) ↔ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p) := by
      have hdec := (witt_s1_integrality_and_harmonic_lucas_law m p hp hodd).2.1
      have hp_ne : Int.ofNat p ≠ 0 := by intro h0; have hp0 : p = 0 := Int.ofNat.inj h0; have hp2 := hp.1; omega
      rw [hdec]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h1 : Int.ofNat p * (fermatQuo m p + wittS1Eigen m p) = Int.ofNat p * (Int.ofNat p * q) := by
          rw [hq, Int.mul_assoc]
        exact (Int.mul_eq_mul_left_iff hp_ne).mp h1
      · rintro ⟨q, hq⟩
        exact ⟨q, by rw [hq, Int.mul_assoc]⟩
    exact ⟨hUn_p, hLn_p2, hscalar_p2, hmat_p2, ⟨heq1, heq2, heq3⟩⟩
  rcases heps with rfl | rfl
  · simp only [↓reduceIte]
    have hp1 : (p - 1) + 1 = p := by omega
    have hnb := lucas_neighbor_identities m (p - 1)
    rw [hp1] at hnb
    have hU_p : Int.ofNat p ∣ lucasU m (p - 1) := by
      have h2U : Int.ofNat p ∣ (2 * lucasU m (p - 1)) := by
        have heq : 2 * lucasU m (p - 1) = (lucasL m p - m) - m * (lucasU m p - 1) := by
          have := hnb.2.2.2; rw [Int.mul_sub, Int.mul_one]; omega
        rw [heq]; exact Int.dvd_sub hLp_m (Int.dvd_mul_of_dvd_right hUp_eps)
      rcases prime_dvd_mul_int hp h2U with h2 | hU
      · exact False.elim (h2_ndvd h2)
      · exact hU
    have hL_p : Int.ofNat p ∣ (lucasL m (p - 1) - 2 * 1) := by
      have heq : lucasL m (p - 1) - 2 * 1 = 2 * (lucasU m p - 1) - m * lucasU m (p - 1) := by
        have := hnb.2.2.1; omega
      rw [heq]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hUp_eps) (Int.dvd_mul_of_dvd_right hU_p)
    exact hcore (p - 1) (by omega) (by omega) hU_p hL_p (by simpa using hnb.1)
  · have hne : (-1 : Int) ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    have hnb := lucas_neighbor_identities m p
    have hU_p : Int.ofNat p ∣ lucasU m (p + 1) := by
      have h2U : Int.ofNat p ∣ (2 * lucasU m (p + 1)) := by
        have heq : 2 * lucasU m (p + 1) = (lucasL m p - m) + m * (lucasU m p - (-1)) := by
          have := hnb.2.2.1; rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
        rw [heq]; exact Int.dvd_add hLp_m (Int.dvd_mul_of_dvd_right hUp_eps)
      rcases prime_dvd_mul_int hp h2U with h2 | hU
      · exact False.elim (h2_ndvd h2)
      · exact hU
    have hL_p : Int.ofNat p ∣ (lucasL m (p + 1) - 2 * (-1)) := by
      have heq : lucasL m (p + 1) - 2 * (-1) = 2 * (lucasU m p - (-1)) + m * lucasU m (p + 1) := by
        have := hnb.2.2.2; omega
      rw [heq]; exact Int.dvd_add (Int.dvd_mul_of_dvd_right hUp_eps) (Int.dvd_mul_of_dvd_right hU_p)
    have hstep : 2 * lucasL m p = (m * m + 4) * lucasU m (p + 1) + (-1) * m * lucasL m (p + 1) := by
      have := hnb.2.1
      have : (-1 : Int) * m * lucasL m (p + 1) = -(m * lucasL m (p + 1)) := by
        rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
      omega
    exact hcore (p + 1) (by omega) (by omega) hU_p hL_p hstep

/-- Exact Binomial Linearization of `(I + p * R)^r == I + r * p * R (mod p^2)` for ANY `Mat2`:
proves that if `M^k == I (mod p)`, then `M^{k*r} == I + r*(M^k - I) (mod p^2)`! -/
theorem matPow_near_identity_mod_p2 (p : Nat) (A : Mat2) (hA : matCongr (Int.ofNat p) A matI) :
    ∀ r : Nat,
      matCongr (Int.ofNat p * Int.ofNat p) (matPow A r)
        (matAdd matI (matScale (Int.ofNat r) (matSub A matI)))
  | 0 => by
      simp only [matPow, matCongr, matAdd, matScale, matSub, matI, show Int.ofNat 0 = (0 : Int) from rfl,
                 Int.zero_mul, Int.add_zero, Int.sub_self]
      exact ⟨Int.dvd_zero _, Int.dvd_zero _, Int.dvd_zero _, Int.dvd_zero _⟩
  | r + 1 => by
      have ih := matPow_near_identity_mod_p2 p A hA r
      let p2 := Int.ofNat p * Int.ofNat p
      have hD : matDvd (Int.ofNat p) (matSub A matI) := hA
      have hDsq : ∀ x y : Int, Int.ofNat p ∣ x → Int.ofNat p ∣ y → p2 ∣ (x * y) := by
        intro x y ⟨qx, hqx⟩ ⟨qy, hqy⟩
        exact ⟨qx * qy, by
          rw [hqx, hqy]
          calc Int.ofNat p * qx * (Int.ofNat p * qy) = Int.ofNat p * (qx * (Int.ofNat p * qy)) := Int.mul_assoc _ _ _
            _ = Int.ofNat p * (Int.ofNat p * (qx * qy)) := by rw [← Int.mul_assoc qx (Int.ofNat p), Int.mul_comm qx (Int.ofNat p), Int.mul_assoc]
            _ = p2 * (qx * qy) := (Int.mul_assoc _ _ _).symm⟩
      let D := matSub A matI
      let B := matAdd matI (matScale (Int.ofNat r) D)
      let E := matSub (matPow A r) B
      have hE : matDvd p2 E := ih
      have hA_eq : A = matAdd matI D := by
        dsimp only [D]; cases A; simp only [matAdd, matSub, matI]; congr 1 <;> omega
      have hPr_eq : matPow A r = matAdd B E := by
        dsimp only [E]; cases matPow A r; cases B; simp only [matAdd, matSub]; congr 1 <;> omega
      have hstep_gen : ∀ (X Y : Mat2),
          matSub (matMul (matAdd (matAdd matI (matScale (Int.ofNat r) X)) Y) (matAdd matI X))
                 (matAdd matI (matScale (Int.ofNat (r + 1)) X)) =
          matAdd (matScale (Int.ofNat r) (matMul X X)) (matMul Y (matAdd matI X)) := by
        intro X Y
        cases X; cases Y
        simp only [matMul, matAdd, matSub, matScale, matI, int_ofNat_add,
                   show Int.ofNat 1 = (1 : Int) from rfl,
                   Int.mul_one, Int.one_mul, Int.zero_add,
                   Int.add_mul, Int.mul_add, Int.mul_assoc]
        congr 1 <;> omega
      have hstep : matSub (matPow A (r + 1)) (matAdd matI (matScale (Int.ofNat (r + 1)) D)) =
          matAdd (matScale (Int.ofNat r) (matMul D D)) (matMul E A) := by
        rw [matPow, hPr_eq, hA_eq]
        exact hstep_gen D E
      change matDvd p2 (matSub (matPow A (r + 1)) (matAdd matI (matScale (Int.ofNat (r + 1)) D)))
      rw [hstep]
      have hDD : matDvd p2 (matMul D D) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Int.dvd_add (hDsq _ _ hD.1 hD.1) (hDsq _ _ hD.2.1 hD.2.2.1)
        · exact Int.dvd_add (hDsq _ _ hD.1 hD.2.1) (hDsq _ _ hD.2.1 hD.2.2.2)
        · exact Int.dvd_add (hDsq _ _ hD.2.2.1 hD.1) (hDsq _ _ hD.2.2.2 hD.2.2.1)
        · exact Int.dvd_add (hDsq _ _ hD.2.2.1 hD.2.1) (hDsq _ _ hD.2.2.2 hD.2.2.2)
      have hEA : matDvd p2 (matMul E A) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Int.dvd_add (Int.dvd_mul_of_dvd_left hE.1) (Int.dvd_mul_of_dvd_left hE.2.1)
        · exact Int.dvd_add (Int.dvd_mul_of_dvd_left hE.1) (Int.dvd_mul_of_dvd_left hE.2.1)
        · exact Int.dvd_add (Int.dvd_mul_of_dvd_left hE.2.2.1) (Int.dvd_mul_of_dvd_left hE.2.2.2)
        · exact Int.dvd_add (Int.dvd_mul_of_dvd_left hE.2.2.1) (Int.dvd_mul_of_dvd_left hE.2.2.2)
      exact ⟨Int.dvd_add (Int.dvd_mul_of_dvd_right hDD.1) hEA.1,
             Int.dvd_add (Int.dvd_mul_of_dvd_right hDD.2.1) hEA.2.1,
             Int.dvd_add (Int.dvd_mul_of_dvd_right hDD.2.2.1) hEA.2.2.1,
             Int.dvd_add (Int.dvd_mul_of_dvd_right hDD.2.2.2) hEA.2.2.2⟩

/-- Universal Pisano Period-Lift Equivalence Theorem:
Let `p` be an odd prime with `p ∤ (m^2 + 4)` and sector `eps in {+1, -1}` (`p | ((m^2+4)^{(p-1)/2} - eps)`),
and let `n = if eps = 1 then p - 1 else p + 1`. For ANY period `k` dividing `2 * n` with
`M_m^k == I (mod p)`:
1. **Wall-Sun-Sun Period Collapse Equivalence:**
   `M_m^k == I (mod p^2) <-> p | (fermatQuo m p + wittS1Eigen m p)`!
2. **Exact `p`-Fold Period Lift:**
   `M_m^{k * p} == I (mod p^2)` ALWAYS holds, and if `¬ (p | (fermatQuo m p + wittS1Eigen m p))`
   then `M_m^{k * r} != I (mod p^2)` for EVERY `1 <= r < p` (when k is the minimal period modulo p, this gives the exact minimal period p*k modulo p^2; otherwise the statement is only about the listed multiples of k). -/
theorem pisano_period_lift_exact_equivalence
    (m : Int) (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ Int.ofNat p ∣ (m * m + 4))
    (eps : Int) (heps : eps = 1 ∨ eps = -1)
    (hleg : Int.ofNat p ∣ ((m * m + 4) ^ ((p - 1) / 2) - eps))
    (k : Nat) (hk_per : matCongr (Int.ofNat p) (matPow (matM m) k) matI)
    (hk_dvd : k ∣ 2 * (if eps = 1 then p - 1 else p + 1)) :
    let p2 := Int.ofNat p * Int.ofNat p
    (matCongr p2 (matPow (matM m) k) matI ↔ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p)) ∧
      matCongr p2 (matPow (matM m) (k * p)) matI ∧
      (¬ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p) →
        ∀ r : Nat, 1 ≤ r → r < p → ¬ matCongr p2 (matPow (matM m) (k * r)) matI) := by
  let n := if eps = 1 then p - 1 else p + 1
  let p2 := Int.ofNat p * Int.ofNat p
  have hp_ge3 : 3 ≤ p := by have hp2 := hp.1; omega
  have h2_ndvd : ¬ Int.ofNat p ∣ (2 : Int) := by
    intro h2
    have h2_nat : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2_nat
    omega
  obtain ⟨hUn_p, _, _, _, ⟨heq1, heq2, heq3⟩⟩ :=
    metallic_clock_universal_witt_carry_and_wss_equiv m p hp hodd hnd eps heps hleg
  have hM2n_equiv : matCongr p2 (matPow (matM m) (2 * n)) matI ↔
      matCongr p2 (matPow (matM m) n) (matScale eps matI) := by
    -- Write M^n = eps*I + D where p | D (from matM_pow_double_decomp + p | U_n + p^2 | L_n - 2*eps)
    have hMn_mod_p : matCongr (Int.ofNat p) (matPow (matM m) n) (matScale eps matI) := by
      have hn1 : n ≥ 1 := by simp only [n]; split <;> omega
      have hM := matM_pow_eq_lucas m (n - 1)
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [← hn_eq] at hM
      rw [hM]
      simp only [matCongr, matScale, matI, Int.mul_one, Int.mul_zero, Int.sub_zero]
      have hLn_p : Int.ofNat p ∣ (lucasL m n - 2 * eps) := by
        obtain ⟨_, hLn_p2, _, _, _⟩ :=
          metallic_clock_universal_witt_carry_and_wss_equiv m p hp hodd hnd eps heps hleg
        obtain ⟨q, hq⟩ := hLn_p2
        exact ⟨Int.ofNat p * q, by rw [hq, Int.mul_assoc]⟩
      have h00_2 : Int.ofNat p ∣ (2 * (lucasU m (n - 1 + 2) - eps)) := by
        have heq : 2 * (lucasU m (n - 1 + 2) - eps) = (lucasL m n - 2 * eps) + m * lucasU m n := by
          have h1 := (lucas_neighbor_identities m (n - 1)).2.2.2
          have hrec : lucasU m (n - 1 + 2) = m * lucasU m n + lucasU m (n - 1) := by
            have : lucasU m (n - 1 + 2) = m * lucasU m (n - 1 + 1) + lucasU m (n - 1) := rfl
            rw [← hn_eq] at this; exact this
          rw [← hn_eq] at h1; omega
        rw [heq]; exact Int.dvd_add hLn_p (Int.dvd_mul_of_dvd_right hUn_p)
      have h11_2 : Int.ofNat p ∣ (2 * (lucasU m (n - 1) - eps)) := by
        have heq : 2 * (lucasU m (n - 1) - eps) = (lucasL m n - 2 * eps) - m * lucasU m n := by
          have h1 := (lucas_neighbor_identities m (n - 1)).2.2.2
          rw [← hn_eq] at h1; omega
        rw [heq]; exact Int.dvd_sub hLn_p (Int.dvd_mul_of_dvd_right hUn_p)
      have h00 : Int.ofNat p ∣ (lucasU m (n - 1 + 2) - eps) := by
        rcases prime_dvd_mul_int hp h00_2 with h2 | h; exact False.elim (h2_ndvd h2); exact h
      have h11 : Int.ofNat p ∣ (lucasU m (n - 1) - eps) := by
        rcases prime_dvd_mul_int hp h11_2 with h2 | h; exact False.elim (h2_ndvd h2); exact h
      exact ⟨h00, hUn_p, hUn_p, h11⟩
    -- Now (eps*I + D)^2 = I + 2*eps*D + D^2 == I + 2*eps*D (mod p^2)!
    let A := matPow (matM m) n
    let D := matSub A (matScale eps matI)
    have hD_p : matDvd (Int.ofNat p) D := hMn_mod_p
    have hA_eq : A = matAdd (matScale eps matI) D := by
      dsimp only [D]; cases A; simp only [matAdd, matSub, matScale, matI]; congr 1 <;> omega
    have h2n_eq : matPow (matM m) (2 * n) = matMul A A := by
      rw [show 2 * n = n + n by omega, matPow_add]
    have hA2_gen : ∀ X : Mat2,
        matSub (matMul (matAdd (matScale eps matI) X) (matAdd (matScale eps matI) X)) matI =
          matAdd (matScale (2 * eps) X) (matMul X X) := by
      intro X
      have heps_sq : eps * eps = 1 := by rcases heps with rfl | rfl <;> rfl
      cases X with | mk d00 d01 d10 d11 =>
      simp only [matMul, matAdd, matSub, matScale, matI, Int.mul_zero, Int.mul_one, Int.zero_add,
                 Int.add_mul, Int.mul_add, show (2 : Int) * eps = eps + eps by omega]
      congr 1 <;> ((try rw [heps_sq]); (try rw [Int.mul_comm d00 eps]); (try rw [Int.mul_comm d01 eps]);
                   (try rw [Int.mul_comm d10 eps]); (try rw [Int.mul_comm d11 eps]); omega)
    have hA2_diff : matSub (matMul A A) matI = matAdd (matScale (2 * eps) D) (matMul D D) := by
      rw [hA_eq]; exact hA2_gen D
    have hDD : matDvd p2 (matMul D D) := by
      have hsq : ∀ x y : Int, Int.ofNat p ∣ x → Int.ofNat p ∣ y → p2 ∣ (x * y) := by
        intro x y ⟨qx, hqx⟩ ⟨qy, hqy⟩
        exact ⟨qx * qy, by rw [hqx, hqy]; calc Int.ofNat p * qx * (Int.ofNat p * qy) = Int.ofNat p * (qx * (Int.ofNat p * qy)) := Int.mul_assoc _ _ _
          _ = Int.ofNat p * (Int.ofNat p * (qx * qy)) := by rw [← Int.mul_assoc qx (Int.ofNat p), Int.mul_comm qx (Int.ofNat p), Int.mul_assoc]
          _ = p2 * (qx * qy) := (Int.mul_assoc _ _ _).symm⟩
      exact ⟨Int.dvd_add (hsq _ _ hD_p.1 hD_p.1) (hsq _ _ hD_p.2.1 hD_p.2.2.1),
             Int.dvd_add (hsq _ _ hD_p.1 hD_p.2.1) (hsq _ _ hD_p.2.1 hD_p.2.2.2),
             Int.dvd_add (hsq _ _ hD_p.2.2.1 hD_p.1) (hsq _ _ hD_p.2.2.2 hD_p.2.2.1),
             Int.dvd_add (hsq _ _ hD_p.2.2.1 hD_p.2.1) (hsq _ _ hD_p.2.2.2 hD_p.2.2.2)⟩
    have h2e_ndvd : ¬ Int.ofNat p ∣ (2 * eps) := by
      rcases heps with rfl | rfl
      · simpa using h2_ndvd
      · intro h; exact h2_ndvd (Int.dvd_neg.mp (by simpa using h))
    have hiff_entry : ∀ x y : Int, p2 ∣ y → (p2 ∣ (2 * eps * x + y) ↔ p2 ∣ x) := by
      intro x y hy
      constructor
      · intro hsum
        have h2ex : p2 ∣ (2 * eps * x) := by
          have : 2 * eps * x = (2 * eps * x + y) - y := by omega
          rw [this]; exact Int.dvd_sub hsum hy
        exact prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ (2 * eps)]; exact h2ex) h2e_ndvd
      · intro hx; exact Int.dvd_add (Int.dvd_mul_of_dvd_right hx) hy
    change matDvd p2 (matSub (matPow (matM m) (2 * n)) matI) ↔ matDvd p2 D
    rw [h2n_eq, hA2_diff]
    simp only [matDvd, matAdd, matScale]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(hiff_entry _ _ hDD.1).mp h1, (hiff_entry _ _ hDD.2.1).mp h2,
                                     (hiff_entry _ _ hDD.2.2.1).mp h3, (hiff_entry _ _ hDD.2.2.2).mp h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨(hiff_entry _ _ hDD.1).mpr h1, (hiff_entry _ _ hDD.2.1).mpr h2,
                                     (hiff_entry _ _ hDD.2.2.1).mpr h3, (hiff_entry _ _ hDD.2.2.2).mpr h4⟩⟩
  -- Now tie M^k to M^{2n} via 2n = k * q with p not dividing q!
  obtain ⟨q, hq⟩ := hk_dvd
  have hp_ndvd_2n : ¬ p ∣ (2 * n) := by
    intro hd
    rcases prime_dvd_mul_nat hp hd with h2 | hn
    · exact h2_ndvd (Int.ofNat_dvd.mpr h2)
    · have : n = p - 1 ∨ n = p + 1 := by simp only [n]; split; exact Or.inl rfl; exact Or.inr rfl
      rcases this with h1 | h2
      · rw [h1] at hn; have := Nat.le_of_dvd (by omega) hn; omega
      · rw [h2] at hn
        have h1 : p ∣ 1 := by
          have := Nat.dvd_sub hn (Nat.dvd_refl p)
          simpa using this
        have := Nat.le_of_dvd (by omega) h1; omega
  have hp_ndvd_q : ¬ Int.ofNat p ∣ Int.ofNat q := by
    intro hqd
    exact hp_ndvd_2n (Nat.dvd_trans (Int.ofNat_dvd.mp hqd) ⟨k, by rw [hq, Nat.mul_comm]⟩)
  have hlin_q := matPow_near_identity_mod_p2 p (matPow (matM m) k) hk_per q
  rw [← matPow_mul, ← hq] at hlin_q
  have hcongr_k_2n : matCongr p2 (matPow (matM m) k) matI ↔ matCongr p2 (matPow (matM m) (2 * n)) matI := by
    have hstep_e : ∀ x y : Int, p2 ∣ (y - Int.ofNat q * x) → (p2 ∣ x ↔ p2 ∣ y) := by
      intro x y hxy
      constructor
      · intro hx
        have : y = (y - Int.ofNat q * x) + Int.ofNat q * x := by omega
        rw [this]; exact Int.dvd_add hxy (Int.dvd_mul_of_dvd_right hx)
      · intro hy
        have hqx : p2 ∣ (Int.ofNat q * x) := by
          have : Int.ofNat q * x = y - (y - Int.ofNat q * x) := by omega
          rw [this]; exact Int.dvd_sub hy hxy
        exact prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ (Int.ofNat q)]; exact hqx) hp_ndvd_q
    have hsub_add : ∀ a b c : Int, a - (b + c) = a - b - c := fun _ _ _ => by omega
    simp only [matCongr, matAdd, matScale, matSub, matI, Int.zero_add, Int.sub_zero] at hlin_q ⊢
    have h1 : p2 ∣ (((matPow (matM m) (2 * n)).a00 - 1) - Int.ofNat q * ((matPow (matM m) k).a00 - 1)) := by
      have := hlin_q.1; rw [hsub_add] at this; exact this
    have h2 : p2 ∣ ((matPow (matM m) (2 * n)).a01 - Int.ofNat q * (matPow (matM m) k).a01) := hlin_q.2.1
    have h3 : p2 ∣ ((matPow (matM m) (2 * n)).a10 - Int.ofNat q * (matPow (matM m) k).a10) := hlin_q.2.2.1
    have h4 : p2 ∣ (((matPow (matM m) (2 * n)).a11 - 1) - Int.ofNat q * ((matPow (matM m) k).a11 - 1)) := by
      have := hlin_q.2.2.2; rw [hsub_add] at this; exact this
    exact ⟨fun ⟨a1, a2, a3, a4⟩ => ⟨(hstep_e _ _ h1).mp a1, (hstep_e _ _ h2).mp a2,
                                     (hstep_e _ _ h3).mp a3, (hstep_e _ _ h4).mp a4⟩,
           fun ⟨a1, a2, a3, a4⟩ => ⟨(hstep_e _ _ h1).mpr a1, (hstep_e _ _ h2).mpr a2,
                                     (hstep_e _ _ h3).mpr a3, (hstep_e _ _ h4).mpr a4⟩⟩
  have hmain_iff : matCongr p2 (matPow (matM m) k) matI ↔ Int.ofNat p ∣ (fermatQuo m p + wittS1Eigen m p) :=
    hcongr_k_2n.trans (hM2n_equiv.trans (heq1.symm.trans (heq2.trans heq3)))
  refine ⟨hmain_iff, ?_, ?_⟩
  · -- M^{k*p} == I (mod p^2) unconditionally!
    have hlin_p := matPow_near_identity_mod_p2 p (matPow (matM m) k) hk_per p
    rw [← matPow_mul] at hlin_p
    have hp_mul : ∀ x : Int, Int.ofNat p ∣ x → p2 ∣ (Int.ofNat p * x) := by
      intro x ⟨c, hc⟩; exact ⟨c, by rw [hc, Int.mul_assoc]⟩
    simp only [matCongr, matAdd, matScale, matSub, matI, Int.zero_add, Int.sub_zero] at hlin_p hk_per ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (matPow (matM m) (k * p)).a00 - 1 =
          ((matPow (matM m) (k * p)).a00 - (1 + Int.ofNat p * ((matPow (matM m) k).a00 - 1))) +
          Int.ofNat p * ((matPow (matM m) k).a00 - 1) := by omega
      rw [this]; exact Int.dvd_add hlin_p.1 (hp_mul _ hk_per.1)
    · have : (matPow (matM m) (k * p)).a01 =
          ((matPow (matM m) (k * p)).a01 - Int.ofNat p * (matPow (matM m) k).a01) +
          Int.ofNat p * (matPow (matM m) k).a01 := by omega
      rw [this]; exact Int.dvd_add hlin_p.2.1 (hp_mul _ hk_per.2.1)
    · have : (matPow (matM m) (k * p)).a10 =
          ((matPow (matM m) (k * p)).a10 - Int.ofNat p * (matPow (matM m) k).a10) +
          Int.ofNat p * (matPow (matM m) k).a10 := by omega
      rw [this]; exact Int.dvd_add hlin_p.2.2.1 (hp_mul _ hk_per.2.2.1)
    · have : (matPow (matM m) (k * p)).a11 - 1 =
          ((matPow (matM m) (k * p)).a11 - (1 + Int.ofNat p * ((matPow (matM m) k).a11 - 1))) +
          Int.ofNat p * ((matPow (matM m) k).a11 - 1) := by omega
      rw [this]; exact Int.dvd_add hlin_p.2.2.2 (hp_mul _ hk_per.2.2.2)
  · intro hnw r hr1 hrp hkr
    have hr_ndvd : ¬ Int.ofNat p ∣ Int.ofNat r := by
      intro hd; have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd); omega
    have hlin_r := matPow_near_identity_mod_p2 p (matPow (matM m) k) hk_per r
    rw [← matPow_mul] at hlin_r
    have hstep_r : ∀ x y : Int, p2 ∣ (y - Int.ofNat r * x) → p2 ∣ y → p2 ∣ x := by
      intro x y hxy hy
      have hrx : p2 ∣ (Int.ofNat r * x) := by
        have : Int.ofNat r * x = y - (y - Int.ofNat r * x) := by omega
        rw [this]; exact Int.dvd_sub hy hxy
      exact prime_sq_dvd_mul_of_coprime hp (by rw [Int.mul_comm _ (Int.ofNat r)]; exact hrx) hr_ndvd
    have hsub_add : ∀ a b c : Int, a - (b + c) = a - b - c := fun _ _ _ => by omega
    simp only [matCongr, matAdd, matScale, matSub, matI, Int.zero_add, Int.sub_zero] at hlin_r hkr
    have hk_p2 : matCongr p2 (matPow (matM m) k) matI := by
      simp only [matCongr, matI, Int.sub_zero]
      refine ⟨hstep_r _ _ (by have := hlin_r.1; rw [hsub_add] at this; exact this) hkr.1,
              hstep_r _ _ hlin_r.2.1 hkr.2.1,
              hstep_r _ _ hlin_r.2.2.1 hkr.2.2.1,
              hstep_r _ _ (by have := hlin_r.2.2.2; rw [hsub_add] at this; exact this) hkr.2.2.2⟩
    exact hnw (hmain_iff.mp hk_p2)

/-- Universal Refutation of Naive `(M_m - I)^p / p` Witt-Carry Lift:
Since `det(M_m - I) = -m`, for EVERY `m : Int` and EVERY prime `p` with `p ∤ m`,
`det((M_m - I)^p) = (-m)^p` is NOT divisible by `p`, so `(M_m - I)^p` is NEVER divisible by `p`! -/
theorem naive_M_minus_I_pow_p_universal_obstruction
    (m : Int) (p : Nat) (hp : IsPrime p) (hnm : ¬ Int.ofNat p ∣ m) :
    matDet (matSub (matM m) matI) = -m ∧
      ¬ matDvd (Int.ofNat p) (matPow (matSub (matM m) matI) p) := by
  have hdet1 : matDet (matSub (matM m) matI) = -m := by
    simp [matDet, matSub, matM, matI]; omega
  refine ⟨hdet1, ?_⟩
  intro hdvd
  have hdet_dvd : Int.ofNat p ∣ matDet (matPow (matSub (matM m) matI) p) := by
    simp only [matDet]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdvd.1) (Int.dvd_mul_of_dvd_left hdvd.2.1)
  rw [matDet_pow, hdet1] at hdet_dvd
  have hpow_dvd : ∀ r : Nat, Int.ofNat p ∣ (-m) ^ r → Int.ofNat p ∣ (-m) := by
    intro r
    induction r with
    | zero =>
        intro h1
        rw [Int.pow_zero] at h1
        have h1_nat : p ∣ 1 := Int.ofNat_dvd.mp h1
        have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h1_nat
        have hp2 := hp.1; omega
    | succ t ih =>
        intro hst
        rw [Int.pow_succ] at hst
        rcases prime_dvd_mul_int hp hst with ht | hm
        · exact ih ht
        · exact hm
  exact hnm (Int.dvd_neg.mp (hpow_dvd p hdet_dvd))

/-- Concrete witness refuting naive `(M_1 - I)^3 / 3` (`det = -1`, entries `[[-1, 2], [2, -3]]`). -/
theorem naive_M1_minus_I_cube_witness :
    matPow (matSub (matM 1) matI) 3 = ⟨-1, 2, 2, -3⟩ ∧
      matDet (matPow (matSub (matM 1) matI) 3) = -1 := by
  decide

/-! ## Section 4: Split/Inert Companion (Mersenne Prime Inertness vs Fermat-Shift Moduli) -/

/-- Universal Mersenne Mod-4 Residue: for EVERY `r >= 2`, `(2^r - 1) % 4 = 3`. -/
theorem mersenne_mod4_eq_3 (r : Nat) (hr : 2 ≤ r) : (2 ^ r - 1) % 4 = 3 := by
  have h4 : 4 ∣ 2 ^ r := by
    have hsplit : r = (r - 2) + 2 := by omega
    rw [hsplit, Nat.pow_add]
    exact ⟨2 ^ (r - 2), by omega⟩
  obtain ⟨q, hq⟩ := h4
  have hpos : 1 ≤ q := by
    have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    omega
  omega

/-- Universal Gaussian Inertness of `p == 3 (mod 4)` Primes:
NO prime `p` with `p % 4 = 3` admits ANY integer `a` with `p | (a^2 + 1)`!
In particular, NO Mersenne prime `2^r - 1` (`r >= 2`) is ever Gaussian-split or Tier-A! -/
theorem prime_mod4_eq3_gaussian_inert (p : Nat) (hp : IsPrime p) (h3 : p % 4 = 3) :
    ∀ a : Int, ¬ Int.ofNat p ∣ (a * a + 1) := by
  intro a ha
  have hodd : p % 2 = 1 := by omega
  have hna : ¬ Int.ofNat p ∣ a := by
    intro hpa
    have h1 : Int.ofNat p ∣ (1 : Int) := by
      have : (1 : Int) = (a * a + 1) - a * a := by omega
      rw [this]; exact Int.dvd_sub ha (Int.dvd_mul_of_dvd_left hpa)
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h1)
    have := hp.1; omega
  have hflt := fermat_little_odd_int hp hodd a
  have hfac : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    calc
      a ^ p - a = a ^ ((p - 1) + 1) - a := by rw [← hp1]
      _ = a ^ (p - 1) * a - a := by rw [Int.pow_succ]
      _ = a * a ^ (p - 1) - a * 1 := by rw [Int.mul_comm a (a ^ (p - 1)), Int.mul_one]
      _ = a * (a ^ (p - 1) - 1) := (Int.mul_sub _ _ _).symm
  rw [hfac] at hflt
  have hpm1 : Int.ofNat p ∣ (a ^ (p - 1) - 1) := by
    rcases prime_dvd_mul_int hp hflt with h1 | h2
    · exact False.elim (hna h1)
    · exact h2
  -- Write p - 1 = 2 * (2 * t + 1), so a^{p-1} = (a^2)^{2t+1} == (-1)^{2t+1} = -1 (mod p)!
  have ht : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hpow_mod : ∀ n : Nat, Int.ofNat p ∣ ((a * a) ^ n - (-1 : Int) ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ s ih =>
        rw [Int.pow_succ, Int.pow_succ]
        have heq : (a * a) ^ s * (a * a) - (-1 : Int) ^ s * (-1) =
            ((a * a) ^ s - (-1 : Int) ^ s) * (a * a) + (-1 : Int) ^ s * (a * a + 1) := by
          simp only [Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_neg]; omega
        rw [heq]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) (Int.dvd_mul_of_dvd_right ha)
  have h2t1 := hpow_mod (2 * (p / 4) + 1)
  rw [int_neg_one_pow_odd] at h2t1
  have hap : a ^ (p - 1) = (a * a) ^ (2 * (p / 4) + 1) := by
    rw [ht]
    have hmul_p : ∀ r : Nat, a ^ (2 * r) = (a * a) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, ihs, Int.pow_succ, Int.mul_assoc]
    exact hmul_p (2 * (p / 4) + 1)
  rw [hap] at hpm1
  have h2 : Int.ofNat p ∣ (2 : Int) := by
    have : (2 : Int) = ((a * a) ^ (2 * (p / 4) + 1) - (-1)) - ((a * a) ^ (2 * (p / 4) + 1) - 1) := by omega
    rw [this]; exact Int.dvd_sub h2t1 hpm1
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h2)
  omega

/-- Universal Mersenne Prime Non-Split Corollary:
if `p = 2^r - 1` (`r >= 2`) is prime, then `p` NEVER divides `a^2 + 1` for ANY integer `a`,
and in particular NEVER divides any Fermat-shift number `2^{2k} + 1`! -/
theorem mersenne_prime_never_gaussian_or_fermat_shift (r : Nat) (hr : 2 ≤ r)
    (hp : IsPrime (2 ^ r - 1)) :
    (∀ a : Int, ¬ Int.ofNat (2 ^ r - 1) ∣ (a * a + 1)) ∧
      (∀ k : Nat, ¬ (2 ^ r - 1) ∣ (2 ^ (2 * k) + 1)) := by
  have h3 := mersenne_mod4_eq_3 r hr
  have hgi := prime_mod4_eq3_gaussian_inert (2 ^ r - 1) hp h3
  refine ⟨hgi, ?_⟩
  intro k hdiv
  have hsq : 2 ^ (2 * k) + 1 = 2 ^ k * 2 ^ k + 1 := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]
  rw [hsq] at hdiv
  have hi : Int.ofNat (2 ^ r - 1) ∣ (Int.ofNat (2 ^ k) * Int.ofNat (2 ^ k) + 1) := by
    rw [← int_ofNat_mul, show (1 : Int) = Int.ofNat 1 from rfl, ← int_ofNat_add]
    exact Int.ofNat_dvd.mpr hdiv
  exact hgi (Int.ofNat (2 ^ k)) hi

/-- Universal Fermat-Shift Moduli Split Theorem:
every odd prime `p` dividing `2^{2k} + 1` has exact power-of-2 shift root `a = 2^k`
(`p | (a^2 + 1)`) AND satisfies `p % 4 = 1`! -/
theorem fermat_shift_prime_has_pow2_root_and_mod4_eq1 (p k : Nat)
    (hp : IsPrime p) (hodd : p % 2 = 1) (hdiv : p ∣ (2 ^ (2 * k) + 1)) :
    Int.ofNat p ∣ (Int.ofNat (2 ^ k) * Int.ofNat (2 ^ k) + 1) ∧ p % 4 = 1 := by
  have hsq : 2 ^ (2 * k) + 1 = 2 ^ k * 2 ^ k + 1 := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]
  have hroot : Int.ofNat p ∣ (Int.ofNat (2 ^ k) * Int.ofNat (2 ^ k) + 1) := by
    rw [← int_ofNat_mul, show (1 : Int) = Int.ofNat 1 from rfl, ← int_ofNat_add, ← hsq]
    exact Int.ofNat_dvd.mpr hdiv
  refine ⟨hroot, ?_⟩
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h1 | h3
  · exact h1
  · exact False.elim (prime_mod4_eq3_gaussian_inert p hp h3 (Int.ofNat (2 ^ k)) hroot)

/-! ## Section 5: Exact Certified Witnesses (Generalized Wall-Sun-Sun Primes & Fermat-Shift Roots) -/

/-- Exact trace law `tr(M_m^n) = L_n(m)` for ALL `m : Int, n : Nat` (justifying fast binary-powered trace evaluation). -/
theorem matM_trace_eq_lucasL (m : Int) :
    ∀ n : Nat, (matPow (matM m) n).a00 + (matPow (matM m) n).a11 = lucasL m n
  | 0 => by simp [matPow, matI, lucasL]
  | n + 1 => by
      rw [matM_pow_eq_lucas m n, lucasL_eq_U_sum m n]

/-- Fast fuel-bounded binary modular exponentiation over `Nat` for `O(log n)` kernel verification. -/
structure Mat2Nat where
  a00 : Nat
  a01 : Nat
  a10 : Nat
  a11 : Nat
  deriving DecidableEq

def matINat (M : Nat) : Mat2Nat := ⟨1 % M, 0, 0, 1 % M⟩

def matMNat (m M : Nat) : Mat2Nat := ⟨m % M, 1 % M, 1 % M, 0⟩

def matMulModNat (A B : Mat2Nat) (M : Nat) : Mat2Nat :=
  ⟨(A.a00 * B.a00 + A.a01 * B.a10) % M, (A.a00 * B.a01 + A.a01 * B.a11) % M,
   (A.a10 * B.a00 + A.a11 * B.a10) % M, (A.a10 * B.a01 + A.a11 * B.a11) % M⟩

def matPowModNatFuel (A : Mat2Nat) (M : Nat) : Nat → Nat → Mat2Nat
  | 0, _ => matINat M
  | fuel + 1, n =>
      if n = 0 then matINat M
      else
        let half := matPowModNatFuel A M fuel (n / 2)
        let sq := matMulModNat half half M
        if n % 2 = 0 then sq else matMulModNat sq A M

def matPowModNat (m M n : Nat) : Mat2Nat :=
  matPowModNatFuel (matMNat m M) M 10 n

def lucasLModNat (m M n : Nat) : Nat :=
  let P := matPowModNat m M n
  (P.a00 + P.a11) % M

def powModNatFuel (a M : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % M
  | fuel + 1, n =>
      if n = 0 then 1 % M
      else
        let half := powModNatFuel a M fuel (n / 2)
        let sq := (half * half) % M
        if n % 2 = 0 then sq else (sq * a) % M

def powModNat (a M n : Nat) : Nat :=
  powModNatFuel a M 10 n

/-- Lift a `Mat2Nat` to `Mat2` over `Int`. -/
def mat2OfNat (A : Mat2Nat) : Mat2 :=
  ⟨Int.ofNat A.a00, Int.ofNat A.a01, Int.ofNat A.a10, Int.ofNat A.a11⟩

private theorem int_ofNat_mod_congr (x M : Nat) :
    Int.ofNat M ∣ (Int.ofNat x - Int.ofNat (x % M)) := by
  refine ⟨Int.ofNat (x / M), ?_⟩
  have hdiv : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
  have hi : Int.ofNat x = Int.ofNat M * Int.ofNat (x / M) + Int.ofNat (x % M) := by
    rw [← int_ofNat_mul, ← int_ofNat_add, ← hdiv]
  omega

private theorem int_congr_trans {M a b c : Int} (h1 : M ∣ (a - b)) (h2 : M ∣ (b - c)) :
    M ∣ (a - c) := by
  have heq : a - c = (a - b) + (b - c) := by omega
  rw [heq]; exact Int.dvd_add h1 h2

private theorem int_congr_mul {M a b c d : Int} (h1 : M ∣ (a - c)) (h2 : M ∣ (b - d)) :
    M ∣ (a * b - c * d) := by
  have heq : a * b - c * d = (a - c) * b + c * (b - d) := by
    rw [Int.sub_mul, Int.mul_sub]; omega
  rw [heq]; exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

private theorem matCongr_trans {M : Int} {A B C : Mat2}
    (h1 : matCongr M A B) (h2 : matCongr M B C) : matCongr M A C :=
  ⟨int_congr_trans h1.1 h2.1, int_congr_trans h1.2.1 h2.2.1,
   int_congr_trans h1.2.2.1 h2.2.2.1, int_congr_trans h1.2.2.2 h2.2.2.2⟩

private theorem matCongr_mul {M : Int} {A B C D : Mat2}
    (h1 : matCongr M A C) (h2 : matCongr M B D) : matCongr M (matMul A B) (matMul C D) := by
  have hadd : ∀ x1 x2 y1 y2 : Int, M ∣ (x1 - y1) → M ∣ (x2 - y2) → M ∣ ((x1 + x2) - (y1 + y2)) := by
    intro x1 x2 y1 y2 ha hb
    have : (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := by omega
    rw [this]; exact Int.dvd_add ha hb
  exact ⟨hadd _ _ _ _ (int_congr_mul h1.1 h2.1) (int_congr_mul h1.2.1 h2.2.2.1),
         hadd _ _ _ _ (int_congr_mul h1.1 h2.2.1) (int_congr_mul h1.2.1 h2.2.2.2),
         hadd _ _ _ _ (int_congr_mul h1.2.2.1 h2.1) (int_congr_mul h1.2.2.2 h2.2.2.1),
         hadd _ _ _ _ (int_congr_mul h1.2.2.1 h2.2.1) (int_congr_mul h1.2.2.2 h2.2.2.2)⟩

private theorem matMulModNat_congr (A B : Mat2Nat) (M : Nat) :
    matCongr (Int.ofNat M) (matMul (mat2OfNat A) (mat2OfNat B)) (mat2OfNat (matMulModNat A B M)) := by
  simp only [matCongr, matMul, mat2OfNat, matMulModNat, ← int_ofNat_mul, ← int_ofNat_add]
  exact ⟨int_ofNat_mod_congr _ M, int_ofNat_mod_congr _ M, int_ofNat_mod_congr _ M, int_ofNat_mod_congr _ M⟩

/-- Universal Soundness of Fast Binary `powModNatFuel`:
for ALL `a, M, fuel, n` with `n < 2^fuel`, `M | (a^n - powModNatFuel a M fuel n)`. -/
theorem powModNat_sound (a M : Nat) :
    ∀ fuel n : Nat, n < 2 ^ fuel →
      Int.ofNat M ∣ ((Int.ofNat a) ^ n - Int.ofNat (powModNatFuel a M fuel n))
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      simpa [powModNatFuel, Int.pow_zero] using int_ofNat_mod_congr 1 M
  | fuel + 1, n, hn => by
      simp only [powModNatFuel]
      by_cases h0 : n = 0
      · subst h0
        simp only [↓reduceIte]
        simpa [Int.pow_zero] using int_ofNat_mod_congr 1 M
      · simp only [h0, ↓reduceIte]
        have hhalf_lt : n / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
          omega
        have ih := powModNat_sound a M fuel (n / 2) hhalf_lt
        let half := powModNatFuel a M fuel (n / 2)
        have hsq1 : Int.ofNat M ∣ ((Int.ofNat a) ^ (n / 2) * (Int.ofNat a) ^ (n / 2) - Int.ofNat (half * half)) := by
          rw [int_ofNat_mul]
          exact int_congr_mul ih ih
        have hsq2 : Int.ofNat M ∣ ((Int.ofNat a) ^ (n / 2 + n / 2) - Int.ofNat ((half * half) % M)) := by
          rw [Int.pow_add]
          exact int_congr_trans hsq1 (int_ofNat_mod_congr (half * half) M)
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hn_eq : n / 2 + n / 2 = n := by omega
          rw [hn_eq] at hsq2
          exact hsq2
        · simp only [hev, ↓reduceIte]
          have hn_eq : (n / 2 + n / 2) + 1 = n := by omega
          have hmul1 : Int.ofNat M ∣ ((Int.ofNat a) ^ n - Int.ofNat (((half * half) % M) * a)) := by
            rw [← hn_eq, Int.pow_succ, int_ofNat_mul]
            exact int_congr_mul hsq2 (by rw [Int.sub_self]; exact Int.dvd_zero _)
          exact int_congr_trans hmul1 (int_ofNat_mod_congr (((half * half) % M) * a) M)

/-- Universal Soundness of Fast Binary `matPowModNatFuel`:
for ALL `m, M, fuel, n` with `n < 2^fuel`, `M_m^n == matPowModNatFuel (matMNat m M) M fuel n (mod M)`. -/
theorem matPowModNat_sound (m M : Nat) :
    ∀ fuel n : Nat, n < 2 ^ fuel →
      matCongr (Int.ofNat M) (matPow (matM (Int.ofNat m)) n)
        (mat2OfNat (matPowModNatFuel (matMNat m M) M fuel n))
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [matPowModNatFuel, matPow, matCongr, mat2OfNat, matINat, matI]
      exact ⟨int_ofNat_mod_congr 1 M, Int.dvd_zero _, Int.dvd_zero _, int_ofNat_mod_congr 1 M⟩
  | fuel + 1, n, hn => by
      simp only [matPowModNatFuel]
      by_cases h0 : n = 0
      · subst h0
        simp only [↓reduceIte, matPow, matCongr, mat2OfNat, matINat, matI]
        exact ⟨int_ofNat_mod_congr 1 M, Int.dvd_zero _, Int.dvd_zero _, int_ofNat_mod_congr 1 M⟩
      · simp only [h0, ↓reduceIte]
        have hhalf_lt : n / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
          omega
        have ih := matPowModNat_sound m M fuel (n / 2) hhalf_lt
        let half := matPowModNatFuel (matMNat m M) M fuel (n / 2)
        have hsq : matCongr (Int.ofNat M) (matPow (matM (Int.ofNat m)) (n / 2 + n / 2))
            (mat2OfNat (matMulModNat half half M)) := by
          rw [matPow_add]
          exact matCongr_trans (matCongr_mul ih ih) (matMulModNat_congr half half M)
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hn_eq : n / 2 + n / 2 = n := by omega
          rw [hn_eq] at hsq
          exact hsq
        · simp only [hev, ↓reduceIte]
          have hn_eq : (n / 2 + n / 2) + 1 = n := by omega
          have hM_congr : matCongr (Int.ofNat M) (matM (Int.ofNat m)) (mat2OfNat (matMNat m M)) := by
            simp only [matCongr, matM, mat2OfNat, matMNat]
            exact ⟨int_ofNat_mod_congr m M, int_ofNat_mod_congr 1 M, int_ofNat_mod_congr 1 M, Int.dvd_zero _⟩
          have hstep : matCongr (Int.ofNat M) (matPow (matM (Int.ofNat m)) n)
              (mat2OfNat (matMulModNat (matMulModNat half half M) (matMNat m M) M)) := by
            rw [← hn_eq, matPow]
            exact matCongr_trans (matCongr_mul hsq hM_congr) (matMulModNat_congr (matMulModNat half half M) (matMNat m M) M)
          exact hstep

/-- Universal Soundness of Fast Trace-Lucas `lucasLModNat`:
for ALL `m, M, n` with `n < 1024`, `M | (L_n(m) - lucasLModNat m M n)`. -/
theorem lucasLModNat_sound (m M n : Nat) (hn : n < 1024) :
    Int.ofNat M ∣ (lucasL (Int.ofNat m) n - Int.ofNat (lucasLModNat m M n)) := by
  have htr := matM_trace_eq_lucasL (Int.ofNat m) n
  have hmp := matPowModNat_sound m M 10 n (by exact hn)
  have hsum : Int.ofNat M ∣ (lucasL (Int.ofNat m) n - Int.ofNat ((matPowModNat m M n).a00 + (matPowModNat m M n).a11)) := by
    rw [← htr, int_ofNat_add]
    have heq : (matPow (matM (Int.ofNat m)) n).a00 + (matPow (matM (Int.ofNat m)) n).a11 -
        (Int.ofNat (matPowModNat m M n).a00 + Int.ofNat (matPowModNat m M n).a11) =
        ((matPow (matM (Int.ofNat m)) n).a00 - Int.ofNat (matPowModNat m M n).a00) +
        ((matPow (matM (Int.ofNat m)) n).a11 - Int.ofNat (matPowModNat m M n).a11) := by omega
    rw [heq]; exact Int.dvd_add hmp.1 hmp.2.2.2
  exact int_congr_trans hsum (int_ofNat_mod_congr _ M)

/-- Verified Pell (`m = 2`, `Delta = 8`) Wall-Sun-Sun Primes `p = 13` (inert `eps = -1`)
and `p = 31` (split `eps = +1`): BOTH satisfy `L_p(2) == 2 (mod p^2)` and
`M_2^{p - eps} == eps * I (mod p^2)` (collapsing Pisano period lift `pi_2(p^2) = pi_2(p)`),
with exact Witt-carry cancellation `delta_13(2) + S_1 = 6 + 7 = 13 == 0 (mod 13)` and
`delta_31(2) + S_1 = 12 + 19 = 31 == 0 (mod 31)`! -/
theorem pell_wall_sun_sun_13_inert_and_31_split_witness :
    -- p = 13 (inert: 8^6 == -1 mod 13, n = 14)
    powModNat 8 13 6 = 12 ∧
      lucasLModNat 2 169 13 = 2 ∧
      ((powModNat 2 169 13 - 2) / 13) % 13 = 6 ∧
      ((lucasLModNat 2 169 13 + 169 - powModNat 2 169 13) / 13) % 13 = 7 ∧
      matPowModNat 2 169 14 = ⟨168, 0, 0, 168⟩ ∧
      -- p = 31 (split: 8^15 == +1 mod 31, n = 30)
      powModNat 8 31 15 = 1 ∧
      lucasLModNat 2 961 31 = 2 ∧
      ((powModNat 2 961 31 - 2) / 31) % 31 = 12 ∧
      ((lucasLModNat 2 961 31 + 961 - powModNat 2 961 31) / 31) % 31 = 19 ∧
      matPowModNat 2 961 30 = ⟨1, 0, 0, 1⟩ := by
  decide

/-- Seven explicit generalized Wall-Sun-Sun witness pairs with m in {4,5,7,9,12}.
The (6,191) hit and census completeness are Python-only, not checked by this statement. -/
theorem generalized_wall_sun_sun_witnesses_m4_to_12 :
    -- (m=4, p=3, eps=-1), (m=5, p=3, eps=-1), (m=5, p=11, eps=-1), (m=7, p=5, eps=-1), (m=9, p=3, eps=+1), (m=12, p=7, eps=+1), (m=12, p=89, eps=-1)
    lucasLModNat 4 9 3 = 4 ∧ matPowModNat 4 9 4 = ⟨8, 0, 0, 8⟩ ∧
      lucasLModNat 5 9 3 = 5 ∧ matPowModNat 5 9 4 = ⟨8, 0, 0, 8⟩ ∧
      lucasLModNat 5 121 11 = 5 ∧ matPowModNat 5 121 12 = ⟨120, 0, 0, 120⟩ ∧
      lucasLModNat 7 25 5 = 7 ∧ matPowModNat 7 25 6 = ⟨24, 0, 0, 24⟩ ∧
      lucasLModNat 9 9 3 = 0 ∧ matPowModNat 9 9 2 = ⟨1, 0, 0, 1⟩ ∧
      lucasLModNat 12 49 7 = 12 ∧ matPowModNat 12 49 6 = ⟨1, 0, 0, 1⟩ ∧
      lucasLModNat 12 7921 89 = 12 ∧ matPowModNat 12 7921 90 = ⟨7920, 0, 0, 7920⟩ := by
  decide

/-- Certified Fermat-Shift Moduli Power-of-2 Root Witnesses (including `p = 241, a = 64 = 2^6`):
every witness divides `2^{2k} + 1` with `p % 4 = 1`, contrasting with Mersenne primes `3, 7, 31, 127` (`% 4 = 3`). -/
theorem fermat_shift_pow2_root_witnesses :
    (2 ^ (2 * 1) + 1) % 5 = 0 ∧
      (2 ^ (2 * 2) + 1) % 17 = 0 ∧
      (2 ^ (2 * 3) + 1) % 13 = 0 ∧
      (2 ^ (2 * 6) + 1) % 241 = 0 ∧
      (64 * 64 + 1) = 17 * 241 ∧
      (2 ^ (2 * 7) + 1) % 29 = 0 ∧
      (2 ^ (2 * 7) + 1) % 113 = 0 ∧
      (2 ^ (2 * 5) + 1) % 41 = 0 ∧
      (2 ^ 2 - 1) % 4 = 3 ∧ (2 ^ 3 - 1) % 4 = 3 ∧ (2 ^ 5 - 1) % 4 = 3 ∧ (2 ^ 7 - 1) % 4 = 3 := by
  decide

end MetallicWittWallSunSunCore
