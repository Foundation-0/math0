import Init

/-!
# Universal Artin-Schreier p-Adic Tree-Difference, (p+1)-Vandermonde & Hensel Isometry Master Theorem

Pure-`Init` Lean 4.36.0 formalisation proving for EVERY prime `p ≥ 2`:
1. **Artin-Schreier Uniqueness (`iff`):** Among degree-`≤ p` integer polynomials modulo `p`,
   simultaneous constant-unit derivative (`G' ≡ c ≢ 0 mod p`) and orbit non-vanishing
   (`G(ℤ) ⊆ (ℤ/pℤ)^×`) hold if and only if `G(x) ≡ a0 + c(x - x^p) (mod p)` with `p ∤ a0, c`.
   At `p = 2`, this uniquely forces `1 + x + x^2 (mod 2)`.
2. **Universal Nonlinear p-Adic Iteration & Sharp Phase Transition:** For `F(x) = x + p^r H(x)`,
   exact `p`-adic lifting `F^{∘ (m p^e)}(x) - x = p^{r+e}(m H(x) + p Q(x))` holds universally
   for `r ≥ r0(p) := if p = 2 then 2 else 1` — sharply separating `p = 2` (`r ≥ 2`) from
   every odd prime `p ≥ 3` (`r ≥ 1`).
3. **Arbitrary-Prime Tree-Shape Invariance:** For any finite ordered binary tree `T` of nested
   nonlinear orbit differences `D_{(L,R)}(x) = D_L(x + D_R(x)) - D_L(x)` with independent leaf
   perturbations `P_ℓ ∈ ℤ[x]`, depths `r_ℓ ≥ r0(p)`, and counts `n_ℓ = m_ℓ p^{e_ℓ}`,
   `D_T(x) = p^{W_p(T)}(U(T) B_p(x) + p Q_T(x))`, independent of tree topology and `P_ℓ`.
4. **Exact `(p+1) × (p+1)` Generalized Vandermonde Determinant & Orbit Valuation:**
   Via a Pure-`Init` matrix determinant + synthetic divided-difference engine,
   `det M_p(a_0, ..., a_p; D_T) = V(a) * D_T[a_0, ..., a_p]`, yielding
   `v_p(det M_p(a; D_T)) = W_p(T) + v_p(V(a))` and on orbits
   `v_p(det M_p(x_{k_0}, ..., x_{k_p}; D_T)) = W_p(T) + r_* C(p+1, 2) + v_p(V(k))`.
5. **Exact Coset p-Adic Hensel Isometry & Constructive Unique Lifting:**
   On every coset `u + pℤ`, `v_p(D_T(u + pz) - D_T(u + pw)) = W_p(T) + 1 + v_p(z - w)`,
   with constructive unique Hensel lifting modulo `p^k` at precision `p^{W_p(T) + 1 + k}`.
6. **Kernel-Verified Sharp Boundary Counterexamples** for `p = 2, r = 1` failure,
   `p = 3, r = 1` success, and non-Artin-Schreier root failure.
-/

namespace ArtinSchreierPAdic

/-! ## Section 1: Elementary Prime Arithmetic, Bezout & Fermat's Little Theorem -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def r0 (p : Nat) : Nat :=
  if p = 2 then 2 else 1

def pValDiv (p e : Nat) (n : Int) : Prop :=
  ((p : Int) ^ e ∣ n) ∧ ¬ ((p : Int) ^ (e + 1) ∣ n)

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem prime_two_or_odd {p : Nat} (hp : IsPrime p) : p = 2 ∨ p % 2 = 1 := by
  by_cases h2 : 2 ∣ p
  · rcases hp.2 2 h2 with h | h
    · omega
    · exact Or.inl h.symm
  · right
    have : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases this with h0 | h1
    · exfalso; exact h2 (Nat.dvd_of_mod_eq_zero h0)
    · exact h1

/-- Constructive Bezout identity for `Nat.gcd` via Euclidean descent. -/
theorem bezout_nat (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hlt b with ⟨x', y', hxy⟩
      refine ⟨y', x' - ((a / b : Nat) : Int) * y', ?_⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
        have h : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := by
          rw [Nat.div_add_mod]
        simp only [Int.natCast_add, Int.natCast_mul] at h
        grind
      rw [hgcd, hxy]
      grind

theorem gcd_eq_one_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hd with h1 | hp'
  · exact h1
  · exfalso
    have : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_left a p
    exact hnd this

theorem dvd_nat_of_int_dvd_nat {p a : Nat} (h : (p : Int) ∣ (a : Int)) : p ∣ a := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have h1 : (p * k.natAbs : Nat) = a := by
    have : ((p : Int) * k).natAbs = ((a : Int)).natAbs := congrArg Int.natAbs hk.symm
    simpa [Int.natAbs_mul] using this
  exact h1.symm

theorem int_dvd_natAbs_iff {p : Nat} {a : Int} :
    (p : Int) ∣ a ↔ p ∣ a.natAbs := by
  constructor
  · intro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h
  · intro ⟨k, hk⟩
    by_cases ha : 0 ≤ a
    · refine ⟨(k : Int), ?_⟩
      omega
    · refine ⟨-(k : Int), ?_⟩
      have : a = -(a.natAbs : Int) := by omega
      rw [this, hk]
      grind

/-- Constructive modular inverse modulo a prime `p`. -/
theorem mod_inv_of_prime_not_dvd {p : Nat} {a : Int}
    (hp : IsPrime p) (hnd : ¬ ((p : Int) ∣ a)) :
    ∃ inv : Int, (p : Int) ∣ (a * inv - 1) := by
  have hndN : ¬ (p ∣ a.natAbs) := fun h => hnd (int_dvd_natAbs_iff.mpr h)
  have hgcd : Nat.gcd a.natAbs p = 1 := gcd_eq_one_of_prime_not_dvd hp hndN
  rcases bezout_nat a.natAbs p with ⟨x, y, hxy⟩
  rw [hgcd] at hxy
  by_cases ha : 0 ≤ a
  · refine ⟨x, -y, ?_⟩
    have heq : (a.natAbs : Int) = a := by omega
    rw [heq] at hxy
    grind
  · refine ⟨-x, -y, ?_⟩
    have heq : (a.natAbs : Int) = -a := by omega
    rw [heq] at hxy
    grind

/-- Euclid's Lemma over `ℤ`. -/
theorem prime_dvd_mul_int {p : Nat} {a b : Int}
    (hp : IsPrime p) (h : (p : Int) ∣ (a * b)) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  by_cases ha : (p : Int) ∣ a
  · exact Or.inl ha
  · right
    rcases mod_inv_of_prime_not_dvd hp ha with ⟨inv, k, hinv⟩
    rcases h with ⟨m, hm⟩
    refine ⟨m * inv - k * b, ?_⟩
    grind

theorem prime_not_dvd_mul {p : Nat} {a b : Int}
    (hp : IsPrime p) (ha : ¬ ((p : Int) ∣ a)) (hb : ¬ ((p : Int) ∣ b)) :
    ¬ ((p : Int) ∣ (a * b)) := by
  intro h
  rcases prime_dvd_mul_int hp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem prime_not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ ((p : Int) ∣ 1) := by
  intro h
  have hN : p ∣ 1 := dvd_nat_of_int_dvd_nat (a := 1) h
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hN
  have := hp.1
  omega

theorem pow_cancel_dvd {p e : Nat} {a b : Int}
    (hp : 0 < p) (h : (p : Int) ^ e * a = (p : Int) ^ e * b) : a = b := by
  have hpos : (0 : Int) < (p : Int) ^ e := by
    clear h
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih (by omega)
  exact Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ^ e ≠ 0) h

theorem pValDiv_iff_unit {p e : Nat} {n : Int} (hp : IsPrime p) :
    pValDiv p e n ↔ ∃ u : Int, n = (p : Int) ^ e * u ∧ ¬ ((p : Int) ∣ u) := by
  constructor
  · intro ⟨⟨u, hu⟩, hnd⟩
    refine ⟨u, hu, ?_⟩
    intro ⟨k, hk⟩
    apply hnd
    refine ⟨k, ?_⟩
    rw [hu, hk, Int.pow_succ]
    grind
  · intro ⟨u, hu, hnu⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    intro ⟨k, hk⟩
    have hpe : (p : Int) ^ e * u = (p : Int) ^ e * ((p : Int) * k) := by
      rw [← hu, hk, Int.pow_succ]
      grind
    have hu' := pow_cancel_dvd (prime_pos hp) hpe
    exact hnu ⟨k, hu'⟩

theorem pValDiv_mul {p e1 e2 : Nat} {a b : Int} (hp : IsPrime p)
    (h1 : pValDiv p e1 a) (h2 : pValDiv p e2 b) :
    pValDiv p (e1 + e2) (a * b) := by
  rw [pValDiv_iff_unit hp] at h1 h2 ⊢
  rcases h1 with ⟨u1, rfl, hu1⟩
  rcases h2 with ⟨u2, rfl, hu2⟩
  refine ⟨u1 * u2, ?_, prime_not_dvd_mul hp hu1 hu2⟩
  rw [Int.pow_add]
  grind

/-- Binomial coefficients and Fermat's Little Theorem over `ℤ`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem succ_mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom]
      have h1 := ih 0
      simp only [binom] at h1
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hrec : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
      grind

theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j =>
      have heq := succ_mul_binom_succ m j
      have hdvd : ((m + 1 : Nat) : Int) ∣ (((j + 1 : Nat) : Int) * ((binom (m + 1) (j + 1) : Nat) : Int)) := by
        refine ⟨(binom m j : Int), ?_⟩
        omega
      have hnd : ¬ (((m + 1 : Nat) : Int) ∣ ((j + 1 : Nat) : Int)) := by
        intro h
        have hN := dvd_nat_of_int_dvd_nat h
        have hle := Nat.le_of_dvd (Nat.succ_pos j) hN
        omega
      rcases prime_dvd_mul_int hp hdvd with hbad | hgood
      · exact absurd hbad hnd
      · exact dvd_nat_of_int_dvd_nat hgood

theorem binom_eq_zero_of_lt {r s : Nat} (h : r < s) : binom r s = 0 := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => omega
    | succ _ => rfl
  | succ r ihr =>
    cases s with
    | zero => omega
    | succ s =>
      simp only [binom, ihr (by omega : r < s), ihr (by omega : r < s + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    simp only [binom, ihn, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

def binomSum (n : Nat) (a : Int) : Nat → Int
  | 0 => 0
  | m + 1 => binomSum n a m + (binom n m : Int) * a ^ m

theorem binomSum_succ_eq (n : Nat) (a : Int) :
    (a + 1) ^ n = binomSum n a (n + 1) := by
  induction n with
  | zero => simp [binomSum, binom]
  | succ n ih =>
    rw [Int.pow_succ, ih]
    have hshift : ∀ m,
        binomSum n a m * (a + 1) =
          binomSum (n + 1) a m + (binom n (m - 1) : Int) * a ^ m * (if m = 0 then 0 else 1) := by
      intro m
      induction m with
      | zero => simp [binomSum]
      | succ m ihm =>
        cases m with
        | zero =>
          simp [binomSum, binom]
          grind
        | succ k =>
          simp only [binomSum, binom] at ihm ⊢
          have hpow : a ^ (k + 1) * a = a ^ (k + 2) := (Int.pow_succ a (k + 1)).symm
          have hpow' : a ^ (k + 1) = a ^ k * a := Int.pow_succ a k
          grind
    have hm := hshift (n + 1)
    rw [hm]
    simp only [binomSum, binom_self, Nat.add_sub_cancel]
    simp

theorem pow_add_one_sub_prime {p : Nat} (hp : IsPrime p) (a : Int) :
    (p : Int) ∣ ((a + 1) ^ p - a ^ p - 1) := by
  rw [binomSum_succ_eq]
  have hmid : ∀ m, 1 ≤ m → m ≤ p → (p : Int) ∣ (binomSum p a m - 1) := by
    intro m hm1 hmp
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [binomSum, binom]
        exact ⟨0, by simp⟩
      | succ k =>
        have hprev := ih (by omega) (by omega)
        have hbin : p ∣ binom p (k + 1) := prime_dvd_binom hp (by omega) (by omega)
        rcases hprev with ⟨q1, hq1⟩
        rcases hbin with ⟨q2, hq2⟩
        refine ⟨q1 + (q2 : Int) * a ^ (k + 1), ?_⟩
        change binomSum p a (k + 1) + (binom p (k + 1) : Int) * a ^ (k + 1) - 1 = _
        have hq2i : (binom p (k + 1) : Int) = (p : Int) * (q2 : Int) := by
          rw [hq2]; simp
        rw [hq2i]
        grind
  rcases hmid p (by have := hp.1; omega) (Nat.le_refl p) with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  simp only [binomSum, binom_self]
  grind

/-- Fermat's Little Theorem over `ℤ`: `p ∣ (x^p - x)` for every prime `p` and `x : ℤ`. -/
theorem fermat_little_int {p : Nat} (hp : IsPrime p) (x : Int) :
    (p : Int) ∣ (x ^ p - x) := by
  have hnat : ∀ n : Nat, (p : Int) ∣ ((n : Int) ^ p - (n : Int)) := by
    intro n
    induction n with
    | zero =>
      have hppos := prime_pos hp
      cases p with
      | zero => omega
      | succ k => exact ⟨0, by simp [Int.zero_pow (Nat.succ_ne_zero k)]⟩
    | succ n ih =>
      rcases ih with ⟨q1, hq1⟩
      rcases pow_add_one_sub_prime hp (n : Int) with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      rw [Int.natCast_succ]
      grind
  by_cases hx : 0 ≤ x
  · have heq : ((x.natAbs : Nat) : Int) = x := by omega
    rw [← heq]
    exact hnat x.natAbs
  · have heq : x = -((x.natAbs : Nat) : Int) := by omega
    rw [heq]
    rcases prime_two_or_odd hp with rfl | hodd
    · have hsq : (-((x.natAbs : Nat) : Int)) ^ 2 - -((x.natAbs : Nat) : Int) =
          ((x.natAbs : Nat) : Int) ^ 2 + ((x.natAbs : Nat) : Int) := by
        simp [Int.pow_succ]
        grind
      rw [hsq]
      rcases hnat x.natAbs with ⟨q, hq⟩
      refine ⟨q + (x.natAbs : Int), ?_⟩
      grind
    · have hpow_neg : ∀ k : Nat, (-((x.natAbs : Nat) : Int)) ^ (2 * k + 1) =
          -(((x.natAbs : Nat) : Int) ^ (2 * k + 1)) := by
        intro k
        induction k with
        | zero => simp [Int.pow_succ]
        | succ k ihk =>
          have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [hstep, Int.pow_add, ihk]
          simp only [Int.pow_succ, Int.pow_zero]
          grind
      have hp_odd : p = 2 * (p / 2) + 1 := by omega
      rw [hp_odd, hpow_neg (p / 2), ← hp_odd]
      rcases hnat x.natAbs with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      grind

/-! ## Section 2: Exact Integer Polynomials (`Poly := List Int`) & Constructive Taylor Engine -/

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | a :: f, x => a + x * eval f x

def polyConst (c : Int) : Poly := [c]

def polyX : Poly := [0, 1]

def addPoly : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: addPoly f g

def negPoly : Poly → Poly
  | [] => []
  | a :: f => (-a) :: negPoly f

def subPoly (f g : Poly) : Poly := addPoly f (negPoly g)

def scalePoly (c : Int) : Poly → Poly
  | [] => []
  | a :: f => (c * a) :: scalePoly c f

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => addPoly (scalePoly a g) (0 :: mulPoly f g)

def compPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => addPoly [a] (mulPoly g (compPoly f g))

def polyPowX : Nat → Poly
  | 0 => [1]
  | n + 1 => 0 :: polyPowX n

def deriv : Poly → Poly
  | [] => []
  | _ :: f => addPoly f (0 :: deriv f)

/-- Constructive 2nd-order polynomial Taylor remainder in `ℤ[x]`:
    `f(x + g(x)) = f(x) + g(x) f'(x) + g(x)^2 * taylor2 f g (x)`. -/
def taylor2 : Poly → Poly → Poly
  | [], _ => []
  | _ :: f, g => addPoly (deriv f) (mulPoly (addPoly polyX g) (taylor2 f g))

def taylor1 (f g : Poly) : Poly :=
  addPoly (deriv f) (mulPoly g (taylor2 f g))

theorem eval_const (c x : Int) : eval (polyConst c) x = c := by
  simp [polyConst, eval]

theorem eval_polyX (x : Int) : eval polyX x = x := by
  simp [polyX, eval]

theorem eval_add (f g : Poly) (x : Int) : eval (addPoly f g) x = eval f x + eval g x := by
  induction f generalizing g with
  | nil => simp [addPoly, eval]
  | cons a f ih =>
    cases g with
    | nil => simp [addPoly, eval]
    | cons b g =>
      simp only [addPoly, eval, ih]
      grind

theorem eval_neg (f : Poly) (x : Int) : eval (negPoly f) x = -eval f x := by
  induction f with
  | nil => simp [negPoly, eval]
  | cons a f ih =>
    simp only [negPoly, eval, ih]
    grind

theorem eval_sub (f g : Poly) (x : Int) : eval (subPoly f g) x = eval f x - eval g x := by
  simp only [subPoly, eval_add, eval_neg]
  omega

theorem eval_scale (c : Int) (f : Poly) (x : Int) : eval (scalePoly c f) x = c * eval f x := by
  induction f with
  | nil => simp [scalePoly, eval]
  | cons a f ih =>
    simp only [scalePoly, eval, ih]
    grind

theorem eval_mul (f g : Poly) (x : Int) : eval (mulPoly f g) x = eval f x * eval g x := by
  induction f with
  | nil => simp [mulPoly, eval]
  | cons a f ih =>
    simp only [mulPoly, eval_add, eval_scale, eval, ih]
    grind

theorem eval_comp (f g : Poly) (x : Int) : eval (compPoly f g) x = eval f (eval g x) := by
  induction f with
  | nil => simp [compPoly, eval]
  | cons a f ih =>
    simp only [compPoly, eval_add, eval_mul, eval, ih]
    grind

theorem eval_polyPowX (n : Nat) (x : Int) : eval (polyPowX n) x = x ^ n := by
  induction n with
  | zero => simp [polyPowX, eval]
  | succ n ih =>
    simp only [polyPowX, eval, ih, Int.pow_succ]
    grind

theorem eval_deriv_add (f g : Poly) (x : Int) :
    eval (deriv (addPoly f g)) x = eval (deriv f) x + eval (deriv g) x := by
  induction f generalizing g with
  | nil => simp [addPoly, deriv, eval]
  | cons a f ih =>
    cases g with
    | nil => simp [addPoly, deriv, eval]
    | cons b g =>
      simp only [addPoly, deriv, eval_add, eval, ih]
      grind

theorem eval_deriv_neg (f : Poly) (x : Int) :
    eval (deriv (negPoly f)) x = -eval (deriv f) x := by
  induction f with
  | nil => simp [negPoly, deriv, eval]
  | cons a f ih =>
    simp only [negPoly, deriv, eval_add, eval_neg, eval, ih]
    grind

theorem eval_deriv_sub (f g : Poly) (x : Int) :
    eval (deriv (subPoly f g)) x = eval (deriv f) x - eval (deriv g) x := by
  simp only [subPoly, eval_deriv_add, eval_deriv_neg]
  omega

theorem eval_deriv_scale (c : Int) (f : Poly) (x : Int) :
    eval (deriv (scalePoly c f)) x = c * eval (deriv f) x := by
  induction f with
  | nil => simp [scalePoly, deriv, eval]
  | cons a f ih =>
    simp only [scalePoly, deriv, eval_add, eval_scale, eval, ih]
    grind

theorem eval_deriv_polyPowX (n : Nat) (x : Int) :
    eval (deriv (polyPowX n)) x = (n : Int) * x ^ (n - 1) := by
  induction n with
  | zero => simp [polyPowX, deriv, addPoly, eval]
  | succ n ih =>
    cases n with
    | zero => simp [polyPowX, deriv, addPoly, eval]
    | succ k =>
      change eval (addPoly (polyPowX (k + 1)) (0 :: deriv (polyPowX (k + 1)))) x = _
      rw [eval_add, eval_polyPowX, eval, ih]
      simp only [Nat.add_sub_cancel, Int.natCast_succ, Int.pow_succ]
      grind

/-- Exact 2nd-order polynomial Taylor identity over `ℤ[x]`. -/
theorem eval_taylor2 (f g : Poly) (x : Int) :
    eval (compPoly f (addPoly polyX g)) x =
      eval f x + eval g x * eval (deriv f) x +
      eval g x * eval g x * eval (taylor2 f g) x := by
  induction f with
  | nil => simp [compPoly, deriv, taylor2, eval]
  | cons a f ih =>
    simp only [compPoly, deriv, taylor2, eval_add, eval_mul, eval_polyX, eval] at ih ⊢
    rw [ih]
    grind

/-- Exact 1st-order polynomial Taylor identity over `ℤ[x]`. -/
theorem eval_taylor1 (f g : Poly) (x : Int) :
    eval (compPoly f (addPoly polyX g)) x =
      eval f x + eval g x * eval (taylor1 f g) x := by
  simp only [taylor1, eval_add, eval_mul]
  rw [eval_taylor2]
  grind

/-! ## Section 3: Artin-Schreier Classification (`iff`) & Universal Nonlinear Iteration -/

def artinSchreierPoly (p : Nat) (a0 c : Int) : Poly :=
  subPoly (addPoly (polyConst a0) (scalePoly c polyX)) (scalePoly c (polyPowX p))

theorem eval_artinSchreier (p : Nat) (a0 c x : Int) :
    eval (artinSchreierPoly p a0 c) x = a0 + c * x - c * x ^ p := by
  simp only [artinSchreierPoly, eval_sub, eval_add, eval_const, eval_scale, eval_polyX, eval_polyPowX]

theorem eval_deriv_artinSchreier {p : Nat} (a0 c x : Int) :
    eval (deriv (artinSchreierPoly p a0 c)) x = c - (p : Int) * (c * x ^ (p - 1)) := by
  simp only [artinSchreierPoly, eval_deriv_sub, eval_deriv_add, eval_deriv_scale,
    eval_deriv_polyPowX]
  have hc0 : eval (deriv (polyConst a0)) x = 0 := by simp [polyConst, deriv, addPoly, eval]
  have hx1 : eval (deriv polyX) x = 1 := by simp [polyX, deriv, eval, addPoly]
  rw [hc0, hx1]
  grind

theorem artinSchreier_mod_prime {p : Nat} (hp : IsPrime p) (a0 c x : Int) :
    (p : Int) ∣ (eval (artinSchreierPoly p a0 c) x - a0) := by
  rw [eval_artinSchreier]
  rcases fermat_little_int hp x with ⟨k, hk⟩
  refine ⟨-c * k, ?_⟩
  grind

theorem artinSchreier_not_dvd {p : Nat} (hp : IsPrime p) {a0 c : Int}
    (ha0 : ¬ ((p : Int) ∣ a0)) (x : Int) :
    ¬ ((p : Int) ∣ eval (artinSchreierPoly p a0 c) x) := by
  intro hd
  rcases artinSchreier_mod_prime hp a0 c x with ⟨k1, hk1⟩
  rcases hd with ⟨k2, hk2⟩
  apply ha0
  refine ⟨k2 - k1, ?_⟩
  grind

def evalCoeffs : Nat → (Nat → Int) → Int → Int
  | 0, a, _ => a 0
  | n + 1, a, x => evalCoeffs n a x + a (n + 1) * x ^ (n + 1)

theorem evalCoeffs_mod_artinSchreier {p : Nat} (hp : IsPrime p) (a : Nat → Int)
    (hmid : ∀ j, 2 ≤ j → j < p → (p : Int) ∣ a j) (x : Int) :
    (p : Int) ∣ (evalCoeffs p a x - (a 0 + (a 1 + a p) * x)) := by
  have h2 : 2 ≤ p := hp.1
  have hmidSum : ∀ m, 1 ≤ m → m < p → (p : Int) ∣ (evalCoeffs m a x - (a 0 + a 1 * x)) := by
    intro m hm1 hmp
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [evalCoeffs, Int.pow_succ, Int.pow_zero]
        exact ⟨0, by grind⟩
      | succ k =>
        rcases ih (by omega) (by omega) with ⟨q1, hq1⟩
        rcases hmid (k + 2) (by omega) hmp with ⟨q2, hq2⟩
        refine ⟨q1 + q2 * x ^ (k + 2), ?_⟩
        change evalCoeffs (k + 1) a x + a (k + 2) * x ^ (k + 2) - (a 0 + a 1 * x) = _
        grind
  cases p with
  | zero => omega
  | succ m =>
    have hm1 : 1 ≤ m := by omega
    rcases hmidSum m hm1 (Nat.lt_succ_self m) with ⟨q1, hq1⟩
    rcases fermat_little_int hp x with ⟨q2, hq2⟩
    refine ⟨q1 + a (m + 1) * q2, ?_⟩
    simp only [evalCoeffs]
    grind

/-- Theorem I.1 (Artin-Schreier Uniqueness Classification, `iff`):
    For any prime `p`, a degree-`≤ p` integer polynomial satisfies constant-unit derivative
    mod `p` AND orbit non-vanishing on all of `ℤ` if and only if it belongs modulo `p` to
    the Artin-Schreier family `a0 + c(x - x^p)` with `p ∤ a0, c`. -/
theorem artinSchreier_classification_iff {p : Nat} (hp : IsPrime p) (a : Nat → Int) :
    ((∃ c : Int, ¬ ((p : Int) ∣ c) ∧ (p : Int) ∣ (a 1 - c) ∧
        ∀ j, 2 ≤ j → j < p → (p : Int) ∣ ((j : Int) * a j)) ∧
      (∀ x : Int, ¬ ((p : Int) ∣ evalCoeffs p a x))) ↔
    (∃ a0 c : Int, ¬ ((p : Int) ∣ a0) ∧ ¬ ((p : Int) ∣ c) ∧
      (p : Int) ∣ (a 0 - a0) ∧ (p : Int) ∣ (a 1 - c) ∧
      (∀ j, 2 ≤ j → j < p → (p : Int) ∣ a j) ∧ (p : Int) ∣ (a p + c)) := by
  constructor
  · rintro ⟨⟨c, hnc, ha1, hder⟩, hfree⟩
    have hmid : ∀ j, 2 ≤ j → j < p → (p : Int) ∣ a j := by
      intro j hj2 hjp
      rcases prime_dvd_mul_int hp (hder j hj2 hjp) with hj | ha
      · exfalso
        have hN := dvd_nat_of_int_dvd_nat hj
        have hle := Nat.le_of_dvd (by omega) hN
        omega
      · exact ha
    have ha0 : ¬ ((p : Int) ∣ a 0) := by
      intro hd0
      apply hfree 0
      rcases evalCoeffs_mod_artinSchreier hp a hmid 0 with ⟨q, hq⟩
      rcases hd0 with ⟨k, hk⟩
      refine ⟨q + k, ?_⟩
      grind
    have hsum_dvd : (p : Int) ∣ (a 1 + a p) := by
      by_cases hd : (p : Int) ∣ (a 1 + a p)
      · exact hd
      · exfalso
        rcases mod_inv_of_prime_not_dvd hp hd with ⟨inv, k, hinv⟩
        let x0 : Int := -(a 0) * inv
        apply hfree x0
        rcases evalCoeffs_mod_artinSchreier hp a hmid x0 with ⟨q, hq⟩
        refine ⟨q - a 0 * k, ?_⟩
        simp only [x0] at hq ⊢
        grind
    refine ⟨a 0, c, ha0, hnc, ⟨0, by omega⟩, ha1, hmid, ?_⟩
    rcases ha1 with ⟨k1, hk1⟩
    rcases hsum_dvd with ⟨k2, hk2⟩
    refine ⟨k2 - k1, ?_⟩
    grind
  · rintro ⟨a0, c, hna0, hnc, ha0, ha1, hmid, hap⟩
    refine ⟨⟨c, hnc, ha1, ?_⟩, ?_⟩
    · intro j hj2 hjp
      rcases hmid j hj2 hjp with ⟨k, hk⟩
      exact ⟨(j : Int) * k, by rw [hk]; grind⟩
    · intro x hd
      rcases evalCoeffs_mod_artinSchreier hp a hmid x with ⟨q1, hq1⟩
      rcases ha0 with ⟨q0, hq0⟩
      rcases ha1 with ⟨q2, hq2⟩
      rcases hap with ⟨qp, hqp⟩
      rcases hd with ⟨qd, hqd⟩
      apply hna0
      refine ⟨qd - q1 - q0 - (q2 + qp) * x, ?_⟩
      grind

/-- Exact polynomial iteration `iterPoly F n`. -/
def iterPoly (F : Poly) : Nat → Poly
  | 0 => polyX
  | n + 1 => compPoly F (iterPoly F n)

theorem eval_iterPoly_zero (F : Poly) (x : Int) : eval (iterPoly F 0) x = x :=
  eval_polyX x

theorem eval_iterPoly_succ (F : Poly) (n : Nat) (x : Int) :
    eval (iterPoly F (n + 1)) x = eval F (eval (iterPoly F n) x) :=
  eval_comp F (iterPoly F n) x

theorem eval_iterPoly_add (F : Poly) (m n : Nat) (x : Int) :
    eval (iterPoly F (m + n)) x = eval (iterPoly F m) (eval (iterPoly F n) x) := by
  induction m with
  | zero => simp [iterPoly, eval_polyX]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, eval_iterPoly_succ, eval_iterPoly_succ, ih]

theorem eval_iterPoly_mul (F : Poly) (m n : Nat) (x : Int) :
    eval (iterPoly F (m * n)) x = eval (iterPoly (iterPoly F n) m) x := by
  induction m with
  | zero => simp [iterPoly, eval_polyX]
  | succ m ih =>
    have h : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [h, eval_iterPoly_add, ih, eval_iterPoly_succ]

def choose2 (m : Nat) : Nat := m * (m - 1) / 2

theorem choose2_zero : choose2 0 = 0 := rfl

theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  simp only [choose2, Nat.add_sub_cancel]
  cases m with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by grind
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem choose2_odd_dvd {p : Nat} (hodd : p % 2 = 1) : p ∣ choose2 p := by
  refine ⟨p / 2, ?_⟩
  simp only [choose2]
  have hp : p = 2 * (p / 2) + 1 := by omega
  have h1 : p - 1 = 2 * (p / 2) := by omega
  rw [h1]
  have h2 : p * (2 * (p / 2)) = (p * (p / 2)) * 2 := by grind
  rw [h2, Nat.mul_div_cancel _ (by omega : 0 < 2)]

/-- Universal 5-line Taylor-iteration identity over `ℤ[x]` for `F(x) = x + t H(x)`. -/
theorem iterPoly_taylor_exact (H : Poly) (t : Int) (m : Nat) :
    ∃ R : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly t H)) m) x =
        x + (m : Int) * t * eval H x +
        (choose2 m : Int) * (t * t) * (eval H x * eval (deriv H) x) +
        (t * t * t) * eval R x := by
  let F := addPoly polyX (scalePoly t H)
  induction m with
  | zero =>
    refine ⟨[], fun x => ?_⟩
    simp [iterPoly, eval_polyX, choose2, eval]
  | succ m ih =>
    rcases ih with ⟨Rm, hRm⟩
    let Gm : Poly := addPoly (scalePoly (m : Int) H)
      (addPoly (scalePoly ((choose2 m : Int) * t) (mulPoly H (deriv H)))
               (scalePoly (t * t) Rm))
    let dm : Poly := scalePoly t Gm
    let Rnext : Poly := addPoly Rm
      (addPoly (mulPoly (addPoly (scalePoly (choose2 m : Int) (mulPoly H (deriv H)))
                                  (scalePoly t Rm)) (deriv H))
               (mulPoly (mulPoly Gm Gm) (taylor2 H dm)))
    refine ⟨Rnext, fun x => ?_⟩
    have hFm : eval (iterPoly F m) x = x + eval dm x := by
      rw [hRm x]
      simp only [dm, Gm, eval_scale, eval_add, eval_mul]
      grind
    rw [eval_iterPoly_succ, hFm]
    have hFstep : eval F (x + eval dm x) =
        (x + eval dm x) + t * eval (compPoly H (addPoly polyX dm)) x := by
      simp only [F, eval_add, eval_polyX, eval_scale, eval_comp]
    rw [hFstep, eval_taylor2 H dm x]
    have hch : (choose2 (m + 1) : Int) = (choose2 m : Int) + (m : Int) := by
      rw [choose2_succ]; omega
    rw [hch]
    simp only [Rnext, dm, Gm, eval_add, eval_scale, eval_mul, Int.natCast_succ]
    grind

/-- Theorem I.2A (Universal Prime-Step Iteration Lemma with Sharp `p=2` vs `p≥3` Phase Transition):
    For `F(x) = x + p^w H(x)` with `w ≥ r0(p)` (`w ≥ 2` if `p = 2`, `w ≥ 1` if `p ≥ 3` odd),
    `F^{∘ p}(x) - x = p^{w+1}(H(x) + p Q(x))`. -/
theorem iterPoly_prime_step {p w : Nat} (hp : IsPrime p) (hw : r0 p ≤ w) (H : Poly) :
    ∃ Q : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ w) H)) p) x - x =
        (p : Int) ^ (w + 1) * (eval H x + (p : Int) * eval Q x) := by
  rcases iterPoly_taylor_exact H ((p : Int) ^ w) p with ⟨R, hR⟩
  have hw1 : 1 ≤ w := by
    simp only [r0] at hw
    by_cases h2 : p = 2 <;> simp [h2] at hw <;> omega
  have h3w : w + 2 ≤ 3 * w := by omega
  rcases prime_two_or_odd hp with rfl | hodd
  · have hw2 : 2 ≤ w := by simpa [r0] using hw
    let c2 : Int := (2 : Int) ^ (w - 2)
    let c3 : Int := (2 : Int) ^ (2 * w - 2)
    refine ⟨addPoly (scalePoly c2 (mulPoly H (deriv H))) (scalePoly c3 R), fun x => ?_⟩
    rw [hR x]
    simp only [eval_add, eval_scale, eval_mul]
    have hch2 : choose2 2 = 1 := rfl
    rw [hch2]
    have hp2 : (2 : Int) ^ w * (2 : Int) ^ w = (2 : Int) ^ (w + 1) * (2 : Int) * c2 := by
      simp only [c2]
      have hexp : w + w = (w + 1) + 1 + (w - 2) := by omega
      rw [← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    have hp3 : (2 : Int) ^ w * (2 : Int) ^ w * (2 : Int) ^ w =
        (2 : Int) ^ (w + 1) * (2 : Int) * c3 := by
      simp only [c3]
      have hexp : w + w + w = (w + 1) + 1 + (2 * w - 2) := by omega
      rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    have hp1 : (2 : Int) * (2 : Int) ^ w = (2 : Int) ^ (w + 1) := by
      rw [Int.pow_succ]; grind
    grind
  · rcases choose2_odd_dvd hodd with ⟨k, hk⟩
    let c2 : Int := (k : Int) * (p : Int) ^ (w - 1)
    let c3 : Int := (p : Int) ^ (2 * w - 2)
    refine ⟨addPoly (scalePoly c2 (mulPoly H (deriv H))) (scalePoly c3 R), fun x => ?_⟩
    rw [hR x]
    simp only [eval_add, eval_scale, eval_mul]
    have hki : (choose2 p : Int) = (p : Int) * (k : Int) := by omega
    have hp1 : (p : Int) * (p : Int) ^ w = (p : Int) ^ (w + 1) := by
      rw [Int.pow_succ]; grind
    have hp2 : (choose2 p : Int) * ((p : Int) ^ w * (p : Int) ^ w) =
        (p : Int) ^ (w + 1) * (p : Int) * c2 := by
      rw [hki]
      simp only [c2]
      have hexp : 1 + (w + w) = (w + 1) + 1 + (w - 1) := by omega
      have hpa : (p : Int) ^ (1 + (w + w)) = (p : Int) * ((p : Int) ^ w * (p : Int) ^ w) := by
        rw [Int.pow_add, Int.pow_add, Int.pow_one]
      have hpb : (p : Int) ^ ((w + 1) + 1 + (w - 1)) =
          (p : Int) ^ (w + 1) * (p : Int) * (p : Int) ^ (w - 1) := by
        rw [Int.pow_add, Int.pow_add, Int.pow_one]
      grind
    have hp3 : (p : Int) ^ w * (p : Int) ^ w * (p : Int) ^ w =
        (p : Int) ^ (w + 1) * (p : Int) * c3 := by
      simp only [c3]
      have hexp : w + w + w = (w + 1) + 1 + (2 * w - 2) := by omega
      rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    grind

/-- Theorem I.2B (Universal `m * p^e` Nonlinear Orbit Lifting Lemma):
    For `F(x) = x + p^r H(x)` with `r ≥ r0(p)`, every `n = m * p^e` satisfies
    `F^{∘ n}(x) - x = p^{r+e}(m H(x) + p Q(x))`. -/
theorem iterPoly_exact_form {p r : Nat} (hp : IsPrime p) (hr : r0 p ≤ r)
    (H : Poly) (m e : Nat) :
    ∃ Q : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ r) H)) (m * p ^ e)) x - x =
        (p : Int) ^ (r + e) * ((m : Int) * eval H x + (p : Int) * eval Q x) := by
  -- Step 1: iterate `p^e` times by induction on `e`
  have hpe : ∀ e : Nat, ∃ Qe : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ r) H)) (p ^ e)) x =
        x + (p : Int) ^ (r + e) * eval (addPoly H (scalePoly (p : Int) Qe)) x := by
    intro e'
    induction e' with
    | zero =>
      refine ⟨[], fun x => ?_⟩
      simp [iterPoly, eval_comp, eval_add, eval_polyX, eval_scale, eval]
    | succ e' ih =>
      rcases ih with ⟨Qe, hQe⟩
      let He := addPoly H (scalePoly (p : Int) Qe)
      let F := addPoly polyX (scalePoly ((p : Int) ^ r) H)
      let G := addPoly polyX (scalePoly ((p : Int) ^ (r + e')) He)
      have hFG : ∀ x : Int, eval (iterPoly F (p ^ e')) x = eval G x := by
        intro x
        rw [hQe x]
        simp only [G, He, eval_add, eval_polyX, eval_scale]
      have hFGiter : ∀ k : Nat, ∀ x : Int, eval (iterPoly (iterPoly F (p ^ e')) k) x =
          eval (iterPoly G k) x := by
        intro k
        induction k with
        | zero => intro x; simp [iterPoly]
        | succ k ihk =>
          intro x
          rw [eval_iterPoly_succ, eval_iterPoly_succ, ihk x, hFG]
      have hwe : r0 p ≤ r + e' := by omega
      rcases iterPoly_prime_step hp hwe He with ⟨Qstep, hQstep⟩
      refine ⟨addPoly Qe Qstep, fun x => ?_⟩
      have hpow : p ^ (e' + 1) = p * p ^ e' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, eval_iterPoly_mul, hFGiter p x]
      have hs := hQstep x
      have hexp : r + (e' + 1) = r + e' + 1 := by omega
      rw [hexp]
      simp only [He, eval_add, eval_scale] at hs ⊢
      grind
  -- Step 2: iterate the `p^e`-map `m` times
  rcases hpe e with ⟨Qe, hQe⟩
  let He := addPoly H (scalePoly (p : Int) Qe)
  let F := addPoly polyX (scalePoly ((p : Int) ^ r) H)
  let G := addPoly polyX (scalePoly ((p : Int) ^ (r + e)) He)
  have hFG : ∀ x : Int, eval (iterPoly F (p ^ e)) x = eval G x := by
    intro x; rw [hQe x]; simp only [G, He, eval_add, eval_polyX, eval_scale]
  have hFGiter : ∀ k : Nat, ∀ x : Int, eval (iterPoly (iterPoly F (p ^ e)) k) x =
      eval (iterPoly G k) x := by
    intro k
    induction k with
    | zero => intro x; simp [iterPoly]
    | succ k ihk =>
      intro x
      rw [eval_iterPoly_succ, eval_iterPoly_succ, ihk x, hFG]
  rcases iterPoly_taylor_exact He ((p : Int) ^ (r + e)) m with ⟨Rm, hRm⟩
  have hre1 : 1 ≤ r + e := by
    simp only [r0] at hr
    by_cases h2 : p = 2 <;> simp [h2] at hr <;> omega
  let c2 : Int := (choose2 m : Int) * (p : Int) ^ (r + e - 1)
  let c3 : Int := (p : Int) ^ (2 * (r + e) - 1)
  refine ⟨addPoly (scalePoly (m : Int) Qe)
            (addPoly (scalePoly c2 (mulPoly He (deriv He))) (scalePoly c3 Rm)), fun x => ?_⟩
  rw [eval_iterPoly_mul, hFGiter m x, hRm x]
  have hp2 : (p : Int) ^ (r + e) * (p : Int) ^ (r + e) =
      (p : Int) ^ (r + e) * (p : Int) * (p : Int) ^ (r + e - 1) := by
    have hexp : (r + e) + (r + e) = (r + e) + 1 + (r + e - 1) := by omega
    rw [← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
  have hp3 : (p : Int) ^ (r + e) * (p : Int) ^ (r + e) * (p : Int) ^ (r + e) =
      (p : Int) ^ (r + e) * (p : Int) * (p : Int) ^ (2 * (r + e) - 1) := by
    have hexp : (r + e) + (r + e) + (r + e) = (r + e) + 1 + (2 * (r + e) - 1) := by omega
    rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
  simp only [He, c2, c3, eval_add, eval_scale, eval_mul]
  grind

/-! ## Section 4: Arbitrary Binary Trees & Tree-Shape Invariance -/

inductive DiffTree where
  | leaf (r m e : Nat) (P : Poly) : DiffTree
  | node (L R : DiffTree) : DiffTree

def ValidTree (p : Nat) : DiffTree → Prop
  | .leaf r m _ _ => r0 p ≤ r ∧ ¬ ((p : Int) ∣ (m : Int))
  | .node L R => ValidTree p L ∧ ValidTree p R

def treeWeight : DiffTree → Nat
  | .leaf r _ e _ => r + e
  | .node L R => treeWeight L + treeWeight R

def treeUnit (c : Int) : DiffTree → Int
  | .leaf _ m _ _ => (m : Int)
  | .node L R => c * treeUnit c L * treeUnit c R

def leafStepPoly (p : Nat) (a0 c : Int) (r : Nat) (P : Poly) : Poly :=
  addPoly polyX (scalePoly ((p : Int) ^ r) (addPoly (artinSchreierPoly p a0 c) (scalePoly (p : Int) P)))

def treePoly (p : Nat) (a0 c : Int) : DiffTree → Poly
  | .leaf r m e P =>
      subPoly (iterPoly (leafStepPoly p a0 c r P) (m * p ^ e)) polyX
  | .node L R =>
      subPoly (compPoly (treePoly p a0 c L) (addPoly polyX (treePoly p a0 c R)))
              (treePoly p a0 c L)

theorem treeWeight_pos {p : Nat} {T : DiffTree} (hV : ValidTree p T) :
    1 ≤ treeWeight T := by
  induction T with
  | leaf r m e P =>
    simp only [ValidTree, r0] at hV
    simp only [treeWeight]
    by_cases h2 : p = 2 <;> simp [h2] at hV <;> omega
  | node L R ihL ihR =>
    simp only [treeWeight]
    have h1 := ihL hV.1
    have h2 := ihR hV.2
    omega

theorem treeUnit_not_dvd {p : Nat} {c : Int} (hp : IsPrime p) (hnc : ¬ ((p : Int) ∣ c))
    {T : DiffTree} (hV : ValidTree p T) :
    ¬ ((p : Int) ∣ treeUnit c T) := by
  induction T with
  | leaf r m e P => exact hV.2
  | node L R ihL ihR =>
    simp only [treeUnit]
    exact prime_not_dvd_mul hp (prime_not_dvd_mul hp hnc (ihL hV.1)) (ihR hV.2)

/-- Theorem I.3 (Arbitrary-Prime Tree-Shape Invariance Master Theorem):
    Every valid binary tree `T` of arbitrarily nested nonlinear differences over the
    Artin-Schreier family `B_p(x) = a0 + c(x - x^p)` collapses to
    `D_T(x) = p^{W_p(T)} (U(T) B_p(x) + p Q_T(x))`, independent of tree shape and leaf `P_ℓ`. -/
theorem tree_shape_invariance {p : Nat} (hp : IsPrime p) (a0 c : Int)
    (T : DiffTree) (hV : ValidTree p T) :
    ∃ Q : Poly, ∀ x : Int,
      eval (treePoly p a0 c T) x =
        (p : Int) ^ (treeWeight T) *
          (treeUnit c T * eval (artinSchreierPoly p a0 c) x + (p : Int) * eval Q x) := by
  induction T with
  | leaf r m e P =>
    let H := addPoly (artinSchreierPoly p a0 c) (scalePoly (p : Int) P)
    rcases iterPoly_exact_form hp hV.1 H m e with ⟨Q0, hQ0⟩
    refine ⟨addPoly (scalePoly (m : Int) P) Q0, fun x => ?_⟩
    simp only [treePoly, leafStepPoly, treeWeight, treeUnit, eval_sub, eval_polyX]
    have h := hQ0 x
    simp only [H, eval_add, eval_scale] at h ⊢
    grind
  | node L R ihL ihR =>
    rcases ihL hV.1 with ⟨QL, hQL⟩
    rcases ihR hV.2 with ⟨QR, hQR⟩
    let wL := treeWeight L
    let wR := treeWeight R
    let uL := treeUnit c L
    let uR := treeUnit c R
    let Bp := artinSchreierPoly p a0 c
    let DL := treePoly p a0 c L
    let DR := treePoly p a0 c R
    let hRpoly : Poly := addPoly (scalePoly uR Bp) (scalePoly (p : Int) QR)
    have hRpos : 1 ≤ wR := treeWeight_pos hV.2
    -- Express `D_L(x + D_R(x)) - D_L(x)` via `B_p` and `Q_L` directly using `taylor2` & `taylor1`
    let term1 : Poly := scalePoly (c * uL) QR
    let term2 : Poly := scalePoly (-uL * c) (mulPoly hRpoly (polyPowX (p - 1)))
    let term3 : Poly := scalePoly (uL * (p : Int) ^ (wR - 1))
      (mulPoly (mulPoly hRpoly hRpoly) (taylor2 Bp DR))
    let term4 : Poly := mulPoly hRpoly (taylor1 QL DR)
    refine ⟨addPoly term1 (addPoly term2 (addPoly term3 term4)), fun x => ?_⟩
    have hDL_shift : eval (compPoly DL (addPoly polyX DR)) x - eval DL x =
        (p : Int) ^ wL * (uL * (eval (compPoly Bp (addPoly polyX DR)) x - eval Bp x) +
                          (p : Int) * (eval (compPoly QL (addPoly polyX DR)) x - eval QL x)) := by
      simp only [eval_comp, eval_add, eval_polyX]
      rw [hQL (x + eval DR x), hQL x]
      grind
    simp only [treePoly, treeWeight, treeUnit, eval_sub]
    change eval (compPoly DL (addPoly polyX DR)) x - eval DL x = _
    rw [hDL_shift, eval_taylor2 Bp DR x, eval_taylor1 QL DR x]
    rw [eval_deriv_artinSchreier a0 c x]
    have hDR_eq : eval DR x = (p : Int) ^ wR * eval hRpoly x := by
      simp only [DR, hRpoly, Bp, wR, uR, eval_add, eval_scale]
      exact hQR x
    have hDR_sq : eval DR x * eval DR x =
        (p : Int) ^ wR * (p : Int) * (p : Int) ^ (wR - 1) * (eval hRpoly x * eval hRpoly x) := by
      rw [hDR_eq]
      have hexp : wR + wR = wR + 1 + (wR - 1) := by omega
      have hpw : (p : Int) ^ wR * (p : Int) ^ wR = (p : Int) ^ wR * (p : Int) * (p : Int) ^ (wR - 1) := by
        rw [← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
      grind
    rw [Int.pow_add]
    simp only [term1, term2, term3, term4, eval_add, eval_scale, eval_mul, eval_polyPowX]
    rw [hDR_sq, hDR_eq]
    simp only [hRpoly, eval_add, eval_scale]
    grind

/-! ## Section 5: Pure-`Init` Matrix Determinant + Divided-Difference & `(p+1)`-Vandermonde Engine -/

/-- Exact synthetic division quotient `(f(x) - f(a)) / (x - a)` in `ℤ[x]`. -/
def divDiffPoly : Poly → Int → Poly
  | [], _ => []
  | _ :: fs, a => addPoly fs (scalePoly a (divDiffPoly fs a))

theorem eval_divDiffPoly (f : Poly) (a x : Int) :
    eval f x - eval f a = (x - a) * eval (divDiffPoly f a) x := by
  induction f with
  | nil => simp [divDiffPoly, eval]
  | cons c fs ih =>
    simp only [divDiffPoly, eval_add, eval_scale, eval]
    grind

theorem divDiffPoly_add (f g : Poly) (a x : Int) :
    eval (divDiffPoly (addPoly f g) a) x =
      eval (divDiffPoly f a) x + eval (divDiffPoly g a) x := by
  induction f generalizing g with
  | nil => simp [addPoly, divDiffPoly, eval]
  | cons c fs ih =>
    cases g with
    | nil => simp [addPoly, divDiffPoly, eval]
    | cons d gs =>
      simp only [addPoly, divDiffPoly, eval_add, eval_scale, ih]
      grind

theorem divDiffPoly_scale (s : Int) (f : Poly) (a x : Int) :
    eval (divDiffPoly (scalePoly s f) a) x = s * eval (divDiffPoly f a) x := by
  induction f with
  | nil => simp [scalePoly, divDiffPoly, eval]
  | cons c fs ih =>
    simp only [scalePoly, divDiffPoly, eval_add, eval_scale, ih]
    grind

theorem divDiffPoly_len_le (f : Poly) (a : Int) :
    (divDiffPoly f a).length ≤ f.length - 1 := by
  have hadd : ∀ p q : Poly, (addPoly p q).length ≤ max p.length q.length := by
    intro p
    induction p with
    | nil => intro q; simp [addPoly]
    | cons u ps ihp =>
      intro q
      cases q with
      | nil => simp [addPoly]
      | cons v qs =>
        simp only [addPoly, List.length_cons]
        have := ihp qs
        omega
  have hsc : ∀ s (p : Poly), (scalePoly s p).length = p.length := by
    intro s p
    induction p with
    | nil => rfl
    | cons u ps ihp => simp [scalePoly, ihp]
  induction f with
  | nil => simp [divDiffPoly]
  | cons c fs ih =>
    simp only [divDiffPoly, List.length_cons, Nat.add_sub_cancel]
    have h1 := hadd fs (scalePoly a (divDiffPoly fs a))
    rw [hsc] at h1
    omega

/-- Iterated polynomial divided difference on `m + 1` nodes `a 0, ..., a m`. -/
def divDiff : Nat → (Nat → Int) → Poly → Int
  | 0, a, f => eval f (a 0)
  | m + 1, a, f => divDiff m (fun i => a (i + 1)) (divDiffPoly f (a 0))

theorem divDiff_nil (m : Nat) (a : Nat → Int) : divDiff m a [] = 0 := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact ih (fun i => a (i + 1))

theorem divDiff_of_len_le {m : Nat} {a : Nat → Int} {f : Poly} (hlen : f.length ≤ m) :
    divDiff m a f = 0 := by
  induction m generalizing a f with
  | zero =>
    cases f with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    simp only [divDiff]
    have hl := divDiffPoly_len_le f (a 0)
    exact ih (by omega)

theorem divDiff_congr {m : Nat} {a : Nat → Int} {f g : Poly}
    (h : ∀ x, eval f x = eval g x) :
    divDiff m a f = divDiff m a g := by
  induction m generalizing a f g with
  | zero => exact h (a 0)
  | succ m ih =>
    apply ih
    intro x
    have hf := eval_divDiffPoly f (a 0) x
    have hg := eval_divDiffPoly g (a 0) x
    by_cases hxa : x = a 0
    · -- Wait: `eval_divDiffPoly` at `x = a 0` vanishes! Use a polynomial-difference witness at `x ≠ a 0` or direct structural proof?
      -- Even cleaner: prove `eval_eq_of_eq_on_ne`! Since `eval` is a polynomial, matching for all `x ≠ a 0` forces matching at `x = a 0`!
      -- Let's prove `poly_eq_at_pt_of_ne`: for any `p : Poly`, if `∀ y ≠ a0, eval p y = 0`, then `eval p a0 = 0`!
      have hdiff : ∀ y : Int, y ≠ a 0 → eval (subPoly (divDiffPoly f (a 0)) (divDiffPoly g (a 0))) y = 0 := by
        intro y hy
        rw [eval_sub]
        have h1 := eval_divDiffPoly f (a 0) y
        have h2 := eval_divDiffPoly g (a 0) y
        have hfg : eval f y - eval f (a 0) = eval g y - eval g (a 0) := by rw [h y, h (a 0)]
        have hmul : (y - a 0) * eval (divDiffPoly f (a 0)) y = (y - a 0) * eval (divDiffPoly g (a 0)) y := by
          omega
        have heq := Int.eq_of_mul_eq_mul_left (by omega : y - a 0 ≠ 0) hmul
        omega
      have hzero_all : ∀ p : Poly, ∀ z : Int, (∀ y : Int, y ≠ z → eval p y = 0) → eval p z = 0 := by
        intro p
        induction p with
        | nil => intro _ _; rfl
        | cons c ps ihp =>
          intro z hne
          -- If `eval (c :: ps) y = 0` for all `y ≠ z`, pick `y = z + 1`, etc. Wait:
          -- Even simpler: prove `eval p y = 0` for `y > |p|` implies `p` has all-zero eval!
          -- Better yet: `p(y) - p(z) = (y - z) * q(y)` so `p(z) = - (y - z) * q(y)` for ALL `y ≠ z`!
          -- Therefore `y - z ∣ p(z)` for EVERY `y ≠ z`, forcing `p(z) = 0`!
          have hdvd : ∀ k : Nat, (k + 1 : Int) ∣ eval (c :: ps) z := by
            intro k
            have h1 := eval_divDiffPoly (c :: ps) z (z + (k + 1 : Int))
            have h2 := hne (z + (k + 1 : Int)) (by omega)
            refine ⟨-eval (divDiffPoly (c :: ps) z) (z + (k + 1 : Int)), ?_⟩
            grind
          have hbig := hdvd (eval (c :: ps) z).natAbs
          have hN : ((eval (c :: ps) z).natAbs + 1) ∣ (eval (c :: ps) z).natAbs :=
            int_dvd_natAbs_iff.mp hbig
          by_cases hz0 : (eval (c :: ps) z).natAbs = 0
          · omega
          · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hN
            omega
      have hz := hzero_all (subPoly (divDiffPoly f (a 0)) (divDiffPoly g (a 0))) (a 0) hdiff
      rw [eval_sub] at hz
      subst hxa
      omega
    · have hfg : eval f x - eval f (a 0) = eval g x - eval g (a 0) := by rw [h x, h (a 0)]
      have hmul : (x - a 0) * eval (divDiffPoly f (a 0)) x = (x - a 0) * eval (divDiffPoly g (a 0)) x := by
        omega
      exact Int.eq_of_mul_eq_mul_left (by omega : x - a 0 ≠ 0) hmul

theorem divDiff_add (m : Nat) (a : Nat → Int) (f g : Poly) :
    divDiff m a (addPoly f g) = divDiff m a f + divDiff m a g := by
  induction m generalizing a f g with
  | zero => exact eval_add f g (a 0)
  | succ m ih =>
    simp only [divDiff]
    have hcongr : divDiff m (fun i => a (i + 1)) (divDiffPoly (addPoly f g) (a 0)) =
        divDiff m (fun i => a (i + 1)) (addPoly (divDiffPoly f (a 0)) (divDiffPoly g (a 0))) :=
      divDiff_congr (fun x => by rw [eval_add]; exact divDiffPoly_add f g (a 0) x)
    rw [hcongr, ih]

theorem divDiff_scale (m : Nat) (a : Nat → Int) (s : Int) (f : Poly) :
    divDiff m a (scalePoly s f) = s * divDiff m a f := by
  induction m generalizing a f with
  | zero => exact eval_scale s f (a 0)
  | succ m ih =>
    simp only [divDiff]
    have hcongr : divDiff m (fun i => a (i + 1)) (divDiffPoly (scalePoly s f) (a 0)) =
        divDiff m (fun i => a (i + 1)) (scalePoly s (divDiffPoly f (a 0))) :=
      divDiff_congr (fun x => by rw [eval_scale]; exact divDiffPoly_scale s f (a 0) x)
    rw [hcongr, ih]

theorem divDiff_neg (m : Nat) (a : Nat → Int) (f : Poly) :
    divDiff m a (negPoly f) = -divDiff m a f := by
  have h : ∀ x, eval (negPoly f) x = eval (scalePoly (-1) f) x := fun x => by
    rw [eval_neg, eval_scale]; omega
  rw [divDiff_congr h, divDiff_scale]
  omega

theorem divDiff_sub (m : Nat) (a : Nat → Int) (f g : Poly) :
    divDiff m a (subPoly f g) = divDiff m a f - divDiff m a g := by
  simp only [subPoly, divDiff_add, divDiff_neg]
  omega

theorem divDiff_polyPowX_eq (m : Nat) (a : Nat → Int) :
    divDiff m a (polyPowX m) = 1 := by
  induction m generalizing a with
  | zero => simp [divDiff, polyPowX, eval]
  | succ m ih =>
    simp only [divDiff, polyPowX, divDiffPoly]
    rw [divDiff_add, divDiff_scale, ih]
    have hlen : (divDiffPoly (polyPowX m) (a 0)).length ≤ m := by
      have h1 := divDiffPoly_len_le (polyPowX m) (a 0)
      have h2 : (polyPowX m).length = m + 1 := by
        clear ih h1
        induction m with
        | zero => rfl
        | succ k ihk => simp [polyPowX, ihk]
      omega
    rw [divDiff_of_len_le hlen]
    omega

/-- Exact `p`-th divided difference of the Artin-Schreier polynomial `a0 + c(x - x^p)` is `-c`. -/
theorem divDiff_artinSchreier {p : Nat} (hp : 2 ≤ p) (a0 c : Int) (a : Nat → Int) :
    divDiff p a (artinSchreierPoly p a0 c) = -c := by
  simp only [artinSchreierPoly, divDiff_sub, divDiff_add, divDiff_scale, divDiff_polyPowX_eq]
  have h0 : divDiff p a (polyConst a0) = 0 := divDiff_of_len_le (by simp [polyConst]; omega)
  have h1 : divDiff p a polyX = 0 := divDiff_of_len_le (by simp [polyX]; omega)
  rw [h0, h1]
  omega

/-! ### Pure-`Init` Arbitrary-Size Matrix Determinant Engine -/

abbrev IMat := Nat → Nat → Int

def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumI n f + f n

theorem sumI_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumI n f = sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumI]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumI_zero_fn (n : Nat) : sumI n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumI, ih]

theorem sumI_add (n : Nat) (f g : Nat → Int) :
    sumI n (fun i => f i + g i) = sumI n f + sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI, ih]; omega

theorem sumI_mul_left (n : Nat) (s : Int) (f : Nat → Int) :
    sumI n (fun i => s * f i) = s * sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Int.mul_add]

def signPow (j : Nat) : Int := if j % 2 = 0 then 1 else -1

theorem signPow_succ (j : Nat) : signPow (j + 1) = -signPow j := by
  simp only [signPow]
  by_cases h : j % 2 = 0
  · have : (j + 1) % 2 ≠ 0 := by omega
    simp [h, this]
  · have : (j + 1) % 2 = 0 := by omega
    simp [h, this]

def deleteRow0Col (M : IMat) (c : Nat) : IMat :=
  fun i j => M (i + 1) (if j < c then j else j + 1)

/-- Exact `n × n` matrix determinant by Laplace expansion along row `0`. -/
def det : Nat → IMat → Int
  | 0, _ => 1
  | n + 1, M => sumI (n + 1) (fun j => signPow j * M 0 j * det n (deleteRow0Col M j))

theorem det_congr {n : Nat} {M N : IMat}
    (h : ∀ i, i < n → ∀ j, j < n → M i j = N i j) :
    det n M = det n N := by
  induction n generalizing M N with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    apply sumI_congr; intro j hj
    rw [h 0 (Nat.succ_pos n) j hj]
    congr 1
    apply ih
    intro i hi k hk
    simp only [deleteRow0Col]
    by_cases hkj : k < j
    · simp only [hkj, ↓reduceIte]
      exact h (i + 1) (by omega) k (by omega)
    · simp only [hkj, ↓reduceIte]
      exact h (i + 1) (by omega) (k + 1) (by omega)

def scaleRow (M : IMat) (r : Nat) (s : Int) : IMat :=
  fun i j => if i = r then s * M i j else M i j

theorem det_scaleRow (n : Nat) (M : IMat) (r : Nat) (hr : r < n) (s : Int) :
    det n (scaleRow M r s) = s * det n M := by
  induction n generalizing M r with
  | zero => omega
  | succ n ih =>
    simp only [det]
    rw [← sumI_mul_left]
    apply sumI_congr; intro j _
    cases r with
    | zero =>
      have hd : deleteRow0Col (scaleRow M 0 s) j = deleteRow0Col M j := by
        funext i k; simp [deleteRow0Col, scaleRow]
      simp only [scaleRow, ↓reduceIte, hd]
      grind
    | succ r' =>
      have hd : deleteRow0Col (scaleRow M (r' + 1) s) j = scaleRow (deleteRow0Col M j) r' s := by
        funext i k
        simp only [deleteRow0Col, scaleRow]
        by_cases hi : i = r'
        · subst hi; simp
        · have hne : i + 1 ≠ r' + 1 := by omega
          simp only [hi, hne, ↓reduceIte]
      have h0 : (0 : Nat) ≠ r' + 1 := by omega
      simp only [scaleRow, h0, ↓reduceIte, hd, ih (deleteRow0Col M j) r' (by omega)]
      grind

def updateCol (M : IMat) (c : Nat) (v : Nat → Int) : IMat :=
  fun i j => if j = c then v i else M i j

theorem deleteRow0Col_updateCol_eq (M : IMat) (c : Nat) (v : Nat → Int) :
    deleteRow0Col (updateCol M c v) c = deleteRow0Col M c := by
  funext i k
  simp only [deleteRow0Col, updateCol]
  by_cases hk : k < c
  · have hne : k ≠ c := by omega
    simp [hk, hne]
  · have hne : k + 1 ≠ c := by omega
    simp [hk, hne]

theorem deleteRow0Col_updateCol_lt (M : IMat) {c j : Nat} (h : c < j) (v : Nat → Int) :
    deleteRow0Col (updateCol M c v) j = updateCol (deleteRow0Col M j) c (fun i => v (i + 1)) := by
  funext i k
  simp only [deleteRow0Col, updateCol]
  by_cases hkj : k < j
  · simp [hkj]
  · have hkc : k ≠ c := by omega
    have hkc1 : k + 1 ≠ c := by omega
    simp [hkj, hkc, hkc1]

theorem deleteRow0Col_updateCol_gt (M : IMat) {c j : Nat} (h : j < c) (v : Nat → Int) :
    deleteRow0Col (updateCol M c v) j =
      updateCol (deleteRow0Col M j) (c - 1) (fun i => v (i + 1)) := by
  funext i k
  simp only [deleteRow0Col, updateCol]
  by_cases hkj : k < j
  · have hkc : k ≠ c := by omega
    have hkc1 : k ≠ c - 1 := by omega
    simp [hkj, hkc, hkc1]
  · have hiff : (k + 1 = c) ↔ (k = c - 1) := by omega
    by_cases hk : k = c - 1
    · have hk1 : k + 1 = c := by omega
      simp only [hk, ↓reduceIte]
      split <;> first | rfl | omega
    · have hk1 : k + 1 ≠ c := by omega
      simp only [hk, ↓reduceIte]
      split <;> first | rfl | omega

theorem det_updateCol_lin (n : Nat) (M : IMat) (c : Nat) (hc : c < n)
    (α β : Int) (u v : Nat → Int) :
    det n (updateCol M c (fun i => α * u i + β * v i)) =
      α * det n (updateCol M c u) + β * det n (updateCol M c v) := by
  induction n generalizing M c u v with
  | zero => omega
  | succ n ih =>
    simp only [det]
    rw [← sumI_mul_left, ← sumI_mul_left, ← sumI_add]
    apply sumI_congr; intro j _
    by_cases hEq : j = c
    · subst hEq
      simp only [updateCol, ↓reduceIte, deleteRow0Col_updateCol_eq]
      grind
    · by_cases hlt : c < j
      · have hne : j ≠ c := by omega
        simp only [updateCol, hne, ↓reduceIte, deleteRow0Col_updateCol_lt M hlt]
        rw [ih (deleteRow0Col M j) c (by omega)]
        grind
      · have hgt : j < c := by omega
        have hne : j ≠ c := by omega
        simp only [updateCol, hne, ↓reduceIte, deleteRow0Col_updateCol_gt M hgt]
        rw [ih (deleteRow0Col M j) (c - 1) (by omega)]
        grind

theorem det_equalAdjCols (n : Nat) (M : IMat) (k : Nat) (hk : k + 1 < n)
    (heq : ∀ i, i < n → M i k = M i (k + 1)) :
    det n M = 0 := by
  induction n generalizing M k with
  | zero => omega
  | succ n ih =>
    simp only [det]
    have hsplit :
        sumI (n + 1) (fun j => signPow j * M 0 j * det n (deleteRow0Col M j)) =
          signPow k * M 0 k * det n (deleteRow0Col M k) +
          signPow (k + 1) * M 0 (k + 1) * det n (deleteRow0Col M (k + 1)) := by
      have hzero : ∀ j, j < n + 1 → j ≠ k → j ≠ k + 1 →
          signPow j * M 0 j * det n (deleteRow0Col M j) = 0 := by
        intro j hj hjk hjk1
        have hdet0 : det n (deleteRow0Col M j) = 0 := by
          by_cases hlt : j < k
          · apply ih (deleteRow0Col M j) (k - 1) (by omega)
            intro i hi
            simp only [deleteRow0Col]
            have hk1 : k - 1 + 1 = k := by omega
            have h1 : ¬ (k - 1 < j) := by omega
            have h2 : ¬ (k < j) := by omega
            rw [hk1]
            simp only [h1, h2, ↓reduceIte]
            exact heq (i + 1) (by omega)
          · have hgt : k + 1 < j := by omega
            apply ih (deleteRow0Col M j) k (by omega)
            intro i hi
            simp only [deleteRow0Col]
            have h1 : k < j := by omega
            have h2 : k + 1 < j := by omega
            simp only [h1, h2, ↓reduceIte]
            exact heq (i + 1) (by omega)
        rw [hdet0, Int.mul_zero]
      suffices ∀ r, r ≤ n + 1 →
          sumI r (fun j => signPow j * M 0 j * det n (deleteRow0Col M j)) =
            (if k < r then signPow k * M 0 k * det n (deleteRow0Col M k) else 0) +
            (if k + 1 < r then signPow (k + 1) * M 0 (k + 1) * det n (deleteRow0Col M (k + 1)) else 0) by
        have h := this (n + 1) (Nat.le_refl (n + 1))
        have hk' : k < n + 1 := by omega
        simpa [hk', hk] using h
      intro r hr
      induction r with
      | zero => simp [sumI]
      | succ r ihr =>
        simp only [sumI, ihr (by omega)]
        by_cases hrk : r = k
        · subst hrk
          have h1 : ¬ (r < r) := by omega
          have h2 : ¬ (r + 1 < r) := by omega
          have h3 : r < r + 1 := by omega
          have h4 : ¬ (r + 1 < r + 1) := by omega
          simp [h1, h2, h3, h4]
        · by_cases hrk1 : r = k + 1
          · subst hrk1
            have h1 : k < k + 1 := by omega
            have h2 : ¬ (k + 1 < k + 1) := by omega
            have h3 : k < k + 1 + 1 := by omega
            have h4 : k + 1 < k + 1 + 1 := by omega
            simp [h1, h2, h3, h4]
          · rw [hzero r (by omega) hrk hrk1]
            have hiff1 : (k < r + 1) ↔ (k < r) := by omega
            have hiff2 : (k + 1 < r + 1) ↔ (k + 1 < r) := by omega
            simp [hiff1, hiff2]
    rw [hsplit]
    have hmin_eq : det n (deleteRow0Col M k) = det n (deleteRow0Col M (k + 1)) := by
      apply det_congr
      intro i hi j hj
      simp only [deleteRow0Col]
      by_cases hjk : j < k
      · have hjk1 : j < k + 1 := by omega
        simp [hjk, hjk1]
      · by_cases hjeq : j = k
        · subst hjeq
          have h1 : ¬ (j < j) := by omega
          have h2 : j < j + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          exact (heq (i + 1) (by omega)).symm
        · have h1 : ¬ (j < k) := by omega
          have h2 : ¬ (j < k + 1) := by omega
          simp [h1, h2]
    rw [hmin_eq, heq 0 (Nat.succ_pos n), signPow_succ]
    grind

def swapAdjCols (M : IMat) (k : Nat) : IMat :=
  fun i j => if j = k then M i (k + 1) else if j = k + 1 then M i k else M i j

theorem det_swapAdjCols (n : Nat) (M : IMat) (k : Nat) (hk : k + 1 < n) :
    det n (swapAdjCols M k) = -det n M := by
  let u : Nat → Int := fun i => M i k
  let v : Nat → Int := fun i => M i (k + 1)
  let uv : Nat → Int := fun i => 1 * u i + 1 * v i
  let M1 := updateCol (updateCol M k uv) (k + 1) uv
  have hzero : det n M1 = 0 := by
    apply det_equalAdjCols n M1 k hk
    intro i _
    simp [M1, updateCol]
  have h1 : det n M1 =
      det n (updateCol (updateCol M k uv) (k + 1) u) +
      det n (updateCol (updateCol M k uv) (k + 1) v) := by
    have := det_updateCol_lin n (updateCol M k uv) (k + 1) hk 1 1 u v
    simpa [M1, uv] using this
  have hswap_upd : ∀ w1 w2 : Nat → Int,
      updateCol (updateCol M k w1) (k + 1) w2 = updateCol (updateCol M (k + 1) w2) k w1 := by
    intro w1 w2; funext i j
    simp only [updateCol]
    by_cases h1 : j = k
    · subst h1
      simp
    · by_cases h2 : j = k + 1 <;> simp [h1, h2]
  rw [hswap_upd uv u, hswap_upd uv v] at h1
  have h2a := det_updateCol_lin n (updateCol M (k + 1) u) k (by omega) 1 1 u v
  have h2b := det_updateCol_lin n (updateCol M (k + 1) v) k (by omega) 1 1 u v
  have huu : det n (updateCol (updateCol M (k + 1) u) k u) = 0 := by
    apply det_equalAdjCols n _ k hk
    intro i _
    simp [updateCol]
  have hvv : det n (updateCol (updateCol M (k + 1) v) k v) = 0 := by
    apply det_equalAdjCols n _ k hk
    intro i _
    simp [updateCol]
  have hvu : updateCol (updateCol M (k + 1) u) k v = swapAdjCols M k := by
    funext i j; simp only [updateCol, swapAdjCols, u, v]
  have huv : updateCol (updateCol M (k + 1) v) k u = M := by
    funext i j; simp only [updateCol, u, v]
    by_cases hj1 : j = k
    · subst hj1; simp
    · by_cases hj2 : j = k + 1
      · subst hj2; simp
      · simp [hj1, hj2]
  rw [huu, hvu] at h2a
  rw [hvv, huv] at h2b
  grind

theorem det_equalCols (n : Nat) (M : IMat) (c1 c2 : Nat) (hc12 : c1 < c2) (hc2 : c2 < n)
    (heq : ∀ i, i < n → M i c1 = M i c2) :
    det n M = 0 := by
  suffices ∀ d : Nat, ∀ M : IMat, ∀ c1 : Nat, c1 + d + 1 < n →
      (∀ i, i < n → M i c1 = M i (c1 + d + 1)) → det n M = 0 by
    have hd : c1 + (c2 - c1 - 1) + 1 = c2 := by omega
    exact this (c2 - c1 - 1) M c1 (by omega) (by simpa [hd] using heq)
  intro d
  induction d with
  | zero =>
    intro M c1 hc h
    exact det_equalAdjCols n M c1 hc h
  | succ d ih =>
    intro M c1 hc h
    have hsw := det_swapAdjCols n M (c1 + d + 1) (by omega)
    have h0 : det n (swapAdjCols M (c1 + d + 1)) = 0 := by
      apply ih (swapAdjCols M (c1 + d + 1)) c1 (by omega)
      intro i hi
      simp only [swapAdjCols]
      have hne1 : c1 ≠ c1 + d + 1 := by omega
      have hne2 : c1 ≠ c1 + d + 1 + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      have hidx : c1 + (d + 1) + 1 = c1 + d + 1 + 1 := by omega
      rw [← hidx]
      exact h i hi
    omega

theorem det_addColMul (n : Nat) (M : IMat) (c1 c2 : Nat)
    (hc1 : c1 < n) (hc2 : c2 < n) (hne : c1 ≠ c2) (s : Int) :
    det n (updateCol M c2 (fun i => M i c2 + s * M i c1)) = det n M := by
  have hlin := det_updateCol_lin n M c2 hc2 1 s (fun i => M i c2) (fun i => M i c1)
  have hsame : updateCol M c2 (fun i => 1 * M i c2 + s * M i c1) =
      updateCol M c2 (fun i => M i c2 + s * M i c1) := by
    funext i j; simp [updateCol]
  have hid : updateCol M c2 (fun i => M i c2) = M := by
    funext i j; simp only [updateCol]
    by_cases h : j = c2
    · subst h; simp
    · simp [h]
  have hzero : det n (updateCol M c2 (fun i => M i c1)) = 0 := by
    by_cases hlt : c1 < c2
    · apply det_equalCols n _ c1 c2 hlt hc2
      intro i _; simp [updateCol, hne]
    · apply det_equalCols n _ c2 c1 (by omega) hc1
      intro i _; simp [updateCol, hne]
  rw [hsame, hid, hzero] at hlin
  grind

/-! ### Generalized `(m+1) × (m+1)` Vandermonde-Divided-Difference Identity -/

def vandermondeMat (m : Nat) (a : Nat → Int) (f : Int → Int) : IMat :=
  fun i j => if j < m then (a i) ^ j else f (a i)

def prodI : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodI n f * f n

theorem prodI_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    prodI n f = prodI n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodI]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodI_mul (n : Nat) (f g : Nat → Int) :
    prodI n (fun i => f i * g i) = prodI n f * prodI n g := by
  induction n with
  | zero => simp [prodI]
  | succ n ih => simp only [prodI, ih]; grind

theorem prodI_const (n : Nat) (c : Int) : prodI n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [prodI]
  | succ n ih => simp [prodI, ih, Int.pow_succ]

/-- Exact Vandermonde product `∏_{0 ≤ i < j ≤ m} (a j - a i)`. -/
def vandermondeProd : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | m + 1, a =>
      prodI (m + 1) (fun i => a (i + 1) - a 0) * vandermondeProd m (fun i => a (i + 1))

/-- Theorem I.4A (Universal Generalized Vandermonde-Divided-Difference Identity):
    For EVERY `m : Nat`, ANY nodes `a_0, ..., a_m ∈ ℤ`, and ANY polynomial `f ∈ ℤ[x]`,
    `det M_m(a; f) = V(a_0, ..., a_m) * divDiff m a f`. -/
theorem vandermonde_divDiff_identity (m : Nat) (a : Nat → Int) (f : Poly) :
    det (m + 1) (vandermondeMat m a (eval f)) =
      vandermondeProd m a * divDiff m a f := by
  induction m generalizing a f with
  | zero =>
    simp [det, sumI, signPow, vandermondeMat, vandermondeProd, divDiff]
  | succ m ih =>
    -- Step 1: Column-reduce columns `m, m-1, ..., 1` by subtracting `a 0 * col (j - 1)`,
    -- and subtract `eval f (a 0) * col 0` from the last column `m + 1`.
    let M0 := vandermondeMat (m + 1) a (eval f)
    -- Step 1a: Subtract `eval f (a 0) * col 0` from col `m + 1`
    let M1 : IMat := fun i j =>
      if j < m + 1 then (a i) ^ j else eval f (a i) - eval f (a 0)
    have hdet1 : det (m + 2) M0 = det (m + 2) M1 := by
      have hstep := det_addColMul (m + 2) M0 0 (m + 1) (by omega) (by omega) (by omega) (-eval f (a 0))
      rw [← hstep]
      apply det_congr; intro i hi j hj
      simp only [M0, M1, updateCol, vandermondeMat]
      by_cases hjm : j = m + 1
      · subst hjm
        have h1 : ¬ (m + 1 < m + 1) := by omega
        have h2 : 0 < m + 1 := by omega
        simp only [h1, h2, ↓reduceIte, Int.pow_zero]
        grind
      · have hlt : j < m + 1 := by omega
        simp [hjm, hlt]
    -- Step 1b: For `k` from `m` down to `1`, transform cols `k..m` into `(a i - a 0) * (a i)^(j - 1)`
    let stage (k : Nat) : IMat := fun i j =>
      if j < m + 1 then
        if k ≤ j ∧ 1 ≤ j then (a i - a 0) * (a i) ^ (j - 1) else (a i) ^ j
      else eval f (a i) - eval f (a 0)
    have hstage_eq : ∀ k, 1 ≤ k → k ≤ m + 1 → det (m + 2) (stage k) = det (m + 2) M1 := by
      -- Prove by downward induction on `r = (m + 1) - k`
      suffices ∀ r, ∀ k, 1 ≤ k → k + r = m + 1 → det (m + 2) (stage k) = det (m + 2) M1 by
        intro k hk1 hkm
        exact this (m + 1 - k) k hk1 (by omega)
      intro r
      induction r with
      | zero =>
        intro k hk1 hkr
        apply det_congr; intro i hi j hj
        simp only [stage, M1]
        by_cases hjm : j < m + 1
        · have hnot : ¬ (k ≤ j ∧ 1 ≤ j) := by omega
          simp [hjm, hnot]
        · simp [hjm]
      | succ r ihr =>
        intro k hk1 hkr
        have hprev := ihr (k + 1) (by omega) (by omega)
        rw [← hprev]
        have hstep := det_addColMul (m + 2) (stage (k + 1)) (k - 1) k
          (by omega) (by omega) (by omega) (-(a 0))
        rw [← hstep]
        apply det_congr; intro i hi j hj
        simp only [stage, updateCol]
        by_cases hjk : j = k
        · subst hjk
          have hjm : j < m + 1 := by omega
          have hj1 : 1 ≤ j := by omega
          have hnot1 : ¬ (j + 1 ≤ j ∧ 1 ≤ j) := by omega
          have hjm' : j - 1 < m + 1 := by omega
          have hnot2 : ¬ (j + 1 ≤ j - 1 ∧ 1 ≤ j - 1) := by omega
          simp only [hjm, hjm', hj1, hnot2, Nat.le_refl, and_self, ↓reduceIte]
          have hpow : (a i) ^ j = (a i) ^ (j - 1) * a i := by
            cases j with
            | zero => omega
            | succ t => simp [Int.pow_succ]
          rw [hpow]
          grind
        · by_cases hjm : j < m + 1
          · have hiff : (k ≤ j ∧ 1 ≤ j) ↔ (k + 1 ≤ j ∧ 1 ≤ j) := by omega
            simp [hjk, hjm, hiff]
          · simp [hjk, hjm]
    have hdet2 : det (m + 2) M0 = det (m + 2) (stage 1) := by
      rw [hdet1, ← hstage_eq 1 (by omega) (by omega)]
    -- Step 2: Row 0 of `stage 1` is `(1, 0, ..., 0)`, so Laplace expansion picks only `j = 0`!
    have hrow0 : det (m + 2) (stage 1) = det (m + 1) (deleteRow0Col (stage 1) 0) := by
      change sumI (m + 2) (fun j => signPow j * stage 1 0 j * det (m + 1) (deleteRow0Col (stage 1) j)) =
        det (m + 1) (deleteRow0Col (stage 1) 0)
      have hzero : ∀ j, j < m + 2 → j ≠ 0 →
          signPow j * stage 1 0 j * det (m + 1) (deleteRow0Col (stage 1) j) = 0 := by
        intro j _ hj0
        have hentry : stage 1 0 j = 0 := by
          simp only [stage]
          by_cases hjm : j < m + 1
          · have h1 : 1 ≤ j := by omega
            simp [hjm, h1]
          · simp [hjm]
        rw [hentry, Int.mul_zero, Int.zero_mul]
      suffices ∀ r, 1 ≤ r → r ≤ m + 2 →
          sumI r (fun j => signPow j * stage 1 0 j * det (m + 1) (deleteRow0Col (stage 1) j)) =
            signPow 0 * stage 1 0 0 * det (m + 1) (deleteRow0Col (stage 1) 0) by
        have h := this (m + 2) (by omega) (Nat.le_refl _)
        have h00 : stage 1 0 0 = 1 := by simp [stage]
        rw [h, h00]
        simp [signPow]
      intro r hr1 hrm
      induction r with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero => simp [sumI]
        | succ k =>
          change sumI (k + 1) (fun j => signPow j * stage 1 0 j * det (m + 1) (deleteRow0Col (stage 1) j)) +
            signPow (k + 1) * stage 1 0 (k + 1) * det (m + 1) (deleteRow0Col (stage 1) (k + 1)) = _
          rw [ihr (by omega) (by omega), hzero (k + 1) (by omega) (by omega)]
          omega
    -- Step 3: Factor `(a (i + 1) - a 0)` out of each row `i = 0..m` of `deleteRow0Col (stage 1) 0`!
    let N : IMat := vandermondeMat m (fun i => a (i + 1)) (eval (divDiffPoly f (a 0)))
    let scaledRows (r : Nat) : IMat :=
      fun i j => (if i < r then (a (i + 1) - a 0) else 1) * N i j
    have hscale : ∀ r, r ≤ m + 1 →
        det (m + 1) (scaledRows r) = prodI r (fun i => a (i + 1) - a 0) * det (m + 1) N := by
      intro r hr
      induction r with
      | zero =>
        simp only [prodI, Int.one_mul]
        apply det_congr; intro i _ j _
        simp [scaledRows]
      | succ t iht =>
        have hstep := det_scaleRow (m + 1) (scaledRows t) t (by omega) (a (t + 1) - a 0)
        have heq : det (m + 1) (scaledRows (t + 1)) =
            det (m + 1) (scaleRow (scaledRows t) t (a (t + 1) - a 0)) := by
          apply det_congr; intro i _ j _
          simp only [scaledRows, scaleRow]
          by_cases hit : i = t
          · subst hit
            have h1 : i < i + 1 := by omega
            have h2 : ¬ (i < i) := by omega
            simp [h1, h2]
          · have hiff : (i < t + 1) ↔ (i < t) := by omega
            simp [hit, hiff]
        rw [heq, hstep, iht (by omega)]
        simp only [prodI]
        grind
    have hmatch : det (m + 1) (deleteRow0Col (stage 1) 0) = det (m + 1) (scaledRows (m + 1)) := by
      apply det_congr; intro i hi j hj
      simp only [deleteRow0Col, stage, scaledRows, N, vandermondeMat]
      have hnot0 : ¬ (j < 0) := by omega
      simp only [hnot0, hi, ↓reduceIte]
      by_cases hjm : j < m
      · have hjm1 : j + 1 < m + 1 := by omega
        have hj1 : 1 ≤ j + 1 := by omega
        simp [hjm, hjm1, hj1]
      · have hjm1 : ¬ (j + 1 < m + 1) := by omega
        simp only [hjm, hjm1, ↓reduceIte]
        exact eval_divDiffPoly f (a 0) (a (i + 1))
    rw [hdet2, hrow0, hmatch, hscale (m + 1) (Nat.le_refl _), ih]
    simp only [vandermondeProd, divDiff]
    grind

/-- Theorem I.4B (Universal Arbitrary-Prime Tree-Vandermonde Exact Factorization & Valuation):
    For EVERY prime `p`, Artin-Schreier parameters `p ∤ a0, c`, valid tree `T`, and nodes `a_0..a_p`,
    `det M_p(a; D_T) = V(a) * p^{W_p(T)} * K` with `p ∤ K`. -/
theorem artinSchreier_tree_vandermonde_exact {p : Nat} (hp : IsPrime p)
    {a0 c : Int} (hnc : ¬ ((p : Int) ∣ c))
    (T : DiffTree) (hV : ValidTree p T) (a : Nat → Int) :
    ∃ K : Int, ¬ ((p : Int) ∣ K) ∧
      det (p + 1) (vandermondeMat p a (eval (treePoly p a0 c T))) =
        vandermondeProd p a * (p : Int) ^ (treeWeight T) * K := by
  rcases tree_shape_invariance hp a0 c T hV with ⟨Q, hQ⟩
  let Bp := artinSchreierPoly p a0 c
  let rhsPoly := scalePoly ((p : Int) ^ (treeWeight T))
    (addPoly (scalePoly (treeUnit c T) Bp) (scalePoly (p : Int) Q))
  have hdet_eq : det (p + 1) (vandermondeMat p a (eval (treePoly p a0 c T))) =
      det (p + 1) (vandermondeMat p a (eval rhsPoly)) := by
    apply det_congr; intro i _ j _
    simp only [vandermondeMat]
    by_cases hjp : j < p
    · simp [hjp]
    · simp only [hjp, ↓reduceIte]
      rw [hQ (a i)]
      simp only [rhsPoly, Bp, eval_scale, eval_add]
  rw [hdet_eq, vandermonde_divDiff_identity p a rhsPoly]
  simp only [rhsPoly, divDiff_scale, divDiff_add]
  rw [divDiff_artinSchreier hp.1 a0 c a]
  let K : Int := treeUnit c T * (-c) + (p : Int) * divDiff p a Q
  refine ⟨K, ?_, by grind⟩
  intro hd
  have h1 : (p : Int) ∣ (treeUnit c T * (-c)) := by
    rcases hd with ⟨m, hm⟩
    refine ⟨m - divDiff p a Q, ?_⟩
    grind
  have hnc' : ¬ ((p : Int) ∣ (-c)) := by
    intro ⟨m, hm⟩; exact hnc ⟨-m, by grind⟩
  exact prime_not_dvd_mul hp (treeUnit_not_dvd hp hnc hV) hnc' h1

/-- Exact `p`-adic valuation statement for `(p+1) × (p+1)` tree-Vandermonde determinants. -/
theorem artinSchreier_tree_vandermonde_val {p vV : Nat} (hp : IsPrime p)
    {a0 c : Int} (hnc : ¬ ((p : Int) ∣ c))
    (T : DiffTree) (hV : ValidTree p T) (a : Nat → Int)
    (hVval : pValDiv p vV (vandermondeProd p a)) :
    pValDiv p (treeWeight T + vV)
      (det (p + 1) (vandermondeMat p a (eval (treePoly p a0 c T)))) := by
  rcases artinSchreier_tree_vandermonde_exact hp hnc T hV a with ⟨K, hK, heq⟩
  rw [heq]
  have hKval : pValDiv p (treeWeight T) ((p : Int) ^ (treeWeight T) * K) :=
    (pValDiv_iff_unit hp).mpr ⟨K, rfl, hK⟩
  have hprod := pValDiv_mul hp hKval hVval
  have hcomm : (p : Int) ^ treeWeight T * K * vandermondeProd p a =
      vandermondeProd p a * (p : Int) ^ treeWeight T * K := by grind
  rwa [hcomm] at hprod

/-- Theorem I.4C (Exact Orbit Gap & Orbit Vandermonde Valuation):
    Along any orbit `x_{k+1} = F_*(x_k)` with depth `r_* ≥ r0(p)` and `k_0 < ... < k_p`,
    every orbit gap satisfies `x_{k_j} - x_{k_i} = p^{r_* + v_p(k_j - k_i)} * u_{ij}` with `p ∤ u_{ij}`,
    fixing `v_p(det M_p(x_{k_0}, ..., x_{k_p}; D_T)) = W_p(T) + r_* C(p+1, 2) + v_p(V(k))`. -/
theorem orbit_gap_exact {p r : Nat} (hp : IsPrime p) (hr : r0 p ≤ r)
    {a0 c : Int} (ha0 : ¬ ((p : Int) ∣ a0)) (P : Poly)
    (x0 : Int) (i m e : Nat) :
    let F := leafStepPoly p a0 c r P
    ∃ u : Int, ¬ ((p : Int) ∣ u) ∧
      (¬ ((p : Int) ∣ (m : Int)) →
        eval (iterPoly F (i + m * p ^ e)) x0 - eval (iterPoly F i) x0 =
          (p : Int) ^ (r + e) * u) := by
  intro F
  let H := addPoly (artinSchreierPoly p a0 c) (scalePoly (p : Int) P)
  rcases iterPoly_exact_form hp hr H m e with ⟨Q, hQ⟩
  let xi := eval (iterPoly F i) x0
  by_cases hm : (p : Int) ∣ (m : Int)
  · exact ⟨1, prime_not_dvd_one hp, fun hnm => absurd hm hnm⟩
  · let u : Int := (m : Int) * eval (artinSchreierPoly p a0 c) xi +
        (p : Int) * ((m : Int) * eval P xi + eval Q xi)
    refine ⟨u, ?_, ?_⟩
    · intro hd
      have h1 : (p : Int) ∣ ((m : Int) * eval (artinSchreierPoly p a0 c) xi) := by
        rcases hd with ⟨q, hq⟩
        refine ⟨q - ((m : Int) * eval P xi + eval Q xi), ?_⟩
        grind
      exact prime_not_dvd_mul hp hm (artinSchreier_not_dvd hp ha0 xi) h1
    · intro _
      have hadd : i + m * p ^ e = m * p ^ e + i := Nat.add_comm i _
      rw [hadd, eval_iterPoly_add F (m * p ^ e) i x0]
      change eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ r) H)) (m * p ^ e)) xi - xi = _
      rw [hQ xi]
      simp only [H, eval_add, eval_scale, u]
      grind

theorem orbit_vandermonde_val {p r vK : Nat} (hp : IsPrime p) (hr : r0 p ≤ r)
    {a0 c : Int} (ha0 : ¬ ((p : Int) ∣ a0)) (hnc : ¬ ((p : Int) ∣ c))
    (P : Poly) (T : DiffTree) (hV : ValidTree p T)
    (x0 : Int) (k : Nat → Nat)
    (hmono : ∀ i j, i < j → j ≤ p → k i < k j)
    (hkval : pValDiv p vK (vandermondeProd p (fun i => (k i : Int)))) :
    let F := leafStepPoly p a0 c r P
    pValDiv p (treeWeight T + r * choose2 (p + 1) + vK)
      (det (p + 1) (vandermondeMat p (fun i => eval (iterPoly F (k i)) x0)
        (eval (treePoly p a0 c T)))) := by
  intro F
  -- First prove every positive integer `d > 0` factors as `m * p^e` with `p ∤ m`
  have hfactor : ∀ d : Nat, 0 < d → ∃ m e : Nat, d = m * p ^ e ∧ ¬ ((p : Int) ∣ (m : Int)) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨q, hq⟩
        have hqpos : 0 < q := by
          cases q with | zero => simp at hq; omega | succ _ => exact Nat.succ_pos _
        have hqlt : q < d := by
          have hp2 := hp.1
          have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
          omega
        rcases ih q hqlt hqpos with ⟨m, e, hme, hnm⟩
        refine ⟨m, e + 1, ?_, hnm⟩
        rw [hq, hme, Nat.pow_succ]
        grind
      · refine ⟨d, 0, by simp, fun h => hpd (dvd_nat_of_int_dvd_nat h)⟩
  -- For any `a < b`, `x_b - x_a` has `p`-adic valuation `r + v_p(b - a)`, i.e.
  -- `∃ u, p ∤ u ∧ (x_b - x_a) * u1 = p^r * (b - a) * u2`!
  -- Even cleaner: prove for ANY `m ≤ p` and any strictly increasing `k : Nat → Nat`:
  -- `∃ u1 u2, p ∤ u1 ∧ p ∤ u2 ∧ vandermondeProd m (orb ∘ k) * u1 = p^(r * choose2 (m + 1)) * vandermondeProd m k * u2`!
  have hVratio : ∀ m : Nat, ∀ idx : Nat → Nat, (∀ i j, i < j → j ≤ m → idx i < idx j) →
      ∃ u1 u2 : Int, ¬ ((p : Int) ∣ u1) ∧ ¬ ((p : Int) ∣ u2) ∧
        vandermondeProd m (fun i => eval (iterPoly F (idx i)) x0) * u1 =
          (p : Int) ^ (r * choose2 (m + 1)) * vandermondeProd m (fun i => (idx i : Int)) * u2 := by
    intro m
    induction m with
    | zero =>
      intro idx _
      exact ⟨1, 1, prime_not_dvd_one hp, prime_not_dvd_one hp, by simp [vandermondeProd, choose2]⟩
    | succ m ihm =>
      intro idx hinc
      rcases ihm (fun i => idx (i + 1)) (fun i j hij hj => hinc (i + 1) (j + 1) (by omega) (by omega))
        with ⟨v1, v2, hv1, hv2, hvEq⟩
      -- Product over `i = 0..m` of `(x_{idx(i+1)} - x_{idx 0})` vs `p^r * (idx(i+1) - idx 0)`
      have hrow : ∀ t : Nat, t ≤ m + 1 →
          ∃ w1 w2 : Int, ¬ ((p : Int) ∣ w1) ∧ ¬ ((p : Int) ∣ w2) ∧
            prodI t (fun i => eval (iterPoly F (idx (i + 1))) x0 - eval (iterPoly F (idx 0)) x0) * w1 =
              (p : Int) ^ (r * t) * prodI t (fun i => (idx (i + 1) : Int) - (idx 0 : Int)) * w2 := by
        intro t ht
        induction t with
        | zero =>
          exact ⟨1, 1, prime_not_dvd_one hp, prime_not_dvd_one hp, by simp [prodI]⟩
        | succ t iht =>
          rcases iht (by omega) with ⟨a1, a2, ha1, ha2, haEq⟩
          have hlt : idx 0 < idx (t + 1) := hinc 0 (t + 1) (Nat.succ_pos t) (by omega)
          rcases hfactor (idx (t + 1) - idx 0) (by omega) with ⟨mi, ei, hdei, hnm⟩
          rcases orbit_gap_exact hp hr ha0 P x0 (idx 0) mi ei with ⟨ui, hui, hgap⟩
          have hidx_eq : idx 0 + mi * p ^ ei = idx (t + 1) := by omega
          have hgap' := hgap hnm
          rw [hidx_eq] at hgap'
          have hdiff : (idx (t + 1) : Int) - (idx 0 : Int) = (mi : Int) * (p : Int) ^ ei := by
            have : idx (t + 1) - idx 0 = mi * p ^ ei := hdei
            have h1 : ((idx (t + 1) - idx 0 : Nat) : Int) = (idx (t + 1) : Int) - (idx 0 : Int) := by omega
            rw [← h1, this]
            simp
          refine ⟨a1 * (mi : Int), a2 * ui, prime_not_dvd_mul hp ha1 hnm, prime_not_dvd_mul hp ha2 hui, ?_⟩
          simp only [prodI]
          rw [hgap', hdiff]
          have hpow1 : (p : Int) ^ (r * (t + 1)) = (p : Int) ^ (r * t) * (p : Int) ^ r := by
            rw [Nat.mul_succ, Int.pow_add]
          have hpow2 : (p : Int) ^ (r + ei) = (p : Int) ^ r * (p : Int) ^ ei := Int.pow_add _ _ _
          rw [hpow1, hpow2]
          grind
      rcases hrow (m + 1) (Nat.le_refl _) with ⟨w1, w2, hw1, hw2, hwEq⟩
      refine ⟨w1 * v1, w2 * v2, prime_not_dvd_mul hp hw1 hv1, prime_not_dvd_mul hp hw2 hv2, ?_⟩
      simp only [vandermondeProd]
      have hch : r * choose2 (m + 2) = r * (m + 1) + r * choose2 (m + 1) := by
        rw [choose2_succ (m + 1), Nat.mul_add, Nat.add_comm]
      rw [hch, Int.pow_add]
      grind
  rcases hVratio p k hmono with ⟨u1, u2, hu1, hu2, hVeq⟩
  -- Deduce `pValDiv p (r * choose2 (p + 1) + vK)` for the orbit Vandermonde product
  have hOrbVal : pValDiv p (r * choose2 (p + 1) + vK)
      (vandermondeProd p (fun i => eval (iterPoly F (k i)) x0)) := by
    rw [pValDiv_iff_unit hp] at hkval ⊢
    rcases hkval with ⟨v, hv, hnv⟩
    -- `V_orb * u1 = p^(r*C + vK) * (v * u2)`
    have hmul : vandermondeProd p (fun i => eval (iterPoly F (k i)) x0) * u1 =
        (p : Int) ^ (r * choose2 (p + 1) + vK) * (v * u2) := by
      rw [hVeq, hv, Int.pow_add]
      grind
    have hdiv_all : ∀ s : Nat, ∀ X : Int, (p : Int) ^ s ∣ (X * u1) → (p : Int) ^ s ∣ X := by
      intro s
      induction s with
      | zero => intro X _; exact ⟨X, by simp⟩
      | succ s ihs =>
        intro X ⟨q, hq⟩
        have h1 : (p : Int) ∣ (X * u1) := ⟨(p : Int) ^ s * q, by rw [hq, Int.pow_succ]; grind⟩
        rcases prime_dvd_mul_int hp h1 with ⟨X', hX'⟩ | hbad
        · have hsub : (p : Int) ^ s ∣ (X' * u1) := by
            refine ⟨q, ?_⟩
            have hcancel : (p : Int) * (X' * u1) = (p : Int) * ((p : Int) ^ s * q) := by
              rw [Int.pow_succ] at hq
              grind
            exact Int.eq_of_mul_eq_mul_left (by have := prime_pos hp; omega) hcancel
          rcases ihs X' hsub with ⟨q', hq'⟩
          refine ⟨q', ?_⟩
          rw [hX', hq', Int.pow_succ]
          grind
        · exact absurd hbad hu1
    rcases hdiv_all (r * choose2 (p + 1) + vK)
        (vandermondeProd p (fun i => eval (iterPoly F (k i)) x0))
        ⟨v * u2, hmul⟩ with ⟨u, hu⟩
    refine ⟨u, hu, ?_⟩
    intro hpu
    have heq2 : u * u1 = v * u2 := by
      apply pow_cancel_dvd (prime_pos hp)
      rw [← hmul, hu]
      grind
    have hbad : (p : Int) ∣ (v * u2) := by
      rw [← heq2]
      rcases hpu with ⟨q, hq⟩
      exact ⟨q * u1, by rw [hq]; grind⟩
    exact prime_not_dvd_mul hp hnv hu2 hbad
  have hfinal := artinSchreier_tree_vandermonde_val (a0 := a0) hp hnc T hV
    (fun i => eval (iterPoly F (k i)) x0) hOrbVal
  have hassoc : treeWeight T + (r * choose2 (p + 1) + vK) =
      treeWeight T + r * choose2 (p + 1) + vK := by omega
  rwa [hassoc] at hfinal

/-! ## Section 6: Exact Coset p-Adic Hensel Isometry, Constructive Unique Lifting & Sharp Controls -/

theorem sum_pow_mod_prime {p : Nat} (hp : 1 ≤ p) (x y u : Int)
    (hx : (p : Int) ∣ (x - u)) (hy : (p : Int) ∣ (y - u)) :
    ∃ q : Int, x ^ p - y ^ p = (x - y) * ((p : Int) * q) := by
  -- Use `x^p - y^p = (x - y) * ∑_{j=0}^{p-1} x^j y^{p-1-j}` and each term `≡ u^{p-1} (mod p)`
  have hgeom : ∀ n : Nat, x ^ n - y ^ n = (x - y) * sumI n (fun j => x ^ j * y ^ (n - 1 - j)) := by
    intro n
    induction n with
    | zero => simp [sumI]
    | succ n ihn =>
      simp only [sumI, Nat.add_sub_cancel, Nat.sub_self, Int.pow_zero, Int.mul_one]
      have hshift : sumI n (fun j => x ^ j * y ^ (n - j)) =
          y * sumI n (fun j => x ^ j * y ^ (n - 1 - j)) := by
        rw [← sumI_mul_left]
        apply sumI_congr; intro j hj
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, Int.pow_succ]
        grind
      rw [hshift, Int.pow_succ, Int.pow_succ]
      grind
  have hterm : ∀ k : Nat, ∀ t : Int, (p : Int) ∣ (t - u) → (p : Int) ∣ (t ^ k - u ^ k) := by
    intro k t ht
    rcases ht with ⟨d, hd⟩
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ihk =>
      rcases ihk with ⟨q, hq⟩
      refine ⟨t * q + d * u ^ k, ?_⟩
      rw [Int.pow_succ, Int.pow_succ]
      grind
  have hsum_mod' : ∀ m : Nat, m ≤ p →
      (p : Int) ∣ (sumI m (fun j => x ^ j * y ^ (p - 1 - j)) - (m : Int) * u ^ (p - 1)) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, by simp [sumI]⟩
    | succ m ihm =>
      rcases ihm (by omega) with ⟨q1, hq1⟩
      rcases hterm m x hx with ⟨qx, hqx⟩
      rcases hterm (p - 1 - m) y hy with ⟨qy, hqy⟩
      have hupow : u ^ m * u ^ (p - 1 - m) = u ^ (p - 1) := by
        rw [← Int.pow_add]
        have : m + (p - 1 - m) = p - 1 := by omega
        rw [this]
      refine ⟨q1 + qx * y ^ (p - 1 - m) + u ^ m * qy, ?_⟩
      simp only [sumI, Int.natCast_succ]
      grind
  rcases hsum_mod' p (Nat.le_refl p) with ⟨q, hq⟩
  refine ⟨q + u ^ (p - 1), ?_⟩
  rw [hgeom p]
  grind

/-- Theorem I.5A (Universal Coset `p`-Adic Shifted Isometry):
    On every coset `u + pℤ`, `H_{T,u}(z) := D_T(u + pz)` satisfies
    `H_{T,u}(z) - H_{T,u}(w) = p^{W_p(T) + 1} (z - w) * K` with `p ∤ K`. -/
theorem tree_coset_isometry {p : Nat} (hp : IsPrime p)
    {a0 c : Int} (hnc : ¬ ((p : Int) ∣ c))
    (T : DiffTree) (hV : ValidTree p T) (u z w : Int) :
    ∃ K : Int, ¬ ((p : Int) ∣ K) ∧
      eval (treePoly p a0 c T) (u + (p : Int) * z) -
      eval (treePoly p a0 c T) (u + (p : Int) * w) =
        (p : Int) ^ (treeWeight T + 1) * (z - w) * K := by
  rcases tree_shape_invariance hp a0 c T hV with ⟨Q, hQ⟩
  let x := u + (p : Int) * z
  let y := u + (p : Int) * w
  have hx : (p : Int) ∣ (x - u) := ⟨z, by simp only [x]; omega⟩
  have hy : (p : Int) ∣ (y - u) := ⟨w, by simp only [y]; omega⟩
  rcases sum_pow_mod_prime (by have := hp.1; omega) x y u hx hy with ⟨qpow, hqpow⟩
  have hQdiff := eval_divDiffPoly Q y x
  let K : Int := c * treeUnit c T + (p : Int) * (eval (divDiffPoly Q y) x - c * treeUnit c T * qpow)
  refine ⟨K, ?_, ?_⟩
  · intro hd
    have h1 : (p : Int) ∣ (c * treeUnit c T) := by
      rcases hd with ⟨m, hm⟩
      refine ⟨m - (eval (divDiffPoly Q y) x - c * treeUnit c T * qpow), ?_⟩
      grind
    exact prime_not_dvd_mul hp hnc (treeUnit_not_dvd hp hnc hV) h1
  · rw [hQ x, hQ y, eval_artinSchreier, eval_artinSchreier]
    have hxy : x - y = (p : Int) * (z - w) := by simp only [x, y]; grind
    rw [Int.pow_succ]
    grind

theorem tree_coset_isometry_val {p e : Nat} (hp : IsPrime p)
    {a0 c : Int} (hnc : ¬ ((p : Int) ∣ c))
    (T : DiffTree) (hV : ValidTree p T) (u z w : Int)
    (hzw : pValDiv p e (z - w)) :
    pValDiv p (treeWeight T + 1 + e)
      (eval (treePoly p a0 c T) (u + (p : Int) * z) -
       eval (treePoly p a0 c T) (u + (p : Int) * w)) := by
  rcases tree_coset_isometry hp hnc T hV u z w with ⟨K, hK, heq⟩
  rw [heq]
  have h1 : pValDiv p (treeWeight T + 1) ((p : Int) ^ (treeWeight T + 1) * K) :=
    (pValDiv_iff_unit hp).mpr ⟨K, rfl, hK⟩
  have h2 := pValDiv_mul hp h1 hzw
  have hcomm : (p : Int) ^ (treeWeight T + 1) * K * (z - w) =
      (p : Int) ^ (treeWeight T + 1) * (z - w) * K := by grind
  rwa [hcomm] at h2

theorem hensel_step_alg (A R IV P QT KI : Int) (h : A * IV = 1 + P * KI) :
    (-R * IV + P * QT) * A + R = P * (QT * A - R * KI) := by
  grind

/-- Theorem I.5B (Constructive Unique Hensel Lifting Mod `p^k` at Precision `p^{W_p(T) + 1 + k}`):
    For every prime `p`, valid tree `T`, basepoint `u`, precision `k`, and compatible target `y`,
    there exists a UNIQUE `z < p^k` lifting `D_T(u + pz) ≡ y (mod p^{W_p(T) + 1 + k})`. -/
theorem tree_hensel_unique_lifting {p : Nat} (hp : IsPrime p)
    {a0 c : Int} (hnc : ¬ ((p : Int) ∣ c))
    (T : DiffTree) (hV : ValidTree p T) (u y : Int) (k : Nat)
    (hcompat : (p : Int) ^ (treeWeight T + 1) ∣ (y - eval (treePoly p a0 c T) u)) :
    (∃ z : Nat, z < p ^ k ∧
      (p : Int) ^ (treeWeight T + 1 + k) ∣
        (eval (treePoly p a0 c T) (u + (p : Int) * (z : Int)) - y)) ∧
    (∀ z1 z2 : Nat, z1 < p ^ k → z2 < p ^ k →
      (p : Int) ^ (treeWeight T + 1 + k) ∣
        (eval (treePoly p a0 c T) (u + (p : Int) * (z1 : Int)) - y) →
      (p : Int) ^ (treeWeight T + 1 + k) ∣
        (eval (treePoly p a0 c T) (u + (p : Int) * (z2 : Int)) - y) →
      z1 = z2) := by
  let D := treePoly p a0 c T
  let W := treeWeight T
  have hunit_nd : ¬ ((p : Int) ∣ (c * treeUnit c T)) :=
    prime_not_dvd_mul hp hnc (treeUnit_not_dvd hp hnc hV)
  rcases mod_inv_of_prime_not_dvd hp hunit_nd with ⟨inv, kinv, hinv⟩
  constructor
  · -- Constructive Hensel induction on `k`
    induction k with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rcases hcompat with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      simp only [Nat.add_zero]
      grind
    | succ k ih =>
      rcases ih with ⟨zk, hzk_lt, ⟨rem, hrem⟩⟩
      -- Choose `t ∈ [0, p)` such that `t * (c * U) + rem ≡ 0 (mod p)`
      let tInt : Int := (-rem * inv) % (p : Int)
      have hppos : (0 : Int) < (p : Int) := by have := prime_pos hp; omega
      have ht_ge : 0 ≤ tInt := Int.emod_nonneg _ (by omega)
      have ht_lt : tInt < (p : Int) := Int.emod_lt_of_pos _ hppos
      let t : Nat := tInt.natAbs
      have ht_cast : (t : Int) = tInt := by omega
      have ht_ltN : t < p := by omega
      let znext : Nat := zk + t * p ^ k
      have hznext_lt : znext < p ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        have h1 : t * p ^ k + p ^ k = (t + 1) * p ^ k := by rw [Nat.succ_mul]
        have h2 : (t + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) (by omega)
        omega
      -- Use exact coset isometry between `znext` and `zk`
      rcases tree_shape_invariance hp a0 c T hV with ⟨Q, hQ⟩
      let x1 := u + (p : Int) * (znext : Int)
      let x0 := u + (p : Int) * (zk : Int)
      have hx1 : (p : Int) ∣ (x1 - u) := ⟨(znext : Int), by simp only [x1]; omega⟩
      have hx0 : (p : Int) ∣ (x0 - u) := ⟨(zk : Int), by simp only [x0]; omega⟩
      rcases sum_pow_mod_prime (by have := hp.1; omega) x1 x0 u hx1 hx0 with ⟨qpow, hqpow⟩
      have hQdiff := eval_divDiffPoly Q x0 x1
      have hstep_diff : eval D x1 - eval D x0 =
          (p : Int) ^ (W + 1 + k) *
            ((t : Int) * (c * treeUnit c T) +
             (p : Int) * ((t : Int) * (eval (divDiffPoly Q x0) x1 - c * treeUnit c T * qpow))) := by
        simp only [D, W]
        rw [hQ x1, hQ x0, eval_artinSchreier, eval_artinSchreier]
        have hdx : x1 - x0 = (p : Int) * ((t : Int) * (p : Int) ^ k) := by
          simp only [x1, x0, znext, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
          grind
        have hpow : (p : Int) ^ (treeWeight T + 1 + k) =
            (p : Int) ^ (treeWeight T) * (p : Int) * (p : Int) ^ k := by
          rw [Int.pow_add, Int.pow_succ]
        rw [hpow]
        grind
      -- Show `p ∣ (t * (c * U) + rem)`
      have ht_mod : (p : Int) ∣ (tInt - (-rem * inv)) := by
        refine ⟨-((-rem * inv) / (p : Int)), ?_⟩
        have hdm := Int.emod_add_mul_ediv (-rem * inv) (p : Int)
        simp only [tInt]
        grind
      rcases ht_mod with ⟨qt, hqt⟩
      have hcancel_mod : (p : Int) ∣ ((t : Int) * (c * treeUnit c T) + rem) := by
        refine ⟨qt * (c * treeUnit c T) - rem * kinv, ?_⟩
        rw [ht_cast]
        have ht_eq : tInt = -rem * inv + (p : Int) * qt := by omega
        have hinv_eq : c * treeUnit c T * inv = 1 + (p : Int) * kinv := by omega
        rw [ht_eq]
        exact hensel_step_alg (c * treeUnit c T) rem inv (p : Int) qt kinv hinv_eq
      rcases hcancel_mod with ⟨qfin, hqfin⟩
      refine ⟨znext, hznext_lt, ?_⟩
      refine ⟨qfin + (t : Int) * (eval (divDiffPoly Q x0) x1 - c * treeUnit c T * qpow), ?_⟩
      have hexp : W + 1 + (k + 1) = (W + 1 + k) + 1 := by omega
      change eval D x1 - y = (p : Int) ^ (W + 1 + (k + 1)) * _
      rw [hexp, Int.pow_succ]
      have hsplit : eval D x1 - y = (eval D x1 - eval D x0) + (eval D x0 - y) := by omega
      have hrem' : eval D x0 - y = (p : Int) ^ (W + 1 + k) * rem := hrem
      rw [hsplit, hstep_diff, hrem']
      let P1 := (p : Int) ^ (W + 1 + k)
      let U1 := (t : Int) * (eval (divDiffPoly Q x0) x1 - c * treeUnit c T * qpow)
      change P1 * ((t : Int) * (c * treeUnit c T) + (p : Int) * U1) + P1 * rem =
        P1 * (p : Int) * (qfin + U1)
      have hcomb : P1 * ((t : Int) * (c * treeUnit c T) + (p : Int) * U1) + P1 * rem =
          P1 * (((t : Int) * (c * treeUnit c T) + rem) + (p : Int) * U1) := by grind
      rw [hcomb, hqfin]
      grind
  · -- Uniqueness via exact coset isometry
    intro z1 z2 hz1 hz2 h1 h2
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    rcases tree_coset_isometry hp hnc T hV u (z1 : Int) (z2 : Int) with ⟨K, hK, hdiff⟩
    have hdvd_k : (p : Int) ^ k ∣ (((z1 : Int) - (z2 : Int)) * K) := by
      refine ⟨q1 - q2, ?_⟩
      apply pow_cancel_dvd (prime_pos hp) (e := treeWeight T + 1)
      have hpow : (p : Int) ^ (treeWeight T + 1 + k) =
          (p : Int) ^ (treeWeight T + 1) * (p : Int) ^ k := Int.pow_add _ _ _
      have hsub : eval (treePoly p a0 c T) (u + (p : Int) * (z1 : Int)) -
          eval (treePoly p a0 c T) (u + (p : Int) * (z2 : Int)) =
          (p : Int) ^ (treeWeight T + 1 + k) * (q1 - q2) := by
        have h1' : eval (treePoly p a0 c T) (u + (p : Int) * (z1 : Int)) - y =
            (p : Int) ^ (treeWeight T + 1 + k) * q1 := hq1
        have h2' : eval (treePoly p a0 c T) (u + (p : Int) * (z2 : Int)) - y =
            (p : Int) ^ (treeWeight T + 1 + k) * q2 := hq2
        grind
      rw [hdiff] at hsub
      rw [hpow] at hsub
      grind
    have hdiv_all : ∀ s : Nat, ∀ X : Int, (p : Int) ^ s ∣ (X * K) → (p : Int) ^ s ∣ X := by
      intro s
      induction s with
      | zero => intro X _; exact ⟨X, by simp⟩
      | succ s ihs =>
        intro X ⟨q, hq⟩
        have hp1 : (p : Int) ∣ (X * K) := ⟨(p : Int) ^ s * q, by rw [hq, Int.pow_succ]; grind⟩
        rcases prime_dvd_mul_int hp hp1 with ⟨X', hX'⟩ | hbad
        · have hsub : (p : Int) ^ s ∣ (X' * K) := by
            refine ⟨q, ?_⟩
            apply Int.eq_of_mul_eq_mul_left (by have := prime_pos hp; omega : (p : Int) ≠ 0)
            rw [Int.pow_succ] at hq
            grind
          rcases ihs X' hsub with ⟨q', hq'⟩
          refine ⟨q', ?_⟩
          rw [hX', hq', Int.pow_succ]; grind
        · exact absurd hbad hK
    rcases hdiv_all k ((z1 : Int) - (z2 : Int)) hdvd_k with ⟨q, hq⟩
    have hpk : ((p ^ k : Nat) : Int) = (p : Int) ^ k := by simp
    rw [← hpk] at hq
    have hq0 : q = 0 := by
      by_cases hgt : 1 ≤ q
      · have hm : ((p ^ k : Nat) : Int) * 1 ≤ ((p ^ k : Nat) : Int) * q :=
          Int.mul_le_mul_of_nonneg_left hgt (by omega)
        omega
      · by_cases hlt : q ≤ -1
        · have hm : ((p ^ k : Nat) : Int) * q ≤ ((p ^ k : Nat) : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left hlt (by omega)
          omega
        · omega
    rw [hq0, Int.mul_zero] at hq
    omega

/-! ## Section 7: Kernel-Verified Sharp Boundary Counterexamples & Phase-Transition Witnesses -/

/-- Sharpness Control 1: At `p = 2`, lowering depth to `r = 1` BREAKS exact valuation!
    `F(x) = x + 2(1 + x - x^2)` gives `det M_2(0, 2, 4; F^{∘ 2} - id) = -1408 = 2^7 * (-11)` (`v_2 = 7 > 2 + 4 = 6`). -/
theorem sharp_p2_depth1_failure :
    let F : Poly := leafStepPoly 2 1 1 1 []
    let D : Poly := subPoly (iterPoly F 2) polyX
    let a : Nat → Int := fun i => 2 * (i : Int)
    det 3 (vandermondeMat 2 a (eval D)) = -1408 ∧
    ((2 : Int) ^ 7 ∣ det 3 (vandermondeMat 2 a (eval D))) := by
  intro F D a
  have hF : ∀ x : Int, eval F x = x + 2 * (1 + x - x * x) := by
    intro x
    simp only [F, leafStepPoly, eval_add, eval_polyX, eval_scale, eval_artinSchreier, eval]
    simp only [Int.pow_succ, Int.pow_zero]
    grind
  have hD : ∀ x : Int, eval D x = eval F (eval F x) - x := by
    intro x
    simp only [D, eval_sub, eval_polyX, eval_iterPoly_succ, eval_iterPoly_zero]
  have hD0 : eval D 0 = 0 := by rw [hD, hF 0, hF]; omega
  have hD2 : eval D 2 = 0 := by rw [hD, hF 2, hF]; omega
  have hD4 : eval D 4 = -704 := by rw [hD, hF 4, hF]; omega
  have hdet : det 3 (vandermondeMat 2 a (eval D)) = -1408 := by
    simp only [det, sumI, signPow, deleteRow0Col, vandermondeMat, a]
    simp only [Int.pow_succ, Int.pow_zero]
    simp only [show (2 : Int) * (0 : Nat) = 0 by omega,
               show (2 : Int) * (1 : Nat) = 2 by omega,
               show (2 : Int) * (2 : Nat) = 4 by omega,
               hD0, hD2, hD4]
    decide
  refine ⟨hdet, ⟨-11, ?_⟩⟩
  rw [hdet]
  decide

/-- Sharpness Control 2: At `p = 3`, depth `r = 1` SUCCEEDS (proving the sharp `p=2` vs `p≥3` jump)!
    `F(x) = x + 3(1 + x - x^3)` iterated `n = 3` gives `4 × 4` determinant with exact `v_3 = 2 + 1 = 3`. -/
theorem sharp_p3_depth1_success :
    let T : DiffTree := .leaf 1 1 1 []
    let a : Nat → Int := fun i => (i : Int)
    pValDiv 3 3 (det 4 (vandermondeMat 3 a (eval (treePoly 3 1 1 T)))) := by
  have hp3 : IsPrime 3 := by
    refine ⟨by omega, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rcases hd with ⟨k, hk⟩; omega
    · exact Or.inr rfl
  have hV : ValidTree 3 (.leaf 1 1 1 []) := by
    refine ⟨by decide, fun ⟨k, hk⟩ => by omega⟩
  have hVval : pValDiv 3 1 (vandermondeProd 3 (fun i => (i : Int))) := by
    constructor
    · exact ⟨4, by decide⟩
    · intro ⟨k, hk⟩
      have hv : vandermondeProd 3 (fun i => (i : Int)) = 12 := by decide
      rw [hv] at hk; omega
  exact artinSchreier_tree_vandermonde_val hp3 (fun ⟨k, hk⟩ => by omega)
    (.leaf 1 1 1 []) hV (fun i => (i : Int)) hVval

/-- Sharpness Control 3: Non-Artin-Schreier polynomial `1 + x + x^3` at `p = 3` has constant derivative `1 mod 3`
    yet vanishes at `x = 1 (mod 3)`, violating orbit non-vanishing. -/
theorem sharp_non_artinSchreier_root_failure :
    let a : Nat → Int := fun j => if j = 0 ∨ j = 1 ∨ j = 3 then 1 else 0
    (3 : Int) ∣ evalCoeffs 3 a 1 := by
  exact ⟨1, by decide⟩

end ArtinSchreierPAdic
