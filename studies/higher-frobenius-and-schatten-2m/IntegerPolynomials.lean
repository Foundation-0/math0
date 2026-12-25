import Init

/-! Integer arithmetic and synthetic division adapted from the Artin–Schreier study (#231). -/

namespace Higher

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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

def polyPowX : Nat → Poly
  | 0 => [1]
  | n + 1 => 0 :: polyPowX n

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
theorem eval_polyPowX (n : Nat) (x : Int) : eval (polyPowX n) x = x ^ n := by
  induction n with
  | zero => simp [polyPowX, eval]
  | succ n ih =>
    simp only [polyPowX, eval, ih, Int.pow_succ]
    grind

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

end Higher
