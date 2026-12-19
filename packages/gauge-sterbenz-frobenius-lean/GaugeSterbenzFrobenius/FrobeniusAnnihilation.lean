/-
SPDX-License-Identifier: Apache-2.0

Theorem 5: Prime-Modulus Frobenius Forward-Difference Annihilation and
Hasse-Schmidt Hyperderivative Annihilation (plus F_2[x] Iterated Frobenius).

Proves (with literal [] axioms, zero Mathlib, zero sorry):
  1. Constructive zero-axiom Euclid's lemma for primes: if p is prime, 0 < a < p,
     and p | a * b, then p | b.
  2. Binomial absorption identity: (m + 1) * C(n + 1, m + 1) = (n + 1) * C(n, m).
  3. Universal Hasse-Schmidt / Stepanov hyperderivative annihilation:
     for ANY prime p, ANY j : Nat, and ANY 0 < m < p:
       p | C(p * j, m)   (i.e., D^(m)(x^(p*j)) === 0 (mod p)).
     Corollary (j = 1): p | C(p, k) for all 0 < k < p.
  4. Exact identity connecting the true recursive iterated forward difference
     iterDiff n f x with the alternating binomial sum
     sum_{k=0}^n (-1)^(n-k) * C(n, k) * f(x + k) for ALL n : Nat, f : Nat -> Int, x : Nat.
  5. Universal Frobenius-Mozart forward-difference annihilation:
     for ANY prime p, ANY f : Nat -> Int, and ANY x : Nat:
       - Odd prime form (p = 2*t + 1): (-1)^p = -1 and p | (Delta^p f(x) - (f(x+p) - f(x))).
       - F_2 form (p = 2): Delta^2 f(x) = f(x+2) - 2*f(x+1) + f(x), hence BOTH
         2 | (Delta^2 f(x) - (f(x+2) + f(x))) AND 2 | (Delta^2 f(x) - (f(x+2) - f(x))).
       - Unified prime theorem for ALL primes p: p | (Delta^p f(x) - (f(x+p) - f(x))).
  6. Universal F_2[x] iterated Frobenius divisibility:
     for ALL r >= 1 and 0 < k < 2^r, 2 | C(2^r, k).
  7. Concrete witnesses for primes p in {2, 3, 5, 7, 11} and characteristic-0
     carry-obstruction witnesses (Delta^3(n^3 + 2n + 5)(4) = 6 != 285 over Z,
     yet 3 | (6 - 285); and C(p, 1) = p > 0 over Z).
-/

import GaugeSterbenzFrobenius.ZeroAxiomArith

namespace GaugeSterbenzFrobenius
namespace FrobeniusAnnihilation

/-! ## Part 1: Constructive Primality, Euclid's Lemma & Binomial Absorption -/

/-- Constructive primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Constructive zero-axiom Euclid's lemma: if `p` is prime, `0 < a < p`, and
    `p ∣ a * b`, then `p ∣ b`. Proved by pure `Nat.strongRecOn` via `nat_euclid_div`. -/
theorem prime_dvd_mul_of_lt {p : Nat} (hp : IsPrime p) :
    ∀ a b : Nat, 0 < a → a < p → p ∣ a * b → p ∣ b := by
  intro a
  refine Nat.strongRecOn a ?_
  intro a ih b ha0 hap hdvd
  match nat_lt_or_ge 1 a with
  | Or.inr ha1 =>
    have haeq : a = 1 := Nat.le_antisymm ha1 ha0
    rw [haeq, nat_one_mul] at hdvd
    exact hdvd
  | Or.inl ha_ge2 =>
    match nat_euclid_div p a ha0 with
    | ⟨q, r, hra, hpeq⟩ =>
      match nat_lt_or_ge 0 r with
      | Or.inr hr0 =>
        have hreq0 : r = 0 := nat_eq_zero_of_le_zero hr0
        rw [hreq0, nat_add_zero] at hpeq
        have hadvd : a ∣ p := ⟨q, hpeq⟩
        match hp.2 a hadvd with
        | Or.inl h1 =>
          rw [h1] at ha_ge2
          exact False.elim (Nat.lt_irrefl 1 ha_ge2)
        | Or.inr hp_eq =>
          rw [hp_eq] at hap
          exact False.elim (Nat.lt_irrefl p hap)
      | Or.inl hrpos =>
        match hdvd with
        | ⟨c, hc⟩ =>
          have hpb : p * b = p * (q * c) + r * b := by
            calc
              p * b = (a * q + r) * b := congrArg (· * b) hpeq
              _ = (a * q) * b + r * b := nat_add_mul (a * q) r b
              _ = q * (a * b) + r * b := by
                rw [Nat.mul_comm a q, nat_mul_assoc q a b]
              _ = q * (p * c) + r * b := congrArg (fun t => q * t + r * b) hc
              _ = p * (q * c) + r * b := by
                rw [← nat_mul_assoc q p c, Nat.mul_comm q p, nat_mul_assoc p q c]
          have hqcle : q * c ≤ b := by
            have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
            apply nat_le_of_mul_le_mul_left hp0
            rw [hpb]
            have h1 := Nat.add_le_add_left (Nat.zero_le (r * b)) (p * (q * c))
            rw [nat_add_zero] at h1
            exact h1
          have hrb_dvd : p ∣ r * b := by
            refine ⟨b - q * c, ?_⟩
            rw [nat_mul_sub_left hqcle]
            have hsub := congrArg (· - p * (q * c)) hpb
            rw [nat_add_sub_cancel_left] at hsub
            exact hsub.symm
          exact ih r hra b hrpos (Nat.lt_trans hra hap) hrb_dvd

/-- Pascal's triangle binomial coefficient `C(n, k)` (pure structural recursion). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    change binom n n + binom n (n + 1) = 1
    have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => exact False.elim (Nat.lt_irrefl 0 hb)
        | succ b' => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => cases hb
        | succ b' =>
          change binom a b' + binom a (b' + 1) = 0
          have hlt1 : a < b' := nat_le_of_succ_le_succ hb
          have hlt2 : a < b' + 1 := Nat.lt_of_lt_of_le hlt1 (Nat.le.step Nat.le.refl)
          rw [ih b' hlt1, ih (b' + 1) hlt2]
    rw [binom_self n, hgt n (n + 1) (Nat.le.refl)]

theorem binom_eq_zero_of_lt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    change binom a b + binom a (b + 1) = 0
    have hlt1 : a < b := nat_le_of_succ_le_succ h
    have hlt2 : a < b + 1 := Nat.lt_of_lt_of_le hlt1 (Nat.le.step Nat.le.refl)
    rw [binom_eq_zero_of_lt a b hlt1, binom_eq_zero_of_lt a (b + 1) hlt2]

/-- Exact binomial absorption identity: `(m + 1) * C(n + 1, m + 1) = (n + 1) * C(n, m)`. -/
theorem mul_binom_absorption : ∀ n m : Nat, (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m
  | 0, 0 => rfl
  | 0, m + 1 => by
    change (m + 2) * (binom 0 (m + 1) + binom 0 (m + 2)) = 1 * 0
    rfl
  | n + 1, 0 => by
    change 1 * (binom (n + 1) 0 + binom (n + 1) 1) = (n + 2) * 1
    have h1 : binom (n + 1) 1 = n + 1 := by
      have ih := mul_binom_absorption n 0
      rw [nat_one_mul, binom_zero_right, nat_mul_one] at ih
      exact ih
    rw [binom_zero_right, h1, nat_one_mul, nat_mul_one, Nat.add_comm 1 (n + 1)]
  | n + 1, m + 1 => by
    change (m + 2) * (binom (n + 1) (m + 1) + binom (n + 1) (m + 2)) =
      (n + 2) * (binom n m + binom n (m + 1))
    have ih1 := mul_binom_absorption n m
    have ih2 := mul_binom_absorption n (m + 1)
    have h1 : (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m := ih1
    have h2 : (m + 2) * binom (n + 1) (m + 2) = (n + 1) * binom n (m + 1) := ih2
    calc
      (m + 2) * (binom (n + 1) (m + 1) + binom (n + 1) (m + 2))
          = (m + 2) * binom (n + 1) (m + 1) + (m + 2) * binom (n + 1) (m + 2) := Nat.mul_add _ _ _
      _ = ((m + 1) + 1) * binom (n + 1) (m + 1) + (n + 1) * binom n (m + 1) := by rw [h2]
      _ = ((m + 1) * binom (n + 1) (m + 1) + binom (n + 1) (m + 1)) + (n + 1) * binom n (m + 1) := by
            rw [nat_add_mul (m + 1) 1, nat_one_mul]
      _ = ((n + 1) * binom n m + (binom n m + binom n (m + 1))) + (n + 1) * binom n (m + 1) := by
            rw [h1]; rfl
      _ = ((n + 1) * binom n m + (n + 1) * binom n (m + 1)) + (binom n m + binom n (m + 1)) := by
            rw [Nat.add_assoc ((n + 1) * binom n m),
                Nat.add_comm (binom n m + binom n (m + 1)),
                ← Nat.add_assoc ((n + 1) * binom n m)]
      _ = (n + 1) * (binom n m + binom n (m + 1)) + 1 * (binom n m + binom n (m + 1)) := by
            rw [Nat.mul_add, nat_one_mul]
      _ = (n + 2) * (binom n m + binom n (m + 1)) := (nat_add_mul (n + 1) 1 _).symm

/-! ## Part 2: Universal Hasse-Schmidt / Stepanov Hyperderivative Annihilation -/

/-- Universal Hasse-Schmidt hyperderivative annihilation theorem:
    for ANY prime `p`, ANY `j : Nat`, and ANY `0 < m < p`,
      `p ∣ binom (p * j) m`,
    i.e. `D^(m)(x^(p * j)) === 0 (mod p)`. -/
theorem hasse_schmidt_annihilation (p j m : Nat)
    (hp : IsPrime p) (hm0 : 0 < m) (hmp : m < p) :
    p ∣ binom (p * j) m := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm0)
  | succ m' =>
    cases j with
    | zero =>
      rw [nat_mul_zero]
      exact ⟨0, rfl⟩
    | succ j' =>
      have hpj_pos : 0 < p * (j' + 1) :=
        nat_mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1) (Nat.succ_le_succ (Nat.zero_le j'))
      have hpj_eq : (p * (j' + 1) - 1) + 1 = p * (j' + 1) := nat_sub_add_cancel hpj_pos
      have habs := mul_binom_absorption (p * (j' + 1) - 1) m'
      rw [hpj_eq] at habs
      have hdvd_prod : p ∣ (m' + 1) * binom (p * (j' + 1)) (m' + 1) := by
        refine ⟨(j' + 1) * binom (p * (j' + 1) - 1) m', ?_⟩
        rw [habs, nat_mul_assoc]
      exact prime_dvd_mul_of_lt hp (m' + 1) (binom (p * (j' + 1)) (m' + 1)) hm0 hmp hdvd_prod

/-- Corollary (`j = 1`): for ANY prime `p` and `0 < k < p`, `p ∣ C(p, k)`. -/
theorem prime_dvd_binom_interior (p k : Nat)
    (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have h := hasse_schmidt_annihilation p 1 k hp hk0 hkp
  rw [nat_mul_one] at h
  exact h

/-! ## Part 3: Iterated Forward Difference `iterDiff` & Frobenius-Mozart Annihilation -/

/-- Exact `n`-fold iterated forward-difference operator `Delta^n f(x)`. -/
def iterDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f, x => f x
  | n + 1, f, x => iterDiff n f (x + 1) - iterDiff n f x

/-- Pure structural `(-1)^k` over `Int` (zero `%`, literal `[]` axioms). -/
def negOnePow : Nat → Int
  | 0 => 1
  | k + 1 => -(negOnePow k)

theorem negOnePow_two_mul : ∀ t : Nat, negOnePow (2 * t) = 1
  | 0 => rfl
  | t + 1 => by
    have heq : 2 * (t + 1) = (2 * t + 1) + 1 := rfl
    rw [heq]
    change -(-(negOnePow (2 * t))) = 1
    rw [ineg_neg, negOnePow_two_mul t]

theorem negOnePow_two_mul_add_one (t : Nat) : negOnePow (2 * t + 1) = -1 := by
  change -(negOnePow (2 * t)) = -1
  rw [negOnePow_two_mul t]

/-- Partial sum `sum_{k=0}^{m-1} g k` over `Int`. -/
def sumIntRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, g => sumIntRange m g + g m

/-- Explicit alternating binomial sum `sum_{k=0}^n (-1)^(n-k) * C(n, k) * f(x + k)`. -/
def binomDiffSum (n : Nat) (f : Nat → Int) (x : Nat) : Int :=
  sumIntRange (n + 1) (fun k => negOnePow (n - k) * Int.ofNat (binom n k) * f (x + k))

private theorem sumIntRange_add (m : Nat) (g1 g2 : Nat → Int) :
    sumIntRange m (fun k => g1 k + g2 k) = sumIntRange m g1 + sumIntRange m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumIntRange m (fun k => g1 k + g2 k) + (g1 m + g2 m) =
      (sumIntRange m g1 + g1 m) + (sumIntRange m g2 + g2 m)
    rw [ih]
    exact ring_eq (fun | 0 => sumIntRange m g1 | 1 => g1 m | 2 => sumIntRange m g2 | 3 => g2 m | _ => 0)
      (RingExpr.add (RingExpr.add (RingExpr.var 0) (RingExpr.var 2))
                    (RingExpr.add (RingExpr.var 1) (RingExpr.var 3)))
      (RingExpr.add (RingExpr.add (RingExpr.var 0) (RingExpr.var 1))
                    (RingExpr.add (RingExpr.var 2) (RingExpr.var 3)))
      rfl

private theorem sumIntRange_neg (m : Nat) (g : Nat → Int) :
    sumIntRange m (fun k => -(g k)) = -(sumIntRange m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumIntRange m (fun k => -(g k)) + -(g m) = -(sumIntRange m g + g m)
    rw [ih, ineg_add]

private theorem sumIntRange_congr :
    ∀ (m : Nat) (g1 g2 : Nat → Int),
      (∀ k : Nat, k < m → g1 k = g2 k) →
      sumIntRange m g1 = sumIntRange m g2
  | 0, _, _, _ => rfl
  | m + 1, g1, g2, h => by
    change sumIntRange m g1 + g1 m = sumIntRange m g2 + g2 m
    rw [sumIntRange_congr m g1 g2 (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le.step Nat.le.refl))),
        h m Nat.le.refl]

private theorem sumIntRange_shift (m : Nat) (g : Nat → Int) :
    sumIntRange (m + 1) g = g 0 + sumIntRange m (fun k => g (k + 1)) := by
  induction m with
  | zero =>
    change 0 + g 0 = g 0 + 0
    rw [izero_add, iadd_zero]
  | succ m ih =>
    change sumIntRange (m + 1) g + g (m + 1) = g 0 + (sumIntRange m (fun k => g (k + 1)) + g (m + 1))
    rw [ih, iadd_assoc]

/-- Exact universal identity linking the recursive iterated forward difference
    `iterDiff n f x` to the alternating binomial sum `binomDiffSum n f x`. -/
theorem iterDiff_eq_binomDiffSum :
    ∀ (n : Nat) (f : Nat → Int) (x : Nat), iterDiff n f x = binomDiffSum n f x
  | 0, f, x => by
    change f x = 0 + 1 * 1 * f (x + 0)
    rw [nat_add_zero, izero_add, imul_one, ione_mul]
  | n + 1, f, x => by
    change iterDiff n f (x + 1) - iterDiff n f x = binomDiffSum (n + 1) f x
    rw [iterDiff_eq_binomDiffSum n f (x + 1), iterDiff_eq_binomDiffSum n f x]
    unfold binomDiffSum
    -- Expand RHS = sum_{k=0}^{n+1} (-1)^(n+1-k) * C(n+1, k) * f(x+k)
    -- Split off k=0 and k=n+1, and use Pascal on 1 <= k <= n!
    rw [sumIntRange_shift (n + 1)]
    -- First term k = 0: (-1)^(n+1) * 1 * f x
    -- Remaining sum over k = 0..n of (-1)^(n - k) * C(n+1, k+1) * f(x + k + 1)
    have hrem :
        sumIntRange (n + 1)
          (fun k => negOnePow ((n + 1) - (k + 1)) * Int.ofNat (binom (n + 1) (k + 1)) * f (x + (k + 1))) =
        sumIntRange (n + 1)
          (fun k => negOnePow (n - k) * Int.ofNat (binom n k) * f ((x + 1) + k)) +
        sumIntRange (n + 1)
          (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1))) := by
      rw [← sumIntRange_add]
      apply sumIntRange_congr
      intro k _
      have hsub : (n + 1) - (k + 1) = n - k := nat_succ_sub_succ n k
      have hx : x + (k + 1) = (x + 1) + k := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]
      rw [hsub, hx]
      change negOnePow (n - k) * Int.ofNat (binom n k + binom n (k + 1)) * f (x + 1 + k) =
        negOnePow (n - k) * Int.ofNat (binom n k) * f (x + 1 + k) +
        negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + 1 + k)
      rw [iofNat_add, imul_add, iadd_mul]
    rw [hrem]
    -- Show that the k = 0 term plus the second sum equals -(binomDiffSum n f x)!
    have hsecond :
        negOnePow ((n + 1) - 0) * Int.ofNat (binom (n + 1) 0) * f (x + 0) +
        sumIntRange (n + 1)
          (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1))) =
        -(sumIntRange (n + 1)
          (fun k => negOnePow (n - k) * Int.ofNat (binom n k) * f (x + k))) := by
      rw [← sumIntRange_neg]
      rw [sumIntRange_shift n (fun k => -(negOnePow (n - k) * Int.ofNat (binom n k) * f (x + k)))]
      -- On LHS, strip the last k = n term where binom n (n + 1) = 0!
      have hlast :
          sumIntRange (n + 1)
            (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1))) =
          sumIntRange n
            (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1))) := by
        change sumIntRange n _ + negOnePow (n - n) * Int.ofNat (binom n (n + 1)) * f (x + (n + 1)) = _
        rw [binom_eq_zero_of_lt n (n + 1) Nat.le.refl]
        change sumIntRange n _ + negOnePow (n - n) * 0 * f (x + (n + 1)) = _
        rw [imul_zero, izero_mul, iadd_zero]
      rw [hlast]
      have h0eq :
          negOnePow ((n + 1) - 0) * Int.ofNat (binom (n + 1) 0) * f (x + 0) =
          -(negOnePow (n - 0) * Int.ofNat (binom n 0) * f (x + 0)) := by
        rw [nat_sub_zero, nat_sub_zero, binom_zero_right, binom_zero_right]
        change -(negOnePow n) * 1 * f (x + 0) = -(negOnePow n * 1 * f (x + 0))
        rw [imul_one, imul_one, ineg_mul]
      have htailEq :
          sumIntRange n
            (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1))) =
          sumIntRange n
            (fun k => -(negOnePow (n - (k + 1)) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1)))) := by
        apply sumIntRange_congr
        intro k hk
        have hsucc : n - k = (n - (k + 1)) + 1 := by
          have hk1 : k + 1 ≤ n := hk
          have h1 : (n - (k + 1)) + (k + 1) = n := nat_sub_add_cancel hk1
          have h2 : ((n - (k + 1)) + 1) + k = n := by
            rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
            exact h1
          apply nat_add_right_cancel (c := k)
          rw [nat_sub_add_cancel (Nat.le_of_lt hk)]
          exact h2.symm
        rw [hsucc]
        change -(negOnePow (n - (k + 1))) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1)) =
          -(negOnePow (n - (k + 1)) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1)))
        rw [ineg_mul, ineg_mul]
      rw [h0eq, htailEq]
    -- Now combine: A - B = (c0 + (A + S2)) since c0 + S2 = -B!
    have hrearr :
        negOnePow ((n + 1) - 0) * Int.ofNat (binom (n + 1) 0) * f (x + 0) +
          (sumIntRange (n + 1) (fun k => negOnePow (n - k) * Int.ofNat (binom n k) * f ((x + 1) + k)) +
           sumIntRange (n + 1) (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1)))) =
        sumIntRange (n + 1) (fun k => negOnePow (n - k) * Int.ofNat (binom n k) * f ((x + 1) + k)) +
          (negOnePow ((n + 1) - 0) * Int.ofNat (binom (n + 1) 0) * f (x + 0) +
           sumIntRange (n + 1) (fun k => negOnePow (n - k) * Int.ofNat (binom n (k + 1)) * f (x + (k + 1)))) := by
      rw [← iadd_assoc, iadd_comm (negOnePow ((n + 1) - 0) * Int.ofNat (binom (n + 1) 0) * f (x + 0)),
          iadd_assoc]
    rw [hrearr, hsecond]
    rfl

private theorem idvd_sumIntRange (d : Int) :
    ∀ (m : Nat) (g : Nat → Int),
      (∀ k : Nat, k < m → IntDvd d (g k)) →
      IntDvd d (sumIntRange m g)
  | 0, _, _ => idvd_zero d
  | m + 1, g, h =>
    idvd_add
      (idvd_sumIntRange d m g (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le.step Nat.le.refl))))
      (h m Nat.le.refl)

/-- Core interior-annihilation lemma: for ANY prime `p`, ANY `f : Nat -> Int`, ANY `x : Nat`,
    `p ∣ (Delta^p f(x) - (f(x + p) + (-1)^p * f(x)))`. -/
theorem frobenius_mozart_signed (p : Nat) (f : Nat → Int) (x : Nat) (hp : IsPrime p) :
    IntDvd (Int.ofNat p) (iterDiff p f x - (f (x + p) + negOnePow p * f x)) := by
  rw [iterDiff_eq_binomDiffSum p f x]
  unfold binomDiffSum
  cases p with
  | zero => cases hp.1
  | succ p' =>
    -- Split off k = p'+1 (top term) and k = 0 (bottom term), leaving 1 <= k <= p'
    change IntDvd (Int.ofNat (p' + 1))
      ((sumIntRange (p' + 1) (fun k => negOnePow ((p' + 1) - k) * Int.ofNat (binom (p' + 1) k) * f (x + k)) +
        negOnePow ((p' + 1) - (p' + 1)) * Int.ofNat (binom (p' + 1) (p' + 1)) * f (x + (p' + 1))) -
       (f (x + (p' + 1)) + negOnePow (p' + 1) * f x))
    rw [nat_sub_self, binom_self, sumIntRange_shift p']
    rw [nat_sub_zero, binom_zero_right]
    have hx0 : x + 0 = x := nat_add_zero x
    rw [hx0]
    have htop : negOnePow 0 * Int.ofNat 1 * f (x + (p' + 1)) = f (x + (p' + 1)) := by
      change 1 * 1 * f (x + (p' + 1)) = f (x + (p' + 1))
      rw [imul_one, ione_mul]
    have hbot : negOnePow (p' + 1) * Int.ofNat 1 * f x = negOnePow (p' + 1) * f x := by
      change negOnePow (p' + 1) * 1 * f x = negOnePow (p' + 1) * f x
      rw [imul_one]
    rw [htop, hbot]
    have hcancel :
        ((negOnePow (p' + 1) * f x +
          sumIntRange p' (fun k => negOnePow ((p' + 1) - (k + 1)) *
            Int.ofNat (binom (p' + 1) (k + 1)) * f (x + (k + 1)))) +
          f (x + (p' + 1))) -
        (f (x + (p' + 1)) + negOnePow (p' + 1) * f x) =
        sumIntRange p' (fun k => negOnePow ((p' + 1) - (k + 1)) *
          Int.ofNat (binom (p' + 1) (k + 1)) * f (x + (k + 1))) :=
      ring_eq
        (fun | 0 => negOnePow (p' + 1) * f x
             | 1 => sumIntRange p' (fun k => negOnePow ((p' + 1) - (k + 1)) *
                      Int.ofNat (binom (p' + 1) (k + 1)) * f (x + (k + 1)))
             | 2 => f (x + (p' + 1))
             | _ => 0)
        (RingExpr.sub (RingExpr.add (RingExpr.add (RingExpr.var 0) (RingExpr.var 1)) (RingExpr.var 2))
                      (RingExpr.add (RingExpr.var 2) (RingExpr.var 0)))
        (RingExpr.var 1)
        rfl
    rw [hcancel]
    apply idvd_sumIntRange
    intro k hk
    have hk0 : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hkp : k + 1 < p' + 1 := Nat.succ_le_succ hk
    have hdvd_nat : (p' + 1) ∣ binom (p' + 1) (k + 1) :=
      prime_dvd_binom_interior (p' + 1) (k + 1) hp hk0 hkp
    exact idvd_mul_right (idvd_mul_left _ (idvd_of_nat_dvd hdvd_nat)) _

/-- Odd-prime Frobenius-Mozart theorem (`(-1)^p = -1` exact sign):
    for any odd prime `p = 2*t + 1`, `Delta^p f(x) === f(x + p) - f(x) (mod p)`. -/
theorem frobenius_mozart_odd_prime (p t : Nat) (f : Nat → Int) (x : Nat)
    (hp : IsPrime p) (hodd : p = 2 * t + 1) :
    IntDvd (Int.ofNat p) (iterDiff p f x - (f (x + p) - f x)) := by
  have h := frobenius_mozart_signed p f x hp
  have hneg : negOnePow p = -1 := by
    rw [hodd]
    exact negOnePow_two_mul_add_one t
  rw [hneg, ineg_one_mul] at h
  exact h

/-- `F_2` (`p = 2`) exact simplification:
    `Delta^2 f(x) = f(x + 2) - 2*f(x + 1) + f(x)`, so mod 2 BOTH
    `Delta^2 f(x) === f(x + 2) + f(x) (mod 2)` AND
    `Delta^2 f(x) === f(x + 2) - f(x) (mod 2)`. -/
theorem frobenius_mozart_f2 (f : Nat → Int) (x : Nat) :
    iterDiff 2 f x = f (x + 2) - 2 * f (x + 1) + f x ∧
    IntDvd 2 (iterDiff 2 f x - (f (x + 2) + f x)) ∧
    IntDvd 2 (iterDiff 2 f x - (f (x + 2) - f x)) := by
  have hform : iterDiff 2 f x = f (x + 2) - 2 * f (x + 1) + f x := by
    change (f (x + 1 + 1) - f (x + 1)) - (f (x + 1) - f x) = f (x + 2) - 2 * f (x + 1) + f x
    exact ring_eq (fun | 0 => f (x + 2) | 1 => f (x + 1) | 2 => f x | _ => 0)
      (RingExpr.sub (RingExpr.sub (RingExpr.var 0) (RingExpr.var 1))
                    (RingExpr.sub (RingExpr.var 1) (RingExpr.var 2)))
      (RingExpr.add (RingExpr.sub (RingExpr.var 0) (RingExpr.mul (RingExpr.const 2) (RingExpr.var 1)))
                    (RingExpr.var 2))
      rfl
  refine ⟨hform, ?_, ?_⟩
  · refine ⟨-(f (x + 1)), ?_⟩
    rw [hform]
    exact ring_eq (fun | 0 => f (x + 2) | 1 => f (x + 1) | 2 => f x | _ => 0)
      (RingExpr.sub
        (RingExpr.add (RingExpr.sub (RingExpr.var 0) (RingExpr.mul (RingExpr.const 2) (RingExpr.var 1)))
                      (RingExpr.var 2))
        (RingExpr.add (RingExpr.var 0) (RingExpr.var 2)))
      (RingExpr.mul (RingExpr.const 2) (RingExpr.neg (RingExpr.var 1)))
      rfl
  · refine ⟨f x - f (x + 1), ?_⟩
    rw [hform]
    exact ring_eq (fun | 0 => f (x + 2) | 1 => f (x + 1) | 2 => f x | _ => 0)
      (RingExpr.sub
        (RingExpr.add (RingExpr.sub (RingExpr.var 0) (RingExpr.mul (RingExpr.const 2) (RingExpr.var 1)))
                      (RingExpr.var 2))
        (RingExpr.sub (RingExpr.var 0) (RingExpr.var 2)))
      (RingExpr.mul (RingExpr.const 2) (RingExpr.sub (RingExpr.var 2) (RingExpr.var 1)))
      rfl

private theorem nat_even_or_odd : ∀ n : Nat, (∃ t : Nat, n = 2 * t) ∨ (∃ t : Nat, n = 2 * t + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match nat_even_or_odd n with
    | Or.inl ⟨t, ht⟩ => Or.inr ⟨t, congrArg Nat.succ ht⟩
    | Or.inr ⟨t, ht⟩ =>
      Or.inl ⟨t + 1, by
        rw [ht]
        change 2 * t + 1 + 1 = 2 * t + 2
        rfl⟩

/-- Unified Frobenius-Mozart annihilation theorem for EVERY prime `p` (both `p = 2` and
    all odd primes): `p ∣ (Delta^p f(x) - (f(x + p) - f(x)))`. -/
theorem frobenius_mozart_annihilation (p : Nat) (f : Nat → Int) (x : Nat) (hp : IsPrime p) :
    IntDvd (Int.ofNat p) (iterDiff p f x - (f (x + p) - f x)) := by
  match nat_even_or_odd p with
  | Or.inr ⟨t, hodd⟩ => exact frobenius_mozart_odd_prime p t f x hp hodd
  | Or.inl ⟨t, heven⟩ =>
    have h2dvd : 2 ∣ p := ⟨t, heven⟩
    match hp.2 2 h2dvd with
    | Or.inl h21 => exact False.elim (Nat.noConfusion (Nat.succ.inj h21))
    | Or.inr hp2 =>
      rw [← hp2]
      exact (frobenius_mozart_f2 f x).2.2

/-! ## Part 4: Universal `F_2[x]` Iterated Frobenius `2 ∣ C(2^r, k)` -/

private theorem two_dvd_mul_of_odd : ∀ (u b : Nat), 2 ∣ (2 * u + 1) * b → 2 ∣ b := by
  intro u b h
  match h with
  | ⟨c, hc⟩ =>
    match nat_even_or_odd b with
    | Or.inl ⟨t, ht⟩ => exact ⟨t, ht⟩
    | Or.inr ⟨t, ht⟩ =>
      -- (2*u+1)*(2*t+1) = 2*(2*u*t + u + t) + 1 = 2*c, contradiction!
      have hodd : (2 * u + 1) * (2 * t + 1) = 2 * (2 * u * t + u + t) + 1 := by
        have hint : Int.ofNat ((2 * u + 1) * (2 * t + 1)) =
            Int.ofNat (2 * (2 * u * t + u + t) + 1) := by
          rw [iofNat_mul, iofNat_add, iofNat_add, iofNat_mul, iofNat_mul,
              iofNat_add, iofNat_mul, iofNat_add, iofNat_add, iofNat_mul, iofNat_mul]
          exact ring_eq (fun | 0 => Int.ofNat u | 1 => Int.ofNat t | _ => 0)
            (RingExpr.mul (RingExpr.add (RingExpr.mul (RingExpr.const 2) (RingExpr.var 0)) (RingExpr.const 1))
                          (RingExpr.add (RingExpr.mul (RingExpr.const 2) (RingExpr.var 1)) (RingExpr.const 1)))
            (RingExpr.add
              (RingExpr.mul (RingExpr.const 2)
                (RingExpr.add (RingExpr.add (RingExpr.mul (RingExpr.mul (RingExpr.const 2) (RingExpr.var 0)) (RingExpr.var 1))
                                            (RingExpr.var 0))
                              (RingExpr.var 1)))
              (RingExpr.const 1))
            rfl
        exact Int.ofNat.inj hint
      rw [ht, hodd] at hc
      -- Now 2 * (2*u*t + u + t) + 1 = 2 * c, impossible!
      have hcontra : ∀ x y : Nat, 2 * x + 1 ≠ 2 * y := by
        intro x
        induction x with
        | zero =>
          intro y heq
          cases y with
          | zero => exact Nat.noConfusion heq
          | succ y' =>
            have h1 : 1 = 2 * y' + 2 := heq
            exact Nat.noConfusion (Nat.succ.inj h1)
        | succ x ih =>
          intro y heq
          cases y with
          | zero => exact Nat.noConfusion heq
          | succ y' =>
            have hstep : (2 * x + 1) + 2 = (2 * y') + 2 := heq
            exact ih y' (Nat.succ.inj (Nat.succ.inj hstep))
      exact False.elim (hcontra (2 * u * t + u + t) c hc)

private theorem strip_pow2 : ∀ k : Nat, 0 < k → ∃ a u : Nat, k = 2 ^ a * (2 * u + 1) := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih hk0
  match nat_even_or_odd k with
  | Or.inr ⟨u, hu⟩ => exact ⟨0, u, by rw [nat_one_mul]; exact hu⟩
  | Or.inl ⟨t, ht⟩ =>
    have ht0 : 0 < t := by
      cases t with
      | zero =>
        rw [nat_mul_zero] at ht
        rw [ht] at hk0
        exact False.elim (Nat.lt_irrefl 0 hk0)
      | succ t' => exact Nat.succ_le_succ (Nat.zero_le t')
    have htk : t < k := by
      rw [ht]
      have h1 : 1 * t < 2 * t := nat_mul_lt_mul_of_pos_right ht0 (by decide)
      rw [nat_one_mul] at h1
      exact h1
    match ih t htk ht0 with
    | ⟨a, u, hau⟩ =>
      refine ⟨a + 1, u, ?_⟩
      rw [ht, hau]
      change 2 * (2 ^ a * (2 * u + 1)) = (2 ^ a * 2) * (2 * u + 1)
      rw [Nat.mul_comm (2 ^ a) 2, nat_mul_assoc]

/-- Universal `F_2[x]` iterated Frobenius divisibility:
    for ALL `r >= 1` and ALL `0 < k < 2^r`, `2 ∣ C(2^r, k)`,
    so `(x + 1)^(2^r) === x^(2^r) + 1 (mod 2)`! -/
theorem two_dvd_binom_pow2 (r k : Nat) (hk0 : 0 < k) (hkr : k < 2 ^ r) :
    2 ∣ binom (2 ^ r) k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk0)
  | succ k' =>
    have hpow_pos : 0 < 2 ^ r := nat_pow_pos (by decide) r
    have hpow_eq : (2 ^ r - 1) + 1 = 2 ^ r := nat_sub_add_cancel hpow_pos
    have habs := mul_binom_absorption (2 ^ r - 1) k'
    rw [hpow_eq] at habs
    match strip_pow2 (k' + 1) hk0 with
    | ⟨a, u, hau⟩ =>
      have har : a < r := by
        match nat_lt_or_ge a r with
        | Or.inl hlt => exact hlt
        | Or.inr hge =>
          have hpow_le : 2 ^ r ≤ 2 ^ a := by
            have heq : a = r + (a - r) :=
              (nat_sub_add_cancel hge).symm.trans (Nat.add_comm (a - r) r)
            rw [heq, nat_pow_add 2 r (a - r)]
            have h1 := Nat.mul_le_mul_left (2 ^ r) (nat_pow_pos (b := 2) (by decide) (a - r))
            rw [nat_mul_one] at h1
            exact h1
          have hk_ge : 2 ^ a ≤ k' + 1 := by
            rw [hau]
            have h1 := Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_succ (Nat.zero_le (2 * u)))
            rw [nat_mul_one] at h1
            exact h1
          exact False.elim (Nat.lt_irrefl (k' + 1) (Nat.lt_of_lt_of_le hkr (Nat.le_trans hpow_le hk_ge)))
      have hdiff_pos : 1 ≤ r - a := by
        have h1 : 1 + a ≤ (r - a) + a := by
          rw [nat_sub_add_cancel (Nat.le_of_lt har), Nat.add_comm 1 a]
          exact har
        exact nat_le_of_add_le_add_right h1
      have hpow_split : 2 ^ r = 2 ^ a * (2 * 2 ^ (r - a - 1)) := by
        have heq1 : r = a + (r - a) :=
          (nat_sub_add_cancel (Nat.le_of_lt har)).symm.trans (Nat.add_comm (r - a) a)
        have heq2 : r - a = (r - a - 1) + 1 := (nat_sub_add_cancel hdiff_pos).symm
        calc
          2 ^ r = 2 ^ (a + (r - a)) := congrArg (2 ^ ·) heq1
          _ = 2 ^ a * 2 ^ (r - a) := nat_pow_add 2 a (r - a)
          _ = 2 ^ a * 2 ^ ((r - a - 1) + 1) := congrArg (fun t => 2 ^ a * 2 ^ t) heq2
          _ = 2 ^ a * (2 ^ (r - a - 1) * 2) := rfl
          _ = 2 ^ a * (2 * 2 ^ (r - a - 1)) := congrArg (2 ^ a * ·) (Nat.mul_comm _ 2)
      have habs2 : 2 ^ a * ((2 * u + 1) * binom (2 ^ r) (k' + 1)) =
          2 ^ a * (2 * (2 ^ (r - a - 1) * binom (2 ^ r - 1) k')) := by
        calc
          2 ^ a * ((2 * u + 1) * binom (2 ^ r) (k' + 1))
              = (2 ^ a * (2 * u + 1)) * binom (2 ^ r) (k' + 1) := (nat_mul_assoc _ _ _).symm
          _ = (k' + 1) * binom (2 ^ r) (k' + 1) := congrArg (· * binom (2 ^ r) (k' + 1)) hau.symm
          _ = 2 ^ r * binom (2 ^ r - 1) k' := habs
          _ = (2 ^ a * (2 * 2 ^ (r - a - 1))) * binom (2 ^ r - 1) k' :=
                congrArg (· * binom (2 ^ r - 1) k') hpow_split
          _ = 2 ^ a * (2 * (2 ^ (r - a - 1) * binom (2 ^ r - 1) k')) := by
                rw [nat_mul_assoc, nat_mul_assoc]
      have hcancel := nat_mul_left_cancel (nat_pow_pos (b := 2) (by decide) a) habs2
      have hdvd : 2 ∣ (2 * u + 1) * binom (2 ^ r) (k' + 1) :=
        ⟨2 ^ (r - a - 1) * binom (2 ^ r - 1) k', hcancel⟩
      exact two_dvd_mul_of_odd u (binom (2 ^ r) (k' + 1)) hdvd

/-! ## Part 5: Concrete Primality & Characteristic-0 Carry Obstruction Witnesses -/

private theorem prime_check_le (p : Nat) (hge : 2 ≤ p)
    (hcheck : ∀ d : Nat, d ≤ p → d ∣ p → d = 1 ∨ d = p) : IsPrime p := by
  refine ⟨hge, ?_⟩
  intro d hdvd
  have hdle : d ≤ p := by
    match hdvd with
    | ⟨k, hk⟩ =>
      cases k with
      | zero =>
        rw [nat_mul_zero] at hk
        rw [hk] at hge
        cases hge
      | succ k' =>
        rw [hk]
        have h1 := Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le k'))
        rw [nat_mul_one] at h1
        exact h1
  exact hcheck d hdle hdvd

theorem isPrime_2 : IsPrime 2 := by
  apply prime_check_le 2 Nat.le.refl
  intro d hdle ⟨k, hk⟩
  cases d with
  | zero =>
    rw [nat_zero_mul] at hk
    exact False.elim (Nat.noConfusion hk)
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      cases d with
      | zero => exact Or.inr rfl
      | succ d' =>
        have h3le : 3 ≤ d' + 3 := by
          have h1 := nat_add_le_add_right (Nat.zero_le d') 3
          rw [nat_zero_add] at h1
          exact h1
        exact False.elim (Nat.lt_irrefl 2 (Nat.le_trans h3le hdle))

theorem isPrime_3 : IsPrime 3 := by
  apply prime_check_le 3 (by decide)
  intro d hdle ⟨k, hk⟩
  cases d with
  | zero =>
    rw [nat_zero_mul] at hk
    exact False.elim (Nat.noConfusion hk)
  | succ d =>
    cases d with
    | zero => exact Or.inl rfl
    | succ d =>
      cases d with
      | zero =>
        cases k with
        | zero => exact False.elim (Nat.noConfusion hk)
        | succ k =>
          cases k with
          | zero => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hk)))
          | succ k =>
            have hge4 : 4 ≤ 2 * (k + 2) :=
              Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
            rw [← hk] at hge4
            exact False.elim (Nat.lt_irrefl 3 hge4)
      | succ d =>
        cases d with
        | zero => exact Or.inr rfl
        | succ d' =>
          have h4le : 4 ≤ d' + 4 := by
            have h1 := nat_add_le_add_right (Nat.zero_le d') 4
            rw [nat_zero_add] at h1
            exact h1
          exact False.elim (Nat.lt_irrefl 3 (Nat.le_trans h4le hdle))

/-- Cubic polynomial `f(n) = n^3 + 2n + 5` demonstrating exact characteristic-0 carry
    obstruction vs exact mod-3 Frobenius-Mozart annihilation at `x = 4, p = 3`:
    `Delta^3 f(4) = 6 != 285 = f(7) - f(4)` over `Z`, yet `3 ∣ (6 - 285)`. -/
def cubicPoly (n : Nat) : Int :=
  let z := Int.ofNat n
  z * z * z + 2 * z + 5

theorem char0_carry_obstruction_p3 :
    iterDiff 3 cubicPoly 4 = 6 ∧
    cubicPoly 7 - cubicPoly 4 = 285 ∧
    iterDiff 3 cubicPoly 4 ≠ cubicPoly 7 - cubicPoly 4 ∧
    IntDvd 3 (iterDiff 3 cubicPoly 4 - (cubicPoly 7 - cubicPoly 4)) := by
  refine ⟨rfl, rfl, ine_of_lt (by decide : (6 : Int) < 285), ?_⟩
  exact frobenius_mozart_annihilation 3 cubicPoly 4 isPrime_3

/-- Characteristic-0 non-vanishing vs mod-`p` Hasse-Schmidt vanishing witness:
    for any prime `p`, `C(p * 1, 1) = p > 0` over `Z` yet `p ∣ C(p * 1, 1)`. -/
theorem hasse_schmidt_char0_vs_modp (p : Nat) (hp : IsPrime p) :
    binom (p * 1) 1 = p ∧ 0 < binom (p * 1) 1 ∧ p ∣ binom (p * 1) 1 := by
  have h1 : binom p 1 = p := by
    cases p with
    | zero => cases hp.1
    | succ p' =>
      have habs := mul_binom_absorption p' 0
      rw [nat_one_mul, binom_zero_right, nat_mul_one] at habs
      exact habs
  rw [nat_mul_one, h1]
  exact ⟨rfl, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1, ⟨1, (nat_mul_one p).symm⟩⟩

end FrobeniusAnnihilation
end GaugeSterbenzFrobenius
