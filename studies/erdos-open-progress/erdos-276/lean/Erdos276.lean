import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Erdős Problem #276 — structural results (partial; the problem itself stays open)

Statement (erdosproblems.com/276, formal-conjectures `erdos_276`):
is there a Lucas sequence `a (n+2) = a (n+1) + a n` of composite naturals such that
no integer `n > 1` has a common factor with every term?

This file proves, with no proof placeholders:

* `anchor_yes`: if a Lucas sequence with `a 0 = 1` is eventually composite, the answer is YES.
* `yes_of_finite_fib_primes`: if there are only finitely many Fibonacci primes, the answer is YES.
  Equivalently (`fib_primes_infinite_of_no`): a NO answer implies infinitely many Fibonacci primes.
* `fib_dvd_iff_rank`: for every `m > 0` there is a rank `z > 0` with `m ∣ fib k ↔ z ∣ k`.
* `zero_class`: for a Lucas sequence and a prime `p` with `p ∣ a n0`, `¬ p ∣ a (n0+1)`, one has
  `p ∣ a (n0 + k) ↔ p ∣ fib k`, so the zeros of `a` mod `p` form one residue class.
* `square_seed`, `ismailescu_son`: the square-seed identities (both index conventions).
* `two_sq_obstruction`: a prime dividing `x^2 + y^2` with `x, y` coprime is not `3 mod 4`.
* `square_seed_no_unit_even`, `square_seed_no_unit_odd`, `zero_forces_fib`: a square-seed
  sequence has a term `±1` only if its generator `G` has a zero, i.e. `G` is a multiple of a
  shifted Fibonacci sequence.
-/

namespace Erdos276

/-- Same definition as in formal-conjectures `ErdosProblems/276.lean`. -/
def IsLucasSequence (L : ℕ → ℕ) : Prop := ∀ n, L (n + 2) = L (n + 1) + L n

/-- Same as formal-conjectures `Nat.Composite`. -/
abbrev Composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- The conclusion of formal-conjectures `erdos_276`. -/
def Erdos276Yes : Prop :=
  ∃ a : ℕ → ℕ, IsLucasSequence a ∧ (∀ k, Composite (a k)) ∧ (∀ n > 1, ∃ k, Nat.gcd n (a k) = 1)

/-! ## 1. The step permutation on `(ZMod m)²` and periodicity -/

/-- `(x, y) ↦ (y, x + y)`, a permutation of `(ZMod m)²`. -/
def step (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma step_pow_apply (m : ℕ) (a : ℕ → ℕ) (ha : IsLucasSequence a) (k : ℕ) :
    (step m ^ k) ((a 0 : ZMod m), (a 1 : ZMod m)) = ((a k : ZMod m), (a (k + 1) : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have h2 : a (k + 1 + 1) = a (k + 1) + a k := ha k
    simp only [step, Equiv.coe_fn_mk, h2, Nat.cast_add]
    ext <;> simp [add_comm]

/-- For `m > 0`, `step m` has positive order `N` and every Lucas sequence satisfies
`a (N * t) ≡ a 0` and `a (N * t + 1) ≡ a 1` modulo `m`. -/
lemma periodic (m : ℕ) (hm : 0 < m) (a : ℕ → ℕ) (ha : IsLucasSequence a) :
    ∃ N > 0, ∀ t, ((a (N * t) : ZMod m) = a 0 ∧ (a (N * t + 1) : ZMod m) = a 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨orderOf (step m), orderOf_pos _, fun t => ?_⟩
  have h := step_pow_apply m a ha (orderOf (step m) * t)
  rw [pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply] at h
  exact ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩

/-! ## 2. Anchor theorem -/

/-- A Lucas sequence with `a 0 = 1`: for every `n > 0` there are arbitrarily large `k`
with `gcd n (a k) = 1`. -/
lemma anchor_coprime (a : ℕ → ℕ) (ha : IsLucasSequence a) (h0 : a 0 = 1) (n : ℕ) (hn : 0 < n)
    (s : ℕ) : ∃ k, s ≤ k ∧ Nat.gcd n (a k) = 1 := by
  obtain ⟨N, hN, hper⟩ := periodic n hn a ha
  refine ⟨N * s, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left s hN
  · have h1 : (a (N * s) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [(hper s).1, h0]
    have hmod : a (N * s) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    rw [Nat.gcd_comm, Nat.ModEq.gcd_eq hmod]
    simp

/-- **Anchor theorem.** If some Lucas sequence with `a 0 = 1` is composite from index `s` on,
then Erdős #276 has answer YES (witnessed by the tail `k ↦ a (k + s)`). -/
theorem anchor_yes (a : ℕ → ℕ) (ha : IsLucasSequence a) (h0 : a 0 = 1) (s : ℕ)
    (hs : ∀ k, s ≤ k → Composite (a k)) : Erdos276Yes := by
  refine ⟨fun k => a (k + s), fun k => ?_, fun k => hs _ (Nat.le_add_left s k), ?_⟩
  · have := ha (k + s)
    simpa [Nat.add_right_comm k 2 s, Nat.add_right_comm k 1 s] using this
  · intro n hn
    obtain ⟨k, hk, hg⟩ := anchor_coprime a ha h0 n (by omega) s
    refine ⟨k - s, ?_⟩
    show Nat.gcd n (a (k - s + s)) = 1
    rw [Nat.sub_add_cancel hk]; exact hg

/-- If only finitely many Fibonacci numbers are prime, Erdős #276 has answer YES. -/
theorem yes_of_finite_fib_primes (hfin : Set.Finite {n : ℕ | (Nat.fib n).Prime}) :
    Erdos276Yes := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have ha : IsLucasSequence (fun k => Nat.fib (k + 1)) := by
    intro n
    show Nat.fib (n + 2 + 1) = Nat.fib (n + 1 + 1) + Nat.fib (n + 1)
    rw [show n + 2 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]
    ring
  refine anchor_yes (fun k => Nat.fib (k + 1)) ha (by simp) (B + 2) (fun k hk => ⟨?_, ?_⟩)
  · have h3 : Nat.fib 3 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
    have : Nat.fib 3 = 2 := by decide
    omega
  · intro hp
    have : k + 1 ≤ B := hB hp
    omega

/-- Contrapositive: a NEGATIVE answer to Erdős #276 forces infinitely many Fibonacci primes. -/
theorem fib_primes_infinite_of_no (hno : ¬ Erdos276Yes) :
    Set.Infinite {n : ℕ | (Nat.fib n).Prime} :=
  fun hfin => hno (yes_of_finite_fib_primes hfin)

/-! ## 3. Rank of apparition and the single-zero-class lemma -/

/-- Every `m > 0` divides some `fib N` with `N > 0`. -/
lemma exists_fib_dvd (m : ℕ) (hm : 0 < m) : ∃ N > 0, m ∣ Nat.fib N := by
  have ha : IsLucasSequence (fun k => Nat.fib k) := fun n => by
    show Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n
    rw [Nat.fib_add_two]; ring
  obtain ⟨N, hN, hper⟩ := periodic m hm (fun k => Nat.fib k) ha
  refine ⟨N, hN, ?_⟩
  have h := (hper 1).1
  simp only [mul_one, Nat.fib_zero, Nat.cast_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

/-- **Rank of apparition.** For `m > 0` there is `z > 0` with `m ∣ fib k ↔ z ∣ k`. -/
theorem fib_dvd_iff_rank (m : ℕ) (hm : 0 < m) : ∃ z > 0, ∀ k, m ∣ Nat.fib k ↔ z ∣ k := by
  classical
  have hex : ∃ N, 0 < N ∧ m ∣ Nat.fib N := by
    obtain ⟨N, hN, h⟩ := exists_fib_dvd m hm; exact ⟨N, hN, h⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simp [h0]
    · set z := Nat.find hex with hz
      have hzspec := Nat.find_spec hex
      have hg : m ∣ Nat.fib (Nat.gcd k z) := by
        rw [Nat.fib_gcd]; exact Nat.dvd_gcd hk hzspec.2
      have hgpos : 0 < Nat.gcd k z := Nat.gcd_pos_of_pos_left _ hpos
      have hle : z ≤ Nat.gcd k z := Nat.find_min' hex ⟨hgpos, hg⟩
      have hge : Nat.gcd k z ≤ z := Nat.le_of_dvd hzspec.1 (Nat.gcd_dvd_right k z)
      have heq : Nat.gcd k z = z := le_antisymm hge hle
      rw [← heq]; exact Nat.gcd_dvd_left k z
  · exact dvd_trans (Nat.find_spec hex).2 (Nat.fib_dvd _ _ hk)

/-- Shift identity for an integer Lucas sequence. -/
lemma shift_identity (a : ℕ → ℤ) (ha : ∀ n, a (n + 2) = a (n + 1) + a n) (n0 : ℕ) :
    ∀ k, a (n0 + k + 1) = a n0 * Nat.fib k + a (n0 + 1) * Nat.fib (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ =>
      have := ha n0
      simp only [Nat.fib_one, Nat.cast_one, mul_one]
      rw [show n0 + 1 + 1 = n0 + 2 by ring, this]; ring
    | j + 2, ih =>
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      have hrec := ha (n0 + j + 1)
      rw [show n0 + (j + 2) + 1 = n0 + j + 1 + 2 by ring, hrec,
        show n0 + j + 1 + 1 = n0 + (j + 1) + 1 by ring, h1, h0]
      rw [show j + 2 + 1 = (j + 1) + 2 by ring, Nat.fib_add_two (n := j + 1),
        show j + 1 + 1 = j + 2 by ring, Nat.fib_add_two (n := j)]
      push_cast; ring

/-- **Single zero class.** If a prime `p` divides `a n0` but not `a (n0+1)`, then for all `k`,
`p ∣ a (n0 + k) ↔ p ∣ fib k`; with `fib_dvd_iff_rank` this is one class mod the rank. -/
theorem zero_class (a : ℕ → ℤ) (ha : ∀ n, a (n + 2) = a (n + 1) + a n) (p : ℤ) (hp : Prime p)
    (n0 : ℕ) (h0 : p ∣ a n0) (h1 : ¬ p ∣ a (n0 + 1)) (k : ℕ) :
    p ∣ a (n0 + k) ↔ p ∣ (Nat.fib k : ℤ) := by
  rcases k with _ | k
  · simp [h0]
  · rw [show n0 + (k + 1) = n0 + k + 1 by ring, shift_identity a ha n0 k]
    have hA : p ∣ a n0 * (Nat.fib k : ℤ) := dvd_mul_of_dvd_left h0 _
    constructor
    · intro h
      have h' : p ∣ a (n0 + 1) * (Nat.fib (k + 1) : ℤ) := by
        have := dvd_sub h hA; simpa using this
      rcases hp.dvd_or_dvd h' with h'' | h''
      · exact absurd h'' h1
      · exact h''
    · intro h
      exact dvd_add hA (dvd_mul_of_dvd_right h _)

/-! ## 4. Square seeds (Ismailescu–Son) -/

/-- With `G` Fibonacci-like and `a` the Lucas sequence started at
`a 0 = G 0 * (2 * G 1 - G 0)`, `a 1 = G 0 ^ 2 + G 1 ^ 2`, the even terms factor and
the odd terms are sums of two squares. -/
theorem square_seed (G a : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G (n + 1) + G n)
    (ha : ∀ n, a (n + 2) = a (n + 1) + a n)
    (h0 : a 0 = G 0 * (2 * G 1 - G 0)) (h1 : a 1 = G 0 ^ 2 + G 1 ^ 2) :
    ∀ m, a (2 * m) = G m * (2 * G (m + 1) - G m) ∧ a (2 * m + 1) = G m ^ 2 + G (m + 1) ^ 2 := by
  intro m
  induction m with
  | zero => simp [h0, h1]
  | succ m ih =>
    obtain ⟨e, o⟩ := ih
    have hg := hG m
    have he : a (2 * (m + 1)) = G (m + 1) * (2 * G (m + 1 + 1) - G (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, ha, o, e,
        show m + 1 + 1 = m + 2 by ring, hg]; ring
    refine ⟨he, ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, ha,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, he, o,
      show m + 1 + 1 = m + 2 by ring, hg]; ring

/-- Ismailescu–Son form: with `G k = p F(k-1) + q F k` (so `G 0 = p`, `G 1 = q`) the Lucas
sequence `x 0 = p^2+q^2`, `x 1 = 2pq+q^2` has
`x (2n+1) = (p F n + q F (n+1)) * (p L n + q L (n+1))` where `L n = F (n-1) + F (n+1)`.
Here we record the generator-level identity `G(n+1)·(G n + G (n+2))`. -/
theorem ismailescu_son (G x : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G (n + 1) + G n)
    (hx : ∀ n, x (n + 2) = x (n + 1) + x n)
    (h0 : x 0 = G 0 ^ 2 + G 1 ^ 2) (h1 : x 1 = 2 * G 0 * G 1 + G 1 ^ 2) :
    ∀ n, x (2 * n + 1) = G (n + 1) * (G n + G (n + 2)) ∧
         x (2 * n) = G n ^ 2 + G (n + 1) ^ 2 := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, by simp [h0]⟩
    simp only [Nat.mul_zero, h1, zero_add]
    rw [hG 0]; ring
  | succ n ih =>
    obtain ⟨o, e⟩ := ih
    have g0 := hG n
    have g1 := hG (n + 1)
    have he : x (2 * (n + 1)) = G (n + 1) ^ 2 + G (n + 1 + 1) ^ 2 := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, hx, o, e,
        show n + 1 + 1 = n + 2 by ring, g0]; ring
    refine ⟨?_, he⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, hx,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring, he, o,
      show n + 1 + 2 = n + 1 + 2 by rfl, g1, show n + 1 + 1 = n + 2 by ring, g0]; ring

/-- Sum-of-two-squares obstruction: the non-factored terms `G m ^ 2 + G (m+1) ^ 2`
(with `G m, G (m+1)` coprime) have no prime factor `≡ 3 (mod 4)`. -/
theorem two_sq_obstruction (p : ℕ) [hp : Fact p.Prime] (x y : ℤ) (hxy : IsCoprime x y)
    (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : p % 4 ≠ 3 := by
  have hy : ((y : ZMod p)) ≠ 0 := by
    intro h0
    have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      have := dvd_sub hdvd (dvd_pow hpy two_ne_zero); simpa using this
    have hpx : (p : ℤ) ∣ x := Int.Prime.dvd_pow' hp.out hpx2
    have hunit := hxy.isUnit_of_dvd' hpx hpy
    have : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp hunit
    have h2 := hp.out.two_le
    omega
  have hcast : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hxy2 : ((x : ZMod p)) ^ 2 = -((y : ZMod p)) ^ 2 := by
    push_cast at hcast; exact eq_neg_of_add_eq_zero_left hcast
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxy2

/-! ## 5. Square seeds never contain a unit term (no integer anchor) -/

theorem square_seed_no_unit_even (g h : ℤ) (hu : g * (2 * h - g) = 1 ∨ g * (2 * h - g) = -1) :
    (g = 1 ∨ g = -1) ∧ (h = 0 ∨ h = g) := by
  have hg : g = 1 ∨ g = -1 := by
    rcases hu with hu | hu
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hu
    · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := -(2 * h - g)) (by linarith)
  refine ⟨hg, ?_⟩
  rcases hg with rfl | rfl <;> rcases hu with hu | hu <;> omega

theorem square_seed_no_unit_odd (g h : ℤ) (hu : g ^ 2 + h ^ 2 = 1) : g = 0 ∨ h = 0 := by
  have hg : g ^ 2 ≤ 1 := by nlinarith [sq_nonneg h]
  have hh : h ^ 2 ≤ 1 := by nlinarith [sq_nonneg g]
  have hg' : -1 ≤ g ∧ g ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hh' : -1 ≤ h ∧ h ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (show g = -1 ∨ g = 0 ∨ g = 1 by omega) with rfl | rfl | rfl <;>
  rcases (show h = -1 ∨ h = 0 ∨ h = 1 by omega) with rfl | rfl | rfl <;> simp_all

/-- If a Fibonacci-like `G` vanishes at `j`, then `G (j + k) = G (j + 1) * fib k`. -/
theorem zero_forces_fib (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G (n + 1) + G n) (j : ℕ)
    (hj : G j = 0) : ∀ k, G (j + k) = G (j + 1) * Nat.fib k := by
  intro k
  rcases k with _ | k
  · simp [hj]
  · rw [show j + (k + 1) = j + k + 1 by ring, shift_identity G hG j k, hj]; ring

end Erdos276

/-! Axiom audit -/
#print axioms Erdos276.anchor_yes
#print axioms Erdos276.yes_of_finite_fib_primes
#print axioms Erdos276.fib_primes_infinite_of_no
#print axioms Erdos276.fib_dvd_iff_rank
#print axioms Erdos276.zero_class
#print axioms Erdos276.square_seed
#print axioms Erdos276.ismailescu_son
#print axioms Erdos276.two_sq_obstruction
#print axioms Erdos276.square_seed_no_unit_even
#print axioms Erdos276.square_seed_no_unit_odd
#print axioms Erdos276.zero_forces_fib
