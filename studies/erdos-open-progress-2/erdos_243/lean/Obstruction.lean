import Mathlib

/-!
# Erdős #243: obstruction lemmas (partial; not a resolution of #243)

* `plus_one_run_lt` (Lemma 3 of `TAIL.md`): suppose a reduced tail-numerator
  run has `c (n+1) = c n + 1` and `d (n+1) = d n * a n` (the "Δₙ = pₙ + 1, no reduction"
  pattern) for `L` consecutive steps starting at `N`, with every later state coprime.
  Then `L` is smaller than any prime factor of `a N`.
* `no_infinite_plus_one_run`: in particular, that pattern cannot persist forever.
* `sylvester_of_zero_error`: constant tail numerator gives the Sylvester recurrence.
* `zero_error_absorbing`: a centred residue of a multiple of `C` is `0`.
-/

namespace Erdos243

theorem plus_one_run_lt
    (c d a : ℕ → ℕ) (N L ℓ : ℕ) (hℓ : ℓ.Prime) (hdiv : ℓ ∣ a N)
    (hstep : ∀ n, N ≤ n → n < N + L → c (n + 1) = c n + 1 ∧ d (n + 1) = d n * a n)
    (hcop : ∀ n, N < n → n ≤ N + L → Nat.Coprime (c n) (d n)) :
    L < ℓ := by
  by_contra h
  replace h : ℓ ≤ L := not_lt.mp h
  have hc : ∀ k, k ≤ L → c (N + k) = c N + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := (hstep (N + k) (by omega) (by omega)).1
      rw [show N + (k + 1) = N + k + 1 by omega, hs, ih (by omega)]
      ring
  have hd : ∀ k, 1 ≤ k → k ≤ L → a N ∣ d (N + k) := by
    intro k hk1 hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [show N + (k + 1) = N + k + 1 by omega, (hstep (N + k) (by omega) (by omega)).2]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        simp
      · exact Dvd.dvd.mul_right (ih hpos (by omega)) _
  have hℓpos := hℓ.pos
  have hr : c N % ℓ < ℓ := Nat.mod_lt _ hℓpos
  have hdm := Nat.div_add_mod (c N) ℓ
  set k := ℓ - c N % ℓ with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkL : k ≤ L := by omega
  have hdvd : ℓ ∣ c N + k := by
    refine ⟨c N / ℓ + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcopk := hcop (N + k) (by omega) (by omega)
  rw [hc k hkL] at hcopk
  have h1 : ℓ ∣ d (N + k) := dvd_trans hdiv (hd k hk1 hkL)
  have hg : ℓ ∣ Nat.gcd (c N + k) (d (N + k)) := Nat.dvd_gcd hdvd h1
  rw [hcopk.gcd_eq_one] at hg
  exact hℓ.not_dvd_one hg

theorem no_infinite_plus_one_run
    (c d a : ℕ → ℕ) (N : ℕ) (ha : 2 ≤ a N)
    (hstep : ∀ n, N ≤ n → c (n + 1) = c n + 1 ∧ d (n + 1) = d n * a n)
    (hcop : ∀ n, N < n → Nat.Coprime (c n) (d n)) : False := by
  have hne : a N ≠ 1 := by omega
  have hp : (Nat.minFac (a N)).Prime := Nat.minFac_prime hne
  have := plus_one_run_lt c d a N (Nat.minFac (a N)) (Nat.minFac (a N)) hp
    (Nat.minFac_dvd _) (fun n h1 _ => hstep n h1) (fun n h1 _ => hcop n h1)
  exact lt_irrefl _ this

/-- If the (unreduced) tail numerator is the same nonzero `C` at steps `n` and `n+1`, with
`D n = (a n - 1) C`, `D (n+1) = a n * D n`, `D (n+1) = (a (n+1) - 1) C`, then Sylvester. -/
theorem sylvester_of_zero_error (C : ℤ) (a D : ℕ → ℤ) (n : ℕ) (hC : C ≠ 0)
    (h1 : D n = (a n - 1) * C) (h2 : D (n + 1) = a n * D n)
    (h3 : D (n + 1) = (a (n + 1) - 1) * C) :
    a (n + 1) = a n ^ 2 - a n + 1 := by
  have h : (a (n + 1) - 1) * C = (a n * (a n - 1)) * C := by
    rw [← h3, h2, h1]
    ring
  have h' := mul_right_cancel₀ hC h
  linear_combination h'

/-- Absorption of a zero error: if `C ∣ D` and `E ≡ D (mod C)` with `|2E| < C`, then `E = 0`. -/
theorem zero_error_absorbing (C D E : ℤ) (hdvd : C ∣ D) (hcong : C ∣ D - E)
    (hsmall : |2 * E| < C) : E = 0 := by
  have hE : C ∣ E := by
    have := dvd_sub hdvd hcong
    simpa using this
  obtain ⟨m, hm⟩ := hE
  have hCpos : 0 < C := lt_of_le_of_lt (abs_nonneg _) hsmall
  rcases lt_trichotomy m 0 with hneg | h0 | hpos
  · exfalso
    have : |2 * E| = 2 * C * (-m) := by
      rw [hm, show 2 * (C * m) = -(2 * C * (-m)) by ring, abs_neg]
      exact abs_of_nonneg (by nlinarith)
    nlinarith
  · simp [hm, h0]
  · exfalso
    have : |2 * E| = 2 * C * m := by
      rw [hm, show 2 * (C * m) = 2 * C * m by ring]
      exact abs_of_nonneg (by nlinarith)
    nlinarith

end Erdos243

#print axioms Erdos243.plus_one_run_lt
#print axioms Erdos243.no_infinite_plus_one_run
#print axioms Erdos243.sylvester_of_zero_error
#print axioms Erdos243.zero_error_absorbing
