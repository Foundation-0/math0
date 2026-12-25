import Effective.HallPillai

/-!
# Pillai's conjecture in the Formal Conjectures form, with an explicit bound

`HallPillai.weighted_pillai_explicit_bound`, from the sibling study `studies/abc-improved`
(first in `studies/effective-abc-bounds`), bounds every solution of `A a^x − B b^y = c`. This
file restates it in the variables and with the truncated subtraction of
`Catalan.pillais_conjecture` in Formal Conjectures, and derives that statement from it.

Compared with `PillaiClosure.lean`, which restates upstream's `Theorems.pillai`: the same
finiteness statement, by another route, and with a bound on the solutions.

Exactly as strong as the sibling theorem, which is as strong as upstream `Theorems.abc_explicit`.
-/

namespace PostAbc

/-- The constant of the sibling study at its fixed parameter. -/
theorem hallPillai_D_five : HallPillai.D 5 = 2 ^ 2 ^ 149 := by
  rw [HallPillai.D, show 12 * 5 + 89 = 149 from rfl]

/-- **Every solution of Pillai's equation is bounded.** In the notation of
`Catalan.pillais_conjecture`: if `a x^n − b y^m = c` with `a, b, c > 0`, `x, y, m, n > 1` and
`(m, n) ≠ (2, 2)`, then both terms are at most `exp (36 · 2^(2^149)) · (a b c)^42`. -/
theorem fc_pillai_explicit {a b c x y m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 < x) (hy : 1 < y) (hm : 1 < m) (hn : 1 < n) (hmn : (m, n) ≠ (2, 2))
    (h : a * x ^ n - b * y ^ m = c) :
    ((max (a * x ^ n) (b * y ^ m) : ℕ) : ℝ) ≤
      Real.exp (36 * 2 ^ 2 ^ 149) * ((a : ℝ) * b * c) ^ (42 : ℕ) := by
  have h1 : a * x ^ n = b * y ^ m + c := by
    generalize a * x ^ n = u at h
    generalize b * y ^ m = v at h
    omega
  have he : (a : ℤ) * (x : ℤ) ^ n - (b : ℤ) * (y : ℤ) ^ m = (c : ℤ) := by
    have h2 : (a : ℤ) * (x : ℤ) ^ n = (b : ℤ) * (y : ℤ) ^ m + (c : ℤ) := by exact_mod_cast h1
    linarith
  have hnm : (n, m) ≠ (2, 2) := by
    intro h2
    apply hmn
    have h3 := Prod.mk.inj h2
    exact Prod.ext h3.2 h3.1
  have key := HallPillai.weighted_pillai_explicit_bound (A := a) (B := b) (a := x) (b := y)
    (x := n) (y := m) (c := (c : ℤ)) ha hb hx hy hn hm hnm (by exact_mod_cast hc.ne') he
  rw [hallPillai_D_five] at key
  have habs : |(((c : ℤ) : ℝ))| = (c : ℝ) := by
    rw [Int.cast_natCast]
    exact abs_of_nonneg (Nat.cast_nonneg c)
  rw [habs] at key
  exact key

/-- The statement of `Catalan.pillais_conjecture`, derived from the explicit bound. -/
theorem fc_pillais_conjecture_of_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge
    (Real.exp (36 * 2 ^ 2 ^ 149) * ((a : ℝ) * b * c) ^ (42 : ℕ))
  refine (Set.finite_Iic (N, N, N, N)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, h⟩
  have hmax : max (a * x ^ n) (b * y ^ m) ≤ N := by
    exact_mod_cast (fc_pillai_explicit ha hb hc hx hy hm hn hmn h).trans hN
  have hxN : x ^ n ≤ N :=
    (Nat.le_mul_of_pos_left _ ha).trans ((le_max_left _ _).trans hmax)
  have hyN : y ^ m ≤ N :=
    (Nat.le_mul_of_pos_left _ hb).trans ((le_max_right _ _).trans hmax)
  exact ⟨(Nat.le_self_pow (by omega) x).trans hxN,
    (Nat.le_self_pow (by omega) y).trans hyN,
    (Nat.lt_pow_self hy).le.trans hyN,
    (Nat.lt_pow_self hx).le.trans hxN⟩

end PostAbc

#print axioms PostAbc.fc_pillai_explicit
#print axioms PostAbc.fc_pillais_conjecture_of_bound
