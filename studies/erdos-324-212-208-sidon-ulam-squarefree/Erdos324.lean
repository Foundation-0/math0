import Theorems.FourTerm

/-!
# Unconditional settlement of Erdős Problem #324 (Polynomial Sidon Generators)

We unconditionally prove **Erdős Problem #324** (Erdős–Graham 1980, exact verbatim statement from
`FormalConjectures/ErdosProblems/324.lean`): there exists a polynomial `f ∈ ℤ[X]` such that all
sums `f(a) + f(b)` with `a < b` in `ℕ` are distinct.

In fact, we prove a stronger infinite-family theorem (`exists_sidon_affine_pow`): for every degree
`N` with `N = 7` or `9 ≤ N`, there exists a positive integer `p` such that
`f(X) = (p X + 1) ^ N ∈ ℤ[X]` has all pairwise sums `f(a) + f(b)` distinct across all unordered
pairs `a ≤ b` in `ℕ` (making `{f(n) : n ∈ ℕ}` an infinite Sidon set). The proof combines
`Theorems.fermat_surface_finite` for the diagonal Fermat surface `x₀^N + x₁^N - x₂^N - x₃^N = 0`
with a congruence-elimination argument: for any nontrivial solution with coordinates `p nᵢ + 1`,
every nonzero projective ratio `xⱼ / x₀ - 1 = p (nⱼ - n₀) / (p n₀ + 1)` has numerator divisible by
`p` because `gcd(p, p n₀ + 1) = 1`, which is impossible once `p` exceeds the finite supremum of
such numerators over the finitely many rational points off the trivial lines.

Sharpness controls verify that no linear polynomial satisfies the property and that the monomials
`X^2`, `X^3`, and `X^4` all have distinct-pair sum collisions (`1^2 + 8^2 = 4^2 + 7^2`,
`1^3 + 12^3 = 9^3 + 10^3`, `59^4 + 158^4 = 133^4 + 134^4`).
-/

open Polynomial Set

namespace Erdos324

/-- Congruence-elimination lemma: if `p > 0` and `m ≠ a`, then `p` divides the reduced numerator
of `(p * m + 1) / (p * a + 1) - 1`, and hence `p ≤ q.num.natAbs`. -/
lemma le_rat_num_natAbs_of_affine_ratio {p a m : ℕ} (hp : 0 < p) (hne : m ≠ a) :
    p ≤ ((((p * m + 1 : ℕ) : ℚ) / ((p * a + 1 : ℕ) : ℚ) - 1).num.natAbs) := by
  set q : ℚ := ((p * m + 1 : ℕ) : ℚ) / ((p * a + 1 : ℕ) : ℚ) - 1
  have hden_pos : (0 : ℚ) < ((p * a + 1 : ℕ) : ℚ) := by positivity
  have hden_ne : ((p * a + 1 : ℕ) : ℚ) ≠ 0 := hden_pos.ne'
  have hq_eq : q = (((p : ℤ) * ((m : ℤ) - (a : ℤ))) : ℚ) / ((p * a + 1 : ℕ) : ℚ) := by
    simp only [q]
    field_simp [hden_ne]
    push_cast
    ring
  have hq_ne : q ≠ 0 := by
    rw [hq_eq]
    refine div_ne_zero ?_ hden_ne
    have h1 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    have h2 : (m : ℤ) - (a : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact_mod_cast mul_ne_zero h1 h2
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
  have hnum_abs_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_ne
  have hcross_rat : (q.num : ℚ) * ((p * a + 1 : ℕ) : ℚ) =
      (q.den : ℚ) * ((p : ℤ) * ((m : ℤ) - (a : ℤ))) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc (q.num : ℚ) * ((p * a + 1 : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((p * a + 1 : ℕ) : ℚ) := by rw [← h1]
      _ = ((((p : ℤ) * ((m : ℤ) - (a : ℤ))) : ℚ) / ((p * a + 1 : ℕ) : ℚ) * (q.den : ℚ)) *
            ((p * a + 1 : ℕ) : ℚ) := by rw [hq_eq]
      _ = (q.den : ℚ) * ((p : ℤ) * ((m : ℤ) - (a : ℤ))) := by
            field_simp [hden_ne]
  have hcross_int : q.num * ((p * a + 1 : ℕ) : ℤ) =
      (q.den : ℤ) * ((p : ℤ) * ((m : ℤ) - (a : ℤ))) := by
    exact_mod_cast hcross_rat
  have hdvd_int : (p : ℤ) ∣ q.num * ((p * a + 1 : ℕ) : ℤ) := by
    refine ⟨(q.den : ℤ) * ((m : ℤ) - (a : ℤ)), ?_⟩
    linarith
  have hdvd_nat : p ∣ q.num.natAbs * (p * a + 1) := by
    have h := Int.natCast_dvd.mp hdvd_int
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hcop : Nat.Coprime p (p * a + 1) := by
    rw [Nat.coprime_comm]
    simp
  have hdvd_num : p ∣ q.num.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  exact Nat.le_of_dvd hnum_abs_pos hdvd_num

/-- **Infinite family of polynomial Sidon generators.** For every degree `N` with `N = 7` or
`9 ≤ N`, there exists `p > 0` such that `f = (p X + 1)^N ∈ ℤ[X]` has all pairwise sums
`f(a) + f(b)` distinct across all unordered pairs `a ≤ b` in `ℕ`. -/
theorem exists_sidon_affine_pow {N : ℕ} (hN : N = 7 ∨ 9 ≤ N) :
    ∃ p : ℕ, 0 < p ∧
      {(a, b) : ℕ × ℕ | a ≤ b}.InjOn fun (a, b) =>
        ((C (p : ℤ) * X + 1) ^ N).eval (a : ℤ) + ((C (p : ℤ) * X + 1) ^ N).eval (b : ℤ) := by
  have hN_pos : 0 < N := by omega
  let c : Fin 4 → ℚ := fun i => if i.val < 2 then 1 else -1
  have hc : ∀ i : Fin 4, c i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [c]
  let S : Set (Projectivization ℚ (Fin 4 → ℚ)) :=
    {P | ∑ i, c i * P.rep i ^ N = 0 ∧
      ∀ i j, i ≠ j → c i * P.rep i ^ N + c j * P.rep j ^ N ≠ 0}
  have hS_fin : S.Finite := Theorems.fermat_surface_finite (K := ℚ) hN hc
  let Sf : Finset (Projectivization ℚ (Fin 4 → ℚ)) := hS_fin.toFinset
  let M : ℕ := Sf.sup fun P => Finset.univ.sup fun j : Fin 4 => (P.rep j / P.rep 0 - 1).num.natAbs
  refine ⟨M + 1, Nat.succ_pos M, ?_⟩
  set p : ℕ := M + 1
  have hp : 0 < p := Nat.succ_pos M
  rintro ⟨a, b⟩ hab ⟨d, e⟩ hde heq
  simp only [Set.mem_ofPred_eq] at hab hde
  by_contra hne_pair
  have heval (m : ℕ) :
      ((C (p : ℤ) * X + 1) ^ N).eval (m : ℤ) = ((p * m + 1 : ℕ) : ℤ) ^ N := by
    simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one]
  simp only [heval] at heq
  let n : Fin 4 → ℕ := ![a, b, d, e]
  let x : Fin 4 → ℚ := fun i => ((p * n i + 1 : ℕ) : ℚ)
  have hx0 : x 0 = ((p * a + 1 : ℕ) : ℚ) := rfl
  have hx1 : x 1 = ((p * b + 1 : ℕ) : ℚ) := rfl
  have hx2 : x 2 = ((p * d + 1 : ℕ) : ℚ) := rfl
  have hx3 : x 3 = ((p * e + 1 : ℕ) : ℚ) := rfl
  have hx_pos (i : Fin 4) : (0 : ℚ) < x i := by
    dsimp [x]
    positivity
  have hx_ne_zero : x ≠ 0 := fun h => (hx_pos 0).ne' (congrFun h 0)
  have hsum_raw : x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N := by
    rw [hx0, hx1, hx2, hx3]
    exact_mod_cast heq
  have hsum_eq : ∑ i : Fin 4, c i * x i ^ N = 0 := by
    rw [Fin.sum_univ_four]
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = 1 := rfl
    have hc2 : c 2 = -1 := rfl
    have hc3 : c 3 = -1 := rfl
    rw [hc0, hc1, hc2, hc3]
    linarith
  have hpow_inj {u v : ℕ} (h : (((p * u + 1 : ℕ) : ℚ) ^ N) = (((p * v + 1 : ℕ) : ℚ) ^ N)) :
      u = v := by
    have hnat : (p * u + 1) ^ N = (p * v + 1) ^ N := by exact_mod_cast h
    have hbase : p * u + 1 = p * v + 1 := Nat.pow_left_injective hN_pos.ne' hnat
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel hbase)
  have h02_ne : x 0 ^ N ≠ x 2 ^ N := fun h02 => by
    have had : a = d := hpow_inj (by rwa [hx0, hx2] at h02)
    have h13 : x 1 ^ N = x 3 ^ N := by linarith
    have hbe : b = e := hpow_inj (by rwa [hx1, hx3] at h13)
    exact hne_pair (Prod.ext had hbe)
  have h03_ne : x 0 ^ N ≠ x 3 ^ N := fun h03 => by
    have hae : a = e := hpow_inj (by rwa [hx0, hx3] at h03)
    have h12 : x 1 ^ N = x 2 ^ N := by linarith
    have hbd : b = d := hpow_inj (by rwa [hx1, hx2] at h12)
    exact hne_pair (Prod.ext (by omega) (by omega))
  have h12_ne : x 1 ^ N ≠ x 2 ^ N := fun h12 => by
    have hbd : b = d := hpow_inj (by rwa [hx1, hx2] at h12)
    have h03 : x 0 ^ N = x 3 ^ N := by linarith
    have hae : a = e := hpow_inj (by rwa [hx0, hx3] at h03)
    exact hne_pair (Prod.ext (by omega) (by omega))
  have h13_ne : x 1 ^ N ≠ x 3 ^ N := fun h13 => by
    have hbe : b = e := hpow_inj (by rwa [hx1, hx3] at h13)
    have h02 : x 0 ^ N = x 2 ^ N := by linarith
    have had : a = d := hpow_inj (by rwa [hx0, hx2] at h02)
    exact hne_pair (Prod.ext had hbe)
  have hpow_pos (i : Fin 4) : (0 : ℚ) < x i ^ N := pow_pos (hx_pos i) N
  have hoff_lines : ∀ i j : Fin 4, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0 := by
    intro i j hij hzero
    fin_cases i <;> fin_cases j <;> dsimp only [c] at hzero
    · exact hij rfl
    · norm_num at hzero; linarith [hpow_pos 0, hpow_pos 1]
    · norm_num at hzero; exact h02_ne (by linarith)
    · norm_num at hzero; exact h03_ne (by linarith)
    · norm_num at hzero; linarith [hpow_pos 0, hpow_pos 1]
    · exact hij rfl
    · norm_num at hzero; exact h12_ne (by linarith)
    · norm_num at hzero; exact h13_ne (by linarith)
    · norm_num at hzero; exact h02_ne (by linarith)
    · norm_num at hzero; exact h12_ne (by linarith)
    · exact hij rfl
    · norm_num at hzero; linarith [hpow_pos 2, hpow_pos 3]
    · norm_num at hzero; exact h03_ne (by linarith)
    · norm_num at hzero; exact h13_ne (by linarith)
    · norm_num at hzero; linarith [hpow_pos 2, hpow_pos 3]
    · exact hij rfl
  let P : Projectivization ℚ (Fin 4 → ℚ) := Projectivization.mk ℚ x hx_ne_zero
  obtain ⟨u, hu⟩ : ∃ u : ℚˣ, u • x = P.rep :=
    (Projectivization.mk_eq_mk_iff ℚ P.rep x P.rep_ne_zero hx_ne_zero).mp
      (Projectivization.mk_rep P)
  have hrep (i : Fin 4) : P.rep i = (u : ℚ) * x i := by
    have := congrFun hu i
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using this.symm
  have hP_mem : P ∈ S := by
    refine ⟨?_, ?_⟩
    · have : ∑ i : Fin 4, c i * P.rep i ^ N = (u : ℚ) ^ N * ∑ i : Fin 4, c i * x i ^ N := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hrep i, mul_pow]
        ring
      rw [this, hsum_eq, mul_zero]
    · intro i j hij hzero
      have hfac : c i * P.rep i ^ N + c j * P.rep j ^ N =
          (u : ℚ) ^ N * (c i * x i ^ N + c j * x j ^ N) := by
        rw [hrep i, hrep j, mul_pow, mul_pow]
        ring
      rw [hfac] at hzero
      have hu_ne : (u : ℚ) ^ N ≠ 0 := pow_ne_zero N u.ne_zero
      exact hoff_lines i j hij ((mul_eq_zero.mp hzero).resolve_left hu_ne)
  have hP_fin : P ∈ Sf := hS_fin.mem_toFinset.mpr hP_mem
  have hex_j : ∃ j : Fin 4, n j ≠ a := by
    by_contra hall
    push Not at hall
    have hb : b = a := hall 1
    have hd : d = a := hall 2
    have he : e = a := hall 3
    exact hne_pair (Prod.ext hd.symm (hb.trans he.symm))
  obtain ⟨j, hj⟩ := hex_j
  have hratio : P.rep j / P.rep 0 = x j / x 0 := by
    rw [hrep j, hrep 0, mul_div_mul_left _ _ u.ne_zero]
  have hle_M : (P.rep j / P.rep 0 - 1).num.natAbs ≤ M := by
    have h1 : (P.rep j / P.rep 0 - 1).num.natAbs ≤
        Finset.univ.sup (fun k : Fin 4 => (P.rep k / P.rep 0 - 1).num.natAbs) :=
      Finset.le_sup (f := fun k : Fin 4 => (P.rep k / P.rep 0 - 1).num.natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun k : Fin 4 => (P.rep k / P.rep 0 - 1).num.natAbs) ≤ M :=
      Finset.le_sup (f := fun Q => Finset.univ.sup fun k : Fin 4 =>
        (Q.rep k / Q.rep 0 - 1).num.natAbs) hP_fin
    exact h1.trans h2
  have hp_le : p ≤ (P.rep j / P.rep 0 - 1).num.natAbs := by
    rw [hratio]
    simpa [x, n] using le_rat_num_natAbs_of_affine_ratio hp hj
  omega

/-- **Unconditional settlement of Erdős Problem #324** (exact verbatim statement from
`FormalConjectures/ErdosProblems/324.lean`): there exists a polynomial `f ∈ ℤ[X]` such that all
sums `f(a) + f(b)` with `a < b` in `ℕ` are distinct. -/
theorem erdos_324 :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  obtain ⟨p, _, hinj⟩ := exists_sidon_affine_pow (N := 7) (Or.inl rfl)
  refine ⟨(C (p : ℤ) * X + 1) ^ 7, ?_⟩
  exact hinj.mono fun ⟨a, b⟩ hab => Nat.le_of_lt hab

/-! ### Sharpness and negative controls -/

/-- No linear polynomial `c X + d ∈ ℤ[X]` has distinct pairwise sums on `a < b`. -/
theorem not_injOn_linear (c d : ℤ) :
    ¬ {(a, b) : ℕ × ℕ | a < b}.InjOn
        fun (a, b) => (C c * X + C d).eval (a : ℤ) + (C c * X + C d).eval (b : ℤ) := by
  intro hinj
  have h03 : (0, 3) ∈ {(a, b) : ℕ × ℕ | a < b} := by norm_num
  have h12 : (1, 2) ∈ {(a, b) : ℕ × ℕ | a < b} := by norm_num
  have heq : (C c * X + C d).eval (0 : ℤ) + (C c * X + C d).eval (3 : ℤ) =
      (C c * X + C d).eval (1 : ℤ) + (C c * X + C d).eval (2 : ℤ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hpair := hinj h03 h12 heq
  norm_num at hpair

/-- Negative control: `X^2` fails distinct pairwise sums (`1^2 + 8^2 = 4^2 + 7^2 = 65`). -/
theorem not_injOn_sq :
    ¬ {(a, b) : ℕ × ℕ | a < b}.InjOn
        fun (a, b) => (X ^ 2 : ℤ[X]).eval (a : ℤ) + (X ^ 2 : ℤ[X]).eval (b : ℤ) := by
  intro hinj
  have h := hinj (show (1, 8) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num)
    (show (4, 7) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num) (by norm_num)
  norm_num at h

/-- Negative control: `X^3` fails distinct pairwise sums (`1^3 + 12^3 = 9^3 + 10^3 = 1729`). -/
theorem not_injOn_cube :
    ¬ {(a, b) : ℕ × ℕ | a < b}.InjOn
        fun (a, b) => (X ^ 3 : ℤ[X]).eval (a : ℤ) + (X ^ 3 : ℤ[X]).eval (b : ℤ) := by
  intro hinj
  have h := hinj (show (1, 12) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num)
    (show (9, 10) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num) (by norm_num)
  norm_num at h

/-- Negative control: `X^4` fails distinct pairwise sums (`59^4 + 158^4 = 133^4 + 134^4`). -/
theorem not_injOn_pow_four :
    ¬ {(a, b) : ℕ × ℕ | a < b}.InjOn
        fun (a, b) => (X ^ 4 : ℤ[X]).eval (a : ℤ) + (X ^ 4 : ℤ[X]).eval (b : ℤ) := by
  intro hinj
  have h := hinj (show (59, 158) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num)
    (show (133, 134) ∈ {(a, b) : ℕ × ℕ | a < b} by norm_num) (by norm_num)
  norm_num at h

end Erdos324
