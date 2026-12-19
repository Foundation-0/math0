import Wave4Factorial
/-!
Definitions, statement and elementary API proofs adapted from
google-deepmind/formal-conjectures, ErdosProblems/393.lean.
Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/
open Filter UniqueFactorizationMonoid Wave4
open scoped Nat
namespace Erdos393

def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

theorem factor_dvd {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : x ∣ n.factorial := by
  rw [← hp]
  exact Finset.dvd_prod_of_mem id hx

theorem factor_pos {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : 0 < x := by
  have hd := factor_dvd hp hx
  have hn := Nat.factorial_ne_zero n
  by_contra h
  have hx0 : x = 0 := by omega
  subst x
  exact hn (by simpa using hd)

theorem hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

theorem f_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (f n) := by
  exact Nat.sInf_mem (s := {m | HasWidth n m}) (hasWidth_exists n hn)

/-- Only the endpoints are needed for the ABC step, even if the
factorization omits some of the interior points. -/
theorem erdos_393.variants.luca (habc : FCAbc) : Tendsto f atTop atTop := by
  obtain ⟨K,hK,h⟩ := endpoints habc
  have pk : 0 < K := by linarith
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop 2,
    exp_lt_fact ((K*M)^(2*(M+1))) (16^(2*(M+1)))] with n hn large
  by_contra! bad
  obtain ⟨hm,a,s,sub,ha,hb,hs⟩ := f_hasWidth n hn
  have le := h a (f n) n (factor_pos hs ha) hm (radical_dvd_radical (factor_dvd hs ha) (Nat.factorial_ne_zero n))
    (radical_dvd_radical (factor_dvd hs hb) (Nat.factorial_ne_zero n))
  have card : s.card ≤ M+1 := by
    have u := Finset.card_le_card sub
    rw [Nat.card_Icc] at u; omega
  have bound : n ! ≤ (a + f n)^(M+1) := by
    rw [← hs]
    exact (Finset.prod_le_pow_card s id (a + f n) fun _ hi => (Finset.mem_Icc.mp (sub hi)).2).trans
      (Nat.pow_le_pow_right (by omega) card)
  apply large.not_ge
  calc
    _ ≤ (↑(a+f n : ℕ) : ℝ)^(M+1) := by exact_mod_cast bound
    _ ≤ ((K*16^n*M)^2)^(M+1) := by
      apply pow_le_pow_left₀ (by positivity) (le.trans _) _
      gcongr
    _ = _ := by rw [← pow_mul, mul_right_comm, mul_pow, ← pow_mul, mul_comm n, pow_mul _ _ n]

theorem finite_width_of_abc (habc : FCAbc) (m : ℕ) : {n : ℕ | f n = m}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((erdos_393.variants.luca habc).eventually (eventually_gt_atTop m))
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun le => (hN n le).ne' hn

end Erdos393
