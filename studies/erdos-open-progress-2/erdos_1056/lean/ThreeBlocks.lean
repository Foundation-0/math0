import Mathlib

/-!
# Erdős #1056 — algebraic single-window obstruction

Theorem E: for every complex number `z` and integers `c0 < c1 < c2 < c3`, the three
consecutive "Pochhammer blocks" `∏_{c ∈ (c_{t-1}, c_t]} (z + c)` cannot all equal `1`.

Corollary F in OBSTRUCTIONS.md: for a fixed length pattern of three blocks, only finitely many
primes have a residue window whose block products are all `≡ 1`.
-/

open Finset

/-- If every factor has norm `> 1` on a nonempty finset, the product has norm `> 1`. -/
lemma one_lt_norm_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 1 < ‖f i‖) : 1 < ‖∏ i ∈ s, f i‖ := by
  rw [norm_prod]
  induction s using Finset.cons_induction with
  | empty => exact absurd hs (by simp)
  | cons a s ha ih =>
    rw [prod_cons]
    have ha1 : 1 < ‖f a‖ := hf a (mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with h | h
    · subst h; simpa using ha1
    · have := ih h (fun i hi => hf i (mem_cons_of_mem hi))
      nlinarith

/-- A block with product `1` contains some `c` with `‖z + c‖ ≤ 1`. -/
lemma exists_small_factor (z : ℂ) (a b : ℤ) (hab : a < b)
    (h : ∏ c ∈ Ioc a b, (z + (c : ℂ)) = 1) : ∃ c ∈ Ioc a b, ‖z + (c : ℂ)‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hne : (Ioc a b).Nonempty := ⟨b, by simp [hab]⟩
  have := one_lt_norm_prod (Ioc a b) (fun c : ℤ => z + (c : ℂ)) hne hcon
  rw [h] at this
  simp at this

/-- Theorem E (algebraic single-window obstruction). -/
theorem no_three_unit_blocks (z : ℂ) (c0 c1 c2 c3 : ℤ)
    (h01 : c0 < c1) (h12 : c1 < c2) (h23 : c2 < c3)
    (h1 : ∏ c ∈ Ioc c0 c1, (z + (c : ℂ)) = 1)
    (h2 : ∏ c ∈ Ioc c1 c2, (z + (c : ℂ)) = 1)
    (h3 : ∏ c ∈ Ioc c2 c3, (z + (c : ℂ)) = 1) : False := by
  obtain ⟨d1, hd1, n1⟩ := exists_small_factor z c0 c1 h01 h1
  obtain ⟨d2, hd2, n2⟩ := exists_small_factor z c1 c2 h12 h2
  obtain ⟨d3, hd3, n3⟩ := exists_small_factor z c2 c3 h23 h3
  simp only [mem_Ioc] at hd1 hd2 hd3
  -- real parts are within distance 1 of `-d`
  have r1 : |z.re + d1| ≤ 1 := by
    have := Complex.abs_re_le_norm (z + (d1 : ℂ)); simp at this; linarith
  have r3 : |z.re + d3| ≤ 1 := by
    have := Complex.abs_re_le_norm (z + (d3 : ℂ)); simp at this; linarith
  have hd13 : (d1 : ℝ) + 2 ≤ d3 := by
    have : d1 + 2 ≤ d3 := by omega
    exact_mod_cast this
  rw [abs_le] at r1 r3
  have e1 : z.re + d1 = -1 := by linarith
  have e3 : z.re + d3 = 1 := by linarith
  have d13 : d3 = d1 + 2 := by
    have : (d3 : ℝ) = d1 + 2 := by linarith
    exact_mod_cast this
  have d12 : d2 = d1 + 1 := by omega
  -- the imaginary part vanishes
  have him : z.im = 0 := by
    have hsq : ‖z + (d3 : ℂ)‖ ^ 2 = (z.re + d3) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have : ‖z + (d3 : ℂ)‖ ^ 2 ≤ 1 := by
      have h0 : 0 ≤ ‖z + (d3 : ℂ)‖ := norm_nonneg _
      nlinarith
    rw [hsq, e3] at this
    nlinarith [sq_nonneg z.im]
  -- hence `z + d2 = 0`, so the middle product is `0`
  have hz : z + (d2 : ℂ) = 0 := by
    apply Complex.ext
    · simp [d12]; linarith
    · simp [him]
  have hmem : d2 ∈ Ioc c1 c2 := by simp [mem_Ioc]; omega
  have : ∏ c ∈ Ioc c1 c2, (z + (c : ℂ)) = 0 := prod_eq_zero hmem hz
  rw [h2] at this
  exact one_ne_zero this

/-- `b! = a! * ∏_{m ∈ (a, b]} m` for `a ≤ b`. -/
lemma factorial_eq_mul_prod_Ioc (a b : ℕ) (hab : a ≤ b) :
    b.factorial = a.factorial * ∏ m ∈ Ioc a b, m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ioc_succ_top hn, Nat.factorial_succ, ih]
    ring

/-- Equivalence (easy direction): equal nonzero factorial residues give a block product `1`. -/
theorem block_prod_one_of_factorial_eq (p : ℕ) [Fact p.Prime] (a b : ℕ) (hab : a ≤ b)
    (hne : (a.factorial : ZMod p) ≠ 0)
    (heq : (a.factorial : ZMod p) = (b.factorial : ZMod p)) :
    (∏ m ∈ Ioc a b, (m : ZMod p)) = 1 := by
  have key : (b.factorial : ZMod p) = (a.factorial : ZMod p) * ∏ m ∈ Ioc a b, (m : ZMod p) := by
    rw [factorial_eq_mul_prod_Ioc a b hab]; push_cast; rfl
  rw [← heq] at key
  exact (mul_left_cancel₀ hne (key.symm.trans (mul_one _).symm))

/-- Converse direction: block product `1` transports a factorial residue. -/
theorem factorial_eq_of_block_prod_one (p : ℕ) (a b : ℕ) (hab : a ≤ b)
    (h : (∏ m ∈ Ioc a b, (m : ZMod p)) = 1) :
    (a.factorial : ZMod p) = (b.factorial : ZMod p) := by
  rw [factorial_eq_mul_prod_Ioc a b hab]; push_cast; rw [h, mul_one]

/-- Wilson reflection `(p-2)! ≡ 1`, giving the free coincidence `0! ≡ 1! ≡ (p-2)!`. -/
theorem factorial_pred_pred (p : ℕ) [hp : Fact p.Prime] (h2 : 2 ≤ p) :
    ((p - 2).factorial : ZMod p) = 1 := by
  have hw := @ZMod.wilsons_lemma p hp
  have hsplit : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Nat.factorial_succ]
  rw [hsplit] at hw
  push_cast at hw
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hp1] at hw
  have := congrArg (fun x => -x) hw
  simpa using this

#print axioms no_three_unit_blocks
#print axioms block_prod_one_of_factorial_eq
#print axioms factorial_eq_of_block_prod_one
#print axioms factorial_pred_pred
