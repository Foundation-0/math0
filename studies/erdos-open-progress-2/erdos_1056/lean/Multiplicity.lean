import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int

/-! A prime power contributed by several distinct common roots. -/
open Polynomial Matrix Finset

namespace Multiplicity

lemma row_divides {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) (q : ℤ)
    (h : ∀ i ∈ S, ∀ j, q ∣ M i j) : q ^ S.card ∣ M.det := by
  rw [← det_transpose, det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [← prod_const]
  exact dvd_trans (prod_dvd_prod_of_dvd _ (fun i => M i (σ i)) (fun i hi => h i hi _))
    (prod_dvd_prod_of_subset S univ _ (subset_univ _))

lemma eval_sum {n : ℕ} (f : ℤ[X]) (x : ℤ) (h : f.natDegree < n) :
    (∑ k : Fin n, x ^ k.val * f.coeff k) = eval x f := by
  rw [eval_eq_sum_range' (n := n) h]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma column {n : ℕ} (f : ℤ[X]) (x : ℤ) (j d : ℕ) (h : f.natDegree ≤ d)
    (hjd : j + d < n) :
    (∑ i : Fin n, x ^ i.val * (if i.val ∈ Set.Icc j (j+d) then f.coeff (i.val-j) else 0)) =
      eval x f * x^j := by
  trans eval x (f * X^j)
  · rw [← eval_sum (n := n)]
    · apply sum_congr rfl
      intro i _
      simp only [coeff_mul_X_pow', Set.mem_Icc]
      split_ifs with h₁ h₂ h₃
      · rfl
      · omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.val - j)]
      · rfl
    · exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
  · simp

theorem valuation (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (f g : ℤ[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (v : Fin (m+n) → ℤ) (hv : Function.Injective fun i => (v i : ZMod p))
    (S : Finset (Fin (m+n))) (hr : ∀ i ∈ S, (p : ℤ) ∣ eval (v i) f ∧ (p : ℤ) ∣ eval (v i) g) :
    (p : ℤ)^S.card ∣ f.resultant g m n := by
  have nv : ¬ (p : ℤ) ∣ (vandermonde v).det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let φ := Int.castRingHom (ZMod p)
    change φ _ ≠ 0
    rw [RingHom.map_det]
    have e : φ.mapMatrix (vandermonde v) = vandermonde (fun i => (v i : ZMod p)) := by
      ext i j
      simp [vandermonde_apply, φ]
    rw [e]
    exact det_vandermonde_ne_zero_iff.mpr hv
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have cop := pp.coprime_iff_not_dvd.mpr nv
  apply cop.pow_left.dvd_of_dvd_mul_left
  rw [resultant, ← det_mul]
  apply row_divides
  intro i hi j
  obtain ⟨fa,ga⟩ := hr i hi
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.mul_apply, vandermonde_apply, sylvester, Matrix.of_apply, Fin.addCases_left]
    rw [column g (v i) j.val n hg (by omega)]
    exact dvd_mul_of_dvd_left ga _
  | right j =>
    simp only [Matrix.mul_apply, vandermonde_apply, sylvester, Matrix.of_apply, Fin.addCases_right]
    rw [column f (v i) j.val m hf (by omega)]
    exact dvd_mul_of_dvd_left fa _

#print axioms valuation
end Multiplicity
