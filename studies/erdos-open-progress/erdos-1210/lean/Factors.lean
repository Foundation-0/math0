import Erdos1210Partial

/-! Divisor expansion of the local two-point sieve product in Tails.md §3. -/
open Finset
namespace Erdos1210.Covariance

/-- Local density ratio for a pair of distances with difference h. -/
noncomputable def ratio (p h : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ) / (p - 1) else 1 - 1 / ((p : ℝ) - 1)^2

/-- For each prime set, a nonnegative divisor expansion of the normalized product.
The coefficients and their support are independent of the shift h. -/
theorem factors (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ (Q : Finset ℕ) (a : ℕ → ℝ), (∀ q ∈ Q, 0 < q) ∧ (∀ q ∈ Q, 0 ≤ a q) ∧
      (∑ q ∈ Q, a q / q = 1) ∧ ∀ h : ℕ,
      (∏ p ∈ P, ratio p h) = ∑ q ∈ Q with q ∣ h, a q := by
  let c := fun (p : ℕ) => 1 - 1 / ((p : ℝ) - 1)^2
  let b := fun (p : ℕ) => (p : ℝ) / ((p : ℝ) - 1)^2
  let r := fun t : Finset ℕ => ∏ p ∈ t, p
  let a := fun q : ℕ => (∏ p ∈ q.primeFactors, b p) * ∏ p ∈ P \ q.primeFactors, c p
  have two : ∀ p ∈ P, (2:ℝ) ≤ p := by
    intro p h
    exact_mod_cast (hp p h).two_le
  have hr : ∀ t ∈ P.powerset, (r t).primeFactors = t := by
    exact fun _ h => Nat.primeFactors_prod (fun p h' => hp p ((mem_powerset.mp h) h'))
  have inj : Set.InjOn r (P.powerset : Set (Finset ℕ)) := by
    intro t ht u hu he
    exact (hr _ ht).symm.trans ((congrArg Nat.primeFactors he).trans (hr _ hu))
  have ha (t : Finset ℕ) (ht : t ∈ P.powerset) :
      a (r t) = (∏ p ∈ t, b p) * ∏ p ∈ P \ t, c p := by
    unfold a
    rw [hr t ht]
  refine ⟨P.powerset.image r, a, ?_, ?_, ?_, ?_⟩
  · intro q h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact prod_pos (fun p h' => (hp p (mem_powerset.mp ht h')).pos)
  · intro q h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    rw [ha t ht]
    refine mul_nonneg (prod_nonneg ?_) (prod_nonneg ?_)
    · intro p _
      unfold b
      positivity
    · intro p h'
      have := two p (mem_sdiff.mp h').1
      unfold c
      apply sub_nonneg.mpr
      have hle : (1:ℝ) ≤ ((p:ℝ) - 1)^2 := by nlinarith
      exact div_le_self zero_le_one hle
  · have norm : ∀ p ∈ P, b p / p + c p = 1 := by
      intro p h
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith [two p h]
      have h2 : (p : ℝ) ≠ 0 := by linarith [two p h]
      unfold b c
      field_simp
      ring
    rw [sum_image inj]
    calc
      _ = ∏ p ∈ P, (b p / p + c p) := by
        rw [prod_add]
        apply sum_congr rfl
        intro t ht
        rw [ha t ht, prod_div_distrib b (fun p : ℕ => (p:ℝ))]
        simp [r, div_mul_eq_mul_div]
      _ = 1 := prod_eq_one norm
  · intro h
    have hl : ∀ p ∈ P, ratio p h = (if p ∣ h then b p else 0) + c p := by
      intro p h'
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith [two p h']
      unfold ratio b c
      split
      · field_simp
        ring
      · simp
    rw [prod_congr rfl hl, prod_add, sum_filter, sum_image inj]
    apply sum_congr rfl
    intro t ht
    rw [ha t ht]
    by_cases hdiv : r t ∣ h
    · rw [if_pos hdiv, prod_ite_of_true]
      intro p h'
      exact dvd_trans (dvd_prod_of_mem (fun i => i) h') hdiv
    · rw [if_neg hdiv]
      have hh : h ≠ 0 := by
        intro e
        exact hdiv (e ▸ dvd_zero _)
      have bad : ¬ ∀ p ∈ t, p ∣ h := by
        intro hd
        apply hdiv
        have sub : t ⊆ h.primeFactors := fun p h' =>
          Nat.mem_primeFactors.mpr ⟨hp p (mem_powerset.mp ht h'), hd p h', hh⟩
        exact dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) h.prod_primeFactors_dvd
      push Not at bad
      obtain ⟨p, h', hn⟩ := bad
      exact mul_eq_zero_of_left (prod_eq_zero h' (if_neg hn)) _

/-- Product probability for a pair with nested prime sets. The smaller set P
tests both distances, the remaining primes test only the larger distance. -/
theorem product_density (P R : Finset ℕ) (hsub : P ⊆ R)
    (hp : ∀ p ∈ R, p.Prime) (h : ℕ) :
    (∏ p ∈ P, (1 - (if p ∣ h then 1 else 2) / (p : ℝ))) *
      (∏ p ∈ R \ P, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (∏ p ∈ R, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ P, ratio p h) := by
  have he : ∀ p ∈ P, (1 - (if p ∣ h then 1 else 2) / (p : ℝ)) =
      (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) * ratio p h := by
    intro p h'
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p (hsub h')).two_le
    have h3 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (p : ℝ) ≠ 0 := by linarith
    unfold ratio
    split
    · field_simp
    · field_simp
      ring
  rw [prod_congr rfl he, prod_mul_distrib, prod_mul_distrib,
    ← prod_sdiff hsub (f := fun (p : ℕ) => 1 - 1 / (p : ℝ))]
  ring

end Erdos1210.Covariance
#print axioms Erdos1210.Covariance.factors
#print axioms Erdos1210.Covariance.product_density
