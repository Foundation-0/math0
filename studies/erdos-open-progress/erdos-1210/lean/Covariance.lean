import Erdos1210Partial

/-!
# Signed covariance for a finite roughness sieve

This proves the finite weighted inequality used in section 3 of Tails.md.
The divisor expansion may depend on the smaller endpoint of the pair.
-/
open Finset
namespace Erdos1210.Covariance

/-- The last point of each complete block of length q receives the smallest weight. -/
theorem weighted_multiples {d K q : ℕ} (hq : 0 < q) (w : ℕ → ℝ)
    (hw : ∀ i ∈ Ioc d K, 0 ≤ w i) (hdec : AntitoneOn w (Ioc d K : Finset ℕ)) :
    (∑ i ∈ Ioc d K with q ∣ i - d, w i) ≤ (∑ i ∈ Ioc d K, w i) / q := by
  let S := (Ioc d K).filter (fun i => q ∣ i - d)
  let T := S ×ˢ range q
  let f : ℕ × ℕ → ℕ := fun x => x.1 - x.2
  have prop {x : ℕ × ℕ} (hx : x ∈ T) :
      (d < x.1 ∧ x.1 ≤ K) ∧ q ∣ x.1 - d ∧ x.2 < q := by
    simp only [T, S, mem_product, mem_filter, mem_Ioc, mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have mem {x : ℕ × ℕ} (hx : x ∈ T) : f x ∈ Ioc d K := by
    obtain ⟨⟨h₁,h₂⟩, h₃,h₄⟩ := prop hx
    have := Nat.le_of_dvd (by omega : 0 < x.1 - d) h₃
    rw [mem_Ioc]
    unfold f
    omega
  have inj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hm := mem_Ioc.mp (mem hx)
    obtain ⟨⟨hx₁,hx₂⟩, hx₃,hx₄⟩ := prop hx
    obtain ⟨⟨hy₁,hy₂⟩, hy₃,hy₄⟩ := prop hy
    unfold f at he hm
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · have := Nat.le_of_dvd (by omega : 0 < (y.1 - d) - (x.1 - d)) (Nat.dvd_sub hy₃ hx₃)
      omega
    · exact Prod.ext h (by omega)
    · have := Nat.le_of_dvd (by omega : 0 < (x.1 - d) - (y.1 - d)) (Nat.dvd_sub hx₃ hy₃)
      omega
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < q)).mpr
  calc
    (∑ i ∈ S, w i) * q = ∑ x ∈ T, w x.1 := by
      unfold T
      rw [sum_product]
      simp [sum_const, nsmul_eq_mul, ← sum_mul, mul_comm]
    _ ≤ ∑ x ∈ T, w (f x) := by
      apply sum_le_sum
      intro x hx
      exact hdec (mem hx) (mem_Ioc.mpr (prop hx).1) (Nat.sub_le _ _)
    _ = ∑ i ∈ T.image f, w i := (sum_image inj).symm
    _ ≤ ∑ i ∈ Ioc d K, w i := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hw i hi)
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact mem hx

/-- A normalized mixture of divisibility tests has nonpositive cumulative
weighted excess against every decreasing nonnegative sequence. -/
theorem divisor_row {d K : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i ∈ Ioc d K, 0 ≤ w i) (hdec : AntitoneOn w (Ioc d K : Finset ℕ))
    (Q : Finset ℕ) (a : ℕ → ℝ) (hq : ∀ q ∈ Q, 0 < q)
    (ha : ∀ q ∈ Q, 0 ≤ a q) (hm : ∑ q ∈ Q, a q / q = 1) :
    (∑ i ∈ Ioc d K, w i * ∑ q ∈ Q with q ∣ i - d, a q) ≤ ∑ i ∈ Ioc d K, w i := by
  calc
    _ = ∑ q ∈ Q, a q * ∑ i ∈ Ioc d K with q ∣ i - d, w i := by
      simp_rw [sum_filter, mul_sum]
      rw [sum_comm]
      simp [mul_ite, mul_comm]
    _ ≤ ∑ q ∈ Q, a q / q * ∑ i ∈ Ioc d K, w i := by
      apply sum_le_sum
      intro q h
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (weighted_multiples (hq q h) w hw hdec) (ha q h)
    _ = _ := by rw [← sum_mul, hm, one_mul]

def pairs (l K : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Ioc l K, ∑ j ∈ Ioc i K, f i j

theorem square_block (l K : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ Ioc l K, w i)^2 =
    (∑ i ∈ Ioc l K, (w i)^2) + 2 * pairs l K (fun i j => w i * w j) := by
  have h : pairs l K (fun i j => w i * w j) =
      ∑ i ∈ Ioc l K, ∑ j ∈ Ioc l K, if i < j then w i * w j else 0 := by
    unfold pairs
    apply sum_congr rfl
    intro i hi
    have he : Ioc i K = (Ioc l K).filter (fun j => i < j) := by
      have := mem_Ioc.mp hi
      ext j
      simp only [mem_filter, mem_Ioc]
      omega
    rw [he, sum_filter]
  have hd : (∑ i ∈ Ioc l K, (w i)^2) =
      ∑ i ∈ Ioc l K, ∑ j ∈ Ioc l K, if i = j then (w j)^2 else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq, if_pos hi]
  have hr : pairs l K (fun i j => w i * w j) =
      ∑ i ∈ Ioc l K, ∑ j ∈ Ioc l K, if j < i then w j * w i else 0 := by
    rw [h, sum_comm]
  calc
    _ = ∑ i ∈ Ioc l K, ∑ j ∈ Ioc l K,
        ((if i = j then (w j)^2 else 0) + ((if i < j then w i * w j else 0) +
          (if j < i then w j * w i else 0))) := by
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h'|h'|h'
      · simp [h', h'.ne, h'.not_gt]
      · simp [h', sq]
      · simp [h', h'.ne', h'.not_gt, mul_comm]
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [← hd, ← h, ← hr, two_mul]

/-- The finite off-diagonal part of the independent product model is bounded
by the corresponding product of the means on every block (l,K]. -/
theorem offdiag {l K : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i ∈ Ioc l K, 0 ≤ w i) (hdec : AntitoneOn w (Ioc l K : Finset ℕ))
    (Q : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ)
    (hq : ∀ i ∈ Ioc l K, ∀ q ∈ Q i, 0 < q)
    (ha : ∀ i ∈ Ioc l K, ∀ q ∈ Q i, 0 ≤ a i q)
    (hm : ∀ i ∈ Ioc l K, ∑ q ∈ Q i, a i q / q = 1) :
    pairs l K (fun i j => w i * w j * ∑ q ∈ Q i with q ∣ j - i, a i q) ≤
    pairs l K (fun i j => w i * w j) := by
  unfold pairs
  apply sum_le_sum
  intro i hi
  have sub : Ioc i K ⊆ Ioc l K := by
    intro j hj
    exact mem_Ioc.mpr ⟨lt_trans (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2⟩
  simp_rw [mul_assoc, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  exact divisor_row w (fun j hj => hw j (sub hj)) (fun _ hj _ hk h => hdec (sub hj) (sub hk) h)
    (Q i) (a i) (hq i hi) (ha i hi) (hm i hi)

/-- Finite variance estimate for section 3. All hypotheses are in unnormalized
sums over a finite sample S. The discrepancy bounds on single and joint counts
are inputs, so this theorem does not assume independence of the actual sample. -/
theorem variance_bound {l K : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i ∈ Ioc l K, 0 ≤ w i) (hdec : AntitoneOn w (Ioc l K : Finset ℕ))
    (Q : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ)
    (hq : ∀ i ∈ Ioc l K, ∀ q ∈ Q i, 0 < q)
    (ha : ∀ i ∈ Ioc l K, ∀ q ∈ Q i, 0 ≤ a i q)
    (hm : ∀ i ∈ Ioc l K, ∑ q ∈ Q i, a i q / q = 1)
    (S : Finset ℕ) (X : ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ) (ε η σ : ℝ)
    (heta : 0 ≤ η)
    (hfirst : (S.card : ℝ) * (∑ i ∈ Ioc l K, w i) - ε ≤
      ∑ n ∈ S, ∑ i ∈ Ioc l K, X n i)
    (hdiag : (∑ n ∈ S, ∑ i ∈ Ioc l K, (X n i)^2) ≤ σ)
    (hpair : ∀ i ∈ Ioc l K, ∀ j ∈ Ioc i K,
      (∑ n ∈ S, X n i * X n j) ≤
        (S.card + η) * (w i * w j * ∑ q ∈ Q i with q ∣ j - i, a i q) + E i j) :
    (∑ n ∈ S, ((∑ i ∈ Ioc l K, X n i) - ∑ i ∈ Ioc l K, w i)^2) ≤
      σ + η * (∑ i ∈ Ioc l K, w i)^2 + 2 * ε * (∑ i ∈ Ioc l K, w i) + 2 * pairs l K E := by
  let m := ∑ i ∈ Ioc l K, w i
  let Y := fun n => ∑ i ∈ Ioc l K, X n i
  have m0 : 0 ≤ m := sum_nonneg hw
  have coeff : 0 ≤ (S.card : ℝ) + η := by positivity
  have hp : (∑ n ∈ S, pairs l K (fun i j => X n i * X n j)) ≤
      (S.card + η) * pairs l K (fun i j => w i * w j) + pairs l K E := by
    apply le_trans _ (add_le_add_left
      (mul_le_mul_of_nonneg_left (offdiag w hw hdec Q a hq ha hm) coeff) _)
    unfold pairs
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (hpair i hi)
  have hw2 : 2 * pairs l K (fun i j => w i * w j) ≤ m^2 := by
    unfold m
    rw [square_block]
    exact le_add_of_nonneg_left (sum_nonneg (fun i _ => sq_nonneg (w i)))
  have hsq : (∑ n ∈ S, (Y n)^2) ≤ σ + (S.card + η) * m^2 + 2 * pairs l K E := by
    unfold Y
    simp_rw [square_block l K (X _), sum_add_distrib, ← mul_sum]
    linarith only [hdiag, hp, mul_le_mul_of_nonneg_left hw2 coeff]
  change (S.card : ℝ) * m - ε ≤ ∑ n ∈ S, Y n at hfirst
  change (∑ n ∈ S, (Y n - m)^2) ≤ σ + η * m^2 + 2 * ε * m + 2 * pairs l K E
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  linarith only [hsq, mul_le_mul_of_nonneg_right hfirst m0]

end Erdos1210.Covariance

#print axioms Erdos1210.Covariance.weighted_multiples
#print axioms Erdos1210.Covariance.divisor_row
#print axioms Erdos1210.Covariance.square_block
#print axioms Erdos1210.Covariance.offdiag
#print axioms Erdos1210.Covariance.variance_bound
