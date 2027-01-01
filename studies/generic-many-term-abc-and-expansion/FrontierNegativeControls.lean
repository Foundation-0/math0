import GenericManyTermAbc
import PolynomialExpansion

/-!
# Boundary examples for expansion and generic height estimates
-/

open GenericAbc Size UniqueFactorizationMonoid Real
open scoped Pointwise
namespace Frontier

/-- Write q = 2^k. The middle terms are -q² and 2q. -/
def bb (k : ℕ) : Fin 4 → ℤ :=
  ![((2 : ℤ)^k - 1)^2, -((2 : ℤ)^k)^2, 2 * (2 : ℤ)^k, -1]

theorem browkin_brzezinski_primitive {k : ℕ} (hk : 1 ≤ k) :
    (∑ i, bb k i) = 0 ∧ (∀ i, bb k i ≠ 0) ∧ Finset.univ.gcd (bb k) = 1 := by
  have h : (1 : ℤ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, bb]
    ring
  · intro i
    fin_cases i <;> norm_num [bb]
    grind
  · rw [← Finset.normalize_gcd, normalize_eq_one]
    apply isUnit_of_dvd_one
    simpa [bb] using (Finset.gcd_dvd (f := bb k) (Finset.mem_univ (3 : Fin 4)))

section Relations
open MvPolynomial
private abbrev R := MvPolynomial (Fin 2) ℤ
private theorem four : IsSignedMonomialSum (Set.range X) 4 0 (4 : R) := by
  simpa using (IsSignedMonomialSum.intCast (R := R) (S := Set.range X) (N := 4) (d := 0)
    4 (by decide))

private theorem var (i : Fin 2) : IsSignedMonomialSum (Set.range X) 1 1 (X i : R) :=
  .of_mem ⟨i,rfl⟩

/-- With denominator x₀ the witness is V² + 4U(1+U+V), of norm 13. -/
theorem browkin_brzezinski_has_relation_size_4 {k : ℕ} (hk : 1 ≤ k) :
    HasRelationOfSize 4 (independentRatios (m := 3) (Int.cast ∘ bb k : Fin 4 → ℚ)) := by
  let P : R := X 1 * X 1 + 4 * X 0 * (1 + X 0 + X 1)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro h
    have eq := congrArg (eval (fun _ : Fin 2 => (1 : ℤ))) h
    norm_num [P] at eq
  · exact mem_smallPolyValues_range_X.mp
      ((((var 1).mul (var 1)).add ((four.mul (var 0)).mul
        ((IsSignedMonomialSum.one.add (var 0)).add (var 1)))).mono (by decide) (by decide))
  · let q := (2 : ℤ)^k
    have h : (1 : ℤ) < q := one_lt_pow₀ (by norm_num) (by omega)
    have nz : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    simp only [P, map_add, map_mul, map_ofNat, map_one, aeval_X]
    let U : ℚ := ((-(q^2) : ℤ) : ℚ) / (((q-1)^2 : ℤ) : ℚ)
    let V : ℚ := ((2*q : ℤ) : ℚ) / (((q-1)^2 : ℤ) : ℚ)
    change V * V + 4 * U * (1 + U + V) = 0
    unfold U V
    push_cast
    field_simp
    ring

/-- In the chart (x₁/x₃,x₂/x₃) the witness V² - 4U has norm five. -/
theorem browkin_brzezinski_size_3_last_chart (k : ℕ) :
    HasRelationOfSize 3 ![(bb k 1 : ℚ) / bb k 3, (bb k 2 : ℚ) / bb k 3] := by
  let P : R := X 1 * X 1 - 4 * X 0
  refine ⟨P, ?_, ?_, ?_⟩
  · intro h
    have eq := congrArg (eval (fun _ : Fin 2 => (1 : ℤ))) h
    norm_num [P] at eq
  · exact mem_smallPolyValues_range_X.mp
      ((((var 1).mul (var 1)).sub ((four.mul (var 0)).mono le_rfl (by decide))).mono
        (by decide) (by decide))
  · norm_num [P,bb]
    ring
end Relations

theorem browkin_brzezinski_max_radical {k : ℕ} (hk : 1 ≤ k) :
    (⨆ i, |bb k i|) = (2 : ℤ)^(2*k) ∧ radical (∏ i, bb k i) ≤ (2 : ℤ)^(k+1) := by
  have h : (2 : ℤ) ≤ 2 ^ k := by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hk)
  constructor
  · rw [mul_comm 2 k, pow_mul]
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i <;> norm_num [bb, abs_of_nonneg (show (0 : ℤ) ≤ 2 ^ k by positivity)] <;>
        nlinarith
    · simpa [bb] using Finite.le_ciSup (fun i => |bb k i|) (1 : Fin 4)
  · have eq : ∏ i, bb k i = ((2 : ℤ)^k - 1)^2 * 2^(k+k+k+1) := by
      simp [Fin.prod_univ_four, bb, pow_add]
      ring
    rw [eq]
    have dv : radical (((2 : ℤ)^k - 1)^2 * 2^(k+k+k+1)) ∣ ((2 : ℤ)^k - 1) * 2 := by
      refine radical_mul_dvd.trans (mul_dvd_mul ?_ ?_)
      · rw [radical_pow _ (by decide : 2 ≠ 0)]
        exact radical_dvd_self
      · rw [radical_pow _ (by omega : k+k+k+1 ≠ 0)]
        exact radical_dvd_self
    exact (Int.le_of_dvd (by nlinarith) dv).trans (by rw [pow_succ]; linarith)

/-- The finite-k estimate has a log 4 loss. -/
theorem browkin_brzezinski_height_ge_two_log_rad {k : ℕ} (hk : 1 ≤ k) :
    2 * log (radical (∏ i, bb k i) : ℤ) - 2 * log 2 ≤
      log (↑(⨆ i, |bb k i|) : ℝ) := by
  obtain ⟨eq, le⟩ := browkin_brzezinski_max_radical hk
  have bound := log_le_log (by exact_mod_cast Int.radical_pos (∏ i, bb k i) :
      (0 : ℝ) < (radical (∏ i, bb k i) : ℤ))
    (show ((radical (∏ i, bb k i) : ℤ) : ℝ) ≤ (2 : ℝ)^(k+1) by exact_mod_cast le)
  rw [eq]
  push_cast
  rw [log_pow] at bound ⊢
  push_cast at bound ⊢
  linarith

open Finset in
/-- The same obstruction works for every constant intercept. -/
theorem constant_intercept_gp_obstruction (M : ℕ) (c : ℚ) :
    let A := (range M).image (fun i => (2 : ℚ)^i)
    card A = M ∧ #(A * A) ≤ 2 * M - 1 ∧
      card ((A ×ˢ A).image (fun p => p.2 * p.1 + c)) ≤ 2 * M - 1 := by
  intro A
  have size : #A = M := by
    unfold A
    rw [card_image_of_injective _ (pow_right_strictMono₀
      (by norm_num : (1 : ℚ) < 2)).injective, card_range]
  have sub : A * A ⊆ (range (2*M-1)).image (fun i => (2 : ℚ)^i) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    simp only [mem_range] at hi hj
    exact mem_image.mpr ⟨i+j, mem_range.mpr (by omega), pow_add ..⟩
  have le : #(A*A) ≤ 2*M-1 := (card_le_card sub).trans (card_image_le.trans_eq (card_range _))
  refine ⟨size, le, le_trans (card_le_card ?_) (card_image_le.trans le : #((A*A).image (· + c)) ≤ _)⟩
  intro z hz
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_image.mpr ⟨b*a,mul_mem_mul hb ha,rfl⟩

set_option exponentiation.threshold 512 in
/-- A fixed solution of the three exponent congruence systems gives a common
multiplier even when the three bases have common prime divisors. -/
theorem crt_nonprimitive_4567_exists (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ L x y z w : ℕ, 1 < L ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      L * s^2 = x^4 ∧ L * t = y^5 ∧ L = z^6 ∧ L * (s^2 + t + 1) = w^7 ∧
      x^4 + y^5 + z^6 = w^7 := by
  let r := s^2 + t + 1
  have hr : 1 < r := by unfold r; omega
  let L := s^210 * t^84 * r^300
  let x := s^53 * t^21 * r^75
  let y := s^42 * t^17 * r^60
  let z := s^35 * t^14 * r^50
  let w := s^30 * t^12 * r^43
  have a : L * s^2 = x^4 := by
    unfold L x
    simp only [mul_pow, ← pow_mul]
    rw [show 53*4 = 210+2 by decide, pow_add s 210 2]
    exact (mul_right_comm _ _ _).trans (congrArg (fun a => a * r^300) (mul_right_comm (s^210) (t^84) (s^2)))
  have b : L * t = y^5 := by
    unfold L y
    simp only [mul_pow, ← pow_mul]
    rw [show 17*5 = 84+1 by decide, pow_succ t 84]
    exact (mul_right_comm _ _ _).trans (congrArg (fun a => a * r^300) (mul_assoc (s^210) (t^84) t))
  have c : L = z^6 := by
    unfold L z
    simp only [mul_pow, ← pow_mul]
  have d : L * r = w^7 := by
    unfold L w
    simp only [mul_pow, ← pow_mul]
    rw [show 43*7 = 300+1 by decide, pow_succ r 300]
    exact mul_assoc (s^210 * t^84) (r^300) r
  have big : 1 < L := (one_lt_pow₀ hr (by decide : 300 ≠ 0)).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < s^210 * t^84))
  refine ⟨L,x,y,z,w,big,by unfold x; positivity,by unfold y; positivity,
    by unfold z; positivity,by unfold w; positivity,a,b,c,d,?_⟩
  rw [← a, ← b, ← c, ← d]
  unfold r
  rw [mul_add, mul_add, mul_one]

open MvPolynomial in
/-- On the chart with denominator z⁶, the attainable first two ratios
include the Cartesian product of the positive squares and positive integers. -/
theorem crt_ratio_grid_dense (P : MvPolynomial (Fin 2) ℤ) (ne : P ≠ 0) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ eval ![(s : ℤ)^2, (t : ℤ)] P ≠ 0 := by
  by_contra! h
  let f (k : ℕ) := ((k : ℤ) + 1)^2
  let g (k : ℕ) := (k : ℤ) + 1
  have fi : Function.Injective f := by
    intro i j e
    unfold f at e
    have : (i : ℤ) = j := by
      nlinarith [show (0 : ℤ) ≤ i by positivity, show (0 : ℤ) ≤ j by positivity]
    exact_mod_cast this
  have gi : Function.Injective g := by intro i j; simp [g]
  apply ne
  apply MvPolynomial.funext_set ![Set.range f, Set.range g]
  · intro i
    fin_cases i
    · exact Set.infinite_range_of_injective fi
    · exact Set.infinite_range_of_injective gi
  intro a ha
  obtain ⟨i,hi⟩ := (show a 0 ∈ Set.range f from ha 0 (Set.mem_univ _))
  obtain ⟨j,hj⟩ := (show a 1 ∈ Set.range g from ha 1 (Set.mem_univ _))
  have e : a = ![f i, g j] := by ext k; fin_cases k <;> simp [hi,hj]
  rw [e, map_zero]
  simpa [f,g] using h (i+1) (j+1) (by omega) (by omega)

/-- Two different (c,d) pairs, each incident to both points. -/
theorem mobius_case4_two_point_intersection :
    let onCurve := fun (c d b z : ℚ) => d * (z + 2*c) = b * (z + c)
    (1 : ℚ) ≠ 2 ∧ (3/2 : ℚ) ≠ 6/5 ∧
      onCurve 1 1 (3/2) 1 ∧ onCurve 1 1 (6/5) 4 ∧
      onCurve 2 (9/10) (3/2) 1 ∧ onCurve 2 (9/10) (6/5) 4 := by
  norm_num

variable {K : Type} [Field K]

def chordR (u v b₀ z₀ b z : K) : K :=
  (b₀ * (u*z + v*z₀) - b * (u*z₀ + v*z)) / (b₀ - b)

/-- With the displayed convention for R, the quadratic has positive middle
term. Subtracting two pair identities eliminates the c² term. -/
theorem mobius_three_point_cancellation {u v c d b₀ b₁ b₂ z₀ z₁ z₂ : K}
    (h₀ : d * (z₀ + v*c) = b₀ * (z₀ + u*c))
    (h₁ : d * (z₁ + v*c) = b₁ * (z₁ + u*c))
    (h₂ : d * (z₂ + v*c) = b₂ * (z₂ + u*c))
    (ne₁ : b₀ ≠ b₁) (ne₂ : b₀ ≠ b₂) :
    z₀ * (z₂ - z₁) = (chordR u v b₀ z₀ b₁ z₁ - chordR u v b₀ z₀ b₂ z₂) * c := by
  have pair (b z : K) (ne : b₀ ≠ b) (h : d * (z + v*c) = b * (z + u*c)) :
      chordR u v b₀ z₀ b z * c = -(u*v*c^2 + z₀*z) := by
    unfold chordR
    rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr ne)]
    linear_combination (z₀ + v*c) * h - (z + v*c) * h₀
  rw [sub_mul, pair _ _ ne₁ h₁, pair _ _ ne₂ h₂]
  ring

#print axioms browkin_brzezinski_primitive
#print axioms browkin_brzezinski_has_relation_size_4
#print axioms browkin_brzezinski_size_3_last_chart
#print axioms browkin_brzezinski_max_radical
#print axioms browkin_brzezinski_height_ge_two_log_rad
#print axioms constant_intercept_gp_obstruction
#print axioms crt_nonprimitive_4567_exists
#print axioms crt_ratio_grid_dense
#print axioms mobius_case4_two_point_intersection
#print axioms mobius_three_point_cancellation
end Frontier
