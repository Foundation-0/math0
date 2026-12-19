-- Isolated Wave 3A variant of New.Vojta.Abc.SlopeOne (abc-lean, Apache-2.0).
import AbcImproved.OnLine
import AbcImproved.Count

/-! Rational specialization adapted from New.Vojta.Abc.SlopeOne.
The chart cap is sixteen times the differential degree. -/

open WittJet Real Module NumberField WittVanishing OrderWithModulus
noncomputable section
namespace Abc
namespace SlopeOne

abbrev formBounds (l : ℕ) : FormBounds where
  m := 2 ^ l
  D := 512 * (l + 3)
  j := 2868
  r := 8192 * (l + 3)
  e := 1
  e_pos := one_pos
  e_le := by omega

open MvPolynomial Valuation FormBounds in
theorem exists_imitatesDifferential (l p : ℕ) [Fact p.Prime] (hp : (formBounds l).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds l).ImitatesDifferential P := by
  set B := formBounds l
  let K := 𝔽̄_[p]
  have big : 512 ≤ p ^ B.m := by
    have hp' : 8192 * (l + 3) < p := hp
    exact (show 512 ≤ p by omega).trans (Nat.le_self_pow (by change 2 ^ l ≠ 0; positivity) p)
  obtain ⟨P, ne, hP⟩ := auxiliary2868 (p := p) (K := K) (m := B.m) (l := l) (D := B.D) rfl big rfl
  -- The translates `Q c = P(c + x)` have degree at most `D + j`, and `Q 0 = P`.
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- As `e = 1`, the chart has `i = 0`. So `U` and `w = a + (w - a)` have size `s`.
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  -- The denominator `U ^ ν` of the chart clears the pole of the translate `P(c + x)`.
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · -- The scale does not occur, and `ν = 0`.
      simpa [ν, k, Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  -- The product `U₀ ^ (ν p ^ m) P(c + U ^ k w)` is the value of the polynomial `R` at
  -- `z = (U, w)`.
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  -- The degree of `R` is at most `|ν| + (r + 1) (D + j) ≤ X ^ 2`, and `z` has size `s`.
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

theorem excess {l : ℕ} (hl : 9 ≤ l) {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (large : (formBounds l).threshold ℚ ≤ absLogHeight₁ x) :
    512 * (l + 3) * (absLogHeight₁ x - logRadical x) < 2874 * absLogHeight₁ x := by
  set h := absLogHeight₁ x
  set D : ℝ := 512 * (l + 3)
  have pos : 0 < D := by unfold D; positivity
  have h0 := absLogHeight₁_nonneg x
  have supplied : SmallInterpolantsAbove ((formBounds l).m + 1) 1 (top ℚ).toSubring :=
    smallInterpolantsAbove_rat
  have delta : placeAverage (differentialOrder (top ℚ).modulusSize) ≤ 0 := by
    simpa [modulusSize_top] using placeAverage_mono (differentialOrder_le (top ℚ).modulusSize)
  have d : (log (rootDiscr ℚ) + placeAverage (top ℚ).modulusSize) / (formBounds l).e ≤
      3 * (absLogHeight₁ x / (formBounds l).r) := by
    simp [log_rootDiscr_rat, modulusSize_top]
    positivity
  have lt := FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add (exists_imitatesDifferential l)
    (show 2868 < 512 * (l + 3) by omega) supplied hx₀ hx₁ large d
  have lt' : (D - 2868) * h < D * (logRadical x + 0 + 96 * (h / (16 * D))) := by
    grw [delta] at lt
    have r_eq : 16 * D = 8192 * (l + 3) := by unfold D; ring
    rw [r_eq]
    simpa [D] using lt
  have eq : D * (96 * (h / (16 * D))) = 6 * h := by field_simp; ring
  linarith

theorem threshold_le {l q e : ℕ} (hl : 9 ≤ l) (l_le : l + 3 ≤ 51 * (q + 1))
    (he : 2 * (l + q) + 66 ≤ e) :
    (formBounds l).threshold ℚ ≤ 2 ^ 2 ^ e := by
  have l_lt := l.lt_two_pow_self
  have q_lt := q.lt_two_pow_self
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 18) := by
    change 64 * (8192 * (l + 3) + 2 ^ l * 1 + (512 * (l + 3) + 2868)) ≤ _
    have h : 2 ^ l = 4 * 2 ^ (l - 2) := by
      nth_rw 1 [show l = 2 + (l - 2) by omega, pow_add]
      rfl
    have u := (l - 2).lt_two_pow_self
    rw [pow_add]
    omega
  have t : 2 ^ l = 16 * 2 ^ (l - 4) := by
    nth_rw 1 [show l = 4 + (l - 4) by omega, pow_add]
    rfl
  have y : 4 ≤ 2 ^ (l - 4) := Nat.pow_le_pow_right (n := 2) two_pos (show 2 ≤ l - 4 by omega)
  have exponent_le : 2 ^ 41 * (l + 18) * (8192 * (l + 3) * 1) * (2 ^ l + 4) ^ 2 ≤ 2 ^ e :=
    calc _ ≤ 2 ^ 41 * (66 * 2 ^ q) * (8192 * (51 * 2 ^ q)) * (17 * 2 ^ (l - 4)) ^ 2 := by
          gcongr _ * ?_ * ?_ * ?_ ^ 2 <;> omega
      _ ≤ 2 ^ (2 * (l + q) + 66) := by
          rw [show 2 * (l + q) + 66 = 2 * (l - 4) + 2 * q + 74 by omega]
          rw [pow_add, pow_add, mul_comm 2 (l - 4), mul_comm 2 q, pow_mul, pow_mul]
          nlinarith only [show 0 ≤ (2 ^ (l - 4)) ^ 2 * (2 ^ q) ^ 2 by positivity]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right two_pos he
  simpa only [Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow, mul_one] using
    (formBounds l).threshold_le ℚ bound_le exponent_le le_rfl

end SlopeOne

theorem sharp_rat (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ (23 * t / 2 + 84) := by
  let l := (2874 * (t + 2) + 511) / 512 - 3
  have hl : 9 ≤ l := by omega
  have le_D : (2874 * (1 * (t + 1) + 1) : ℝ) ≤ 512 * (l + 3) := mod_cast by omega
  have he : 2 * (l + (t + 2) / 9) + 66 ≤ 23 * t / 2 + 84 := by
    by_cases ht : t ≤ 20
    · unfold l; interval_cases t <;> decide
    · omega
  have le_T := SlopeOne.threshold_le hl (q := (t + 2) / 9) (by omega) he
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_D
    fun large _ ↦ by simpa only [one_mul] using (SlopeOne.excess hl hx₀ hx₁ (le_T.trans large)).le

end Abc
