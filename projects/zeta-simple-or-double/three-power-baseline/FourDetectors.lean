import Common
/- Four polynomial detectors, 2026-12-23, Apache-2.0.
   Extension of ajp88's SD-2. Only the detector list changes. The old class
   identities, norms, and all length checks continue to hold definitionally. -/
set_option linter.deprecated false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67.FourPowers

def detectors : Fin 4 → MarkedMixed.DetectorSpec :=
  ![.std 1, .std 2, .std 3, .std 4]

def dual (t : ℝ) : DualData := { sd2_dual t with K := 4, detSpec := detectors }

def gram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![13/16, 3/4, 23/32, 7/10;
     3/4, 3/4, 3/4, 3/4;
     23/32, 3/4, 743/960, 19/24;
     7/10, 3/4, 19/24, 577/700]

def inverse : Matrix (Fin 4) (Fin 4) ℝ :=
  !![88, -358, 480, -210;
     -358, 5398/3, -2700, 1260;
     480, -2700, 4320, -2100;
     -210, 1260, -2100, 1050]

theorem inverse_ok : inverse * gram = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverse, gram, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem gram_eq (t : ℝ) : (dual t).DMat (1 / 2) = gram := by
  show (Matrix.of fun i l : Fin 4 => MarkedGram.Q_spec_real (detectors i) (detectors l) (1 / 2)) = gram
  ext i j
  fin_cases i <;> fin_cases j
  · change MarkedGram.Q_spec_real (.std 1) (.std 1) (1/2) = 13/16
    rw [sd2_Q_of 0 0 1 1 (by rfl) (by rfl) (13/64) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 1) (.std 2) (1/2) = 3/4
    rw [sd2_Q_of 0 1 1 2 (by rfl) (by rfl) (3/32) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 1) (.std 3) (1/2) = 23/32
    rw [sd2_Q_of 0 2 1 3 (by rfl) (by rfl) (23/512) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 1) (.std 4) (1/2) = 7/10
    rw [sd2_Q_of 0 3 1 4 (by rfl) (by rfl) (7/320) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 2) (.std 1) (1/2) = 3/4
    rw [sd2_Q_of 1 0 2 1 (by rfl) (by rfl) (3/32) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 2) (.std 2) (1/2) = 3/4
    rw [sd2_Q_of 1 1 2 2 (by rfl) (by rfl) (3/64) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 2) (.std 3) (1/2) = 3/4
    rw [sd2_Q_of 1 2 2 3 (by rfl) (by rfl) (3/128) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 2) (.std 4) (1/2) = 3/4
    rw [sd2_Q_of 1 3 2 4 (by rfl) (by rfl) (3/256) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 3) (.std 1) (1/2) = 23/32
    rw [sd2_Q_of 2 0 3 1 (by rfl) (by rfl) (23/512) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 3) (.std 2) (1/2) = 3/4
    rw [sd2_Q_of 2 1 3 2 (by rfl) (by rfl) (3/128) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 3) (.std 3) (1/2) = 743/960
    rw [sd2_Q_of 2 2 3 3 (by rfl) (by rfl) (743/61440) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 3) (.std 4) (1/2) = 19/24
    rw [sd2_Q_of 2 3 3 4 (by rfl) (by rfl) (19/3072) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 4) (.std 1) (1/2) = 7/10
    rw [sd2_Q_of 3 0 4 1 (by rfl) (by rfl) (7/320) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 4) (.std 2) (1/2) = 3/4
    rw [sd2_Q_of 3 1 4 2 (by rfl) (by rfl) (3/256) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 4) (.std 3) (1/2) = 19/24
    rw [sd2_Q_of 3 2 4 3 (by rfl) (by rfl) (19/3072) (by rfl)]
    norm_num [MarkedGram.specFactor]
  · change MarkedGram.Q_spec_real (.std 4) (.std 4) (1/2) = 577/700
    rw [sd2_Q_of 3 3 4 4 (by rfl) (by rfl) (577/179200) (by rfl)]
    norm_num [MarkedGram.specFactor]

theorem wellFormed (t : ℝ) (ht : 0 ≤ t) : (dual t).WellFormed where
  letters := (sd2_wf t ht).letters
  detValid := by
    intro i
    change MarkedGram.specValid (detectors i)
    fin_cases i
    · exact (le_refl 1 : 1 ≤ 1)
    · exact (by decide : 1 ≤ 2)
    · exact (by decide : 1 ≤ 3)
    · exact (by decide : 1 ≤ 4)
  DMat_half_unit := by
    have h : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M = gram → IsUnit M.det := by
      rintro _ rfl
      exact Matrix.isUnit_det_of_left_inverse inverse_ok
    exact h _ (gram_eq t)
  vlen := (sd2_wf t ht).vlen
  Flen := (sd2_wf t ht).Flen
  Ushort := (sd2_wf t ht).Ushort
  Vshort := (sd2_wf t ht).Vshort
  xlen := (sd2_wf t ht).xlen
  Z0psd := (sd2_wf t ht).Z0psd
  Zupsd := (sd2_wf t ht).Zupsd
  Hpsd := (sd2_wf t ht).Hpsd

theorem integrate6 (a b c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    ∫ x in a..b, (c0 + c1*x + c2*x^2 + c3*x^3 + c4*x^4 + c5*x^5 + c6*x^6) =
      c0 * (b-a) + c1 * ((b^2-a^2)/2) + c2 * ((b^3-a^3)/3) + c3 * ((b^4-a^4)/4) +
      c4 * ((b^5-a^5)/5) + c5 * ((b^6-a^6)/6) + c6 * ((b^7-a^7)/7) := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume a b :=
    fun _ hf => hf.intervalIntegrable a b
  rw [intervalIntegral.integral_add (f := fun x => c0+c1*x+c2*x^2+c3*x^3+c4*x^4+c5*x^5)
        (g := fun x => c6*x^6) (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (f := fun x => c0+c1*x+c2*x^2+c3*x^3+c4*x^4)
        (g := fun x => c5*x^5) (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      sd2_poly4, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
  try push_cast
  ring

theorem J3 : Delta (Polynomial.X ^ 3) (1 / 2) 1 (hatLetter 1 0).kern = 1 / 64 := by
  rw [sd2_Delta_hat 3 (by decide)
    (fun x => 0 + 23/8*x + (-99/8)*x^2 + 35/2*x^3 + (-10)*x^4 + 2*x^5 + 0*x^6)
    (fun x => 5/8 + (-7/4)*x + 5/8*x^2 + 1/2*x^3 + 0*x^4)
    (by fun_prop) (by fun_prop)
    (fun x _ _ => by push_cast; ring) (fun x _ _ => by push_cast; ring),
    integrate6, sd2_poly4]
  norm_num

theorem J4 : Delta (Polynomial.X ^ 4) (1 / 2) 1 (hatLetter 1 0).kern = 3 / 140 := by
  rw [sd2_Delta_hat 4 (by decide)
    (fun x => 0 + 39/10*x + (-102/5)*x^2 + 81/2*x^3 + (-40)*x^4 + 96/5*x^5 + (-16/5)*x^6)
    (fun x => 3/5 + (-17/10)*x + 3/5*x^2 + 1/2*x^3 + 0*x^4)
    (by fun_prop) (by fun_prop)
    (fun x _ _ => by push_cast; ring) (fun x _ _ => by push_cast; ring),
    integrate6, sd2_poly4]
  norm_num

def column (t : ℝ) : Fin 4 → ℝ :=
  ![sd2_delta1 t, sd2_delta2 t, (1-t)*(5/8) - t*(1/64), (1-t)*(3/5) - t*(3/140)]

theorem column_eq (t : ℝ) :
    (dual t).DeltaMat (1 / 2) 1 = Matrix.of fun i (_ : Fin 1) => column t i := by
  show (Matrix.of fun (i : Fin 4) (_ : Fin 1) =>
    MarkedMixed.DeltaSpec (detectors i) (1 / 2) 1 (lpKern sd2_L (sd2_v t))) = _
  ext i a
  fin_cases i
  · exact sd2_DeltaSpec_v1 t
  · exact sd2_DeltaSpec_v2 t
  · change MarkedMixed.DeltaSpec (.std 3) (1 / 2) 1 (lpKern sd2_L (sd2_v t)) =
      (1-t)*(5/8) - t*(1/64)
    rw [sd2_DeltaSpec_v t 3 (by decide), sd2_Delta_one 3 (by decide), J3]
    push_cast
    ring
  · change MarkedMixed.DeltaSpec (.std 4) (1 / 2) 1 (lpKern sd2_L (sd2_v t)) =
      (1-t)*(3/5) - t*(3/140)
    rw [sd2_DeltaSpec_v t 4 (by decide), sd2_Delta_one 4 (by decide), J4]
    push_cast
    ring

theorem trace_value (t : ℝ) (Δ : Matrix (Fin 4) (Fin 1) ℝ) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : D = gram) (hΔ : Δ = Matrix.of fun i _ => column t i) :
    Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (Δᵀ * D⁻¹ * Δ)) =
      (19/27 + 991/3240*t - 1864813/21772800*t^2) +
        (((1-t)^2 - 1)*1 + (-2*t*(1-t))*(-(1/6)) + t^2*(1/12)) := by
  rw [hD, Matrix.inv_eq_left_inv inverse_ok, hΔ, Matrix.one_mul, Matrix.trace_fin_one]
  simp [Matrix.mul_apply, Fin.sum_univ_four, column, inverse, sd2_delta1, sd2_delta2]
  ring

theorem quadratic (t : ℝ) :
    (dual t).bound = 19/27 + 991/3240*t - 1864813/21772800*t^2 := by
  have hT : Matrix.trace ((dual t).Z0 * (((dual t).DeltaMat (1 / 2) 1)ᵀ *
      ((dual t).DMat (1 / 2))⁻¹ * (dual t).DeltaMat (1 / 2) 1)) =
        (19/27 + 991/3240*t - 1864813/21772800*t^2) + (dual t).sigma 1 := by
    have h := trace_value t _ _ (gram_eq t) (column_eq t)
    rw [← sd2_sigma t] at h
    exact h
  have hE : (dual t).epsR 1 = 0 :=
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => Fin.elim0 k
  unfold DualData.bound DualData.bfun
  rw [hT, hE]
  simp

theorem optimum (t : ℝ) :
    1821503/1864813 - (dual t).bound = 1864813/21772800*(t - 3329760/1864813)^2 := by
  rw [quadratic]
  ring

theorem improved (hRH : RiemannHypothesis) : DistinctBound ((1821503 : ℝ) / 1864813) := by
  have h : (dual (3329760/1864813)).Identities := sd2_identities (3329760/1864813)
  apply (cor63 (inputsM_of_RH hRH) (dual (3329760/1864813)) (wellFormed (3329760/1864813) (by norm_num)) h).mono
  rw [quadratic]
  norm_num

theorem windows (hRH : RiemannHypothesis) :
    LowDyadic ((1821503 : ℝ)/1864813) ∧ LowCumulative ((1821503 : ℝ)/1864813) :=
  record_of_bound hRH (improved hRH)

end Distinct67.FourPowers

theorem candidate_strict_improvement : currentRecordKappa < candidateKappa := by
  norm_num [currentRecordKappa, candidateKappa]

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T) := by
  exact (Distinct67.FourPowers.windows _root_.riemannHypothesis).1

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T := by
  exact (Distinct67.FourPowers.windows _root_.riemannHypothesis).2
end
#print axioms candidate_strict_improvement
#print axioms candidate_critical_line_bound
#print axioms candidate_critical_line_bound_cumulative
