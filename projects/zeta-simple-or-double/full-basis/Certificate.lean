import Hat
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67.FullBasis
open MarkedMixed MarkedGram

def dual (t : ℝ) : DualData := { sd2_dual t with K := 24, detSpec := basis15Spec }

theorem wellFormed (t : ℝ) (ht : 0 ≤ t) : (dual t).WellFormed where
  letters := (sd2_wf t ht).letters
  detValid := basis15Spec_valid
  DMat_half_unit := isUnit_iff_ne_zero.mpr (ne_of_gt G15_spec_real_posDef.det_pos)
  vlen := (sd2_wf t ht).vlen
  Flen := (sd2_wf t ht).Flen
  Ushort := (sd2_wf t ht).Ushort
  Vshort := (sd2_wf t ht).Vshort
  xlen := (sd2_wf t ht).xlen
  Z0psd := (sd2_wf t ht).Z0psd
  Zupsd := (sd2_wf t ht).Zupsd
  Hpsd := (sd2_wf t ht).Hpsd
private theorem sumRange_cast (n : ℕ) (f : ℕ → ℚ) :
    ((sumRange n f : ℚ) : ℝ) = ∑ k ∈ Finset.range n, ((f k : ℚ) : ℝ) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, Finset.sum_range_succ, ih]
private theorem sumFin_cast {n : ℕ} (f : Fin n → ℚ) :
    ((sumFin f : ℚ) : ℝ) = ∑ k : Fin n, ((f k : ℚ) : ℝ) := by
  unfold sumFin
  rw [sumRange_cast]
  have h1 : (∑ k : Fin n, ((f k : ℚ) : ℝ))
      = ∑ k : Fin n, ((if h : k.val < n then f ⟨k.val, h⟩ else 0 : ℚ) : ℝ) :=
    Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => ((if h : k < n then f ⟨k, h⟩ else 0 : ℚ) : ℝ)) n]

def factor : DetectorSpec → ℚ
  | .std j => 2^j
  | .mk1 _ _ => 1

theorem factor_cast (s : DetectorSpec) :
    (factor s : ℝ) = specFactor s (1/2) := by
  cases s <;> norm_num [factor, specFactor]

def gramQ (i k : Fin 24) :=
  factor (basis15Spec i) * factor (basis15Spec k) * G15_ref i k
def col (t : ℚ) (i : Fin 24) := response (basis15Spec i) t
def vec (w : Fin 24 → ℚ) : Matrix (Fin 24) (Fin 1) ℝ := Matrix.of fun i _ => (w i : ℝ)

theorem gram_cast (t : ℝ) (i k : Fin 24) :
    (dual t).DMat (1/2) i k = (gramQ i k : ℝ) := by
  change Q_spec_real (basis15Spec i) (basis15Spec k) (1/2) = _
  rw [Q_spec_real_half_eq_G15, G15_eq_ref, gramQ, Rat.cast_mul, Rat.cast_mul,
    factor_cast, factor_cast]

theorem column_cast (t : ℚ) : (dual t).DeltaMat (1/2) 1 = vec (col t) := by
  show (Matrix.of fun (i : Fin 24) (_ : Fin 1) =>
    DeltaSpec (basis15Spec i) (1/2) 1 (lpKern sd2_L (sd2_v t))) = _
  ext i a
  exact bridge _ (basis15Spec_valid i) t

def sigmaQ (t : ℚ) := 3/4*t^2 - 5/3*t
def objective (t : ℚ) (w : Fin 24 → ℚ) :=
  sumFin (fun i => col t i * w i) - sigmaQ t

theorem evaluate (t : ℚ) (ht : 0 ≤ (t:ℝ)) (w : Fin 24 → ℚ)
    (hw : ∀ i, sumFin (fun k => gramQ i k * w k) = col t i) :
    (dual t).bound = (objective t w : ℝ) := by
  let D : Matrix (Fin 24) (Fin 24) ℝ := (dual t).DMat (1/2)
  have hu : IsUnit D.det := (wellFormed t ht).DMat_half_unit
  have hm : D * vec w = vec (col t) := by
    ext i a
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hw i)
    rw [sumFin_cast] at h
    simp only [Rat.cast_mul] at h
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro k _
    exact congrArg (fun x => x * (w k : ℝ)) (gram_cast t i k)
  have hi : D⁻¹ * vec (col t) = vec w := by
    rw [← hm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hu,
      Matrix.one_mul]
  have hT : Matrix.trace ((dual t).Z0 * (((dual t).DeltaMat (1/2) 1)ᵀ *
      ((dual t).DMat (1/2))⁻¹ * (dual t).DeltaMat (1/2) 1)) =
      (objective t w : ℝ) + (dual t).sigma 1 := by
    rw [column_cast]
    change Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((vec (col t))ᵀ * D⁻¹ * vec (col t))) = _
    rw [Matrix.mul_assoc (vec (col t))ᵀ, hi]
    change Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((vec (col t))ᵀ * vec w)) =
      _ + (sd2_dual t).sigma 1
    rw [Matrix.one_mul, Matrix.trace_fin_one, Matrix.mul_apply, objective, Rat.cast_sub,
      sumFin_cast, sd2_sigma]
    simp only [Matrix.transpose_apply, vec, Matrix.of_apply, Rat.cast_mul]
    unfold sigmaQ
    push_cast
    ring
  have hE : (dual t).epsR 1 = 0 :=
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => Fin.elim0 k
  unfold DualData.bound DualData.bfun
  rw [hT, hE]
  simp
