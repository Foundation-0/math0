import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale reversal and two-path coherence

Throughout the window calculation x = R / ℓ_micro, L = ℓ_macro / ℓ_micro,
a = c₁, b = c₂ / L^q. Sharp means strictly below 1. No physical interpretation
is needed for the proofs. The crossing results refer to the sign after removal
of a strictly positive common factor.
-/
set_option autoImplicit false

namespace Math0.ScaleReversalDuality

theorem positiveRoot {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : n ≠ 0) :
    ∃! x : ℝ, 0 < x ∧ x ^ n = z := by
  let x := z ^ (n : ℝ)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hz _
  have he : x ^ n = z := Real.rpow_inv_natCast_pow hz.le hn
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  intro y hy
  exact (pow_left_strictMonoOn₀ hn).injOn hy.1.le hx.le (hy.2.trans he.symm)

section Windows

noncomputable def phi (p q : ℕ) (a b x : ℝ) : ℝ := a / x ^ p + b * x ^ q

variable {a b x L : ℝ} {p : ℕ}

theorem equalPowersGap (hx : 0 < x) :
    (phi p p a b x) ^ 2 - 4 * a * b = (a / x ^ p - b * x ^ p) ^ 2 := by
  unfold phi
  field_simp
  ring

/-- Includes (1,1) and (2,2). -/
theorem equalPowersBound (hx : 0 < x) :
    4 * a * b ≤ (phi p p a b x) ^ 2 := by
  rw [← sub_nonneg, equalPowersGap hx]
  exact sq_nonneg _

theorem equalPowersAttained (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    ∃! x : ℝ, 0 < x ∧ (phi p p a b x) ^ 2 = 4 * a * b := by
  obtain ⟨s, ⟨hs, he⟩, hu⟩ := positiveRoot (div_pos ha hb) (n := p * 2) (by omega)
  have balance (y : ℝ) (hy : 0 < y) :
      (phi p p a b y) ^ 2 = 4 * a * b ↔ y ^ (p * 2) = a / b := by
    rw [← sub_eq_zero, equalPowersGap hy, sq_eq_zero_iff, sub_eq_zero, pow_mul]
    field_simp
    constructor <;> intro h <;> linarith
  exact ⟨s, ⟨hs, (balance s hs).mpr he⟩,
    fun y h => hu y ⟨h.1, (balance y h.1).mp h.2⟩⟩

/-- Strict threshold written without radicals. Its forward implication rules
out *every* sharp scale at and below critical separation. -/
theorem equalPowersSharp (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hp : 0 < p) :
    (∃ x : ℝ, 0 < x ∧ phi p p a (b / L ^ p) x < 1) ↔ 4 * a * b < L ^ p := by
  have cut : 4 * a * (b / L ^ p) < 1 ↔ 4 * a * b < L ^ p := by
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hL _), one_mul]
  rw [← cut]
  have crit (y : ℝ) (hy : 0 < y) :
      (phi p p a (b / L ^ p) y) ^ 2 < 1 ↔ phi p p a (b / L ^ p) y < 1 := by
    have h : 0 < phi p p a (b / L ^ p) y := by unfold phi; positivity
    simpa using pow_lt_pow_iff_left₀ h.le (show (0 : ℝ) ≤ 1 by norm_num) (n := 2) (by decide)
  constructor
  · rintro ⟨y, hy, h⟩
    exact lt_of_le_of_lt (equalPowersBound hy) ((crit y hy).mpr h)
  · intro h
    obtain ⟨s, ⟨hs, he⟩, _⟩ := equalPowersAttained ha (div_pos hb (pow_pos hL _)) hp
    exact ⟨s, hs, (crit s hs).mp (he.trans_lt h)⟩

theorem weightedGap (hx : 0 < x) :
    4 * (phi 1 2 a b x) ^ 3 - 27 * a ^ 2 * b =
      (a / x - 2 * b * x ^ 2) ^ 2 * (4 * (a / x) + b * x ^ 2) := by
  unfold phi
  rw [pow_one]
  field_simp
  ring

theorem weightedBound (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    27 * a ^ 2 * b ≤ 4 * (phi 1 2 a b x) ^ 3 := by
  rw [← sub_nonneg, weightedGap hx]
  positivity

theorem weightedAttained (ha : 0 < a) (hb : 0 < b) :
    ∃! x : ℝ, 0 < x ∧ 4 * (phi 1 2 a b x) ^ 3 = 27 * a ^ 2 * b := by
  obtain ⟨s, ⟨hs, he⟩, hu⟩ := positiveRoot (div_pos ha (show 0 < 2 * b by positivity))
    (n := 3) (by decide)
  have balance (y : ℝ) (hy : 0 < y) :
      4 * (phi 1 2 a b y) ^ 3 = 27 * a ^ 2 * b ↔ y ^ 3 = a / (2 * b) := by
    have ht : 0 < 4 * (a / y) + b * y ^ 2 := by positivity
    rw [← sub_eq_zero, weightedGap hy, mul_eq_zero, or_iff_left ht.ne',
        sq_eq_zero_iff, sub_eq_zero]
    field_simp
    constructor <;> intro h <;> linarith
  exact ⟨s, ⟨hs, (balance s hs).mpr he⟩,
    fun y h => hu y ⟨h.1, (balance y h.1).mp h.2⟩⟩

theorem weightedSharp (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) :
    (∃ x : ℝ, 0 < x ∧ phi 1 2 a (b / L ^ 2) x < 1) ↔ 27 * a ^ 2 * b < 4 * L ^ 2 := by
  have cut : 27 * a ^ 2 * (b / L ^ 2) < 4 ↔ 27 * a ^ 2 * b < 4 * L ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hL _)]
  rw [← cut]
  have crit (y : ℝ) (hy : 0 < y) :
      4 * (phi 1 2 a (b / L ^ 2) y) ^ 3 < 4 ↔ phi 1 2 a (b / L ^ 2) y < 1 := by
    have h : 0 < phi 1 2 a (b / L ^ 2) y := by unfold phi; positivity
    have e := pow_lt_pow_iff_left₀ h.le (show (0 : ℝ) ≤ 1 by norm_num) (n := 3) (by decide)
    rw [one_pow] at e
    rw [← e]
    constructor <;> intro h₀ <;> linarith
  constructor
  · rintro ⟨y, hy, h⟩
    exact lt_of_le_of_lt (weightedBound ha (by positivity) hy) ((crit y hy).mpr h)
  · intro h
    obtain ⟨s, ⟨hs, he⟩, _⟩ := weightedAttained ha (div_pos hb (pow_pos hL 2))
    exact ⟨s, hs, (crit s hs).mp (he.trans_lt h)⟩

theorem noInfraredRounding {p y : ℝ} (hp : 0 < p) (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    a / y ^ p + b * y ^ (0 : ℝ) < a / x ^ p + b * x ^ (0 : ℝ) := by
  simp only [Real.rpow_zero, mul_one, add_lt_add_iff_right]
  exact div_lt_div_of_pos_left ha (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy hp)

end Windows

section Reversals

variable {a b c d x : ℝ}

/-- A positive monomial ratio covers arbitrary distinct power exponents
after ordering the two terms. -/
theorem twoTermFlip (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∃! t : ℝ, 0 < t ∧ a * t ^ d - b = 0 ∧
      (∀ y : ℝ, 0 < y → y < t → a * y ^ d - b < 0) ∧
      (∀ y : ℝ, t < y → 0 < a * y ^ d - b) := by
  let t := (b / a) ^ d⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
  have he : a * t ^ d = b := by
    unfold t
    rw [Real.rpow_inv_rpow (div_pos hb ha).le hd.ne', mul_div_cancel₀ _ ha.ne']
  refine ⟨t, ⟨ht, sub_eq_zero.mpr he, ?_, ?_⟩, ?_⟩
  · intro y hy h
    exact sub_neg.mpr ((mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy.le h hd) ha).trans_eq he)
  · intro y h
    exact sub_pos.mpr (he.symm.trans_lt (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le h hd) ha))
  · intro y hy
    apply (Real.strictMonoOn_rpow_Ici_of_exponent_pos hd).injOn hy.1.le ht.le
    exact mul_left_cancel₀ ha.ne' ((sub_eq_zero.mp hy.2.1).trans he.symm)

/-- Strictly decreasing positive two-kernel control, in the inverse scale. -/
theorem sameSignControl {e y : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hx : 0 < x) (hxy : x < y) :
    0 < a / y ^ d + b / y ^ e ∧ a / y ^ d + b / y ^ e < a / x ^ d + b / x ^ e := by
  have hy := hx.trans hxy
  exact ⟨add_pos (div_pos ha (Real.rpow_pos_of_pos hy _)) (div_pos hb (Real.rpow_pos_of_pos hy _)),
    add_lt_add (div_lt_div_of_pos_left ha (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy hd))
      (div_lt_div_of_pos_left hb (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy he))⟩

noncomputable def quad (a b c x : ℝ) := a * x ^ 2 - b * x + c

theorem discriminantIdentity (a b c x : ℝ) :
    4 * a * quad a b c x = (2 * a * x - b) ^ 2 + (4 * a * c - b ^ 2) := by
  unfold quad
  ring

theorem negativeWellIff (ha : 0 < a) (hb : 0 < b) :
    (∃ x : ℝ, 0 < x ∧ quad a b c x < 0) ↔ 4 * a * c < b ^ 2 := by
  have h₄ : 0 < 4 * a := by positivity
  constructor
  · rintro ⟨x, _, h⟩
    have he := mul_neg_of_pos_of_neg h₄ h
    rw [discriminantIdentity] at he
    linarith [sq_nonneg (2 * a * x - b)]
  · intro h
    refine ⟨b / (2 * a), by positivity, ?_⟩
    rw [← mul_lt_mul_iff_of_pos_left h₄, mul_zero, discriminantIdentity,
      mul_div_cancel₀ _ (show 2 * a ≠ 0 by positivity), sub_self]
    linarith

theorem subcriticalPositive (ha : 0 < a) (h : b ^ 2 < 4 * a * c) :
    0 < quad a b c x := by
  rw [← mul_lt_mul_iff_of_pos_left (show 0 < 4 * a by positivity), mul_zero,
      discriminantIdentity]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h)

theorem criticalTouch (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 = 4 * a * c) :
    0 < b / (2 * a) ∧ ∀ y : ℝ, 0 ≤ quad a b c y ∧
      (quad a b c y = 0 ↔ y = b / (2 * a)) := by
  refine ⟨by positivity, ?_⟩
  intro y
  have h₄ : 0 < 4 * a := by positivity
  have hid := discriminantIdentity a b c y
  rw [← h, sub_self, add_zero] at hid
  constructor
  · exact nonneg_of_mul_nonneg_right (hid.ge.trans' (sq_nonneg _)) h₄
  · rw [← mul_eq_zero_iff_left h₄.ne', hid, sq_eq_zero_iff, sub_eq_zero,
      eq_div_iff (show 2 * a ≠ 0 by positivity), mul_comm y]

/-- The sign specification includes every positive input and both actual roots.
It is a theorem about the scalar sign and makes no spectral binding claim. -/
def DoubleReversal (a b c : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ y : ℝ,
    (quad a b c y = 0 ↔ y = u ∨ y = v) ∧
    (quad a b c y < 0 ↔ u < y ∧ y < v) ∧
    (0 < quad a b c y ↔ y < u ∨ v < y)

theorem doubleReversalIff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    DoubleReversal a b c ↔ 4 * a * c < b ^ 2 := by
  constructor
  · rintro ⟨u, v, hu, huv, hf⟩
    apply (negativeWellIff ha hb).mp
    obtain ⟨y, hy, hy'⟩ := exists_between huv
    exact ⟨y, hu.trans hy, (hf y).2.1.mpr ⟨hy, hy'⟩⟩
  · intro h
    let s := Real.sqrt (b ^ 2 - 4 * a * c)
    let u := (b - s) / (2 * a)
    let v := (b + s) / (2 * a)
    have hs : 0 < s := Real.sqrt_pos_of_pos (sub_pos.mpr h)
    have hs' : s < b := (Real.sqrt_lt' hb).mpr (sub_lt_self _ (by positivity))
    have hu : 0 < u := div_pos (sub_pos.mpr hs') (by positivity)
    have huv : u < v := (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * a)).mpr (by linarith)
    refine ⟨u, v, hu, huv, ?_⟩
    intro y
    have fac : quad a b c y = a * ((y - u) * (y - v)) := by
      have he : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (sub_pos.mpr h).le
      unfold quad u v
      field_simp
      linarith
    rw [fac]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_eq_zero, or_iff_right ha.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · have hneg (z : ℝ) : a * z < 0 ↔ z < 0 := by
        simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left ha (b := z) (c := 0))
      rw [hneg, mul_neg_iff]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨sub_pos.mp h₁, sub_neg.mp h₂⟩
        · linarith
      · exact fun hy => .inl ⟨sub_pos.mpr hy.1, sub_neg.mpr hy.2⟩
    · rw [mul_pos_iff_of_pos_left ha, mul_pos_iff]
      constructor
      · rintro (⟨_, hv⟩ | ⟨hu', _⟩)
        · exact .inr (sub_pos.mp hv)
        · exact .inl (sub_neg.mp hu')
      · rintro (hy | hy)
        · exact .inr ⟨sub_neg.mpr hy, sub_neg.mpr (hy.trans huv)⟩
        · exact .inl ⟨sub_pos.mpr (huv.trans hy), sub_pos.mpr hy⟩

noncomputable def risk (a b x : ℝ) := (a * x ^ 2 + b) / (1 + x) ^ 2

theorem riskExcess (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    risk a b x - risk a b (b / a) = (a * x - b) ^ 2 / ((a + b) * (1 + x) ^ 2) := by
  unfold risk
  field_simp
  ring

theorem riskMinUnique (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hne : x ≠ b / a) :
    risk a b (b / a) < risk a b x := by
  have h : a * x - b ≠ 0 := by
    rw [sub_ne_zero, mul_comm]
    exact mt (eq_div_iff ha.ne').mpr hne
  rw [← sub_pos, riskExcess ha hb hx]
  exact div_pos (sq_pos_of_ne_zero h) (by positivity)

end Reversals

/-- The Hermitian matrix with diagonal p,q and upper right entry x + i y. -/
structure H2 where
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ

namespace H2

variable (M N : H2)

/-- Full Hermitian quadratic form at (r + i s, u + i v). -/
noncomputable def form (r s u v : ℝ) : ℝ :=
  M.p * (r ^ 2 + s ^ 2) +
  2 * (r * (M.x * u - M.y * v) + s * (M.x * v + M.y * u)) +
  M.q * (u ^ 2 + v ^ 2)

def PSD : Prop := ∀ r s u v : ℝ, 0 ≤ M.form r s u v

noncomputable def coherence : ℝ := M.x ^ 2 + M.y ^ 2

theorem coherenceNonneg : 0 ≤ M.coherence := by unfold coherence; positivity

theorem coherenceZero : M.coherence = 0 ↔ M.x = 0 ∧ M.y = 0 := by
  unfold coherence
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

theorem diagonalNonneg (h : M.PSD) : 0 ≤ M.p ∧ 0 ≤ M.q := by
  constructor
  · simpa [form] using h 1 0 0 0
  · simpa [form] using h 0 0 1 0

theorem detNonneg (h : M.PSD) : M.coherence ≤ M.p * M.q := by
  obtain ⟨hp, hq⟩ := M.diagonalNonneg h
  rcases hq.eq_or_lt with h₀ | hpos
  · have ht := h M.coherence 0 (-(M.p + 1) * M.x) ((M.p + 1) * M.y)
    unfold form at ht
    rw [← h₀] at ht ⊢
    rw [mul_zero]
    by_contra! hn
    have hn' : 0 < (M.p + 2) * M.coherence ^ 2 := by positivity
    unfold coherence at ht hn'
    linarith
  · have ht := h M.q 0 (-M.x) M.y
    apply le_of_mul_le_mul_left _ hpos
    unfold form at ht
    unfold coherence
    linarith

theorem psdIff : M.PSD ↔ 0 ≤ M.p ∧ 0 ≤ M.q ∧ M.coherence ≤ M.p * M.q := by
  refine ⟨fun h => ⟨(M.diagonalNonneg h).1, (M.diagonalNonneg h).2, M.detNonneg h⟩, ?_⟩
  rintro ⟨hp, hq, hd⟩ r s u v
  rcases hp.eq_or_lt with h₀ | hpos
  · rw [← h₀, zero_mul] at hd
    obtain ⟨hx, hy⟩ := M.coherenceZero.mp (le_antisymm hd M.coherenceNonneg)
    simpa [form, ← h₀, hx, hy] using
      mul_nonneg hq (add_nonneg (sq_nonneg u) (sq_nonneg v))
  · have hr := sq_nonneg (M.p * r + M.x * u - M.y * v)
    have hs := sq_nonneg (M.p * s + M.x * v + M.y * u)
    have hdet := mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (sq_nonneg u) (sq_nonneg v))
    unfold coherence at hdet
    apply nonneg_of_mul_nonneg_right _ hpos
    unfold form
    linarith

noncomputable def visibility := 2 * Real.sqrt M.coherence
noncomputable def predictability := |M.p - M.q|

theorem visibilitySq : M.visibility ^ 2 = 4 * M.coherence := by
  unfold visibility
  rw [mul_pow, Real.sq_sqrt M.coherenceNonneg]
  ring

/-- The two-path predictability inequality. -/
theorem waveParticle (h : M.PSD) (htr : M.p + M.q = 1) :
    M.predictability ^ 2 + M.visibility ^ 2 ≤ 1 := by
  rw [predictability, sq_abs, visibilitySq]
  linarith [M.detNonneg h, congrArg (fun z : ℝ => z ^ 2) htr]

/-- Removing the trace normalization exhibits exactly the same determinant
in the path and residual inequalities. -/
theorem normalizedGap (htr : 0 < M.p + M.q) :
    (M.p + M.q) ^ 2 *
      (1 - (M.predictability / (M.p + M.q)) ^ 2 - (M.visibility / (M.p + M.q)) ^ 2) =
      4 * (M.p * M.q - M.coherence) := by
  rw [div_pow, div_pow, predictability, sq_abs, visibilitySq]
  field_simp
  ring

/-- Pure marker contrast p |0⟩⟨0| - q |w⟩⟨w| in the marker span, with
w = (√t, √(1-t)). Here t is the squared marker overlap. -/
noncomputable def detector (t : ℝ) : H2 :=
  ⟨M.p - M.q * t, -(M.q * (1 - t)), -(M.q * Real.sqrt t * Real.sqrt (1 - t)), 0⟩

noncomputable def characteristic (z : ℝ) : ℝ := (z - M.p) * (z - M.q) - M.coherence

theorem detectorPolynomial {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℝ) :
    (M.detector t).characteristic z =
      z ^ 2 - (M.p - M.q) * z - M.p * M.q * (1 - t) := by
  simp only [characteristic, coherence, detector, neg_sq, mul_pow,
    Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]
  ring

/-- The trace norm is the sum of absolute eigenvalues. Its square, plus
the squared visibility after the marker coupling, is at most one. -/
theorem detectorBound (h : M.PSD) (htr : M.p + M.q = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ lo hi : ℝ, lo ≤ 0 ∧ 0 ≤ hi ∧
      (∀ z : ℝ, (M.detector t).characteristic z = (z - lo) * (z - hi)) ∧
      (|lo| + |hi|) ^ 2 = 1 - 4 * M.p * M.q * t ∧
      (|lo| + |hi|) ^ 2 + (M.visibility * Real.sqrt t) ^ 2 ≤ 1 := by
  obtain ⟨hp, hq⟩ := M.diagonalNonneg h
  have hsum : (M.p + M.q) ^ 2 = 1 := by rw [htr, one_pow]
  have hg : (M.p - M.q) ^ 2 ≤ 1 - 4 * M.p * M.q * t := by
    linarith [mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr ht')]
  let d := Real.sqrt (1 - 4 * M.p * M.q * t)
  have hd : d ^ 2 = 1 - 4 * M.p * M.q * t := Real.sq_sqrt ((sq_nonneg _).trans hg)
  have hd' : |M.p - M.q| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hg
  let lo := (M.p - M.q - d) / 2
  let hi := (M.p - M.q + d) / 2
  have hl : lo ≤ 0 := by unfold lo; linarith [(abs_le.mp hd').2]
  have hh : 0 ≤ hi := by unfold hi; linarith [(abs_le.mp hd').1]
  have he : (|lo| + |hi|) ^ 2 = 1 - 4 * M.p * M.q * t := by
    rw [abs_of_nonpos hl, abs_of_nonneg hh, ← hd]
    unfold lo hi
    ring
  refine ⟨lo, hi, hl, hh, ?_, he, ?_⟩
  · intro z
    rw [detectorPolynomial M ht ht']
    unfold lo hi
    linarith
  · rw [he, mul_pow, visibilitySq, Real.sq_sqrt ht]
    linarith [mul_le_mul_of_nonneg_right (M.detNonneg h) ht]

/-- Per-outcome bound for a subnormalized path block. -/
theorem subnormalizedBound (h : M.PSD) :
    |M.p - M.q| ^ 2 + 4 * M.coherence ≤ (M.p + M.q) ^ 2 := by
  rw [sq_abs]
  linarith [M.detNonneg h]

/-- Two detector outcomes, with complex coherences added before taking their
modulus. The two PSD hypotheses allow arbitrary mixed conditional path blocks.
No assumption of pure markers or of rank-one detector effects is needed. -/
theorem mixedDetectorBound (hm : M.PSD) (hn : N.PSD) (htr : M.p + M.q + (N.p + N.q) = 1) :
    (|M.p - M.q| + |N.p - N.q|) ^ 2 +
      4 * ((M.x + N.x) ^ 2 + (M.y + N.y) ^ 2) ≤ 1 := by
  obtain ⟨hmp, hmq⟩ := M.diagonalNonneg hm
  obtain ⟨hnp, hnq⟩ := N.diagonalNonneg hn
  let a := |M.p - M.q|
  let b := |N.p - N.q|
  let d := a * b + 4 * (M.x * N.x + M.y * N.y)
  have hm' : a ^ 2 + 4 * M.coherence ≤ (M.p + M.q) ^ 2 := M.subnormalizedBound hm
  have hn' : b ^ 2 + 4 * N.coherence ≤ (N.p + N.q) ^ 2 := N.subnormalizedBound hn
  have hprod : d ^ 2 ≤ ((M.p + M.q) * (N.p + N.q)) ^ 2 := by
    rw [mul_pow]
    have hnonneg : 0 ≤ b ^ 2 + 4 * N.coherence := by unfold coherence; positivity
    apply le_trans _ (mul_le_mul hm' hn' hnonneg (sq_nonneg _))
    unfold d coherence
    linarith [sq_nonneg (a * N.x - b * M.x), sq_nonneg (a * N.y - b * M.y),
      sq_nonneg (M.x * N.y - M.y * N.x)]
  have hd : d ≤ (M.p + M.q) * (N.p + N.q) := by
    have he := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at he
    exact (le_abs_self _).trans he
  have hsum : (M.p + M.q + (N.p + N.q)) ^ 2 = 1 := by rw [htr, one_pow]
  change (a + b) ^ 2 + _ ≤ _
  unfold d at hd
  unfold coherence at hm' hn'
  linarith

/-- Off-diagonal attenuation by a real factor. -/
noncomputable def dephase (t : ℝ) : H2 := ⟨M.p, M.q, t * M.x, t * M.y⟩

theorem dephaseCoherence (t : ℝ) : (M.dephase t).coherence = t ^ 2 * M.coherence := by
  simp only [coherence, dephase]
  ring

theorem dephasePSD (h : M.PSD) {t : ℝ} (ht : t ^ 2 ≤ 1) : (M.dephase t).PSD := by
  obtain ⟨hp, hq, hd⟩ := M.psdIff.mp h
  apply (M.dephase t).psdIff.mpr
  refine ⟨hp, hq, ?_⟩
  rw [dephaseCoherence]
  exact (mul_le_of_le_one_left M.coherenceNonneg ht).trans hd

/-- Unread projective measurement and its two subnormalized branches. -/
noncomputable def pinch : H2 := M.dephase 0
noncomputable def branch : Bool → H2
  | false => ⟨M.p, 0, 0, 0⟩
  | true => ⟨0, M.q, 0, 0⟩

theorem branchOutcomes (h : M.PSD) (htr : M.p + M.q = 1) :
    (∀ i : Bool, (M.branch i).PSD) ∧
      ((M.branch false).p + (M.branch false).q) +
      ((M.branch true).p + (M.branch true).q) = 1 := by
  obtain ⟨hp, hq⟩ := M.diagonalNonneg h
  constructor
  · intro i
    rw [psdIff]
    cases i <;> simp [branch, coherence, hp, hq]
  · simpa [branch] using htr

theorem pinchBranches (r s u v : ℝ) :
    M.pinch.form r s u v =
      (M.branch false).form r s u v + (M.branch true).form r s u v := by
  simp [pinch, dephase, branch, form]

theorem pinchKills :
    M.pinch = ⟨M.p, M.q, 0, 0⟩ ∧ M.pinch.visibility = 0 ∧
      M.pinch.pinch = M.pinch := by
  simp [pinch, dephase, visibility, coherence]

theorem pinchStrict (h : M.x ≠ 0 ∨ M.y ≠ 0) : M.pinch.coherence < M.coherence := by
  have hne : M.coherence ≠ 0 := fun hz => h.elim
    (fun hx => hx (M.coherenceZero.mp hz).1) (fun hy => hy (M.coherenceZero.mp hz).2)
  rw [pinch, dephaseCoherence, zero_pow (by decide : 2 ≠ 0), zero_mul]
  exact M.coherenceNonneg.lt_of_ne hne.symm

theorem pinchFiber : M.pinch = N.pinch ↔ M.p = N.p ∧ M.q = N.q := by
  simp [pinch, dephase]

theorem pinchPSD (h : M.PSD) : M.pinch.PSD := M.dephasePSD h (by norm_num)

theorem uniformUpdateResidual {a b c : ℝ} (h : (H2.mk (1 - a ^ 2) (1 - b ^ 2) c 0).PSD) :
    c ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  simpa [coherence] using (H2.mk (1 - a ^ 2) (1 - b ^ 2) c 0).detNonneg h

end H2
end Math0.ScaleReversalDuality
