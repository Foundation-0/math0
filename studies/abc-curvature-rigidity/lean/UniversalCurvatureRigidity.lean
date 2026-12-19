import Mathlib
import New.Zeta.CastelnuovoSeveri
import New.Vojta.Abc.WittVanishingOnLine
import New.Vojta.AuxiliaryPolynomial.Gibbs

/-!
# Full-norm digit lifts and curvature
All differences of profiles below are interpreted through the Haar pairing.
The cone itself only needs addition and nonnegative scaling.
-/

set_option autoImplicit false
noncomputable section

namespace CurvatureRigidity
open Discrete CatZeroCone NumberField ModP ModP.DigitProfile FiltrationCone
open scoped NNReal RealInnerProductSpace

variable {F κ α : Type} [Field F] [NumberField F] [Fintype κ]
  {X : FiltrationCone F} {a b c : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F}
  {Z : SampleSpace → α}

/-- The squared Haar distance, defined without subtracting digit profiles. -/
def haarSq (b c : κ → DigitProfile) : ℝ :=
  profileInner b b + profileInner c c - 2 * profileInner b c

/-- The excess of the pairing over additivity. -/
def defect {Y : Type*} [CatZeroCone Y] (x y z : Y) : ℝ :=
  ⟪x, y ∔ z⟫ - (⟪x, y⟫ + ⟪x, z⟫)

/-- Exact remainder formula with a free test point. Zero energy forces both
coincidence of the points and vanishing excess. -/
theorem universal_curvature_rigidity (h : X.HasFullNorm a V) (hb : b ≤ a) (hc : c ≤ a)
    (z : X) :
    let x := X.digitPoint b V
    let y := X.digitPoint c V
    0 ≤ defect x y z ∧
    dist x (y ∔ z) ^ 2 + 2 * defect x y z =
      haarSq b c + ‖z‖ ^ 2 - 2 * (⟪x, z⟫ - ⟪y, z⟫) := by
  dsimp only
  refine ⟨sub_nonneg.mpr (inner_add_inner_le ..), ?_⟩
  rw [dist_sq_eq, norm_coneAdd_sq, (h.of_le hb).norm_sq_eq, (h.of_le hc).norm_sq_eq,
    defect, h.inner_digitPoint_of_le hb hc, haarSq]
  ring

theorem digit_distance (h : X.HasFullNorm a V) (hb : b ≤ a) (hc : c ≤ a) :
    dist (X.digitPoint b V) (X.digitPoint c V) ^ 2 = haarSq b c := by
  simpa [defect] using (universal_curvature_rigidity h hb hc 0).2

/-- The Haar energy controls the actual residual, including the equality case. -/
theorem haar_entropy_energy (h : X.HasFullNorm a V) (hb : b ≤ a) (hc : c ≤ a)
    (hz : Uniform Z) (knows : V.FactorsThrough Z) (t : ℝ≥0) :
    let x := X.digitPoint b V
    let y := X.digitPoint c V
    let z := t • info X Z
    let Q := haarSq b c + (t : ℝ) ^ 2 * entropy Z -
      2 * (t : ℝ) * (profileMass b - profileMass c)
    dist x (y ∔ z) ^ 2 = Q ∧ (Q = 0 ↔ x = y ∔ z) := by
  obtain ⟨_, eq⟩ := universal_curvature_rigidity h hb hc (t • info X Z)
  rw [CatZeroCone.norm_smul, mul_pow, ModP.norm_info_sq hz.dependsOnFinite,
    CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
    (h.of_le hb).inner_digitPoint_info hz knows, (h.of_le hc).inner_digitPoint_info hz knows,
    ← mul_sub, ← mul_assoc] at eq
  have splits : Splits (X.digitPoint b V) (X.digitPoint c V) (info X Z) :=
    (hz.splits_oppositeInfo (dependsOnVar_digitPoint.mono knows)).of_isOpposite
      hz.isOpposite_oppositeInfo (hz.splits_oppositeInfo (dependsOnVar_digitPoint.mono knows))
  rw [defect, (splits.smul t).rotate, sub_self, mul_zero, add_zero] at eq
  dsimp only
  exact ⟨eq, by rw [← eq]; simp⟩

/-- Parseval and the exact criterion for a lift to recover the information point. -/
theorem arithmetic_parseval (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) :
    ‖info X Z‖ ^ 2 = entropy Z ∧
    dist (X.digitPoint a V) (info X Z) ^ 2 =
      profileInner a a + entropy Z - 2 * profileMass a ∧
    (X.digitPoint a V = info X Z ↔ profileInner a a + entropy Z = 2 * profileMass a) := by
  refine ⟨ModP.norm_info_sq hz.dependsOnFinite, ?_⟩
  have eq := haar_entropy_energy h le_rfl (c := 0) (by simp) hz knows 1
  have residual : dist (X.digitPoint a V) (info X Z) ^ 2 =
      profileInner a a + entropy Z - 2 * profileMass a := by
    simpa [haarSq, digitPoint_zero, ← profileInner_one_right] using eq.1
  refine ⟨residual, ?_⟩
  conv_rhs => rw [← sub_eq_zero, ← residual]
  simp

/-- The entropy Cauchy–Schwarz bound has no nonzero-denominator assumption. -/
theorem mass_sq_le (h : X.HasFullNorm a V) (hz : Uniform Z) (knows : V.FactorsThrough Z) :
    profileMass a ^ 2 ≤ (∑ k, logInner (a k) (a k)) * entropy Z := by
  have bound : profileMass a ≤ ‖info X Z‖ * ‖X.digitPoint a V‖ := by
    apply Real.le_mul_of_forall_two_mul_le_sq_add_sq (CatZeroCone.norm_nonneg _)
      (CatZeroCone.norm_nonneg _)
    intro t
    have u := (sq_nonneg _).trans
      (haar_entropy_energy h le_rfl (c := 0) (by simp) hz knows t).1.le
    simp only [haarSq, profileInner_zero_left, profileInner_zero_right,
      ← profileInner_one_right, add_zero, mul_zero, sub_zero] at u
    rw [mul_pow, ModP.norm_info_sq hz.dependsOnFinite, h.norm_sq_eq]
    rw [profileInner_one_right] at u
    linarith
  have pos : 0 ≤ profileMass a := profileInner_nonneg a 1
  have sqle := pow_le_pow_left₀ pos bound 2
  rwa [mul_pow, ModP.norm_info_sq hz.dependsOnFinite, h.norm_sq_eq, mul_comm,
    profileInner] at sqle

/-- Every signed finite combination has a metric realization. Positive and
negative coefficients are accumulated separately before lifting to the cone. -/
theorem signed_gram_energy {ι : Type} [Fintype ι] (h : X.HasFullNorm a V)
    (hz : Uniform Z) (knows : V.FactorsThrough Z)
    (f : ι → κ → DigitProfile) (le : ∀ i, f i ≤ a)
    (w : ι → ℝ) (t : ℝ≥0) :
    let P := ∑ i, (w i).toNNReal • f i
    let N := ∑ i, (-w i).toNNReal • f i
    dist (X.digitPoint P V) (X.digitPoint N V ∔ t • info X Z) ^ 2 =
      (∑ i, w i * ∑ j, w j * profileInner (f i) (f j)) + (t : ℝ)^2 * entropy Z -
        2 * (t : ℝ) * ∑ i, w i * profileMass (f i) := by
  let U (u : ι → ℝ≥0) := ∑ i, u i • f i
  let p := fun i => (w i).toNNReal
  let n := fun i => (-w i).toNNReal
  have cap (u : ι → ℝ≥0) : U u ≤ (∑ i, u i) • a := by
    rw [Finset.sum_smul]
    exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (le i) zero_le
  have full : X.HasFullNorm (U p + U n) V := by
    have bound := add_le_add (cap p) (cap n)
    rw [← add_smul] at bound
    exact h.of_le_smul bound
  have hp : U p ≤ U p + U n := by simp
  have hn : U n ≤ U p + U n := by simp
  have diff (g : κ → DigitProfile) :
      profileInner (U p) g - profileInner (U n) g = ∑ i, w i * profileInner (f i) g := by
    rw [profileInner_sum_left (full.of_le hp).isCompactlySupported,
      profileInner_sum_left (full.of_le hn).isCompactlySupported, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [profileInner_smul_left, profileInner_smul_left, ← sub_mul]
      simp [p, n]
  have gram : haarSq (U p) (U n) = ∑ i, w i * ∑ j, w j * profileInner (f i) (f j) := by
    calc
      _ = (profileInner (U p) (U p) - profileInner (U n) (U p)) -
          (profileInner (U p) (U n) - profileInner (U n) (U n)) := by
          rw [haarSq, profileInner_comm (U n) (U p)]
          ring
      _ = _ := by
        rw [diff, diff, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, profileInner_comm (f i) (U p), profileInner_comm (f i) (U n), diff]
        simp_rw [profileInner_comm (f i)]
  have mass : profileMass (U p) - profileMass (U n) = ∑ i, w i * profileMass (f i) := diff 1
  exact (haar_entropy_energy full hp hn hz knows t).1.trans (by rw [gram, mass])

/-- Positive semidefiniteness with an unrestricted signed coefficient of information. -/
theorem augmented_gram_psd {ι : Type} [Fintype ι] (h : X.HasFullNorm a V)
    (hz : Uniform Z) (knows : V.FactorsThrough Z)
    (f : ι → κ → DigitProfile) (le : ∀ i, f i ≤ a) (w : ι → ℝ) (t : ℝ) :
    0 ≤ (∑ i, w i * ∑ j, w j * profileInner (f i) (f j)) + t^2 * entropy Z -
      2 * t * ∑ i, w i * profileMass (f i) := by
  rcases le_total 0 t with pos | neg
  · exact (sq_nonneg _).trans_eq (signed_gram_energy h hz knows f le w ⟨t, pos⟩)
  · have u : 0 ≤ (∑ i, (-w) i * ∑ j, (-w) j * profileInner (f i) (f j)) +
        (-t)^2 * entropy Z - 2 * (-t) * ∑ i, (-w) i * profileMass (f i) :=
      (sq_nonneg _).trans_eq (signed_gram_energy h hz knows f le (-w) ⟨-t, neg_nonneg.mpr neg⟩)
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg, neg_sq] using u

/-- Exact Bessel remainder for any solution of the normal equations. Equal
energies characterize a cone identity, even for a singular Gram matrix. -/
theorem information_bessel {ι : Type} [Fintype ι] (h : X.HasFullNorm a V)
    (hz : Uniform Z) (knows : V.FactorsThrough Z)
    (f : ι → κ → DigitProfile) (le : ∀ i, f i ≤ a) (w : ι → ℝ)
    (normal : ∀ i, (∑ j, w j * profileInner (f i) (f j)) = profileMass (f i)) :
    let P := ∑ i, (w i).toNNReal • f i
    let N := ∑ i, (-w i).toNNReal • f i
    let energy := ∑ i, w i * profileMass (f i)
    energy ≤ entropy Z ∧
      (energy = entropy Z ↔ X.digitPoint P V = X.digitPoint N V ∔ info X Z) := by
  have eq := signed_gram_energy h hz knows f le w 1
  simp only [one_smul, normal, NNReal.coe_one, one_pow, one_mul, mul_one] at eq
  dsimp only
  have gap : entropy Z - (∑ i, w i * profileMass (f i)) =
      dist (X.digitPoint (∑ i, (w i).toNNReal • f i) V)
        (X.digitPoint (∑ i, (-w i).toNNReal • f i) V ∔ info X Z) ^ 2 := by
    rw [eq]
    ring
  refine ⟨sub_nonneg.mp (gap.symm ▸ sq_nonneg _), ?_⟩
  rw [eq_comm, ← sub_eq_zero, gap]
  simp

/-- Information translation costs no ordinary adelic height. Retaining the
mass difference improves the Lipschitz estimate in the original metric. -/
theorem height_variation (h : X.HasFullNorm a V) (hb : b ≤ a) (hc : c ≤ a)
    (hz : Uniform Z) (knows : V.FactorsThrough Z) (Λ t : ℝ≥0) :
    (lipschitzHeight Λ (X.digitPoint b V) - lipschitzHeight Λ (X.digitPoint c V)) ^ 2 ≤
      (Λ : ℝ) ^ 2 * (haarSq b c + (t : ℝ) ^ 2 * entropy Z -
        2 * (t : ℝ) * (profileMass b - profileMass c)) := by
  let x := X.digitPoint b V
  let y := X.digitPoint c V
  let w := y ∔ t • info X Z
  have same : lipschitzHeight Λ w = lipschitzHeight Λ y := by
    refine le_antisymm ?_ (lipschitzHeight_le_coneAdd_smul_info hz
      (dependsOnVar_digitPoint.mono knows) t)
    unfold w
    grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_info]
    simp
  have bound : |lipschitzHeight Λ x - lipschitzHeight Λ w| ≤ (Λ : ℝ) * dist x w := by
    have left := lipschitzHeight_le_add_dist (Λ := Λ) (x := x) (y := w) (T := 0)
    have right := lipschitzHeight_le_add_dist (Λ := Λ) (x := w) (y := x) (T := 0)
    rw [dist_comm] at right
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [same] at bound
  have sqle := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs, mul_pow] at sqle
  exact sqle.trans (mul_le_mul_of_nonneg_left
    (haar_entropy_energy h hb hc hz knows t).1.le (sq_nonneg _))

/-- The squared speed transverse to information controls height variation. -/
theorem height_rigidity (h : X.HasFullNorm a V) (hb : b ≤ a) (hc : c ≤ a)
    (hz : Uniform Z) (knows : V.FactorsThrough Z) (Λ : ℝ≥0) (pos : 0 < entropy Z) :
    (lipschitzHeight Λ (X.digitPoint b V) - lipschitzHeight Λ (X.digitPoint c V)) ^ 2 ≤
      (Λ : ℝ) ^ 2 * (haarSq b c - (profileMass b - profileMass c) ^ 2 / entropy Z) := by
  have opt {u v : κ → DigitProfile} (hu : u ≤ a) (hv : v ≤ a)
      (order : profileMass v ≤ profileMass u) :
      (lipschitzHeight Λ (X.digitPoint u V) - lipschitzHeight Λ (X.digitPoint v V)) ^ 2 ≤
        (Λ : ℝ) ^ 2 * (haarSq u v - (profileMass u - profileMass v) ^ 2 / entropy Z) := by
    let t : ℝ≥0 := ⟨(profileMass u - profileMass v) / entropy Z,
      div_nonneg (sub_nonneg.mpr order) pos.le⟩
    refine (height_variation h hu hv hz knows Λ t).trans_eq ?_
    rw [show (t : ℝ) = (profileMass u - profileMass v) / entropy Z from rfl]
    field_simp
    ring
  rcases le_total (profileMass c) (profileMass b) with le | le
  · exact opt hb hc le
  · rw [sub_sq_comm, sub_sq_comm (profileMass b),
      show haarSq b c = haarSq c b by rw [haarSq, haarSq, profileInner_comm b c, add_comm]]
    exact opt hc hb le

/-- Stability of the height cut used by both branches. The comparison
profile d can differ from the total profile on the same random vector. -/
theorem height_cut_rigidity {W : SampleSpace → κ → 𝓞 F} {θ : ℝ≥0}
    (hv : X.HasFullNorm a V) (hw : X.HasFullNorm b W)
    (h : X.HasFullNorm c (V + W)) (total : b + a ≤ c)
    (level : ∀ k, b k = (b k + a k) ⊓ θ • 1) (indep : Independent V W)
    (hz : Uniform Z) (knows : (V + W).FactorsThrough Z) (pos : 0 < entropy Z)
    {d : κ → DigitProfile} (hd : d ≤ c) (Λ : ℝ≥0) :
    lipschitzHeight Λ (X.digitPoint b W ∔ X.digitPoint a V) ≤
      lipschitzHeight Λ (X.digitPoint d (V + W)) + Λ * Real.sqrt
        (haarSq (b + a) d - (profileMass (b + a) - profileMass d) ^ 2 / entropy Z) := by
  refine (hv.lipschitzHeight_coneAdd_le_of_cut hw (h.of_le total) level indep).trans ?_
  have bound := Real.le_sqrt_of_sq_le (height_rigidity h total hd hz knows Λ pos)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Λ.coe_nonneg] at bound
  exact sub_le_iff_le_add'.mp bound

open DigitHeight HeightUpperBound

/-- A chart from the Zeta upper bound and a Witt digit-uniform tuple give
identical distances for common weights, even over different number fields. -/
theorem zeta_witt_bridge {L Δ : Type} [Field L] [NumberField L] {Y : FiltrationCone L}
    {χ : DigitProfile} {φ : Δ → κ → 𝓞 L} {D : SampleSpace → Δ}
    (chart : HasIsometricDigits Y χ φ) (hd : Uniform D)
    {n : ℕ} {S : HeightScales F n} (E : S.DigitUniformTuple κ)
    (A B : κ → DigitWeight n)
    (inside : ∀ k, ((A k : DigitProfile) + (B k : DigitProfile)).IsSupportedIn χ) :
    dist (Y.digitPoint (fun k => A k) (φ ∘ D)) (Y.digitPoint (fun k => B k) (φ ∘ D)) =
      dist (E.point A) (E.point B) := by
  let u : κ → DigitProfile := fun k => A k
  let v : κ → DigitProfile := fun k => B k
  have hz : Y.HasFullNorm (u + v) (φ ∘ D) := (chart.hasFullNorm hd).of_isSupportedIn inside
  have hw : S.HasFullNorm (u + v) E := E.hasFullNorm_weight (A + B)
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((digit_distance hz (b := u) (c := v) (by simp) (by simp)).trans
      (digit_distance hw (b := u) (c := v) (by simp) (by simp)).symm)

/-- Concrete common chart at 3. Every Witt tuple has the same digit metric
as the least representatives in this Zeta chart. -/
theorem ternary_chart_bridge {L : Type} [Field L] [NumberField L] (Y : FiltrationCone L)
    {n : ℕ} {S : HeightScales F n} (E : S.DigitUniformTuple κ)
    (A B : κ → DigitWeight n) {D : SampleSpace → κ → ZMod (3 ^ n)} (hd : Uniform D) :
    let φ := fun (u : κ → ZMod (3 ^ n)) k => ((u k).val : 𝓞 L)
    dist (Y.digitPoint (fun k => A k) (φ ∘ D)) (Y.digitPoint (fun k => B k) (φ ∘ D)) =
      dist (E.point A) (E.point B) := by
  have per : IsPeriodSum 3 n (window n 2⁻¹ (3 / 2)) := by
    simpa [div_eq_mul_inv] using isPeriodSum_window Nat.prime_three
      (lo := 2⁻¹) (by norm_num) n 1
  exact zeta_witt_bridge (Y := Y) (φ := fun (u : κ → ZMod (3 ^ n)) k => (u k).val)
    (χ := window n 2⁻¹ (3 / 2)) ⟨fun _ hu => per.hasFullNorm_val hu⟩ hd E A B
    (fun k => (DigitWeight.isSupportedIn (A k)).add (DigitWeight.isSupportedIn (B k)))

end CurvatureRigidity
/- Clock linear algebra and Gibbs increments adapted from the companion
   BrownianGramDirichlet.lean, duplicated here so this file can be checked standalone. The same 20 theorems are counted once in the README total of distinct theorems. -/
open Matrix
open scoped BigOperators

namespace CurvatureRigidity.BrownianGram

variable {W : ℕ}

structure Clock (W : ℕ) where
  t : Fin (W + 1) → ℝ
  t0 : t ⟨0, Nat.zero_lt_succ _⟩ = 0
  mono : Monotone t

namespace Clock

variable (c : Clock W)

/-- Increment `δᵢ = tᵢ₊₁ - tᵢ` for `i : Fin W` (0-indexed). -/
noncomputable def δ (i : Fin W) : ℝ :=
  have hi : i.1 < W := i.2
  c.t ⟨i.1 + 1, by omega⟩ - c.t ⟨i.1, by omega⟩

theorem δ_nonneg (i : Fin W) : 0 ≤ c.δ i := by
  exact sub_nonneg.mpr (c.mono (Fin.le_def.mpr (Nat.le_succ i.val)))

def PosIncrements : Prop := ∀ i : Fin W, 0 < c.δ i

/-- Brownian Gram matrix: `G_{ij} = t_{min(i+1, j+1)}` for `i,j : Fin W`. -/
noncomputable def gram : Matrix (Fin W) (Fin W) ℝ :=
  fun i j =>
    have hi : i.1 < W := i.2
    have hj : j.1 < W := j.2
    c.t ⟨min (i.1 + 1) (j.1 + 1), by omega⟩

/-- Lower-triangular all-ones matrix: `L_{ij} = 1` iff `(j:ℕ) ≤ (i:ℕ)`. -/
noncomputable def L : Matrix (Fin W) (Fin W) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) then (1 : ℝ) else (0 : ℝ)

/-- Diagonal matrix of increments. -/
noncomputable def D : Matrix (Fin W) (Fin W) ℝ :=
  Matrix.diagonal c.δ

/-- First-difference matrix `Δ`: 1 on diagonal, -1 on subdiagonal, 0 elsewhere. -/
noncomputable def Δ : Matrix (Fin W) (Fin W) ℝ :=
  fun i j => (if i = j then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)

theorem t_eq_sum_δ (m : ℕ) (hm : m ≤ W) :
    c.t ⟨m, by omega⟩ = ∑ k : Fin W, if k.val < m then c.δ k else 0 := by
  induction m with
  | zero => simp; exact c.t0
  | succ m ih =>
    let i : Fin W := ⟨m, hm⟩
    have split (k : Fin W) :
        (if k.val < m + 1 then c.δ k else 0) =
        (if k.val < m then c.δ k else 0) + (if k = i then c.δ k else 0) := by
      simp only [Fin.ext_iff, i]
      split_ifs <;> first | omega | simp
    simp_rw [split, Finset.sum_add_distrib, ← ih (by omega)]
    simp [i, δ]

theorem gram_eq_L_D_Lt : c.gram = L * c.D * Lᵀ := by
  ext i j
  unfold gram D
  rw [c.t_eq_sum_δ _ (by omega), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [L, lt_min_iff, Nat.lt_succ_iff]
  by_cases hi : k.val ≤ i.val <;> by_cases hj : k.val ≤ j.val <;> simp [hi, hj]

theorem L_isLowerTriangular : (L (W := W)).IsLowerTriangular := by
  intro i j hlt
  dsimp [L]
  have hval : (i : ℕ) < (j : ℕ) := (Fin.lt_def.mp hlt)
  have : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [this]

theorem det_L : (L (W := W)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ L_isLowerTriangular]
  simp [L]

/-! ### Δ * L = I and L * Δ = I -/

noncomputable def prev (v : Fin W → ℝ) (i : Fin W) : ℝ :=
  if i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩

theorem Δ_mulVec_apply (v : Fin W → ℝ) (i : Fin W) :
    (Δ *ᵥ v) i = v i - prev v i := by
  simp only [mulVec, dotProduct, Δ, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, prev]
  by_cases h : i.val = 0
  · simp [h]
  · have he (j : Fin W) : i.val = j.val + 1 ↔ j = ⟨i.val - 1, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp [he, h]

theorem Δ_mul_L : Δ (W := W) * L = 1 := by
  ext i j
  change (Δ *ᵥ (fun k => L k j)) i = _
  rw [Δ_mulVec_apply, Matrix.one_apply]
  simp only [prev, L, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem L_mul_Δ : L (W := W) * Δ = 1 := mul_eq_one_comm.mp Δ_mul_L

theorem det_gram : c.gram.det = ∏ i, c.δ i := by
  simp [gram_eq_L_D_Lt, det_L, D]

theorem det_gram_pos (h : c.PosIncrements) : 0 < c.gram.det := by
  rw [det_gram]
  exact Finset.prod_pos fun i _ => h i

noncomputable def gramInv : Matrix (Fin W) (Fin W) ℝ :=
  Δᵀ * diagonal (fun i => (c.δ i)⁻¹) * Δ

/-- Only the diagonal and the two adjacent diagonals can contribute.
The final row has no forward increment. -/
theorem gramInv_apply (i j : Fin W) :
    c.gramInv i j = (c.δ i)⁻¹ * Δ i j -
      if h : i.val + 1 < W then
        (c.δ ⟨i.val + 1, h⟩)⁻¹ * Δ ⟨i.val + 1, h⟩ j
      else 0 := by
  rw [gramInv, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [transpose_apply, diagonal_mul]
  let f := fun k : Fin W => (c.δ k)⁻¹ * Δ k j
  change (∑ k : Fin W, Δ k i * f k) = f i - _
  simp only [Δ, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i.val + 1 < W
  · have e (k : Fin W) : k.val = i.val + 1 ↔ k = ⟨i.val + 1, h⟩ := by
      rw [Fin.ext_iff]
    simp [e, h, f, Δ]
  · have e (k : Fin W) : k.val ≠ i.val + 1 := by omega
    simp [e, h]

theorem gramInv_tridiagonal (i j : Fin W)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : c.gramInv i j = 0 := by
  rw [gramInv_apply]
  simp only [Δ, Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem gram_mul_gramInv (h : c.PosIncrements) : c.gram * c.gramInv = 1 := by
  have hd : c.D * diagonal (fun i => (c.δ i)⁻¹) = 1 := by
    rw [D, diagonal_mul_diagonal]
    simp [fun i => mul_inv_cancel₀ (h i).ne']
  rw [gram_eq_L_D_Lt, gramInv, ← mul_assoc, ← mul_assoc, mul_assoc (L * c.D),
    ← transpose_mul, Δ_mul_L, transpose_one, mul_one, mul_assoc L, hd, mul_one, L_mul_Δ]

theorem gramInv_mul_gram (h : c.PosIncrements) : c.gramInv * c.gram = 1 :=
  mul_eq_one_comm.mp (c.gram_mul_gramInv h)

theorem inv_gram (h : c.PosIncrements) : c.gram⁻¹ = c.gramInv :=
  Matrix.inv_eq_right_inv (c.gram_mul_gramInv h)

theorem dirichlet_energy (h : c.PosIncrements) (v : Fin W → ℝ) :
    dotProduct v (c.gram⁻¹ *ᵥ v) = ∑ i, (v i - prev v i)^2 / c.δ i := by
  rw [inv_gram c h, gramInv, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Δ_mulVec_apply]
  ring

/-! ### Equation (A) for the Gibbs weight U -/

open JetCount
open scoped ENNReal

variable (p m : ℕ) (β : ℝ)

/-- Probability of the event `U ≤ k`. -/
noncomputable def cdf (k : ℕ) : ℝ≥0∞ :=
  gibbsMean p m β fun n => if n ≤ k then 1 else 0

theorem meanDeficit_step (k : ℕ) :
    meanDeficit p m β (k + 1) = meanDeficit p m β k + cdf p m β k := by
  unfold meanDeficit cdf
  rw [← gibbsMean_add]
  congr 1
  funext n
  split_ifs
  · exact_mod_cast (show k + 1 - n = k - n + 1 by omega)
  · simp [Nat.sub_eq_zero_of_le (show k + 1 ≤ n by omega),
      Nat.sub_eq_zero_of_le (show k ≤ n by omega)]

variable {p β} [NeZero p] (hβ : 0 < β) {q : ℝ} (hq : 1 < q)

include hβ in
theorem cdf_pos (k : ℕ) : 0 < (cdf p m β k).toReal := by
  have bound : cdf p m β k ≤ 1 := by
    unfold cdf
    refine le_trans ?_ (gibbsMean_const (p := p) (m := m) hβ 1).le
    exact gibbsMean_mono fun n => by split <;> simp
  apply ENNReal.toReal_pos _ (ne_of_lt (lt_of_le_of_lt bound ENNReal.one_lt_top))
  apply ne_of_gt
  unfold cdf gibbsMean
  apply lt_of_lt_of_le _ (le_tsum _ (0 : Fin m → ℕ))
  simp only [higherWeight, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Nat.zero_le,
    ite_true, mul_one, gibbsProb]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hn := (Finset.mem_filter.mp hj).2
  simp only [geometricProb, pow_zero, mul_one]
  apply ne_of_gt
  apply tsub_pos_of_lt
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hβ)

variable (p β) in
noncomputable def eqAClock (W : ℕ) (hβ : 0 < β) (hq : 1 < q) : Clock W where
  t i := Real.log q * (meanDeficit p m β i.val).toReal
  t0 := by simp [meanDeficit, gibbsMean]
  mono := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (Real.log_pos hq).le
    apply ENNReal.toReal_mono ((meanDeficit_le_self (p := p) (m := m) hβ j.val).trans_lt
      (ENNReal.natCast_lt_top _)).ne
    exact gibbsMean_mono fun n => Nat.cast_le.mpr (Nat.sub_le_sub_right hij n)

theorem eqAClock_δ (i : Fin W) :
    (eqAClock p m β W hβ hq).δ i = Real.log q * (cdf p m β i.val).toReal := by
  have fin := ((meanDeficit_le_self (p := p) (m := m) hβ (i.val + 1)).trans_lt
    (ENNReal.natCast_lt_top _)).ne
  rw [meanDeficit_step, ENNReal.add_ne_top] at fin
  simp only [δ, eqAClock, meanDeficit_step, ENNReal.toReal_add fin.1 fin.2]
  ring

theorem eqAClock_pos : (eqAClock p m β W hβ hq).PosIncrements := by
  intro i
  rw [eqAClock_δ]
  exact mul_pos (Real.log_pos hq) (cdf_pos m hβ _)

end Clock
end CurvatureRigidity.BrownianGram

namespace CurvatureRigidity
open Discrete CatZeroCone NumberField ModP ModP.DigitProfile FiltrationCone
open CurvatureRigidity.BrownianGram CurvatureRigidity.BrownianGram.Clock JetCount
open scoped RealInnerProductSpace

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {W q : ℕ} {V : SampleSpace → Unit → 𝓞 F}

/-- A clock can be read on one digit by varying the upper endpoint. -/
def clockWindow (c : Clock W) (i : Fin W) (_ : Unit) : DigitProfile :=
  window 1 1 (Real.exp (c.t i.succ))

def liftedGram (X : FiltrationCone F) (V : SampleSpace → Unit → 𝓞 F) (c : Clock W) :
    Matrix (Fin W) (Fin W) ℝ := Matrix.of fun i j =>
  ⟪X.digitPoint (clockWindow c i) V, X.digitPoint (clockWindow c j) V⟫

/-- A single full-norm envelope realizes the whole matrix. -/
theorem clock_gram (c : Clock W)
    (h : X.HasFullNorm (fun _ : Unit => window 1 1 ((q : ℝ) ^ W)) V)
    (fits : ∀ i : Fin W, Real.exp (c.t i.succ) ≤ (q : ℝ) ^ W) :
    liftedGram X V c = c.gram := by
  have le (i : Fin W) : clockWindow c i ≤ fun _ => window 1 1 ((q : ℝ) ^ W) :=
    fun _ => window_mono le_rfl (fits i)
  have nested {i j : Fin W} (ij : i ≤ j) :
      profileInner (clockWindow c i) (clockWindow c j) = c.t i.succ := by
    have inc : clockWindow c i ≤ clockWindow c j := fun _ =>
      window_mono le_rfl (Real.exp_le_exp.mpr (c.mono (Fin.succ_le_succ_iff.mpr ij)))
    have nonneg : 0 ≤ c.t i.succ := c.t0 ▸ c.mono (Fin.zero_le i.succ)
    rw [profileInner_eq_profileMass (b := clockWindow c j) (fun k =>
      (isSupportedIn_window 1 1 (Real.exp (c.t j.succ))).of_le (inc k))]
    simp [profileMass, clockWindow, logMass_window zero_lt_one (Real.one_le_exp_iff.mpr nonneg)]
  ext i j
  change ⟪X.digitPoint (clockWindow c i) V, X.digitPoint (clockWindow c j) V⟫ = _
  have d := digit_distance h (le i) (le j)
  rw [dist_sq_eq, (h.of_le (le i)).norm_sq_eq, (h.of_le (le j)).norm_sq_eq, haarSq] at d
  have pairing : ⟪X.digitPoint (clockWindow c i) V, X.digitPoint (clockWindow c j) V⟫ =
      profileInner (clockWindow c i) (clockWindow c j) := by linarith
  rw [pairing]
  rcases le_total i j with ij | ji
  · rw [nested ij, Clock.gram]
    exact congrArg c.t (Fin.ext (min_eq_left (Nat.succ_le_succ ij)).symm)
  · rw [profileInner_comm, nested ji, Clock.gram]
    exact congrArg c.t (Fin.ext (min_eq_right (Nat.succ_le_succ ji)).symm)

/-- Equation (A), determinant and Dirichlet energy on the same arithmetic
Gram matrix. The residue base q and the Gibbs parameter p are independent. -/
theorem gibbs_brownian_gram (X : FiltrationCone F) (hq : q.Prime)
    {p : ℕ} [NeZero p] (m : ℕ) {β : ℝ} (hβ : 0 < β)
    {E : SampleSpace → Unit → ZMod (q ^ W)} (he : Uniform E) (v : Fin W → ℝ) :
    let c := eqAClock p m β W hβ (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
    let G := liftedGram X (fun o k => ((E o k).val : 𝓞 F)) c
    G = c.gram ∧ G.det = ∏ i, c.δ i ∧ 0 < G.det ∧
      dotProduct v (G⁻¹ *ᵥ v) = ∑ i, (v i - prev v i)^2 / c.δ i := by
  have gt : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  let c := eqAClock p m β W hβ gt
  have period : IsPeriodSum q W (window 1 1 ((q : ℝ) ^ W)) := by
    simpa using isPeriodSum_window hq (lo := 1) zero_lt_one 1 W
  have fits (i : Fin W) : Real.exp (c.t i.succ) ≤ (q : ℝ) ^ W := by
    have le : (meanDeficit p m β i.succ.val).toReal ≤ (W : ℝ) := by
      have bound := ENNReal.toReal_mono (ENNReal.natCast_ne_top i.succ.val)
        (meanDeficit_le_self (p := p) (m := m) hβ i.succ.val)
      rw [ENNReal.toReal_natCast] at bound
      exact bound.trans (Nat.cast_le.mpr i.isLt)
    calc
      _ ≤ Real.exp (Real.log q * W) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (Real.log_pos gt).le)
      _ = _ := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have pos : c.PosIncrements := eqAClock_pos m hβ gt
  dsimp only
  rw [clock_gram c (period.hasFullNorm_val (X := X) he) fits]
  exact ⟨rfl, c.det_gram, c.det_gram_pos pos, c.dirichlet_energy pos v⟩

end CurvatureRigidity

namespace CurvatureRigidity
open Discrete CatZeroCone NumberField ModP ModP.DigitProfile FiltrationCone
open CurvatureRigidity.BrownianGram CurvatureRigidity.BrownianGram.Clock
open scoped NNReal RealInnerProductSpace

variable {F κ α : Type} [Field F] [NumberField F] [Fintype κ]
  {X : FiltrationCone F} {a : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F}
  {Z : SampleSpace → α} {W : ℕ}

/-! ### Orthogonal increments and nested cuts -/

/-- The first i terms, including the empty sum at time zero. -/
def prefixSum {E : Type} [AddCommMonoid E] (f : Fin W → E) (i : Fin (W + 1)) : E :=
  ∑ k : Fin W with k.val < i.val, f k

theorem prefixSum_step {E : Type} [AddCommMonoid E] (f : Fin W → E) (i : Fin W) :
    prefixSum f i.succ = prefixSum f i.castSucc + f i := by
  unfold prefixSum
  have step : (Finset.univ.filter fun k : Fin W => k.val < i.succ.val) =
      insert i (Finset.univ.filter fun k : Fin W => k.val < i.castSucc.val) := by
    ext k
    simp [Fin.ext_iff]
    omega
  rw [step, Finset.sum_insert (by simp), add_comm]

variable (d : Fin W → κ → DigitProfile)

/-- Time is accumulated squared Haar length. Flat steps are allowed. -/
def filtrationClock : Clock W where
  t := prefixSum fun k => profileInner (d k) (d k)
  t0 := by simp [prefixSum]
  mono := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ hk => lt_of_lt_of_le hk (Fin.le_def.mp hij))
      (fun _ _ _ => profileInner_nonneg _ _)

theorem filtrationClock_δ (i : Fin W) :
    (filtrationClock d).δ i = profileInner (d i) (d i) := by
  change (filtrationClock d).t i.succ - (filtrationClock d).t i.castSucc = _
  simp only [filtrationClock, prefixSum_step, add_sub_cancel_left]

/-- Pairing two prefixes keeps exactly the common diagonal terms. -/
theorem filtration_inner_min (hc : IsCompactlySupported (∑ k, d k))
    (orth : ∀ i j, i ≠ j → profileInner (d i) (d j) = 0) (i j : Fin (W + 1)) :
    profileInner (prefixSum d i) (prefixSum d j) =
      min ((filtrationClock d).t i) ((filtrationClock d).t j) := by
  have supp (u : Fin (W + 1)) : IsCompactlySupported (prefixSum d u) :=
    hc.of_le (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)
  have row (k : Fin W) : profileInner (d k) (prefixSum d j) =
      if k.val < j.val then profileInner (d k) (d k) else 0 := by
    rw [profileInner_comm, prefixSum, profileInner_sum_left (supp j)]
    have diag (l : Fin W) : profileInner (d l) (d k) =
        if l = k then profileInner (d k) (d k) else 0 := by
      split
      · subst l
        rfl
      · exact orth l k (by assumption)
    trans ∑ l : Fin W with l.val < j.val, if l = k then profileInner (d k) (d k) else 0
    · exact Finset.sum_congr rfl fun l _ => diag l
    · simp
  rw [← (filtrationClock d).mono.map_min, prefixSum, profileInner_sum_left (supp i)]
  simp_rw [row]
  simp only [filtrationClock, prefixSum, Finset.sum_filter, Fin.val_min, lt_min_iff, ite_and]

theorem filtration_gram_eq_brownian (hc : IsCompactlySupported (∑ k, d k))
    (orth : ∀ i j, i ≠ j → profileInner (d i) (d j) = 0) :
    (Matrix.of fun i j : Fin W => profileInner (prefixSum d i.succ) (prefixSum d j.succ)) =
      (filtrationClock d).gram := by
  ext i j
  rw [Matrix.of_apply, filtration_inner_min d hc orth, ← (filtrationClock d).mono.map_min]
  rfl

theorem filtration_mass_step (hc : IsCompactlySupported (∑ k, d k)) (i : Fin W) :
    profileMass (prefixSum d i.succ) - profileMass (prefixSum d i.castSucc) =
      profileMass (d i) := by
  have supp : IsCompactlySupported (prefixSum d i.succ) :=
    hc.of_le (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)
  rw [prefixSum_step] at supp ⊢
  simp only [← profileInner_one_right, profileInner_add_left supp, add_sub_cancel_left]

/-- The diagonal normal equations have nonnegative weights, so the negative
part of the signed profile vanishes. -/
theorem orthogonal_bessel (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) (cap : ∑ i, d i ≤ a)
    (orth : ∀ i j, i ≠ j → profileInner (d i) (d j) = 0)
    (pos : ∀ i, 0 < profileInner (d i) (d i)) :
    let energy := ∑ i, profileMass (d i) ^ 2 / profileInner (d i) (d i)
    let P := ∑ i, (profileMass (d i) / profileInner (d i) (d i)).toNNReal • d i
    energy ≤ entropy Z ∧ (energy = entropy Z ↔ X.digitPoint P V = info X Z) := by
  let w := fun i => profileMass (d i) / profileInner (d i) (d i)
  have le (i) : d i ≤ a :=
    (Finset.single_le_sum (f := d) (fun _ _ => zero_le) (Finset.mem_univ i)).trans cap
  have normal (i) : ∑ j, w j * profileInner (d i) (d j) = profileMass (d i) := by
    rw [Finset.sum_eq_single i]
    · exact div_mul_cancel₀ _ (pos i).ne'
    · intro j _ ne
      rw [orth i j ne.symm, mul_zero]
    · simp
  have neg (i) : (-w i).toNNReal = 0 := Real.toNNReal_of_nonpos
    (neg_nonpos.mpr (div_nonneg (profileInner_nonneg (d i) 1) (pos i).le))
  have term (i) : w i * profileMass (d i) = profileMass (d i) ^ 2 / profileInner (d i) (d i) :=
    by rw [sq, ← div_mul_eq_mul_div]
  simpa only [term, neg, zero_smul, Finset.sum_const_zero, digitPoint_zero, zero_coneAdd]
    using information_bessel h hz knows d le w normal

/-- Each mass difference is taken between consecutive prefixes, starting at zero. -/
theorem dirichlet_bessel (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) (cap : ∑ i, d i ≤ a)
    (orth : ∀ i j, i ≠ j → profileInner (d i) (d j) = 0)
    (pos : ∀ i, 0 < profileInner (d i) (d i)) :
    let E := ∑ i : Fin W, (profileMass (prefixSum d i.succ) -
      profileMass (prefixSum d i.castSucc)) ^ 2 / (filtrationClock d).δ i
    (∑ i, profileMass (d i) ^ 2 / profileInner (d i) (d i)) = E ∧ E ≤ entropy Z := by
  simp only [filtration_mass_step d (h.isCompactlySupported.of_le cap), filtrationClock_δ]
  exact ⟨trivial, (orthogonal_bessel d h hz knows cap orth pos).1⟩

theorem dirichlet_bessel_eq_iff (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) (cap : ∑ i, d i ≤ a)
    (orth : ∀ i j, i ≠ j → profileInner (d i) (d j) = 0)
    (pos : ∀ i, 0 < profileInner (d i) (d i)) :
    (∑ i : Fin W, (profileMass (prefixSum d i.succ) -
      profileMass (prefixSum d i.castSucc)) ^ 2 / (filtrationClock d).δ i) = entropy Z ↔
      X.digitPoint (∑ i, (profileMass (d i) / profileInner (d i) (d i)).toNNReal • d i) V =
        info X Z := by
  rw [← (dirichlet_bessel d h hz knows cap orth pos).1]
  exact (orthogonal_bessel d h hz knows cap orth pos).2

/-- For arbitrary cuts with a Brownian Gram matrix, the inverse supplies the
normal-equation weights without requiring differences to be digit profiles. -/
theorem brownian_bessel (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) (f : Fin W → κ → DigitProfile) (cap : ∀ i, f i ≤ a)
    (c : Clock W) (pos : c.PosIncrements)
    (gram : ∀ i j, profileInner (f i) (f j) = c.gram i j) :
    let m := fun i => profileMass (f i)
    (∑ i, (m i - prev m i) ^ 2 / c.δ i) ≤ entropy Z := by
  let m := fun i => profileMass (f i)
  let w := c.gram⁻¹ *ᵥ m
  have sol : c.gram *ᵥ w = m := by
    unfold w
    rw [mulVec_mulVec, c.inv_gram pos, c.gram_mul_gramInv pos, one_mulVec]
  have normal (i) : ∑ j, w j * profileInner (f i) (f j) = profileMass (f i) := by
    simp_rw [gram, mul_comm (w _)]
    exact congrFun sol i
  dsimp only
  rw [← c.dirichlet_energy pos m, dotProduct_comm]
  exact (information_bessel h hz knows f cap w normal).1

/-- Indicator cuts include windows and count profiles. In particular a new
digit need not itself be a valid decreasing sequence of digit weights. -/
theorem indicator_dirichlet_bessel (h : X.HasFullNorm a V) (hz : Uniform Z)
    (knows : V.FactorsThrough Z) (b : Fin (W + 1) → κ → DigitProfile)
    (start : b 0 = 0) (inc : Monotone b) (cap : ∀ i, b i ≤ a)
    (ind : ∀ i k, (b i k).IsSupportedIn (b i k))
    (pos : ∀ i : Fin W, profileMass (b i.castSucc) < profileMass (b i.succ)) :
    let Δm := fun i : Fin W => profileMass (b i.succ) - profileMass (b i.castSucc)
    (∑ i, Δm i ^ 2 / Δm i) ≤ entropy Z := by
  let c : Clock W := {
    t := fun i => profileMass (b i)
    t0 := by change profileMass (b 0) = 0; rw [start, ← profileInner_one_right]; simp
    mono := fun i j hij => profileInner_mono (h.isCompactlySupported.of_le (cap j))
      (inc hij) (le_refl 1) }
  have nested {i j} (le : i ≤ j) : profileInner (b i) (b j) = profileMass (b i) :=
    profileInner_eq_profileMass fun k => (ind j k).of_le (inc le k)
  have gram (i j : Fin W) : profileInner (b i.succ) (b j.succ) = c.gram i j := by
    change _ = profileMass (b (min i.succ j.succ))
    rcases le_total i.succ j.succ with ij | ji
    · rw [min_eq_left ij, nested ij]
    · rw [min_eq_right ji, profileInner_comm, nested ji]
  have prevMass (i : Fin W) :
      prev (fun k : Fin W => profileMass (b k.succ)) i = profileMass (b i.castSucc) := by
    unfold prev
    split
    · rw [show i.castSucc = 0 by ext; simp; assumption, start, ← profileInner_one_right]
      simp
    · apply congrArg (fun j => profileMass (b j))
      ext
      simp
      omega
  have bound := brownian_bessel h hz knows (fun i => b i.succ) (fun i => cap i.succ)
    c (fun i => sub_pos.mpr (pos i)) gram
  simp only [prevMass] at bound
  exact bound

/-- The first i low digits in a uniform prime-power residue. -/
theorem residue_dirichlet_bessel (X : FiltrationCone F) {q : ℕ} (hq : q.Prime)
    {E : SampleSpace → Unit → ZMod (q ^ W)} (he : Uniform E) :
    let b := fun i : Fin (W + 1) => fun _ : Unit => window i.val 1 q
    (∑ i : Fin W, (profileMass (b i.succ) - profileMass (b i.castSucc)) ^ 2 /
      Real.log q) ≤ entropy E := by
  let b := fun i : Fin (W + 1) => fun _ : Unit => window i.val 1 q
  have period : IsPeriodSum q W (window W 1 q) := by
    simpa using isPeriodSum_window hq (lo := 1) zero_lt_one W 1
  have full := period.hasFullNorm_val (X := X) he
  have gt : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have inc : Monotone b := by
    intro i j hij k
    apply DigitProfile.le_def.mpr
    intro l μ
    simp only [b, window_apply]
    have le := Fin.le_def.mp hij
    grind [zero_le]
  have start : b 0 = 0 := by
    funext k
    ext l μ : 2
    simp [b, window_apply]
  have step (i : Fin W) :
      profileMass (b i.succ) - profileMass (b i.castSucc) = Real.log q := by
    simp [b, profileMass, logMass_window zero_lt_one gt.le]
    ring
  have pos (i : Fin W) : profileMass (b i.castSucc) < profileMass (b i.succ) :=
    sub_pos.mp ((step i).symm ▸ Real.log_pos gt)
  have bound := indicator_dirichlet_bessel full he
    (show (fun o k => ((E o k).val : 𝓞 F)).FactorsThrough E from
      .comp_left .rfl (fun (u : Unit → ZMod (q ^ W)) k => ((u k).val : 𝓞 F)))
    b start inc (fun i => inc (Fin.le_last i)) (fun _ _ => isSupportedIn_window ..) pos
  dsimp only [b] at step bound
  simpa only [step] using bound

/-- Doubling a unit-mass window preserves order but breaks the minimum law. -/
theorem nested_profile_counterexample :
    ∃ b c : Unit → DigitProfile, b ≤ c ∧ profileInner b b = 1 ∧
      profileInner b c = 2 ∧ profileInner c c = 4 := by
  let b := fun _ : Unit => window 1 1 (Real.exp 1)
  have unit : profileInner b b = 1 := by
    rw [profileInner_eq_profileMass (fun _ => isSupportedIn_window ..)]
    simp [profileMass, logMass_window zero_lt_one (Real.one_le_exp_iff.mpr zero_le_one)]
  refine ⟨b, (2 : ℝ≥0) • b, ?_, unit, ?_, ?_⟩
  · rw [two_smul]
    simp
  · norm_num [profileInner_smul_right, unit]
  · norm_num [profileInner_smul_smul, unit]

end CurvatureRigidity

namespace CurvatureRigidity
open scoped NNReal RealInnerProductSpace

/-! ### A curved cone with an indefinite Gram matrix -/

/-- Three copies of the half-line with a single representative for the apex. -/
structure Tripod where
  ray : Fin 3
  r : ℝ≥0
  apex : r = 0 → ray = 0

namespace Tripod

def point (i : Fin 3) (r : ℝ≥0) : Tripod :=
  ⟨if r = 0 then 0 else i, r, by simp_all⟩

def path (x y : Tripod) : ℝ :=
  if x.ray = y.ray then |(x.r : ℝ) - y.r| else x.r + (y.r : ℝ)

instance metric : MetricSpace Tripod where
  dist := path
  dist_self x := by simp [path]
  dist_comm x y := by simp [path, eq_comm, abs_sub_comm, add_comm]
  dist_triangle x y z := by
    have hx := x.r.coe_nonneg
    have hy := y.r.coe_nonneg
    have hz := z.r.coe_nonneg
    simp only [path, abs_eq_max_neg]
    grind
  eq_of_dist_eq_zero := by
    intro x y h
    change path x y = 0 at h
    have eq : x.ray = y.ray ∧ x.r = y.r := by
      unfold path at h
      split at h
      · exact ⟨by assumption, NNReal.eq (sub_eq_zero.mp (abs_eq_zero.mp h))⟩
      · have hx : x.r = 0 :=
          NNReal.eq (by rw [NNReal.coe_zero]; linarith [x.r.coe_nonneg, y.r.coe_nonneg])
        have hy : y.r = 0 :=
          NNReal.eq (by rw [NNReal.coe_zero]; linarith [x.r.coe_nonneg, y.r.coe_nonneg])
        exact ⟨(x.apex hx).trans (y.apex hy).symm, hx.trans hy.symm⟩
    cases x
    cases y
    simp_all

instance complete : CompleteSpace Tripod := by
  have completeRay (i : Fin 3) : IsComplete (Set.range (point i)) := by
    have iso : Isometry (point i) := by
      refine isometry_iff_dist_eq.mpr fun r s => ?_
      change path (point i r) (point i s) = _
      by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
        simp [path, point, hr, hs, NNReal.dist_eq]
    exact iso.isUniformInducing.isComplete_range
  have cover : Set.univ = Set.range (point 0) ∪ Set.range (point 1) ∪ Set.range (point 2) := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    have mem : x ∈ Set.range (point x.ray) := by
      refine ⟨x.r, ?_⟩
      cases x with
      | mk i r h => by_cases hr : r = 0 <;> simp_all [point]
    generalize x.ray = i at mem
    fin_cases i <;> simp only [Set.mem_union] <;> tauto
  rw [completeSpace_iff_isComplete_univ, cover]
  exact ((completeRay 0).union (completeRay 1)).union (completeRay 2)

def pairing (x y : Tripod) : ℝ :=
  if x.ray = y.ray then (x.r : ℝ) * y.r else -((x.r : ℝ) * y.r)

theorem pairing_point (x : Tripod) (i : Fin 3) (r : ℝ≥0) :
    pairing x (point i r) = if x.ray = i then (x.r : ℝ) * r else -((x.r : ℝ) * r) := by
  by_cases h : r = 0 <;> simp [pairing, point, h]

/-- On distinct rays the common length cancels through the apex. -/
def combine (x y : Tripod) : Tripod :=
  if x.ray = y.ray then point x.ray (x.r + y.r)
  else if y.r ≤ x.r then point x.ray (x.r - y.r) else point y.ray (y.r - x.r)

instance cone : CatZeroCone Tripod where
  zero := point 0 0
  smul t x := point x.ray (t * x.r)
  inner := pairing
  coneAdd := combine
  inner_eq x y := by
    have apexDist (z : Tripod) : path z (point 0 0) = z.r := by simp [path, point]
    change pairing x y = (path x (point 0 0) ^ 2 + path y (point 0 0) ^ 2 - path x y ^ 2) / 2
    rw [apexDist, apexDist]
    by_cases h : x.ray = y.ray <;> simp [pairing, path, h, sq_abs] <;> ring
  inner_smul_left t x y := by
    change pairing (point x.ray (t * x.r)) y = (t : ℝ) * pairing x y
    have comm (u v : Tripod) : pairing u v = pairing v u := by
      simp [pairing, eq_comm, mul_comm]
    rw [comm, pairing_point, comm x y, NNReal.coe_mul, pairing]
    split <;> ring
  inner_add_inner_le z x y := by
    have hx := mul_nonneg z.r.coe_nonneg x.r.coe_nonneg
    have hy := mul_nonneg z.r.coe_nonneg y.r.coe_nonneg
    unfold combine
    split
    · rw [pairing_point, NNReal.coe_add]
      simp only [pairing, mul_add]
      grind
    · split
      · rw [pairing_point, NNReal.coe_sub (by assumption)]
        simp only [pairing, mul_sub]
        grind
      · rw [pairing_point, NNReal.coe_sub (le_of_not_ge (by assumption))]
        simp only [pairing, mul_sub]
        grind
  inner_coneAdd_self_le x y := by
    apply le_of_eq
    simp only [pairing, ↓reduceIte]
    unfold combine
    split_ifs with h h'
    · simp [point]; ring
    · simp [point, NNReal.coe_sub h']; ring
    · simp [point, NNReal.coe_sub (le_of_not_ge h')]; ring

end Tripod

def tripodGram : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪Tripod.point i 1, Tripod.point j 1⟫

theorem tripod_ones : (1 : Fin 3 → ℝ) ⬝ᵥ (tripodGram *ᵥ 1) = -3 := by
  have entry (i j : Fin 3) : tripodGram i j = if i = j then 1 else -1 := by
    change Tripod.pairing (Tripod.point i 1) (Tripod.point j 1) = _
    simp [Tripod.pairing, Tripod.point]
  norm_num [dotProduct, mulVec, Fin.sum_univ_succ, entry]

theorem tripod_gram_not_psd : ¬ tripodGram.PosSemidef := by
  intro psd
  have bound := psd.dotProduct_mulVec_nonneg 1
  rw [star_one, tripod_ones] at bound
  norm_num at bound

end CurvatureRigidity
end

#print axioms CurvatureRigidity.universal_curvature_rigidity
#print axioms CurvatureRigidity.digit_distance
#print axioms CurvatureRigidity.haar_entropy_energy
#print axioms CurvatureRigidity.arithmetic_parseval
#print axioms CurvatureRigidity.mass_sq_le
#print axioms CurvatureRigidity.signed_gram_energy
#print axioms CurvatureRigidity.augmented_gram_psd
#print axioms CurvatureRigidity.information_bessel
#print axioms CurvatureRigidity.height_variation
#print axioms CurvatureRigidity.height_rigidity
#print axioms CurvatureRigidity.height_cut_rigidity
#print axioms CurvatureRigidity.zeta_witt_bridge
#print axioms CurvatureRigidity.ternary_chart_bridge
#print axioms CurvatureRigidity.BrownianGram.Clock.δ_nonneg
#print axioms CurvatureRigidity.BrownianGram.Clock.t_eq_sum_δ
#print axioms CurvatureRigidity.BrownianGram.Clock.gram_eq_L_D_Lt
#print axioms CurvatureRigidity.BrownianGram.Clock.L_isLowerTriangular
#print axioms CurvatureRigidity.BrownianGram.Clock.det_L
#print axioms CurvatureRigidity.BrownianGram.Clock.Δ_mulVec_apply
#print axioms CurvatureRigidity.BrownianGram.Clock.Δ_mul_L
#print axioms CurvatureRigidity.BrownianGram.Clock.L_mul_Δ
#print axioms CurvatureRigidity.BrownianGram.Clock.det_gram
#print axioms CurvatureRigidity.BrownianGram.Clock.det_gram_pos
#print axioms CurvatureRigidity.BrownianGram.Clock.gramInv_apply
#print axioms CurvatureRigidity.BrownianGram.Clock.gramInv_tridiagonal
#print axioms CurvatureRigidity.BrownianGram.Clock.gram_mul_gramInv
#print axioms CurvatureRigidity.BrownianGram.Clock.gramInv_mul_gram
#print axioms CurvatureRigidity.BrownianGram.Clock.inv_gram
#print axioms CurvatureRigidity.BrownianGram.Clock.dirichlet_energy
#print axioms CurvatureRigidity.BrownianGram.Clock.meanDeficit_step
#print axioms CurvatureRigidity.BrownianGram.Clock.cdf_pos
#print axioms CurvatureRigidity.BrownianGram.Clock.eqAClock_δ
#print axioms CurvatureRigidity.BrownianGram.Clock.eqAClock_pos
#print axioms CurvatureRigidity.clock_gram
#print axioms CurvatureRigidity.gibbs_brownian_gram
#print axioms CurvatureRigidity.prefixSum_step
#print axioms CurvatureRigidity.filtrationClock_δ
#print axioms CurvatureRigidity.filtration_inner_min
#print axioms CurvatureRigidity.filtration_gram_eq_brownian
#print axioms CurvatureRigidity.filtration_mass_step
#print axioms CurvatureRigidity.orthogonal_bessel
#print axioms CurvatureRigidity.dirichlet_bessel
#print axioms CurvatureRigidity.dirichlet_bessel_eq_iff
#print axioms CurvatureRigidity.brownian_bessel
#print axioms CurvatureRigidity.indicator_dirichlet_bessel
#print axioms CurvatureRigidity.residue_dirichlet_bessel
#print axioms CurvatureRigidity.nested_profile_counterexample
#print axioms CurvatureRigidity.Tripod.pairing_point
#print axioms CurvatureRigidity.tripod_ones
#print axioms CurvatureRigidity.tripod_gram_not_psd
#print axioms CurvatureRigidity.Tripod.metric
#print axioms CurvatureRigidity.Tripod.complete
#print axioms CurvatureRigidity.Tripod.cone
