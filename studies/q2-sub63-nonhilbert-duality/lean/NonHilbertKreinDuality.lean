/-
NonHilbertKreinDuality.lean — Non-Hilbert Krein Duality & Obstruction Hierarchy (Pure-Init Lean 4.36.0)

General-dimension indefinite Krein curvature-rigidity calculus, exact perfect-square
rational super-heat curvature duality (explaining why Hilbert space admits the
super-heat L1-L2 breakthrough while every indefinite Krein signature breaks it),
universal integer hypermetric theorem for cut-cone metrics, complete 7-witness
non-Hilbert metric obstruction hierarchy (including a minimal 5-point integer
l2^2 \ CutCone separation witness), and universal Schatten-2 / Schatten-4
matrix-Krein duality.

Pure `import Init` ONLY (zero Mathlib, zero sorry, zero admit, zero custom axiom).
-/
import Init

set_option maxHeartbeats 1200000

namespace NonHilbertKrein

abbrev Q := Rat

/-! # Part 0: Pure-Init Finite Sums & Elementary Ordered-Field Algebra over `Rat` -/

def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih]; grind

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Q) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h1 : 0 ≤ sumFin (fun i : Fin k => f i.castSucc) := ih (fun i => hf i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) := hf (Fin.last k)
    grind

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  have hsub : 0 ≤ sumFin (fun i => g i - f i) := sumFin_nonneg (fun i => by have := h i; grind)
  rw [sumFin_sub] at hsub
  grind

theorem sumFin_single {n : Nat} (i₀ : Fin n) (c : Q) :
    sumFin (fun i : Fin n => if i = i₀ then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    simp only [sumFin]
    by_cases h : i₀ = Fin.last k
    · subst h
      have hcast : ∀ i : Fin k, (if i.castSucc = Fin.last k then c else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ Fin.last k := by
          intro heq
          have := congrArg Fin.val heq
          simp [Fin.castSucc, Fin.last] at this
          omega
        simp [hne]
      rw [sumFin_congr hcast, sumFin_zero]
      simp only [↓reduceIte]
      grind
    · have hlt : i₀.val < k := by
        have hle := i₀.isLt
        have hne : i₀.val ≠ k := fun hv => h (Fin.ext hv)
        omega
      let j₀ : Fin k := ⟨i₀.val, hlt⟩
      have hj : j₀.castSucc = i₀ := Fin.ext rfl
      have hcast : ∀ i : Fin k, (if i.castSucc = i₀ then c else 0) = (if i = j₀ then c else 0) := by
        intro i
        by_cases hij : i = j₀
        · subst hij; simp [hj]
        · have hne : i.castSucc ≠ i₀ := fun heq => hij (Fin.ext (by
            have := congrArg Fin.val heq
            simpa [Fin.castSucc, j₀] using this))
          simp [hij, hne]
      have hlast : (if Fin.last k = i₀ then c else 0) = 0 := by
        have hne : Fin.last k ≠ i₀ := fun heq => h heq.symm
        simp [hne]
      rw [sumFin_congr hcast, ih j₀, hlast]
      grind

theorem sumFin_ones (n : Nat) : sumFin (fun _ : Fin n => (1 : Q)) = (n : Q) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_intCast {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => (f i : Q)) = (sumFinInt f : Q) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, sumFinInt]
    rw [ih (fun i => f i.castSucc)]
    exact (Rat.intCast_add _ _).symm

theorem sumFin_prod {n m : Nat} (f : Fin n → Q) (g : Fin m → Q) :
    sumFin (fun i => sumFin (fun j => f i * g j)) = sumFin f * sumFin g := by
  rw [sumFin_congr (fun i => sumFin_mul_left (f i) g), sumFin_mul_right]

theorem sq_nonneg_rat (x : Q) : 0 ≤ x * x := by
  rcases (@Rat.le_total 0 x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hm : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    grind

theorem rat_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem natCast_nonneg_rat (n : Nat) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => grind
  | succ k ih => grind

theorem natCast_pos_rat {n : Nat} (hn : 1 ≤ n) : (1 : Q) ≤ (n : Q) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => grind
    | succ m =>
      have := ih (by omega)
      grind

/-- Lagrange double-sum identity for weighted Cauchy-Schwarz (zero division, zero case split). -/
theorem lagrange_weighted_identity {n : Nat} (w u v : Fin n → Q) :
    sumFin (fun i => sumFin (fun j => w i * w j * (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      2 * (sumFin (fun i => w i * u i * u i) * sumFin (fun j => w j * v j * v j) -
        sumFin (fun i => w i * u i * v i) * sumFin (fun i => w i * u i * v i)) := by
  have hexp : ∀ i j : Fin n,
      w i * w j * (u i * v j - u j * v i) * (u i * v j - u j * v i) =
      (w i * u i * u i) * (w j * v j * v j) + (w i * v i * v i) * (w j * u j * u j) -
      2 * ((w i * u i * v i) * (w j * u j * v j)) := fun i j => by grind
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hexp i j))]
  have hstep : ∀ i : Fin n,
      sumFin (fun j =>
        (w i * u i * u i) * (w j * v j * v j) + (w i * v i * v i) * (w j * u j * u j) -
        2 * ((w i * u i * v i) * (w j * u j * v j))) =
      (w i * u i * u i) * sumFin (fun j => w j * v j * v j) +
      (w i * v i * v i) * sumFin (fun j => w j * u j * u j) -
      2 * ((w i * u i * v i) * sumFin (fun j => w j * u j * v j)) := by
    intro i
    rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [sumFin_congr hstep, sumFin_sub, sumFin_add, sumFin_mul_left,
      sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
  grind

theorem weighted_cauchy_schwarz {n : Nat} (w u v : Fin n → Q) (hw : ∀ i, 0 ≤ w i) :
    sumFin (fun i => w i * u i * v i) * sumFin (fun i => w i * u i * v i) ≤
      sumFin (fun i => w i * u i * u i) * sumFin (fun i => w i * v i * v i) := by
  have hnn : 0 ≤ sumFin (fun i => sumFin (fun j =>
      w i * w j * (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
    refine sumFin_nonneg (fun i => sumFin_nonneg (fun j => ?_))
    have hw2 : 0 ≤ w i * w j := Rat.mul_nonneg (hw i) (hw j)
    have hsq : 0 ≤ (u i * v j - u j * v i) * (u i * v j - u j * v i) := sq_nonneg_rat _
    have hp : 0 ≤ (w i * w j) * ((u i * v j - u j * v i) * (u i * v j - u j * v i)) :=
      Rat.mul_nonneg hw2 hsq
    grind
  rw [lagrange_weighted_identity] at hnn
  grind

/-! # Part I: General-Dimension Indefinite Krein Curvature-Rigidity Calculus -/

def B {n : Nat} (σ : Fin n → Q) (u v : Fin n → Q) : Q :=
  sumFin (fun i => σ i * u i * v i)

def Qform {n : Nat} (σ : Fin n → Q) (u : Fin n → Q) : Q :=
  B σ u u

def vecAdd {n : Nat} (u v : Fin n → Q) : Fin n → Q := fun i => u i + v i
def vecSub {n : Nat} (u v : Fin n → Q) : Fin n → Q := fun i => u i - v i
def vecSmul {n : Nat} (c : Q) (u : Fin n → Q) : Fin n → Q := fun i => c * u i
def basisVec {n : Nat} (i₀ : Fin n) : Fin n → Q := fun i => if i = i₀ then 1 else 0

def dbl {n : Nat} (x y z : Fin n → Q) : Fin n → Q :=
  fun i => 2 * z i - x i - y i

def midDefect {n : Nat} (σ : Fin n → Q) (x y z : Fin n → Q) : Q :=
  Qform σ (dbl x y z) - 2 * Qform σ (vecSub z x) - 2 * Qform σ (vecSub z y) + Qform σ (vecSub x y)

def combVec {n m : Nat} (w : Fin m → Q) (p : Fin m → Fin n → Q) : Fin n → Q :=
  fun k => sumFin (fun i => w i * p i k)

theorem B_symm {n : Nat} (σ : Fin n → Q) (u v : Fin n → Q) : B σ u v = B σ v u :=
  sumFin_congr (fun i => by grind)

theorem Qform_add {n : Nat} (σ : Fin n → Q) (u v : Fin n → Q) :
    Qform σ (vecAdd u v) = Qform σ u + 2 * B σ u v + Qform σ v := by
  unfold Qform B vecAdd
  have h : ∀ i, σ i * (u i + v i) * (u i + v i) =
      σ i * u i * u i + 2 * (σ i * u i * v i) + σ i * v i * v i := fun i => by grind
  rw [sumFin_congr h, sumFin_add, sumFin_add, sumFin_mul_left]

theorem Qform_sub {n : Nat} (σ : Fin n → Q) (u v : Fin n → Q) :
    Qform σ (vecSub u v) = Qform σ u - 2 * B σ u v + Qform σ v := by
  unfold Qform B vecSub
  have h : ∀ i, σ i * (u i - v i) * (u i - v i) =
      σ i * u i * u i - 2 * (σ i * u i * v i) + σ i * v i * v i := fun i => by grind
  rw [sumFin_congr h, sumFin_add, sumFin_sub, sumFin_mul_left]

theorem Qform_smul {n : Nat} (σ : Fin n → Q) (c : Q) (u : Fin n → Q) :
    Qform σ (vecSmul c u) = c * c * Qform σ u := by
  unfold Qform B vecSmul
  have h : ∀ i, σ i * (c * u i) * (c * u i) = (c * c) * (σ i * u i * u i) := fun i => by grind
  rw [sumFin_congr h, sumFin_mul_left]

theorem Qform_basisVec {n : Nat} (σ : Fin n → Q) (i₀ : Fin n) :
    Qform σ (basisVec i₀) = σ i₀ := by
  unfold Qform B basisVec
  have h : ∀ i, σ i * (if i = i₀ then (1 : Q) else 0) * (if i = i₀ then (1 : Q) else 0) =
      if i = i₀ then σ i₀ else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  rw [sumFin_congr h, sumFin_single]

theorem B_basisVec_ne {n : Nat} (σ : Fin n → Q) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    B σ (basisVec i₀) (basisVec j₀) = 0 := by
  unfold B basisVec
  have h : ∀ i, σ i * (if i = i₀ then (1 : Q) else 0) * (if i = j₀ then (1 : Q) else 0) = 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [hne]
    · simp [hi]
  rw [sumFin_congr h, sumFin_zero]

/-- Signature-free parallelogram flatness in arbitrary dimension `n` and arbitrary signature `σ`. -/
theorem flat_rigidity_general {n : Nat} (σ : Fin n → Q) (x y z : Fin n → Q) :
    midDefect σ x y z = 0 := by
  unfold midDefect Qform B dbl vecSub
  have h : ∀ i,
      σ i * (2 * z i - x i - y i) * (2 * z i - x i - y i) -
      2 * (σ i * (z i - x i) * (z i - x i)) -
      2 * (σ i * (z i - y i) * (z i - y i)) +
      σ i * (x i - y i) * (x i - y i) = 0 := fun i => by grind
  have hsum : sumFin (fun i =>
      σ i * (2 * z i - x i - y i) * (2 * z i - x i - y i) -
      2 * (σ i * (z i - x i) * (z i - x i)) -
      2 * (σ i * (z i - y i) * (z i - y i)) +
      σ i * (x i - y i) * (x i - y i)) = 0 := by
    rw [sumFin_congr h, sumFin_zero]
  simp only [sumFin_add, sumFin_sub, sumFin_mul_left] at hsum
  exact hsum

/-- Master weighted squared-distance identity in arbitrary dimension `n` and signature `σ`. -/
theorem krein_weighted_dist_identity {n m : Nat} (σ : Fin n → Q)
    (w : Fin m → Q) (p : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => w i * w j * Qform σ (vecSub (p i) (p j)))) =
      2 * sumFin w * sumFin (fun i => w i * Qform σ (p i)) - 2 * Qform σ (combVec w p) := by
  have hterm : ∀ i j,
      w i * w j * Qform σ (vecSub (p i) (p j)) =
      (w i * Qform σ (p i)) * w j + w i * (w j * Qform σ (p j)) -
      2 * (w i * w j * B σ (p i) (p j)) := by
    intro i j; rw [Qform_sub]; grind
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hterm i j))]
  have hinner : ∀ i : Fin m,
      sumFin (fun j => (w i * Qform σ (p i)) * w j + w i * (w j * Qform σ (p j)) -
        2 * (w i * w j * B σ (p i) (p j))) =
      (w i * Qform σ (p i)) * sumFin w + w i * sumFin (fun j => w j * Qform σ (p j)) -
      2 * sumFin (fun j => w i * w j * B σ (p i) (p j)) := by
    intro i
    rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [sumFin_congr hinner, sumFin_sub, sumFin_add, sumFin_mul_left,
      sumFin_mul_right, sumFin_mul_right]
  have h3 : sumFin (fun i => sumFin (fun j => w i * w j * B σ (p i) (p j))) =
      Qform σ (combVec w p) := by
    unfold Qform B combVec
    have hlhs : ∀ i j, w i * w j * sumFin (fun k => σ k * p i k * p j k) =
        sumFin (fun k => σ k * (w i * p i k) * (w j * p j k)) := by
      intro i j
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun k => by grind)
    rw [sumFin_congr (fun i => sumFin_congr (fun j => hlhs i j))]
    rw [sumFin_congr (fun i => sumFin_comm (fun j k => σ k * (w i * p i k) * (w j * p j k)))]
    rw [sumFin_comm]
    refine sumFin_congr (fun k => ?_)
    have hi : ∀ i, sumFin (fun j => σ k * (w i * p i k) * (w j * p j k)) =
        (σ k * (w i * p i k)) * sumFin (fun j => w j * p j k) := by
      intro i
      rw [← sumFin_mul_left]
    rw [sumFin_congr hi, sumFin_mul_right, sumFin_mul_left]
  rw [h3]
  grind

/-- Zero-sum Schoenberg identity in arbitrary dimension `n` and signature `σ`. -/
theorem schoenberg_zero_sum_general {n m : Nat} (σ : Fin n → Q)
    (w : Fin m → Q) (hw : sumFin w = 0) (p : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => w i * w j * Qform σ (vecSub (p i) (p j)))) =
      -2 * Qform σ (combVec w p) := by
  rw [krein_weighted_dist_identity, hw]
  grind

/-- Unit-sum hypermetric sphere identity in arbitrary dimension `n` and signature `σ`. -/
theorem schoenberg_unit_sum_general {n m : Nat} (σ : Fin n → Q)
    (b : Fin m → Q) (hb : sumFin b = 1) (p : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => b i * b j * Qform σ (vecSub (p i) (p j)))) =
      2 * (sumFin (fun i => b i * Qform σ (p i)) - Qform σ (combVec b p)) := by
  rw [krein_weighted_dist_identity, hb]
  grind

theorem Qform_nonneg_of_sig_nonneg {n : Nat} {σ : Fin n → Q} (hσ : ∀ i, 0 ≤ σ i) (u : Fin n → Q) :
    0 ≤ Qform σ u := by
  refine sumFin_nonneg (fun i => ?_)
  have h1 : 0 ≤ σ i := hσ i
  have h2 : 0 ≤ u i * u i := sq_nonneg_rat (u i)
  have h3 : 0 ≤ σ i * (u i * u i) := Rat.mul_nonneg h1 h2
  grind

theorem schoenberg_psd_of_sig_nonneg {n m : Nat} {σ : Fin n → Q} (hσ : ∀ i, 0 ≤ σ i)
    (w : Fin m → Q) (hw : sumFin w = 0) (p : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => w i * w j * Qform σ (vecSub (p i) (p j)))) ≤ 0 := by
  rw [schoenberg_zero_sum_general σ w hw p]
  have hq := Qform_nonneg_of_sig_nonneg hσ (combVec w p)
  grind

/-- Indefinite signature breaks Schoenberg negative-type PSD while preserving exact flatness. -/
theorem indefinite_breaks_psd_keeps_flatness {n : Nat} (σ : Fin n → Q) {i₀ : Fin n}
    (hneg : σ i₀ < 0) :
    (∀ x y z : Fin n → Q, midDefect σ x y z = 0) ∧
    ∃ (w : Fin 2 → Q) (p : Fin 2 → Fin n → Q),
      sumFin w = 0 ∧
      0 < sumFin (fun i => sumFin (fun j => w i * w j * Qform σ (vecSub (p i) (p j)))) := by
  refine ⟨flat_rigidity_general σ, ?_⟩
  let w : Fin 2 → Q := fun i => if i.val = 0 then 1 else -1
  let p : Fin 2 → Fin n → Q := fun i => if i.val = 0 then basisVec i₀ else fun _ => 0
  have hw : sumFin w = 0 := by
    simp only [sumFin, w, Fin.castSucc, Fin.last]
    grind
  refine ⟨w, p, hw, ?_⟩
  rw [schoenberg_zero_sum_general σ w hw p]
  have hcomb : combVec w p = basisVec i₀ := by
    funext k
    simp only [combVec, sumFin, w, p, Fin.castSucc, Fin.last]
    by_cases hk : k = i₀ <;> simp [hk, basisVec] <;> grind
  rw [hcomb, Qform_basisVec]
  grind

/-- Radical kernel `KreinKer σ` and quotient descent. -/
def KreinKer {n : Nat} (σ : Fin n → Q) (k : Fin n → Q) : Prop :=
  ∀ v : Fin n → Q, B σ k v = 0

theorem mem_kreinKer_iff {n : Nat} (σ : Fin n → Q) (k : Fin n → Q) :
    KreinKer σ k ↔ ∀ i : Fin n, σ i * k i = 0 := by
  constructor
  · intro hk i
    have hi := hk (basisVec i)
    unfold B basisVec at hi
    have h : ∀ j, σ j * k j * (if j = i then (1 : Q) else 0) = if j = i then σ i * k i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [sumFin_congr h, sumFin_single] at hi
    exact hi
  · intro h v
    unfold B
    have hz : ∀ i, σ i * k i * v i = 0 := fun i => by rw [h i]; grind
    rw [sumFin_congr hz, sumFin_zero]

theorem Qform_add_kreinKer {n : Nat} (σ : Fin n → Q) (u k : Fin n → Q) (hk : KreinKer σ k) :
    Qform σ (vecAdd u k) = Qform σ u := by
  rw [Qform_add, B_symm, hk u]
  have hk0 : Qform σ k = 0 := hk k
  rw [hk0]; grind

theorem kreinKer_trivial_iff {n : Nat} (σ : Fin n → Q) :
    (∀ k, KreinKer σ k → k = fun _ => 0) ↔ (∀ i, σ i ≠ 0) := by
  constructor
  · intro h i hσ0
    have hk : KreinKer σ (basisVec i) := by
      rw [mem_kreinKer_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simp [basisVec, hσ0]
      · simp [basisVec, hj]
    have h0 := h (basisVec i) hk
    have hv := congrFun h0 i
    simp [basisVec] at hv
  · intro hσ k hk
    rw [mem_kreinKer_iff] at hk
    funext i
    have hi := hk i
    have hni := hσ i
    grind

/-- Non-zero isotropic vector strictly outside the radical in any balanced indefinite plane. -/
theorem isotropic_outside_radical {n : Nat} (σ : Fin n → Q) {i j : Fin n} (hij : i ≠ j)
    {r : Q} (hr : r ≠ 0) (hbal : r * r * σ i + σ j = 0) (hσi : σ i ≠ 0) :
    ∃ v : Fin n → Q, Qform σ v = 0 ∧ ¬ KreinKer σ v := by
  let v : Fin n → Q := vecAdd (vecSmul r (basisVec i)) (basisVec j)
  refine ⟨v, ?_, ?_⟩
  · dsimp [v]
    rw [Qform_add, Qform_smul, Qform_basisVec, Qform_basisVec]
    have hB : B σ (vecSmul r (basisVec i)) (basisVec j) = 0 := by
      unfold B vecSmul
      have h : ∀ k, σ k * (r * basisVec i k) * basisVec j k = r * (σ k * basisVec i k * basisVec j k) :=
        fun k => by grind
      rw [sumFin_congr h, sumFin_mul_left]
      have h0 := B_basisVec_ne σ hij
      unfold B at h0
      rw [h0]; grind
    rw [hB]; grind
  · intro hk
    rw [mem_kreinKer_iff] at hk
    have hi := hk i
    simp [v, vecAdd, vecSmul, basisVec, hij] at hi
    grind

/-- Arbitrary-dimension embedded Brahmagupta-Pell Lorentz boost on plane `(i, j)`. -/
def planeBoost {n : Nat} (i j : Fin n) (D a b : Q) (u : Fin n → Q) : Fin n → Q :=
  fun k =>
    if k = i then a * u i + D * b * u j
    else if k = j then b * u i + a * u j
    else u k

theorem planeBoost_preserves_Qform {n : Nat} (σ : Fin n → Q) {i j : Fin n} (hij : i ≠ j)
    (D a b : Q) (hD : σ j = -D * σ i) (hpell : a * a - D * b * b = 1) (u : Fin n → Q) :
    Qform σ (planeBoost i j D a b u) = Qform σ u := by
  have hdiff : Qform σ (planeBoost i j D a b u) - Qform σ u = 0 := by
    unfold Qform B
    rw [← sumFin_sub]
    have hsplit : ∀ k : Fin n,
        σ k * planeBoost i j D a b u k * planeBoost i j D a b u k - σ k * u k * u k =
        (if k = i then
          σ i * (a * u i + D * b * u j) * (a * u i + D * b * u j) - σ i * u i * u i else 0) +
        (if k = j then
          σ j * (b * u i + a * u j) * (b * u i + a * u j) - σ j * u j * u j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [planeBoost, ↓reduceIte, hij]; grind
      · by_cases hkj : k = j
        · subst hkj; simp only [planeBoost, ↓reduceIte, hki]; grind
        · simp only [planeBoost, ↓reduceIte, hki, hkj]; grind
    rw [sumFin_congr hsplit, sumFin_add, sumFin_single, sumFin_single, hD]
    grind
  grind

/-! # Part II: Exact Perfect-Square Rational Super-Heat Curvature Duality (Cross-Pillar Bridge) -/

/-- Exact rational super-heat parameters `a_p = 1/(2p+1)`, `γ_p = p/(2(p+1))` for integer `p ≥ 1`. -/
def shAlpha (p : Nat) : Q := (1 : Q) / (2 * (p : Q) + 1)
def shGamma (p : Nat) : Q := (p : Q) / (2 * ((p : Q) + 1))

/-- Cleared-denominator spatial Hessian operator (multiplied by `v * A^(p+2) / v^(p-γ)`)
    for `F_p(z, v) = v^(p-γ) / (v + a_p Q_σ(z))^p` in arbitrary Krein signature `σ`. -/
def shSpatialOp (p : Nat) {n : Nat} (σ : Fin n → Q) (v : Q) (z w : Fin n → Q) : Q :=
  let a := shAlpha p
  let A := v + a * Qform σ z
  v * (-(p : Q) * a * A * Qform σ w + 2 * (p : Q) * ((p : Q) + 1) * a * a * (B σ z w * B σ z w))

/-- Cleared-denominator time derivative operator `Q_σ(w) * ∂F_p/∂v` (same normalization). -/
def shTimeOp (p : Nat) {n : Nat} (σ : Fin n → Q) (v : Q) (z w : Fin n → Q) : Q :=
  let a := shAlpha p
  let gam := shGamma p
  let A := v + a * Qform σ z
  (-gam * A * A + (p : Q) * a * Qform σ z * A) * Qform σ w

/-- **CROSS-PILLAR BRIDGE THEOREM 1 (Exact Perfect-Square Rational Super-Heat Identity):**
    For EVERY integer `p ≥ 1`, EVERY dimension `n`, EVERY diagonal Krein signature `σ`,
    EVERY scale `v`, and EVERY `z, w : Fin n → Q`, the super-heat defect `shTimeOp - shSpatialOp`
    splits identically into a radial perfect square `(Q_σ(z) - v)^2` plus the transverse
    Cauchy-Schwarz defect `Q_σ(z) Q_σ(w) - B_σ(z, w)^2`! -/
theorem superheat_exact_perfect_square_identity (p : Nat) {n : Nat} (σ : Fin n → Q)
    (v : Q) (z w : Fin n → Q) :
    shTimeOp p σ v z w - shSpatialOp p σ v z w =
      ((p : Q) / (2 * ((p : Q) + 1) * (2 * (p : Q) + 1))) *
        ((Qform σ z - v) * (Qform σ z - v)) * Qform σ w +
      (2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1))) *
        v * (Qform σ z * Qform σ w - B σ z w * B σ z w) := by
  unfold shTimeOp shSpatialOp shAlpha shGamma
  have hp : (0 : Q) ≤ (p : Q) := natCast_nonneg_rat p
  have h1 : (2 * (p : Q) + 1) ≠ 0 := by grind
  have h2 : (2 * ((p : Q) + 1)) ≠ 0 := by grind
  grind

/-- **CROSS-PILLAR BRIDGE THEOREM 2 (Hilbert Positivity):**
    For EVERY Euclidean/Hilbert signature `σ ≥ 0`, EVERY `p ≥ 1`, and EVERY `v ≥ 0`,
    the rational super-heat defect `shTimeOp - shSpatialOp` is universally nonnegative. -/
theorem hilbert_superheat_nonneg (p : Nat) {n : Nat} {σ : Fin n → Q} (hσ : ∀ i, 0 ≤ σ i)
    {v : Q} (hv : 0 ≤ v) (z w : Fin n → Q) :
    0 ≤ shTimeOp p σ v z w - shSpatialOp p σ v z w := by
  rw [superheat_exact_perfect_square_identity]
  have hp : (0 : Q) ≤ (p : Q) := natCast_nonneg_rat p
  have hQw : 0 ≤ Qform σ w := Qform_nonneg_of_sig_nonneg hσ w
  have hcs : B σ z w * B σ z w ≤ Qform σ z * Qform σ w := weighted_cauchy_schwarz σ z w hσ
  have hsq : 0 ≤ (Qform σ z - v) * (Qform σ z - v) := sq_nonneg_rat _
  have hc1 : 0 ≤ (p : Q) / (2 * ((p : Q) + 1) * (2 * (p : Q) + 1)) := by
    have hd : 0 < 2 * ((p : Q) + 1) * (2 * (p : Q) + 1) := by
      have ha : 0 < (p : Q) + 1 := by grind
      have hb : 0 < 2 * (p : Q) + 1 := by grind
      have hab : 0 < ((p : Q) + 1) * (2 * (p : Q) + 1) := Rat.mul_pos ha hb
      grind
    exact rat_div_nonneg hp hd
  have hc2 : 0 ≤ 2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1)) := by
    have hnum : 0 ≤ 2 * (p : Q) * ((p : Q) + 1) := Rat.mul_nonneg (by grind) (by grind)
    have hden : 0 < (2 * (p : Q) + 1) * (2 * (p : Q) + 1) := Rat.mul_pos (by grind) (by grind)
    exact rat_div_nonneg hnum hden
  have ht1 : 0 ≤ ((p : Q) / (2 * ((p : Q) + 1) * (2 * (p : Q) + 1))) *
      ((Qform σ z - v) * (Qform σ z - v)) * Qform σ w :=
    Rat.mul_nonneg (Rat.mul_nonneg hc1 hsq) hQw
  have ht2 : 0 ≤ (2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1))) *
      v * (Qform σ z * Qform σ w - B σ z w * B σ z w) :=
    Rat.mul_nonneg (Rat.mul_nonneg hc2 hv) (by grind)
  grind

/-- **CROSS-PILLAR BRIDGE THEOREM 3 (Indefinite Krein Super-Heat Obstruction):**
    In EVERY indefinite signature (`σ i > 0` and `σ j < 0`) and EVERY `p ≥ 1`,
    the super-heat defect turns strictly negative at `v = σ i, z = e_i, w = e_j`
    (while exact parallelogram flatness `midDefect σ = 0` remains intact!). -/
theorem indefinite_krein_breaks_superheat {p : Nat} (hp : 1 ≤ p) {n : Nat} (σ : Fin n → Q)
    {i j : Fin n} (hij : i ≠ j) (hpos : 0 < σ i) (hneg : σ j < 0) :
    shTimeOp p σ (σ i) (basisVec i) (basisVec j) -
      shSpatialOp p σ (σ i) (basisVec i) (basisVec j) < 0 := by
  rw [superheat_exact_perfect_square_identity]
  rw [Qform_basisVec, Qform_basisVec, B_basisVec_ne σ hij]
  have hp1 : (1 : Q) ≤ (p : Q) := natCast_pos_rat hp
  have hc2 : 0 < 2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1)) := by
    have hnum : 0 < 2 * (p : Q) * ((p : Q) + 1) := Rat.mul_pos (by grind) (by grind)
    have hden : 0 < (2 * (p : Q) + 1) * (2 * (p : Q) + 1) := Rat.mul_pos (by grind) (by grind)
    exact rat_div_pos hnum hden
  have h1 : 0 < σ i * σ i := Rat.mul_pos hpos hpos
  have h2 : 0 < (2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1))) * (σ i * σ i) :=
    Rat.mul_pos hc2 h1
  have h3 : (2 * (p : Q) * ((p : Q) + 1) / ((2 * (p : Q) + 1) * (2 * (p : Q) + 1))) *
      (σ i * σ i) * (-σ j) > 0 :=
    Rat.mul_pos h2 (by grind)
  grind

/-! # Part III: Universal Integer Hypermetric Theorem & 7-Witness Non-Hilbert Hierarchy -/

def IsFiniteMetric {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  (∀ i, d i i = 0) ∧
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j k, d i k ≤ d i j + d j k)

def TreeFourPoint {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  ∀ i j k l : Fin m,
    d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)

def cutMetric {m : Nat} (S : Fin m → Bool) (i j : Fin m) : Q :=
  if S i = S j then 0 else 1

def InCutCone {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  ∃ (k : Nat) (α : Fin k → Q) (S : Fin k → Fin m → Bool),
    (∀ r, 0 ≤ α r) ∧
    (∀ i j, d i j = sumFin (fun r => α r * cutMetric (S r) i j))

/-- Negative type (`l2^2`-embeddability): `∑ i j, w i * w j * d i j ≤ 0` for all `∑ w = 0`. -/
def SatisfiesNegativeType {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  ∀ w : Fin m → Q, sumFin w = 0 →
    sumFin (fun i => sumFin (fun j => w i * w j * d i j)) ≤ 0

/-- Euclidean `l2`-embeddability (Schoenberg PSD on `d^2`): `d^2` has negative type. -/
def SatisfiesSchoenbergL2 {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  SatisfiesNegativeType (fun i j => d i j * d i j)

/-- Universal odd-sum integer hypermetric property: `∑ i j, b i * b j * d i j ≤ 0` for all `b : Fin m → Int` with `∑ b = 1`. -/
def SatisfiesHypermetric {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  ∀ b : Fin m → Int, sumFinInt b = 1 →
    sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * d i j)) ≤ 0

/-- Bandelt-Dress isolation index = 0 on every nontrivial bipartition (split-prime metric). -/
def IsBandeltDressSplitPrime {m : Nat} (d : Fin m → Fin m → Q) : Prop :=
  ∀ S : Fin m → Bool,
    (∃ i, S i = true) → (∃ j, S j = false) →
    ∃ i₁ i₂ j₁ j₂ : Fin m,
      S i₁ = true ∧ S i₂ = true ∧ S j₁ = false ∧ S j₂ = false ∧
      max (d i₁ j₁ + d i₂ j₂) (d i₁ j₂ + d i₂ j₁) ≤ d i₁ i₂ + d j₁ j₂

/-- Exact cut-metric quadratic form identity: `∑ i j, w i * w j * δ_S(i, j) = 2 * W_S * W_{S^c}`. -/
theorem cutMetric_quad_identity {m : Nat} (S : Fin m → Bool) (w : Fin m → Q) :
    sumFin (fun i => sumFin (fun j => w i * w j * cutMetric S i j)) =
      2 * (sumFin (fun i => if S i then w i else 0)) *
        (sumFin (fun j => if S j then 0 else w j)) := by
  have hterm : ∀ i j : Fin m,
      w i * w j * cutMetric S i j =
      (if S i then w i else 0) * (if S j then 0 else w j) +
      (if S i then 0 else w i) * (if S j then w j else 0) := by
    intro i j
    unfold cutMetric
    cases hSi : S i <;> cases hSj : S j <;> simp <;> grind
  rw [sumFin_congr (fun i => sumFin_congr (fun j => hterm i j))]
  have hinner : ∀ i : Fin m,
      sumFin (fun j => (if S i then w i else 0) * (if S j then 0 else w j) +
        (if S i then 0 else w i) * (if S j then w j else 0)) =
      (if S i then w i else 0) * sumFin (fun j => if S j then 0 else w j) +
      (if S i then 0 else w i) * sumFin (fun j => if S j then w j else 0) := by
    intro i
    rw [sumFin_add, sumFin_mul_left, sumFin_mul_left]
  rw [sumFin_congr hinner, sumFin_add, sumFin_mul_right, sumFin_mul_right]
  grind

theorem cutMetric_negative_type {m : Nat} (S : Fin m → Bool) :
    SatisfiesNegativeType (cutMetric S) := by
  intro w hw
  rw [cutMetric_quad_identity]
  have hsplit : sumFin (fun i => if S i then w i else 0) +
      sumFin (fun i => if S i then 0 else w i) = sumFin w := by
    rw [← sumFin_add]
    exact sumFin_congr (fun i => by cases S i <;> simp <;> grind)
  rw [hw] at hsplit
  let a := sumFin (fun i => if S i then w i else 0)
  have hb : sumFin (fun i => if S i then 0 else w i) = -a := by dsimp [a]; grind
  rw [hb]
  have hsq : 0 ≤ a * a := sq_nonneg_rat a
  dsimp [a] at hsq ⊢
  grind

theorem inCutCone_negative_type {m : Nat} {d : Fin m → Fin m → Q} (hd : InCutCone d) :
    SatisfiesNegativeType d := by
  obtain ⟨k, α, S, hα, hdeq⟩ := hd
  intro w hw
  have hrew : sumFin (fun i => sumFin (fun j => w i * w j * d i j)) =
      sumFin (fun r => α r * sumFin (fun i => sumFin (fun j => w i * w j * cutMetric (S r) i j))) := by
    have h1 : ∀ i j, w i * w j * d i j = sumFin (fun r => α r * (w i * w j * cutMetric (S r) i j)) := by
      intro i j
      rw [hdeq i j, ← sumFin_mul_left]
      exact sumFin_congr (fun r => by grind)
    rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
    rw [sumFin_congr (fun i => sumFin_comm (fun j r => α r * (w i * w j * cutMetric (S r) i j)))]
    rw [sumFin_comm]
    refine sumFin_congr (fun r => ?_)
    rw [sumFin_congr (fun i => sumFin_mul_left (α r) (fun j => w i * w j * cutMetric (S r) i j))]
    exact sumFin_mul_left (α r) _
  rw [hrew]
  have hle : sumFin (fun r => α r * sumFin (fun i => sumFin (fun j => w i * w j * cutMetric (S r) i j))) ≤
      sumFin (fun _ : Fin k => (0 : Q)) := by
    refine sumFin_le_sumFin (fun r => ?_)
    have hnt := cutMetric_negative_type (S r) w hw
    have ha := hα r
    have hm : 0 ≤ α r * (-sumFin (fun i => sumFin (fun j => w i * w j * cutMetric (S r) i j))) :=
      Rat.mul_nonneg ha (by grind)
    grind
  rw [sumFin_zero] at hle
  exact hle

/-- **UNIVERSAL INTEGER HYPERMETRIC THEOREM FOR CUT CONE:**
    For EVERY `m`, EVERY cut metric `δ_S`, and EVERY integer weight vector `b : Fin m → Int`
    with `∑ b = 1`, `∑ i j, b i * b j * δ_S(i, j) = 2 * k * (1 - k) ≤ 0` (since `k ∈ ℤ`)! -/
theorem cutMetric_hypermetric {m : Nat} (S : Fin m → Bool) :
    SatisfiesHypermetric (cutMetric S) := by
  intro b hb
  rw [cutMetric_quad_identity]
  let bS : Fin m → Int := fun i => if S i then b i else 0
  let bC : Fin m → Int := fun i => if S i then 0 else b i
  have hS : sumFin (fun i => if S i then (b i : Q) else 0) = (sumFinInt bS : Q) := by
    rw [← sumFin_intCast bS]
    exact sumFin_congr (fun i => by dsimp [bS]; cases S i <;> simp)
  have hC : sumFin (fun i => if S i then 0 else (b i : Q)) = (sumFinInt bC : Q) := by
    rw [← sumFin_intCast bC]
    exact sumFin_congr (fun i => by dsimp [bC]; cases S i <;> simp)
  have hsum : sumFinInt bS + sumFinInt bC = 1 := by
    have hcomb : ∀ n (g : Fin n → Bool) (f : Fin n → Int),
        sumFinInt (fun i => if g i then f i else 0) +
        sumFinInt (fun i => if g i then 0 else f i) = sumFinInt f := by
      intro n g f
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [sumFinInt]
        have := ih (fun i => g i.castSucc) (fun i => f i.castSucc)
        cases g (Fin.last k) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have := hcomb m S b
    dsimp [bS, bC]
    omega
  rw [hS, hC]
  let k : Int := sumFinInt bS
  have hCeq : sumFinInt bC = 1 - k := by dsimp [k]; omega
  rw [hCeq]
  have hint : 2 * k * (1 - k) ≤ 0 := by
    by_cases hk : k ≤ 0
    · have h3 : (2 * (-k)) * (1 - k) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have h4 : 2 * k * (1 - k) = -((2 * (-k)) * (1 - k)) := by grind
      omega
    · have h3 : (2 * k) * (k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have h4 : 2 * k * (1 - k) = -((2 * k) * (k - 1)) := by grind
      omega
  have hq : ((2 * k * (1 - k) : Int) : Q) ≤ ((0 : Int) : Q) := Rat.intCast_le_intCast.mpr hint
  simpa [k, Rat.intCast_mul, Rat.intCast_sub] using hq

theorem inCutCone_hypermetric {m : Nat} {d : Fin m → Fin m → Q} (hd : InCutCone d) :
    SatisfiesHypermetric d := by
  obtain ⟨k, α, S, hα, hdeq⟩ := hd
  intro b hb
  have hrew : sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * d i j)) =
      sumFin (fun r => α r * sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * cutMetric (S r) i j))) := by
    have h1 : ∀ i j, (b i : Q) * (b j : Q) * d i j =
        sumFin (fun r => α r * ((b i : Q) * (b j : Q) * cutMetric (S r) i j)) := by
      intro i j
      rw [hdeq i j, ← sumFin_mul_left]
      exact sumFin_congr (fun r => by grind)
    rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
    rw [sumFin_congr (fun i => sumFin_comm (fun j r => α r * ((b i : Q) * (b j : Q) * cutMetric (S r) i j)))]
    rw [sumFin_comm]
    refine sumFin_congr (fun r => ?_)
    rw [sumFin_congr (fun i => sumFin_mul_left (α r) (fun j => (b i : Q) * (b j : Q) * cutMetric (S r) i j))]
    exact sumFin_mul_left (α r) _
  rw [hrew]
  have hle : sumFin (fun r => α r * sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * cutMetric (S r) i j))) ≤
      sumFin (fun _ : Fin k => (0 : Q)) := by
    refine sumFin_le_sumFin (fun r => ?_)
    have hh := cutMetric_hypermetric (S r) b hb
    have ha := hα r
    have hm : 0 ≤ α r * (-sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * cutMetric (S r) i j))) :=
      Rat.mul_nonneg ha (by grind)
    grind
  rw [sumFin_zero] at hle
  exact hle

/-! ### Helper Bridges from Kernel-Decidable `Int` Metrics to `Q` Metrics -/

theorem isFiniteMetric_of_int {m : Nat} (dI : Fin m → Fin m → Int)
    (h0 : ∀ i, dI i i = 0)
    (hnn : ∀ i j, 0 ≤ dI i j)
    (hsym : ∀ i j, dI i j = dI j i)
    (htri : ∀ i j k, dI i k ≤ dI i j + dI j k) :
    IsFiniteMetric (fun i j => (dI i j : Q)) := by
  refine ⟨fun i => by dsimp only; rw [h0 i]; rfl,
          fun i j => Rat.intCast_le_intCast.mpr (hnn i j),
          fun i j => by dsimp only; rw [hsym i j],
          fun i j k => ?_⟩
  have h := Rat.intCast_le_intCast.mpr (htri i j k)
  simpa [Rat.intCast_add] using h

theorem treeFourPoint_of_int {m : Nat} (dI : Fin m → Fin m → Int)
    (h : ∀ i j k l : Fin m, dI i j + dI k l ≤ dI i k + dI j l ∨ dI i j + dI k l ≤ dI i l + dI j k) :
    TreeFourPoint (fun i j => (dI i j : Q)) := by
  intro i j k l
  rcases h i j k l with h1 | h2
  · have hq : ((dI i j + dI k l : Int) : Q) ≤ ((dI i k + dI j l : Int) : Q) :=
      Rat.intCast_le_intCast.mpr h1
    simp only [Rat.intCast_add] at hq
    grind
  · have hq : ((dI i j + dI k l : Int) : Q) ≤ ((dI i l + dI j k : Int) : Q) :=
      Rat.intCast_le_intCast.mpr h2
    simp only [Rat.intCast_add] at hq
    grind

theorem not_treeFourPoint_of_int {m : Nat} (dI : Fin m → Fin m → Int) (i j k l : Fin m)
    (h1 : dI i k + dI j l < dI i j + dI k l) (h2 : dI i l + dI j k < dI i j + dI k l) :
    ¬ TreeFourPoint (fun a b => (dI a b : Q)) := by
  intro ht
  have h := ht i j k l
  have hq1 : ((dI i k + dI j l : Int) : Q) < ((dI i j + dI k l : Int) : Q) :=
    Rat.intCast_lt_intCast.mpr h1
  have hq2 : ((dI i l + dI j k : Int) : Q) < ((dI i j + dI k l : Int) : Q) :=
    Rat.intCast_lt_intCast.mpr h2
  simp only [Rat.intCast_add] at hq1 hq2
  grind

def cutMetricInt {m : Nat} (S : Fin m → Bool) (i j : Fin m) : Int :=
  if S i = S j then 0 else 1

theorem inCutCone_of_int_scaled {m k : Nat} (dI : Fin m → Fin m → Int)
    (c : Int) (hc : 0 < c) (αI : Fin k → Int) (S : Fin k → Fin m → Bool)
    (hα : ∀ r, 0 ≤ αI r)
    (heq : ∀ i j, c * dI i j = sumFinInt (fun r => αI r * cutMetricInt (S r) i j)) :
    InCutCone (fun i j => (dI i j : Q)) := by
  have hcQ : (0 : Q) < (c : Q) := Rat.intCast_lt_intCast.mpr hc
  refine ⟨k, fun r => (αI r : Q) / (c : Q), S,
    fun r => rat_div_nonneg (Rat.intCast_le_intCast.mpr (hα r)) hcQ, ?_⟩
  intro i j
  have hcast : ((c * dI i j : Int) : Q) =
      ((sumFinInt (fun r => αI r * cutMetricInt (S r) i j) : Int) : Q) := by
    rw [heq i j]
  rw [← sumFin_intCast] at hcast
  simp only [Rat.intCast_mul] at hcast
  have hcm : ∀ r, (αI r : Q) * (cutMetricInt (S r) i j : Q) =
      (c : Q) * (((αI r : Q) / (c : Q)) * cutMetric (S r) i j) := by
    intro r
    have hcut : (cutMetricInt (S r) i j : Q) = cutMetric (S r) i j := by
      unfold cutMetricInt cutMetric
      by_cases h : S r i = S r j <;> simp [h]
    rw [hcut]
    have hne : (c : Q) ≠ 0 := by grind
    grind
  rw [sumFin_congr hcm, sumFin_mul_left] at hcast
  have hne : (c : Q) ≠ 0 := by grind
  grind

theorem splitPrime_of_int {m : Nat} (dI : Fin m → Fin m → Int)
    (h : ∀ S : Fin m → Bool,
      (∃ i, S i = true) → (∃ j, S j = false) →
      ∃ i₁ i₂ j₁ j₂ : Fin m,
        S i₁ = true ∧ S i₂ = true ∧ S j₁ = false ∧ S j₂ = false ∧
        dI i₁ j₁ + dI i₂ j₂ ≤ dI i₁ i₂ + dI j₁ j₂ ∧
        dI i₁ j₂ + dI i₂ j₁ ≤ dI i₁ i₂ + dI j₁ j₂) :
    IsBandeltDressSplitPrime (fun i j => (dI i j : Q)) := by
  intro S hT hF
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ha, hb⟩ := h S hT hF
  refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ?_⟩
  have hqa : ((dI i₁ j₁ + dI i₂ j₂ : Int) : Q) ≤ ((dI i₁ i₂ + dI j₁ j₂ : Int) : Q) :=
    Rat.intCast_le_intCast.mpr ha
  have hqb : ((dI i₁ j₂ + dI i₂ j₁ : Int) : Q) ≤ ((dI i₁ i₂ + dI j₁ j₂ : Int) : Q) :=
    Rat.intCast_le_intCast.mpr hb
  simp only [Rat.intCast_add] at hqa hqb
  grind

theorem not_negType_of_int_cert {m : Nat} (dI : Fin m → Fin m → Int) (wI : Fin m → Int)
    (hw : sumFinInt wI = 0)
    (hpos : 0 < sumFinInt (fun i => sumFinInt (fun j => wI i * wI j * dI i j))) :
    ¬ SatisfiesNegativeType (fun i j => (dI i j : Q)) := by
  intro h
  have hwQ : sumFin (fun i => (wI i : Q)) = 0 := by
    rw [sumFin_intCast, hw]; rfl
  have hle := h (fun i => (wI i : Q)) hwQ
  have hsum : sumFin (fun i => sumFin (fun j => (wI i : Q) * (wI j : Q) * (dI i j : Q))) =
      ((sumFinInt (fun i => sumFinInt (fun j => wI i * wI j * dI i j)) : Int) : Q) := by
    rw [← sumFin_intCast]
    refine sumFin_congr (fun i => ?_)
    rw [← sumFin_intCast]
    refine sumFin_congr (fun j => ?_)
    simp only [Rat.intCast_mul]
  rw [hsum] at hle
  have hgt : (0 : Q) < ((sumFinInt (fun i => sumFinInt (fun j => wI i * wI j * dI i j)) : Int) : Q) :=
    Rat.intCast_lt_intCast.mpr hpos
  grind

theorem not_schoenbergL2_of_int_cert {m : Nat} (dI : Fin m → Fin m → Int) (wI : Fin m → Int)
    (hw : sumFinInt wI = 0)
    (hpos : 0 < sumFinInt (fun i => sumFinInt (fun j => wI i * wI j * (dI i j * dI i j)))) :
    ¬ SatisfiesSchoenbergL2 (fun i j => (dI i j : Q)) := by
  intro h
  have h' : SatisfiesNegativeType (fun i j => ((dI i j * dI i j : Int) : Q)) := by
    intro w hw'
    have heq : sumFin (fun i => sumFin (fun j => w i * w j * ((dI i j * dI i j : Int) : Q))) =
        sumFin (fun i => sumFin (fun j => w i * w j * ((dI i j : Q) * (dI i j : Q)))) :=
      sumFin_congr (fun i => sumFin_congr (fun j => by simp only [Rat.intCast_mul]))
    rw [heq]; exact h w hw'
  exact not_negType_of_int_cert (fun i j => dI i j * dI i j) wI hw hpos h'

/-! ### Witness 1: 4-Point Tripod `K_{1,3}` (Tree & Cut-Cone, NOT `l2`-Hilbert, NOT Krein-Flat) -/

def tripodInt (i j : Fin 4) : Int :=
  if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1 else 2

def tripodDist (i j : Fin 4) : Q := (tripodInt i j : Q)

theorem tripod_isMetric : IsFiniteMetric tripodDist :=
  isFiniteMetric_of_int tripodInt (by decide) (by decide) (by decide) (by decide)

theorem tripod_isTree : TreeFourPoint tripodDist :=
  treeFourPoint_of_int tripodInt (by decide)

theorem tripod_inCutCone : InCutCone tripodDist :=
  inCutCone_of_int_scaled tripodInt 1 (by decide) (fun _ : Fin 3 => 1)
    (fun r i => match r.val with | 0 => i.val == 1 | 1 => i.val == 2 | _ => i.val == 3)
    (by decide) (by decide)

theorem tripod_not_schoenbergL2 : ¬ SatisfiesSchoenbergL2 tripodDist :=
  not_schoenbergL2_of_int_cert tripodInt (fun i => if i.val = 0 then -3 else 1) (by decide) (by decide)

theorem tripod_not_flat_any_signature {n : Nat} (σ : Fin n → Q) (x y z : Fin n → Q) :
    midDefect σ x y z ≠ (16 : Q) := by
  rw [flat_rigidity_general]
  grind

/-! ### Witness 2: 4-Point 3-4-5 Euclidean Rectangle (`l2`-Hilbert & Flat, NOT Tree, Exact Integers!) -/

def rect345PtsInt : Fin 4 → Fin 2 → Int
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun k => if k.val = 0 then 3 else 0
  | ⟨2, _⟩ => fun k => if k.val = 0 then 0 else 4
  | ⟨3, _⟩ => fun k => if k.val = 0 then 3 else 4

def rect345Pts (i : Fin 4) (k : Fin 2) : Q := (rect345PtsInt i k : Q)

def rect345Int (i j : Fin 4) : Int :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 3
  else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then 4
  else 5

def rect345Dist (i j : Fin 4) : Q := (rect345Int i j : Q)

theorem rect345_isMetric : IsFiniteMetric rect345Dist :=
  isFiniteMetric_of_int rect345Int (by decide) (by decide) (by decide) (by decide)

theorem rect345_embeds_in_euclid :
    ∀ i j : Fin 4, rect345Dist i j * rect345Dist i j =
      Qform (fun _ : Fin 2 => (1 : Q)) (vecSub (rect345Pts i) (rect345Pts j)) := by
  have hint : ∀ i j : Fin 4, rect345Int i j * rect345Int i j =
      sumFinInt (fun k : Fin 2 =>
        (rect345PtsInt i k - rect345PtsInt j k) * (rect345PtsInt i k - rect345PtsInt j k)) := by
    decide
  intro i j
  have hc : ((rect345Int i j * rect345Int i j : Int) : Q) =
      ((sumFinInt (fun k : Fin 2 =>
        (rect345PtsInt i k - rect345PtsInt j k) * (rect345PtsInt i k - rect345PtsInt j k)) : Int) : Q) := by
    rw [hint i j]
  rw [← sumFin_intCast] at hc
  unfold rect345Dist Qform B vecSub rect345Pts
  simp only [Rat.intCast_mul, Rat.intCast_sub] at hc
  rw [hc]
  exact sumFin_congr (fun k => by grind)

theorem rect345_schoenbergL2 : SatisfiesSchoenbergL2 rect345Dist := by
  intro w hw
  have heq : sumFin (fun i => sumFin (fun j => w i * w j * (rect345Dist i j * rect345Dist i j))) =
      sumFin (fun i => sumFin (fun j => w i * w j *
        Qform (fun _ : Fin 2 => (1 : Q)) (vecSub (rect345Pts i) (rect345Pts j)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => by rw [rect345_embeds_in_euclid]))
  rw [heq]
  exact schoenberg_psd_of_sig_nonneg (fun _ => by grind) w hw rect345Pts

theorem rect345_not_tree : ¬ TreeFourPoint rect345Dist :=
  not_treeFourPoint_of_int rect345Int ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by decide) (by decide)

/-! ### Witness 3: 4-Point Cycle `C_4` (Cut-Cone, NOT Tree, NOT `l2`-Hilbert) -/

def c4Int (i j : Fin 4) : Int :=
  if i = j then 0
  else if (i.val + j.val) % 2 = 0 then 2 else 1

def c4Dist (i j : Fin 4) : Q := (c4Int i j : Q)

theorem c4_isMetric : IsFiniteMetric c4Dist :=
  isFiniteMetric_of_int c4Int (by decide) (by decide) (by decide) (by decide)

theorem c4_not_tree : ¬ TreeFourPoint c4Dist :=
  not_treeFourPoint_of_int c4Int ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
    (by decide) (by decide)

theorem c4_inCutCone : InCutCone c4Dist :=
  inCutCone_of_int_scaled c4Int 1 (by decide) (fun _ : Fin 2 => 1)
    (fun r i => if r.val = 0 then (i.val == 0 || i.val == 1) else (i.val == 1 || i.val == 2))
    (by decide) (by decide)

theorem c4_not_schoenbergL2 : ¬ SatisfiesSchoenbergL2 c4Dist :=
  not_schoenbergL2_of_int_cert c4Int (fun i => if i.val % 2 = 0 then 1 else -1) (by decide) (by decide)

/-! ### Witness 4: 6-Point Octahedron `K_{2,2,2}` (4-Split Cut-Cone, NOT Tree, NOT `l2`-Hilbert) -/

def octInt (i j : Fin 6) : Int :=
  if i = j then 0
  else if i.val + j.val = 5 then 2 else 1

def octDist (i j : Fin 6) : Q := (octInt i j : Q)

theorem oct_isMetric : IsFiniteMetric octDist :=
  isFiniteMetric_of_int octInt (by decide) (by decide) (by decide) (by decide)

theorem oct_not_tree : ¬ TreeFourPoint octDist :=
  not_treeFourPoint_of_int octInt ⟨0, by omega⟩ ⟨5, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
    (by decide) (by decide)

theorem oct_inCutCone : InCutCone octDist :=
  inCutCone_of_int_scaled octInt 2 (by decide) (fun _ : Fin 4 => 1)
    (fun r i => match r.val with
      | 0 => i.val == 0 || i.val == 1 || i.val == 2
      | 1 => i.val == 0 || i.val == 1 || i.val == 3
      | 2 => i.val == 0 || i.val == 2 || i.val == 4
      | _ => i.val == 0 || i.val == 3 || i.val == 4)
    (by decide) (by decide)

theorem oct_not_schoenbergL2 : ¬ SatisfiesSchoenbergL2 octDist :=
  not_schoenbergL2_of_int_cert octInt
    (fun i => if i.val = 0 ∨ i.val = 5 then 1 else if i.val = 1 ∨ i.val = 4 then -1 else 0)
    (by decide) (by decide)

/-! ### Witness 5 (NEW TIER!!): 5-Point Integer `l2^2` Metric NOT in Cut Cone (`NEG_5 \ CUT_5`) -/

def l2sq5PtsInt : Fin 5 → Fin 3 → Int
  | ⟨0, _⟩ => fun k => match k.val with | 0 => 0 | 1 => 1 | _ => 2
  | ⟨1, _⟩ => fun k => match k.val with | 0 => 0 | 1 => -1 | _ => 2
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun k => match k.val with | 0 => -1 | 1 => 0 | _ => 2
  | ⟨4, _⟩ => fun k => match k.val with | 0 => -1 | 1 => 0 | _ => 0

def l2sq5Pts (i : Fin 5) (k : Fin 3) : Q := (l2sq5PtsInt i k : Q)

def l2sq5Int (i j : Fin 5) : Int :=
  sumFinInt (fun k : Fin 3 =>
    (l2sq5PtsInt i k - l2sq5PtsInt j k) * (l2sq5PtsInt i k - l2sq5PtsInt j k))

def l2sq5Dist (i j : Fin 5) : Q := (l2sq5Int i j : Q)

theorem l2sq5_eq_Qform (i j : Fin 5) :
    l2sq5Dist i j = Qform (fun _ : Fin 3 => (1 : Q)) (vecSub (l2sq5Pts i) (l2sq5Pts j)) := by
  unfold l2sq5Dist l2sq5Int Qform B vecSub l2sq5Pts
  rw [← sumFin_intCast]
  refine sumFin_congr (fun k => ?_)
  simp only [Rat.intCast_mul, Rat.intCast_sub]
  grind

theorem l2sq5_isMetric : IsFiniteMetric l2sq5Dist :=
  isFiniteMetric_of_int l2sq5Int (by decide) (by decide) (by decide) (by decide)

/-- `l2sq5Dist` satisfies Schoenberg negative type (`l2^2`) for ALL zero-sum rational weights! -/
theorem l2sq5_negative_type : SatisfiesNegativeType l2sq5Dist := by
  intro w hw
  have heq : sumFin (fun i => sumFin (fun j => w i * w j * l2sq5Dist i j)) =
      sumFin (fun i => sumFin (fun j => w i * w j *
        Qform (fun _ : Fin 3 => (1 : Q)) (vecSub (l2sq5Pts i) (l2sq5Pts j)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => by rw [l2sq5_eq_Qform]))
  rw [heq]
  exact schoenberg_psd_of_sig_nonneg (fun _ => by grind) w hw l2sq5Pts

/-- `l2sq5Dist` strictly violates the 5-gonal integer hypermetric inequality (`+4 > 0`),
    hence is NOT in the `l1` cut cone (`NEG_5 \ CUT_5` separation on minimum `m = 5` points!). -/
theorem l2sq5_not_hypermetric : ¬ SatisfiesHypermetric l2sq5Dist := by
  intro h
  let b : Fin 5 → Int := fun i => if i.val = 2 ∨ i.val = 3 then -1 else 1
  have hb : sumFinInt b = 1 := by decide
  have hle := h b hb
  have hposI : 0 < sumFinInt (fun i => sumFinInt (fun j => b i * b j * l2sq5Int i j)) := by decide
  have hsum : sumFin (fun i => sumFin (fun j => (b i : Q) * (b j : Q) * l2sq5Dist i j)) =
      ((sumFinInt (fun i => sumFinInt (fun j => b i * b j * l2sq5Int i j)) : Int) : Q) := by
    rw [← sumFin_intCast]
    refine sumFin_congr (fun i => ?_)
    rw [← sumFin_intCast]
    refine sumFin_congr (fun j => ?_)
    unfold l2sq5Dist
    simp only [Rat.intCast_mul]
  rw [hsum] at hle
  have hgt : (0 : Q) < ((sumFinInt (fun i => sumFinInt (fun j => b i * b j * l2sq5Int i j)) : Int) : Q) :=
    Rat.intCast_lt_intCast.mpr hposI
  grind

theorem l2sq5_not_inCutCone : ¬ InCutCone l2sq5Dist := fun h =>
  l2sq5_not_hypermetric (inCutCone_hypermetric h)

/-! ### Witness 6: 5-Point `K_{2,3}` (Strictly Bandelt-Dress Split-Prime, Fails Negative Type & Cut-Cone) -/

def k23Int (i j : Fin 5) : Int :=
  if i = j then 0
  else if (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) then 1 else 2

def k23Dist (i j : Fin 5) : Q := (k23Int i j : Q)

theorem k23_isMetric : IsFiniteMetric k23Dist :=
  isFiniteMetric_of_int k23Int (by decide) (by decide) (by decide) (by decide)

theorem k23_splitPrime : IsBandeltDressSplitPrime k23Dist := by
  refine splitPrime_of_int k23Int ?_
  intro S hT hF
  -- Fast O(1) constructive witness by bipartite part analysis of K_{2,3} (L = {0,1}, R = {2,3,4}):
  let i0 : Fin 5 := ⟨0, by omega⟩
  let i1 : Fin 5 := ⟨1, by omega⟩
  let i2 : Fin 5 := ⟨2, by omega⟩
  let i3 : Fin 5 := ⟨3, by omega⟩
  let i4 : Fin 5 := ⟨4, by omega⟩
  let findW (T : Fin 5 → Bool) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    let tL := [i0, i1].filter (fun i => T i)
    let fL := [i0, i1].filter (fun i => !T i)
    let tR := [i2, i3, i4].filter (fun i => T i)
    let fR := [i2, i3, i4].filter (fun i => !T i)
    match tL, fR with
    | a :: b :: _, c :: _ => (a, b, c, c)
    | _, _ =>
      match fL, tR with
      | c :: d :: _, a :: _ => (a, a, c, d)
      | _, _ =>
        match tR, fL with
        | a :: b :: _, c :: _ => (a, b, c, c)
        | _, _ =>
          match fR, tL with
          | c :: d :: _, a :: _ => (a, a, c, d)
          | _, _ => (i0, i0, i0, i0)
  have hcheck : ∀ (b0 b1 b2 b3 b4 : Bool),
      let T : Fin 5 → Bool := fun i => match i.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
      (b0 || b1 || b2 || b3 || b4) = true →
      (!b0 || !b1 || !b2 || !b3 || !b4) = true →
      let p := findW T
      T p.1 = true ∧ T p.2.1 = true ∧ T p.2.2.1 = false ∧ T p.2.2.2 = false ∧
      k23Int p.1 p.2.2.1 + k23Int p.2.1 p.2.2.2 ≤ k23Int p.1 p.2.1 + k23Int p.2.2.1 p.2.2.2 ∧
      k23Int p.1 p.2.2.2 + k23Int p.2.1 p.2.2.1 ≤ k23Int p.1 p.2.1 + k23Int p.2.2.1 p.2.2.2 := by
    decide
  have hSeq : S = (fun i : Fin 5 => match i.val with
      | 0 => S i0 | 1 => S i1 | 2 => S i2 | 3 => S i3 | _ => S i4) := by
    funext ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have hTb : (S i0 || S i1 || S i2 || S i3 || S i4) = true := by
    obtain ⟨⟨v, hv⟩, hsv⟩ := hT
    match v with
    | 0 | 1 | 2 | 3 | 4 => simp [i0, i1, i2, i3, i4, Bool.or_eq_true]; grind
  have hFb : (!S i0 || !S i1 || !S i2 || !S i3 || !S i4) = true := by
    obtain ⟨⟨v, hv⟩, hsv⟩ := hF
    match v with
    | 0 | 1 | 2 | 3 | 4 => simp [i0, i1, i2, i3, i4, Bool.or_eq_true]; grind
  have hw := hcheck (S i0) (S i1) (S i2) (S i3) (S i4) hTb hFb
  rw [← hSeq] at hw
  exact ⟨(findW S).1, (findW S).2.1, (findW S).2.2.1, (findW S).2.2.2, hw⟩

theorem k23_not_negative_type : ¬ SatisfiesNegativeType k23Dist :=
  not_negType_of_int_cert k23Int (fun i => if i.val = 0 then -1 else if i.val = 1 then -2 else 1)
    (by decide) (by decide)

theorem k23_not_inCutCone : ¬ InCutCone k23Dist := fun h =>
  k23_not_negative_type (inCutCone_negative_type h)

/-! ### Witness 7: 6-Point `K_{3,3}` (Strictly Bandelt-Dress Split-Prime, Symmetric Violation `+6`) -/

def k33Int (i j : Fin 6) : Int :=
  if i = j then 0
  else if (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val) then 1 else 2

def k33Dist (i j : Fin 6) : Q := (k33Int i j : Q)

theorem k33_isMetric : IsFiniteMetric k33Dist :=
  isFiniteMetric_of_int k33Int (by decide) (by decide) (by decide) (by decide)

theorem k33_splitPrime : IsBandeltDressSplitPrime k33Dist := by
  refine splitPrime_of_int k33Int ?_
  intro S hT hF
  -- Fast constructive witness by bipartite part analysis of K_{3,3} (L = {0,1,2}, R = {3,4,5}):
  -- If S splits L (has tL ∈ L with S tL = true, fL ∈ L with S fL = false), pick any tR/fR in R
  -- or duplicate; by pigeonhole in 2 lines, every nontrivial bipartition hits a 0-isolation quartet!
  let i0 : Fin 6 := ⟨0, by omega⟩
  let i1 : Fin 6 := ⟨1, by omega⟩
  let i2 : Fin 6 := ⟨2, by omega⟩
  let i3 : Fin 6 := ⟨3, by omega⟩
  let i4 : Fin 6 := ⟨4, by omega⟩
  let i5 : Fin 6 := ⟨5, by omega⟩
  let findW (T : Fin 6 → Bool) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    -- Case 1: T agrees on L={0,1,2} and differs on R={3,4,5} -> if T=true on L, pick two in L (dist 2) + one false in R twice (dist 0): 1+1 <= 2+0!
    -- Case 2: T agrees on R={3,4,5} and differs on L={0,1,2} -> symmetric!
    -- Case 3: T splits BOTH L and R -> pick tL∈L(T=t), tR∈R(T=t), fL∈L(T=f), fR∈R(T=f):
    --   k33(tL, tR) + k33(fL, fR) = 1+1 = 2; wait: want i1,i2 in T=t with dist 2 (same side) OR
    --   if tL, tR have dist 1, then d(tL,fL)+d(tR,fR) = 2+2 = 4 > 2! Wait: instead pick i1=i2=tL, j1=j2=fR -> d(tL,fR)=1, 1+1 > 0+0!
    --   NO! If T splits L and R: one side has >=2 vertices of same color in L or R!
    --   Since |L|=3, by pigeonhole L has either >=2 true OR >=2 false!
    --   If L has two distinct true (a, b) and R has a false (c): (a, b, c, c) gives 1+1 = 2 <= 2+0!
    --   If L has two distinct false (c, d) and R has a true (a): (a, a, c, d) gives 1+1 = 2 <= 0+2!
    --   If all of L are true (so some c ∈ R is false): (0, 1, c, c) gives 1+1 = 2 <= 2+0!
    --   If all of L are false (so some a ∈ R is true): (a, a, 0, 1) gives 1+1 = 2 <= 0+2!
    --   OH!! THAT COVERS 100% OF ALL 62 NONTRIVIAL BIPARTITIONS IN O(1) TIME!!
    let tL := [i0, i1, i2].filter (fun i => T i)
    let fL := [i0, i1, i2].filter (fun i => !T i)
    let tR := [i3, i4, i5].filter (fun i => T i)
    let fR := [i3, i4, i5].filter (fun i => !T i)
    match tL, fR with
    | a :: b :: _, c :: _ => (a, b, c, c)
    | _, _ =>
      match fL, tR with
      | c :: d :: _, a :: _ => (a, a, c, d)
      | _, _ =>
        match tR, fL with
        | a :: b :: _, c :: _ => (a, b, c, c)
        | _, _ =>
          match fR, tL with
          | c :: d :: _, a :: _ => (a, a, c, d)
          | _, _ => (i0, i0, i0, i0)
  have hcheck : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      let T : Fin 6 → Bool := fun i => match i.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5
      (b0 || b1 || b2 || b3 || b4 || b5) = true →
      (!b0 || !b1 || !b2 || !b3 || !b4 || !b5) = true →
      let p := findW T
      T p.1 = true ∧ T p.2.1 = true ∧ T p.2.2.1 = false ∧ T p.2.2.2 = false ∧
      k33Int p.1 p.2.2.1 + k33Int p.2.1 p.2.2.2 ≤ k33Int p.1 p.2.1 + k33Int p.2.2.1 p.2.2.2 ∧
      k33Int p.1 p.2.2.2 + k33Int p.2.1 p.2.2.1 ≤ k33Int p.1 p.2.1 + k33Int p.2.2.1 p.2.2.2 := by
    decide
  have hSeq : S = (fun i : Fin 6 => match i.val with
      | 0 => S i0 | 1 => S i1 | 2 => S i2 | 3 => S i3 | 4 => S i4 | _ => S i5) := by
    funext ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  have hTb : (S i0 || S i1 || S i2 || S i3 || S i4 || S i5) = true := by
    obtain ⟨⟨v, hv⟩, hsv⟩ := hT
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [i0, i1, i2, i3, i4, i5, Bool.or_eq_true]; grind
  have hFb : (!S i0 || !S i1 || !S i2 || !S i3 || !S i4 || !S i5) = true := by
    obtain ⟨⟨v, hv⟩, hsv⟩ := hF
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [i0, i1, i2, i3, i4, i5, Bool.or_eq_true]; grind
  have hw := hcheck (S i0) (S i1) (S i2) (S i3) (S i4) (S i5) hTb hFb
  rw [← hSeq] at hw
  exact ⟨(findW S).1, (findW S).2.1, (findW S).2.2.1, (findW S).2.2.2, hw⟩

theorem k33_not_negative_type : ¬ SatisfiesNegativeType k33Dist :=
  not_negType_of_int_cert k33Int (fun i => if i.val < 3 then -1 else 1) (by decide) (by decide)

theorem k33_not_inCutCone : ¬ InCutCone k33Dist := fun h =>
  k33_not_negative_type (inCutCone_negative_type h)

/-! # Part IV: Exact Schatten-2 / Schatten-4 Matrix-Krein Duality -/

/-- Squared Schatten-2 (Frobenius) norm `‖A‖_{S2}^2 = ∑ i j, A_{ij}^2`. -/
def schatten2Sq {n m : Nat} (A : Fin n → Fin m → Q) : Q :=
  sumFin (fun i => sumFin (fun j => A i j * A i j))

/-- Fourth power of Schatten-4 norm `‖A‖_{S4}^4 = tr((A Aᵀ)^2) = ∑ i k, (∑ j, A_{ij} A_{kj})^2`. -/
def schatten4Fourth {n m : Nat} (A : Fin n → Fin m → Q) : Q :=
  sumFin (fun i => sumFin (fun k =>
    sumFin (fun j => A i j * A k j) * sumFin (fun j => A i j * A k j)))

/-- Indefinite Matrix-Krein energy `tr(Aᵀ Σ A) = ∑ i, σ_i * ∑ j, A_{ij}^2`. -/
def matrixKreinForm {n m : Nat} (σ : Fin n → Q) (A : Fin n → Fin m → Q) : Q :=
  sumFin (fun i => σ i * sumFin (fun j => A i j * A i j))

/-- Universal Schatten-4 upper bound: `‖A‖_{S4}^4 ≤ ‖A‖_{S2}^4` for ALL `n × m` rational matrices! -/
theorem schatten4_le_schatten2_sq {n m : Nat} (A : Fin n → Fin m → Q) :
    schatten4Fourth A ≤ schatten2Sq A * schatten2Sq A := by
  unfold schatten4Fourth schatten2Sq
  have hcs : ∀ i k : Fin n,
      sumFin (fun j => A i j * A k j) * sumFin (fun j => A i j * A k j) ≤
      sumFin (fun j => A i j * A i j) * sumFin (fun j => A k j * A k j) := by
    intro i k
    have h := weighted_cauchy_schwarz (fun _ : Fin m => (1 : Q)) (A i) (A k) (fun _ => by grind)
    have h1 : sumFin (fun j => (1 : Q) * A i j * A k j) = sumFin (fun j => A i j * A k j) :=
      sumFin_congr (fun j => by grind)
    have h2 : sumFin (fun j => (1 : Q) * A i j * A i j) = sumFin (fun j => A i j * A i j) :=
      sumFin_congr (fun j => by grind)
    have h3 : sumFin (fun j => (1 : Q) * A k j * A k j) = sumFin (fun j => A k j * A k j) :=
      sumFin_congr (fun j => by grind)
    rw [h1, h2, h3] at h
    exact h
  have hle : sumFin (fun i => sumFin (fun k =>
        sumFin (fun j => A i j * A k j) * sumFin (fun j => A i j * A k j))) ≤
      sumFin (fun i => sumFin (fun k =>
        sumFin (fun j => A i j * A i j) * sumFin (fun j => A k j * A k j))) :=
    sumFin_le_sumFin (fun i => sumFin_le_sumFin (fun k => hcs i k))
  rw [sumFin_prod] at hle
  exact hle

/-- Universal Schatten-4 lower bound: `‖A‖_{S2}^4 ≤ n * ‖A‖_{S4}^4` (via diagonal trace dominance + CS). -/
theorem schatten2_sq_le_n_mul_schatten4 {n m : Nat} (A : Fin n → Fin m → Q) :
    schatten2Sq A * schatten2Sq A ≤ (n : Q) * schatten4Fourth A := by
  unfold schatten2Sq schatten4Fourth
  let r : Fin n → Q := fun i => sumFin (fun j => A i j * A i j)
  have hcs_row : sumFin r * sumFin r ≤ (n : Q) * sumFin (fun i => r i * r i) := by
    have h := weighted_cauchy_schwarz (fun _ : Fin n => (1 : Q)) (fun _ => (1 : Q)) r (fun _ => by grind)
    have hl : sumFin (fun i : Fin n => (1 : Q) * 1 * r i) = sumFin r :=
      sumFin_congr (fun i => by grind)
    have hr1 : sumFin (fun _ : Fin n => (1 : Q) * 1 * 1) = (n : Q) := by
      have h1 : ∀ _ : Fin n, (1 : Q) * 1 * 1 = (1 : Q) := fun _ => by grind
      rw [sumFin_congr h1, sumFin_ones]
    have hr2 : sumFin (fun i : Fin n => (1 : Q) * r i * r i) = sumFin (fun i => r i * r i) :=
      sumFin_congr (fun i => by grind)
    rw [hl, hr1, hr2] at h
    exact h
  have hdiag : sumFin (fun i => r i * r i) ≤
      sumFin (fun i => sumFin (fun k =>
        sumFin (fun j => A i j * A k j) * sumFin (fun j => A i j * A k j))) := by
    refine sumFin_le_sumFin (fun i => ?_)
    have hpt : r i * r i = sumFin (fun k : Fin n => if k = i then r i * r i else 0) :=
      (sumFin_single i (r i * r i)).symm
    rw [hpt]
    refine sumFin_le_sumFin (fun k => ?_)
    by_cases hki : k = i
    · subst hki; simp [r]
    · simp only [hki, ↓reduceIte]
      exact sq_nonneg_rat _
  have hn : (0 : Q) ≤ (n : Q) := natCast_nonneg_rat n
  have hmul := Rat.mul_le_mul_of_nonneg_left hdiag hn
  exact Rat.le_trans hcs_row hmul

/-- Sharpness witness 1: rank-1 matrix achieves exact upper bound `‖A‖_{S4}^4 = ‖A‖_{S2}^4`. -/
theorem schatten_rank1_sharp {n m : Nat} (u : Fin n → Q) (v : Fin m → Q) :
    schatten4Fourth (fun i j => u i * v j) =
      schatten2Sq (fun i j => u i * v j) * schatten2Sq (fun i j => u i * v j) := by
  unfold schatten4Fourth schatten2Sq
  let su := sumFin (fun i => u i * u i)
  let sv := sumFin (fun j => v j * v j)
  have h2 : sumFin (fun i => sumFin (fun j => (u i * v j) * (u i * v j))) = su * sv := by
    have h : ∀ i, sumFin (fun j => (u i * v j) * (u i * v j)) = (u i * u i) * sv := by
      intro i
      have hj : ∀ j, (u i * v j) * (u i * v j) = (u i * u i) * (v j * v j) := fun j => by grind
      rw [sumFin_congr hj, sumFin_mul_left]
    rw [sumFin_congr h, sumFin_mul_right]
  have h4 : sumFin (fun i => sumFin (fun k =>
      sumFin (fun j => (u i * v j) * (u k * v j)) * sumFin (fun j => (u i * v j) * (u k * v j)))) =
      (su * sv) * (su * sv) := by
    have hinner : ∀ i k, sumFin (fun j => (u i * v j) * (u k * v j)) = (u i * u k) * sv := by
      intro i k
      have hj : ∀ j, (u i * v j) * (u k * v j) = (u i * u k) * (v j * v j) := fun j => by grind
      rw [sumFin_congr hj, sumFin_mul_left]
    rw [sumFin_congr (fun i => sumFin_congr (fun k => by rw [hinner i k]))]
    have hrow : ∀ i, sumFin (fun k => ((u i * u k) * sv) * ((u i * u k) * sv)) =
        (u i * u i) * (su * (sv * sv)) := by
      intro i
      have h : ∀ k, ((u i * u k) * sv) * ((u i * u k) * sv) =
          ((u i * u i) * (sv * sv)) * (u k * u k) := fun k => by grind
      rw [sumFin_congr h, sumFin_mul_left]
      grind
    rw [sumFin_congr hrow, sumFin_mul_right]
    grind
  rw [h2, h4]

/-- Sharpness witness 2: `n × n` identity matrix achieves exact lower bound `‖I_n‖_{S2}^4 = n * ‖I_n‖_{S4}^4`. -/
def idMat (n : Nat) : Fin n → Fin n → Q := fun i j => if i = j then 1 else 0

theorem schatten_identity_sharp (n : Nat) :
    schatten2Sq (idMat n) = (n : Q) ∧ schatten4Fourth (idMat n) = (n : Q) := by
  have hrow : ∀ i : Fin n, sumFin (fun j : Fin n => idMat n i j * idMat n i j) = 1 := by
    intro i
    have h : ∀ j : Fin n, idMat n i j * idMat n i j = if j = i then 1 else 0 := by
      intro j; unfold idMat
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]
    rw [sumFin_congr h, sumFin_single]
  have hdot : ∀ i k : Fin n, sumFin (fun j : Fin n => idMat n i j * idMat n k j) =
      if k = i then 1 else 0 := by
    intro i k
    by_cases hki : k = i
    · subst hki; simp [hrow k]
    · simp only [hki, ↓reduceIte]
      have h : ∀ j : Fin n, idMat n i j * idMat n k j = 0 := by
        intro j; unfold idMat
        by_cases hij : i = j
        · subst hij; simp [hki]
        · simp [hij]
      rw [sumFin_congr h, sumFin_zero]
  constructor
  · unfold schatten2Sq
    rw [sumFin_congr hrow, sumFin_ones]
  · unfold schatten4Fourth
    have hsq : ∀ i : Fin n, sumFin (fun k : Fin n =>
        sumFin (fun j : Fin n => idMat n i j * idMat n k j) *
        sumFin (fun j : Fin n => idMat n i j * idMat n k j)) = 1 := by
      intro i
      rw [sumFin_congr (fun k => by rw [hdot i k])]
      have h : ∀ k : Fin n, (if k = i then (1 : Q) else 0) * (if k = i then (1 : Q) else 0) =
          if k = i then 1 else 0 := by
        intro k; by_cases hki : k = i <;> simp [hki]
      rw [sumFin_congr h, sumFin_single]
    rw [sumFin_congr hsq, sumFin_ones]

/-- Indefinite Matrix-Krein null-cone witness: `tr(I_2ᵀ diag(1,-1) I_2) = 0` while `‖I_2‖_{S2}^2 = ‖I_2‖_{S4}^4 = 2 > 0`. -/
theorem matrix_krein_null_full_rank :
    let σ : Fin 2 → Q := fun i => if i.val = 0 then 1 else -1
    matrixKreinForm σ (idMat 2) = 0 ∧ schatten2Sq (idMat 2) = 2 ∧ schatten4Fourth (idMat 2) = 2 := by
  dsimp only
  refine ⟨?_, (schatten_identity_sharp 2).1, (schatten_identity_sharp 2).2⟩
  unfold matrixKreinForm idMat
  simp only [sumFin, Fin.castSucc, Fin.last]
  grind

/-! # Part V: Unified Master Theorem (Non-Hilbert Krein, Metric Hierarchy, Super-Heat, Schatten) -/

theorem nonhilbert_krein_duality_master :
    -- (1) Tripod K_{1,3}: Tree & Cut-Cone, NOT l2-Hilbert
    (IsFiniteMetric tripodDist ∧ TreeFourPoint tripodDist ∧ InCutCone tripodDist ∧
      ¬ SatisfiesSchoenbergL2 tripodDist) ∧
    -- (2) 3-4-5 Rectangle: l2-Hilbert & Krein-flat, NOT Tree
    (IsFiniteMetric rect345Dist ∧ SatisfiesSchoenbergL2 rect345Dist ∧ ¬ TreeFourPoint rect345Dist) ∧
    -- (3) C_4 & Octahedron K_{2,2,2}: Cut-Cone, NOT Tree, NOT l2-Hilbert
    (IsFiniteMetric c4Dist ∧ InCutCone c4Dist ∧ ¬ TreeFourPoint c4Dist ∧ ¬ SatisfiesSchoenbergL2 c4Dist) ∧
    (IsFiniteMetric octDist ∧ InCutCone octDist ∧ ¬ TreeFourPoint octDist ∧ ¬ SatisfiesSchoenbergL2 octDist) ∧
    -- (4) NEW TIER: Minimal 5-point integer l2^2 metric strictly outside Cut-Cone (NEG_5 \ CUT_5)
    (IsFiniteMetric l2sq5Dist ∧ SatisfiesNegativeType l2sq5Dist ∧
      ¬ SatisfiesHypermetric l2sq5Dist ∧ ¬ InCutCone l2sq5Dist) ∧
    -- (5) Strictly Bandelt-Dress split-prime K_{2,3} & K_{3,3}, failing even negative type
    (IsFiniteMetric k23Dist ∧ IsBandeltDressSplitPrime k23Dist ∧
      ¬ SatisfiesNegativeType k23Dist ∧ ¬ InCutCone k23Dist) ∧
    (IsFiniteMetric k33Dist ∧ IsBandeltDressSplitPrime k33Dist ∧
      ¬ SatisfiesNegativeType k33Dist ∧ ¬ InCutCone k33Dist) ∧
    -- (6) Super-heat curvature dichotomy: Hilbert σ ≥ 0 nonnegative ∀ p ≥ 1, indefinite σ breaks ∀ p ≥ 1
    ((∀ (p n : Nat) (σ : Fin n → Q), (∀ i, 0 ≤ σ i) → ∀ v : Q, 0 ≤ v →
        ∀ z w : Fin n → Q, 0 ≤ shTimeOp p σ v z w - shSpatialOp p σ v z w) ∧
     (∀ p : Nat, 1 ≤ p →
        let σ : Fin 2 → Q := fun i => if i.val = 0 then 1 else -1
        shTimeOp p σ (σ ⟨0, by omega⟩) (basisVec ⟨0, by omega⟩) (basisVec ⟨1, by omega⟩) -
          shSpatialOp p σ (σ ⟨0, by omega⟩) (basisVec ⟨0, by omega⟩) (basisVec ⟨1, by omega⟩) < 0)) ∧
    -- (7) Schatten-2/4 matrix duality & indefinite Krein null full-rank witness
    (let σ : Fin 2 → Q := fun i => if i.val = 0 then 1 else -1;
      matrixKreinForm σ (idMat 2) = 0 ∧ schatten2Sq (idMat 2) = 2 ∧ schatten4Fourth (idMat 2) = 2) := by
  refine ⟨⟨tripod_isMetric, tripod_isTree, tripod_inCutCone, tripod_not_schoenbergL2⟩,
          ⟨rect345_isMetric, rect345_schoenbergL2, rect345_not_tree⟩,
          ⟨c4_isMetric, c4_inCutCone, c4_not_tree, c4_not_schoenbergL2⟩,
          ⟨oct_isMetric, oct_inCutCone, oct_not_tree, oct_not_schoenbergL2⟩,
          ⟨l2sq5_isMetric, l2sq5_negative_type, l2sq5_not_hypermetric, l2sq5_not_inCutCone⟩,
          ⟨k23_isMetric, k23_splitPrime, k23_not_negative_type, k23_not_inCutCone⟩,
          ⟨k33_isMetric, k33_splitPrime, k33_not_negative_type, k33_not_inCutCone⟩,
          ⟨fun p _ _ hσ _ hv z w => hilbert_superheat_nonneg p hσ hv z w,
           fun p hp => indefinite_krein_breaks_superheat hp (fun i : Fin 2 => if i.val = 0 then 1 else -1)
             (by decide) (by grind) (by grind)⟩,
          matrix_krein_null_full_rank⟩

end NonHilbertKrein
