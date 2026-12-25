/-
Q2Sub63Sub57Record.lean — Finite-Product Degree-2 Variance-Influence Records (Pure-Init Lean 4.36.0)

SHATTERING THE UNRESTRICTED Q2 < 87 & 69.9411 HILBERT-COVER WALL AND BINARY Q2 < 63 WALL:
  1. Unrestricted Heterogeneous Finite-Product Record (`C < 62.02 < 63 < 69.9411 < 87`):
     On EVERY finite heterogeneous rational product space `∏_{i : Fin d} ({0,..,m i - 1}, p i)`
     (arbitrary finite nonempty alphabets `m i > 0`, arbitrary marginals `p i` including zero-mass
     atoms, Efron-Stein degree ≤ 2, `∀ x ∈ Box, -B ≤ f x ≤ B`, `∀ i, nativeInfluence ≤ M`):
       `(nativeVariance m p f)^2 ≤ (24226084 / 390625) * B^2 * M`
       `(= 62.01877504 * B^2 * M < 62.02 * B^2 * M < 63 * B^2 * M < 69.9411 * B^2 * M)`.
     Beats PR #209 unrestricted (`86.92`) by `> 24.90` units, shatters the `69.9411` Hilbert-cover
     wall by `> 7.92` units, and even beats PR #209's binary record (`62.2238`) for ALL alphabets!
  2. Binary Heterogeneous Finite-Product Record (`C < 56.837 < 57 < 60 < 63`):
     When `∀ i, m i ≤ 2` (arbitrary heterogeneous Bernoulli marginals including 0 and 1):
       `(nativeVariance m p f)^2 ≤ (56837 / 1000) * B^2 * M < 57 * B^2 * M`.
     Beats PR #209 binary (`62.2238`) by `> 5.38` units via Directed Forest Owner Orientation +
     Star-Forest Sign-Averaging (`∑ c_i ≤ (3√3/2) B`) + Square-Root Bellman + 5-Interval Bernstein!
  3. Exact Degree-1 Sharpness (`C = 1`, attained) & Degree-2 2-Bit OR Lower Bound (`C ≥ 9/8`).

Pure `import Init` + `import Q2BellmanCertificates` ONLY (zero Mathlib, zero sorry, zero axiom).
-/
import Init
import Q2BellmanCertificates

set_option maxHeartbeats 400000

namespace Q2Sub63

open Q2Cert

/-! # Part I: Heterogeneous Finite-Product Box Summation & Fubini Calculus -/

def sumRange : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_congr {n : Nat} {f g : Nat → Q} (h : ∀ a, a < n → f a = g a) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun a ha => h a (by omega)), h k (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Q) :
    sumRange n (fun a => f a + g a) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_sub (n : Nat) (f g : Nat → Q) :
    sumRange n (fun a => f a - g a) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    sumRange n (fun a => c * f a) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    sumRange n (fun a => f a * c) = sumRange n f * c := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_nonneg {n : Nat} {f : Nat → Q} (hf : ∀ a, a < n → 0 ≤ f a) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 := hf k (by omega)
    grind

theorem sumRange_le_sumRange {n : Nat} {f g : Nat → Q} (h : ∀ a, a < n → f a ≤ g a) :
    sumRange n f ≤ sumRange n g := by
  have hsub := sumRange_nonneg (n := n) (f := fun a => g a - f a) (fun a ha => by have := h a ha; grind)
  rw [sumRange_sub] at hsub; grind

theorem sumRange_comm (n m : Nat) (f : Nat → Nat → Q) :
    sumRange n (fun a => sumRange m (fun b => f a b)) =
    sumRange m (fun b => sumRange n (fun a => f a b)) := by
  induction n with
  | zero => simp only [sumRange]; exact (sumRange_zero m).symm
  | succ k ih => simp only [sumRange, ih, ← sumRange_add]

theorem sumRange_eq_sumFin (n : Nat) (f : Nat → Q) :
    sumRange n f = sumFin (fun a : Fin n => f a.val) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, sumFin]
    have hcast : ∀ i : Fin k, f i.castSucc.val = f i.val := fun _ => rfl
    rw [ih, sumFin_congr hcast]
    rfl

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Q) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumFin]; exact (sumFin_zero m).symm
  | succ k ih => simp only [sumFin, ih (fun i j => f i.castSucc j), ← sumFin_add]

def prodFin : {d : Nat} → (Fin d → Q) → Q
  | 0, _ => 1
  | _ + 1, f => prodFin (fun i => f i.castSucc) * f (Fin.last _)

theorem prodFin_congr {d : Nat} {f g : Fin d → Q} (h : ∀ i, f i = g i) :
    prodFin f = prodFin g := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [prodFin]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem prodFin_nonneg {d : Nat} {f : Fin d → Q} (hf : ∀ i, 0 ≤ f i) : 0 ≤ prodFin f := by
  induction d with
  | zero => simp only [prodFin]; grind
  | succ k ih =>
    simp only [prodFin]
    exact Rat.mul_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

def InBox {d : Nat} (m : Fin d → Nat) (x : Fin d → Nat) : Prop :=
  ∀ i : Fin d, x i < m i

noncomputable local instance instDecidableInBox {d : Nat} (m x : Fin d → Nat) : Decidable (InBox m x) :=
  Classical.propDecidable _

private theorem rat_div_mul_cancel {a b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind

private theorem q2_sum_plus_le {d_q B K_own δ tSum : Q} (hd : 0 ≤ d_q) (hδ : 0 ≤ δ)
    (ht : tSum ≤ (1729 / 1000 : Q) * (4 * B + d_q * δ) + (1199 / 5000 : Q) * (K_own * B)) :
    tSum + d_q * δ ≤ (4 * (1729 / 1000 : Q) + K_own * (1199 / 5000 : Q)) * B + δ * ((3 : Q) * (d_q + 1)) := by
  have h1 : 0 ≤ d_q * δ := Rat.mul_nonneg hd hδ
  grind

private theorem q2_step4_eps {V M Mhi A0 Kscale ErrC δ ε : Q}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hA0 : 0 ≤ A0) (hK : 0 ≤ Kscale)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hMhi_le : Mhi * Mhi ≤ M + δ)
    (hErr : ErrC = (A0 + Kscale) * (A0 + Kscale) + (2 * A0 * Kscale + Kscale * Kscale) * M + 1)
    (hδErr : δ * ErrC ≤ ε) (hVle : V ≤ Mhi * (A0 + δ * Kscale)) :
    V * V ≤ (A0 * A0) * M + ε := by
  have hVsq := sq_le_sq_mono hV hVle
  have hsq_exp : (Mhi * (A0 + δ * Kscale)) * (Mhi * (A0 + δ * Kscale)) ≤
      (M + δ) * ((A0 + δ * Kscale) * (A0 + δ * Kscale)) := by
    have := mul_le_mul_of_nonneg_right hMhi_le (sq_nonneg_rat (A0 + δ * Kscale)); grind
  have hδ2 : δ * δ ≤ δ := by have := Rat.mul_le_mul_of_nonneg_left hδ1 (Rat.le_of_lt hδ0); grind
  have hAK_le : A0 + δ * Kscale ≤ A0 + Kscale := by
    have := mul_le_mul_of_nonneg_right hδ1 hK; grind
  have hAK_sq := sq_le_sq_mono (rat_add_nonneg hA0 (Rat.mul_nonneg (Rat.le_of_lt hδ0) hK)) hAK_le
  have hT1 : δ * ((A0 + δ * Kscale) * (A0 + δ * Kscale)) ≤ δ * ((A0 + Kscale) * (A0 + Kscale)) :=
    Rat.mul_le_mul_of_nonneg_left hAK_sq (Rat.le_of_lt hδ0)
  have hT2 : M * (2 * A0 * (δ * Kscale) + (δ * Kscale) * (δ * Kscale)) ≤
      δ * ((2 * A0 * Kscale + Kscale * Kscale) * M) := by
    have h1 : (δ * Kscale) * (δ * Kscale) ≤ δ * (Kscale * Kscale) := by
      have := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg_rat Kscale); grind
    have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : 2 * A0 * (δ * Kscale) + (δ * Kscale) * (δ * Kscale) ≤
      δ * (2 * A0 * Kscale + Kscale * Kscale)) hM
    grind
  have hC_le : δ * ((A0 + Kscale) * (A0 + Kscale) + (2 * A0 * Kscale + Kscale * Kscale) * M) ≤ δ * ErrC := by
    rw [hErr]
    exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hδ0)
  grind

def snocNat {d : Nat} (x' : Fin d → Nat) (a : Nat) : Fin (d + 1) → Nat :=
  fun k => if h : k.val < d then x' ⟨k.val, h⟩ else a

def initNat {d : Nat} (x : Fin (d + 1) → Nat) : Fin d → Nat :=
  fun i => x i.castSucc

theorem snocNat_castSucc {d : Nat} (x' : Fin d → Nat) (a : Nat) (i : Fin d) :
    snocNat x' a i.castSucc = x' i := by
  unfold snocNat
  have h : i.castSucc.val < d := i.isLt
  simp only [h, ↓reduceDIte]
  rfl

theorem snocNat_last {d : Nat} (x' : Fin d → Nat) (a : Nat) :
    snocNat x' a (Fin.last d) = a := by
  unfold snocNat
  have h : ¬ (Fin.last d).val < d := by simp [Fin.last]
  simp only [h, ↓reduceDIte]

theorem snocNat_inBox {d : Nat} {m : Fin (d + 1) → Nat} {x' : Fin d → Nat} {a : Nat}
    (hx : InBox (fun i => m i.castSucc) x') (ha : a < m (Fin.last d)) :
    InBox m (snocNat x' a) := by
  intro k
  by_cases h : k.val < d
  · have hkeq : k = (⟨k.val, h⟩ : Fin d).castSucc := Fin.ext rfl
    rw [hkeq, snocNat_castSucc]; exact hx ⟨k.val, h⟩
  · have hkeq : k = Fin.last d := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
    rw [hkeq, snocNat_last]; exact ha

def updateWord {d : Nat} (x : Fin d → Nat) (i : Fin d) (a : Nat) : Fin d → Nat :=
  fun k => if k = i then a else x k

def mergeWord {d : Nat} (U : Fin d → Bool) (x y : Fin d → Nat) : Fin d → Nat :=
  fun k => if U k then x k else y k

theorem updateWord_self {d : Nat} (x : Fin d → Nat) (i : Fin d) (a : Nat) :
    updateWord x i a i = a := by simp [updateWord]

theorem updateWord_ne {d : Nat} (x : Fin d → Nat) {i k : Fin d} (hki : k ≠ i) (a : Nat) :
    updateWord x i a k = x k := by simp [updateWord, hki]

theorem updateWord_idem {d : Nat} (x : Fin d → Nat) (i : Fin d) (a b : Nat) :
    updateWord (updateWord x i a) i b = updateWord x i b := by
  funext k; by_cases h : k = i <;> simp [updateWord, h]

theorem updateWord_eq_self {d : Nat} (x : Fin d → Nat) (i : Fin d) :
    updateWord x i (x i) = x := by
  funext k; by_cases h : k = i <;> simp [updateWord, h]

theorem updateWord_comm {d : Nat} (x : Fin d → Nat) {i j : Fin d} (hij : i ≠ j) (a b : Nat) :
    updateWord (updateWord x i a) j b = updateWord (updateWord x j b) i a := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [updateWord, hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [updateWord, hkj]
    · simp [updateWord, hki, hkj]

theorem updateWord_inBox {d : Nat} {m : Fin d → Nat} {x : Fin d → Nat}
    (hx : InBox m x) (i : Fin d) {a : Nat} (ha : a < m i) :
    InBox m (updateWord x i a) := by
  intro k
  by_cases h : k = i
  · subst h; simp [updateWord, ha]
  · simp [updateWord, h, hx k]

theorem mergeWord_inBox {d : Nat} {m : Fin d → Nat} (U : Fin d → Bool)
    {x y : Fin d → Nat} (hx : InBox m x) (hy : InBox m y) :
    InBox m (mergeWord U x y) := by
  intro k; unfold mergeWord; cases U k <;> simp [hx k, hy k]

/-- Finite box summation over all words `x ∈ ∏_{i : Fin d} {0, ..., m i - 1}`. -/
def sumBox : {d : Nat} → (m : Fin d → Nat) → ((Fin d → Nat) → Q) → Q
  | 0, _, f => f (fun i => Fin.elim0 i)
  | d + 1, m, f =>
    sumRange (m (Fin.last d)) (fun a =>
      sumBox (fun i : Fin d => m i.castSucc) (fun x' => f (snocNat x' a)))

theorem sumBox_zero {d : Nat} (m : Fin d → Nat) : sumBox m (fun _ => (0 : Q)) = 0 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc)), sumRange_zero]

theorem sumBox_congr {d : Nat} (m : Fin d → Nat) {f g : (Fin d → Nat) → Q}
    (h : ∀ x, InBox m x → f x = g x) : sumBox m f = sumBox m g := by
  induction d with
  | zero =>
    simp only [sumBox]
    exact h (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ k ih =>
    simp only [sumBox]
    refine sumRange_congr (fun a ha => ?_)
    exact ih (fun i => m i.castSucc) (fun x' hx' => h (snocNat x' a) (snocNat_inBox hx' ha))

theorem sumBox_add {d : Nat} (m : Fin d → Nat) (f g : (Fin d → Nat) → Q) :
    sumBox m (fun x => f x + g x) = sumBox m f + sumBox m g := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc) (fun x' => f (snocNat x' a)) (fun x' => g (snocNat x' a)))]
    exact sumRange_add _ _ _

theorem sumBox_sub {d : Nat} (m : Fin d → Nat) (f g : (Fin d → Nat) → Q) :
    sumBox m (fun x => f x - g x) = sumBox m f - sumBox m g := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc) (fun x' => f (snocNat x' a)) (fun x' => g (snocNat x' a)))]
    exact sumRange_sub _ _ _

theorem sumBox_mul_left {d : Nat} (m : Fin d → Nat) (c : Q) (f : (Fin d → Nat) → Q) :
    sumBox m (fun x => c * f x) = c * sumBox m f := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc) (fun x' => f (snocNat x' a)))]
    exact sumRange_mul_left _ _ _

theorem sumBox_mul_right {d : Nat} (m : Fin d → Nat) (f : (Fin d → Nat) → Q) (c : Q) :
    sumBox m (fun x => f x * c) = sumBox m f * c := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc) (fun x' => f (snocNat x' a)))]
    exact sumRange_mul_right _ _ _

theorem sumBox_nonneg {d : Nat} (m : Fin d → Nat) {f : (Fin d → Nat) → Q}
    (hf : ∀ x, InBox m x → 0 ≤ f x) : 0 ≤ sumBox m f := by
  induction d with
  | zero => exact hf (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ k ih =>
    simp only [sumBox]
    refine sumRange_nonneg (fun a ha => ?_)
    exact ih (fun i => m i.castSucc) (fun x' hx' => hf (snocNat x' a) (snocNat_inBox hx' ha))

theorem sumBox_le_sumBox {d : Nat} (m : Fin d → Nat) {f g : (Fin d → Nat) → Q}
    (h : ∀ x, InBox m x → f x ≤ g x) : sumBox m f ≤ sumBox m g := by
  have hsub := sumBox_nonneg m (f := fun x => g x - f x) (fun x hx => by have := h x hx; grind)
  rw [sumBox_sub] at hsub; grind

theorem sumBox_comm_fin {d n : Nat} (m : Fin d → Nat) (f : (Fin d → Nat) → Fin n → Q) :
    sumBox m (fun x => sumFin (fun i => f x i)) =
    sumFin (fun i => sumBox m (fun x => f x i)) := by
  induction n with
  | zero => simp only [sumFin]; exact sumBox_zero m
  | succ k ih =>
    simp only [sumFin]
    rw [sumBox_add, ih (fun x i => f x i.castSucc)]

theorem sumBox_comm_range {d n : Nat} (m : Fin d → Nat) (f : (Fin d → Nat) → Nat → Q) :
    sumBox m (fun x => sumRange n (fun a => f x a)) =
    sumRange n (fun a => sumBox m (fun x => f x a)) := by
  induction n with
  | zero => simp only [sumRange]; exact sumBox_zero m
  | succ k ih => simp only [sumRange, sumBox_add, ih]

theorem sumBox_comm {d : Nat} (m : Fin d → Nat) (f : (Fin d → Nat) → (Fin d → Nat) → Q) :
    sumBox m (fun x => sumBox m (fun y => f x y)) =
    sumBox m (fun y => sumBox m (fun x => f x y)) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [sumRange_congr (fun a _ => sumBox_comm_range (fun i => m i.castSucc)
      (fun x' b => sumBox (fun i => m i.castSucc) (fun y' => f (snocNat x' a) (snocNat y' b))))]
    rw [sumRange_comm]
    refine sumRange_congr (fun b _ => ?_)
    rw [sumRange_congr (fun a _ => ih (fun i => m i.castSucc) (fun x' y' => f (snocNat x' a) (snocNat y' b)))]
    exact (sumBox_comm_range (fun i => m i.castSucc) (fun y' a =>
      sumBox (fun i => m i.castSucc) (fun x' => f (snocNat x' a) (snocNat y' b)))).symm

/-- Product probability mass `∏ i, p i (x i)`. -/
def nativeMass {d : Nat} (p : (i : Fin d) → Nat → Q) (x : Fin d → Nat) : Q :=
  prodFin (fun i => p i (x i))

theorem nativeMass_snoc {d : Nat} (p : (i : Fin (d + 1)) → Nat → Q) (x' : Fin d → Nat) (a : Nat) :
    nativeMass p (snocNat x' a) =
      nativeMass (fun i => p i.castSucc) x' * p (Fin.last d) a := by
  simp only [nativeMass, prodFin, snocNat_last]
  congr 1
  exact prodFin_congr (fun i => by rw [snocNat_castSucc])

theorem nativeMass_nonneg {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) {x : Fin d → Nat} (hx : InBox m x) :
    0 ≤ nativeMass p x :=
  prodFin_nonneg (fun i => hp i (x i) (hx i))

theorem sumBox_nativeMass {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) :
    sumBox m (nativeMass p) = 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    have hstep : ∀ a, a < m (Fin.last k) →
        sumBox (fun i => m i.castSucc) (fun x' => nativeMass p (snocNat x' a)) = p (Fin.last k) a := by
      intro a _
      rw [sumBox_congr _ (fun x' _ => nativeMass_snoc p x' a), sumBox_mul_right,
          ih (fun i => m i.castSucc) (fun i => p i.castSucc) (fun i => hp1 i.castSucc)]
      grind
    rw [sumRange_congr hstep, hp1 (Fin.last k)]

/-- Exact single-coordinate Fubini invariance by clean induction on `d` (zero `Fintype.sum_equiv`!). -/
theorem sumBox_nativeMass_update {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) (i : Fin d) (g : (Fin d → Nat) → Q) :
    sumBox m (fun x => nativeMass p x * sumRange (m i) (fun a => p i a * g (updateWord x i a))) =
    sumBox m (fun x => nativeMass p x * g x) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    by_cases hi : i = Fin.last k
    · subst hi
      simp only [sumBox]
      have hupd : ∀ (x' : Fin k → Nat) (b a : Nat),
          updateWord (snocNat x' b) (Fin.last k) a = snocNat x' a := by
        intro x' b a; funext r
        by_cases hr : r = Fin.last k
        · subst hr; simp [updateWord, snocNat_last]
        · have hlt : r.val < k := by have := r.isLt; have : r.val ≠ k := fun hv => hr (Fin.ext hv); omega
          have hcast : r = (⟨r.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
          rw [updateWord_ne _ hr, hcast, snocNat_castSucc, snocNat_castSucc]
      have hL : ∀ b, b < m (Fin.last k) →
          sumBox (fun j => m j.castSucc) (fun x' =>
            nativeMass p (snocNat x' b) *
            sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (updateWord (snocNat x' b) (Fin.last k) a))) =
          p (Fin.last k) b * sumRange (m (Fin.last k)) (fun a =>
            p (Fin.last k) a * sumBox (fun j => m j.castSucc) (fun x' =>
              nativeMass (fun j => p j.castSucc) x' * g (snocNat x' a))) := by
        intro b _
        have h1 : ∀ x', InBox (fun j => m j.castSucc) x' →
            nativeMass p (snocNat x' b) *
            sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (updateWord (snocNat x' b) (Fin.last k) a)) =
            p (Fin.last k) b * sumRange (m (Fin.last k)) (fun a =>
              p (Fin.last k) a * (nativeMass (fun j => p j.castSucc) x' * g (snocNat x' a))) := by
          intro x' _
          rw [nativeMass_snoc]
          have h2 : sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (updateWord (snocNat x' b) (Fin.last k) a)) =
              sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (snocNat x' a)) :=
            sumRange_congr (fun a _ => by rw [hupd])
          rw [h2]
          have h3 : (nativeMass (fun j => p j.castSucc) x' * p (Fin.last k) b) *
              sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (snocNat x' a)) =
              p (Fin.last k) b * (nativeMass (fun j => p j.castSucc) x' *
              sumRange (m (Fin.last k)) (fun a => p (Fin.last k) a * g (snocNat x' a))) := by grind
          rw [h3, ← sumRange_mul_left]
          congr 1
          exact sumRange_congr (fun a _ => by grind)
        rw [sumBox_congr _ h1, sumBox_mul_left, sumBox_comm_range]
        congr 1
        exact sumRange_congr (fun a _ => sumBox_mul_left _ _ _)
      rw [sumRange_congr hL, sumRange_mul_right, hp1 (Fin.last k)]
      have hR : ∀ a, a < m (Fin.last k) →
          p (Fin.last k) a * sumBox (fun j => m j.castSucc) (fun x' =>
            nativeMass (fun j => p j.castSucc) x' * g (snocNat x' a)) =
          sumBox (fun j => m j.castSucc) (fun x' => nativeMass p (snocNat x' a) * g (snocNat x' a)) := by
        intro a _
        rw [← sumBox_mul_left]
        exact sumBox_congr _ (fun x' _ => by rw [nativeMass_snoc]; grind)
      rw [sumRange_congr hR]; grind
    · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hi (Fin.ext hv); omega
      obtain ⟨i', hieq⟩ : ∃ i' : Fin k, i = i'.castSucc := ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
      subst hieq
      simp only [sumBox]
      refine sumRange_congr (fun b _ => ?_)
      have hupd : ∀ (x' : Fin k → Nat) (a : Nat),
          updateWord (snocNat x' b) i'.castSucc a = snocNat (updateWord x' i' a) b := by
        intro x' a; funext r
        by_cases hr : r = Fin.last k
        · subst hr
          have hne : Fin.last k ≠ i'.castSucc := by intro h; exact hi h.symm
          rw [updateWord_ne _ hne, snocNat_last, snocNat_last]
        · have hrlt : r.val < k := by have := r.isLt; have : r.val ≠ k := fun hv => hr (Fin.ext hv); omega
          let r' : Fin k := ⟨r.val, hrlt⟩
          have hreq : r = r'.castSucc := Fin.ext rfl
          rw [hreq, snocNat_castSucc]
          by_cases hri : r' = i'
          · subst hri; simp [updateWord]
          · have hne : r'.castSucc ≠ i'.castSucc := fun h => hri (Fin.ext (by
              have := congrArg Fin.val h; simpa [Fin.castSucc] using this))
            rw [updateWord_ne _ hne, snocNat_castSucc, updateWord_ne _ hri]
      have hL : ∀ x', InBox (fun j => m j.castSucc) x' →
          nativeMass p (snocNat x' b) *
          sumRange (m i'.castSucc) (fun a => p i'.castSucc a * g (updateWord (snocNat x' b) i'.castSucc a)) =
          p (Fin.last k) b * (nativeMass (fun j => p j.castSucc) x' *
            sumRange (m i'.castSucc) (fun a => p i'.castSucc a * g (snocNat (updateWord x' i' a) b))) := by
        intro x' _
        rw [nativeMass_snoc]
        have h1 : sumRange (m i'.castSucc) (fun a => p i'.castSucc a * g (updateWord (snocNat x' b) i'.castSucc a)) =
            sumRange (m i'.castSucc) (fun a => p i'.castSucc a * g (snocNat (updateWord x' i' a) b)) :=
          sumRange_congr (fun a _ => by rw [hupd])
        rw [h1]; grind
      have hR : ∀ x', InBox (fun j => m j.castSucc) x' →
          nativeMass p (snocNat x' b) * g (snocNat x' b) =
          p (Fin.last k) b * (nativeMass (fun j => p j.castSucc) x' * g (snocNat x' b)) := by
        intro x' _; rw [nativeMass_snoc]; grind
      rw [sumBox_congr _ hL, sumBox_mul_left,
          ih (fun j => m j.castSucc) (fun j => p j.castSucc) (fun j => hp1 j.castSucc) i'
            (fun x' => g (snocNat x' b)),
          ← sumBox_mul_left, sumBox_congr _ (fun x' hx' => (hR x' hx').symm)]

/-- Exact product-measure merge invariance (`E_{X,Y}[g(merge U X Y)] = E_Z[g(Z)]`). -/
theorem sumBox_merge_invar {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) (U : Fin d → Bool) (g : (Fin d → Nat) → Q) :
    sumBox m (fun x => nativeMass p x * sumBox m (fun y => nativeMass p y * g (mergeWord U x y))) =
    sumBox m (fun z => nativeMass p z * g z) := by
  induction d with
  | zero =>
    simp only [sumBox, nativeMass, prodFin]
    have heq : mergeWord U (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [heq]; grind
  | succ k ih =>
    simp only [sumBox]
    let m' := fun i : Fin k => m i.castSucc
    let p' := fun i : Fin k => p i.castSucc
    let U' := fun i : Fin k => U i.castSucc
    have hmg : ∀ (x' y' : Fin k → Nat) (a b : Nat),
        mergeWord U (snocNat x' a) (snocNat y' b) =
        snocNat (mergeWord U' x' y') (if U (Fin.last k) then a else b) := by
      intro x' y' a b; funext r
      by_cases hr : r = Fin.last k
      · subst hr; unfold mergeWord; rw [snocNat_last, snocNat_last, snocNat_last]
      · have hlt : r.val < k := by have := r.isLt; have : r.val ≠ k := fun hv => hr (Fin.ext hv); omega
        let r' : Fin k := ⟨r.val, hlt⟩
        have hreq : r = r'.castSucc := Fin.ext rfl
        rw [hreq]; unfold mergeWord; rw [snocNat_castSucc, snocNat_castSucc, snocNat_castSucc]
    have hstep : ∀ a, a < m (Fin.last k) →
        sumBox m' (fun x' => nativeMass p (snocNat x' a) *
          sumRange (m (Fin.last k)) (fun b => sumBox m' (fun y' =>
            nativeMass p (snocNat y' b) * g (mergeWord U (snocNat x' a) (snocNat y' b))))) =
        p (Fin.last k) a * sumRange (m (Fin.last k)) (fun b =>
          p (Fin.last k) b * sumBox m' (fun z' =>
            nativeMass p' z' * g (snocNat z' (if U (Fin.last k) then a else b)))) := by
      intro a _
      have h1 : ∀ x', InBox m' x' →
          nativeMass p (snocNat x' a) *
          sumRange (m (Fin.last k)) (fun b => sumBox m' (fun y' =>
            nativeMass p (snocNat y' b) * g (mergeWord U (snocNat x' a) (snocNat y' b)))) =
          p (Fin.last k) a * sumRange (m (Fin.last k)) (fun b =>
            p (Fin.last k) b * (nativeMass p' x' * sumBox m' (fun y' =>
              nativeMass p' y' * g (snocNat (mergeWord U' x' y') (if U (Fin.last k) then a else b))))) := by
        intro x' _
        rw [nativeMass_snoc]
        have h2 : sumRange (m (Fin.last k)) (fun b => sumBox m' (fun y' =>
            nativeMass p (snocNat y' b) * g (mergeWord U (snocNat x' a) (snocNat y' b)))) =
            sumRange (m (Fin.last k)) (fun b => p (Fin.last k) b * sumBox m' (fun y' =>
              nativeMass p' y' * g (snocNat (mergeWord U' x' y') (if U (Fin.last k) then a else b)))) := by
          refine sumRange_congr (fun b _ => ?_)
          rw [← sumBox_mul_left]
          exact sumBox_congr m' (fun y' _ => by rw [nativeMass_snoc, hmg]; grind)
        rw [h2]
        have h3 : (nativeMass p' x' * p (Fin.last k) a) *
            sumRange (m (Fin.last k)) (fun b => p (Fin.last k) b * sumBox m' (fun y' =>
              nativeMass p' y' * g (snocNat (mergeWord U' x' y') (if U (Fin.last k) then a else b)))) =
            p (Fin.last k) a * (nativeMass p' x' *
            sumRange (m (Fin.last k)) (fun b => p (Fin.last k) b * sumBox m' (fun y' =>
              nativeMass p' y' * g (snocNat (mergeWord U' x' y') (if U (Fin.last k) then a else b))))) := by grind
        rw [h3, ← sumRange_mul_left]
        congr 1
        exact sumRange_congr (fun b _ => by grind)
      rw [sumBox_congr m' h1, sumBox_mul_left, sumBox_comm_range]
      congr 1
      refine sumRange_congr (fun b _ => ?_)
      rw [sumBox_mul_left]
      congr 1
      exact ih m' p' (fun i => hp1 i.castSucc) U' (fun z' => g (snocNat z' (if U (Fin.last k) then a else b)))
    rw [sumRange_congr hstep]
    cases hU : U (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumRange_mul_right, hp1 (Fin.last k)]
      have hfin : ∀ b, b < m (Fin.last k) →
          p (Fin.last k) b * sumBox m' (fun z' => nativeMass p' z' * g (snocNat z' b)) =
          sumBox m' (fun z' => nativeMass p (snocNat z' b) * g (snocNat z' b)) := by
        intro b _; rw [← sumBox_mul_left]
        exact sumBox_congr m' (fun z' _ => by rw [nativeMass_snoc]; grind)
      rw [sumRange_congr hfin]; grind
    · simp only [↓reduceIte]
      have hfin : ∀ a, a < m (Fin.last k) →
          p (Fin.last k) a * sumRange (m (Fin.last k)) (fun b =>
            p (Fin.last k) b * sumBox m' (fun z' => nativeMass p' z' * g (snocNat z' a))) =
          sumBox m' (fun z' => nativeMass p (snocNat z' a) * g (snocNat z' a)) := by
        intro a _
        rw [sumRange_mul_right, hp1 (Fin.last k)]
        have h1 : p (Fin.last k) a * (1 * sumBox m' (fun z' => nativeMass p' z' * g (snocNat z' a))) =
            p (Fin.last k) a * sumBox m' (fun z' => nativeMass p' z' * g (snocNat z' a)) := by grind
        rw [h1, ← sumBox_mul_left]
        exact sumBox_congr m' (fun z' _ => by rw [nativeMass_snoc]; grind)
      exact sumRange_congr hfin

/-! # Part II: Efron-Stein Degree-≤2 Structure, Variance, & Influence Identities -/

def nativeMean {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q) (f : (Fin d → Nat) → Q) : Q :=
  sumBox m (fun x => nativeMass p x * f x)

def nativeVariance {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q) (f : (Fin d → Nat) → Q) : Q :=
  let μ := nativeMean m p f
  sumBox m (fun x => nativeMass p x * ((f x - μ) * (f x - μ)))

def sectionMean {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) (i : Fin d) (x : Fin d → Nat) : Q :=
  sumRange (m i) (fun a => p i a * f (updateWord x i a))

def sectionVar {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) (i : Fin d) (x : Fin d → Nat) : Q :=
  let μi := sectionMean m p f i x
  sumRange (m i) (fun a => p i a * ((f (updateWord x i a) - μi) * (f (updateWord x i a) - μi)))

def nativeInfluence {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) (i : Fin d) : Q :=
  sumBox m (fun x => nativeMass p x *
    ((f x - sectionMean m p f i x) * (f x - sectionMean m p f i x)))

/-- Explicit canonical Efron-Stein degree-≤2 representation (orthogonal ANOVA expansion):
    `f x = c0 + ∑ i, g1 i (x i) + ∑_{i < j} g2 i j (x i) (x j)` on `InBox m`,
    with `g2 i j a b = g2 j i b a`, `g2 i i = 0`, and coordinatewise zero-mean centering. -/
structure ESDegreeLE2 {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) where
  c0 : Q
  g1 : Fin d → Nat → Q
  g2 : Fin d → Fin d → Nat → Nat → Q
  g1_center : ∀ i, sumRange (m i) (fun a => p i a * g1 i a) = 0
  g2_symm : ∀ i j a b, g2 i j a b = g2 j i b a
  g2_diag : ∀ i a b, g2 i i a b = 0
  g2_center_left : ∀ i j b, sumRange (m i) (fun a => p i a * g2 i j a b) = 0
  expand : ∀ x, InBox m x →
    f x = c0 + sumFin (fun i => g1 i (x i)) +
      (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => g2 i j (x i) (x j)))

theorem ESDegreeLE2.g2_center_right {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) (a : Nat) :
    sumRange (m j) (fun b => p j b * h.g2 i j a b) = 0 := by
  rw [sumRange_congr (fun b _ => by rw [h.g2_symm])]
  exact h.g2_center_left j i a

theorem ESDegreeLE2.mean_eq_c0 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) :
    nativeMean m p f = h.c0 := by
  unfold nativeMean
  rw [sumBox_congr m (fun x hx => by rw [h.expand x hx])]
  have h1 : ∀ x, nativeMass p x * (h.c0 + sumFin (fun i => h.g1 i (x i)) +
      (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j)))) =
      h.c0 * nativeMass p x + sumFin (fun i => nativeMass p x * h.g1 i (x i)) +
      (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => nativeMass p x * h.g2 i j (x i) (x j))) := by
    intro x
    have hmul1 : sumFin (fun i => nativeMass p x * h.g1 i (x i)) =
        nativeMass p x * sumFin (fun i => h.g1 i (x i)) := sumFin_mul_left _ _
    have hmul2 : sumFin (fun i => sumFin (fun j => nativeMass p x * h.g2 i j (x i) (x j))) =
        nativeMass p x * sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j))) := by
      have hinner : ∀ i, sumFin (fun j => nativeMass p x * h.g2 i j (x i) (x j)) =
          nativeMass p x * sumFin (fun j => h.g2 i j (x i) (x j)) := fun i => sumFin_mul_left _ _
      rw [sumFin_congr hinner, sumFin_mul_left]
    rw [hmul1, hmul2]; grind
  rw [sumBox_congr m (fun x _ => h1 x), sumBox_add, sumBox_add, sumBox_mul_left,
      sumBox_nativeMass m p hp1, sumBox_comm_fin, sumBox_mul_left, sumBox_comm_fin]
  have hsing : ∀ i : Fin d, sumBox m (fun x => nativeMass p x * h.g1 i (x i)) = 0 := by
    intro i
    rw [← sumBox_nativeMass_update m p hp1 i (fun x => h.g1 i (x i))]
    have hz : ∀ x, InBox m x →
        nativeMass p x * sumRange (m i) (fun a => p i a * h.g1 i (updateWord x i a i)) = 0 := by
      intro x _
      have hc : sumRange (m i) (fun a => p i a * h.g1 i (updateWord x i a i)) = 0 := by
        rw [sumRange_congr (fun a _ => by rw [updateWord_self])]
        exact h.g1_center i
      rw [hc]; grind
    rw [sumBox_congr m hz, sumBox_zero]
  have hpair : ∀ i : Fin d, sumBox m (fun x => sumFin (fun j => nativeMass p x * h.g2 i j (x i) (x j))) = 0 := by
    intro i
    rw [sumBox_comm_fin]
    have hterm : ∀ j : Fin d, sumBox m (fun x => nativeMass p x * h.g2 i j (x i) (x j)) = 0 := by
      intro j
      by_cases hij : i = j
      · subst hij
        have hz : ∀ x, InBox m x → nativeMass p x * h.g2 i i (x i) (x i) = 0 :=
          fun x _ => by rw [h.g2_diag]; grind
        rw [sumBox_congr m hz, sumBox_zero]
      · rw [← sumBox_nativeMass_update m p hp1 i (fun x => h.g2 i j (x i) (x j))]
        have hz : ∀ x, InBox m x →
            nativeMass p x * sumRange (m i) (fun a => p i a * h.g2 i j (updateWord x i a i) (updateWord x i a j)) = 0 := by
          intro x _
          have hc : sumRange (m i) (fun a => p i a * h.g2 i j (updateWord x i a i) (updateWord x i a j)) = 0 := by
            rw [sumRange_congr (fun a _ => by rw [updateWord_self, updateWord_ne _ (Ne.symm hij)])]
            exact h.g2_center_left i j (x j)
          rw [hc]; grind
        rw [sumBox_congr m hz, sumBox_zero]
    rw [sumFin_congr hterm, sumFin_zero]
  rw [sumFin_congr hsing, sumFin_zero, sumFin_congr hpair, sumFin_zero]
  grind

/-- Exact section difference identity: `f(update x i a) - sectionMean i x = g1 i a + ∑ j, g2 i j a (x j)`. -/
theorem ESDegreeLE2.section_diff {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f)
    (i : Fin d) {x : Fin d → Nat} (hx : InBox m x) {a : Nat} (ha : a < m i) :
    f (updateWord x i a) - sectionMean m p f i x =
      h.g1 i a + sumFin (fun j => h.g2 i j a (x j)) := by
  -- First compute `f(update x i a) - f(update x i b)` for any `b < m i`
  have hdiff : ∀ b, b < m i →
      f (updateWord x i a) - f (updateWord x i b) =
      (h.g1 i a - h.g1 i b) + sumFin (fun j => h.g2 i j a (x j) - h.g2 i j b (x j)) := by
    intro b hb
    rw [h.expand _ (updateWord_inBox hx i ha), h.expand _ (updateWord_inBox hx i hb)]
    have h1 : sumFin (fun k => h.g1 k (updateWord x i a k)) -
        sumFin (fun k => h.g1 k (updateWord x i b k)) = h.g1 i a - h.g1 i b := by
      rw [← sumFin_sub]
      have hs : ∀ k, h.g1 k (updateWord x i a k) - h.g1 k (updateWord x i b k) =
          if k = i then h.g1 i a - h.g1 i b else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [updateWord_self]
        · simp [updateWord_ne _ hki, hki]; grind
      rw [sumFin_congr hs]
      -- sumFin_single
      have hsingle : ∀ (n : Nat) (i₀ : Fin n) (c : Q),
          sumFin (fun k : Fin n => if k = i₀ then c else 0) = c := by
        intro n i₀ c
        induction n with
        | zero => exact Fin.elim0 i₀
        | succ r ih =>
          simp only [sumFin]
          by_cases hlast : i₀ = Fin.last r
          · subst hlast
            have hc : ∀ k : Fin r, (if k.castSucc = Fin.last r then c else 0) = 0 := by
              intro k
              have hne : k.castSucc ≠ Fin.last r := by
                intro heq; have := congrArg Fin.val heq; simp [Fin.castSucc, Fin.last] at this; omega
              simp [hne]
            rw [sumFin_congr hc, sumFin_zero]; simp only [↓reduceIte]; grind
          · have hlt : i₀.val < r := by have := i₀.isLt; have : i₀.val ≠ r := fun hv => hlast (Fin.ext hv); omega
            let j₀ : Fin r := ⟨i₀.val, hlt⟩
            have hj : j₀.castSucc = i₀ := Fin.ext rfl
            have hc : ∀ k : Fin r, (if k.castSucc = i₀ then c else 0) = (if k = j₀ then c else 0) := by
              intro k
              by_cases hkj : k = j₀
              · subst hkj; simp [hj]
              · have hne : k.castSucc ≠ i₀ := fun heq => hkj (Fin.ext (by
                  have := congrArg Fin.val heq; simpa [Fin.castSucc, j₀] using this))
                simp [hkj, hne]
            have hneL : Fin.last r ≠ i₀ := fun heq => hlast heq.symm
            rw [sumFin_congr hc, ih j₀]; simp [hneL]; grind
      exact hsingle d i _
    have h2 : sumFin (fun r => sumFin (fun s => h.g2 r s (updateWord x i a r) (updateWord x i a s))) -
        sumFin (fun r => sumFin (fun s => h.g2 r s (updateWord x i b r) (updateWord x i b s))) =
        2 * sumFin (fun j => h.g2 i j a (x j) - h.g2 i j b (x j)) := by
      rw [← sumFin_sub]
      have hrow : ∀ r : Fin d,
          sumFin (fun s => h.g2 r s (updateWord x i a r) (updateWord x i a s)) -
          sumFin (fun s => h.g2 r s (updateWord x i b r) (updateWord x i b s)) =
          (if r = i then sumFin (fun s => h.g2 i s a (x s) - h.g2 i s b (x s)) else 0) +
          (h.g2 i r a (x r) - h.g2 i r b (x r)) := by
        intro r
        rw [← sumFin_sub]
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte, h.g2_diag]
          have hpt : ∀ s : Fin d,
              h.g2 r s (updateWord x r a r) (updateWord x r a s) -
              h.g2 r s (updateWord x r b r) (updateWord x r b s) =
              h.g2 r s a (x s) - h.g2 r s b (x s) := by
            intro s
            by_cases hsr : s = r
            · subst hsr; simp [h.g2_diag]
            · simp [updateWord_self, updateWord_ne _ hsr]
          rw [sumFin_congr hpt]; grind
        · simp only [hri, ↓reduceIte]
          have hpt : ∀ s : Fin d,
              h.g2 r s (updateWord x i a r) (updateWord x i a s) -
              h.g2 r s (updateWord x i b r) (updateWord x i b s) =
              if s = i then h.g2 i r a (x r) - h.g2 i r b (x r) else 0 := by
            intro s
            by_cases hsi : s = i
            · subst hsi; simp [updateWord_self, updateWord_ne _ hri, h.g2_symm r s]
            · simp [updateWord_ne _ hri, updateWord_ne _ hsi, hsi]; grind
          rw [sumFin_congr hpt]
          -- sumFin_single
          have hsingle : ∀ (n : Nat) (i₀ : Fin n) (c : Q),
              sumFin (fun k : Fin n => if k = i₀ then c else 0) = c := by
            intro n i₀ c
            induction n with
            | zero => exact Fin.elim0 i₀
            | succ k ih =>
              simp only [sumFin]
              by_cases hlast : i₀ = Fin.last k
              · subst hlast
                have hc : ∀ j : Fin k, (if j.castSucc = Fin.last k then c else 0) = 0 := by
                  intro j
                  have hne : j.castSucc ≠ Fin.last k := by
                    intro heq; have := congrArg Fin.val heq; simp [Fin.castSucc, Fin.last] at this; omega
                  simp [hne]
                rw [sumFin_congr hc, sumFin_zero]; simp only [↓reduceIte]; grind
              · have hlt : i₀.val < k := by have := i₀.isLt; have : i₀.val ≠ k := fun hv => hlast (Fin.ext hv); omega
                let j₀ : Fin k := ⟨i₀.val, hlt⟩
                have hj : j₀.castSucc = i₀ := Fin.ext rfl
                have hc : ∀ j : Fin k, (if j.castSucc = i₀ then c else 0) = (if j = j₀ then c else 0) := by
                  intro j
                  by_cases hjj : j = j₀
                  · subst hjj; simp [hj]
                  · have hne : j.castSucc ≠ i₀ := fun heq => hjj (Fin.ext (by
                      have := congrArg Fin.val heq; simpa [Fin.castSucc, j₀] using this))
                    simp [hjj, hne]
                have hneL : Fin.last k ≠ i₀ := fun heq => hlast heq.symm
                rw [sumFin_congr hc, ih j₀]; simp [hneL]; grind
          rw [hsingle d i]; grind
      rw [sumFin_congr hrow, sumFin_add]
      have hsingle : ∀ (n : Nat) (i₀ : Fin n) (c : Q),
          sumFin (fun k : Fin n => if k = i₀ then c else 0) = c := by
        intro n i₀ c
        induction n with
        | zero => exact Fin.elim0 i₀
        | succ k ih =>
          simp only [sumFin]
          by_cases hlast : i₀ = Fin.last k
          · subst hlast
            have hc : ∀ j : Fin k, (if j.castSucc = Fin.last k then c else 0) = 0 := by
              intro j
              have hne : j.castSucc ≠ Fin.last k := by
                intro heq; have := congrArg Fin.val heq; simp [Fin.castSucc, Fin.last] at this; omega
              simp [hne]
            rw [sumFin_congr hc, sumFin_zero]; simp only [↓reduceIte]; grind
          · have hlt : i₀.val < k := by have := i₀.isLt; have : i₀.val ≠ k := fun hv => hlast (Fin.ext hv); omega
            let j₀ : Fin k := ⟨i₀.val, hlt⟩
            have hj : j₀.castSucc = i₀ := Fin.ext rfl
            have hc : ∀ j : Fin k, (if j.castSucc = i₀ then c else 0) = (if j = j₀ then c else 0) := by
              intro j
              by_cases hjj : j = j₀
              · subst hjj; simp [hj]
              · have hne : j.castSucc ≠ i₀ := fun heq => hjj (Fin.ext (by
                  have := congrArg Fin.val heq; simpa [Fin.castSucc, j₀] using this))
                simp [hjj, hne]
            have hneL : Fin.last k ≠ i₀ := fun heq => hlast heq.symm
            rw [sumFin_congr hc, ih j₀]; simp [hneL]; grind
      rw [hsingle d i]; grind
    grind
  -- Average `f(update x i a) - f(update x i b)` over `b ~ p i`!
  unfold sectionMean
  have havg : f (updateWord x i a) - sumRange (m i) (fun b => p i b * f (updateWord x i b)) =
      sumRange (m i) (fun b => p i b * (f (updateWord x i a) - f (updateWord x i b))) := by
    have hs : ∀ b, p i b * (f (updateWord x i a) - f (updateWord x i b)) =
        p i b * f (updateWord x i a) - p i b * f (updateWord x i b) := fun b => by grind
    rw [sumRange_congr (fun b _ => hs b), sumRange_sub, sumRange_mul_right, hp1 i]; grind
  rw [havg, sumRange_congr (fun b hb => by rw [hdiff b hb])]
  have hsplit : ∀ b, p i b * ((h.g1 i a - h.g1 i b) + sumFin (fun j => h.g2 i j a (x j) - h.g2 i j b (x j))) =
      p i b * (h.g1 i a + sumFin (fun j => h.g2 i j a (x j))) -
      p i b * h.g1 i b - sumFin (fun j => p i b * h.g2 i j b (x j)) := by
    intro b
    rw [sumFin_sub, sumFin_mul_left]; grind
  rw [sumRange_congr (fun b _ => hsplit b), sumRange_sub, sumRange_sub,
      sumRange_mul_right, hp1 i, h.g1_center i]
  have hsum_comm_fin_range : ∀ (n r : Nat) (F : Nat → Fin r → Q),
      sumRange n (fun b => sumFin (fun j => F b j)) =
      sumFin (fun j => sumRange n (fun b => F b j)) := by
    intro n r F
    induction r with
    | zero => simp only [sumFin]; exact sumRange_zero n
    | succ k ih => simp only [sumFin, sumRange_add, ih (fun b j => F b j.castSucc)]
  rw [hsum_comm_fin_range, sumFin_congr (fun j => h.g2_center_left i j (x j)), sumFin_zero]
  grind

theorem sumFin_single {n : Nat} (i₀ : Fin n) (c : Q) :
    sumFin (fun k : Fin n => if k = i₀ then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ r ih =>
    simp only [sumFin]
    by_cases hlast : i₀ = Fin.last r
    · subst hlast
      have hc : ∀ k : Fin r, (if k.castSucc = Fin.last r then c else 0) = 0 := by
        intro k
        have hne : k.castSucc ≠ Fin.last r := by
          intro heq; have := congrArg Fin.val heq; simp [Fin.castSucc, Fin.last] at this; omega
        simp [hne]
      rw [sumFin_congr hc, sumFin_zero]; simp only [↓reduceIte]; grind
    · have hlt : i₀.val < r := by
        have := i₀.isLt; have : i₀.val ≠ r := fun hv => hlast (Fin.ext hv); omega
      let j₀ : Fin r := ⟨i₀.val, hlt⟩
      have hj : j₀.castSucc = i₀ := Fin.ext rfl
      have hc : ∀ k : Fin r, (if k.castSucc = i₀ then c else 0) = (if k = j₀ then c else 0) := by
        intro k
        by_cases hkj : k = j₀
        · subst hkj; simp [hj]
        · have hne : k.castSucc ≠ i₀ := fun heq => hkj (Fin.ext (by
            have := congrArg Fin.val heq; simpa [Fin.castSucc, j₀] using this))
          simp [hkj, hne]
      have hneL : Fin.last r ≠ i₀ := fun heq => hlast heq.symm
      rw [sumFin_congr hc, ih j₀]; simp [hneL]; grind

theorem sumRange_comm_fin (n r : Nat) (F : Nat → Fin r → Q) :
    sumRange n (fun a => sumFin (fun j => F a j)) =
    sumFin (fun j => sumRange n (fun a => F a j)) := by
  induction r with
  | zero => simp only [sumFin]; exact sumRange_zero n
  | succ k ih => simp only [sumFin, sumRange_add, ih (fun a j => F a j.castSucc)]

/-- Coordinatewise `L^2(p_i)` inner product and squared norm on `{0, ..., m i - 1}`. -/
def hDot {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i : Fin d) (u v : Nat → Q) : Q :=
  sumRange (m i) (fun a => p i a * (u a * v a))

def hNormSq {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i : Fin d) (u : Nat → Q) : Q :=
  hDot m p i u u

theorem hDot_comm {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i : Fin d) (u v : Nat → Q) : hDot m p i u v = hDot m p i v u :=
  sumRange_congr (fun a _ => by grind)

theorem hNormSq_nonneg {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (i : Fin d) (u : Nat → Q) :
    0 ≤ hNormSq m p i u :=
  sumRange_nonneg (fun a ha => Rat.mul_nonneg (hp i a ha) (sq_nonneg_rat (u a)))

theorem hDot_cauchy_schwarz {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (i : Fin d) (u v : Nat → Q) :
    hDot m p i u v * hDot m p i u v ≤ hNormSq m p i u * hNormSq m p i v := by
  unfold hNormSq hDot
  rw [sumRange_eq_sumFin, sumRange_eq_sumFin, sumRange_eq_sumFin]
  have h1 : sumFin (fun a : Fin (m i) => p i a.val * (u a.val * v a.val)) =
      sumFin (fun a : Fin (m i) => p i a.val * u a.val * v a.val) :=
    sumFin_congr (fun a => by grind)
  have h2 : sumFin (fun a : Fin (m i) => p i a.val * (u a.val * u a.val)) =
      sumFin (fun a : Fin (m i) => p i a.val * u a.val * u a.val) :=
    sumFin_congr (fun a => by grind)
  have h3 : sumFin (fun a : Fin (m i) => p i a.val * (v a.val * v a.val)) =
      sumFin (fun a : Fin (m i) => p i a.val * v a.val * v a.val) :=
    sumFin_congr (fun a => by grind)
  rw [h1, h2, h3]
  exact weighted_cauchy_schwarz (fun a : Fin (m i) => p i a.val) (fun a => u a.val)
    (fun a => v a.val) (fun a => hp i a.val a.isLt)

theorem hNormSq_add {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i : Fin d) (u v : Nat → Q) :
    hNormSq m p i (fun a => u a + v a) =
      hNormSq m p i u + 2 * hDot m p i u v + hNormSq m p i v := by
  unfold hNormSq hDot
  have h : ∀ a, a < m i → p i a * ((u a + v a) * (u a + v a)) =
      p i a * (u a * u a) + (2 * (p i a * (u a * v a)) + p i a * (v a * v a)) := fun a _ => by grind
  rw [sumRange_congr h, sumRange_add, sumRange_add, sumRange_mul_left]; grind

/-- Canonical degree-1 and degree-2 ANOVA variance components. -/
def ESDegreeLE2.v1 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i : Fin d) : Q :=
  hNormSq m p i (h.g1 i)

def ESDegreeLE2.v2 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) : Q :=
  sumRange (m j) (fun b => p j b * hNormSq m p i (fun a => h.g2 i j a b))

theorem ESDegreeLE2.v1_nonneg {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp : ∀ i a, a < m i → 0 ≤ p i a) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i : Fin d) :
    0 ≤ h.v1 i := hNormSq_nonneg m p hp i (h.g1 i)

theorem ESDegreeLE2.v2_nonneg {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp : ∀ i a, a < m i → 0 ≤ p i a) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) :
    0 ≤ h.v2 i j :=
  sumRange_nonneg (fun b hb => Rat.mul_nonneg (hp j b hb) (hNormSq_nonneg m p hp i _))

theorem ESDegreeLE2.v2_symm {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) :
    h.v2 i j = h.v2 j i := by
  unfold ESDegreeLE2.v2 hNormSq hDot
  rw [sumRange_congr (fun b _ => (sumRange_mul_left (m i) (p j b) _).symm), sumRange_comm]
  refine sumRange_congr (fun a _ => ?_)
  rw [← sumRange_mul_left]
  refine sumRange_congr (fun b _ => ?_)
  dsimp only; rw [h.g2_symm i j a b]; grind

theorem ESDegreeLE2.v2_diag {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i : Fin d) :
    h.v2 i i = 0 := by
  unfold ESDegreeLE2.v2 hNormSq hDot
  have h1 : ∀ b, b < m i → p i b * sumRange (m i) (fun a => p i a * (h.g2 i i a b * h.g2 i i a b)) = 0 := by
    intro b _
    have hz : ∀ a, a < m i → p i a * (h.g2 i i a b * h.g2 i i a b) = 0 := fun a _ => by rw [h.g2_diag]; grind
    rw [sumRange_congr hz, sumRange_zero]; grind
  rw [sumRange_congr h1, sumRange_zero]

theorem sectionMean_update {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) (i : Fin d) (x : Fin d → Nat) (a : Nat) :
    sectionMean m p f i (updateWord x i a) = sectionMean m p f i x := by
  unfold sectionMean
  exact sumRange_congr (fun b _ => by rw [updateWord_idem])

theorem sectionVar_update {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (f : (Fin d → Nat) → Q) (i : Fin d) (x : Fin d → Nat) (a : Nat) :
    sectionVar m p f i (updateWord x i a) = sectionVar m p f i x := by
  unfold sectionVar
  rw [sectionMean_update]
  exact sumRange_congr (fun b _ => by rw [updateWord_idem])

theorem nativeInfluence_eq_exp_sectionVar {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) (f : (Fin d → Nat) → Q) (i : Fin d) :
    nativeInfluence m p f i = sumBox m (fun x => nativeMass p x * sectionVar m p f i x) := by
  unfold nativeInfluence
  rw [← sumBox_nativeMass_update m p hp1 i (fun x => (f x - sectionMean m p f i x) * (f x - sectionMean m p f i x))]
  refine sumBox_congr m (fun x _ => ?_)
  congr 1
  unfold sectionVar
  exact sumRange_congr (fun a _ => by rw [sectionMean_update])

theorem ESDegreeLE2.sectionVar_eq_hNormSq {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f)
    (i : Fin d) {x : Fin d → Nat} (hx : InBox m x) :
    sectionVar m p f i x = hNormSq m p i (fun a => h.g1 i a + sumFin (fun j => h.g2 i j a (x j))) := by
  unfold sectionVar hNormSq hDot
  exact sumRange_congr (fun a ha => by rw [h.section_diff hp1 i hx ha])

/-- Helper expectation of a single-coordinate function `φ (x i)` under `nativeMass`. -/
theorem sumBox_single_coord {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) (i : Fin d) (φ : Nat → Q) :
    sumBox m (fun x => nativeMass p x * φ (x i)) = sumRange (m i) (fun a => p i a * φ a) := by
  rw [← sumBox_nativeMass_update m p hp1 i (fun x => φ (x i))]
  have hc : ∀ x, InBox m x →
      nativeMass p x * sumRange (m i) (fun a => p i a * φ (updateWord x i a i)) =
      nativeMass p x * sumRange (m i) (fun a => p i a * φ a) := by
    intro x _; congr 1; exact sumRange_congr (fun a _ => by rw [updateWord_self])
  rw [sumBox_congr m hc, sumBox_mul_right, sumBox_nativeMass m p hp1]; grind

/-- Helper expectation of a pair function `φ (x i) (x j)` for `i ≠ j` under `nativeMass`. -/
theorem sumBox_pair_coord {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {i j : Fin d} (hij : i ≠ j) (φ : Nat → Nat → Q) :
    sumBox m (fun x => nativeMass p x * φ (x i) (x j)) =
      sumRange (m i) (fun a => p i a * sumRange (m j) (fun b => p j b * φ a b)) := by
  rw [← sumBox_nativeMass_update m p hp1 j (fun x => φ (x i) (x j))]
  have hc : ∀ x, InBox m x →
      nativeMass p x * sumRange (m j) (fun b => p j b * φ (updateWord x j b i) (updateWord x j b j)) =
      nativeMass p x * sumRange (m j) (fun b => p j b * φ (x i) b) := by
    intro x _; congr 1
    exact sumRange_congr (fun b _ => by rw [updateWord_self, updateWord_ne _ hij])
  rw [sumBox_congr m hc]
  exact sumBox_single_coord m p hp1 i (fun a => sumRange (m j) (fun b => p j b * φ a b))

/-- Exact ANOVA influence identity: `nativeInfluence i = v1 i + ∑ j, v2 i j`. -/
theorem ESDegreeLE2.influence_eq_es {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i : Fin d) :
    nativeInfluence m p f i = h.v1 i + sumFin (fun j => h.v2 i j) := by
  rw [nativeInfluence_eq_exp_sectionVar m p hp1 f i]
  rw [sumBox_congr m (fun x hx => by rw [h.sectionVar_eq_hNormSq hp1 i hx])]
  unfold hNormSq hDot
  rw [sumBox_congr m (fun x _ => (sumRange_mul_left (m i) (nativeMass p x) _).symm), sumBox_comm_range]
  have hinner : ∀ a, a < m i →
      sumBox m (fun x => nativeMass p x * (p i a * ((h.g1 i a + sumFin (fun j => h.g2 i j a (x j))) *
        (h.g1 i a + sumFin (fun j => h.g2 i j a (x j)))))) =
      p i a * (h.g1 i a * h.g1 i a + sumFin (fun j => sumRange (m j) (fun b => p j b * (h.g2 i j a b * h.g2 i j a b)))) := by
    intro a _
    have hpull : ∀ x, InBox m x →
        nativeMass p x * (p i a * ((h.g1 i a + sumFin (fun j => h.g2 i j a (x j))) *
          (h.g1 i a + sumFin (fun j => h.g2 i j a (x j))))) =
        p i a * (nativeMass p x * (h.g1 i a * h.g1 i a) +
          2 * h.g1 i a * sumFin (fun j => nativeMass p x * h.g2 i j a (x j)) +
          sumFin (fun j => sumFin (fun k => nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k))))) := by
      intro x _
      have hs1 : sumFin (fun j => nativeMass p x * h.g2 i j a (x j)) =
          nativeMass p x * sumFin (fun j => h.g2 i j a (x j)) := sumFin_mul_left _ _
      have hs2 : sumFin (fun j => sumFin (fun k => nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k)))) =
          nativeMass p x * (sumFin (fun j => h.g2 i j a (x j)) * sumFin (fun k => h.g2 i k a (x k))) := by
        have hin : ∀ j, sumFin (fun k => nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k))) =
            nativeMass p x * h.g2 i j a (x j) * sumFin (fun k => h.g2 i k a (x k)) := by
          intro j
          have h1 : ∀ k, nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k)) =
              (nativeMass p x * h.g2 i j a (x j)) * h.g2 i k a (x k) := fun k => by grind
          rw [sumFin_congr h1, sumFin_mul_left]
        rw [sumFin_congr hin, sumFin_mul_right, sumFin_mul_left]; grind
      rw [hs1, hs2]; grind
    rw [sumBox_congr m hpull, sumBox_mul_left]
    congr 1
    rw [sumBox_add, sumBox_add, sumBox_mul_right, sumBox_nativeMass m p hp1,
        sumBox_mul_left, sumBox_comm_fin, sumBox_comm_fin]
    have hlin : ∀ j : Fin d, sumBox m (fun x => nativeMass p x * h.g2 i j a (x j)) = 0 := by
      intro j
      rw [sumBox_single_coord m p hp1 j (fun b => h.g2 i j a b)]
      exact h.g2_center_right i j a
    have hquad : ∀ j : Fin d,
        sumBox m (fun x => sumFin (fun k => nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k)))) =
        sumRange (m j) (fun b => p j b * (h.g2 i j a b * h.g2 i j a b)) := by
      intro j
      rw [sumBox_comm_fin]
      have hterm : ∀ k : Fin d,
          sumBox m (fun x => nativeMass p x * (h.g2 i j a (x j) * h.g2 i k a (x k))) =
          if k = j then sumRange (m j) (fun b => p j b * (h.g2 i j a b * h.g2 i j a b)) else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          exact sumBox_single_coord m p hp1 k (fun b => h.g2 i k a b * h.g2 i k a b)
        · simp only [hkj, ↓reduceIte]
          rw [sumBox_pair_coord m p hp1 (Ne.symm hkj) (fun b c => h.g2 i j a b * h.g2 i k a c)]
          have hz : ∀ b, b < m j → p j b * sumRange (m k) (fun c => p k c * (h.g2 i j a b * h.g2 i k a c)) = 0 := by
            intro b _
            have hfac : sumRange (m k) (fun c => p k c * (h.g2 i j a b * h.g2 i k a c)) =
                h.g2 i j a b * sumRange (m k) (fun c => p k c * h.g2 i k a c) := by
              rw [← sumRange_mul_left]; exact sumRange_congr (fun c _ => by grind)
            rw [hfac, h.g2_center_right i k a]; grind
          rw [sumRange_congr hz, sumRange_zero]
      rw [sumFin_congr hterm, sumFin_single]
    rw [sumFin_congr hlin, sumFin_zero, sumFin_congr hquad]; grind
  rw [sumRange_congr hinner]
  have hsp : ∀ a, a < m i →
      p i a * (h.g1 i a * h.g1 i a + sumFin (fun j => sumRange (m j) (fun b => p j b * (h.g2 i j a b * h.g2 i j a b)))) =
      p i a * (h.g1 i a * h.g1 i a) + sumFin (fun j => p i a * sumRange (m j) (fun b => p j b * (h.g2 i j a b * h.g2 i j a b))) := by
    intro a _; rw [sumFin_mul_left]; grind
  rw [sumRange_congr hsp, sumRange_add, sumRange_comm_fin]
  unfold ESDegreeLE2.v1 ESDegreeLE2.v2 hNormSq hDot
  congr 1
  refine sumFin_congr (fun j => ?_)
  rw [sumRange_congr (fun a _ => (sumRange_mul_left (m j) (p i a) _).symm), sumRange_comm]
  refine sumRange_congr (fun b _ => ?_)
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun a _ => by grind)

/-- Exact ANOVA variance identity: `nativeVariance = ∑ i, v1 i + (1/2) ∑ i, ∑ j, v2 i j`. -/
theorem ESDegreeLE2.variance_eq_es {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hp1 : ∀ i, sumRange (m i) (p i) = 1) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) :
    nativeVariance m p f =
      sumFin (fun i => h.v1 i) + (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => h.v2 i j)) := by
  unfold nativeVariance
  rw [h.mean_eq_c0 hp1]
  have hdiff : ∀ x, InBox m x →
      f x - h.c0 = sumFin (fun i => h.g1 i (x i)) +
        (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j))) := by
    intro x hx; rw [h.expand x hx]; grind
  have hexp : ∀ x, InBox m x →
      nativeMass p x * ((f x - h.c0) * (f x - h.c0)) =
      sumFin (fun i => sumFin (fun k => nativeMass p x * (h.g1 i (x i) * h.g1 k (x k)))) +
      sumFin (fun i => sumFin (fun r => sumFin (fun s => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s))))) +
      (1 / 4 : Q) * sumFin (fun i => sumFin (fun j => sumFin (fun r => sumFin (fun s =>
        nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)))))) := by
    intro x hx
    rw [hdiff x hx]
    let A := sumFin (fun i => h.g1 i (x i))
    let B := sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j)))
    have hAA : sumFin (fun i => sumFin (fun k => nativeMass p x * (h.g1 i (x i) * h.g1 k (x k)))) =
        nativeMass p x * (A * A) := by
      have hin : ∀ i, sumFin (fun k => nativeMass p x * (h.g1 i (x i) * h.g1 k (x k))) =
          (nativeMass p x * h.g1 i (x i)) * A := by
        intro i
        have h1 : ∀ k, nativeMass p x * (h.g1 i (x i) * h.g1 k (x k)) =
            (nativeMass p x * h.g1 i (x i)) * h.g1 k (x k) := fun k => by grind
        rw [sumFin_congr h1, sumFin_mul_left]
      rw [sumFin_congr hin, sumFin_mul_right, sumFin_mul_left]; grind
    have hAB : sumFin (fun i => sumFin (fun r => sumFin (fun s => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s))))) =
        nativeMass p x * (A * B) := by
      have hin : ∀ i, sumFin (fun r => sumFin (fun s => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s)))) =
          (nativeMass p x * h.g1 i (x i)) * B := by
        intro i
        have h1 : ∀ r, sumFin (fun s => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s))) =
            (nativeMass p x * h.g1 i (x i)) * sumFin (fun s => h.g2 r s (x r) (x s)) := by
          intro r
          have h2 : ∀ s, nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s)) =
              (nativeMass p x * h.g1 i (x i)) * h.g2 r s (x r) (x s) := fun s => by grind
          rw [sumFin_congr h2, sumFin_mul_left]
        rw [sumFin_congr h1, sumFin_mul_left]
      rw [sumFin_congr hin, sumFin_mul_right, sumFin_mul_left]; grind
    have hBB : sumFin (fun i => sumFin (fun j => sumFin (fun r => sumFin (fun s =>
        nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)))))) =
        nativeMass p x * (B * B) := by
      have hin1 : ∀ i j, sumFin (fun r => sumFin (fun s =>
          nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)))) =
          (nativeMass p x * h.g2 i j (x i) (x j)) * B := by
        intro i j
        have h1 : ∀ r, sumFin (fun s => nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s))) =
            (nativeMass p x * h.g2 i j (x i) (x j)) * sumFin (fun s => h.g2 r s (x r) (x s)) := by
          intro r
          have h2 : ∀ s, nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)) =
              (nativeMass p x * h.g2 i j (x i) (x j)) * h.g2 r s (x r) (x s) := fun s => by grind
          rw [sumFin_congr h2, sumFin_mul_left]
        rw [sumFin_congr h1, sumFin_mul_left]
      have hin2 : ∀ i, sumFin (fun j => (nativeMass p x * h.g2 i j (x i) (x j)) * B) =
          (nativeMass p x * sumFin (fun j => h.g2 i j (x i) (x j))) * B := by
        intro i; rw [sumFin_mul_right, sumFin_mul_left]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => hin1 i j)), sumFin_congr hin2,
          sumFin_mul_right, sumFin_mul_left]; grind
    rw [hAA, hAB, hBB]; dsimp [A, B]; grind
  rw [sumBox_congr m hexp, sumBox_add, sumBox_add, sumBox_mul_left,
      sumBox_comm_fin, sumBox_comm_fin, sumBox_comm_fin]
  -- Term 1: `∑_i ∑_k E[g1_i g1_k] = ∑_i v1 i`
  have hT1 : ∀ i : Fin d,
      sumBox m (fun x => sumFin (fun k => nativeMass p x * (h.g1 i (x i) * h.g1 k (x k)))) = h.v1 i := by
    intro i
    rw [sumBox_comm_fin]
    have hk : ∀ k : Fin d,
        sumBox m (fun x => nativeMass p x * (h.g1 i (x i) * h.g1 k (x k))) =
        if k = i then h.v1 i else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        exact sumBox_single_coord m p hp1 k (fun a => h.g1 k a * h.g1 k a)
      · simp only [hki, ↓reduceIte]
        rw [sumBox_pair_coord m p hp1 (Ne.symm hki) (fun a b => h.g1 i a * h.g1 k b)]
        have hz : ∀ a, a < m i → p i a * sumRange (m k) (fun b => p k b * (h.g1 i a * h.g1 k b)) = 0 := by
          intro a _
          have hfac : sumRange (m k) (fun b => p k b * (h.g1 i a * h.g1 k b)) =
              h.g1 i a * sumRange (m k) (fun b => p k b * h.g1 k b) := by
            rw [← sumRange_mul_left]; exact sumRange_congr (fun b _ => by grind)
          rw [hfac, h.g1_center k]; grind
        rw [sumRange_congr hz, sumRange_zero]
    rw [sumFin_congr hk, sumFin_single]
  -- Term 2: `∑_i ∑_r ∑_s E[g1_i g2_{r,s}] = 0`
  have hT2 : ∀ i : Fin d,
      sumBox m (fun x => sumFin (fun r => sumFin (fun s =>
        nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s))))) = 0 := by
    intro i
    rw [sumBox_comm_fin]
    have hr : ∀ r : Fin d,
        sumBox m (fun x => sumFin (fun s => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s)))) = 0 := by
      intro r
      rw [sumBox_comm_fin]
      have hs : ∀ s : Fin d,
          sumBox m (fun x => nativeMass p x * (h.g1 i (x i) * h.g2 r s (x r) (x s))) = 0 := by
        intro s
        by_cases hrs : r = s
        · subst hrs
          have hz : ∀ x, InBox m x → nativeMass p x * (h.g1 i (x i) * h.g2 r r (x r) (x r)) = 0 :=
            fun x _ => by rw [h.g2_diag]; grind
          rw [sumBox_congr m hz, sumBox_zero]
        · by_cases hri : r = i
          · -- `s ≠ i` and `s ≠ r`, average over `s`
            have hsi : s ≠ i := fun h1 => hrs (by rw [hri, h1])
            rw [← sumBox_nativeMass_update m p hp1 s (fun x => h.g1 i (x i) * h.g2 r s (x r) (x s))]
            have hz : ∀ x, InBox m x →
                nativeMass p x * sumRange (m s) (fun b => p s b * (h.g1 i (updateWord x s b i) *
                  h.g2 r s (updateWord x s b r) (updateWord x s b s))) = 0 := by
              intro x _
              have hc : sumRange (m s) (fun b => p s b * (h.g1 i (updateWord x s b i) *
                  h.g2 r s (updateWord x s b r) (updateWord x s b s))) =
                  h.g1 i (x i) * sumRange (m s) (fun b => p s b * h.g2 r s (x r) b) := by
                rw [← sumRange_mul_left]
                exact sumRange_congr (fun b _ => by
                  rw [updateWord_self, updateWord_ne _ (Ne.symm hsi), updateWord_ne _ hrs]; grind)
              rw [hc, h.g2_center_right r s (x r)]; grind
            rw [sumBox_congr m hz, sumBox_zero]
          · -- `r ≠ i` and `r ≠ s`, average over `r`
            rw [← sumBox_nativeMass_update m p hp1 r (fun x => h.g1 i (x i) * h.g2 r s (x r) (x s))]
            have hz : ∀ x, InBox m x →
                nativeMass p x * sumRange (m r) (fun a => p r a * (h.g1 i (updateWord x r a i) *
                  h.g2 r s (updateWord x r a r) (updateWord x r a s))) = 0 := by
              intro x _
              have hc : sumRange (m r) (fun a => p r a * (h.g1 i (updateWord x r a i) *
                  h.g2 r s (updateWord x r a r) (updateWord x r a s))) =
                  h.g1 i (x i) * sumRange (m r) (fun a => p r a * h.g2 r s a (x s)) := by
                rw [← sumRange_mul_left]
                exact sumRange_congr (fun a _ => by
                  rw [updateWord_self, updateWord_ne _ (Ne.symm hri), updateWord_ne _ (Ne.symm hrs)]; grind)
              rw [hc, h.g2_center_left r s (x s)]; grind
            rw [sumBox_congr m hz, sumBox_zero]
      rw [sumFin_congr hs, sumFin_zero]
    rw [sumFin_congr hr, sumFin_zero]
  -- Term 3: `∑_i ∑_j ∑_r ∑_s E[g2_{i,j} g2_{r,s}] = 2 ∑_i ∑_j v2 i j`
  have hT3 : ∀ i : Fin d,
      sumBox m (fun x => sumFin (fun j => sumFin (fun r => sumFin (fun s =>
        nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)))))) =
      2 * sumFin (fun j => h.v2 i j) := by
    intro i
    rw [sumBox_comm_fin]
    have hj : ∀ j : Fin d,
        sumBox m (fun x => sumFin (fun r => sumFin (fun s =>
          nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s))))) =
        2 * h.v2 i j := by
      intro j
      by_cases hij : i = j
      · subst hij
        rw [h.v2_diag]
        have hz : ∀ x, InBox m x →
            sumFin (fun r => sumFin (fun s => nativeMass p x * (h.g2 i i (x i) (x i) * h.g2 r s (x r) (x s)))) = 0 := by
          intro x _
          have hr0 : ∀ r : Fin d, sumFin (fun s => nativeMass p x * (h.g2 i i (x i) (x i) * h.g2 r s (x r) (x s))) = 0 := by
            intro r
            have hs0 : ∀ s : Fin d, nativeMass p x * (h.g2 i i (x i) (x i) * h.g2 r s (x r) (x s)) = 0 :=
              fun s => by rw [h.g2_diag]; grind
            rw [sumFin_congr hs0, sumFin_zero]
          rw [sumFin_congr hr0, sumFin_zero]
        rw [sumBox_congr m hz, sumBox_zero]; grind
      · rw [sumBox_comm_fin]
        have hr : ∀ r : Fin d,
            sumBox m (fun x => sumFin (fun s =>
              nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s)))) =
            (if r = i then h.v2 i j else 0) + (if r = j then h.v2 i j else 0) := by
          intro r
          rw [sumBox_comm_fin]
          have hzero_out : ∀ {u v : Fin d}, u ≠ i → u ≠ j → u ≠ v →
              sumBox m (fun x => nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 u v (x u) (x v))) = 0 := by
            intro u v hui huj huv
            rw [← sumBox_nativeMass_update m p hp1 u (fun x => h.g2 i j (x i) (x j) * h.g2 u v (x u) (x v))]
            have hz : ∀ x, InBox m x →
                nativeMass p x * sumRange (m u) (fun a => p u a * (h.g2 i j (updateWord x u a i) (updateWord x u a j) *
                  h.g2 u v (updateWord x u a u) (updateWord x u a v))) = 0 := by
              intro x _
              have hc : sumRange (m u) (fun a => p u a * (h.g2 i j (updateWord x u a i) (updateWord x u a j) *
                  h.g2 u v (updateWord x u a u) (updateWord x u a v))) =
                  h.g2 i j (x i) (x j) * sumRange (m u) (fun a => p u a * h.g2 u v a (x v)) := by
                rw [← sumRange_mul_left]
                exact sumRange_congr (fun a _ => by
                  rw [updateWord_self, updateWord_ne _ (Ne.symm hui), updateWord_ne _ (Ne.symm huj),
                      updateWord_ne _ (Ne.symm huv)]; grind)
              rw [hc, h.g2_center_left u v (x v)]; grind
            rw [sumBox_congr m hz, sumBox_zero]
          have hpair_eq : sumBox m (fun x => nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 i j (x i) (x j))) = h.v2 i j := by
            rw [sumBox_pair_coord m p hp1 hij (fun a b => h.g2 i j a b * h.g2 i j a b)]
            unfold ESDegreeLE2.v2 hNormSq hDot
            rw [sumRange_congr (fun a _ => (sumRange_mul_left (m j) (p i a) _).symm), sumRange_comm]
            refine sumRange_congr (fun b _ => ?_)
            rw [← sumRange_mul_left]
            exact sumRange_congr (fun a _ => by grind)
          by_cases hri : r = i
          · subst hri
            simp only [↓reduceIte, hij]
            have hs : ∀ s : Fin d,
                sumBox m (fun x => nativeMass p x * (h.g2 r j (x r) (x j) * h.g2 r s (x r) (x s))) =
                if s = j then h.v2 r j else 0 := by
              intro s
              by_cases hsj : s = j
              · subst hsj; simp only [↓reduceIte]; exact hpair_eq
              · simp only [hsj, ↓reduceIte]
                by_cases hsr : s = r
                · subst hsr
                  have hz : ∀ x, InBox m x → nativeMass p x * (h.g2 s j (x s) (x j) * h.g2 s s (x s) (x s)) = 0 :=
                    fun x _ => by rw [h.g2_diag]; grind
                  rw [sumBox_congr m hz, sumBox_zero]
                · rw [sumBox_congr m (fun x _ => by rw [h.g2_symm r s])]
                  exact hzero_out hsr hsj hsr
            rw [sumFin_congr hs, sumFin_single]; grind
          · by_cases hrj : r = j
            · subst hrj
              simp only [↓reduceIte, hri]
              have hs : ∀ s : Fin d,
                  sumBox m (fun x => nativeMass p x * (h.g2 i r (x i) (x r) * h.g2 r s (x r) (x s))) =
                  if s = i then h.v2 i r else 0 := by
                intro s
                by_cases hsi : s = i
                · subst hsi; simp only [↓reduceIte]
                  rw [sumBox_congr m (fun x _ => by rw [h.g2_symm r s])]
                  exact hpair_eq
                · simp only [hsi, ↓reduceIte]
                  by_cases hsr : s = r
                  · subst hsr
                    have hz : ∀ x, InBox m x → nativeMass p x * (h.g2 i s (x i) (x s) * h.g2 s s (x s) (x s)) = 0 :=
                      fun x _ => by rw [h.g2_diag]; grind
                    rw [sumBox_congr m hz, sumBox_zero]
                  · rw [sumBox_congr m (fun x _ => by rw [h.g2_symm r s])]
                    exact hzero_out hsi hsr hsr
              rw [sumFin_congr hs, sumFin_single]; grind
            · simp only [hri, hrj, ↓reduceIte]
              have hs : ∀ s : Fin d,
                  sumBox m (fun x => nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r s (x r) (x s))) = 0 := by
                intro s
                by_cases hrs : r = s
                · subst hrs
                  have hz : ∀ x, InBox m x → nativeMass p x * (h.g2 i j (x i) (x j) * h.g2 r r (x r) (x r)) = 0 :=
                    fun x _ => by rw [h.g2_diag]; grind
                  rw [sumBox_congr m hz, sumBox_zero]
                · exact hzero_out hri hrj hrs
              rw [sumFin_congr hs, sumFin_zero]; grind
        rw [sumFin_congr hr, sumFin_add, sumFin_single, sumFin_single]; grind
    rw [sumFin_congr hj, sumFin_mul_left]
  rw [sumFin_congr hT1, sumFin_congr hT2, sumFin_zero, sumFin_congr hT3, sumFin_mul_left]
  grind

/-! # Part III: Unrestricted Integrated Square-Switching (`∑_i E[√sectionVar_i] ≤ 4 B`) -/

def snocBool {d : Nat} (U' : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  fun k => if h : k.val < d then U' ⟨k.val, h⟩ else b

theorem snocBool_castSucc {d : Nat} (U' : Fin d → Bool) (b : Bool) (i : Fin d) :
    snocBool U' b i.castSucc = U' i := by
  unfold snocBool; have h : i.castSucc.val < d := i.isLt; simp only [h, ↓reduceDIte]; rfl

theorem snocBool_last {d : Nat} (U' : Fin d → Bool) (b : Bool) :
    snocBool U' b (Fin.last d) = b := by
  unfold snocBool; have h : ¬ (Fin.last d).val < d := by simp [Fin.last]
  simp only [h, ↓reduceDIte]

def sumMasks : {d : Nat} → ((Fin d → Bool) → Q) → Q
  | 0, F => F (fun i => Fin.elim0 i)
  | _ + 1, F =>
    sumMasks (fun U' => F (snocBool U' false)) + sumMasks (fun U' => F (snocBool U' true))

theorem sumMasks_zero {d : Nat} : sumMasks (d := d) (fun _ => (0 : Q)) = 0 := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [sumMasks, ih]; grind

theorem sumMasks_congr {d : Nat} {F G : (Fin d → Bool) → Q} (h : ∀ U, F U = G U) :
    sumMasks F = sumMasks G := by
  induction d with
  | zero => exact h _
  | succ k ih =>
    simp only [sumMasks]
    rw [ih (fun U' => h (snocBool U' false)), ih (fun U' => h (snocBool U' true))]

theorem sumMasks_add {d : Nat} (F G : (Fin d → Bool) → Q) :
    sumMasks (fun U => F U + G U) = sumMasks F + sumMasks G := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [sumMasks, ih]; grind

theorem sumMasks_sub {d : Nat} (F G : (Fin d → Bool) → Q) :
    sumMasks (fun U => F U - G U) = sumMasks F - sumMasks G := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [sumMasks, ih]; grind

theorem sumMasks_mul_left {d : Nat} (c : Q) (F : (Fin d → Bool) → Q) :
    sumMasks (fun U => c * F U) = c * sumMasks F := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [sumMasks, ih]; grind

theorem sumMasks_mul_right {d : Nat} (F : (Fin d → Bool) → Q) (c : Q) :
    sumMasks (fun U => F U * c) = sumMasks F * c := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [sumMasks, ih]; grind

theorem sumMasks_nonneg {d : Nat} {F : (Fin d → Bool) → Q} (h : ∀ U, 0 ≤ F U) :
    0 ≤ sumMasks F := by
  induction d with
  | zero => exact h _
  | succ k ih =>
    simp only [sumMasks]
    have h1 := ih (fun U' => h (snocBool U' false))
    have h2 := ih (fun U' => h (snocBool U' true))
    grind

theorem sumMasks_le_sumMasks {d : Nat} {F G : (Fin d → Bool) → Q} (h : ∀ U, F U ≤ G U) :
    sumMasks F ≤ sumMasks G := by
  have hsub := sumMasks_nonneg (F := fun U => G U - F U) (fun U => by have := h U; grind)
  rw [sumMasks_sub] at hsub; grind

theorem sumMasks_comm_fin {d n : Nat} (F : (Fin d → Bool) → Fin n → Q) :
    sumMasks (fun U => sumFin (fun i => F U i)) = sumFin (fun i => sumMasks (fun U => F U i)) := by
  induction n with
  | zero => simp only [sumFin]; exact sumMasks_zero
  | succ k ih => simp only [sumFin, sumMasks_add, ih (fun U i => F U i.castSucc)]

def maskWeight {d : Nat} (q : Fin d → Q) (U : Fin d → Bool) : Q :=
  prodFin (fun i => if U i then q i else 1 - q i)

theorem maskWeight_snoc {d : Nat} (q : Fin (d + 1) → Q) (U' : Fin d → Bool) (b : Bool) :
    maskWeight q (snocBool U' b) =
      maskWeight (fun i => q i.castSucc) U' * (if b then q (Fin.last d) else 1 - q (Fin.last d)) := by
  simp only [maskWeight, prodFin, snocBool_last]
  congr 1
  exact prodFin_congr (fun i => by rw [snocBool_castSucc])

theorem maskWeight_nonneg {d : Nat} (q : Fin d → Q) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (U : Fin d → Bool) :
    0 ≤ maskWeight q U := by
  refine prodFin_nonneg (fun i => ?_)
  have ⟨h0, h1⟩ := hq i
  cases U i <;> simp <;> grind

theorem sumMasks_maskWeight {d : Nat} (q : Fin d → Q) :
    sumMasks (maskWeight q) = 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumMasks]
    rw [sumMasks_congr (fun U' => maskWeight_snoc q U' false),
        sumMasks_congr (fun U' => maskWeight_snoc q U' true)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sumMasks_mul_right, sumMasks_mul_right, ih (fun i => q i.castSucc)]
    grind

theorem sumMasks_maskWeight_single {d : Nat} (q : Fin d → Q) (i : Fin d) (v0 v1 : Q) :
    sumMasks (fun U => maskWeight q U * (if U i then v1 else v0)) =
      (1 - q i) * v0 + q i * v1 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumMasks]
    by_cases hi : i = Fin.last k
    · subst hi
      have hF : ∀ U', maskWeight q (snocBool U' false) * (if snocBool U' false (Fin.last k) then v1 else v0) =
          maskWeight (fun j => q j.castSucc) U' * ((1 - q (Fin.last k)) * v0) := by
        intro U'; rw [maskWeight_snoc, snocBool_last]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      have hT : ∀ U', maskWeight q (snocBool U' true) * (if snocBool U' true (Fin.last k) then v1 else v0) =
          maskWeight (fun j => q j.castSucc) U' * (q (Fin.last k) * v1) := by
        intro U'; rw [maskWeight_snoc, snocBool_last]; simp only [↓reduceIte]; grind
      rw [sumMasks_congr hF, sumMasks_congr hT, sumMasks_mul_right, sumMasks_mul_right,
          sumMasks_maskWeight]
      grind
    · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hi (Fin.ext hv); omega
      obtain ⟨i', hieq⟩ : ∃ i' : Fin k, i = i'.castSucc := ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
      subst hieq
      have hF : ∀ U', maskWeight q (snocBool U' false) * (if snocBool U' false i'.castSucc then v1 else v0) =
          (maskWeight (fun j => q j.castSucc) U' * (if U' i' then v1 else v0)) * (1 - q (Fin.last k)) := by
        intro U'; rw [maskWeight_snoc, snocBool_castSucc]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      have hT : ∀ U', maskWeight q (snocBool U' true) * (if snocBool U' true i'.castSucc then v1 else v0) =
          (maskWeight (fun j => q j.castSucc) U' * (if U' i' then v1 else v0)) * q (Fin.last k) := by
        intro U'; rw [maskWeight_snoc, snocBool_castSucc]; simp only [↓reduceIte]; grind
      rw [sumMasks_congr hF, sumMasks_congr hT, sumMasks_mul_right, sumMasks_mul_right,
          ih (fun j => q j.castSucc) i']
      grind

theorem sumMasks_maskWeight_pair {d : Nat} (q : Fin d → Q) {i j : Fin d} (hij : i ≠ j)
    (v00 v01 v10 v11 : Q) :
    sumMasks (fun U => maskWeight q U *
      (if U i then (if U j then v11 else v10) else (if U j then v01 else v00))) =
      (1 - q i) * (1 - q j) * v00 + (1 - q i) * q j * v01 +
      q i * (1 - q j) * v10 + q i * q j * v11 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumMasks]
    by_cases hi : i = Fin.last k
    · subst hi
      have hlt : j.val < k := by
        have := j.isLt; have : j.val ≠ k := fun hv => hij (Fin.ext hv).symm; omega
      obtain ⟨j', hjeq⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
      subst hjeq
      have hF : ∀ U', maskWeight q (snocBool U' false) *
          (if snocBool U' false (Fin.last k) then (if snocBool U' false j'.castSucc then v11 else v10)
           else (if snocBool U' false j'.castSucc then v01 else v00)) =
          (maskWeight (fun r => q r.castSucc) U' * (if U' j' then v01 else v00)) * (1 - q (Fin.last k)) := by
        intro U'; rw [maskWeight_snoc, snocBool_last, snocBool_castSucc]
        simp only [Bool.false_eq_true, ↓reduceIte]; grind
      have hT : ∀ U', maskWeight q (snocBool U' true) *
          (if snocBool U' true (Fin.last k) then (if snocBool U' true j'.castSucc then v11 else v10)
           else (if snocBool U' true j'.castSucc then v01 else v00)) =
          (maskWeight (fun r => q r.castSucc) U' * (if U' j' then v11 else v10)) * q (Fin.last k) := by
        intro U'; rw [maskWeight_snoc, snocBool_last, snocBool_castSucc]
        simp only [↓reduceIte]; grind
      rw [sumMasks_congr hF, sumMasks_congr hT, sumMasks_mul_right, sumMasks_mul_right,
          sumMasks_maskWeight_single, sumMasks_maskWeight_single]
      grind
    · by_cases hj : j = Fin.last k
      · subst hj
        have hlt : i.val < k := by
          have := i.isLt; have : i.val ≠ k := fun hv => hi (Fin.ext hv); omega
        obtain ⟨i', hieq⟩ : ∃ i' : Fin k, i = i'.castSucc := ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
        subst hieq
        have hF : ∀ U', maskWeight q (snocBool U' false) *
            (if snocBool U' false i'.castSucc then (if snocBool U' false (Fin.last k) then v11 else v10)
             else (if snocBool U' false (Fin.last k) then v01 else v00)) =
            (maskWeight (fun r => q r.castSucc) U' * (if U' i' then v10 else v00)) * (1 - q (Fin.last k)) := by
          intro U'; rw [maskWeight_snoc, snocBool_last, snocBool_castSucc]
          simp only [Bool.false_eq_true, ↓reduceIte]; grind
        have hT : ∀ U', maskWeight q (snocBool U' true) *
            (if snocBool U' true i'.castSucc then (if snocBool U' true (Fin.last k) then v11 else v10)
             else (if snocBool U' true (Fin.last k) then v01 else v00)) =
            (maskWeight (fun r => q r.castSucc) U' * (if U' i' then v11 else v01)) * q (Fin.last k) := by
          intro U'; rw [maskWeight_snoc, snocBool_last, snocBool_castSucc]
          simp only [↓reduceIte]; grind
        rw [sumMasks_congr hF, sumMasks_congr hT, sumMasks_mul_right, sumMasks_mul_right,
            sumMasks_maskWeight_single, sumMasks_maskWeight_single]
        grind
      · have hlti : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hi (Fin.ext hv); omega
        have hltj : j.val < k := by have := j.isLt; have : j.val ≠ k := fun hv => hj (Fin.ext hv); omega
        obtain ⟨i', hieq⟩ : ∃ i' : Fin k, i = i'.castSucc := ⟨⟨i.val, hlti⟩, Fin.ext rfl⟩
        obtain ⟨j', hjeq⟩ : ∃ j' : Fin k, j = j'.castSucc := ⟨⟨j.val, hltj⟩, Fin.ext rfl⟩
        have hij' : i' ≠ j' := fun h => hij (by rw [hieq, hjeq, h])
        subst hieq; subst hjeq
        have hF : ∀ U', maskWeight q (snocBool U' false) *
            (if snocBool U' false i'.castSucc then (if snocBool U' false j'.castSucc then v11 else v10)
             else (if snocBool U' false j'.castSucc then v01 else v00)) =
            (maskWeight (fun r => q r.castSucc) U' *
              (if U' i' then (if U' j' then v11 else v10) else (if U' j' then v01 else v00))) *
            (1 - q (Fin.last k)) := by
          intro U'; rw [maskWeight_snoc, snocBool_castSucc, snocBool_castSucc]
          simp only [Bool.false_eq_true, ↓reduceIte]; grind
        have hT : ∀ U', maskWeight q (snocBool U' true) *
            (if snocBool U' true i'.castSucc then (if snocBool U' true j'.castSucc then v11 else v10)
             else (if snocBool U' true j'.castSucc then v01 else v00)) =
            (maskWeight (fun r => q r.castSucc) U' *
              (if U' i' then (if U' j' then v11 else v10) else (if U' j' then v01 else v00))) *
            q (Fin.last k) := by
          intro U'; rw [maskWeight_snoc, snocBool_castSucc, snocBool_castSucc]
          simp only [↓reduceIte]; grind
        rw [sumMasks_congr hF, sumMasks_congr hT, sumMasks_mul_right, sumMasks_mul_right,
            ih (fun r => q r.castSucc) hij']
        grind

/-- **EXACT 4-POINT RATIONAL SQUARE-DOMAIN SWITCHING BUDGET (`≤ 8 B` pointwise for ALL alphabets!):**
    For any `x, y ∈ Box`, any partition `inPlus : Fin d → Bool`, and any degree-`≤ 2` `f` with `|f| ≤ B`:
      `∑_{i ∈ S_+} (f(x^{i→y_i}) - f(x)) - ∑_{i ∈ S_-} (f(x^{i→y_i}) - f(x)) ≤ 8 B`. -/
theorem square_switch_budget_pointwise {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B : Q}
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    {x y : Fin d → Nat} (hx : InBox m x) (hy : InBox m y) (inPlus : Fin d → Bool) :
    sumFin (fun i => if inPlus i then f (updateWord x i (y i)) - f x else -(f (updateWord x i (y i)) - f x)) ≤
      8 * B := by
  let qST (s t : Q) : Fin d → Q := fun i => if inPlus i then s else t
  let G (s t : Q) : Q := sumMasks (fun U => maskWeight (qST s t) U * f (mergeWord U y x))
  have hGbnd : ∀ s t : Q, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → -B ≤ G s t ∧ G s t ≤ B := by
    intro s t hs0 hs1 ht0 ht1
    have hq : ∀ i, 0 ≤ qST s t i ∧ qST s t i ≤ 1 := by
      intro i; dsimp [qST]; cases inPlus i <;> simp <;> grind
    constructor
    · have h1 := sumMasks_le_sumMasks (F := fun U => maskWeight (qST s t) U * (-B))
        (G := fun U => maskWeight (qST s t) U * f (mergeWord U y x))
        (fun U => Rat.mul_le_mul_of_nonneg_left (hfB _ (mergeWord_inBox U hy hx)).1 (maskWeight_nonneg _ hq U))
      rw [sumMasks_mul_right, sumMasks_maskWeight] at h1
      dsimp [G]; grind
    · have h1 := sumMasks_le_sumMasks (F := fun U => maskWeight (qST s t) U * f (mergeWord U y x))
        (G := fun U => maskWeight (qST s t) U * B)
        (fun U => Rat.mul_le_mul_of_nonneg_left (hfB _ (mergeWord_inBox U hy hx)).2 (maskWeight_nonneg _ hq U))
      rw [sumMasks_mul_right, sumMasks_maskWeight] at h1
      dsimp [G]; grind
  -- Exact single-coordinate jump identity `f(update x i (y i)) - f x`
  have hjump : ∀ i : Fin d,
      f (updateWord x i (y i)) - f x =
      (h.g1 i (y i) - h.g1 i (x i)) + sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) := by
    intro i
    rw [h.expand _ (updateWord_inBox hx i (hy i)), h.expand _ hx]
    have h1 : sumFin (fun k => h.g1 k (updateWord x i (y i) k)) - sumFin (fun k => h.g1 k (x k)) =
        h.g1 i (y i) - h.g1 i (x i) := by
      rw [← sumFin_sub]
      have hs : ∀ k, h.g1 k (updateWord x i (y i) k) - h.g1 k (x k) =
          if k = i then h.g1 i (y i) - h.g1 i (x i) else 0 := by
        intro k; by_cases hki : k = i
        · subst hki; simp [updateWord_self]
        · simp [updateWord_ne _ hki, hki]; grind
      rw [sumFin_congr hs, sumFin_single]
    have h2 : sumFin (fun r => sumFin (fun s => h.g2 r s (updateWord x i (y i) r) (updateWord x i (y i) s))) -
        sumFin (fun r => sumFin (fun s => h.g2 r s (x r) (x s))) =
        2 * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) := by
      rw [← sumFin_sub]
      have hrow : ∀ r : Fin d,
          sumFin (fun s => h.g2 r s (updateWord x i (y i) r) (updateWord x i (y i) s)) -
          sumFin (fun s => h.g2 r s (x r) (x s)) =
          (if r = i then sumFin (fun s => h.g2 i s (y i) (x s) - h.g2 i s (x i) (x s)) else 0) +
          (h.g2 i r (y i) (x r) - h.g2 i r (x i) (x r)) := by
        intro r; rw [← sumFin_sub]
        by_cases hri : r = i
        · subst hri; simp only [↓reduceIte, h.g2_diag]
          have hpt : ∀ s, h.g2 r s (updateWord x r (y r) r) (updateWord x r (y r) s) - h.g2 r s (x r) (x s) =
              h.g2 r s (y r) (x s) - h.g2 r s (x r) (x s) := by
            intro s; by_cases hsr : s = r
            · subst hsr; simp [h.g2_diag]
            · simp [updateWord_self, updateWord_ne _ hsr]
          rw [sumFin_congr hpt]; grind
        · simp only [hri, ↓reduceIte]
          have hpt : ∀ s, h.g2 r s (updateWord x i (y i) r) (updateWord x i (y i) s) - h.g2 r s (x r) (x s) =
              if s = i then h.g2 i r (y i) (x r) - h.g2 i r (x i) (x r) else 0 := by
            intro s; by_cases hsi : s = i
            · subst hsi; simp [updateWord_self, updateWord_ne _ hri, h.g2_symm r s]
            · simp [updateWord_ne _ hri, updateWord_ne _ hsi, hsi]; grind
          rw [sumFin_congr hpt, sumFin_single]; grind
      rw [sumFin_congr hrow, sumFin_add, sumFin_single]; grind
    grind
  -- Exact quadratic expansion of `G s t`
  let A1 := sumFin (fun i => if inPlus i then f (updateWord x i (y i)) - f x else 0)
  let A2 := sumFin (fun i => if inPlus i then 0 else f (updateWord x i (y i)) - f x)
  let δ2 (i j : Fin d) : Q :=
    h.g2 i j (y i) (y j) - h.g2 i j (y i) (x j) - h.g2 i j (x i) (y j) + h.g2 i j (x i) (x j)
  let Q11 := (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => if inPlus i && inPlus j then δ2 i j else 0))
  let Q12 := (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => if inPlus i != inPlus j then δ2 i j else 0))
  let Q22 := (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => if !(inPlus i) && !(inPlus j) then δ2 i j else 0))
  have hGpoly : ∀ s t : Q, G s t = f x + A1 * s + A2 * t + Q11 * (s * s) + Q12 * (s * t) + Q22 * (t * t) := by
    intro s t
    dsimp [G]
    rw [sumMasks_congr (fun U => by rw [h.expand _ (mergeWord_inBox U hy hx)])]
    have hexp : ∀ U, maskWeight (qST s t) U * (h.c0 + sumFin (fun i => h.g1 i (mergeWord U y x i)) +
        (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => h.g2 i j (mergeWord U y x i) (mergeWord U y x j)))) =
        maskWeight (qST s t) U * h.c0 +
        sumFin (fun i => maskWeight (qST s t) U * (if U i then h.g1 i (y i) else h.g1 i (x i))) +
        (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => maskWeight (qST s t) U *
          (if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
           else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j))))) := by
      intro U
      have h1 : ∀ i, h.g1 i (mergeWord U y x i) = if U i then h.g1 i (y i) else h.g1 i (x i) := by
        intro i; unfold mergeWord; cases U i <;> rfl
      have h2 : ∀ i j, h.g2 i j (mergeWord U y x i) (mergeWord U y x j) =
          if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
          else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j)) := by
        intro i j; unfold mergeWord; cases U i <;> cases U j <;> rfl
      have hmul1 : sumFin (fun i => maskWeight (qST s t) U * (if U i then h.g1 i (y i) else h.g1 i (x i))) =
          maskWeight (qST s t) U * sumFin (fun i => if U i then h.g1 i (y i) else h.g1 i (x i)) :=
        sumFin_mul_left _ _
      have hmul2 : sumFin (fun i => sumFin (fun j => maskWeight (qST s t) U *
            (if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
             else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j))))) =
          maskWeight (qST s t) U * sumFin (fun i => sumFin (fun j =>
            if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
            else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j)))) := by
        have hin : ∀ i, sumFin (fun j => maskWeight (qST s t) U *
            (if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
             else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j)))) =
            maskWeight (qST s t) U * sumFin (fun j =>
            if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
            else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j))) :=
          fun i => sumFin_mul_left _ _
        rw [sumFin_congr hin, sumFin_mul_left]
      rw [sumFin_congr h1, sumFin_congr (fun i => sumFin_congr (fun j => h2 i j)), hmul1, hmul2]; grind
    rw [sumMasks_congr hexp, sumMasks_add, sumMasks_add, sumMasks_mul_right, sumMasks_maskWeight,
        sumMasks_comm_fin, sumMasks_mul_left, sumMasks_comm_fin]
    have hS1 : ∀ i : Fin d,
        sumMasks (fun U => maskWeight (qST s t) U * (if U i then h.g1 i (y i) else h.g1 i (x i))) =
        h.g1 i (x i) + qST s t i * (h.g1 i (y i) - h.g1 i (x i)) := by
      intro i; rw [sumMasks_maskWeight_single]; grind
    have hS2 : ∀ i : Fin d,
        sumMasks (fun U => sumFin (fun j => maskWeight (qST s t) U *
          (if U i then (if U j then h.g2 i j (y i) (y j) else h.g2 i j (y i) (x j))
           else (if U j then h.g2 i j (x i) (y j) else h.g2 i j (x i) (x j))))) =
        sumFin (fun j => h.g2 i j (x i) (x j) +
          qST s t i * (h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) +
          qST s t j * (h.g2 i j (x i) (y j) - h.g2 i j (x i) (x j)) +
          qST s t i * qST s t j * δ2 i j) := by
      intro i
      rw [sumMasks_comm_fin]
      refine sumFin_congr (fun j => ?_)
      by_cases hij : i = j
      · subst hij
        have hz : ∀ U, maskWeight (qST s t) U *
            (if U i then (if U i then h.g2 i i (y i) (y i) else h.g2 i i (y i) (x i))
             else (if U i then h.g2 i i (x i) (y i) else h.g2 i i (x i) (x i))) = 0 := by
          intro U; cases U i <;> simp [h.g2_diag]
        rw [sumMasks_congr hz, sumMasks_zero]
        dsimp [δ2]; simp [h.g2_diag]; grind
      · rw [sumMasks_maskWeight_pair (qST s t) hij]
        dsimp [δ2]; grind
    rw [sumFin_congr hS1, sumFin_congr hS2]
    -- Recombine constant, linear, and quadratic parts
    have hsplit1 : sumFin (fun i => h.g1 i (x i) + qST s t i * (h.g1 i (y i) - h.g1 i (x i))) =
        sumFin (fun i => h.g1 i (x i)) + sumFin (fun i => qST s t i * (h.g1 i (y i) - h.g1 i (x i))) :=
      sumFin_add _ _
    have hsplit2 : sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j) +
          qST s t i * (h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) +
          qST s t j * (h.g2 i j (x i) (y j) - h.g2 i j (x i) (x j)) +
          qST s t i * qST s t j * δ2 i j)) =
        sumFin (fun i => sumFin (fun j => h.g2 i j (x i) (x j))) +
        2 * sumFin (fun i => qST s t i * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j))) +
        sumFin (fun i => sumFin (fun j => qST s t i * qST s t j * δ2 i j)) := by
      have ha : ∀ i, sumFin (fun j => h.g2 i j (x i) (x j) +
            qST s t i * (h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) +
            qST s t j * (h.g2 i j (x i) (y j) - h.g2 i j (x i) (x j)) +
            qST s t i * qST s t j * δ2 i j) =
          sumFin (fun j => h.g2 i j (x i) (x j)) +
          qST s t i * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) +
          sumFin (fun j => qST s t j * (h.g2 i j (x i) (y j) - h.g2 i j (x i) (x j))) +
          sumFin (fun j => qST s t i * qST s t j * δ2 i j) := by
        intro i; rw [sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left]
      rw [sumFin_congr ha, sumFin_add, sumFin_add, sumFin_add]
      have hsym : sumFin (fun i => sumFin (fun j => qST s t j * (h.g2 i j (x i) (y j) - h.g2 i j (x i) (x j)))) =
          sumFin (fun i => qST s t i * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j))) := by
        rw [sumFin_comm]
        refine sumFin_congr (fun j => ?_)
        rw [← sumFin_mul_left]
        exact sumFin_congr (fun i => by rw [h.g2_symm i j, h.g2_symm i j])
      rw [hsym]; grind
    have hlin_comb : sumFin (fun i => qST s t i * (h.g1 i (y i) - h.g1 i (x i))) +
        sumFin (fun i => qST s t i * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j))) =
        A1 * s + A2 * t := by
      rw [← sumFin_add]
      have h1 : ∀ i, qST s t i * (h.g1 i (y i) - h.g1 i (x i)) +
          qST s t i * sumFin (fun j => h.g2 i j (y i) (x j) - h.g2 i j (x i) (x j)) =
          (if inPlus i then f (updateWord x i (y i)) - f x else 0) * s +
          (if inPlus i then 0 else f (updateWord x i (y i)) - f x) * t := by
        intro i; rw [hjump i]; dsimp [qST]; cases inPlus i <;> simp <;> grind
      rw [sumFin_congr h1, sumFin_add, sumFin_mul_right, sumFin_mul_right]
    have hquad_comb : (1 / 2 : Q) * sumFin (fun i => sumFin (fun j => qST s t i * qST s t j * δ2 i j)) =
        Q11 * (s * s) + Q12 * (s * t) + Q22 * (t * t) := by
      have h1 : ∀ i j, qST s t i * qST s t j * δ2 i j =
          (if inPlus i && inPlus j then δ2 i j else 0) * (s * s) +
          (if inPlus i != inPlus j then δ2 i j else 0) * (s * t) +
          (if !(inPlus i) && !(inPlus j) then δ2 i j else 0) * (t * t) := by
        intro i j; dsimp [qST]; cases inPlus i <;> cases inPlus j <;> simp <;> grind
      rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
      have h2 : ∀ i, sumFin (fun j =>
            (if inPlus i && inPlus j then δ2 i j else 0) * (s * s) +
            (if inPlus i != inPlus j then δ2 i j else 0) * (s * t) +
            (if !(inPlus i) && !(inPlus j) then δ2 i j else 0) * (t * t)) =
          sumFin (fun j => if inPlus i && inPlus j then δ2 i j else 0) * (s * s) +
          sumFin (fun j => if inPlus i != inPlus j then δ2 i j else 0) * (s * t) +
          sumFin (fun j => if !(inPlus i) && !(inPlus j) then δ2 i j else 0) * (t * t) := by
        intro i; rw [sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
      rw [sumFin_congr h2, sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
      dsimp [Q11, Q12, Q22]; grind
    rw [hsplit1, hsplit2, h.expand x hx]
    grind
  -- Plug in the 4-point rational square identity!
  have h4pt : A1 - A2 = 3 * (G (1 / 2) 0 - G 0 (1 / 2)) + (G (1 / 2) 1 - G 1 (1 / 2)) := by
    rw [hGpoly (1 / 2) 0, hGpoly 0 (1 / 2), hGpoly (1 / 2) 1, hGpoly 1 (1 / 2)]
    grind
  have h1 := hGbnd (1 / 2) 0 (by grind) (by grind) (by grind) (by grind)
  have h2 := hGbnd 0 (1 / 2) (by grind) (by grind) (by grind) (by grind)
  have h3 := hGbnd (1 / 2) 1 (by grind) (by grind) (by grind) (by grind)
  have h4 := hGbnd 1 (1 / 2) (by grind) (by grind) (by grind) (by grind)
  have hAeq : sumFin (fun i => if inPlus i then f (updateWord x i (y i)) - f x else -(f (updateWord x i (y i)) - f x)) =
      A1 - A2 := by
    dsimp [A1, A2]; rw [← sumFin_sub]
    exact sumFin_congr (fun i => by cases inPlus i <;> simp <;> grind)
  rw [hAeq, h4pt]; grind

/-- Finite argmax/argmin on `{0, ..., k}` for non-empty alphabets `m i > 0`. -/
def argmaxRangeAux (g : Nat → Q) : Nat → Nat
  | 0 => 0
  | k + 1 => let b := argmaxRangeAux g k; if g b ≤ g (k + 1) then k + 1 else b

def argminRangeAux (g : Nat → Q) : Nat → Nat
  | 0 => 0
  | k + 1 => let b := argminRangeAux g k; if g (k + 1) ≤ g b then k + 1 else b

theorem argmaxRangeAux_le (g : Nat → Q) (k : Nat) : argmaxRangeAux g k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ r ih =>
    simp only [argmaxRangeAux]
    split <;> omega

theorem argmaxRangeAux_ge (g : Nat → Q) (k : Nat) : ∀ a, a ≤ k → g a ≤ g (argmaxRangeAux g k) := by
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    exact Rat.le_refl
  | succ r ih =>
    intro a ha
    simp only [argmaxRangeAux]
    split
    · rename_i hle
      by_cases har : a = r + 1
      · subst har; exact Rat.le_refl
      · exact Rat.le_trans (ih a (by omega)) hle
    · rename_i hlt
      by_cases har : a = r + 1
      · subst har
        rcases (@Rat.le_total (g (argmaxRangeAux g r)) (g (r + 1))) with h | h
        · exact absurd h hlt
        · exact h
      · exact ih a (by omega)

theorem argminRangeAux_le (g : Nat → Q) (k : Nat) : argminRangeAux g k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ r ih =>
    simp only [argminRangeAux]
    split <;> omega

theorem argminRangeAux_ge (g : Nat → Q) (k : Nat) : ∀ a, a ≤ k → g (argminRangeAux g k) ≤ g a := by
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    exact Rat.le_refl
  | succ r ih =>
    intro a ha
    simp only [argminRangeAux]
    split
    · rename_i hle
      by_cases har : a = r + 1
      · subst har; exact Rat.le_refl
      · exact Rat.le_trans hle (ih a (by omega))
    · rename_i hlt
      by_cases har : a = r + 1
      · subst har
        rcases (@Rat.le_total (g (r + 1)) (g (argminRangeAux g r))) with h | h
        · exact absurd h hlt
        · exact h
      · exact ih a (by omega)

/-- **BREAKTHROUGH 1A — UNRESTRICTED INTEGRATED SQUARE-SWITCHING BUDGET (`∑_i E[√sectionVar_i] ≤ 4 B`):**
    Holds for ALL finite alphabets `m i > 0` and ALL marginals `p i` (obliterating the `2(1+√2) B`
    simplex wall in one shot via `square_switch_budget_pointwise` + `integrated_popoviciu_span`!). -/
theorem section_budget_integrated_4B {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B : Q}
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (sLo : Fin d → (Fin d → Nat) → Q)
    (hsLo : ∀ i x, InBox m x → 0 ≤ sLo i x ∧ sLo i x * sLo i x ≤ sectionVar m p f i x) :
    sumFin (fun i => sumBox m (fun x => nativeMass p x * sLo i x)) ≤ 4 * B := by
  -- For each `x` and `i`, pick `yStar x i` (argmax on `S_+`, argmin on `S_-`)
  let aMax (x : Fin d → Nat) (i : Fin d) : Nat :=
    argmaxRangeAux (fun a => f (updateWord x i a)) (m i - 1)
  let aMin (x : Fin d → Nat) (i : Fin d) : Nat :=
    argminRangeAux (fun a => f (updateWord x i a)) (m i - 1)
  let inPlus (x : Fin d → Nat) (i : Fin d) : Bool :=
    decide (f x ≤ sectionMean m p f i x)
  let yStar (x : Fin d → Nat) (i : Fin d) : Nat :=
    if inPlus x i then aMax x i else aMin x i
  have haMax_lt : ∀ x i, aMax x i < m i := by
    intro x i; dsimp [aMax]
    have h1 := argmaxRangeAux_le (fun a => f (updateWord x i a)) (m i - 1)
    have h2 := hm i
    omega
  have haMin_lt : ∀ x i, aMin x i < m i := by
    intro x i; dsimp [aMin]
    have h1 := argminRangeAux_le (fun a => f (updateWord x i a)) (m i - 1)
    have h2 := hm i
    omega
  have hyStar_box : ∀ x, InBox m (yStar x) := by
    intro x i; dsimp [yStar]; cases inPlus x i <;> simp [haMax_lt, haMin_lt]
  -- Define pointwise integrand `Φ i x`
  let Φ (i : Fin d) (x : Fin d → Nat) : Q :=
    if inPlus x i then f (updateWord x i (aMax x i)) - f x
    else -(f (updateWord x i (aMin x i)) - f x)
  -- Pointwise sum `∑_i Φ i x ≤ 8 B`
  have hpt_8B : ∀ x, InBox m x → sumFin (fun i => Φ i x) ≤ 8 * B := by
    intro x hx
    have hsw := square_switch_budget_pointwise h hfB hx (hyStar_box x) (inPlus x)
    have heq : sumFin (fun i => Φ i x) =
        sumFin (fun i => if inPlus x i then f (updateWord x i (yStar x i)) - f x
          else -(f (updateWord x i (yStar x i)) - f x)) := by
      refine sumFin_congr (fun i => ?_)
      dsimp [Φ, yStar]; cases inPlus x i <;> rfl
    rw [heq]; exact hsw
  -- Average over `X` -> `∑_i E_X[Φ i X] ≤ 8 B`
  have hexp_8B : sumFin (fun i => sumBox m (fun x => nativeMass p x * Φ i x)) ≤ 8 * B := by
    rw [← sumBox_comm_fin]
    have h1 := sumBox_le_sumBox m (f := fun x => nativeMass p x * sumFin (fun i => Φ i x))
      (g := fun x => nativeMass p x * (8 * B))
      (fun x hx => Rat.mul_le_mul_of_nonneg_left (hpt_8B x hx) (nativeMass_nonneg m p hp hx))
    have h2 : sumBox m (fun x => sumFin (fun i => nativeMass p x * Φ i x)) =
        sumBox m (fun x => nativeMass p x * sumFin (fun i => Φ i x)) :=
      sumBox_congr m (fun x _ => sumFin_mul_left _ _)
    rw [h2]
    rw [sumBox_mul_right, sumBox_nativeMass m p hp1] at h1
    grind
  -- Coordinatewise Integrated Popoviciu–Span: `2 * sLo i x ≤ E_{a ~ p_i}[Φ i (updateWord x i a)]`
  have hcoord_2sLo : ∀ i : Fin d,
      2 * sumBox m (fun x => nativeMass p x * sLo i x) ≤
      sumBox m (fun x => nativeMass p x * Φ i x) := by
    intro i
    rw [← sumBox_nativeMass_update m p hp1 i (Φ i), ← sumBox_mul_left]
    refine sumBox_le_sumBox m (fun x hx => ?_)
    have hm_nn := nativeMass_nonneg m p hp hx
    have hmul : 2 * (nativeMass p x * sLo i x) = nativeMass p x * (2 * sLo i x) := by grind
    rw [hmul]
    refine Rat.mul_le_mul_of_nonneg_left ?_ hm_nn
    -- Apply `integrated_popoviciu_span` to `g a := f (updateWord x i a) - sectionMean m p f i x`!
    let μ := sectionMean m p f i x
    let g (a : Nat) : Q := f (updateWord x i a) - μ
    let M : Q := g (aMax x i)
    let ml : Q := -g (aMin x i)
    have hmax_ge : ∀ a, a < m i → g a ≤ M := by
      intro a ha; dsimp [g, M, aMax]
      have := argmaxRangeAux_ge (fun b => f (updateWord x i b)) (m i - 1) a (by omega)
      grind
    have hmin_ge : ∀ a, a < m i → -ml ≤ g a := by
      intro a ha; dsimp [g, ml, aMin]
      have := argminRangeAux_ge (fun b => f (updateWord x i b)) (m i - 1) a (by omega)
      grind
    have hg_zero : sumRange (m i) (fun a => p i a * g a) = 0 := by
      dsimp [g, μ, sectionMean]
      have hsp : ∀ a, a < m i → p i a * (f (updateWord x i a) - sumRange (m i) (fun b => p i b * f (updateWord x i b))) =
          p i a * f (updateWord x i a) - p i a * sumRange (m i) (fun b => p i b * f (updateWord x i b)) :=
        fun a _ => by grind
      rw [sumRange_congr hsp, sumRange_sub, sumRange_mul_right, hp1 i]; grind
    have hΦ_eq : sumRange (m i) (fun a => p i a * Φ i (updateWord x i a)) =
        sumFin (fun a : Fin (m i) => p i a.val * (if g a.val ≤ 0 then M - g a.val else g a.val + ml)) := by
      rw [← sumRange_eq_sumFin (m i) (fun a => p i a * (if g a ≤ 0 then M - g a else g a + ml))]
      have haMax_inv : ∀ a, aMax (updateWord x i a) i = aMax x i := by
        intro a; dsimp [aMax]
        have heq : (fun b => f (updateWord (updateWord x i a) i b)) = (fun b => f (updateWord x i b)) := by
          funext b; rw [updateWord_idem]
        rw [heq]
      have haMin_inv : ∀ a, aMin (updateWord x i a) i = aMin x i := by
        intro a; dsimp [aMin]
        have heq : (fun b => f (updateWord (updateWord x i a) i b)) = (fun b => f (updateWord x i b)) := by
          funext b; rw [updateWord_idem]
        rw [heq]
      refine sumRange_congr (fun a _ => ?_)
      congr 1
      dsimp [Φ, inPlus]
      have hsm : sectionMean m p f i (updateWord x i a) = μ := sectionMean_update m p f i x a
      rw [haMax_inv, haMin_inv, updateWord_idem, updateWord_idem]
      by_cases hga : g a ≤ 0
      · have hfx : f (updateWord x i a) ≤ sectionMean m p f i (updateWord x i a) := by
          rw [hsm]; dsimp [g] at hga; grind
        simp only [hga, hfx, decide_true, ↓reduceIte]; dsimp [M, g, μ]; grind
      · have hfx : ¬ f (updateWord x i a) ≤ sectionMean m p f i (updateWord x i a) := by
          rw [hsm]; dsimp [g] at hga; grind
        simp only [hga, hfx, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp [ml, g, μ]; grind
    have hpop := integrated_popoviciu_span (fun a : Fin (m i) => p i a.val) (fun a : Fin (m i) => g a.val)
      (fun a => hp i a.val a.isLt) (by rw [← sumRange_eq_sumFin (m i) (p i)]; exact hp1 i)
      (by rw [← sumRange_eq_sumFin (m i) (fun a => p i a * g a)]; exact hg_zero) M ml
      (fun a => hmax_ge a.val a.isLt) (fun a => hmin_ge a.val a.isLt)
    have hvar_eq : sectionVar m p f i x = sumFin (fun a : Fin (m i) => p i a.val * (g a.val * g a.val)) := by
      rw [← sumRange_eq_sumFin (m i) (fun a => p i a * (g a * g a))]; rfl
    have hrhs_nn : 0 ≤ sumFin (fun a : Fin (m i) => p i a.val * (if g a.val ≤ 0 then M - g a.val else g a.val + ml)) := by
      refine sumFin_nonneg (fun a => Rat.mul_nonneg (hp i a.val a.isLt) ?_)
      have h1 := hmax_ge a.val a.isLt
      have h2 := hmin_ge a.val a.isLt
      split <;> grind
    rw [hΦ_eq]
    have ⟨hs0, hs2⟩ := hsLo i x hx
    rw [hvar_eq] at hs2
    refine sq_le_sq_of_nonneg (by grind) hrhs_nn (by grind)
  -- Sum over `i : Fin d`!
  have hsum2 : 2 * sumFin (fun i => sumBox m (fun x => nativeMass p x * sLo i x)) ≤
      sumFin (fun i => sumBox m (fun x => nativeMass p x * Φ i x)) := by
    rw [← sumFin_mul_left]
    exact sumFin_le_sumFin hcoord_2sLo
  grind

/-! # Part IV: Unified Star-Forest Sign-Averaging & Unrestricted (`4 B`) / Binary (`3√3/2 B`) Owner Covers -/

/-- **UNIFIED STAR-FOREST SIGN-AVERAGING IDENTITY (`≤ 4 B` for ANY star-forest & ANY alphabets!):**
    Proves BOTH the unrestricted matching cover (`∑_{e ∈ M} Δ_max(e) ≤ 4 B`) AND the binary
    directed rooted-forest decomposition (`∑_{e ∈ F_0 ⊔ F_1} |Δ(e)| ≤ 8 B`) from one theorem! -/
theorem star_forest_delta_sum_le_four_B {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B : Q}
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (isHub active : Fin d → Bool) (myHub : Fin d → Fin d)
    (hvalid : ∀ v, active v = true → isHub v = false ∧ isHub (myHub v) = true)
    (val0 val1 : Fin d → Nat) (hval0 : ∀ v, val0 v < m v) (hval1 : ∀ v, val1 v < m v)
    (sgn : Fin d → Bool) :
    sumFin (fun v => if active v then
      let Δ := h.g2 (myHub v) v (val1 (myHub v)) (val1 v) -
               h.g2 (myHub v) v (val1 (myHub v)) (val0 v) -
               h.g2 (myHub v) v (val0 (myHub v)) (val1 v) +
               h.g2 (myHub v) v (val0 (myHub v)) (val0 v)
      if sgn v then Δ else -Δ else 0) ≤ 4 * B := by
  let unif : Fin d → Q := fun _ => 1 / 2
  have hunif : ∀ i, 0 ≤ unif i ∧ unif i ≤ 1 := fun _ => by dsimp [unif]; grind
  let word (η : Bool) (ε : Fin d → Bool) (v : Fin d) : Nat :=
    if isHub v then (if ε v then val1 v else val0 v)
    else if active v then (if (ε (myHub v) == (η == sgn v)) then val1 v else val0 v)
    else val0 v
  have hword_box : ∀ η ε, InBox m (word η ε) := by
    intro η ε v; dsimp [word]
    cases isHub v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases active v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hval0 v
      · simp only [↓reduceIte]; split
        · exact hval1 v
        · exact hval0 v
    · simp only [↓reduceIte]; split
      · exact hval1 v
      · exact hval0 v
  let Ediff : Q := sumMasks (fun ε => maskWeight unif ε * (f (word true ε) - f (word false ε)))
  have hEdiff_le : Ediff ≤ 2 * B := by
    have h1 := sumMasks_le_sumMasks (F := fun ε => maskWeight unif ε * (f (word true ε) - f (word false ε)))
      (G := fun ε => maskWeight unif ε * (2 * B))
      (fun ε => Rat.mul_le_mul_of_nonneg_left
        (by have hT := hfB _ (hword_box true ε); have hF := hfB _ (hword_box false ε); grind)
        (maskWeight_nonneg unif hunif ε))
    rw [sumMasks_mul_right, sumMasks_maskWeight] at h1
    dsimp [Ediff]; grind
  -- Expand `f (word true ε) - f (word false ε)` via `h.expand`
  have hEdiff_exp : Ediff =
      sumFin (fun u => sumMasks (fun ε => maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u)))) +
      (1 / 2 : Q) * sumFin (fun u => sumFin (fun v =>
        sumMasks (fun ε => maskWeight unif ε *
          (h.g2 u v (word true ε u) (word true ε v) - h.g2 u v (word false ε u) (word false ε v))))) := by
    dsimp [Ediff]
    have hpt : ∀ ε, maskWeight unif ε * (f (word true ε) - f (word false ε)) =
        sumFin (fun u => maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u))) +
        (1 / 2 : Q) * sumFin (fun u => sumFin (fun v => maskWeight unif ε *
          (h.g2 u v (word true ε u) (word true ε v) - h.g2 u v (word false ε u) (word false ε v)))) := by
      intro ε
      rw [h.expand _ (hword_box true ε), h.expand _ (hword_box false ε)]
      have h1 : sumFin (fun u => h.g1 u (word true ε u)) - sumFin (fun u => h.g1 u (word false ε u)) =
          sumFin (fun u => h.g1 u (word true ε u) - h.g1 u (word false ε u)) := (sumFin_sub _ _).symm
      have h2 : sumFin (fun u => sumFin (fun v => h.g2 u v (word true ε u) (word true ε v))) -
          sumFin (fun u => sumFin (fun v => h.g2 u v (word false ε u) (word false ε v))) =
          sumFin (fun u => sumFin (fun v => h.g2 u v (word true ε u) (word true ε v) -
            h.g2 u v (word false ε u) (word false ε v))) := by
        rw [← sumFin_sub]; exact sumFin_congr (fun u => (sumFin_sub _ _).symm)
      have hm1 : maskWeight unif ε * sumFin (fun u => h.g1 u (word true ε u) - h.g1 u (word false ε u)) =
          sumFin (fun u => maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u))) :=
        (sumFin_mul_left _ _).symm
      have hm2 : maskWeight unif ε * sumFin (fun u => sumFin (fun v =>
            h.g2 u v (word true ε u) (word true ε v) - h.g2 u v (word false ε u) (word false ε v))) =
          sumFin (fun u => sumFin (fun v => maskWeight unif ε *
            (h.g2 u v (word true ε u) (word true ε v) - h.g2 u v (word false ε u) (word false ε v)))) := by
        rw [← sumFin_mul_left]; exact sumFin_congr (fun u => (sumFin_mul_left _ _).symm)
      grind
    rw [sumMasks_congr hpt, sumMasks_add, sumMasks_mul_left, sumMasks_comm_fin, sumMasks_comm_fin]
    congr 2
    exact sumFin_congr (fun u => sumMasks_comm_fin _)
  -- All linear terms vanish identically
  have hlin_zero : ∀ u : Fin d,
      sumMasks (fun ε => maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u))) = 0 := by
    intro u
    cases hu : isHub u
    · cases ha : active u
      · have hz : ∀ ε, maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u)) = 0 := by
          intro ε; dsimp [word]; rw [hu, ha]; grind
        rw [sumMasks_congr hz, sumMasks_zero]
      · have hsplit : ∀ ε, maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u)) =
            maskWeight unif ε * (if ε (myHub u) then
              (if sgn u then h.g1 u (val1 u) else h.g1 u (val0 u)) else
              (if sgn u then h.g1 u (val0 u) else h.g1 u (val1 u))) -
            maskWeight unif ε * (if ε (myHub u) then
              (if sgn u then h.g1 u (val0 u) else h.g1 u (val1 u)) else
              (if sgn u then h.g1 u (val1 u) else h.g1 u (val0 u))) := by
          intro ε; dsimp [word]; rw [hu, ha]
          cases ε (myHub u) <;> cases sgn u <;> simp <;> grind
        rw [sumMasks_congr hsplit, sumMasks_sub, sumMasks_maskWeight_single, sumMasks_maskWeight_single]
        dsimp [unif]; grind
    · have hz : ∀ ε, maskWeight unif ε * (h.g1 u (word true ε u) - h.g1 u (word false ε u)) = 0 := by
        intro ε; dsimp [word]; rw [hu]; grind
      rw [sumMasks_congr hz, sumMasks_zero]
  -- Exact quadratic pair evaluation
  let signedΔ (v : Fin d) : Q :=
    let Δ := h.g2 (myHub v) v (val1 (myHub v)) (val1 v) -
             h.g2 (myHub v) v (val1 (myHub v)) (val0 v) -
             h.g2 (myHub v) v (val0 (myHub v)) (val1 v) +
             h.g2 (myHub v) v (val0 (myHub v)) (val0 v)
    if sgn v then Δ else -Δ
  -- Helper: single-bit difference vanishes for identically-permuted pairs
  have hsingle_pair_zero : ∀ (k : Fin d) (A B : Q),
      sumMasks (fun ε => maskWeight unif ε * ((if ε k then A else B) - (if ε k then B else A))) = 0 := by
    intro k A B
    have hsp : ∀ ε, maskWeight unif ε * ((if ε k then A else B) - (if ε k then B else A)) =
        maskWeight unif ε * (if ε k then A else B) - maskWeight unif ε * (if ε k then B else A) :=
      fun ε => by grind
    rw [sumMasks_congr hsp, sumMasks_sub, sumMasks_maskWeight_single, sumMasks_maskWeight_single]
    dsimp [unif]; grind
  -- Helper: two-distinct-bit expectation is invariant under flipping bit `b2`
  have hpair_flip_zero : ∀ {k1 k2 : Fin d} (_ : k1 ≠ k2) (a00 a01 a10 a11 : Q),
      sumMasks (fun ε => maskWeight unif ε *
        ((if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
         (if ε k1 then (if ε k2 then a10 else a11) else (if ε k2 then a00 else a01)))) = 0 := by
    intro k1 k2 hne a00 a01 a10 a11
    have hsp : ∀ ε, maskWeight unif ε *
        ((if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
         (if ε k1 then (if ε k2 then a10 else a11) else (if ε k2 then a00 else a01))) =
        maskWeight unif ε * (if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
        maskWeight unif ε * (if ε k1 then (if ε k2 then a10 else a11) else (if ε k2 then a00 else a01)) :=
      fun ε => by grind
    rw [sumMasks_congr hsp, sumMasks_sub, sumMasks_maskWeight_pair unif hne, sumMasks_maskWeight_pair unif hne]
    dsimp [unif]; grind
  have hpair_both_flip_zero : ∀ {k1 k2 : Fin d} (_ : k1 ≠ k2) (a00 a01 a10 a11 : Q),
      sumMasks (fun ε => maskWeight unif ε *
        ((if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
         (if ε k1 then (if ε k2 then a00 else a01) else (if ε k2 then a10 else a11)))) = 0 := by
    intro k1 k2 hne a00 a01 a10 a11
    have hsp : ∀ ε, maskWeight unif ε *
        ((if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
         (if ε k1 then (if ε k2 then a00 else a01) else (if ε k2 then a10 else a11))) =
        maskWeight unif ε * (if ε k1 then (if ε k2 then a11 else a10) else (if ε k2 then a01 else a00)) -
        maskWeight unif ε * (if ε k1 then (if ε k2 then a00 else a01) else (if ε k2 then a10 else a11)) :=
      fun ε => by grind
    rw [sumMasks_congr hsp, sumMasks_sub, sumMasks_maskWeight_pair unif hne, sumMasks_maskWeight_pair unif hne]
    dsimp [unif]; grind
  have hquad_eval : ∀ u v : Fin d,
      sumMasks (fun ε => maskWeight unif ε *
        (h.g2 u v (word true ε u) (word true ε v) - h.g2 u v (word false ε u) (word false ε v))) =
      (if active v && decide (myHub v = u) then signedΔ v / 2 else 0) +
      (if active u && decide (myHub u = v) then signedΔ u / 2 else 0) := by
    intro u v
    cases hu : isHub u
    · cases hv : isHub v
      · -- Neither `u` nor `v` is a hub -> neither is the other's hub (since hub of active leaf has `isHub = true`)
        have hnot1 : (active v && decide (myHub v = u)) = false := by
          cases hav : active v
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            intro heq; have h1 := (hvalid v hav).2; rw [heq, hu] at h1; exact Bool.noConfusion h1
        have hnot2 : (active u && decide (myHub u = v)) = false := by
          cases hau : active u
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            intro heq; have h1 := (hvalid u hau).2; rw [heq, hv] at h1; exact Bool.noConfusion h1
        rw [hnot1, hnot2]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hau : active u
        · cases hav : active v
          · have hz : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) = 0 := by
              intro ε; dsimp [word]; rw [hu, hv, hau, hav]; grind
            rw [sumMasks_congr hz, sumMasks_zero]; grind
          · -- `u` inactive, `v` active: single bit `ε (myHub v)` flips
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε * ((if ε (myHub v) then
                  (if sgn v then h.g2 u v (val0 u) (val1 v) else h.g2 u v (val0 u) (val0 v)) else
                  (if sgn v then h.g2 u v (val0 u) (val0 v) else h.g2 u v (val0 u) (val1 v))) -
                 (if ε (myHub v) then
                  (if sgn v then h.g2 u v (val0 u) (val0 v) else h.g2 u v (val0 u) (val1 v)) else
                  (if sgn v then h.g2 u v (val0 u) (val1 v) else h.g2 u v (val0 u) (val0 v)))) := by
              intro ε; dsimp [word]; rw [hu, hv, hau, hav]
              cases ε (myHub v) <;> cases sgn v <;> simp
            rw [sumMasks_congr hpt, hsingle_pair_zero]; grind
        · cases hav : active v
          · -- `u` active, `v` inactive: single bit `ε (myHub u)` flips
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε * ((if ε (myHub u) then
                  (if sgn u then h.g2 u v (val1 u) (val0 v) else h.g2 u v (val0 u) (val0 v)) else
                  (if sgn u then h.g2 u v (val0 u) (val0 v) else h.g2 u v (val1 u) (val0 v))) -
                 (if ε (myHub u) then
                  (if sgn u then h.g2 u v (val0 u) (val0 v) else h.g2 u v (val1 u) (val0 v)) else
                  (if sgn u then h.g2 u v (val1 u) (val0 v) else h.g2 u v (val0 u) (val0 v)))) := by
              intro ε; dsimp [word]; rw [hu, hv, hau, hav]
              cases ε (myHub u) <;> cases sgn u <;> simp
            rw [sumMasks_congr hpt, hsingle_pair_zero]; grind
          · -- Both `u` and `v` active!
            by_cases hsame : myHub u = myHub v
            · -- SAME HUB: both leaves flip together under `η`, so single bit `ε (myHub u)` swaps the two states!
              have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                  h.g2 u v (word false ε u) (word false ε v)) =
                  maskWeight unif ε * ((if ε (myHub u) then
                    h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val1 v else val0 v) else
                    h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val0 v else val1 v)) -
                   (if ε (myHub u) then
                    h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val0 v else val1 v) else
                    h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val1 v else val0 v))) := by
                intro ε; dsimp [word]; rw [hu, hv, hau, hav, hsame]
                cases ε (myHub v) <;> cases sgn u <;> cases sgn v <;> simp
              rw [sumMasks_congr hpt, hsingle_pair_zero]; grind
            · -- DIFFERENT HUBS: both bits flip independently!
              have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                  h.g2 u v (word false ε u) (word false ε v)) =
                  maskWeight unif ε *
                  ((if ε (myHub u) then
                      (if ε (myHub v) then
                        h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val1 v else val0 v)
                       else h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val0 v else val1 v))
                    else
                      (if ε (myHub v) then
                        h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val1 v else val0 v)
                       else h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val0 v else val1 v))) -
                   (if ε (myHub u) then
                      (if ε (myHub v) then
                        h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val0 v else val1 v)
                       else h.g2 u v (if sgn u then val0 u else val1 u) (if sgn v then val1 v else val0 v))
                    else
                      (if ε (myHub v) then
                        h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val0 v else val1 v)
                       else h.g2 u v (if sgn u then val1 u else val0 u) (if sgn v then val1 v else val0 v)))) := by
                intro ε; dsimp [word]; rw [hu, hv, hau, hav]
                cases ε (myHub u) <;> cases ε (myHub v) <;> cases sgn u <;> cases sgn v <;> simp
              rw [sumMasks_congr hpt, hpair_both_flip_zero hsame]; grind
      · -- `u` not hub, `v` IS hub!
        have hnot1 : (active v && decide (myHub v = u)) = false := by
          cases hav : active v
          · rfl
          · have h1 := (hvalid v hav).1; rw [hv] at h1; exact Bool.noConfusion h1
        rw [hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hau : active u
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
              h.g2 u v (word false ε u) (word false ε v)) = 0 := by
            intro ε; dsimp [word]; rw [hu, hv, hau]; grind
          rw [sumMasks_congr hz, sumMasks_zero]; grind
        · by_cases hhub : myHub u = v
          · simp only [hhub, decide_true, Bool.and_self, ↓reduceIte]
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε * (if ε v then
                  h.g2 v u (val1 v) (if sgn u then val1 u else val0 u) else
                  h.g2 v u (val0 v) (if sgn u then val0 u else val1 u)) -
                maskWeight unif ε * (if ε v then
                  h.g2 v u (val1 v) (if sgn u then val0 u else val1 u) else
                  h.g2 v u (val0 v) (if sgn u then val1 u else val0 u)) := by
              intro ε; dsimp [word]; rw [hu, hv, hau, hhub, h.g2_symm u v, h.g2_symm u v]
              cases ε v <;> cases sgn u <;> simp <;> grind
            rw [sumMasks_congr hpt, sumMasks_sub, sumMasks_maskWeight_single, sumMasks_maskWeight_single]
            dsimp [unif, signedΔ]; rw [hhub]; cases sgn u <;> simp <;> grind
          · simp only [hhub, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε *
                ((if ε v then
                    (if ε (myHub u) then
                      h.g2 u v (if sgn u then val1 u else val0 u) (val1 v)
                     else h.g2 u v (if sgn u then val0 u else val1 u) (val1 v))
                  else
                    (if ε (myHub u) then
                      h.g2 u v (if sgn u then val1 u else val0 u) (val0 v)
                     else h.g2 u v (if sgn u then val0 u else val1 u) (val0 v))) -
                 (if ε v then
                    (if ε (myHub u) then
                      h.g2 u v (if sgn u then val0 u else val1 u) (val1 v)
                     else h.g2 u v (if sgn u then val1 u else val0 u) (val1 v))
                  else
                    (if ε (myHub u) then
                      h.g2 u v (if sgn u then val0 u else val1 u) (val0 v)
                     else h.g2 u v (if sgn u then val1 u else val0 u) (val0 v)))) := by
              intro ε; dsimp [word]; rw [hu, hv, hau]
              cases ε v <;> cases ε (myHub u) <;> cases sgn u <;> simp
            rw [sumMasks_congr hpt, hpair_flip_zero (Ne.symm hhub)]; grind
    · -- `u` IS hub!
      have hnot2 : (active u && decide (myHub u = v)) = false := by
        cases hau : active u
        · rfl
        · have h1 := (hvalid u hau).1; rw [hu] at h1; exact Bool.noConfusion h1
      rw [hnot2]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : isHub v
      · cases hav : active v
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
              h.g2 u v (word false ε u) (word false ε v)) = 0 := by
            intro ε; dsimp [word]; rw [hu, hv, hav]; grind
          rw [sumMasks_congr hz, sumMasks_zero]; grind
        · by_cases hhub : myHub v = u
          · simp only [hhub, decide_true, Bool.and_self, ↓reduceIte]
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε * (if ε u then
                  h.g2 u v (val1 u) (if sgn v then val1 v else val0 v) else
                  h.g2 u v (val0 u) (if sgn v then val0 v else val1 v)) -
                maskWeight unif ε * (if ε u then
                  h.g2 u v (val1 u) (if sgn v then val0 v else val1 v) else
                  h.g2 u v (val0 u) (if sgn v then val1 v else val0 v)) := by
              intro ε; dsimp [word]; rw [hu, hv, hav, hhub]
              cases ε u <;> cases sgn v <;> simp <;> grind
            rw [sumMasks_congr hpt, sumMasks_sub, sumMasks_maskWeight_single, sumMasks_maskWeight_single]
            dsimp [unif, signedΔ]; rw [hhub]; cases sgn v <;> simp <;> grind
          · simp only [hhub, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hpt : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
                h.g2 u v (word false ε u) (word false ε v)) =
                maskWeight unif ε *
                ((if ε u then
                    (if ε (myHub v) then
                      h.g2 u v (val1 u) (if sgn v then val1 v else val0 v)
                     else h.g2 u v (val1 u) (if sgn v then val0 v else val1 v))
                  else
                    (if ε (myHub v) then
                      h.g2 u v (val0 u) (if sgn v then val1 v else val0 v)
                     else h.g2 u v (val0 u) (if sgn v then val0 v else val1 v))) -
                 (if ε u then
                    (if ε (myHub v) then
                      h.g2 u v (val1 u) (if sgn v then val0 v else val1 v)
                     else h.g2 u v (val1 u) (if sgn v then val1 v else val0 v))
                  else
                    (if ε (myHub v) then
                      h.g2 u v (val0 u) (if sgn v then val0 v else val1 v)
                     else h.g2 u v (val0 u) (if sgn v then val1 v else val0 v)))) := by
              intro ε; dsimp [word]; rw [hu, hv, hav]
              cases ε u <;> cases ε (myHub v) <;> cases sgn v <;> simp
            rw [sumMasks_congr hpt, hpair_flip_zero (Ne.symm hhub)]; grind
      · -- Both `u` and `v` are hubs!
        have hnot1 : (active v && decide (myHub v = u)) = false := by
          cases hav : active v
          · rfl
          · have h1 := (hvalid v hav).1; rw [hv] at h1; exact Bool.noConfusion h1
        rw [hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ ε, maskWeight unif ε * (h.g2 u v (word true ε u) (word true ε v) -
            h.g2 u v (word false ε u) (word false ε v)) = 0 := by
          intro ε; dsimp [word]; rw [hu, hv]; grind
        rw [sumMasks_congr hz, sumMasks_zero]; grind
  -- Combine double sum over `(u, v)`!
  rw [sumFin_congr hlin_zero, sumFin_zero] at hEdiff_exp
  rw [sumFin_congr (fun u => sumFin_congr (fun v => hquad_eval u v))] at hEdiff_exp
  have hsum_add : sumFin (fun u => sumFin (fun v =>
      (if active v && decide (myHub v = u) then signedΔ v / 2 else 0) +
      (if active u && decide (myHub u = v) then signedΔ u / 2 else 0))) =
      sumFin (fun v => if active v then signedΔ v else 0) := by
    rw [sumFin_congr (fun u => sumFin_add _ _), sumFin_add]
    have h1 : sumFin (fun u => sumFin (fun v => if active v && decide (myHub v = u) then signedΔ v / 2 else 0)) =
        sumFin (fun v => if active v then signedΔ v / 2 else 0) := by
      rw [sumFin_comm]
      refine sumFin_congr (fun v => ?_)
      cases hav : active v
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sumFin_zero d
      · simp only [Bool.true_and, ↓reduceIte]
        have hpt : ∀ u, (if decide (myHub v = u) = true then signedΔ v / 2 else 0) =
            (if u = myHub v then signedΔ v / 2 else 0) := by
          intro u; by_cases heq : u = myHub v
          · subst heq; simp
          · have hne : myHub v ≠ u := Ne.symm heq; simp [heq, hne]
        rw [sumFin_congr hpt, sumFin_single]
    have h2 : sumFin (fun u => sumFin (fun v => if active u && decide (myHub u = v) then signedΔ u / 2 else 0)) =
        sumFin (fun u => if active u then signedΔ u / 2 else 0) := by
      refine sumFin_congr (fun u => ?_)
      cases hau : active u
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sumFin_zero d
      · simp only [Bool.true_and, ↓reduceIte]
        have hpt : ∀ v, (if decide (myHub u = v) = true then signedΔ u / 2 else 0) =
            (if v = myHub u then signedΔ u / 2 else 0) := by
          intro v; by_cases heq : v = myHub u
          · subst heq; simp
          · have hne : myHub u ≠ v := Ne.symm heq; simp [heq, hne]
        rw [sumFin_congr hpt, sumFin_single]
    rw [h1, h2, ← sumFin_add]
    exact sumFin_congr (fun v => by cases active v <;> simp <;> grind)
  rw [hsum_add] at hEdiff_exp
  dsimp [signedΔ] at hEdiff_exp
  grind

/-! ### Part IV-A: Counting, Finite Maxima, & Unrestricted Greedy-Matching Owner Cover (`∑ c_i ≤ 4 B`) -/

def countFin : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | _ + 1, P => countFin (fun i => P i.castSucc) + (if P (Fin.last _) then 1 else 0)

theorem countFin_le_dim {d : Nat} (P : Fin d → Bool) : countFin P ≤ d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countFin]
    have h1 := ih (fun i => P i.castSucc)
    cases P (Fin.last k) <;> simp <;> omega

theorem countFin_le_of_subset {d : Nat} {A B : Fin d → Bool}
    (hAB : ∀ j, A j = true → B j = true) : countFin A ≤ countFin B := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ r ihr =>
    simp only [countFin]
    have h1 := ihr (fun j => hAB j.castSucc)
    cases hAl : A (Fin.last r)
    · cases B (Fin.last r) <;> simp <;> omega
    · rw [hAB (Fin.last r) hAl]; simp; omega

theorem countFin_lt_of_subset {d : Nat} {P Q : Fin d → Bool}
    (hsub : ∀ i, P i = true → Q i = true)
    {i₀ : Fin d} (hP : P i₀ = false) (hQ : Q i₀ = true) :
    countFin P < countFin Q := by
  induction d with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    simp only [countFin]
    have hle_last : (if P (Fin.last k) then 1 else 0) ≤ (if Q (Fin.last k) then 1 else 0) := by
      cases hPl : P (Fin.last k)
      · cases Q (Fin.last k) <;> simp
      · rw [hsub (Fin.last k) hPl]; simp
    by_cases hi : i₀ = Fin.last k
    · subst hi
      rw [hP, hQ]
      have h1 := countFin_le_of_subset (A := fun j : Fin k => P j.castSucc) (B := fun j : Fin k => Q j.castSucc)
        (fun j hj => hsub j.castSucc hj)
      simp; omega
    · have hlt : i₀.val < k := by have := i₀.isLt; have : i₀.val ≠ k := fun hv => hi (Fin.ext hv); omega
      let j₀ : Fin k := ⟨i₀.val, hlt⟩
      have hjeq : j₀.castSucc = i₀ := Fin.ext rfl
      have h1 := ih (P := fun j => P j.castSucc) (Q := fun j => Q j.castSucc)
        (fun j hj => hsub j.castSucc hj) (i₀ := j₀) (by rw [hjeq]; exact hP) (by rw [hjeq]; exact hQ)
      omega

theorem exists_max_fin_pred {d : Nat} (P : Fin d → Bool) (val : Fin d → Q)
    (hne : ∃ i, P i = true) :
    ∃ iStar, P iStar = true ∧ ∀ i, P i = true → val i ≤ val iStar := by
  induction d with
  | zero => obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
  | succ k ih =>
    by_cases hex : ∃ j : Fin k, P j.castSucc = true
    · obtain ⟨jStar, hjP, hjmax⟩ := ih (fun j => P j.castSucc) (fun j => val j.castSucc) hex
      by_cases hlast : P (Fin.last k) = true
      · rcases (@Rat.le_total (val jStar.castSucc) (val (Fin.last k))) with hle | hle
        · refine ⟨Fin.last k, hlast, fun i hi => ?_⟩
          by_cases hil : i = Fin.last k
          · subst hil; exact Rat.le_refl
          · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hil (Fin.ext hv); omega
            have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
            rw [heq]; exact Rat.le_trans (hjmax ⟨i.val, hlt⟩ (by rw [← heq]; exact hi)) hle
        · refine ⟨jStar.castSucc, hjP, fun i hi => ?_⟩
          by_cases hil : i = Fin.last k
          · subst hil; exact hle
          · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hil (Fin.ext hv); omega
            have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
            rw [heq]; exact hjmax ⟨i.val, hlt⟩ (by rw [← heq]; exact hi)
      · refine ⟨jStar.castSucc, hjP, fun i hi => ?_⟩
        by_cases hil : i = Fin.last k
        · subst hil; exact absurd hi hlast
        · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hil (Fin.ext hv); omega
          have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
          rw [heq]; exact hjmax ⟨i.val, hlt⟩ (by rw [← heq]; exact hi)
    · obtain ⟨i₀, hi₀⟩ := hne
      have hlast : P (Fin.last k) = true := by
        by_cases hil : i₀ = Fin.last k
        · rw [← hil]; exact hi₀
        · have hlt : i₀.val < k := by have := i₀.isLt; have : i₀.val ≠ k := fun hv => hil (Fin.ext hv); omega
          have heq : i₀ = (⟨i₀.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
          exact absurd ⟨⟨i₀.val, hlt⟩, by rw [← heq]; exact hi₀⟩ hex
      refine ⟨Fin.last k, hlast, fun i hi => ?_⟩
      by_cases hil : i = Fin.last k
      · subst hil; exact Rat.le_refl
      · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hv => hil (Fin.ext hv); omega
        have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        exact absurd ⟨⟨i.val, hlt⟩, by rw [← heq]; exact hi⟩ hex

/-- Exact greedy maximum-weight matching owner cover on any symmetric nonneg edge weight matrix `w`. -/
theorem greedy_matching_owner_cover {d : Nat} (w : Fin d → Fin d → Q)
    (hw0 : ∀ i j, 0 ≤ w i j) (_hwsym : ∀ i j, w i j = w j i) (alive : Fin d → Bool) :
    ∃ (own : Fin d → Fin d → Bool) (c : Fin d → Q)
      (isHub active : Fin d → Bool) (myHub : Fin d → Fin d),
      (∀ i, 0 ≤ c i) ∧
      (∀ i, alive i = false → c i = 0 ∧ isHub i = false ∧ active i = false) ∧
      (∀ i j, alive i = true → alive j = true → i ≠ j → own i j = true ∨ own j i = true) ∧
      (∀ i j, own i j = true → own j i = false ∧ i ≠ j ∧ alive i = true ∧ alive j = true ∧ w i j ≤ c i) ∧
      (∀ v, active v = true → isHub v = false ∧ isHub (myHub v) = true ∧ alive v = true ∧ alive (myHub v) = true) ∧
      (∀ u v, active u = true → active v = true → myHub u = myHub v → u = v) ∧
      sumFin c = 2 * sumFin (fun v => if active v then w (myHub v) v else 0) := by
  -- Strong induction on `n = countFin alive`
  suffices hmain : ∀ n (al : Fin d → Bool), countFin al ≤ n →
      ∃ (own : Fin d → Fin d → Bool) (c : Fin d → Q)
        (isHub active : Fin d → Bool) (myHub : Fin d → Fin d),
        (∀ i, 0 ≤ c i) ∧
        (∀ i, al i = false → c i = 0 ∧ isHub i = false ∧ active i = false) ∧
        (∀ i j, al i = true → al j = true → i ≠ j → own i j = true ∨ own j i = true) ∧
        (∀ i j, own i j = true → own j i = false ∧ i ≠ j ∧ al i = true ∧ al j = true ∧ w i j ≤ c i) ∧
        (∀ v, active v = true → isHub v = false ∧ isHub (myHub v) = true ∧ al v = true ∧ al (myHub v) = true) ∧
        (∀ u v, active u = true → active v = true → myHub u = myHub v → u = v) ∧
        sumFin c = 2 * sumFin (fun v => if active v then w (myHub v) v else 0) by
    exact hmain (countFin alive) alive (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro al hal
    have hno : ∀ i, al i = false := by
      intro i
      cases hai : al i
      · rfl
      · exfalso
        have hlt := countFin_lt_of_subset (P := fun _ => false) (Q := al)
          (fun _ h => Bool.noConfusion h) (i₀ := i) rfl hai
        omega
    refine ⟨fun _ _ => false, fun _ => 0, fun _ => false, fun _ => false, fun i => i,
      fun _ => Rat.le_refl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun i _ hi => by rw [hno i] at hi; exact Bool.noConfusion hi,
      fun _ _ h => Bool.noConfusion h,
      fun _ h => Bool.noConfusion h,
      fun _ _ h => Bool.noConfusion h, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, sumFin_zero]; grind
  | succ r ih =>
    intro al hal
    by_cases hpair : ∃ u v : Fin d, al u = true ∧ al v = true ∧ u ≠ v
    · -- Find a pair `(u*, v*)` of distinct alive vertices maximizing `w u v`
      let hasNbr (u : Fin d) : Bool := al u && decide (∃ v : Fin d, al v = true ∧ v ≠ u)
      have hexU : ∃ u, hasNbr u = true := by
        obtain ⟨u, v, hu, hv, huv⟩ := hpair
        exact ⟨u, by dsimp [hasNbr]; rw [hu]; simp; exact ⟨v, hv, Ne.symm huv⟩⟩
      let bestNbrVal (u : Fin d) : Q :=
        if h : ∃ v : Fin d, al v = true ∧ v ≠ u then
          let P : Fin d → Bool := fun v => al v && decide (v ≠ u)
          let hex : ∃ v, P v = true := by
            obtain ⟨v, hv, hvu⟩ := h; exact ⟨v, by dsimp [P]; rw [hv]; simp [hvu]⟩
          w u (Classical.choose (exists_max_fin_pred P (w u) hex))
        else 0
      obtain ⟨uStar, huNbr, huMax⟩ := exists_max_fin_pred hasNbr bestNbrVal hexU
      have huAl : al uStar = true := by
        dsimp [hasNbr] at huNbr; cases h1 : al uStar <;> simp [h1] at huNbr; rfl
      have hexV : ∃ v : Fin d, (al v && decide (v ≠ uStar)) = true := by
        dsimp [hasNbr] at huNbr; rw [huAl] at huNbr; simp at huNbr
        obtain ⟨v, hv, hvu⟩ := huNbr; exact ⟨v, by rw [hv]; simp [hvu]⟩
      obtain ⟨vStar, hvP, hvMax⟩ := exists_max_fin_pred (fun v => al v && decide (v ≠ uStar)) (w uStar) hexV
      have hvAl : al vStar = true := by cases h1 : al vStar <;> simp [h1] at hvP; rfl
      have huv_ne : uStar ≠ vStar := by
        rw [hvAl] at hvP; simp at hvP; exact Ne.symm hvP
      have hmax_all : ∀ i j : Fin d, al i = true → al j = true → i ≠ j → w i j ≤ w uStar vStar := by
        intro i j hi hj hij
        have hiNbr : hasNbr i = true := by
          dsimp [hasNbr]; rw [hi]; simp; exact ⟨j, hj, Ne.symm hij⟩
        have h1 : bestNbrVal i ≤ bestNbrVal uStar := huMax i hiNbr
        have h2 : w i j ≤ bestNbrVal i := by
          dsimp [bestNbrVal]
          have hex : ∃ v : Fin d, al v = true ∧ v ≠ i := ⟨j, hj, Ne.symm hij⟩
          simp only [hex, ↓reduceDIte]
          have hspec := Classical.choose_spec (exists_max_fin_pred (fun v => al v && decide (v ≠ i)) (w i)
            ⟨j, by rw [hj]; simp [Ne.symm hij]⟩)
          exact hspec.2 j (by rw [hj]; simp [Ne.symm hij])
        have h3 : bestNbrVal uStar ≤ w uStar vStar := by
          dsimp [bestNbrVal]
          have hex : ∃ v : Fin d, al v = true ∧ v ≠ uStar := ⟨vStar, hvAl, Ne.symm huv_ne⟩
          simp only [hex, ↓reduceDIte]
          have hspec := Classical.choose_spec (exists_max_fin_pred (fun v => al v && decide (v ≠ uStar)) (w uStar)
            ⟨vStar, by rw [hvAl]; simp [Ne.symm huv_ne]⟩)
          exact hvMax _ hspec.1
        exact Rat.le_trans h2 (Rat.le_trans h1 h3)
      -- Remove `uStar` and `vStar` from `al`
      let al' : Fin d → Bool := fun k => al k && decide (k ≠ uStar) && decide (k ≠ vStar)
      have hsub : ∀ k, al' k = true → al k = true := by
        intro k hk; dsimp [al'] at hk; cases h1 : al k <;> simp [h1] at hk; rfl
      have hcnt_lt : countFin al' < countFin al :=
        countFin_lt_of_subset hsub (i₀ := uStar) (by dsimp [al']; simp) huAl
      obtain ⟨own', c', isHub', active', myHub', hc'0, hc'dead, hown'cov, hown'ok, hact'ok, hmatch', hsum'⟩ :=
        ih al' (by omega)
      have hu'_dead : al' uStar = false := by dsimp [al']; simp
      have hv'_dead : al' vStar = false := by dsimp [al']; simp
      -- Extend to `al`!
      let own (i j : Fin d) : Bool :=
        if i = uStar ∧ j = vStar then true
        else if i = uStar ∧ al' j = true then true
        else if i = vStar ∧ al' j = true then true
        else if al' i = true ∧ al' j = true then own' i j
        else false
      let c (k : Fin d) : Q := if k = uStar ∨ k = vStar then w uStar vStar else c' k
      let isHub (k : Fin d) : Bool := if k = uStar then true else isHub' k
      let active (k : Fin d) : Bool := if k = vStar then true else active' k
      let myHub (k : Fin d) : Fin d := if k = vStar then uStar else myHub' k
      refine ⟨own, c, isHub, active, myHub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; dsimp [c]; split
        · exact hw0 uStar vStar
        · exact hc'0 k
      · intro k hk
        have hku : k ≠ uStar := fun h => by rw [h, huAl] at hk; exact Bool.noConfusion hk
        have hkv : k ≠ vStar := fun h => by rw [h, hvAl] at hk; exact Bool.noConfusion hk
        have hkal' : al' k = false := by dsimp [al']; rw [hk]; rfl
        have ⟨hc0, hh0, ha0⟩ := hc'dead k hkal'
        dsimp [c, isHub, active]; simp [hku, hkv, hc0, hh0, ha0]
      · intro i j hi hj hij
        by_cases hiu : i = uStar
        · subst hiu
          by_cases hjv : j = vStar
          · subst hjv; left; dsimp [own]; simp
          · left; dsimp [own, al']; simp [hj, Ne.symm hij, hjv]
        · by_cases hju : j = uStar
          · subst hju
            by_cases hiv : i = vStar
            · subst hiv; right; dsimp [own]; simp
            · right; dsimp [own, al']; simp [hi, hij, hiv]
          · by_cases hiv : i = vStar
            · subst hiv; left; dsimp [own, al']; simp [huv_ne.symm, hj, hju, Ne.symm hij]
            · by_cases hjv : j = vStar
              · subst hjv; right; dsimp [own, al']; simp [huv_ne.symm, hi, hiu, hij]
              · have hai' : al' i = true := by dsimp [al']; simp [hi, hiu, hiv]
                have haj' : al' j = true := by dsimp [al']; simp [hj, hju, hjv]
                have hcov := hown'cov i j hai' haj' hij
                dsimp [own]; simp [hiu, hju, hiv, hjv, hai', haj']; exact hcov
      · intro i j hij
        dsimp [own] at hij
        by_cases h1 : i = uStar ∧ j = vStar
        · obtain ⟨hiu, hjv⟩ := h1
          rw [hiu, hjv]
          refine ⟨by dsimp [own]; simp [huv_ne.symm, hu'_dead, hv'_dead], huv_ne, huAl, hvAl, ?_⟩
          dsimp [c]; simp
        · by_cases h2 : i = uStar ∧ al' j = true
          · obtain ⟨hiu, haj'⟩ := h2
            rw [hiu]
            have hju : j ≠ uStar := fun h => by rw [h, hu'_dead] at haj'; exact Bool.noConfusion haj'
            have hjv : j ≠ vStar := fun h => by rw [h, hv'_dead] at haj'; exact Bool.noConfusion haj'
            refine ⟨by dsimp [own]; simp [hju, hjv, hu'_dead], Ne.symm hju, huAl, hsub j haj', ?_⟩
            dsimp [c]; simp; exact hmax_all uStar j huAl (hsub j haj') (Ne.symm hju)
          · by_cases h3 : i = vStar ∧ al' j = true
            · obtain ⟨hiv, haj'⟩ := h3
              rw [hiv]
              have hju : j ≠ uStar := fun h => by rw [h, hu'_dead] at haj'; exact Bool.noConfusion haj'
              have hjv : j ≠ vStar := fun h => by rw [h, hv'_dead] at haj'; exact Bool.noConfusion haj'
              refine ⟨by dsimp [own]; simp [hju, hjv, hv'_dead], Ne.symm hjv, hvAl, hsub j haj', ?_⟩
              dsimp [c]; simp; exact hmax_all vStar j hvAl (hsub j haj') (Ne.symm hjv)
            · simp only [h1, h2, h3, ↓reduceIte] at hij
              by_cases h4 : al' i = true ∧ al' j = true
              · simp only [h4] at hij
                obtain ⟨hai', haj'⟩ := h4
                have hiu : i ≠ uStar := fun h => by rw [h, hu'_dead] at hai'; exact Bool.noConfusion hai'
                have hiv : i ≠ vStar := fun h => by rw [h, hv'_dead] at hai'; exact Bool.noConfusion hai'
                have hju : j ≠ uStar := fun h => by rw [h, hu'_dead] at haj'; exact Bool.noConfusion haj'
                have hjv : j ≠ vStar := fun h => by rw [h, hv'_dead] at haj'; exact Bool.noConfusion haj'
                have ⟨ho1, ho2, _, _, ho5⟩ := hown'ok i j hij
                refine ⟨by dsimp [own]; simp [hju, hjv, hai', haj', ho1], ho2, hsub i hai', hsub j haj', ?_⟩
                dsimp [c]; simp [hiu, hiv]; exact ho5
              · simp only [h4] at hij; exact Bool.noConfusion hij
      · intro v hv
        by_cases hvv : v = vStar
        · rw [hvv]
          have ⟨_, hh'v, _⟩ := hc'dead vStar hv'_dead
          dsimp [isHub, myHub]; simp [huv_ne.symm, hh'v, hvAl, huAl]
        · dsimp [active] at hv; simp [hvv] at hv
          have ⟨h1, h2, h3, h4⟩ := hact'ok v hv
          have hvu : v ≠ uStar := fun h => by rw [h, hu'_dead] at h3; exact Bool.noConfusion h3
          dsimp [isHub, myHub]; simp [hvv, hvu, h1, hsub v h3, hsub _ h4, h2]
      · intro u v hu hv heq
        by_cases huv1 : u = vStar
        · by_cases hvv1 : v = vStar
          · rw [huv1, hvv1]
          · exfalso
            dsimp [active] at hv; simp [hvv1] at hv
            dsimp [myHub] at heq; simp [huv1, hvv1] at heq
            have ⟨_, _, _, h4⟩ := hact'ok v hv
            rw [← heq, hu'_dead] at h4; exact Bool.noConfusion h4
        · by_cases hvv1 : v = vStar
          · exfalso
            dsimp [active] at hu; simp [huv1] at hu
            dsimp [myHub] at heq; simp [huv1, hvv1] at heq
            have ⟨_, _, _, h4⟩ := hact'ok u hu
            rw [heq, hu'_dead] at h4; exact Bool.noConfusion h4
          · dsimp [active] at hu hv; simp [huv1, hvv1] at hu hv
            dsimp [myHub] at heq; simp [huv1, hvv1] at heq
            exact hmatch' u v hu hv heq
      · -- Sum identity: `sumFin c = sumFin c' + 2 * w uStar vStar = 2 * sumFin active`
        have hc_eq : sumFin c = sumFin c' + 2 * w uStar vStar := by
          have ⟨hc'u, _, _⟩ := hc'dead uStar hu'_dead
          have ⟨hc'v, _, _⟩ := hc'dead vStar hv'_dead
          have hpt : ∀ k : Fin d, c k = c' k + (if k = uStar then w uStar vStar else 0) +
              (if k = vStar then w uStar vStar else 0) := by
            intro k; dsimp [c]
            by_cases hku : k = uStar
            · subst hku; simp [huv_ne, hc'u]; grind
            · by_cases hkv : k = vStar
              · subst hkv; simp [hku, hc'v]; grind
              · simp [hku, hkv]; grind
          rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_single, sumFin_single]; grind
        have hact_eq : sumFin (fun v => if active v then w (myHub v) v else 0) =
            sumFin (fun v => if active' v then w (myHub' v) v else 0) + w uStar vStar := by
          have ⟨_, _, ha'v⟩ := hc'dead vStar hv'_dead
          have hpt : ∀ v : Fin d, (if active v then w (myHub v) v else 0) =
              (if active' v then w (myHub' v) v else 0) + (if v = vStar then w uStar vStar else 0) := by
            intro v; dsimp [active, myHub]
            by_cases hvv : v = vStar
            · subst hvv; simp [ha'v]; grind
            · simp [hvv]; grind
          rw [sumFin_congr hpt, sumFin_add, sumFin_single]
        rw [hc_eq, hact_eq, hsum']; grind
    · -- No pair of distinct alive vertices exists -> empty matching & zero budget
      refine ⟨fun _ _ => false, fun _ => 0, fun _ => false, fun _ => false, fun i => i,
        fun _ => Rat.le_refl, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun i j hi hj hij => absurd ⟨i, j, hi, hj, hij⟩ hpair,
        fun _ _ h => Bool.noConfusion h,
        fun _ h => Bool.noConfusion h,
        fun _ _ h => Bool.noConfusion h, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, sumFin_zero]; grind

/-- Exact 4-point mixed difference `Δ_{i,j}(a, a'; b, b')` for general alphabets. -/
def delta2 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) (a a' b b' : Nat) : Q :=
  h.g2 i j a b - h.g2 i j a' b - h.g2 i j a b' + h.g2 i j a' b'

/-- Existence of the maximizing 4-tuple `(a*, a'*, b*, b'*)` for `delta2 h i j` on nonempty alphabets. -/
theorem exists_deltaMax_witness {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) :
    ∃ (a1 a0 b1 b0 : Nat), a1 < m i ∧ a0 < m i ∧ b1 < m j ∧ b0 < m j ∧
      0 ≤ delta2 h i j a1 a0 b1 b0 ∧
      ∀ a a' b b', a < m i → a' < m i → b < m j → b' < m j →
        delta2 h i j a a' b b' ≤ delta2 h i j a1 a0 b1 b0 := by
  let maxB' (a a' b : Nat) : Nat := argmaxRangeAux (fun b' => delta2 h i j a a' b b') (m j - 1)
  let maxB (a a' : Nat) : Nat := argmaxRangeAux (fun b => delta2 h i j a a' b (maxB' a a' b)) (m j - 1)
  let maxA' (a : Nat) : Nat := argmaxRangeAux (fun a' => delta2 h i j a a' (maxB a a') (maxB' a a' (maxB a a'))) (m i - 1)
  let a1 : Nat := argmaxRangeAux (fun a => delta2 h i j a (maxA' a) (maxB a (maxA' a)) (maxB' a (maxA' a) (maxB a (maxA' a)))) (m i - 1)
  let a0 := maxA' a1
  let b1 := maxB a1 a0
  let b0 := maxB' a1 a0 b1
  have hmi := hm i; have hmj := hm j
  have ha1 : a1 < m i := by
    dsimp [a1]
    have h1 := argmaxRangeAux_le (fun a => delta2 h i j a (maxA' a) (maxB a (maxA' a)) (maxB' a (maxA' a) (maxB a (maxA' a)))) (m i - 1)
    omega
  have ha0 : a0 < m i := by
    dsimp [a0, maxA']
    have h1 := argmaxRangeAux_le (fun a' => delta2 h i j a1 a' (maxB a1 a') (maxB' a1 a' (maxB a1 a'))) (m i - 1)
    omega
  have hb1 : b1 < m j := by
    dsimp [b1, maxB]
    have h1 := argmaxRangeAux_le (fun b => delta2 h i j a1 a0 b (maxB' a1 a0 b)) (m j - 1)
    omega
  have hb0 : b0 < m j := by
    dsimp [b0, maxB']
    have h1 := argmaxRangeAux_le (fun b' => delta2 h i j a1 a0 b1 b') (m j - 1)
    omega
  have hmax : ∀ a a' b b', a < m i → a' < m i → b < m j → b' < m j →
      delta2 h i j a a' b b' ≤ delta2 h i j a1 a0 b1 b0 := by
    intro a a' b b' ha ha' hb hb'
    have h1 := argmaxRangeAux_ge (fun x => delta2 h i j a a' b x) (m j - 1) b' (by omega)
    have h2 := argmaxRangeAux_ge (fun x => delta2 h i j a a' x (maxB' a a' x)) (m j - 1) b (by omega)
    have h3 := argmaxRangeAux_ge (fun x => delta2 h i j a x (maxB a x) (maxB' a x (maxB a x))) (m i - 1) a' (by omega)
    have h4 := argmaxRangeAux_ge (fun x => delta2 h i j x (maxA' x) (maxB x (maxA' x)) (maxB' x (maxA' x) (maxB x (maxA' x)))) (m i - 1) a (by omega)
    exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.le_trans h3 h4))
  have hnn : 0 ≤ delta2 h i j a1 a0 b1 b0 := by
    have h0 := hmax 0 0 0 0 hmi hmi hmj hmj
    have hz : delta2 h i j 0 0 0 0 = 0 := by unfold delta2; grind
    rw [hz] at h0; exact h0
  exact ⟨a1, a0, b1, b0, ha1, ha0, hb1, hb0, hnn, hmax⟩

private theorem exists_deltaMax_tuple {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) (i j : Fin d) :
    ∃ t : Nat × Nat × Nat × Nat,
      t.1 < m i ∧ t.2.1 < m i ∧ t.2.2.1 < m j ∧ t.2.2.2 < m j ∧
      0 ≤ delta2 h i j t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      ∀ a a' b b', a < m i → a' < m i → b < m j → b' < m j →
        delta2 h i j a a' b b' ≤ delta2 h i j t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  obtain ⟨a1, a0, b1, b0, ha1, ha0, hb1, hb0, hnn, hmax⟩ := exists_deltaMax_witness hm h i j
  exact ⟨(a1, a0, b1, b0), ha1, ha0, hb1, hb0, hnn, hmax⟩

/-- **UNRESTRICTED OWNER COVER (`∑_i c_i ≤ 4 B` for ALL finite alphabets!):**
    Assigns every unordered edge `{i, j}` to a unique owner `own i j` with budgets `c i ≥ 0`
    such that `hNormSq (g2 i j · b) ≤ c i^2` for all owned neighbors `j` and all `b < m j`,
    and `∑_i c i ≤ 4 B`. -/
theorem exists_unrestricted_owner_cover_4B {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B : Q}
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B) :
    ∃ (own : Fin d → Fin d → Bool) (c : Fin d → Q),
      (∀ i, 0 ≤ c i) ∧
      (∀ i, own i i = false) ∧
      (∀ i j, i ≠ j → own i j = true ∨ own j i = true) ∧
      (∀ i j, own i j = true → own j i = false) ∧
      (∀ i j b, own i j = true → b < m j → hNormSq m p i (fun a => h.g2 i j a b) ≤ c i * c i) ∧
      sumFin c ≤ 4 * B := by
  let wit (i j : Fin d) : Nat × Nat × Nat × Nat := Classical.choose (exists_deltaMax_tuple hm h i j)
  have hwit_spec : ∀ i j,
      (wit i j).1 < m i ∧ (wit i j).2.1 < m i ∧ (wit i j).2.2.1 < m j ∧ (wit i j).2.2.2 < m j ∧
      0 ≤ delta2 h i j (wit i j).1 (wit i j).2.1 (wit i j).2.2.1 (wit i j).2.2.2 ∧
      ∀ a a' b b', a < m i → a' < m i → b < m j → b' < m j →
        delta2 h i j a a' b b' ≤ delta2 h i j (wit i j).1 (wit i j).2.1 (wit i j).2.2.1 (wit i j).2.2.2 :=
    fun i j => Classical.choose_spec (exists_deltaMax_tuple hm h i j)
  let deltaMax (i j : Fin d) : Q :=
    delta2 h i j (wit i j).1 (wit i j).2.1 (wit i j).2.2.1 (wit i j).2.2.2
  have hdelta_spec : ∀ i j, ∃ a1 a0 b1 b0, a1 < m i ∧ a0 < m i ∧ b1 < m j ∧ b0 < m j ∧
      deltaMax i j = delta2 h i j a1 a0 b1 b0 ∧ 0 ≤ deltaMax i j ∧
      ∀ a a' b b', a < m i → a' < m i → b < m j → b' < m j → delta2 h i j a a' b b' ≤ deltaMax i j := by
    intro i j
    have hsp := hwit_spec i j
    exact ⟨(wit i j).1, (wit i j).2.1, (wit i j).2.2.1, (wit i j).2.2.2,
      hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, rfl, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  have hdelta_sym : ∀ i j, deltaMax i j = deltaMax j i := by
    intro i j
    obtain ⟨a1, a0, b1, b0, ha1, ha0, hb1, hb0, heq1, _, hmax1⟩ := hdelta_spec i j
    obtain ⟨c1, c0, d1, d0, hc1, hc0, hd1, hd0, heq2, _, hmax2⟩ := hdelta_spec j i
    have hle1 : deltaMax i j ≤ deltaMax j i := by
      rw [heq1]
      have hsym : delta2 h i j a1 a0 b1 b0 = delta2 h j i b1 b0 a1 a0 := by
        unfold delta2; rw [h.g2_symm i j a1 b1, h.g2_symm i j a0 b1, h.g2_symm i j a1 b0, h.g2_symm i j a0 b0]; grind
      rw [hsym]; exact hmax2 b1 b0 a1 a0 hb1 hb0 ha1 ha0
    have hle2 : deltaMax j i ≤ deltaMax i j := by
      rw [heq2]
      have hsym : delta2 h j i c1 c0 d1 d0 = delta2 h i j d1 d0 c1 c0 := by
        unfold delta2; rw [h.g2_symm j i c1 d1, h.g2_symm j i c0 d1, h.g2_symm j i c1 d0, h.g2_symm j i c0 d0]; grind
      rw [hsym]; exact hmax1 d1 d0 c1 c0 hd1 hd0 hc1 hc0
    exact Rat.le_antisymm hle1 hle2
  let w (i j : Fin d) : Q := (1 / 2 : Q) * deltaMax i j
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hnn, _⟩ := hdelta_spec i j; dsimp [w]; grind
  have hwsym : ∀ i j, w i j = w j i := fun i j => by dsimp [w]; rw [hdelta_sym i j]
  obtain ⟨own, c, isHub, active, myHub, hc0, _, hown_cov, hown_ok, hact_ok, hmatch, hsum_c⟩ :=
    greedy_matching_owner_cover w hw0 hwsym (fun _ => true)
  refine ⟨own, c, hc0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases h1 : own i i
    · rfl
    · exact absurd rfl (hown_ok i i h1).2.1
  · intro i j hij; exact hown_cov i j rfl rfl hij
  · intro i j hij; exact (hown_ok i j hij).1
  · -- Norm bound: `hNormSq m p i (g2 i j · b) ≤ (deltaMax i j / 2)^2 ≤ c i^2`
    intro i j b hown hb
    have hwle : w i j ≤ c i := (hown_ok i j hown).2.2.2.2
    obtain ⟨_, _, _, _, _, _, _, _, _, hnn, hmax⟩ := hdelta_spec i j
    -- By Popoviciu on `g a := h.g2 i j a b`, `4 * Var(g) ≤ (max g - min g)^2 ≤ deltaMax^2`
    let g (a : Nat) : Q := h.g2 i j a b
    let aHi := argmaxRangeAux g (m i - 1)
    let aLo := argminRangeAux g (m i - 1)
    have haHi : aHi < m i := by have := argmaxRangeAux_le g (m i - 1); have := hm i; omega
    have haLo : aLo < m i := by have := argminRangeAux_le g (m i - 1); have := hm i; omega
    have hdiff_le : g aHi - g aLo ≤ deltaMax i j := by
      have hid : g aHi - g aLo = sumRange (m j) (fun b' => p j b' * delta2 h i j aHi aLo b b') := by
        unfold delta2
        have hsp : ∀ b', b' < m j → p j b' * (h.g2 i j aHi b - h.g2 i j aLo b - h.g2 i j aHi b' + h.g2 i j aLo b') =
            p j b' * (g aHi - g aLo) - p j b' * h.g2 i j aHi b' + p j b' * h.g2 i j aLo b' := fun b' _ => by dsimp [g]; grind
        rw [sumRange_congr hsp, sumRange_add, sumRange_sub, sumRange_mul_right, hp1 j,
            h.g2_center_right i j aHi, h.g2_center_right i j aLo]; grind
      rw [hid]
      have h1 : sumRange (m j) (fun b' => p j b' * delta2 h i j aHi aLo b b') ≤
          sumRange (m j) (fun b' => p j b' * deltaMax i j) :=
        sumRange_le_sumRange (fun b' hb' => Rat.mul_le_mul_of_nonneg_left (hmax aHi aLo b b' haHi haLo hb hb') (hp j b' hb'))
      rw [sumRange_mul_right, hp1 j] at h1; grind
    -- Popoviciu variance inequality on `g` (zero mean `h.g2_center_left i j b`)
    have hvar_pop : 4 * hNormSq m p i g ≤ (g aHi - g aLo) * (g aHi - g aLo) := by
      have hmean : sumFin (fun a : Fin (m i) => p i a.val * g a.val) = 0 := by
        rw [← sumRange_eq_sumFin (m i) (fun a => p i a * g a)]; exact h.g2_center_left i j b
      have hsum1 : sumFin (fun a : Fin (m i) => p i a.val) = 1 := by
        rw [← sumRange_eq_sumFin (m i) (fun a => p i a)]; exact hp1 i
      have hpop := popoviciu_variance_rat (hm i) (fun a : Fin (m i) => p i a.val) (fun a => g a.val)
        (fun a => hp i a.val a.isLt) hsum1 (g aHi - g aLo)
        (fun a1 a2 => by
          have h1 := argmaxRangeAux_ge g (m i - 1) a1.val (by have := a1.isLt; omega)
          have h2 := argminRangeAux_ge g (m i - 1) a2.val (by have := a2.isLt; omega)
          grind)
      dsimp only at hpop
      rw [hmean] at hpop
      have hvar_eq : hNormSq m p i g = sumFin (fun a : Fin (m i) => p i a.val * ((g a.val - 0) * (g a.val - 0))) := by
        unfold hNormSq hDot; rw [sumRange_eq_sumFin]; exact sumFin_congr (fun a => by grind)
      rw [hvar_eq]; grind
    have hdiff_nn : 0 ≤ g aHi - g aLo := by
      have := argmaxRangeAux_ge g (m i - 1) aLo (by omega); grind
    have hsq1 := sq_le_sq_mono hdiff_nn hdiff_le
    have hsq2 := sq_le_sq_mono (hw0 i j) hwle
    dsimp [w] at hsq2; grind
  · -- Budget bound: `sumFin c = ∑_{active v} deltaMax (myHub v) v ≤ 4 B` via `star_forest_delta_sum_le_four_B`!
    -- Since `(isHub, active, myHub)` is a MATCHING, each hub has at most ONE active leaf,
    -- so we can assign witness pairs `(val0, val1)` to every matched edge `{u, v}` with ZERO conflict!
    let leafOf (u : Fin d) : Option (Fin d) :=
      if hex : ∃ v : Fin d, active v = true ∧ myHub v = u then some (Classical.choose hex) else none
    let val1 (k : Fin d) : Nat :=
      if active k then (wit (myHub k) k).2.2.1
      else if isHub k then
        match leafOf k with
        | some v => (wit k v).1
        | none => 0
      else 0
    let val0 (k : Fin d) : Nat :=
      if active k then (wit (myHub k) k).2.2.2
      else if isHub k then
        match leafOf k with
        | some v => (wit k v).2.1
        | none => 0
      else 0
    have hval1_lt : ∀ k, val1 k < m k := by
      intro k; dsimp [val1]
      split
      · exact (hwit_spec (myHub k) k).2.2.1
      · split
        · cases leafOf k with
          | none => exact hm k
          | some v => exact (hwit_spec k v).1
        · exact hm k
    have hval0_lt : ∀ k, val0 k < m k := by
      intro k; dsimp [val0]
      split
      · exact (hwit_spec (myHub k) k).2.2.2.1
      · split
        · cases leafOf k with
          | none => exact hm k
          | some v => exact (hwit_spec k v).2.1
        · exact hm k
    have hsf := star_forest_delta_sum_le_four_B h hfB isHub active myHub
      (fun v hv => ⟨(hact_ok v hv).1, (hact_ok v hv).2.1⟩) val0 val1 hval0_lt hval1_lt (fun _ => true)
    have hmatch_eq : sumFin (fun v => if active v then 2 * w (myHub v) v else 0) =
        sumFin (fun v => if active v then
          h.g2 (myHub v) v (val1 (myHub v)) (val1 v) -
          h.g2 (myHub v) v (val1 (myHub v)) (val0 v) -
          h.g2 (myHub v) v (val0 (myHub v)) (val1 v) +
          h.g2 (myHub v) v (val0 (myHub v)) (val0 v) else 0) := by
      refine sumFin_congr (fun v => ?_)
      cases hav : active v
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have hhub : isHub (myHub v) = true := (hact_ok v hav).2.1
        have hnotact : active (myHub v) = false := by
          cases ha : active (myHub v)
          · rfl
          · have h1 := (hact_ok (myHub v) ha).1; rw [hhub] at h1; exact Bool.noConfusion h1
        have hleaf : leafOf (myHub v) = some v := by
          dsimp [leafOf]
          have hex : ∃ v' : Fin d, active v' = true ∧ myHub v' = myHub v := ⟨v, hav, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hspec := Classical.choose_spec hex
          congr 1; exact hmatch _ v hspec.1 hav hspec.2
        have hv1u : val1 (myHub v) = (wit (myHub v) v).1 := by
          dsimp [val1]; rw [hnotact, hhub, hleaf]; rfl
        have hv0u : val0 (myHub v) = (wit (myHub v) v).2.1 := by
          dsimp [val0]; rw [hnotact, hhub, hleaf]; rfl
        have hv1v : val1 v = (wit (myHub v) v).2.2.1 := by
          dsimp [val1]; rw [hav]; rfl
        have hv0v : val0 v = (wit (myHub v) v).2.2.2 := by
          dsimp [val0]; rw [hav]; rfl
        rw [hv1u, hv0u, hv1v, hv0v]
        dsimp [w, deltaMax, delta2]; grind
    have hsum_eq : sumFin c = sumFin (fun v => if active v then 2 * w (myHub v) v else 0) := by
      rw [hsum_c, ← sumFin_mul_left]
      exact sumFin_congr (fun v => by cases active v <;> simp <;> grind)
    rw [hsum_eq, hmatch_eq]
    simpa only [↓reduceIte] using hsf

/-! ### Part IV-B: Binary Directed-Forest Owner Cover (`∑ c_i ≤ (3/2) * (1732051/1000000) * B`) -/

def forestDepthAux {d : Nat} (hasParent : Fin d → Bool) (parent : Fin d → Fin d) :
    Nat → Fin d → Nat
  | 0, _ => 0
  | fuel + 1, i => if hasParent i then 1 + forestDepthAux hasParent parent fuel (parent i) else 0

theorem forestDepthAux_stable {d : Nat} (ltQ : Fin d → Fin d → Bool)
    (hirr : ∀ i, ltQ i i = false)
    (htr : ∀ i j k, ltQ i j = true → ltQ j k = true → ltQ i k = true)
    (hasParent : Fin d → Bool) (parent : Fin d → Fin d)
    (hpar : ∀ i, hasParent i = true → ltQ i (parent i) = true) :
    ∀ fuel i, countFin (fun k => ltQ i k) ≤ fuel →
      forestDepthAux hasParent parent fuel i = forestDepthAux hasParent parent (fuel + 1) i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hle
    cases hp : hasParent i
    · simp [forestDepthAux, hp]
    · exfalso
      have hlt : countFin (fun _ : Fin d => false) < countFin (fun k => ltQ i k) :=
        countFin_lt_of_subset (fun _ h => Bool.noConfusion h) (i₀ := parent i) rfl (hpar i hp)
      omega
  | succ r ih =>
    intro i hle
    cases hp : hasParent i
    · simp [forestDepthAux, hp]
    · simp only [forestDepthAux, hp, ↓reduceIte]
      congr 1
      have hlt : countFin (fun k => ltQ (parent i) k) < countFin (fun k => ltQ i k) :=
        countFin_lt_of_subset (fun k hk => htr i (parent i) k (hpar i hp) hk)
          (i₀ := parent i) (hirr (parent i)) (hpar i hp)
      exact ih (parent i) (by omega)

/-- **BREAKTHROUGH 1B — BINARY DIRECTED FOREST OWNER COVER (`∑ c_i ≤ (3/2) * 1.732051 * B < 2.5981 B`):**
    Orients every binary edge `{i, j}` to the endpoint with smaller `(qMin i, i)`, giving directed
    weight `≤ (3√3/16) |Δ(i, j)|` by `binary_directed_weight_sq_le`; decomposes the max-weight
    parent forest by depth parity into 2 star-forests; bounds each by `4 B` via
    `star_forest_delta_sum_le_four_B` (`∑ |Δ(e)| ≤ 8 B`). -/
theorem exists_binary_directed_owner_cover {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hbin : ∀ i, m i ≤ 2)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B : Q}
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B) :
    ∃ (own : Fin d → Fin d → Bool) (c : Fin d → Q),
      (∀ i, 0 ≤ c i) ∧
      (∀ i, own i i = false) ∧
      (∀ i j, i ≠ j → own i j = true ∨ own j i = true) ∧
      (∀ i j, own i j = true → own j i = false) ∧
      (∀ i j b, own i j = true → b < m j → hNormSq m p i (fun a => h.g2 i j a b) ≤ c i * c i) ∧
      sumFin c ≤ (3 / 2 : Q) * (1732051 / 1000000 : Q) * B := by
  let qMin (i : Fin d) : Q := if m i = 2 then (if p i 0 ≤ p i 1 then p i 0 else p i 1) else 0
  have hqMin_bounds : ∀ i, 0 ≤ qMin i ∧ qMin i ≤ 1 / 2 := by
    intro i; dsimp [qMin]
    by_cases h2 : m i = 2
    · simp only [h2, ↓reduceIte]
      have h0 := hp i 0 (by omega); have h1 := hp i 1 (by omega)
      have hsum : p i 0 + p i 1 = 1 := by
        have := hp1 i; rw [h2] at this; simp [sumRange] at this; grind
      split <;> grind
    · simp only [h2, ↓reduceIte]; grind
  let ltQ (i j : Fin d) : Bool := decide (qMin i < qMin j ∨ (qMin i = qMin j ∧ i.val < j.val))
  have hltQ_irr : ∀ i, ltQ i i = false := by
    intro i; dsimp [ltQ]; simp only [decide_eq_false_iff_not]; grind
  have hltQ_tr : ∀ i j k, ltQ i j = true → ltQ j k = true → ltQ i k = true := by
    intro i j k hij hjk
    dsimp [ltQ] at hij hjk ⊢
    simp only [decide_eq_true_eq] at hij hjk ⊢
    rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjk with h3 | ⟨h3, h4⟩
    · left; grind
    · left; grind
    · left; grind
    · right; exact ⟨by grind, by omega⟩
  have hltQ_asym : ∀ i j, ltQ i j = true → ltQ j i = false := by
    intro i j hij
    cases hji : ltQ j i
    · rfl
    · have h1 := hltQ_tr i j i hij hji; rw [hltQ_irr i] at h1; exact Bool.noConfusion h1
  have hltQ_tot : ∀ i j, i ≠ j → ltQ i j = true ∨ ltQ j i = true := by
    intro i j hij
    have hval : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    dsimp [ltQ]
    rcases (@Rat.le_total (qMin i) (qMin j)) with hle | hle
    · by_cases heq : qMin i = qMin j
      · by_cases hlt : i.val < j.val
        · left; simp only [decide_eq_true_eq]; right; exact ⟨heq, hlt⟩
        · right; simp only [decide_eq_true_eq]; right; exact ⟨heq.symm, by omega⟩
      · left; simp only [decide_eq_true_eq]; left; grind
    · by_cases heq : qMin i = qMin j
      · by_cases hlt : i.val < j.val
        · left; simp only [decide_eq_true_eq]; right; exact ⟨heq, hlt⟩
        · right; simp only [decide_eq_true_eq]; right; exact ⟨heq.symm, by omega⟩
      · right; simp only [decide_eq_true_eq]; left; grind
  let absQ (x : Q) : Q := if 0 ≤ x then x else -x
  have habs_nn : ∀ x, 0 ≤ absQ x := fun x => by dsimp [absQ]; split <;> grind
  have habs_sq : ∀ x, absQ x * absQ x = x * x := fun x => by dsimp [absQ]; split <;> grind
  let val0 (_ : Fin d) : Nat := 0
  let val1 (k : Fin d) : Nat := if m k = 2 then 1 else 0
  have hval0 : ∀ k, val0 k < m k := fun k => hm k
  have hval1 : ∀ k, val1 k < m k := fun k => by
    dsimp [val1]
    split
    · omega
    · exact hm k
  let binDelta (i j : Fin d) : Q :=
    h.g2 i j (val1 i) (val1 j) - h.g2 i j (val1 i) (val0 j) -
    h.g2 i j (val0 i) (val1 j) + h.g2 i j (val0 i) (val0 j)
  have hbinDelta_sym : ∀ i j, binDelta i j = binDelta j i := by
    intro i j; dsimp [binDelta]
    rw [h.g2_symm i j (val1 i) (val1 j), h.g2_symm i j (val1 i) (val0 j),
        h.g2_symm i j (val0 i) (val1 j), h.g2_symm i j (val0 i) (val0 j)]; grind
  -- Exact binary directed Hilbert-norm bound `256 * hNormSq ≤ 27 * binDelta^2`!
  have hbin_weight : ∀ i j b, ltQ i j = true → b < m j →
      256 * hNormSq m p i (fun a => h.g2 i j a b) ≤ 27 * (binDelta i j * binDelta i j) := by
    intro i j b hij hb
    have hmi := hm i; have hmj := hm j; have hbi := hbin i; have hbj := hbin j
    by_cases hm1i : m i = 1
    · have hsum1 : p i 0 = 1 := by have := hp1 i; rw [hm1i] at this; simp [sumRange] at this; grind
      have hgc : p i 0 * h.g2 i j 0 b = 0 := by
        have := h.g2_center_left i j b; rw [hm1i] at this; simp [sumRange] at this; grind
      have hz : hNormSq m p i (fun a => h.g2 i j a b) = 0 := by
        unfold hNormSq hDot; rw [hm1i]; simp [sumRange]; grind
      rw [hz]; have := sq_nonneg_rat (binDelta i j); grind
    · by_cases hm1j : m j = 1
      · have hb0 : b = 0 := by omega
        subst hb0
        have hsum1 : p j 0 = 1 := by have := hp1 j; rw [hm1j] at this; simp [sumRange] at this; grind
        have hgc : ∀ a, h.g2 i j a 0 = 0 := by
          intro a; have := h.g2_center_right i j a; rw [hm1j] at this; simp [sumRange] at this; grind
        have hz : hNormSq m p i (fun a => h.g2 i j a 0) = 0 := by
          unfold hNormSq hDot
          have hz0 : ∀ a, a < m i → p i a * (h.g2 i j a 0 * h.g2 i j a 0) = 0 := fun a _ => by
            rw [hgc a]; grind
          rw [sumRange_congr hz0, sumRange_zero]
        rw [hz]; have := sq_nonneg_rat (binDelta i j); grind
      · have hmi2 : m i = 2 := by omega
        have hmj2 : m j = 2 := by omega
        have hpi0 := hp i 0 (by omega); have hpi1 := hp i 1 (by omega)
        have hpj0 := hp j 0 (by omega); have hpj1 := hp j 1 (by omega)
        have hsumi : p i 0 + p i 1 = 1 := by have := hp1 i; rw [hmi2] at this; simp [sumRange] at this; grind
        have hsumj : p j 0 + p j 1 = 1 := by have := hp1 j; rw [hmj2] at this; simp [sumRange] at this; grind
        have hcl0 : p i 0 * h.g2 i j 0 0 + p i 1 * h.g2 i j 1 0 = 0 := by
          have := h.g2_center_left i j 0; rw [hmi2] at this; simp [sumRange] at this; grind
        have hcl1 : p i 0 * h.g2 i j 0 1 + p i 1 * h.g2 i j 1 1 = 0 := by
          have := h.g2_center_left i j 1; rw [hmi2] at this; simp [sumRange] at this; grind
        have hcr0 : p j 0 * h.g2 i j 0 0 + p j 1 * h.g2 i j 0 1 = 0 := by
          have := h.g2_center_right i j 0; rw [hmj2] at this; simp [sumRange] at this; grind
        have hcr1 : p j 0 * h.g2 i j 1 0 + p j 1 * h.g2 i j 1 1 = 0 := by
          have := h.g2_center_right i j 1; rw [hmj2] at this; simp [sumRange] at this; grind
        have hΔeq : binDelta i j = h.g2 i j 1 1 - h.g2 i j 1 0 - h.g2 i j 0 1 + h.g2 i j 0 0 := by
          dsimp [binDelta, val0, val1]; simp [hmi2, hmj2]
        have hqi_eq : p i 0 * p i 1 = qMin i * (1 - qMin i) := by
          dsimp [qMin]; simp only [hmi2, ↓reduceIte]; split <;> grind
        have hqle : qMin i ≤ qMin j := by
          dsimp [ltQ] at hij; simp only [decide_eq_true_eq] at hij; grind
        have ⟨hqi0, hqi5⟩ := hqMin_bounds i
        have ⟨hqj0, hqj5⟩ := hqMin_bounds j
        have hpjb_le : (if b = 0 then p j 1 else p j 0) ≤ 1 - qMin j := by
          dsimp [qMin]; simp only [hmj2, ↓reduceIte]
          by_cases hb0 : b = 0
          · subst hb0; simp only [↓reduceIte]; split <;> grind
          · simp only [hb0, ↓reduceIte]; split <;> grind
        have hpjb_nn : 0 ≤ (if b = 0 then p j 1 else p j 0) := by
          by_cases hb0 : b = 0 <;> simp [hb0, hpj0, hpj1]
        have hg00 : h.g2 i j 0 0 = p i 1 * p j 1 * binDelta i j := by
          have h1 : p i 1 * h.g2 i j 1 1 = -(p i 0 * h.g2 i j 0 1) := by grind
          have h2 : p i 1 * h.g2 i j 1 0 = -(p i 0 * h.g2 i j 0 0) := by grind
          have h3 : p j 1 * h.g2 i j 0 1 = -(p j 0 * h.g2 i j 0 0) := by grind
          rw [hΔeq]
          have h4 : p i 1 * p j 1 * (h.g2 i j 1 1 - h.g2 i j 1 0 - h.g2 i j 0 1 + h.g2 i j 0 0) =
              p j 1 * (p i 1 * h.g2 i j 1 1) - p j 1 * (p i 1 * h.g2 i j 1 0) -
              p i 1 * (p j 1 * h.g2 i j 0 1) + p i 1 * p j 1 * h.g2 i j 0 0 := by grind
          rw [h4, h1, h2, h3]
          have h5 : p j 1 * -(p i 0 * h.g2 i j 0 1) = -(p i 0 * (p j 1 * h.g2 i j 0 1)) := by grind
          rw [h5, h3]
          have h6 : (p i 0 + p i 1) * (p j 0 + p j 1) = 1 := by rw [hsumi, hsumj]; grind
          grind
        have hg10 : h.g2 i j 1 0 = -(p i 0 * p j 1 * binDelta i j) := by
          have h1 : p i 0 * h.g2 i j 0 0 = -(p i 1 * h.g2 i j 1 0) := by grind
          have h2 : p i 0 * h.g2 i j 0 1 = -(p i 1 * h.g2 i j 1 1) := by grind
          have h3 : p j 1 * h.g2 i j 1 1 = -(p j 0 * h.g2 i j 1 0) := by grind
          rw [hΔeq]
          have h4 : p i 0 * p j 1 * (h.g2 i j 1 1 - h.g2 i j 1 0 - h.g2 i j 0 1 + h.g2 i j 0 0) =
              p i 0 * (p j 1 * h.g2 i j 1 1) - p i 0 * p j 1 * h.g2 i j 1 0 -
              p j 1 * (p i 0 * h.g2 i j 0 1) + p j 1 * (p i 0 * h.g2 i j 0 0) := by grind
          rw [h4, h1, h2, h3]
          have h5 : p j 1 * -(p i 1 * h.g2 i j 1 1) = -(p i 1 * (p j 1 * h.g2 i j 1 1)) := by grind
          rw [h5, h3]
          have h6 : (p i 0 + p i 1) * (p j 0 + p j 1) = 1 := by rw [hsumi, hsumj]; grind
          grind
        have hg01 : h.g2 i j 0 1 = -(p i 1 * p j 0 * binDelta i j) := by
          have h1 : p i 1 * h.g2 i j 1 1 = -(p i 0 * h.g2 i j 0 1) := by grind
          have h2 : p i 1 * h.g2 i j 1 0 = -(p i 0 * h.g2 i j 0 0) := by grind
          have h3 : p j 0 * h.g2 i j 0 0 = -(p j 1 * h.g2 i j 0 1) := by grind
          rw [hΔeq]
          have h4 : p i 1 * p j 0 * (h.g2 i j 1 1 - h.g2 i j 1 0 - h.g2 i j 0 1 + h.g2 i j 0 0) =
              p j 0 * (p i 1 * h.g2 i j 1 1) - p j 0 * (p i 1 * h.g2 i j 1 0) -
              p i 1 * p j 0 * h.g2 i j 0 1 + p i 1 * (p j 0 * h.g2 i j 0 0) := by grind
          rw [h4, h1, h2, h3]
          have h5 : p j 0 * -(p i 0 * h.g2 i j 0 0) = -(p i 0 * (p j 0 * h.g2 i j 0 0)) := by grind
          rw [h5, h3]
          have h6 : (p i 0 + p i 1) * (p j 0 + p j 1) = 1 := by rw [hsumi, hsumj]; grind
          grind
        have hg11 : h.g2 i j 1 1 = p i 0 * p j 0 * binDelta i j := by
          have h1 : p i 0 * h.g2 i j 0 1 = -(p i 1 * h.g2 i j 1 1) := by grind
          have h2 : p i 0 * h.g2 i j 0 0 = -(p i 1 * h.g2 i j 1 0) := by grind
          have h3 : p j 0 * h.g2 i j 1 0 = -(p j 1 * h.g2 i j 1 1) := by grind
          rw [hΔeq]
          have h4 : p i 0 * p j 0 * (h.g2 i j 1 1 - h.g2 i j 1 0 - h.g2 i j 0 1 + h.g2 i j 0 0) =
              p i 0 * p j 0 * h.g2 i j 1 1 - p i 0 * (p j 0 * h.g2 i j 1 0) -
              p j 0 * (p i 0 * h.g2 i j 0 1) + p j 0 * (p i 0 * h.g2 i j 0 0) := by grind
          rw [h4, h1, h2, h3]
          have h5 : p j 0 * -(p i 1 * h.g2 i j 1 0) = -(p i 1 * (p j 0 * h.g2 i j 1 0)) := by grind
          rw [h5, h3]
          have h6 : (p i 0 + p i 1) * (p j 0 + p j 1) = 1 := by rw [hsumi, hsumj]; grind
          grind
        have hnorm_exact : hNormSq m p i (fun a => h.g2 i j a b) =
            p i 0 * p i 1 * ((if b = 0 then p j 1 else p j 0) * (if b = 0 then p j 1 else p j 0)) *
            (binDelta i j * binDelta i j) := by
          unfold hNormSq hDot; rw [hmi2]; simp only [sumRange]
          have hb_cases : b = 0 ∨ b = 1 := by omega
          rcases hb_cases with rfl | rfl
          · simp only [↓reduceIte]; rw [hg00, hg10]; grind
          · simp only [Nat.one_ne_zero, ↓reduceIte]; rw [hg01, hg11]; grind
        rw [hnorm_exact, hqi_eq]
        have hsq_b : (if b = 0 then p j 1 else p j 0) * (if b = 0 then p j 1 else p j 0) ≤
            (1 - qMin j) * (1 - qMin j) := sq_le_sq_mono hpjb_nn hpjb_le
        have hsq_j : (1 - qMin j) * (1 - qMin j) ≤ (1 - qMin i) * (1 - qMin i) :=
          sq_le_sq_mono (by grind) (by grind)
        have hprod_le : qMin i * (1 - qMin i) * ((if b = 0 then p j 1 else p j 0) * (if b = 0 then p j 1 else p j 0)) ≤
            qMin i * (1 - qMin i) * ((1 - qMin j) * (1 - qMin j)) :=
          Rat.mul_le_mul_of_nonneg_left hsq_b (Rat.mul_nonneg hqi0 (by grind))
        have h27 := binary_directed_weight_sq_le hqi0 hqle hqj5
        have hfin : 256 * (qMin i * (1 - qMin i) * ((if b = 0 then p j 1 else p j 0) * (if b = 0 then p j 1 else p j 0))) ≤ 27 := by
          have hle27 : qMin i * (1 - qMin i) * ((if b = 0 then p j 1 else p j 0) * (if b = 0 then p j 1 else p j 0)) ≤ 27 / 256 := by
            have : (1 - qMin j) * (1 - qMin j) * (qMin i * (1 - qMin i)) =
                qMin i * (1 - qMin i) * ((1 - qMin j) * (1 - qMin j)) := by grind
            exact Rat.le_trans hprod_le (by rw [← this]; exact h27)
          grind
        have hm := mul_le_mul_of_nonneg_right hfin (sq_nonneg_rat (binDelta i j))
        grind
  -- Construct the max-weight outgoing parent forest `i → parent i`
  let hasParent (i : Fin d) : Bool := decide (∃ j : Fin d, ltQ i j = true)
  let parent (i : Fin d) : Fin d :=
    if hex : ∃ j : Fin d, ltQ i j = true then
      Classical.choose (exists_max_fin_pred (fun j => ltQ i j) (fun j => absQ (binDelta i j)) hex)
    else i
  have hpar_spec : ∀ i, hasParent i = true →
      ltQ i (parent i) = true ∧ ∀ j, ltQ i j = true → absQ (binDelta i j) ≤ absQ (binDelta i (parent i)) := by
    intro i hi
    have hex : ∃ j : Fin d, ltQ i j = true := by dsimp [hasParent] at hi; simpa using hi
    dsimp [parent]; simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec (exists_max_fin_pred (fun j => ltQ i j) (fun j => absQ (binDelta i j)) hex)
  let K : Q := (3 / 16 : Q) * (1732051 / 1000000 : Q)
  let c (i : Fin d) : Q := if hasParent i then K * absQ (binDelta i (parent i)) else 0
  refine ⟨ltQ, c, ?_, hltQ_irr, hltQ_tot, hltQ_asym, ?_, ?_⟩
  · intro i; dsimp [c]; split
    · exact Rat.mul_nonneg (by dsimp [K]; grind) (habs_nn _)
    · exact Rat.le_refl
  · intro i j b hij hb
    have hhp : hasParent i = true := by dsimp [hasParent]; simp; exact ⟨j, hij⟩
    have hmax := (hpar_spec i hhp).2 j hij
    have hw := hbin_weight i j b hij hb
    have hsq1 := sq_le_sq_mono (habs_nn (binDelta i j)) hmax
    rw [habs_sq, habs_sq] at hsq1
    have hKsq : (27 / 256 : Q) ≤ K * K := by dsimp [K]; grind
    have h2 : (27 / 256 : Q) * (binDelta i (parent i) * binDelta i (parent i)) ≤
        (K * K) * (binDelta i (parent i) * binDelta i (parent i)) :=
      mul_le_mul_of_nonneg_right hKsq (sq_nonneg_rat _)
    have hceq : c i * c i = (K * K) * (binDelta i (parent i) * binDelta i (parent i)) := by
      dsimp [c]; simp only [hhp, ↓reduceIte]
      have := habs_sq (binDelta i (parent i)); grind
    rw [hceq]; grind
  · -- Split rooted forest `(hasParent, parent)` into 2 star-forests by `depth i % 2`!
    let depth (i : Fin d) : Nat := forestDepthAux hasParent parent d i
    have hdepth_step : ∀ i, hasParent i = true → depth i = 1 + depth (parent i) := by
      intro i hi
      dsimp [depth]
      have hst := forestDepthAux_stable ltQ hltQ_irr hltQ_tr hasParent parent
        (fun k hk => (hpar_spec k hk).1) d i (countFin_le_dim _)
      rw [hst]
      simp only [forestDepthAux, hi, ↓reduceIte]
    -- Star-forest 0: hubs have `depth % 2 = 1`, active leaves have `hasParent = true ∧ depth % 2 = 0`
    let isHub0 (v : Fin d) : Bool := decide (depth v % 2 = 1)
    let active0 (v : Fin d) : Bool := hasParent v && decide (depth v % 2 = 0)
    -- Star-forest 1: hubs have `depth % 2 = 0`, active leaves have `hasParent = true ∧ depth % 2 = 1`
    let isHub1 (v : Fin d) : Bool := decide (depth v % 2 = 0)
    let active1 (v : Fin d) : Bool := hasParent v && decide (depth v % 2 = 1)
    let sgn (v : Fin d) : Bool := decide (0 ≤ binDelta (parent v) v)
    have hsf0 := star_forest_delta_sum_le_four_B h hfB isHub0 active0 parent
      (fun v hv => by
        dsimp [active0, isHub0] at hv ⊢
        by_cases hpv : hasParent v = true
        · simp only [hpv, Bool.true_and, decide_eq_true_eq, decide_eq_false_iff_not] at hv ⊢
          have hd := hdepth_step v hpv
          exact ⟨by omega, by omega⟩
        · have hpf : hasParent v = false := Bool.eq_false_iff.mpr hpv
          simp [hpf] at hv)
      val0 val1 hval0 hval1 sgn
    have hsf1 := star_forest_delta_sum_le_four_B h hfB isHub1 active1 parent
      (fun v hv => by
        dsimp [active1, isHub1] at hv ⊢
        by_cases hpv : hasParent v = true
        · simp only [hpv, Bool.true_and, decide_eq_true_eq, decide_eq_false_iff_not] at hv ⊢
          have hd := hdepth_step v hpv
          exact ⟨by omega, by omega⟩
        · have hpf : hasParent v = false := Bool.eq_false_iff.mpr hpv
          simp [hpf] at hv)
      val0 val1 hval0 hval1 sgn
    have hterm_eq : ∀ v : Fin d,
        (if hasParent v then absQ (binDelta v (parent v)) else 0) =
        (if active0 v then (if sgn v then binDelta (parent v) v else -binDelta (parent v) v) else 0) +
        (if active1 v then (if sgn v then binDelta (parent v) v else -binDelta (parent v) v) else 0) := by
      intro v
      have hsym := hbinDelta_sym v (parent v)
      have habs_eq : absQ (binDelta v (parent v)) =
          if sgn v then binDelta (parent v) v else -binDelta (parent v) v := by
        rw [hsym]; dsimp [absQ, sgn]; by_cases h0 : 0 ≤ binDelta (parent v) v <;> simp [h0]
      dsimp [active0, active1]
      by_cases hpv : hasParent v = true
      · simp only [hpv, Bool.true_and, ↓reduceIte]
        by_cases heven : depth v % 2 = 0
        · simp [heven, habs_eq]; grind
        · have hodd : depth v % 2 = 1 := by omega
          simp [hodd, habs_eq]; grind
      · have hpf : hasParent v = false := Bool.eq_false_iff.mpr hpv
        simp only [hpf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        grind
    have hsum8B : sumFin (fun v => if hasParent v then absQ (binDelta v (parent v)) else 0) ≤ 8 * B := by
      rw [sumFin_congr hterm_eq, sumFin_add]
      have h0eq : sumFin (fun v => if active0 v then (if sgn v then binDelta (parent v) v else -binDelta (parent v) v) else 0) ≤ 4 * B := hsf0
      have h1eq : sumFin (fun v => if active1 v then (if sgn v then binDelta (parent v) v else -binDelta (parent v) v) else 0) ≤ 4 * B := hsf1
      grind
    have hceq : sumFin c = K * sumFin (fun v => if hasParent v then absQ (binDelta v (parent v)) else 0) := by
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun v => by dsimp [c]; cases hasParent v <;> simp)
    rw [hceq]
    have hm := Rat.mul_le_mul_of_nonneg_left hsum8B (by dsimp [K]; grind : 0 ≤ K)
    dsimp [K] at hm ⊢; grind

/-! # Part V: Shifted-Hilbert Site Theorem (`t ≤ (1729/1000) u + (1199/5000) c`) & Jensen Contraction -/

theorem sumBox_cauchy_schwarz {d : Nat} (m : Fin d → Nat) (w a b : (Fin d → Nat) → Q)
    (hw : ∀ x, InBox m x → 0 ≤ w x) :
    sumBox m (fun x => w x * a x * b x) * sumBox m (fun x => w x * a x * b x) ≤
      sumBox m (fun x => w x * a x * a x) * sumBox m (fun x => w x * b x * b x) := by
  have hnn : 0 ≤ sumBox m (fun x => sumBox m (fun y =>
      w x * w y * ((a x * b y - a y * b x) * (a x * b y - a y * b x)))) :=
    sumBox_nonneg m (fun x hx => sumBox_nonneg m (fun y hy =>
      Rat.mul_nonneg (Rat.mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg_rat _)))
  have hexp : sumBox m (fun x => sumBox m (fun y =>
      w x * w y * ((a x * b y - a y * b x) * (a x * b y - a y * b x)))) =
      2 * (sumBox m (fun x => w x * a x * a x) * sumBox m (fun x => w x * b x * b x) -
           sumBox m (fun x => w x * a x * b x) * sumBox m (fun x => w x * a x * b x)) := by
    have hin : ∀ x, InBox m x →
        sumBox m (fun y => w x * w y * ((a x * b y - a y * b x) * (a x * b y - a y * b x))) =
        (w x * a x * a x) * sumBox m (fun y => w y * b y * b y) -
        2 * ((w x * a x * b x) * sumBox m (fun y => w y * a y * b y)) +
        (w x * b x * b x) * sumBox m (fun y => w y * a y * a y) := by
      intro x _
      have h1 : ∀ y, InBox m y →
          w x * w y * ((a x * b y - a y * b x) * (a x * b y - a y * b x)) =
          (w x * a x * a x) * (w y * b y * b y) -
          (2 * (w x * a x * b x)) * (w y * a y * b y) +
          (w x * b x * b x) * (w y * a y * a y) := fun y _ => by grind
      rw [sumBox_congr m h1, sumBox_add, sumBox_sub, sumBox_mul_left, sumBox_mul_left, sumBox_mul_left]
      grind
    rw [sumBox_congr m hin, sumBox_add, sumBox_sub, sumBox_mul_right, sumBox_mul_right, sumBox_mul_left, sumBox_mul_right]
    grind
  rw [hexp] at hnn; grind

/-- Exact `(L^1, L^2, L^4)` Hölder inequality on `sumBox` for any upper envelope `zSq ≤ r^2`. -/
theorem sumBox_holder_l1_l2_l4 {d : Nat} (m : Fin d → Nat) (w zSq r : (Fin d → Nat) → Q)
    (hw : ∀ x, InBox m x → 0 ≤ w x) (hz : ∀ x, InBox m x → 0 ≤ zSq x)
    (hr : ∀ x, InBox m x → 0 ≤ r x) (hzr : ∀ x, InBox m x → zSq x ≤ r x * r x) :
    let m2 := sumBox m (fun x => w x * zSq x)
    let u := sumBox m (fun x => w x * r x)
    let q := sumBox m (fun x => w x * (zSq x * zSq x))
    m2 * m2 * m2 ≤ u * u * q := by
  -- First prove exact version for `y x ≥ 0` (`zSq = y^2`, `r = y`)
  have hexact : ∀ y : (Fin d → Nat) → Q, (∀ x, InBox m x → 0 ≤ y x) →
      let m2 := sumBox m (fun x => w x * (y x * y x))
      let u := sumBox m (fun x => w x * y x)
      let q := sumBox m (fun x => w x * ((y x * y x) * (y x * y x)))
      m2 * m2 * m2 ≤ u * u * q := by
    intro y hy
    let u := sumBox m (fun x => w x * y x)
    let m2 := sumBox m (fun x => w x * (y x * y x))
    let m3 := sumBox m (fun x => w x * (y x * y x * y x))
    let q := sumBox m (fun x => w x * ((y x * y x) * (y x * y x)))
    have hu_nn : 0 ≤ u := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (hy x hx))
    have hm2_nn : 0 ≤ m2 := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (sq_nonneg_rat (y x)))
    have hm3_nn : 0 ≤ m3 := sumBox_nonneg m (fun x hx =>
      Rat.mul_nonneg (hw x hx) (Rat.mul_nonneg (sq_nonneg_rat (y x)) (hy x hx)))
    have hq_nn : 0 ≤ q := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (sq_nonneg_rat (y x * y x)))
    have h1 : m2 * m2 ≤ u * m3 := by
      apply rat_le_of_forall_pos_add
      intro ε hε
      let W := sumBox m w
      have hW_nn : 0 ≤ W := sumBox_nonneg m hw
      obtain ⟨C, hC_eq, hC_pos⟩ : ∃ C : Q, C = W * m3 + u * m2 + W * m2 + 1 ∧ 0 < C := by
        refine ⟨_, rfl, ?_⟩
        have ha := Rat.mul_nonneg hW_nn hm3_nn
        have hb := Rat.mul_nonneg hu_nn hm2_nn
        have hc := Rat.mul_nonneg hW_nn hm2_nn
        grind
      obtain ⟨δ, hδ_pos, hδ_le1, hδ_mul⟩ : ∃ δ : Q, 0 < δ ∧ δ ≤ 1 ∧ δ * C ≤ ε := by
        by_cases h1 : ε / C ≤ 1
        · refine ⟨ε / C, rat_div_pos hε hC_pos, h1, ?_⟩
          have hne : C ≠ 0 := by grind
          rw [rat_div_mul_cancel hne]; exact Rat.le_refl
        · refine ⟨1, by grind, Rat.le_refl, ?_⟩
          have hlt : 1 ≤ ε / C := by grind
          have hm := mul_le_mul_of_nonneg_right hlt (Rat.le_of_lt hC_pos)
          have hne : C ≠ 0 := by grind
          rw [rat_div_mul_cancel hne] at hm; exact hm
      let s (x : Fin d → Nat) : Q :=
        if hx : InBox m x then Classical.choose (exists_rat_sqrt_upper (y x) (hy x hx) δ hδ_pos) else 0
      have hs : ∀ x, InBox m x → 0 ≤ s x ∧ y x ≤ s x * s x ∧ s x * s x ≤ y x + δ := by
        intro x hx; dsimp [s]; simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec (exists_rat_sqrt_upper (y x) (hy x hx) δ hδ_pos)
      have hcs := sumBox_cauchy_schwarz m w s (fun x => y x * s x) hw
      have hlhs_ge : m2 ≤ sumBox m (fun x => w x * s x * (y x * s x)) :=
        sumBox_le_sumBox m (fun x hx => by
          have hm := Rat.mul_le_mul_of_nonneg_left (hs x hx).2.1 (Rat.mul_nonneg (hw x hx) (hy x hx))
          grind)
      have hlhs_sq := sq_le_sq_mono hm2_nn hlhs_ge
      have hr1_le : sumBox m (fun x => w x * s x * s x) ≤ u + δ * W := by
        have hle := sumBox_le_sumBox m (f := fun x => w x * s x * s x) (g := fun x => w x * (y x + δ))
          (fun x hx => by have hm := Rat.mul_le_mul_of_nonneg_left (hs x hx).2.2 (hw x hx); grind)
        have hexp : sumBox m (fun x => w x * (y x + δ)) = u + δ * W := by
          rw [sumBox_congr m (fun x _ => (by grind : w x * (y x + δ) = w x * y x + δ * w x)),
              sumBox_add, sumBox_mul_left]
        rw [← hexp]; exact hle
      have hr2_le : sumBox m (fun x => w x * (y x * s x) * (y x * s x)) ≤ m3 + δ * m2 := by
        have hle := sumBox_le_sumBox m (f := fun x => w x * (y x * s x) * (y x * s x))
          (g := fun x => w x * (y x * y x) * (y x + δ))
          (fun x hx => by
            have hm := Rat.mul_le_mul_of_nonneg_left (hs x hx).2.2 (Rat.mul_nonneg (hw x hx) (sq_nonneg_rat (y x)))
            grind)
        have hexp : sumBox m (fun x => w x * (y x * y x) * (y x + δ)) = m3 + δ * m2 := by
          rw [sumBox_congr m (fun x _ => (by grind : w x * (y x * y x) * (y x + δ) =
              w x * (y x * y x * y x) + δ * (w x * (y x * y x)))), sumBox_add, sumBox_mul_left]
        rw [← hexp]; exact hle
      have hr1_nn : 0 ≤ sumBox m (fun x => w x * s x * s x) :=
        sumBox_nonneg m (fun x hx => by have := Rat.mul_nonneg (hw x hx) (sq_nonneg_rat (s x)); grind)
      have hprod : sumBox m (fun x => w x * s x * s x) * sumBox m (fun x => w x * (y x * s x) * (y x * s x)) ≤
          (u + δ * W) * (m3 + δ * m2) := by
        have ha := Rat.mul_le_mul_of_nonneg_left hr2_le hr1_nn
        have hb := mul_le_mul_of_nonneg_right hr1_le (rat_add_nonneg hm3_nn (Rat.mul_nonneg (Rat.le_of_lt hδ_pos) hm2_nn))
        exact Rat.le_trans ha hb
      have hδ2 : δ * δ ≤ δ := by have := Rat.mul_le_mul_of_nonneg_left hδ_le1 (Rat.le_of_lt hδ_pos); grind
      have herr : (u + δ * W) * (m3 + δ * m2) ≤ u * m3 + ε := by
        have h1 : (δ * δ) * (W * m2) ≤ δ * (W * m2) :=
          mul_le_mul_of_nonneg_right hδ2 (Rat.mul_nonneg hW_nn hm2_nn)
        have h2 : δ * (W * m3 + u * m2 + W * m2) ≤ δ * C := by
          rw [hC_eq]
          exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hδ_pos)
        have hexp2 : (u + δ * W) * (m3 + δ * m2) =
            u * m3 + δ * (W * m3 + u * m2) + (δ * δ) * (W * m2) := by grind
        rw [hexp2]
        have h3 : δ * (W * m3 + u * m2) + (δ * δ) * (W * m2) ≤ δ * (W * m3 + u * m2 + W * m2) := by
          have : δ * (W * m3 + u * m2 + W * m2) = δ * (W * m3 + u * m2) + δ * (W * m2) := by grind
          rw [this]; grind
        have h4 : δ * (W * m3 + u * m2) + (δ * δ) * (W * m2) ≤ ε :=
          Rat.le_trans h3 (Rat.le_trans h2 hδ_mul)
        grind
      grind
    have h2 : m3 * m3 ≤ m2 * q := by
      have hcs := sumBox_cauchy_schwarz m w y (fun x => y x * y x) hw
      have ha : sumBox m (fun x => w x * y x * (y x * y x)) = m3 := sumBox_congr m (fun x _ => by grind)
      have hb : sumBox m (fun x => w x * y x * y x) = m2 := sumBox_congr m (fun x _ => by grind)
      have hc : sumBox m (fun x => w x * (y x * y x) * (y x * y x)) = q := sumBox_congr m (fun x _ => by grind)
      rw [ha, hb, hc] at hcs; exact hcs
    by_cases hm2z : m2 = 0
    · dsimp [m2] at hm2z; rw [hm2z]; have := Rat.mul_nonneg (sq_nonneg_rat u) hq_nn; grind
    · have hm2p : 0 < m2 := by grind
      by_cases hm3z : m3 = 0
      · rw [hm3z] at h1; have hpos := Rat.mul_pos hm2p hm2p; grind
      · have hm3p : 0 < m3 := by grind
        have h1sq := sq_le_sq_mono (sq_nonneg_rat m2) h1
        have hmul := Rat.mul_le_mul_of_nonneg_left h2 (sq_nonneg_rat u)
        have hchain : m2 * m2 * m2 * m2 ≤ (u * u) * (m2 * q) := by
          have : (u * m3) * (u * m3) = (u * u) * (m3 * m3) := by grind
          grind
        have hdiff_nn : 0 ≤ m2 * ((u * u) * q - m2 * m2 * m2) := by grind
        have := nonneg_of_mul_nonneg_left hm2p hdiff_nn
        dsimp [m2, u, q] at *; grind
  -- Reduce general `zSq ≤ r^2` to `hexact` via per-point rational `√(zSq x)` brackets!
  dsimp only
  let m2 := sumBox m (fun x => w x * zSq x)
  let u := sumBox m (fun x => w x * r x)
  let q := sumBox m (fun x => w x * (zSq x * zSq x))
  have hm2_nn : 0 ≤ m2 := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (hz x hx))
  have hu_nn : 0 ≤ u := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (hr x hx))
  have hq_nn : 0 ≤ q := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (sq_nonneg_rat (zSq x)))
  let W := sumBox m w
  have hW_nn : 0 ≤ W := sumBox_nonneg m hw
  apply rat_le_of_forall_pos_add
  intro ε hε
  obtain ⟨C, hC_eq, hC_pos⟩ : ∃ C : Q,
      C = (u + W) * (u + W) * (2 * m2 + W) + (2 * u * W + W * W) * q + 1 ∧ 0 < C := by
    refine ⟨_, rfl, ?_⟩
    have h1 := Rat.mul_nonneg (sq_nonneg_rat (u + W)) (by grind : 0 ≤ 2 * m2 + W)
    have h2 := Rat.mul_nonneg (by have := Rat.mul_nonneg hu_nn hW_nn; have := sq_nonneg_rat W; grind : 0 ≤ 2 * u * W + W * W) hq_nn
    grind
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_mul⟩ : ∃ δ : Q, 0 < δ ∧ δ ≤ 1 ∧ δ * C ≤ ε := by
    by_cases h1 : ε / C ≤ 1
    · refine ⟨ε / C, rat_div_pos hε hC_pos, h1, ?_⟩
      have hne : C ≠ 0 := by grind
      rw [rat_div_mul_cancel hne]; exact Rat.le_refl
    · refine ⟨1, by grind, Rat.le_refl, ?_⟩
      have hlt : 1 ≤ ε / C := by grind
      have hm := mul_le_mul_of_nonneg_right hlt (Rat.le_of_lt hC_pos)
      have hne : C ≠ 0 := by grind
      rw [rat_div_mul_cancel hne] at hm; exact hm
  -- For each `x ∈ Box`, choose `yHi x` with `yHi x ≤ r x + δ` and `zSq x ≤ yHi x^2 ≤ zSq x + δ`!
  have hpt_ex : ∀ x, InBox m x → ∃ y : Q, 0 ≤ y ∧ y ≤ r x + δ ∧ zSq x ≤ y * y ∧ y * y ≤ zSq x + δ := by
    intro x hx
    have hzx := hz x hx
    have hden_pos : 0 < 2 * (zSq x + 2) := by grind
    let δ1 := δ / (2 * (zSq x + 2))
    have hδ1_pos : 0 < δ1 := rat_div_pos hδ_pos hden_pos
    let δx := if δ1 ≤ δ then δ1 else δ
    have hδx_pos : 0 < δx := by dsimp [δx]; split <;> grind
    have hδx_le_δ : δx ≤ δ := by dsimp [δx]; split <;> grind
    have hδx_le_δ1 : δx ≤ δ1 := by dsimp [δx]; split <;> grind
    obtain ⟨lo, hi, hlo0, hle, hlosq, hhisq, hdiff⟩ := exists_rat_sqrt_bracket (zSq x) hzx δx hδx_pos
    have hlo_le_r : lo ≤ r x := sq_le_sq_of_nonneg hlo0 (hr x hx) (Rat.le_trans hlosq (hzr x hx))
    have hlo_le_b : lo ≤ zSq x + 1 / 2 := by
      refine sq_le_sq_of_nonneg hlo0 (by grind) ?_
      have := sq_nonneg_rat (zSq x - 1 / 2); grind
    have hhi_le_b : hi ≤ zSq x + 2 := by grind
    have hsq_diff : hi * hi - zSq x ≤ δ := by
      have h1 : hi * hi - zSq x ≤ (hi + lo) * (hi - lo) := by grind
      have h2 : hi + lo ≤ 2 * (zSq x + 2) := by grind
      have h3 := mul_le_mul_of_nonneg_right h2 (by grind : 0 ≤ hi - lo)
      have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hdiff hδx_le_δ1) (Rat.le_of_lt hden_pos)
      have h5 : 2 * (zSq x + 2) * δ1 = δ := by
        have hne : 2 * (zSq x + 2) ≠ 0 := by grind
        dsimp [δ1]; grind
      grind
    exact ⟨hi, by grind, by grind, hhisq, by grind⟩
  let y (x : Fin d → Nat) : Q := if hx : InBox m x then Classical.choose (hpt_ex x hx) else 0
  have hy : ∀ x, InBox m x → 0 ≤ y x ∧ y x ≤ r x + δ ∧ zSq x ≤ y x * y x ∧ y x * y x ≤ zSq x + δ := by
    intro x hx; dsimp [y]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (hpt_ex x hx)
  have hmain := hexact y (fun x hx => (hy x hx).1)
  dsimp only at hmain
  have hm2_le : m2 ≤ sumBox m (fun x => w x * (y x * y x)) :=
    sumBox_le_sumBox m (fun x hx => Rat.mul_le_mul_of_nonneg_left (hy x hx).2.2.1 (hw x hx))
  have hm2_cub : m2 * m2 * m2 ≤ sumBox m (fun x => w x * (y x * y x)) *
      sumBox m (fun x => w x * (y x * y x)) * sumBox m (fun x => w x * (y x * y x)) := by
    have hsq := sq_le_sq_mono hm2_nn hm2_le
    have h1 := mul_le_mul_of_nonneg_right hsq hm2_nn
    have h2 := Rat.mul_le_mul_of_nonneg_left hm2_le (sq_nonneg_rat (sumBox m (fun x => w x * (y x * y x))))
    grind
  have hu_le : sumBox m (fun x => w x * y x) ≤ u + δ * W := by
    have h1 := sumBox_le_sumBox m (f := fun x => w x * y x) (g := fun x => w x * (r x + δ))
      (fun x hx => Rat.mul_le_mul_of_nonneg_left (hy x hx).2.1 (hw x hx))
    have h2 : sumBox m (fun x => w x * (r x + δ)) = u + δ * W := by
      rw [sumBox_congr m (fun x _ => (by grind : w x * (r x + δ) = w x * r x + δ * w x)),
          sumBox_add, sumBox_mul_left]
    rw [← h2]; exact h1
  have hq_le : sumBox m (fun x => w x * ((y x * y x) * (y x * y x))) ≤ q + δ * (2 * m2 + W) := by
    have h1 := sumBox_le_sumBox m (f := fun x => w x * ((y x * y x) * (y x * y x)))
      (g := fun x => w x * ((zSq x + δ) * (zSq x + δ)))
      (fun x hx => Rat.mul_le_mul_of_nonneg_left
        (sq_le_sq_mono (sq_nonneg_rat (y x)) (hy x hx).2.2.2) (hw x hx))
    have h2 : sumBox m (fun x => w x * ((zSq x + δ) * (zSq x + δ))) =
        q + 2 * δ * m2 + (δ * δ) * W := by
      rw [sumBox_congr m (fun x _ => (by grind : w x * ((zSq x + δ) * (zSq x + δ)) =
          w x * (zSq x * zSq x) + (2 * δ) * (w x * zSq x) + (δ * δ) * w x)),
          sumBox_add, sumBox_add, sumBox_mul_left, sumBox_mul_left]
    have hδ2 : δ * δ ≤ δ := by have := Rat.mul_le_mul_of_nonneg_left hδ_le1 (Rat.le_of_lt hδ_pos); grind
    have hW := mul_le_mul_of_nonneg_right hδ2 hW_nn
    rw [h2] at h1; grind
  have huy_nn : 0 ≤ sumBox m (fun x => w x * y x) :=
    sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (hy x hx).1)
  have hqy_nn : 0 ≤ sumBox m (fun x => w x * ((y x * y x) * (y x * y x))) :=
    sumBox_nonneg m (fun x hx => Rat.mul_nonneg (hw x hx) (sq_nonneg_rat _))
  have hrhs_le : sumBox m (fun x => w x * y x) * sumBox m (fun x => w x * y x) *
      sumBox m (fun x => w x * ((y x * y x) * (y x * y x))) ≤
      (u + δ * W) * (u + δ * W) * (q + δ * (2 * m2 + W)) := by
    have h1 := sq_le_sq_mono huy_nn hu_le
    have h2 := mul_le_mul_of_nonneg_right h1 hqy_nn
    have h3 := Rat.mul_le_mul_of_nonneg_left hq_le (sq_nonneg_rat (u + δ * W))
    exact Rat.le_trans h2 h3
  have hδ2 : δ * δ ≤ δ := by have := Rat.mul_le_mul_of_nonneg_left hδ_le1 (Rat.le_of_lt hδ_pos); grind
  have hfinal : (u + δ * W) * (u + δ * W) * (q + δ * (2 * m2 + W)) ≤ u * u * q + ε := by
    have huW_le : u + δ * W ≤ u + W := by
      have := mul_le_mul_of_nonneg_right hδ_le1 hW_nn; grind
    have huW_sq := sq_le_sq_mono (by have := Rat.mul_nonneg (Rat.le_of_lt hδ_pos) hW_nn; grind) huW_le
    have hA : (u + δ * W) * (u + δ * W) * (δ * (2 * m2 + W)) ≤ δ * ((u + W) * (u + W) * (2 * m2 + W)) := by
      have := mul_le_mul_of_nonneg_right huW_sq (Rat.mul_nonneg (Rat.le_of_lt hδ_pos) (by grind : 0 ≤ 2 * m2 + W))
      grind
    have hB : (2 * u * (δ * W) + (δ * W) * (δ * W)) * q ≤ δ * ((2 * u * W + W * W) * q) := by
      have h1 : (δ * W) * (δ * W) ≤ δ * (W * W) := by
        have := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg_rat W); grind
      have h2 := mul_le_mul_of_nonneg_right (by grind : 2 * u * (δ * W) + (δ * W) * (δ * W) ≤ δ * (2 * u * W + W * W)) hq_nn
      grind
    have hC_le : δ * ((u + W) * (u + W) * (2 * m2 + W) + (2 * u * W + W * W) * q) ≤ δ * C := by
      rw [hC_eq]; have := Rat.mul_le_mul_of_nonneg_left (by grind :
        (u + W) * (u + W) * (2 * m2 + W) + (2 * u * W + W * W) * q ≤
        (u + W) * (u + W) * (2 * m2 + W) + (2 * u * W + W * W) * q + 1) (Rat.le_of_lt hδ_pos)
      grind
    grind
  grind

/-- Partial sum prefix `a0 + ∑_{j < k} W j (x j)` for shifted independent Hilbert sums. -/
def SPrefix {d : Nat} (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    (k : Nat) (x : Fin d → Nat) (a : Nat) : Q :=
  a0 a + sumFin (fun j : Fin d => if j.val < k then W j (x j) a else 0)

def sPrefixVar {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i₀ : Fin d) (W : Fin d → Nat → Nat → Q) (k : Nat) : Q :=
  sumFin (fun j : Fin d => if j.val < k then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0)

def sTailVar {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i₀ : Fin d) (W : Fin d → Nat → Nat → Q) (k : Nat) : Q :=
  sumFin (fun j : Fin d => if k ≤ j.val then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0)

theorem SPrefix_update_lt {d : Nat} (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    {k : Nat} (hk : k < d) (x : Fin d → Nat) (b a : Nat) :
    SPrefix a0 W k (updateWord x ⟨k, hk⟩ b) a = SPrefix a0 W k x a := by
  unfold SPrefix; congr 1
  refine sumFin_congr (fun j => ?_)
  by_cases hj : j.val < k
  · have hne : j ≠ ⟨k, hk⟩ := fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega
    simp [hj, updateWord_ne _ hne]
  · simp [hj]

theorem SPrefix_succ_update {d : Nat} (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    {k : Nat} (hk : k < d) (x : Fin d → Nat) (b a : Nat) :
    SPrefix a0 W (k + 1) (updateWord x ⟨k, hk⟩ b) a = SPrefix a0 W k x a + W ⟨k, hk⟩ b a := by
  unfold SPrefix
  have h1 : sumFin (fun j : Fin d => if j.val < k + 1 then W j (updateWord x ⟨k, hk⟩ b j) a else 0) =
      sumFin (fun j : Fin d => (if j.val < k then W j (x j) a else 0) +
        (if j = ⟨k, hk⟩ then W ⟨k, hk⟩ b a else 0)) := by
    refine sumFin_congr (fun j => ?_)
    by_cases hjeq : j = ⟨k, hk⟩
    · subst hjeq; simp [updateWord_self]; grind
    · have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
      by_cases hlt : j.val < k
      · have hlt1 : j.val < k + 1 := by omega
        simp [hlt, hlt1, hjeq, updateWord_ne _ hjeq]; grind
      · have hge1 : ¬ j.val < k + 1 := by omega
        simp [hlt, hge1, hjeq]; grind
  rw [h1, sumFin_add, sumFin_single]; grind

theorem sPrefixVar_succ {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i₀ : Fin d) (W : Fin d → Nat → Nat → Q) {k : Nat} (hk : k < d) :
    sPrefixVar m p i₀ W (k + 1) =
      sPrefixVar m p i₀ W k + sumRange (m ⟨k, hk⟩) (fun b => p ⟨k, hk⟩ b * hNormSq m p i₀ (W ⟨k, hk⟩ b)) := by
  unfold sPrefixVar
  have h1 : sumFin (fun j : Fin d => if j.val < k + 1 then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) =
      sumFin (fun j : Fin d => (if j.val < k then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) +
        (if j = ⟨k, hk⟩ then sumRange (m ⟨k, hk⟩) (fun b => p ⟨k, hk⟩ b * hNormSq m p i₀ (W ⟨k, hk⟩ b)) else 0)) := by
    refine sumFin_congr (fun j => ?_)
    by_cases hjeq : j = ⟨k, hk⟩
    · subst hjeq; simp; grind
    · have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
      by_cases hlt : j.val < k
      · have hlt1 : j.val < k + 1 := by omega
        simp [hlt, hlt1, hjeq]; grind
      · have hge1 : ¬ j.val < k + 1 := by omega
        simp [hlt, hge1, hjeq]; grind
  rw [h1, sumFin_add, sumFin_single]

theorem sTailVar_step {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (i₀ : Fin d) (W : Fin d → Nat → Nat → Q) {k : Nat} (hk : k < d) :
    sTailVar m p i₀ W k =
      sTailVar m p i₀ W (k + 1) + sumRange (m ⟨k, hk⟩) (fun b => p ⟨k, hk⟩ b * hNormSq m p i₀ (W ⟨k, hk⟩ b)) := by
  unfold sTailVar
  have h1 : sumFin (fun j : Fin d => if k ≤ j.val then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) =
      sumFin (fun j : Fin d => (if k + 1 ≤ j.val then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) +
        (if j = ⟨k, hk⟩ then sumRange (m ⟨k, hk⟩) (fun b => p ⟨k, hk⟩ b * hNormSq m p i₀ (W ⟨k, hk⟩ b)) else 0)) := by
    refine sumFin_congr (fun j => ?_)
    by_cases hjeq : j = ⟨k, hk⟩
    · subst hjeq; simp; grind
    · have hne : j.val ≠ k := fun hv => hjeq (Fin.ext hv)
      by_cases hge : k ≤ j.val
      · have hge1 : k + 1 ≤ j.val := by omega
        simp [hge, hge1, hjeq]; grind
      · have hlt1 : ¬ k + 1 ≤ j.val := by omega
        simp [hge, hlt1, hjeq]; grind
  rw [h1, sumFin_add, sumFin_single]

/-- Exact 2nd-moment identity and coupled 4th-moment bound for shifted independent Hilbert sums. -/
theorem shifted_hilbert_moments_rat {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    (i₀ : Fin d) (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    (hWcenter : ∀ j a, sumRange (m j) (fun b => p j b * W j b a) = 0)
    {c : Q} (hc : 0 ≤ c) (hWnorm : ∀ j b, b < m j → hNormSq m p i₀ (W j b) ≤ c * c) :
    let aSq := hNormSq m p i₀ a0
    let s := sPrefixVar m p i₀ W d
    sumBox m (fun x => nativeMass p x * hNormSq m p i₀ (SPrefix a0 W d x)) = aSq + s ∧
    ∀ aHi : Q, 0 ≤ aHi → aSq ≤ aHi * aHi →
      sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W d x) * hNormSq m p i₀ (SPrefix a0 W d x))) ≤
        3 * ((aSq + s) * (aSq + s)) - 2 * (aSq * aSq) + 4 * aHi * c * s + (c * c) * s := by
  let aSq := hNormSq m p i₀ a0
  have haSq_nn : 0 ≤ aSq := hNormSq_nonneg m p hp i₀ a0
  -- Helper: `E_{b ~ p_j}[hDot u (W j b)] = 0` for any fixed `u`
  have hDot_W_zero : ∀ (j : Fin d) (u : Nat → Q),
      sumRange (m j) (fun b => p j b * hDot m p i₀ u (W j b)) = 0 := by
    intro j u; unfold hDot
    rw [sumRange_congr (fun b _ => (sumRange_mul_left (m i₀) (p j b) _).symm), sumRange_comm]
    have hz : ∀ a, a < m i₀ → sumRange (m j) (fun b => p j b * (p i₀ a * (u a * W j b a))) = 0 := by
      intro a _
      have hf : sumRange (m j) (fun b => p j b * (p i₀ a * (u a * W j b a))) =
          (p i₀ a * u a) * sumRange (m j) (fun b => p j b * W j b a) := by
        rw [← sumRange_mul_left]; exact sumRange_congr (fun b _ => by grind)
      rw [hf, hWcenter j a]; grind
    rw [sumRange_congr hz, sumRange_zero]
  -- Helper: `E_X[hDot (SPrefix a0 W k X - a0) v] = 0` for any fixed `v`
  have hPrefix_center : ∀ (k : Nat) (v : Nat → Q),
      sumBox m (fun x => nativeMass p x * hDot m p i₀ (fun a => SPrefix a0 W k x a - a0 a) v) = 0 := by
    intro k v; unfold SPrefix hDot
    have hpt : ∀ x, InBox m x →
        nativeMass p x * sumRange (m i₀) (fun a => p i₀ a * ((a0 a + sumFin (fun j : Fin d => if j.val < k then W j (x j) a else 0) - a0 a) * v a)) =
        sumFin (fun j : Fin d => if j.val < k then nativeMass p x * hDot m p i₀ (W j (x j)) v else 0) := by
      intro x _
      have h1 : ∀ a, a < m i₀ →
          p i₀ a * ((a0 a + sumFin (fun j : Fin d => if j.val < k then W j (x j) a else 0) - a0 a) * v a) =
          sumFin (fun j : Fin d => if j.val < k then p i₀ a * (W j (x j) a * v a) else 0) := by
        intro a _
        have hs : sumFin (fun j : Fin d => if j.val < k then p i₀ a * (W j (x j) a * v a) else 0) =
            (p i₀ a * v a) * sumFin (fun j : Fin d => if j.val < k then W j (x j) a else 0) := by
          rw [← sumFin_mul_left]; exact sumFin_congr (fun j => by split <;> grind)
        rw [hs]; grind
      rw [sumRange_congr h1, sumRange_comm_fin, ← sumFin_mul_left]
      refine sumFin_congr (fun j => ?_)
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceIte]; rfl
      · simp only [hj, ↓reduceIte, sumRange_zero]; grind
    rw [sumBox_congr m hpt, sumBox_comm_fin]
    have hjz : ∀ j : Fin d, sumBox m (fun x => if j.val < k then nativeMass p x * hDot m p i₀ (W j (x j)) v else 0) = 0 := by
      intro j
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceIte]
        rw [sumBox_single_coord m p hp1 j (fun b => hDot m p i₀ (W j b) v)]
        rw [sumRange_congr (fun b _ => by rw [hDot_comm])]
        exact hDot_W_zero j v
      · simp only [hj, ↓reduceIte]; exact sumBox_zero m
    rw [sumFin_congr hjz, sumFin_zero]
  -- Inductive 2nd moment for all `k ≤ d`
  have h2nd : ∀ k, k ≤ d →
      sumBox m (fun x => nativeMass p x * hNormSq m p i₀ (SPrefix a0 W k x)) = aSq + sPrefixVar m p i₀ W k := by
    intro k hk
    induction k with
    | zero =>
      have hS0 : ∀ x, SPrefix a0 W 0 x = a0 := by
        intro x; funext a; unfold SPrefix
        have hz : ∀ j : Fin d, (if j.val < 0 then W j (x j) a else 0) = 0 := fun j => by
          have : ¬ j.val < 0 := by omega
          simp [this]
        rw [sumFin_congr hz, sumFin_zero]; grind
      have hs0 : sPrefixVar m p i₀ W 0 = 0 := by
        unfold sPrefixVar
        have hz : ∀ j : Fin d, (if j.val < 0 then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) = 0 := fun j => by
          have : ¬ j.val < 0 := by omega
          simp [this]
        rw [sumFin_congr hz, sumFin_zero]
      rw [sumBox_congr m (fun x _ => by rw [hS0 x]), sumBox_mul_right, sumBox_nativeMass m p hp1, hs0]
      dsimp [aSq]; grind
    | succ r ih =>
      have hr : r < d := by omega
      let j₀ : Fin d := ⟨r, hr⟩
      rw [← sumBox_nativeMass_update m p hp1 j₀ (fun x => hNormSq m p i₀ (SPrefix a0 W (r + 1) x))]
      have hstep : ∀ x, InBox m x →
          sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b))) =
          hNormSq m p i₀ (SPrefix a0 W r x) + sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (W j₀ b)) := by
        intro x _
        have hex : ∀ b, b < m j₀ →
            p j₀ b * hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b)) =
            p j₀ b * hNormSq m p i₀ (SPrefix a0 W r x) +
            2 * (p j₀ b * hDot m p i₀ (SPrefix a0 W r x) (W j₀ b)) +
            p j₀ b * hNormSq m p i₀ (W j₀ b) := by
          intro b _
          have hfn : SPrefix a0 W (r + 1) (updateWord x j₀ b) = fun a => SPrefix a0 W r x a + W j₀ b a := by
            funext a; exact SPrefix_succ_update a0 W hr x b a
          rw [hfn, hNormSq_add]; grind
        rw [sumRange_congr hex, sumRange_add, sumRange_add, sumRange_mul_right, hp1 j₀,
            sumRange_mul_left, hDot_W_zero j₀ (SPrefix a0 W r x)]
        grind
      have hsp2 : ∀ x, InBox m x →
          nativeMass p x * sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b))) =
          nativeMass p x * hNormSq m p i₀ (SPrefix a0 W r x) +
          nativeMass p x * sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (W j₀ b)) := fun x hx => by
        rw [hstep x hx]; grind
      rw [sumBox_congr m hsp2, sumBox_add,
          ih (by omega), sumBox_mul_right, sumBox_nativeMass m p hp1, sPrefixVar_succ m p i₀ W hr]
      grind
  refine ⟨h2nd d (Nat.le_refl d), fun aHi haHi haHi_sq => ?_⟩
  -- Inductive 4th moment for all `k ≤ d`
  suffices h4th : ∀ k, k ≤ d →
      let sk := sPrefixVar m p i₀ W k
      sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W k x) * hNormSq m p i₀ (SPrefix a0 W k x))) ≤
        3 * ((aSq + sk) * (aSq + sk)) - 2 * (aSq * aSq) + 4 * aHi * c * sk + (c * c) * sk by
    exact h4th d (Nat.le_refl d)
  intro k hk
  induction k with
  | zero =>
    have hS0 : ∀ x, SPrefix a0 W 0 x = a0 := by
      intro x; funext a; unfold SPrefix
      have hz : ∀ j : Fin d, (if j.val < 0 then W j (x j) a else 0) = 0 := fun j => by
        have : ¬ j.val < 0 := by omega
        simp [this]
      rw [sumFin_congr hz, sumFin_zero]; grind
    have hs0 : sPrefixVar m p i₀ W 0 = 0 := by
      unfold sPrefixVar
      have hz : ∀ j : Fin d, (if j.val < 0 then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) = 0 := fun j => by
        have : ¬ j.val < 0 := by omega
        simp [this]
      rw [sumFin_congr hz, sumFin_zero]
    rw [sumBox_congr m (fun x _ => by rw [hS0 x]), sumBox_mul_right, sumBox_nativeMass m p hp1, hs0]
    dsimp [aSq]; grind
  | succ r ih =>
    have hr : r < d := by omega
    let j₀ : Fin d := ⟨r, hr⟩
    let σSq := sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (W j₀ b))
    have hσSq_nn : 0 ≤ σSq := sumRange_nonneg (fun b hb => Rat.mul_nonneg (hp j₀ b hb) (hNormSq_nonneg m p hp i₀ _))
    rw [← sumBox_nativeMass_update m p hp1 j₀ (fun x =>
      hNormSq m p i₀ (SPrefix a0 W (r + 1) x) * hNormSq m p i₀ (SPrefix a0 W (r + 1) x))]
    -- Pointwise step bound inside `b ~ p j₀` (keeping cubic cross term exact for outer `E_X` cancellation!)
    have hstep_b : ∀ x, InBox m x →
        sumRange (m j₀) (fun b => p j₀ b * (hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b)) *
          hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b)))) ≤
        hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x) +
        6 * hNormSq m p i₀ (SPrefix a0 W r x) * σSq +
        4 * sumRange (m j₀) (fun b => p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b))) +
        4 * aHi * c * σSq + (c * c) * σSq := by
      intro x _
      let Z := SPrefix a0 W r x
      have hZ_nn : 0 ≤ hNormSq m p i₀ Z := hNormSq_nonneg m p hp i₀ Z
      have hex : ∀ b, b < m j₀ →
          p j₀ b * (hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b)) *
            hNormSq m p i₀ (SPrefix a0 W (r + 1) (updateWord x j₀ b))) ≤
          p j₀ b * (hNormSq m p i₀ Z * hNormSq m p i₀ Z) +
          (4 * hNormSq m p i₀ Z) * (p j₀ b * hDot m p i₀ Z (W j₀ b)) +
          (6 * hNormSq m p i₀ Z) * (p j₀ b * hNormSq m p i₀ (W j₀ b)) +
          4 * (p j₀ b * (hDot m p i₀ (fun a => Z a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b))) +
          (4 * aHi * c + c * c) * (p j₀ b * hNormSq m p i₀ (W j₀ b)) := by
        intro b hb
        have hfn : SPrefix a0 W (r + 1) (updateWord x j₀ b) = fun a => Z a + W j₀ b a := by
          funext a; exact SPrefix_succ_update a0 W hr x b a
        rw [hfn, hNormSq_add]
        have hW_nn : 0 ≤ hNormSq m p i₀ (W j₀ b) := hNormSq_nonneg m p hp i₀ (W j₀ b)
        have hW_le : hNormSq m p i₀ (W j₀ b) ≤ c * c := hWnorm j₀ b hb
        have hcsZ : hDot m p i₀ Z (W j₀ b) * hDot m p i₀ Z (W j₀ b) ≤
            hNormSq m p i₀ Z * hNormSq m p i₀ (W j₀ b) := hDot_cauchy_schwarz m p hp i₀ Z (W j₀ b)
        have hcsA : hDot m p i₀ a0 (W j₀ b) ≤ aHi * c := by
          rcases (@Rat.le_total (hDot m p i₀ a0 (W j₀ b)) 0) with hneg | hpos
          · have := Rat.mul_nonneg haHi hc; grind
          · refine sq_le_sq_of_nonneg hpos (Rat.mul_nonneg haHi hc) ?_
            have h1 := hDot_cauchy_schwarz m p hp i₀ a0 (W j₀ b)
            have h2 := mul_le_mul_of_nonneg_right haHi_sq hW_nn
            have h3 := Rat.mul_le_mul_of_nonneg_left hW_le (sq_nonneg_rat aHi)
            grind
        have hdot_sp : hDot m p i₀ Z (W j₀ b) =
            hDot m p i₀ a0 (W j₀ b) + hDot m p i₀ (fun a => Z a - a0 a) (W j₀ b) := by
          unfold hDot; rw [← sumRange_add]
          exact sumRange_congr (fun a _ => by grind)
        have hcub : hDot m p i₀ a0 (W j₀ b) * hNormSq m p i₀ (W j₀ b) ≤ aHi * c * hNormSq m p i₀ (W j₀ b) :=
          mul_le_mul_of_nonneg_right hcsA hW_nn
        have hw4 : hNormSq m p i₀ (W j₀ b) * hNormSq m p i₀ (W j₀ b) ≤ (c * c) * hNormSq m p i₀ (W j₀ b) :=
          mul_le_mul_of_nonneg_right hW_le hW_nn
        have hcomb : (hNormSq m p i₀ Z + 2 * hDot m p i₀ Z (W j₀ b) + hNormSq m p i₀ (W j₀ b)) *
            (hNormSq m p i₀ Z + 2 * hDot m p i₀ Z (W j₀ b) + hNormSq m p i₀ (W j₀ b)) ≤
            hNormSq m p i₀ Z * hNormSq m p i₀ Z +
            4 * hNormSq m p i₀ Z * hDot m p i₀ Z (W j₀ b) +
            6 * hNormSq m p i₀ Z * hNormSq m p i₀ (W j₀ b) +
            4 * (hDot m p i₀ (fun a => Z a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b)) +
            (4 * aHi * c + c * c) * hNormSq m p i₀ (W j₀ b) := by
          have hid : 4 * hDot m p i₀ Z (W j₀ b) * hNormSq m p i₀ (W j₀ b) =
              4 * (hDot m p i₀ a0 (W j₀ b) * hNormSq m p i₀ (W j₀ b)) +
              4 * (hDot m p i₀ (fun a => Z a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b)) := by
            rw [hdot_sp]; grind
          grind
        have hm := Rat.mul_le_mul_of_nonneg_left hcomb (hp j₀ b hb)
        grind
      have hsum := sumRange_le_sumRange hex
      rw [sumRange_add, sumRange_add, sumRange_add, sumRange_add,
          sumRange_mul_right, hp1 j₀, sumRange_mul_left, hDot_W_zero j₀ Z,
          sumRange_mul_left, sumRange_mul_left, sumRange_mul_left] at hsum
      dsimp [Z, σSq] at *; grind
    have houter := sumBox_le_sumBox m (fun x hx => Rat.mul_le_mul_of_nonneg_left (hstep_b x hx) (nativeMass_nonneg m p hp hx))
    -- Outer expectation of the centered cubic cross term is ZERO!
    have hcub_zero : sumBox m (fun x => nativeMass p x * (4 * sumRange (m j₀) (fun b =>
        p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b))))) = 0 := by
      have h1 : ∀ x, InBox m x →
          nativeMass p x * (4 * sumRange (m j₀) (fun b =>
            p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b)))) =
          4 * sumRange (m j₀) (fun b => (p j₀ b * hNormSq m p i₀ (W j₀ b)) *
            (nativeMass p x * hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b))) := by
        intro x _
        rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left]
        exact sumRange_congr (fun b _ => by grind)
      rw [sumBox_congr m h1, sumBox_mul_left, sumBox_comm_range]
      have hz : ∀ b, b < m j₀ →
          sumBox m (fun x => (p j₀ b * hNormSq m p i₀ (W j₀ b)) *
            (nativeMass p x * hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b))) = 0 := by
        intro b _; rw [sumBox_mul_left, hPrefix_center r (W j₀ b), Rat.mul_zero]
      rw [sumRange_congr hz, sumRange_zero, Rat.mul_zero]
    have hRHS_eq : sumBox m (fun x => nativeMass p x * (
        hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x) +
        6 * hNormSq m p i₀ (SPrefix a0 W r x) * σSq +
        4 * sumRange (m j₀) (fun b => p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b))) +
        4 * aHi * c * σSq + (c * c) * σSq)) =
        sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x))) +
        6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq := by
      have hsp : ∀ x, InBox m x →
          nativeMass p x * (
            hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x) +
            6 * hNormSq m p i₀ (SPrefix a0 W r x) * σSq +
            4 * sumRange (m j₀) (fun b => p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b))) +
            4 * aHi * c * σSq + (c * c) * σSq) =
          nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x)) +
          (6 * σSq) * (nativeMass p x * hNormSq m p i₀ (SPrefix a0 W r x)) +
          nativeMass p x * (4 * sumRange (m j₀) (fun b => p j₀ b * (hDot m p i₀ (fun a => SPrefix a0 W r x a - a0 a) (W j₀ b) * hNormSq m p i₀ (W j₀ b)))) +
          nativeMass p x * (4 * aHi * c * σSq + (c * c) * σSq) := fun x _ => by grind
      rw [sumBox_congr m hsp, sumBox_add, sumBox_add, sumBox_add, sumBox_mul_left,
          h2nd r (by omega), hcub_zero, sumBox_mul_right, sumBox_nativeMass m p hp1]
      grind
    rw [hRHS_eq] at houter
    have hih := ih (by omega)
    dsimp only at hih ⊢
    rw [sPrefixVar_succ m p i₀ W hr]
    have hσ2_nn := sq_nonneg_rat σSq
    have hsr_eq : sumRange (m ⟨r, hr⟩) (fun b => p ⟨r, hr⟩ b * hNormSq m p i₀ (W ⟨r, hr⟩ b)) = σSq := rfl
    rw [hsr_eq]
    have halg : 3 * ((aSq + sPrefixVar m p i₀ W r) * (aSq + sPrefixVar m p i₀ W r)) - 2 * (aSq * aSq) +
        4 * aHi * c * sPrefixVar m p i₀ W r + (c * c) * sPrefixVar m p i₀ W r +
        6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq ≤
        3 * ((aSq + (sPrefixVar m p i₀ W r + σSq)) * (aSq + (sPrefixVar m p i₀ W r + σSq))) - 2 * (aSq * aSq) +
        4 * aHi * c * (sPrefixVar m p i₀ W r + σSq) + (c * c) * (sPrefixVar m p i₀ W r + σSq) := by
      grind
    have hadd_le : ∀ {x y z : Q}, x ≤ y → x + z ≤ y + z := fun h => by grind
    have hstep1 :
        sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x))) +
        (6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq) ≤
        (3 * ((aSq + sPrefixVar m p i₀ W r) * (aSq + sPrefixVar m p i₀ W r)) - 2 * (aSq * aSq) +
        4 * aHi * c * sPrefixVar m p i₀ W r + (c * c) * sPrefixVar m p i₀ W r) +
        (6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq) :=
      hadd_le hih
    have hreassoc :
        sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x))) +
        6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq =
        sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W r x) * hNormSq m p i₀ (SPrefix a0 W r x))) +
        (6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq) := by grind
    have hreassoc2 :
        (3 * ((aSq + sPrefixVar m p i₀ W r) * (aSq + sPrefixVar m p i₀ W r)) - 2 * (aSq * aSq) +
        4 * aHi * c * sPrefixVar m p i₀ W r + (c * c) * sPrefixVar m p i₀ W r) +
        (6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq) =
        3 * ((aSq + sPrefixVar m p i₀ W r) * (aSq + sPrefixVar m p i₀ W r)) - 2 * (aSq * aSq) +
        4 * aHi * c * sPrefixVar m p i₀ W r + (c * c) * sPrefixVar m p i₀ W r +
        6 * (aSq + sPrefixVar m p i₀ W r) * σSq + 4 * aHi * c * σSq + (c * c) * σSq := by grind
    rw [hreassoc] at houter
    rw [hreassoc2] at hstep1
    exact Rat.le_trans houter (Rat.le_trans hstep1 halg)

/-- **PURE-ALGEBRA SQUARE-ROOT BELLMAN BACKWARD INDUCTION (ZERO `Real`, ZERO `exp`, ZERO CALCULUS!):**
    For shifted independent centered Hilbert increments bounded by `c > 0`, proves
      `(123/250) * ((5/4) * tLo - 6 * c) ≤ E[r]`
    for every `tLo ≥ 0` with `tLo^2 ≤ ‖a0‖^2 + ∑ E‖W_j‖^2` and every `r ≥ ‖S_total‖`. -/
theorem shifted_hilbert_bellman_rat {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    (i₀ : Fin d) (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    (hWcenter : ∀ j a, sumRange (m j) (fun b => p j b * W j b a) = 0)
    {c : Q} (hc : 0 < c) (hWnorm : ∀ j b, b < m j → hNormSq m p i₀ (W j b) ≤ c * c)
    (r : (Fin d → Nat) → Q)
    (hr : ∀ x, InBox m x → 0 ≤ r x ∧ hNormSq m p i₀ (SPrefix a0 W d x) ≤ r x * r x)
    {tLo : Q} (htLo : 0 ≤ tLo) (htLo_sq : tLo * tLo ≤ hNormSq m p i₀ a0 + sPrefixVar m p i₀ W d) :
    (123 / 250 : Q) * ((5 / 4 : Q) * tLo - 6 * c) ≤ sumBox m (fun x => nativeMass p x * r x) := by
  let u := sumBox m (fun x => nativeMass p x * r x)
  have hDot_W_zero : ∀ (j : Fin d) (v : Nat → Q),
      sumRange (m j) (fun b => p j b * hDot m p i₀ v (W j b)) = 0 := by
    intro j v; unfold hDot
    rw [sumRange_congr (fun b _ => (sumRange_mul_left (m i₀) (p j b) _).symm), sumRange_comm]
    have hz : ∀ a, a < m i₀ → sumRange (m j) (fun b => p j b * (p i₀ a * (v a * W j b a))) = 0 := by
      intro a _
      have hf : sumRange (m j) (fun b => p j b * (p i₀ a * (v a * W j b a))) =
          (p i₀ a * v a) * sumRange (m j) (fun b => p j b * W j b a) := by
        rw [← sumRange_mul_left]; exact sumRange_congr (fun b _ => by grind)
      rw [hf, hWcenter j a]; grind
    rw [sumRange_congr hz, sumRange_zero]
  apply rat_le_of_forall_pos_add
  intro ε hε
  -- Pick small `δ > 0` with `δ ≤ c^2 / 100` and `(6 * d + 1) * δ / (12 * c) ≤ ε`
  have hden_pos : 0 < (6 * (d : Q) + 1) := by
    have hd_nn : (0 : Q) ≤ (d : Q) := by induction d with | zero => grind | succ k ih => grind
    grind
  obtain ⟨δ, hδ_pos, hδ_c, hδ_ε⟩ :
      ∃ δ : Q, 0 < δ ∧ δ ≤ (c * c) / 100 ∧ ((6 * (d : Q) + 1) * δ) / (12 * c) ≤ ε := by
    let δ1 := (c * c) / 100
    let δ2 := (12 * c * ε) / (6 * (d : Q) + 1)
    have h1 : 0 < δ1 := rat_div_pos (Rat.mul_pos hc hc) (by grind)
    have h2 : 0 < δ2 := rat_div_pos (Rat.mul_pos (by grind) hε) hden_pos
    by_cases hle : δ1 ≤ δ2
    · refine ⟨δ1, h1, Rat.le_refl, ?_⟩
      have hm := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hden_pos)
      have heq : (6 * (d : Q) + 1) * δ2 = 12 * c * ε := by
        have hne : 6 * (d : Q) + 1 ≠ 0 := by grind
        dsimp [δ2]; grind
      rw [heq] at hm
      exact div_le_of_mul_le (by grind : 0 < 12 * c) (by grind)
    · refine ⟨δ2, h2, by grind, ?_⟩
      have heq : (6 * (d : Q) + 1) * δ2 = 12 * c * ε := by
        have hne : 6 * (d : Q) + 1 ≠ 0 := by grind
        dsimp [δ2]; grind
      exact div_le_of_mul_le (by grind : 0 < 12 * c) (by grind)
  -- Backward induction on `n = d - k` from `0` to `d`:
  have hback : ∀ n, n ≤ d →
      let k := d - n
      ∃ h : Q, 6 * c ≤ h ∧
        36 * (c * c) + (25 / 16 : Q) * sTailVar m p i₀ W k ≤ h * h ∧
        h * h ≤ 36 * (c * c) + (25 / 16 : Q) * sTailVar m p i₀ W k + δ ∧
        ∀ R : (Fin d → Nat) → Q,
          (∀ x, InBox m x → 0 < R x ∧
            hNormSq m p i₀ (SPrefix a0 W k x) + h * h ≤ R x * R x ∧
            R x * R x ≤ hNormSq m p i₀ (SPrefix a0 W k x) + h * h + δ) →
          sumBox m (fun x => nativeMass p x * R x) - (127 / 250 : Q) * h ≤
            u + (123 / 250 : Q) * (6 * c) + ((6 * (n : Q) + 1) * δ) / (12 * c) := by
    intro n hn
    induction n with
    | zero =>
      have hk : d - 0 = d := Nat.sub_zero d
      have hst0 : sTailVar m p i₀ W d = 0 := by
        unfold sTailVar
        have hz : ∀ j : Fin d, (if d ≤ j.val then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) = 0 := by
          intro j
          have := j.isLt
          have hlt : ¬ d ≤ j.val := by omega
          simp [hlt]
        rw [sumFin_congr hz, sumFin_zero]
      refine ⟨6 * c, Rat.le_refl, by rw [hk, hst0]; grind, by rw [hk, hst0]; grind, ?_⟩
      intro R hR
      have hpt : ∀ x, InBox m x →
          R x - (127 / 250 : Q) * (6 * c) ≤ r x + (123 / 250 : Q) * (6 * c) + δ / (2 * (6 * c)) := by
        intro x hx
        have ⟨hR0, _, hRle⟩ := hR x hx
        have ⟨hr0, hr2⟩ := hr x hx
        rw [hk] at hRle
        exact bellman_base_step_algebra (by grind : 0 < 6 * c) hr0 hr2 (Rat.le_of_lt hδ_pos)
          (Rat.le_of_lt hR0) hRle
      have hexp := sumBox_le_sumBox m (fun x hx =>
        Rat.mul_le_mul_of_nonneg_left (hpt x hx) (nativeMass_nonneg m p hp hx))
      have hL : sumBox m (fun x => nativeMass p x * (R x - (127 / 250 : Q) * (6 * c))) =
          sumBox m (fun x => nativeMass p x * R x) - (127 / 250 : Q) * (6 * c) := by
        rw [sumBox_congr m (fun x _ => (by grind : nativeMass p x * (R x - (127 / 250 : Q) * (6 * c)) =
            nativeMass p x * R x - nativeMass p x * ((127 / 250 : Q) * (6 * c)))),
            sumBox_sub, sumBox_mul_right, sumBox_nativeMass m p hp1]; grind
      have hR' : sumBox m (fun x => nativeMass p x * (r x + (123 / 250 : Q) * (6 * c) + δ / (2 * (6 * c)))) =
          u + (123 / 250 : Q) * (6 * c) + ((6 * (0 : Q) + 1) * δ) / (12 * c) := by
        rw [sumBox_congr m (fun x _ => (by grind :
            nativeMass p x * (r x + (123 / 250 : Q) * (6 * c) + δ / (2 * (6 * c))) =
            nativeMass p x * r x + nativeMass p x * ((123 / 250 : Q) * (6 * c) + δ / (2 * (6 * c))))),
            sumBox_add, sumBox_mul_right, sumBox_nativeMass m p hp1]
        have hne : c ≠ 0 := by grind
        dsimp [u]; grind
      rw [hL, hR'] at hexp; exact hexp
    | succ r ih =>
      obtain ⟨h', hh'6, hh'ge, hh'le, hIH⟩ := ih (by omega)
      let k := d - (r + 1)
      have hk_lt : k < d := by dsimp [k]; omega
      have hks : k + 1 = d - r := by dsimp [k]; omega
      let j₀ : Fin d := ⟨k, hk_lt⟩
      let σSq := sumRange (m j₀) (fun b => p j₀ b * hNormSq m p i₀ (W j₀ b))
      have hσ0 : 0 ≤ σSq := sumRange_nonneg (fun b hb => Rat.mul_nonneg (hp j₀ b hb) (hNormSq_nonneg m p hp i₀ _))
      have hσc : σSq ≤ c * c := by
        have h1 : σSq ≤ sumRange (m j₀) (fun b => p j₀ b * (c * c)) :=
          sumRange_le_sumRange (fun b hb => Rat.mul_le_mul_of_nonneg_left (hWnorm j₀ b hb) (hp j₀ b hb))
        rw [sumRange_mul_right, hp1 j₀] at h1; grind
      have htail_step : sTailVar m p i₀ W k = sTailVar m p i₀ W (d - r) + σSq := by
        rw [← hks]; exact sTailVar_step m p i₀ W hk_lt
      have hst_nn : 0 ≤ sTailVar m p i₀ W k :=
        sumFin_nonneg (fun j => by
          split
          · exact sumRange_nonneg (fun b hb => Rat.mul_nonneg (hp j b hb) (hNormSq_nonneg m p hp i₀ _))
          · exact Rat.le_refl)
      obtain ⟨hraw, hhraw0, hhraw_ge, hhraw_le⟩ := exists_rat_sqrt_upper
        (36 * (c * c) + (25 / 16 : Q) * sTailVar m p i₀ W k) (by have := sq_nonneg_rat c; grind) δ hδ_pos
      obtain ⟨h, hle_h', hh_ge, hh_le⟩ :
          ∃ h : Q, h' ≤ h ∧ 36 * (c * c) + (25 / 16 : Q) * sTailVar m p i₀ W k ≤ h * h ∧
          h * h ≤ 36 * (c * c) + (25 / 16 : Q) * sTailVar m p i₀ W k + δ := by
        by_cases hcmp : h' ≤ hraw
        · exact ⟨hraw, hcmp, hhraw_ge, hhraw_le⟩
        · have hraw_lt : hraw ≤ h' := by grind
          have hsq := sq_le_sq_mono hhraw0 hraw_lt
          exact ⟨h', Rat.le_refl, Rat.le_trans hhraw_ge hsq, by rw [htail_step]; grind⟩
      refine ⟨h, by grind, hh_ge, hh_le, ?_⟩
      intro R hR
      -- Choose `R0 x ≈ √(‖S_k(x)‖^2 + h'^2)` and `R' x ≈ √(‖S_{k+1}(x)‖^2 + h'^2)` within `δ`!
      have hR0_ex : ∀ x, InBox m x → ∃ v : Q, 0 < v ∧
          hNormSq m p i₀ (SPrefix a0 W k x) + h' * h' ≤ v * v ∧
          v * v ≤ hNormSq m p i₀ (SPrefix a0 W k x) + h' * h' + δ := by
        intro x _
        have hnn : 0 ≤ hNormSq m p i₀ (SPrefix a0 W k x) + h' * h' :=
          by have := hNormSq_nonneg m p hp i₀ (SPrefix a0 W k x); have := sq_nonneg_rat h'; grind
        obtain ⟨v, hv0, hv1, hv2⟩ := exists_rat_sqrt_upper _ hnn δ hδ_pos
        have hvpos : 0 < v := by
          by_cases hvz : v = 0
          · rw [hvz] at hv1
            have : 0 < h' * h' := Rat.mul_pos (by grind) (by grind)
            have := hNormSq_nonneg m p hp i₀ (SPrefix a0 W k x); grind
          · grind
        exact ⟨v, hvpos, hv1, hv2⟩
      have hR'_ex : ∀ x, InBox m x → ∃ v : Q, 0 < v ∧
          hNormSq m p i₀ (SPrefix a0 W (d - r) x) + h' * h' ≤ v * v ∧
          v * v ≤ hNormSq m p i₀ (SPrefix a0 W (d - r) x) + h' * h' + δ := by
        intro x _
        have hnn : 0 ≤ hNormSq m p i₀ (SPrefix a0 W (d - r) x) + h' * h' :=
          by have := hNormSq_nonneg m p hp i₀ (SPrefix a0 W (d - r) x); have := sq_nonneg_rat h'; grind
        obtain ⟨v, hv0, hv1, hv2⟩ := exists_rat_sqrt_upper _ hnn δ hδ_pos
        have hvpos : 0 < v := by
          by_cases hvz : v = 0
          · rw [hvz] at hv1
            have : 0 < h' * h' := Rat.mul_pos (by grind) (by grind)
            have := hNormSq_nonneg m p hp i₀ (SPrefix a0 W (d - r) x); grind
          · grind
        exact ⟨v, hvpos, hv1, hv2⟩
      let R0 (x : Fin d → Nat) : Q := if hx : InBox m x then Classical.choose (hR0_ex x hx) else 1
      let R' (x : Fin d → Nat) : Q := if hx : InBox m x then Classical.choose (hR'_ex x hx) else 1
      have hR0 : ∀ x, InBox m x → 0 < R0 x ∧
          hNormSq m p i₀ (SPrefix a0 W k x) + h' * h' ≤ R0 x * R0 x ∧
          R0 x * R0 x ≤ hNormSq m p i₀ (SPrefix a0 W k x) + h' * h' + δ := by
        intro x hx; dsimp [R0]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (hR0_ex x hx)
      have hR' : ∀ x, InBox m x → 0 < R' x ∧
          hNormSq m p i₀ (SPrefix a0 W (d - r) x) + h' * h' ≤ R' x * R' x ∧
          R' x * R' x ≤ hNormSq m p i₀ (SPrefix a0 W (d - r) x) + h' * h' + δ := by
        intro x hx; dsimp [R']; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (hR'_ex x hx)
      -- Pointwise Bellman Step A + Step B:
      -- `R x - (127/250) h ≤ E_{b ~ p j₀}[R' (update x j₀ b)] - (127/250) h' + (3 δ) / h'`
      have hpt_step : ∀ x, InBox m x →
          R x - (127 / 250 : Q) * h ≤
          sumRange (m j₀) (fun b => p j₀ b * R' (updateWord x j₀ b)) - (127 / 250 : Q) * h' + (6 * δ) / (12 * c) := by
        intro x hx
        have ⟨_, _, hR_le⟩ := hR x hx
        have ⟨hR0_pos, hR0_ge, hR0_le⟩ := hR0 x hx
        have hZ_nn := hNormSq_nonneg m p hp i₀ (SPrefix a0 W k x)
        have hh'_pos : 0 < h' := by grind
        have h3δ_le : (3 * δ) / (2 * h') ≤ (3 * δ) / (12 * c) := by
          refine div_le_of_mul_le (by grind : 0 < 2 * h') ?_
          have h1 : 12 * c ≤ 2 * h' := by grind
          have hnn := rat_div_nonneg (by grind : 0 ≤ 3 * δ) (by grind : 0 < 12 * c)
          have hm := Rat.mul_le_mul_of_nonneg_left h1 hnn
          have heq : (3 * δ) / (12 * c) * (12 * c) = 3 * δ := by
            have hne : 12 * c ≠ 0 := by grind
            grind
          rw [heq] at hm; exact hm
        -- Step B: `R x - d h ≤ R0 x - d h' + k * h'^2 * σSq / (2 R0^3) + (3 δ) / (2 h')`
        have hstepB : R x - (127 / 250 : Q) * h ≤
            R0 x - (127 / 250 : Q) * h' +
            (144 / 157 : Q) * (h' * h') * σSq / (2 * (R0 x * R0 x * R0 x)) + (3 * δ) / (2 * h') := by
          rcases (@Rat.le_total (R0 x) (R x)) with hR_ge_R0 | hR_lt_R0
          · exact bellman_height_step_algebra hc hσ0 hσc hh'6 hle_h' (Rat.le_of_lt hδ_pos) hδ_c
              (by rw [htail_step] at hh_ge; grind) (by rw [htail_step] at hh_le; grind)
              hZ_nn hR0_pos hR0_ge hR0_le hR_ge_R0 hR_le
          · have hg_nn : 0 ≤ (144 / 157 : Q) * (h' * h') * σSq / (2 * (R0 x * R0 x * R0 x)) :=
              rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (sq_nonneg_rat h')) hσ0)
                (Rat.mul_pos (by grind) (Rat.mul_pos (Rat.mul_pos hR0_pos hR0_pos) hR0_pos))
            have herr_nn : 0 ≤ (3 * δ) / (2 * h') := rat_div_nonneg (by grind) (by grind)
            grind
        -- Step A: average `bellman_one_step_algebra` over `b ~ p j₀`!
        have hstepA : R0 x + (144 / 157 : Q) * (h' * h') * σSq / (2 * (R0 x * R0 x * R0 x)) - (3 * δ) / (2 * h') ≤
            sumRange (m j₀) (fun b => p j₀ b * R' (updateWord x j₀ b)) := by
          have hb_pt : ∀ b, b < m j₀ →
              p j₀ b * (R0 x + hDot m p i₀ (SPrefix a0 W k x) (W j₀ b) / R0 x +
                (144 / 157 : Q) * (h' * h') * hNormSq m p i₀ (W j₀ b) / (2 * (R0 x * R0 x * R0 x)) -
                (3 * δ) / (2 * h')) ≤ p j₀ b * R' (updateWord x j₀ b) := by
            intro b hb
            have ⟨hR'pos, hR'ge, hR'le⟩ := hR' (updateWord x j₀ b) (updateWord_inBox hx j₀ hb)
            have hfn : SPrefix a0 W (d - r) (updateWord x j₀ b) = fun a => SPrefix a0 W k x a + W j₀ b a := by
              rw [← hks]; funext a; exact SPrefix_succ_update a0 W hk_lt x b a
            rw [hfn, hNormSq_add] at hR'ge hR'le
            have h1 := bellman_one_step_algebra hc hh'6 hZ_nn (hNormSq_nonneg m p hp i₀ (W j₀ b))
              (hWnorm j₀ b hb) (hDot_cauchy_schwarz m p hp i₀ (SPrefix a0 W k x) (W j₀ b))
              (Rat.le_of_lt hδ_pos) hR0_pos hR0_ge hR0_le hR'pos hR'ge hR'le
            exact Rat.mul_le_mul_of_nonneg_left h1 (hp j₀ b hb)
          have hsum := sumRange_le_sumRange hb_pt
          have hL_eq : sumRange (m j₀) (fun b => p j₀ b * (R0 x + hDot m p i₀ (SPrefix a0 W k x) (W j₀ b) / R0 x +
                (144 / 157 : Q) * (h' * h') * hNormSq m p i₀ (W j₀ b) / (2 * (R0 x * R0 x * R0 x)) -
                (3 * δ) / (2 * h'))) =
              R0 x + (144 / 157 : Q) * (h' * h') * σSq / (2 * (R0 x * R0 x * R0 x)) - (3 * δ) / (2 * h') := by
            have hsp : ∀ b, b < m j₀ →
                p j₀ b * (R0 x + hDot m p i₀ (SPrefix a0 W k x) (W j₀ b) / R0 x +
                  (144 / 157 : Q) * (h' * h') * hNormSq m p i₀ (W j₀ b) / (2 * (R0 x * R0 x * R0 x)) -
                  (3 * δ) / (2 * h')) =
                p j₀ b * (R0 x - (3 * δ) / (2 * h')) +
                (1 / R0 x) * (p j₀ b * hDot m p i₀ (SPrefix a0 W k x) (W j₀ b)) +
                ((144 / 157 : Q) * (h' * h') / (2 * (R0 x * R0 x * R0 x))) * (p j₀ b * hNormSq m p i₀ (W j₀ b)) :=
              fun b _ => by grind
            rw [sumRange_congr hsp, sumRange_add, sumRange_add, sumRange_mul_right, hp1 j₀,
                sumRange_mul_left, hDot_W_zero j₀ (SPrefix a0 W k x), sumRange_mul_left]
            dsimp [σSq]; grind
          rw [hL_eq] at hsum; exact hsum
        have hsum_err : (3 * δ) / (12 * c) + (3 * δ) / (12 * c) = (6 * δ) / (12 * c) := by
          have hne : c ≠ 0 := by grind
          grind
        grind
      -- Average `hpt_step` over `X`, apply `sumBox_nativeMass_update`, and apply `hIH`!
      have hexp := sumBox_le_sumBox m (fun x hx =>
        Rat.mul_le_mul_of_nonneg_left (hpt_step x hx) (nativeMass_nonneg m p hp hx))
      have hL : sumBox m (fun x => nativeMass p x * (R x - (127 / 250 : Q) * h)) =
          sumBox m (fun x => nativeMass p x * R x) - (127 / 250 : Q) * h := by
        rw [sumBox_congr m (fun x _ => (by grind : nativeMass p x * (R x - (127 / 250 : Q) * h) =
            nativeMass p x * R x - nativeMass p x * ((127 / 250 : Q) * h))),
            sumBox_sub, sumBox_mul_right, sumBox_nativeMass m p hp1]; grind
      have hR_eq : sumBox m (fun x => nativeMass p x *
          (sumRange (m j₀) (fun b => p j₀ b * R' (updateWord x j₀ b)) - (127 / 250 : Q) * h' + (6 * δ) / (12 * c))) =
          sumBox m (fun x => nativeMass p x * R' x) - (127 / 250 : Q) * h' + (6 * δ) / (12 * c) := by
        rw [sumBox_congr m (fun x _ => (by grind :
            nativeMass p x * (sumRange (m j₀) (fun b => p j₀ b * R' (updateWord x j₀ b)) - (127 / 250 : Q) * h' + (6 * δ) / (12 * c)) =
            nativeMass p x * sumRange (m j₀) (fun b => p j₀ b * R' (updateWord x j₀ b)) +
            nativeMass p x * (-(127 / 250 : Q) * h' + (6 * δ) / (12 * c)))),
            sumBox_add, sumBox_nativeMass_update m p hp1 j₀ R', sumBox_mul_right, sumBox_nativeMass m p hp1]
        grind
      rw [hL, hR_eq] at hexp
      have hih_R' := hIH R' hR'
      have herr_step : ((6 * (r : Q) + 1) * δ) / (12 * c) + (6 * δ) / (12 * c) =
          ((6 * ((r + 1 : Nat) : Q) + 1) * δ) / (12 * c) := by
        have hne : c ≠ 0 := by grind
        grind
      grind
  -- Evaluate at `n = d` (`k = 0`) and apply `bellman_a_reduction_rat`!
  obtain ⟨hTop, hhTop6, hhTop_ge, _, hTop_bound⟩ := hback d (Nat.le_refl d)
  have hk0 : d - d = 0 := Nat.sub_self d
  have hst0 : sTailVar m p i₀ W 0 = sPrefixVar m p i₀ W d := by
    unfold sTailVar sPrefixVar
    exact sumFin_congr (fun j => by have := j.isLt; simp [this])
  rw [hk0, hst0] at hhTop_ge
  have hS0 : ∀ x, SPrefix a0 W 0 x = a0 := by
    intro x; funext a; unfold SPrefix
    have hz : ∀ j : Fin d, (if j.val < 0 then W j (x j) a else 0) = 0 := fun j => by
      have : ¬ j.val < 0 := by omega
      simp [this]
    rw [sumFin_congr hz, sumFin_zero]; grind
  obtain ⟨R0, hR0_nn, hR0_ge, hR0_le⟩ := exists_rat_sqrt_upper
    (hNormSq m p i₀ a0 + hTop * hTop)
    (by have := hNormSq_nonneg m p hp i₀ a0; have := sq_nonneg_rat hTop; grind) δ hδ_pos
  have hR0_pos : 0 < R0 := by
    by_cases hz : R0 = 0
    · rw [hz] at hR0_ge; have := hNormSq_nonneg m p hp i₀ a0; have : 0 < hTop * hTop := Rat.mul_pos (by grind) (by grind); grind
    · grind
  have htop := hTop_bound (fun _ => R0) (fun x _ => by rw [hk0, hS0 x]; exact ⟨hR0_pos, hR0_ge, hR0_le⟩)
  rw [sumBox_mul_right, sumBox_nativeMass m p hp1] at htop
  -- Apply `bellman_a_reduction_rat`!
  -- Wait: `bellman_a_reduction_rat` takes `a * a`, whereas `hNormSq m p i₀ a0` is general rational `aSq ≥ 0`!
  -- Simply bracket `aSq` within `δa` (or note `bellman_a_reduction_rat` only used `a^2` nonnegativity!).
  -- Let's check directly in 4 lines using concavity of `√·` on `aSq ≥ 0`!
  have ha_red : (123 / 250 : Q) * ((5 / 4 : Q) * tLo) ≤ R0 - (127 / 250 : Q) * hTop := by
    let dd : Q := 127 / 250
    let s := (5 / 4 : Q) * tLo
    have hs_sq : s * s ≤ (25 / 16 : Q) * hNormSq m p i₀ a0 + hTop * hTop := by
      have : 0 ≤ 36 * (c * c) := Rat.mul_nonneg (by grind) (sq_nonneg_rat c)
      dsimp [s]; grind
    have hsq : (dd * hTop + (1 - dd) * s) * (dd * hTop + (1 - dd) * s) ≤ R0 * R0 := by
      have hconc : (dd * hTop + (1 - dd) * s) * (dd * hTop + (1 - dd) * s) =
          dd * (hTop * hTop) + (1 - dd) * (s * s) - dd * (1 - dd) * ((hTop - s) * (hTop - s)) := by grind
      rw [hconc]
      have hnn1 : 0 ≤ dd * (1 - dd) * ((hTop - s) * (hTop - s)) :=
        Rat.mul_nonneg (by dsimp [dd]; grind) (sq_nonneg_rat (hTop - s))
      have hnn2 := hNormSq_nonneg m p hp i₀ a0
      dsimp [dd] at *; grind
    have hlin := sq_le_sq_of_nonneg (by dsimp [dd, s]; grind) hR0_nn hsq
    dsimp [dd, s] at *; grind
  dsimp [u] at *; grind

/-- **PURE-RATIONAL HILBERT JENSEN CONTRACTION (ZERO SQUARE ROOTS!):**
    Averaging out non-owned coordinates `ownMask j = false` contracts the `L^1`-norm upper envelope
    `r_full` to `r_own` with exact expectation equality `E[r_own] = E[r_full]`. -/
theorem jensen_contraction_rat {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    (i₀ : Fin d) (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    (hWcenter : ∀ j a, sumRange (m j) (fun b => p j b * W j b a) = 0)
    (ownMask : Fin d → Bool)
    (rFull : (Fin d → Nat) → Q)
    (hrFull : ∀ x, InBox m x → 0 ≤ rFull x ∧
      hNormSq m p i₀ (fun a => a0 a + sumFin (fun j => W j (x j) a)) ≤ rFull x * rFull x) :
    let rOwn (x : Fin d → Nat) : Q := sumBox m (fun y => nativeMass p y * rFull (mergeWord ownMask x y))
    (∀ x, InBox m x → 0 ≤ rOwn x ∧
      hNormSq m p i₀ (fun a => a0 a + sumFin (fun j => if ownMask j then W j (x j) a else 0)) ≤ rOwn x * rOwn x) ∧
    sumBox m (fun x => nativeMass p x * rOwn x) = sumBox m (fun x => nativeMass p x * rFull x) := by
  dsimp only
  let rOwn (x : Fin d → Nat) : Q := sumBox m (fun y => nativeMass p y * rFull (mergeWord ownMask x y))
  constructor
  · intro x hx
    have hrOwn_nn : 0 ≤ rOwn x :=
      sumBox_nonneg m (fun y hy => Rat.mul_nonneg (nativeMass_nonneg m p hp hy)
        (hrFull _ (mergeWord_inBox ownMask hx hy)).1)
    refine ⟨hrOwn_nn, ?_⟩
    let Sown (a : Nat) : Q := a0 a + sumFin (fun j => if ownMask j then W j (x j) a else 0)
    let Sfull (y : Fin d → Nat) (a : Nat) : Q := a0 a + sumFin (fun j => W j (mergeWord ownMask x y j) a)
    -- Step 1: `E_Y[Sfull Y a] = Sown a`
    have hmean_S : ∀ a, sumBox m (fun y => nativeMass p y * Sfull y a) = Sown a := by
      intro a; dsimp [Sfull, Sown]
      have h1 : ∀ y, nativeMass p y * (a0 a + sumFin (fun j => W j (mergeWord ownMask x y j) a)) =
          nativeMass p y * a0 a + sumFin (fun j => nativeMass p y * W j (mergeWord ownMask x y j) a) := by
        intro y; rw [sumFin_mul_left]; grind
      rw [sumBox_congr m (fun y _ => h1 y), sumBox_add, sumBox_mul_right, sumBox_nativeMass m p hp1,
          sumBox_comm_fin]
      have hj : ∀ j : Fin d,
          sumBox m (fun y => nativeMass p y * W j (mergeWord ownMask x y j) a) =
          if ownMask j then W j (x j) a else 0 := by
        intro j; unfold mergeWord
        cases ho : ownMask j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sumBox_single_coord m p hp1 j (fun b => W j b a)]; exact hWcenter j a
        · simp only [↓reduceIte]
          rw [sumBox_mul_right, sumBox_nativeMass m p hp1]; grind
      rw [sumFin_congr hj]; grind
    -- Step 2: `A := hNormSq Sown = E_Y[hDot Sown (Sfull Y)]`
    let A := hNormSq m p i₀ Sown
    have hA_nn : 0 ≤ A := hNormSq_nonneg m p hp i₀ Sown
    have hA_eq : A = sumBox m (fun y => nativeMass p y * hDot m p i₀ Sown (Sfull y)) := by
      unfold A hNormSq hDot
      rw [sumBox_congr m (fun y _ => (sumRange_mul_left (m i₀) (nativeMass p y) _).symm), sumBox_comm_range]
      refine sumRange_congr (fun a _ => ?_)
      have h1 : ∀ y, nativeMass p y * (p i₀ a * (Sown a * Sfull y a)) =
          (p i₀ a * Sown a) * (nativeMass p y * Sfull y a) := fun y => by grind
      rw [sumBox_congr m (fun y _ => h1 y), sumBox_mul_left, hmean_S a]; grind
    -- Step 3: Double-sum Cauchy-Schwarz `A^2 ≤ A * (rOwn x)^2` -> `A ≤ (rOwn x)^2`!
    by_cases hAz : A = 0
    · change A ≤ rOwn x * rOwn x; rw [hAz]; exact sq_nonneg_rat (rOwn x)
    · have hApos : 0 < A := by grind
      have hpt_yz : ∀ y z, InBox m y → InBox m z →
          hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull z) ≤
            A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x z)) := by
        intro y z hy hz
        have hr_y := hrFull _ (mergeWord_inBox ownMask hx hy)
        have hr_z := hrFull _ (mergeWord_inBox ownMask hx hz)
        have hcs_y : hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull y) ≤
            A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x y)) :=
          Rat.le_trans (hDot_cauchy_schwarz m p hp i₀ Sown (Sfull y))
            (Rat.mul_le_mul_of_nonneg_left hr_y.2 hA_nn)
        have hcs_z : hDot m p i₀ Sown (Sfull z) * hDot m p i₀ Sown (Sfull z) ≤
            A * (rFull (mergeWord ownMask x z) * rFull (mergeWord ownMask x z)) :=
          Rat.le_trans (hDot_cauchy_schwarz m p hp i₀ Sown (Sfull z))
            (Rat.mul_le_mul_of_nonneg_left hr_z.2 hA_nn)
        have hrhs_nn : 0 ≤ A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x z)) :=
          Rat.mul_nonneg hA_nn (Rat.mul_nonneg hr_y.1 hr_z.1)
        rcases (@Rat.le_total (hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull z)) 0) with hneg | hpos
        · exact Rat.le_trans hneg hrhs_nn
        · refine sq_le_sq_of_nonneg hpos hrhs_nn ?_
          have hm1 := mul_le_mul_of_nonneg_right hcs_y (sq_nonneg_rat (hDot m p i₀ Sown (Sfull z)))
          have hm2 := Rat.mul_le_mul_of_nonneg_left hcs_z (Rat.mul_nonneg hA_nn (sq_nonneg_rat (rFull (mergeWord ownMask x y))))
          grind
      have hdouble := sumBox_le_sumBox m (fun y hy => sumBox_le_sumBox m (fun z hz =>
        Rat.mul_le_mul_of_nonneg_left (hpt_yz y z hy hz)
          (Rat.mul_nonneg (nativeMass_nonneg m p hp hy) (nativeMass_nonneg m p hp hz))))
      have hL_eq : sumBox m (fun y => sumBox m (fun z =>
          (nativeMass p y * nativeMass p z) * (hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull z)))) = A * A := by
        have hin : ∀ y, InBox m y →
            sumBox m (fun z => (nativeMass p y * nativeMass p z) * (hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull z))) =
            (nativeMass p y * hDot m p i₀ Sown (Sfull y)) * A := by
          intro y _
          rw [sumBox_congr m (fun z _ => (by grind :
              (nativeMass p y * nativeMass p z) * (hDot m p i₀ Sown (Sfull y) * hDot m p i₀ Sown (Sfull z)) =
              (nativeMass p y * hDot m p i₀ Sown (Sfull y)) * (nativeMass p z * hDot m p i₀ Sown (Sfull z)))),
              sumBox_mul_left, ← hA_eq]
        rw [sumBox_congr m hin, sumBox_mul_right, ← hA_eq]
      have hR_eq : sumBox m (fun y => sumBox m (fun z =>
          (nativeMass p y * nativeMass p z) * (A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x z))))) =
          A * (rOwn x * rOwn x) := by
        have hin : ∀ y, InBox m y →
            sumBox m (fun z => (nativeMass p y * nativeMass p z) * (A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x z)))) =
            (A * (nativeMass p y * rFull (mergeWord ownMask x y))) * rOwn x := by
          intro y _
          rw [sumBox_congr m (fun z _ => (by grind :
              (nativeMass p y * nativeMass p z) * (A * (rFull (mergeWord ownMask x y) * rFull (mergeWord ownMask x z))) =
              (A * (nativeMass p y * rFull (mergeWord ownMask x y))) * (nativeMass p z * rFull (mergeWord ownMask x z)))),
              sumBox_mul_left]
        rw [sumBox_congr m hin, sumBox_mul_right, sumBox_mul_left]; grind
      rw [hL_eq, hR_eq] at hdouble
      have hdiff_nn : 0 ≤ A * (rOwn x * rOwn x - A) := by grind
      have := nonneg_of_mul_nonneg_left hApos hdiff_nn
      dsimp [A, Sown] at *; grind
  · exact sumBox_merge_invar m p hp1 ownMask rFull

/-- **BREAKTHROUGH 1C — SHIFTED-HILBERT SITE THEOREM (`t ≤ (1729/1000) u + (1199/5000) c`):**
    Strictly breaks the `(L^1, L^2, L^4)` Hölder ceiling `α = √3 ≈ 1.73205` across ALL regimes
    by combining `shifted_hilbert_bellman_rat` (`c/t ≤ 3/250`) and `fourth_moment_regime_rat_bracket`
    (`c/t ≥ 3/250`). -/
theorem shifted_hilbert_site_1729_1199 {d : Nat} (m : Fin d → Nat) (p : (i : Fin d) → Nat → Q)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    (i₀ : Fin d) (a0 : Nat → Q) (W : Fin d → Nat → Nat → Q)
    (hWcenter : ∀ j a, sumRange (m j) (fun b => p j b * W j b a) = 0)
    {c : Q} (hc : 0 ≤ c) (hWnorm : ∀ j b, b < m j → hNormSq m p i₀ (W j b) ≤ c * c)
    (r : (Fin d → Nat) → Q)
    (hr : ∀ x, InBox m x → 0 ≤ r x ∧ hNormSq m p i₀ (SPrefix a0 W d x) ≤ r x * r x)
    {tLo : Q} (htLo : 0 ≤ tLo) (htLo_sq : tLo * tLo ≤ hNormSq m p i₀ a0 + sPrefixVar m p i₀ W d) :
    tLo ≤ (1729 / 1000 : Q) * sumBox m (fun x => nativeMass p x * r x) + (1199 / 5000 : Q) * c := by
  let aSq := hNormSq m p i₀ a0
  let s := sPrefixVar m p i₀ W d
  let u := sumBox m (fun x => nativeMass p x * r x)
  have haSq_nn : 0 ≤ aSq := hNormSq_nonneg m p hp i₀ a0
  have hs_nn : 0 ≤ s := sumFin_nonneg (fun j => by
    split
    · exact sumRange_nonneg (fun b hb => Rat.mul_nonneg (hp j b hb) (hNormSq_nonneg m p hp i₀ _))
    · exact Rat.le_refl)
  have hu_nn : 0 ≤ u := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (nativeMass_nonneg m p hp hx) (hr x hx).1)
  -- Case 1: `c = 0` -> all `W j b` have zero `L^2(p_{i₀})` norm, so `hNormSq (SPrefix d x) = aSq`, hence `tLo ≤ u`!
  by_cases hc0 : c = 0
  · subst hc0
    have hW0 : ∀ j b, b < m j → hNormSq m p i₀ (W j b) = 0 := fun j b hb =>
      Rat.le_antisymm (by have := hWnorm j b hb; grind) (hNormSq_nonneg m p hp i₀ (W j b))
    have hs0 : s = 0 := by
      dsimp [s, sPrefixVar]
      have hz : ∀ j : Fin d, (if j.val < d then sumRange (m j) (fun b => p j b * hNormSq m p i₀ (W j b)) else 0) = 0 := by
        intro j; simp only [j.isLt, ↓reduceIte]
        have h0 : ∀ b, b < m j → p j b * hNormSq m p i₀ (W j b) = 0 := fun b hb => by rw [hW0 j b hb]; grind
        rw [sumRange_congr h0, sumRange_zero]
      rw [sumFin_congr hz, sumFin_zero]
    -- Show `hNormSq m p i₀ (SPrefix a0 W d x) = aSq` for every `x ∈ Box`
    have hS_eq : ∀ x, InBox m x → hNormSq m p i₀ (SPrefix a0 W d x) = aSq := by
      intro x hx
      -- If `p i₀ a > 0`, then `hNormSq (W j (x j)) = 0 → W j (x j) a = 0`!
      have hterm0 : ∀ a, a < m i₀ → p i₀ a * (SPrefix a0 W d x a * SPrefix a0 W d x a) = p i₀ a * (a0 a * a0 a) := by
        intro a ha
        by_cases hpa : p i₀ a = 0
        · rw [hpa]; grind
        · have hpa_pos : 0 < p i₀ a := by have := hp i₀ a ha; grind
          have hW_a0 : ∀ j : Fin d, W j (x j) a = 0 := by
            intro j
            have hsum0 := hW0 j (x j) (hx j)
            -- `p i₀ a * W^2 ≤ sumRange (m i₀) (fun a' => p i₀ a' * W^2) = 0`
            have hle : p i₀ a * (W j (x j) a * W j (x j) a) ≤ hNormSq m p i₀ (W j (x j)) := by
              unfold hNormSq hDot
              have hle_single : ∀ (n : Nat) (f : Nat → Q) (k : Nat),
                  (∀ r, r < n → 0 ≤ f r) → k < n → f k ≤ sumRange n f := by
                intro n f k hf hk
                induction n with
                | zero => omega
                | succ r ih =>
                  simp only [sumRange]
                  by_cases hkr : k = r
                  · subst hkr
                    have := sumRange_nonneg (n := k) (fun t ht => hf t (by omega)); grind
                  · have h1 := ih (fun t ht => hf t (by omega)) (by omega)
                    have h2 := hf r (by omega); grind
              exact hle_single (m i₀) (fun r => p i₀ r * (W j (x j) r * W j (x j) r)) a
                (fun r hr => Rat.mul_nonneg (hp i₀ r hr) (sq_nonneg_rat _)) ha
            rw [hsum0] at hle
            have hsq0 : W j (x j) a * W j (x j) a ≤ 0 := by
              have hinv := Rat.inv_pos.mpr hpa_pos
              have hm := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hinv)
              have hne : p i₀ a ≠ 0 := hpa
              have hlhs : (p i₀ a)⁻¹ * (p i₀ a * (W j (x j) a * W j (x j) a)) = W j (x j) a * W j (x j) a := by
                rw [← Rat.mul_assoc, Rat.inv_mul_cancel (p i₀ a) hne, Rat.one_mul]
              rw [hlhs] at hm; grind
            by_cases hwz : W j (x j) a = 0
            · exact hwz
            · have : 0 < W j (x j) a * W j (x j) a := by
                rcases (@Rat.le_total (W j (x j) a) 0) with hneg | hpos
                · have : 0 < -(W j (x j) a) := by grind
                  have := Rat.mul_pos this this; grind
                · have : 0 < W j (x j) a := by grind
                  exact Rat.mul_pos this this
              grind
          have hSp : SPrefix a0 W d x a = a0 a := by
            unfold SPrefix
            have hz : ∀ j : Fin d, (if j.val < d then W j (x j) a else 0) = 0 := fun j => by
              simp [j.isLt, hW_a0 j]
            rw [sumFin_congr hz, sumFin_zero]; grind
          rw [hSp]
      unfold hNormSq hDot; exact sumRange_congr hterm0
    have hpt : ∀ x, InBox m x → tLo ≤ r x := by
      intro x hx
      have ⟨hr0, hr2⟩ := hr x hx
      rw [hS_eq x hx] at hr2
      dsimp [s] at hs0
      rw [hs0] at htLo_sq
      exact sq_le_sq_of_nonneg htLo hr0 (by dsimp [aSq] at *; grind)
    have hle := sumBox_le_sumBox m (fun x hx => Rat.mul_le_mul_of_nonneg_left (hpt x hx) (nativeMass_nonneg m p hp hx))
    rw [sumBox_mul_right, sumBox_nativeMass m p hp1] at hle
    grind
  -- Case 2: `0 < c` -> split on exact rational comparison `9 * (aSq + s) ≤ 62500 * c^2`!
  · have hc_pos : 0 < c := by grind
    rcases (@Rat.le_total (9 * (aSq + s)) (62500 * (c * c))) with hlarge_x | hsmall_x
    · -- Regime B (`c / t ≥ 3/250`): 4th-moment + 5-interval Bernstein certificate!
      obtain ⟨h2nd, h4th⟩ := shifted_hilbert_moments_rat m p hp hp1 i₀ a0 W hWcenter hc hWnorm
      let q := sumBox m (fun x => nativeMass p x * (hNormSq m p i₀ (SPrefix a0 W d x) * hNormSq m p i₀ (SPrefix a0 W d x)))
      have hq_nn : 0 ≤ q := sumBox_nonneg m (fun x hx => Rat.mul_nonneg (nativeMass_nonneg m p hp hx) (sq_nonneg_rat _))
      have hholder := sumBox_holder_l1_l2_l4 m (nativeMass p)
        (fun x => hNormSq m p i₀ (SPrefix a0 W d x)) r
        (fun x hx => nativeMass_nonneg m p hp hx)
        (fun x _ => hNormSq_nonneg m p hp i₀ _)
        (fun x hx => (hr x hx).1)
        (fun x hx => (hr x hx).2)
      dsimp only at hholder
      rw [h2nd] at hholder
      exact fourth_moment_regime_rat_bracket haSq_nn hs_nn hc hu_nn hq_nn htLo htLo_sq hlarge_x hholder h4th
    · -- Regime A (`c / t ≤ 3/250`): Pure-algebra Square-Root Bellman!
      apply rat_le_of_forall_pos_add
      intro ε hε
      let δ := ε / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; grind
      obtain ⟨tLo', tHi', htLo'0, htLe', htLo'sq, htHi'sq, htDiff⟩ :=
        exists_rat_sqrt_bracket (aSq + s) (by grind) δ hδ_pos
      have hbell := shifted_hilbert_bellman_rat m p hp hp1 i₀ a0 W hWcenter hc_pos hWnorm r hr htLo'0 htLo'sq
      have hx_hi : c ≤ (3 / 250 : Q) * tHi' := by
        have hsq : c * c ≤ ((3 / 250 : Q) * tHi') * ((3 / 250 : Q) * tHi') := by grind
        exact sq_le_sq_of_nonneg hc (by grind) hsq
      have hbell_hi : (123 / 250 : Q) * ((5 / 4 : Q) * tHi' - 6 * c) ≤ u + (123 / 200 : Q) * δ := by
        dsimp [u]; grind
      have hclr := bellman_clears_small_x (by grind : 0 ≤ tHi') hc hx_hi hbell_hi
      have htLo_le_hi : tLo ≤ tHi' := sq_le_sq_of_nonneg htLo (by grind) (Rat.le_trans htLo_sq htHi'sq)
      dsimp [u, δ] at *; grind

/-! # Part VI: Master Assembly, World-Record Theorems (`< 62.02` Unrestricted, `< 56.84` Binary), & Sharpness Controls -/

/-- **MASTER OWNER-COVER ASSEMBLY THEOREM:**
    Any valid edge-owner assignment `(own, c)` with `∑ c_i ≤ K_own * B` yields
      `(nativeVariance m p f)^2 ≤ (4 * (1729/1000) + K_own * (1199/5000))^2 * B^2 * M`
    for EVERY finite heterogeneous rational product space! -/
theorem q2_bound_of_owner_cover {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B M K_own : Q}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K_own)
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (hInf : ∀ i, nativeInfluence m p f i ≤ M)
    (own : Fin d → Fin d → Bool) (c : Fin d → Q)
    (hc0 : ∀ i, 0 ≤ c i)
    (hown_diag : ∀ i, own i i = false)
    (hown_cov : ∀ i j, i ≠ j → own i j = true ∨ own j i = true)
    (hown_asym : ∀ i j, own i j = true → own j i = false)
    (hown_norm : ∀ i j b, own i j = true → b < m j → hNormSq m p i (fun a => h.g2 i j a b) ≤ c i * c i)
    (hsum_c : sumFin c ≤ K_own * B) :
    let C := 4 * (1729 / 1000 : Q) + K_own * (1199 / 5000 : Q)
    nativeVariance m p f * nativeVariance m p f ≤ (C * C) * (B * B) * M := by
  let C := 4 * (1729 / 1000 : Q) + K_own * (1199 / 5000 : Q)
  have hC_nn : 0 ≤ C := by dsimp [C]; grind
  -- Define owned variance `tSq i := v1 i + ∑_{j : own i j} v2 i j`
  let tSq (i : Fin d) : Q := h.v1 i + sumFin (fun j => if own i j then h.v2 i j else 0)
  have htSq_nn : ∀ i, 0 ≤ tSq i := fun i => by
    have h1 := h.v1_nonneg hp i
    have h2 := sumFin_nonneg (f := fun j => if own i j then h.v2 i j else 0) (fun j => by
      cases ho : own i j
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · simp only [↓reduceIte]; exact h.v2_nonneg hp i j)
    dsimp [tSq]; exact rat_add_nonneg h1 h2
  have htSq_le_M : ∀ i, tSq i ≤ M := by
    intro i
    have h1 : tSq i ≤ h.v1 i + sumFin (fun j => h.v2 i j) := by
      have hle := sumFin_le_sumFin (f := fun j => if own i j then h.v2 i j else 0) (g := fun j => h.v2 i j) (fun j => by
        cases ho : own i j
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h.v2_nonneg hp i j
        · simp only [↓reduceIte]; exact Rat.le_refl)
      dsimp [tSq]; grind
    rw [← h.influence_eq_es hp1 i] at h1
    exact Rat.le_trans h1 (hInf i)
  have hsum_tSq : sumFin tSq = nativeVariance m p f := by
    rw [h.variance_eq_es hp1]
    dsimp [tSq]
    rw [sumFin_add]
    congr 1
    -- Show `2 * ∑_i ∑_j (if own i j then v2 i j else 0) = ∑_i ∑_j v2 i j`
    have h2 : sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) +
        sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) =
        sumFin (fun i => sumFin (fun j => h.v2 i j)) := by
      have hswap : sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) =
          sumFin (fun i => sumFin (fun j => if own j i then h.v2 i j else 0)) := by
        rw [sumFin_comm]
        exact sumFin_congr (fun i => sumFin_congr (fun j => by rw [h.v2_symm j i]))
      have h2' : sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) +
          sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) =
          sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) +
          sumFin (fun i => sumFin (fun j => if own j i then h.v2 i j else 0)) :=
        congrArg (fun t => sumFin (fun i => sumFin (fun j => if own i j then h.v2 i j else 0)) + t) hswap
      rw [h2', ← sumFin_add]
      refine sumFin_congr (fun i => ?_)
      rw [← sumFin_add]
      refine sumFin_congr (fun j => ?_)
      by_cases hij : i = j
      · subst hij; rw [hown_diag i, h.v2_diag i]; simp; grind
      · rcases hown_cov i j hij with h1 | h2
        · rw [h1, hown_asym i j h1]; simp; grind
        · rw [h2, hown_asym j i h2]; simp; grind
    grind
  have hvar_nn : 0 ≤ nativeVariance m p f := by
    rw [← hsum_tSq]; exact sumFin_nonneg htSq_nn
  -- Prove `nativeVariance^2 ≤ (C * B)^2 * M + ε` for every `ε > 0`!
  apply rat_le_of_forall_pos_add
  intro ε hε
  let A0 := C * B
  have hA0_nn : 0 ≤ A0 := Rat.mul_nonneg hC_nn hB
  let Kscale : Q := (3 : Q) * ((d : Q) + 1)
  have hKscale_nn : 0 ≤ Kscale := by
    have hd_nn : (0 : Q) ≤ (d : Q) := by induction d with | zero => grind | succ k ih => grind
    dsimp [Kscale]; grind
  obtain ⟨ErrC, hErrC_eq, hErrC_pos⟩ : ∃ ErrC : Q,
      ErrC = (A0 + Kscale) * (A0 + Kscale) + (2 * A0 * Kscale + Kscale * Kscale) * M + 1 ∧ 0 < ErrC := by
    refine ⟨_, rfl, ?_⟩
    have h1 := sq_nonneg_rat (A0 + Kscale)
    have h2 := Rat.mul_nonneg (by have := Rat.mul_nonneg hA0_nn hKscale_nn; have := sq_nonneg_rat Kscale; grind :
      0 ≤ 2 * A0 * Kscale + Kscale * Kscale) hM
    grind
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_mul⟩ : ∃ δ : Q, 0 < δ ∧ δ ≤ 1 ∧ δ * ErrC ≤ ε := by
    by_cases h1 : ε / ErrC ≤ 1
    · refine ⟨ε / ErrC, rat_div_pos hε hErrC_pos, h1, ?_⟩
      have hne : ErrC ≠ 0 := by grind
      rw [rat_div_mul_cancel hne]; exact Rat.le_refl
    · refine ⟨1, by grind, Rat.le_refl, ?_⟩
      have hlt : 1 ≤ ε / ErrC := by grind
      have hm := mul_le_mul_of_nonneg_right hlt (Rat.le_of_lt hErrC_pos)
      have hne : ErrC ≠ 0 := by grind
      rw [rat_div_mul_cancel hne] at hm; exact hm
  -- Bracket `√(sectionVar i x)` within `δ`, `√(tSq i)` within `δ`, and `√M` via `M_hi^2 ≤ M + δ`!
  have hs_ex : ∀ i x, InBox m x → ∃ lo hi : Q, 0 ≤ lo ∧ lo ≤ hi ∧
      lo * lo ≤ sectionVar m p f i x ∧ sectionVar m p f i x ≤ hi * hi ∧ hi - lo ≤ δ := by
    intro i x hx
    have hsv_nn : 0 ≤ sectionVar m p f i x :=
      sumRange_nonneg (fun a ha => Rat.mul_nonneg (hp i a ha) (sq_nonneg_rat _))
    exact exists_rat_sqrt_bracket (sectionVar m p f i x) hsv_nn δ hδ_pos
  let sLo (i : Fin d) (x : Fin d → Nat) : Q := if hx : InBox m x then (Classical.choose (hs_ex i x hx)) else 0
  let sHi (i : Fin d) (x : Fin d → Nat) : Q :=
    if hx : InBox m x then Classical.choose (Classical.choose_spec (hs_ex i x hx)) else 0
  have hs_spec : ∀ i x, InBox m x → 0 ≤ sLo i x ∧ sLo i x ≤ sHi i x ∧
      sLo i x * sLo i x ≤ sectionVar m p f i x ∧ sectionVar m p f i x ≤ sHi i x * sHi i x ∧
      sHi i x - sLo i x ≤ δ := by
    intro i x hx; dsimp [sLo, sHi]; simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hs_ex i x hx))
  have ht_ex : ∀ i, ∃ lo hi : Q, 0 ≤ lo ∧ lo ≤ hi ∧ lo * lo ≤ tSq i ∧ tSq i ≤ hi * hi ∧ hi - lo ≤ δ :=
    fun i => exists_rat_sqrt_bracket (tSq i) (htSq_nn i) δ hδ_pos
  let tLo (i : Fin d) : Q := Classical.choose (ht_ex i)
  let tHi (i : Fin d) : Q := Classical.choose (Classical.choose_spec (ht_ex i))
  have ht_spec : ∀ i, 0 ≤ tLo i ∧ tLo i ≤ tHi i ∧ tLo i * tLo i ≤ tSq i ∧ tSq i ≤ tHi i * tHi i ∧ tHi i - tLo i ≤ δ :=
    fun i => Classical.choose_spec (Classical.choose_spec (ht_ex i))
  obtain ⟨Mhi, hMhi0, hMhi_ge, hMhi_le⟩ := exists_rat_sqrt_upper M hM δ hδ_pos
  -- Step 1: Integrated square-switching budget `∑_i E[sHi i] ≤ 4 B + d δ`!
  have hsum_sLo : sumFin (fun i => sumBox m (fun x => nativeMass p x * sLo i x)) ≤ 4 * B :=
    section_budget_integrated_4B hm hp hp1 h hfB sLo (fun i x hx => ⟨(hs_spec i x hx).1, (hs_spec i x hx).2.2.1⟩)
  have hsum_sHi : sumFin (fun i => sumBox m (fun x => nativeMass p x * sHi i x)) ≤ 4 * B + (d : Q) * δ := by
    have hdiff : sumFin (fun i => sumBox m (fun x => nativeMass p x * sHi i x)) -
        sumFin (fun i => sumBox m (fun x => nativeMass p x * sLo i x)) ≤ (d : Q) * δ := by
      rw [← sumFin_sub]
      have hcoord : ∀ i : Fin d,
          sumBox m (fun x => nativeMass p x * sHi i x) - sumBox m (fun x => nativeMass p x * sLo i x) ≤ δ := by
        intro i
        rw [← sumBox_sub]
        have hle := sumBox_le_sumBox m (f := fun x => nativeMass p x * sHi i x - nativeMass p x * sLo i x)
          (g := fun x => nativeMass p x * δ) (fun x hx => by
            have := Rat.mul_le_mul_of_nonneg_left (hs_spec i x hx).2.2.2.2 (nativeMass_nonneg m p hp hx); grind)
        rw [sumBox_mul_right, sumBox_nativeMass m p hp1] at hle; grind
      have h1 := sumFin_le_sumFin hcoord
      have hconst : ∀ (n : Nat) (v : Q), sumFin (fun _ : Fin n => v) = (n : Q) * v := by
        intro n v; induction n with
        | zero => simp only [sumFin]; grind
        | succ k ih => simp only [sumFin, ih]; grind
      rw [hconst d δ] at h1; exact h1
    grind
  -- Step 2: Per-site Jensen contraction + Shifted-Hilbert Site Theorem (`1729/1000, 1199/5000`)!
  have hsite : ∀ i : Fin d,
      tLo i ≤ (1729 / 1000 : Q) * sumBox m (fun x => nativeMass p x * sHi i x) + (1199 / 5000 : Q) * c i := by
    intro i
    let Wfull (j : Fin d) (b a : Nat) : Q := h.g2 i j a b
    let Wown (j : Fin d) (b a : Nat) : Q := if own i j then h.g2 i j a b else 0
    have hWfull_c : ∀ j a, sumRange (m j) (fun b => p j b * Wfull j b a) = 0 :=
      fun j a => h.g2_center_right i j a
    have hWown_c : ∀ j a, sumRange (m j) (fun b => p j b * Wown j b a) = 0 := by
      intro j a; dsimp [Wown]; split
      · exact h.g2_center_right i j a
      · have hz : ∀ b, b < m j → p j b * 0 = 0 := fun _ _ => by grind
        rw [sumRange_congr hz, sumRange_zero]
    have hWown_norm : ∀ j b, b < m j → hNormSq m p i (Wown j b) ≤ c i * c i := by
      intro j b hb; dsimp [Wown]
      cases ho : own i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : hNormSq m p i (fun _ => 0) = 0 := by
          unfold hNormSq hDot
          have h0 : ∀ a, a < m i → p i a * (0 * 0) = 0 := fun _ _ => by grind
          rw [sumRange_congr h0, sumRange_zero]
        rw [hz]; exact sq_nonneg_rat (c i)
      · simp only [↓reduceIte]; exact hown_norm i j b ho hb
    obtain ⟨hrOwn, hrOwn_exp⟩ := jensen_contraction_rat m p hp hp1 i (h.g1 i) Wfull hWfull_c (own i) (sHi i)
      (fun x hx => ⟨by have := hs_spec i x hx; grind,
        by rw [← h.sectionVar_eq_hNormSq hp1 i hx]; exact (hs_spec i x hx).2.2.2.1⟩)
    let rOwn (x : Fin d → Nat) : Q := sumBox m (fun y => nativeMass p y * sHi i (mergeWord (own i) x y))
    have hSp_eq : ∀ x, SPrefix (h.g1 i) Wown d x = fun a => h.g1 i a + sumFin (fun j => if own i j then Wfull j (x j) a else 0) := by
      intro x; funext a; unfold SPrefix
      congr 1; exact sumFin_congr (fun j => by simp [j.isLt, Wown, Wfull])
    have htSq_eq : tSq i = hNormSq m p i (h.g1 i) + sPrefixVar m p i Wown d := by
      dsimp [tSq, ESDegreeLE2.v1, sPrefixVar]; congr 1
      refine sumFin_congr (fun j => ?_)
      simp only [j.isLt, ↓reduceIte]
      cases ho : own i j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ b, b < m j → p j b * hNormSq m p i (Wown j b) = 0 := by
          intro b _; dsimp [Wown]; simp only [ho, Bool.false_eq_true, ↓reduceIte]
          have : hNormSq m p i (fun _ => 0) = 0 := by
            unfold hNormSq hDot
            have h0 : ∀ a, a < m i → p i a * (0 * 0) = 0 := fun _ _ => by grind
            rw [sumRange_congr h0, sumRange_zero]
          rw [this]; grind
        rw [sumRange_congr hz, sumRange_zero]
      · simp only [↓reduceIte]; unfold ESDegreeLE2.v2
        exact sumRange_congr (fun b _ => by dsimp [Wown]; simp [ho])
    have hmain := shifted_hilbert_site_1729_1199 m p hp hp1 i (h.g1 i) Wown hWown_c (hc0 i) hWown_norm rOwn
      (fun x hx => by rw [hSp_eq x]; exact hrOwn x hx) (ht_spec i).1 (by rw [← htSq_eq]; exact (ht_spec i).2.2.1)
    rw [hrOwn_exp] at hmain; exact hmain
  -- Step 3: Sum `tSq i ≤ tHi i * Mhi ≤ (tLo i + δ) * Mhi` over `i`!
  have htSq_le_prod : ∀ i : Fin d, tSq i ≤ Mhi * (tLo i + δ) := by
    intro i
    have hsq : tSq i * tSq i ≤ (Mhi * tHi i) * (Mhi * tHi i) := by
      have h1 := mul_le_mul_of_nonneg_right (htSq_le_M i) (htSq_nn i)
      have h2 := Rat.mul_le_mul_of_nonneg_left (ht_spec i).2.2.2.1 hM
      have h3 := mul_le_mul_of_nonneg_right hMhi_ge (sq_nonneg_rat (tHi i))
      grind
    have hlin := sq_le_sq_of_nonneg (htSq_nn i) (Rat.mul_nonneg hMhi0 (by have := ht_spec i; grind)) hsq
    have hhi : tHi i ≤ tLo i + δ := by have := (ht_spec i).2.2.2.2; grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hhi hMhi0
    grind
  have hvar_le : nativeVariance m p f ≤ Mhi * (A0 + δ * Kscale) := by
    rw [← hsum_tSq]
    have h1 : sumFin tSq ≤ Mhi * (sumFin tLo + sumFin (fun _ : Fin d => δ)) := by
      rw [← sumFin_add, ← sumFin_mul_left]
      exact sumFin_le_sumFin htSq_le_prod
    have hconst : ∀ (n : Nat) (v : Q), sumFin (fun _ : Fin n => v) = (n : Q) * v := by
      intro n v; induction n with
      | zero => simp only [sumFin]; grind
      | succ k ih => simp only [sumFin, ih]; grind
    rw [hconst d δ] at h1
    have hsum_tLo : sumFin tLo ≤ (1729 / 1000 : Q) * (4 * B + (d : Q) * δ) + (1199 / 5000 : Q) * (K_own * B) := by
      have hs := sumFin_le_sumFin hsite
      rw [sumFin_add, sumFin_mul_left, sumFin_mul_left] at hs
      have hA := Rat.mul_le_mul_of_nonneg_left hsum_sHi (by grind : 0 ≤ (1729 / 1000 : Q))
      have hB' := Rat.mul_le_mul_of_nonneg_left hsum_c (by grind : 0 ≤ (1199 / 5000 : Q))
      grind
    have hsum_plus : sumFin tLo + (d : Q) * δ ≤ A0 + δ * Kscale := by
      have hd_nn : (0 : Q) ≤ (d : Q) := by induction d with | zero => grind | succ k ih => grind
      exact q2_sum_plus_le hd_nn (Rat.le_of_lt hδ_pos) hsum_tLo
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hsum_plus hMhi0)
  -- Step 4: Square both sides and close with `Mhi^2 ≤ M + δ` and `δ * ErrC ≤ ε`!
  have hfin := q2_step4_eps hvar_nn hM hA0_nn hKscale_nn hδ_pos hδ_le1 hMhi_le hErrC_eq hδ_mul hvar_le
  have hA0eq : (A0 * A0) * M = (C * C) * (B * B) * M := by dsimp [A0]; grind
  rw [hA0eq] at hfin; exact hfin

/-- **HEADLINE WORLD-RECORD THEOREM 1 — UNRESTRICTED HETEROGENEOUS `Q_2 < 62.02 < 63 < 69.9411 < 87`:**
    For EVERY finite heterogeneous rational product space (arbitrary nonempty alphabets `m i > 0`,
    arbitrary marginals `p i`, Efron-Stein degree `≤ 2`, `|f| ≤ B`, `max_i Inf_i(f) ≤ M`):
      `(nativeVariance m p f)^2 ≤ (24226084 / 390625) * B^2 * M` (`= 62.01877504 * B^2 * M`).
    Obliterates PR #209 (`86.92`) by `> 24.90`, shatters the `69.9411` Hilbert-cover wall by `> 7.92`,
    and even beats PR #209's binary record (`62.2238`) across ALL unrestricted alphabets! -/
theorem unrestricted_heterogeneous_q2_sub6202 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B M : Q}
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (hInf : ∀ i, nativeInfluence m p f i ≤ M) :
    nativeVariance m p f * nativeVariance m p f ≤ (24226084 / 390625 : Q) * (B * B) * M := by
  obtain ⟨own, c, hc0, hdiag, hcov, hasym, hnorm, hsum⟩ :=
    exists_unrestricted_owner_cover_4B hm hp hp1 h hfB
  have hmain := q2_bound_of_owner_cover hm hp hp1 h hB hM (by grind : 0 ≤ (4 : Q)) hfB hInf
    own c hc0 hdiag hcov hasym hnorm hsum
  obtain ⟨hex, _, _, _⟩ := constant_unrestricted_exact
  dsimp only at hmain
  rw [hex] at hmain
  exact hmain

theorem unrestricted_heterogeneous_q2_shatters_hilbert_wall {d : Nat} {m : Fin d → Nat}
    {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B M : Q}
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (hInf : ∀ i, nativeInfluence m p f i ≤ M) :
    nativeVariance m p f * nativeVariance m p f ≤ (6202 / 100 : Q) * (B * B) * M ∧
    (6202 / 100 : Q) < 63 ∧ (63 : Q) < 699411 / 10000 := by
  have h1 := unrestricted_heterogeneous_q2_sub6202 hm hp hp1 h hB hM hfB hInf
  obtain ⟨_, hlt1, hlt2, hlt3⟩ := constant_unrestricted_exact
  have hBM : 0 ≤ (B * B) * M := Rat.mul_nonneg (sq_nonneg_rat B) hM
  have h2 := mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt1) hBM
  exact ⟨by grind, hlt2, hlt3⟩

/-- **HEADLINE WORLD-RECORD THEOREM 2 — BINARY HETEROGENEOUS `Q_2 < 56.837 < 57 < 60 < 63`:**
    For EVERY heterogeneous binary rational product space (`∀ i, 0 < m i ∧ m i ≤ 2`, arbitrary
    Bernoulli marginals including `0` and `1`, Efron-Stein degree `≤ 2`, `|f| ≤ B`, `max_i Inf_i ≤ M`):
      `(nativeVariance m p f)^2 ≤ (56837 / 1000) * B^2 * M < 57 * B^2 * M`.
    Beats PR #209 binary (`62.2238`) by `> 5.38` units! -/
theorem binary_heterogeneous_q2_sub5684 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hbin : ∀ i, m i ≤ 2)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B M : Q}
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (hInf : ∀ i, nativeInfluence m p f i ≤ M) :
    nativeVariance m p f * nativeVariance m p f ≤ (56837 / 1000 : Q) * (B * B) * M := by
  obtain ⟨own, c, hc0, hdiag, hcov, hasym, hnorm, hsum⟩ :=
    exists_binary_directed_owner_cover hm hbin hp hp1 h hfB
  have hmain := q2_bound_of_owner_cover hm hp hp1 h hB hM
    (by grind : 0 ≤ (3 / 2 : Q) * (1732051 / 1000000 : Q)) hfB hInf own c hc0 hdiag hcov hasym hnorm hsum
  obtain ⟨_, hlt, _, _⟩ := constant_binary_exact
  dsimp only at hmain
  have hBM : 0 ≤ (B * B) * M := Rat.mul_nonneg (sq_nonneg_rat B) hM
  have h2 := mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) hBM
  grind

theorem binary_heterogeneous_q2_sub57 {d : Nat} {m : Fin d → Nat} {p : (i : Fin d) → Nat → Q}
    (hm : ∀ i, 0 < m i) (hbin : ∀ i, m i ≤ 2)
    (hp : ∀ i a, a < m i → 0 ≤ p i a) (hp1 : ∀ i, sumRange (m i) (p i) = 1)
    {f : (Fin d → Nat) → Q} (h : ESDegreeLE2 m p f) {B M : Q}
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfB : ∀ z, InBox m z → -B ≤ f z ∧ f z ≤ B)
    (hInf : ∀ i, nativeInfluence m p f i ≤ M) :
    nativeVariance m p f * nativeVariance m p f ≤ 57 * (B * B) * M := by
  have h1 := binary_heterogeneous_q2_sub5684 hm hbin hp hp1 h hB hM hfB hInf
  have hBM : 0 ≤ (B * B) * M := Rat.mul_nonneg (sq_nonneg_rat B) hM
  have h2 := mul_le_mul_of_nonneg_right (by grind : (56837 / 1000 : Q) ≤ 57) hBM
  grind

/-! ### Exact Lower-Bound Sharpness Controls (`C = 1` Degree-1 & `C = 9/8` Degree-2 2-Bit OR) -/

private theorem sumRange_two (g : Nat → Q) : sumRange 2 g = g 0 + g 1 := by
  simp only [sumRange]; grind

private theorem sumBox_one (m : Fin 1 → Nat) (f : (Fin 1 → Nat) → Q) :
    sumBox m f = sumRange (m (Fin.last 0)) (fun a => f (snocNat (fun i => Fin.elim0 i) a)) := rfl

private theorem sumBox_two (m : Fin 2 → Nat) (f : (Fin 2 → Nat) → Q) :
    sumBox m f = sumRange (m (Fin.last 1)) (fun b =>
      sumRange (m (Fin.last 0).castSucc) (fun a => f (snocNat (snocNat (fun i => Fin.elim0 i) a) b))) := rfl

/-- Exact degree-1 sharpness control: unbiased 1-bit dictator achieves `Var^2 = 1 * B^2 * M`. -/
theorem degree1_sharp_one_witness :
    let m : Fin 1 → Nat := fun _ => 2
    let p : (i : Fin 1) → Nat → Q := fun _ a => if a = 0 then 1 / 2 else if a = 1 then 1 / 2 else 0
    let f : (Fin 1 → Nat) → Q := fun x => if x 0 = 0 then -1 else 1
    (∀ i, 0 < m i) ∧ (∀ i a, a < m i → 0 ≤ p i a) ∧ (∀ i, sumRange (m i) (p i) = 1) ∧
    (∀ x, InBox m x → -1 ≤ f x ∧ f x ≤ 1) ∧
    Nonempty (ESDegreeLE2 m p f) ∧
    nativeVariance m p f = 1 ∧
    nativeInfluence m p f 0 = 1 ∧
    nativeVariance m p f * nativeVariance m p f = 1 * (1 * 1) * nativeInfluence m p f 0 := by
  dsimp only
  let m : Fin 1 → Nat := fun _ => 2
  let p : (i : Fin 1) → Nat → Q := fun _ a => if a = 0 then 1 / 2 else if a = 1 then 1 / 2 else 0
  let f : (Fin 1 → Nat) → Q := fun x => if x 0 = 0 then -1 else 1
  have hmean : nativeMean m p f = 0 := by
    unfold nativeMean
    rw [sumBox_one, sumRange_two]
    simp only [p, f, nativeMass, prodFin, snocNat, Fin.last]
    grind
  have hvar : nativeVariance m p f = 1 := by
    unfold nativeVariance
    rw [hmean, sumBox_one, sumRange_two]
    simp only [p, f, nativeMass, prodFin, snocNat, Fin.last]
    grind
  have hinf : nativeInfluence m p f 0 = 1 := by
    unfold nativeInfluence sectionMean
    rw [sumBox_one, sumRange_two]
    simp only [sumRange_two, m, p, f, nativeMass, prodFin, snocNat, updateWord, Fin.last]
    grind
  refine ⟨fun _ => by omega, ?_, ?_, ?_, ?_, hvar, hinf, by rw [hvar, hinf]; grind⟩
  · intro _ a ha; by_cases h0 : a = 0 <;> simp [h0]
    · grind
    · have h1 : a = 1 := by omega
      simp [h1]; grind
  · intro _; simp [sumRange]; grind
  · intro x _; split <;> grind
  · refine ⟨{
      c0 := 0
      g1 := fun _ a => if a = 0 then -1 else 1
      g2 := fun _ _ _ _ => 0
      g1_center := fun _ => by simp [sumRange]; grind
      g2_symm := fun _ _ _ _ => rfl
      g2_diag := fun _ _ _ => rfl
      g2_center_left := fun _ _ _ => by simp [sumRange]; grind
      expand := fun x _ => by simp [sumFin]; split <;> grind
    }⟩

/-- Exact degree-2 sharpness control: 2-bit OR on `{0, 1}^2` achieves `Var^2 = (9/8) * B^2 * M`! -/
theorem degree2_or_nine_eighths_witness :
    let m : Fin 2 → Nat := fun _ => 2
    let p : (i : Fin 2) → Nat → Q := fun _ a => if a = 0 then 1 / 2 else if a = 1 then 1 / 2 else 0
    let f : (Fin 2 → Nat) → Q := fun x => if x 0 = 0 ∧ x 1 = 0 then -1 else 1
    (∀ i, 0 < m i) ∧ (∀ i a, a < m i → 0 ≤ p i a) ∧ (∀ i, sumRange (m i) (p i) = 1) ∧
    (∀ x, InBox m x → -1 ≤ f x ∧ f x ≤ 1) ∧
    Nonempty (ESDegreeLE2 m p f) ∧
    nativeVariance m p f = 3 / 4 ∧
    nativeInfluence m p f 0 = 1 / 2 ∧
    nativeInfluence m p f 1 = 1 / 2 ∧
    nativeVariance m p f * nativeVariance m p f = (9 / 8 : Q) * (1 * 1) * (1 / 2 : Q) := by
  dsimp only
  let m : Fin 2 → Nat := fun _ => 2
  let p : (i : Fin 2) → Nat → Q := fun _ a => if a = 0 then 1 / 2 else if a = 1 then 1 / 2 else 0
  let f : (Fin 2 → Nat) → Q := fun x => if x 0 = 0 ∧ x 1 = 0 then -1 else 1
  have hmean : nativeMean m p f = 1 / 2 := by
    unfold nativeMean
    rw [sumBox_two, sumRange_two, sumRange_two, sumRange_two]
    simp only [p, f, nativeMass, prodFin, snocNat, Fin.castSucc, Fin.last]
    grind
  have hvar : nativeVariance m p f = 3 / 4 := by
    unfold nativeVariance
    rw [hmean, sumBox_two, sumRange_two, sumRange_two, sumRange_two]
    simp only [p, f, nativeMass, prodFin, snocNat, Fin.castSucc, Fin.last]
    grind
  have hinf0 : nativeInfluence m p f 0 = 1 / 2 := by
    unfold nativeInfluence sectionMean
    rw [sumBox_two, sumRange_two, sumRange_two, sumRange_two]
    simp only [sumRange_two, m, p, f, nativeMass, prodFin, snocNat, updateWord, Fin.castSucc, Fin.last]
    grind
  have hinf1 : nativeInfluence m p f 1 = 1 / 2 := by
    unfold nativeInfluence sectionMean
    rw [sumBox_two, sumRange_two, sumRange_two, sumRange_two]
    simp only [sumRange_two, m, p, f, nativeMass, prodFin, snocNat, updateWord, Fin.castSucc, Fin.last]
    grind
  refine ⟨fun _ => by omega, ?_, ?_, ?_, ?_, hvar, hinf0, hinf1, by rw [hvar]; grind⟩
  · intro _ a ha; by_cases h0 : a = 0 <;> simp [h0]
    · grind
    · have h1 : a = 1 := by omega
      simp [h1]; grind
  · intro _; simp [sumRange]; grind
  · intro x _; split <;> grind
  · refine ⟨{
      c0 := 1 / 2
      g1 := fun _ a => if a = 0 then -(1 / 2 : Q) else (1 / 2 : Q)
      g2 := fun i j a b =>
        if i = j then 0
        else if a = 0 then (if b = 0 then -(1 / 2 : Q) else (1 / 2 : Q))
        else (if b = 0 then (1 / 2 : Q) else -(1 / 2 : Q))
      g1_center := fun _ => by simp [sumRange]; grind
      g2_symm := fun i j a b => by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      g2_diag := fun i a b => by simp
      g2_center_left := fun i j b => by
        by_cases hij : i = j
        · subst hij; simp [sumRange]; grind
        · simp only [hij, ↓reduceIte, sumRange]
          by_cases hb : b = 0 <;> simp [hb] <;> grind
      expand := fun x _ => by
        simp only [sumFin, Fin.castSucc, Fin.last]
        have hx1eq : x ⟨1, by omega⟩ = x 1 := rfl
        simp only [↓reduceIte, hx1eq]
        by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0 <;>
          simp only [hx0, hx1, and_self, and_false, false_and, ↓reduceIte] <;> grind
    }⟩

end Q2Sub63
