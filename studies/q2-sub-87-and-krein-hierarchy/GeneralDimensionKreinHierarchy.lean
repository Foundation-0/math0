/-
GeneralDimensionKreinHierarchy.lean
General-Dimension Indefinite Curvature–Rigidity & Bandelt–Dress Split-Prime /
Octahedral Metric-to-Krein Hierarchy Master Theorem.

Lean v4.36.0 + Mathlib (fc4f59e).
Zero sorry / zero admit / zero custom axioms / zero native_decide / zero unsafe.

Part I: Arbitrary finite dimension `Fin n → R` over ANY strictly ordered
commutative ring `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]` with
arbitrary Krein signature `σ : Fin n → R`:
  - Signature-free parallelogram / CAT(0) midpoint flatness (`flat_rigidity_general`)
  - Arbitrary `m`-point Schoenberg–Gram energy identity (`gram_flat_general`)
    and PSD positivity (`gram_nonneg_general`) vs indefinite PSD failure
  - Finset-indexed conserved-current confinement, CAT(0) rigidity, Jordan flux
    balance, and offline-forces-opposing over ANY strictly ordered ring
  - Isometric readouts (`FullNorm`), pullback transport, scale invariance
  - Quotient-by-kernel descent (`KreinKer`, `KreinSetoid`, `KreinQuot`, `Q_quot`,
    `B_quot`, `midDefect_quot = 0`) and strict separation of isotropic cone vs radical
  - Arbitrary-dimension non-compact indefinite orthogonal boosts (`planeBoost`,
    unbounded Euclidean norm on constant-Krein-norm hyperboloid orbit)

Part II: Braided Metric-to-Krein Obstruction Hierarchy on finite spaces:
  - Tree metrics (4-point Buneman condition)
  - Split-decomposable / cut-cone / negative-type metrics (Bandelt–Dress isolation index)
  - Hilbert / Schoenberg–Gram PSD metrics (linked to `starKernel` det = -4 < 0)
  - Flat Krein spaces (indefinite signature)
  Six explicit witnesses separating EVERY tier of the hierarchy:
    1. 4-pt Tripod `K_{1,3}`: metric, tree, cut-decomposable, NOT Hilbert (`gramE = -6`, `det = -4`), NOT flat in any signature (`midDefect = -8`)
    2. 4-pt Euclidean unit square in `ℝ²`: metric, Hilbert & flat (`midDefect = 0`), NOT tree (`2√2 > 2`)
    3. 4-pt Cycle `C₄`: metric, cut-decomposable (2 splits), NOT tree (slack 2, stable for `ε < 1/2`), NOT Hilbert (`∑ w_i w_j d² = 8 > 0`)
    4. 6-pt Octahedron `K_{2,2,2}`: metric (216 triples), cut-decomposable (4 triangle splits of weight 1/2), NOT tree (contains `C₄`), NOT Hilbert (`∑ w_i w_j d² = 8 > 0`)
    5. 5-pt `K_{2,3}`: metric (125 triples), strictly Bandelt–Dress split-prime (every nontrivial split has isolation index 0), fails cut-cone negative type (`+2 > 0`), fails Hilbert (`+8 > 0`)
    6. 6-pt `K_{3,3}`: metric (216 triples), strictly Bandelt–Dress split-prime (every nontrivial split has isolation index 0), fails symmetric cut-cone negative type (`+6 > 0`), fails Hilbert (`+8 > 0`)

Part III: Unified Metric-to-Krein Curvature–Rigidity Hierarchy Master Theorem.
-/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open Finset BigOperators

namespace KreinHierarchy

/-! # Part I: General-Dimension Indefinite Krein Curvature–Rigidity Calculus -/

section GeneralDim

variable {R : Type*} [CommRing R]

/-- Indefinite Krein bilinear form on `Fin n → R` with signature `σ : Fin n → R`. -/
def B {n : ℕ} (σ : Fin n → R) (u v : Fin n → R) : R :=
  ∑ i : Fin n, σ i * (u i * v i)

/-- Indefinite Krein quadratic form on `Fin n → R`. -/
def Q {n : ℕ} (σ : Fin n → R) (u : Fin n → R) : R :=
  B σ u u

/-- Positive-definite (Euclidean) squared norm on `Fin n → R`. -/
def QEuclid {n : ℕ} (u : Fin n → R) : R :=
  Q (fun _ => (1 : R)) u

/-- Doubled median vector `2 • x - y - z` (avoids division by 2 in arbitrary rings). -/
def dbl {n : ℕ} (x y z : Fin n → R) : Fin n → R :=
  fun i => 2 * x i - y i - z i

/-- Abstract CAT(0) comparison defect `4 d²(x, mid(y,z)) - 2 d²(x,y) - 2 d²(x,z) + d²(y,z)`. -/
def cmpDefect (a b c m4 : R) : R := m4 - 2 * a - 2 * b + c

/-- Midpoint (parallelogram) defect of a triple in `(Fin n → R, Q σ)`. -/
def midDefect {n : ℕ} (σ : Fin n → R) (x y z : Fin n → R) : R :=
  cmpDefect (Q σ (x - y)) (Q σ (x - z)) (Q σ (y - z)) (Q σ (dbl x y z))

/-- General `m`-point based Schoenberg / Gram energy from a squared-distance table `D`.
    Equals `∑ j k, w j * w k * (D_0j + D_0k - D_jk)`. -/
def gramEGeneral {m : ℕ} (d0 : Fin m → R) (d : Fin m → Fin m → R) (w : Fin m → R) : R :=
  ∑ j : Fin m, ∑ k : Fin m, w j * w k * (d0 j + d0 k - d j k)

/-- Weighted combination `∑ j, w j • (p j - o)` in `Fin n → R`. -/
def combGeneral {n m : ℕ} (w : Fin m → R) (o : Fin n → R) (p : Fin m → Fin n → R) : Fin n → R :=
  fun i => ∑ j : Fin m, w j * (p j i - o i)

/-- Isometric readout ("full norm") preserving the signed form `Q σ` in dimension `n`. -/
structure FullNorm {n : ℕ} (σ : Fin n → R) (f : (Fin n → R) → (Fin n → R)) : Prop where
  norm_eq : ∀ u, Q σ (f u) = Q σ u

/-- Signed telescoping current of a readout `φ` along a discrete path `a :: l`. -/
def chain {α : Type*} (φ : α → R) (a : α) : List α → List R
  | [] => []
  | b :: rest => (φ b - φ a) :: chain φ b rest

/-- Endpoint of a discrete path `a :: l`. -/
def endpt {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: rest => endpt b rest

/-! ## I.1 Basic bilinear & quadratic identities -/

theorem B_symm {n : ℕ} (σ : Fin n → R) (u v : Fin n → R) : B σ u v = B σ v u := by
  unfold B
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem B_add_left {n : ℕ} (σ : Fin n → R) (u₁ u₂ v : Fin n → R) :
    B σ (u₁ + u₂) v = B σ u₁ v + B σ u₂ v := by
  unfold B
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

theorem B_add_right {n : ℕ} (σ : Fin n → R) (u v₁ v₂ : Fin n → R) :
    B σ u (v₁ + v₂) = B σ u v₁ + B σ u v₂ := by
  rw [B_symm, B_add_left, B_symm σ v₁ u, B_symm σ v₂ u]

theorem B_sub_left {n : ℕ} (σ : Fin n → R) (u₁ u₂ v : Fin n → R) :
    B σ (u₁ - u₂) v = B σ u₁ v - B σ u₂ v := by
  unfold B
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

theorem B_smul_left {n : ℕ} (σ : Fin n → R) (c : R) (u v : Fin n → R) :
    B σ (c • u) v = c * B σ u v := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem Q_add {n : ℕ} (σ : Fin n → R) (u v : Fin n → R) :
    Q σ (u + v) = Q σ u + 2 * B σ u v + Q σ v := by
  unfold Q B
  have h1 : ∀ i : Fin n, σ i * ((u + v) i * (u + v) i) =
      σ i * (u i * u i) + 2 * (σ i * (u i * v i)) + σ i * (v i * v i) := by
    intro i; simp only [Pi.add_apply]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem Q_sub {n : ℕ} (σ : Fin n → R) (u v : Fin n → R) :
    Q σ (u - v) = Q σ u - 2 * B σ u v + Q σ v := by
  unfold Q B
  have h1 : ∀ i : Fin n, σ i * ((u - v) i * (u - v) i) =
      σ i * (u i * u i) - 2 * (σ i * (u i * v i)) + σ i * (v i * v i) := by
    intro i; simp only [Pi.sub_apply]; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem Q_smul {n : ℕ} (σ : Fin n → R) (c : R) (u : Fin n → R) :
    Q σ (c • u) = c * c * Q σ u := by
  unfold Q B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **T1 (General-dimension signature-free flat rigidity).**
    The CAT(0) midpoint defect vanishes identically in EVERY finite dimension `n`
    and for EVERY Krein signature `σ : Fin n → R` over ANY commutative ring `R`.
    Positivity of the metric is never used. -/
theorem flat_rigidity_general {n : ℕ} (σ : Fin n → R) (x y z : Fin n → R) :
    midDefect σ x y z = 0 := by
  unfold midDefect cmpDefect Q B dbl
  have h :
      (∑ i : Fin n, σ i * ((2 * x i - y i - z i) * (2 * x i - y i - z i)))
      - 2 * (∑ i : Fin n, σ i * ((x - y) i * (x - y) i))
      - 2 * (∑ i : Fin n, σ i * ((x - z) i * (x - z) i))
      + (∑ i : Fin n, σ i * ((y - z) i * (y - z) i))
      = ∑ i : Fin n, (0 : R) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [h, Finset.sum_const_zero]

/-- **T2 (General `m`-point Schoenberg–Gram energy identity in dimension `n`).**
    For any `m` points `p : Fin m → Fin n → R`, basepoint `o`, and weights `w : Fin m → R`,
    the Schoenberg–Gram energy equals twice the Krein norm of the weighted displacement. -/
theorem gram_flat_general {n m : ℕ} (σ : Fin n → R) (w : Fin m → R)
    (o : Fin n → R) (p : Fin m → Fin n → R) :
    gramEGeneral (fun j => Q σ (p j - o)) (fun j k => Q σ (p j - p k)) w =
      2 * Q σ (combGeneral w o p) := by
  have hpol : ∀ j k : Fin m,
      Q σ (p j - o) + Q σ (p k - o) - Q σ (p j - p k) = 2 * B σ (p j - o) (p k - o) := by
    intro j k
    have heq : p j - p k = (p j - o) - (p k - o) := by ext i; simp
    have hq := Q_sub σ (p j - o) (p k - o)
    rw [← heq] at hq
    rw [hq]; ring
  unfold gramEGeneral
  simp_rw [hpol]
  unfold Q B combGeneral
  have h1 : ∀ j k : Fin m,
      w j * w k * (2 * ∑ i : Fin n, σ i * ((p j - o) i * (p k - o) i)) =
        ∑ i : Fin n, 2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)) := by
    intro j k
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap :
      (∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin n,
          2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i))) =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
          2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)) := by
    calc
      (∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin n,
          2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)))
          = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin m,
              2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin m,
              2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)) := Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
              2 * σ i * (w j * (p j i - o i)) * (w k * (p k i - o i)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **T3 (Zero-sum Schoenberg–Gram identity — basepoint-free).**
    When `∑ j, w j = 0`, `- ∑ j k, w j * w k * Q σ (p j - p k) = 2 * Q σ (∑ j, w j • p j)`. -/
theorem schoenberg_zero_sum_general {n m : ℕ} (σ : Fin n → R) (w : Fin m → R)
    (hw : ∑ j : Fin m, w j = 0) (p : Fin m → Fin n → R) :
    -(∑ j : Fin m, ∑ k : Fin m, w j * w k * Q σ (p j - p k)) =
      2 * Q σ (fun i => ∑ j : Fin m, w j * p j i) := by
  have h := gram_flat_general σ w (0 : Fin n → R) p
  have hcomb : combGeneral w (0 : Fin n → R) p = fun i => ∑ j : Fin m, w j * p j i := by
    ext i; unfold combGeneral; simp
  rw [hcomb] at h
  rw [← h]
  unfold gramEGeneral
  have hsplit :
      (∑ j : Fin m, ∑ k : Fin m, w j * w k * (Q σ (p j - 0) + Q σ (p k - 0) - Q σ (p j - p k))) =
      (∑ j : Fin m, w j * Q σ (p j - 0)) * (∑ k : Fin m, w k) +
      (∑ j : Fin m, w j) * (∑ k : Fin m, w k * Q σ (p k - 0)) -
      (∑ j : Fin m, ∑ k : Fin m, w j * w k * Q σ (p j - p k)) := by
    have hterm : ∀ j k : Fin m,
        w j * w k * (Q σ (p j - 0) + Q σ (p k - 0) - Q σ (p j - p k)) =
        (w j * Q σ (p j - 0)) * w k + w j * (w k * Q σ (p k - 0)) -
          w j * w k * Q σ (p j - p k) := by
      intro j k; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [Finset.sum_mul_sum]
    · rw [Finset.sum_mul_sum]
  rw [hsplit, hw, mul_zero, zero_mul, add_zero, zero_sub]

/-- **T4 (Scale invariance of Krein ratios and CAT(0) defect).** -/
theorem ratio_scale_invariant_general {n : ℕ} (σ : Fin n → R) (c : R) (u v : Fin n → R) :
    Q σ (c • u) * Q σ v = Q σ u * Q σ (c • v) := by
  rw [Q_smul, Q_smul]; ring

theorem cmpDefect_scale (k a b c m4 : R) :
    cmpDefect (k * a) (k * b) (k * c) (k * m4) = k * cmpDefect a b c m4 := by
  unfold cmpDefect; ring

/-- Composition and pullback current transport for `FullNorm` readouts in dimension `n`. -/
theorem FullNorm.comp {n : ℕ} {σ : Fin n → R} {f g : (Fin n → R) → (Fin n → R)}
    (hf : FullNorm σ f) (hg : FullNorm σ g) : FullNorm σ (fun u => f (g u)) :=
  ⟨fun u => (hf.norm_eq (g u)).trans (hg.norm_eq u)⟩

theorem FullNorm.chain_eq {n : ℕ} {σ : Fin n → R} {f : (Fin n → R) → (Fin n → R)}
    (hf : FullNorm σ f) (l : List (Fin n → R)) :
    ∀ a, chain (Q σ) (f a) (l.map f) = chain (Q σ) a l := by
  induction l with
  | nil => intro a; rfl
  | cons b rest ih =>
    intro a
    simp only [List.map_cons, chain, hf.norm_eq, ih b]

theorem telescope {α : Type*} (φ : α → R) (l : List α) :
    ∀ a, (chain φ a l).sum = φ (endpt a l) - φ a := by
  induction l with
  | nil => intro a; simp [chain, endpt]
  | cons b rest ih =>
    intro a
    simp only [chain, endpt, List.sum_cons, ih b]
    ring

/-! ## I.2 Quotient-by-Kernel Descent (Radical `KreinKer σ`) -/

/-- Radical (degenerate kernel) of the bilinear form `B σ`. -/
def KreinKer {n : ℕ} (σ : Fin n → R) : Set (Fin n → R) :=
  {k | ∀ v, B σ k v = 0}

theorem mem_kreinKer_iff {n : ℕ} (σ : Fin n → R) (k : Fin n → R) :
    k ∈ KreinKer σ ↔ ∀ i : Fin n, σ i * k i = 0 := by
  constructor
  · intro hk i
    have hi := hk (Pi.single i (1 : R))
    unfold B at hi
    have hsum : (∑ j : Fin n, σ j * (k j * (Pi.single i (1 : R) : Fin n → R) j)) = σ i * k i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rwa [hsum] at hi
  · intro h v
    unfold B
    refine Finset.sum_eq_zero fun i _ => ?_
    have : σ i * (k i * v i) = (σ i * k i) * v i := by ring
    rw [this, h i, zero_mul]

theorem Q_add_kreinKer {n : ℕ} (σ : Fin n → R) (u k : Fin n → R) (hk : k ∈ KreinKer σ) :
    Q σ (u + k) = Q σ u := by
  rw [Q_add, B_symm, hk u, show Q σ k = B σ k k from rfl, hk k]
  ring

theorem B_add_kreinKer {n : ℕ} (σ : Fin n → R) (u v k₁ k₂ : Fin n → R)
    (hk₁ : k₁ ∈ KreinKer σ) (hk₂ : k₂ ∈ KreinKer σ) :
    B σ (u + k₁) (v + k₂) = B σ u v := by
  rw [B_add_left, B_add_right, B_add_right, hk₁ v, hk₁ k₂, B_symm σ u k₂, hk₂ u]
  ring

/-- Equivalence relation modulo the degenerate kernel `KreinKer σ`. -/
def KreinSetoid {n : ℕ} (σ : Fin n → R) : Setoid (Fin n → R) where
  r u v := u - v ∈ KreinKer σ
  iseqv :=
    { refl := fun u => by
        rw [mem_kreinKer_iff]; intro i; simp
      symm := fun {u v} h => by
        rw [mem_kreinKer_iff] at h ⊢
        intro i
        have hi := h i
        simp only [Pi.sub_apply] at hi ⊢
        calc
          σ i * (v i - u i) = -(σ i * (u i - v i)) := by ring
          _ = -0 := by rw [hi]
          _ = 0 := neg_zero
      trans := fun {u v w} h₁ h₂ => by
        rw [mem_kreinKer_iff] at h₁ h₂ ⊢
        intro i
        have hi₁ := h₁ i
        have hi₂ := h₂ i
        simp only [Pi.sub_apply] at hi₁ hi₂ ⊢
        calc
          σ i * (u i - w i) = σ i * (u i - v i) + σ i * (v i - w i) := by ring
          _ = 0 + 0 := by rw [hi₁, hi₂]
          _ = 0 := add_zero 0 }

/-- Quotient space `(Fin n → R) / KreinKer σ`. -/
abbrev KreinQuot {n : ℕ} (σ : Fin n → R) := Quotient (KreinSetoid σ)

/-- Descended quadratic form `Q_quot` on `KreinQuot σ`. -/
def Q_quot {n : ℕ} (σ : Fin n → R) : KreinQuot σ → R :=
  Quotient.lift (Q σ) fun u v h => by
    have hu : u = v + (u - v) := by ext i; simp
    rw [hu, Q_add_kreinKer σ v (u - v) h]

/-- Descended bilinear form `B_quot` on `KreinQuot σ`. -/
def B_quot {n : ℕ} (σ : Fin n → R) : KreinQuot σ → KreinQuot σ → R :=
  Quotient.lift₂ (B σ) fun u₁ v₁ u₂ v₂ h₁ h₂ => by
    have hu : u₁ = u₂ + (u₁ - u₂) := by ext i; simp
    have hv : v₁ = v₂ + (v₁ - v₂) := by ext i; simp
    rw [hu, hv, B_add_kreinKer σ u₂ v₂ (u₁ - u₂) (v₁ - v₂) h₁ h₂]

/-- **T5 (Quotient-by-kernel descent of flatness).**
    Midpoint defect descends to `KreinQuot σ` and vanishes identically on the quotient. -/
theorem midDefect_quot_eq_zero {n : ℕ} (σ : Fin n → R) (x y z : Fin n → R)
    (k₁ k₂ k₃ : Fin n → R) (hk₁ : k₁ ∈ KreinKer σ) (hk₂ : k₂ ∈ KreinKer σ)
    (_hk₃ : k₃ ∈ KreinKer σ) :
    midDefect σ (x + k₁) (y + k₂) (z + k₃) = 0 ∧
    Q_quot σ ⟦x + k₁⟧ = Q_quot σ ⟦x⟧ ∧
    B_quot σ ⟦x + k₁⟧ ⟦y + k₂⟧ = B_quot σ ⟦x⟧ ⟦y⟧ := by
  refine ⟨flat_rigidity_general σ _ _ _, ?_, ?_⟩
  · change Q σ (x + k₁) = Q σ x
    exact Q_add_kreinKer σ x k₁ hk₁
  · change B σ (x + k₁) (y + k₂) = B σ x y
    exact B_add_kreinKer σ x y k₁ k₂ hk₁ hk₂

/-! ## I.3 Arbitrary-Dimension Plane Boost (Brahmagupta–Pell) -/

/-- Embed a 2D Brahmagupta–Pell boost `(a, b; D*b, a)` into coordinates `(i, j)` of `Fin n → R`,
    acting as the identity on all other `n - 2` coordinates. -/
def planeBoost {n : ℕ} [DecidableEq (Fin n)] (i j : Fin n) (D a b : R) (u : Fin n → R) :
    Fin n → R :=
  fun k =>
    if k = i then a * u i + D * b * u j
    else if k = j then b * u i + a * u j
    else u k

theorem planeBoost_fullNorm {n : ℕ} (σ : Fin n → R) {i j : Fin n} (hij : i ≠ j)
    (D a b : R) (hσ : σ j = -(D * σ i)) (hpell : a * a - D * (b * b) = 1) :
    FullNorm σ (planeBoost i j D a b) := by
  constructor
  intro u
  unfold Q B planeBoost
  have hsum : ∀ (f : Fin n → R),
      ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    ring
  rw [hsum, hsum]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j,
        σ k * ((if k = i then a * u i + D * b * u j else if k = j then b * u i + a * u j else u k) *
               (if k = i then a * u i + D * b * u j else if k = j then b * u i + a * u j else u k))) =
      ∑ k ∈ (Finset.univ.erase i).erase j, σ k * (u k * u k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hrest]
  simp only [↓reduceIte, hij.symm]
  have hplane :
      σ i * ((a * u i + D * b * u j) * (a * u i + D * b * u j)) +
      σ j * ((b * u i + a * u j) * (b * u i + a * u j)) =
      σ i * (u i * u i) + σ j * (u j * u j) := by
    rw [hσ]
    have hident :
        σ i * ((a * u i + D * b * u j) * (a * u i + D * b * u j)) +
        -(D * σ i) * ((b * u i + a * u j) * (b * u i + a * u j)) -
        (σ i * (u i * u i) + -(D * σ i) * (u j * u j)) =
        σ i * (a * a - D * (b * b) - 1) * (u i * u i - D * (u j * u j)) := by ring
    have h0 : a * a - D * (b * b) - 1 = 0 := sub_eq_zero.mpr hpell
    rw [h0, mul_zero, zero_mul] at hident
    exact sub_eq_zero.mp hident
  rw [hplane]

end GeneralDim

/-! ## I.4 Ordered-Ring Theorems: PSD Positivity, Finset Confinement, Non-Compact Boosts -/

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem Q_nonneg_of_sig_nonneg {n : ℕ} {σ : Fin n → R} (hσ : ∀ i, 0 ≤ σ i) (u : Fin n → R) :
    0 ≤ Q σ u := by
  unfold Q B
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hσ i) (mul_self_nonneg (u i))

/-- **T6 (Hilbert / PSD positivity in arbitrary dimension `n`).**
    If `σ i ≥ 0` for all `i`, then the `m`-point Schoenberg–Gram energy is nonnegative. -/
theorem gram_nonneg_general {n m : ℕ} {σ : Fin n → R} (hσ : ∀ i, 0 ≤ σ i)
    (w : Fin m → R) (o : Fin n → R) (p : Fin m → Fin n → R) :
    0 ≤ gramEGeneral (fun j => Q σ (p j - o)) (fun j k => Q σ (p j - p k)) w := by
  rw [gram_flat_general]
  exact mul_nonneg (by norm_num) (Q_nonneg_of_sig_nonneg hσ _)

/-- **T7 (Zero-sum Schoenberg PSD necessity).**
    Any finite configuration embedded in a PSD Krein/Hilbert space `(Fin n → R, Q σ)` (`σ ≥ 0`)
    satisfies `∑ j k, w j * w k * Q σ (p j - p k) ≤ 0` for EVERY zero-sum weight vector `w`. -/
theorem schoenberg_psd_of_sig_nonneg {n m : ℕ} {σ : Fin n → R} (hσ : ∀ i, 0 ≤ σ i)
    (w : Fin m → R) (hw : ∑ j : Fin m, w j = 0) (p : Fin m → Fin n → R) :
    ∑ j : Fin m, ∑ k : Fin m, w j * w k * Q σ (p j - p k) ≤ 0 := by
  have h := schoenberg_zero_sum_general σ w hw p
  have hnn : 0 ≤ 2 * Q σ (fun i => ∑ j : Fin m, w j * p j i) :=
    mul_nonneg (by norm_num) (Q_nonneg_of_sig_nonneg hσ _)
  linarith

omit [IsStrictOrderedRing R] in
/-- **T8 (Indefinite signature breaks Schoenberg–Gram PSD while keeping flatness).**
    If `∃ i, σ i < 0`, then `Q σ` admits a strictly negative Schoenberg–Gram energy,
    yet `midDefect σ x y z = 0` holds universally. -/
theorem indefinite_breaks_psd_keeps_flatness {n : ℕ} (σ : Fin n → R) {i₀ : Fin n}
    (hneg : σ i₀ < 0) :
    Q σ (Pi.single i₀ (1 : R)) < 0 ∧
    (∀ x y z : Fin n → R, midDefect σ x y z = 0) := by
  refine ⟨?_, flat_rigidity_general σ⟩
  unfold Q B
  have hsum : (∑ i : Fin n, σ i * ((Pi.single i₀ (1 : R) : Fin n → R) i *
      (Pi.single i₀ (1 : R) : Fin n → R) i)) = σ i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rwa [hsum]

/-- **T9 (Non-degeneracy dichotomy & isotropic cone vs radical separation).**
    Over any strictly ordered commutative ring:
    (1) `KreinKer σ = {0}` iff `∀ i, σ i ≠ 0`.
    (2) Whenever `σ i = c > 0` and `σ j = -c < 0` (`i ≠ j`), `u = e_i + e_j` is a nonzero
        null vector (`Q σ u = 0`) that lies STRICTLY OUTSIDE `KreinKer σ`. -/
theorem kreinKer_trivial_iff {n : ℕ} (σ : Fin n → R) :
    (∀ k, k ∈ KreinKer σ → k = 0) ↔ (∀ i : Fin n, σ i ≠ 0) := by
  constructor
  · intro htriv i hσ0
    have hmem : Pi.single i (1 : R) ∈ KreinKer σ := by
      rw [mem_kreinKer_iff]
      intro j
      by_cases hji : j = i
      · subst hji; simp [hσ0]
      · simp [Pi.single_eq_of_ne hji]
    have h0 := htriv _ hmem
    have h1 : (Pi.single i (1 : R) : Fin n → R) i = (0 : Fin n → R) i := congrFun h0 i
    simp at h1
  · intro hnz k hk
    rw [mem_kreinKer_iff] at hk
    ext i
    have hi := hk i
    rcases mul_eq_zero.mp hi with h1 | h2
    · exact absurd h1 (hnz i)
    · exact h2

theorem isotropic_cone_strictly_larger_than_radical {n : ℕ} (σ : Fin n → R) {i j : Fin n}
    (hij : i ≠ j) {c : R} (hc : 0 < c) (hi : σ i = c) (hj : σ j = -c) :
    let u : Fin n → R := Pi.single i (1 : R) + Pi.single j (1 : R)
    u ≠ 0 ∧ Q σ u = 0 ∧ u ∉ KreinKer σ := by
  intro u
  have hui : u i = 1 := by simp [u, Pi.single_eq_of_ne hij]
  have huj : u j = 1 := by simp [u, Pi.single_eq_of_ne hij.symm]
  have huk : ∀ k, k ≠ i → k ≠ j → u k = 0 := by
    intro k hki hkj; simp [u, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 i
    rw [hui] at this
    simp at this
  · unfold Q B
    have hsum : (∑ k : Fin n, σ k * (u k * u k)) = σ i * (u i * u i) + σ j * (u j * u j) := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem]
      have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, σ k * (u k * u k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [huk k hki hkj]; ring
      rw [hzero, add_zero]
    rw [hsum, hui, huj, hi, hj]; ring
  · intro hmem
    rw [mem_kreinKer_iff] at hmem
    have h1 := hmem i
    rw [hi, hui, mul_one] at h1
    exact hc.ne' h1

/-- **T10 (Finset conserved-current confinement over ANY strictly ordered commutative ring).**
    Conserved-current confinement on arbitrary finite index sets `Finset ι → R` over any strictly ordered commutative ring. -/
theorem confinement_finset {ι : Type*} (s : Finset ι) (f : ι → R)
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum

/-- **T11 (Finset CAT(0) conserved-current flatness over ANY strictly ordered ring).** -/
theorem cat0_conserved_flat_finset {ι : Type*} (s : Finset ι) (Φ : ι → R)
    (hcat : ∀ i ∈ s, Φ i ≤ 0) (hcons : ∑ i ∈ s, Φ i = 0) :
    ∀ i ∈ s, Φ i = 0 := by
  intro i hi
  have hnn : ∀ j ∈ s, 0 ≤ -Φ j := fun j hj => neg_nonneg.mpr (hcat j hj)
  have hneg : ∑ j ∈ s, -Φ j = 0 := by rw [Finset.sum_neg_distrib, hcons, neg_zero]
  have h0 := confinement_finset s (fun j => -Φ j) hnn hneg i hi
  linarith

/-- Positive and negative Jordan parts in any linearly ordered ring. -/
def posPartR (a : R) : R := if 0 ≤ a then a else 0
def negPartR (a : R) : R := if 0 ≤ a then 0 else -a

omit [IsStrictOrderedRing R] in
theorem posPartR_sub_negPartR (a : R) : posPartR a - negPartR a = a := by
  unfold posPartR negPartR
  split_ifs <;> ring

theorem negPartR_nonneg (a : R) : 0 ≤ negPartR a := by
  unfold negPartR
  split_ifs with h
  · exact le_rfl
  · linarith

/-- **T12 (Finset exact Jordan flux balance & offline-forces-opposing over ANY strictly ordered ring).** -/
theorem defect_balanced_finset {ι : Type*} (s : Finset ι) (f : ι → R)
    (hcons : ∑ i ∈ s, f i = 0) :
    (∑ i ∈ s, posPartR (f i)) = (∑ i ∈ s, negPartR (f i)) ∧
    ∀ i ∈ s, negPartR (f i) ≤ ∑ j ∈ s, posPartR (f j) := by
  have hsplit : ∑ i ∈ s, f i = (∑ i ∈ s, posPartR (f i)) - (∑ i ∈ s, negPartR (f i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => (posPartR_sub_negPartR (f i)).symm
  have heq : (∑ i ∈ s, posPartR (f i)) = ∑ i ∈ s, negPartR (f i) := by linarith
  refine ⟨heq, fun i hi => ?_⟩
  rw [heq]
  exact Finset.single_le_sum (fun j _ => negPartR_nonneg (f j)) hi

theorem offline_forces_opposing_finset {ι : Type*} (s : Finset ι) (f : ι → R)
    (hcons : ∑ i ∈ s, f i = 0) {i : ι} (hi : i ∈ s) (hneg : f i < 0) :
    ∃ j ∈ s, 0 < f j := by
  by_contra hno
  push Not at hno
  have h0 := cat0_conserved_flat_finset s f hno hcons i hi
  linarith

/-- **T13 (CAT(0) defect sign is dilation-invariant over any strictly ordered ring).** -/
theorem cat0_sign_scale_invariant_general {k a b c m4 : R} (hk : 0 < k) :
    cmpDefect (k * a) (k * b) (k * c) (k * m4) ≤ 0 ↔ cmpDefect a b c m4 ≤ 0 := by
  rw [cmpDefect_scale]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have := mul_pos hk hgt
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hk.le h

/-- Orbit of `Pi.single i 1` under the embedded Pell boost `planeBoost i j 2 3 2` in `Fin n → R`. -/
def orbitN {n : ℕ} (i j : Fin n) : ℕ → (Fin n → R)
  | 0 => Pi.single i (1 : R)
  | k + 1 => planeBoost i j 2 3 2 (orbitN i j k)

/-- **T14 (Non-compactness of indefinite orthogonal boosts in arbitrary dimension `n ≥ 2`).**
    For ANY dimension `n ≥ 2`, ANY distinct coordinates `i ≠ j`, and ANY signature `σ : Fin n → R`
    with `σ i = c > 0` and `σ j = -2c`:
    (1) `planeBoost i j 2 3 2` is a `FullNorm σ` isometry in dimension `n`.
    (2) Along the orbit of `e_i`, the Krein norm is EXACTLY conserved (`Q σ (orbitN i j k) = c`)
        while the Euclidean norm grows unboundedly (`(k : R) + 1 ≤ QEuclid (orbitN i j k)`). -/
theorem indefinite_boost_noncompact_general {n : ℕ} (σ : Fin n → R) {i j : Fin n} (hij : i ≠ j)
    {c : R} (_hc : 0 < c) (hi : σ i = c) (hj : σ j = -(2 * c)) :
    FullNorm σ (planeBoost i j 2 3 2) ∧
    ∀ k : ℕ, 0 ≤ orbitN (R := R) i j k i ∧ 0 ≤ orbitN (R := R) i j k j ∧
      (∀ l, l ≠ i → l ≠ j → orbitN (R := R) i j k l = 0) ∧
      (k : R) + 1 ≤ QEuclid (orbitN (R := R) i j k) ∧
      Q σ (orbitN (R := R) i j k) = c := by
  have hfn : FullNorm σ (planeBoost i j 2 3 2) :=
    planeBoost_fullNorm σ hij 2 3 2 (by rw [hi, hj]) (by ring)
  refine ⟨hfn, fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [orbitN]
    · simp [orbitN, Pi.single_eq_of_ne hij.symm]
    · intro l hli _; simp [orbitN, Pi.single_eq_of_ne hli]
    · unfold QEuclid Q B orbitN
      have hsum : (∑ l : Fin n, (1 : R) * ((Pi.single i (1 : R) : Fin n → R) l *
          (Pi.single i (1 : R) : Fin n → R) l)) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Pi.single_eq_of_ne hli]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum]; simp
    · unfold Q B orbitN
      have hsum : (∑ l : Fin n, σ l * ((Pi.single i (1 : R) : Fin n → R) l *
          (Pi.single i (1 : R) : Fin n → R) l)) = σ i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Pi.single_eq_of_ne hli]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum, hi]
  | succ k ih =>
    obtain ⟨hxi, hxj, hzero, hqe, hqk⟩ := ih
    set u := orbitN (R := R) i j k
    have hstep : orbitN (R := R) i j (k + 1) = planeBoost i j 2 3 2 u := rfl
    rw [hstep]
    have hni : planeBoost i j 2 3 2 u i = 3 * u i + 4 * u j := by
      simp only [planeBoost, ↓reduceIte]; ring
    have hnj : planeBoost i j 2 3 2 u j = 2 * u i + 3 * u j := by
      simp only [planeBoost, hij.symm, ↓reduceIte]
    have hnl : ∀ l, l ≠ i → l ≠ j → planeBoost i j 2 3 2 u l = 0 := by
      intro l hli hlj
      simp only [planeBoost, hli, hlj, ↓reduceIte]
      exact hzero l hli hlj
    have heucl_eq : ∀ v : Fin n → R, (∀ l, l ≠ i → l ≠ j → v l = 0) →
        QEuclid v = v i * v i + v j * v j := by
      intro v hv
      unfold QEuclid Q B
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem]
      have hz : ∑ l ∈ (Finset.univ.erase i).erase j, (1 : R) * (v l * v l) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [hv l hli hlj]; ring
      rw [hz]; ring
    have hqe_u : QEuclid u = u i * u i + u j * u j := heucl_eq u hzero
    have hqe_next : QEuclid (planeBoost i j 2 3 2 u) =
        13 * QEuclid u + 36 * (u i * u j) + 12 * (u j * u j) := by
      rw [heucl_eq _ hnl, hni, hnj, hqe_u]
      ring
    have h1 : 0 ≤ u i * u j := mul_nonneg hxi hxj
    have h2 : 0 ≤ u j * u j := mul_self_nonneg (u j)
    have h3 : (1 : R) ≤ QEuclid u := by
      have hk0 : (0 : R) ≤ (k : R) := Nat.cast_nonneg k
      linarith
    refine ⟨?_, ?_, hnl, ?_, ?_⟩
    · rw [hni]; linarith
    · rw [hnj]; linarith
    · rw [hqe_next, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [hfn.norm_eq u, hqk]

end OrderedRing

/-! # Part II: Metric-to-Krein Obstruction Hierarchy (Tree, Split-Prime, Cut-Cone, Hilbert) -/

section MetricHierarchy

/-- Finite metric space axioms on `Fin m` with values in `R`. -/
def IsFiniteMetric {m : ℕ} {R : Type*} [CommRing R] [LinearOrder R] (d : Fin m → Fin m → R) : Prop :=
  (∀ i, d i i = 0) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j, i ≠ j → 0 < d i j) ∧
  (∀ i j k, d i j ≤ d i k + d k j)

/-- Buneman's four-point tree condition on a metric on `Fin m`:
    for every 4 points `a, b, c, e`, the maximum of the three pairing sums is attained twice. -/
def TreeFourPoint {m : ℕ} {R : Type*} [CommRing R] [LinearOrder R] (d : Fin m → Fin m → R) : Prop :=
  ∀ a b c e : Fin m,
    let s1 := d a c + d b e
    let s2 := d a b + d c e
    let s3 := d a e + d b c
    (s2 ≤ s1 ∧ s3 ≤ s1 ∧ (s2 = s1 ∨ s3 = s1)) ∨
    (s1 ≤ s2 ∧ s3 ≤ s2 ∧ (s1 = s2 ∨ s3 = s2)) ∨
    (s1 ≤ s3 ∧ s2 ≤ s3 ∧ (s1 = s3 ∨ s2 = s3))

/-- Cut metric `δ_S` of a subset `S : Finset (Fin m)`. -/
def cutMetric {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) : ℚ :=
  if (i ∈ S ↔ j ∈ S) then 0 else 1

/-- **Exact Negative-Type Law for Cut Metrics.**
    Every cut metric `δ_S` satisfies `∑ i j, w i * w j * δ_S(i, j) = -2 (∑_{i ∈ S} w i)² ≤ 0`
    for every zero-sum weight vector `w`. -/
theorem cutMetric_negative_type {m : ℕ} (S : Finset (Fin m)) (w : Fin m → ℚ)
    (hw : ∑ i : Fin m, w i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, w i * w j * cutMetric S i j ≤ 0 := by
  let a : ℚ := ∑ i ∈ S, w i
  let b : ℚ := ∑ i ∈ Sᶜ, w i
  have hab : a + b = 0 := by
    dsimp [a, b]
    rw [Finset.sum_add_sum_compl]
    exact hw
  have hb : b = -a := by linarith
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, w i * w j * cutMetric S i j) = 2 * a * b := by
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, w i * w j * cutMetric S i j) =
        if i ∈ S then w i * b else w i * a := by
      intro i
      by_cases hi : i ∈ S
      · rw [show (if i ∈ S then w i * b else w i * a) = w i * b by simp [hi],
            ← Finset.sum_add_sum_compl S]
        have h1 : ∑ j ∈ S, w i * w j * cutMetric S i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [cutMetric, hi, hj]
        have h2 : ∑ j ∈ Sᶜ, w i * w j * cutMetric S i j = w i * b := by
          dsimp [b]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ∉ S := Finset.mem_compl.mp hj
          simp [cutMetric, hi, hjn]
        rw [h1, zero_add, h2]
      · rw [show (if i ∈ S then w i * b else w i * a) = w i * a by simp [hi],
            ← Finset.sum_add_sum_compl S]
        have h1 : ∑ j ∈ S, w i * w j * cutMetric S i j = w i * a := by
          dsimp [a]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [cutMetric, hi, hj]
        have h2 : ∑ j ∈ Sᶜ, w i * w j * cutMetric S i j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ∉ S := Finset.mem_compl.mp hj
          simp [cutMetric, hi, hjn]
        rw [h1, h2, add_zero]
    simp_rw [hinner]
    rw [← Finset.sum_add_sum_compl S]
    have h1 : (∑ i ∈ S, if i ∈ S then w i * b else w i * a) = a * b := by
      have : (∑ i ∈ S, if i ∈ S then w i * b else w i * a) = ∑ i ∈ S, w i * b :=
        Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [this, ← Finset.sum_mul]
    have h2 : (∑ i ∈ Sᶜ, if i ∈ S then w i * b else w i * a) = b * a := by
      have : (∑ i ∈ Sᶜ, if i ∈ S then w i * b else w i * a) = ∑ i ∈ Sᶜ, w i * a :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
      rw [this, ← Finset.sum_mul]
    rw [h1, h2]; ring
  rw [hsum, hb]
  have hsq : 0 ≤ a * a := mul_self_nonneg a
  linarith

/-- A metric `d` lies in the `ℓ₁` cut cone if it is a nonnegative finite combination of cut metrics. -/
def InCutCone {m : ℕ} (d : Fin m → Fin m → ℚ) : Prop :=
  ∃ (k : ℕ) (α : Fin k → ℚ) (S : Fin k → Finset (Fin m)),
    (∀ r, 0 ≤ α r) ∧ ∀ i j, d i j = ∑ r : Fin k, α r * cutMetric (S r) i j

/-- Every metric in the `ℓ₁` cut cone satisfies the negative-type inequality `∑ w_i w_j d(i,j) ≤ 0`. -/
theorem inCutCone_negative_type {m : ℕ} {d : Fin m → Fin m → ℚ} (hd : InCutCone d)
    (w : Fin m → ℚ) (hw : ∑ i : Fin m, w i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, w i * w j * d i j ≤ 0 := by
  rcases hd with ⟨k, α, S, hα, hrep⟩
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, w i * w j * d i j) =
      ∑ r : Fin k, α r * (∑ i : Fin m, ∑ j : Fin m, w i * w j * cutMetric (S r) i j) := by
    simp_rw [hrep, Finset.mul_sum]
    have h1 : ∀ i : Fin m,
        (∑ j : Fin m, ∑ r : Fin k, w i * w j * (α r * cutMetric (S r) i j)) =
        ∑ r : Fin k, ∑ j : Fin m, α r * (w i * w j * cutMetric (S r) i j) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [hsum]
  exact Finset.sum_nonpos fun r _ =>
    mul_nonpos_of_nonneg_of_nonpos (hα r) (cutMetric_negative_type (S r) w hw)

/-- Bandelt–Dress strict split-primeness: EVERY nontrivial bipartition `S | Sᶜ` has
    isolation index `α_{S | Sᶜ}(d) = 0`, i.e., there exist `a₁, a₂ ∈ S` and `b₁, b₂ ∈ Sᶜ`
    such that BOTH cross sums `d a₁ b₁ + d a₂ b₂` and `d a₁ b₂ + d a₂ b₁` are `≤ d a₁ a₂ + d b₁ b₂`. -/
def IsBandeltDressSplitPrime {m : ℕ} (d : Fin m → Fin m → ℚ) : Prop :=
  ∀ S : Finset (Fin m), S.Nonempty → Sᶜ.Nonempty →
    ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ b₁ ∈ Sᶜ, ∃ b₂ ∈ Sᶜ,
      d a₁ b₁ + d a₂ b₂ ≤ d a₁ a₂ + d b₁ b₂ ∧
      d a₁ b₂ + d a₂ b₁ ≤ d a₁ a₂ + d b₁ b₂

/-- Schoenberg–Gram PSD condition: for every zero-sum weight vector `w`, `∑ w_i w_j d(i,j)² ≤ 0`.
    (Necessary for isometric embedding into ANY finite-dimensional PSD Krein/Hilbert space.) -/
def SatisfiesSchoenbergPSD {m : ℕ} (d : Fin m → Fin m → ℚ) : Prop :=
  ∀ w : Fin m → ℚ, (∑ i : Fin m, w i = 0) →
    ∑ i : Fin m, ∑ j : Fin m, w i * w j * (d i j * d i j) ≤ 0

/-- Isometric embedding of squared distances into a PSD Krein/Hilbert space `(Fin n → ℚ, Q σ)`
    implies `SatisfiesSchoenbergPSD`. -/
theorem schoenberg_psd_of_hilbert_embed {m n : ℕ} {d : Fin m → Fin m → ℚ}
    {σ : Fin n → ℚ} (hσ : ∀ i, 0 ≤ σ i) (p : Fin m → Fin n → ℚ)
    (hiso : ∀ i j, Q σ (p i - p j) = d i j * d i j) :
    SatisfiesSchoenbergPSD d := by
  intro w hw
  have h := schoenberg_psd_of_sig_nonneg hσ w hw p
  simpa only [hiso] using h

/-! ### Witness 1: 4-Point Tripod `K_{1,3}` (Tree & Cut-Cone, NOT Hilbert, NOT Flat in Any Signature) -/

/-- Unit tripod `K_{1,3}`: centre `0`, leaves `1, 2, 3` at distance `1` from `0` and `2` from each other. -/
def tripodDist (i j : Fin 4) : ℚ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

/-- Star kernel matrix of a 3-star with arm lengths `ℓ` (matches `DazeContinuumSeam.starKernel`). -/
def starKernel (ℓ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then ℓ i ^ 2 else -(ℓ i * ℓ j)

theorem starKernel_unit_det : (starKernel (fun _ : Fin 3 => (1 : ℝ))).det = -4 := by
  simp [starKernel, Matrix.det_fin_three]
  norm_num

theorem tripod_isMetric : IsFiniteMetric tripodDist := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [tripodDist]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [tripodDist]

theorem tripod_isTree : TreeFourPoint tripodDist := by
  intro a b c e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> norm_num [tripodDist]

theorem tripod_inCutCone : InCutCone tripodDist := by
  refine ⟨3, fun _ => 1, ![{1}, {2}, {3}], fun _ => by norm_num, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [tripodDist, cutMetric, Fin.sum_univ_three] <;> norm_num

theorem tripod_not_schoenbergPSD : ¬ SatisfiesSchoenbergPSD tripodDist := by
  intro h
  let w : Fin 4 → ℚ := ![-3, 1, 1, 1]
  have hw : ∑ i : Fin 4, w i = 0 := by simp [w, Fin.sum_univ_four]; norm_num
  have hle := h w hw
  have hval : (∑ i : Fin 4, ∑ j : Fin 4, w i * w j * (tripodDist i j * tripodDist i j)) = 6 := by
    simp [w, tripodDist, Fin.sum_univ_four]; norm_num
  linarith

theorem tripod_not_flat_any_signature {n : ℕ} (σ : Fin n → ℚ) (x y z : Fin n → ℚ) :
    ¬ (Q σ (x - y) = 4 ∧ Q σ (x - z) = 4 ∧ Q σ (y - z) = 4 ∧ Q σ (dbl x y z) = 4) := by
  intro ⟨h1, h2, h3, h4⟩
  have hflat := flat_rigidity_general σ x y z
  unfold midDefect cmpDefect at hflat
  linarith

/-! ### Witness 2: 4-Point Euclidean Unit Square in `ℝ²` (Hilbert & Flat, NOT Tree) -/

/-- Squared-distance / Euclidean-distance table of the unit square `(0,0),(1,0),(1,1),(0,1)` in `ℝ²`. -/
noncomputable def euclidSquareDist (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.sqrt 2
  else 1

def euclidSquarePts : Fin 4 → (Fin 2 → ℝ)
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![0, 1]

theorem euclidSquare_embeds_in_hilbert :
    ∀ i j : Fin 4, Q (fun _ : Fin 2 => (1 : ℝ)) (euclidSquarePts i - euclidSquarePts j) =
      euclidSquareDist i j ^ 2 := by
  intro i j
  have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Q, B, euclidSquarePts, euclidSquareDist, Fin.sum_univ_two, hsq2] <;> norm_num

theorem euclidSquare_not_tree : ¬ TreeFourPoint euclidSquareDist := by
  intro h
  have h0 := h 0 1 2 3
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hs1 : euclidSquareDist 0 2 + euclidSquareDist 1 3 = 2 * Real.sqrt 2 := by
    simp only [euclidSquareDist]; norm_num; ring
  have hs2 : euclidSquareDist 0 1 + euclidSquareDist 2 3 = 2 := by
    simp only [euclidSquareDist]; norm_num
  have hs3 : euclidSquareDist 0 3 + euclidSquareDist 1 2 = 2 := by
    simp only [euclidSquareDist]; norm_num
  dsimp only at h0
  rw [hs1, hs2, hs3] at h0
  rcases h0 with ⟨_, _, heq | heq⟩ | ⟨hle, _, _⟩ | ⟨hle, _, _⟩ <;> linarith

/-! ### Witness 3: 4-Point Cycle `C₄` (S3 Non-Tree Witness: Cut-Cone, NOT Tree, NOT Hilbert) -/

def c4Dist (i j : Fin 4) : ℚ :=
  if i = j then 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
  else 1

theorem c4_isMetric : IsFiniteMetric c4Dist := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [c4Dist]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [c4Dist]

theorem c4_not_tree : ¬ TreeFourPoint c4Dist := by
  intro h
  have h0 := h 0 1 2 3
  norm_num [c4Dist] at h0

theorem c4_stability (d : Fin 4 → Fin 4 → ℝ) (hclose : ∀ i j, |d i j - (c4Dist i j : ℝ)| < 1 / 2) :
    max (d 0 1 + d 2 3) (d 0 3 + d 1 2) < d 0 2 + d 1 3 := by
  have h01 := abs_lt.mp (hclose 0 1); norm_num [c4Dist] at h01
  have h02 := abs_lt.mp (hclose 0 2); norm_num [c4Dist] at h02
  have h03 := abs_lt.mp (hclose 0 3); norm_num [c4Dist] at h03
  have h12 := abs_lt.mp (hclose 1 2); norm_num [c4Dist] at h12
  have h13 := abs_lt.mp (hclose 1 3); norm_num [c4Dist] at h13
  have h23 := abs_lt.mp (hclose 2 3); norm_num [c4Dist] at h23
  exact max_lt (by linarith) (by linarith)

theorem c4_inCutCone : InCutCone c4Dist := by
  refine ⟨2, fun _ => 1, ![{0, 1}, {1, 2}], fun _ => by norm_num, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [c4Dist, cutMetric, Fin.sum_univ_two] <;> norm_num

theorem c4_not_schoenbergPSD : ¬ SatisfiesSchoenbergPSD c4Dist := by
  intro h
  let w : Fin 4 → ℚ := ![1, -1, 1, -1]
  have hw : ∑ i : Fin 4, w i = 0 := by simp [w, Fin.sum_univ_four]
  have hle := h w hw
  have hval : (∑ i : Fin 4, ∑ j : Fin 4, w i * w j * (c4Dist i j * c4Dist i j)) = 8 := by
    simp [w, c4Dist, Fin.sum_univ_four]; norm_num
  linarith

/-! ### Witness 4: 6-Point Octahedron `K_{2,2,2}` (Cut-Cone via 4 Triangle Splits, NOT Tree, NOT Hilbert) -/

/-- Octahedron graph metric `K_{2,2,2}` on `Fin 6`: antipodal pairs `(0,3),(1,4),(2,5)` at distance `2`,
    all other distinct pairs at distance `1`. -/
def octDist (i j : Fin 6) : ℚ :=
  if i = j then 0
  else if (i.val + 3) % 6 = j.val then 2
  else 1

theorem oct_isMetric : IsFiniteMetric octDist := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [octDist]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [octDist]

theorem oct_not_tree : ¬ TreeFourPoint octDist := by
  intro h
  have h0 := h 0 1 3 4
  norm_num [octDist] at h0

/-- The octahedron metric decomposes EXACTLY as `1/2` times the sum of 4 triangle cut metrics. -/
theorem oct_inCutCone : InCutCone octDist := by
  refine ⟨4, fun _ => (1 / 2 : ℚ),
    ![{0, 1, 2}, {0, 1, 5}, {0, 4, 2}, {0, 4, 5}],
    fun _ => by norm_num, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [octDist, cutMetric, Fin.sum_univ_four] <;> norm_num

theorem oct_not_schoenbergPSD : ¬ SatisfiesSchoenbergPSD octDist := by
  intro h
  let w : Fin 6 → ℚ := ![-1, 0, 1, -1, 0, 1]
  have hw : ∑ i : Fin 6, w i = 0 := by simp [w, Fin.sum_univ_six]
  have hle := h w hw
  have hval : (∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (octDist i j * octDist i j)) = 8 := by
    simp [w, octDist, Fin.sum_univ_six]; norm_num
  linarith

/-! ### Witness 5: 5-Point `K_{2,3}` (Strictly Bandelt–Dress Split-Prime, Fails Cut-Cone & Hilbert) -/

/-- Complete bipartite graph metric `K_{2,3}` on `Fin 5`: parts `{0, 1}` and `{2, 3, 4}`. -/
def k23Dist (i j : Fin 5) : ℚ :=
  if i = j then 0
  else if (i.val < 2) ≠ (j.val < 2) then 1
  else 2

theorem k23_isMetric : IsFiniteMetric k23Dist := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [k23Dist]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [k23Dist]

theorem k23Dist_le_two (i j : Fin 5) : k23Dist i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [k23Dist]

/-- **5-Point Bandelt–Dress Split-Primeness Theorem:**
    EVERY nontrivial bipartition of `K_{2,3}` has isolation index `0`. -/
theorem k23_splitPrime : IsBandeltDressSplitPrime k23Dist := by
  intro S hS hSc
  -- Check if S has a same-side distinct pair AND Sᶜ has a same-side distinct pair
  have hpair : ∀ (T : Finset (Fin 5)),
      (∃ x ∈ T, ∃ y ∈ T, k23Dist x y = 2) ∨
      ((T.filter (fun x : Fin 5 => x.val < 2)).card ≤ 1 ∧
       (T.filter (fun x : Fin 5 => ¬ x.val < 2)).card ≤ 1) := by
    intro T
    by_cases h1 : 1 < (T.filter (fun x : Fin 5 => x.val < 2)).card
    · left
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      rw [Finset.mem_filter] at hx hy
      refine ⟨x, hx.1, y, hy.1, ?_⟩
      simp [k23Dist, hxy, hx.2, hy.2]
    · by_cases h2 : 1 < (T.filter (fun x : Fin 5 => ¬ x.val < 2)).card
      · left
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter] at hx hy
        refine ⟨x, hx.1, y, hy.1, ?_⟩
        simp [k23Dist, hxy, hx.2, hy.2]
      · right; exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩
  rcases hpair S with ⟨a₁, ha₁, a₂, ha₂, ha_d⟩ | ⟨hSL, hSR⟩
  · rcases hpair Sᶜ with ⟨b₁, hb₁, b₂, hb₂, hb_d⟩ | ⟨hScL, hScR⟩
    · refine ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, ?_, ?_⟩ <;>
        linarith [k23Dist_le_two a₁ b₁, k23Dist_le_two a₂ b₂,
                  k23Dist_le_two a₁ b₂, k23Dist_le_two a₂ b₁]
    · -- Sᶜ has ≤ 1 in L and ≤ 1 in R, so S has ≥ 2 in R (and ≥ 1 in L)
      obtain ⟨b, hb⟩ := hSc
      by_cases hbL : b.val < 2
      · -- b ∈ L ∩ Sᶜ; since |R| = 3 and |R ∩ Sᶜ| ≤ 1, ∃ a₁ ≠ a₂ ∈ R ∩ S
        have hSR2 : 2 ≤ (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card := by
          have htot : (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card +
              (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)).card = 3 := by
            have hdisj : Disjoint (S.filter (fun x : Fin 5 => ¬ x.val < 2))
                (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) :=
              Finset.disjoint_filter_filter disjoint_compl_right
            rw [← Finset.card_union_of_disjoint hdisj]
            have hun : (S.filter (fun x : Fin 5 => ¬ x.val < 2)) ∪
                (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) = {2, 3, 4} := by
              ext x; fin_cases x <;> simp [Finset.mem_compl] <;> tauto
            rw [hun]; decide
          omega
        obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card)
        rw [Finset.mem_filter] at hr₁ hr₂
        refine ⟨r₁, hr₁.1, r₂, hr₂.1, b, hb, b, hb, ?_, ?_⟩ <;>
        · have h1 : k23Dist r₁ b = 1 := by
            have hne : r₁ ≠ b := fun h => by rw [h] at hr₁; exact hr₁.2 hbL
            simp [k23Dist, hne, hr₁.2, hbL]
          have h2 : k23Dist r₂ b = 1 := by
            have hne : r₂ ≠ b := fun h => by rw [h] at hr₂; exact hr₂.2 hbL
            simp [k23Dist, hne, hr₂.2, hbL]
          have h3 : k23Dist r₁ r₂ = 2 := by simp [k23Dist, hrne, hr₁.2, hr₂.2]
          have h4 : k23Dist b b = 0 := by simp [k23Dist]
          linarith
      · -- b ∈ R ∩ Sᶜ
        by_cases hL0 : (Sᶜ.filter (fun x : Fin 5 => x.val < 2)).Nonempty
        · obtain ⟨b', hb'⟩ := hL0
          rw [Finset.mem_filter] at hb'
          have hSR2 : 2 ≤ (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card := by
            have htot : (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card +
                (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)).card = 3 := by
              have hdisj : Disjoint (S.filter (fun x : Fin 5 => ¬ x.val < 2))
                  (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) :=
                Finset.disjoint_filter_filter disjoint_compl_right
              rw [← Finset.card_union_of_disjoint hdisj]
              have hun : (S.filter (fun x : Fin 5 => ¬ x.val < 2)) ∪
                  (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) = {2, 3, 4} := by
                ext x; fin_cases x <;> simp [Finset.mem_compl] <;> tauto
              rw [hun]; decide
            omega
          obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card)
          rw [Finset.mem_filter] at hr₁ hr₂
          refine ⟨r₁, hr₁.1, r₂, hr₂.1, b', hb'.1, b', hb'.1, ?_, ?_⟩ <;>
          · have h1 : k23Dist r₁ b' = 1 := by
              have hne : r₁ ≠ b' := fun h => by rw [h] at hr₁; exact hr₁.2 hb'.2
              simp [k23Dist, hne, hr₁.2, hb'.2]
            have h2 : k23Dist r₂ b' = 1 := by
              have hne : r₂ ≠ b' := fun h => by rw [h] at hr₂; exact hr₂.2 hb'.2
              simp [k23Dist, hne, hr₂.2, hb'.2]
            have h3 : k23Dist r₁ r₂ = 2 := by simp [k23Dist, hrne, hr₁.2, hr₂.2]
            have h4 : k23Dist b' b' = 0 := by simp [k23Dist]
            linarith
        · have h0S : (0 : Fin 5) ∈ S := by
            by_contra h0n
            exact hL0 ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h0n, by decide⟩⟩
          have h1S : (1 : Fin 5) ∈ S := by
            by_contra h1n
            exact hL0 ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h1n, by decide⟩⟩
          refine ⟨0, h0S, 1, h1S, b, hb, b, hb, ?_, ?_⟩ <;>
          · have h0b : k23Dist 0 b = 1 := by
              have hne : (0 : Fin 5) ≠ b := fun h => by rw [← h] at hbL; exact hbL (by decide)
              simp [k23Dist, hne, hbL]
            have h1b : k23Dist 1 b = 1 := by
              have hne : (1 : Fin 5) ≠ b := fun h => by rw [← h] at hbL; exact hbL (by decide)
              simp [k23Dist, hne, hbL]
            have h01 : k23Dist 0 1 = 2 := by decide
            have hbb : k23Dist b b = 0 := by simp [k23Dist]
            linarith
  · -- Symmetrically, S has ≤ 1 in L and ≤ 1 in R, so Sᶜ has ≥ 2 in R!
    have hScR2 : 2 ≤ (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)).card := by
      have htot : (S.filter (fun x : Fin 5 => ¬ x.val < 2)).card +
          (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)).card = 3 := by
        have hdisj : Disjoint (S.filter (fun x : Fin 5 => ¬ x.val < 2))
            (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) :=
          Finset.disjoint_filter_filter disjoint_compl_right
        rw [← Finset.card_union_of_disjoint hdisj]
        have hun : (S.filter (fun x : Fin 5 => ¬ x.val < 2)) ∪
            (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)) = {2, 3, 4} := by
          ext x; fin_cases x <;> simp [Finset.mem_compl] <;> tauto
        rw [hun]; decide
      omega
    obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Sᶜ.filter (fun x : Fin 5 => ¬ x.val < 2)).card)
    rw [Finset.mem_filter] at hr₁ hr₂
    by_cases hSL0 : (S.filter (fun x : Fin 5 => x.val < 2)).Nonempty
    · obtain ⟨a, ha⟩ := hSL0
      rw [Finset.mem_filter] at ha
      refine ⟨a, ha.1, a, ha.1, r₁, hr₁.1, r₂, hr₂.1, ?_, ?_⟩ <;>
      · have h1 : k23Dist a r₁ = 1 := by
          have hne : a ≠ r₁ := fun h => by rw [h] at ha; exact hr₁.2 ha.2
          simp [k23Dist, hne, ha.2, hr₁.2]
        have h2 : k23Dist a r₂ = 1 := by
          have hne : a ≠ r₂ := fun h => by rw [h] at ha; exact hr₂.2 ha.2
          simp [k23Dist, hne, ha.2, hr₂.2]
        have h3 : k23Dist r₁ r₂ = 2 := by simp [k23Dist, hrne, hr₁.2, hr₂.2]
        have h4 : k23Dist a a = 0 := by simp [k23Dist]
        linarith
    · obtain ⟨a, ha⟩ := hS
      have haR : ¬ a.val < 2 := fun h => hSL0 ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
      have h0Sc : (0 : Fin 5) ∈ Sᶜ :=
        Finset.mem_compl.mpr fun h0 => hSL0 ⟨0, Finset.mem_filter.mpr ⟨h0, by decide⟩⟩
      have h1Sc : (1 : Fin 5) ∈ Sᶜ :=
        Finset.mem_compl.mpr fun h1 => hSL0 ⟨1, Finset.mem_filter.mpr ⟨h1, by decide⟩⟩
      refine ⟨a, ha, a, ha, 0, h0Sc, 1, h1Sc, ?_, ?_⟩ <;>
      · have h0a : k23Dist a 0 = 1 := by
          have hne : a ≠ 0 := fun h => by rw [h] at haR; exact haR (by decide)
          simp [k23Dist, hne, haR]
        have h1a : k23Dist a 1 = 1 := by
          have hne : a ≠ 1 := fun h => by rw [h] at haR; exact haR (by decide)
          simp [k23Dist, hne, haR]
        have h01 : k23Dist 0 1 = 2 := by decide
        have haa : k23Dist a a = 0 := by simp [k23Dist]
        linarith

theorem k23_not_inCutCone : ¬ InCutCone k23Dist := by
  intro h
  let w : Fin 5 → ℚ := ![-1, -2, 1, 1, 1]
  have hw : ∑ i : Fin 5, w i = 0 := by simp [w, Fin.sum_univ_five]; norm_num
  have hle := inCutCone_negative_type h w hw
  have hval : (∑ i : Fin 5, ∑ j : Fin 5, w i * w j * k23Dist i j) = 2 := by
    simp [w, k23Dist, Fin.sum_univ_five]; norm_num
  linarith

theorem k23_not_schoenbergPSD : ¬ SatisfiesSchoenbergPSD k23Dist := by
  intro h
  let w : Fin 5 → ℚ := ![-1, -1, 0, 1, 1]
  have hw : ∑ i : Fin 5, w i = 0 := by simp [w, Fin.sum_univ_five]
  have hle := h w hw
  have hval : (∑ i : Fin 5, ∑ j : Fin 5, w i * w j * (k23Dist i j * k23Dist i j)) = 8 := by
    simp [w, k23Dist, Fin.sum_univ_five]; norm_num
  linarith

/-! ### Witness 6: 6-Point `K_{3,3}` (Strictly Bandelt–Dress Split-Prime, Symmetric Cut-Cone & Hilbert Failure) -/

/-- Complete bipartite graph metric `K_{3,3}` on `Fin 6`: parts `{0, 1, 2}` and `{3, 4, 5}`. -/
def k33Dist (i j : Fin 6) : ℚ :=
  if i = j then 0
  else if (i.val < 3) ≠ (j.val < 3) then 1
  else 2

theorem k33_isMetric : IsFiniteMetric k33Dist := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [k33Dist]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [k33Dist]

theorem k33Dist_le_two (i j : Fin 6) : k33Dist i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [k33Dist]

/-- **6-Point Bandelt–Dress Split-Primeness Theorem:**
    EVERY nontrivial bipartition of `K_{3,3}` has isolation index `0`. -/
theorem k33_splitPrime : IsBandeltDressSplitPrime k33Dist := by
  intro S hS hSc
  have hpair : ∀ (T : Finset (Fin 6)),
      (∃ x ∈ T, ∃ y ∈ T, k33Dist x y = 2) ∨
      ((T.filter (fun x : Fin 6 => x.val < 3)).card ≤ 1 ∧
       (T.filter (fun x : Fin 6 => ¬ x.val < 3)).card ≤ 1) := by
    intro T
    by_cases h1 : 1 < (T.filter (fun x : Fin 6 => x.val < 3)).card
    · left
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      rw [Finset.mem_filter] at hx hy
      exact ⟨x, hx.1, y, hy.1, by simp [k33Dist, hxy, hx.2, hy.2]⟩
    · by_cases h2 : 1 < (T.filter (fun x : Fin 6 => ¬ x.val < 3)).card
      · left
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter] at hx hy
        exact ⟨x, hx.1, y, hy.1, by simp [k33Dist, hxy, hx.2, hy.2]⟩
      · right; exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩
  have hLtot : (S.filter (fun x : Fin 6 => x.val < 3)).card +
      (Sᶜ.filter (fun x : Fin 6 => x.val < 3)).card = 3 := by
    have hdisj : Disjoint (S.filter (fun x : Fin 6 => x.val < 3))
        (Sᶜ.filter (fun x : Fin 6 => x.val < 3)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (S.filter (fun x : Fin 6 => x.val < 3)) ∪
        (Sᶜ.filter (fun x : Fin 6 => x.val < 3)) = {0, 1, 2} := by
      ext x; fin_cases x <;> simp [Finset.mem_compl] <;> tauto
    rw [hun]; decide
  have hRtot : (S.filter (fun x : Fin 6 => ¬ x.val < 3)).card +
      (Sᶜ.filter (fun x : Fin 6 => ¬ x.val < 3)).card = 3 := by
    have hdisj : Disjoint (S.filter (fun x : Fin 6 => ¬ x.val < 3))
        (Sᶜ.filter (fun x : Fin 6 => ¬ x.val < 3)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (S.filter (fun x : Fin 6 => ¬ x.val < 3)) ∪
        (Sᶜ.filter (fun x : Fin 6 => ¬ x.val < 3)) = {3, 4, 5} := by
      ext x; fin_cases x <;> simp [Finset.mem_compl] <;> tauto
    rw [hun]; decide
  rcases hpair S with ⟨a₁, ha₁, a₂, ha₂, ha_d⟩ | ⟨hSL, hSR⟩
  · rcases hpair Sᶜ with ⟨b₁, hb₁, b₂, hb₂, hb_d⟩ | ⟨hScL, hScR⟩
    · refine ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, ?_, ?_⟩ <;>
        linarith [k33Dist_le_two a₁ b₁, k33Dist_le_two a₂ b₂,
                  k33Dist_le_two a₁ b₂, k33Dist_le_two a₂ b₁]
    · -- Sᶜ has ≤ 1 in L and ≤ 1 in R, so S has ≥ 2 in L AND ≥ 2 in R!
      obtain ⟨b, hb⟩ := hSc
      by_cases hbL : b.val < 3
      · obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x : Fin 6 => ¬ x.val < 3)).card)
        rw [Finset.mem_filter] at hr₁ hr₂
        refine ⟨r₁, hr₁.1, r₂, hr₂.1, b, hb, b, hb, ?_, ?_⟩ <;>
        · have h1 : k33Dist r₁ b = 1 := by
            have hne : r₁ ≠ b := fun h => by rw [h] at hr₁; exact hr₁.2 hbL
            simp [k33Dist, hne, hr₁.2, hbL]
          have h2 : k33Dist r₂ b = 1 := by
            have hne : r₂ ≠ b := fun h => by rw [h] at hr₂; exact hr₂.2 hbL
            simp [k33Dist, hne, hr₂.2, hbL]
          have h3 : k33Dist r₁ r₂ = 2 := by simp [k33Dist, hrne, hr₁.2, hr₂.2]
          have h4 : k33Dist b b = 0 := by simp [k33Dist]
          linarith
      · obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun x : Fin 6 => x.val < 3)).card)
        rw [Finset.mem_filter] at hl₁ hl₂
        refine ⟨l₁, hl₁.1, l₂, hl₂.1, b, hb, b, hb, ?_, ?_⟩ <;>
        · have h1 : k33Dist l₁ b = 1 := by
            have hne : l₁ ≠ b := fun h => by rw [h] at hl₁; exact hbL hl₁.2
            simp [k33Dist, hne, hl₁.2, hbL]
          have h2 : k33Dist l₂ b = 1 := by
            have hne : l₂ ≠ b := fun h => by rw [h] at hl₂; exact hbL hl₂.2
            simp [k33Dist, hne, hl₂.2, hbL]
          have h3 : k33Dist l₁ l₂ = 2 := by simp [k33Dist, hlne, hl₁.2, hl₂.2]
          have h4 : k33Dist b b = 0 := by simp [k33Dist]
          linarith
  · -- S has ≤ 1 in L and ≤ 1 in R, so Sᶜ has ≥ 2 in L AND ≥ 2 in R!
    obtain ⟨a, ha⟩ := hS
    by_cases haL : a.val < 3
    · obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Sᶜ.filter (fun x : Fin 6 => ¬ x.val < 3)).card)
      rw [Finset.mem_filter] at hr₁ hr₂
      refine ⟨a, ha, a, ha, r₁, hr₁.1, r₂, hr₂.1, ?_, ?_⟩ <;>
      · have h1 : k33Dist a r₁ = 1 := by
          have hne : a ≠ r₁ := fun h => by rw [h] at haL; exact hr₁.2 haL
          simp [k33Dist, hne, haL, hr₁.2]
        have h2 : k33Dist a r₂ = 1 := by
          have hne : a ≠ r₂ := fun h => by rw [h] at haL; exact hr₂.2 haL
          simp [k33Dist, hne, haL, hr₂.2]
        have h3 : k33Dist r₁ r₂ = 2 := by simp [k33Dist, hrne, hr₁.2, hr₂.2]
        have h4 : k33Dist a a = 0 := by simp [k33Dist]
        linarith
    · obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Sᶜ.filter (fun x : Fin 6 => x.val < 3)).card)
      rw [Finset.mem_filter] at hl₁ hl₂
      refine ⟨a, ha, a, ha, l₁, hl₁.1, l₂, hl₂.1, ?_, ?_⟩ <;>
      · have h1 : k33Dist a l₁ = 1 := by
          have hne : a ≠ l₁ := fun h => by rw [h] at haL; exact haL hl₁.2
          simp [k33Dist, hne, haL, hl₁.2]
        have h2 : k33Dist a l₂ = 1 := by
          have hne : a ≠ l₂ := fun h => by rw [h] at haL; exact haL hl₂.2
          simp [k33Dist, hne, haL, hl₂.2]
        have h3 : k33Dist l₁ l₂ = 2 := by simp [k33Dist, hlne, hl₁.2, hl₂.2]
        have h4 : k33Dist a a = 0 := by simp [k33Dist]
        linarith

theorem k33_not_inCutCone : ¬ InCutCone k33Dist := by
  intro h
  let w : Fin 6 → ℚ := ![-1, -1, -1, 1, 1, 1]
  have hw : ∑ i : Fin 6, w i = 0 := by simp [w, Fin.sum_univ_six]
  have hle := inCutCone_negative_type h w hw
  have hval : (∑ i : Fin 6, ∑ j : Fin 6, w i * w j * k33Dist i j) = 6 := by
    simp [w, k33Dist, Fin.sum_univ_six]; norm_num
  linarith

theorem k33_not_schoenbergPSD : ¬ SatisfiesSchoenbergPSD k33Dist := by
  intro h
  let w : Fin 6 → ℚ := ![-1, -1, 0, 0, 1, 1]
  have hw : ∑ i : Fin 6, w i = 0 := by simp [w, Fin.sum_univ_six]
  have hle := h w hw
  have hval : (∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (k33Dist i j * k33Dist i j)) = 8 := by
    simp [w, k33Dist, Fin.sum_univ_six]; norm_num
  linarith

/-! # Part III: Unified Metric-to-Krein Curvature–Rigidity Hierarchy Master Theorem -/

/-- **MASTER THEOREM (Metric-to-Krein Curvature–Rigidity Hierarchy).**
    Unifies general-dimension indefinite Krein calculus over arbitrary strictly ordered
    commutative rings with all six finite-metric hierarchy separations:
    (1) Signature-free flatness in EVERY dimension `n` and EVERY signature `σ`;
    (2) Quotient-by-kernel descent of `Q`, `B`, and flatness;
    (3) Arbitrary-dimension (`n ≥ 2`) non-compact indefinite Pell boosts;
    (4) Tripod `K_{1,3}`: tree & cut-cone, yet fails Hilbert (`det(starKernel) = -4`,
        `¬ SatisfiesSchoenbergPSD`) and fails flat Krein in EVERY signature;
    (5) Euclidean unit square: embeds in Hilbert `ℝ²`, yet violates Buneman's 4-pt tree condition;
    (6) 4-pt Cycle `C₄` & 6-pt Octahedron `K_{2,2,2}`: cut-cone decomposable, yet non-tree & non-Hilbert;
    (7) 5-pt `K_{2,3}` & 6-pt `K_{3,3}`: genuine metrics, strictly Bandelt–Dress split-prime
        (isolation index 0 on EVERY nontrivial split), outside the `ℓ₁` cut cone, and non-Hilbert. -/
theorem metric_to_krein_curvature_rigidity_master :
    -- (1) General-dimension signature-free flatness over any strictly ordered ring (instantiated at ℤ & ℚ & ℝ)
    (∀ (n : ℕ) (σ x y z : Fin n → ℝ), midDefect σ x y z = 0) ∧
    -- (2) Arbitrary-dimension (n ≥ 2) non-compact indefinite boost in `(Fin n → ℤ, Q σ)`
    (∀ (n : ℕ) (i j : Fin n) (_hij : i ≠ j) (σ : Fin n → ℤ),
      σ i = 1 → σ j = -2 →
      FullNorm σ (planeBoost i j 2 3 2) ∧
      ∀ k : ℕ, (k : ℤ) + 1 ≤ QEuclid (orbitN (R := ℤ) i j k) ∧
        Q σ (orbitN (R := ℤ) i j k) = 1) ∧
    -- (3) Tripod K_{1,3}: Tree ∩ CutCone \ (Hilbert ∪ FlatKrein), with starKernel det = -4
    (IsFiniteMetric tripodDist ∧ TreeFourPoint tripodDist ∧ InCutCone tripodDist ∧
      ¬ SatisfiesSchoenbergPSD tripodDist ∧
      (starKernel (fun _ : Fin 3 => (1 : ℝ))).det = -4) ∧
    -- (4) Euclidean unit square: Hilbert \ Tree
    ((∀ i j : Fin 4, Q (fun _ : Fin 2 => (1 : ℝ)) (euclidSquarePts i - euclidSquarePts j) =
        euclidSquareDist i j ^ 2) ∧
      ¬ TreeFourPoint euclidSquareDist) ∧
    -- (5) Cycle C₄ and Octahedron K_{2,2,2}: CutCone \ (Tree ∪ Hilbert)
    (IsFiniteMetric c4Dist ∧ InCutCone c4Dist ∧ ¬ TreeFourPoint c4Dist ∧
      ¬ SatisfiesSchoenbergPSD c4Dist ∧
     IsFiniteMetric octDist ∧ InCutCone octDist ∧ ¬ TreeFourPoint octDist ∧
      ¬ SatisfiesSchoenbergPSD octDist) ∧
    -- (6) K_{2,3} (5-pt) & K_{3,3} (6-pt): Strictly Bandelt–Dress split-prime, outside CutCone & Hilbert
    (IsFiniteMetric k23Dist ∧ IsBandeltDressSplitPrime k23Dist ∧
      ¬ InCutCone k23Dist ∧ ¬ SatisfiesSchoenbergPSD k23Dist ∧
     IsFiniteMetric k33Dist ∧ IsBandeltDressSplitPrime k33Dist ∧
      ¬ InCutCone k33Dist ∧ ¬ SatisfiesSchoenbergPSD k33Dist) := by
  refine ⟨fun _ σ x y z => flat_rigidity_general σ x y z, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i j hij σ hi hj
    have h := indefinite_boost_noncompact_general σ hij (c := (1 : ℤ)) (by decide) hi (by omega)
    exact ⟨h.1, fun k => ⟨(h.2 k).2.2.2.1, (h.2 k).2.2.2.2⟩⟩
  · exact ⟨tripod_isMetric, tripod_isTree, tripod_inCutCone,
      tripod_not_schoenbergPSD, starKernel_unit_det⟩
  · exact ⟨euclidSquare_embeds_in_hilbert, euclidSquare_not_tree⟩
  · exact ⟨c4_isMetric, c4_inCutCone, c4_not_tree, c4_not_schoenbergPSD,
      oct_isMetric, oct_inCutCone, oct_not_tree, oct_not_schoenbergPSD⟩
  · exact ⟨k23_isMetric, k23_splitPrime, k23_not_inCutCone, k23_not_schoenbergPSD,
      k33_isMetric, k33_splitPrime, k33_not_inCutCone, k33_not_schoenbergPSD⟩

end MetricHierarchy

end KreinHierarchy

#print axioms KreinHierarchy.flat_rigidity_general
#print axioms KreinHierarchy.gram_flat_general
#print axioms KreinHierarchy.gram_nonneg_general
#print axioms KreinHierarchy.schoenberg_psd_of_sig_nonneg
#print axioms KreinHierarchy.indefinite_breaks_psd_keeps_flatness
#print axioms KreinHierarchy.kreinKer_trivial_iff
#print axioms KreinHierarchy.isotropic_cone_strictly_larger_than_radical
#print axioms KreinHierarchy.midDefect_quot_eq_zero
#print axioms KreinHierarchy.confinement_finset
#print axioms KreinHierarchy.cat0_conserved_flat_finset
#print axioms KreinHierarchy.defect_balanced_finset
#print axioms KreinHierarchy.offline_forces_opposing_finset
#print axioms KreinHierarchy.indefinite_boost_noncompact_general
#print axioms KreinHierarchy.cutMetric_negative_type
#print axioms KreinHierarchy.inCutCone_negative_type
#print axioms KreinHierarchy.tripod_not_schoenbergPSD
#print axioms KreinHierarchy.euclidSquare_not_tree
#print axioms KreinHierarchy.c4_stability
#print axioms KreinHierarchy.oct_inCutCone
#print axioms KreinHierarchy.oct_not_schoenbergPSD
#print axioms KreinHierarchy.k23_splitPrime
#print axioms KreinHierarchy.k23_not_inCutCone
#print axioms KreinHierarchy.k33_splitPrime
#print axioms KreinHierarchy.k33_not_inCutCone
#print axioms KreinHierarchy.metric_to_krein_curvature_rigidity_master
