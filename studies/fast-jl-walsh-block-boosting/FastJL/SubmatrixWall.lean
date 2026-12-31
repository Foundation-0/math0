import Init
import FastJL.WalshOrthogonal

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace FastJL

/-! # Exact finite-N submatrix walls for Walsh–Hadamard blocks

Certificates for the exact operator-norm walls of `s × s` submatrices:

* **Lower wall (achieved with equality).** For every `s` and every choice of `s`
  rows `S`, the all-ones first column of `H k` gives `‖P_S H e_0‖² = s` exactly
  (`wall_witness`); normalized by `N = d k` this is the universal wall value
  `s/N`. The top-left `d j × d j` block has exact flat spectrum
  (`topLeft_flat_spectrum`): every Rayleigh quotient equals `d j`, so its
  operator norm squared is exactly `d j` — the wall is tight.
* **Upper bound.** Cauchy–Schwarz (proved below via the Lagrange double-sum
  identity, division-free) gives `‖A x‖² ≤ frobSq A · ‖x‖²` for every `s × s`
  submatrix; since Hadamard entries are `±1`, `frobSq A = s²` exactly
  (`frobSq_submatrix_H`), so `‖A x‖² ≤ s² · ‖x‖²`. The all-ones `2 × 2` block
  witnesses tightness of this Frobenius bound (`cert_N4_allones_rayleigh`).
* **Trace moments.** Exact Schatten-4 certificates `tr((A^T A)^2)` for explicit
  small submatrices, kernel-checked by `decide`.

The general wall `R_V(s)² ≥ s/N` for ARBITRARY orthogonal `V` (top-`s`
pigeonhole: the `s` largest coordinates of any unit vector capture at least
`s/N` of the energy) is verified exactly, with rational arithmetic, in the
companion Python verifier `scripts/verify_fast_jl_walsh.py`. -/

/-! ## 1. Cauchy–Schwarz over `Int` (Lagrange identity, division-free) -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    have e : (-x) * (-x) = x * x := by grind
    rw [← e]
    exact hh

theorem fsum_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  induction n with
  | zero => rw [fsum_empty]; grind
  | succ n ih =>
    rw [fsum_succ]
    have h0 := h 0
    have hrest : ∀ i : Fin n, 0 ≤ f i.succ := by intro i; apply h
    have ih' := ih (fun i => f i.succ) hrest
    grind

theorem fsum_sq_nonneg {n : Nat} (f : Fin n → Int) : 0 ≤ fsum (fun i => f i * f i) :=
  fsum_nonneg _ (fun i => sq_nonneg (f i))

theorem fsum_le_fsum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  induction n with
  | zero => rw [fsum_empty, fsum_empty]; grind
  | succ n ih =>
    rw [fsum_succ, fsum_succ]
    have h0 := h 0
    have hrest : ∀ i : Fin n, f i.succ ≤ g i.succ := by intro i; apply h
    have ih' := ih hrest
    grind

/-- Lagrange identity: the full double sum of `(a_i b_j − a_j b_i)²` equals
`2(∑a²)(∑b²) − 2(∑ab)²`, exactly, over `Int`. -/
theorem lagrange_double_sum {n : Nat} (a b : Fin n → Int) :
    fsum (fun i => fsum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
    2 * ((fsum (fun i => a i * a i)) * (fsum (fun j => b j * b j))) -
    2 * ((fsum (fun i => a i * b i)) * (fsum (fun j => a j * b j))) := by
  -- expand each square
  rw [show (fun i : Fin n => fsum (fun j : Fin n => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
    (fun i => fsum (fun j => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) + (-2) * ((a i * b i) * (a j * b j)))) by
      apply funext; intro i
      apply fsum_congr; intro j
      grind]
  -- split each inner sum into three parts
  have hsplit_inner (i : Fin n) :
      fsum (fun j : Fin n => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) + (-2) * ((a i * b i) * (a j * b j))) =
      fsum (fun j : Fin n => (a i * a i) * (b j * b j)) + fsum (fun j : Fin n => (a j * a j) * (b i * b i)) +
        fsum (fun j : Fin n => (-2) * ((a i * b i) * (a j * b j))) := by
    rw [fsum_add, fsum_add]
  rw [funext hsplit_inner]
  -- split the outer sum into three parts
  rw [fsum_add, fsum_add]
  -- part 1: ∑_i ∑_j (a_i²)(b_j²) = (∑a²)(∑b²)
  have hpart1 : fsum (fun i : Fin n => fsum (fun j : Fin n => (a i * a i) * (b j * b j))) =
      (fsum (fun i => a i * a i)) * (fsum (fun j => b j * b j)) := by
    calc
      fsum (fun i : Fin n => fsum (fun j : Fin n => (a i * a i) * (b j * b j))) =
          fsum (fun i : Fin n => (a i * a i) * fsum (fun j : Fin n => b j * b j)) := by
        apply fsum_congr; intro i; rw [fsum_mul_left]
      _ = (fsum (fun i => a i * a i)) * (fsum (fun j => b j * b j)) := by rw [fsum_mul_right]
  -- part 2: ∑_i ∑_j (a_j²)(b_i²) = (∑a²)(∑b²) (swap the sums first)
  have hpart2 : fsum (fun i : Fin n => fsum (fun j : Fin n => (a j * a j) * (b i * b i))) =
      (fsum (fun i => a i * a i)) * (fsum (fun j => b j * b j)) := by
    rw [fsum_comm (fun i j => (a j * a j) * (b i * b i))]
    calc
      fsum (fun j : Fin n => fsum (fun i : Fin n => (a j * a j) * (b i * b i))) =
          fsum (fun j : Fin n => (a j * a j) * fsum (fun i : Fin n => b i * b i)) := by
        apply fsum_congr; intro j; rw [fsum_mul_left]
      _ = (fsum (fun j => a j * a j)) * (fsum (fun i => b i * b i)) := by rw [fsum_mul_right]
  -- part 3: ∑_i ∑_j (-2)·(a_i b_i)(a_j b_j) = (-2)·(∑ab)·(∑ab)
  have hpart3 : fsum (fun i : Fin n => fsum (fun j : Fin n => (-2) * ((a i * b i) * (a j * b j)))) =
      (-2) * ((fsum (fun i => a i * b i)) * (fsum (fun j => a j * b j))) := by
    calc
      fsum (fun i : Fin n => fsum (fun j : Fin n => (-2) * ((a i * b i) * (a j * b j)))) =
          fsum (fun i : Fin n => (-2) * fsum (fun j : Fin n => (a i * b i) * (a j * b j))) := by
        apply fsum_congr; intro i; rw [fsum_mul_left]
      _ = fsum (fun i : Fin n => (-2) * ((a i * b i) * fsum (fun j : Fin n => a j * b j))) := by
        apply fsum_congr; intro i; rw [fsum_mul_left]
      _ = (-2) * fsum (fun i : Fin n => (a i * b i) * fsum (fun j : Fin n => a j * b j)) := by
        rw [fsum_mul_left]
      _ = (-2) * ((fsum (fun i => a i * b i)) * fsum (fun j : Fin n => a j * b j)) := by
        rw [fsum_mul_right]
  rw [hpart1, hpart2, hpart3]
  grind

/-- Cauchy–Schwarz over `Int`, exact: `(∑ a_i b_i)² ≤ (∑ a_i²)(∑ b_i²)`. -/
theorem cauchy_schwarz {n : Nat} (a b : Fin n → Int) :
    (fsum (fun i => a i * b i)) * (fsum (fun i => a i * b i)) ≤
    (fsum (fun i => a i * a i)) * (fsum (fun i => b i * b i)) := by
  have hdouble : 0 ≤ fsum (fun i => fsum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    fsum_nonneg _ (fun i => fsum_sq_nonneg _)
  rw [lagrange_double_sum a b] at hdouble
  grind

/-! ## 2. Rayleigh upper bound via Cauchy–Schwarz -/

/-- For every `s × s` matrix `A` and vector `x`: `‖A x‖² ≤ frobSq A · ‖x‖²`
(exact, division-free). For Hadamard submatrices `frobSq A = s²`, giving the
upper wall `‖A x‖² ≤ s² · ‖x‖²`. -/
theorem rayleigh_upper {s : Nat} (A : Mat s s) (x : Fin s → Int) :
    vecNormSq (matVecMul A x) ≤ frobSq A * vecNormSq x := by
  simp only [vecNormSq, matVecMul, frobSq]
  calc
    fsum (fun i : Fin s => fsum (fun j => A i j * x j) * fsum (fun j => A i j * x j))
        ≤ fsum (fun i => (fsum (fun j => A i j * A i j)) * (fsum (fun j => x j * x j))) := by
      apply fsum_le_fsum; intro i
      have hcs := cauchy_schwarz (fun j => A i j) x
      grind
    _ = (fsum (fun i : Fin s => fsum (fun j : Fin s => A i j * A i j))) * (fsum (fun j : Fin s => x j * x j)) := by
      rw [fsum_mul_right]

/-! ## 3. Wall certificates -/

/-- Tightness of the lower wall: the top-left `d j × d j` block of `H k` has
Frobenius energy exactly `(d j)²` while every Rayleigh quotient equals exactly
`d j` — so the general bound `opNorm² ≥ frobSq / s` is attained with equality
(`frobSq / s = d j`), and the normalized wall value `s/N` is achieved. -/
theorem wall_tightness {j k : Nat} (h : j ≤ k) :
    frobSq (submatrix (H k) (topLeftEmb h) (topLeftEmb h)) = (d j : Int) * (d j : Int) ∧
    ∀ x : Fin (d j) → Int,
      vecNormSq (matVecMul (submatrix (H k) (topLeftEmb h) (topLeftEmb h)) x) = (d j : Int) * vecNormSq x :=
  ⟨frobSq_submatrix_H (topLeftEmb h) (topLeftEmb h), topLeft_flat_spectrum h⟩

/-- Exact lower wall for the Walsh family: the all-ones first column witness
gives squared norm exactly `s` on any `s` rows (normalized: the wall value
`s/N` itself, achieved with equality). -/
theorem wall_lower_exact (k s : Nat) (S : Fin s → Fin (d k)) :
    fsum (fun i => H k (S i) ⟨0, d_pos k⟩ * H k (S i) ⟨0, d_pos k⟩) = (s : Int) :=
  wall_witness k s S

/-! ## 4. Kernel-checked finite-N certificates (`decide`, exact `Int` arithmetic) -/

/-- Top-left block helper for certificates. -/
def topLeftBlock (j k : Nat) (h : j ≤ k) : Mat (d j) (d j) :=
  submatrix (H k) (topLeftEmb h) (topLeftEmb h)

/-- N = 4, s = 2: the top-left block is `H 1` with exact Gram `2·I` (flat spectrum). -/
theorem cert_N4_s2_gram : ∀ a b : Fin (d 1),
    matMul (transpose (topLeftBlock 1 2 (by decide))) (topLeftBlock 1 2 (by decide)) a b =
    smul (2 : Int) (identity (d 1)) a b := by
  decide

/-- N = 4, s = 2: exact Schatten-4 moment `tr((A^T A)^2) = 8 = s³`. -/
theorem cert_N4_s2_schatten4 :
    trace (matMul (matMul (transpose (topLeftBlock 1 2 (by decide))) (topLeftBlock 1 2 (by decide)))
      (matMul (transpose (topLeftBlock 1 2 (by decide))) (topLeftBlock 1 2 (by decide)))) = 8 := by
  decide

/-- N = 8, s = 4: the top-left block is `H 2` with exact Gram `4·I`. -/
theorem cert_N8_s4_gram : ∀ a b : Fin (d 2),
    matMul (transpose (topLeftBlock 2 3 (by decide))) (topLeftBlock 2 3 (by decide)) a b =
    smul (4 : Int) (identity (d 2)) a b := by
  decide

/-- N = 8, s = 4: exact Schatten-4 moment `tr((A^T A)^2) = 64 = s³`. -/
theorem cert_N8_s4_schatten4 :
    trace (matMul (matMul (transpose (topLeftBlock 2 3 (by decide))) (topLeftBlock 2 3 (by decide)))
      (matMul (transpose (topLeftBlock 2 3 (by decide))) (topLeftBlock 2 3 (by decide)))) = 64 := by
  decide

/-- Embedding of the top-left 3 coordinates into `Fin (d 2) = Fin 4`. -/
def topLeft3 : Fin 3 → Fin (d 2) := fun i => Fin.castLE (by decide) i

/-- N = 4, s = 3 (non-power-of-2): exact Schatten-4 moment `tr((A^T A)^2) = 33`. -/
theorem cert_N4_s3_schatten4 :
    trace (matMul (matMul (transpose (submatrix (H 2) topLeft3 topLeft3))
      (submatrix (H 2) topLeft3 topLeft3))
      (matMul (transpose (submatrix (H 2) topLeft3 topLeft3))
        (submatrix (H 2) topLeft3 topLeft3))) = 33 := by
  decide

/-- All-ones `2 × 2` sub-block of `H 2` (rows/cols `{0,3}`): Frobenius energy
`4 = s²` and Rayleigh quotient exactly `4 = s²` on the all-ones vector — the
Frobenius upper bound `‖Ax‖² ≤ s²·‖x‖²` is tight. -/
def allOnesSel : Fin 2 → Fin (d 2) :=
  Fin.cases ⟨0, by decide⟩ (fun _ => ⟨3, by decide⟩)

theorem cert_N4_allones_frob :
    frobSq (submatrix (H 2) allOnesSel allOnesSel) = (2 : Int) * (2 : Int) := by
  decide

theorem cert_N4_allones_rayleigh :
    vecNormSq (matVecMul (submatrix (H 2) allOnesSel allOnesSel) (fun _ : Fin 2 => (1 : Int))) =
    (4 : Int) * vecNormSq (fun _ : Fin 2 => (1 : Int)) := by
  decide

end FastJL
