import Init

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace FastJL

/-! # Exact Walsh–Hadamard orthogonal blocks and signed-permutation isometries

Pure-`Init` formalization (no Mathlib, no external packages).  Finite sums over
`Fin n` are folds of `List.ofFn`; matrices are `Fin`-indexed functions over the
integers; every identity is proved by structural induction with exact integer
arithmetic (`grind`/`omega`/`decide` only).  All matrix algebra is ring-theoretic,
so the theorems hold verbatim over any commutative ordered ring. -/

/-! ## 1. Finite sums over `Fin n` (exact integer arithmetic) -/

def fsum {n : Nat} (f : Fin n → Int) : Int := (List.ofFn f).sum

theorem fsum_empty (f : Fin 0 → Int) : fsum f = 0 := by
  simp [fsum, List.ofFn_zero, List.sum_nil]

theorem fsum_succ {n : Nat} (f : Fin (n + 1) → Int) :
    fsum f = f 0 + fsum (fun i : Fin n => f i.succ) := by
  simp [fsum, List.ofFn_succ, List.sum_cons]

theorem fsum_one (f : Fin 1 → Int) : fsum f = f 0 := by
  simp [fsum, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil]

theorem fsum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  induction n with
  | zero => rw [fsum_empty f, fsum_empty g]
  | succ n ih =>
    rw [fsum_succ, fsum_succ, h 0]
    congr 1
    apply ih
    intro i
    apply h

theorem fsum_zero {n : Nat} : fsum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rw [fsum_empty]
  | succ n ih => rw [fsum_succ, ih]; grind

theorem castLE_eq_castAdd {a b : Nat} (h : a ≤ a + b) (i : Fin a) :
    Fin.castLE h i = Fin.castAdd b i := by
  apply Fin.ext
  rfl

/-- Split a sum over `Fin (a + b)` into its left and right halves. -/
theorem fsum_fin_add {a b : Nat} (f : Fin (a + b) → Int) :
    fsum f = fsum (fun i : Fin a => f (Fin.castAdd b i)) + fsum (fun j : Fin b => f (Fin.natAdd a j)) := by
  simp [fsum, List.ofFn_add, List.sum_append, castLE_eq_castAdd]

theorem fsum_add {n : Nat} (f g : Fin n → Int) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => rw [fsum_empty, fsum_empty, fsum_empty]; rfl
  | succ n ih =>
    rw [fsum_succ, fsum_succ, fsum_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem fsum_ones {n : Nat} : fsum (fun _ : Fin n => (1 : Int)) = (n : Int) := by
  induction n with
  | zero => rw [fsum_empty]; rfl
  | succ n ih =>
    rw [fsum_succ, ih]
    omega

theorem natCast_succ_int (n : Nat) : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by
  omega

theorem natCast_add_int (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  omega

theorem fsum_const {n : Nat} (c : Int) : fsum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => rw [fsum_empty]; grind
  | succ n ih =>
    rw [fsum_succ, ih, natCast_succ_int]
    grind

/-- Delta sum: exactly one term survives. -/
theorem fsum_delta {n : Nat} (a : Fin n) (v : Int) :
    fsum (fun l => if l = a then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases (motive := fun a : Fin (n + 1) => fsum (fun l => if l = a then v else 0) = v) ?_ ?_ a
    · rw [fsum_succ]
      have hzero : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = (fun _ => (0 : Int)) := by
        apply funext; intro i
        simp [Fin.succ_ne_zero]
      rw [hzero, fsum_zero]
      simp
    · intro c
      rw [fsum_succ]
      have hzero : (if (0 : Fin (n + 1)) = c.succ then v else 0) = 0 := by
        simp [Ne.symm (Fin.succ_ne_zero c)]
      rw [hzero]
      have hrest : (fun i : Fin n => if i.succ = c.succ then v else 0) = (fun i => if i = c then v else 0) := by
        apply funext; intro i
        by_cases h : i = c
        · subst h; simp
        · have hne : i.succ ≠ c.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, hne]
      rw [hrest, ih c]
      grind

theorem fsum_delta' {n : Nat} (a : Fin n) (v : Int) :
    fsum (fun l => if a = l then v else 0) = v := by
  have heq : (fun l : Fin n => if a = l then v else 0) = (fun l => if l = a then v else 0) := by
    apply funext; intro l
    by_cases h : l = a
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [heq]
  exact fsum_delta a v

/-- Product of two delta terms (mixed orientation). -/
theorem fsum_delta_mul {n : Nat} (a b : Fin n) (u v : Int) :
    fsum (fun l => (if a = l then u else 0) * (if l = b then v else 0)) = if a = b then u * v else 0 := by
  by_cases h : a = b
  · subst b
    have heq : (fun l : Fin n => (if a = l then u else 0) * (if l = a then v else 0)) =
        (fun l => if l = a then u * v else 0) := by
      apply funext; intro l
      by_cases hl : l = a
      · subst l; simp
      · simp [hl, Ne.symm hl]
    rw [heq, fsum_delta]
    simp
  · have heq : (fun l : Fin n => (if a = l then u else 0) * (if l = b then v else 0)) = (fun _ => (0 : Int)) := by
      apply funext; intro l
      by_cases h1 : a = l
      · subst l; simp [h]
      · by_cases h2 : l = b
        · subst l; simp [h1]
        · simp [h1, h2]
    rw [heq, fsum_zero]
    simp [h]

/-- Product of two delta terms (both `a = l` orientation). -/
theorem fsum_delta_mul_left {n : Nat} (a b : Fin n) (u v : Int) :
    fsum (fun l => (if a = l then u else 0) * (if b = l then v else 0)) = if a = b then u * v else 0 := by
  have heq : (fun l : Fin n => (if a = l then u else 0) * (if b = l then v else 0)) =
      (fun l => (if a = l then u else 0) * (if l = b then v else 0)) := by
    apply funext; intro l
    by_cases h : b = l
    · subst l; simp
    · simp [h, Ne.symm h]
  rw [heq]
  exact fsum_delta_mul a b u v

/-- Product of two delta terms (same orientation). -/
theorem fsum_delta_mul_right {n : Nat} (a b : Fin n) (u v : Int) :
    fsum (fun l => (if l = a then u else 0) * (if l = b then v else 0)) = if a = b then u * v else 0 := by
  by_cases h : a = b
  · subst b
    have heq : (fun l : Fin n => (if l = a then u else 0) * (if l = a then v else 0)) =
        (fun l => if l = a then u * v else 0) := by
      apply funext; intro l
      by_cases hl : l = a
      · subst l; simp
      · simp [hl]
    rw [heq, fsum_delta]
    simp
  · have heq : (fun l : Fin n => (if l = a then u else 0) * (if l = b then v else 0)) = (fun _ => (0 : Int)) := by
      apply funext; intro l
      by_cases h1 : l = a
      · subst l; simp [h]
      · by_cases h2 : l = b
        · subst l; simp [h1]
        · simp [h1, h2]
    rw [heq, fsum_zero]
    simp [h]

/-- Factor a constant out of a sum (right). -/
theorem fsum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    fsum (fun i => f i * c) = fsum f * c := by
  induction n with
  | zero => rw [fsum_empty, fsum_empty]; grind
  | succ n ih =>
    rw [fsum_succ, fsum_succ, ih (fun i => f i.succ)]
    grind

/-- Factor a constant out of a sum (left). -/
theorem fsum_mul_left {n : Nat} (f : Fin n → Int) (c : Int) :
    fsum (fun i => c * f i) = c * fsum f := by
  induction n with
  | zero => rw [fsum_empty, fsum_empty]; grind
  | succ n ih =>
    rw [fsum_succ, fsum_succ, ih (fun i => f i.succ)]
    grind

/-- Swap a double sum. -/
theorem fsum_comm {n m : Nat} (g : Fin n → Fin m → Int) :
    fsum (fun i => fsum (fun j => g i j)) = fsum (fun j => fsum (fun i => g i j)) := by
  induction n with
  | zero =>
    rw [fsum_empty]
    symm
    calc
      fsum (fun j : Fin m => fsum (fun i : Fin 0 => g i j)) = fsum (fun _ : Fin m => (0 : Int)) := by
        apply fsum_congr; intro j; rw [fsum_empty]
      _ = 0 := by rw [fsum_const (c := 0)]; grind
  | succ n ih =>
    calc
      fsum (fun i : Fin (n + 1) => fsum (fun j => g i j))
          = fsum (fun j => g 0 j) + fsum (fun i : Fin n => fsum (fun j => g i.succ j)) := by rw [fsum_succ]
      _ = fsum (fun j => g 0 j) + fsum (fun j => fsum (fun i : Fin n => g i.succ j)) := by
        rw [ih (fun i j => g i.succ j)]
      _ = fsum (fun j => g 0 j + fsum (fun i : Fin n => g i.succ j)) := by rw [← fsum_add]
      _ = fsum (fun j => fsum (fun i : Fin (n + 1) => g i j)) := by
        apply fsum_congr; intro j; rw [fsum_succ]

/-! ## 2. Matrices over `Int` -/

abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def matMul {m n p : Nat} (A : Mat m n) (B : Mat n p) : Mat m p :=
  fun i j => fsum (fun l => A i l * B l j)

def transpose {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i

def identity (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0

def smul (c : Int) {m n : Nat} (A : Mat m n) : Mat m n := fun i j => c * A i j

def diag {n : Nat} (d : Fin n → Int) : Mat n n := fun i j => if i = j then d i else 0

def submatrix {m n s t : Nat} (A : Mat m n) (φ : Fin s → Fin m) (ψ : Fin t → Fin n) : Mat s t :=
  fun i j => A (φ i) (ψ j)

def matVecMul {m n : Nat} (A : Mat m n) (x : Fin n → Int) : Fin m → Int :=
  fun i => fsum (fun j => A i j * x j)

def vecNormSq {n : Nat} (x : Fin n → Int) : Int := fsum (fun i => x i * x i)

def frobSq {m n : Nat} (A : Mat m n) : Int := fsum (fun i => fsum (fun j => A i j * A i j))

def trace {n : Nat} (A : Mat n n) : Int := fsum (fun i => A i i)

theorem matMul_assoc {m n p q : Nat} (A : Mat m n) (B : Mat n p) (C : Mat p q) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply funext; intro i
  apply funext; intro j
  simp only [matMul]
  calc
    fsum (fun l : Fin p => fsum (fun k : Fin n => A i k * B k l) * C l j)
        = fsum (fun l : Fin p => fsum (fun k : Fin n => (A i k * B k l) * C l j)) := by
      apply fsum_congr; intro l
      rw [← fsum_mul_right]
    _ = fsum (fun k : Fin n => fsum (fun l : Fin p => (A i k * B k l) * C l j)) := by
      rw [fsum_comm (fun l k => (A i k * B k l) * C l j)]
    _ = fsum (fun k : Fin n => A i k * fsum (fun l : Fin p => B k l * C l j)) := by
      apply fsum_congr; intro k
      calc
        fsum (fun l : Fin p => (A i k * B k l) * C l j) = fsum (fun l => A i k * (B k l * C l j)) := by
          apply fsum_congr; intro l; grind
        _ = A i k * fsum (fun l : Fin p => B k l * C l j) := by rw [fsum_mul_left]

theorem transpose_transpose {m n : Nat} (A : Mat m n) : transpose (transpose A) = A := by
  apply funext; intro i; apply funext; intro j; rfl

theorem transpose_matMul {m n p : Nat} (A : Mat m n) (B : Mat n p) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  apply funext; intro i; apply funext; intro j
  simp only [transpose, matMul]
  apply fsum_congr; intro l
  grind

theorem matMul_identity {m n : Nat} (A : Mat m n) : matMul A (identity n) = A := by
  apply funext; intro i; apply funext; intro j
  simp only [matMul, identity]
  calc
    fsum (fun l : Fin n => A i l * (if l = j then 1 else 0)) = fsum (fun l => if l = j then A i j else 0) := by
      apply fsum_congr; intro l
      by_cases h : l = j
      · subst l; simp
      · simp [h]
    _ = A i j := fsum_delta j (A i j)

theorem identity_matMul {m n : Nat} (A : Mat m n) : matMul (identity m) A = A := by
  apply funext; intro i; apply funext; intro j
  simp only [matMul, identity]
  calc
    fsum (fun l : Fin m => (if i = l then 1 else 0) * A l j) = fsum (fun l => if l = i then A i j else 0) := by
      apply fsum_congr; intro l
      by_cases h : i = l
      · subst l; simp
      · simp [h, Ne.symm h]
    _ = A i j := fsum_delta i (A i j)

/-! ## 3. Signed-permutation isometries -/

theorem diag_transpose {n : Nat} (d : Fin n → Int) : transpose (diag d) = diag d := by
  apply funext; intro i; apply funext; intro j
  simp only [diag, transpose]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A diagonal sign matrix is an exact isometry: `D D = I` (and `D^T = D`). -/
theorem diag_mul_diag {n : Nat} (d : Fin n → Int) (h : ∀ i, d i * d i = 1) :
    matMul (diag d) (diag d) = identity n := by
  apply funext; intro i; apply funext; intro j
  simp only [matMul, diag, identity]
  have heq : (fun l : Fin n => (if i = l then d i else 0) * (if l = j then d l else 0)) =
      (fun l => (if i = l then d i else 0) * (if l = j then d j else 0)) := by
    apply funext; intro l
    by_cases hlj : l = j
    · subst l; simp
    · simp [hlj]
  rw [heq, fsum_delta_mul i j (d i) (d j)]
  by_cases hij : i = j
  · subst hij; simp [h i]
  · simp [hij]

theorem diag_transpose_mul_self {n : Nat} (d : Fin n → Int) (h : ∀ i, d i * d i = 1) :
    matMul (transpose (diag d)) (diag d) = identity n := by
  rw [diag_transpose]
  exact diag_mul_diag d h

/-- A permutation matrix is an exact isometry: `P^T P = I`. -/
def permMatrix {n : Nat} (σ : Fin n → Fin n) : Mat n n := fun i j => if σ j = i then 1 else 0

theorem permMatrix_transpose_mul_self {n : Nat} (σ : Fin n → Fin n) (hinj : Function.Injective σ) :
    matMul (transpose (permMatrix σ)) (permMatrix σ) = identity n := by
  apply funext; intro i; apply funext; intro j
  simp only [matMul, transpose, permMatrix, identity]
  rw [fsum_delta_mul_left (σ i) (σ j) 1 1]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : σ i ≠ σ j := fun hs => hij (hinj hs)
    simp [hij, hne]

/-! ## 4. The `V^T D V` block: exact orthogonality and Parseval energy conservation -/

/-- If `V` is orthogonal (`V^T V = I`, `V V^T = I`) and `D` is a diagonal sign
matrix (`D^T = D`, `D D = I`), then `M = V^T D V` is symmetric and orthogonal. -/
theorem vtDV_orthogonal {n : Nat} (V : Mat n n) (D : Mat n n)
    (hVtV : matMul (transpose V) V = identity n)
    (hVVt : matMul V (transpose V) = identity n)
    (hDT : transpose D = D)
    (hDD : matMul D D = identity n) :
    let M := matMul (matMul (transpose V) D) V
    transpose M = M ∧ matMul (transpose M) M = identity n := by
  intro M
  have hMdef : M = matMul (matMul (transpose V) D) V := rfl
  have hsymm : transpose M = M := by
    rw [hMdef, transpose_matMul, transpose_matMul, transpose_transpose, hDT,
      matMul_assoc (transpose V) D V]
  have horth : matMul (transpose M) M = identity n := by
    rw [hsymm, hMdef]
    have h1 : matMul (matMul (matMul (transpose V) D) V) (matMul (matMul (transpose V) D) V) =
        matMul (matMul (transpose V) D) (matMul V (matMul (matMul (transpose V) D) V)) :=
      matMul_assoc _ _ _
    rw [h1]
    have h2 : matMul V (matMul (matMul (transpose V) D) V) = matMul (matMul V (transpose V)) (matMul D V) := by
      calc
        matMul V (matMul (matMul (transpose V) D) V) = matMul (matMul V (matMul (transpose V) D)) V :=
          (matMul_assoc _ _ _).symm
        _ = matMul (matMul (matMul V (transpose V)) D) V := by
          rw [← matMul_assoc V (transpose V) D]
        _ = matMul (matMul V (transpose V)) (matMul D V) := matMul_assoc _ _ _
    rw [h2, hVVt, identity_matMul, matMul_assoc (transpose V) D (matMul D V),
      ← matMul_assoc D D V, hDD, identity_matMul]
    exact hVtV
  exact And.intro hsymm horth

/-- Quadratic-form expansion: `‖M x‖² = x^T (M^T M) x` exactly. -/
theorem vecNormSq_matVecMul {n : Nat} (M : Mat n n) (x : Fin n → Int) :
    vecNormSq (matVecMul M x) = fsum (fun i => fsum (fun j => x i * (matMul (transpose M) M) i j * x j)) := by
  simp only [vecNormSq, matVecMul, matMul, transpose]
  calc
    fsum (fun i : Fin n => fsum (fun j => M i j * x j) * fsum (fun l => M i l * x l))
        = fsum (fun i => fsum (fun j => (M i j * x j) * fsum (fun l => M i l * x l))) := by
      apply fsum_congr; intro i; rw [fsum_mul_right]
    _ = fsum (fun i => fsum (fun j => fsum (fun l => (M i j * x j) * (M i l * x l)))) := by
      apply fsum_congr; intro i
      apply fsum_congr; intro j
      rw [fsum_mul_left]
    _ = fsum (fun j => fsum (fun i => fsum (fun l => (M i j * x j) * (M i l * x l)))) := by
      rw [fsum_comm (fun i j => fsum (fun l => (M i j * x j) * (M i l * x l)))]
    _ = fsum (fun j => fsum (fun l => fsum (fun i => (M i j * x j) * (M i l * x l)))) := by
      apply fsum_congr; intro j
      rw [fsum_comm (fun i l => (M i j * x j) * (M i l * x l))]
    _ = fsum (fun j => fsum (fun l => (x j * fsum (fun i => M i j * M i l)) * x l)) := by
      apply fsum_congr; intro j
      apply fsum_congr; intro l
      calc
        fsum (fun i : Fin n => (M i j * x j) * (M i l * x l)) = fsum (fun i => (M i j * M i l) * (x j * x l)) := by
          apply fsum_congr; intro i; grind
        _ = fsum (fun i => M i j * M i l) * (x j * x l) := by rw [fsum_mul_right]
        _ = (x j * fsum (fun i => M i j * M i l)) * x l := by grind
    _ = fsum (fun i => fsum (fun j => x i * (matMul (transpose M) M) i j * x j)) := by
      apply fsum_congr; intro i
      apply fsum_congr; intro j
      simp only [matMul, transpose]

/-- Parseval energy conservation: an orthogonal `M` preserves squared norms exactly. -/
theorem energy_conservation {n : Nat} (M : Mat n n) (hM : matMul (transpose M) M = identity n)
    (x : Fin n → Int) : vecNormSq (matVecMul M x) = vecNormSq x := by
  rw [vecNormSq_matVecMul M x, hM]
  simp only [identity, vecNormSq]
  apply fsum_congr; intro i
  calc
    fsum (fun j : Fin n => x i * (if i = j then 1 else 0) * x j) = fsum (fun j => if j = i then x i * x i else 0) := by
      apply fsum_congr; intro j
      by_cases h : i = j
      · subst j; simp
      · simp [h, Ne.symm h]
    _ = x i * x i := fsum_delta i (x i * x i)

/-- Frobenius energy equals the trace of the Gram matrix (exact Parseval identity). -/
theorem frobSq_eq_trace_gram {m n : Nat} (A : Mat m n) :
    frobSq A = trace (matMul (transpose A) A) := by
  simp only [frobSq, trace, matMul, transpose]
  rw [fsum_comm (fun i j => A j i * A j i)]

/-- An orthogonal matrix of order `n` has Frobenius energy exactly `n`. -/
theorem frobSq_orthogonal {n : Nat} (A : Mat n n) (hA : matMul (transpose A) A = identity n) :
    frobSq A = (n : Int) := by
  rw [frobSq_eq_trace_gram, hA]
  have htrace : trace (identity n) = (n : Int) := by
    unfold trace
    have heq : (fun i : Fin n => identity n i i) = (fun _ => (1 : Int)) := by
      apply funext; intro i; simp [identity]
    rw [heq]
    exact fsum_ones
  rw [htrace]

/-! ## 5. Sylvester–Walsh–Hadamard matrices over `Int` -/

/-- Size function with `d (k+1) = d k + d k` definitionally, so block splits are
definitional; propositionally `d k = 2^k`. -/
def d : Nat → Nat
  | 0 => 1
  | k+1 => d k + d k

theorem d_zero : d 0 = 1 := rfl

theorem d_succ (k : Nat) : d (k + 1) = d k + d k := rfl

theorem d_pos (k : Nat) : 0 < d k := by
  induction k with
  | zero => decide
  | succ k ih => rw [d_succ]; omega

theorem d_eq_two_pow (k : Nat) : d k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [d_succ, ih, Nat.pow_succ]
    omega

theorem d_monotone {j k : Nat} (h : j ≤ k) : d j ≤ d k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hjk : j ≤ k
    · have hle := ih hjk
      rw [d_succ]
      omega
    · have hjk' : j = k + 1 := by omega
      subst hjk'
      exact Nat.le_refl _

/-- Sylvester–Walsh–Hadamard entries on raw indices (out-of-range indices are junk). -/
def Hn : (k : Nat) → Nat → Nat → Int
  | 0, _, _ => 1
  | k+1, i, j =>
    if i < d k then
      if j < d k then Hn k i j else Hn k i (j - d k)
    else
      if j < d k then Hn k (i - d k) j else -Hn k (i - d k) (j - d k)

theorem Hn_succ_ll {k i j : Nat} (hi : i < d k) (hj : j < d k) : Hn (k + 1) i j = Hn k i j := by
  simp [Hn, hi, hj]

theorem Hn_succ_lr {k i j : Nat} (hi : i < d k) (hj : ¬ j < d k) : Hn (k + 1) i j = Hn k i (j - d k) := by
  simp [Hn, hi, hj]

theorem Hn_succ_rl {k i j : Nat} (hi : ¬ i < d k) (hj : j < d k) : Hn (k + 1) i j = Hn k (i - d k) j := by
  simp [Hn, hi, hj]

theorem Hn_succ_rr {k i j : Nat} (hi : ¬ i < d k) (hj : ¬ j < d k) :
    Hn (k + 1) i j = -Hn k (i - d k) (j - d k) := by
  simp [Hn, hi, hj]

/-- The Sylvester–Walsh–Hadamard matrix of order `d k = 2^k` over `Int`. -/
def H (k : Nat) : Mat (d k) (d k) := fun i j => Hn k i.val j.val

theorem H_succ_ll (k : Nat) (a b : Fin (d k)) :
    H (k + 1) (Fin.castAdd (d k) a) (Fin.castAdd (d k) b) = H k a b := by
  rw [show H (k + 1) (Fin.castAdd (d k) a) (Fin.castAdd (d k) b) = Hn (k + 1) a.val b.val from rfl]
  rw [Hn_succ_ll a.isLt b.isLt]
  rfl

theorem H_succ_lr (k : Nat) (a b : Fin (d k)) :
    H (k + 1) (Fin.castAdd (d k) a) (Fin.natAdd (d k) b) = H k a b := by
  rw [show H (k + 1) (Fin.castAdd (d k) a) (Fin.natAdd (d k) b) = Hn (k + 1) a.val (d k + b.val) from rfl]
  rw [Hn_succ_lr a.isLt (by omega)]
  have hsub : d k + b.val - d k = b.val := by omega
  rw [hsub]
  rfl

theorem H_succ_rl (k : Nat) (a b : Fin (d k)) :
    H (k + 1) (Fin.natAdd (d k) a) (Fin.castAdd (d k) b) = H k a b := by
  rw [show H (k + 1) (Fin.natAdd (d k) a) (Fin.castAdd (d k) b) = Hn (k + 1) (d k + a.val) b.val from rfl]
  rw [Hn_succ_rl (by omega) b.isLt]
  have hsub : d k + a.val - d k = a.val := by omega
  rw [hsub]
  rfl

theorem H_succ_rr (k : Nat) (a b : Fin (d k)) :
    H (k + 1) (Fin.natAdd (d k) a) (Fin.natAdd (d k) b) = -H k a b := by
  rw [show H (k + 1) (Fin.natAdd (d k) a) (Fin.natAdd (d k) b) = Hn (k + 1) (d k + a.val) (d k + b.val) from rfl]
  rw [Hn_succ_rr (by omega) (by omega)]
  have hsub1 : d k + a.val - d k = a.val := by omega
  have hsub2 : d k + b.val - d k = b.val := by omega
  rw [hsub1, hsub2]
  rfl

/-- Every entry of `H k` is exactly `+1` or `-1`. -/
theorem H_entries (k : Nat) (a b : Fin (d k)) : H k a b = 1 ∨ H k a b = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    by_cases ha : a.val < d k
    · have haEq : a = Fin.castAdd (d k) ⟨a.val, ha⟩ := by apply Fin.ext; rfl
      rw [haEq]
      by_cases hb : b.val < d k
      · have hbEq : b = Fin.castAdd (d k) ⟨b.val, hb⟩ := by apply Fin.ext; rfl
        rw [hbEq, H_succ_ll]
        exact ih _ _
      · have hbEq : b = Fin.natAdd (d k) ⟨b.val - d k, by
          have hblt : b.val < d k + d k := b.isLt
          omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hbEq, H_succ_lr]
        exact ih _ _
    · have haEq : a = Fin.natAdd (d k) ⟨a.val - d k, by
        have halt : a.val < d k + d k := a.isLt
        omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [haEq]
      by_cases hb : b.val < d k
      · have hbEq : b = Fin.castAdd (d k) ⟨b.val, hb⟩ := by apply Fin.ext; rfl
        rw [hbEq, H_succ_rl]
        exact ih _ _
      · have hbEq : b = Fin.natAdd (d k) ⟨b.val - d k, by
          have hblt : b.val < d k + d k := b.isLt
          omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hbEq, H_succ_rr]
        rcases ih ⟨a.val - d k, by
          have halt : a.val < d k + d k := a.isLt
          omega⟩ ⟨b.val - d k, by
          have hblt : b.val < d k + d k := b.isLt
          omega⟩ with (h | h)
        · right; simp [h]
        · left; simp [h]

/-- The first column of `H k` is all `+1` (the exact wall witness). -/
theorem H_first_column (k : Nat) (a : Fin (d k)) : H k a ⟨0, d_pos k⟩ = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : (⟨0, d_pos (k + 1)⟩ : Fin (d (k + 1))) = Fin.castAdd (d k) ⟨0, d_pos k⟩ := by
      apply Fin.ext; rfl
    by_cases ha : a.val < d k
    · have haEq : a = Fin.castAdd (d k) ⟨a.val, ha⟩ := by apply Fin.ext; rfl
      rw [haEq, h0, H_succ_ll]
      exact ih _
    · have haEq : a = Fin.natAdd (d k) ⟨a.val - d k, by
        have halt : a.val < d k + d k := a.isLt
        omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [haEq, h0, H_succ_rl]
      exact ih _

theorem castAdd_inj {a b : Nat} {x y : Fin a} (h : Fin.castAdd b x = Fin.castAdd b y) : x = y := by
  apply Fin.ext
  exact congrArg (fun z : Fin (a + b) => z.val) h

theorem natAdd_inj {a b : Nat} {x y : Fin b} (h : Fin.natAdd a x = Fin.natAdd a y) : x = y := by
  apply Fin.ext
  have hv := congrArg (fun z : Fin (a + b) => z.val) h
  dsimp at hv
  omega

theorem castAdd_ne_natAdd {a b : Nat} (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := by
  intro h
  have hv := congrArg (fun z : Fin (a + b) => z.val) h
  dsimp at hv
  have hx := x.isLt
  omega

theorem fsum_neg {n : Nat} (f : Fin n → Int) : fsum (fun i => -f i) = -fsum f := by
  induction n with
  | zero => rw [fsum_empty, fsum_empty]; rfl
  | succ n ih => rw [fsum_succ, fsum_succ, ih (fun i => f i.succ)]; grind

/-- Left-left block of the Gram sum at level `k+1`. -/
theorem H_gram_step_LL (k : Nat)
    (ih : ∀ a b : Fin (d k), fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0)
    (a b : Fin (d k)) :
    fsum (fun l : Fin (d k + d k) => H (k + 1) l (Fin.castAdd (d k) a) * H (k + 1) l (Fin.castAdd (d k) b)) =
    if Fin.castAdd (d k) a = Fin.castAdd (d k) b then (d (k + 1) : Int) else 0 := by
  rw [fsum_fin_add]
  have hleft : fsum (fun i : Fin (d k) => H (k + 1) (Fin.castAdd (d k) i) (Fin.castAdd (d k) a) *
      H (k + 1) (Fin.castAdd (d k) i) (Fin.castAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_ll, H_succ_ll]
  have hright : fsum (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) a) *
      H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_rl, H_succ_rl]
  rw [hleft, hright, ih a b]
  by_cases hab : a = b
  · subst b
    rw [d_succ, natCast_add_int]
    grind
  · have hne : Fin.castAdd (d k) a ≠ Fin.castAdd (d k) b := fun h => hab (castAdd_inj h)
    grind

/-- Left-right block of the Gram sum at level `k+1` (cancels exactly). -/
theorem H_gram_step_LR (k : Nat)
    (ih : ∀ a b : Fin (d k), fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0)
    (a b : Fin (d k)) :
    fsum (fun l : Fin (d k + d k) => H (k + 1) l (Fin.castAdd (d k) a) * H (k + 1) l (Fin.natAdd (d k) b)) =
    if Fin.castAdd (d k) a = Fin.natAdd (d k) b then (d (k + 1) : Int) else 0 := by
  rw [fsum_fin_add]
  have hleft : fsum (fun i : Fin (d k) => H (k + 1) (Fin.castAdd (d k) i) (Fin.castAdd (d k) a) *
      H (k + 1) (Fin.castAdd (d k) i) (Fin.natAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_ll, H_succ_lr]
  have hright : fsum (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) a) *
      H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) b)) = -fsum (fun i => H k i a * H k i b) := by
    rw [show (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) a) *
        H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) b)) =
        (fun i => -(H k i a * H k i b)) by
      apply funext; intro i
      rw [H_succ_rl, H_succ_rr]
      grind]
    rw [fsum_neg]
  rw [hleft, hright, ih a b]
  have hne : Fin.castAdd (d k) a ≠ Fin.natAdd (d k) b := castAdd_ne_natAdd _ _
  grind

/-- Right-left block of the Gram sum at level `k+1` (cancels exactly). -/
theorem H_gram_step_RL (k : Nat)
    (ih : ∀ a b : Fin (d k), fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0)
    (a b : Fin (d k)) :
    fsum (fun l : Fin (d k + d k) => H (k + 1) l (Fin.natAdd (d k) a) * H (k + 1) l (Fin.castAdd (d k) b)) =
    if Fin.natAdd (d k) a = Fin.castAdd (d k) b then (d (k + 1) : Int) else 0 := by
  rw [fsum_fin_add]
  have hleft : fsum (fun i : Fin (d k) => H (k + 1) (Fin.castAdd (d k) i) (Fin.natAdd (d k) a) *
      H (k + 1) (Fin.castAdd (d k) i) (Fin.castAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_lr, H_succ_ll]
  have hright : fsum (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) a) *
      H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) b)) = -fsum (fun i => H k i a * H k i b) := by
    rw [show (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) a) *
        H (k + 1) (Fin.natAdd (d k) i) (Fin.castAdd (d k) b)) =
        (fun i => -(H k i a * H k i b)) by
      apply funext; intro i
      rw [H_succ_rr, H_succ_rl]
      grind]
    rw [fsum_neg]
  rw [hleft, hright, ih a b]
  have hne : Fin.natAdd (d k) a ≠ Fin.castAdd (d k) b := fun h => castAdd_ne_natAdd b a h.symm
  grind

/-- Right-right block of the Gram sum at level `k+1`. -/
theorem H_gram_step_RR (k : Nat)
    (ih : ∀ a b : Fin (d k), fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0)
    (a b : Fin (d k)) :
    fsum (fun l : Fin (d k + d k) => H (k + 1) l (Fin.natAdd (d k) a) * H (k + 1) l (Fin.natAdd (d k) b)) =
    if Fin.natAdd (d k) a = Fin.natAdd (d k) b then (d (k + 1) : Int) else 0 := by
  rw [fsum_fin_add]
  have hleft : fsum (fun i : Fin (d k) => H (k + 1) (Fin.castAdd (d k) i) (Fin.natAdd (d k) a) *
      H (k + 1) (Fin.castAdd (d k) i) (Fin.natAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_lr, H_succ_lr]
  have hright : fsum (fun i : Fin (d k) => H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) a) *
      H (k + 1) (Fin.natAdd (d k) i) (Fin.natAdd (d k) b)) = fsum (fun i => H k i a * H k i b) := by
    apply fsum_congr; intro i
    rw [H_succ_rr, H_succ_rr]
    grind
  rw [hleft, hright, ih a b]
  by_cases hab : a = b
  · subst b
    rw [d_succ, natCast_add_int]
    grind
  · have hne : Fin.natAdd (d k) a ≠ Fin.natAdd (d k) b := fun h => hab (natAdd_inj h)
    grind

/-- Exact orthogonality: `H_k^T H_k = 2^k I` entrywise over `Int`. -/
theorem H_gram (k : Nat) (a b : Fin (d k)) :
    fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0 := by
  induction k with
  | zero =>
    have hab : a = b := by
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      simp [d] at ha hb
      omega
    subst hab
    simp [fsum, H, Hn, d, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil]
    grind
  | succ k ih =>
    by_cases ha : a.val < d k
    · have haEq : a = Fin.castAdd (d k) ⟨a.val, ha⟩ := by apply Fin.ext; rfl
      rw [haEq]
      by_cases hb : b.val < d k
      · have hbEq : b = Fin.castAdd (d k) ⟨b.val, hb⟩ := by apply Fin.ext; rfl
        rw [hbEq]
        exact H_gram_step_LL k ih _ _
      · have hbEq : b = Fin.natAdd (d k) ⟨b.val - d k, by
          have hblt : b.val < d k + d k := b.isLt
          omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hbEq]
        exact H_gram_step_LR k ih _ _
    · have haEq : a = Fin.natAdd (d k) ⟨a.val - d k, by
        have halt : a.val < d k + d k := a.isLt
        omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [haEq]
      by_cases hb : b.val < d k
      · have hbEq : b = Fin.castAdd (d k) ⟨b.val, hb⟩ := by apply Fin.ext; rfl
        rw [hbEq]
        exact H_gram_step_RL k ih _ _
      · have hbEq : b = Fin.natAdd (d k) ⟨b.val - d k, by
          have hblt : b.val < d k + d k := b.isLt
          omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hbEq]
        exact H_gram_step_RR k ih _ _

/-- Exact wall witness: for any `s` rows `S`, the all-ones first column gives
`‖P_S H e_0‖² = s` exactly (unnormalized), i.e. `s/N` after normalization. -/
theorem wall_witness (k s : Nat) (S : Fin s → Fin (d k)) :
    fsum (fun i => H k (S i) ⟨0, d_pos k⟩ * H k (S i) ⟨0, d_pos k⟩) = (s : Int) := by
  rw [show (fun i : Fin s => H k (S i) ⟨0, d_pos k⟩ * H k (S i) ⟨0, d_pos k⟩) = (fun _ => (1 : Int)) by
    apply funext; intro i
    rw [H_first_column k (S i)]
    simp]
  exact fsum_ones

/-- Top-left embedding `Fin (d j) → Fin (d k)` for `j ≤ k`. -/
def topLeftEmb {j k : Nat} (h : j ≤ k) : Fin (d j) → Fin (d k) := Fin.castLE (d_monotone h)

/-- The top-left `d j × d j` block of `H k` is exactly `H j`. -/
theorem topLeft_block : ∀ {j k : Nat} (h : j ≤ k) (a b : Fin (d j)),
    H k (topLeftEmb h a) (topLeftEmb h b) = H j a b := by
  intro j k h
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    intro a b; rfl
  | succ k ih =>
    intro a b
    by_cases hjk : j ≤ k
    · have h1 : H (k + 1) (topLeftEmb h a) (topLeftEmb h b) = Hn k a.val b.val := by
        rw [show H (k + 1) (topLeftEmb h a) (topLeftEmb h b) = Hn (k + 1) a.val b.val from rfl]
        rw [Hn_succ_ll (by
            have ha := a.isLt
            have hd := d_monotone hjk
            omega)
          (by
            have hb := b.isLt
            have hd := d_monotone hjk
            omega)]
      rw [h1]
      exact ih hjk a b
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have ha : topLeftEmb h a = a := by apply Fin.ext; rfl
      have hb : topLeftEmb h b = b := by apply Fin.ext; rfl
      rw [ha, hb]

/-- The top-left block has exact flat spectrum: its Gram matrix is `d j • I`. -/
theorem topLeft_gram {j k : Nat} (h : j ≤ k) :
    matMul (transpose (submatrix (H k) (topLeftEmb h) (topLeftEmb h)))
      (submatrix (H k) (topLeftEmb h) (topLeftEmb h)) = smul (d j : Int) (identity (d j)) := by
  apply funext; intro a; apply funext; intro b
  simp only [matMul, transpose, submatrix, smul, identity]
  rw [show (fun l : Fin (d j) => H k (topLeftEmb h l) (topLeftEmb h a) * H k (topLeftEmb h l) (topLeftEmb h b)) =
    (fun l => H j l a * H j l b) by
      apply funext; intro l
      rw [topLeft_block h, topLeft_block h]]
  rw [H_gram j a b]
  by_cases hab : a = b
  · subst b; simp
  · simp [hab]

/-- Flat-spectrum certificate: every Rayleigh quotient of the top-left block
equals `d j` exactly, so its operator norm squared is exactly `d j`
(unnormalized), i.e. the wall value `s/N` normalized — achieved with equality. -/
theorem topLeft_flat_spectrum {j k : Nat} (h : j ≤ k) (x : Fin (d j) → Int) :
    vecNormSq (matVecMul (submatrix (H k) (topLeftEmb h) (topLeftEmb h)) x) = (d j : Int) * vecNormSq x := by
  rw [vecNormSq_matVecMul, topLeft_gram h]
  simp only [smul, identity]
  calc
    fsum (fun a : Fin (d j) => fsum (fun b : Fin (d j) => x a * ((d j : Int) * (if a = b then 1 else 0)) * x b))
        = fsum (fun a => fsum (fun b => if b = a then (d j : Int) * (x a * x a) else 0)) := by
      apply fsum_congr; intro a
      apply fsum_congr; intro b
      by_cases hab : a = b
      · subst b; simp; grind
      · simp [hab, Ne.symm hab]
    _ = fsum (fun a => (d j : Int) * (x a * x a)) := by
      apply fsum_congr; intro a; rw [fsum_delta]
    _ = (d j : Int) * fsum (fun a => x a * x a) := by rw [fsum_mul_left]
    _ = (d j : Int) * vecNormSq x := rfl

/-- Every `s × s` submatrix of `H k` has exact Frobenius energy `s²` (entries `±1`). -/
theorem frobSq_submatrix_H {s k : Nat} (φ ψ : Fin s → Fin (d k)) :
    frobSq (submatrix (H k) φ ψ) = (s : Int) * (s : Int) := by
  simp only [frobSq, submatrix]
  calc
    fsum (fun a : Fin s => fsum (fun b : Fin s => H k (φ a) (ψ b) * H k (φ a) (ψ b)))
        = fsum (fun _ : Fin s => fsum (fun _ : Fin s => (1 : Int))) := by
      apply fsum_congr; intro a
      apply fsum_congr; intro b
      rcases H_entries k (φ a) (ψ b) with (h | h) <;> rw [h] <;> simp
    _ = fsum (fun _ : Fin s => (s : Int)) := by
      apply fsum_congr; intro a; rw [fsum_ones]
    _ = (s : Int) * (s : Int) := by rw [fsum_const]

end FastJL
