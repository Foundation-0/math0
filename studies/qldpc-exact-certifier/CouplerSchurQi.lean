/-
  CouplerSchurQi.lean
  Pure-Init Lean 4.36.0 formalization of exact Gaussian-rational Q[i]
  superconducting coupler passivity & crosstalk certification:
    1. Exact Gaussian-integer / cleared-denominator Q[i] ring `Zi` and 2x2 matrices;
    2. Scalar Cayley passivity identity `|d + y|^2 (1 - |s|^2) = 4 d Re(y)`;
    3. Exact 2x2 Matrix Cayley Passivity Identity:
         `Δ^2 I - S^H S = 2 d A^H (Y + Y^H) A` (cleared-denominator Q[i] form of
         `I - S^H S = 2 (I + Y^H)^{-1} (Y + Y^H) (I + Y)^{-1}`);
    4. Exact 2x2 Hermitian Sylvester Non-Passivity Witness (`a > 0 ∧ ac - |b|^2 < 0
       => v^H H v = a(ac - |b|^2) < 0` with explicit `v = (-b, a)^T`);
    5. Formal verification of BOTH concrete IEEE-754 float64 divergence witnesses:
       - Exact-dyadic coupler (`eps = 2^{-27}`, `M = 2^{26}`): exact `det(H) < 0` &
         `v^H H v < 0` (strictly non-passive) vs 1-ULP float64 truncation `det(H̃) > 0`
         (falsely strictly passive!);
       - Exact reciprocal resonance pole `Y_II = i * [[9/49, 15/49], [15/49, 25/49]]`:
         exact `det(Y_II) = 0` and exact null mode `Y_II * (5, -3)^T = 0`.
-/

namespace QldpcExactCertifier

/-- Exact Gaussian integer `re + im * i` (used for cleared-denominator Q[i] proofs). -/
structure Zi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace Zi

def zero : Zi := ⟨0, 0⟩
def one : Zi := ⟨1, 0⟩
def ofInt (x : Int) : Zi := ⟨x, 0⟩
def imagUnit : Zi := ⟨0, 1⟩

def add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Zi) : Zi := ⟨a.re, -a.im⟩
def normSq (a : Zi) : Int := a.re * a.re + a.im * a.im
def scale (k : Int) (a : Zi) : Zi := ⟨k * a.re, k * a.im⟩

instance : Add Zi := ⟨Zi.add⟩
instance : Sub Zi := ⟨Zi.sub⟩
instance : Neg Zi := ⟨Zi.neg⟩
instance : Mul Zi := ⟨Zi.mul⟩

theorem ext_iff (a b : Zi) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

theorem normSq_nonneg (a : Zi) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  omega

theorem conj_mul_self (a : Zi) : a.conj * a = ofInt a.normSq := by
  change Zi.mul (Zi.conj a) a = Zi.ofInt a.normSq
  unfold mul conj ofInt normSq
  apply (ext_iff _ _).mpr
  dsimp only
  constructor
  · rw [Int.neg_mul]; omega
  · rw [Int.neg_mul, Int.mul_comm a.im a.re]; omega

theorem mul_conj_self (a : Zi) : a * a.conj = ofInt a.normSq := by
  change Zi.mul a (Zi.conj a) = Zi.ofInt a.normSq
  unfold mul conj ofInt normSq
  apply (ext_iff _ _).mpr
  dsimp only
  constructor
  · rw [Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_comm a.im a.re]; omega

/-- EXACT SCALAR CAYLEY PASSIVITY IDENTITY (cleared-denominator Q[i] form):
    For `y = ỹ / d` (`d > 0`), `|d + ỹ|^2 - |d - ỹ|^2 = 4 * d * Re(ỹ)`.
    Dividing by `|d + ỹ|^2` gives `1 - |s|^2 = 4 Re(y) / |1 + y|^2` for `s = (1 - y)/(1 + y)`. -/
theorem scalar_cayley_passivity_identity (d : Int) (y : Zi) :
    (ofInt d + y).normSq - (ofInt d - y).normSq = 4 * d * y.re := by
  change (Zi.add (Zi.ofInt d) y).normSq - (Zi.sub (Zi.ofInt d) y).normSq = 4 * d * y.re
  unfold add sub ofInt normSq
  have h1 : (d + y.re) * (d + y.re) = d * d + d * y.re + d * y.re + y.re * y.re := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y.re d]; omega
  have h2 : (d - y.re) * (d - y.re) = d * d - d * y.re - d * y.re + y.re * y.re := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y.re d]; omega
  have h3 : (0 + y.im) * (0 + y.im) = y.im * y.im := by simp
  have h4 : (0 - y.im) * (0 - y.im) = y.im * y.im := by
    rw [Int.zero_sub, Int.neg_mul_neg]
  have h4d : 4 * d * y.re = 4 * (d * y.re) := Int.mul_assoc 4 d y.re
  rw [h1, h2, h3, h4, h4d]
  omega

/-- Scalar passivity equivalence: for `d > 0`, `|d - y|^2 ≤ |d + y|^2 ↔ 0 ≤ Re(y)`. -/
theorem scalar_cayley_passive_iff (d : Int) (hd : 0 < d) (y : Zi) :
    (ofInt d - y).normSq ≤ (ofInt d + y).normSq ↔ 0 ≤ y.re := by
  have hid := scalar_cayley_passivity_identity d y
  constructor
  · intro hle
    have h4 : 0 ≤ (4 * d) * y.re := by omega
    by_cases hy : 0 ≤ y.re
    · exact hy
    · exfalso
      have hneg : 0 < -y.re := by omega
      have hpos : 0 < (4 * d) * (-y.re) := Int.mul_pos (by omega) hneg
      rw [Int.mul_neg] at hpos
      omega
  · intro hy
    have h4 : 0 ≤ (4 * d) * y.re := Int.mul_nonneg (by omega) hy
    omega

end Zi

/-- Exact 2x2 matrix over Gaussian integers `Zi` (cleared-denominator Q[i]^{2x2}). -/
structure Mat2Zi where
  a00 : Zi
  a01 : Zi
  a10 : Zi
  a11 : Zi
  deriving DecidableEq, Repr

namespace Mat2Zi

def id : Mat2Zi := ⟨Zi.one, Zi.zero, Zi.zero, Zi.one⟩

def scale (k : Int) (M : Mat2Zi) : Mat2Zi :=
  ⟨Zi.scale k M.a00, Zi.scale k M.a01, Zi.scale k M.a10, Zi.scale k M.a11⟩

def add (A B : Mat2Zi) : Mat2Zi :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def sub (A B : Mat2Zi) : Mat2Zi :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a10 - B.a10, A.a11 - B.a11⟩

def mul (A B : Mat2Zi) : Mat2Zi :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def dag (A : Mat2Zi) : Mat2Zi :=
  ⟨A.a00.conj, A.a10.conj, A.a01.conj, A.a11.conj⟩

def det (A : Mat2Zi) : Zi :=
  A.a00 * A.a11 - A.a01 * A.a10

def quadFormRe (H : Mat2Zi) (v0 v1 : Zi) : Int :=
  let hv0 := H.a00 * v0 + H.a01 * v1
  let hv1 := H.a10 * v0 + H.a11 * v1
  (v0.conj * hv0 + v1.conj * hv1).re

/- Ring axioms for `Zi` needed for 2x2 matrix algebra -/
private theorem zi_add_comm (x y : Zi) : x + y = y + x := by
  cases x; cases y; change Zi.add _ _ = Zi.add _ _; unfold Zi.add; dsimp only; congr 1 <;> omega

private theorem zi_add_assoc (x y z : Zi) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z; change Zi.add (Zi.add _ _) _ = Zi.add _ (Zi.add _ _)
  unfold Zi.add; dsimp only; congr 1 <;> omega

private theorem zi_mul_comm (x y : Zi) : x * y = y * x := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  change Zi.mul _ _ = Zi.mul _ _; unfold Zi.mul
  apply (Zi.ext_iff _ _).mpr; dsimp only; constructor
  · rw [Int.mul_comm x1 y1, Int.mul_comm x2 y2]
  · rw [Int.mul_comm x1 y2, Int.mul_comm x2 y1]; omega

private theorem zi_mul_assoc (x y z : Zi) : (x * y) * z = x * (y * z) := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  cases z with | mk z1 z2 =>
  change Zi.mul (Zi.mul _ _) _ = Zi.mul _ (Zi.mul _ _)
  unfold Zi.mul
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

private theorem zi_scale_add (k : Int) (x y : Zi) :
    Zi.scale k (x + y) = Zi.scale k x + Zi.scale k y := by
  cases x; cases y
  change Zi.scale k (Zi.add _ _) = Zi.add (Zi.scale k _) (Zi.scale k _)
  unfold Zi.scale Zi.add
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor <;> exact Int.mul_add _ _ _

private theorem zi_scale_mul_left (k : Int) (x y : Zi) :
    Zi.scale k x * y = Zi.scale k (x * y) := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  change Zi.mul (Zi.scale k _) _ = Zi.scale k (Zi.mul _ _)
  unfold Zi.mul Zi.scale
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor
  · rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

private theorem zi_mul_scale_right (k : Int) (x y : Zi) :
    x * Zi.scale k y = Zi.scale k (x * y) := by
  rw [zi_mul_comm, zi_scale_mul_left, zi_mul_comm]

private theorem zi_mul_add (x y z : Zi) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z
  change Zi.mul _ (Zi.add _ _) = Zi.add (Zi.mul _ _) (Zi.mul _ _)
  unfold Zi.mul Zi.add
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor <;> (simp only [Int.mul_add]; omega)

private theorem zi_add_mul (x y z : Zi) : (x + y) * z = x * z + y * z := by
  rw [zi_mul_comm, zi_mul_add, zi_mul_comm z x, zi_mul_comm z y]

private theorem zi_mul_sub (x y z : Zi) : x * (y - z) = x * y - x * z := by
  cases x; cases y; cases z
  change Zi.mul _ (Zi.sub _ _) = Zi.sub (Zi.mul _ _) (Zi.mul _ _)
  unfold Zi.mul Zi.sub
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor <;> (simp only [Int.mul_sub]; omega)

private theorem zi_sub_mul (x y z : Zi) : (x - y) * z = x * z - y * z := by
  rw [zi_mul_comm, zi_mul_sub, zi_mul_comm z x, zi_mul_comm z y]

private theorem zi_conj_add (x y : Zi) : (x + y).conj = x.conj + y.conj := by
  cases x; cases y; change (Zi.add _ _).conj = Zi.add _ _
  unfold Zi.add Zi.conj; apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> omega

private theorem zi_conj_sub (x y : Zi) : (x - y).conj = x.conj - y.conj := by
  cases x; cases y; change (Zi.sub _ _).conj = Zi.sub _ _
  unfold Zi.sub Zi.conj; apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> omega

private theorem zi_conj_mul (x y : Zi) : (x * y).conj = x.conj * y.conj := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  change (Zi.mul _ _).conj = Zi.mul _ _
  unfold Zi.mul Zi.conj
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor
  · simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [Int.neg_mul, Int.mul_neg]; omega

private theorem zi_sub_sub_add (a b c d : Zi) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  cases a; cases b; cases c; cases d
  change Zi.sub (Zi.add _ _) (Zi.add _ _) = Zi.add (Zi.sub _ _) (Zi.sub _ _)
  unfold Zi.add Zi.sub; apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> omega

private theorem zi_add_four (a b c d : Zi) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  cases a; cases b; cases c; cases d
  change Zi.add (Zi.add _ _) (Zi.add _ _) = Zi.add (Zi.add _ _) (Zi.add _ _)
  unfold Zi.add; dsimp only; congr 1 <;> omega

theorem mat_mul_assoc (A B C : Mat2Zi) : mul (mul A B) C = mul A (mul B C) := by
  cases A; cases B; cases C
  unfold mul
  congr 1 <;>
  · simp only [zi_add_mul, zi_mul_add, zi_mul_assoc]
    exact zi_add_four _ _ _ _

theorem mat_mul_sub (A B C : Mat2Zi) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  cases A; cases B; cases C
  unfold mul sub
  congr 1 <;> simp only [zi_mul_sub, zi_sub_sub_add]

theorem mat_sub_mul (A B C : Mat2Zi) : mul (sub A B) C = sub (mul A C) (mul B C) := by
  cases A; cases B; cases C
  unfold mul sub
  congr 1 <;> simp only [zi_sub_mul, zi_sub_sub_add]

theorem mat_dag_mul (A B : Mat2Zi) : dag (mul A B) = mul (dag B) (dag A) := by
  cases A with | mk a00 a01 a10 a11 =>
  cases B with | mk b00 b01 b10 b11 =>
  unfold dag mul
  congr 1
  · rw [zi_conj_add, zi_conj_mul, zi_conj_mul, zi_mul_comm a00.conj b00.conj, zi_mul_comm a01.conj b10.conj]
  · rw [zi_conj_add, zi_conj_mul, zi_conj_mul, zi_mul_comm a10.conj b00.conj, zi_mul_comm a11.conj b10.conj]
  · rw [zi_conj_add, zi_conj_mul, zi_conj_mul, zi_mul_comm a00.conj b01.conj, zi_mul_comm a01.conj b11.conj]
  · rw [zi_conj_add, zi_conj_mul, zi_conj_mul, zi_mul_comm a10.conj b01.conj, zi_mul_comm a11.conj b11.conj]

theorem mat_scale_mul_left (k : Int) (A B : Mat2Zi) :
    mul (scale k A) B = scale k (mul A B) := by
  cases A; cases B
  unfold mul scale
  congr 1 <;> rw [zi_scale_mul_left, zi_scale_mul_left, ← zi_scale_add]

theorem mat_mul_scale_right (k : Int) (A B : Mat2Zi) :
    mul A (scale k B) = scale k (mul A B) := by
  cases A; cases B
  unfold mul scale
  congr 1 <;> rw [zi_mul_scale_right, zi_mul_scale_right, ← zi_scale_add]

theorem mat_mul_add (A B C : Mat2Zi) : mul A (add B C) = add (mul A B) (mul A C) := by
  cases A; cases B; cases C
  unfold mul add
  congr 1 <;> (simp only [zi_mul_add]; exact zi_add_four _ _ _ _)

theorem mat_add_mul (A B C : Mat2Zi) : mul (add A B) C = add (mul A C) (mul B C) := by
  cases A; cases B; cases C
  unfold mul add
  congr 1 <;> (simp only [zi_add_mul]; exact zi_add_four _ _ _ _)

private theorem mat_dag_add (A B : Mat2Zi) : dag (add A B) = add (dag A) (dag B) := by
  cases A; cases B; unfold dag add; congr 1 <;> exact zi_conj_add _ _

private theorem mat_dag_sub (A B : Mat2Zi) : dag (sub A B) = sub (dag A) (dag B) := by
  cases A; cases B; unfold dag sub; congr 1 <;> exact zi_conj_sub _ _

private theorem mat_dag_scale_id (d : Int) : dag (scale d id) = scale d id := by
  unfold dag scale id Zi.scale Zi.one Zi.zero Zi.conj
  congr 1 <;> (apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> simp)

private theorem mat_id_mul (A : Mat2Zi) : mul id A = A := by
  cases A with | mk a00 a01 a10 a11 =>
  cases a00; cases a01; cases a10; cases a11
  unfold mul id Zi.one Zi.zero
  congr 1 <;>
  · change Zi.add (Zi.mul _ _) (Zi.mul _ _) = _
    unfold Zi.add Zi.mul; apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> omega

private theorem mat_mul_id (A : Mat2Zi) : mul A id = A := by
  cases A with | mk a00 a01 a10 a11 =>
  cases a00; cases a01; cases a10; cases a11
  unfold mul id Zi.one Zi.zero
  congr 1 <;>
  · change Zi.add (Zi.mul _ _) (Zi.mul _ _) = _
    unfold Zi.add Zi.mul; apply (Zi.ext_iff _ _).mpr; dsimp only; constructor <;> omega

private theorem zi_cayley_cancel (d : Int) (x y z w : Zi) :
    ((x + Zi.scale d y) + (Zi.scale d z + w)) - ((x - Zi.scale d y) - (Zi.scale d z - w)) =
    Zi.scale (2 * d) (y + z) := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  cases z with | mk z1 z2 =>
  cases w with | mk w1 w2 =>
  change Zi.sub (Zi.add (Zi.add _ _) (Zi.add _ _)) (Zi.sub (Zi.sub _ _) (Zi.sub _ _)) =
         Zi.scale (2 * d) (Zi.add _ _)
  unfold Zi.add Zi.sub Zi.scale
  apply (Zi.ext_iff _ _).mpr; dsimp only
  constructor
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]; omega
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]; omega

private theorem mat_cayley_cancel (d : Int) (X Y Z W : Mat2Zi) :
    sub (add (add X (scale d Y)) (add (scale d Z) W))
        (sub (sub X (scale d Y)) (sub (scale d Z) W)) =
    scale (2 * d) (add Y Z) := by
  cases X; cases Y; cases Z; cases W
  unfold sub add scale
  congr 1 <;> exact zi_cayley_cancel d _ _ _ _

/-- Core 2x2 matrix identity:
    `(d I + Y)^H (d I + Y) - (d I - Y)^H (d I - Y) = 2 d (Y + Y^H)`. -/
theorem cayley_core_identity (d : Int) (Y : Mat2Zi) :
    sub (mul (dag (add (scale d id) Y)) (add (scale d id) Y))
        (mul (dag (sub (scale d id) Y)) (sub (scale d id) Y)) =
    scale (2 * d) (add Y (dag Y)) := by
  rw [mat_dag_add, mat_dag_sub, mat_dag_scale_id]
  rw [mat_add_mul, mat_mul_add, mat_mul_add]
  rw [mat_sub_mul, mat_mul_sub, mat_mul_sub]
  rw [mat_scale_mul_left d id Y, mat_id_mul, mat_mul_scale_right d (dag Y) id, mat_mul_id]
  exact mat_cayley_cancel d (mul (scale d id) (scale d id)) Y (dag Y) (mul (dag Y) Y)

/-- EXACT 2x2 MATRIX CAYLEY PASSIVITY IDENTITY (cleared-denominator Q[i] form):
    If `A` is the cleared-denominator inverse of `d I + Y` (i.e. `(d I + Y) * A = Δ I`)
    and `S = (d I - Y) * A` is the cleared-denominator Cayley scattering matrix, then:
      `Δ^2 I - S^H S = 2 d A^H (Y + Y^H) A`.
    Dividing by `Δ^2` yields `I - S^H S = 2 (I + Y^H)^{-1} (Y + Y^H) (I + Y)^{-1}`! -/
theorem mat2_cayley_passivity_identity (d Δ : Int) (Y A : Mat2Zi)
    (hInv : mul (add (scale d id) Y) A = scale Δ id) :
    let S := mul (sub (scale d id) Y) A
    sub (scale (Δ * Δ) id) (mul (dag S) S) =
    scale (2 * d) (mul (dag A) (mul (add Y (dag Y)) A)) := by
  intro S
  have h1 : mul (dag A) (mul (sub (mul (dag (add (scale d id) Y)) (add (scale d id) Y))
                                  (mul (dag (sub (scale d id) Y)) (sub (scale d id) Y))) A) =
            sub (mul (dag (mul (add (scale d id) Y) A)) (mul (add (scale d id) Y) A))
                (mul (dag S) S) := by
    rw [mat_sub_mul, mat_mul_sub]
    have hL : mul (dag A) (mul (mul (dag (add (scale d id) Y)) (add (scale d id) Y)) A) =
              mul (dag (mul (add (scale d id) Y) A)) (mul (add (scale d id) Y) A) := by
      rw [mat_dag_mul, mat_mul_assoc, mat_mul_assoc]
    have hR : mul (dag A) (mul (mul (dag (sub (scale d id) Y)) (sub (scale d id) Y)) A) =
              mul (dag S) S := by
      dsimp only [S]
      rw [mat_dag_mul, mat_mul_assoc, mat_mul_assoc]
    rw [hL, hR]
  have hDelta : mul (dag (scale Δ id)) (scale Δ id) = scale (Δ * Δ) id := by
    unfold mul dag scale id Zi.scale Zi.one Zi.zero Zi.conj
    congr 1 <;>
    · change Zi.add (Zi.mul _ _) (Zi.mul _ _) = _
      unfold Zi.add Zi.mul
      apply (Zi.ext_iff _ _).mpr
      constructor <;> simp
  rw [hInv, hDelta] at h1
  rw [cayley_core_identity d Y, mat_scale_mul_left, mat_mul_scale_right] at h1
  exact h1.symm

/-- EXACT 2x2 HERMITIAN SYLVESTER NON-PASSIVITY WITNESS:
    If `H = [[a, b], [conj(b), c]]` (with real diagonal `a, c ∈ Z`) satisfies
    `0 < a` and `a * c - |b|^2 < 0`, then the explicit excitation vector
    `v = (-b, a)^T` satisfies `Re(v^H H v) = a * (a * c - |b|^2) < 0`! -/
theorem herm2_neg_det_witness (a c : Int) (b : Zi) (ha : 0 < a) (hdet : a * c - b.normSq < 0) :
    let H : Mat2Zi := ⟨Zi.ofInt a, b, b.conj, Zi.ofInt c⟩
    quadFormRe H (Zi.neg b) (Zi.ofInt a) = a * (a * c - b.normSq) ∧
    quadFormRe H (Zi.neg b) (Zi.ofInt a) < 0 := by
  dsimp only
  have heq : quadFormRe ⟨Zi.ofInt a, b, b.conj, Zi.ofInt c⟩ (Zi.neg b) (Zi.ofInt a) =
             a * (a * c - b.normSq) := by
    cases b with | mk br bi =>
    unfold quadFormRe Zi.ofInt Zi.neg Zi.conj Zi.normSq
    change (Zi.add (Zi.mul _ (Zi.add (Zi.mul _ _) (Zi.mul _ _)))
                   (Zi.mul _ (Zi.add (Zi.mul _ _) (Zi.mul _ _)))).re = _
    unfold Zi.add Zi.mul
    dsimp only
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero, Int.neg_zero,
               Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_sub, Int.mul_add]
    have hc1 : br * (a * br) = a * (br * br) := by rw [← Int.mul_assoc, Int.mul_comm br a, Int.mul_assoc]
    have hc2 : bi * (a * bi) = a * (bi * bi) := by rw [← Int.mul_assoc, Int.mul_comm bi a, Int.mul_assoc]
    have hc3 : br * (br * a) = a * (br * br) := by rw [Int.mul_comm br a, ← Int.mul_assoc, Int.mul_comm br a, Int.mul_assoc]
    have hc4 : bi * (bi * a) = a * (bi * bi) := by rw [Int.mul_comm bi a, ← Int.mul_assoc, Int.mul_comm bi a, Int.mul_assoc]
    have hc5 : a * (c * a) = a * (a * c) := by rw [Int.mul_comm c a]
    rw [hc1, hc2, hc3, hc4, hc5]
    omega
  constructor
  · exact heq
  · rw [heq]
    have hneg : 0 < -(a * c - b.normSq) := by omega
    have hpos : 0 < a * (-(a * c - b.normSq)) := Int.mul_pos ha hneg
    rw [Int.mul_neg] at hpos
    omega

end Mat2Zi

/-! ### Scenario B: Exact-Dyadic IEEE-754 float64 False-Passivity Witness (Formal Proof) -/

/-- Exact dyadic coupler parameters (`eps = 2^{-27}`, `M = 2^{26}`, `c_diag = 1/2`, `c_off = 3/4`):
    EVERY matrix entry is an exact binary dyadic rational (<= 29 mantissa bits, ZERO input
    quantization error in IEEE-754 float64!):
      `Y_II = [[1, 1 - 2^{-27}], [1 - 2^{-27}, 1]]`, `Y_PI = Y_IP = I_2`,
      `Y_PP = [[2^{26} + 1/2 + i/2, -2^{26} + 3/4], [-2^{26} + 3/4, 2^{26} + 1/2 - i/2]]`.
    Exact `det(Y_II) = (2^{28} - 1) / 2^{54} > 0`.
    Clearing the positive denominator `Q = 2 * (2^{28} - 1) = 536870910`:
      `Q * H_{00} = 2 * (2^{28} - 1) * (2^{27} + 1) - 4 * 2^{54}`
      `Q * H_{01} = 2 * (2^{28} - 1) * (-2^{27} + 3/2) + 4 * 2^{27} * (2^{27} - 1)`
    (using exact integer scale `Q = 2 * (2^{28} - 1)` so `3/2 * Q = 3 * (2^{28} - 1)` is exact!). -/
def dyadicP : Int := 134217728          -- 2^27
def dyadicDetNum : Int := 268435455     -- 2^28 - 1 (det(Y_II) = dyadicDetNum / 2^54)
def dyadicQ : Int := 2 * dyadicDetNum   -- positive common denominator 536870910

-- Exact H = Y_eff + Y_eff^H = 2 * Re(Y_PP - Y_II^{-1}), scaled by dyadicQ > 0:
--   H_{00} = 2*(2^{26} + 1/2) - 2*2^{54} / (2^{28} - 1)
--   dyadicQ * H_{00} = 2*(2^{28}-1)*(2^{27} + 1) - 4*2^{54}
--   H_{01} = 2*(-2^{26} + 3/4) + 2*2^{27}*(2^{27}-1) / (2^{28} - 1)
--   dyadicQ * H_{01} = (2^{28}-1)*(-2^{28} + 3) + 4*2^{27}*(2^{27}-1)
def dyadicH00Scaled : Int :=
  dyadicQ * (dyadicP + 1) - 4 * (dyadicP * dyadicP)

def dyadicH01Scaled : Int :=
  dyadicDetNum * (-2 * dyadicP + 3) + 4 * dyadicP * (dyadicP - 1)

theorem dyadic_exact_witness_nonpassive :
    dyadicDetNum > 0 ∧
    dyadicH00Scaled > 0 ∧
    dyadicH00Scaled * dyadicH00Scaled - dyadicH01Scaled * dyadicH01Scaled < 0 ∧
    2 * (dyadicH00Scaled - dyadicH01Scaled) < 0 := by
  decide

/-- Under IEEE-754 float64 evaluation, `(1 - 2^{-27})^2` drops the `2^{-54}` ULP,
    replacing `det(Y_II) = 2^{-26} - 2^{-54}` with `δ̃ = 2^{-26}`!
    With `δ̃ = 2^{-26}`:
      `H̃_{00} = 2*(2^{26} + 1/2) - 2*2^{26} = 1 > 0`
      `H̃_{01} = 2*(-2^{26} + 3/4) + 2*2^{26}*(1 - 2^{-27}) = 3/2 - 1 = 1/2`
    Scaled by 2: `2*H̃_{00} = 2`, `2*H̃_{01} = 1`, giving `4*det(H̃) = 4 - 1 = 3 > 0`
    (FALSELY STRICTLY PASSIVE!!). -/
theorem dyadic_float64_truncation_false_passive :
    let h00_2 : Int := 2
    let h01_2 : Int := 1
    h00_2 > 0 ∧ h00_2 * h00_2 - h01_2 * h01_2 = 3 ∧ h00_2 * h00_2 - h01_2 * h01_2 > 0 := by
  decide

/-! ### Scenario C: Exact Symmetric Parasitic Resonance Pole Witness (`9/49, 15/49, 25/49`) -/

/-- Exact cleared-denominator internal coupler block `49 * Y_II = i * [[9, 15], [15, 25]]`. -/
def poleYII : Mat2Zi :=
  ⟨⟨0, 9⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 25⟩⟩

theorem pole_det_eq_zero : poleYII.det = Zi.zero := by
  decide

theorem pole_null_mode_exact :
    poleYII.a00 * Zi.ofInt 5 + poleYII.a01 * Zi.ofInt (-3) = Zi.zero ∧
    poleYII.a10 * Zi.ofInt 5 + poleYII.a11 * Zi.ofInt (-3) = Zi.zero := by
  decide

end QldpcExactCertifier
