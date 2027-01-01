import FmmRigidity.Ring

/-!
# Rectangular matrices over a commutative ring

`Mat m n R` is the type of `m × n` matrices. We prove associativity of multiplication, the
identity laws, scalar laws and cyclic invariance of the trace.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing

/-- `m × n` matrices with entries in `R`. -/
def Mat (m n : Nat) (R : Type) : Type := Fin m → Fin n → R

namespace Mat

variable {R : Type} [CRing R] {m n p q : Nat}

omit [CRing R] in
theorem ext {A B : Mat m n R} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- Matrix product. -/
def mul (A : Mat m n R) (B : Mat n p R) : Mat m p R := fun i k => sumF n (fun j => A i j * B j k)

instance : HMul (Mat m n R) (Mat n p R) (Mat m p R) := ⟨mul⟩

theorem mul_apply (A : Mat m n R) (B : Mat n p R) (i : Fin m) (k : Fin p) :
    (A * B) i k = sumF n (fun j => A i j * B j k) := rfl

/-- Identity matrix. -/
def one (n : Nat) : Mat n n R := fun i j => if i = j then 1 else 0

instance : OfNat (Mat n n R) 1 := ⟨one n⟩

theorem one_apply (i j : Fin n) : (1 : Mat n n R) i j = if i = j then 1 else 0 := rfl

/-- Scalar multiple. -/
def smul (c : R) (A : Mat m n R) : Mat m n R := fun i j => c * A i j

instance : HSMul R (Mat m n R) (Mat m n R) := ⟨smul⟩

theorem smul_apply (c : R) (A : Mat m n R) (i : Fin m) (j : Fin n) : (c • A) i j = c * A i j :=
  rfl

/-- Trace of a square matrix. -/
def trace (A : Mat n n R) : R := sumF n (fun i => A i i)

theorem mul_assoc (A : Mat m n R) (B : Mat n p R) (C : Mat p q R) :
    A * B * C = A * (B * C) := by
  apply ext; intro i l
  simp only [mul_apply, sumF_mul, mul_sumF]
  rw [sumF_comm]
  apply sumF_congr; intro j
  apply sumF_congr; intro k
  exact CRing.mul_assoc _ _ _

theorem mul_one (A : Mat m n R) : A * (1 : Mat n n R) = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  have h : ∀ k, (A i k * (if k = j then (1 : R) else 0)) = (if k = j then A i k else 0) :=
    fun k => by
      by_cases hk : k = j
      · simp only [hk, ↓reduceIte, CRing.mul_one]
      · simp only [hk, ↓reduceIte, CRing.mul_zero]
  rw [sumF_congr h, sumF_single]

theorem one_mul (A : Mat m n R) : (1 : Mat m m R) * A = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  have h : ∀ k, ((if i = k then (1 : R) else 0) * A k j) = (if i = k then A k j else 0) :=
    fun k => by
      by_cases hk : i = k
      · simp only [hk, ↓reduceIte, CRing.one_mul']
      · simp only [hk, ↓reduceIte, CRing.zero_mul]
  rw [sumF_congr h, sumF_single']

theorem smul_mul (c : R) (A : Mat m n R) (B : Mat n p R) : (c • A) * B = c • (A * B) := by
  apply ext; intro i k
  simp only [mul_apply, smul_apply, mul_sumF]
  exact sumF_congr fun j => CRing.mul_assoc _ _ _

theorem mul_smul (c : R) (A : Mat m n R) (B : Mat n p R) : A * (c • B) = c • (A * B) := by
  apply ext; intro i k
  simp only [mul_apply, smul_apply, mul_sumF]
  exact sumF_congr fun j => CRing.mul_left_comm _ _ _

theorem smul_smul (c d : R) (A : Mat m n R) : c • (d • A) = (c * d) • A := by
  apply ext; intro i j
  simp only [smul_apply]
  exact (CRing.mul_assoc _ _ _).symm

theorem one_smul (A : Mat m n R) : (1 : R) • A = A := by
  apply ext; intro i j
  exact CRing.one_mul' _

theorem trace_smul (c : R) (A : Mat n n R) : trace (c • A) = c * trace A := by
  simp only [trace, smul_apply, mul_sumF]

/-- Cyclic invariance of the trace. -/
theorem trace_mul_comm (A : Mat m n R) (B : Mat n m R) : trace (A * B) = trace (B * A) := by
  simp only [trace, mul_apply]
  rw [sumF_comm]
  apply sumF_congr; intro j
  apply sumF_congr; intro i
  exact CRing.mul_comm _ _

/-- A linear combination `∑_w c w • N w`. -/
def lsum {k : Nat} (c : Fin k → R) (N : Fin k → Mat m n R) : Mat m n R :=
  fun a b => sumF k (fun w => c w * N w a b)

theorem conj_lsum {k : Nat} (X : Mat m n R) (Y : Mat p q R) (c : Fin k → R)
    (N : Fin k → Mat n p R) (i : Fin m) (j : Fin q) :
    (X * (lsum c N * Y)) i j = sumF k (fun w => c w * (X * (N w * Y)) i j) := by
  simp only [mul_apply, lsum, sumF_mul, mul_sumF]
  rw [sumF_congr (fun a => sumF_comm p k _), sumF_comm]
  apply sumF_congr; intro w
  apply sumF_congr; intro a
  apply sumF_congr; intro b
  simp only [CRing.mul_assoc, CRing.mul_left_comm (c w)]

end Mat

/-- An invertible square matrix together with its two-sided inverse. -/
structure GL (n : Nat) (R : Type) [CRing R] where
  M : Mat n n R
  inv : Mat n n R
  mul_inv : M * inv = 1
  inv_mul : inv * M = 1

namespace GL

variable {R : Type} [CRing R] {n m : Nat}

theorem inv_mul_cancel_left (P : GL n R) (A : Mat n m R) : P.inv * (P.M * A) = A := by
  rw [← Mat.mul_assoc, P.inv_mul, Mat.one_mul]

theorem conj_mul (P : GL n R) (A B : Mat n n R) :
    P.M * (A * B * P.inv) = (P.M * (A * P.inv)) * (P.M * (B * P.inv)) := by
  simp only [Mat.mul_assoc, inv_mul_cancel_left]

theorem trace_conj (P : GL n R) (A : Mat n n R) : Mat.trace (P.M * (A * P.inv)) = Mat.trace A := by
  rw [Mat.trace_mul_comm, Mat.mul_assoc, P.inv_mul, Mat.mul_one]

end GL

end FmmRigidity
