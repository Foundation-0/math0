import PolarSubspace.Sum

/-!
# Finite matrices over the rationals

Rectangular matrices, transpose, product, and the entrywise (Frobenius) inner product `frob`.
-/

namespace PolarSubspace

/-- An `m` by `n` matrix with rational entries. -/
def Mat (m n : Nat) := Fin m → Fin n → Rat

namespace Mat

variable {m n k l : Nat}

instance : Zero (Mat m n) := ⟨fun _ _ => 0⟩
instance : One (Mat n n) := ⟨fun i j => if i = j then 1 else 0⟩
instance : Add (Mat m n) := ⟨fun A B i j => A i j + B i j⟩
instance : Sub (Mat m n) := ⟨fun A B i j => A i j - B i j⟩
instance : Neg (Mat m n) := ⟨fun A i j => -A i j⟩
instance : SMul Rat (Mat m n) := ⟨fun c A i j => c * A i j⟩
instance : HMul (Mat m k) (Mat k n) (Mat m n) := ⟨fun A B i j => sum fun p => A i p * B p j⟩

/-- Transpose. -/
def tr (A : Mat m n) : Mat n m := fun i j => A j i

@[inherit_doc] scoped postfix:max "ᵀ" => Mat.tr

theorem ext {A B : Mat m n} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext (h i)

@[simp] theorem zero_apply (i : Fin m) (j : Fin n) : (0 : Mat m n) i j = 0 := rfl
theorem one_apply (i j : Fin n) : (1 : Mat n n) i j = if i = j then 1 else 0 := rfl
@[simp] theorem add_apply (A B : Mat m n) (i j) : (A + B) i j = A i j + B i j := rfl
@[simp] theorem sub_apply (A B : Mat m n) (i j) : (A - B) i j = A i j - B i j := rfl
@[simp] theorem neg_apply (A : Mat m n) (i j) : (-A) i j = -A i j := rfl
@[simp] theorem smul_apply (c : Rat) (A : Mat m n) (i j) : (c • A) i j = c * A i j := rfl
@[simp] theorem tr_apply (A : Mat m n) (i j) : Aᵀ i j = A j i := rfl
theorem mul_apply (A : Mat m k) (B : Mat k n) (i j) :
    (A * B) i j = sum fun p => A i p * B p j := rfl

theorem mul_assoc (A : Mat m k) (B : Mat k l) (C : Mat l n) : A * B * C = A * (B * C) := by
  apply ext; intro i j
  simp only [mul_apply]
  calc sum (fun p => sum (fun q => A i q * B q p) * C p j)
      = sum (fun p => sum (fun q => A i q * B q p * C p j)) :=
        sum_congr fun p => (sum_mul_right _ _).symm
    _ = sum (fun q => sum (fun p => A i q * B q p * C p j)) := sum_comm _
    _ = _ := sum_congr fun q => by
        rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem mul_add (A : Mat m k) (B C : Mat k n) : A * (B + C) = A * B + A * C := by
  apply ext; intro i j
  simp only [mul_apply, add_apply]; rw [← sum_add]; exact sum_congr fun p => by grind

theorem add_mul (A B : Mat m k) (C : Mat k n) : (A + B) * C = A * C + B * C := by
  apply ext; intro i j
  simp only [mul_apply, add_apply]; rw [← sum_add]; exact sum_congr fun p => by grind

theorem mul_sub (A : Mat m k) (B C : Mat k n) : A * (B - C) = A * B - A * C := by
  apply ext; intro i j
  simp only [mul_apply, sub_apply]; rw [← sum_sub]; exact sum_congr fun p => by grind

theorem sub_mul (A B : Mat m k) (C : Mat k n) : (A - B) * C = A * C - B * C := by
  apply ext; intro i j
  simp only [mul_apply, sub_apply]; rw [← sum_sub]; exact sum_congr fun p => by grind

theorem mul_smul (c : Rat) (A : Mat m k) (B : Mat k n) : A * (c • B) = c • (A * B) := by
  apply ext; intro i j
  simp only [mul_apply, smul_apply]; rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem smul_mul (c : Rat) (A : Mat m k) (B : Mat k n) : (c • A) * B = c • (A * B) := by
  apply ext; intro i j
  simp only [mul_apply, smul_apply]; rw [← sum_mul_left]; exact sum_congr fun p => by grind

theorem mul_neg (A : Mat m k) (B : Mat k n) : A * (-B) = -(A * B) := by
  apply ext; intro i j
  simp only [mul_apply, neg_apply]; rw [← sum_neg]; exact sum_congr fun p => by grind

theorem neg_mul (A : Mat m k) (B : Mat k n) : (-A) * B = -(A * B) := by
  apply ext; intro i j
  simp only [mul_apply, neg_apply]; rw [← sum_neg]; exact sum_congr fun p => by grind

@[simp] theorem mul_zero (A : Mat m k) : A * (0 : Mat k n) = 0 := by
  apply ext; intro i j
  simp only [mul_apply, zero_apply]
  exact (sum_congr fun p => by grind).trans sum_zero

@[simp] theorem zero_mul (A : Mat k n) : (0 : Mat m k) * A = 0 := by
  apply ext; intro i j
  simp only [mul_apply, zero_apply]
  exact (sum_congr fun p => by grind).trans sum_zero

@[simp] theorem mul_one (A : Mat m n) : A * (1 : Mat n n) = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  rw [← sum_pick j (fun p => A i p)]
  exact sum_congr fun p => by split <;> grind

@[simp] theorem one_mul (A : Mat m n) : (1 : Mat m m) * A = A := by
  apply ext; intro i j
  simp only [mul_apply, one_apply]
  rw [← sum_pick i (fun p => A p j)]
  exact sum_congr fun p => by split <;> grind

@[simp] theorem tr_tr (A : Mat m n) : Aᵀᵀ = A := rfl
theorem tr_add (A B : Mat m n) : (A + B)ᵀ = Aᵀ + Bᵀ := rfl
theorem tr_sub (A B : Mat m n) : (A - B)ᵀ = Aᵀ - Bᵀ := rfl
theorem tr_neg (A : Mat m n) : (-A)ᵀ = -Aᵀ := rfl
theorem tr_smul (c : Rat) (A : Mat m n) : (c • A)ᵀ = c • Aᵀ := rfl
@[simp] theorem tr_zero : (0 : Mat m n)ᵀ = 0 := rfl

@[simp] theorem tr_one : (1 : Mat n n)ᵀ = 1 := by
  apply ext; intro i j
  simp only [tr_apply, one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem tr_mul (A : Mat m k) (B : Mat k n) : (A * B)ᵀ = Bᵀ * Aᵀ := by
  apply ext; intro i j
  simp only [tr_apply, mul_apply]; exact sum_congr fun p => by grind

end Mat

open Mat

variable {m n k l : Nat}

/-- Entrywise (Frobenius) inner product. -/
def frob (A B : Mat m n) : Rat := sum fun i => sum fun j => A i j * B i j

theorem frob_comm (A B : Mat m n) : frob A B = frob B A :=
  sum_congr fun _ => sum_congr fun _ => by grind

theorem frob_add_right (A B C : Mat m n) : frob A (B + C) = frob A B + frob A C := by
  unfold frob; rw [← sum_add]
  exact sum_congr fun i => by rw [← sum_add]; exact sum_congr fun j => by simp only [add_apply]; grind

theorem frob_smul_right (c : Rat) (A B : Mat m n) : frob A (c • B) = c * frob A B := by
  unfold frob; rw [← sum_mul_left]
  exact sum_congr fun i => by
    rw [← sum_mul_left]; exact sum_congr fun j => by simp only [smul_apply]; grind

theorem frob_add_left (A B C : Mat m n) : frob (A + B) C = frob A C + frob B C := by
  rw [frob_comm, frob_add_right, frob_comm C A, frob_comm C B]

theorem frob_smul_left (c : Rat) (A B : Mat m n) : frob (c • A) B = c * frob A B := by
  rw [frob_comm, frob_smul_right, frob_comm]

theorem sub_eq (A B : Mat m n) : A - B = A + (-1 : Rat) • B := by
  apply ext; intro i j; simp only [add_apply, sub_apply, smul_apply]; grind

theorem neg_eq (A : Mat m n) : -A = (-1 : Rat) • A := by
  apply ext; intro i j; simp only [neg_apply, smul_apply]; grind

theorem frob_sub_right (A B C : Mat m n) : frob A (B - C) = frob A B - frob A C := by
  rw [sub_eq, frob_add_right, frob_smul_right]; grind

theorem frob_sub_left (A B C : Mat m n) : frob (A - B) C = frob A C - frob B C := by
  rw [sub_eq, frob_add_left, frob_smul_left]; grind

theorem frob_neg_right (A B : Mat m n) : frob A (-B) = -frob A B := by
  rw [neg_eq, frob_smul_right]; grind

theorem frob_neg_left (A B : Mat m n) : frob (-A) B = -frob A B := by
  rw [neg_eq, frob_smul_left]; grind

@[simp] theorem frob_zero_right (A : Mat m n) : frob A 0 = 0 := by
  have h := frob_smul_right 0 A 0
  have e : (0 : Rat) • (0 : Mat m n) = 0 := by apply ext; intro i j; simp
  rw [e] at h; grind

theorem frob_tr (A B : Mat m n) : frob Aᵀ Bᵀ = frob A B := sum_comm _

/-- Move a left factor to the other side. -/
theorem frob_mul_left (A : Mat m k) (B : Mat k n) (C : Mat m n) :
    frob (A * B) C = frob B (Aᵀ * C) := by
  unfold frob
  calc sum (fun i => sum fun j => (A * B) i j * C i j)
      = sum (fun i => sum fun j => sum fun p => A i p * B p j * C i j) :=
        sum_congr fun i => sum_congr fun j => by rw [mul_apply, ← sum_mul_right]
    _ = sum (fun i => sum fun p => sum fun j => A i p * B p j * C i j) :=
        sum_congr fun i => sum_comm _
    _ = sum (fun p => sum fun i => sum fun j => A i p * B p j * C i j) := sum_comm _
    _ = sum (fun p => sum fun j => sum fun i => A i p * B p j * C i j) :=
        sum_congr fun p => sum_comm _
    _ = _ := sum_congr fun p => sum_congr fun j => by
        rw [mul_apply, ← sum_mul_left]; exact sum_congr fun i => by simp only [tr_apply]; grind

/-- Move a right factor to the other side. -/
theorem frob_mul_right (A : Mat m k) (B : Mat k n) (C : Mat m n) :
    frob (A * B) C = frob A (C * Bᵀ) := by
  rw [← frob_tr, tr_mul, frob_mul_left, ← frob_tr A, tr_mul]

theorem frob_self_nonneg (A : Mat m n) : 0 ≤ frob A A :=
  sum_nonneg _ fun _ => sum_nonneg _ fun _ => sq_nonneg _

theorem eq_zero_of_frob_self {A : Mat m n} (h : frob A A = 0) : A = 0 := by
  apply ext; intro i j
  have h1 := eq_zero_of_sum_eq_zero (fun i => sum_nonneg _ fun j => sq_nonneg (A i j)) h i
  exact eq_zero_of_sq (eq_zero_of_sum_eq_zero (fun j => sq_nonneg (A i j)) h1 j)

theorem frob_self_pos {A : Mat m n} (h : A ≠ 0) : 0 < frob A A := by
  have h1 := frob_self_nonneg A
  have h2 : frob A A ≠ 0 := fun e => h (eq_zero_of_frob_self e)
  grind

theorem eq_zero_of_tr_mul_self {A : Mat m n} (h : Aᵀ * A = 0) : A = 0 := by
  apply eq_zero_of_frob_self
  have : frob A A = frob (1 : Mat n n) (Aᵀ * A) := by
    rw [← frob_mul_left, Mat.mul_one]
  rw [this, h, frob_zero_right]

theorem eq_of_sub_eq_zero {A B : Mat m n} (h : A - B = 0) : A = B := by
  apply ext; intro i j
  have := congrFun (congrFun h i) j
  simp only [sub_apply, zero_apply] at this; grind

/-- Diagonal matrix. -/
def diag (d : Fin n → Rat) : Mat n n := fun i j => if i = j then d i else 0

theorem diag_apply (d : Fin n → Rat) (i j) : diag d i j = if i = j then d i else 0 := rfl

@[simp] theorem tr_diag (d : Fin n → Rat) : (diag d)ᵀ = diag d := by
  apply ext; intro i j
  simp only [tr_apply, diag_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem diag_one : diag (fun _ : Fin n => 1) = 1 := rfl

theorem mul_diag (A : Mat m n) (d : Fin n → Rat) (i j) : (A * diag d) i j = A i j * d j := by
  rw [mul_apply, ← sum_pick j (fun p => A i p * d p)]
  exact sum_congr fun p => by rw [diag_apply]; split <;> grind

theorem diag_mul (A : Mat m n) (d : Fin m → Rat) (i j) : (diag d * A) i j = d i * A i j := by
  rw [mul_apply, ← sum_pick i (fun p => d p * A p j)]
  exact sum_congr fun p => by rw [diag_apply]; split <;> grind

theorem diag_mul_diag (d e : Fin n → Rat) : diag d * diag e = diag fun i => d i * e i := by
  apply ext; intro i j
  rw [diag_mul]; simp only [diag_apply]; split <;> grind

/-- Pairing with a diagonal matrix only sees the diagonal. -/
theorem frob_diag (A : Mat n n) (d : Fin n → Rat) : frob A (diag d) = sum fun i => A i i * d i := by
  unfold frob
  exact sum_congr fun i => by
    rw [← sum_pick i (fun j => A i j * d i)]
    exact sum_congr fun j => by
      rw [diag_apply]
      by_cases h : i = j
      · simp [h]
      · simp only [h, Ne.symm h, ite_false]; grind

theorem frob_diag_diag (d e : Fin n → Rat) : frob (diag d) (diag e) = sum fun i => d i * e i := by
  rw [frob_diag]; exact sum_congr fun i => by simp [diag_apply]

/-- Symmetric half. -/
def symPart (A : Mat n n) : Mat n n := (1 / 2 : Rat) • (A + Aᵀ)

/-- Skew-symmetric half. -/
def skewPart (A : Mat n n) : Mat n n := (1 / 2 : Rat) • (A - Aᵀ)

theorem symPart_apply (A : Mat n n) (i j) : symPart A i j = (A i j + A j i) / 2 := by
  simp only [symPart, smul_apply, add_apply, tr_apply]; grind

theorem skewPart_apply (A : Mat n n) (i j) : skewPart A i j = (A i j - A j i) / 2 := by
  simp only [skewPart, smul_apply, sub_apply, tr_apply]; grind

theorem sym_add_skew (A : Mat n n) : symPart A + skewPart A = A := by
  apply ext; intro i j; simp only [add_apply, symPart_apply, skewPart_apply]; grind

theorem tr_symPart (A : Mat n n) : (symPart A)ᵀ = symPart A := by
  apply ext; intro i j; simp only [tr_apply, symPart_apply]; grind

theorem tr_skewPart (A : Mat n n) : (skewPart A)ᵀ = -skewPart A := by
  apply ext; intro i j; simp only [tr_apply, neg_apply, skewPart_apply]; grind

/-- Symmetric and skew-symmetric matrices are orthogonal. -/
theorem frob_sym_skew {S K : Mat n n} (hS : Sᵀ = S) (hK : Kᵀ = -K) : frob S K = 0 := by
  have h := frob_tr S K
  rw [hS, hK, frob_neg_right] at h; grind

end PolarSubspace
