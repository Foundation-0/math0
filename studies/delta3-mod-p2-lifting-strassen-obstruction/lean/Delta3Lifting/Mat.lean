/-
  Explicit 3×3 integer matrices: product, adjugate, determinant, and the identities
  adj(XY) = adj(Y)·adj(X), X·adj(X) = det(X)·I, adj(X)·X = det(X)·I.
-/
import Delta3Lifting.Defs

namespace Delta3Lifting

structure Mat where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

namespace Mat

def mul (X Y : Mat) : Mat :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10 + X.a02 * Y.a20,
   X.a00 * Y.a01 + X.a01 * Y.a11 + X.a02 * Y.a21,
   X.a00 * Y.a02 + X.a01 * Y.a12 + X.a02 * Y.a22,
   X.a10 * Y.a00 + X.a11 * Y.a10 + X.a12 * Y.a20,
   X.a10 * Y.a01 + X.a11 * Y.a11 + X.a12 * Y.a21,
   X.a10 * Y.a02 + X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a20 * Y.a00 + X.a21 * Y.a10 + X.a22 * Y.a20,
   X.a20 * Y.a01 + X.a21 * Y.a11 + X.a22 * Y.a21,
   X.a20 * Y.a02 + X.a21 * Y.a12 + X.a22 * Y.a22⟩

instance : Mul Mat := ⟨mul⟩

def sub (X Y : Mat) : Mat :=
  ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a02 - Y.a02, X.a10 - Y.a10, X.a11 - Y.a11,
   X.a12 - Y.a12, X.a20 - Y.a20, X.a21 - Y.a21, X.a22 - Y.a22⟩

def smul (c : Int) (X : Mat) : Mat :=
  ⟨c * X.a00, c * X.a01, c * X.a02, c * X.a10, c * X.a11, c * X.a12, c * X.a20,
   c * X.a21, c * X.a22⟩

def adj (X : Mat) : Mat :=
  ⟨X.a11 * X.a22 - X.a12 * X.a21, X.a02 * X.a21 - X.a01 * X.a22, X.a01 * X.a12 - X.a02 * X.a11,
   X.a12 * X.a20 - X.a10 * X.a22, X.a00 * X.a22 - X.a02 * X.a20, X.a02 * X.a10 - X.a00 * X.a12,
   X.a10 * X.a21 - X.a11 * X.a20, X.a01 * X.a20 - X.a00 * X.a21, X.a00 * X.a11 - X.a01 * X.a10⟩

def det (X : Mat) : Int :=
  X.a00 * (X.a11 * X.a22 - X.a12 * X.a21) - X.a01 * (X.a10 * X.a22 - X.a12 * X.a20) +
    X.a02 * (X.a10 * X.a21 - X.a11 * X.a20)

theorem mul_def (X Y : Mat) : X * Y = mul X Y := rfl

theorem mul_assoc (X Y Z : Mat) : X * Y * Z = X * (Y * Z) := by
  cases X; cases Y; cases Z
  simp only [mul_def, mul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem adj_mul (X Y : Mat) : adj (X * Y) = adj Y * adj X := by
  cases X; cases Y
  simp only [mul_def, mul, adj, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_adj_mul (X Y : Mat) : X * (adj X * Y) = smul (det X) Y := by
  cases X; cases Y
  simp only [mul_def, mul, adj, det, smul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem adj_mul_mul (X Y : Mat) : adj X * (X * Y) = smul (det X) Y := by
  cases X; cases Y
  simp only [mul_def, mul, adj, det, smul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_smul (X Y : Mat) (c : Int) : X * smul c Y = smul c (X * Y) := by
  cases X; cases Y
  simp only [mul_def, mul, smul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem smul_mul (X Y : Mat) (c : Int) : smul c X * Y = smul c (X * Y) := by
  cases X; cases Y
  simp only [mul_def, mul, smul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem sub_smul (X Y : Mat) (c : Int) : sub (smul c X) (smul c Y) = smul c (sub X Y) := by
  cases X; cases Y
  simp only [sub, smul, Mat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem sub_self (X : Mat) : sub X X = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  cases X; simp only [sub, Mat.mk.injEq]; omega

/-- entrywise congruence of matrices modulo m -/
def Cong (m : Int) (X Y : Mat) : Prop :=
  MEq m X.a00 Y.a00 ∧ MEq m X.a01 Y.a01 ∧ MEq m X.a02 Y.a02 ∧ MEq m X.a10 Y.a10 ∧
    MEq m X.a11 Y.a11 ∧ MEq m X.a12 Y.a12 ∧ MEq m X.a20 Y.a20 ∧ MEq m X.a21 Y.a21 ∧
    MEq m X.a22 Y.a22

theorem Cong.mul {m : Int} {X Y Z W : Mat} (h₁ : Cong m X Y) (h₂ : Cong m Z W) :
    Cong m (X * Z) (Y * W) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := h₁
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩ := h₂
  unfold Cong
  simp only [mul_def, Mat.mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact MEq.add (MEq.add (MEq.mul ‹_› ‹_›) (MEq.mul ‹_› ‹_›)) (MEq.mul ‹_› ‹_›)

theorem Cong.sub {m : Int} {X Y Z W : Mat} (h₁ : Cong m X Y) (h₂ : Cong m Z W) :
    Cong m (Mat.sub X Z) (Mat.sub Y W) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := h₁
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩ := h₂
  exact ⟨MEq.sub x0 z0, MEq.sub x1 z1, MEq.sub x2 z2, MEq.sub x3 z3, MEq.sub x4 z4,
    MEq.sub x5 z5, MEq.sub x6 z6, MEq.sub x7 z7, MEq.sub x8 z8⟩

theorem Cong.adj {m : Int} {X Y : Mat} (h : Cong m X Y) : Cong m (Mat.adj X) (Mat.adj Y) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := h
  unfold Cong
  simp only [Mat.adj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact MEq.sub (MEq.mul ‹_› ‹_›) (MEq.mul ‹_› ‹_›)

end Mat
end Delta3Lifting
