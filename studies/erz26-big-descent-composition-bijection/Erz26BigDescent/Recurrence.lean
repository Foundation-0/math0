import Erz26BigDescent.BinaryWord
namespace Erz26

def D : Nat → Poly
  | 0 | 1 => fun _ => 0
  | i+2 => (row i).A

def E : Nat → Poly
  | 0 => fun _ => 0
  | 1 => unit
  | i+2 => fun k => t (row i).C k + t (row i).F k + unit k

def B : Nat → Poly
  | 0 | 1 => unit
  | i+2 => readout (row i)

theorem split_B (i k : Nat) : B (i+1) k = E (i+1) k + D (i+1) k := by
  cases i with
  | zero => rfl
  | succ i =>
    dsimp only [B, readout, E, D]
    rw [Nat.add_comm _ ((row i).A k), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem step_E (i k : Nat) : E (i+2) k = E (i+1) k + t (D (i+1)) k := by
  cases i with
  | zero => cases k <;> rfl
  | succ i =>
    cases k with
    | zero => rfl
    | succ k =>
      dsimp only [E, D, t, row, advance, unit]
      rw [Nat.add_comm ((row i).A k)]
      rfl

theorem step_D (i k : Nat) : D (i+3) k = D (i+2) k + t (B (i+1)) k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases i with
    | zero => cases k <;> rfl
    | succ i =>
      change (row (i+1)).A (k+1) + (row i).A k +
        t (row (i+1)).F k + unit k = (row (i+1)).A (k+1) + readout (row i) k
      rw [Nat.add_assoc, Nat.add_assoc, readout, Nat.add_assoc ((row i).A k), Nat.add_assoc ((row i).A k)]
      cases k <;> rfl

theorem step_B (i k : Nat) :
    B (i+3) k = B (i+2) k + t (D (i+2)) k + t (B (i+1)) k := by
  rw [split_B (i+2), step_E, step_D, split_B (i+1)]
  rw [← Nat.add_assoc, Nat.add_assoc (E _ _), Nat.add_comm (t (D _) _), ← Nat.add_assoc]

-- Move the two negative terms to the left, retaining natural coefficients.
theorem order_three (i k : Nat) :
    B (i+4) k + B (i+2) k + t (B (i+1)) k =
    B (i+3) k + B (i+3) k + t (B (i+2)) k + t (t (B (i+1))) k := by
  have h : t (D (i+3)) k = t (D (i+2)) k + t (t (B (i+1))) k := by
    cases k with
    | zero => rfl
    | succ k => exact step_D i k
  rw [step_B (i+1), h, step_B i]
  have rearrange (a b c d e : Nat) :
      a+b+c+(b+d)+e+a+c = a+b+c+(a+b+c)+e+d := by
    conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact rearrange _ _ _ _ _

theorem bases (k : Nat) :
    B 1 k = unit k ∧ B 2 k = unit k + unit k ∧
    B 3 k = unit k + unit k + t unit k + t unit k := by
  cases k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k => cases k <;> exact ⟨rfl,rfl,rfl⟩
