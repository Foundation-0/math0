import Erz26BigDescent.Recurrence
namespace Erz26

-- Formal differences. Keeping both natural terms proves the identity even
-- before cancellation. The integer represented by (a,b) is a-b.
structure Difference where
  pos : Nat
  neg : Nat

def Difference.value (x : Difference) : Int := Int.ofNat x.pos - Int.ofNat x.neg
def Difference.nonneg (x : Difference) := x.neg ≤ x.pos
def plus (x y : Difference) : Difference := ⟨x.pos+y.pos, x.neg+y.neg⟩

def J0 (p q : Poly) (k : Nat) : Difference :=
  ⟨p k * q k, t p k * q (k+1)⟩
def L (p : Poly) := J0 p p
def LR (p q : Poly) := ∀ k, p (k+1) * q k ≤ p k * q (k+1)
def LC (p : Poly) := ∀ k, (L p k).nonneg

theorem reduction (p q : Poly) (k : Nat) :
    L (fun i => p i + q i) k =
    plus (plus (L p k) (L q k)) (plus (J0 p q k) (J0 q p k)) := by
  have expand (a b c d : Nat) : (a+b)*(c+d) = a*c+b*d+(a*d+b*c) := by
    rw [dist, Nat.mul_add, Nat.mul_add]
    conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have shift : t (fun i => p i + q i) k = t p k + t q k := by cases k <;> rfl
  dsimp only [L, J0, plus]
  rw [shift, expand, expand (t p k)]

theorem mutual_term (p q : Poly) (h : LR q (t p)) (k : Nat) :
    (J0 p q k).nonneg := by
  change t p k * q (k+1) ≤ p k * q k
  rw [Nat.mul_comm, Nat.mul_comm (p k)]
  exact h k

theorem mutual_cross (p q : Poly) (h : LR p (t q)) (g : LR q (t p)) (k : Nat) :
    (plus (J0 p q k) (J0 q p k)).nonneg :=
  Nat.add_le_add (mutual_term p q g k) (mutual_term q p h k)

theorem sufficient (p q : Poly) (hp : LC p) (hq : LC q)
    (h : LR p (t q)) (g : LR q (t p)) : LC (fun i => p i + q i) := by
  intro k
  rw [reduction]
  exact Nat.add_le_add (Nat.add_le_add (hp k) (hq k)) (mutual_cross p q h g k)

theorem conditional_B (i : Nat) (hp : LC (E (i+1))) (hq : LC (D (i+1)))
    (h : LR (E (i+1)) (t (D (i+1)))) (g : LR (D (i+1)) (t (E (i+1)))) :
    LC (B (i+1)) := by
  intro k
  change t (B (i+1)) k * B (i+1) (k+1) ≤ B (i+1) k * B (i+1) k
  cases k with
  | zero => rw [t, Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    rw [t, split_B, split_B i (k+1+1), split_B i (k+1)]
    exact sufficient _ _ hp hq h g (k+1)
