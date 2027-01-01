import FmmRigidity.Matrix
import FmmRigidity.Rational

/-!
# Integer matrices inside rational matrices

The integers form a `CRing`, so `Mat m n Int` has a product. The entrywise embedding into
`Mat m n Q` respects products, scalars and traces, and is injective.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

instance intCRing : CRing Int where
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

namespace Mat

variable {m n p : Nat}

instance decEq {R : Type} [DecidableEq R] : DecidableEq (Mat m n R) := fun A B =>
  have : Decidable (∀ i j, A i j = B i j) :=
    @Nat.decidableForallFin m (fun i => ∀ j, A i j = B i j)
      (fun i => @Nat.decidableForallFin n (fun j => A i j = B i j)
        (fun j => (inferInstance : DecidableEq R) (A i j) (B i j)))
  decidable_of_iff (∀ i j, A i j = B i j) ⟨ext, fun h _ _ => h ▸ rfl⟩

/-- Entrywise embedding of an integer matrix. -/
def ofInt (A : Mat m n Int) : Mat m n Q := fun i j => Q.ofInt (A i j)

theorem ofInt_apply (A : Mat m n Int) (i : Fin m) (j : Fin n) : ofInt A i j = Q.ofInt (A i j) :=
  rfl

end Mat

theorem Q.ofInt_sumF (n : Nat) (f : Fin n → Int) :
    Q.ofInt (sumF n f) = sumF n (fun i => Q.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumF_succ, sumF_succ, ← ih]
    exact Q.ofInt_add _ _

namespace Mat

variable {m n p : Nat}

theorem ofInt_mul (A : Mat m n Int) (B : Mat n p Int) : ofInt (A * B) = ofInt A * ofInt B := by
  apply ext; intro i k
  simp only [ofInt_apply, mul_apply]
  rw [Q.ofInt_sumF]
  exact sumF_congr fun j => Q.ofInt_mul _ _

theorem ofInt_smul (c : Int) (A : Mat m n Int) : ofInt (c • A) = Q.ofInt c • ofInt A := by
  apply ext; intro i j
  exact Q.ofInt_mul _ _

theorem ofInt_one : ofInt (1 : Mat n n Int) = (1 : Mat n n Q) := by
  apply ext; intro i j
  simp only [ofInt_apply, one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rfl

theorem ofInt_inj {A B : Mat m n Int} (h : ofInt A = ofInt B) : A = B := by
  apply ext; intro i j
  exact Q.ofInt_inj (congrFun (congrFun h i) j)

theorem trace_ofInt (A : Mat n n Int) : trace (ofInt A) = Q.ofInt (trace A) := by
  simp only [trace, ofInt_apply]
  rw [Q.ofInt_sumF]

end Mat

end FmmRigidity
