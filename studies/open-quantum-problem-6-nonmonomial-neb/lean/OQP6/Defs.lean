import OQP6.Sum

/-!
# Definitions: nice error bases, monomial bases, shift-and-multiply bases

Everything mirrors `FormalConjectures/OpenQuantumProblems/6.lean`
(`google-deepmind/formal-conjectures#11887`), with `ℂ` replaced by an arbitrary commutative ring
with involution in which a finite sum of norms `a * conj a` vanishes only if every `a` vanishes.
The field `ℂ` (and every `*`-subfield of `ℂ`) has this property.
-/

namespace OQP6
open Lean.Grind
attribute [local instance] Semiring.natCast

universe u

/-- A nontrivial commutative ring with an involution `conj` whose standard Hermitian forms are
anisotropic: `∑ aᵢ * conj aᵢ = 0` forces every `aᵢ = 0`. Satisfied by `ℂ`. -/
class PDStarRing (F : Type u) extends CommRing F where
  conj : F → F
  conj_conj : ∀ a, conj (conj a) = a
  conj_add : ∀ a b, conj (a + b) = conj a + conj b
  conj_mul : ∀ a b, conj (a * b) = conj a * conj b
  one_ne_zero : (1 : F) ≠ 0
  definite : ∀ l : List F, (l.foldr (fun a s => a * conj a + s) 0) = 0 → ∀ a ∈ l, a = 0

open PDStarRing

/-- Square matrices with rows and columns indexed by `ι`. -/
abbrev Mat (ι : Type) (F : Type u) := ι → ι → F

namespace Mat
variable {ι : Type} [Enum ι] [DecidableEq ι] {F : Type u}

/-- The identity matrix. -/
def one [CommRing F] : Mat ι F := fun i j => if i = j then 1 else 0
/-- Matrix product. -/
def mul [CommRing F] (A B : Mat ι F) : Mat ι F := fun i k => esum fun j => A i j * B j k
/-- Scalar multiple. -/
def smul [CommRing F] (c : F) (A : Mat ι F) : Mat ι F := fun i j => c * A i j
/-- Trace. -/
def tr [CommRing F] (A : Mat ι F) : F := esum fun i => A i i
/-- Conjugate transpose. -/
def ct [PDStarRing F] (A : Mat ι F) : Mat ι F := fun i j => conj (A j i)
/-- Diagonal matrix. -/
def diag [CommRing F] (v : ι → F) : Mat ι F := fun i j => if i = j then v i else 0

end Mat

/-- `A` is unitary. -/
def IsUnitary {ι : Type} [Enum ι] [DecidableEq ι] {F : Type u} [PDStarRing F] (A : Mat ι F) :
    Prop :=
  Mat.mul (Mat.ct A) A = Mat.one ∧ Mat.mul A (Mat.ct A) = Mat.one

/-- Finite groups with an explicit enumeration. -/
class FinGroup (G : Type) extends Mul G, One G, Inv G, Enum G where
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, 1 * a = a
  mul_one : ∀ a : G, a * 1 = a
  inv_mul : ∀ a : G, a⁻¹ * a = 1

theorem FinGroup.mul_inv {G : Type} [FinGroup G] (a : G) : a * a⁻¹ = 1 := by
  have h1 : (a⁻¹)⁻¹ * a⁻¹ = 1 := FinGroup.inv_mul _
  have h2 : (a⁻¹)⁻¹ * (a⁻¹ * a) = a := by
    rw [← FinGroup.mul_assoc, h1, FinGroup.one_mul]
  rw [FinGroup.inv_mul, FinGroup.mul_one] at h2
  rw [h2] at h1
  exact h1

/-- Bijections. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- **Unitary error basis**: `d²` unitary `d × d` matrices with `tr (Uᵢ† Uⱼ) = d δᵢⱼ`. -/
def IsUnitaryErrorBasis {d : Nat} {κ : Type} [Enum κ] [DecidableEq κ] {F : Type u} [PDStarRing F]
    (U : κ → Mat (Fin d) F) : Prop :=
  card κ = d ^ 2 ∧ (∀ i, IsUnitary (U i)) ∧
  ∀ i j, Mat.tr (Mat.mul (Mat.ct (U i)) (U j)) = if i = j then ((d : Nat) : F) else 0

/-- **Nice error basis** (Knill): a unitary error basis indexed by a group `G` with `U 1 = I` and
`U g * U h = ω(g,h) U (g h)` for scalars of modulus one. -/
def IsNiceErrorBasis {d : Nat} {G : Type} [FinGroup G] [DecidableEq G] {F : Type u}
    [PDStarRing F] (U : G → Mat (Fin d) F) : Prop :=
  IsUnitaryErrorBasis U ∧ U 1 = Mat.one ∧
  ∀ g h : G, ∃ ω : F, ω * conj ω = 1 ∧ Mat.mul (U g) (U h) = Mat.smul ω (U (g * h))

/-- **Monomial matrix**: `M i j = δ_{j, σ i} cᵢ` for a permutation `σ` and nonzero `cᵢ`. -/
def IsMonomialMatrix {d : Nat} {F : Type u} [CommRing F] (M : Mat (Fin d) F) : Prop :=
  ∃ (σ : Bij (Fin d) (Fin d)) (c : Fin d → F),
    (∀ i, c i ≠ 0) ∧ ∀ i j, M i j = if j = σ.toFun i then c i else 0

/-- **Monomial basis**: simultaneously unitarily conjugate to monomial matrices. -/
def IsMonomialBasis {d : Nat} {κ : Type} {F : Type u} [PDStarRing F]
    (U : κ → Mat (Fin d) F) : Prop :=
  ∃ V : Mat (Fin d) F, IsUnitary V ∧
    ∀ i, IsMonomialMatrix (Mat.mul (Mat.mul V (U i)) (Mat.ct V))

/-- Complex Hadamard matrix: unimodular entries and `H H† = d I`. -/
def IsComplexHadamard {d : Nat} {F : Type u} [PDStarRing F] (H : Mat (Fin d) F) : Prop :=
  (∀ i j, H i j * conj (H i j) = 1) ∧
  Mat.mul H (Mat.ct H) = Mat.smul ((d : Nat) : F) Mat.one

/-- Latin squares. -/
structure LatinSquare (d : Nat) where
  mat : Fin d → Fin d → Fin d
  row_injective : ∀ i a b, mat i a = mat i b → a = b
  col_injective : ∀ j a b, mat a j = mat b j → a = b

/-- Permutation matrix of row `j` of a Latin square: `(P_j) r k = δ_{r, L(j,k)}`. -/
def latinSquarePermMatrix {d : Nat} {F : Type u} [CommRing F] (L : LatinSquare d) (j : Fin d) :
    Mat (Fin d) F := fun r k => if r = L.mat j k then 1 else 0

/-- The matrix `E_{ij} = P_j diag(H^{(j)}_{i,·})` of a shift-and-multiply basis. -/
def shiftAndMultiplyMatrix {d : Nat} {F : Type u} [CommRing F] (L : LatinSquare d)
    (H : Fin d → Mat (Fin d) F) (i j : Fin d) : Mat (Fin d) F :=
  Mat.mul (latinSquarePermMatrix L j) (Mat.diag (H j i))

/-- The shift-and-multiply basis of a Latin square and a family of Hadamard matrices. -/
def shiftAndMultiplyBasis {d : Nat} {F : Type u} [CommRing F] (L : LatinSquare d)
    (H : Fin d → Mat (Fin d) F) : Fin d × Fin d → Mat (Fin d) F :=
  fun p => shiftAndMultiplyMatrix L H p.1 p.2

/-- **UEB equivalence**: `U' (e i) = cᵢ A Uᵢ B` with `A, B` unitary (independent of each other),
`e` a relabeling and `|cᵢ| = 1`. -/
def UEBEquiv {d : Nat} {κ κ' : Type} {F : Type u} [PDStarRing F]
    (U : κ → Mat (Fin d) F) (U' : κ' → Mat (Fin d) F) : Prop :=
  ∃ (A B : Mat (Fin d) F) (e : Bij κ κ') (c : κ → F),
    IsUnitary A ∧ IsUnitary B ∧ (∀ i, c i * conj (c i) = 1) ∧
    ∀ i, U' (e.toFun i) = Mat.smul (c i) (Mat.mul (Mat.mul A (U i)) B)

/-- Being UEB-equivalent to a shift-and-multiply basis. -/
def IsShiftAndMultiplyBasis {d : Nat} {κ : Type} {F : Type u} [PDStarRing F]
    (U : κ → Mat (Fin d) F) : Prop :=
  ∃ (L : LatinSquare d) (H : Fin d → Mat (Fin d) F),
    (∀ j, IsComplexHadamard (H j)) ∧ UEBEquiv U (shiftAndMultiplyBasis L H)

/-- Subgroups. -/
structure Subgroup (G : Type) [FinGroup G] where
  carrier : G → Prop
  one_mem : carrier 1
  mul_mem : ∀ {a b}, carrier a → carrier b → carrier (a * b)
  inv_mem : ∀ {a}, carrier a → carrier a⁻¹

/-- Order of a subgroup. -/
noncomputable def Subgroup.order {G : Type} [FinGroup G] (H : Subgroup G) : Nat := count H.carrier

end OQP6
