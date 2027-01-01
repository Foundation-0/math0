/-
Exact integer certificates against the weighted rank-3 spectral Turan inequality.
No imports, no proof placeholders, no native evaluation.

Checked by the kernel, for each witness (graph masks `adj`, integer vectors `X`):
  * the graph is symmetric and loopless, with no clique on omega+1 vertices;
  * N > (1 - 1/omega) D, where S_ij = <x_i,x_j>, D = sum S_ij^2,
    A_ij = max(S_ij,0) on edges and 0 elsewhere, N = sum A_ij^2 = sum A_ij S_ij.

Pen-and-paper step, NOT formalised here: S is PSD of rank at most 3, so von Neumann's trace
inequality and Cauchy-Schwarz give <A,S>^2 <= (sum of the squares of the three largest
positive eigenvalues of A) * D. With <A,S> = N = |A|_F^2 the spectral ratio is >= N/D.
-/
namespace WeightedSpectralTuran

/-- List lookup with default, written out so that no library lemma (or axiom) is pulled in. -/
def nth {α : Type} (z : α) : List α → Nat → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth z l i

/-- Bit `j` of the mask of vertex `i`. -/
def edge (adj : List Nat) (i j : Nat) : Bool := nth 0 adj i / 2 ^ j % 2 == 1

def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: u, b :: v => a * b + dot u v

def S (X : List (List Int)) (i j : Nat) : Int := dot (nth [] X i) (nth [] X j)

/-- Weighted adjacency matrix: the positive part of the Gram matrix on edges. -/
def A (adj : List Nat) (X : List (List Int)) (i j : Nat) : Int :=
  if edge adj i j then (if 0 < S X i j then S X i j else 0) else 0

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def sum2 (n : Nat) (f : Nat → Nat → Int) : Int := sumTo n fun i => sumTo n fun j => f i j

def normA (n : Nat) (adj : List Nat) (X : List (List Int)) : Int := sum2 n fun i j => A adj X i j * A adj X i j
def inner (n : Nat) (adj : List Nat) (X : List (List Int)) : Int := sum2 n fun i j => A adj X i j * S X i j
def normS (n : Nat) (X : List (List Int)) : Int := sum2 n fun i j => S X i j * S X i j

/-! ### omega = 3, nine vertices -/
def adj9 : List Nat := [120, 408, 480, 179, 331, 205, 309, 302, 214]
def X9 : List (List Int) :=
  [[27, -32, 6], [39, 15, -55], [37, -3, 21], [23, -9, -40], [27, -1, -49], [43, -26, 22],
   [42, -26, 24], [33, 23, -24], [35, 24, -37]]

theorem graph9 : ∀ i, i < 9 → edge adj9 i i = false ∧ ∀ j, j < 9 → edge adj9 i j = edge adj9 j i := by
  decide +kernel

theorem k4free9 : ∀ a, a < 9 → ∀ b, b < a → ∀ c, c < b → ∀ d, d < c →
    (edge adj9 a b && edge adj9 a c && edge adj9 a d &&
      edge adj9 b c && edge adj9 b d && edge adj9 c d) = false := by
  decide +kernel

theorem inner9 : inner 9 adj9 X9 = normA 9 adj9 X9 := by decide +kernel

/-- `<A,S>^2 / |S|^2 > (2/3) |A|^2`, cleared of denominators. -/
theorem violation9 : 2 * (normA 9 adj9 X9 * normS 9 X9) < 3 * (inner 9 adj9 X9 * inner 9 adj9 X9) := by
  decide +kernel

theorem ratio9 : normA 9 adj9 X9 * 292146085 = 194766224 * normS 9 X9 := by decide +kernel

/-! ### omega = 3, ten vertices, ratio 30027/44911 -/
def adj10 : List Nat := [124, 908, 619, 407, 489, 917, 917, 634, 634, 486]
def X10 : List (List Int) :=
  [[-1, 5, 6], [1, -4, 7], [-3, 1, 8], [-2, -1, 8], [5, 6, 3], [8, -1, 2], [2, 7, 4], [7, 4, 2],
   [5, -5, 5], [7, -4, 4]]

theorem graph10 : ∀ i, i < 10 → edge adj10 i i = false ∧ ∀ j, j < 10 → edge adj10 i j = edge adj10 j i := by
  decide +kernel

theorem k4free10 : ∀ a, a < 10 → ∀ b, b < a → ∀ c, c < b → ∀ d, d < c →
    (edge adj10 a b && edge adj10 a c && edge adj10 a d &&
      edge adj10 b c && edge adj10 b d && edge adj10 c d) = false := by
  decide +kernel

theorem inner10 : inner 10 adj10 X10 = normA 10 adj10 X10 := by decide +kernel
theorem violation10 :
    2 * (normA 10 adj10 X10 * normS 10 X10) < 3 * (inner 10 adj10 X10 * inner 10 adj10 X10) := by
  decide +kernel
theorem ratio10 : normA 10 adj10 X10 * 44911 = 30027 * normS 10 X10 := by decide +kernel

/-! ### omega = 4, fourteen vertices, still only three dimensions, ratio 28133/37472 -/
def adj14 : List Nat :=
  [15934, 11645, 8139, 13287, 14275, 8139, 15550, 12156, 15550, 11453, 5111, 13287, 11645, 7131]
def X14 : List (List Int) :=
  [[5, 1, -2], [5, 3, 1], [2, -1, 5], [4, -3, -3], [5, 3, 1], [3, -5, 0], [2, -4, 3], [3, -5, 0],
   [4, 2, 4], [4, -3, -3], [4, 2, 4], [2, -4, 3], [2, -1, 5], [5, 1, -2]]

theorem graph14 : ∀ i, i < 14 → edge adj14 i i = false ∧ ∀ j, j < 14 → edge adj14 i j = edge adj14 j i := by
  decide +kernel

theorem k5free14 : ∀ a, a < 14 → ∀ b, b < a → ∀ c, c < b → ∀ d, d < c → ∀ e, e < d →
    (edge adj14 a b && edge adj14 a c && edge adj14 a d && edge adj14 a e &&
      edge adj14 b c && edge adj14 b d && edge adj14 b e &&
      edge adj14 c d && edge adj14 c e && edge adj14 d e) = false := by
  decide +kernel

theorem inner14 : inner 14 adj14 X14 = normA 14 adj14 X14 := by decide +kernel
theorem violation14 :
    3 * (normA 14 adj14 X14 * normS 14 X14) < 4 * (inner 14 adj14 X14 * inner 14 adj14 X14) := by
  decide +kernel
theorem ratio14 : normA 14 adj14 X14 * 37472 = 28133 * normS 14 X14 := by decide +kernel

end WeightedSpectralTuran

#print axioms WeightedSpectralTuran.graph9
#print axioms WeightedSpectralTuran.k4free9
#print axioms WeightedSpectralTuran.inner9
#print axioms WeightedSpectralTuran.violation9
#print axioms WeightedSpectralTuran.ratio9
#print axioms WeightedSpectralTuran.graph10
#print axioms WeightedSpectralTuran.k4free10
#print axioms WeightedSpectralTuran.inner10
#print axioms WeightedSpectralTuran.violation10
#print axioms WeightedSpectralTuran.ratio10
#print axioms WeightedSpectralTuran.graph14
#print axioms WeightedSpectralTuran.k5free14
#print axioms WeightedSpectralTuran.inner14
#print axioms WeightedSpectralTuran.violation14
#print axioms WeightedSpectralTuran.ratio14
