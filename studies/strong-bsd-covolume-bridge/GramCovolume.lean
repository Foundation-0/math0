/-
  Unnormalised Gram determinants, sublattice index and isogeny scaling.

  The Néron–Tate regulator of an elliptic curve is the determinant of the Gram
  matrix of the height pairing on a basis of the Mordell–Weil lattice. This
  module records, for ranks 1, 2 and 3 and over an arbitrary commutative ring
  (so in particular for real Gram matrices and integer change-of-basis
  matrices), the exact transformation laws that the determinant obeys and that
  every normalised quantity forgets.

  Only the `Init` prelude is used.
-/
namespace GramCovolume

open Lean.Grind

/-! ## 2×2 matrices -/

structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace M2

variable {R : Type} [CommRing R]

def det (m : M2 R) : R := m.a * m.d - m.b * m.c

def mul (m n : M2 R) : M2 R :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d,
   m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩

def tr (m : M2 R) : M2 R := ⟨m.a, m.c, m.b, m.d⟩

def smul (k : R) (m : M2 R) : M2 R := ⟨k * m.a, k * m.b, k * m.c, k * m.d⟩

def one : M2 R := ⟨1, 0, 0, 1⟩

def adj (m : M2 R) : M2 R := ⟨m.d, -m.b, -m.c, m.a⟩

theorem det_mul (m n : M2 R) : (m.mul n).det = m.det * n.det := by
  simp only [mul, det]; grind

theorem det_tr (m : M2 R) : m.tr.det = m.det := by
  simp only [tr, det]; grind

theorem det_smul (k : R) (m : M2 R) : (smul k m).det = k * k * m.det := by
  simp only [smul, det]; grind

theorem det_one : (one : M2 R).det = 1 := by
  simp only [one, det]; grind

/-- `m * adj m = det m • 1`: the lattice `m ℤ²` contains `det m · ℤ²`. -/
theorem mul_adj (m : M2 R) : m.mul m.adj = smul m.det one := by
  simp only [mul, adj, smul, one, det]
  congr 1 <;> grind

/-- **Covolume law.** The Gram matrix of the basis `m · P` is `mᵀ G m`, and its
determinant is `det(m)² · det G`: a sublattice of index `i` has covolume `i²` times
larger. -/
theorem gram_covolume (g m : M2 R) : ((m.tr.mul g).mul m).det = m.det * m.det * g.det := by
  rw [det_mul, det_mul, det_tr]; grind

/-- **Regulator law for an isogeny, rank 2.** If `φ` has degree `d`, so that
heights scale by `d`, and `φ(P) = m · P'` in a basis `P'` of the target lattice
with Gram matrix `g'`, then `det(m)² · Reg' = d² · Reg`. -/
theorem regulator_law (g g' m : M2 R) (d : R)
    (h : (m.tr.mul g').mul m = smul d g) :
    m.det * m.det * g'.det = d * d * g.det := by
  rw [← gram_covolume, h, det_smul]

/-- **Dual index.** If `m' m = d • 1` (the dual isogeny composed with the isogeny
is multiplication by `d`), then `det m' · det m = d²`. -/
theorem dual_index (m m' : M2 R) (d : R) (h : m'.mul m = smul d one) :
    m'.det * m.det = d * d := by
  rw [← det_mul, h, det_smul, det_one]; grind

/-- Rescaling the basis vectors by `k₁, k₂` multiplies the Gram determinant by
`(k₁ k₂)²`. -/
theorem det_rescale (a b c k₁ k₂ : R) :
    (k₁ * k₁ * a) * (k₂ * k₂ * c) - (k₁ * k₂ * b) * (k₁ * k₂ * b)
      = (k₁ * k₂) * (k₁ * k₂) * (a * c - b * b) := by
  grind

/-- The normalised correlation `b²/(ac)` of the same rescaled basis is unchanged
(cross-multiplied form). Normalised data cannot see the covolume. -/
theorem correlation_rescale (a b c k₁ k₂ : R) :
    ((k₁ * k₂ * b) * (k₁ * k₂ * b)) * (a * c)
      = (b * b) * ((k₁ * k₁ * a) * (k₂ * k₂ * c)) := by
  grind

end M2

/-! ## 3×3 matrices -/

structure M3 (R : Type) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R

namespace M3

variable {R : Type} [CommRing R]

def det (m : M3 R) : R :=
  m.a11 * (m.a22 * m.a33 - m.a23 * m.a32)
  - m.a12 * (m.a21 * m.a33 - m.a23 * m.a31)
  + m.a13 * (m.a21 * m.a32 - m.a22 * m.a31)

def mul (m n : M3 R) : M3 R :=
  ⟨m.a11 * n.a11 + m.a12 * n.a21 + m.a13 * n.a31,
   m.a11 * n.a12 + m.a12 * n.a22 + m.a13 * n.a32,
   m.a11 * n.a13 + m.a12 * n.a23 + m.a13 * n.a33,
   m.a21 * n.a11 + m.a22 * n.a21 + m.a23 * n.a31,
   m.a21 * n.a12 + m.a22 * n.a22 + m.a23 * n.a32,
   m.a21 * n.a13 + m.a22 * n.a23 + m.a23 * n.a33,
   m.a31 * n.a11 + m.a32 * n.a21 + m.a33 * n.a31,
   m.a31 * n.a12 + m.a32 * n.a22 + m.a33 * n.a32,
   m.a31 * n.a13 + m.a32 * n.a23 + m.a33 * n.a33⟩

def tr (m : M3 R) : M3 R :=
  ⟨m.a11, m.a21, m.a31, m.a12, m.a22, m.a32, m.a13, m.a23, m.a33⟩

def smul (k : R) (m : M3 R) : M3 R :=
  ⟨k * m.a11, k * m.a12, k * m.a13, k * m.a21, k * m.a22, k * m.a23,
   k * m.a31, k * m.a32, k * m.a33⟩

def one : M3 R := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

theorem det_mul (m n : M3 R) : (m.mul n).det = m.det * n.det := by
  simp only [mul, det]; grind

theorem det_tr (m : M3 R) : m.tr.det = m.det := by
  simp only [tr, det]; grind

theorem det_smul (k : R) (m : M3 R) : (smul k m).det = k * k * k * m.det := by
  simp only [smul, det]; grind

theorem det_one : (one : M3 R).det = 1 := by
  simp only [one, det]; grind

/-- **Covolume law, rank 3.** -/
theorem gram_covolume (g m : M3 R) : ((m.tr.mul g).mul m).det = m.det * m.det * g.det := by
  rw [det_mul, det_mul, det_tr]; grind

/-- **Regulator law for an isogeny, rank 3**: `det(m)² · Reg' = d³ · Reg`. -/
theorem regulator_law (g g' m : M3 R) (d : R)
    (h : (m.tr.mul g').mul m = smul d g) :
    m.det * m.det * g'.det = d * d * d * g.det := by
  rw [← gram_covolume, h, det_smul]

/-- **Dual index, rank 3**: `det m' · det m = d³`. -/
theorem dual_index (m m' : M3 R) (d : R) (h : m'.mul m = smul d one) :
    m'.det * m.det = d * d * d := by
  rw [← det_mul, h, det_smul, det_one]; grind

end M3

/-! ## Rank 1 -/

/-- **Regulator law, rank 1**: if `φ(P) = m · P'` and `ĥ'(φ P) = d · ĥ(P)` then
`m² · Reg' = d · Reg`. -/
theorem regulator_law_rank_one {R : Type} [CommRing R] (h h' m d : R)
    (hm : m * (m * h') = d * h) : m * m * h' = d * h := by
  grind

/-! ## Index of a sublattice of `ℤ²` in Hermite normal form

Every sublattice of finite index in `ℤ²` has a basis `(a, 0), (b, d)` with
`a, d > 0`. The next two theorems say that the `a · d` vectors `(i, j)` with
`0 ≤ i < a`, `0 ≤ j < d` are a complete and irredundant set of coset
representatives, so the index equals the determinant `a · d`. -/

theorem small_multiple (d k e : Int) (hd : 0 < d) (h : d * k = e) (h1 : -d < e) (h2 : e < d) :
    k = 0 := by
  rcases Int.lt_trichotomy k 0 with hk | hk | hk
  · have : d * k ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact hk
  · have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem hnf_coset_exists (a b d : Int) (ha : 0 < a) (hd : 0 < d) (u v : Int) :
    ∃ x y i j : Int, 0 ≤ i ∧ i < a ∧ 0 ≤ j ∧ j < d ∧ u = a * x + b * y + i ∧ v = d * y + j := by
  refine ⟨(u - b * (v / d)) / a, v / d, (u - b * (v / d)) % a, v % d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ ha
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hd
  · have := Int.mul_ediv_add_emod (u - b * (v / d)) a
    omega
  · have := Int.mul_ediv_add_emod v d
    omega

theorem hnf_coset_unique (a b d : Int) (ha : 0 < a) (hd : 0 < d)
    (x y i j x' y' i' j' : Int)
    (hi : 0 ≤ i ∧ i < a) (hj : 0 ≤ j ∧ j < d) (hi' : 0 ≤ i' ∧ i' < a) (hj' : 0 ≤ j' ∧ j' < d)
    (h1 : a * x + b * y + i = a * x' + b * y' + i') (h2 : d * y + j = d * y' + j') :
    i = i' ∧ j = j' := by
  have hy : y - y' = 0 := by
    apply small_multiple d (y - y') (j' - j) hd
    · rw [Int.mul_sub]; omega
    · omega
    · omega
  have hyy : y = y' := by omega
  subst hyy
  have hx : x - x' = 0 := by
    apply small_multiple a (x - x') (i' - i) ha
    · rw [Int.mul_sub]; omega
    · omega
    · omega
  have hxx : x = x' := by omega
  subst hxx
  constructor <;> omega

end GramCovolume
