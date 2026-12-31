/-
The symmetric square of a `2 × 2` Frobenius matrix.

At a good prime `p` with `a = a_p`, Frobenius acts on `H¹` with characteristic
polynomial `X² - aX + p`, realised by the companion matrix `[[0, -p], [1, a]]`.
Its symmetric square has trace `b = a² - p`, local factor
`1 - bY + pbY² - p³Y³ = (1 - pY)(1 - (a² - 2p)Y + p²Y²)` and always the
eigenvalue `p`. The Weil bound `a² ≤ 4p` gives the asymmetric interval
`-p ≤ b ≤ 3p`, sharpened by integrality to `b ≤ 3p - 3`, which is
`4p - a² ≥ 3` for the Frobenius gap of `NeronSeveri.frobenius_norm`.
-/

namespace Sym2Frobenius

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

/-- Row-major `3 × 3` integer matrix. -/
structure M3 where
  m11 : Int
  m12 : Int
  m13 : Int
  m21 : Int
  m22 : Int
  m23 : Int
  m31 : Int
  m32 : Int
  m33 : Int
deriving DecidableEq, Repr

def M2.mul (g h : M2) : M2 :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d, g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d⟩

def M2.tr (g : M2) : Int := g.a + g.d
def M2.det (g : M2) : Int := g.a * g.d - g.b * g.c

def M3.mul (x y : M3) : M3 :=
  ⟨x.m11 * y.m11 + x.m12 * y.m21 + x.m13 * y.m31, x.m11 * y.m12 + x.m12 * y.m22 + x.m13 * y.m32,
   x.m11 * y.m13 + x.m12 * y.m23 + x.m13 * y.m33,
   x.m21 * y.m11 + x.m22 * y.m21 + x.m23 * y.m31, x.m21 * y.m12 + x.m22 * y.m22 + x.m23 * y.m32,
   x.m21 * y.m13 + x.m22 * y.m23 + x.m23 * y.m33,
   x.m31 * y.m11 + x.m32 * y.m21 + x.m33 * y.m31, x.m31 * y.m12 + x.m32 * y.m22 + x.m33 * y.m32,
   x.m31 * y.m13 + x.m32 * y.m23 + x.m33 * y.m33⟩

def M3.tr (x : M3) : Int := x.m11 + x.m22 + x.m33

def M3.det (x : M3) : Int :=
  x.m11 * (x.m22 * x.m33 - x.m23 * x.m32) - x.m12 * (x.m21 * x.m33 - x.m23 * x.m31)
  + x.m13 * (x.m21 * x.m32 - x.m22 * x.m31)

/-- `s·I - y·X`. -/
def M3.shiftScale (s y : Int) (x : M3) : M3 :=
  ⟨s - y * x.m11, -(y * x.m12), -(y * x.m13), -(y * x.m21), s - y * x.m22, -(y * x.m23),
   -(y * x.m31), -(y * x.m32), s - y * x.m33⟩

/-- Action on `e₁², e₁e₂, e₂²` (columns are images). -/
def sym2 (g : M2) : M3 :=
  ⟨g.a * g.a, g.a * g.b, g.b * g.b,
   2 * g.a * g.c, g.a * g.d + g.b * g.c, 2 * g.b * g.d,
   g.c * g.c, g.c * g.d, g.d * g.d⟩

/-- `Sym²` is a representation: `Sym²(gh) = Sym²(g)·Sym²(h)`. -/
theorem sym2_mul (g h : M2) : sym2 (g.mul h) = (sym2 g).mul (sym2 h) := by
  simp only [sym2, M2.mul, M3.mul, M3.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- `tr Sym²(g) = (tr g)² - det g`. -/
theorem sym2_trace (g : M2) : (sym2 g).tr = g.tr * g.tr - g.det := by
  simp only [sym2, M3.tr, M2.tr, M2.det]; grind

/-- `det Sym²(g) = (det g)³`. -/
theorem sym2_det (g : M2) : (sym2 g).det = g.det * g.det * g.det := by
  simp only [sym2, M3.det, M2.det]; grind

/-- Frobenius at a good prime: trace `a`, determinant `p`. -/
def frob (a p : Int) : M2 := ⟨0, -p, 1, a⟩

theorem frob_tr_det (a p : Int) : (frob a p).tr = a ∧ (frob a p).det = p := by
  simp only [frob, M2.tr, M2.det]; grind

/-- The symmetric-square trace `b_p = a_p² - p`. -/
theorem sym2_frob_trace (a p : Int) : (sym2 (frob a p)).tr = a * a - p := by
  rw [sym2_trace, (frob_tr_det a p).1, (frob_tr_det a p).2]

/-- Local factor: `det(I - Y·Sym²Frob) = 1 - bY + pbY² - p³Y³`. -/
theorem sym2_local_factor (a p y : Int) :
    (M3.shiftScale 1 y (sym2 (frob a p))).det =
      1 - (a * a - p) * y + p * (a * a - p) * (y * y) - p * p * p * (y * y * y) := by
  simp only [M3.shiftScale, sym2, frob, M3.det]; grind

/-- Splitting off the Tate-twisted trivial line:
`1 - bY + pbY² - p³Y³ = (1 - pY)(1 - (a² - 2p)Y + p²Y²)`. -/
theorem local_factor_split (a p y : Int) :
    1 - (a * a - p) * y + p * (a * a - p) * (y * y) - p * p * p * (y * y * y) =
      (1 - p * y) * (1 - (a * a - 2 * p) * y + p * p * (y * y)) := by
  grind

/-- The eigenvalue `p` (the product `αβ`) is always present:
`det(p·I - Sym²Frob) = 0`. -/
theorem sym2_frob_fixed_line (a p : Int) : (M3.shiftScale p 1 (sym2 (frob a p))).det = 0 := by
  simp only [M3.shiftScale, sym2, frob, M3.det]; grind

/-- Unitary normalisation `x = b/p`, `Z = pY`:
`1 - xZ + xZ² - Z³ = (1 - Z)(1 - (x - 1)Z + Z²)`. -/
theorem unitary_factor (x z : Rat) :
    1 - x * z + x * (z * z) - z * z * z = (1 - z) * (1 - (x - 1) * z + z * z) := by
  grind

/-- Points over `𝔽_{p²}`: if `#E(𝔽_{p²}) = p² + 1 - (a² - 2p)` then
`b = p² + p + 1 - #E(𝔽_{p²})`. -/
theorem trace_from_p2_count (a p n2 : Int) (h : n2 = p * p + 1 - (a * a - 2 * p)) :
    a * a - p = p * p + p + 1 - n2 := by
  subst h; grind

/-! ### The asymmetric Weil interval -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa [Int.neg_mul_neg] using this

/-- `a² ≤ 4p` gives `-p ≤ b ≤ 3p`. -/
theorem weil_interval (a p : Int) (h : a * a ≤ 4 * p) : -p ≤ a * a - p ∧ a * a - p ≤ 3 * p := by
  have := sq_nonneg a
  omega

/-- The lower endpoint: `b = -p` iff `a = 0`. -/
theorem lower_endpoint_iff (a p : Int) : a * a - p = -p ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp (by omega : a * a = 0) with h | h <;> exact h
  · rintro rfl; simp

/-- Integrality: if `p` is not a square then `a² ≤ 4p` forces `a² ≤ 4p - 3`,
i.e. `b ≤ 3p - 3` and the Frobenius gap `4p - a² = 3p - b` is at least `3`. -/
theorem weil_sharp (a p : Int) (h : a * a ≤ 4 * p) (hns : ∀ c : Int, c * c ≠ p) :
    a * a - p ≤ 3 * p - 3 ∧ 3 ≤ 4 * p - a * a := by
  rcases Int.emod_two_eq a with ha | ha
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    have hm : (2 * m) * (2 * m) = 4 * (m * m) := by grind
    have := hns m
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have hm : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by grind
    omega

/-- The gap `4p - a²` is `0` or `3` modulo `4`. -/
theorem gap_mod_four (a p : Int) : (4 * p - a * a) % 4 = 0 ∨ (4 * p - a * a) % 4 = 3 := by
  rcases Int.emod_two_eq a with ha | ha
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    have hm : (2 * m) * (2 * m) = 4 * (m * m) := by grind
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have hm : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by grind
    omega

/-- The upper endpoint `b = 3p - 3` occurs exactly when `p = k² + k + 1` and
`a = ±(2k + 1)` for some `k ≥ 0`. -/
theorem upper_endpoint_iff (a p : Int) :
    a * a - p = 3 * p - 3 ↔
      ∃ k : Int, 0 ≤ k ∧ p = k * k + k + 1 ∧ (a = 2 * k + 1 ∨ a = -(2 * k + 1)) := by
  constructor
  · intro h
    rcases Int.emod_two_eq a with ha | ha
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
      have hm : (2 * m) * (2 * m) = 4 * (m * m) := by grind
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
      have hm : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by grind
      have hp : p = m * m + m + 1 := by omega
      by_cases h0 : 0 ≤ m
      · exact ⟨m, h0, hp, Or.inl rfl⟩
      · refine ⟨-m - 1, by omega, ?_, Or.inr (by omega)⟩
        rw [hp]; grind
  · rintro ⟨k, -, rfl, h | h⟩ <;> subst h <;> grind

/-- A prime (in the divisor sense) is not the square of an integer. -/
theorem prime_not_square (p : Nat) (h2 : 2 ≤ p) (hdiv : ∀ m : Nat, m ∣ p → m = 1 ∨ m = p) :
    ∀ c : Int, c * c ≠ (p : Int) := by
  intro c hc
  have hn : c.natAbs * c.natAbs = p := by
    have := congrArg Int.natAbs hc
    simpa [Int.natAbs_mul] using this
  rcases hdiv c.natAbs ⟨c.natAbs, hn.symm⟩ with h | h
  · rw [h] at hn; omega
  · rw [h] at hn
    have : p * p = p * 1 := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega

/-- Combined: at a prime of good reduction with `a² ≤ 4p`,
`-p ≤ b_p ≤ 3p - 3` and `3 ≤ 4p - a² ≤ 4p`. -/
theorem sym2_interval (a : Int) (p : Nat) (h2 : 2 ≤ p)
    (hdiv : ∀ m : Nat, m ∣ p → m = 1 ∨ m = p) (hw : a * a ≤ 4 * (p : Int)) :
    -(p : Int) ≤ a * a - p ∧ a * a - p ≤ 3 * p - 3 ∧
      3 ≤ 4 * (p : Int) - a * a ∧ 4 * (p : Int) - a * a ≤ 4 * p := by
  have h1 := weil_interval a p hw
  have h3 := weil_sharp a p hw (prime_not_square p h2 hdiv)
  have := sq_nonneg a
  omega

/-! ### Local fixed lines are not simultaneous invariants -/

/-- Trace-zero `2 × 2` matrices `[[x, y], [z, -x]]` in the basis
`(diagonal difference, symmetric swap, skew swap)`: coordinates `(x, y + z, y - z)`. -/
structure Sl2 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

/-- Conjugation by `diag(1, -1)`. -/
def conjDiag (m : Sl2) : Sl2 := ⟨m.x, -m.y, -m.z⟩
/-- Conjugation by the coordinate swap `[[0, 1], [1, 0]]`. -/
def conjSwap (m : Sl2) : Sl2 := ⟨-m.x, m.z, m.y⟩

def coordsSl2 (m : Sl2) : Int × Int × Int := (m.x, m.y + m.z, m.y - m.z)

/-- In those coordinates the two conjugations are `diag(1, -1, -1)` and
`diag(-1, 1, -1)`. -/
theorem conj_diagonal (m : Sl2) :
    coordsSl2 (conjDiag m) = (m.x, -(m.y + m.z), -(m.y - m.z)) ∧
    coordsSl2 (conjSwap m) = (-m.x, m.y + m.z, m.z - m.y) := by
  simp only [coordsSl2, conjDiag, conjSwap, Prod.mk.injEq]; grind

/-- Every element of the group `{1, σ, τ, στ}` fixes a nonzero vector … -/
theorem each_has_fixed_line :
    conjDiag ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ ∧ conjSwap ⟨0, 1, 1⟩ = ⟨0, 1, 1⟩ ∧
    conjDiag (conjSwap ⟨0, 1, -1⟩) = ⟨0, 1, -1⟩ := by
  decide

/-- … but only `0` is fixed by both. -/
theorem no_common_fixed (m : Sl2) (h1 : conjDiag m = m) (h2 : conjSwap m = m) :
    m = ⟨0, 0, 0⟩ := by
  obtain ⟨x, y, z⟩ := m
  simp only [conjDiag, conjSwap, Sl2.mk.injEq] at h1 h2 ⊢
  omega

/-- Trace of a map of `Sl2` in the basis `(x, y, z)`. -/
def trSl2 (f : Sl2 → Sl2) : Int := (f ⟨1, 0, 0⟩).x + (f ⟨0, 1, 0⟩).y + (f ⟨0, 0, 1⟩).z

/-- Each nontrivial element has trace `-1`, the value `x_p = -1` of a prime with
`a_p = 0`; its local factor is `(1 - Z)(1 + Z)²` (`unitary_factor` at `x = -1`). -/
theorem involution_traces :
    trSl2 id = 3 ∧ trSl2 conjDiag = -1 ∧ trSl2 conjSwap = -1 ∧
    trSl2 (conjDiag ∘ conjSwap) = -1 := by
  decide

theorem supersingular_factor (z : Rat) :
    1 - (-1) * z + (-1) * (z * z) - z * z * z = (1 - z) * ((1 + z) * (1 + z)) := by
  grind

end Sym2Frobenius
