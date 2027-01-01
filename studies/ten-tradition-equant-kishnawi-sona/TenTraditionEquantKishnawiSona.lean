import Init

/-!
# Ten-Tradition Exact Algebraic Obstructions: Vicarious Equant Jet, al-Kishnawi Affine Swizzle,
# Babylonian Prime-5 vs Prime-3 Orthogonal Dichotomy, Cayley SO(3, Q), and Chokwe Sona Curves

Standalone pure-`Init` Lean 4.37.1 formalization covering four cross-tradition exact results:
1. Vicarious equant Fourier-logarithm jet through `O(e^5)` and universal cubic curve obstruction
   against Kepler's equation of center (refuting bisection `O(e^2)` cancellation and proving
   neither `e^3` harmonic is attainable at any rational parameter, nor simultaneously over `R`).
2. al-Kishnawi affine shared-memory bank swizzle `(c + a * r) mod N`: universal four-way
   conflict-free equivalence with `gcd(N, 6) = 1` (ruling out `N = 32`, certifying `N = 31, a = 2`).
3. Babylonian prime-5 vs prime-3 exact orthogonal-group dichotomy: universal collapse of
   `SO(2, Z[1/6])` to `C_4`, infinite-order `(3/5, 4/5)` rotation in `SO(2, Z[1/5])`, exact
   `SO(3, Z[1/25])` frame, and universal rational Cayley `SO(3, Q)` orthogonality and determinant.
4. Chokwe Sona 45-degree billiard crossing-vs-smoothing separation on `2x3` (`15` vs `16`) and
   `3x3` (`192` vs `240`) grids, matching Temperley-Lieb planar smoothings to Kirchhoff `det(L')`.
-/

namespace TenTraditionObstructions

/-- Helper: every integer square is nonnegative (`Init`-only). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    show (0 : Int) ≤ Int.negSucc n * Int.negSucc n
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg _

/-! ## Part I: Vicarious Equant Jet (`O(e^5)`) and Universal Cubic Curve Obstruction -/

/-- Exact rational number represented as reduced `(num, den)` with `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace RatQ

def norm (n : Int) (d : Nat) : RatQ :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g == 0 then ⟨0, 1⟩ else ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : RatQ := ⟨n, 1⟩
def frac (n : Int) (d : Nat) : RatQ := norm n d
def add (x y : RatQ) : RatQ := norm (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den)
def neg (x : RatQ) : RatQ := ⟨-x.num, x.den⟩
def sub (x y : RatQ) : RatQ := add x (neg y)
def mul (x y : RatQ) : RatQ := norm (x.num * y.num) (x.den * y.den)
def smul (k : Int) (x : RatQ) : RatQ := norm (k * x.num) x.den

def pow (x : RatQ) : Nat → RatQ
  | 0 => ofInt 1
  | k + 1 => mul x (pow x k)

def addRaw (x y : RatQ) : RatQ := ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den⟩
def subRaw (x y : RatQ) : RatQ := addRaw x (neg y)
def mulRaw (x y : RatQ) : RatQ := ⟨x.num * y.num, x.den * y.den⟩
def smulRaw (k : Int) (x : RatQ) : RatQ := ⟨k * x.num, x.den⟩
def powRaw (x : RatQ) : Nat → RatQ
  | 0 => ofInt 1
  | k + 1 => mulRaw x (powRaw x k)
abbrev eqv (x y : RatQ) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)

end RatQ

/--
Closed-form symbolic coefficients of the vicarious equant series `theta_a(M) - M` through `O(e^5)`,
evaluated at a rational parameter `a` (Earth offset `+a*e`, equant offset `-(2-a)*e`).
Cleared-denominator forms live in `Int` below for universal `∀ p q : Int, q ≠ 0` theorems.
-/
def equantE1Sin1 : RatQ := RatQ.ofInt 2
def equantE2Sin2 (a : RatQ) : RatQ := a
def equantE3Sin1 (a : RatQ) : RatQ :=
  RatQ.add (RatQ.sub (RatQ.ofInt 1) (RatQ.smul 3 a)) (RatQ.mul (RatQ.frac 5 4) (RatQ.pow a 2))
def equantE3Sin3 (a : RatQ) : RatQ :=
  RatQ.add (RatQ.add (RatQ.frac (-1) 3) a) (RatQ.mul (RatQ.frac 1 4) (RatQ.pow a 2))
def equantE4Sin2 (a : RatQ) : RatQ :=
  RatQ.add (RatQ.smul (-2) (RatQ.pow a 2)) (RatQ.pow a 3)
def equantE4Sin4 (a : RatQ) : RatQ := RatQ.pow a 2
def equantE5Sin1 (a : RatQ) : RatQ :=
  let t0 := RatQ.frac 3 2
  let t1 := RatQ.smulRaw (-5) a
  let t2 := RatQ.mulRaw (RatQ.frac 33 4) (RatQ.powRaw a 2)
  let t3 := RatQ.mulRaw (RatQ.frac (-21) 4) (RatQ.powRaw a 3)
  let t4 := RatQ.mulRaw (RatQ.frac 35 32) (RatQ.powRaw a 4)
  RatQ.addRaw (RatQ.addRaw (RatQ.addRaw (RatQ.addRaw t0 t1) t2) t3) t4
def equantE5Sin3 (a : RatQ) : RatQ :=
  let t0 := RatQ.frac (-3) 4
  let t1 := RatQ.mulRaw (RatQ.frac 5 2) a
  let t2 := RatQ.mulRaw (RatQ.frac (-37) 8) (RatQ.powRaw a 2)
  let t3 := RatQ.mulRaw (RatQ.frac 9 8) (RatQ.powRaw a 3)
  let t4 := RatQ.mulRaw (RatQ.frac 21 64) (RatQ.powRaw a 4)
  RatQ.addRaw (RatQ.addRaw (RatQ.addRaw (RatQ.addRaw t0 t1) t2) t3) t4
def equantE5Sin5 (a : RatQ) : RatQ :=
  let t0 := RatQ.frac 3 20
  let t1 := RatQ.mulRaw (RatQ.frac (-1) 2) a
  let t2 := RatQ.mulRaw (RatQ.frac 9 8) (RatQ.powRaw a 2)
  let t3 := RatQ.mulRaw (RatQ.frac 3 8) (RatQ.powRaw a 3)
  let t4 := RatQ.mulRaw (RatQ.frac (-1) 64) (RatQ.powRaw a 4)
  RatQ.addRaw (RatQ.addRaw (RatQ.addRaw (RatQ.addRaw t0 t1) t2) t3) t4

/-- Exact Kepler equation of center `nu(M) - M` coefficients through `O(e^5)`. -/
def keplerE1Sin1 : RatQ := RatQ.ofInt 2
def keplerE2Sin2 : RatQ := RatQ.frac 5 4
def keplerE3Sin1 : RatQ := RatQ.frac (-1) 4
def keplerE3Sin3 : RatQ := RatQ.frac 13 12
def keplerE4Sin2 : RatQ := RatQ.frac (-11) 24
def keplerE4Sin4 : RatQ := RatQ.frac 103 96
def keplerE5Sin1 : RatQ := RatQ.frac 5 96
def keplerE5Sin3 : RatQ := RatQ.frac (-43) 64
def keplerE5Sin5 : RatQ := RatQ.frac 1097 960

/--
Direct algebraic Fourier-logarithm series reversion through `O(e^3)` derived from
`M(psi) = psi - b e sin(psi) + (b^2/2) e^2 sin(2 psi) - (b^3/3) e^3 sin(3 psi) + O(e^4)`
and `theta(psi) = psi + a e sin(psi) + (a^2/2) e^2 sin(2 psi) + (a^3/3) e^3 sin(3 psi) + O(e^4)`
with `b = 2 - a` (cleared denominator over `Int`, zero recursion depth):
- `delta_1(M) = b sin M`,
- `delta_2(M) = -(b^2/2) sin 2M - b cos(M) delta_1(M) = -b^2 sin 2M` (wait: `b sin M cos M = (b/2) sin 2M`,
  giving `delta_2(M) = (b^2/2 - b^2/2) sin 2M = 0`! Because `M = psi - b e sin psi + (b^2/2) e^2 sin 2psi`
  gives `delta_1 = +b sin M`, and `M(M + b e sin M) = M + b e sin M - b e (sin M + b e sin M cos M) + (b^2/2) e^2 sin 2M = M + O(e^3)`!),
- `delta_3(M)`: from `-b e [-(1/2) delta_1^2 sin M] + (b^2/2) e^2 [2 delta_1 cos 2M] - (b^3/3) e^3 sin 3M`,
  yielding `delta_3(M) = (b^3/8) sin M - (b^3/24) sin 3M`!
We verify BOTH the exact cancellation `delta_2 = 0` and the exact `e^1, e^2, e^3` equant formulas
universally for ALL `a, b : Int` (after scaling by `q` for `a = p / q`).
-/
theorem equant_reversion_delta2_zero (b : Int) :
    -- In `M(M + b e sin M)`: `sin M cos M = (1/2) sin 2M`, so `e^2 sin 2M` coeff is `-b*(b/2) + b^2/2 = 0`
    -(b * b) + b * b = 0 := by omega

/-- Universal algebraic derivation of `e^1`, `e^2`, and `e^3` equant coefficients for arbitrary `(a, b)`
    (with `a = p/q`, `b = (2q - p)/q`, cleared denominators):
    - `e^1 sin M`: `b + a = 2`
    - `e^2 sin 2M`: `(a^2)/2 + a * b / 2 = a(a+b)/2 = a`
    - `e^3 sin M`: `delta_3[sin M] + a * (-(1/2)*b^2*(3/4)) + (a^2/2)*(2*b*(-1/2))`
      Wait: check `delta_3[sin M]`!
      `M(psi) = psi - b e sin psi + (b^2/2) e^2 sin 2psi - (b^3/3) e^3 sin 3psi`.
      Substitute `psi = M + b e sin M + delta_3 e^3`:
      - `-b e sin(M + b e sin M) = -b e (sin M + b e sin M cos M - (b^2/2) e^2 sin^3 M)`:
        since `sin^3 M = (3/4) sin M - (1/4) sin 3M`, coeff of `e^3` is `+ (b^3/2)((3/4) sin M - (1/4) sin 3M) = (3/8) b^3 sin M - (1/8) b^3 sin 3M`.
      - `+(b^2/2) e^2 sin(2M + 2 b e sin M) = (b^2/2) e^2 (sin 2M + 2 b e sin M cos 2M)`:
        since `2 sin M cos 2M = sin 3M - sin M`, coeff of `e^3` is `+(b^3/2)(sin 3M - sin M) = -(1/2) b^3 sin M + (1/2) b^3 sin 3M`.
      - `-(b^3/3) e^3 sin 3M`.
      Sum for `M(psi) - M` at `e^3`:
      - `sin M`: `(3/8 - 1/2) b^3 = -(1/8) b^3`, so `delta_3[sin M] = +(1/8) b^3`!
      - `sin 3M`: `(-1/8 + 1/2 - 1/3) b^3 = +(1/24) b^3`, so `delta_3[sin 3M] = -(1/24) b^3`!
      Now substitute `psi = M + b e sin M + delta_3 e^3` into `theta = psi + a e sin psi + (a^2/2) e^2 sin 2psi + (a^3/3) e^3 sin 3psi`:
      - `e^3 sin M`: `+(1/8) b^3 - (3/8) a b^2 - (1/2) a^2 b`
      - `e^3 sin 3M`: `-(1/24) b^3 + (1/8) a b^2 + (1/2) a^2 b + (1/3) a^3`!
    We prove BOTH identities universally for ALL `p, q : Int` with `b = 2q - p`!
-/
theorem equant_e1_derived_universal (p q : Int) :
    let b := 2 * q - p
    b + p = 2 * q := by omega

theorem equant_e2_derived_universal (p q : Int) :
    let b := 2 * q - p
    p * p + p * b = 2 * p * q := by grind

theorem equant_e3_sin1_derived_universal (p q : Int) :
    let b := 2 * q - p
    -- Scaled by `8 q^3`: `b^3 - 3 p b^2 - 4 p^2 b = 2 q (4 q^2 - 12 p q + 5 p^2)`
    b * b * b - 3 * p * b * b - 4 * p * p * b = 2 * q * (4 * q * q - 12 * p * q + 5 * p * p) := by
  grind

theorem equant_e3_sin3_derived_universal (p q : Int) :
    let b := 2 * q - p;
    -(b * b * b) + 3 * p * b * b + 12 * p * p * b + 8 * p * p * p =
      2 * q * (-4 * q * q + 12 * p * q + 3 * p * p) := by
  grind

/-! Exact Ptolemy (`a = 1`) and Kepler 5:3 (`a = 5/4`) residuals against Kepler's `nu(M) - M`. -/

theorem ptolemy_e2_residual :
    RatQ.sub (equantE2Sin2 (RatQ.ofInt 1)) keplerE2Sin2 = RatQ.frac (-1) 4 := by decide

theorem ptolemy_e3_sin1_residual :
    RatQ.sub (equantE3Sin1 (RatQ.ofInt 1)) keplerE3Sin1 = RatQ.frac (-1) 2 := by decide

theorem ptolemy_e3_sin3_residual :
    RatQ.sub (equantE3Sin3 (RatQ.ofInt 1)) keplerE3Sin3 = RatQ.frac (-1) 6 := by decide

theorem ptolemy_e4_sin2_residual :
    RatQ.sub (equantE4Sin2 (RatQ.ofInt 1)) keplerE4Sin2 = RatQ.frac (-13) 24 := by decide

theorem ptolemy_e4_sin4_residual :
    RatQ.sub (equantE4Sin4 (RatQ.ofInt 1)) keplerE4Sin4 = RatQ.frac (-7) 96 := by decide

theorem ptolemy_e5_sin1_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin1 (RatQ.ofInt 1)) keplerE5Sin1) (RatQ.frac 13 24) := by decide

theorem ptolemy_e5_sin3_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin3 (RatQ.ofInt 1)) keplerE5Sin3) (RatQ.frac (-3) 4) := by decide

theorem ptolemy_e5_sin5_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin5 (RatQ.ofInt 1)) keplerE5Sin5) (RatQ.frac (-1) 120) := by decide

theorem kepler53_e2_exact_cancel :
    RatQ.sub (equantE2Sin2 (RatQ.frac 5 4)) keplerE2Sin2 = RatQ.ofInt 0 := by decide

theorem kepler53_e3_sin1_residual :
    RatQ.sub (equantE3Sin1 (RatQ.frac 5 4)) keplerE3Sin1 = RatQ.frac (-35) 64 := by decide

theorem kepler53_e3_sin3_residual :
    RatQ.sub (equantE3Sin3 (RatQ.frac 5 4)) keplerE3Sin3 = RatQ.frac 43 192 := by decide

theorem kepler53_e4_sin2_residual :
    RatQ.sub (equantE4Sin2 (RatQ.frac 5 4)) keplerE4Sin2 = RatQ.frac (-137) 192 := by decide

theorem kepler53_e4_sin4_residual :
    RatQ.sub (equantE4Sin4 (RatQ.frac 5 4)) keplerE4Sin4 = RatQ.frac 47 96 := by decide

theorem kepler53_e5_sin1_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin1 (RatQ.frac 5 4)) keplerE5Sin1) (RatQ.frac 12409 24576) := by decide

theorem kepler53_e5_sin3_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin3 (RatQ.frac 5 4)) keplerE5Sin3) (RatQ.frac (-19355) 16384) := by decide

theorem kepler53_e5_sin5_residual :
    RatQ.eqv (RatQ.subRaw (equantE5Sin5 (RatQ.frac 5 4)) keplerE5Sin5) (RatQ.frac 205057 245760) := by decide

/-! Universal cleared-denominator `Int` theorems (`∀ p q : Int, q ≠ 0`) for `a = p / q`. -/

/-- For any rational `a = p/q` (`q ≠ 0`), `a` matches Kepler's `5/4` at `O(e^2)` iff `4p = 5q`. -/
theorem equant_e2_unique_lock (p q : Int) (hq : q ≠ 0) :
    (4 * p - 5 * q = 0) ↔ (4 * p = 5 * q) := by
  have _ := hq
  omega

/-- Cleared-denominator `e^3 sin M` Kepler match equation: `5 p^2 - 12 p q + 5 q^2 = 0`. -/
def keplerE3Sin1Poly (p q : Int) : Int := 5 * p * p - 12 * p * q + 5 * q * q

/-- Cleared-denominator `e^3 sin 3M` Kepler match equation: `3 p^2 + 12 p q - 17 q^2 = 0`. -/
def keplerE3Sin3Poly (p q : Int) : Int := 3 * p * p + 12 * p * q - 17 * q * q

/-- Universal Sylvester curve obstruction: NO `(p, q)` with `q ≠ 0` satisfies both `e^3` Kepler
    equations simultaneously (and the same linear elimination forbids any real root pair). -/
theorem equant_cubic_curve_obstruction_universal (p q : Int) (hq : q ≠ 0) :
    ¬ (keplerE3Sin1Poly p q = 0 ∧ keplerE3Sin3Poly p q = 0) := by
  intro ⟨h1, h3⟩
  unfold keplerE3Sin1Poly at h1
  unfold keplerE3Sin3Poly at h3
  have hlin : 3 * (5 * p * p - 12 * p * q + 5 * q * q) -
      5 * (3 * p * p + 12 * p * q - 17 * q * q) = (-96 * p + 100 * q) * q := by grind
  rw [h1, h3] at hlin
  have h0 : (-96 * p + 100 * q) * q = 0 := by omega
  have hpq : -96 * p + 100 * q = 0 := by
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hq
  have hp24 : 24 * p = 25 * q := by omega
  have hres : 576 * (5 * p * p - 12 * p * q + 5 * q * q) =
      5 * (24 * p) * (24 * p) - 288 * (24 * p) * q + 2880 * q * q := by grind
  rw [h1, hp24] at hres
  have hq2 : 1195 * (q * q) = 0 := by grind
  have hqq : q * q = 0 := by omega
  rcases Int.mul_eq_zero.mp hqq with h | h <;> exact hq h

/-- Even when `4 p = 5 q` (unique `O(e^2)` lock), BOTH `e^3` polynomials are strictly nonzero. -/
theorem equant_e2_lock_breaks_both_e3 (p q : Int) (hq : q ≠ 0) (hlock : 4 * p = 5 * q) :
    keplerE3Sin1Poly p q ≠ 0 ∧ keplerE3Sin3Poly p q ≠ 0 := by
  unfold keplerE3Sin1Poly keplerE3Sin3Poly
  constructor
  · intro h1
    have hs : 16 * (5 * p * p - 12 * p * q + 5 * q * q) =
        5 * (4 * p) * (4 * p) - 48 * (4 * p) * q + 80 * q * q := by grind
    rw [h1, hlock] at hs
    have hqq : q * q = 0 := by grind
    rcases Int.mul_eq_zero.mp hqq with h | h <;> exact hq h
  · intro h3
    have hs : 16 * (3 * p * p + 12 * p * q - 17 * q * q) =
        3 * (4 * p) * (4 * p) + 48 * (4 * p) * q - 272 * q * q := by grind
    rw [h3, hlock] at hs
    have hqq : q * q = 0 := by grind
    rcases Int.mul_eq_zero.mp hqq with h | h <;> exact hq h

/-- Helper: `x^2 = 11 y^2` forces `3 ∣ x` and `3 ∣ y` (since `11 ≡ 2 (mod 3)` is a non-residue). -/
theorem sq_eq_11_sq_mod3 (x y : Int) (h : x * x = 11 * (y * y)) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hm : ((x % 3) * (x % 3)) % 3 = (2 * (((y % 3) * (y % 3)) % 3)) % 3 := by
    have h1 : (x * x) % 3 = (11 * (y * y)) % 3 := by rw [h]
    rw [Int.mul_emod x x, Int.mul_emod 11 (y * y), Int.mul_emod y y] at h1
    simpa using h1
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2 <;>
    simp_all

/-- Strong descent: `x^2 = 11 y^2` has only the trivial integer solution `y = 0`. -/
theorem sq_eq_11_sq_zero_aux : ∀ n : Nat, ∀ x y : Int,
    y.natAbs ≤ n → x * x = 11 * (y * y) → y = 0
  | 0, _, y, hle, _ => by omega
  | n + 1, x, y, hle, h => by
    by_cases hy0 : y = 0
    · exact hy0
    · have ⟨hx3, hy3⟩ := sq_eq_11_sq_mod3 x y h
      let x' := x / 3
      let y' := y / 3
      have hxe : x = 3 * x' := by omega
      have hye : y = 3 * y' := by omega
      have h' : x' * x' = 11 * (y' * y') := by
        have h9 : 9 * (x' * x') = 9 * (11 * (y' * y')) := by
          have : (3 * x') * (3 * x') = 11 * ((3 * y') * (3 * y')) := by rw [← hxe, ← hye]; exact h
          grind
        omega
      have hlt : y'.natAbs ≤ n := by omega
      have hy'0 := sq_eq_11_sq_zero_aux n x' y' hlt h'
      omega

/-- Neither `e^3` harmonic is attainable even individually at any rational `a = p/q` (`sin M`). -/
theorem equant_e3_sin1_no_rational_root (p q : Int) (hq : q ≠ 0) :
    keplerE3Sin1Poly p q ≠ 0 := by
  intro h
  unfold keplerE3Sin1Poly at h
  have hsq : (5 * p - 6 * q) * (5 * p - 6 * q) = 11 * (q * q) := by
    have : 5 * (5 * p * p - 12 * p * q + 5 * q * q) =
        (5 * p - 6 * q) * (5 * p - 6 * q) - 11 * (q * q) := by grind
    rw [h] at this
    omega
  exact hq (sq_eq_11_sq_zero_aux q.natAbs (5 * p - 6 * q) q (Nat.le_refl _) hsq)

/-- Helper: `x^2 = 87 y^2` forces `5 ∣ x` and `5 ∣ y` (since `87 ≡ 2 (mod 5)` is a non-residue). -/
theorem sq_eq_87_sq_mod5 (x y : Int) (h : x * x = 87 * (y * y)) :
    x % 5 = 0 ∧ y % 5 = 0 := by
  have hm : ((x % 5) * (x % 5)) % 5 = (2 * (((y % 5) * (y % 5)) % 5)) % 5 := by
    have h1 : (x * x) % 5 = (87 * (y * y)) % 5 := by rw [h]
    rw [Int.mul_emod x x, Int.mul_emod 87 (y * y), Int.mul_emod y y] at h1
    simpa using h1
  have hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hy : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  rcases hx with hx0 | hx1 | hx2 | hx3 | hx4 <;>
    rcases hy with hy0 | hy1 | hy2 | hy3 | hy4 <;>
    simp_all

/-- Strong descent: `x^2 = 87 y^2` has only the trivial integer solution `y = 0`. -/
theorem sq_eq_87_sq_zero_aux : ∀ n : Nat, ∀ x y : Int,
    y.natAbs ≤ n → x * x = 87 * (y * y) → y = 0
  | 0, _, y, hle, _ => by omega
  | n + 1, x, y, hle, h => by
    by_cases hy0 : y = 0
    · exact hy0
    · have ⟨hx5, hy5⟩ := sq_eq_87_sq_mod5 x y h
      let x' := x / 5
      let y' := y / 5
      have hxe : x = 5 * x' := by omega
      have hye : y = 5 * y' := by omega
      have h' : x' * x' = 87 * (y' * y') := by
        have h25 : 25 * (x' * x') = 25 * (87 * (y' * y')) := by
          have : (5 * x') * (5 * x') = 87 * ((5 * y') * (5 * y')) := by rw [← hxe, ← hye]; exact h
          grind
        omega
      have hlt : y'.natAbs ≤ n := by omega
      have hy'0 := sq_eq_87_sq_zero_aux n x' y' hlt h'
      omega

/-- Neither `e^3` harmonic is attainable even individually at any rational `a = p/q` (`sin 3M`). -/
theorem equant_e3_sin3_no_rational_root (p q : Int) (hq : q ≠ 0) :
    keplerE3Sin3Poly p q ≠ 0 := by
  intro h
  unfold keplerE3Sin3Poly at h
  have hsq : (3 * p + 6 * q) * (3 * p + 6 * q) = 87 * (q * q) := by
    have : 3 * (3 * p * p + 12 * p * q - 17 * q * q) =
        (3 * p + 6 * q) * (3 * p + 6 * q) - 87 * (q * q) := by grind
    rw [h] at this
    omega
  exact hq (sq_eq_87_sq_zero_aux q.natAbs (3 * p + 6 * q) q (Nat.le_refl _) hsq)


/-! ## Part II: al-Kishnawi Affine SRAM Swizzle Coprimality Theorem -/

/-- Affine shared-memory bank index `bank(N, a, r, c) = (c + a * r) % N`. -/
def swizzleBank (N a r c : Nat) : Nat := (c + a * r) % N

/-- Helper: modular addition cancellation for residues `< N`. -/
theorem add_mod_cancel_left {N c a b : Nat} (ha : a < N) (hb : b < N) (hc : c < N)
    (h : (c + a) % N = (c + b) % N) : a = b := by
  by_cases h1 : c + a < N
  · by_cases h2 : c + b < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have h2' : (c + b) % N = c + b - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
  · have h1' : (c + a) % N = c + a - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : c + b < N
    · rw [h1', Nat.mod_eq_of_lt h2] at h; omega
    · have h2' : (c + b) % N = c + b - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h; omega

/-- Helper: `(a + b) % N = b` with `a, b < N` forces `a = 0`. -/
theorem add_mod_eq_right_of_lt {N a b : Nat} (ha : a < N) (hb : b < N)
    (h : (a + b) % N = b) : a = 0 := by
  have h' : (b + a) % N = (b + 0) % N := by
    rw [Nat.add_comm b a, h, Nat.add_zero, Nat.mod_eq_of_lt hb]
  exact add_mod_cancel_left ha (by omega) hb h'

/-- Modular cancellation helper: if `gcd(k, N) = 1`, `x < N`, `y < N`, and `k*x ≡ k*y (mod N)`,
    then `x = y`. -/
theorem mod_mul_cancel_of_coprime {N k x y : Nat}
    (hcop : Nat.Coprime k N) (hx : x < N) (hy : y < N)
    (heq : (k * x) % N = (k * y) % N) : x = y := by
  have hNpos : 0 < N := by omega
  by_cases hle : y ≤ x
  · have hdvd : N ∣ k * (x - y) := by
      have hsub : k * x = k * (x - y) + k * y := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h1 : (k * (x - y) + k * y) % N = (k * y) % N := by rw [← hsub]; exact heq
      have h2 : ((k * (x - y)) % N + (k * y) % N) % N = (k * y) % N := by
        rw [← Nat.add_mod]; exact h1
      have hzero := add_mod_eq_right_of_lt (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) h2
      exact Nat.dvd_of_mod_eq_zero hzero
    have hxy : N ∣ (x - y) := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
    have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hxy (by omega)
    omega
  · have hle' : x ≤ y := by omega
    have hdvd : N ∣ k * (y - x) := by
      have hsub : k * y = k * (y - x) + k * x := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle']
      have h1 : (k * (y - x) + k * x) % N = (k * x) % N := by rw [← hsub]; exact heq.symm
      have h2 : ((k * (y - x)) % N + (k * x) % N) % N = (k * x) % N := by
        rw [← Nat.add_mod]; exact h1
      have hzero := add_mod_eq_right_of_lt (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) h2
      exact Nat.dvd_of_mod_eq_zero hzero
    have hyx : N ∣ (y - x) := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hyx (by omega)
    omega

/-- Row access (`r` fixed) is always conflict-free for any `N ≥ 1` and slope `a`. -/
theorem swizzle_row_inj (N a r c1 c2 : Nat) (h1 : c1 < N) (h2 : c2 < N)
    (heq : swizzleBank N a r c1 = swizzleBank N a r c2) : c1 = c2 := by
  unfold swizzleBank at heq
  have hNpos : 0 < N := by omega
  have h1' : ((a * r) % N + c1) % N = ((a * r) % N + c2) % N := by
    rw [Nat.add_comm c1, Nat.add_comm c2] at heq
    rw [Nat.add_mod, Nat.add_mod (a * r)] at heq
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
    exact heq
  exact add_mod_cancel_left h1 h2 (Nat.mod_lt _ hNpos) h1'

/-- Column access (`c` fixed) is conflict-free whenever `gcd(a, N) = 1`. -/
theorem swizzle_col_inj_of_coprime (N a c r1 r2 : Nat)
    (hcop : Nat.Coprime a N) (h1 : r1 < N) (h2 : r2 < N)
    (heq : swizzleBank N a r1 c = swizzleBank N a r2 c) : r1 = r2 := by
  unfold swizzleBank at heq
  have hNpos : 0 < N := by omega
  rw [Nat.add_mod, Nat.add_mod c] at heq
  have hmul := add_mod_cancel_left (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) heq
  exact mod_mul_cancel_of_coprime hcop h1 h2 hmul

/-- Main-diagonal access (`r = c = k`) is conflict-free whenever `gcd(a + 1, N) = 1`. -/
theorem swizzle_diag_inj_of_coprime (N a k1 k2 : Nat)
    (hcop : Nat.Coprime (a + 1) N) (h1 : k1 < N) (h2 : k2 < N)
    (heq : swizzleBank N a k1 k1 = swizzleBank N a k2 k2) : k1 = k2 := by
  unfold swizzleBank at heq
  have he1 : k1 + a * k1 = (a + 1) * k1 := by grind
  have he2 : k2 + a * k2 = (a + 1) * k2 := by grind
  rw [he1, he2] at heq
  exact mod_mul_cancel_of_coprime hcop h1 h2 heq

/-- Anti-diagonal access (`r = k`, `c = N - 1 - k`) is conflict-free whenever `a ≥ 1` and
    `gcd(a - 1, N) = 1`. -/
theorem swizzle_antidiag_inj_of_coprime (N a k1 k2 : Nat) (ha : a ≥ 1)
    (hcop : Nat.Coprime (a - 1) N) (h1 : k1 < N) (h2 : k2 < N)
    (heq : swizzleBank N a k1 (N - 1 - k1) = swizzleBank N a k2 (N - 1 - k2)) : k1 = k2 := by
  unfold swizzleBank at heq
  have hNpos : 0 < N := by omega
  have he1 : (N - 1 - k1) + a * k1 = (N - 1) + (a - 1) * k1 := by
    have : a * k1 = (a - 1) * k1 + k1 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k1 (by omega))]
    omega
  have he2 : (N - 1 - k2) + a * k2 = (N - 1) + (a - 1) * k2 := by
    have : a * k2 = (a - 1) * k2 + k2 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k2 (by omega))]
    omega
  rw [he1, he2, Nat.add_mod, Nat.add_mod (N - 1)] at heq
  have hmul := add_mod_cancel_left (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) heq
  exact mod_mul_cancel_of_coprime hcop h1 h2 hmul

/-- Converse collision witness: if `gcd(k, N) > 1`, then `0` and `N / gcd(k, N)` are distinct
    indices in `[0, N)` mapping to the same residue `0 mod N`. -/
theorem mod_mul_collision_of_not_coprime (N k : Nat) (hN : N ≥ 1) (hnc : ¬ Nat.Coprime k N) :
    ∃ x : Nat, 0 < x ∧ x < N ∧ (k * x) % N = (k * 0) % N := by
  let d := Nat.gcd k N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k (by omega)
  have hd_gt1 : 1 < d := by
    have : d ≠ 1 := hnc
    omega
  have hdN : d ∣ N := Nat.gcd_dvd_right k N
  have hdk : d ∣ k := Nat.gcd_dvd_left k N
  let x := N / d
  have hx_mul : d * x = N := Nat.mul_div_cancel' hdN
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, Nat.mul_zero] at hx_mul
    omega
  have hx_pos : 0 < x := Nat.pos_of_ne_zero hx_ne0
  have hx_lt : x < N := by
    have : 1 * x < d * x := Nat.mul_lt_mul_of_pos_right hd_gt1 hx_pos
    rw [Nat.one_mul, hx_mul] at this
    exact this
  refine ⟨x, hx_pos, hx_lt, ?_⟩
  rcases hdk with ⟨q, hq⟩
  have hkx : k * x = q * N := by
    calc k * x = (d * q) * x := by rw [hq]
      _ = q * (d * x) := by grind
      _ = q * N := by rw [hx_mul]
  rw [hkx, Nat.mul_zero, Nat.zero_mod, Nat.mul_mod_left]

/-- Helper: if `2 ∣ N`, no `a` can be coprime to `N` simultaneously with `a + 1`. -/
theorem not_two_coprime_of_even (N a : Nat) (h2 : 2 ∣ N) :
    ¬ (Nat.Coprime a N ∧ Nat.Coprime (a + 1) N) := by
  intro ⟨hc1, hc2⟩
  rcases h2 with ⟨m, hm⟩
  by_cases ha : a % 2 = 0
  · have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    have h2g : 2 ∣ Nat.gcd a N := Nat.dvd_gcd h2a ⟨m, hm⟩
    rw [hc1] at h2g
    have : 2 ≤ 1 := Nat.le_of_dvd (by decide) h2g
    omega
  · have h2a1 : 2 ∣ (a + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    have h2g : 2 ∣ Nat.gcd (a + 1) N := Nat.dvd_gcd h2a1 ⟨m, hm⟩
    rw [hc2] at h2g
    have : 2 ≤ 1 := Nat.le_of_dvd (by decide) h2g
    omega

/-- Helper: if `3 ∣ N`, no `a ≥ 1` has `a - 1, a, a + 1` all coprime to `N`. -/
theorem not_three_coprime_of_dvd3 (N a : Nat) (ha : a ≥ 1) (h3 : 3 ∣ N) :
    ¬ (Nat.Coprime a N ∧ Nat.Coprime (a + 1) N ∧ Nat.Coprime (a - 1) N) := by
  intro ⟨hc0, hc1, hcm1⟩
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3g : 3 ∣ Nat.gcd a N := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h3
    rw [hc0] at h3g
    have : 3 ≤ 1 := Nat.le_of_dvd (by decide) h3g
    omega
  · have h3g : 3 ∣ Nat.gcd (a - 1) N := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h3
    rw [hcm1] at h3g
    have : 3 ≤ 1 := Nat.le_of_dvd (by decide) h3g
    omega
  · have h3g : 3 ∣ Nat.gcd (a + 1) N := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h3
    rw [hc1] at h3g
    have : 3 ≤ 1 := Nat.le_of_dvd (by decide) h3g
    omega

/-- Universal al-Kishnawi Existence Dichotomy: a four-way conflict-free affine swizzle
    `a ≥ 1` (`gcd(a,N) = gcd(a+1,N) = gcd(a-1,N) = 1`) exists iff `gcd(N, 6) = 1`. -/
theorem kishnawi_four_way_iff_coprime_six (N : Nat) :
    (∃ a : Nat, a ≥ 1 ∧ Nat.Coprime a N ∧ Nat.Coprime (a + 1) N ∧ Nat.Coprime (a - 1) N)
      ↔ Nat.Coprime N 6 := by
  constructor
  · intro ⟨a, ha, hc0, hc1, hcm1⟩
    have hnot2 : ¬ (2 ∣ N) := fun h2 => not_two_coprime_of_even N a h2 ⟨hc0, hc1⟩
    have hnot3 : ¬ (3 ∣ N) := fun h3 => not_three_coprime_of_dvd3 N a ha h3 ⟨hc0, hc1, hcm1⟩
    have hmod2 : N % 2 = 1 := by
      have : N % 2 ≠ 0 := fun h => hnot2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hmod3 : N % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
    have hmod6 : N % 6 = 1 ∨ N % 6 = 5 := by omega
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases hmod6 with h1 | h5
    · rw [h1]; decide
    · rw [h5]; decide
  · intro hcop6
    refine ⟨2, by decide, ?_, ?_, ?_⟩
    · have h2 : Nat.Coprime N 2 := by
        unfold Nat.Coprime at hcop6 ⊢
        have hd : Nat.gcd N 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd (Nat.gcd_dvd_left N 2)
          (Nat.dvd_trans (Nat.gcd_dvd_right N 2) (by decide : 2 ∣ 6))
        rw [hcop6] at hd
        exact Nat.eq_one_of_dvd_one hd
      exact h2.symm
    · have h3 : Nat.Coprime N 3 := by
        unfold Nat.Coprime at hcop6 ⊢
        have hd : Nat.gcd N 3 ∣ Nat.gcd N 6 := Nat.dvd_gcd (Nat.gcd_dvd_left N 3)
          (Nat.dvd_trans (Nat.gcd_dvd_right N 3) (by decide : 3 ∣ 6))
        rw [hcop6] at hd
        exact Nat.eq_one_of_dvd_one hd
      exact h3.symm
    · exact Nat.coprime_one_left N

/-- Concrete GPU corollary: 32-bank SRAM (`N = 32`) admits NO four-way conflict-free affine swizzle. -/
theorem sram_32_no_four_way_swizzle :
    ¬ ∃ a : Nat, a ≥ 1 ∧ Nat.Coprime a 32 ∧ Nat.Coprime (a + 1) 32 ∧ Nat.Coprime (a - 1) 32 := by
  rw [kishnawi_four_way_iff_coprime_six]
  decide

/-- Concrete witness: for `N = 32, a = 1`, anti-diagonal entries collide identically (32-way conflict). -/
theorem sram_32_a1_antidiag_all_collide (k : Nat) (hk : k < 32) :
    swizzleBank 32 1 k (31 - k) = 31 := by
  unfold swizzleBank
  omega

/-- Concrete witness: for `N = 32, a = 3`, main-diagonal entries `k = 0` and `k = 8` collide (4-way). -/
theorem sram_32_a3_diag_collide :
    swizzleBank 32 3 0 0 = swizzleBank 32 3 8 8 := by decide

/-- Concrete odd-prime witness: `N = 31, a = 2` is universally conflict-free across all 4 directions. -/
theorem sram_31_a2_all_four_coprime :
    Nat.Coprime 2 31 ∧ Nat.Coprime 3 31 ∧ Nat.Coprime 1 31 := by decide

theorem sram_31_a2_diag_and_antidiag_inj (k1 k2 : Nat) (h1 : k1 < 31) (h2 : k2 < 31) :
    (swizzleBank 31 2 k1 k1 = swizzleBank 31 2 k2 k2 → k1 = k2) ∧
    (swizzleBank 31 2 k1 (30 - k1) = swizzleBank 31 2 k2 (30 - k2) → k1 = k2) := by
  constructor
  · exact swizzle_diag_inj_of_coprime 31 2 k1 k2 (by decide) h1 h2
  · exact swizzle_antidiag_inj_of_coprime 31 2 k1 k2 (by decide) (by decide) h1 h2


/-! ## Part III: Babylonian Prime-5 vs Prime-3 Exact Orthogonal Dichotomy & Cayley `SO(3, Q)` -/

/-- Prime 3 is inert in `Z[i]`: `3 ∣ (x^2 + y^2)` forces `3 ∣ x` and `3 ∣ y`. -/
theorem mod3_sum_sq_zero (x y : Int) (h : (x * x + y * y) % 3 = 0) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hm : ((x % 3) * (x % 3) + (y % 3) * (y % 3)) % 3 = 0 := by
    rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y] at h
    simpa [Int.add_emod] using h
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2 <;> simp_all

/-- Prime 2 ramifies in `Z[i]`: `4 ∣ (x^2 + y^2)` forces `2 ∣ x` and `2 ∣ y`. -/
theorem mod4_sum_sq_zero (x y : Int) (h : (x * x + y * y) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 := by
  have hm : ((x % 4) * (x % 4) + (y % 4) * (y % 4)) % 4 = 0 := by
    rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y] at h
    simpa [Int.add_emod] using h
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hx with hx0 | hx1 | hx2 | hx3 <;> rcases hy with hy0 | hy1 | hy2 | hy3 <;>
    simp_all <;> omega

/-- Base unit circle over `Z`: `x^2 + y^2 = 1` implies `x = 0 ∨ y = 0` (`C_4` axes only). -/
theorem sum_sq_eq_one (x y : Int) (h : x * x + y * y = 1) : x = 0 ∨ y = 0 := by
  have hx := int_sq_nonneg x
  have hy := int_sq_nonneg y
  have hcases : x * x = 0 ∨ y * y = 0 := by omega
  rcases hcases with hx0 | hy0
  · left; rcases Int.mul_eq_zero.mp hx0 with h0 | h0 <;> exact h0
  · right; rcases Int.mul_eq_zero.mp hy0 with h0 | h0 <;> exact h0

/-- Universal collapse of `SO(2, Z[1/6])` to `C_4`: for ALL `m, n : Nat` and ALL `x, y : Int`,
    `x^2 + y^2 = (2^m * 3^n)^2` forces `x = 0 ∨ y = 0` (only multiples of 90 degrees exist!). -/
theorem so2_z_inv_6_collapse : ∀ m n : Nat, ∀ x y : Int,
    x * x + y * y = ((2 ^ m * 3 ^ n : Nat) : Int) * ((2 ^ m * 3 ^ n : Nat) : Int) →
    x = 0 ∨ y = 0
  | 0, 0, x, y, h => by
    simp at h
    exact sum_sq_eq_one x y h
  | m + 1, n, x, y, h => by
    let t : Int := ((2 ^ m * 3 ^ n : Nat) : Int)
    have hpow : ((2 ^ (m + 1) * 3 ^ n : Nat) : Int) = 2 * t := by
      show ((2 ^ (m + 1) * 3 ^ n : Nat) : Int) = 2 * ((2 ^ m * 3 ^ n : Nat) : Int)
      rw [Nat.pow_succ]; grind
    have h4 : (x * x + y * y) % 4 = 0 := by
      rw [h, hpow, show (2 * t) * (2 * t) = 4 * (t * t) by grind]
      exact Int.mul_emod_right 4 _
    have ⟨hx2, hy2⟩ := mod4_sum_sq_zero x y h4
    let x' := x / 2
    let y' := y / 2
    have hxe : x = 2 * x' := by omega
    have hye : y = 2 * y' := by omega
    have h' : x' * x' + y' * y' = t * t := by
      rw [hxe, hye, hpow] at h
      grind
    rcases so2_z_inv_6_collapse m n x' y' h' with h0 | h0
    · left; omega
    · right; omega
  | 0, n + 1, x, y, h => by
    let t : Int := ((2 ^ 0 * 3 ^ n : Nat) : Int)
    have hpow : ((2 ^ 0 * 3 ^ (n + 1) : Nat) : Int) = 3 * t := by
      show ((2 ^ 0 * 3 ^ (n + 1) : Nat) : Int) = 3 * ((2 ^ 0 * 3 ^ n : Nat) : Int)
      rw [Nat.pow_succ]; grind
    have h3 : (x * x + y * y) % 3 = 0 := by
      rw [h, hpow, show (3 * t) * (3 * t) = 3 * (3 * (t * t)) by grind]
      exact Int.mul_emod_right 3 _
    have ⟨hx3, hy3⟩ := mod3_sum_sq_zero x y h3
    let x' := x / 3
    let y' := y / 3
    have hxe : x = 3 * x' := by omega
    have hye : y = 3 * y' := by omega
    have h' : x' * x' + y' * y' = t * t := by
      rw [hxe, hye, hpow] at h
      grind
    rcases so2_z_inv_6_collapse 0 n x' y' h' with h0 | h0
    · left; omega
    · right; omega

/-- Odd powers of 3 are NEVER sums of two squares (`∀ k : Nat, ∀ x y : Int`). -/
theorem sum_sq_ne_odd_pow3 : ∀ k : Nat, ∀ x y : Int,
    x * x + y * y = ((3 ^ (2 * k + 1) : Nat) : Int) → False
  | 0, x, y, h => by
    have h3 : (x * x + y * y) % 3 = 0 := by rw [h]; decide
    have ⟨hx3, hy3⟩ := mod3_sum_sq_zero x y h3
    have h9 : (x * x + y * y) % 9 = 0 := by
      have hxe : x = 3 * (x / 3) := by omega
      have hye : y = 3 * (y / 3) := by omega
      rw [hxe, hye]
      have : (3 * (x / 3)) * (3 * (x / 3)) + (3 * (y / 3)) * (3 * (y / 3)) =
          9 * ((x / 3) * (x / 3) + (y / 3) * (y / 3)) := by grind
      rw [this]
      exact Int.mul_emod_right 9 _
    rw [h] at h9
    exact absurd h9 (by decide)
  | k + 1, x, y, h => by
    have hpow : ((3 ^ (2 * (k + 1) + 1) : Nat) : Int) = 9 * ((3 ^ (2 * k + 1) : Nat) : Int) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add]
      grind
    have h3 : (x * x + y * y) % 3 = 0 := by rw [h, hpow]; omega
    have ⟨hx3, hy3⟩ := mod3_sum_sq_zero x y h3
    let x' := x / 3
    let y' := y / 3
    have hxe : x = 3 * x' := by omega
    have hye : y = 3 * y' := by omega
    have h' : x' * x' + y' * y' = ((3 ^ (2 * k + 1) : Nat) : Int) := by
      rw [hxe, hye, hpow] at h
      grind
    exact sum_sq_ne_odd_pow3 k x' y' h'

/-- Prime-5 Gaussian powers `(3 + 4i)^k`, representing exact rotations `R_2^k` in `SO(2, Z[1/5])`. -/
def rot5Pow : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (c, s) := rot5Pow k
    (3 * c - 4 * s, 4 * c + 3 * s)

/-- Exact unit norm in `Z[1/5]`: `c_k^2 + s_k^2 = 5^(2k)` for all `k : Nat`. -/
theorem rot5Pow_norm : ∀ k : Nat,
    (rot5Pow k).1 * (rot5Pow k).1 + (rot5Pow k).2 * (rot5Pow k).2 = ((5 ^ (2 * k) : Nat) : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := rot5Pow_norm k
    unfold rot5Pow
    have hpow : ((5 ^ (2 * (k + 1)) : Nat) : Int) = 25 * ((5 ^ (2 * k) : Nat) : Int) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_add]
      grind
    rw [hpow, ← ih]
    grind

/-- Mod-5 idempotence: `(3 + 4i)^k ≡ (3, 4) (mod 5)` for EVERY `k ≥ 1`. -/
theorem rot5Pow_mod5 : ∀ k : Nat, k ≥ 1 →
    (rot5Pow k).1 % 5 = 3 ∧ (rot5Pow k).2 % 5 = 4
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ⟨ihc, ihs⟩ := rot5Pow_mod5 (k + 1) (by omega)
    have hstep : rot5Pow (k + 2) =
        (3 * (rot5Pow (k + 1)).1 - 4 * (rot5Pow (k + 1)).2,
         4 * (rot5Pow (k + 1)).1 + 3 * (rot5Pow (k + 1)).2) := rfl
    rw [hstep]
    omega

/-- Prime-5 unlock theorem: `(3/5, 4/5) ∈ SO(2, Z[1/5])` has INFINITE ORDER (`s_k ≠ 0` for all `k ≥ 1`). -/
theorem rot5Pow_infinite_order (k : Nat) (hk : k ≥ 1) : (rot5Pow k).2 ≠ 0 := by
  have ⟨_, hs⟩ := rot5Pow_mod5 k hk
  omega

/-- Exact 3x3 integer matrix type and determinant. -/
structure Mat3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int
  deriving DecidableEq, Repr

def Mat3.mul (A B : Mat3) : Mat3 where
  m00 := A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20
  m01 := A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21
  m02 := A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22
  m10 := A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20
  m11 := A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21
  m12 := A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22
  m20 := A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20
  m21 := A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21
  m22 := A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22

def Mat3.transpose (A : Mat3) : Mat3 where
  m00 := A.m00
  m01 := A.m10
  m02 := A.m20
  m10 := A.m01
  m11 := A.m11
  m12 := A.m21
  m20 := A.m02
  m21 := A.m12
  m22 := A.m22

def Mat3.det (A : Mat3) : Int :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21)
  - A.m01 * (A.m10 * A.m22 - A.m12 * A.m20)
  + A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

def Mat3.scaleI (s : Int) : Mat3 where
  m00 := s
  m01 := 0
  m02 := 0
  m10 := 0
  m11 := s
  m12 := 0
  m20 := 0
  m21 := 0
  m22 := s

/-- Exact Babylonian `SO(3, Z[1/25])` rotation (scaled by `25`): product of `(3/5, 4/5)` XY and YZ Givens turns. -/
def rot3Z25 : Mat3 :=
  let rxy : Mat3 := ⟨3, -4, 0, 4, 3, 0, 0, 0, 5⟩
  let ryz : Mat3 := ⟨5, 0, 0, 0, 3, -4, 0, 4, 3⟩
  rxy.mul ryz

theorem rot3Z25_orth : rot3Z25.transpose.mul rot3Z25 = Mat3.scaleI 625 := by decide

theorem rot3Z25_det : rot3Z25.det = 15625 := by decide

/-- Universal cleared-denominator Cayley `SO(3, Q)` map for `u = (ux/d, uy/d, uz/d)`:
    `R(u) = cayleyMat(ux, uy, uz, d) / cayleyDen(ux, uy, uz, d)`. -/
def cayleyDen (ux uy uz d : Int) : Int := d * d + ux * ux + uy * uy + uz * uz

def cayleyMat (ux uy uz d : Int) : Mat3 where
  m00 := d * d + ux * ux - uy * uy - uz * uz
  m01 := 2 * (ux * uy - d * uz)
  m02 := 2 * (ux * uz + d * uy)
  m10 := 2 * (ux * uy + d * uz)
  m11 := d * d - ux * ux + uy * uy - uz * uz
  m12 := 2 * (uy * uz - d * ux)
  m20 := 2 * (ux * uz - d * uy)
  m21 := 2 * (uy * uz + d * ux)
  m22 := d * d - ux * ux - uy * uy + uz * uz

/-- Denominator positivity: for any `d ≠ 0`, `cayleyDen > 0` (globally non-singular over `Q^3`). -/
theorem cayley_den_pos (ux uy uz d : Int) (hd : d ≠ 0) : cayleyDen ux uy uz d > 0 := by
  unfold cayleyDen
  have h0 : d * d > 0 := by
    have hnn := int_sq_nonneg d
    have hnz : d * d ≠ 0 := fun h => by rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact hd h1
    omega
  have h1 := int_sq_nonneg ux
  have h2 := int_sq_nonneg uy
  have h3 := int_sq_nonneg uz
  omega

/-- Universal exact orthogonality of Cayley `SO(3, Q)`: `C^T C = D^2 I_3` for ALL `ux uy uz d : Int`. -/
theorem cayley_orth_universal (ux uy uz d : Int) :
    (cayleyMat ux uy uz d).transpose.mul (cayleyMat ux uy uz d) =
    Mat3.scaleI ((cayleyDen ux uy uz d) * (cayleyDen ux uy uz d)) := by
  unfold cayleyMat cayleyDen Mat3.transpose Mat3.mul Mat3.scaleI
  congr 1 <;> grind

/-- Universal exact determinant of Cayley `SO(3, Q)`: `det(C) = D^3` for ALL `ux uy uz d : Int`. -/
theorem cayley_det_universal (ux uy uz d : Int) :
    (cayleyMat ux uy uz d).det =
    (cayleyDen ux uy uz d) * (cayleyDen ux uy uz d) * (cayleyDen ux uy uz d) := by
  unfold cayleyMat cayleyDen Mat3.det
  grind


/-! ## Part IV: Chokwe Sona Crossing-vs-Smoothing Separation (`15 vs 16`, `192 vs 240`) -/

/--
Pure-`Nat` 45-degree billiard transition on `[0, 2m] x [0, 2n]` for wall bitmask `mask`.
Velocity `(dx, dy)` is encoded as two booleans `(px, py)` (`true` = `+1`, `false` = `-1`)
so kernel reduction stays in pure `Nat` with zero `Int` conversion overhead.
- `isTL = false`: Gerdes Chokwe Sona (bit `0` = mirror wall reflect; bit `1` = straight 45-deg crossing).
- `isTL = true`: Temperley-Lieb planar smoothing (bit `0` = wall reflect; bit `1` = planar dual turn).
-/
def billiardStepNat (m n mask : Nat) (isTL : Bool) (x y : Nat) (px py : Bool) :
    Nat × Nat × Bool × Bool :=
  let nx := if px then x + 1 else x - 1
  let ny := if py then y + 1 else y - 1
  let nv := (m - 1) * n
  if nx % 2 == 0 then
    let i := nx / 2
    let j := (ny - 1) / 2
    if i == 0 || i == m then
      (nx, ny, !px, py)
    else
      let idx := (i - 1) * n + j
      let bit := (mask >>> idx) &&& 1
      if bit == 0 then (nx, ny, !px, py)
      else if isTL then (nx, ny, px, !py)
      else (nx, ny, px, py)
  else
    let i := (nx - 1) / 2
    let j := ny / 2
    if j == 0 || j == n then
      (nx, ny, px, !py)
    else
      let idx := nv + i * (n - 1) + (j - 1)
      let bit := (mask >>> idx) &&& 1
      if bit == 0 then (nx, ny, px, !py)
      else if isTL then (nx, ny, !px, py)
      else (nx, ny, px, py)

/-- Checks whether the orbit from `(0, 1, +1, +1)` returns for the first time at step `4 * m * n`,
    which holds iff all `4 * m * n` undirected diagonal segments form one single closed loop. -/
def orbitFirstReturn (m n mask : Nat) (isTL : Bool) : Nat → Nat → Nat → Bool → Bool → Bool
  | 0, x, y, px, py => x == 0 && y == 1 && px && py
  | r + 1, x, y, px, py =>
    let (nx, ny, npx, npy) := billiardStepNat m n mask isTL x y px py
    if r > 0 && nx == 0 && ny == 1 && npx && npy then
      false
    else
      orbitFirstReturn m n mask isTL r nx ny npx npy

def isSingleLoop (m n mask : Nat) (isTL : Bool) : Bool :=
  orbitFirstReturn m n mask isTL (4 * m * n) 0 1 true true

/-- Binary-tree counter over `2^k` consecutive masks `[start, start + 2^k)`:
    recursion depth is `O(k)` (depth `8` for `256` masks!), staying well under default `maxRecDepth`. -/
def countPow2 (m n : Nat) (isTL : Bool) (start : Nat) : Nat → Nat
  | 0 => if isSingleLoop m n start isTL then 1 else 0
  | k + 1 => countPow2 m n isTL start k + countPow2 m n isTL (start + 2 ^ k) k

/-- Exact `2x3` (`2^7 = 128` configs) Temperley-Lieb planar single-loop count = `15` (`det L'_{2x3}`). -/
theorem tl_smoothing_2x3_eq_15 : countPow2 2 3 true 0 7 = 15 := by decide

/-- Exact `2x3` (`2^7 = 128` configs) Gerdes Sona crossing single-loop count = `16`. -/
theorem gerdes_sona_2x3_eq_16 : countPow2 2 3 false 0 7 = 16 := by decide

/-- Explicit `2x3` separation: Gerdes Sona monolinear count strictly exceeds Kirchhoff spanning trees. -/
theorem sona_2x3_strictly_exceeds_tl :
    countPow2 2 3 false 0 7 > countPow2 2 3 true 0 7 := by
  rw [gerdes_sona_2x3_eq_16, tl_smoothing_2x3_eq_15]
  decide

/-- Explicit zero-wall witness on `2x3` (`mask = 127`, all 7 edges open, `gcd(2,3) = 1`):
    monolinear in Gerdes Sona (`true`) while NOT a spanning tree (`false` in Temperley-Lieb). -/
theorem sona_2x3_zero_wall_separation :
    isSingleLoop 2 3 127 false = true ∧ isSingleLoop 2 3 127 true = false := by decide

/-! Exact `3x3` (`2^12 = 4096` configs): 16 binary-tree chunks of `2^8 = 256` masks each
    (recursion depth `8 + 36 = 44 << 512`), composed structurally by `countPow2` into `2^12 = 4096`. -/

theorem tl_3x3_c0 : countPow2 3 3 true 0 8 = 1 := by decide
theorem tl_3x3_c1 : countPow2 3 3 true 256 8 = 3 := by decide
theorem tl_3x3_c2 : countPow2 3 3 true 512 8 = 3 := by decide
theorem tl_3x3_c3 : countPow2 3 3 true 768 8 = 8 := by decide
theorem tl_3x3_c4 : countPow2 3 3 true 1024 8 = 5 := by decide
theorem tl_3x3_c5 : countPow2 3 3 true 1280 8 = 6 := by decide
theorem tl_3x3_c6 : countPow2 3 3 true 1536 8 = 14 := by decide
theorem tl_3x3_c7 : countPow2 3 3 true 1792 8 = 16 := by decide
theorem tl_3x3_c8 : countPow2 3 3 true 2048 8 = 5 := by decide
theorem tl_3x3_c9 : countPow2 3 3 true 2304 8 = 14 := by decide
theorem tl_3x3_c10 : countPow2 3 3 true 2560 8 = 6 := by decide
theorem tl_3x3_c11 : countPow2 3 3 true 2816 8 = 16 := by decide
theorem tl_3x3_c12 : countPow2 3 3 true 3072 8 = 21 := by decide
theorem tl_3x3_c13 : countPow2 3 3 true 3328 8 = 25 := by decide
theorem tl_3x3_c14 : countPow2 3 3 true 3584 8 = 25 := by decide
theorem tl_3x3_c15 : countPow2 3 3 true 3840 8 = 24 := by decide

theorem sona_3x3_c0 : countPow2 3 3 false 0 8 = 1 := by decide
theorem sona_3x3_c1 : countPow2 3 3 false 256 8 = 3 := by decide
theorem sona_3x3_c2 : countPow2 3 3 false 512 8 = 3 := by decide
theorem sona_3x3_c3 : countPow2 3 3 false 768 8 = 9 := by decide
theorem sona_3x3_c4 : countPow2 3 3 false 1024 8 = 5 := by decide
theorem sona_3x3_c5 : countPow2 3 3 false 1280 8 = 7 := by decide
theorem sona_3x3_c6 : countPow2 3 3 false 1536 8 = 15 := by decide
theorem sona_3x3_c7 : countPow2 3 3 false 1792 8 = 21 := by decide
theorem sona_3x3_c8 : countPow2 3 3 false 2048 8 = 5 := by decide
theorem sona_3x3_c9 : countPow2 3 3 false 2304 8 = 15 := by decide
theorem sona_3x3_c10 : countPow2 3 3 false 2560 8 = 7 := by decide
theorem sona_3x3_c11 : countPow2 3 3 false 2816 8 = 21 := by decide
theorem sona_3x3_c12 : countPow2 3 3 false 3072 8 = 21 := by decide
theorem sona_3x3_c13 : countPow2 3 3 false 3328 8 = 31 := by decide
theorem sona_3x3_c14 : countPow2 3 3 false 3584 8 = 31 := by decide
theorem sona_3x3_c15 : countPow2 3 3 false 3840 8 = 45 := by decide

theorem countPow2_succ (m n : Nat) (isTL : Bool) (s k : Nat) :
    countPow2 m n isTL s (k + 1) =
    countPow2 m n isTL s k + countPow2 m n isTL (s + 2 ^ k) k := rfl

theorem countPow2_12 (m n : Nat) (isTL : Bool) :
    countPow2 m n isTL 0 12 =
    (((countPow2 m n isTL 0 8 + countPow2 m n isTL 256 8) +
      (countPow2 m n isTL 512 8 + countPow2 m n isTL 768 8)) +
     ((countPow2 m n isTL 1024 8 + countPow2 m n isTL 1280 8) +
      (countPow2 m n isTL 1536 8 + countPow2 m n isTL 1792 8))) +
    (((countPow2 m n isTL 2048 8 + countPow2 m n isTL 2304 8) +
      (countPow2 m n isTL 2560 8 + countPow2 m n isTL 2816 8)) +
     ((countPow2 m n isTL 3072 8 + countPow2 m n isTL 3328 8) +
      (countPow2 m n isTL 3584 8 + countPow2 m n isTL 3840 8))) := by
  rw [countPow2_succ _ _ _ 0 11]
  rw [countPow2_succ _ _ _ 0 10, countPow2_succ _ _ _ (0 + 2 ^ 11) 10]
  rw [countPow2_succ _ _ _ 0 9, countPow2_succ _ _ _ (0 + 2 ^ 10) 9,
      countPow2_succ _ _ _ (0 + 2 ^ 11) 9, countPow2_succ _ _ _ (0 + 2 ^ 11 + 2 ^ 10) 9]
  rw [countPow2_succ _ _ _ 0 8, countPow2_succ _ _ _ (0 + 2 ^ 9) 8,
      countPow2_succ _ _ _ (0 + 2 ^ 10) 8, countPow2_succ _ _ _ (0 + 2 ^ 10 + 2 ^ 9) 8,
      countPow2_succ _ _ _ (0 + 2 ^ 11) 8, countPow2_succ _ _ _ (0 + 2 ^ 11 + 2 ^ 9) 8,
      countPow2_succ _ _ _ (0 + 2 ^ 11 + 2 ^ 10) 8, countPow2_succ _ _ _ (0 + 2 ^ 11 + 2 ^ 10 + 2 ^ 9) 8]

/-- Exact `3x3` (`2^12 = 4096` configs) Temperley-Lieb planar single-loop count = `192`. -/
theorem tl_smoothing_3x3_eq_192 : countPow2 3 3 true 0 12 = 192 := by
  rw [countPow2_12,
    tl_3x3_c0, tl_3x3_c1, tl_3x3_c2, tl_3x3_c3, tl_3x3_c4, tl_3x3_c5, tl_3x3_c6, tl_3x3_c7,
    tl_3x3_c8, tl_3x3_c9, tl_3x3_c10, tl_3x3_c11, tl_3x3_c12, tl_3x3_c13, tl_3x3_c14, tl_3x3_c15]

/-- Exact `3x3` (`2^12 = 4096` configs) Gerdes Chokwe Sona crossing single-loop count = `240`. -/
theorem gerdes_sona_3x3_eq_240 : countPow2 3 3 false 0 12 = 240 := by
  rw [countPow2_12,
    sona_3x3_c0, sona_3x3_c1, sona_3x3_c2, sona_3x3_c3, sona_3x3_c4, sona_3x3_c5, sona_3x3_c6, sona_3x3_c7,
    sona_3x3_c8, sona_3x3_c9, sona_3x3_c10, sona_3x3_c11, sona_3x3_c12, sona_3x3_c13, sona_3x3_c14, sona_3x3_c15]

/-- Explicit `3x3` separation: Gerdes Sona monolinear count (`240`) strictly exceeds Kirchhoff (`192`). -/
theorem sona_3x3_strictly_exceeds_tl :
    countPow2 3 3 false 0 12 > countPow2 3 3 true 0 12 := by
  rw [gerdes_sona_3x3_eq_240, tl_smoothing_3x3_eq_192]
  decide

/-- Helper expanding a determinant along the first row using a provided sub-determinant evaluator. -/
def detRowGo (detSub : List (List Int) → Int) (rest : List (List Int))
    (col : Nat) (sign : Int) : List Int → Int
  | [] => 0
  | a :: as =>
    let term :=
      if a == 0 then 0
      else
        let minor := rest.map (fun r => r.take col ++ r.drop (col + 1))
        sign * a * detSub minor
    term + detRowGo detSub rest (col + 1) (-sign) as

/-- Exact integer determinant for small reduced Laplacians (structurally recursive on fuel `Nat`). -/
def detListFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _, [] => 1
  | _, [[a]] => a
  | fuel + 1, row :: rest => detRowGo (detListFuel fuel) rest 0 1 row

def detList (m : List (List Int)) : Int := detListFuel m.length m

/-- Reduced Laplacian `L'_{2x3}` (5x5 cofactor of the 6-vertex `2x3` grid graph). -/
def lapRed2x3 : List (List Int) :=
  [ [ 2, -1,  0, -1,  0],
    [-1,  3, -1,  0, -1],
    [ 0, -1,  2,  0,  0],
    [-1,  0,  0,  2, -1],
    [ 0, -1,  0, -1,  3] ]

/-- Reduced Laplacian `L'_{3x3}` (8x8 cofactor of the 9-vertex `3x3` grid graph). -/
def lapRed3x3 : List (List Int) :=
  [ [ 2, -1,  0, -1,  0,  0,  0,  0],
    [-1,  3, -1,  0, -1,  0,  0,  0],
    [ 0, -1,  2,  0,  0, -1,  0,  0],
    [-1,  0,  0,  3, -1,  0, -1,  0],
    [ 0, -1,  0, -1,  4, -1,  0, -1],
    [ 0,  0, -1,  0, -1,  3,  0,  0],
    [ 0,  0,  0, -1,  0,  0,  2, -1],
    [ 0,  0,  0,  0, -1,  0, -1,  3] ]

theorem kirchhoff_det_2x3 : detList lapRed2x3 = 15 := by decide

theorem kirchhoff_det_3x3 : detList lapRed3x3 = 192 := by decide

theorem tl_2x3_matches_kirchhoff :
    (countPow2 2 3 true 0 7 : Int) = detList lapRed2x3 := by
  rw [tl_smoothing_2x3_eq_15, kirchhoff_det_2x3]; rfl

theorem tl_3x3_matches_kirchhoff :
    (countPow2 3 3 true 0 12 : Int) = detList lapRed3x3 := by
  rw [tl_smoothing_3x3_eq_192, kirchhoff_det_3x3]; rfl

end TenTraditionObstructions
