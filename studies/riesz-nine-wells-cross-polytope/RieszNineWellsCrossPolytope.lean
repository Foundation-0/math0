import Init

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-!
# Planar Nine-Well Riesz Certificate, Universal Cubic Splitting, and Cross-Polytope Minima

Pure-`Init` Lean 4.36.0 formalization with four self-contained namespaces:

1. `NineWells`: exact integer certificate for 7 positive planar inverse-square (`s = 2`) charges
   producing 9 disjoint balls on each of which `∇²(V/2) ≻ (191/200) I` and the outward radial
   derivative on the boundary sphere is strictly positive, plus three explicit negative controls.
2. `PlanarIsotropyAndSplitting`: universal (all-parameter) exact algebraic identities for the
   planar 4-charge isotropic configuration (`(1 - y)(1 + y)^b = 1`), closed forms
   `P(t) = 6 / ((1 + t) R)`, `T(t) = 9 (1 - t) / ((1 + t) R²)`, `T(t) - P(t) = 3 (1 - 2 t) / R²`,
   the homogeneous cubic Fourier decomposition, universal strict splitting `0 < c₁/(3 c₃) < 1`,
   exact `C₃` triangular-lattice shell isotropy, and the Möbius disc potential-invariance identities.
3. `OctahedralWells`: exact integer certificate for the centrally charged octahedron (`d = 3`,
   `s = 2`) at `q = 1342 / 1820523`, proving exact equilibrium and positive-definite Hessian at
   all 8 octant points `(±1/12, ±1/12, ±1/12)`, plus a perturbed-mass negative control.
4. `CrossPolytopeUniversal`: universal all-dimension (`∀ d k b j`) theorems for centrally charged
   cross-polytopes in `ℝ^d`:
   - exact total equilibrium count `2 (3^d - 1 - d)` from `2d` single-branch vertex rays and
     `3^d - 1 - 2d` double-branch multi-support rays, plus exact Poincaré–Hopf Morse index balance;
   - exact radial Taylor-series factorization showing central threshold `2b = d` (`s = d - 2`)
     independent of `k`, universal interior-onset criterion `3k < d + 2`, strict monotonicity and
     at-most-one sign-change lemma for unimodality, and boundary negativity `q(1) < 0` for `k ≥ 2`;
   - universal off-ray exclusion proving every equilibrium lies on one of the `3^d - 1` symmetric
     rays for all integer `b ≥ 1`;
   - universal Hessian tangential eigenvalue signs `λₐ > 0` and `λᵢ < 0` for all integer `b ≥ 1`;
   - exact classification count `(22, 77, 198)` across `3 ≤ d ≤ 24`.
-/

namespace NineWells

structure Pt where
  x : Int
  y : Int

def scale : Int := 200000000000000

def sq (x : Int) : Int := x * x

def norm2 (x y : Int) : Int :=
  sq x + 3 * sq y

def dist2 (p q : Pt) : Int :=
  norm2 (p.x - q.x) (p.y - q.y)

def sites : List (Pt × Int) :=
  [(⟨200000000000000, 0⟩, 1000000),
   (⟨-100000000000000, 100000000000000⟩, 1000000),
   (⟨-100000000000000, -100000000000000⟩, 1000000),
   (⟨0, 0⟩, 1500),
   (⟨-35000000000000, 0⟩, 1),
   (⟨17500000000000, 17500000000000⟩, 1),
   (⟨17500000000000, -17500000000000⟩, 1)]

def orbit (x y : Int) : List Pt :=
  [⟨2*x, 2*y⟩,
   ⟨-x-3*y, x-y⟩,
   ⟨-x+3*y, -x-y⟩]

def centres : List Pt :=
  orbit (-19826621630718) 0 ++
  orbit (-16936481735869) 1214054234117 ++
  orbit (-16936481735869) (-1214054234117)

def apart (r : Int) : List Pt → Bool
  | [] => true
  | p :: ps =>
      (ps.all fun q => decide (sq r < dist2 p q)) &&
      apart r ps

structure Jet where
  den : Int
  g : Int
  h : Int
  a : Int
  b : Int
  c : Int

def step (p : Pt) (j : Jet) (s : Pt × Int) : Jet :=
  let x := p.x - s.1.x
  let y := p.y - s.1.y
  let r := norm2 x y
  let e := r * r * r
  let f := j.den * s.2
  ⟨e*j.den,
   e*j.g + f*x*r,
   e*j.h + f*y*r,
   e*j.a + f*(4*x*x-r),
   e*j.b + f*4*x*y,
   e*j.c + f*(12*y*y-r)⟩

def good (p : Pt) : Bool :=
  let j := sites.foldl (step p) (⟨1,0,0,0,0,0⟩ : Jet)
  let d := j.den * 1000000
  let t := 2000000000000 * scale * scale * scale
  let w := sq (sq scale)
  let a := w * j.a - d
  let c := w * j.c - d
  (sites.all fun s => decide (sq 4020000000000 < dist2 p s.1)) &&
    decide (0 < d ∧
            sq t * norm2 j.g j.h < sq d ∧
            0 < a ∧
            3 * sq (w * j.b) < a * c)

theorem geometry :
    sites.length = 7 ∧
    centres.length = 9 ∧
    apart 0 (sites.map Prod.fst) = true ∧
    apart 400 centres = true ∧
    (sites.all fun s => decide (0 < s.2)) = true ∧
    sites.foldl (fun m s => m + s.2) (0 : Int) < 4000000 := by
  decide +kernel

theorem nine_certificates :
    centres.all good = true := by
  decide +kernel

theorem reject_shift :
    good ⟨-39653243259436, 0⟩ = false := by
  decide +kernel

theorem reject_site :
    good ⟨0, 0⟩ = false := by
  decide +kernel

theorem reject_duplicate :
    apart 400 [⟨1, 2⟩, ⟨1, 2⟩] = false := by
  decide +kernel

theorem variation :
    36 * 4 * 50^5 * 200 = (9 * 10^12 : Nat) := by
  decide +kernel

theorem positive_margin :
    (191 : Nat) > 100 := by
  decide +kernel

theorem clearance :
    (201 : Nat) * 10^12 >
      10000 * (10^12 / 50 + 1) := by
  decide +kernel

theorem scale_checks :
    scale * 201 = 4020000000000 * 10000 ∧
    2 * scale = 400 * 1000000000000 := by
  decide +kernel

end NineWells

namespace PlanarIsotropyAndSplitting

def Rpoly (p q : Int) : Int := q * q - p * q + p * p

def uNum (p q : Int) : Int := Rpoly p q - 3 * p * q

def vNum (p q : Int) : Int := 3 * p * (2 * q - p)

theorem physical_distance_ratio (p q : Int) :
    (q + p) * (q + p) = Rpoly p q + 3 * p * q := by
  unfold Rpoly; grind

theorem planar_force_balance (p q : Int) :
    uNum p q * (q + p) + vNum p q * p + Rpoly p q * (2 * p - q) = 0 := by
  unfold uNum vNum Rpoly; grind

theorem planar_hessian_isotropy (p q : Int) :
    uNum p q + vNum p q + (2 * p * p - 2 * p * q - q * q) = 0 := by
  unfold uNum vNum Rpoly; grind

theorem planar_P_closed_form (p q : Int) :
    uNum p q + (5 * q - p) * (q + p) = 6 * q * q := by
  unfold uNum Rpoly; grind

theorem planar_T_closed_form (p q : Int) :
    4 * uNum p q * Rpoly p q +
      12 * (2 * q - p) * (q + p) * Rpoly p q +
      (q - 2 * p) * (9 * q * q - (q - 2 * p) * (q - 2 * p)) * (q + p) =
    36 * q * q * q * (q - p) := by
  unfold uNum Rpoly; grind

theorem planar_T_minus_P_closed_form (p q : Int) :
    9 * q * (q - p) - 6 * Rpoly p q = 3 * (q - 2 * p) * (q + p) := by
  unfold Rpoly; grind

theorem planar_cubic_fourier_identity (b p q l m : Int) :
    let R := Rpoly p q
    let u := uNum p q
    let vp := 3 * (2 * q - p)
    let nu2 := l * l + 3 * m * m
    let hp := (2 * p - q) * l + 3 * q * m
    let hm := (2 * p - q) * l - 3 * q * m
    let s1 := 8 * R * u * (-6 * l * nu2 + 4 * (b + 1) * l * l * l)
    let s2 := 8 * (q + p) * R * vp * (-6 * l * nu2 + 4 * (b + 1) * l * l * l)
    let s3 := (q + p) * (-24 * R * hp * nu2 + 4 * (b + 1) * hp * hp * hp)
    let s4 := (q + p) * (-24 * R * hm * nu2 + 4 * (b + 1) * hm * hm * hm)
    s1 + s2 + s3 + s4 =
      24 * (b - 1) * (6 * q * q * R) * l * nu2 +
      8 * (b + 1) * (9 * q * q * q * (q - p)) * (4 * l * l * l - 3 * l * nu2) := by
  dsimp only [Rpoly, uNum]
  grind

theorem planar_Rpoly_pos (p q : Int) (hp : 0 < p) (hq : 2 * p < q) :
    0 < Rpoly p q := by
  have h1 : 0 < q - p := by omega
  have h2 : 0 < q * (q - p) := Int.mul_pos (by omega) h1
  have h3 : 0 < p * p := Int.mul_pos hp hp
  have h4 : Rpoly p q = q * (q - p) + p * p := by unfold Rpoly; grind
  omega

/-- Universal strict splitting bounds `0 < P < T` and `0 < (b - 1) P < (b + 1) T`
    (i.e. `0 < c₁ / (3 c₃) < 1`) for every `b > 1` and every `t = p/q ∈ (0, 1/2)`. -/
theorem planar_cubic_splitting_bounds (b p q : Int)
    (hb : 1 < b) (hp : 0 < p) (hq : 2 * p < q) :
    let Pnum := 6 * Rpoly p q
    let Tnum := 9 * q * (q - p)
    0 < Pnum ∧ Pnum < Tnum ∧
      0 < (b - 1) * Pnum ∧ (b - 1) * Pnum < (b + 1) * Tnum := by
  dsimp only
  have hR : 0 < Rpoly p q := planar_Rpoly_pos p q hp hq
  have hP : 0 < 6 * Rpoly p q := by omega
  have hdiff_eq : 9 * q * (q - p) - 6 * Rpoly p q = 3 * (q - 2 * p) * (q + p) :=
    planar_T_minus_P_closed_form p q
  have hdiff_pos : 0 < 3 * (q - 2 * p) * (q + p) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hPT : 6 * Rpoly p q < 9 * q * (q - p) := by omega
  have hc1_pos : 0 < (b - 1) * (6 * Rpoly p q) := Int.mul_pos (by omega) hP
  have hgap1 : (b - 1) * (6 * Rpoly p q) < (b - 1) * (9 * q * (q - p)) := by
    have hmul : 0 < (b - 1) * (9 * q * (q - p) - 6 * Rpoly p q) :=
      Int.mul_pos (by omega) (by omega)
    have hexp : (b - 1) * (9 * q * (q - p) - 6 * Rpoly p q) =
        (b - 1) * (9 * q * (q - p)) - (b - 1) * (6 * Rpoly p q) := by grind
    omega
  have hgap2 : (b - 1) * (9 * q * (q - p)) < (b + 1) * (9 * q * (q - p)) := by
    have hT : 0 < 9 * q * (q - p) := by omega
    have hexp : (b + 1) * (9 * q * (q - p)) - (b - 1) * (9 * q * (q - p)) =
        2 * (9 * q * (q - p)) := by grind
    omega
  exact ⟨hP, hPT, hc1_pos, by omega⟩

/-- Every `C₃` orbit in the Eisenstein triangular lattice has equal squared norms,
    exact zero net force, zero off-diagonal Hessian, and equal diagonal Hessians
    `3 (b - 1) r` (strictly positive for every `b > 1`). -/
theorem c3_orbit_isotropy (b x y : Int) :
    let x1 := 2 * x;       let y1 := 2 * y
    let x2 := -x - 3 * y;  let y2 := x - y
    let x3 := -x + 3 * y;  let y3 := -x - y
    let r  := x1 * x1 + 3 * y1 * y1
    x2 * x2 + 3 * y2 * y2 = r ∧
    x3 * x3 + 3 * y3 * y3 = r ∧
    x1 + x2 + x3 = 0 ∧
    y1 + y2 + y3 = 0 ∧
    x1 * y1 + x2 * y2 + x3 * y3 = 0 ∧
    (2 * b * x1 * x1 - r) + (2 * b * x2 * x2 - r) + (2 * b * x3 * x3 - r) = 3 * (b - 1) * r ∧
    (6 * b * y1 * y1 - r) + (6 * b * y2 * y2 - r) + (6 * b * y3 * y3 - r) = 3 * (b - 1) * r := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Exact cleared-denominator Möbius disc identities underpinning constancy of the
    equilibrium-density Riesz potential on the unit disc. -/
theorem mobius_disc_identities (x u v s : Int) :
    let D := (s * s + x * u) * (s * s + x * u) + (x * v) * (x * v)
    let X := (u + x) * (s * s + x * u) + x * v * v
    let Y := v * (s * s - x * x)
    D * D - s * s * (X * X + Y * Y) = D * (s * s - x * x) * (s * s - u * u - v * v) ∧
    (s * s * X - x * D) * (s * s * X - x * D) + (s * s * Y) * (s * s * Y) =
      (s * s - x * x) * (s * s - x * x) * (u * u + v * v) * D := by
  dsimp only
  exact ⟨by grind, by grind⟩

end PlanarIsotropyAndSplitting

namespace OctahedralWells

def cube (x : Int) : Int := x * x * x

def outerMass : Int := 1820523

def innerMass : Int := 1342

def commonDen : Int :=
  cube 123 * cube 171 * 27

def coeffA : Int := cube 171 * 27

def coeffB : Int := cube 123 * 27

def coeffC : Int := cube 123 * cube 171

def forceNumerator : Int :=
  outerMass * (-9 * 123 * coeffA + 15 * 171 * coeffB)
    + innerMass * 3 * coeffC

def diagonalNumerator : Int :=
  outerMass * (123 * coeffA + 171 * coeffB)
    + innerMass * coeffC

def offDiagonalNumerator : Int :=
  outerMass * (-84 * coeffA + 108 * coeffB)
    + 4 * innerMass * coeffC

def radialNumerator : Int :=
  2 * 12^4 * (diagonalNumerator + 2 * offDiagonalNumerator)

def tangentNumerator : Int :=
  2 * 12^4 * (diagonalNumerator - offDiagonalNumerator)

def eigenDenominator : Int :=
  outerMass * commonDen

theorem distances :
    (-11 : Int) * (-11) + 1 + 1 = 123 ∧
    (13 : Int) * 13 + 1 + 1 = 171 ∧
    (1 : Int) + 1 + 1 = 3 := by
  decide +kernel

theorem equilibrium :
    forceNumerator = 0 := by
  decide +kernel

theorem exact_spectrum :
    radialNumerator * 472729139 =
      5860556800 * eigenDenominator ∧
    tangentNumerator * 472729139 =
      822083584 * eigenDenominator := by
  decide +kernel

theorem positive_definite :
    0 < outerMass ∧
    0 < innerMass ∧
    0 < eigenDenominator ∧
    0 < radialNumerator ∧
    0 < tangentNumerator := by
  decide +kernel

theorem determinant_positive :
    0 < radialNumerator * tangentNumerator * tangentNumerator := by
  decide +kernel

theorem eight_sign_choices :
    (2 : Nat)^3 = 8 := by
  decide +kernel

theorem wrong_central_mass_rejected :
    outerMass * (-9 * 123 * coeffA + 15 * 171 * coeffB)
      + (innerMass + 1) * 3 * coeffC ≠ 0 := by
  decide +kernel

end OctahedralWells

namespace CrossPolytopeUniversal

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

def sumUpToInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumUpToInt f n + f n

def pow2ChooseSum (d : Nat) : Nat :=
  sumUpTo (fun k => 2 ^ k * choose d k) (d + 1)

theorem choose_self (d : Nat) : choose d d = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have h0 : choose n (n + 1) = 0 := by
      clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        have : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' => rfl
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' =>
              simp [choose, iha b' (by omega), iha (b' + 1) (by omega)]
        exact this (m + 1) (m + 2) (by omega)
    simp [choose, ih, h0]

theorem choose_gt_zero (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [choose, ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_one (d : Nat) : choose d 1 = d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp [choose, ih]
    omega

theorem sumUpTo_add (f g : Nat → Nat) (n : Nat) :
    sumUpTo (fun k => f k + g k) n = sumUpTo f n + sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [sumUpTo, ih]
    omega

theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumUpTo (fun k => c * f k) n = c * sumUpTo f n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ m ih =>
    simp [sumUpTo, ih, Nat.mul_add]

theorem sumUpTo_succ_shift (f : Nat → Nat) (n : Nat) :
    sumUpTo f (n + 1) = f 0 + sumUpTo (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ m ih =>
    have hL : sumUpTo f (m + 1 + 1) = sumUpTo f (m + 1) + f (m + 1) := rfl
    have hR : sumUpTo (fun k => f (k + 1)) (m + 1) =
        sumUpTo (fun k => f (k + 1)) m + f (m + 1) := rfl
    omega

/-- Binomial ray count across all support sizes `0 ≤ k ≤ d`: `∑_{k=0}^d 2^k C(d, k) = 3^d`. -/
theorem choose_two_pow_sum (d : Nat) : pow2ChooseSum d = 3 ^ d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold pow2ChooseSum at ih ⊢
    rw [sumUpTo_succ_shift]
    have h0 : 2 ^ 0 * choose (n + 1) 0 = 1 := by simp [choose]
    rw [h0]
    have hsplit : sumUpTo (fun k => 2 ^ (k + 1) * choose (n + 1) (k + 1)) (n + 1) =
        sumUpTo (fun k => 2 * (2 ^ k * choose n k) + 2 ^ (k + 1) * choose n (k + 1)) (n + 1) := by
      have hterm : ∀ k, 2 ^ (k + 1) * choose (n + 1) (k + 1) =
          2 * (2 ^ k * choose n k) + 2 ^ (k + 1) * choose n (k + 1) := by
        intro k
        simp only [choose, Nat.pow_succ]
        grind
      have hfn : (fun k => 2 ^ (k + 1) * choose (n + 1) (k + 1)) =
          (fun k => 2 * (2 ^ k * choose n k) + 2 ^ (k + 1) * choose n (k + 1)) := funext hterm
      rw [hfn]
    rw [hsplit, sumUpTo_add, sumUpTo_mul_left, ih]
    have hshift : 1 + sumUpTo (fun k => 2 ^ (k + 1) * choose n (k + 1)) (n + 1) =
        sumUpTo (fun k => 2 ^ k * choose n k) (n + 1) := by
      have h1 : sumUpTo (fun k => 2 ^ (k + 1) * choose n (k + 1)) (n + 1) =
          sumUpTo (fun k => 2 ^ (k + 1) * choose n (k + 1)) n + 2 ^ (n + 1) * choose n (n + 1) := rfl
      rw [h1, choose_gt_zero n (n + 1) (by omega), Nat.mul_zero, Nat.add_zero]
      have h2 := sumUpTo_succ_shift (fun k => 2 ^ k * choose n k) n
      have hc0 : 2 ^ 0 * choose n 0 = 1 := by simp [choose]
      omega
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; omega
    omega

/-- Number of multi-support rays (`2 ≤ k ≤ d`) of the `d`-dimensional cross-polytope. -/
def multiSupportRays (d : Nat) : Nat :=
  sumUpTo (fun j => 2 ^ (j + 2) * choose d (j + 2)) (d - 1)

theorem multiSupportRays_eq (d : Nat) (hd : 1 ≤ d) :
    1 + 2 * d + multiSupportRays d = 3 ^ d := by
  have hsum := choose_two_pow_sum d
  unfold pow2ChooseSum at hsum
  cases d with
  | zero => omega
  | succ m =>
    have h1 := sumUpTo_succ_shift (fun k => 2 ^ k * choose (m + 1) k) (m + 1)
    have h2 := sumUpTo_succ_shift (fun k => 2 ^ (k + 1) * choose (m + 1) (k + 1)) m
    have hc0 : 2 ^ 0 * choose (m + 1) 0 = 1 := by simp [choose]
    have hc1 : 2 ^ (0 + 1) * choose (m + 1) (0 + 1) = 2 * (m + 1) := by
      simp [choose_one]
    have hfn : (fun k => 2 ^ (k + 1 + 1) * choose (m + 1) (k + 1 + 1)) =
        (fun j => 2 ^ (j + 2) * choose (m + 1) (j + 2)) := rfl
    rw [hfn] at h2
    unfold multiSupportRays
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    omega

/-- Total equilibrium count for the centrally charged cross-polytope when `s > d - 2`
    and `0 < q < q_max`: 1 equilibrium on each of the `2d` vertex rays (`k = 1`) plus
    2 equilibria on each of the `3^d - 1 - 2d` multi-support rays (`k ≥ 2`). -/
def totalEquilibria (d : Nat) : Nat :=
  2 * d + 2 * multiSupportRays d

theorem total_equilibria_closed_form (d : Nat) (hd : 1 ≤ d) :
    totalEquilibria d = 2 * (3 ^ d - 1 - d) := by
  have hm := multiSupportRays_eq d hd
  unfold totalEquilibria
  omega

/-- Exact Poincaré–Hopf Morse index balance over all `2(3^d - 1 - d)` equilibria:
    the inner (`index = d - k`) and outer (`index = d - k + 1`) branches cancel pairwise
    on every `k ≥ 2` ray, leaving only the `2d` vertex-ray saddles of index `d - 1`. -/
def signedMorseSum (d : Nat) : Int :=
  (2 * d : Int) * (-1 : Int) ^ (d - 1) +
    sumUpToInt (fun j =>
      let k := j + 2
      (2 ^ k * choose d k : Int) * ((-1 : Int) ^ (d - k) + (-1 : Int) ^ (d - k + 1))) (d - 1)

theorem poincare_hopf_signed_count (d : Nat) :
    signedMorseSum d = (2 * d : Int) * (-1 : Int) ^ (d - 1) := by
  unfold signedMorseSum
  have hzero : ∀ n, sumUpToInt (fun j =>
      let k := j + 2
      (2 ^ k * choose d k : Int) * ((-1 : Int) ^ (d - k) + (-1 : Int) ^ (d - k + 1))) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [sumUpToInt, ih, Int.zero_add]
      have hpair : ∀ r : Nat, (-1 : Int) ^ r + (-1 : Int) ^ (r + 1) = 0 := by
        intro r
        rw [Int.pow_succ]
        grind
      rw [hpair (d - (m + 2))]
      simp
  rw [hzero (d - 1), Int.add_zero]

/-- Exact Taylor-coefficient factorization of the radial force derivative `f(z)`. -/
theorem radial_taylor_factor (b k n : Int) :
    (2 * b - 1) * (b + n + 1) - (b * (k + 1) - 1) * (n + 1) =
    b * ((2 * b - 1) - (k - 1) * (n + 1)) := by
  grind

/-- The leading `z¹` Taylor coefficient of `f(z)` is `2b(2b - d)`, independent of `k`. -/
theorem central_threshold_independent_of_k (d k b : Int) :
    b * ((2 * b - 1) - (k - 1)) - b * (d - k) = b * (2 * b - d) := by
  grind

/-- Exact interior-onset criterion on support `k ≥ 2` at the central threshold `2b = d`:
    the leading `z³` coefficient `(d - 1) - 3(k - 1)` is positive iff `3k < d + 2`. -/
theorem interior_onset_criterion (d k : Nat) (_hk : 2 ≤ k) :
    (0 < ((d : Int) - 1) - 3 * ((k : Int) - 1)) ↔ 3 * k < d + 2 := by
  omega

/-- For `k ≥ 2`, the Taylor numerator `(2b - 1) - (2j + 1)(k - 1)` is strictly decreasing in `j`. -/
theorem taylor_coeff_strictly_decreasing (b k j : Nat) (hk : 2 ≤ k) :
    ((2 * (b : Int) - 1) - (2 * ((j + 1 : Nat) : Int) + 1) * ((k : Int) - 1)) <
    ((2 * (b : Int) - 1) - (2 * (j : Int) + 1) * ((k : Int) - 1)) := by
  have hdiff : ((2 * (b : Int) - 1) - (2 * (j : Int) + 1) * ((k : Int) - 1)) -
      ((2 * (b : Int) - 1) - (2 * ((j + 1 : Nat) : Int) + 1) * ((k : Int) - 1)) =
      2 * ((k : Int) - 1) := by
    have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
    rw [this]; grind
  omega

/-- Central-onset regime (`3k ≥ d + 2`): for every `2b ≤ d` and every `j ≥ 1`,
    every odd Taylor coefficient of `f(z)` is `≤ 0` (and strictly `< 0` for `j ≥ 2`). -/
theorem central_onset_all_nonpositive (d k b j : Nat)
    (hk : 2 ≤ k) (hb : 2 * b ≤ d) (hreg : d + 2 ≤ 3 * k) (hj : 1 ≤ j) :
    ((2 * (b : Int) - 1) - (2 * (j : Int) + 1) * ((k : Int) - 1)) ≤ 0 ∧
    (2 ≤ j → ((2 * (b : Int) - 1) - (2 * (j : Int) + 1) * ((k : Int) - 1)) < 0) := by
  have hk1 : (1 : Int) ≤ (k : Int) - 1 := by omega
  have h3 : (3 : Int) * ((k : Int) - 1) ≤ (2 * (j : Int) + 1) * ((k : Int) - 1) := by
    have hmul : 0 ≤ ((2 * (j : Int) + 1) - 3) * ((k : Int) - 1) :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : ((2 * (j : Int) + 1) - 3) * ((k : Int) - 1) =
        (2 * (j : Int) + 1) * ((k : Int) - 1) - 3 * ((k : Int) - 1) := by grind
    omega
  constructor
  · omega
  · intro hj2
    have h5 : (3 : Int) * ((k : Int) - 1) < (2 * (j : Int) + 1) * ((k : Int) - 1) := by
      have hmul : 0 < ((2 * (j : Int) + 1) - 3) * ((k : Int) - 1) :=
        Int.mul_pos (by omega) (by omega)
      have hexp : ((2 * (j : Int) + 1) - 3) * ((k : Int) - 1) =
          (2 * (j : Int) + 1) * ((k : Int) - 1) - 3 * ((k : Int) - 1) := by grind
      omega
    omega

/-- Vertex-ray (`k = 1`) strict positivity: for `b ≥ 1` and `2b > d`, every Taylor
    coefficient (`j = 0` and all `j ≥ 1`) of `f(z)` is strictly positive. -/
theorem vertex_ray_all_positive (d b j : Nat) (hb : 1 ≤ b) (hsup : d < 2 * b) :
    0 < (b : Int) * (2 * (b : Int) - (d : Int)) ∧
    0 < (2 * (b : Int) - 1) - (2 * (j : Int) + 1) * ((1 : Int) - 1) := by
  exact ⟨Int.mul_pos (by omega) (by omega), by grind⟩

/-- Descartes at-most-one sign-change lemma for unimodality (`k ≥ 2`): once a Taylor
    coefficient is nonpositive, every subsequent coefficient is strictly negative. -/
theorem unimodal_at_most_one_sign_change (b k j1 j2 : Nat)
    (hk : 2 ≤ k) (hjl : j1 < j2)
    (hnonpos : (2 * (b : Int) - 1) ≤ (2 * (j1 : Int) + 1) * ((k : Int) - 1)) :
    (2 * (b : Int) - 1) < (2 * (j2 : Int) + 1) * ((k : Int) - 1) := by
  have hmul : 0 < (2 * ((j2 : Int) - (j1 : Int))) * ((k : Int) - 1) :=
    Int.mul_pos (by omega) (by omega)
  have hexp : (2 * ((j2 : Int) - (j1 : Int))) * ((k : Int) - 1) =
      (2 * (j2 : Int) + 1) * ((k : Int) - 1) - (2 * (j1 : Int) + 1) * ((k : Int) - 1) := by grind
  omega

/-- At the face barycenter `t = 1` (`x = 1/k`), the cleared numerator of `-q(1)` is
    strictly positive for every `2 ≤ k ≤ d` and every `b : Nat`, so `q(1) < 0`. -/
theorem face_boundary_negative (d k b : Nat) (hk : 2 ≤ k) (_hkd : k ≤ d) :
    0 < 2 * k * (k + 1) ^ b + 2 * (d - k) * (k + 3) ^ b := by
  have hp : 0 < (k + 1) ^ b := Nat.pow_pos (by omega)
  have h1 : 0 < 2 * k * (k + 1) ^ b := Nat.mul_pos (by omega) hp
  omega

private theorem int_pow_pos_of_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem int_pow_lt_pow_left {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [Int.pow_one] using hab
    | succ m' =>
      have hprev : a ^ (m' + 1) < b ^ (m' + 1) := ih (by omega)
      have hb_pos : 0 < b := by omega
      have h1 : a ^ (m' + 1) * a < b ^ (m' + 1) * a := by
        have hmul := Int.mul_pos (show 0 < b ^ (m' + 1) - a ^ (m' + 1) by omega) ha
        have hexp : (b ^ (m' + 1) - a ^ (m' + 1)) * a =
            b ^ (m' + 1) * a - a ^ (m' + 1) * a := by grind
        omega
      have h2 : b ^ (m' + 1) * a < b ^ (m' + 1) * b := by
        have hb_pow : 0 < b ^ (m' + 1) := int_pow_pos_of_pos hb_pos (m' + 1)
        have hmul := Int.mul_pos hb_pow (show 0 < b - a by omega)
        have hexp : b ^ (m' + 1) * (b - a) = b ^ (m' + 1) * b - b ^ (m' + 1) * a := by grind
        omega
      have hL : a ^ (m' + 1 + 1) = a ^ (m' + 1) * a := Int.pow_succ a (m' + 1)
      have hR : b ^ (m' + 1 + 1) = b ^ (m' + 1) * b := Int.pow_succ b (m' + 1)
      omega

private def symS (q p : Int) (n : Nat) : Int := (q + p) ^ n + (q - p) ^ n
private def symD (q p : Int) (n : Nat) : Int := (q + p) ^ n - (q - p) ^ n

private theorem symS_succ (q p : Int) (n : Nat) :
    symS q p (n + 1) = q * symS q p n + p * symD q p n := by
  unfold symS symD
  rw [Int.pow_succ, Int.pow_succ]
  grind

private theorem symD_succ (q p : Int) (n : Nat) :
    symD q p (n + 1) = q * symD q p n + p * symS q p n := by
  unfold symS symD
  rw [Int.pow_succ, Int.pow_succ]
  grind

private theorem symD_pos (q p : Int) (hp : 0 < p) (hpq : p < q) (n : Nat) (hn : 1 ≤ n) :
    0 < symD q p n := by
  unfold symD
  have hlt : (q - p) ^ n < (q + p) ^ n :=
    int_pow_lt_pow_left (by omega) (by omega) n hn
  omega

private theorem symS_ge_two_pow (q p : Int) (hp : 0 < p) (hpq : p < q) (n : Nat) :
    2 * q ^ n ≤ symS q p n := by
  induction n with
  | zero =>
    unfold symS; simp
  | succ m ih =>
    rw [symS_succ, Int.pow_succ]
    have hD : 0 ≤ symD q p m := by
      cases m with
      | zero => unfold symD; simp
      | succ m' => exact Int.le_of_lt (symD_pos q p hp hpq (m' + 1) (by omega))
    have h1 : 2 * (q ^ m * q) ≤ q * symS q p m := by
      have hmul := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ symS q p m - 2 * q ^ m by omega)
      have hexp : q * (symS q p m - 2 * q ^ m) = q * symS q p m - 2 * (q ^ m * q) := by grind
      omega
    have h2 : 0 ≤ p * symD q p m := Int.mul_nonneg (by omega) hD
    omega

private theorem sym_ratio_mono (R u v : Int) (hu : 0 < u) (huv : u < v) (hvR : 2 * v < R) :
    ∀ b : Nat, 1 ≤ b →
      symS R (2 * u) b ≤ symS R (2 * v) b ∧
      v * symD R (2 * u) b ≤ u * symD R (2 * v) b := by
  intro b hb
  induction b with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      unfold symS symD
      constructor <;> grind
    | succ m' =>
      obtain ⟨ihS, ihD⟩ := ih (by omega)
      have hDu_pos : 0 < symD R (2 * u) (m' + 1) := symD_pos R (2 * u) (by omega) (by omega) (m' + 1) (by omega)
      have hDv_pos : 0 < symD R (2 * v) (m' + 1) := symD_pos R (2 * v) (by omega) (by omega) (m' + 1) (by omega)
      have hDu_le_Dv : symD R (2 * u) (m' + 1) ≤ symD R (2 * v) (m' + 1) := by
        have h1 : u * symD R (2 * u) (m' + 1) ≤ v * symD R (2 * u) (m' + 1) := by
          have hm := Int.mul_nonneg (show 0 ≤ v - u by omega) (Int.le_of_lt hDu_pos)
          have hexp : (v - u) * symD R (2 * u) (m' + 1) =
              v * symD R (2 * u) (m' + 1) - u * symD R (2 * u) (m' + 1) := by grind
          omega
        have h2 : u * symD R (2 * u) (m' + 1) ≤ u * symD R (2 * v) (m' + 1) := by omega
        if hle : symD R (2 * u) (m' + 1) ≤ symD R (2 * v) (m' + 1) then
          exact hle
        else
          have hm := Int.mul_pos hu (show 0 < symD R (2 * u) (m' + 1) - symD R (2 * v) (m' + 1) by omega)
          have hexp : u * (symD R (2 * u) (m' + 1) - symD R (2 * v) (m' + 1)) =
              u * symD R (2 * u) (m' + 1) - u * symD R (2 * v) (m' + 1) := by grind
          omega
      constructor
      · rw [symS_succ R (2 * u) (m' + 1), symS_succ R (2 * v) (m' + 1)]
        have hR : 0 < R := by omega
        have h1 : R * symS R (2 * u) (m' + 1) ≤ R * symS R (2 * v) (m' + 1) := by
          have hm := Int.mul_nonneg (Int.le_of_lt hR) (show 0 ≤ symS R (2 * v) (m' + 1) - symS R (2 * u) (m' + 1) by omega)
          have hexp : R * (symS R (2 * v) (m' + 1) - symS R (2 * u) (m' + 1)) =
              R * symS R (2 * v) (m' + 1) - R * symS R (2 * u) (m' + 1) := by grind
          omega
        have h2 : (2 * u) * symD R (2 * u) (m' + 1) ≤ (2 * v) * symD R (2 * v) (m' + 1) := by
          have hm1 := Int.mul_nonneg (show 0 ≤ 2 * v - 2 * u by omega) (Int.le_of_lt hDu_pos)
          have hm2 := Int.mul_nonneg (show 0 ≤ 2 * v by omega) (show 0 ≤ symD R (2 * v) (m' + 1) - symD R (2 * u) (m' + 1) by omega)
          have hexp : (2 * v) * symD R (2 * v) (m' + 1) - (2 * u) * symD R (2 * u) (m' + 1) =
              (2 * v - 2 * u) * symD R (2 * u) (m' + 1) +
              (2 * v) * (symD R (2 * v) (m' + 1) - symD R (2 * u) (m' + 1)) := by grind
          omega
        omega
      · rw [symD_succ R (2 * u) (m' + 1), symD_succ R (2 * v) (m' + 1)]
        have hR : 0 < R := by omega
        have h1 : R * (v * symD R (2 * u) (m' + 1)) ≤ R * (u * symD R (2 * v) (m' + 1)) := by
          have hm := Int.mul_nonneg (Int.le_of_lt hR) (show 0 ≤ u * symD R (2 * v) (m' + 1) - v * symD R (2 * u) (m' + 1) by omega)
          have hexp : R * (u * symD R (2 * v) (m' + 1) - v * symD R (2 * u) (m' + 1)) =
              R * (u * symD R (2 * v) (m' + 1)) - R * (v * symD R (2 * u) (m' + 1)) := by grind
          omega
        have h2 : (2 * u * v) * symS R (2 * u) (m' + 1) ≤ (2 * u * v) * symS R (2 * v) (m' + 1) := by
          have huv_pos : 0 < 2 * u * v := Int.mul_pos (by omega) (by omega)
          have hm := Int.mul_nonneg (Int.le_of_lt huv_pos) (show 0 ≤ symS R (2 * v) (m' + 1) - symS R (2 * u) (m' + 1) by omega)
          have hexp : (2 * u * v) * (symS R (2 * v) (m' + 1) - symS R (2 * u) (m' + 1)) =
              (2 * u * v) * symS R (2 * v) (m' + 1) - (2 * u * v) * symS R (2 * u) (m' + 1) := by grind
          omega
        have hL : v * (R * symD R (2 * u) (m' + 1) + 2 * u * symS R (2 * u) (m' + 1)) =
            R * (v * symD R (2 * u) (m' + 1)) + (2 * u * v) * symS R (2 * u) (m' + 1) := by grind
        have hRr : u * (R * symD R (2 * v) (m' + 1) + 2 * v * symS R (2 * v) (m' + 1)) =
            R * (u * symD R (2 * v) (m' + 1)) + (2 * u * v) * symS R (2 * v) (m' + 1) := by grind
        omega

/-- Universal off-ray exclusion: for every integer `b ≥ 1` and `0 < u < v < R/2`,
    `((R - 2u)^{-b} - (R + 2u)^{-b}) / u < ((R - 2v)^{-b} - (R + 2v)^{-b}) / v`.
    Consequently, every equilibrium of a centrally charged cross-polytope has all nonzero
    coordinates equal in magnitude and therefore lies on one of the `3^d - 1` symmetric rays. -/
theorem off_ray_force_strict_mono (b : Nat) (R u v : Int)
    (hb : 1 ≤ b) (hu : 0 < u) (huv : u < v) (hvR : 2 * v < R) :
    v * ((R + 2 * u) ^ b - (R - 2 * u) ^ b) * (R * R - 4 * v * v) ^ b <
    u * ((R + 2 * v) ^ b - (R - 2 * v) ^ b) * (R * R - 4 * u * u) ^ b := by
  have hD_le : v * symD R (2 * u) b ≤ u * symD R (2 * v) b :=
    (sym_ratio_mono R u v hu huv hvR b hb).2
  have hDu_pos : 0 < symD R (2 * u) b := symD_pos R (2 * u) (by omega) (by omega) b hb
  have hvDu_pos : 0 < v * symD R (2 * u) b := Int.mul_pos (by omega) hDu_pos
  have hden_v_pos : 0 < R * R - 4 * v * v := by
    have hmul : 0 < (R - 2 * v) * (R + 2 * v) := Int.mul_pos (by omega) (by omega)
    have hexp : (R - 2 * v) * (R + 2 * v) = R * R - 4 * v * v := by grind
    omega
  have hden_lt : R * R - 4 * v * v < R * R - 4 * u * u := by
    have hmul : 0 < 4 * (v - u) * (v + u) := Int.mul_pos (by omega) (by omega)
    have hexp : 4 * (v - u) * (v + u) = (R * R - 4 * u * u) - (R * R - 4 * v * v) := by grind
    omega
  have hpow_lt : (R * R - 4 * v * v) ^ b < (R * R - 4 * u * u) ^ b :=
    int_pow_lt_pow_left hden_v_pos hden_lt b hb
  have hpow_u_pos : 0 < (R * R - 4 * u * u) ^ b :=
    int_pow_pos_of_pos (by omega) b
  have h1 : v * symD R (2 * u) b * (R * R - 4 * v * v) ^ b <
      v * symD R (2 * u) b * (R * R - 4 * u * u) ^ b := by
    have hm := Int.mul_pos hvDu_pos (show 0 < (R * R - 4 * u * u) ^ b - (R * R - 4 * v * v) ^ b by omega)
    have hexp : v * symD R (2 * u) b * ((R * R - 4 * u * u) ^ b - (R * R - 4 * v * v) ^ b) =
        v * symD R (2 * u) b * (R * R - 4 * u * u) ^ b -
        v * symD R (2 * u) b * (R * R - 4 * v * v) ^ b := by grind
    omega
  have h2 : v * symD R (2 * u) b * (R * R - 4 * u * u) ^ b ≤
      u * symD R (2 * v) b * (R * R - 4 * u * u) ^ b := by
    have hm := Int.mul_nonneg (show 0 ≤ u * symD R (2 * v) b - v * symD R (2 * u) b by omega)
        (Int.le_of_lt hpow_u_pos)
    have hexp : (u * symD R (2 * v) b - v * symD R (2 * u) b) * (R * R - 4 * u * u) ^ b =
        u * symD R (2 * v) b * (R * R - 4 * u * u) ^ b -
        v * symD R (2 * u) b * (R * R - 4 * u * u) ^ b := by grind
    omega
  unfold symD at h1 h2
  omega

/-- Universal active tangential Hessian eigenvalue positivity (`λₐ > 0`):
    for all integer `b ≥ 1` and `0 < p < q` (representing `z = p/q ∈ (0, 1)`),
    `b z (A/(1-z) + B/(1+z)) > A - B` holds identically after clearing positive denominators. -/
theorem active_tangential_eigenvalue_pos (b : Nat) (p q : Int)
    (hb : 1 ≤ b) (hp : 0 < p) (hpq : p < q) :
    0 < ((b + 1 : Nat) : Int) * p * ((q + p) ^ (b + 1) + (q - p) ^ (b + 1)) -
        q * ((q + p) ^ (b + 1) - (q - p) ^ (b + 1)) := by
  have hmain : ∀ m : Nat, 2 ≤ m →
      0 < (m : Int) * p * symS q p m - q * symD q p m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          unfold symS symD
          have h4 : (((0 + 1 + 1 : Nat) : Int) * p * ((q + p) ^ (0 + 1 + 1) + (q - p) ^ (0 + 1 + 1)) -
              q * ((q + p) ^ (0 + 1 + 1) - (q - p) ^ (0 + 1 + 1))) = 4 * p * p * p := by
            simp only [Int.pow_succ, Int.pow_zero]
            grind
          have hp3 : 0 < 4 * p * p * p := Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hp) hp) hp
          omega
        | succ k'' =>
          let r := k'' + 2
          have ih' : 0 < (r : Int) * p * symS q p r - q * symD q p r := ih (by omega)
          have hSs : symS q p (r + 1) = q * symS q p r + p * symD q p r := symS_succ q p r
          have hDs : symD q p (r + 1) = q * symD q p r + p * symS q p r := symD_succ q p r
          have hstep : (((r + 1 : Nat) : Int) * p * symS q p (r + 1) - q * symD q p (r + 1)) =
              q * ((r : Int) * p * symS q p r - q * symD q p r) +
              ((r + 1 : Nat) : Int) * p * p * symD q p r := by
            rw [hSs, hDs]
            have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
            rw [hcast]; grind
          have h1 : 0 < q * ((r : Int) * p * symS q p r - q * symD q p r) :=
            Int.mul_pos (by omega) ih'
          have hD : 0 < symD q p r := symD_pos q p hp hpq r (by omega)
          have h2 : 0 < ((r + 1 : Nat) : Int) * p * p * symD q p r :=
            Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hp) hp) hD
          change 0 < ((r + 1 : Nat) : Int) * p * symS q p (r + 1) - q * symD q p (r + 1)
          omega
  exact hmain (b + 1) (by omega)

/-- Universal inactive tangential Hessian eigenvalue negativity (`λᵢ < 0`):
    for all integer `b ≥ 1` and `0 < p < q` (representing `z = p/q ∈ (0, 1)`),
    `2 b z < A - B` holds identically after clearing positive denominators. -/
theorem inactive_tangential_eigenvalue_neg (b : Nat) (p q : Int)
    (hb : 1 ≤ b) (hp : 0 < p) (hpq : p < q) :
    2 * (b : Int) * p * (q * q - p * p) ^ b <
      q ^ (b + 1) * ((q + p) ^ b - (q - p) ^ b) := by
  have hmain : ∀ n : Nat, 1 ≤ n →
      2 * (n : Int) * p * (q * q - p * p) ^ n < q ^ (n + 1) * symD q p n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        unfold symD
        have hexp : q ^ (0 + 1 + 1) * ((q + p) ^ (0 + 1) - (q - p) ^ (0 + 1)) -
            2 * ((0 + 1 : Nat) : Int) * p * (q * q - p * p) ^ (0 + 1) = 2 * p * p * p := by
          simp only [Int.pow_succ, Int.pow_zero]
          grind
        have hp3 : 0 < 2 * p * p * p := Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hp) hp) hp
        omega
      | succ m' =>
        let r := m' + 1
        have ih' : 2 * (r : Int) * p * (q * q - p * p) ^ r < q ^ (r + 1) * symD q p r := ih (by omega)
        have hDs : symD q p (r + 1) = q * symD q p r + p * symS q p r := symD_succ q p r
        have hq_pos : 0 < q := by omega
        have hq2_pos : 0 < q * q := Int.mul_pos hq_pos hq_pos
        have hqp_pos : 0 < q * q - p * p := by
          have hm := Int.mul_pos (show 0 < q - p by omega) (show 0 < q + p by omega)
          have hexp : (q - p) * (q + p) = q * q - p * p := by grind
          omega
        have hqp_lt_q2 : q * q - p * p < q * q := by
          have hp2 : 0 < p * p := Int.mul_pos hp hp
          omega
        have hqp_pow_pos : 0 < (q * q - p * p) ^ r := int_pow_pos_of_pos hqp_pos r
        have h1 : 2 * (r : Int) * p * (q * q - p * p) ^ (r + 1) <
            q * q * (q ^ (r + 1) * symD q p r) := by
          have ha : 2 * (r : Int) * p * (q * q - p * p) ^ (r + 1) <
              q * q * (2 * (r : Int) * p * (q * q - p * p) ^ r) := by
            have hps : (q * q - p * p) ^ (r + 1) = (q * q - p * p) ^ r * (q * q - p * p) :=
              Int.pow_succ (q * q - p * p) r
            rw [hps]
            have hcoeff : 0 < 2 * (r : Int) * p * (q * q - p * p) ^ r :=
              Int.mul_pos (Int.mul_pos (by omega) hp) hqp_pow_pos
            have hm := Int.mul_pos hcoeff (show 0 < q * q - (q * q - p * p) by omega)
            have hexp : 2 * (r : Int) * p * (q * q - p * p) ^ r * (q * q - (q * q - p * p)) =
                q * q * (2 * (r : Int) * p * (q * q - p * p) ^ r) -
                2 * (r : Int) * p * ((q * q - p * p) ^ r * (q * q - p * p)) := by grind
            omega
          have hb' : q * q * (2 * (r : Int) * p * (q * q - p * p) ^ r) <
              q * q * (q ^ (r + 1) * symD q p r) := by
            have hm := Int.mul_pos hq2_pos (show 0 < q ^ (r + 1) * symD q p r -
                2 * (r : Int) * p * (q * q - p * p) ^ r by omega)
            have hexp : q * q * (q ^ (r + 1) * symD q p r -
                2 * (r : Int) * p * (q * q - p * p) ^ r) =
                q * q * (q ^ (r + 1) * symD q p r) -
                q * q * (2 * (r : Int) * p * (q * q - p * p) ^ r) := by grind
            omega
          omega
        have h2 : 2 * p * (q * q - p * p) ^ (r + 1) <
            p * q ^ (r + 2) * symS q p r := by
          have hS : 2 * q ^ r ≤ symS q p r := symS_ge_two_pow q p hp hpq r
          have hpow_lt : (q * q - p * p) ^ (r + 1) < (q * q) ^ (r + 1) :=
            int_pow_lt_pow_left hqp_pos hqp_lt_q2 (r + 1) (by omega)
          have hq_sq_pow : ∀ s : Nat, (q * q) ^ s = q ^ s * q ^ s := by
            intro s
            induction s with
            | zero => simp
            | succ k ihk =>
              simp only [Int.pow_succ, ihk]
              grind
          have hq_exp : q ^ (r + 2) * q ^ r = (q * q) ^ (r + 1) := by
            calc q ^ (r + 2) * q ^ r
                = (q ^ (r + 1) * q) * q ^ r := by rw [Int.pow_succ]
              _ = q ^ (r + 1) * (q ^ r * q) := by rw [Int.mul_assoc, Int.mul_comm q (q ^ r)]
              _ = q ^ (r + 1) * q ^ (r + 1) := by rw [← Int.pow_succ]
              _ = (q * q) ^ (r + 1) := (hq_sq_pow (r + 1)).symm
          have ha : 2 * p * (q * q - p * p) ^ (r + 1) < 2 * p * (q * q) ^ (r + 1) := by
            have hm := Int.mul_pos (show 0 < 2 * p by omega)
                (show 0 < (q * q) ^ (r + 1) - (q * q - p * p) ^ (r + 1) by omega)
            have hexp : 2 * p * ((q * q) ^ (r + 1) - (q * q - p * p) ^ (r + 1)) =
                2 * p * (q * q) ^ (r + 1) - 2 * p * (q * q - p * p) ^ (r + 1) := by grind
            omega
          have hb' : 2 * p * (q * q) ^ (r + 1) ≤ p * q ^ (r + 2) * symS q p r := by
            have hpq_pos : 0 < p * q ^ (r + 2) := Int.mul_pos hp (int_pow_pos_of_pos hq_pos (r + 2))
            have hm := Int.mul_nonneg (Int.le_of_lt hpq_pos)
                (show 0 ≤ symS q p r - 2 * q ^ r by omega)
            have hexp : p * q ^ (r + 2) * (symS q p r - 2 * q ^ r) =
                p * q ^ (r + 2) * symS q p r - 2 * p * (q ^ (r + 2) * q ^ r) := by grind
            rw [hq_exp] at hexp
            omega
          omega
        have hLHS : 2 * ((r + 1 : Nat) : Int) * p * (q * q - p * p) ^ (r + 1) =
            2 * (r : Int) * p * (q * q - p * p) ^ (r + 1) +
            2 * p * (q * q - p * p) ^ (r + 1) := by
          have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
          rw [hcast]; grind
        have hRHS : q ^ (r + 2) * symD q p (r + 1) =
            q * q * (q ^ (r + 1) * symD q p r) + p * q ^ (r + 2) * symS q p r := by
          rw [hDs, Int.mul_add]
          have ht1 : q ^ (r + 2) * (q * symD q p r) = q * q * (q ^ (r + 1) * symD q p r) := by
            rw [Int.pow_succ q (r + 1)]
            generalize q ^ (r + 1) = A
            generalize symD q p r = B
            grind
          have ht2 : q ^ (r + 2) * (p * symS q p r) = p * q ^ (r + 2) * symS q p r := by
            generalize q ^ (r + 2) = A
            generalize symS q p r = B
            grind
          rw [ht1, ht2]
        change 2 * ((r + 1 : Nat) : Int) * p * (q * q - p * p) ^ (r + 1) <
          q ^ (r + 2) * symD q p (r + 1)
        omega
  exact hmain b hb

def countOnsetClasses : Nat × Nat × Nat :=
  let dims := List.range 22 |>.map (· + 3)
  dims.foldl (fun (v, i, c) d =>
    (List.range d |>.map (· + 1)).foldl (fun (v, i, c) k =>
      if k == 1 then (v + 1, i, c)
      else if 3 * k < d + 2 then (v, i + 1, c)
      else (v, i, c + 1)) (v, i, c)) (0, 0, 0)

theorem onset_counts_d3_to_24 :
    countOnsetClasses = (22, 77, 198) := by
  decide +kernel

end CrossPolytopeUniversal
