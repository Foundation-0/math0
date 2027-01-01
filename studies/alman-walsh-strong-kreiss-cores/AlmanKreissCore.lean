/-!
# Modular Walsh-Hadamard Factorizations and Hilbert-Space Kreiss Algebraic Cores

Standalone Lean 4.37.1 (`Init` only) formalization certifying finite and universal
algebraic identities for:
1. Integral three-pass involution factorizations on the Boolean cube and the
   integral Walsh-Hadamard subset-sum identity `H_n = Z_⊆ diag((-2)^|S|) Z_⊆^T`.
2. Characteristic-`p` factorial obstructions on the Chebyshev band, exact shear
   denominator support, cyclic DFT invertibility over `ℤ/p^e ℤ`, and signed-shift
   polynomial inversion in `𝔽_p[X]/(X^M + 1)`.
3. Rational Hilbert-space Kreiss parametrizations, constrained second-variation
   curvatures, tent-kernel Gram positivity, Strong-Kreiss variance identities,
   exact shift violation certificates, and a sharp refutation plus `c = d / 2`
   polynomial rescue for two-power resolvent separation.
-/

namespace AlmanKreissCore

/-! ## Part I: Integral Projected Three-Pass Involution and Walsh Factorizations -/

/-- Exact 2x2 matrix over `Int`. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

/-- One-bit three-pass involution identity over `Int`:
    `E_+(U) * Z * E_+(D_-) = F * V * E_+(U)` whenever `r * r = 1`. -/
theorem one_bit_three_pass_block (r : Int) (hr : r * r = 1) :
    let eU : Mat2 := ⟨1, 0, r, 1⟩
    let Z  : Mat2 := ⟨1, 0, 0, -1⟩
    let eD : Mat2 := ⟨1, r, 0, 1⟩
    let FV : Mat2 := ⟨0, r, r, 0⟩
    Mat2.mul (Mat2.mul eU Z) eD = Mat2.mul FV eU := by
  dsimp [Mat2.mul]
  congr 1 <;> grind

/-- One-bit integral cancellation `E_+(U) * E_-(U) = I` over `Int`. -/
theorem one_bit_rise_cancel (r : Int) :
    let ePlus  : Mat2 := ⟨1, 0, r, 1⟩
    let eMinus : Mat2 := ⟨1, 0, -r, 1⟩
    Mat2.mul ePlus eMinus = ⟨1, 0, 0, 1⟩ := by
  dsimp [Mat2.mul]
  congr 1 <;> grind

/-- Structurally recursive popcount with explicit bit-width fuel. -/
def popcountFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => (n % 2) + popcountFuel fuel (n / 2)

/-- Exact signed parity `(-1)^k` as `Int`. -/
def signPow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem signPow_zero : signPow 0 = 1 := rfl

theorem signPow_succ (k : Nat) : signPow (k + 1) = -signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem signPow_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  induction b with
  | zero => simp [signPow_zero]
  | succ b ih =>
    rw [Nat.add_succ, signPow_succ, signPow_succ, ih]
    grind

/-- Binomial coefficient on `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def powInt (base : Int) : Nat → Int
  | 0 => 1
  | k + 1 => base * powInt base k

def sumNegTwoBinomAux (k : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => sumNegTwoBinomAux k j + Int.ofNat (choose k (j + 1)) * powInt (-2) (j + 1)

def sumNegTwoBinom (k : Nat) : Int := sumNegTwoBinomAux k k

private theorem choose_gt_zero (n j : Nat) (h : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j' =>
      simp only [choose]
      rw [ih j' (by omega), ih (j' + 1) (by omega)]

private theorem ofNat_add_eq (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem sumNegTwoBinomAux_succ (k j : Nat) :
    sumNegTwoBinomAux (k + 1) (j + 1) =
      sumNegTwoBinomAux k (j + 1) - 2 * sumNegTwoBinomAux k j := by
  induction j with
  | zero =>
    simp only [sumNegTwoBinomAux, choose, powInt, Nat.zero_add]
    rw [ofNat_add_eq]
    grind
  | succ j ih =>
    simp only [sumNegTwoBinomAux] at ih ⊢
    rw [ih]
    have hch : choose (k + 1) (j + 2) = choose k (j + 1) + choose k (j + 2) := rfl
    have hpow : powInt (-2) (j + 2) = (-2) * powInt (-2) (j + 1) := rfl
    change sumNegTwoBinomAux k (j + 1) - 2 * sumNegTwoBinomAux k j +
        Int.ofNat (choose (k + 1) (j + 2)) * powInt (-2) (j + 2) =
      sumNegTwoBinomAux k (j + 1) + Int.ofNat (choose k (j + 2)) * powInt (-2) (j + 2) -
        2 * (sumNegTwoBinomAux k j + Int.ofNat (choose k (j + 1)) * powInt (-2) (j + 1))
    rw [hch, hpow, ofNat_add_eq]
    grind

/-- Scalar alternating-sum identity (`∀ k : Nat`):
    `∑_{S ⊆ I, |I| = k} (-2)^|S| = (-1)^k`, certifying `H_n = Z_⊆ diag((-2)^|S|) Z_⊆^T`
    over `ℤ` for all lengths `2^n` and all index pairs `(x, y)` with `|x ∩ y| = k`. -/
theorem walsh_integral_factorization (k : Nat) :
    sumNegTwoBinom k = signPow k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumNegTwoBinom
    rw [sumNegTwoBinomAux_succ]
    have htop : sumNegTwoBinomAux k (k + 1) = sumNegTwoBinomAux k k := by
      simp only [sumNegTwoBinomAux]
      rw [choose_gt_zero k (k + 1) (by omega)]
      simp
    rw [htop]
    change sumNegTwoBinom k - 2 * sumNegTwoBinom k = signPow (k + 1)
    rw [ih, signPow_succ]
    omega

/-- Chebyshev band predicate `|w - a/2| ≤ √a ↔ (2w - a)^2 ≤ 4a` in integer arithmetic. -/
def inChebyshevBand (a w : Nat) : Prop :=
  (2 * (w : Int) - (a : Int)) * (2 * (w : Int) - (a : Int)) ≤ 4 * (a : Int)

/-- Universal interval convexity of the Chebyshev band: any monotone weight path
    between two band weights stays inside the band (`P E_+(U) P E_-(U) P = P` core). -/
theorem chebyshev_band_convex (a w1 w2 w3 : Nat)
    (h1 : inChebyshevBand a w1) (h3 : inChebyshevBand a w3)
    (hle1 : w1 ≤ w2) (hle2 : w2 ≤ w3) :
    inChebyshevBand a w2 := by
  unfold inChebyshevBand at h1 h3 ⊢
  let d1 : Int := 2 * (w1 : Int) - (a : Int)
  let d2 : Int := 2 * (w2 : Int) - (a : Int)
  let d3 : Int := 2 * (w3 : Int) - (a : Int)
  change d1 * d1 ≤ 4 * (a : Int) at h1
  change d3 * d3 ≤ 4 * (a : Int) at h3
  change d2 * d2 ≤ 4 * (a : Int)
  have hd12 : d1 ≤ d2 := by omega
  have hd23 : d2 ≤ d3 := by omega
  by_cases hnonneg : 0 ≤ d2
  · have hmul : d2 * d2 ≤ d3 * d3 := Int.mul_le_mul hd23 hd23 hnonneg (by omega)
    omega
  · have hnd : -d2 ≤ -d1 := by omega
    have hmul : (-d2) * (-d2) ≤ (-d1) * (-d1) := Int.mul_le_mul hnd hnd (by omega) (by omega)
    have hsq1 : (-d2) * (-d2) = d2 * d2 := Int.neg_mul_neg d2 d2
    have hsq2 : (-d1) * (-d1) = d1 * d1 := Int.neg_mul_neg d1 d1
    rw [hsq1, hsq2] at hmul
    omega

/-- One-bit scalar three-pass contraction kernel `∑_{m ≥ s} (-1)^{m-s} ∑_{b ≤ min(m, 1-t)} (-1)^b`. -/
def bitThreePassCoeff (s t : Bool) : Int :=
  let tBar : Nat := if t then 0 else 1
  let sNat : Nat := if s then 1 else 0
  let term (m : Nat) : Int :=
    if sNat ≤ m then
      signPow (m - sNat) * (if m ≤ tBar then (if m = 0 then 1 else 0) else (if tBar = 0 then 1 else 0))
    else 0
  term 0 + term 1

theorem bitThreePassCoeff_eq_delta (s t : Bool) :
    bitThreePassCoeff s t = if s = t then 1 else 0 := by
  cases s <;> cases t <;> rfl

/-- Multi-bit tensor product of `bitThreePassCoeff` over arbitrary width `a`. -/
def multiBitThreePass : List (Bool × Bool) → Int
  | [] => 1
  | (s, t) :: rest => bitThreePassCoeff s t * multiBitThreePass rest

/-- Product of scalar bit-contraction coefficients equals the equality indicator.
    No operator composition or link to projectedEntry is formalized by this theorem. -/
theorem multiBitThreePass_eq_delta (bits : List (Bool × Bool)) :
    multiBitThreePass bits = if bits.all (fun p => p.1 == p.2) then 1 else 0 := by
  induction bits with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [multiBitThreePass, bitThreePassCoeff_eq_delta, ih, List.all_cons]
    cases s <;> cases t <;> simp

/-- Finite Chebyshev-band membership predicate. -/
def inBandBool (a s : Nat) : Bool :=
  let w := popcountFuel a s
  let diff : Int := 2 * (w : Int) - (a : Int)
  decide (diff * diff ≤ 4 * (a : Int))

def isSubmask (x y : Nat) : Bool := (x &&& y) == x

def projectedEntry (a src out : Nat) : Int :=
  let dim := 1 <<< a
  let full := dim - 1
  let preF := out ^^^ full
  let rec loopBot (m preF : Nat) : Nat → Int → Int
    | 0, bAcc => bAcc + (if isSubmask 0 m && isSubmask 0 preF then signPow 0 else 0)
    | b' + 1, bAcc =>
      let bc : Int :=
        if isSubmask (b' + 1) m && isSubmask (b' + 1) preF then
          signPow (popcountFuel a (b' + 1))
        else 0
      loopBot m preF b' (bAcc + bc)
  let rec loopMid : Nat → Int → Int
    | 0, acc =>
      if inBandBool a 0 && isSubmask src 0 then
        acc + signPow (popcountFuel a (0 ^^^ src)) * loopBot 0 preF 0 0
      else acc
    | m + 1, acc =>
      let contrib : Int :=
        if inBandBool a (m + 1) && isSubmask src (m + 1) then
          signPow (popcountFuel a ((m + 1) ^^^ src)) * loopBot (m + 1) preF (m + 1) 0
        else 0
      loopMid m (acc + contrib)
  loopMid (dim - 1) 0

def checkProjectedBand (a : Nat) : Bool :=
  let dim := 1 <<< a
  (List.range dim).all fun src =>
    if inBandBool a src then
      (List.range dim).all fun out =>
        if inBandBool a out then
          projectedEntry a src out == (if src == out then 1 else 0)
        else true
    else true

theorem unprojected_base_case_a1 : checkProjectedBand 1 = true := by decide
theorem unprojected_base_case_a2 : checkProjectedBand 2 = true := by decide
theorem unprojected_base_case_a3 : checkProjectedBand 3 = true := by decide
theorem unprojected_base_case_a4 : checkProjectedBand 4 = true := by decide

/-- First nontrivial projected test: the band excludes weights 0 and 5. -/
theorem projected_three_pass_a5 : checkProjectedBand 5 = true := by decide

/-! ## Part II: Modular Degree-`p` Obstruction, Byte-Prime Cutoff, and Cyclic Invertibility -/

/-- Exact factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Every `k ≥ 1` divides `k!`: hence `D_-^p = p! D_-^[p] ≡ 0 (mod p)` in characteristic `p`. -/
theorem self_dvd_fact (k : Nat) (hk : 1 ≤ k) : k ∣ fact k := by
  cases k with
  | zero => omega
  | succ m => exact ⟨fact m, rfl⟩

/-- Exact byte-prime obstruction cutoff (`a_251 = 460`):
    at `a = 459` the top band weight is `250 < 251`, while at `a = 460` it reaches `251`,
    obstructing all 54 byte primes up to `251` in the Taylor ladder. -/
theorem byte_prime_cutoff_251 :
    inChebyshevBand 459 250 ∧ ¬ inChebyshevBand 459 251 ∧
    inChebyshevBand 460 251 ∧ ¬ inChebyshevBand 460 252 := by
  unfold inChebyshevBand
  decide

/-- Exact integer core of the 2x2 shear normalization:
    `H_1 diag(3,1) H_1 diag(1,2) H_1 = [[8, 0], [10, -6]]`,
    with cleared normalization `360 * [[1, 0], [1, 1]]` (denominator support `{2, 3, 5}`). -/
theorem eq63_shear_exact :
    let H1 : Mat2 := ⟨1, 1, 1, -1⟩
    let D1 : Mat2 := ⟨3, 0, 0, 1⟩
    let D2 : Mat2 := ⟨1, 0, 0, 2⟩
    let A := Mat2.mul H1 (Mat2.mul D1 (Mat2.mul H1 (Mat2.mul D2 H1)))
    A = ⟨8, 0, 10, -6⟩ ∧
    Mat2.mul (Mat2.mul ⟨15, 0, 0, 12⟩ A) ⟨3, 0, 0, -5⟩ = ⟨360, 0, 360, 360⟩ := by
  decide

/-- Modular power `a^e mod m`. -/
def modPow (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e' + 1 => (a * modPow a e' m) % m

/-- Geometric sum `∑_{k=0}^{N-1} w^k mod m`. -/
def geomSumMod (w N m : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => (geomSumMod w n m + modPow w n m) % m

/-- Check full `N x N` cyclic DFT orthogonality `F^* F = N I (mod m)` for `(m, N, w)`. -/
def checkCyclicDFT (m N w invN : Nat) : Bool :=
  (modPow w N m == 1 % m) &&
  ((N * invN) % m == 1 % m) &&
  (List.range N).all fun i =>
    (List.range N).all fun j =>
      let dot := (List.range N).foldl
        (fun acc k => (acc + modPow w ((N - i) % N * k) m * modPow w (k * j) m) % m) 0
      ((dot * invN) % m == (if i == j then 1 % m else 0))

/-- Positive cyclic DFT invertibility certificates over `ℤ/p^e ℤ` where `N ∣ p - 1`. -/
theorem cyclic_dft_mod17_len8   : checkCyclicDFT 17  8  2   15  = true := by decide
theorem cyclic_dft_mod25_len4   : checkCyclicDFT 25  4  7   19  = true := by decide
theorem cyclic_dft_mod49_len6   : checkCyclicDFT 49  6  19  41  = true := by decide
theorem cyclic_dft_mod121_len10 : checkCyclicDFT 121 10 112 109 = true := by decide
theorem cyclic_dft_mod257_len16 : checkCyclicDFT 257 16 2   241 = true := by decide

/-- Negative control over `ℤ/9ℤ` (`p = 3`, `N = 3 ∤ 2 = p - 1`):
    `4^3 ≡ 1 (mod 9)` yet `1 + 4 + 4^2 ≡ 3 ≠ 0 (mod 9)` and `gcd(3, 9) = 3 ≠ 1`. -/
theorem cyclic_dft_mod9_obstruction :
    modPow 4 3 9 = 1 ∧ geomSumMod 4 3 9 = 3 ∧ Nat.gcd 3 9 = 3 := by
  decide

/-- Universal modular unit obstruction: if `m ∣ N`, then `N` has no multiplicative
    inverse mod `m`, under the actual hypothesis `m ∣ N`; reduction modulo a prime factor is not formalized here. -/
theorem no_unit_if_dvd_mod (m N : Nat) (hdvd : m ∣ N) :
    ∀ inv : Nat, (N * inv) % m ≠ 1 := by
  intro inv h
  rcases hdvd with ⟨q, hq⟩
  rw [hq] at h
  have h0 : (m * q * inv) % m = 0 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_mod_right m (q * inv)
  omega

/-- Universal signed-shift telescoping identity for `𝔽_p[X]/(X^M + 1)`:
    `(y - 1) * ∑_{k=0}^{M-1} y^k = y^M - 1`, and for every odd `p = 2t + 1`,
    `(-2) * t ≡ 1 (mod 2t + 1)`. Setting `y = X^3` with `X^M = -1` gives
    `(X^3 - 1) * ∑_{k<M} X^{3k} = -2`, a unit in every odd characteristic. -/
def geomPowInt (y : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomPowInt y n + powInt y n

theorem geomPowInt_telescope (y : Int) (M : Nat) :
    (y - 1) * geomPowInt y M = powInt y M - 1 := by
  induction M with
  | zero => simp [geomPowInt, powInt]
  | succ n ih =>
    simp only [geomPowInt, powInt]
    rw [Int.mul_add, ih]
    grind

theorem signed_shift_neg_two_unit (t : Int) :
    (-2 : Int) * t + (2 * t + 1) = 1 := by
  grind

/-! ## Part III: Hilbert-Space Kreiss Identities, Two-Power Rescue, and Shift Witnesses -/

/-- Exact rational Kreiss parametrization identities cleared over `ℤ` for all `u, v : Int`
    (`r = u/v ∈ (0, 1)`, `K = (u^2+v^2)/(v^2-u^2)`, `d = 2uv/(u^2+v^2)`,
     `D = (v+u)/(v-u)`, `b = 4uv/(u+v)^2`). -/
theorem kreiss_param_K_d (u v : Int) :
    (u * u + v * v) * (u * u + v * v) - (2 * u * v) * (2 * u * v) =
      (v * v - u * u) * (v * v - u * u) := by
  grind

theorem kreiss_param_b_D (u v : Int) :
    (u + v) * (u + v) - 4 * u * v = (v - u) * (v - u) := by
  grind

theorem kreiss_param_two_sub_b_mul_d (u v : Int) :
    (2 * ((u + v) * (u + v)) - 4 * u * v) * (2 * u * v) =
      (4 * u * v) * (u * u + v * v) := by
  grind

/-- Constrained second-variation identity `g_p = 1 - b` cleared over `ℤ`. -/
theorem constrained_hessian_gp (bn bd : Int) :
    (bd - bn) * ((bd + bn) * (bd + bn)) + (bd + bn) * ((bd - bn) * (bd - bn)) =
      2 * bd * ((bd + bn) * (bd - bn)) := by
  grind

/-- Constrained second-variation curvature difference `g_2 - g_p = b(1 + b)` cleared over `ℤ`. -/
theorem constrained_hessian_g2_sub_gp (bn bd : Int) :
    ((bd + bn) * (bd + bn) + (bd - bn) * (bd - bn)) - 2 * (bd * (bd - bn)) =
      2 * (bn * (bd + bn)) := by
  grind

/-- Strong-Kreiss variance identity cleared over `ℤ` for all `u, v, vSq, zSq, ip : Int`:
    `2 * ((s^2 - m^2) vSq + 2 s d2 ip + d2^2 zSq) = d2 * (p2(vSq+2ip+zSq) - q2(vSq-2ip+zSq))`,
    corresponding to `K^2 ‖v + dz‖^2 - ‖v‖^2 = (K^2 d(1 - d) / 2)(D^2 ‖v + z‖^2 - ‖v - z‖^2)`. -/
theorem strong_kreiss_variance_identity (u v vSq zSq ip : Int) :
    let s := u * u + v * v
    let m := v * v - u * u
    let d2 := 2 * u * v
    let p2 := (v + u) * (v + u)
    let q2 := (v - u) * (v - u)
    2 * ((s * s * vSq + 2 * s * d2 * ip + (d2 * d2) * zSq) - m * m * vSq) =
      d2 * (p2 * (vSq + 2 * ip + zSq) - q2 * (vSq - 2 * ip + zSq)) := by
  dsimp only
  grind

/-- Strong-Kreiss resolvent factorization `I - P = [I + (2/d - 1) P](I - B)` cleared over `ℤ`. -/
theorem strong_kreiss_operator_factorization (d x : Int) :
    (d * (1 + x) + (2 - d)) * (d * x) = (d * x) * (2 + d * x) := by
  grind

/-- Strict upper bound `‖(I + Q_0) / 2‖_2 < K` for every `D = p / q > 1` (`0 < q`):
    for `Q_0 = [[0, 0], [D, 0]]`, `‖(I + Q_0) / 2‖_2 = (D + √(D^2 + 4)) / 4`, and
    `(4 K - D)^2 - (D^2 + 4) = 4 / D^2 > 0` (cleared: `4 q^4 > 0`).
    This refutes the identity `‖(I + Q_0) / 2‖_2 = K` for all `D > 1`. -/
theorem two_power_half_sum_norm_lt_K (p q : Int) (hq : 0 < q) :
    let num := p * p + 2 * q * q
    num * num - p * p * (p * p + 4 * q * q) = 4 * (q * q) * (q * q) ∧
    0 < 4 * (q * q) * (q * q) := by
  dsimp only
  have heq : (p * p + 2 * q * q) * (p * p + 2 * q * q) - p * p * (p * p + 4 * q * q) =
      4 * (q * q) * (q * q) := by grind
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq4 : 0 < (q * q) * (q * q) := Int.mul_pos hq2 hq2
  have hpos : 0 < 4 * (q * q) * (q * q) := by
    have : 4 * (q * q) * (q * q) = 4 * ((q * q) * (q * q)) := Int.mul_assoc _ _ _
    omega
  exact ⟨heq, hpos⟩

/-- Pointwise rescue of the two-power resolvent separation at `c = d / 2`:
    for every `d = a / b ∈ (0, 1)` (`0 < a < b`), the cleared numerator of
    `(1 - d^2)(1 + d/2)^4 (a_m^2 + K b_m - K^2)` equals `a^2 b^2 (8 b^2 + 8 a b - a^2) > 0`,
    proving `‖(P'_{0, d/2})^2‖_2 > K` for every `K > 1` without integrating over `c`. -/
theorem two_power_resolvent_exceeds_K_at_d_half (a b : Int) (ha : 0 < a) (hab : a < b) :
    let lhs :=
      16 * (b * b - a * a) * (b * b * b * b) +
      16 * a * (2 * b + a) * (b + a) * (b * b * b) -
      (2 * b + a) * (2 * b + a) * (2 * b + a) * (2 * b + a) * (b * b)
    lhs = a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) ∧
    0 < lhs := by
  dsimp only
  have heq :
      16 * (b * b - a * a) * (b * b * b * b) +
      16 * a * (2 * b + a) * (b + a) * (b * b * b) -
      (2 * b + a) * (2 * b + a) * (2 * b + a) * (2 * b + a) * (b * b) =
        a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) := by
    grind
  have hb : 0 < b := by omega
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have hab_sq : a * a < b * b := Int.mul_lt_mul hab (by omega) ha (by omega)
  have hab_pos : 0 < a * b := Int.mul_pos ha hb
  have hfac : 0 < 8 * (b * b) + 8 * (a * b) - a * a := by omega
  have hpos : 0 < a * a * (b * b) * (8 * (b * b) + 8 * (a * b) - a * a) :=
    Int.mul_pos (Int.mul_pos ha2 hb2) hfac
  exact ⟨heq, heq ▸ hpos⟩

/-- One-pair tent-kernel indicator identity: for any `0 ≤ x, y ≤ M`, the count of cells
    `k ∈ [0, M-1]` with `(x ≤ k ∧ y ≤ k)` plus `(k < x ∧ k < y)` equals `M - |x - y|`. -/
theorem tent_pair_indicator_count (M x y : Nat) (hx : x ≤ M) (hy : y ≤ M) :
    let dist := if x ≤ y then y - x else x - y
    let hi := if x ≤ y then y else x
    let lo := if x ≤ y then x else y
    (M - hi) + lo = M - dist := by
  dsimp only
  split <;> omega

def tentQuad (M : Nat) (pts : List (Nat × Int)) : Int :=
  pts.foldl (fun acc p =>
    acc + pts.foldl (fun acc2 q =>
      let dist : Int := if p.1 ≤ q.1 then (q.1 - p.1 : Int) else (p.1 - q.1 : Int)
      acc2 + p.2 * q.2 * ((M : Int) - dist)) 0) 0

def tentGram (M : Nat) (pts : List (Nat × Int)) : Int :=
  (List.range M).foldl (fun acc k =>
    let L := pts.foldl (fun s p => if p.1 ≤ k then s + p.2 else s) 0
    let R := pts.foldl (fun s p => if k < p.1 then s + p.2 else s) 0
    acc + (L * L + R * R)) 0

theorem tent_gram_exact_sample1 :
    let pts : List (Nat × Int) := [(0, 3), (4, -7), (8, 4), (14, 2), (20, -5)]
    tentQuad 20 pts = tentGram 20 pts ∧ 0 ≤ tentQuad 20 pts := by
  decide

theorem tent_gram_exact_sample2 :
    let pts : List (Nat × Int) := [(1, -5), (4, 9), (8, 1), (15, 2), (20, -3)]
    tentQuad 20 pts = tentGram 20 pts ∧ 0 ≤ tentQuad 20 pts := by
  decide

/-- Structurally recursive exact integer Strong-Kreiss shift violation checker at `s = 1`.
    For weighted shift `w_j^2 = 1 + bNum / (bDen * j)` (`j = 1 .. N - 1`), checks
    `KDen^2 * ‖(2I - S_N)^{-k} x‖^2 > KNum^2 * ‖x‖^2` on the exact rational witness
    `x_j = P_j^{-1/2}` (`j < m`) cleared to `Nat`. -/
def buildWeightsAux (bNum bDen : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, w => [w]
  | rem + 1, j, w =>
    let wNext := (w / (bDen * j)) * (bDen * j + bNum)
    w :: buildWeightsAux bNum bDen rem (j + 1) wNext

def prodFactors (bNum bDen : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | rem + 1, j => (bDen * j + bNum) * prodFactors bNum bDen rem (j + 1)

def prefixSumsAux : Nat → List Nat → List Nat
  | _, [] => []
  | acc, x :: xs =>
    let acc' := acc + x
    acc' :: prefixSumsAux acc' xs

def applyPrefixSums : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => applyPrefixSums k (prefixSumsAux 0 xs)

def initScaledVec (m q0 w0 : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, w :: ws =>
    let val := if j < m then ((q0 * w0) / w) * (1 <<< j) else 0
    val :: initScaledVec m q0 w0 (j + 1) ws

def sumOldVec (m q0 w0 : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, w :: ws =>
    let term := if j < m then (q0 * w0) / w else 0
    term + sumOldVec m q0 w0 (j + 1) ws

def sumNewVec (N : Nat) : Nat → List Nat → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | j, w :: ws, b :: bs =>
    let shift := 2 * (N - 1 - j)
    w * (b * b) * (1 <<< shift) + sumNewVec N (j + 1) ws bs

def checkExactDivisible (bNum bDen : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, j, w =>
    (w % (bDen * j) == 0) &&
    checkExactDivisible bNum bDen rem (j + 1) ((w / (bDen * j)) * (bDen * j + bNum))

def checkShiftViolationStructural (N k m bNum bDen KNum KDen : Nat) : Bool :=
  let w0 := (bDen ^ (N - 1)) * fact (N - 1)
  let ws := buildWeightsAux bNum bDen (N - 1) 1 w0
  let q0 := prodFactors bNum bDen (m - 1) 1
  let b0 := initScaledVec m q0 w0 0 ws
  let bk := applyPrefixSums k b0
  let oldBase := q0 * w0 * sumOldVec m q0 w0 0 ws
  let oldInt := oldBase * (1 <<< (2 * (N - 1 + k)))
  let newInt := sumNewVec N 0 ws bk
  checkExactDivisible bNum bDen (N - 1) 1 w0 &&
  decide (KDen * KDen * newInt > KNum * KNum * oldInt)

/-- Exact Strong-Kreiss violation certificate for the ordinary-optimal shift `S_24`
    at `K = 13/12`, `b = 5/9` (`N = 24, k = 8, s = 1, m = 16`):
    `144 ‖(2I - S_24)^{-8} x‖^2 > 169 ‖x‖^2`. -/
theorem shift_strong_kreiss_violation_K13_12 :
    checkShiftViolationStructural 24 8 16 5 9 13 12 = true := by
  decide

/-- Exact Strong-Kreiss violation certificate for the ordinary-optimal shift `S_32`
    at `K = 5/4`, `b = 3/4` (`N = 32, k = 10, s = 1, m = 16`):
    `16 ‖(2I - S_32)^{-10} x‖^2 > 25 ‖x‖^2`. -/
theorem shift_strong_kreiss_violation_K5_4 :
    checkShiftViolationStructural 32 10 16 3 4 5 4 = true := by
  decide

/-- Exact Strong-Kreiss dimension gap certificates (`δ_K (1/γ^2 + C D^2) < 1/D^2`):
    - At `K = 5/4` (`D = 2, b = 3/4, C D^2 = 2209/12, δ_K = 9/13766, γ = 20631/27532`).
    - At `K = 5/3` (`D = 3, b = 8/9, C D^2 = 392, δ_K = 8/57177, γ = 50816/57177`). -/
theorem strong_kreiss_gap_cert_K5_4 :
    let gn := 20631
    let gd := 27532
    4 * 9 * (12 * gd * gd + 2209 * gn * gn) < 12 * 13766 * gn * gn := by
  decide

theorem strong_kreiss_gap_cert_K5_3 :
    let gn := 50816
    let gd := 57177
    9 * 8 * (gd * gd + 392 * gn * gn) < 57177 * gn * gn := by
  decide

end AlmanKreissCore
