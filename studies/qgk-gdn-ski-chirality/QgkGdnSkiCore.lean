/-!
# Unitary Orbit Rank, Linear Recurrence Gaps, Intensional Combinator Gates, and 3D Chirality

Standalone Lean 4.37.1 formalization using only the `Init` prelude (zero external imports,
zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats` overrides, zero warnings).

1. **Part I (`SU(2^n)` and `Spin(6) = SU(4)` Orbit Rank, Resonance Collapse, and Active-Spectrum Counterexample):**
   - Arithmetic evaluation of the supplied stabilizer orbit dimension formula `N^2 - sum m_j^2` (`2N - 2` for a pure state versus
     `N(N - 1)` for a simple spectrum, giving an `N / 2` rank factor) and `N = 4` (`Spin(6) = SU(4)`)
     Hopf dimensions (`6/15` pure, `9` null, `12/15` simple),
   - Exact `4 x 4` Gaussian-integer commutator check of `12 -> 0` simple-spectrum collapse
     and `6 -> 3` flat pure-state phase survival at `H_* = pi * diag(-3, -1, 1, 3)`,
   - One-qubit two-draw fidelity Gram counterexample (`r * K^2 = 2 * K` on all four draw pairs,
     so all `r` active eigenvalues equal `1 / r` and active Kullback-Leibler nonuniformity is zero),
     default generator-grouping divisibility through `8` qubits, and nondivisor remainder loss
     (`(4^n - 1) % 2^n = 2^n - 1`; `1` and `23` omitted at `(2, 2)` and `(5, 25)`).
2. **Part II (Recurrence History Operator, Hyperbolicity Sum-of-Squares Witness, and Value Bounds):**
   - Cleared-denominator geometric zero-mode of `(Bx)_t = q * x_{t+1} - p * x_t`,
   - Sum-of-squares proof at expanding multiplier `r = 2 > 1` (`L = 5`) that
     `||B_2^T z||^2 - ||z||^2 >= 0` for all `z` while `2^4 = 16 > 1` grows, showing that
     stepwise contraction `||A_t|| <= 1` is required to infer decay from a positive history gap,
   - Finite-horizon geometric error telescoping `(q - p) * geomSumInt p q T = q^T - p^T`,
     three-step 2D delta-rule value-norm attainment via rational unit keys `(0,1), (-1,0), (3/5,4/5)`,
     and two-path 32-layer endpoint weight dominance (`{0, 1, 30, 31}` above `{2..29}`).
3. **Part III (`{S, F}` Intensional Combinator `X2 = S * F` Gate Conservation and Confluence):**
   - Structural induction proof that the unprotected-`S` leaf count `unprotectedS t = 0` is preserved
     by every `{S, F}` reduction step when splitting `X2 = S * F` is disabled (`SFStep false`),
     so `S` cannot be reached from any binary tree of `X2` leaves without splitting `X2`,
   - Executable `X2`-only reduction examples reaching `S` (`10` copies, `10` steps) and `F` (`13` copies, `15` steps),
     full `{S, F}` reductions reaching `F` (`8` copies, `7` steps) and `S` (`23` steps),
     confluence failure on `F (F S S F) F F` when dropping head-exposure gating, strict leaf-count
     decrease for `{F}`-only steps, and `(S K S, S K K)` size separation versus identical identity action.
4. **Part IV (3D Mirror Distance Invariance, Lagrange Determinant, and Pauli Triple Trace):**
   - Reflection invariance of all 3D squared distances `distSq3 (-u) (-v) = distSq3 u v` paired
     with affine signed-volume negation `orientVol (-p0) (-p1) (-p2) (-p3) = -orientVol p0 p1 p2 p3`,
   - Edge inner-product polarization and Lagrange Gram-determinant identity `(det3 u v w)^2 = gramDet3 u v w`,
     asymmetric integer tetrahedron witness (`[1, 4, 9, 5, 10, 13]` distinct, volume `+6` versus `-6`),
     and `2 x 2` Gaussian-integer Pauli triple-trace identity
     `Im(Tr((2 A(u))(2 A(v))(2 A(w)))) = 2 * det3 u v w`.
-/

namespace QgkGdnSkiCore

/-! ## Part I: Unitary Orbit Rank, `12 -> 0` Resonance Collapse, and Active-Spectrum Counterexample -/

/-- Sum of squares of eigenvalue multiplicities. -/
def sumSq : List Nat → Nat
  | [] => 0
  | m :: ms => m * m + sumSq ms

/-- Arithmetic definition of the supplied orbit dimension formula; no manifold dimension theorem is formalized. -/
def orbitDim (N : Nat) (mults : List Nat) : Nat :=
  N * N - sumSq mults

theorem sumSq_replicate_one : ∀ n : Nat, sumSq (List.replicate n 1) = n
  | 0 => rfl
  | n + 1 => by
      simp [List.replicate, sumSq, sumSq_replicate_one n]
      omega

/-- A rank-one pure projector (`m = [1, N - 1]`) has real orbit dimension `2N - 2` for `N >= 1`. -/
theorem pure_orbit_dim (N : Nat) (hN : 1 ≤ N) :
    orbitDim N [1, N - 1] = 2 * N - 2 := by
  cases N with
  | zero => omega
  | succ k =>
      simp [orbitDim, sumSq, Nat.mul_add, Nat.add_mul]
      omega

/-- A simple-spectrum probe (`N` distinct eigenvalues) has real orbit dimension `N(N - 1)`. -/
theorem simple_orbit_dim (N : Nat) :
    orbitDim N (List.replicate N 1) = N * (N - 1) := by
  unfold orbitDim
  rw [sumSq_replicate_one]
  cases N with
  | zero => rfl
  | succ k =>
      simp [Nat.mul_add, Nat.add_mul]

/-- A simple-spectrum probe multiplies local pure-state orbit rank by `N / 2`. -/
theorem simple_over_pure_ratio (N : Nat) (hN : 1 ≤ N) :
    2 * orbitDim N (List.replicate N 1) = N * orbitDim N [1, N - 1] := by
  rw [simple_orbit_dim, pure_orbit_dim N hN]
  cases N with
  | zero => omega
  | succ k =>
      grind

/-- Orbit dimensions at `N = 4` (`Spin(6) = SU(4)`, `6/15` pure, `9` null, `12/15` simple)
    and `N = 16` (`30/255` pure, `225` null, `240/255` simple). -/
theorem spin6_su4_and_eta4_orbit_table :
    orbitDim 4 [1, 3] = 6 ∧
    (4 * 4 - 1) - orbitDim 4 [1, 3] = 9 ∧
    orbitDim 4 (List.replicate 4 1) = 12 ∧
    orbitDim 16 [1, 15] = 30 ∧
    (16 * 16 - 1) - orbitDim 16 [1, 15] = 225 ∧
    orbitDim 16 (List.replicate 16 1) = 240 := by
  decide

/-- Pure-state resonance rank loss: `0` when `2 <= numPhases`, else `(s - 1) + 2 * (p - m)`. -/
def pureResonanceLoss (numPhases s p m : Nat) : Nat :=
  if 2 ≤ numPhases then 0 else (s - 1) + 2 * (p - m)

theorem pureResonanceLoss_two_phases (numPhases s p m : Nat) (h : 2 ≤ numPhases) :
    pureResonanceLoss numPhases s p m = 0 := by
  unfold pureResonanceLoss
  simp [h]

theorem pureResonanceLoss_flat_Hstar :
    6 - pureResonanceLoss 1 4 4 4 = 3 := rfl

/-- Gaussian integer `re + i * im` over `Int`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def iUnit : GaussInt := ⟨0, 1⟩

def add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

end GaussInt

/-- `4 x 4` matrix over `GaussInt`. -/
def Mat4G := Fin 4 → Fin 4 → GaussInt

def mat4Zero : Mat4G := fun _ _ => GaussInt.zero

def mat4Diag (d0 d1 d2 d3 : Int) : Mat4G := fun r c =>
  if r = c then
    match r.val with
    | 0 => ⟨d0, 0⟩
    | 1 => ⟨d1, 0⟩
    | 2 => ⟨d2, 0⟩
    | _ => ⟨d3, 0⟩
  else GaussInt.zero

def mat4Sym (a b : Fin 4) : Mat4G := fun r c =>
  if (r = a ∧ c = b) ∨ (r = b ∧ c = a) then GaussInt.one else GaussInt.zero

def mat4Asym (a b : Fin 4) : Mat4G := fun r c =>
  if r = a ∧ c = b then ⟨0, -1⟩
  else if r = b ∧ c = a then ⟨0, 1⟩
  else GaussInt.zero

def mat4Sub (A B : Mat4G) : Mat4G := fun r c =>
  GaussInt.sub (A r c) (B r c)

def mat4Mul (A B : Mat4G) : Mat4G := fun r c =>
  let p0 := GaussInt.mul (A r 0) (B 0 c)
  let p1 := GaussInt.mul (A r 1) (B 1 c)
  let p2 := GaussInt.mul (A r 2) (B 2 c)
  let p3 := GaussInt.mul (A r 3) (B 3 c)
  GaussInt.add (GaussInt.add p0 p1) (GaussInt.add p2 p3)

def mat4Comm (A B : Mat4G) : Mat4G :=
  mat4Sub (mat4Mul A B) (mat4Mul B A)

def mat4IsZero (A : Mat4G) : Bool :=
  let idx : List (Fin 4) := [0, 1, 2, 3]
  idx.all (fun r => idx.all (fun c => decide (A r c = GaussInt.zero)))

/-- The 3 diagonal Cartan generators surviving `d exp` at `H_* = pi * diag(-3, -1, 1, 3)`. -/
def resonantCartan3 : List Mat4G :=
  [mat4Diag (-1) 1 0 0, mat4Diag (-1) 0 1 0, mat4Diag (-1) 0 0 1]

/-- All 15 integer-scaled generators of `su(4)` (3 diagonal + 6 symmetric + 6 antisymmetric). -/
def su4Basis15 : List Mat4G :=
  resonantCartan3 ++
  [ mat4Sym 0 1, mat4Sym 0 2, mat4Sym 0 3, mat4Sym 1 2, mat4Sym 1 3, mat4Sym 2 3,
    mat4Asym 0 1, mat4Asym 0 2, mat4Asym 0 3, mat4Asym 1 2, mat4Asym 1 3, mat4Asym 2 3 ]

def rhoSimple4 : Mat4G := mat4Diag 4 3 2 1
def flatOnes4  : Mat4G := fun _ _ => GaussInt.one

/-- At `H = 0`, `12` of `15` `su(4)` generators have nonzero commutator with `diag(4,3,2,1)`;
    at `H_* = pi * diag(-3,-1,1,3)`, `0` of the `3` surviving diagonal generators fail to commute
    (`12 -> 0` collapse), while all `3` have nonzero commutator with flat `4 * |psi><psi|`. -/
theorem su4_resonance_12_to_0_and_flat_3 :
    (su4Basis15.filter (fun X => !mat4IsZero (mat4Comm X rhoSimple4))).length = 12 ∧
    (resonantCartan3.filter (fun X => !mat4IsZero (mat4Comm X rhoSimple4))).length = 0 ∧
    (resonantCartan3.filter (fun X => !mat4IsZero (mat4Comm X flatOnes4))).length = 3 := by
  decide

/-- `2 x 2` integer matrix for the two-draw fidelity Gram counterexample. -/
structure Mat2I where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2I.mul (A B : Mat2I) : Mat2I :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

def Mat2I.scale (c : Int) (A : Mat2I) : Mat2I :=
  ⟨c * A.a00, c * A.a01, c * A.a10, c * A.a11⟩

/-- Two-draw fidelity Gram matrix for `b1, b2` in `{false, true}` (`H(b) = (pi/2) * b * Z` on `|+>`). -/
def f5Gram (b1 b2 : Bool) : Mat2I :=
  if b1 == b2 then ⟨1, 1, 1, 1⟩ else ⟨1, 0, 0, 1⟩

def f5Rank (b1 b2 : Bool) : Int :=
  if b1 == b2 then 1 else 2

/-- For every draw pair `(b1, b2)`, `r * K^2 = 2 * K`, so all `r` active eigenvalues of `K / 2`
    are `1 / r` and active-spectrum Kullback-Leibler nonuniformity is identically zero. -/
theorem qgk_thm_f5_uniform_active_spectrum (b1 b2 : Bool) :
    Mat2I.scale (f5Rank b1 b2) (Mat2I.mul (f5Gram b1 b2) (f5Gram b1 b2)) =
    Mat2I.scale 2 (f5Gram b1 b2) := by
  cases b1 <;> cases b2 <;> rfl

/-- Default generator-group size recurrence `G_1 = 1`, `G_{n+1} = 2 G_n + 1` (odd) or `2 G_n - 1` (even). -/
def vggGamma : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 =>
      let prev := vggGamma (n + 1)
      if (n + 2) % 2 = 1 then 2 * prev + 1 else 2 * prev - 1

/-- The default group size divides `4^eta - 1` with zero remainder for `eta = 1` through `8`. -/
theorem vgg_default_divides_through_eta8 :
    ∀ eta ∈ [1, 2, 3, 4, 5, 6, 7, 8],
      (4 ^ eta - 1) % vggGamma eta = 0 := by
  decide

/-- Choosing `2^eta` equal-sized groups leaves `2^eta - 1 > 0` unassigned generators for every `eta >= 1`,
    and group counts `(2, 2)` and `(5, 25)` leave `1` and `23` unassigned generators. -/
theorem vgg_nondivisor_omissions (eta : Nat) (h : 1 ≤ eta) :
    (4 ^ eta - 1) % (2 ^ eta) = 2 ^ eta - 1 ∧
    (4 ^ 2 - 1) % 2 = 1 ∧
    (4 ^ 5 - 1) % 25 = 23 := by
  refine ⟨?_, by decide, by decide⟩
  have hpow : ∀ k : Nat, 4 ^ k = (2 ^ k) * (2 ^ k) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        calc
          4 ^ (m + 1) = 4 ^ m * (2 * 2) := Nat.pow_succ 4 m
          _ = ((2 ^ m) * (2 ^ m)) * (2 * 2) := by rw [ih]
          _ = (2 ^ m * 2) * (2 ^ m * 2) := by grind
          _ = (2 ^ (m + 1)) * (2 ^ (m + 1)) := by rfl
  have hge : 2 ≤ 2 ^ eta := by
    cases eta with
    | zero => omega
    | succ k =>
        have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        calc
          2 = 1 * 2 := by omega
          _ ≤ (2 ^ k) * 2 := Nat.mul_le_mul_right 2 hk
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]
  let M := 2 ^ eta
  have hrew : 4 ^ eta - 1 = (M - 1) * M + (M - 1) := by
    change 4 ^ eta - 1 = (2 ^ eta - 1) * (2 ^ eta) + (2 ^ eta - 1)
    rw [hpow eta]
    cases hM : 2 ^ eta with
    | zero =>
        have : 2 ≤ 0 := by rw [← hM]; exact hge
        omega
    | succ u =>
        simp [Nat.succ_mul, Nat.mul_succ]
  rw [hrew]
  have hlt : M - 1 < M := by omega
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hlt]

/-! ## Part II: Recurrence History Operator, Hyperbolicity Witness, and Sharp Error Bounds -/

/-- Cleared-denominator geometric zero-mode `x_t = p^t * q^(L - 1 - t)` satisfies `q * x_{t+1} - p * x_t = 0`. -/
theorem history_geometric_zero_mode (p q : Int) (L t : Nat) (ht : t + 1 < L) :
    let x := fun k : Nat => (p ^ k) * (q ^ (L - 1 - k))
    q * x (t + 1) - p * x t = 0 := by
  dsimp
  have hsub : L - 1 - t = (L - 1 - (t + 1)) + 1 := by omega
  rw [hsub, Int.pow_succ, Int.pow_succ]
  grind

/-- At expanding multiplier `r = 2 > 1` (`L = 5`), `||B_2^T z||^2 - ||z||^2` decomposes as an
    explicit sum of squares, so `lambda_min(B_2 B_2^T) >= 1 > 0` even though `2^4 = 16 > 1` grows. -/
theorem history_hyperbolicity_sos_r2 (z1 z2 z3 z4 : Int) :
    ((-2 * z1) ^ 2 + (z1 - 2 * z2) ^ 2 + (z2 - 2 * z3) ^ 2 + (z3 - 2 * z4) ^ 2 + z4 ^ 2) -
      (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) =
    2 * (z1 ^ 2) + 2 * ((z1 - z2) ^ 2) + 2 * ((z2 - z3) ^ 2) + 2 * ((z3 - z4) ^ 2) + 2 * (z4 ^ 2) := by
  grind

theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hneg : (-x) * (-x) = x * x := by grind
    rw [← hneg]
    exact Int.mul_nonneg hnx hnx

theorem history_hyperbolicity_gap_pos_yet_expanding (z1 z2 z3 z4 : Int) :
    (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ≤
      ((-2 * z1) ^ 2 + (z1 - 2 * z2) ^ 2 + (z2 - 2 * z3) ^ 2 + (z3 - 2 * z4) ^ 2 + z4 ^ 2) ∧
    (2 : Int) ^ 4 = 16 := by
  constructor
  · have h := history_hyperbolicity_sos_r2 z1 z2 z3 z4
    have hsq1 := int_sq_nonneg z1
    have hsq12 := int_sq_nonneg (z1 - z2)
    have hsq23 := int_sq_nonneg (z2 - z3)
    have hsq34 := int_sq_nonneg (z3 - z4)
    have hsq4 := int_sq_nonneg z4
    omega
  · decide

/-- Cleared-denominator finite-horizon defect gain `sum_{j=0}^{T-1} p^j * q^(T - 1 - j)`. -/
def geomSumInt (p q : Int) : Nat → Int
  | 0 => 0
  | T + 1 => p * geomSumInt p q T + q ^ T

/-- Finite-horizon geometric error telescoping `(q - p) * geomSumInt p q T = q^T - p^T`. -/
theorem gdn_defect_telescoping (p q : Int) :
    ∀ T : Nat, (q - p) * geomSumInt p q T = q ^ T - p ^ T
  | 0 => by simp [geomSumInt]
  | T + 1 => by
      simp [geomSumInt, Int.pow_succ]
      have ih := gdn_defect_telescoping p q T
      grind

/-- Three-step 2D delta-rule readout with rational unit keys `k1 = (0,1), k2 = (-1,0), k3 = (3/5,4/5)`
    equals `(9 v1 + 12 v2 + 20 v3) / 25`, attaining `25` at `(9, 12, 20)`. -/
theorem gdn_pythagorean_value_supremum_attained (v1 v2 v3 : Int) :
    let s1_x : Int := 0
    let s1_y : Int := v1
    let s2_x : Int := -v2
    let s2_y : Int := s1_y + 0 * s1_x
    let proj25 : Int := 3 * s2_x + 4 * s2_y
    let y3_times_25 : Int := 25 * s2_y - 4 * proj25 + 20 * v3
    y3_times_25 = 9 * v1 + 12 * v2 + 20 * v3 ∧
    (9 * 9 + 12 * 12 + 20 * 20 : Int) = 25 * 25 := by
  dsimp
  constructor <;> omega

/-- Cleared-denominator two-path 32-layer weight `p^ell * q^(31 - ell) + p^(31 - ell) * q^ell`. -/
def twoPathWeight (p q : Nat) (ell : Nat) : Nat :=
  (p ^ ell) * (q ^ (31 - ell)) + (p ^ (31 - ell)) * (q ^ ell)

theorem twoPathWeight_symm (p q ell : Nat) (h : ell ≤ 31) :
    twoPathWeight p q (31 - ell) = twoPathWeight p q ell := by
  unfold twoPathWeight
  have h1 : 31 - (31 - ell) = ell := by omega
  rw [h1, Nat.add_comm]

/-- At `r = 3 / 4`, the four endpoint layers `{0, 1, 30, 31}` exceed every interior layer `{2..29}`. -/
theorem twoPathWeight_endpoints_dominate :
    ∀ ell ∈ (List.range 28).map (· + 2),
      twoPathWeight 3 4 ell < twoPathWeight 3 4 1 ∧
      twoPathWeight 3 4 ell < twoPathWeight 3 4 30 ∧
      twoPathWeight 3 4 1 < twoPathWeight 3 4 0 ∧
      twoPathWeight 3 4 30 < twoPathWeight 3 4 31 := by
  decide

/-! ## Part III: `{S, F}` Intensional Combinator `X2 = S * F` Gate Conservation and Confluence -/

inductive SFTerm where
  | S : SFTerm
  | F : SFTerm
  | app : SFTerm → SFTerm → SFTerm
  deriving DecidableEq, Repr

def X2 : SFTerm := .app .S .F

def sfSize : SFTerm → Nat
  | .S => 1
  | .F => 1
  | .app u v => sfSize u + sfSize v

def isX2Tree : SFTerm → Bool
  | .app .S .F => true
  | .app u v => isX2Tree u && isX2Tree v
  | _ => false

/-- Count of `S` leaves that do not occur as the left child of literal `X2 = S * F`. -/
def unprotectedS : SFTerm → Nat
  | .S => 1
  | .F => 0
  | .app .S .F => 0
  | .app u v => unprotectedS u + unprotectedS v

@[simp] theorem unprotectedS_F : unprotectedS .F = 0 := rfl
@[simp] theorem unprotectedS_S : unprotectedS .S = 1 := rfl
@[simp] theorem unprotectedS_X2 : unprotectedS (.app .S .F) = 0 := rfl

theorem unprotectedS_app_le (u v : SFTerm) :
    unprotectedS (.app u v) ≤ unprotectedS u + unprotectedS v := by
  cases u <;> cases v <;> simp [unprotectedS]

theorem unprotectedS_app_of_ne_X2 (u v : SFTerm) (h : SFTerm.app u v ≠ SFTerm.app .S .F) :
    unprotectedS (.app u v) = unprotectedS u + unprotectedS v := by
  cases u with
  | S =>
      cases v with
      | F => exact False.elim (h rfl)
      | S => rfl
      | app _ _ => rfl
  | F => rfl
  | app _ _ => rfl

theorem isX2Tree_unprotectedS_zero : ∀ t : SFTerm, isX2Tree t = true → unprotectedS t = 0
  | .S, h => by simp [isX2Tree] at h
  | .F, h => by simp [isX2Tree] at h
  | .app u v, h => by
      by_cases hX : u = .S ∧ v = .F
      · rcases hX with ⟨rfl, rfl⟩
        rfl
      · have hne : SFTerm.app u v ≠ SFTerm.app .S .F := by
          intro heq
          injection heq with hu hv
          exact hX ⟨hu, hv⟩
        have hsplit : isX2Tree u = true ∧ isX2Tree v = true := by
          cases u with
          | S =>
              cases v with
              | F => exact False.elim (hX ⟨rfl, rfl⟩)
              | S => simp [isX2Tree] at h
              | app v1 v2 =>
                  simp [isX2Tree] at h
          | F => simp [isX2Tree] at h
          | app u1 u2 =>
              simp [isX2Tree] at h
              exact h
        rw [unprotectedS_app_of_ne_X2 u v hne,
            isX2Tree_unprotectedS_zero u hsplit.1,
            isX2Tree_unprotectedS_zero v hsplit.2]

def isAtomSF : SFTerm → Bool
  | .S => true
  | .F => true
  | .app _ _ => false

def isHeadExposedCompound : SFTerm → Bool
  | .app .S _ => true
  | .app .F _ => true
  | .app (.app .S _) _ => true
  | .app (.app .F _) _ => true
  | _ => false

/-- Parameterized single-step `{S, F}` reduction (`allowX2 = false` forbids splitting `X2`). -/
inductive SFStep (allowX2 : Bool) : SFTerm → SFTerm → Prop where
  | stepS (x y z : SFTerm) :
      SFStep allowX2 (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | stepFAtom (a y z : SFTerm) (ha : isAtomSF a = true) :
      SFStep allowX2 (.app (.app (.app .F a) y) z) y
  | stepFComp (u v y z : SFTerm)
      (hcomp : isHeadExposedCompound (.app u v) = true)
      (hgate : allowX2 = true ∨ SFTerm.app u v ≠ SFTerm.app .S .F) :
      SFStep allowX2 (.app (.app (.app .F (.app u v)) y) z) (.app (.app z u) v)
  | congL {t1 t1' : SFTerm} (t2 : SFTerm) :
      SFStep allowX2 t1 t1' → SFStep allowX2 (.app t1 t2) (.app t1' t2)
  | congR (t1 : SFTerm) {t2 t2' : SFTerm} :
      SFStep allowX2 t2 t2' → SFStep allowX2 (.app t1 t2) (.app t1 t2')

inductive SFSteps (allowX2 : Bool) : SFTerm → SFTerm → Prop where
  | refl (t : SFTerm) : SFSteps allowX2 t t
  | tail {a b c : SFTerm} : SFStep allowX2 a b → SFSteps allowX2 b c → SFSteps allowX2 a c

theorem sfStep_not_from_atom {allowX2 : Bool} {a u : SFTerm}
    (ha : a = .S ∨ a = .F) (h : SFStep allowX2 a u) : False := by
  rcases ha with rfl | rfl <;> cases h

/-- Without `X2`-splitting (`allowX2 = false`), `unprotectedS t = 0` is closed under every `{S, F}` step. -/
theorem sfStep_noX2_preserves_zero {t u : SFTerm}
    (hstep : SFStep false t u) : unprotectedS t = 0 → unprotectedS u = 0 := by
  induction hstep with
  | stepS x y z =>
      intro h0
      have hne1 : SFTerm.app (.app (.app .S x) y) z ≠ .app .S .F := by intro h; cases h
      have hne2 : SFTerm.app (.app .S x) y ≠ .app .S .F := by intro h; cases h
      rw [unprotectedS_app_of_ne_X2 _ _ hne1, unprotectedS_app_of_ne_X2 _ _ hne2] at h0
      have hy : unprotectedS y = 0 := by omega
      have hz : unprotectedS z = 0 := by omega
      have hsx : unprotectedS (.app .S x) = 0 := by omega
      have hx : unprotectedS x = 0 := by
        cases x with
        | F => rfl
        | S => simp [unprotectedS] at hsx
        | app x1 x2 =>
            simp [unprotectedS] at hsx
      have hle1 := unprotectedS_app_le (.app x z) (.app y z)
      have hle2 := unprotectedS_app_le x z
      have hle3 := unprotectedS_app_le y z
      omega
  | stepFAtom a y z _ =>
      intro h0
      have hne1 : SFTerm.app (.app (.app .F a) y) z ≠ .app .S .F := by intro h; cases h
      have hne2 : SFTerm.app (.app .F a) y ≠ .app .S .F := by intro h; cases h
      rw [unprotectedS_app_of_ne_X2 _ _ hne1, unprotectedS_app_of_ne_X2 _ _ hne2] at h0
      omega
  | stepFComp u v y z _ hgate =>
      intro h0
      rcases hgate with htrue | hneX
      · cases htrue
      · have hne1 : SFTerm.app (.app (.app .F (.app u v)) y) z ≠ .app .S .F := by intro h; cases h
        have hne2 : SFTerm.app (.app .F (.app u v)) y ≠ .app .S .F := by intro h; cases h
        have hne3 : SFTerm.app .F (.app u v) ≠ .app .S .F := by intro h; cases h
        rw [unprotectedS_app_of_ne_X2 _ _ hne1,
            unprotectedS_app_of_ne_X2 _ _ hne2,
            unprotectedS_app_of_ne_X2 _ _ hne3,
            unprotectedS_app_of_ne_X2 u v hneX] at h0
        have hu : unprotectedS u = 0 := by omega
        have hv : unprotectedS v = 0 := by omega
        have hz : unprotectedS z = 0 := by omega
        have hle1 := unprotectedS_app_le (.app z u) v
        have hle2 := unprotectedS_app_le z u
        omega
  | @congL t1 t1' t2 h1 ih =>
      intro h0
      have ht1_not_S : t1 ≠ .S := by
        intro hS
        exact sfStep_not_from_atom (Or.inl hS) h1
      have hne : SFTerm.app t1 t2 ≠ .app .S .F := by
        intro heq
        injection heq with hL _
        exact ht1_not_S hL
      rw [unprotectedS_app_of_ne_X2 t1 t2 hne] at h0
      have h10 : unprotectedS t1' = 0 := ih (by omega)
      have h20 : unprotectedS t2 = 0 := by omega
      have hle := unprotectedS_app_le t1' t2
      omega
  | @congR t1 t2 t2' h2 ih =>
      intro h0
      have ht2_not_F : t2 ≠ .F := by
        intro hF
        exact sfStep_not_from_atom (Or.inr hF) h2
      have hne : SFTerm.app t1 t2 ≠ .app .S .F := by
        intro heq
        injection heq with _ hR
        exact ht2_not_F hR
      rw [unprotectedS_app_of_ne_X2 t1 t2 hne] at h0
      have h10 : unprotectedS t1 = 0 := by omega
      have h20 : unprotectedS t2' = 0 := ih (by omega)
      have hle := unprotectedS_app_le t1 t2'
      omega

theorem sfSteps_noX2_preserves_zero {t u : SFTerm}
    (hsteps : SFSteps false t u) : unprotectedS t = 0 → unprotectedS u = 0 := by
  induction hsteps with
  | refl _ => intro h; exact h
  | tail h1 _ ih => intro h0; exact ih (sfStep_noX2_preserves_zero h1 h0)

/-- No binary tree of `X2 = S * F` leaves of any size can reduce to `S` without splitting `X2`. -/
theorem no_S_reachable_from_X2Tree_without_X2_split (t : SFTerm)
    (ht : isX2Tree t = true) : ¬ SFSteps false t .S := by
  intro hsteps
  have h0 : unprotectedS t = 0 := isX2Tree_unprotectedS_zero t ht
  have hS : unprotectedS .S = 0 := sfSteps_noX2_preserves_zero hsteps h0
  simp [unprotectedS] at hS

/-- Executable leftmost-outermost reducer (`mode = 0`: `X2`-only, `1`: full `G_SF`, `2`: ungated). -/
def stepExec (mode : Nat) : SFTerm → Option SFTerm
  | .S => none
  | .F => none
  | .app p z =>
      let rootRed : Option SFTerm :=
        match p with
        | .app (.app .S a) y => some (.app (.app a z) (.app y z))
        | .app (.app .F a) y =>
            match a with
            | .S => some y
            | .F => some y
            | .app u v =>
                let ok :=
                  if mode == 0 then decide (SFTerm.app u v = X2)
                  else if mode == 1 then isHeadExposedCompound (.app u v)
                  else true
                if ok then some (.app (.app z u) v) else none
        | _ => none
      match rootRed with
      | some r => some r
      | none =>
          match stepExec mode p with
          | some p' => some (.app p' z)
          | none =>
              match stepExec mode z with
              | some z' => some (.app p z')
              | none => none

def reduceFuel (mode : Nat) : Nat → SFTerm → SFTerm
  | 0, t => t
  | fuel + 1, t =>
      match stepExec mode t with
      | some t' => reduceFuel mode fuel t'
      | none => t

/-- Constructive `X2`-only sufficiency, confluence failure without head-exposure gating,
    and `(S K S, S K K)` leaf-size separation versus identical identity action. -/
theorem x2_sufficiency_confluence_and_sks_skk :
    let A := SFTerm.app X2 X2
    let B := SFTerm.app A X2
    let shortS := SFTerm.app (.app B (.app B B)) X2
    let shortF := SFTerm.app B (.app B (.app B (.app X2 B)))
    let eF := SFTerm.app (.app A B) B
    let eS := SFTerm.app (.app (.app eF X2) eF) (.app eF eF)
    let bad := SFTerm.app (.app (.app .F (.app (.app (.app .F .S) .S) .F)) .F) .F
    let K := SFTerm.app .F .F
    let pSKS := SFTerm.app (.app .S K) .S
    let qSKK := SFTerm.app (.app .S K) K
    isX2Tree shortS = true ∧ sfSize shortS = 20 ∧ reduceFuel 0 10 shortS = .S ∧
    isX2Tree shortF = true ∧ sfSize shortF = 26 ∧ reduceFuel 0 15 shortF = .F ∧
    sfSize eF = 16 ∧ reduceFuel 1 7 eF = .F ∧ reduceFuel 1 23 eS = .S ∧
    reduceFuel 1 2 bad = .F ∧
    reduceFuel 2 2 bad = .app (.app .F (.app (.app .F .S) .S)) .F ∧
    stepExec 2 (reduceFuel 2 2 bad) = none ∧
    stepExec 1 pSKS = none ∧ stepExec 1 qSKK = none ∧
    sfSize pSKS ≠ sfSize qSKK ∧
    reduceFuel 1 5 (.app pSKS .S) = .S ∧ reduceFuel 1 5 (.app qSKK .S) = .S ∧
    reduceFuel 1 5 (.app pSKS .F) = .F ∧ reduceFuel 1 5 (.app qSKK .F) = .F := by
  decide

/-- `{F}`-only reduction fragment (`StepFOnly`): every step strictly decreases `sfSize`. -/
inductive StepFOnly : SFTerm → SFTerm → Prop where
  | fAtom (a y z : SFTerm) (ha : isAtomSF a = true) :
      StepFOnly (.app (.app (.app .F a) y) z) y
  | fComp (u v y z : SFTerm) :
      StepFOnly (.app (.app (.app .F (.app u v)) y) z) (.app (.app z u) v)
  | congL {t1 t1' : SFTerm} (t2 : SFTerm) :
      StepFOnly t1 t1' → StepFOnly (.app t1 t2) (.app t1' t2)
  | congR (t1 : SFTerm) {t2 t2' : SFTerm} :
      StepFOnly t2 t2' → StepFOnly (.app t1 t2) (.app t1 t2')

theorem sfSize_pos : ∀ t : SFTerm, 1 ≤ sfSize t
  | .S => by decide
  | .F => by decide
  | .app u v => by
      have hu := sfSize_pos u
      have hv := sfSize_pos v
      simp [sfSize]
      omega

theorem stepFOnly_strict_lyapunov {t u : SFTerm} (h : StepFOnly t u) :
    sfSize u < sfSize t := by
  induction h with
  | fAtom a y z _ =>
      have ha := sfSize_pos a
      have hz := sfSize_pos z
      simp [sfSize]
      omega
  | fComp u v y z =>
      have hy := sfSize_pos y
      simp [sfSize]
      omega
  | congL t2 _ ih =>
      simp [sfSize]
      omega
  | congR t1 _ ih =>
      simp [sfSize]
      omega

/-! ## Part IV: 3D Mirror Distance Invariance, Lagrange Determinant, and Pauli Triple Trace -/

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.neg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def Vec3.sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def dot3 (u v : Vec3) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

def distSq3 (u v : Vec3) : Int :=
  dot3 (Vec3.sub u v) (Vec3.sub u v)

def det3 (u v w : Vec3) : Int :=
  u.x * (v.y * w.z - v.z * w.y) -
  u.y * (v.x * w.z - v.z * w.x) +
  u.z * (v.x * w.y - v.y * w.x)

def orientVol (p0 p1 p2 p3 : Vec3) : Int :=
  det3 (Vec3.sub p1 p0) (Vec3.sub p2 p0) (Vec3.sub p3 p0)

/-- Mirror reflection `-X` preserves every pairwise squared distance. -/
theorem distSq3_mirror_invariant (u v : Vec3) :
    distSq3 (Vec3.neg u) (Vec3.neg v) = distSq3 u v := by
  unfold distSq3 dot3 Vec3.sub Vec3.neg
  grind

/-- Mirror reflection `-X` negates every affine four-point oriented volume. -/
theorem orientVol_mirror_negates (p0 p1 p2 p3 : Vec3) :
    orientVol (Vec3.neg p0) (Vec3.neg p1) (Vec3.neg p2) (Vec3.neg p3) =
    -orientVol p0 p1 p2 p3 := by
  unfold orientVol det3 Vec3.sub Vec3.neg
  grind

/-- Polarization recovers every edge inner product `2 * dot3 (p1 - p0) (p2 - p0)` from squared distances. -/
theorem gram_polarization_3d (p0 p1 p2 : Vec3) :
    distSq3 p0 p1 + distSq3 p0 p2 - distSq3 p1 p2 =
    2 * dot3 (Vec3.sub p1 p0) (Vec3.sub p2 p0) := by
  unfold distSq3 dot3 Vec3.sub
  grind

def gramDet3 (u v w : Vec3) : Int :=
  let g00 := dot3 u u; let g01 := dot3 u v; let g02 := dot3 u w
  let g10 := dot3 v u; let g11 := dot3 v v; let g12 := dot3 v w
  let g20 := dot3 w u; let g21 := dot3 w v; let g22 := dot3 w w
  g00 * (g11 * g22 - g12 * g21) -
  g01 * (g10 * g22 - g12 * g20) +
  g02 * (g10 * g21 - g11 * g20)

/-- Squared distances determine `gramDet3 u v w = (det3 u v w)^2`, leaving only the orientation sign bit. -/
theorem lagrange_vol_sq_eq_gramDet3 (u v w : Vec3) :
    (det3 u v w) ^ 2 = gramDet3 u v w := by
  unfold det3 gramDet3 dot3
  grind

/-- Integer tetrahedron `[0, e1, 2 e2, 3 e3]`: all six squared edge lengths `[1,4,9,5,10,13]`
    are distinct and equal on `-X`, while `orientVol` changes sign from `6` to `-6`. -/
theorem integral_tetrahedron_chiral_witness :
    let p0 : Vec3 := ⟨0, 0, 0⟩
    let p1 : Vec3 := ⟨1, 0, 0⟩
    let p2 : Vec3 := ⟨0, 2, 0⟩
    let p3 : Vec3 := ⟨0, 0, 3⟩
    let ds := [distSq3 p0 p1, distSq3 p0 p2, distSq3 p0 p3,
               distSq3 p1 p2, distSq3 p1 p3, distSq3 p2 p3]
    ds = [1, 4, 9, 5, 10, 13] ∧
    ds.Nodup ∧
    orientVol p0 p1 p2 p3 = 6 ∧
    orientVol (Vec3.neg p0) (Vec3.neg p1) (Vec3.neg p2) (Vec3.neg p3) = -6 := by
  decide

/-- `2 x 2` Gaussian-integer matrix for the Pauli triple-trace identity. -/
structure Mat2G where
  a00 : GaussInt
  a01 : GaussInt
  a10 : GaussInt
  a11 : GaussInt
  deriving DecidableEq, Repr

def Mat2G.mul (A B : Mat2G) : Mat2G :=
  ⟨GaussInt.add (GaussInt.mul A.a00 B.a00) (GaussInt.mul A.a01 B.a10),
   GaussInt.add (GaussInt.mul A.a00 B.a01) (GaussInt.mul A.a01 B.a11),
   GaussInt.add (GaussInt.mul A.a10 B.a00) (GaussInt.mul A.a11 B.a10),
   GaussInt.add (GaussInt.mul A.a10 B.a01) (GaussInt.mul A.a11 B.a11)⟩

def Mat2G.trace (A : Mat2G) : GaussInt :=
  GaussInt.add A.a00 A.a11

/-- Scaled Pauli observable `2 A(u) = I + u_x sigma_x + u_y sigma_y + u_z sigma_z`. -/
def pauli2A (u : Vec3) : Mat2G :=
  ⟨⟨1 + u.z, 0⟩, ⟨u.x, -u.y⟩,
   ⟨u.x, u.y⟩,   ⟨1 - u.z, 0⟩⟩

/-- Pairwise trace `Tr((2 A(u))(2 A(v))) = 2 + 2(u . v)` is reflection-even, whereas the triple
    trace `Tr((2 A(u))(2 A(v))(2 A(w)))` has imaginary part `2 * det3 u v w`. -/
theorem pauli_pair_even_and_triple_imag_eq_det3 (u v w : Vec3) :
    (Mat2G.trace (Mat2G.mul (pauli2A u) (pauli2A v))).re = 2 + 2 * dot3 u v ∧
    (Mat2G.trace (Mat2G.mul (pauli2A u) (pauli2A v))).im = 0 ∧
    (Mat2G.trace (Mat2G.mul (Mat2G.mul (pauli2A u) (pauli2A v)) (pauli2A w))).re =
      2 + 2 * (dot3 u v + dot3 v w + dot3 w u) ∧
    (Mat2G.trace (Mat2G.mul (Mat2G.mul (pauli2A u) (pauli2A v)) (pauli2A w))).im =
      2 * det3 u v w := by
  unfold pauli2A Mat2G.mul Mat2G.trace GaussInt.add GaussInt.mul dot3 det3
  dsimp
  refine ⟨by grind, by grind, by grind, by grind⟩

end QgkGdnSkiCore
