import Init

/-!
# GTZ(6,3) Real-vs-Complex Algebraic Barriers, Sign-Mixed Covering Obstruction,
# and Ferromagnetic Ising K_{1,3} Cumulant Obstruction

Standalone pure-`Init` Lean 4.37.1 module covering algebraic identities and finite computations, alongside Python checks. Trine/icosahedron/Ising graph connections are Python evidence, not formalized; the sign census assumes nonzero overlaps and uses cited Rankin and gauge reduction inputs.
1. Universal real-frame identities in `Z^3` (zero Bargmann phase defect `T^2 = m_ab m_bc m_ca`,
   exact 3x3 `det(Gram - s I)` expansion, universal 5-vector Grassmann-Plucker 3-term identity
   and zero Heron defect) contrasted with exact `trineDesign` determinants (`det K = 279936`,
   `det M = 128/243`, `det G_7 = 256/729` unit / `186624` raw, Heron defect `62208`).
2. Exhaustive `K_6` Seidel two-graph / Rankin positive-Bargmann pigeonhole theorem across all
   `2^10 = 1024` gauge-fixed switching classes: forbidding an all-negative `K_5` (Rankin's
   `d + 1 = 4` obtuse-vector bound in `R^3`) leaves `948` valid classes, every one of which
   contains at least `8` positive-Bargmann triples (`hist: 8:240, 10:392, 12:240, 14:60, 16:15, 20:1`).
3. Complete Sign-Mixed Covering Obstruction and exact rational refutation of the Plucker /
   Cauchy-Binet weighted average on the uniform integer real `(6,3)` Parseval frame
   `[(17,17,12), (17,-17,-12), (-17,-17,12), (-17,17,-12), (0,0,16), (0,0,18)]`: exact Parseval
   `1156 I_3`, `4` dominating triples in `T_-` (`Phi >= 2153/2000 > 1`), `0/12` dominating in `T_+`,
   and certified Cauchy-Binet average `<= -5987/361250 < -1/61 < 0`, paired with icosahedron
   (`T_+` domination) and split tetrahedron (`T_-` tie).
4. Ferromagnetic Ising quotient positivity (`Pal_1` universal nonnegativity, universal Lemma 5.2
   polynomial identity `(1-x)^2 sum_{k=0}^{n-1} (k+1) x^k = 1 - (n+1)x^n + n x^{n+1}`) and the
   exact `K_{1,3}` elementary-symmetric cumulant obstruction (`e_2(x)/(1-x)^2 = 2 - 2x` has
   negative `[x^1] = -2` while `Pal_1..4` stay strictly positive `>= 1`).
-/

namespace Gtz63SignMixedAndIsing

/-! ## Part I: Universal Real-Frame Identities & Exact Complex `trineDesign` Barriers -/

/-- Exact 3D integer vector. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def normSq3 (u : Vec3) : Int := dot3 u u
def sqOverlap (u v : Vec3) : Int := dot3 u v * dot3 u v
def bargmann (u v w : Vec3) : Int := dot3 u v * dot3 v w * dot3 w u

/-- Exact 3x3 determinant from rows `(a, b, c)`. -/
def det3 (a b c : Vec3) : Int :=
  a.x * (b.y * c.z - b.z * c.y)
  - a.y * (b.x * c.z - b.z * c.x)
  + a.z * (b.x * c.y - b.y * c.x)

/-- Exact 3x3 determinant of an explicit 9-entry matrix. -/
def det3m (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * (m11 * m22 - m12 * m21)
  - m01 * (m10 * m22 - m12 * m20)
  + m02 * (m10 * m21 - m11 * m20)

/-- Heron defect `4(a b + b c + c a) - (a + b + c)^2` (vanishes whenever `sqrt(a) +- sqrt(b) +- sqrt(c) = 0`). -/
def heronDefect (a b c : Int) : Int :=
  4 * (a * b + b * c + c * a) - (a + b + c) * (a + b + c)

/-- Universal real-only Bargmann identity: the phase defect `m_uv m_vw m_wu - T^2` vanishes
    identically on EVERY real triple `(u, v, w) ∈ Z^3` (whereas complex `trineDesign` has defect `3`). -/
theorem real_bargmann_phase_defect_zero (u v w : Vec3) :
    sqOverlap u v * sqOverlap v w * sqOverlap w u - bargmann u v w * bargmann u v w = 0 := by
  unfold sqOverlap bargmann dot3
  grind

/-- Universal scaled 3x3 `det(Gram(u, v, w) - s I)` expansion in terms of leverages,
    phase-free squared overlaps, and the signed Bargmann triple product `2 T(u, v, w)`. -/
theorem gram_minus_scalar_det_universal (u v w : Vec3) (s : Int) :
    det3m
      (normSq3 u - s) (dot3 u v) (dot3 u w)
      (dot3 v u) (normSq3 v - s) (dot3 v w)
      (dot3 w u) (dot3 w v) (normSq3 w - s) =
    (normSq3 u - s) * (normSq3 v - s) * (normSq3 w - s)
      - (normSq3 u - s) * sqOverlap v w
      - (normSq3 v - s) * sqOverlap w u
      - (normSq3 w - s) * sqOverlap u v
      + 2 * bargmann u v w := by
  unfold det3m normSq3 sqOverlap bargmann dot3
  grind

/-- Universal 5-vector Grassmann-Plucker 3-term identity in `Z^3`:
    `[v0,v1,v2][v0,v3,v4] - [v0,v1,v3][v0,v2,v4] + [v0,v1,v4][v0,v2,v3] = 0` for ALL `v0..v4`. -/
theorem grassmann_plucker_3term_universal (v0 v1 v2 v3 v4 : Vec3) :
    det3 v0 v1 v2 * det3 v0 v3 v4
    - det3 v0 v1 v3 * det3 v0 v2 v4
    + det3 v0 v1 v4 * det3 v0 v2 v3 = 0 := by
  unfold det3
  grind

/-- Algebraic identity: whenever `x - y + z = 0`, `heronDefect (x^2) (y^2) (z^2) = 0`. -/
theorem heron_defect_zero_of_sum_zero (x y z : Int) (h : x - y + z = 0) :
    heronDefect (x * x) (y * y) (z * z) = 0 := by
  unfold heronDefect
  have hy : y = x + z := by omega
  rw [hy]
  grind

/-- Universal zero Heron defect for EVERY 5-tuple of real vectors `(v0..v4) ∈ Z^3`. -/
theorem real_plucker_heron_defect_zero (v0 v1 v2 v3 v4 : Vec3) :
    let p1 := det3 v0 v1 v2 * det3 v0 v3 v4
    let p2 := det3 v0 v1 v3 * det3 v0 v2 v4
    let p3 := det3 v0 v1 v4 * det3 v0 v2 v3
    heronDefect (p1 * p1) (p2 * p2) (p3 * p3) = 0 := by
  exact heron_defect_zero_of_sum_zero _ _ _ (grassmann_plucker_3term_universal v0 v1 v2 v3 v4)

/-- Contrast: on complex `trineDesign` tuple `(3,0,1,2,4)` with squared Plucker lengths `(144,144,144)`,
    the Heron defect is strictly positive (`62208 = 2^8 * 3^5 > 0`). -/
theorem trine_heron_defect_pos :
    heronDefect 144 144 144 = 62208 ∧ 62208 = 2 ^ 8 * 3 ^ 5 := by decide

/-- Exact fraction-free Bareiss integer determinant (`O(n^3)`, instant on `6x6` and `7x7`). -/
def bareissElimRow (piv prevPiv : Int) (pivTail : List Int) (row : List Int) : List Int :=
  match row with
  | [] => []
  | r0 :: rTail =>
    List.zipWith (fun pVal rVal => (piv * rVal - r0 * pVal) / prevPiv) pivTail rTail

def detBareissAux : Nat → Int → List (List Int) → Int
  | 0, _, _ => 0
  | _, _, [] => 1
  | _, _, [[a]] => a
  | fuel + 1, prevPiv, (piv :: pivTail) :: rest =>
    if piv == 0 then 0
    else
      let nextMat := rest.map (bareissElimRow piv prevPiv pivTail)
      detBareissAux fuel piv nextMat
  | _, _, [] :: _ => 0

def detBareiss (m : List (List Int)) : Int := detBareissAux m.length 1 m

/-- Exact `6x6` integer squared-modulus matrix `K` of `trineDesign` (`6 I_3 + 3 J_3` blocks, `J_3` off-blocks). -/
def trineK : List (List Int) :=
  [ [9, 3, 3, 1, 1, 1],
    [3, 9, 3, 1, 1, 1],
    [3, 3, 9, 1, 1, 1],
    [1, 1, 1, 9, 3, 3],
    [1, 1, 1, 3, 9, 3],
    [1, 1, 1, 3, 3, 9] ]

/-- Exact `7x7` Veronese Gram matrix of `trineDesign` (scaled by `9`) augmented by real probe
    `v7 = (1,1,0)/sqrt(2)` (border entries `3 = 9 * (1/3)` and corner `9 = 9 * 1`). -/
def trineG7Scaled : List (List Int) :=
  [ [9, 3, 3, 1, 1, 1, 3],
    [3, 9, 3, 1, 1, 1, 3],
    [3, 3, 9, 1, 1, 1, 3],
    [1, 1, 1, 9, 3, 3, 3],
    [1, 1, 1, 3, 9, 3, 3],
    [1, 1, 1, 3, 3, 9, 3],
    [3, 3, 3, 3, 3, 3, 9] ]

/-- Exact integer eigenbasis factorization of `trineK`: `trineK * v_i = lam_i * v_i` with
    eigenvalues `{18, 12, 6, 6, 6, 6}` whose product is `18 * 12 * 6^4 = 279936`. -/
def matVecMul (m : List (List Int)) (v : List Int) : List Int :=
  m.map (fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0)

theorem trineK_eigen_spectrum :
    matVecMul trineK [1, 1, 1, 1, 1, 1] = [18, 18, 18, 18, 18, 18] ∧
    matVecMul trineK [1, 1, 1, -1, -1, -1] = [12, 12, 12, -12, -12, -12] ∧
    matVecMul trineK [1, -1, 0, 0, 0, 0] = [6, -6, 0, 0, 0, 0] ∧
    matVecMul trineK [1, 0, -1, 0, 0, 0] = [6, 0, -6, 0, 0, 0] ∧
    matVecMul trineK [0, 0, 0, 1, -1, 0] = [0, 0, 0, 6, -6, 0] ∧
    matVecMul trineK [0, 0, 0, 1, 0, -1] = [0, 0, 0, 6, 0, -6] ∧
    (18 : Int) * 12 * 6 * 6 * 6 * 6 = 279936 := by decide

/-- Exact Bareiss determinant `det(K) = 279936` (`det(M) = 128/243` for unit vectors). -/
theorem trineK_det_eq : detBareiss trineK = 279936 := by decide

theorem trineM_det_cleared : detBareiss trineK * 243 = 128 * (9 ^ 6) := by decide

/-- Exact Bareiss determinant `det(9 G_7^unit) = 1679616` (`= 6 * 279936`), giving
    `det(G_7^unit) = 256/729 > 0` and raw Frobenius `det(G_7^raw) = 186624 = 9^6 * (256/729)`. -/
theorem trineG7_det_scaled : detBareiss trineG7Scaled = 1679616 := by decide

theorem trineG7_unit_and_raw_reconcile :
    detBareiss trineG7Scaled * 729 = 256 * (9 ^ 7) ∧
    (9 ^ 6 : Int) * 256 = 186624 * 729 := by decide

/-- Supplied constants for `trineDesign` mixed-triple `(0,1,3)` tie-leg gap:
    `discriminantMinorSum = 7`, `Re T = 0 -> discriminantTie = -2`, while real positive pin `+2 sqrt(3)`
    exceeds `2` (`(2 sqrt(3))^2 = 12 > 4`). -/
theorem trine_mixed_triple_tie_gap :
    det3m 2 0 0 0 2 0 0 0 2 - 2 * 3 - 2 * 1 - 2 * 1 = -2 ∧
    (2 * 2 - 3) + (2 * 2 - 1) + (2 * 2 - 1) = 7 ∧
    (2 : Int) * 2 < 4 * 3 := by decide


/-! ## Part II: Exhaustive `K_6` Seidel Two-Graph / Rankin Positive-Bargmann Pigeonhole (`>= 8/20`) -/

/-- Fast straight-line bitwise evaluator for gauge-fixed `K_6` switching class `mask < 1024`:
    returns `(hasAllNegK5, posTripleCount)` in 20 boolean ops (zero `List` allocation). -/
def seidelEval (mask : Nat) : Bool × Nat :=
  let b0 := ((mask >>> 0) &&& 1) == 1
  let b1 := ((mask >>> 1) &&& 1) == 1
  let b2 := ((mask >>> 2) &&& 1) == 1
  let b3 := ((mask >>> 3) &&& 1) == 1
  let b4 := ((mask >>> 4) &&& 1) == 1
  let b5 := ((mask >>> 5) &&& 1) == 1
  let b6 := ((mask >>> 6) &&& 1) == 1
  let b7 := ((mask >>> 7) &&& 1) == 1
  let b8 := ((mask >>> 8) &&& 1) == 1
  let b9 := ((mask >>> 9) &&& 1) == 1
  -- Triangle signs (`true` = negative Bargmann product `-1`, `false` = positive `+1`):
  let t123 := xor (xor b0 b4) b1
  let t124 := xor (xor b0 b5) b2
  let t125 := xor (xor b0 b6) b3
  let t134 := xor (xor b1 b7) b2
  let t135 := xor (xor b1 b8) b3
  let t145 := xor (xor b2 b9) b3
  let t234 := xor (xor b4 b7) b5
  let t235 := xor (xor b4 b8) b6
  let t245 := xor (xor b5 b9) b6
  let t345 := xor (xor b7 b9) b8
  -- All-negative `K_5` check across all 6 five-subsets (forbidden in `R^3` by Rankin `d+1=4`):
  let neg0 := t123 && t124 && t125 && t134 && t135 && t145 && t234 && t235 && t245 && t345
  let neg1 := b4 && b5 && b6 && b7 && b8 && b9 && t234 && t235 && t245 && t345
  let neg2 := b1 && b2 && b3 && b7 && b8 && b9 && t134 && t135 && t145 && t345
  let neg3 := b0 && b2 && b3 && b5 && b6 && b9 && t124 && t125 && t145 && t245
  let neg4 := b0 && b1 && b3 && b4 && b6 && b8 && t123 && t125 && t135 && t235
  let neg5 := b0 && b1 && b2 && b4 && b5 && b7 && t123 && t124 && t134 && t234
  let hasNegK5 := neg0 || neg1 || neg2 || neg3 || neg4 || neg5
  let pos :=
    (if b0 then 0 else 1) + (if b1 then 0 else 1) + (if b2 then 0 else 1) +
    (if b3 then 0 else 1) + (if b4 then 0 else 1) + (if b5 then 0 else 1) +
    (if b6 then 0 else 1) + (if b7 then 0 else 1) + (if b8 then 0 else 1) +
    (if b9 then 0 else 1) + (if t123 then 0 else 1) + (if t124 then 0 else 1) +
    (if t125 then 0 else 1) + (if t134 then 0 else 1) + (if t135 then 0 else 1) +
    (if t145 then 0 else 1) + (if t234 then 0 else 1) + (if t235 then 0 else 1) +
    (if t245 then 0 else 1) + (if t345 then 0 else 1)
  (hasNegK5, pos)

def hasAllNegK5 (mask : Nat) : Bool := (seidelEval mask).1
def posTripleCount (mask : Nat) : Nat := (seidelEval mask).2

/-- Binary-tree universal quantifier over `[start, start + 2^k)` (depth `k`, zero `maxRecDepth` issue). -/
def allPow2 (p : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => p start
  | k + 1 => allPow2 p start k && allPow2 p (start + 2 ^ k) k

/-- Soundness of `allPow2`: `allPow2 p start k = true` implies `∀ m, start ≤ m < start + 2^k → p m = true`. -/
theorem allPow2_sound (p : Nat → Bool) :
    ∀ k start m : Nat, allPow2 p start k = true → start ≤ m → m < start + 2 ^ k → p m = true
  | 0, start, m, hall, hlo, hhi => by
    have hEq : m = start := by omega
    rw [hEq]
    exact hall
  | k + 1, start, m, hall, hlo, hhi => by
    unfold allPow2 at hall
    have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hall
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hmid : m < start + 2 ^ k
    · exact allPow2_sound p k start m hl hlo hmid
    · exact allPow2_sound p k (start + 2 ^ k) m hr (by omega) (by omega)

/-- Single-pass histogram summary across `2^k` switching classes. -/
structure SeidelStats where
  valid : Nat
  forbidden : Nat
  c8 : Nat
  c10 : Nat
  c12 : Nat
  c14 : Nat
  c16 : Nat
  c20 : Nat
  deriving DecidableEq, Repr

def SeidelStats.add (a b : SeidelStats) : SeidelStats where
  valid := a.valid + b.valid
  forbidden := a.forbidden + b.forbidden
  c8 := a.c8 + b.c8
  c10 := a.c10 + b.c10
  c12 := a.c12 + b.c12
  c14 := a.c14 + b.c14
  c16 := a.c16 + b.c16
  c20 := a.c20 + b.c20

def seidelLeaf (mask : Nat) : SeidelStats :=
  let (bad, pos) := seidelEval mask
  if bad then ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  else
    ⟨1, 0,
     if pos == 8 then 1 else 0,
     if pos == 10 then 1 else 0,
     if pos == 12 then 1 else 0,
     if pos == 14 then 1 else 0,
     if pos == 16 then 1 else 0,
     if pos == 20 then 1 else 0⟩

def seidelStatsPow2 (start : Nat) : Nat → SeidelStats
  | 0 => seidelLeaf start
  | k + 1 => (seidelStatsPow2 start k).add (seidelStatsPow2 (start + 2 ^ k) k)

theorem seidel_k6_min_8_check :
    allPow2 (fun m => hasAllNegK5 m || decide (posTripleCount m ≥ 8)) 0 10 = true := by decide

/-- Universal `K_6` Seidel Two-Graph / Rankin Positive-Bargmann Pigeonhole Theorem:
    For EVERY gauge-fixed switching class `m < 1024` avoiding an all-negative `K_5`,
    at least `8` of the `20` triples have strictly positive Bargmann product (`sigma = +1`). -/
theorem seidel_k6_rankin_min_8_universal (m : Nat) (hm : m < 1024) (hvalid : hasAllNegK5 m = false) :
    posTripleCount m ≥ 8 := by
  have h := allPow2_sound (fun x => hasAllNegK5 x || decide (posTripleCount x ≥ 8))
    10 0 m seidel_k6_min_8_check (Nat.zero_le m) (by simpa using hm)
  rw [hvalid, Bool.false_or] at h
  exact of_decide_eq_true h

/-- Exact single-pass census across all `2^10 = 1024` switching classes:
    `948` valid, `76` forbidden, exact positive-triple histogram `8:240, 10:392, 12:240, 14:60, 16:15, 20:1`. -/
theorem seidel_k6_full_census :
    seidelStatsPow2 0 10 = ⟨948, 76, 240, 392, 240, 60, 15, 1⟩ := by decide

theorem seidel_k6_census_totals :
    948 + 76 = 1024 ∧ 240 + 392 + 240 + 60 + 15 + 1 = 948 := by decide


/-! ## Part III: Complete Sign-Mixed Covering Obstruction & Plucker-Average Refutation -/

/-- All 20 unordered triples of `{0,1,2,3,4,5}`. -/
def allTriples6 : List (Nat × Nat × Nat) :=
  [ (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3), (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
    (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5), (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5) ]

/-- Uniform integer real `(6, 3)` Parseval frame `g_i = (sqrt(6)/34) * intFrameCol i` (`t_c = 1/6`). -/
def intFrameCol : Nat → Vec3
  | 0 => ⟨17, 17, 12⟩
  | 1 => ⟨17, -17, -12⟩
  | 2 => ⟨-17, -17, 12⟩
  | 3 => ⟨-17, 17, -12⟩
  | 4 => ⟨0, 0, 16⟩
  | _ => ⟨0, 0, 18⟩

def coord (v : Vec3) : Nat → Int
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

def frameOpEntry (r c : Nat) : Int :=
  coord (intFrameCol 0) r * coord (intFrameCol 0) c +
  coord (intFrameCol 1) r * coord (intFrameCol 1) c +
  coord (intFrameCol 2) r * coord (intFrameCol 2) c +
  coord (intFrameCol 3) r * coord (intFrameCol 3) c +
  coord (intFrameCol 4) r * coord (intFrameCol 4) c +
  coord (intFrameCol 5) r * coord (intFrameCol 5) c

/-- Exact matrix Parseval identity: `sum_{i=0}^5 col_i col_i^T = 1156 I_3` (`34^2 = 1156`),
    so `sum (1/6) g_i g_i^T = I_3` identically with zero floating-point error. -/
theorem int_frame_exact_parseval :
    frameOpEntry 0 0 = 1156 ∧ frameOpEntry 1 1 = 1156 ∧ frameOpEntry 2 2 = 1156 ∧
    frameOpEntry 0 1 = 0 ∧ frameOpEntry 0 2 = 0 ∧ frameOpEntry 1 2 = 0 := by decide

/-- Unscaled integer triple outer-product matrix `M_C = sum_{i in C} col_i col_i^T`,
    so `S_C = (3 / 578) * M_C`. -/
def tripleMatEntry (a b c r k : Nat) : Int :=
  coord (intFrameCol a) r * coord (intFrameCol a) k +
  coord (intFrameCol b) r * coord (intFrameCol b) k +
  coord (intFrameCol c) r * coord (intFrameCol c) k

def tripleDetM (a b c : Nat) : Int :=
  det3m
    (tripleMatEntry a b c 0 0) (tripleMatEntry a b c 0 1) (tripleMatEntry a b c 0 2)
    (tripleMatEntry a b c 1 0) (tripleMatEntry a b c 1 1) (tripleMatEntry a b c 1 2)
    (tripleMatEntry a b c 2 0) (tripleMatEntry a b c 2 1) (tripleMatEntry a b c 2 2)

/-- Cleared-denominator Sylvester leading principal minors of `3*q*M_C - 578*p*I` (`= 578*q*(S_C - (p/q) I)`). -/
def tripleShiftedM1 (a b c : Nat) (p q : Int) : Int :=
  3 * q * tripleMatEntry a b c 0 0 - 578 * p

def tripleShiftedM2 (a b c : Nat) (p q : Int) : Int :=
  let m00 := 3 * q * tripleMatEntry a b c 0 0 - 578 * p
  let m01 := 3 * q * tripleMatEntry a b c 0 1
  let m11 := 3 * q * tripleMatEntry a b c 1 1 - 578 * p
  m00 * m11 - m01 * m01

def tripleShiftedDet (a b c : Nat) (p q : Int) : Int :=
  det3m
    (3 * q * tripleMatEntry a b c 0 0 - 578 * p)
    (3 * q * tripleMatEntry a b c 0 1)
    (3 * q * tripleMatEntry a b c 0 2)
    (3 * q * tripleMatEntry a b c 1 0)
    (3 * q * tripleMatEntry a b c 1 1 - 578 * p)
    (3 * q * tripleMatEntry a b c 1 2)
    (3 * q * tripleMatEntry a b c 2 0)
    (3 * q * tripleMatEntry a b c 2 1)
    (3 * q * tripleMatEntry a b c 2 2 - 578 * p)

/-- Exact `det(S_C)` ratios across all 20 triples of `intFrameCol` (`4 + 4 + 4 + 8`). -/
theorem int_frame_det_classes :
    (∀ t ∈ [(0,1,2), (0,1,3), (0,2,3), (1,2,3)], 27 * 289 * tripleDetM t.1 t.2.1 t.2.2 = 7776 * 578 ^ 3) ∧
    (∀ t ∈ [(0,1,5), (0,3,5), (1,2,5), (2,3,5)], 27 * 289 * tripleDetM t.1 t.2.1 t.2.2 = 4374 * 578 ^ 3) ∧
    (∀ t ∈ [(0,1,4), (0,3,4), (1,2,4), (2,3,4)], 27 * 289 * tripleDetM t.1 t.2.1 t.2.2 = 3456 * 578 ^ 3) ∧
    (∀ t ∈ [(0,2,4), (1,3,4), (0,2,5), (1,3,5), (0,4,5), (1,4,5), (2,4,5), (3,4,5)],
      tripleDetM t.1 t.2.1 t.2.2 = 0) := by decide

/-- Exact Sylvester positive-definiteness certificate on triple `(0,1,2)`:
    `S_{012} - (2153/2000) I ≻ 0`, proving `Phi >= 2153/2000 > 1`. -/
theorem int_frame_dominates_strictly :
    tripleShiftedM1 0 1 2 2153 2000 > 0 ∧
    tripleShiftedM2 0 1 2 2153 2000 > 0 ∧
    tripleShiftedDet 0 1 2 2153 2000 > 0 := by decide

/-- Exact upper eigenvalue brackets on the 3 non-degenerate triple classes:
    Class A `< 5383/5000`, Class B `< 1211/1250`, Class C `< 7923/10000`. -/
theorem int_frame_upper_eigen_brackets :
    (tripleShiftedM1 0 1 2 5383 5000 > 0 ∧ tripleShiftedM2 0 1 2 5383 5000 > 0 ∧
      tripleShiftedDet 0 1 2 5383 5000 < 0) ∧
    (tripleShiftedM1 0 1 5 1211 1250 > 0 ∧ tripleShiftedM2 0 1 5 1211 1250 > 0 ∧
      tripleShiftedDet 0 1 5 1211 1250 < 0) ∧
    (tripleShiftedM1 0 1 4 7923 10000 > 0 ∧ tripleShiftedM2 0 1 4 7923 10000 > 0 ∧
      tripleShiftedDet 0 1 4 7923 10000 < 0) := by decide

/-- Exact rational refutation of the Plucker / Cauchy-Binet weighted average:
    weighted average of `lambda_min(S_C) - 1` is bounded above by `-5987/361250 < -1/61 < 0`
    while `Phi >= 2153/2000 > 1`. -/
theorem int_frame_refutes_plucker_average :
    let num : Int := 7776 * (5383 * 2 - 10000) + 4374 * (1211 * 8 - 10000) + 3456 * (7923 - 10000)
    let den : Int := (7776 + 4374 + 3456) * 10000
    num * 361250 = (-5987) * den ∧ num * 61 < (-1) * den := by decide

/-- Exact Sign-Mixed Covering Obstruction on `intFrameCol`:
    all 4 dominating triples lie in `T_-` (`T < 0`), while all 12 triples in `T_+` (`T > 0`) fail domination. -/
theorem int_frame_dominating_all_in_T_minus :
    (∀ t ∈ [(0,1,2), (0,1,3), (0,2,3), (1,2,3)],
      bargmann (intFrameCol t.1) (intFrameCol t.2.1) (intFrameCol t.2.2) < 0 ∧
      tripleShiftedDet t.1 t.2.1 t.2.2 1 1 > 0) := by decide

theorem int_frame_T_plus_zero_dominating :
    allTriples6.all (fun (a, b, c) =>
      if bargmann (intFrameCol a) (intFrameCol b) (intFrameCol c) > 0 then
        decide (tripleShiftedDet a b c 1 1 < 0)
      else true) = true ∧
    (allTriples6.foldl (fun acc (a, b, c) =>
      if bargmann (intFrameCol a) (intFrameCol b) (intFrameCol c) > 0 then acc + 1 else acc) 0) = 12 := by decide

/-- Split tetrahedron negative-pin tie (`det = 0` at negative pin vs `det = 4` at positive pin). -/
theorem split_tetra_pin_dichotomy :
    det3m 2 (-1) (-1) (-1) 2 (-1) (-1) (-1) 2 = 0 ∧
    det3m 2 1 1 1 2 1 1 1 2 = 4 := by decide

/-- Scalar inequalities used by the Python icosahedron positive-pin domination vs negative-pin non-domination check (`10` in `T_+`, `0` in `T_-`):
    `(15 - 3 sqrt 5)/5 > 1` (`100 > 45`) and `(15 - 6 sqrt 5)/5 < 1` (`100 < 180`). -/
theorem icosahedron_T_plus_dom_T_minus_fail :
    (15 - 5 : Int) ^ 2 > 9 * 5 ∧ (15 - 5 : Int) ^ 2 < 36 * 5 := by decide


/-! ## Part IV: Ferromagnetic Ising Quotient Positivity & `K_{1,3}` Cumulant Obstruction -/

/-- Exact `Pal_1^G` coefficient `[x^k] Pal_1^G(x)` for a weighted ferromagnetic graph with
    vertex weighted-degree list `degs`: counts vertices with `d_v > k`. -/
def pal1Coeff (degs : List Nat) (k : Nat) : Nat :=
  (degs.filter (fun d => decide (d > k))).length

/-- Universal `Pal_1` positivity (`≥ 1` whenever some vertex has `d_v > k`). -/
theorem pal1_pos_of_mem_gt (degs : List Nat) (k d : Nat) (hmem : d ∈ degs) (hgt : d > k) :
    pal1Coeff degs k ≥ 1 := by
  unfold pal1Coeff
  induction degs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.filter]
    cases hmem with
    | head =>
      have hdec : decide (d > k) = true := decide_eq_true hgt
      rw [hdec]
      simp
    | tail _ htl =>
      cases decide (a > k)
      · exact ih htl
      · simp

/-- Universal Lemma 5.2 algebraic identity (for all `n : Nat` and all `x : Int`):
    `(1 - x)^2 * sum_{k=0}^{n-1} (k + 1) x^k = 1 - (n + 1) x^n + n x^(n + 1)`. -/
def weightedGeomSum (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => weightedGeomSum x n + ((n + 1 : Nat) : Int) * x ^ n

theorem ising_lemma52_identity_universal (x : Int) : ∀ n : Nat,
    (1 - x) * (1 - x) * weightedGeomSum x n =
    1 - ((n + 1 : Nat) : Int) * x ^ n + (n : Int) * x ^ (n + 1)
  | 0 => by simp [weightedGeomSum]
  | n + 1 => by
    have ih := ising_lemma52_identity_universal x n
    unfold weightedGeomSum
    have hpow1 : x ^ (n + 1) = x ^ n * x := Int.pow_succ x n
    have hpow2 : x ^ (n + 1 + 1) = x ^ n * x * x := by rw [Int.pow_succ, Int.pow_succ]
    have hcast : ((n + 1 + 1 : Nat) : Int) = (n : Int) + 2 := by omega
    have hcast1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast1] at ih ⊢
    rw [hcast, hpow1, hpow2]
    grind

/-- Exact polynomial arithmetic over `Int` (ascending degree list) for `K_{1,3}` cumulant obstruction. -/
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (c : Int) (p : List Int) : List Int := p.map (fun a => c * a)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

/-- Exact `K_{1,3}` Moussa `xi`-expansion factorization:
    `e_1(x) = (1 - x)(4 + x + x^2)` and `e_2(x) = (1 - x)^2 (2 - 2x)` (`[x^1] = -2 < 0`!). -/
theorem k13_e1_factorization :
    polyMul [1, -1] [4, 1, 1] = [4, -3, 0, -1] := by decide

theorem k13_e2_negative_quotient_obstruction :
    polyMul (polyMul [1, -1] [1, -1]) [2, -2] = [2, -6, 6, -2] ∧ (-2 : Int) < 0 := by decide

def k13Pal1 : List Int := [4, 1, 1]
def k13Pal2 : List Int := [12, 12, 9, 2, 1]
def k13Pal3 : List Int := [40, 66, 60, 31, 15, 3, 1]
def k13Pal4 : List Int := [136, 304, 352, 264, 153, 60, 22, 4, 1]
def k13E2Q : List Int := [2, -2]

/-- Exact Newton identities for `K_{1,3}`: despite `e_2(x)/(1-x)^2 = 2 - 2x` having negative `[x^1] = -2`,
    all four power-sum quotients `Pal_1..4` remain strictly positive (`>= 1` at every coefficient). -/
theorem k13_newton_pal2_to_pal4_positive :
    polyAdd (polyMul k13Pal1 k13Pal1) (polyScale (-2) k13E2Q) = k13Pal2 ∧
    polyAdd (polyMul k13Pal1 k13Pal2) (polyScale (-1) (polyMul k13E2Q k13Pal1)) = k13Pal3 ∧
    polyAdd (polyMul k13Pal1 k13Pal3) (polyScale (-1) (polyMul k13E2Q k13Pal2)) = k13Pal4 ∧
    k13Pal1.all (· ≥ 1) = true ∧ k13Pal2.all (· ≥ 1) = true ∧
    k13Pal3.all (· ≥ 1) = true ∧ k13Pal4.all (· ≥ 1) = true := by decide

/-- Structural Ising counterexamples: `K_4` `Pal_1` weak-only tie (`0`), `K_4` `Pal_2` non-palindrome
    (`12 ≠ 16`), and `K_{1,4}` `Pal_2` non-unimodality (`14^2 - 15*17 = -59 < 0`). -/
theorem ising_structural_witnesses :
    (4 * 4 - 4 * 4 = (0 : Int)) ∧
    ((12 : Int) ≠ 16) ∧
    ((14 : Int) * 14 - 15 * 17 = -59) := by decide

end Gtz63SignMixedAndIsing
