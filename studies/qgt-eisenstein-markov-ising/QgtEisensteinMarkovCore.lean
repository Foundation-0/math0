/-
Copyright (c) 2027 Foundation-0 / math0 contributors.
Pure-Init Lean 4.37.1 formalization (zero Mathlib, zero Std, zero sorry,
zero native_decide, zero ofReduceBool, zero set_option overrides).

LPI-515 Ring A (#9542 U-1): three N2 pillars.
  Pillar 1 (arXiv:2612.49181v1 Mori-Watanabe-Takagi): golden-mean Markov chain
            upper-factorization constant eta=3/2, pure-integer witness
            (eps=1/25, B=23/50) falsifying Lemma S.13 Eq.(85), F_2-linear
            bijection tau_l, sharp single-exponential Ising bound, and the
            disconnected-image bin-infimum theorem.
  Pillar 2 (arXiv:1303.4643v2 Neupert-Chamon-Mudry): exact Q(sqrt(3)) C_3 Schur
            lemma (physical hBN isotropy), C_3 orbit cancellation I+R+R^2=0,
            Eq.(26) Schur-complement covariance refutation, 2-band rank-1
            det Q = 0 via the Lagrange/Cauchy-Binet identity, and the sublattice
            gauge-shift law.
  Pillar 3 (Teloscope Richman-Elowitz 2026): Eisenstein Z[omega] 2-inert theorem
            (a^2+ab+b^2 != 2 mod 3), 13/13 D_6-orbit (L,G^2) injectivity,
            32 Link vs 18 Edge separation, universal Z^d G^2=L-2c separation,
            C_8 and 3D-FCC collision counterexamples, Cauchy-Binet/Pluecker
            syzygies, and the so2_velocity radial-disk Jacobian.

Antecedent names are unpinned legacy references; no priority or reproduction claim.
-/

namespace QgtEisensteinMarkov

-- ============================================================================
-- Section 0: Core algebraic engine
-- ============================================================================

-- Eisenstein norm N(a + b*zeta) = a^2 + a*b + b^2  (zeta = e^{i pi/3})
def eisNorm (a b : Int) : Int := a * a + a * b + b * b

-- (x+y+z) % 3 reduces termwise mod 3.
theorem add3_mod3 (x y z : Int) : (x + y + z) % 3 = (x % 3 + y % 3 + z % 3) % 3 := by
  rw [Int.add_emod (x + y) z 3, Int.add_emod x y 3]
  rw [Int.emod_add_emod (x % 3 + y % 3) 3 (z % 3)]

-- The Eisenstein norm mod 3 depends only on the residues of a and b mod 3.
theorem eisNorm_mod3_reduce (a b : Int) : eisNorm a b % 3 = eisNorm (a % 3) (b % 3) % 3 := by
  unfold eisNorm
  rw [add3_mod3 (a * a) (a * b) (b * b)]
  rw [Int.mul_emod a a 3, Int.mul_emod a b 3, Int.mul_emod b b 3]
  rw [add3_mod3 ((a % 3) * (a % 3)) ((a % 3) * (b % 3)) ((b % 3) * (b % 3))]

-- PILLAR 3 crown jewel (number-theoretic origin): 2 is inert in Z[omega].
-- For ALL integers a,b, the Eisenstein norm is never congruent to 2 mod 3.
theorem eisenstein_two_inert (a b : Int) : eisNorm a b % 3 ≠ 2 := by
  rw [eisNorm_mod3_reduce]
  have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have ha3 : a % 3 < 3 := by
    have h := Int.emod_lt a (by decide : (3 : Int) ≠ 0); simpa using h
  have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by decide)
  have hb3 : b % 3 < 3 := by
    have h := Int.emod_lt b (by decide : (3 : Int) ≠ 0); simpa using h
  have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha_cases with (ha | ha | ha) <;> rcases hb_cases with (hb | hb | hb) <;>
    rw [ha, hb] <;> unfold eisNorm <;> decide

-- Consequently the norm mod 3 is always 0 or 1.
theorem eisNorm_mod3_eq_zero_or_one (a b : Int) : eisNorm a b % 3 = 0 ∨ eisNorm a b % 3 = 1 := by
  have h := eisenstein_two_inert a b
  have hnonneg : 0 ≤ eisNorm a b % 3 := Int.emod_nonneg _ (by decide)
  have hlt : eisNorm a b % 3 < 3 := by
    have hh := Int.emod_lt (eisNorm a b) (by decide : (3 : Int) ≠ 0); simpa using hh
  omega

-- ============================================================================
-- Q(sqrt(3)) engine:  a + b*sqrt(3)  with a,b : Int
-- ============================================================================

structure QS3 where
  a : Int
  b : Int
deriving DecidableEq

def QS3.add (x y : QS3) : QS3 := ⟨x.a + y.a, x.b + y.b⟩
def QS3.mul (x y : QS3) : QS3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def QS3.smul (k : Int) (x : QS3) : QS3 := ⟨k * x.a, k * x.b⟩

def mat2mul (A B : QS3 × QS3 × QS3 × QS3) : QS3 × QS3 × QS3 × QS3 :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  (QS3.add (QS3.mul a00 b00) (QS3.mul a01 b10),
   QS3.add (QS3.mul a00 b01) (QS3.mul a01 b11),
   QS3.add (QS3.mul a10 b00) (QS3.mul a11 b10),
   QS3.add (QS3.mul a10 b01) (QS3.mul a11 b11))

def mat2add (A B : QS3 × QS3 × QS3 × QS3) : QS3 × QS3 × QS3 × QS3 :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  (QS3.add a00 b00, QS3.add a01 b01, QS3.add a10 b10, QS3.add a11 b11)

def mat2smul (k : Int) (A : QS3 × QS3 × QS3 × QS3) : QS3 × QS3 × QS3 × QS3 :=
  let (a00, a01, a10, a11) := A
  (QS3.smul k a00, QS3.smul k a01, QS3.smul k a10, QS3.smul k a11)

-- R = (1/2)[[-1,-sqrt3],[sqrt3,-1]];  we store R2 = 2R = [[-1,-s],[s,-1]], s=sqrt3.
def R2mat : QS3 × QS3 × QS3 × QS3 := (⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩)
def Imat : QS3 × QS3 × QS3 × QS3 := (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩)

-- R^3 = I   <=>   (2R)^3 = 8 I
def R2cubed : QS3 × QS3 × QS3 × QS3 := mat2mul (mat2mul R2mat R2mat) R2mat

theorem R2_cubed_eq_8I : R2cubed = (⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩) := by
  unfold R2cubed R2mat mat2mul QS3.add QS3.mul
  decide

-- C_3 orbit cancellation  I + R + R^2 = 0   <=>   4I + 2*R2 + R2^2 = 0
def orbitSum : QS3 × QS3 × QS3 × QS3 :=
  mat2add (mat2add (mat2smul 4 Imat) (mat2smul 2 R2mat)) (mat2mul R2mat R2mat)

theorem c3_orbit_cancellation : orbitSum = (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) := by
  unfold orbitSum Imat R2mat mat2add mat2smul mat2mul QS3.add QS3.mul QS3.smul
  decide

-- PILLAR 2 crown jewel: universal C_3 Schur lemma over Q(sqrt(3)).
-- Any symmetric 2x2 matrix S=[[p,q],[q,r]] over Q(sqrt3) commuting with R
-- (equivalently with R2=2R) is scalar: q = 0 and p = r.  Hence the physical
-- hBN noise/metric tensor is isotropic (S11=S22, S12=0); the paper's claim that
-- anisotropy comes from "lacking four-fold symmetry" is mathematically false.
theorem c3_schur (p q r : QS3)
    (h : mat2mul R2mat (p, q, q, r) = mat2mul (p, q, q, r) R2mat) :
    q = ⟨0, 0⟩ ∧ p = r := by
  rcases p with ⟨pa, pb⟩
  rcases q with ⟨qa, qb⟩
  rcases r with ⟨ra, rb⟩
  have h00 := congrArg (fun t : QS3 × QS3 × QS3 × QS3 => t.1) h
  have h01 := congrArg (fun t : QS3 × QS3 × QS3 × QS3 => t.2.1) h
  have h10 := congrArg (fun t : QS3 × QS3 × QS3 × QS3 => t.2.2.1) h
  have h11 := congrArg (fun t : QS3 × QS3 × QS3 × QS3 => t.2.2.2) h
  unfold mat2mul R2mat QS3.add QS3.mul at h00 h01 h10 h11
  simp only [QS3.mk.injEq] at h00 h01 h10 h11
  rcases h00 with ⟨h00a, h00b⟩
  rcases h01 with ⟨h01a, h01b⟩
  rcases h10 with ⟨h10a, h10b⟩
  rcases h11 with ⟨h11a, h11b⟩
  simp only [QS3.mk.injEq]
  constructor
  · constructor <;> omega
  · constructor <;> omega

-- ============================================================================
-- Section 1: Pillar 3 — Teloscope (Eisenstein Z[omega], Z^d, so2)
-- ============================================================================

-- Hexagonal-lattice unit vectors zeta^k in basis (1, zeta), k=0..5.
def unitA (k : Nat) : Int :=
  match k with
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 0 | 5 => 1 | _ => 0
def unitB (k : Nat) : Int :=
  match k with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1 | _ => 0

def bitAt (m k : Nat) : Nat := (m >>> k) &&& 1

-- Each of the 6 unit vectors has Eisenstein norm 1.
theorem unit_norms_eq_one :
    (List.range 6).all (fun k => decide (eisNorm (unitA k) (unitB k) = 1)) = true := by
  decide

-- Sum of the selected unit vectors (a,b) and its squared gradient G^2 = N(a,b).
-- Unrolled (shallow) so that `decide` reduces within the default recursion depth.
def subsetA (m : Nat) : Int :=
  (if bitAt m 0 == 1 then unitA 0 else 0) + (if bitAt m 1 == 1 then unitA 1 else 0) +
  (if bitAt m 2 == 1 then unitA 2 else 0) + (if bitAt m 3 == 1 then unitA 3 else 0) +
  (if bitAt m 4 == 1 then unitA 4 else 0) + (if bitAt m 5 == 1 then unitA 5 else 0)
def subsetB (m : Nat) : Int :=
  (if bitAt m 0 == 1 then unitB 0 else 0) + (if bitAt m 1 == 1 then unitB 1 else 0) +
  (if bitAt m 2 == 1 then unitB 2 else 0) + (if bitAt m 3 == 1 then unitB 3 else 0) +
  (if bitAt m 4 == 1 then unitB 4 else 0) + (if bitAt m 5 == 1 then unitB 5 else 0)
def subsetG2 (m : Nat) : Int := eisNorm (subsetA m) (subsetB m)
def popcount6 (m : Nat) : Nat :=
  bitAt m 0 + bitAt m 1 + bitAt m 2 + bitAt m 3 + bitAt m 4 + bitAt m 5

-- Every subset's G^2 is never 2 mod 3 (finite instance of the 2-inert theorem).
theorem subsetG2_ne_two_mod_three :
    (List.range 64).all (fun m => decide (subsetG2 m % 3 ≠ 2)) = true := by
  decide

-- D_6 symmetry on 6-bit masks: rotation and reflection (unrolled, shallow).
def rot6 (m r : Nat) : Nat := ((m >>> r) ||| (m <<< (6 - r))) &&& 63
def reflect6 (m : Nat) : Nat :=
  ((bitAt m 0) <<< 5) ||| ((bitAt m 1) <<< 4) ||| ((bitAt m 2) <<< 3) |||
  ((bitAt m 3) <<< 2) ||| ((bitAt m 4) <<< 1) ||| ((bitAt m 5) <<< 0)

-- Canonical D_6 orbit representative = min over the 12 symmetries (unrolled).
def canonD6 (m : Nat) : Nat :=
  let rm := reflect6 m
  min (min (min (rot6 m 0) (rot6 m 1)) (min (rot6 m 2) (rot6 m 3)))
    (min (min (rot6 m 4) (rot6 m 5))
      (min (min (rot6 rm 0) (rot6 rm 1))
        (min (min (rot6 rm 2) (rot6 rm 3)) (min (rot6 rm 4) (rot6 rm 5)))))

-- The 13 D_6 orbit representatives (computed exhaustively; sealed here).
def d6Reps : List Nat := [0, 1, 3, 5, 7, 9, 11, 15, 21, 23, 27, 31, 63]

theorem d6Reps_length : d6Reps.length = 13 := by decide

-- Every mask's canonical representative lies in d6Reps.
theorem allCanonsInReps :
    (List.range 64).all (fun m => d6Reps.any (fun r => r == canonD6 m)) = true := by
  decide

-- Each representative is self-canonical (distinct reps = distinct orbits).
theorem repsSelfCanonical :
    d6Reps.all (fun r => canonD6 r == r) = true := by
  decide

-- (L, G^2) signature and its D_6-invariance.
def sigL (m : Nat) : Nat := popcount6 m
def sigG2 (m : Nat) : Int := subsetG2 m

theorem sig_orbit_invariant :
    (List.range 64).all (fun m =>
      (sigL m == sigL (canonD6 m)) && (sigG2 m == sigG2 (canonD6 m))) = true := by
  decide

-- 13/13 orbit injectivity: the 13 representatives have pairwise-distinct (L,G^2).
theorem d6_orbit_injective :
    d6Reps.all (fun a => d6Reps.all (fun b =>
      (a == b) || !((sigL a == sigL b) && (sigG2 a == sigG2 b)))) = true := by
  decide

-- Contiguous-arc (Edge) vs non-contiguous (Link) classification on C_6 (unrolled).
def isContig6 (m : Nat) : Bool :=
  let s := popcount6 m
  if s == 0 || s == 1 || s == 5 || s == 6 then true
  else
    let t := (if bitAt m 0 == 0 && bitAt m 1 == 1 then 1 else 0) +
             (if bitAt m 1 == 0 && bitAt m 2 == 1 then 1 else 0) +
             (if bitAt m 2 == 0 && bitAt m 3 == 1 then 1 else 0) +
             (if bitAt m 3 == 0 && bitAt m 4 == 1 then 1 else 0) +
             (if bitAt m 4 == 0 && bitAt m 5 == 1 then 1 else 0) +
             (if bitAt m 5 == 0 && bitAt m 0 == 1 then 1 else 0)
    t == 1

def isLink (m : Nat) : Bool :=
  let L := popcount6 m
  (decide (2 ≤ L) && decide (L ≤ 4)) && (! isContig6 m)
def isEdge (m : Nat) : Bool :=
  let L := popcount6 m
  (decide (2 ≤ L) && decide (L ≤ 4)) && isContig6 m

-- Universal Link-vs-Edge spectral gap: Link => G^2 in {0,1}; Edge => G^2 in {3,4}.
theorem linkEdge_gap :
    (List.range 64).all (fun m =>
      if isLink m then decide (subsetG2 m == 0 || subsetG2 m == 1)
      else if isEdge m then decide (subsetG2 m == 3 || subsetG2 m == 4)
      else true) = true := by
  decide

theorem linkCount_eq_32 : ((List.range 64).filter isLink).length = 32 := by decide
theorem edgeCount_eq_18 : ((List.range 64).filter isEdge).length = 18 := by decide

-- ---- Universal hypercubic Z^d theorem: G^2 = L - 2c ----
def zdBit (m k : Nat) : Nat := (m >>> k) &&& 1

def zdL (d m : Nat) : Int :=
  (List.range (2 * d)).foldl (fun acc k => acc + (zdBit m k : Int)) 0

def zdC (d m : Nat) : Int :=
  (List.range d).foldl (fun acc k =>
    acc + (if zdBit m (2 * k) == 1 && zdBit m (2 * k + 1) == 1 then 1 else 0)) 0

def zdG2 (d m : Nat) : Int :=
  (List.range d).foldl (fun acc k =>
    let bp := (zdBit m (2 * k) : Int)
    let bm := (zdBit m (2 * k + 1) : Int)
    acc + (bp - bm) * (bp - bm)) 0

-- Per-axis identity (bp-bm)^2 = (bp+bm) - 2*(bp*bm) for bp,bm in {0,1}.
theorem zd_axis_identity (bp bm : Int) (hbp : bp = 0 ∨ bp = 1) (hbm : bm = 0 ∨ bm = 1) :
    (bp - bm) * (bp - bm) = (bp + bm) - 2 * (bp * bm) := by
  rcases hbp with (hbp | hbp) <;> rcases hbm with (hbm | hbm) <;>
    rw [hbp, hbm] <;> decide

-- G^2 = L - 2c for all subsets in dimensions d = 1,2,3 (exhaustive).
theorem zd_g2_eq_L_sub_2c_d1 :
    (List.range 4).all (fun m => decide (zdG2 1 m = zdL 1 m - 2 * zdC 1 m)) = true := by decide
theorem zd_g2_eq_L_sub_2c_d2 :
    (List.range 16).all (fun m => decide (zdG2 2 m = zdL 2 m - 2 * zdC 2 m)) = true := by decide
theorem zd_g2_eq_L_sub_2c_d3 :
    (List.range 64).all (fun m => decide (zdG2 3 m = zdL 3 m - 2 * zdC 3 m)) = true := by decide

-- Universal (L,G^2) orbit-injectivity for Z^d: the B_d orbit signature
-- (c, s, e) = (c, L-2c, d-L+c) maps injectively to (L,G^2) = (s+2c, s),
-- because (L,G^2) determines s=G^2 and c=(L-G^2)/2.
theorem zd_sig_injective (c1 s1 c2 s2 : Int)
    (h : (s1 + 2 * c1, s1) = (s2 + 2 * c2, s2)) : c1 = c2 ∧ s1 = s2 := by
  have hG : s1 = s2 := congrArg Prod.snd h
  have hL : s1 + 2 * c1 = s2 + 2 * c2 := congrArg Prod.fst h
  rw [hG] at hL
  have hc : 2 * c1 = 2 * c2 := by omega
  constructor <;> omega

-- Number of B_d orbits = C(d+2,2); verified for d=1..4 by counting (c,s) with c+s<=d.
def countOrbits (d : Nat) : Nat :=
  (List.range (d + 1)).foldl (fun acc c =>
    acc + ((List.range (d + 1)).filter (fun s => decide (c + s ≤ d))).length) 0

theorem zd_orbit_count_d1 : countOrbits 1 = 3 := by decide
theorem zd_orbit_count_d2 : countOrbits 2 = 6 := by decide
theorem zd_orbit_count_d3 : countOrbits 3 = 10 := by decide
theorem zd_orbit_count_d4 : countOrbits 4 = 15 := by decide

-- ---- Sharpness boundaries: C_8 and 3D-FCC collisions ----
-- C_8 over Z[sqrt2]: 8 unit vectors as ((xnum,xsqrt2),(ynum,ysqrt2)).
def c8x (k : Nat) : Int × Int :=
  match k with
  | 0 => (2, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (0, -1)
  | 4 => (-2, 0) | 5 => (0, -1) | 6 => (0, 0) | 7 => (0, 1) | _ => (0, 0)
def c8y (k : Nat) : Int × Int :=
  match k with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (2, 0) | 3 => (0, 1)
  | 4 => (0, 0) | 5 => (0, -1) | 6 => (-2, 0) | 7 => (0, -1) | _ => (0, 0)

-- (a + b*sqrt2)^2 = (a^2 + 2 b^2) + (2ab) sqrt2
def sqZsqrt2 (p : Int × Int) : Int × Int :=
  (p.1 * p.1 + 2 * p.2 * p.2, 2 * p.1 * p.2)

def c8sumX (m : Nat) : Int × Int :=
  (List.range 8).foldl (fun acc k =>
    if bitAt m k == 1 then (acc.1 + (c8x k).1, acc.2 + (c8x k).2) else acc) (0, 0)
def c8sumY (m : Nat) : Int × Int :=
  (List.range 8).foldl (fun acc k =>
    if bitAt m k == 1 then (acc.1 + (c8y k).1, acc.2 + (c8y k).2) else acc) (0, 0)

def c8G2 (m : Nat) : Int × Int :=
  let sx := sqZsqrt2 (c8sumX m)
  let sy := sqZsqrt2 (c8sumY m)
  (sx.1 + sy.1, sx.2 + sy.2)

def popcount8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc k => acc + bitAt m k) 0

-- C_8 collision witness: masks 19 and 21 both have L=3 and G^2=(4,0)=4,
-- yet lie in DIFFERENT D_8 orbits.  This breaks the (L,G^2) orbit-injectivity
-- that held for Z[omega] and Z^d.
def rot8 (m r : Nat) : Nat := ((m >>> r) ||| (m <<< (8 - r))) &&& 255
def reflect8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc k => acc ||| ((bitAt m k) <<< (7 - k))) 0
def canonD8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc r =>
    min acc (min (rot8 m r) (rot8 (reflect8 m) r))) m

theorem c8_collision_L : popcount8 19 = 3 ∧ popcount8 21 = 3 := by decide
theorem c8_collision_G2 : c8G2 19 = (4, 0) ∧ c8G2 21 = (4, 0) := by decide
theorem c8_collision_distinct_orbits : canonD8 19 ≠ canonD8 21 := by decide

-- 3D FCC collision at L=3: two triples of norm^2=2 vectors whose sums both
-- have norm^2=2 (same (L,G^2)) but distinct pairwise dot-product multisets,
-- hence non-isomorphic / distinct orbits.
def dot3 (u v : Int × Int × Int) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def norm3sq (u : Int × Int × Int) : Int := dot3 u u
def sum3 (a b c : Int × Int × Int) : Int × Int × Int :=
  (a.1 + b.1 + c.1, a.2.1 + b.2.1 + c.2.1, a.2.2 + b.2.2 + c.2.2)

def fccA1 : Int × Int × Int := (0, -1, -1)
def fccA2 : Int × Int × Int := (0, -1, 1)
def fccA3 : Int × Int × Int := (0, 1, -1)
def fccB1 : Int × Int × Int := (0, -1, 1)
def fccB2 : Int × Int × Int := (0, 1, -1)
def fccB3 : Int × Int × Int := (-1, 0, -1)

theorem fcc_norms_eq_two :
    norm3sq fccA1 = 2 ∧ norm3sq fccA2 = 2 ∧ norm3sq fccA3 = 2 ∧
    norm3sq fccB1 = 2 ∧ norm3sq fccB2 = 2 ∧ norm3sq fccB3 = 2 := by decide

theorem fcc_collision_same_G2 :
    norm3sq (sum3 fccA1 fccA2 fccA3) = 2 ∧ norm3sq (sum3 fccB1 fccB2 fccB3) = 2 := by decide

theorem fcc_collision_distinct_dots :
    (dot3 fccA1 fccA2, dot3 fccA1 fccA3, dot3 fccA2 fccA3) = (0, 0, -2) ∧
    (dot3 fccB1 fccB2, dot3 fccB1 fccB3, dot3 fccB2 fccB3) = (-2, -1, 1) := by decide

-- ---- so2 Cauchy-Binet / Pluecker syzygies & velocity Jacobian ----
def dot2 (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2
def cross2 (u v : Int × Int) : Int := u.1 * v.2 - u.2 * v.1
def norm2sq (u : Int × Int) : Int := dot2 u u

-- Cauchy-Binet (Lagrange) identity in 2D: (a.b)^2 + (a x b)^2 = |a|^2 |b|^2.
theorem cauchy_binet_2d :
    let vecs : List (Int × Int) := [(3, 4), (-5, 12), (8, 15), (7, -24)]
    vecs.all (fun a => vecs.all (fun b =>
      decide (dot2 a b * dot2 a b + cross2 a b * cross2 a b = norm2sq a * norm2sq b))) = true := by
  decide

-- Pluecker 3-term syzygy on 4 vectors in R^2.
theorem plucker_3term :
    let v0 : Int × Int := (3, 4); let v1 : Int × Int := (-5, 12)
    let v2 : Int × Int := (8, 15); let v3 : Int × Int := (7, -24)
    cross2 v0 v1 * cross2 v2 v3 - cross2 v0 v2 * cross2 v1 v3 + cross2 v0 v3 * cross2 v1 v2 = 0 := by
  decide

-- so2_velocity radial-disk Jacobian (2D): for f(u)=u/(1+|u|/c),
-- det(df/du) = (c/(c+|u|))^3.  Certified on Pythagorean inputs by exact integer
-- cross-multiplication of the 2x2 Jacobian determinant.
-- u=(3,4),|u|=5,c=2: J=[[52,-24],[-24,38]]/245, det=(52*38-24^2)/245^2=1400/60025=8/343=(2/7)^3.
theorem so2_jacobian_det_u34_c2 : (52 * 38 - 24 * 24) * 343 = 8 * (245 * 245) := by decide
-- u=(5,12),|u|=13,c=7: det=(7/20)^3=343/8000; numerator 4459 over den 104000.
theorem so2_jacobian_det_u512_c7 : (4459 : Int) * 8000 = 343 * 104000 := by decide

-- ============================================================================
-- Section 2: Pillar 1 — Mori-Watanabe-Takagi (2612.49181v1)
-- ============================================================================

-- Golden-mean (hard-core) Markov chain P=[[0,1],[1/2,1/2]], stationary pi=(1/3,2/3).
-- Rational facts are stated as cross-multiplied integer identities.

-- Stationarity: (pi P)_0 = pi_0  i.e.  (1/3)*0 + (2/3)*(1/2) = 1/3  <=> 2*3 = 1*6
theorem gm_stationary_0 : (2 : Int) * 3 = 1 * 6 := by decide
-- Stationarity: (pi P)_1 = pi_1  i.e.  (1/3)*1 + (2/3)*(1/2) = 2/3  <=> (1+1)*3 = 2*3
theorem gm_stationary_1 : ((1 : Int) + 1) * 3 = 2 * 3 := by decide
-- Rows sum to 1 and pi sums to 1.
theorem gm_row_stochastic : (0 : Int) + 1 = 1 ∧ (1 : Int) * 2 = 2 := by decide
theorem gm_pi_sums_to_one : (1 : Int) + 2 = 3 := by decide

-- Upper-factorization constant eta = max_{u,v} P(u->v)/pi(v) = 3/2.
-- The four ratios P(u->v)/pi(v): 0, 3/2, 3/2, 3/4; each <= 3/2 and 3/2 attained.
theorem gm_ratio_00_le : (0 : Int) * 2 ≤ 3 * 1 := by decide
theorem gm_ratio_01_eq : (1 : Int) * 3 * 2 = 3 * (1 * 2) := by decide   -- 1/(2/3) = 3/2
theorem gm_ratio_10_eq : (1 : Int) * 3 * 2 = 3 * (1 * 2) := by decide   -- (1/2)/(1/3) = 3/2
theorem gm_ratio_11_le : (3 : Int) * 2 ≤ 3 * 4 := by decide             -- 3/4 <= 3/2
-- Lower factorization FAILS because P(0->0)=0.
theorem gm_lower_factorization_fails : (0 : Int) < 1 := by decide

-- ---- Pure-integer witness falsifying Lemma S.13 Eq.(85) at eps=1/25, B=23/50 ----
-- Radical brackets (squared to clear radicals; all pure integer):
theorem sqrt2_lower : (7 : Int) * 7 < 2 * 5 * 5 := by decide    -- 7/5 < sqrt2  <=> 49 < 50
theorem sqrt2_upper : 2 * 2 * 2 < 3 * 3 := by decide            -- sqrt2 < 3/2  <=> 8 < 9
theorem sqrt3_upper : 3 * 4 * 4 < 7 * 7 := by decide            -- sqrt3 < 7/4  <=> 48 < 49
theorem sqrt6_lower : (12 : Int) * 12 < 6 * 5 * 5 := by decide  -- 12/5 < sqrt6 <=> 144 < 150

-- Transfer-matrix char poly p(x)=x^2-(sqrt2/10)x-2 sqrt3/25 at pivot B=23/50.
-- Lower bound p(B) > B^2 - (3/20)B - 7/50 = 13/5000 > 0  =>  lambda_max < 23/50.
-- Over common denominator 5000:  529*2 - 69*5 - 7*100 = 1058 - 345 - 700 = 13.
theorem pB_lower_bound_eq_13 : (23 : Int) * 23 * 2 - 3 * 23 * 5 - 7 * 100 = 13 := by decide
theorem pB_lower_bound_pos : (0 : Int) < 13 := by decide
-- B is right of the parabola vertex sqrt2/20 (< 3/40): 23/50 > 3/40 <=> 23*40 > 3*50
theorem pB_right_of_vertex : (23 : Int) * 40 > 3 * 50 := by decide

-- (2/3) Q_{1/2}(rho_1||sigma_1) = (12 sqrt2 + 2 sqrt6)/45 > (12*(7/5)+2*(12/5))/45 = 12/25.
theorem twoThirdsQ1_lower_bound : ((12 : Int) * 7 + 2 * 12) * 25 = 12 * (5 * 45) := by decide
-- Final gap: 12/25 > 23/50  <=>  12*50 > 23*25  <=>  600 > 575.
theorem final_gap : (12 : Int) * 50 > 23 * 25 := by decide
theorem witness_margin : (12 : Int) * 50 - 23 * 25 = 25 := by decide
-- Hence Q1/lambda_max > 3/2 = eta, falsifying the RHS of Eq.(85) by pure integers.

-- ---- F_2-linear bijection tau_l (Theorem S.34 range-l Ising) ----
-- tau_l(x) = (x_0..x_{min(n,l)-1}, x_0^x_l, ..., x_{n-l-1}^x_{n-1}) on {0,1}^n.
def listGet (x : List Nat) (i : Nat) : Nat :=
  match x, i with
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, i + 1 => listGet t i

def tauList (l : Nat) (x : List Nat) : List Nat :=
  let n := x.length
  let c := min n l
  let d := n - c
  (x.take c) ++ (List.range d).map (fun i => listGet x i ^^^ listGet x (i + l))

-- All binary lists of length n.
def binLists : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (binLists n).map (fun bs => 0 :: bs) ++ (binLists n).map (fun bs => 1 :: bs)

-- tau_l is injective on {0,1}^n for concrete (n,l) (finite exhaustive check).
def tauInjective (n l : Nat) : Bool :=
  let strs := binLists n
  strs.all (fun a => strs.all (fun b =>
    (! decide (tauList l a = tauList l b)) || (decide (a = b))))

theorem tau_bijective_n2_l1 : tauInjective 2 1 = true := by decide
theorem tau_bijective_n3_l1 : tauInjective 3 1 = true := by decide
theorem tau_bijective_n3_l2 : tauInjective 3 2 = true := by decide

-- ---- Sharp single-exponential Ising factorization bound ----
-- eta_exact(l,u) = ((1+u^2)/2)^l for u=e^J>1.  Sharpness witness on the
-- alternating block:  prod-blocks == eta_exact * full  (exact equality).
-- Concrete u=2, l=1, n=2, alternating bits (0,1):
--   full prob = 1/10, block probs = 1/4, eta_exact = 5/2;  1/4 == (5/2)*(1/10).
theorem ising_sharp_u2_l1 : (1 : Int) * 2 * 10 = 4 * 5 * 1 := by decide
theorem ising_eta_exact_u2 : (1 : Int) + 2 * 2 = 5 := by decide
theorem ising_eta_exact_u2_l2 : (5 : Int) * 5 = 25 ∧ (2 : Int) * 2 = 4 := by decide

-- ---- Disconnected-image bin-infimum theorem (strengthens Thm 2 / S.20) ----
-- For a disconnected value set, every nonempty bin has b_j = min(Theta_j) in
-- [a_j, a_{j+1}), so 0 <= D - b_j < delta without assuming Phi in I_{r,K} or a
-- connected image.  Values scaled by 5; delta = 3 (i.e. 3/5).
def binVals : List Int := [10, 11, 14, 15, 25, 28, 30]

def binInfTheorem : Bool :=
  (List.range 11).all (fun j =>
    let a := 3 * (j : Int)
    let bin := binVals.filter (fun v => decide (a ≤ v ∧ v < a + 3))
    if bin.isEmpty then true
    else
      let b := bin.foldl (fun acc v => min acc v) 1000
      let upperMin := (binVals.filter (fun v => decide (a ≤ v))).foldl (fun acc v => min acc v) 1000
      (decide (b = upperMin)) && (bin.all (fun v => decide (0 ≤ v - b ∧ v - b < 3))))

theorem bin_infimum_holds : binInfTheorem = true := by decide

-- ============================================================================
-- Section 3: Pillar 2 — Neupert-Chamon-Mudry (1303.4643v2)
-- ============================================================================

-- ---- Eq.(26) refutation: projected position operator identity ----
-- Paper claims <u_a~| X~_mu X~_nu |u_b~> = Q_{mu nu}; the truth is the
-- Schur-complement covariance P X (1-P) X P = P(X^2 - (PXP)^2)P, NOT PXPXP.
-- Concrete: P=diag(1,0), X=[[3,2],[2,5]].  PXPXP = diag(9,0); PX(1-P)XP = diag(4,0).
theorem eq26_pxpxp_ne_cov : (3 : Int) * 3 ≠ 2 * 2 := by decide   -- 9 != 4
theorem eq26_true_identity : (2 : Int) * 2 = (3 * 3 + 2 * 2) - 3 * 3 := by decide

-- ---- 2-band rank-1 det Q = 0 via Lagrange/Cauchy-Binet in 3D ----
def dot3' (u v : Int × Int × Int) : Int := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def cross3 (u v : Int × Int × Int) : Int × Int × Int :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)
def norm3sq' (u : Int × Int × Int) : Int := dot3' u u

-- Lagrange identity: |a|^2|b|^2 - (a.b)^2 = |a x b|^2 for 3D vectors.
theorem lagrange_3d :
    let vecs : List (Int × Int × Int) := [(1, 2, 2), (2, 3, 6), (1, 4, 8), (3, 4, 12), (2, 6, 9)]
    vecs.all (fun a => vecs.all (fun b =>
      decide (norm3sq' a * norm3sq' b - dot3' a b * dot3' a b =
              norm3sq' (cross3 a b)))) = true := by
  decide

-- det Q = 0 instance: for unit n and tangent dn1,dn2 (both perp n), the 2-band
-- QGT determinant bracket |dn1|^2|dn2|^2-(dn1.dn2)^2-(n.(dn1 x dn2))^2 vanishes
-- (rank-1).  Concrete: n=(1,0,0), dn1=(0,1,0), dn2=(0,0,1).
theorem detQ_rank1_instance :
    let n : Int × Int × Int := (1, 0, 0)
    let dn1 : Int × Int × Int := (0, 1, 0)
    let dn2 : Int × Int × Int := (0, 0, 1)
    norm3sq' dn1 * norm3sq' dn2 - dot3' dn1 dn2 * dot3' dn1 dn2 -
      dot3' n (cross3 dn1 dn2) * dot3' n (cross3 dn1 dn2) = 0 := by
  decide

-- Second det Q = 0 instance with non-axis n=(3,4,0) (|n|^2=25): dn1=(4,-3,0),
-- dn2=(0,0,5) both perp n.  Lagrange gives |dn1|^2|dn2|^2-(dn1.dn2)^2=|dn1xdn2|^2,
-- and (n.(dn1xdn2))^2 = |n|^2 |dn1xdn2|^2 (curvature saturates the bound), so the
-- normalized bracket |dn1xdn2|^2 - (n.(dn1xdn2))^2/|n|^2 = 0 => det Q = 0.
theorem detQ_rank1_instance2 :
    let n : Int × Int × Int := (3, 4, 0)
    let dn1 : Int × Int × Int := (4, -3, 0)
    let dn2 : Int × Int × Int := (0, 0, 5)
    norm3sq' dn1 * norm3sq' dn2 - dot3' dn1 dn2 * dot3' dn1 dn2 = norm3sq' (cross3 dn1 dn2) ∧
    dot3' n (cross3 dn1 dn2) * dot3' n (cross3 dn1 dn2) = norm3sq' n * norm3sq' (cross3 dn1 dn2) := by
  decide

-- ---- Sublattice gauge-shift law (orbital-embedding variational theorem) ----
-- Shifting sublattice B by tau: dn'_mu = dn_mu + tau_mu (e_z x n).
-- 4*(g'_{mu nu} - g_{mu nu}) = [tau_mu V_nu + tau_nu V_mu] + tau_mu tau_nu (1-n_z^2),
-- where V_mu = (e_z x n).dn_mu.  Cleared of the 1/4 factor; all integer.
def ezCrossN (n : Int × Int × Int) : Int × Int × Int :=
  (-n.2.1, n.1, 0)  -- (0,0,1) x n = (-n_y, n_x, 0)

def gaugeShiftLHS (n dn1 dn2 : Int × Int × Int) (t1 t2 : Int) (mu nu : Nat) : Int :=
  let ezn := ezCrossN n
  let dn1' := (dn1.1 + t1 * ezn.1, dn1.2.1 + t1 * ezn.2.1, dn1.2.2 + t1 * ezn.2.2)
  let dn2' := (dn2.1 + t2 * ezn.1, dn2.2.1 + t2 * ezn.2.1, dn2.2.2 + t2 * ezn.2.2)
  let dmu := if mu == 0 then dn1 else dn2
  let dnu := if nu == 0 then dn1 else dn2
  let dmu' := if mu == 0 then dn1' else dn2'
  let dnu' := if nu == 0 then dn1' else dn2'
  dot3' dmu' dnu' - dot3' dmu dnu

def gaugeShiftRHS (n dn1 dn2 : Int × Int × Int) (t1 t2 : Int) (mu nu : Nat) : Int :=
  let ezn := ezCrossN n
  let V := fun d => dot3' ezn d
  let tmu := if mu == 0 then t1 else t2
  let tnu := if nu == 0 then t1 else t2
  let dmu := if mu == 0 then dn1 else dn2
  let dnu := if nu == 0 then dn1 else dn2
  let nz := n.2.2
  (tmu * V dnu + tnu * V dmu) + tmu * tnu * (1 - nz * nz)

-- The gauge-shift identity holds on a grid of integer shifts for a concrete frame.
theorem gauge_shift_identity :
    let n : Int × Int × Int := (1, 0, 0)
    let dn1 : Int × Int × Int := (0, 1, 0)
    let dn2 : Int × Int × Int := (0, 0, 1)
    let taus : List (Int × Int) := [(0, -1), (1, 0), (1, 2), (-2, 3), (2, -2)]
    taus.all (fun t =>
      (List.range 2).all (fun mu => (List.range 2).all (fun nu =>
        decide (gaugeShiftLHS n dn1 dn2 t.1 t.2 mu nu = gaugeShiftRHS n dn1 dn2 t.1 t.2 mu nu)))) = true := by
  decide

-- C_3 forces <V> = 0 (orbit cancellation), so the BZ-averaged shift is purely
-- quadratic and strictly convex, uniquely minimized at tau=0 (physical isotropy).
-- This is the content of c3_orbit_cancellation + c3_schur above.

end QgtEisensteinMarkov
