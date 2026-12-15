/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import QIncidenceMatroid.Defs
public import QIncidenceMatroid.IntRing
public import QIncidenceMatroid.PolyChecker

@[expose] public section

/-!
# Fano, Non-Fano, and Pappus Matroid Obstructions

Proves the frame obstruction `det p q r = (1 + 1) * u` for the seven-column
configuration (`Six` + unit minors), all 35 minors of the canonical columns,
the exact characteristic criteria `fano`, `nonFano`, `directSumObstruction`,
`fanoMod`, `nonFanoMod`, `charZeroExclusion`, and `oddPrimeExclusion`, plus
the universal 12-variable Pappus polynomial identity, projective chart
elimination, and the `pappus` / `nonPappus` theorems.
-/

namespace QIncidenceMatroid

open Cert
open Cert.Laws
open Expr (var)

variable {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]

def symbol (i : Nat) : Pt Expr := ⟨var (3 * i), var (3 * i + 1), var (3 * i + 2)⟩

def transform (a b c p : Pt R) : Pt R := ⟨inner a p, inner b p, inner c p⟩

def frame (a b c p : Pt R) : Pt R := ⟨det p b c, det a p c, det a b p⟩

theorem detCycle (a b c : Pt R) : det a b c = det b c a :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z])
    (det (symbol 0) (symbol 1) (symbol 2))
    (det (symbol 1) (symbol 2) (symbol 0)) (by decide +kernel)

theorem detFlip (a b c : Pt R) : det a b c = -(det b a c) :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z])
    (det (symbol 0) (symbol 1) (symbol 2))
    (-(det (symbol 1) (symbol 0) (symbol 2))) (by decide +kernel)

theorem repeated (a b : Pt R) : det a b a = 0 :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z])
    (det (symbol 0) (symbol 1) (symbol 0)) (0) (by decide +kernel)

theorem detMap (a b c p q r : Pt R) :
    det (transform a b c p) (transform a b c q) (transform a b c r) = det a b c * det p q r :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z,
                      p.x, p.y, p.z, q.x, q.y, q.z, r.x, r.y, r.z])
    (det (transform (symbol 0) (symbol 1) (symbol 2) (symbol 3))
         (transform (symbol 0) (symbol 1) (symbol 2) (symbol 4))
         (transform (symbol 0) (symbol 1) (symbol 2) (symbol 5)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 4) (symbol 5))
    (by decide +kernel)

theorem detDual (a b c : Pt R) :
    det (cross b c) (cross c a) (cross a b) = det a b c * det a b c :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z])
    (det (cross (symbol 1) (symbol 2)) (cross (symbol 2) (symbol 0)) (cross (symbol 0) (symbol 1)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 0) (symbol 1) (symbol 2))
    (by decide +kernel)

theorem pencil (a b c d : Pt R) :
    det (cross a b) (cross c d) (cross a d) = -(det a b d * det a c d) :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, d.x, d.y, d.z])
    (det (cross (symbol 0) (symbol 1)) (cross (symbol 2) (symbol 3)) (cross (symbol 0) (symbol 3)))
    (-(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 0) (symbol 2) (symbol 3)))
    (by decide +kernel)

theorem frameMap (a b c p : Pt R) :
    frame a b c p = transform (cross b c) (cross c a) (cross a b) p := by
  unfold frame
  rw [detCycle p, ← detCycle c a p]
  rfl

theorem detFrame (a b c p q r : Pt R) :
    det (frame a b c p) (frame a b c q) (frame a b c r) =
    (det a b c * det a b c) * det p q r := by
  rw [frameMap, frameMap, frameMap, detMap, detDual]

theorem unitMul {s t : R} (a : Invertible s) (b : Invertible t) : Invertible (s * t) := by
  cases a with
  | intro x hx =>
    cases b with
    | intro y hy =>
      exact ⟨x * y, by rw [mulAssoc, mulSwap y, ← mulAssoc, hx, hy, mulOne]⟩

theorem cancelUnit {s x y : R} (u : Invertible s) (h : s * x = s * y) : x = y := by
  cases u with
  | intro t ht =>
    have e := congrArg (fun z => t * z) h
    change t * (s * x) = t * (s * y) at e
    rw [← mulAssoc, ← mulAssoc, ht, oneMul, oneMul] at e
    exact e

theorem unitZero {s x : R} (u : Invertible s) (h : s * x = 0) : x = 0 :=
  cancelUnit u (h.trans (mulZero s).symm)

theorem zeroNeg (x : R) : -x = 0 → x = 0 := by
  intro h
  have e := negCancel x
  rw [h, zeroAdd] at e
  exact e

theorem negZeroR : -(0 : R) = 0 := (inverse 0 0 (addZero _)).symm

theorem coordinatePair (a b c p s : Pt R) :
    det p b c * det a s c + -(det a p c * det s b c) = det a b c * det p s c :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, p.x, p.y, p.z, s.x, s.y, s.z])
    (det (symbol 3) (symbol 1) (symbol 2) * det (symbol 0) (symbol 4) (symbol 2) +
      -(det (symbol 0) (symbol 3) (symbol 2) * det (symbol 4) (symbol 1) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 4) (symbol 2))
    (by decide +kernel)

theorem coordinateOuter (a b c q s : Pt R) :
    det q b c * det a b s + -(det a b q * det s b c) = det a b c * det q b s :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, q.x, q.y, q.z, s.x, s.y, s.z])
    (det (symbol 3) (symbol 1) (symbol 2) * det (symbol 0) (symbol 1) (symbol 4) +
      -(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 4) (symbol 1) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 1) (symbol 4))
    (by decide +kernel)

theorem coordinateLast (a b c r s : Pt R) :
    det a r c * det a b s + -(det a b r * det a s c) = det a b c * det a r s :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, r.x, r.y, r.z, s.x, s.y, s.z])
    (det (symbol 0) (symbol 3) (symbol 2) * det (symbol 0) (symbol 1) (symbol 4) +
      -(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 0) (symbol 4) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 0) (symbol 3) (symbol 4))
    (by decide +kernel)

theorem subZero {x y : R} (e : x + -y = 0) : x = y :=
  (inverse x (-y) e).trans (negNeg y)

theorem negCancelRight (m : R) : m + -m = 0 :=
  Expr.identity (env [m]) ((var 0) + -(var 0)) (0) (by decide +kernel)

theorem cycleRelation (a b c d e f g h i : R) :
    g * (a * d * e) + -(g * (b * c * f)) =
    (e * a) * (d * g + -(c * i)) + (a * c) * (e * i + -(f * h)) + (f * c) * (a * h + -(b * g)) :=
  Expr.identity (env [a, b, c, d, e, f, g, h, i])
    ((var 6) * ((var 0) * (var 3) * (var 4)) + -((var 6) * ((var 1) * (var 2) * (var 5))))
    (((var 4) * (var 0)) * ((var 3) * (var 6) + -((var 2) * (var 8))) +
      ((var 0) * (var 2)) * ((var 4) * (var 8) + -((var 5) * (var 7))) +
      ((var 5) * (var 2)) * ((var 0) * (var 7) + -((var 1) * (var 6))))
    (by decide +kernel)

theorem cycleProduct (a b c d e f g h i : R) (u : Invertible g)
    (x : a * h + -(b * g) = 0) (y : c * i + -(d * g) = 0) (z : e * i + -(f * h) = 0) :
    a * d * e = b * c * f := by
  apply cancelUnit u
  apply subZero
  rw [cycleRelation a b c d e f g h i, x, z, subZero y, negCancelRight,
      mulZero, mulZero, mulZero, addZero, addZero]

theorem exceptional (a b c d e f : R) :
    det (Pt.mk a b 0) (Pt.mk c 0 d) (Pt.mk 0 e f) = -(a * d * e + b * c * f) :=
  Expr.identity (env [a, b, c, d, e, f])
    (det (Pt.mk (var 0) (var 1) 0) (Pt.mk (var 2) 0 (var 3)) (Pt.mk 0 (var 4) (var 5)))
    (-((var 0) * (var 3) * (var 4) + (var 1) * (var 2) * (var 5))) (by decide +kernel)

theorem doubleFactor (u : R) : -(u + u) = (1 + 1) * (-u) :=
  Expr.identity (env [u]) (-((var 0) + (var 0))) ((1 + 1) * (-(var 0))) (by decide +kernel)

theorem scaledObstruction (a b c p q r s : Pt R) (h : Six a b c p q r s)
    (us : Invertible (det s b c)) :
    (det a b c * det a b c) * det p q r =
    (1 + 1) * (-(det p b c * det a b q * det a r c)) := by
  have x := coordinatePair a b c p s
  have y := coordinateOuter a b c q s
  have z := coordinateLast a b c r s
  rw [h.psc, mulZero] at x
  rw [h.qbs, mulZero] at y
  rw [h.ars, mulZero] at z
  have e := cycleProduct _ _ _ _ _ _ _ _ _ us x y z
  rw [← detFrame]
  unfold frame
  rw [h.abp, h.aqc, h.rbc, exceptional, ← e, doubleFactor]

theorem negativeUnit (x y : R) : (-x) * (-y) = x * y :=
  Expr.identity (env [x, y]) ((-(var 0)) * (-(var 1))) ((var 0) * (var 1)) (by decide +kernel)

theorem unitNeg {x : R} (h : Invertible x) : Invertible (-x) := by
  cases h with
  | intro y hy => exact ⟨-y, (negativeUnit y x).trans hy⟩

theorem undoScale {d x t w : R} (hd : Invertible d) (hw : Invertible w)
    (e : d * x = t * w) : Exists (fun u => Invertible u ∧ x = t * u) := by
  cases hd with
  | intro i hi =>
    have ui : Invertible i := ⟨d, (mulComm d i).trans hi⟩
    have f := congrArg (fun a => i * a) e
    change i * (d * x) = i * (t * w) at f
    rw [← mulAssoc, hi, oneMul, mulSwap] at f
    exact ⟨i * w, unitMul ui hw, f⟩

theorem frameObstruction (a b c p q r s : Pt R) (h : Six a b c p q r s)
    (base : Invertible (det a b c)) (us : Invertible (det s b c))
    (up : Invertible (det p b c)) (uq : Invertible (det a b q))
    (ur : Invertible (det a r c)) :
    Exists (fun u => Invertible u ∧ det p q r = (1 + 1) * u) :=
  undoScale (unitMul base base) (unitNeg (unitMul (unitMul up uq) ur))
    (scaledObstruction a b c p q r s h us)

def colA {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨1, 0, 0⟩
def colB {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨0, 1, 0⟩
def colC {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨0, 0, 1⟩
def colP {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨1, 1, 0⟩
def colQ {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨1, 0, 1⟩
def colR {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨0, 1, 1⟩
def colS {S : Type} [OfNat S 0] [OfNat S 1] : Pt S := ⟨1, 1, 1⟩

theorem signedOne (K : FieldUnits R) : -(1 : R) ≠ 0 :=
  fun e => K.nontrivial (zeroNeg _ e)

theorem minor_abp : det colA colB colP = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colP) (0) (by decide +kernel)
theorem minor_aqc : det colA colQ colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colC) (0) (by decide +kernel)
theorem minor_rbc : det colR colB colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colR colB colC) (0) (by decide +kernel)
theorem minor_psc : det colP colS colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colS colC) (0) (by decide +kernel)
theorem minor_qbs : det colQ colB colS = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colQ colB colS) (0) (by decide +kernel)
theorem minor_ars : det colA colR colS = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colR colS) (0) (by decide +kernel)
theorem minor_abc : det colA colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colC) (1) (by decide +kernel)
theorem minor_sbc : det colS colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colS colB colC) (1) (by decide +kernel)
theorem minor_pbc : det colP colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colB colC) (1) (by decide +kernel)
theorem minor_abq : det colA colB colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colQ) (1) (by decide +kernel)
theorem minor_arc : det colA colR colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colR colC) (1) (by decide +kernel)
theorem minor_abr : det colA colB colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colR) (1) (by decide +kernel)
theorem minor_abs : det colA colB colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colS) (1) (by decide +kernel)
theorem minor_acp : det colA colC colP = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colC colP) (-1) (by decide +kernel)
theorem minor_acs : det colA colC colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colC colS) (-1) (by decide +kernel)
theorem minor_apq : det colA colP colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colQ) (1) (by decide +kernel)
theorem minor_apr : det colA colP colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colR) (1) (by decide +kernel)
theorem minor_aps : det colA colP colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colS) (1) (by decide +kernel)
theorem minor_aqr : det colA colQ colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colR) (-1) (by decide +kernel)
theorem minor_aqs : det colA colQ colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colS) (-1) (by decide +kernel)
theorem minor_bcq : det colB colC colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colC colQ) (1) (by decide +kernel)
theorem minor_bpq : det colB colP colQ = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colQ) (-1) (by decide +kernel)
theorem minor_bpr : det colB colP colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colR) (-1) (by decide +kernel)
theorem minor_bps : det colB colP colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colS) (-1) (by decide +kernel)
theorem minor_bqr : det colB colQ colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colQ colR) (-1) (by decide +kernel)
theorem minor_brs : det colB colR colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colR colS) (1) (by decide +kernel)
theorem minor_cpq : det colC colP colQ = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colP colQ) (-1) (by decide +kernel)
theorem minor_cpr : det colC colP colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colP colR) (1) (by decide +kernel)
theorem minor_cqr : det colC colQ colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colQ colR) (1) (by decide +kernel)
theorem minor_cqs : det colC colQ colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colQ colS) (1) (by decide +kernel)
theorem minor_crs : det colC colR colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colR colS) (-1) (by decide +kernel)
theorem minor_pqs : det colP colQ colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colQ colS) (-1) (by decide +kernel)
theorem minor_prs : det colP colR colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colR colS) (1) (by decide +kernel)
theorem minor_qrs : det colQ colR colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colQ colR colS) (-1) (by decide +kernel)
theorem minor_pqr : det colP colQ colR = (-(1 + 1) : R) :=
  Expr.identity (env [(0 : R)]) (det colP colQ colR) (-(1 + 1)) (by decide +kernel)

theorem sixCanonical : Six (colA : Pt R) colB colC colP colQ colR colS := by
  constructor
  case abp => rw [minor_abp (R := R)]
  case aqc => rw [minor_aqc (R := R)]
  case rbc => rw [minor_rbc (R := R)]
  case psc => rw [minor_psc (R := R)]
  case qbs => rw [minor_qbs (R := R)]
  case ars => rw [minor_ars (R := R)]

theorem basesCanonical (K : FieldUnits R) :
    Bases (colA : Pt R) colB colC colP colQ colR colS := by
  constructor
  case abc => rw [minor_abc (R := R)]; exact K.nontrivial
  case sbc => rw [minor_sbc (R := R)]; exact K.nontrivial
  case pbc => rw [minor_pbc (R := R)]; exact K.nontrivial
  case abq => rw [minor_abq (R := R)]; exact K.nontrivial
  case arc => rw [minor_arc (R := R)]; exact K.nontrivial
  case abr => rw [minor_abr (R := R)]; exact K.nontrivial
  case abs => rw [minor_abs (R := R)]; exact K.nontrivial
  case acp => rw [minor_acp (R := R)]; exact signedOne K
  case acs => rw [minor_acs (R := R)]; exact signedOne K
  case apq => rw [minor_apq (R := R)]; exact K.nontrivial
  case apr => rw [minor_apr (R := R)]; exact K.nontrivial
  case aps => rw [minor_aps (R := R)]; exact K.nontrivial
  case aqr => rw [minor_aqr (R := R)]; exact signedOne K
  case aqs => rw [minor_aqs (R := R)]; exact signedOne K
  case bcq => rw [minor_bcq (R := R)]; exact K.nontrivial
  case bpq => rw [minor_bpq (R := R)]; exact signedOne K
  case bpr => rw [minor_bpr (R := R)]; exact signedOne K
  case bps => rw [minor_bps (R := R)]; exact signedOne K
  case bqr => rw [minor_bqr (R := R)]; exact signedOne K
  case brs => rw [minor_brs (R := R)]; exact K.nontrivial
  case cpq => rw [minor_cpq (R := R)]; exact signedOne K
  case cpr => rw [minor_cpr (R := R)]; exact K.nontrivial
  case cqr => rw [minor_cqr (R := R)]; exact K.nontrivial
  case cqs => rw [minor_cqs (R := R)]; exact K.nontrivial
  case crs => rw [minor_crs (R := R)]; exact signedOne K
  case pqs => rw [minor_pqs (R := R)]; exact signedOne K
  case prs => rw [minor_prs (R := R)]; exact K.nontrivial
  case qrs => rw [minor_qrs (R := R)]; exact signedOne K

theorem forceTwo (K : FieldUnits R) (a b c p q r s : Pt R)
    (h : Six a b c p q r s) (B : Bases a b c p q r s) :
    det p q r = 0 ↔ (1 + 1 : R) = 0 := by
  cases frameObstruction a b c p q r s h (K.units _ B.abc) (K.units _ B.sbc)
      (K.units _ B.pbc) (K.units _ B.abq) (K.units _ B.arc) with
  | intro u hu =>
    rw [hu.right, mulComm]
    exact ⟨unitZero hu.left, fun e => by rw [e, mulZero]⟩

theorem canonical (K : FieldUnits R) (test : R → Prop) (h : test (-(1 + 1))) :
    Realizes test :=
  ⟨⟨colA, colB, colC, colP, colQ, colR, colS⟩, sixCanonical, basesCanonical K,
    by change test (det colP colQ colR); rw [minor_pqr (R := R)]; exact h⟩

theorem fanoProof (K : FieldUnits R) :
    Realizes (fun x : R => x = 0) ↔ (1 + 1 : R) = 0 := by
  constructor
  case mp =>
    intro h
    cases h with
    | intro w e => exact (forceTwo K _ _ _ _ _ _ _ e.left e.right.left).mp e.right.right
  case mpr =>
    intro e
    apply canonical K
    rw [e, negZeroR]

theorem nonFanoProof (K : FieldUnits R) :
    Realizes (fun x : R => x ≠ 0) ↔ (1 + 1 : R) ≠ 0 := by
  constructor
  case mp =>
    intro h e
    cases h with
    | intro w f => exact f.right.right ((forceTwo K _ _ _ _ _ _ _ f.left f.right.left).mpr e)
  case mpr => exact fun e => canonical K _ (fun h => e (zeroNeg _ h))

theorem directSumObstructionProof (K : FieldUnits R)
    (f : Realizes (fun x : R => x = 0)) (g : Realizes (fun x : R => x ≠ 0)) : False :=
  (nonFanoProof K).mp g ((fanoProof K).mp f)

theorem charTest (p : Int) (h : KernelAt R p) : (1 + 1 : R) = 0 ↔ p ∣ 2 := by
  have e := h (1 + 1)
  rw [liftAdd, liftOne] at e
  exact e

theorem frameModProof (m : Int) (red : KernelAt R m) (a b c p q r s : Pt R)
    (h : Six a b c p q r s) (base : Invertible (det a b c))
    (us : Invertible (det s b c)) (up : Invertible (det p b c))
    (uq : Invertible (det a b q)) (ur : Invertible (det a r c)) :
    det p q r = 0 ↔ m ∣ 2 := by
  cases frameObstruction a b c p q r s h base us up uq ur with
  | intro u hu =>
    rw [hu.right, mulComm]
    constructor
    case mp => exact fun e => (charTest m red).mp (unitZero hu.left e)
    case mpr =>
      intro e
      rw [(charTest m red).mpr e, mulZero]

theorem fanoModProof (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x = 0) ↔ p ∣ 2 :=
  ⟨fun e => (charTest p h).mp ((fanoProof K).mp e),
   fun e => (fanoProof K).mpr ((charTest p h).mpr e)⟩

theorem nonFanoModProof (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x ≠ 0) ↔ ¬ p ∣ 2 :=
  ⟨fun e d => (nonFanoProof K).mp e ((charTest p h).mpr d),
   fun e => (nonFanoProof K).mpr (fun d => e ((charTest p h).mp d))⟩

theorem charZeroExclusionProof (K : FieldUnits R) (h : KernelAt R 0)
    (e : Realizes (fun x : R => x = 0)) : False := by
  cases (fanoModProof 0 K h).mp e with
  | intro i hi =>
    rw [Z.zeroMul] at hi
    exact Nat.noConfusion (Int.ofNat.inj hi)

theorem largeModulus (n : Nat) : ¬ ((↑(n + 3) : Int) ∣ 2) := by
  intro h
  cases h with
  | intro i hi =>
    cases i with
    | negSucc j =>
      change (2 : Int) = Int.negOfNat ((n + 3) * (j + 1)) at hi
      rw [Nat.mul_succ] at hi
      exact Int.noConfusion hi
    | ofNat j =>
      change (2 : Int) = Int.ofNat ((n + 3) * j) at hi
      cases j with
      | zero =>
        rw [Nat.mul_zero] at hi
        exact Nat.noConfusion (Int.ofNat.inj hi)
      | succ j =>
        rw [Nat.mul_succ] at hi
        exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Int.ofNat.inj hi)))

theorem oddPrimeExclusionProof (n : Nat) (K : FieldUnits R) (h : KernelAt R ↑(n + 3))
    (f : Realizes (fun x : R => x = 0)) : False :=
  largeModulus n ((fanoModProof _ K h).mp f)

/-! Pappus polynomial identity, chart elimination, and non-Pappus obstruction. -/

theorem pappusPolynomialProof (a b c d e f g h i j k m : R) :
    det (meet (Pt.mk 0 a b) (Pt.mk i 0 j) (Pt.mk g 0 h) (Pt.mk 0 c d))
        (meet (Pt.mk 0 a b) (Pt.mk k 0 m) (Pt.mk g 0 h) (Pt.mk 0 e f))
        (meet (Pt.mk 0 c d) (Pt.mk k 0 m) (Pt.mk i 0 j) (Pt.mk 0 e f)) = 0 :=
  Expr.identity (env [a, b, c, d, e, f, g, h, i, j, k, m])
    (det (meet (Pt.mk 0 (var 0) (var 1)) (Pt.mk (var 8) 0 (var 9))
               (Pt.mk (var 6) 0 (var 7)) (Pt.mk 0 (var 2) (var 3)))
         (meet (Pt.mk 0 (var 0) (var 1)) (Pt.mk (var 10) 0 (var 11))
               (Pt.mk (var 6) 0 (var 7)) (Pt.mk 0 (var 4) (var 5)))
         (meet (Pt.mk 0 (var 2) (var 3)) (Pt.mk (var 10) 0 (var 11))
               (Pt.mk (var 8) 0 (var 9)) (Pt.mk 0 (var 4) (var 5))))
    (0) (by decide +kernel)

def axis (z : R) : Pt R := ⟨0, 0, z⟩

theorem axisMinor (a b c p q r : Pt R) :
    det (axis (inner c p)) (transform a b c q) (transform a b c r) =
    inner c p * det (cross a b) q r :=
  Expr.identity (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z,
                      p.x, p.y, p.z, q.x, q.y, q.z, r.x, r.y, r.z])
    (det (axis (inner (symbol 2) (symbol 3)))
         (transform (symbol 0) (symbol 1) (symbol 2) (symbol 4))
         (transform (symbol 0) (symbol 1) (symbol 2) (symbol 5)))
    (inner (symbol 2) (symbol 3) * det (cross (symbol 0) (symbol 1)) (symbol 4) (symbol 5))
    (by decide +kernel)

theorem eliminate (a b c d p q r : Pt R) (x : det a b p = 0) (y : det c d p = 0) :
    det (cross a b) (cross c d) (cross a d) * det p q r =
    det a d p * det (meet a b c d) q r := by
  have e : transform (cross a b) (cross c d) (cross a d) p = axis (det a d p) := by
    change Pt.mk (det a b p) (det c d p) (det a d p) = _
    rw [x, y]
    rfl
  rw [← detMap, e]
  exact axisMinor _ _ _ _ _ _

theorem eliminateZero (a b c d p q r : Pt R) (x : det a b p = 0) (y : det c d p = 0)
    (u : Invertible (det a b d)) (v : Invertible (det a c d))
    (e : det (meet a b c d) q r = 0) : det p q r = 0 := by
  have h := eliminate a b c d p q r x y
  rw [e, mulZero, pencil] at h
  exact unitZero (unitNeg (unitMul u v)) h

theorem pappusChart (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (xa : a.x = 0) (xb : b.x = 0) (xc : c.x = 0)
    (yu : u.y = 0) (yv : v.y = 0) (yw : w.y = 0) : det p q r = 0 := by
  apply eliminateZero a v u b p q r h.avp h.ubp h.avb h.aub
  rw [detCycle]
  apply eliminateZero a w u c q _ _ h.awq h.ucq h.awc h.auc
  rw [detCycle]
  apply eliminateZero b w v c r _ _ h.bwr h.vcr h.bwc h.bvc
  rw [detCycle]
  cases a; cases b; cases c; cases u; cases v; cases w
  cases xa; cases xb; cases xc; cases yu; cases yv; cases yw
  exact pappusPolynomialProof _ _ _ _ _ _ _ _ _ _ _ _

theorem mapHexagon (l m n a b c u v w p q r : Pt R) (d : Invertible (det l m n))
    (h : Hexagon a b c u v w p q r) :
    Hexagon (transform l m n a) (transform l m n b) (transform l m n c)
      (transform l m n u) (transform l m n v) (transform l m n w)
      (transform l m n p) (transform l m n q) (transform l m n r) := by
  constructor
  all_goals rw [detMap]
  case avp => rw [h.avp, mulZero]
  case ubp => rw [h.ubp, mulZero]
  case awq => rw [h.awq, mulZero]
  case ucq => rw [h.ucq, mulZero]
  case bwr => rw [h.bwr, mulZero]
  case vcr => rw [h.vcr, mulZero]
  case avb => exact unitMul d h.avb
  case aub => exact unitMul d h.aub
  case awc => exact unitMul d h.awc
  case auc => exact unitMul d h.auc
  case bwc => exact unitMul d h.bwc
  case bvc => exact unitMul d h.bvc

theorem pappusProof (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) : det p q r = 0 := by
  have d : Invertible (det (cross b a) (cross v u) (cross b u)) := by
    rw [pencil, detCycle b a u]
    exact unitNeg (unitMul h.aub sep)
  have e := mapHexagon _ _ _ _ _ _ _ _ _ _ _ _ d h
  have f := pappusChart _ _ _ _ _ _ _ _ _ e
    (by change det b a a = 0; rw [detCycle, detCycle, repeated])
    (repeated b a) line
    (by change det v u u = 0; rw [detCycle, detCycle, repeated])
    (repeated v u) other
  rw [detMap] at f
  exact unitZero d f

theorem nonPappusProof (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) (independent : det p q r ≠ 0) : False :=
  independent (pappusProof a b c u v w p q r h line other sep)

end QIncidenceMatroid
