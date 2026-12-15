/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import QIncidenceMatroid.Defs
import QIncidenceMatroid.Proofs

@[expose] public section

/-!
# Solution: General-q Projective Incidence Spectra and Matroid Obstructions

Imports the proof-free public definitions in `QIncidenceMatroid.Defs` together with
the internal constructive proof assembly `QIncidenceMatroid.Proofs` to discharge all
twenty-one theorems declared in `Challenge.lean` with zero `sorry`, zero external
dependencies, and empty axiom sets (`[]`).
-/

namespace Cert

theorem geoCleared (q : Int) (t : Nat) :
    (q - 1) * geo q t = q ^ t - 1 ∧ geo q (t + 1) - geo q t = q ^ t :=
  QIncidenceMatroid.Proofs.geoCleared_proof q t

theorem generalGap (q : Int) (t : Nat) :
    geo q (t + 1) ^ 2 - q ^ t = geo q t * geo q (t + 2) :=
  QIncidenceMatroid.Proofs.generalGap_proof q t

theorem generalPositive (q : Int) (h : 1 ≤ q) (m : Nat) :
    0 < q ^ (m + 1) ∧ q ^ (m + 1) < geo q (m + 2) ^ 2 ∧
    0 < geo q (m + 2) ^ 2 - q ^ (m + 1) :=
  QIncidenceMatroid.Proofs.generalPositive_proof q h m

theorem projectiveModes (q : Int) (t n : Nat) (v : geo q (t + 2) = ↑n)
    (N : Matrix) (h : HasGram n N (q ^ t) (geo q t)) (i : Nat) (hi : i < n)
    (x : Vec) (centered : total n x = 0) :
    act n (adj N) (act n N (fun _ => 1)) i = geo q (t + 1) ^ 2 ∧
    act n (adj N) (act n N x) i = q ^ t * x i :=
  QIncidenceMatroid.Proofs.projectiveModes_proof q t n v N h i hi x centered

theorem spectralMoments (v d l : Int) :
    v * (d + l) = (d + l * v) + (v - 1) * d ∧
    v * ((d + l) * (d + l) + (v - 1) * l * l) = (d + l * v) * (d + l * v) + (v - 1) * d * d :=
  QIncidenceMatroid.Proofs.spectralMoments_proof v d l

theorem generalMixing (q : Int) (t n : Nat) (v : geo q (t + 2) = ↑n)
    (N : Matrix) (g : HasGram n N (q ^ t) (geo q t))
    (r : ∀ i, i < n → act n (adj N) (fun _ => 1) i = geo q (t + 1))
    (x y : Vec) (hx : Indicator n x) (hy : Indicator n y) :
    (↑n * dot n x (act n N y) - geo q (t + 1) * total n x * total n y) ^ 2 ≤
    (↑n * total n x - total n x * total n x) *
    (q ^ t * (↑n * total n y - total n y * total n y)) :=
  QIncidenceMatroid.Proofs.generalMixing_proof q t n v N g r x y hx hy

theorem fanoPlaneGramWitness :
    (∃ N : Matrix, geo 2 3 = (7 : Int) ∧ HasGram 7 N ((2 : Int) ^ 1) (geo 2 1) ∧
      (∀ i, i < 7 → act 7 (adj N) (fun _ => 1) i = geo 2 2) ∧
      (∀ i j, i < 7 → j < 7 → N i j = 0 ∨ N i j = 1)) ∧
    (∀ q : Int, geo q 1 ^ 2 - q ^ 0 = 0) ∧
    (geo (-1) 3 ^ 2 - (-1 : Int) ^ 2 = 0) ∧
    ((0 : Int) ^ 1 = 0 ∧ geo 0 2 ^ 2 - (0 : Int) ^ 1 = 1) :=
  QIncidenceMatroid.Proofs.fanoPlaneGramWitness_proof

theorem frameMod {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (m : Int) (red : KernelAt R m) (a b c p q r s : Pt R)
    (h : Six a b c p q r s) (base : Invertible (det a b c))
    (us : Invertible (det s b c)) (up : Invertible (det p b c))
    (uq : Invertible (det a b q)) (ur : Invertible (det a r c)) :
    det p q r = 0 ↔ m ∣ 2 :=
  QIncidenceMatroid.Proofs.frameMod_proof m red a b c p q r s h base us up uq ur

theorem fano {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (K : FieldUnits R) : Realizes (fun x : R => x = 0) ↔ (1 + 1 : R) = 0 :=
  QIncidenceMatroid.Proofs.fano_proof K

theorem nonFano {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (K : FieldUnits R) : Realizes (fun x : R => x ≠ 0) ↔ (1 + 1 : R) ≠ 0 :=
  QIncidenceMatroid.Proofs.nonFano_proof K

theorem directSumObstruction {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (K : FieldUnits R) (f : Realizes (fun x : R => x = 0))
    (g : Realizes (fun x : R => x ≠ 0)) : False :=
  QIncidenceMatroid.Proofs.directSumObstruction_proof K f g

theorem fanoMod {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x = 0) ↔ p ∣ 2 :=
  QIncidenceMatroid.Proofs.fanoMod_proof p K h

theorem nonFanoMod {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x ≠ 0) ↔ ¬ p ∣ 2 :=
  QIncidenceMatroid.Proofs.nonFanoMod_proof p K h

theorem charZeroExclusion {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (K : FieldUnits R) (h : KernelAt R 0)
    (e : Realizes (fun x : R => x = 0)) : False :=
  QIncidenceMatroid.Proofs.charZeroExclusion_proof K h e

theorem oddPrimeExclusion {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (n : Nat) (K : FieldUnits R) (h : KernelAt R ↑(n + 3))
    (f : Realizes (fun x : R => x = 0)) : False :=
  QIncidenceMatroid.Proofs.oddPrimeExclusion_proof n K h f

theorem matroidFieldWitnesses :
    (∃ (R : Type) (_ : Add R) (_ : Mul R) (_ : Neg R) (_ : OfNat R 0) (_ : OfNat R 1)
      (_ : Laws R), FieldUnits R ∧ KernelAt R 2 ∧ Realizes (fun x : R => x = 0)) ∧
    (∃ (R : Type) (_ : Add R) (_ : Mul R) (_ : Neg R) (_ : OfNat R 0) (_ : OfNat R 1)
      (_ : Laws R), FieldUnits R ∧ KernelAt R 3 ∧ Realizes (fun x : R => x ≠ 0) ∧
      ∃ w : Seven R, w.a ≠ ⟨0, 0, 0⟩ ∧ Six w.a w.b w.c w.p w.q w.r w.s ∧
        det w.p w.q w.r = 0) :=
  QIncidenceMatroid.Proofs.matroidFieldWitnesses_proof

theorem pappusPolynomial {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (a b c d e f g h i j k m : R) :
    det (meet ⟨0, a, b⟩ ⟨i, 0, j⟩ ⟨g, 0, h⟩ ⟨0, c, d⟩)
        (meet ⟨0, a, b⟩ ⟨k, 0, m⟩ ⟨g, 0, h⟩ ⟨0, e, f⟩)
        (meet ⟨0, c, d⟩ ⟨k, 0, m⟩ ⟨i, 0, j⟩ ⟨0, e, f⟩) = 0 :=
  QIncidenceMatroid.Proofs.pappusPolynomial_proof a b c d e f g h i j k m

theorem pappusInt (a b c d e f g h i j k m : Int) :
    det (meet ⟨0, a, b⟩ ⟨i, 0, j⟩ ⟨g, 0, h⟩ ⟨0, c, d⟩)
        (meet ⟨0, a, b⟩ ⟨k, 0, m⟩ ⟨g, 0, h⟩ ⟨0, e, f⟩)
        (meet ⟨0, c, d⟩ ⟨k, 0, m⟩ ⟨i, 0, j⟩ ⟨0, e, f⟩) = 0 :=
  QIncidenceMatroid.Proofs.pappusInt_proof a b c d e f g h i j k m

theorem pappus {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) : det p q r = 0 :=
  QIncidenceMatroid.Proofs.pappus_proof a b c u v w p q r h line other sep

theorem nonPappus {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) (independent : det p q r ≠ 0) : False :=
  QIncidenceMatroid.Proofs.nonPappus_proof a b c u v w p q r h line other sep independent

theorem pappusNonvacuity :
    (∃ a b c u v w p q r : Pt Int,
      Hexagon a b c u v w p q r ∧ det b a c = 0 ∧ det v u w = 0 ∧
      Invertible (det b v u) ∧ p ≠ ⟨0, 0, 0⟩ ∧ q ≠ ⟨0, 0, 0⟩ ∧ r ≠ ⟨0, 0, 0⟩ ∧
      det p q r = 0) ∧
    (∃ a b c u v w p q r : Pt Int,
      det a v p = 0 ∧ det u b p = 0 ∧ det a w q = 0 ∧ det u c q = 0 ∧
      det b w r = 0 ∧ det v c r = 0 ∧ det b a c = 0 ∧ det v u w = 0 ∧
      det p q r ≠ 0) :=
  QIncidenceMatroid.Proofs.pappusNonvacuity_proof

end Cert
