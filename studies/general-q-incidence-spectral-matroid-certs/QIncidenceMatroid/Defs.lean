/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# General-q Projective Incidence Spectra and Matroid Characteristic Obstructions

Public, proof-free definitions shared identically between `Challenge.lean` and
`QIncidenceMatroid/Defs.lean` (pure Lean 4 `Init`, zero external dependencies).
-/

namespace Cert

/-- Projective counting polynomial `s_t(q) = 1 + q + ... + q^(t-1)` with `s_0(q) = 0`. -/
def geo (q : Int) : Nat → Int
  | 0 => 0
  | t + 1 => 1 + q * geo q t

/-- Integer vectors indexed on `Nat` (finite sums read indices `0, ..., n - 1`). -/
abbrev Vec := Nat → Int

/-- Integer matrices indexed on `Nat × Nat`. -/
abbrev Matrix := Nat → Nat → Int

/-- Finite prefix sum `∑_{i < n} f i`. -/
def total : Nat → Vec → Int
  | 0, _ => 0
  | n + 1, f => total n f + f n

/-- Finite dot product on indices `0, ..., n - 1`. -/
def dot (n : Nat) (x y : Vec) : Int := total n (fun i => x i * y i)

/-- Matrix-vector product `(N x)_i = ∑_{j < n} N i j * x j`. -/
def act (n : Nat) (N : Matrix) (x : Vec) : Vec := fun i => dot n (N i) x

/-- Matrix transpose `(Nᵀ)_{i,j} = N_{j,i}`. -/
def adj (N : Matrix) : Matrix := fun i j => N j i

/-- Action of the symmetric two-parameter Gram operator `d I + l J` on length-`n` vectors. -/
def gram (n : Nat) (d l : Int) (x : Vec) : Vec := fun i => d * x i + l * total n x

/-- `Nᵀ N = d I + l J` on the `n`-dimensional coordinate block `i < n`. -/
def HasGram (n : Nat) (N : Matrix) (d l : Int) : Prop :=
  ∀ (y : Vec) (i : Nat), i < n → act n (adj N) (act n N y) i = gram n d l y i

/-- `{0, 1}`-valued indicator vector on indices `i < n`. -/
def Indicator (n : Nat) (x : Vec) : Prop :=
  ∀ i, i < n → x i = 0 ∨ x i = 1

/-- Commutative unital ring axioms with the canonical integer ring homomorphism `lift`. -/
class Laws (R : Type) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] where
  addZero : ∀ x : R, x + 0 = x
  zeroAdd : ∀ x : R, 0 + x = x
  addAssoc : ∀ x y z : R, x + y + z = x + (y + z)
  addSwap : ∀ x y z : R, x + (y + z) = y + (x + z)
  inverse : ∀ x y : R, x + y = 0 → x = -y
  negNeg : ∀ x : R, - -x = x
  mulZero : ∀ x : R, x * 0 = 0
  zeroMul : ∀ x : R, 0 * x = 0
  mulOne : ∀ x : R, x * 1 = x
  oneMul : ∀ x : R, 1 * x = x
  mulAssoc : ∀ x y z : R, x * y * z = x * (y * z)
  mulSwap : ∀ x y z : R, x * (y * z) = y * (x * z)
  mulComm : ∀ x y : R, x * y = y * x
  mulAdd : ∀ x y z : R, x * (y + z) = x * y + x * z
  addMul : ∀ x y z : R, (x + y) * z = x * z + y * z
  negMul : ∀ x y : R, (-x) * y = -(x * y)
  negCancel : ∀ x : R, -x + x = 0
  lift : Int → R
  liftZero : lift 0 = 0
  liftOne : lift 1 = 1
  liftNegOne : lift (-1) = -1
  liftAdd : ∀ a b, lift (a + b) = lift a + lift b
  liftMul : ∀ a b, lift (a * b) = lift a * lift b

/-- Homogeneous 3-vector in `S³`. -/
structure Pt (S : Type) where
  x : S
  y : S
  z : S

/-- Standard bilinear inner product on `R³`. -/
def inner {R : Type} [Add R] [Mul R] (a b : Pt R) : R :=
  a.x * b.x + a.y * b.y + a.z * b.z

/-- Bilinear cross product on `R³`. -/
def cross {R : Type} [Add R] [Mul R] [Neg R] (a b : Pt R) : Pt R :=
  ⟨a.y * b.z + -(a.z * b.y), a.z * b.x + -(a.x * b.z), a.x * b.y + -(a.y * b.x)⟩

/-- `3 × 3` determinant `det(a, b, c) = ⟨a × b, c⟩`. -/
def det {R : Type} [Add R] [Mul R] [Neg R] (a b c : Pt R) : R :=
  inner (cross a b) c

/-- Projective line intersection `(a × b) × (c × d)`. -/
def meet {R : Type} [Add R] [Mul R] [Neg R] (a b c d : Pt R) : Pt R :=
  cross (cross a b) (cross c d)

/-- Multiplicative unit in `R`. -/
def Invertible {R : Type} [Mul R] [OfNat R 1] (s : R) : Prop :=
  ∃ t : R, t * s = 1

/-- Field unit axiom: `1 ≠ 0` and every nonzero element is invertible. -/
structure FieldUnits (S : Type) [Mul S] [OfNat S 0] [OfNat S 1] : Prop where
  nontrivial : (1 : S) ≠ 0
  units : ∀ x : S, x ≠ 0 → Invertible x

/-- Kernel specification `ker(ℤ → R) = pℤ` (including `p = 0` for characteristic zero). -/
def KernelAt (R : Type) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (p : Int) : Prop :=
  ∀ z : Int, (Laws.lift z : R) = 0 ↔ p ∣ z

/-- The six dependent 3-point lines shared by the Fano (`F₇`) and non-Fano (`F₇⁻`) matroids. -/
structure Six {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] (a b c p q r s : Pt R) : Prop where
  abp : det a b p = 0
  aqc : det a q c = 0
  rbc : det r b c = 0
  psc : det p s c = 0
  qbs : det q b s = 0
  ars : det a r s = 0

/-- The 28 independent triples shared by `F₇` and `F₇⁻` (all triples except `Six` and `pqr`). -/
structure Bases {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] (a b c p q r s : Pt R) : Prop where
  abc : det a b c ≠ 0
  sbc : det s b c ≠ 0
  pbc : det p b c ≠ 0
  abq : det a b q ≠ 0
  arc : det a r c ≠ 0
  abr : det a b r ≠ 0
  abs : det a b s ≠ 0
  acp : det a c p ≠ 0
  acs : det a c s ≠ 0
  apq : det a p q ≠ 0
  apr : det a p r ≠ 0
  aps : det a p s ≠ 0
  aqr : det a q r ≠ 0
  aqs : det a q s ≠ 0
  bcq : det b c q ≠ 0
  bpq : det b p q ≠ 0
  bpr : det b p r ≠ 0
  bps : det b p s ≠ 0
  bqr : det b q r ≠ 0
  brs : det b r s ≠ 0
  cpq : det c p q ≠ 0
  cpr : det c p r ≠ 0
  cqr : det c q r ≠ 0
  cqs : det c q s ≠ 0
  crs : det c r s ≠ 0
  pqs : det p q s ≠ 0
  prs : det p r s ≠ 0
  qrs : det q r s ≠ 0

/-- Seven labeled vectors in `S³`. -/
structure Seven (S : Type) where
  a : Pt S
  b : Pt S
  c : Pt S
  p : Pt S
  q : Pt S
  r : Pt S
  s : Pt S

/-- Representability of the 7-element matroid with the six lines, 28 bases, and `test (det p q r)`. -/
def Realizes {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] (test : R → Prop) : Prop :=
  ∃ w : Seven R,
    Six w.a w.b w.c w.p w.q w.r w.s ∧ Bases w.a w.b w.c w.p w.q w.r w.s ∧
    test (det w.p w.q w.r)

/-- Pappus hexagon incidences and the six elimination unit minors. -/
structure Hexagon {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (a b c u v w p q r : Pt R) : Prop where
  avp : det a v p = 0
  ubp : det u b p = 0
  awq : det a w q = 0
  ucq : det u c q = 0
  bwr : det b w r = 0
  vcr : det v c r = 0
  avb : Invertible (det a v b)
  aub : Invertible (det a u b)
  awc : Invertible (det a w c)
  auc : Invertible (det a u c)
  bwc : Invertible (det b w c)
  bvc : Invertible (det b v c)

end Cert
