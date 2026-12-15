/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import QIncidenceMatroid.Defs
public import QIncidenceMatroid.IntRing
public import QIncidenceMatroid.PolyChecker
public import QIncidenceMatroid.Incidence
public import QIncidenceMatroid.Matroids

@[expose] public section

/-!
# Explicit Non-Vacuity Witnesses and Sharpness Counterexamples

Constructs explicit, axiom-free (`[]`) witnesses certifying non-vacuity and sharpness
for all three theorem families:
1. The `7 × 7` `{0, 1}` incidence matrix of `PG(2, 2)` satisfying `HasGram 7 N 2 1` and
   3-regularity, plus the boundary degenerations at `t = 0`, `q = -1`, and `q = 0`.
2. Concrete finite fields `GF(2)` and `GF(3)` satisfying `Laws`, `FieldUnits`, `KernelAt`,
   and realizing `F₇` (over `GF(2)`) and `F₇⁻` (over `GF(3)`), together with a nonzero
   `GF(3)` configuration satisfying `Six` with `det p q r = 0` (showing `Bases` cannot be dropped).
3. An explicit integer Pappus hexagon with all seven unit minors equal to `±1` and
   nonzero `p, q, r`, together with a degenerate integer configuration showing the
   invertibility hypotheses in `Hexagon` and `pappus` cannot be dropped.
-/

namespace QIncidenceMatroid

open Cert
open Expr (var)

/-! ## 1. Explicit `PG(2, 2)` `{0, 1}` Incidence Matrix Witness -/

def fanoMat (i j : Nat) : Int :=
  match i, j with
  | 0, 0 | 0, 1 | 0, 3 => 1
  | 1, 1 | 1, 2 | 1, 4 => 1
  | 2, 2 | 2, 3 | 2, 5 => 1
  | 3, 3 | 3, 4 | 3, 6 => 1
  | 4, 4 | 4, 5 | 4, 0 => 1
  | 5, 5 | 5, 6 | 5, 1 => 1
  | 6, 6 | 6, 0 | 6, 2 => 1
  | _, _ => 0

theorem fanoMatGram : HasGram 7 fanoMat ((2 : Int) ^ 1) (geo 2 1) := by
  intro y i hi
  let v := env [y 0, y 1, y 2, y 3, y 4, y 5, y 6]
  have r0 : act 7 fanoMat y 0 = y 0 + y 1 + y 3 :=
    Expr.identity v
      (0 + 1 * var 0 + 1 * var 1 + 0 * var 2 + 1 * var 3 + 0 * var 4 + 0 * var 5 + 0 * var 6)
      (var 0 + var 1 + var 3) (by decide +kernel)
  have r1 : act 7 fanoMat y 1 = y 1 + y 2 + y 4 :=
    Expr.identity v
      (0 + 0 * var 0 + 1 * var 1 + 1 * var 2 + 0 * var 3 + 1 * var 4 + 0 * var 5 + 0 * var 6)
      (var 1 + var 2 + var 4) (by decide +kernel)
  have r2 : act 7 fanoMat y 2 = y 2 + y 3 + y 5 :=
    Expr.identity v
      (0 + 0 * var 0 + 0 * var 1 + 1 * var 2 + 1 * var 3 + 0 * var 4 + 1 * var 5 + 0 * var 6)
      (var 2 + var 3 + var 5) (by decide +kernel)
  have r3 : act 7 fanoMat y 3 = y 3 + y 4 + y 6 :=
    Expr.identity v
      (0 + 0 * var 0 + 0 * var 1 + 0 * var 2 + 1 * var 3 + 1 * var 4 + 0 * var 5 + 1 * var 6)
      (var 3 + var 4 + var 6) (by decide +kernel)
  have r4 : act 7 fanoMat y 4 = y 0 + y 4 + y 5 :=
    Expr.identity v
      (0 + 1 * var 0 + 0 * var 1 + 0 * var 2 + 0 * var 3 + 1 * var 4 + 1 * var 5 + 0 * var 6)
      (var 0 + var 4 + var 5) (by decide +kernel)
  have r5 : act 7 fanoMat y 5 = y 1 + y 5 + y 6 :=
    Expr.identity v
      (0 + 0 * var 0 + 1 * var 1 + 0 * var 2 + 0 * var 3 + 0 * var 4 + 1 * var 5 + 1 * var 6)
      (var 1 + var 5 + var 6) (by decide +kernel)
  have r6 : act 7 fanoMat y 6 = y 0 + y 2 + y 6 :=
    Expr.identity v
      (0 + 1 * var 0 + 0 * var 1 + 1 * var 2 + 0 * var 3 + 0 * var 4 + 0 * var 5 + 1 * var 6)
      (var 0 + var 2 + var 6) (by decide +kernel)
  let s : Expr := 0 + var 0 + var 1 + var 2 + var 3 + var 4 + var 5 + var 6
  let a0 : Expr := var 0 + var 1 + var 3
  let a1 : Expr := var 1 + var 2 + var 4
  let a2 : Expr := var 2 + var 3 + var 5
  let a3 : Expr := var 3 + var 4 + var 6
  let a4 : Expr := var 0 + var 4 + var 5
  let a5 : Expr := var 1 + var 5 + var 6
  let a6 : Expr := var 0 + var 2 + var 6
  match i, hi with
  | 0, _ =>
    change 0 + 1 * act 7 fanoMat y 0 + 0 * act 7 fanoMat y 1 + 0 * act 7 fanoMat y 2 +
      0 * act 7 fanoMat y 3 + 1 * act 7 fanoMat y 4 + 0 * act 7 fanoMat y 5 + 1 * act 7 fanoMat y 6 =
      (1 + 1) * y 0 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 1 * a0 + 0 * a1 + 0 * a2 + 0 * a3 + 1 * a4 + 0 * a5 + 1 * a6)
      ((1 + 1) * var 0 + 1 * s) (by decide +kernel)
  | 1, _ =>
    change 0 + 1 * act 7 fanoMat y 0 + 1 * act 7 fanoMat y 1 + 0 * act 7 fanoMat y 2 +
      0 * act 7 fanoMat y 3 + 0 * act 7 fanoMat y 4 + 1 * act 7 fanoMat y 5 + 0 * act 7 fanoMat y 6 =
      (1 + 1) * y 1 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 1 * a0 + 1 * a1 + 0 * a2 + 0 * a3 + 0 * a4 + 1 * a5 + 0 * a6)
      ((1 + 1) * var 1 + 1 * s) (by decide +kernel)
  | 2, _ =>
    change 0 + 0 * act 7 fanoMat y 0 + 1 * act 7 fanoMat y 1 + 1 * act 7 fanoMat y 2 +
      0 * act 7 fanoMat y 3 + 0 * act 7 fanoMat y 4 + 0 * act 7 fanoMat y 5 + 1 * act 7 fanoMat y 6 =
      (1 + 1) * y 2 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 0 * a0 + 1 * a1 + 1 * a2 + 0 * a3 + 0 * a4 + 0 * a5 + 1 * a6)
      ((1 + 1) * var 2 + 1 * s) (by decide +kernel)
  | 3, _ =>
    change 0 + 1 * act 7 fanoMat y 0 + 0 * act 7 fanoMat y 1 + 1 * act 7 fanoMat y 2 +
      1 * act 7 fanoMat y 3 + 0 * act 7 fanoMat y 4 + 0 * act 7 fanoMat y 5 + 0 * act 7 fanoMat y 6 =
      (1 + 1) * y 3 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 1 * a0 + 0 * a1 + 1 * a2 + 1 * a3 + 0 * a4 + 0 * a5 + 0 * a6)
      ((1 + 1) * var 3 + 1 * s) (by decide +kernel)
  | 4, _ =>
    change 0 + 0 * act 7 fanoMat y 0 + 1 * act 7 fanoMat y 1 + 0 * act 7 fanoMat y 2 +
      1 * act 7 fanoMat y 3 + 1 * act 7 fanoMat y 4 + 0 * act 7 fanoMat y 5 + 0 * act 7 fanoMat y 6 =
      (1 + 1) * y 4 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 0 * a0 + 1 * a1 + 0 * a2 + 1 * a3 + 1 * a4 + 0 * a5 + 0 * a6)
      ((1 + 1) * var 4 + 1 * s) (by decide +kernel)
  | 5, _ =>
    change 0 + 0 * act 7 fanoMat y 0 + 0 * act 7 fanoMat y 1 + 1 * act 7 fanoMat y 2 +
      0 * act 7 fanoMat y 3 + 1 * act 7 fanoMat y 4 + 1 * act 7 fanoMat y 5 + 0 * act 7 fanoMat y 6 =
      (1 + 1) * y 5 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 0 * a0 + 0 * a1 + 1 * a2 + 0 * a3 + 1 * a4 + 1 * a5 + 0 * a6)
      ((1 + 1) * var 5 + 1 * s) (by decide +kernel)
  | 6, _ =>
    change 0 + 0 * act 7 fanoMat y 0 + 0 * act 7 fanoMat y 1 + 0 * act 7 fanoMat y 2 +
      1 * act 7 fanoMat y 3 + 0 * act 7 fanoMat y 4 + 1 * act 7 fanoMat y 5 + 1 * act 7 fanoMat y 6 =
      (1 + 1) * y 6 + 1 * (0 + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)
    rw [r0, r1, r2, r3, r4, r5, r6]
    exact Expr.identity v
      (0 + 0 * a0 + 0 * a1 + 0 * a2 + 1 * a3 + 0 * a4 + 1 * a5 + 1 * a6)
      ((1 + 1) * var 6 + 1 * s) (by decide +kernel)
  | n + 7, hi => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 n) hi)

theorem fanoMatReg : ∀ i, i < 7 → act 7 (adj fanoMat) (fun _ => 1) i = geo 2 2 := by
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  | n + 7, hi => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 n) hi)

theorem fanoMatBool : ∀ i j, i < 7 → j < 7 → fanoMat i j = 0 ∨ fanoMat i j = 1 := by
  intro i j hi hj
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      first | exact Or.inl rfl | exact Or.inr rfl
    | m + 7, hj => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 m) hj)
  | n + 7, hi => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 7 n) hi)

theorem fanoPlaneGramWitnessProof :
    (∃ N : Matrix, geo 2 3 = (7 : Int) ∧ HasGram 7 N ((2 : Int) ^ 1) (geo 2 1) ∧
      (∀ i, i < 7 → act 7 (adj N) (fun _ => 1) i = geo 2 2) ∧
      (∀ i j, i < 7 → j < 7 → N i j = 0 ∨ N i j = 1)) ∧
    (∀ q : Int, geo q 1 ^ 2 - q ^ 0 = 0) ∧
    (geo (-1) 3 ^ 2 - (-1 : Int) ^ 2 = 0) ∧
    ((0 : Int) ^ 1 = 0 ∧ geo 0 2 ^ 2 - (0 : Int) ^ 1 = 1) := by
  refine ⟨⟨fanoMat, rfl, fanoMatGram, fanoMatReg, fanoMatBool⟩, ?_, rfl, ⟨rfl, rfl⟩⟩
  intro q
  rw [← powerEq q 0, gap q 0, geo, Z.zeroMul]

/-! ## 2. Explicit `GF(2)` and `GF(3)` Field Witnesses and `Bases`-Necessity -/

inductive F2 where
  | z
  | o

namespace F2

def add : F2 → F2 → F2
  | z, z => z
  | z, o => o
  | o, z => o
  | o, o => z

def mul : F2 → F2 → F2
  | z, z => z
  | z, o => z
  | o, z => z
  | o, o => o

def neg (x : F2) : F2 := x

instance : Add F2 := ⟨add⟩
instance : Mul F2 := ⟨mul⟩
instance : Neg F2 := ⟨neg⟩
instance : OfNat F2 0 := ⟨z⟩
instance : OfNat F2 1 := ⟨o⟩

def natMod : Nat → F2
  | 0 => z
  | 1 => o
  | n + 2 => natMod n

def intMod : Int → F2
  | .ofNat n => natMod n
  | .negSucc n => natMod (n + 1)

theorem natModStep (n : Nat) : natMod (n + 1) = add (natMod n) o := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 => exact natModStep m

theorem natModAdd (a b : Nat) : natMod (a + b) = add (natMod a) (natMod b) := by
  induction b with
  | zero => cases natMod a <;> rfl
  | succ b ih =>
    rw [Nat.add_succ, natModStep, ih, natModStep]
    cases natMod a <;> cases natMod b <;> rfl

theorem natModMul (a b : Nat) : natMod (a * b) = mul (natMod a) (natMod b) := by
  induction b with
  | zero => change z = _; cases natMod a <;> rfl
  | succ b ih =>
    change natMod (a * b + a) = _
    rw [natModAdd, ih, natModStep]
    cases natMod a <;> cases natMod b <;> rfl

theorem intModSub (a b : Nat) : intMod (Int.subNatNat a b) = add (natMod a) (natMod b) := by
  induction a generalizing b with
  | zero =>
    rw [Z.zeroDiff]
    cases b with
    | zero => rfl
    | succ b => change natMod (b + 1) = add z (natMod (b + 1)); cases natMod (b + 1) <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [Z.diffZero]; change natMod (a + 1) = _; cases natMod (a + 1) <;> rfl
    | succ b =>
      rw [Z.diffStep, ih, natModStep, natModStep]
      cases natMod a <;> cases natMod b <;> rfl

theorem intModAdd (x y : Int) : intMod (x + y) = add (intMod x) (intMod y) := by
  rw [← Z.parts x, ← Z.parts y, Z.diffAdd, intModSub, intModSub, intModSub, natModAdd, natModAdd]
  cases natMod (Z.pos x) <;> cases natMod (Z.neg x) <;>
    cases natMod (Z.pos y) <;> cases natMod (Z.neg y) <;> rfl

theorem intModNegOfNat (n : Nat) : intMod (Int.negOfNat n) = natMod n := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem intModMul (x y : Int) : intMod (x * y) = mul (intMod x) (intMod y) := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact natModMul a b
  case ofNat.negSucc a b =>
    change intMod (Int.negOfNat (a * (b + 1))) = mul (natMod a) (natMod (b + 1))
    rw [intModNegOfNat, natModMul]
  case negSucc.ofNat a b =>
    change intMod (Int.negOfNat ((a + 1) * b)) = mul (natMod (a + 1)) (natMod b)
    rw [intModNegOfNat, natModMul]
  case negSucc.negSucc a b => exact natModMul (a + 1) (b + 1)

instance instLaws : Cert.Laws F2 where
  addZero := by intro x; cases x <;> rfl
  zeroAdd := by intro x; cases x <;> rfl
  addAssoc := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  addSwap := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  inverse := by intro x y h; cases x <;> cases y <;> first | rfl | cases h
  negNeg := by intro x; cases x <;> rfl
  mulZero := by intro x; cases x <;> rfl
  zeroMul := by intro x; cases x <;> rfl
  mulOne := by intro x; cases x <;> rfl
  oneMul := by intro x; cases x <;> rfl
  mulAssoc := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  mulSwap := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  mulComm := by intro x y; cases x <;> cases y <;> rfl
  mulAdd := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  addMul := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  negMul := by intro x y; cases x <;> cases y <;> rfl
  negCancel := by intro x; cases x <;> rfl
  lift := intMod
  liftZero := rfl
  liftOne := rfl
  liftNegOne := rfl
  liftAdd := intModAdd
  liftMul := intModMul

theorem fieldUnits : FieldUnits F2 where
  nontrivial := by intro h; cases h
  units := by
    intro x hx
    cases x with
    | z => exact False.elim (hx rfl)
    | o => exact ⟨o, rfl⟩

theorem natModZeroDvd (n : Nat) (h : natMod n = z) : Exists (fun k : Nat => n = 2 * k) := by
  match n with
  | 0 => exact ⟨0, rfl⟩
  | 1 => cases h
  | m + 2 =>
    cases natModZeroDvd m h with
    | intro k hk =>
      refine ⟨k + 1, ?_⟩
      change m + 2 = 2 * k + 2
      rw [hk]

theorem kernelAtTwo : KernelAt F2 2 := by
  intro w
  constructor
  case mp =>
    intro h
    cases w with
    | ofNat n =>
      cases natModZeroDvd n h with
      | intro k hk => exact ⟨↑k, congrArg Int.ofNat hk⟩
    | negSucc n =>
      cases natModZeroDvd (n + 1) h with
      | intro k hk =>
        refine ⟨-(↑k : Int), ?_⟩
        rw [Z.mulNeg]
        change -(↑(n + 1) : Int) = -(↑(2 * k) : Int)
        rw [hk]
  case mpr =>
    intro h
    cases h with
    | intro k hk =>
      rw [hk]
      change intMod (2 * k) = z
      rw [intModMul]
      cases intMod k <;> rfl

end F2

inductive F3 where
  | z
  | o
  | t

namespace F3

def add : F3 → F3 → F3
  | z, z => z
  | z, o => o
  | z, t => t
  | o, z => o
  | o, o => t
  | o, t => z
  | t, z => t
  | t, o => z
  | t, t => o

def mul : F3 → F3 → F3
  | z, z => z
  | z, o => z
  | z, t => z
  | o, z => z
  | o, o => o
  | o, t => t
  | t, z => z
  | t, o => t
  | t, t => o

def neg : F3 → F3
  | z => z
  | o => t
  | t => o

instance : Add F3 := ⟨add⟩
instance : Mul F3 := ⟨mul⟩
instance : Neg F3 := ⟨neg⟩
instance : OfNat F3 0 := ⟨z⟩
instance : OfNat F3 1 := ⟨o⟩

def natMod : Nat → F3
  | 0 => z
  | 1 => o
  | 2 => t
  | n + 3 => natMod n

def intMod : Int → F3
  | .ofNat n => natMod n
  | .negSucc n => neg (natMod (n + 1))

theorem natModStep (n : Nat) : natMod (n + 1) = add (natMod n) o := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => exact natModStep m

theorem natModAdd (a b : Nat) : natMod (a + b) = add (natMod a) (natMod b) := by
  induction b with
  | zero => cases natMod a <;> rfl
  | succ b ih =>
    rw [Nat.add_succ, natModStep, ih, natModStep]
    cases natMod a <;> cases natMod b <;> rfl

theorem natModMul (a b : Nat) : natMod (a * b) = mul (natMod a) (natMod b) := by
  induction b with
  | zero => change z = _; cases natMod a <;> rfl
  | succ b ih =>
    change natMod (a * b + a) = _
    rw [natModAdd, ih, natModStep]
    cases natMod a <;> cases natMod b <;> rfl

theorem intModSub (a b : Nat) : intMod (Int.subNatNat a b) = add (natMod a) (neg (natMod b)) := by
  induction a generalizing b with
  | zero =>
    rw [Z.zeroDiff]
    cases b with
    | zero => rfl
    | succ b => change neg (natMod (b + 1)) = add z (neg (natMod (b + 1))); cases natMod (b + 1) <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [Z.diffZero]; change natMod (a + 1) = _; cases natMod (a + 1) <;> rfl
    | succ b =>
      rw [Z.diffStep, ih, natModStep, natModStep]
      cases natMod a <;> cases natMod b <;> rfl

theorem intModAdd (x y : Int) : intMod (x + y) = add (intMod x) (intMod y) := by
  rw [← Z.parts x, ← Z.parts y, Z.diffAdd, intModSub, intModSub, intModSub, natModAdd, natModAdd]
  cases natMod (Z.pos x) <;> cases natMod (Z.neg x) <;>
    cases natMod (Z.pos y) <;> cases natMod (Z.neg y) <;> rfl

theorem intModNegOfNat (n : Nat) : intMod (Int.negOfNat n) = neg (natMod n) := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem intModMul (x y : Int) : intMod (x * y) = mul (intMod x) (intMod y) := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact natModMul a b
  case ofNat.negSucc a b =>
    change intMod (Int.negOfNat (a * (b + 1))) = mul (natMod a) (neg (natMod (b + 1)))
    rw [intModNegOfNat, natModMul]
    cases natMod a <;> cases natMod (b + 1) <;> rfl
  case negSucc.ofNat a b =>
    change intMod (Int.negOfNat ((a + 1) * b)) = mul (neg (natMod (a + 1))) (natMod b)
    rw [intModNegOfNat, natModMul]
    cases natMod (a + 1) <;> cases natMod b <;> rfl
  case negSucc.negSucc a b =>
    change natMod ((a + 1) * (b + 1)) = mul (neg (natMod (a + 1))) (neg (natMod (b + 1)))
    rw [natModMul]
    cases natMod (a + 1) <;> cases natMod (b + 1) <;> rfl

instance instLaws : Cert.Laws F3 where
  addZero := by intro x; cases x <;> rfl
  zeroAdd := by intro x; cases x <;> rfl
  addAssoc := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  addSwap := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  inverse := by intro x y h; cases x <;> cases y <;> first | rfl | cases h
  negNeg := by intro x; cases x <;> rfl
  mulZero := by intro x; cases x <;> rfl
  zeroMul := by intro x; cases x <;> rfl
  mulOne := by intro x; cases x <;> rfl
  oneMul := by intro x; cases x <;> rfl
  mulAssoc := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  mulSwap := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  mulComm := by intro x y; cases x <;> cases y <;> rfl
  mulAdd := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  addMul := by intro x y w; cases x <;> cases y <;> cases w <;> rfl
  negMul := by intro x y; cases x <;> cases y <;> rfl
  negCancel := by intro x; cases x <;> rfl
  lift := intMod
  liftZero := rfl
  liftOne := rfl
  liftNegOne := rfl
  liftAdd := intModAdd
  liftMul := intModMul

theorem fieldUnits : FieldUnits F3 where
  nontrivial := by intro h; cases h
  units := by
    intro x hx
    cases x with
    | z => exact False.elim (hx rfl)
    | o => exact ⟨o, rfl⟩
    | t => exact ⟨t, rfl⟩

theorem natModZeroDvd (n : Nat) (h : natMod n = z) : Exists (fun k : Nat => n = 3 * k) := by
  match n with
  | 0 => exact ⟨0, rfl⟩
  | 1 => cases h
  | 2 => cases h
  | m + 3 =>
    cases natModZeroDvd m h with
    | intro k hk =>
      refine ⟨k + 1, ?_⟩
      change m + 3 = 3 * k + 3
      rw [hk]

theorem kernelAtThree : KernelAt F3 3 := by
  intro w
  constructor
  case mp =>
    intro h
    cases w with
    | ofNat n =>
      cases natModZeroDvd n h with
      | intro k hk => exact ⟨↑k, congrArg Int.ofNat hk⟩
    | negSucc n =>
      have h0 : natMod (n + 1) = z := by
        change neg (natMod (n + 1)) = z at h
        cases e : natMod (n + 1) with
        | z => rfl
        | o => rw [e] at h; cases h
        | t => rw [e] at h; cases h
      cases natModZeroDvd (n + 1) h0 with
      | intro k hk =>
        refine ⟨-(↑k : Int), ?_⟩
        rw [Z.mulNeg]
        change -(↑(n + 1) : Int) = -(↑(3 * k) : Int)
        rw [hk]
  case mpr =>
    intro h
    cases h with
    | intro k hk =>
      rw [hk]
      change intMod (3 * k) = z
      rw [intModMul]
      cases intMod k <;> rfl

end F3

theorem matroidFieldWitnessesProof :
    (∃ (R : Type) (_ : Add R) (_ : Mul R) (_ : Neg R) (_ : OfNat R 0) (_ : OfNat R 1)
      (_ : Laws R), FieldUnits R ∧ KernelAt R 2 ∧ Realizes (fun x : R => x = 0)) ∧
    (∃ (R : Type) (_ : Add R) (_ : Mul R) (_ : Neg R) (_ : OfNat R 0) (_ : OfNat R 1)
      (_ : Laws R), FieldUnits R ∧ KernelAt R 3 ∧ Realizes (fun x : R => x ≠ 0) ∧
      ∃ w : Seven R, w.a ≠ ⟨0, 0, 0⟩ ∧ Six w.a w.b w.c w.p w.q w.r w.s ∧
        det w.p w.q w.r = 0) := by
  constructor
  case left =>
    refine ⟨F2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      F2.instLaws, F2.fieldUnits, F2.kernelAtTwo, (fanoProof F2.fieldUnits).mpr rfl⟩
  case right =>
    let e1 : Pt F3 := ⟨1, 0, 0⟩
    refine ⟨F3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      F3.instLaws, F3.fieldUnits, F3.kernelAtThree,
      (nonFanoProof F3.fieldUnits).mpr (by intro h; cases h),
      ⟨⟨e1, e1, e1, e1, e1, e1, e1⟩, (by intro h; cases h), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

/-! ## 3. Explicit Integer Pappus Witness and Nondegeneracy Counterexample -/

theorem pappusNonvacuityProof :
    (∃ a b c u v w p q r : Pt Int,
      Hexagon a b c u v w p q r ∧ det b a c = 0 ∧ det v u w = 0 ∧
      Invertible (det b v u) ∧ p ≠ ⟨0, 0, 0⟩ ∧ q ≠ ⟨0, 0, 0⟩ ∧ r ≠ ⟨0, 0, 0⟩ ∧
      det p q r = 0) ∧
    (∃ a b c u v w p q r : Pt Int,
      det a v p = 0 ∧ det u b p = 0 ∧ det a w q = 0 ∧ det u c q = 0 ∧
      det b w r = 0 ∧ det v c r = 0 ∧ det b a c = 0 ∧ det v u w = 0 ∧
      det p q r ≠ 0) := by
  constructor
  case left =>
    let a : Pt Int := ⟨0, 1, 1⟩
    let b : Pt Int := ⟨0, 1, 2⟩
    let c : Pt Int := ⟨0, 2, 3⟩
    let u : Pt Int := ⟨1, 0, 1⟩
    let v : Pt Int := ⟨1, 0, 2⟩
    let w : Pt Int := ⟨1, 0, 3⟩
    let p : Pt Int := meet a v u b
    let q : Pt Int := meet a w u c
    let r : Pt Int := meet b w v c
    refine ⟨a, b, c, u, v, w, p, q, r, ?_, rfl, rfl, ⟨1, rfl⟩,
      (by intro h; have hx : (-1 : Int) = 0 := congrArg Pt.x h; cases hx),
      (by intro h; have hx : (-1 : Int) = 0 := congrArg Pt.x h; cases hx),
      (by intro h; have hx : (1 : Int) = 0 := congrArg Pt.x h; cases hx), rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩⟩
  case right =>
    let e1 : Pt Int := ⟨1, 0, 0⟩
    let e2 : Pt Int := ⟨0, 1, 0⟩
    let e3 : Pt Int := ⟨0, 0, 1⟩
    exact ⟨e1, e1, e1, e1, e1, e1, e1, e2, e3,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by intro h; cases h⟩

end QIncidenceMatroid
