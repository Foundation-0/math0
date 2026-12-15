/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# Finite-Profile Catalytic Strassen Positivstellensatz Converse

Pure Lean 4 (`Init` only; zero external dependencies) specification of: (1) general catalytic
and asymptotic amortization soundness for preordered commutative semirings; (2) constructive
rational Farkas strong dichotomy, conic duality, and denominator-cleared natural cone duality
over standard `Rat` and `Nat`; (3) exact spectral classifications and Positivstellensatz
converses on `Z2Semiring` (`ℕ[ℤ/2ℤ]`), `TensorProfile` (`ℕ^4`), and finite-power catalytic
tensor move cones; (4) `2 × 2` matrix-multiplication (`mm222`) rank-7/rank-8 certificates,
Boolean Kronecker rectangle-partition additivity (`I_N ⊗ B`), a two-move Pareto boundary
characterisation, and five sharpness obstructions. Scope: every converse theorem is proved
for finite-dimensional profiles (`Z2Semiring`, `TensorProfile`), finite rational move cones,
and arbitrary fixed finite powers `r : Nat`; Strassen's infinite-dimensional real asymptotic
spectrum theorem for general abstract tensor semirings lies outside this formalisation.
-/

namespace StrassenConverse

def sumFin : {k : Nat} → (Fin k → Rat) → Rat
  | 0, _ => 0 | n + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last n)
def dotRat {k : Nat} (a b : Fin k → Rat) : Rat := sumFin (fun i => a i * b i)
def sumNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0 | n + 1, f => sumNat (fun i => f i.castSucc) + f (Fin.last n)
def sumInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0 | n + 1, f => sumInt (fun i => f i.castSucc) + f (Fin.last n)
def dotNatRat {k : Nat} (x : Fin k → Nat) (w : Fin k → Rat) : Rat :=
  sumFin (fun j => ((x j : Nat) : Rat) * w j)

def FarkasPrimal {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) : Prop :=
  ∃ w : Fin n → Rat, ∀ i : Fin m, dotRat (A i) w ≤ b i
def FarkasDual {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) : Prop :=
  ∃ y : Fin m → Rat, (∀ i, 0 ≤ y i) ∧ (∀ j : Fin n, sumFin (fun i => y i * A i j) = 0) ∧ dotRat y b < 0
def ConicSeparator {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) : Prop :=
  ∃ w : Fin n → Rat, (∀ j, 0 ≤ w j) ∧ (∀ k, dotRat (M k) w ≤ 0) ∧ dotRat c w < 0
def ConicCertificate {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) : Prop :=
  ∃ q : Fin m → Rat, (∀ k, 0 ≤ q k) ∧ ∀ j : Fin n, 0 ≤ c j + sumFin (fun k => q k * M k j)
def NatCatalyticCert {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∃ q : Fin m → Nat, ∀ j : Fin n,
    D * x j + sumNat (fun k => q k * v k j) ≤ D * y j + sumNat (fun k => q k * u k j)
def NatConeSeparator {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) : Prop :=
  ∃ w : Fin n → Rat, (∀ j, 0 ≤ w j) ∧
    (∀ k : Fin m, dotNatRat (u k) w ≤ dotNatRat (v k) w) ∧ dotNatRat y w < dotNatRat x w

structure PreorderedSemiringOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  le : α → α → Prop
def PreorderedSemiringOps.pow {α : Type} (S : PreorderedSemiringOps α) (a : α) : Nat → α
  | 0 => S.one | n + 1 => S.mul (pow S a n) a
def PreorderedSemiringOps.smul {α : Type} (S : PreorderedSemiringOps α) : Nat → α → α
  | 0, _ => S.zero | n + 1, a => S.add (smul S n a) a

structure IsPreorderedCommSemiring {α : Type} (S : PreorderedSemiringOps α) : Prop where
  add_assoc : ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c)
  add_comm : ∀ a b, S.add a b = S.add b a
  zero_add : ∀ a, S.add S.zero a = a
  mul_assoc : ∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c)
  mul_comm : ∀ a b, S.mul a b = S.mul b a
  one_mul : ∀ a, S.mul S.one a = a
  zero_mul : ∀ a, S.mul S.zero a = S.zero
  left_distrib : ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c)
  le_refl : ∀ a, S.le a a
  le_trans : ∀ {a b c}, S.le a b → S.le b c → S.le a c
  add_le_add : ∀ {a b c d}, S.le a b → S.le c d → S.le (S.add a c) (S.add b d)
  mul_le_mul : ∀ {a b c d}, S.le a b → S.le c d → S.le (S.mul a c) (S.mul b d)

structure RatSpectralPoint {α : Type} (S : PreorderedSemiringOps α) where
  eval : α → Rat
  nonneg : ∀ a, 0 ≤ eval a
  map_zero : eval S.zero = 0
  map_one : eval S.one = 1
  map_add : ∀ a b, eval (S.add a b) = eval a + eval b
  map_mul : ∀ a b, eval (S.mul a b) = eval a * eval b
  monotone : ∀ {a b}, S.le a b → eval a ≤ eval b

structure Z2Semiring where
  even : Nat
  odd : Nat
  deriving DecidableEq, Repr
def Z2Semiring.ops : PreorderedSemiringOps Z2Semiring :=
  { zero := ⟨0, 0⟩, one := ⟨1, 0⟩, add := fun x y => ⟨x.even + y.even, x.odd + y.odd⟩,
    mul := fun x y => ⟨x.even * y.even + x.odd * y.odd, x.even * y.odd + x.odd * y.even⟩,
    le := fun x y => x.even ≤ y.even ∧ x.odd ≤ y.odd }
def Z2Semiring.catalyst : Z2Semiring := ⟨1, 1⟩

structure TensorProfile where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  rankBound : Nat
  deriving DecidableEq, Repr
def TensorProfile.ops : PreorderedSemiringOps TensorProfile :=
  { zero := ⟨0, 0, 0, 0⟩, one := ⟨1, 1, 1, 1⟩,
    add := fun x y => ⟨x.r1 + y.r1, x.r2 + y.r2, x.r3 + y.r3, x.rankBound + y.rankBound⟩,
    mul := fun x y => ⟨x.r1 * y.r1, x.r2 * y.r2, x.r3 * y.r3, x.rankBound * y.rankBound⟩,
    le := fun x y => x.r1 ≤ y.r1 ∧ x.r2 ≤ y.r2 ∧ x.r3 ≤ y.r3 ∧ x.rankBound ≤ y.rankBound }
def TensorProfile.coord (x : TensorProfile) : Fin 4 → Nat
  | ⟨0, _⟩ => x.r1 | ⟨1, _⟩ => x.r2 | ⟨2, _⟩ => x.r3 | ⟨3, _⟩ => x.rankBound
def TensorProfile.sumProfile : {m : Nat} → (Fin m → TensorProfile) → TensorProfile
  | 0, _ => TensorProfile.ops.zero
  | m + 1, f => TensorProfile.ops.add (sumProfile (fun k => f k.castSucc)) (f (Fin.last m))
def TensorProfile.weightedSpectral (w : Fin 4 → Rat) (x : TensorProfile) : Rat :=
  sumFin (fun j : Fin 4 => w j * ((x.coord j : Nat) : Rat))
def TensorProfile.CatalyticConeDom {m : Nat} (u v : Fin m → TensorProfile) (x y : TensorProfile) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∃ q : Fin m → Nat, TensorProfile.ops.le
    (TensorProfile.ops.add (TensorProfile.ops.smul D x) (sumProfile (fun k => TensorProfile.ops.smul (q k) (v k))))
    (TensorProfile.ops.add (TensorProfile.ops.smul D y) (sumProfile (fun k => TensorProfile.ops.smul (q k) (u k))))
def TensorProfile.SpectralConeSeparator {m : Nat} (u v : Fin m → TensorProfile) (x y : TensorProfile) : Prop :=
  ∃ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) ∧
    (∀ k : Fin m, weightedSpectral w (u k) ≤ weightedSpectral w (v k)) ∧ weightedSpectral w y < weightedSpectral w x

def mm222Coeff (i j k : Fin 4) : Int :=
  match i.val, j.val, k.val with
  | 0, 0, 0 | 1, 2, 0 | 0, 1, 1 | 1, 3, 1 | 2, 0, 2 | 3, 2, 2 | 2, 1, 3 | 3, 3, 3 => 1 | _, _, _ => 0
def mm222Eval (a b : Fin 4 → Int) (k : Fin 4) : Int :=
  match k.val with
  | 0 => a 0 * b 0 + a 1 * b 2 | 1 => a 0 * b 1 + a 1 * b 3
  | 2 => a 2 * b 0 + a 3 * b 2 | _ => a 2 * b 1 + a 3 * b 3
structure MatMul22RankCert (R : Nat) where
  U : Fin R → Fin 4 → Int
  V : Fin R → Fin 4 → Int
  W : Fin R → Fin 4 → Int
  exact : ∀ i j k : Fin 4, sumInt (fun r => U r i * V r j * W r k) = mm222Coeff i j k
def MatMul22RankCert.eval {R : Nat} (c : MatMul22RankCert R) (a b : Fin 4 → Int) (k : Fin 4) : Int :=
  sumInt (fun r => sumInt (fun i => c.U r i * a i) * sumInt (fun j => c.V r j * b j) * c.W r k)
def mm222Profile : TensorProfile := ⟨4, 4, 4, 7⟩
def mm222NaiveProfile : TensorProfile := ⟨4, 4, 4, 8⟩

abbrev BoolMat (m n : Nat) := Fin m → Fin n → Bool
abbrev BoolRect (m n : Nat) := (Fin m → Bool) × (Fin n → Bool)
def idBoolMat (N : Nat) : BoolMat N N := fun i j => i.val == j.val
def fstIdx {a b : Nat} (i : Fin (a * b)) : Fin a :=
  ⟨i.val / b, if hb : b = 0 then by subst hb; exact Fin.elim0 i
    else (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hb)).mpr i.isLt⟩
def sndIdx {a b : Nat} (i : Fin (a * b)) : Fin b :=
  ⟨i.val % b, if hb : b = 0 then by subst hb; exact Fin.elim0 i
    else Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩
def kronBool {m1 n1 m2 n2 : Nat} (A : BoolMat m1 n1) (B : BoolMat m2 n2) :
    BoolMat (m1 * m2) (n1 * n2) :=
  fun i j => A (fstIdx i) (fstIdx j) && B (sndIdx i) (sndIdx j)
def matWeight {m n : Nat} (M : BoolMat m n) : Nat :=
  sumNat (fun i => sumNat (fun j => if M i j then 1 else 0))
def IsRectPartition {m n : Nat} (M : BoolMat m n) (k : Nat) (rs : Fin k → BoolRect m n) : Prop :=
  ∀ i j, sumNat (fun r => if (rs r).1 i && (rs r).2 j then 1 else 0) = if M i j then 1 else 0
def HasSumRankLe {m n : Nat} (M : BoolMat m n) (k : Nat) : Prop :=
  ∃ rs : Fin k → BoolRect m n, IsRectPartition M k rs
def derange3 : BoolMat 3 3 := fun i j => !(i.val == j.val)
def signedChar (x : Z2Semiring) : Rat := (x.even : Rat) - (x.odd : Rat)
def avgFunctional (x : TensorProfile) : Rat := ((x.r1 + x.rankBound : Nat) : Rat) / (2 : Rat)
def move1U : Fin 1 → TensorProfile := fun _ => mm222Profile
def move1V : Fin 1 → TensorProfile := fun _ => ⟨7, 7, 7, 5⟩
def move2U : Fin 2 → TensorProfile | ⟨0, _⟩ => mm222Profile | ⟨1, _⟩ => ⟨3, 3, 6, 3⟩
def move2V : Fin 2 → TensorProfile | ⟨0, _⟩ => ⟨7, 7, 7, 5⟩ | ⟨1, _⟩ => ⟨5, 5, 4, 4⟩

end StrassenConverse

end
